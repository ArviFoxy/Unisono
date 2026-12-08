/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Unisono.Solutions.Adaptive.UnifiedInvariants
public import Unisono.Solutions.Optimal.FastArqBounds
public import Mathlib.Probability.ConditionalProbability

/-!
# Unconditional Probabilistic Transport, Cox-Backlog, Delay & MDS-FEC/ARQ Bounds on `UnifiedWorld`

Proves **unconditional** probabilistic transport, Cox-backlog dominance, packet-loss, delivery-delay
tail/moment, and MDS-FEC + ARQ recovery bounds directly on `Unisono.Spec.Models.UnifiedWorld`
(conditionally on `θ : HyperSpace H R` under `dynMeasure`, and integrated over `unifiedMeasure`),
with **zero** unproved hypotheses and **zero** uninstantiated certificate records.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld
  (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero pausedPath_monotone
   pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
   hasIndepIncrements_pausedPath Tame backlog isBacklog_backlog pairOf)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one continuous_tanh)
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2
  (EpisodeProcess SubExpLaw expMeasure_subExp pauseLaw_lintegral_exp_le doob_max_prod_le
   backlogM backlogM_eq measure_backlogM_pos_le_load measure_backlogM_gt_le_of_subExp
   ae_tame_of_subExp MdsFecRecoverable mdsFec_unrecovered_eq_biUnion mdsFec_block_unrecovered_le
   hybridFecArq_drop_lt_pureFec hybridFecArq_drop_lt_pureArq)

variable {H : Type} {R : ℕ}

/-! ## Section 0 — Shared probability, `infinitePi`, and moment combinators -/

section SharedHelpers

private theorem hasLaw_hyperCoord (c : HyperCoord H R) :
    HasLaw (fun θ : HyperSpace H R => θ c) (hyperCoordLaw c) hyperMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval hyperCoordLaw c⟩

private theorem hasLaw_dynCoord (c : DynCoord H R) :
    HasLaw (fun ω : DynSpace H R => ω c) (dynCoordLaw c) dynMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval dynCoordLaw c⟩

private theorem iIndepFun_dynCoords :
    iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
  iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)

private theorem iIndepFun_hyperCoords :
    iIndepFun (fun (c : HyperCoord H R) (θ : HyperSpace H R) => θ c) hyperMeasure :=
  iIndepFun_infinitePi (P := hyperCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- Generic `IndepFun` between two functions factoring through disjoint subsets of `DynCoord H R`.
-/
private theorem indepFun_dyn_of_disjoint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S T : Set (DynCoord H R)} (hdisj : Disjoint S T)
    {f : DynSpace H R → α} {g : DynSpace H R → β}
    {f' : ((c : S) → c.1.Val) → α} {g' : ((c : T) → c.1.Val) → β}
    (hf_eq : ∀ ω, f ω = f' fun c => ω c.1) (hg_eq : ∀ ω, g ω = g' fun c => ω c.1)
    (hf' : Measurable f') (hg' : Measurable g') :
    IndepFun f g (dynMeasure (H := H) (R := R)) := by
  have hind := (iIndepFun_dynCoords (H := H) (R := R)).indepFun_set S T hdisj
    (fun c => measurable_pi_apply c)
  have hcomp := hind.comp hf' hg'
  have hfe : f' ∘ (fun ω (c : S) => ω c.1) = f := funext fun ω => (hf_eq ω).symm
  have hge : g' ∘ (fun ω (c : T) => ω c.1) = g := funext fun ω => (hg_eq ω).symm
  rwa [hfe, hge] at hcomp

/-- Disintegration of `P {ω | (X ω, Y ω) ∈ A}` when `X` and `Y` are independent and measurable. -/
private theorem measure_prod_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {A : Set (α × β)} (hA : MeasurableSet A) :
    P {ω | (X ω, Y ω) ∈ A} = ∫⁻ ω, (P.map X) {x | (x, Y ω) ∈ A} ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  change P ((fun ω => (X ω, Y ω)) ⁻¹' A) = _
  rw [← Measure.map_apply (hX.prodMk hY) hA,
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.prod_apply_symm hA]
  have hslice_m : Measurable fun y : β => (P.map X) ((fun x => (x, y)) ⁻¹' A) :=
    measurable_measure_prodMk_right hA
  rw [lintegral_map hslice_m hY]
  rfl

/-- Exact product of `lintegral`s for finitely many `iIndepFun` nonnegative `ℝ≥0∞` random variables.
-/
private theorem lintegral_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] {Y : ι → Ω → ℝ≥0∞}
    (hYm : ∀ i, AEMeasurable (Y i) P) (hY : iIndepFun Y P) (s : Finset ι) :
    ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P = ∏ i ∈ s, ∫⁻ ω, Y i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp [lintegral_const, measure_univ]
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hind : IndepFun (Y a) (fun ω => ∏ i ∈ s, Y i ω) P :=
      ((hY.indepFun_finset₀ {a} s hdisj hYm).comp
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι)))
        (Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i)).congr
        (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun ω => Finset.prod_coe_sort s fun i => Y i ω)
    calc ∫⁻ ω, ∏ i ∈ insert a s, Y i ω ∂P
        = ∫⁻ ω, Y a ω * ∏ i ∈ s, Y i ω ∂P := lintegral_congr fun ω => Finset.prod_insert ha
      _ = (∫⁻ ω, Y a ω ∂P) * ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (hYm a)
            (Finset.aemeasurable_fun_prod s fun i _ => hYm i) hind
      _ = ∏ i ∈ insert a s, ∫⁻ ω, Y i ω ∂P := by rw [ih, Finset.prod_insert ha]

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

/-- Layer-cake 1st moment from an exponential tail `P {a < V} ≤ exp (-α * a)` (`a ≥ 0`). -/
private theorem lintegral_le_of_expTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hV_nn : ∀ ω, 0 ≤ V ω) (hV_m : AEMeasurable V P)
    (htail : ∀ a, 0 ≤ a → P {ω | a < V ω} ≤ ENNReal.ofReal (Real.exp (-α * a))) :
    ∫⁻ ω, ENNReal.ofReal (V ω) ∂P ≤ ENNReal.ofReal (1 / α) := by
  rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hV_nn) hV_m]
  refine (setLIntegral_mono' measurableSet_Ioi fun u hu => htail u (le_of_lt hu)).trans_eq ?_
  have hneg : -α < 0 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hneg 0)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi hneg 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Half-tilt exponential moment `∫⁻ exp ((α / 2) * V) ≤ 2` from an exponential tail. -/
private theorem lintegral_exp_half_le_two_of_expTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hV_m : AEMeasurable V P)
    (htail : ∀ a, 0 ≤ a → P {ω | a < V ω} ≤ ENNReal.ofReal (Real.exp (-α * a))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((α / 2) * V ω)) ∂P ≤ 2 := by
  let g : Ω → ℝ := fun ω => Real.exp ((α / 2) * V ω)
  have hg : AEMeasurable g P :=
    (by fun_prop : Measurable fun x : ℝ => Real.exp ((α / 2) * x)).comp_aemeasurable hV_m
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun _ => (Real.exp_pos _).le) hg,
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi hdisj]
  have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, P {ω | u < g ω} ∂volume ≤ 1 :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ => prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  have h2 : ∫⁻ u in Set.Ioi (1 : ℝ), P {ω | u < g ω} ∂volume ≤ 1 := by
    have hpt : ∀ u ∈ Set.Ioi (1 : ℝ), P {ω | u < g ω} ≤ ENNReal.ofReal (u ^ (-2 : ℝ)) := by
      intro u hu
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : 0 < u := zero_lt_one.trans hu1
      have hsub : {ω | u < g ω} ⊆ {ω | 2 / α * Real.log u < V ω} := fun ω hω => by
        have hlt2 : Real.log u < (α / 2) * V ω := by
          rw [← Real.log_exp ((α / 2) * V ω)]; exact Real.log_lt_log hu0 hω
        have hmul := mul_lt_mul_of_pos_left hlt2 (div_pos zero_lt_two hα)
        have hcancel : 2 / α * ((α / 2) * V ω) = V ω := by field_simp [hα.ne']
        rwa [hcancel] at hmul
      have ht := (measure_mono hsub).trans
        (htail _ (mul_nonneg (div_nonneg zero_le_two hα.le) (Real.log_nonneg hu1.le)))
      have heq : Real.exp (-α * (2 / α * Real.log u)) = u ^ (-2 : ℝ) := by
        rw [show -α * (2 / α * Real.log u) = Real.log u * (-2 : ℝ) by field_simp [hα.ne'],
          Real.rpow_def_of_pos hu0]
      rwa [heq] at ht
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
      (ae_restrict_of_forall_mem measurableSet_Ioi
        fun u hu => Real.rpow_nonneg (zero_lt_one.trans hu).le _),
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  exact (add_le_add h1 h2).trans_eq one_add_one_eq_two

/-- Explicit 2nd moment bound `∫⁻ V² ≤ 32 / α²` from an exponential tail. -/
private theorem lintegral_sq_le_of_expTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hV_nn : ∀ ω, 0 ≤ V ω) (hV_m : AEMeasurable V P)
    (htail : ∀ a, 0 ≤ a → P {ω | a < V ω} ≤ ENNReal.ofReal (Real.exp (-α * a))) :
    ∫⁻ ω, ENNReal.ofReal (V ω ^ 2) ∂P ≤ ENNReal.ofReal (32 / α ^ 2) := by
  have hpt : ∀ ω, ENNReal.ofReal (V ω ^ 2)
      ≤ ENNReal.ofReal (16 / α ^ 2) * ENNReal.ofReal (Real.exp ((α / 2) * V ω)) := fun ω => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set y : ℝ := (α / 4) * V ω
    have hy0 : 0 ≤ y := mul_nonneg (by positivity) (hV_nn ω)
    have hsq : y ^ 2 ≤ Real.exp ((α / 2) * V ω) := by
      have h1 := pow_le_pow_left₀ hy0 (show y ≤ Real.exp y by linarith [Real.add_one_le_exp y]) 2
      have h2 : Real.exp y ^ 2 = Real.exp ((α / 2) * V ω) := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp only [y]; ring
      rwa [h2] at h1
    rw [show V ω ^ 2 = (16 / α ^ 2) * y ^ 2 by dsimp only [y]; field_simp [hα.ne']; ring]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  calc ∫⁻ ω, ENNReal.ofReal (V ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (16 / α ^ 2) * ENNReal.ofReal (Real.exp ((α / 2) * V ω)) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (16 / α ^ 2) * ∫⁻ ω, ENNReal.ofReal (Real.exp ((α / 2) * V ω)) ∂P :=
        lintegral_const_mul'' _ ((by fun_prop : Measurable fun x : ℝ =>
          ENNReal.ofReal (Real.exp ((α / 2) * x))).comp_aemeasurable hV_m)
    _ ≤ ENNReal.ofReal (16 / α ^ 2) * 2 :=
        mul_le_mul_right (lintegral_exp_half_le_two_of_expTail hα hV_m htail) _
    _ = ENNReal.ofReal (32 / α ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end SharedHelpers

/-! ## Section 1 — Universal Cox-backlog bounds & moments on `UnifiedWorld` -/

section CoxBacklogBounds

/-! ### 1.1 Explicit instantaneous load bounds for all six `UnifiedWorld` Cox processes -/

/-- Exact two-phase instantaneous load identity: for `w ∈ (0, 1)` and positive means `μ₁, μ₂`,
`μ₁ * (w * load / μ) + μ₂ * ((1 - w) * load / μ) = load`. -/
theorem twoPhase_inst_load_eq {w μ₁ μ₂ load : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    let μ := w * μ₁ + (1 - w) * μ₂
    μ₁ * (w * load / μ) + μ₂ * ((1 - w) * load / μ) = load := by
  intro μ
  have hμ : 0 < μ := add_pos (mul_pos hw0 hμ₁) (mul_pos (sub_pos.mpr hw1) hμ₂)
  rw [mul_div_assoc', mul_div_assoc', ← add_div,
    show μ₁ * (w * load) + μ₂ * ((1 - w) * load) = μ * load by dsimp only [μ]; ring,
    mul_div_cancel_left₀ _ hμ.ne']

theorem hostBlockLoad_lt_quarter (θ : HyperPaths H R) (h : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.hostBlockLoad θ h m t k < 1 / 4 := by
  unfold PathSample.hostBlockLoad
  exact (mul_lt_mul_of_pos_left (softmaxLoad_lt_one _ k) (by norm_num)).trans_eq (mul_one _)

theorem hostBlockLoad_sum_lt_quarter (θ : HyperPaths H R) (h : H) (m : ℤ) (t : Time) :
    PathSample.hostBlockLoad θ h m t 0 + PathSample.hostBlockLoad θ h m t 1 < 1 / 4 := by
  unfold PathSample.hostBlockLoad
  have hsum := sum_softmaxLoad_lt_one (a := fun j : Fin 2 =>
    if j = 0 then (-7 + (3 / 2) * PathSample.xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
      + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP θ h 0 t)
    else (-65 / 10 + 2 * PathSample.xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
      + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP θ h 1 t))
  rw [Fin.sum_univ_two] at hsum; linarith

theorem linkBlockLoad_lt_quarter (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.linkBlockLoad θ i j m t k < 1 / 4 := by
  unfold PathSample.linkBlockLoad
  exact (mul_lt_mul_of_pos_left (softmaxLoad_lt_one _ k) (by norm_num)).trans_eq (mul_one _)

theorem linkBlockLoad_sum_lt_quarter (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    PathSample.linkBlockLoad θ i j m t 0 + PathSample.linkBlockLoad θ i j m t 1 < 1 / 4 := by
  unfold PathSample.linkBlockLoad
  have hsum := sum_softmaxLoad_lt_one (a := fun l : Fin 2 =>
    if l = 0 then (-6 + (7 / 5) * PathSample.xiPairNet θ i j
        + (2 / 5) * θ (.linkRegimeParam i j 0 m))
      + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m)) * Real.tanh (PathSample.linkGP θ i j 0 t)
    else (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
      + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m)) * Real.tanh (PathSample.linkGP θ i j 1 t))
  rw [Fin.sum_univ_two] at hsum; linarith

/-- Shared RF channel storm instantaneous load (`< 1 / 4` everywhere). -/
def channelStormLoad (θ : HyperPaths H R) (m : ℤ) (t : Time) : ℝ :=
  (1 / 4) * sigmoid ((-6 + (9 / 5) * PathSample.xiCh θ + (2 / 5) * θ (.chRegimeParam 0 m))
    + sigmoid ((1 / 2) * θ (.chRegimeParam 1 m)) * Real.tanh (PathSample.chGP θ t))

theorem channelStormLoad_pos (θ : HyperPaths H R) (m : ℤ) (t : Time) :
    0 < channelStormLoad θ m t := mul_pos (by norm_num) (sigmoid_pos _)

theorem channelStormLoad_lt_quarter (θ : HyperPaths H R) (m : ℤ) (t : Time) :
    channelStormLoad θ m t < 1 / 4 := by
  unfold channelStormLoad; linarith [sigmoid_lt_one
    ((-6 + (9 / 5) * PathSample.xiCh θ + (2 / 5) * θ (.chRegimeParam 0 m))
      + sigmoid ((1 / 2) * θ (.chRegimeParam 1 m)) * Real.tanh (PathSample.chGP θ t))]

/-- Directed-link storm-gated burst loss instantaneous load (`< 1 / 2` everywhere). -/
def stormLossLoad (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) : ℝ :=
  (1 / 2) * sigmoid ((-11 / 2 + 2 * PathSample.xiPairNet θ i j
      + (2 / 5) * θ (.linkRegimeParam i j 10 m))
    + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 11 m)) * Real.tanh (PathSample.linkGP θ i j 2 t))

theorem stormLossLoad_pos (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    0 < stormLossLoad θ i j m t := mul_pos (by norm_num) (sigmoid_pos _)

theorem stormLossLoad_lt_half (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    stormLossLoad θ i j m t < 1 / 2 := by
  unfold stormLossLoad; linarith [sigmoid_lt_one
    ((-11 / 2 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 10 m))
      + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 11 m))
          * Real.tanh (PathSample.linkGP θ i j 2 t))]

/-- Packaged instantaneous load bounds for all six `UnifiedWorld` Cox episode processes:
`hostPaused`, `mediumStorm`, `linkPaused`, `outage`, `channelStorm` all have load `< 1 / 4`,
and `stormLoss` has load `< 1 / 2` (all strictly sub-critical `< 1`). -/
theorem unified_all_six_cox_loads_lt (θ : HyperPaths H R) (h i j : H) (m : ℤ) (t : Time) :
    PathSample.hostBlockLoad θ h m t 0 < 1 / 4
      ∧ PathSample.hostBlockLoad θ h m t 1 < 1 / 4
      ∧ PathSample.linkBlockLoad θ i j m t 0 < 1 / 4
      ∧ PathSample.linkBlockLoad θ i j m t 1 < 1 / 4
      ∧ channelStormLoad θ m t < 1 / 4
      ∧ stormLossLoad θ i j m t < 1 / 2 :=
  ⟨hostBlockLoad_lt_quarter θ h m t 0, hostBlockLoad_lt_quarter θ h m t 1,
    linkBlockLoad_lt_quarter θ i j m t 0, linkBlockLoad_lt_quarter θ i j m t 1,
    channelStormLoad_lt_quarter θ m t, stormLossLoad_lt_half θ i j m t⟩

/-! ### 1.2 Backlog dominance, finite-window backlog, and rational characterization -/

/-- **Fixed-time pathwise Cox backlog dominance:** strengthens `backlog_le_of_increment_le` so only
increments ending at `t` need to be dominated (`∀ s ≤ t, X t - X s ≤ Y t - Y s`). -/
theorem backlog_le_of_increment_le_at {X Y : Time → ℝ} (hYt : Tame Y) (hYm : Monotone Y) {t : Time}
    (hle : ∀ s ≤ t, X t - X s ≤ Y t - Y s) : backlog X t ≤ backlog Y t :=
  csSup_le ⟨0, t, le_rfl, by simp⟩ fun _ hx => by
    obtain ⟨s, hs, rfl⟩ := hx
    exact (sub_le_sub_right (hle s hs) (t - s)).trans
      (le_csSup (hYt.bddAbove hYm t) ⟨s, hs, rfl⟩)

/-- Finite-window Lindley backlog over `[t - W, t]`. -/
def windowBacklog (X : Time → ℝ) (W t : Time) : ℝ :=
  sSup {x : ℝ | ∃ s, t - W ≤ s ∧ s ≤ t ∧ x = X t - X s - (t - s)}

theorem windowBacklog_nonneg {X : Time → ℝ} (hXm : Monotone X) {W : Time} (hW : 0 ≤ W) (t : Time) :
    0 ≤ windowBacklog X W t :=
  le_csSup ⟨X t - X (t - W), fun _ ⟨_, hlo, _, hx⟩ => by rw [hx]; linarith [hXm hlo]⟩
    ⟨t, by linarith, le_rfl, by simp⟩

/-- Exact rational-supremum identity for `backlog X t` requiring ONLY `Tame X` and `Monotone X`. -/
theorem backlog_eq_iSup_rat {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X) (t : Time) :
    backlog X t = ⨆ q : {q : ℚ // 0 ≤ q}, (X t - X (t - (q : ℚ)) - (q : ℚ)) := by
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  have hbl := isBacklog_backlog hXt hXm t
  have hub : ∀ q : {q : ℚ // 0 ≤ q}, X t - X (t - (q : ℚ)) - (q : ℚ) ≤ backlog X t := fun q => by
    have hq : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
    exact hbl.1 ⟨t - (q : ℚ), by linarith, by ring⟩
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => X t - X (t - (q : ℚ)) - (q : ℚ)) :=
    ⟨backlog X t, by rintro _ ⟨q, rfl⟩; exact hub q⟩
  refine le_antisymm ?_ (ciSup_le hub)
  refine hbl.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + ε by linarith)
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hs).trans hq1.le
  have hle := le_ciSup hbdd ⟨q, hq0⟩
  dsimp only at hle
  linarith [hXm (show t - (q : ℝ) ≤ s by linarith)]

/-- Deterministic window-splitting lemma: for any monotone tame `X` and `W`, a positive backlog
at `t` implies either positive arrival work in `(t - W, t]` or a backlog exceeding `W` at `t - W`.
-/
theorem backlog_pos_imp_work_or_past {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    (t W : Time) (hpos : 0 < backlog X t) :
    0 < X t - X (t - W) ∨ W < backlog X (t - W) := by
  by_contra h
  push Not at h
  obtain ⟨hwork, hpast⟩ := h
  have hle : backlog X t ≤ 0 := (isBacklog_backlog hXt hXm t).2 fun _ ⟨s, hs, hx⟩ => by
    rw [hx]
    rcases le_total (t - W) s with hge | hlt
    · linarith [sub_le_sub_left (hXm hge) (X t)]
    · linarith [(isBacklog_backlog hXt hXm (t - W)).1 ⟨s, hlt, rfl⟩]
  linarith

/-! ### 1.3 `switchedCoxRaw` increment decomposition, independence, measurability, and MGF -/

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

private theorem sum_mean_mul_regimeCumIntensity_le {sw : Time → ℝ} (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {a b ρ : ℝ} (hab : a ≤ b)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a)
        + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b - regimeCumIntensity sw lamSw rate₂ m a))
      ≤ ρ * (b - a) := by
  let S := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b)
  have hterm : ∀ m ∈ S,
      mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a)
        + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b - regimeCumIntensity sw lamSw rate₂ m a)
      = ∫ u in a..b, if regimeIdx sw lamSw u = m
          then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0 := fun m _ => by
    have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
      a b).const_mul (mean₁ m)
    have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
      a b).const_mul (mean₂ m)
    rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) a b,
      regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) a b,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
  have hint_m : ∀ m ∈ S, IntervalIntegrable
      (fun u => if regimeIdx sw lamSw u = m
        then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume a b := fun m _ => by
    have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
      a b).const_mul (mean₁ m)
    have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
      a b).const_mul (mean₂ m)
    exact (hi1.add hi2).congr fun _ _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
  have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw lamSw u = m
      then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume a b := by
    convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
  refine (intervalIntegral.integral_mono_on hab hsum_int intervalIntegrable_const
    fun u hu => ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  have hmem : regimeIdx sw lamSw u ∈ S :=
    Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
  rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
  exact hload _ u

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

/-- Joint measurability of `(ω, t) ↦ backlog (switchedCox ... ω) t` for fixed hyperparameters. -/
theorem measurable_switchedCox_backlog {Ω : Type*} [MeasurableSpace Ω]
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m) :
    Measurable fun p : Ω × Time =>
      backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ p.1 m)) (fun m => pausedPath (cell₂ p.1 m))) p.2 := by
  classical
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hI₁_m : ∀ m, Measurable (regimeCumIntensity sw lamSw rate₁ m) := fun m =>
    (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)).measurable
  have hI₂_m : ∀ m, Measurable (regimeCumIntensity sw lamSw rate₂ m) := fun m =>
    (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)).measurable
  have hraw_m : Measurable fun p : Ω × Time => raw p.1 p.2 := by
    let F : ℤ × (Ω × Time) → ℝ := fun q =>
      ∑ m ∈ Finset.Icc (min 0 q.1) (max 0 q.1),
        (mean₁ m * pausedPath (cell₁ q.2.1 m) (regimeCumIntensity sw lamSw rate₁ m q.2.2)
          + mean₂ m * pausedPath (cell₂ q.2.1 m) (regimeCumIntensity sw lamSw rate₂ m q.2.2))
    have hF : Measurable F := measurable_from_prod_countable_right fun k => by
      show Measurable fun y : Ω × Time => ∑ m ∈ Finset.Icc (min 0 k) (max 0 k),
        (mean₁ m * pausedPath (cell₁ y.1 m) (regimeCumIntensity sw lamSw rate₁ m y.2)
          + mean₂ m * pausedPath (cell₂ y.1 m) (regimeCumIntensity sw lamSw rate₂ m y.2))
      exact Finset.measurable_sum _ fun m _ =>
        (measurable_const.mul (measurable_pausedPath_uncurry.comp
            (((hcell₁_m m).comp measurable_fst).prodMk ((hI₁_m m).comp measurable_snd)))).add
          (measurable_const.mul (measurable_pausedPath_uncurry.comp
            (((hcell₂_m m).comp measurable_fst).prodMk ((hI₂_m m).comp measurable_snd))))
    have hraw_eq : (fun p : Ω × Time => raw p.1 p.2)
        = F ∘ fun p : Ω × Time => (regimeIdx sw lamSw p.2, p) := by
      funext ⟨ω, t⟩; unfold raw switchedCoxRaw F; rfl
    rw [hraw_eq]
    exact hF.comp (((regimeIdx_mono hswm hlam).measurable.comp measurable_snd).prodMk measurable_id)
  have htame_m : MeasurableSet {p : Ω × Time | Tame (raw p.1)} := by
    rw [show {p : Ω × Time | Tame (raw p.1)}
        = ⋃ B : ℕ, ⋂ n : ℕ, {p : Ω × Time | raw p.1 0 - raw p.1 (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} by
      ext p; simp [Tame]]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le
        (((hraw_m.comp (measurable_fst.prodMk measurable_const)).sub
            (hraw_m.comp (measurable_fst.prodMk measurable_const))).sub measurable_const)
        measurable_const
  have hsup_m : Measurable fun p : Ω × Time =>
      ⨆ q : {q : ℚ // 0 ≤ q}, (raw p.1 p.2 - raw p.1 (p.2 - (q : ℚ)) - (q : ℚ)) :=
    Measurable.iSup fun q =>
      (hraw_m.sub (hraw_m.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))).sub
        measurable_const
  have heq : (fun p : Ω × Time =>
        backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ p.1 m)) (fun m => pausedPath (cell₂ p.1 m))) p.2)
      = fun p => if Tame (raw p.1) then
          ⨆ q : {q : ℚ // 0 ≤ q}, (raw p.1 p.2 - raw p.1 (p.2 - (q : ℚ)) - (q : ℚ)) else 0 := by
    funext ⟨ω, t⟩
    by_cases ht : Tame (raw ω)
    · rw [ite_eq_left ht, switchedCox_eq_raw ht (hraw_mono ω), backlog_eq_iSup_rat ht (hraw_mono ω)]
    · rw [ite_eq_right ht]
      have h0 : switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0]
      exact le_antisymm
        (csSup_le ⟨0, t, le_rfl, by simp⟩ fun _ ⟨s, hs, hx⟩ => by rw [hx]; linarith)
        (backlog_nonneg _ _)
  rw [heq]
  exact Measurable.ite htame_m hsup_m measurable_const

private theorem pausedPath_sub_lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {cell : Ω → Cells}
    (hcell : HasLaw cell (cellsLaw 1 unitExp) μΩ) {a b μ M α : ℝ} (hab : a ≤ b)
    (hμ0 : 0 ≤ μ) (hμM : μ ≤ M) (hα : 0 < α) (hαM : α * M < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (μ * (pausedPath (cell ω) b - pausedPath (cell ω) a))))
        ∂μΩ
      ≤ ENNReal.ofReal (Real.exp ((α / (1 - α * M)) * (μ * (b - a)))) := by
  rcases eq_or_lt_of_le hμ0 with rfl | hμpos
  · simp [lintegral_const, measure_univ]
  · have hsub_law : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h1; exact h1.comp hcell
    have hαμ_pos : 0 < α * μ := mul_pos hα hμpos
    have hSub : SubExpLaw unitExp (α * μ) (1 / (1 - α * μ)) :=
      expMeasure_subExp zero_lt_one hαμ_pos
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hμM hα.le) hαM)
    simp_rw [← mul_assoc α μ]
    rw [hsub_law.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (Real.exp (α * μ * x)))
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (α * μ * x))).aemeasurable]
    refine (pauseLaw_lintegral_exp_le (Real.toNNReal (b - a)) hSub).trans ?_
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 : 1 / (1 - α * μ) - 1 = (α * μ) / (1 - α * μ) := by
      have hne : 1 - α * μ ≠ 0 := by nlinarith
      field_simp [hne]; ring
    have h2 : (α * μ) / (1 - α * μ) ≤ (α * μ) / (1 - α * M) :=
      div_le_div_of_nonneg_left hαμ_pos.le (by linarith) (by nlinarith)
    rw [h1, show (α / (1 - α * M)) * (μ * (b - a)) = (b - a) * ((α * μ) / (1 - α * M)) by ring]
    exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab)

/-- **Exponential MGF bound for any `switchedCoxRaw` increment over `[a, b]`:**
`∫⁻ exp (α * (raw b - raw a)) ≤ exp ((α * ρ / (1 - α * M)) * (b - a))`. -/
theorem switchedCoxRaw_sub_lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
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
    {a b M ρ α : ℝ} (hab : a ≤ b) (hα : 0 < α) (hαM : α * M < 1)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α *
        (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) b
          - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) a))) ∂μΩ
      ≤ ENNReal.ofReal (Real.exp ((α * ρ / (1 - α * M)) * (b - a))) := by
  let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b)
  let I₁ : ℤ → Time → ℝ := regimeCumIntensity sw lamSw rate₁
  let I₂ : ℤ → Time → ℝ := regimeCumIntensity sw lamSw rate₂
  let g : (k : Fin 2 × ℤ) → Cells → ℝ≥0∞ := fun k c =>
    if k.1 = 0 then ENNReal.ofReal (Real.exp (α * (mean₁ k.2 *
      (pausedPath c (I₁ k.2 b) - pausedPath c (I₁ k.2 a)))))
    else ENNReal.ofReal (Real.exp (α * (mean₂ k.2 *
      (pausedPath c (I₂ k.2 b) - pausedPath c (I₂ k.2 a)))))
  have hg : ∀ k, Measurable (g k) := fun ⟨ph, m⟩ => by
    fin_cases ph <;> exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.mul
        ((measurable_pausedPath _).sub (measurable_pausedPath _)))).exp)
  let Y : Fin 2 × ℤ → Ω → ℝ≥0∞ := fun k ω =>
    g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
  have hY_aem : ∀ k : Fin 2 × ℤ, AEMeasurable (Y k) μΩ := fun ⟨ph, m⟩ => by
    fin_cases ph
    · exact (hg (0, m)).comp_aemeasurable (hlaw₁ m).aemeasurable
    · exact (hg (1, m)).comp_aemeasurable (hlaw₂ m).aemeasurable
  have hY_ind : iIndepFun Y μΩ := hind.comp g hg
  let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hrew : ∀ ω, ENNReal.ofReal (Real.exp (α *
        (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) b
          - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) a)))
      = ∏ k ∈ K, Y k ω := fun ω => by
    rw [switchedCoxRaw_sub_eq_sum hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hab Finset.Subset.rfl,
      Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      Finset.prod_product, Fin.prod_univ_two, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Y, g, I₁, I₂, ↓reduceIte, h10, mul_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hrew]
  rw [lintegral_finset_prod_of_iIndepFun hY_aem hY_ind K, Finset.prod_product, Fin.prod_univ_two,
    ← Finset.prod_mul_distrib]
  have hfac : ∀ m ∈ S, (∫⁻ ω, Y (0, m) ω ∂μΩ) * (∫⁻ ω, Y (1, m) ω ∂μΩ)
      ≤ ENNReal.ofReal (Real.exp ((α / (1 - α * M)) *
          (mean₁ m * (I₁ m b - I₁ m a) + mean₂ m * (I₂ m b - I₂ m a)))) := fun m hm => by
    have h0 := pausedPath_sub_lintegral_exp_le (hlaw₁ m)
      (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hab)
      (hm₁ m) (hmean_le m hm).1 hα hαM
    have h1 := pausedPath_sub_lintegral_exp_le (hlaw₂ m)
      (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hab)
      (hm₂ m) (hmean_le m hm).2 hα hαM
    simp only [Y, g, ↓reduceIte, h10]
    refine (mul_le_mul' h0 h1).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  refine (Finset.prod_le_prod hfac).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [show α * ρ / (1 - α * M) * (b - a) = (α / (1 - α * M)) * (ρ * (b - a)) by ring]
  exact mul_le_mul_of_nonneg_left
    (sum_mean_mul_regimeCumIntensity_le hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hab hload)
    (div_nonneg hα.le (by linarith))

private theorem switchedCoxRaw_sub_supermartingale {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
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
    {a b M ρ α : ℝ} (hab : a ≤ b) (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α *
        ((switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) b
          - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) a)
          - (b - a)))) ∂μΩ ≤ 1 := by
  have hrew : ∀ ω, ENNReal.ofReal (Real.exp (α *
        ((switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) b
          - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
            (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) a)
          - (b - a))))
      = ENNReal.ofReal (Real.exp (-(α * (b - a)))) * ENNReal.ofReal (Real.exp (α *
          (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
              (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) b
            - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
              (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) a))) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [hrew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (switchedCoxRaw_sub_lintegral_exp_le hsw0 hswm hlam hcont₁ hcont₂
    hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ hab hα hαM hmean_le hload) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
  have hdiv : α * ρ / (1 - α * M) ≤ α := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  nlinarith [sub_nonneg.mpr hab]

/-! ### 1.4 Cramér–Lundberg tail, occupancy, and finite 1st/2nd moment bounds for `switchedCox` -/

private theorem finset_doob_tail_of_supermartingale {Ω : Type*} [MeasurableSpace Ω]
    {μΩ : Measure Ω} [IsProbabilityMeasure μΩ] {X : Ω → Time → ℝ} {t α B : ℝ} (hα : 0 < α)
    (hind : HasIndepIncrements (fun u ω => X ω u) μΩ)
    (hX_aem : ∀ u, AEMeasurable (fun ω => X ω u) μΩ)
    {F : Finset ℝ} (h0F : (0 : ℝ) ∈ F) (hnnF : ∀ u ∈ F, 0 ≤ u)
    (hsup : ∀ a b, a ≤ b → b ≤ t → (∃ u ∈ F, t - u ≤ a) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (α * ((X ω b - X ω a) - (b - a)))) ∂μΩ ≤ 1) :
    μΩ {ω | ∃ u ∈ F, B < X ω t - X ω (t - u) - u} ≤ ENNReal.ofReal (Real.exp (-α * B)) := by
  set N : ℕ := F.card - 1
  have hcard : F.card = N + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0F⟩)).symm
  let emb : Fin (N + 1) ↪o ℝ := F.orderEmbOfFin hcard
  have hemb0 : emb 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact h0F
    obtain ⟨i₀, hi₀⟩ := h0_mem
    linarith [emb.monotone (Fin.zero_le i₀), hnnF (emb 0) (Finset.orderEmbOfFin_mem F hcard 0)]
  let τ : Fin (N + 1) → ℝ := fun i => t - emb i.rev
  have hτ_mono : Monotone τ := fun i j hij => by
    dsimp only [τ]; linarith [emb.monotone (Fin.rev_le_rev.mpr hij)]
  let Δ : Fin N → Ω → ℝ := fun j ω =>
    (X ω (t - emb j.castSucc) - X ω (t - emb j.succ)) - (emb j.succ - emb j.castSucc)
  have hΔ_eq : ∀ j : Fin N, ∀ ω,
      Δ j ω = (X ω (τ j.rev.succ) - X ω (τ j.rev.castSucc))
        - (emb j.succ - emb j.castSucc) := fun j ω => by
    have h1 : j.rev.succ.rev = j.castSucc := by ext; simp; omega
    have h2 : j.rev.castSucc.rev = j.succ := by ext; simp; omega
    simp only [Δ, τ, h1, h2]
  let Y : Fin N → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (Real.exp (α * Δ j ω))
  have hY_ind : iIndepFun Y μΩ :=
    ((((hind N τ hτ_mono).precomp Fin.rev_injective).comp
      (fun j x => x - (emb j.succ - emb j.castSucc))
      (fun _ => measurable_id.sub measurable_const)).congr fun j =>
        Eventually.of_forall fun ω => (hΔ_eq j ω).symm).comp
      (fun _ x => ENNReal.ofReal (Real.exp (α * x))) (fun _ => by fun_prop)
  have hY_meas : ∀ j : Fin N, AEMeasurable (Y j) μΩ := fun j =>
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (α * x))).comp_aemeasurable
      (((hX_aem _).sub (hX_aem _)).sub_const _)
  have hY_mean : ∀ j : Fin N, ∫⁻ ω, Y j ω ∂μΩ ≤ 1 := fun j => by
    have hs := hsup (t - emb j.succ) (t - emb j.castSucc)
      (by linarith [emb.monotone (Fin.castSucc_le_succ j)])
      (by linarith [hnnF (emb j.castSucc) (Finset.orderEmbOfFin_mem F hcard j.castSucc)])
      ⟨emb j.succ, Finset.orderEmbOfFin_mem F hcard j.succ, le_rfl⟩
    convert hs using 2
    funext ω; dsimp only [Y, Δ]; congr 3; ring
  have hprod : ∀ (k : ℕ) (hk : k ≤ N) (ω : Ω),
      ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), Y j ω
        = ENNReal.ofReal (Real.exp (α * (X ω t - X ω (t - emb ⟨k, Nat.lt_succ_of_le hk⟩)
            - emb ⟨k, Nat.lt_succ_of_le hk⟩))) := by
    intro k hk ω
    induction k with
    | zero => simp [hemb0]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      have hfilt : Finset.univ.filter (fun j : Fin N => j.val < k + 1)
          = insert ⟨k, hkN⟩ (Finset.univ.filter (fun j : Fin N => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp), ih (Nat.le_of_succ_le hk)]
      dsimp only [Y, Δ]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      change α * ((X ω (t - emb ⟨k, _⟩) - X ω (t - emb ⟨k + 1, _⟩))
        - (emb ⟨k + 1, _⟩ - emb ⟨k, _⟩)) + _ = _
      ring
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (α * B))
  have hsub : {ω | ∃ u ∈ F, B < X ω t - X ω (t - u) - u}
      ⊆ {ω | ∃ k : ℕ, ∃ _ : k ≤ N,
          a < ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), Y j ω} := by
    rintro ω ⟨u, huF, hlt⟩
    have hu_mem : u ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact huF
    obtain ⟨i, rfl⟩ := hu_mem
    refine ⟨i.val, Nat.le_of_lt_succ i.isLt, ?_⟩
    rw [hprod i.val (Nat.le_of_lt_succ i.isLt) ω]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hα))
  exact ((measure_mono hsub).trans (doob_max_prod_le hY_ind hY_meas hY_mean
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top)).trans_eq
    (by rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul])

/-- **Universal Cramér–Lundberg backlog tail bound (`unified_cox_backlog_tail_le`):**
`μΩ {ω | a < backlog (switchedCox ...) t} ≤ ENNReal.ofReal (Real.exp (-α * a))` for all `a ≥ 0`.
-/
theorem unified_cox_backlog_tail_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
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
    {t M ρ α a : ℝ} (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ) (ha : 0 ≤ a)
    (hmean_le : ∀ m ≤ regimeIdx sw lamSw t, mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    μΩ {ω | a < backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)) := by
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hraw_ind : HasIndepIncrements (fun u ω => raw ω u) μΩ :=
    switchedCoxRaw_hasIndepIncrements hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hind hlaw₁ hlaw₂
  have hraw_aem : ∀ u : Time, AEMeasurable (fun ω => raw ω u) μΩ := fun u =>
    Finset.aemeasurable_fun_sum _ fun m _ =>
      (((measurable_pausedPath _).const_mul (mean₁ m)).comp_aemeasurable (hlaw₁ m).aemeasurable).add
        (((measurable_pausedPath _).const_mul (mean₂ m)).comp_aemeasurable (hlaw₂ m).aemeasurable)
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {q : ℚ // 0 ≤ q}
  let F : ℕ → Finset ℝ := fun n =>
    insert (0 : ℝ) ((Finset.range (n + 1)).image fun i => ((e i : ℚ) : ℝ))
  let E : ℕ → Set Ω := fun n => {ω | ∃ u ∈ F n, a < raw ω t - raw ω (t - u) - u}
  have hE_mono : Monotone E := fun m n hmn ω ⟨u, hu, hlt⟩ =>
    ⟨u, Finset.insert_subset_insert _ (Finset.image_subset_image
      (Finset.range_mono (Nat.add_le_add_right hmn 1))) hu, hlt⟩
  have hcover : {ω | a < backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) t}
      ⊆ ⋃ n : ℕ, E n := fun ω hlt => by
    by_cases htame : Tame (raw ω)
    · have hsw : switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) = raw ω :=
        switchedCox_eq_raw htame (hraw_mono ω)
      change a < backlog _ t at hlt
      rw [hsw, backlog_eq_iSup_rat htame (hraw_mono ω)] at hlt
      have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
          raw ω t - raw ω (t - (q : ℚ)) - (q : ℚ)) := by
        by_contra hnot; rw [Real.iSup_of_not_bddAbove hnot] at hlt; linarith
      obtain ⟨q, hq⟩ := (lt_ciSup_iff hbdd).mp hlt
      obtain ⟨n, hn⟩ := he q
      exact Set.mem_iUnion.mpr ⟨n, ((q : ℚ) : ℝ), Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), by rw [hn]⟩), hq⟩
    · have h0 : switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right fun h => htame h.1
      change a < backlog _ t at hlt; rw [h0] at hlt
      have hbl0 : backlog (fun _ : Time => (0 : ℝ)) t ≤ 0 :=
        csSup_le ⟨0, t, le_rfl, by simp⟩ fun _ ⟨s, hs, hx⟩ => by rw [hx]; linarith
      linarith
  refine ((measure_mono hcover).trans_eq hE_mono.measure_iUnion).trans (iSup_le fun n => ?_)
  refine finset_doob_tail_of_supermartingale hα hraw_ind hraw_aem (Finset.mem_insert_self 0 _)
    (fun u hu => ?_) (fun u₁ u₂ hu₁₂ hu₂t _ =>
      switchedCoxRaw_sub_supermartingale hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        hm₁ hm₂ hind hlaw₁ hlaw₂ hu₁₂ hα hαM hstab
        (fun m hm => hmean_le m ((Finset.mem_Icc.mp hm).2.trans (regimeIdx_mono hswm hlam hu₂t)))
        hload)
  rcases Finset.mem_insert.mp hu with rfl | himg
  · exact le_rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp himg; exact_mod_cast (e i).2

/-- **Unconditional finite-window Cramér–Lundberg tail bound
(`unified_cox_windowBacklog_tail_le`):**
requires **zero** past-boundedness hypothesis on `θ` — uses only the finitely many regimes active
on `[t - W, t]`. -/
theorem unified_cox_windowBacklog_tail_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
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
    {t W M ρ α a : ℝ} (hW : 0 ≤ W) (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (ha : 0 ≤ a)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t - W)) (regimeIdx sw lamSw t),
      mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    μΩ {ω | a < windowBacklog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) W t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)) := by
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hraw_ind : HasIndepIncrements (fun u ω => raw ω u) μΩ :=
    switchedCoxRaw_hasIndepIncrements hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hind hlaw₁ hlaw₂
  have hraw_aem : ∀ u : Time, AEMeasurable (fun ω => raw ω u) μΩ := fun u =>
    Finset.aemeasurable_fun_sum _ fun m _ =>
      (((measurable_pausedPath _).const_mul (mean₁ m)).comp_aemeasurable (hlaw₁ m).aemeasurable).add
        (((measurable_pausedPath _).const_mul (mean₂ m)).comp_aemeasurable (hlaw₂ m).aemeasurable)
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {q : ℚ // 0 ≤ q}
  let F : ℕ → Finset ℝ := fun n =>
    insert (0 : ℝ) (insert W ((Finset.range (n + 1)).image fun i => min W ((e i : ℚ) : ℝ)))
  let E : ℕ → Set Ω := fun n => {ω | ∃ u ∈ F n, a < raw ω t - raw ω (t - u) - u}
  have hE_mono : Monotone E := fun m n hmn ω ⟨u, hu, hlt⟩ =>
    ⟨u, Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image
      (Finset.range_mono (Nat.add_le_add_right hmn 1)))) hu, hlt⟩
  have hcover : {ω | a < windowBacklog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) W t}
      ⊆ ⋃ n : ℕ, E n := fun ω hlt => by
    by_cases htame : Tame (raw ω)
    · have hsw : switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) = raw ω :=
        switchedCox_eq_raw htame (hraw_mono ω)
      change a < windowBacklog _ W t at hlt; rw [hsw] at hlt
      have hwb_bdd : BddAbove {x : ℝ | ∃ s, t - W ≤ s ∧ s ≤ t
          ∧ x = raw ω t - raw ω s - (t - s)} :=
        ⟨raw ω t - raw ω (t - W), fun _ ⟨_, hlo', _, hx⟩ => by rw [hx]; linarith [hraw_mono ω hlo']⟩
      obtain ⟨_, ⟨s, hlo, hhi, rfl⟩, hs_lt⟩ :=
        (lt_csSup_iff hwb_bdd ⟨0, t, by linarith, le_rfl, by simp⟩).mp hlt
      rcases eq_or_lt_of_le hlo with rfl | hlo_lt
      · exact Set.mem_iUnion.mpr ⟨0, W, Finset.mem_insert_of_mem (Finset.mem_insert_self W _),
          by simpa using hs_lt⟩
      · set δ := (raw ω t - raw ω s - (t - s)) - a
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < min W (t - s + δ) by
          exact lt_min (by linarith) (by linarith))
        have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hhi).trans hq1.le
        obtain ⟨n, hn⟩ := he ⟨q, hq0⟩
        refine Set.mem_iUnion.mpr ⟨n, min W ((q : ℚ) : ℝ),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), by rw [hn]⟩)), ?_⟩
        rw [min_eq_right (hq2.le.trans (min_le_left _ _))]
        linarith [hraw_mono ω (show t - (q : ℝ) ≤ s by linarith),
          lt_of_lt_of_le hq2 (min_le_right W (t - s + δ))]
    · have h0 : switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right fun h => htame h.1
      change a < windowBacklog _ W t at hlt; rw [h0] at hlt
      have hwb0 : windowBacklog (fun _ : Time => (0 : ℝ)) W t ≤ 0 :=
        csSup_le ⟨0, t, by linarith, le_rfl, by simp⟩ fun _ ⟨_, _, hhi, hx⟩ => by rw [hx]; linarith
      linarith
  refine ((measure_mono hcover).trans_eq hE_mono.measure_iUnion).trans (iSup_le fun n => ?_)
  have hF_le : ∀ u ∈ F n, 0 ≤ u ∧ u ≤ W := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact ⟨le_rfl, hW⟩
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact ⟨hW, le_rfl⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu2
        exact ⟨le_min hW (by exact_mod_cast (e i).2), min_le_left _ _⟩
  refine finset_doob_tail_of_supermartingale hα hraw_ind hraw_aem (Finset.mem_insert_self 0 _)
    (fun u hu => (hF_le u hu).1) (fun u₁ u₂ hu₁₂ hu₂t ⟨u, huF, hu_le⟩ =>
      switchedCoxRaw_sub_supermartingale hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        hm₁ hm₂ hind hlaw₁ hlaw₂ hu₁₂ hα hαM hstab (fun m hm => hmean_le m (Finset.mem_Icc.mpr
          ⟨(regimeIdx_mono hswm hlam (by linarith [(hF_le u huF).2, hu_le])).trans
              (Finset.mem_Icc.mp hm).1,
            (Finset.mem_Icc.mp hm).2.trans (regimeIdx_mono hswm hlam hu₂t)⟩)) hload)

/-- **Multi-regime positive-backlog occupancy bound (`unified_cox_backlog_pos_le`):**
for any `W ≥ 0`, `μΩ {0 < backlog (switchedCox ...) t}` is bounded by `1 - exp (-Λ) + exp (-α * W)`
where `Λ` is the total expected jump count over `(t - W, t]`. -/
theorem unified_cox_backlog_pos_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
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
    {t W M ρ α : ℝ} (hW : 0 ≤ W) (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (hmean_le : ∀ m ≤ regimeIdx sw lamSw t, mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    let S := Finset.Icc (regimeIdx sw lamSw (t - W)) (regimeIdx sw lamSw t)
    let Λ := ∑ m ∈ S,
      ((regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m (t - W))
        + (regimeCumIntensity sw lamSw rate₂ m t - regimeCumIntensity sw lamSw rate₂ m (t - W)))
    μΩ {ω | 0 < backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) t}
      ≤ ENNReal.ofReal (1 - Real.exp (-Λ)) + ENNReal.ofReal (Real.exp (-α * W)) := by
  intro S Λ
  let X : Ω → Time → ℝ := fun ω =>
    switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hsub : {ω | 0 < backlog (X ω) t}
      ⊆ {ω | 0 < raw ω t - raw ω (t - W)} ∪ {ω | W < backlog (X ω) (t - W)} := fun ω hω => by
    rcases backlog_pos_imp_work_or_past (switchedCox_tame ..) (switchedCox_monotone ..) t W hω
      with hwork | hpast
    · left; change 0 < raw ω t - raw ω (t - W)
      change 0 < X ω t - X ω (t - W) at hwork
      by_cases htame : Tame (raw ω)
      · have hX : X ω = raw ω := switchedCox_eq_raw htame (switchedCoxRaw_monotone hsw0 hswm hlam
          hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂ (fun _ => pausedPath_zero _)
          (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
          (fun _ => pausedPath_monotone _))
        rwa [← hX]
      · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => htame h.1
        rw [h0] at hwork; linarith
    · exact Or.inr hpast
  have hpast_le : μΩ {ω | W < backlog (X ω) (t - W)} ≤ ENNReal.ofReal (Real.exp (-α * W)) :=
    unified_cox_backlog_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      hind hlaw₁ hlaw₂ hα hαM hstab hW
      (fun m hm => hmean_le m (hm.trans (regimeIdx_mono hswm hlam (by linarith)))) hload
  have hwork_le : μΩ {ω | 0 < raw ω t - raw ω (t - W)} ≤ ENNReal.ofReal (1 - Real.exp (-Λ)) := by
    let I₁ := regimeCumIntensity sw lamSw rate₁
    let I₂ := regimeCumIntensity sw lamSw rate₂
    let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
    let A : Fin 2 × ℤ → Set Cells := fun k =>
      if k.1 = 0 then {c : Cells | pausedPath c (I₁ k.2 t) - pausedPath c (I₁ k.2 (t - W)) = 0}
      else {c : Cells | pausedPath c (I₂ k.2 t) - pausedPath c (I₂ k.2 (t - W)) = 0}
    have hA_m : ∀ k : Fin 2 × ℤ, MeasurableSet (A k) := fun ⟨ph, m⟩ => by
      fin_cases ph <;> exact (measurableSet_singleton 0).preimage
        ((measurable_pausedPath _).sub (measurable_pausedPath _))
    let Z : Set Ω := ⋂ k ∈ K, (fun ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) ⁻¹' A k
    have hZ_nm : NullMeasurableSet Z μΩ :=
      NullMeasurableSet.biInter K.countable_toSet fun ⟨ph, m⟩ _ => by
        fin_cases ph
        · exact (hlaw₁ m).aemeasurable.nullMeasurable (hA_m (0, m))
        · exact (hlaw₂ m).aemeasurable.nullMeasurable (hA_m (1, m))
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hsub_compl : {ω | 0 < raw ω t - raw ω (t - W)} ⊆ Zᶜ := fun ω hpos hmem => by
      have h0 : raw ω t - raw ω (t - W) = 0 := by
        dsimp only [raw]
        rw [switchedCoxRaw_sub_eq_sum hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
          (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) (by linarith) Finset.Subset.rfl]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm0 := (Set.mem_iInter₂.mp hmem) (0, m)
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)
        have hm1 := (Set.mem_iInter₂.mp hmem) (1, m)
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [Set.mem_preimage, A, ↓reduceIte, h10, Set.mem_ofPred_eq] at hm0 hm1
        rw [hm0, hm1]; ring
      linarith [show 0 < raw ω t - raw ω (t - W) from hpos]
    have hexp_zero : ∀ c : ℝ≥0, ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c unitExp {0} :=
      fun c => by
        rw [pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
        refine (le_of_eq ?_).trans
          (le_tsum (fun n : ℕ => (poissonMeasure c {n} • sumLaw unitExp n) {0}) (0 : ℕ))
        rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, mul_one, sumLaw,
          Measure.dirac_apply' _ (measurableSet_singleton 0),
          Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply, mul_one]
    have hcell_ge : ∀ {cell : Ω → Cells} (hcell : HasLaw cell (cellsLaw 1 unitExp) μΩ)
        {a b : ℝ} (hab : a ≤ b),
        ENNReal.ofReal (Real.exp (-(b - a)))
          ≤ μΩ {ω | pausedPath (cell ω) b - pausedPath (cell ω) a = 0} := by
      intro cell hcell a b hab
      have hL : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
          (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
        have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
        rw [NNReal.coe_one, one_mul] at h; exact h.comp hcell
      change _ ≤ μΩ ((fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) ⁻¹' {0})
      rw [← Measure.map_apply_of_aemeasurable hL.aemeasurable (measurableSet_singleton 0),
        hL.map_eq]
      simpa [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using hexp_zero (Real.toNNReal (b - a))
    have hZ_ge : ENNReal.ofReal (Real.exp (-Λ)) ≤ μΩ Z := by
      rw [hind.measure_inter_preimage_eq_mul K fun k _ => hA_m k,
        Finset.prod_product, Fin.prod_univ_two, ← Finset.prod_mul_distrib,
        show ENNReal.ofReal (Real.exp (-Λ)) = ∏ m ∈ S, ENNReal.ofReal
          (Real.exp (-((I₁ m t - I₁ m (t - W)) + (I₂ m t - I₂ m (t - W))))) by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
              Finset.sum_neg_distrib]]
      refine Finset.prod_le_prod fun m _ => ?_
      have h1 : ENNReal.ofReal (Real.exp (-(I₁ m t - I₁ m (t - W))))
          ≤ μΩ ((fun ω => cell₁ ω m) ⁻¹' A (0, m)) := by
        simpa [A, I₁] using hcell_ge (hlaw₁ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) (a := t - W) (b := t)
            (by linarith))
      have h2 : ENNReal.ofReal (Real.exp (-(I₂ m t - I₂ m (t - W))))
          ≤ μΩ ((fun ω => cell₂ ω m) ⁻¹' A (1, m)) := by
        simpa [A, I₂, h10] using hcell_ge (hlaw₂ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) (a := t - W) (b := t)
            (by linarith))
      simp only [↓reduceIte, h10]
      refine (le_of_eq ?_).trans (mul_le_mul' h1 h2)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    calc μΩ {ω | 0 < raw ω t - raw ω (t - W)}
        ≤ μΩ Zᶜ := measure_mono hsub_compl
      _ = 1 - μΩ Z := prob_compl_eq_one_sub₀ hZ_nm
      _ ≤ 1 - ENNReal.ofReal (Real.exp (-Λ)) := tsub_le_tsub_left hZ_ge 1
      _ = ENNReal.ofReal (1 - Real.exp (-Λ)) := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hwork_le hpast_le)

/-- **Homogeneous-domination occupancy & tail bound (`unified_cox_backlog_pos_le_of_dom`):**
whenever a path `X` is increment-dominated at `t` by a strictly Cramér-stable homogeneous
`EpisodeProcess` `Y`, `P {0 < backlog X t}` is bounded by `Y`'s exact load `rate * E[L]` and
`P {a < backlog X t} ≤ exp (-θ₀ * a)` for every `a ≥ 0`. -/
theorem unified_cox_backlog_pos_le_of_dom {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    {X Y : Ω → Time → ℝ} {rate θ₀ M₀ : ℝ} {μ : Measure ℝ}
    (hY : EpisodeProcess rate μ Y μΩ) (hμ : SubExpLaw μ θ₀ M₀)
    (hstab : rate * (M₀ - 1) < θ₀) {t : Time}
    (hdom : ∀ ω, ∀ s ≤ t, X ω t - X ω s ≤ Y ω t - Y ω s) :
    μΩ {ω | 0 < backlog (X ω) t} ≤ ENNReal.ofReal rate * ∫⁻ y, ENNReal.ofReal y ∂μ
      ∧ ∀ a, 0 ≤ a → μΩ {ω | a < backlog (X ω) t} ≤ ENNReal.ofReal (Real.exp (-θ₀ * a)) := by
  have hae_tame : ∀ᵐ ω ∂μΩ, Tame (Y ω) := ae_tame_of_subExp hY hμ hstab
  have hle_ae : ∀ᵐ ω ∂μΩ, backlog (X ω) t ≤ backlogM (Y ω) t := by
    filter_upwards [hae_tame] with ω hYt
    have h1 := backlog_le_of_increment_le_at hYt (hY.monotone ω) (hdom ω)
    have h2 := backlogM_eq (hY.monotone ω) (hY.rightContinuous ω)
      (isBacklog_backlog hYt (hY.monotone ω) t)
    linarith
  have hmeas_le : ∀ a : ℝ, μΩ {ω | a < backlog (X ω) t} ≤ μΩ {ω | a < backlogM (Y ω) t} := fun a =>
    measure_mono_ae (hle_ae.mono fun ω hω hlt => lt_of_lt_of_le hlt hω)
  exact ⟨(hmeas_le 0).trans (measure_backlogM_pos_le_load hY hμ hstab.le t),
    fun a ha => (hmeas_le a).trans (measure_backlogM_gt_le_of_subExp hY hμ hstab.le t ha)⟩

/-- **Explicit 1st-moment bound on `backlog (switchedCox ...)`
(`unified_cox_backlog_lintegral_le`):**
`∫⁻ ω, ENNReal.ofReal (backlog (switchedCox ...) t) ∂μΩ ≤ ENNReal.ofReal (1 / α)`. -/
theorem unified_cox_backlog_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t M ρ α : ℝ} (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (hmean_le : ∀ m ≤ regimeIdx sw lamSw t, mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∫⁻ ω, ENNReal.ofReal (backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) t) ∂μΩ
      ≤ ENNReal.ofReal (1 / α) :=
  lintegral_le_of_expTail hα (fun _ => backlog_nonneg _ _)
    ((measurable_switchedCox_backlog hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hcell₁_m hcell₂_m).comp (measurable_id.prodMk measurable_const)).aemeasurable
    fun _ ha => unified_cox_backlog_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hind hlaw₁ hlaw₂ hα hαM hstab ha hmean_le hload

/-- **Explicit finite 2nd-moment bound on `backlog (switchedCox ...)`
(`unified_cox_backlog_sq_lintegral_lt_top`):**
`∫⁻ ω, ENNReal.ofReal ((backlog (switchedCox ...) t) ^ 2) ∂μΩ ≤ ENNReal.ofReal (32 / α ^ 2) < ⊤`. -/
theorem unified_cox_backlog_sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t M ρ α : ℝ} (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (hmean_le : ∀ m ≤ regimeIdx sw lamSw t, mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∫⁻ ω, ENNReal.ofReal ((backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) t) ^ 2) ∂μΩ
      ≤ ENNReal.ofReal (32 / α ^ 2) :=
  lintegral_sq_le_of_expTail hα (fun _ => backlog_nonneg _ _)
    ((measurable_switchedCox_backlog hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hcell₁_m hcell₂_m).comp (measurable_id.prodMk measurable_const)).aemeasurable
    fun _ ha => unified_cox_backlog_tail_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hm₁ hm₂ hind hlaw₁ hlaw₂ hα hαM hstab ha hmean_le hload

theorem unified_cox_backlog_sq_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {t M ρ α : ℝ} (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (hmean_le : ∀ m ≤ regimeIdx sw lamSw t, mean₁ m ≤ M ∧ mean₂ m ≤ M)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∫⁻ ω, ENNReal.ofReal ((backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))) t) ^ 2) ∂μΩ < ⊤ :=
  lt_of_le_of_lt (unified_cox_backlog_sq_lintegral_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
    hbdd₁ hbdd₂ hm₁ hm₂ hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hα hαM hstab hmean_le hload)
    ENNReal.ofReal_lt_top

/-! ### 1.5 Unconditional finite-window Cox work 1st & 2nd moments for ANY `θ` -/

private theorem pausedPath_sub_moments {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {cell : Ω → Cells} (hcell : HasLaw cell (cellsLaw 1 unitExp) μΩ)
    {a b μ : ℝ} (hab : a ≤ b) :
    let V : Ω → ℝ := fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)
    MemLp V 2 μΩ ∧ (∫ ω, V ω ∂μΩ = μ * (b - a)) ∧ Var[V; μΩ] = 2 * μ ^ 2 * (b - a) := by
  intro V
  have hsub_law : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
      (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
    have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
    rw [NNReal.coe_one, one_mul] at h; exact h.comp hcell
  have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2 μΩ := by
    have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
    rw [← hsub_law.map_eq] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable hsub_law.aemeasurable).mp h
  have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = b - a := by
    have h := hsub_law.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    dsimp only [Function.comp_apply] at h
    rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  have hvar0 : Var[fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a; μΩ] = 2 * (b - a) := by
    rw [← variance_id_map hsub_law.aemeasurable, hsub_law.map_eq]
    show Var[fun x : ℝ => x; pauseLaw (Real.toNNReal (b - a)) unitExp] = 2 * (b - a)
    rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  refine ⟨hmem0.const_mul μ, ?_, ?_⟩
  · show ∫ ω, μ * (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = μ * (b - a)
    rw [integral_const_mul, hint0]
  · show Var[fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a); μΩ] = _
    rw [variance_const_mul, hvar0]; ring

/-- **Unconditional finite-window Cox work 1st & 2nd moments (`unified_cox_work_moments_le`):**
holds for **every** `θ` (zero past-boundedness hypothesis!), bounding `E[X t - X s] ≤ ρ * (t - s)`
and `E[(X t - X s)²] ≤ (ρ * (t - s))² + 2 * M_win * ρ * (t - s)`. -/
theorem unified_cox_work_moments_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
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
    {s t ρ M_win : ℝ} (hst : s ≤ t)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      mean₁ m ≤ M_win ∧ mean₂ m ≤ M_win)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    (∫⁻ ω, ENNReal.ofReal (X ω t - X ω s) ∂μΩ ≤ ENNReal.ofReal (ρ * (t - s)))
      ∧ (∫⁻ ω, ENNReal.ofReal ((X ω t - X ω s) ^ 2) ∂μΩ
          ≤ ENNReal.ofReal ((ρ * (t - s)) ^ 2 + 2 * M_win * ρ * (t - s))) := by
  intro X
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le_raw : ∀ ω, 0 ≤ X ω t - X ω s ∧ X ω t - X ω s ≤ raw ω t - raw ω s := fun ω => by
    refine ⟨sub_nonneg.mpr ((switchedCox_monotone ..) hst), ?_⟩
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hst)
  let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
  let I₁ : ℤ → ℝ := fun m =>
    regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s
  let I₂ : ℤ → ℝ := fun m =>
    regimeCumIntensity sw lamSw rate₂ m t - regimeCumIntensity sw lamSw rate₂ m s
  have hI₁_nn : ∀ m, 0 ≤ I₁ m := fun m =>
    sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst)
  have hI₂_nn : ∀ m, 0 ≤ I₂ m := fun m =>
    sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)
  let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
  let g : (k : Fin 2 × ℤ) → Cells → ℝ := fun k c =>
    if k.1 = 0 then mean₁ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 t)
      - pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 s))
    else mean₂ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 t)
      - pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 s))
  let Z : Fin 2 × ℤ → Ω → ℝ := fun k ω => g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hraw_eq : ∀ ω, raw ω t - raw ω s = ∑ k ∈ K, Z k ω := fun ω => by
    dsimp only [raw]
    rw [switchedCoxRaw_sub_eq_sum hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl,
      Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [Z, g, ↓reduceIte, h10]
  have hZ_mom : ∀ k : Fin 2 × ℤ, MemLp (Z k) 2 μΩ
      ∧ (∫ ω, Z k ω ∂μΩ = if k.1 = 0 then mean₁ k.2 * I₁ k.2 else mean₂ k.2 * I₂ k.2)
      ∧ Var[Z k; μΩ] = if k.1 = 0 then 2 * mean₁ k.2 ^ 2 * I₁ k.2
          else 2 * mean₂ k.2 ^ 2 * I₂ k.2 := fun ⟨ph, m⟩ => by
    fin_cases ph
    · simpa [Z, g, I₁] using pausedPath_sub_moments (hlaw₁ m)
        (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst) (μ := mean₁ m)
    · simpa [Z, g, I₂] using pausedPath_sub_moments (hlaw₂ m)
        (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst) (μ := mean₂ m)
  have hZ_ind : iIndepFun Z μΩ := hind.comp g fun ⟨ph, _⟩ => by
    fin_cases ph <;>
      exact measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
  let Y : Ω → ℝ := ∑ k ∈ K, Z k
  have hY_L2 : MemLp Y 2 μΩ := memLp_finsetSum' K fun k _ => (hZ_mom k).1
  have hsum_le : ∑ m ∈ S, (mean₁ m * I₁ m + mean₂ m * I₂ m) ≤ ρ * (t - s) :=
    sum_mean_mul_regimeCumIntensity_le hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hst hload
  have hY_mean_eq : ∫ ω, Y ω ∂μΩ = ∑ m ∈ S, (mean₁ m * I₁ m + mean₂ m * I₂ m) := by
    simp_rw [Y, Finset.sum_apply]
    rw [integral_finsetSum K fun k _ => (hZ_mom k).1.integrable one_le_two,
      Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by
      have h0 := (hZ_mom (0, m)).2.1; have h1 := (hZ_mom (1, m)).2.1
      simp only [↓reduceIte, h10] at h0 h1; rw [h0, h1]
  have hY_mean_nn : 0 ≤ ∫ ω, Y ω ∂μΩ := hY_mean_eq ▸ Finset.sum_nonneg fun m _ =>
    add_nonneg (mul_nonneg (hm₁ m) (hI₁_nn m)) (mul_nonneg (hm₂ m) (hI₂_nn m))
  have hY_var_le : Var[Y; μΩ] ≤ 2 * M_win * ρ * (t - s) := by
    rw [IndepFun.variance_sum (s := K) (fun k _ => (hZ_mom k).1)
      (fun k _ k' _ hne => hZ_ind.indepFun hne), Finset.sum_product, Fin.sum_univ_two,
      ← Finset.sum_add_distrib]
    have hstep : ∑ m ∈ S, (Var[Z (0, m); μΩ] + Var[Z (1, m); μΩ])
        ≤ (2 * M_win) * ∑ m ∈ S, (mean₁ m * I₁ m + mean₂ m * I₂ m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have h0 := (hZ_mom (0, m)).2.2; have h1 := (hZ_mom (1, m)).2.2
      simp only [↓reduceIte, h10] at h0 h1; rw [h0, h1]
      obtain ⟨hM1, hM2⟩ := hmean_le m hm
      nlinarith [mul_nonneg (hm₁ m) (hI₁_nn m), mul_nonneg (hm₂ m) (hI₂_nn m)]
    have hM0 : 0 ≤ M_win := (hm₁ _).trans
      (hmean_le _ (Finset.mem_Icc.mpr ⟨le_rfl, regimeIdx_mono hswm hlam hst⟩)).1
    exact hstep.trans (by nlinarith)
  have hY_eq : ∀ ω, Y ω = raw ω t - raw ω s := fun ω => by
    simpa [Y, Finset.sum_apply] using (hraw_eq ω).symm
  constructor
  · calc ∫⁻ ω, ENNReal.ofReal (X ω t - X ω s) ∂μΩ
        ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μΩ := lintegral_mono fun ω => by
          rw [hY_eq ω]; exact ENNReal.ofReal_le_ofReal (hX_le_raw ω).2
      _ = ENNReal.ofReal (∫ ω, Y ω ∂μΩ) := (ofReal_integral_eq_lintegral_ofReal
          (hY_L2.integrable one_le_two) (Eventually.of_forall fun ω => by
            rw [hY_eq ω]; exact sub_nonneg.mpr (hraw_mono ω hst))).symm
      _ ≤ ENNReal.ofReal (ρ * (t - s)) := ENNReal.ofReal_le_ofReal (hY_mean_eq ▸ hsum_le)
  · have hsq_eq : ∫ ω, Y ω ^ 2 ∂μΩ = Var[Y; μΩ] + (∫ ω, Y ω ∂μΩ) ^ 2 := by
      have hv := variance_eq_sub hY_L2; simp only [Pi.pow_apply] at hv; linarith
    calc ∫⁻ ω, ENNReal.ofReal ((X ω t - X ω s) ^ 2) ∂μΩ
        ≤ ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μΩ := lintegral_mono fun ω => by
          rw [hY_eq ω]; exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (hX_le_raw ω).1 (hX_le_raw ω).2 2)
      _ = ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂μΩ) := (ofReal_integral_eq_lintegral_ofReal
          hY_L2.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal ((ρ * (t - s)) ^ 2 + 2 * M_win * ρ * (t - s)) := by
          rw [hsq_eq]
          exact ENNReal.ofReal_le_ofReal (by
            linarith [pow_le_pow_left₀ hY_mean_nn (hY_mean_eq ▸ hsum_le) 2])

/-! ### 1.6 Direct instantiations for all six `UnifiedWorld` Cox processes under `dynMeasure` -/

private theorem iIndepFun_dynCells_pair {idx : Fin 2 → ℤ → DynCoord H R}
    (hval : ∀ ph m, (idx ph m).Val = Cells)
    (hinj : Function.Injective fun k : Fin 2 × ℤ => idx k.1 k.2)
    (cell₁ cell₂ : DynSpace H R → ℤ → Cells)
    (heq₁ : ∀ ω m, cell₁ ω m = cast (hval 0 m) (ω (idx 0 m)))
    (heq₂ : ∀ ω m, cell₂ ω m = cast (hval 1 m) (ω (idx 1 m)))
    (hcast_m : ∀ ph m, Measurable (fun x : (idx ph m).Val => cast (hval ph m) x)) :
    iIndepFun (fun (k : Fin 2 × ℤ) ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
      dynMeasure := by
  refine (((iIndepFun_dynCoords (H := H) (R := R)).precomp hinj).comp
    (fun k : Fin 2 × ℤ => fun x : (idx k.1 k.2).Val => cast (hval k.1 k.2) x)
    (fun k => hcast_m k.1 k.2)).congr fun ⟨ph, m⟩ => Eventually.of_forall fun ω => ?_
  fin_cases ph
  · exact (heq₁ ω m).symm
  · exact (heq₂ ω m).symm

private theorem unified_twoPhase_cox_bounds
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {load : ℤ → Time → ℝ} {mean₁ mean₂ w : ℤ → ℝ} {ρ M α t : ℝ}
    (hload_cont : ∀ m, Continuous (load m))
    (hload_nn : ∀ m u, 0 ≤ load m u) (hload_le : ∀ m u, load m u ≤ ρ)
    (hm₁ : ∀ m, 0 < mean₁ m) (hm₂ : ∀ m, 0 < mean₂ m)
    (hw0 : ∀ m, 0 < w m) (hw1 : ∀ m, w m < 1)
    {idx : Fin 2 → ℤ → DynCoord H R} (hval : ∀ ph m, (idx ph m).Val = Cells)
    (hinj : Function.Injective fun k : Fin 2 × ℤ => idx k.1 k.2)
    (cell₁ cell₂ : DynSpace H R → ℤ → Cells)
    (heq₁ : ∀ ω m, cell₁ ω m = cast (hval 0 m) (ω (idx 0 m)))
    (heq₂ : ∀ ω m, cell₂ ω m = cast (hval 1 m) (ω (idx 1 m)))
    (hcast_m : ∀ ph m, Measurable (fun x : (idx ph m).Val => cast (hval ph m) x))
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hα : 0 < α) (hαM : α * M < 1) (hstab : α * M ≤ 1 - ρ)
    (hmean_le : ∀ m ≤ regimeIdx sw lamSw t, mean₁ m ≤ M ∧ mean₂ m ≤ M) :
    let r₁ : ℤ → Time → ℝ := fun m u => w m * load m u / (w m * mean₁ m + (1 - w m) * mean₂ m)
    let r₂ : ℤ → Time → ℝ := fun m u =>
      (1 - w m) * load m u / (w m * mean₁ m + (1 - w m) * mean₂ m)
    let X : DynSpace H R → Time → ℝ := fun ω =>
      switchedCox sw lamSw r₁ r₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    (∀ a, 0 ≤ a → dynMeasure {ω | a < backlog (X ω) t} ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω, ENNReal.ofReal (backlog (X ω) t) ∂dynMeasure ≤ ENNReal.ofReal (1 / α))
      ∧ (∫⁻ ω, ENNReal.ofReal ((backlog (X ω) t) ^ 2) ∂dynMeasure < ⊤) := by
  intro r₁ r₂ X
  have hμ_pos : ∀ m, 0 < w m * mean₁ m + (1 - w m) * mean₂ m := fun m =>
    add_pos (mul_pos (hw0 m) (hm₁ m)) (mul_pos (sub_pos.mpr (hw1 m)) (hm₂ m))
  have hc₁ : ∀ m, Continuous (r₁ m) := fun m => (continuous_const.mul (hload_cont m)).div_const _
  have hc₂ : ∀ m, Continuous (r₂ m) := fun m => (continuous_const.mul (hload_cont m)).div_const _
  have hnn₁ : ∀ m u, 0 ≤ r₁ m u := fun m u =>
    div_nonneg (mul_nonneg (hw0 m).le (hload_nn m u)) (hμ_pos m).le
  have hnn₂ : ∀ m u, 0 ≤ r₂ m u := fun m u =>
    div_nonneg (mul_nonneg (sub_pos.mpr (hw1 m)).le (hload_nn m u)) (hμ_pos m).le
  have hb₁ : ∀ m u, r₁ m u ≤ w m * ρ / (w m * mean₁ m + (1 - w m) * mean₂ m) := fun m u =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hload_le m u) (hw0 m).le) (hμ_pos m).le
  have hb₂ : ∀ m u, r₂ m u ≤ (1 - w m) * ρ / (w m * mean₁ m + (1 - w m) * mean₂ m) := fun m u =>
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le m u) (sub_pos.mpr (hw1 m)).le) (hμ_pos m).le
  have hload_tot : ∀ m u, mean₁ m * r₁ m u + mean₂ m * r₂ m u ≤ ρ := fun m u =>
    (twoPhase_inst_load_eq (hw0 m) (hw1 m) (hm₁ m) (hm₂ m)).trans_le (hload_le m u)
  have hind := iIndepFun_dynCells_pair hval hinj cell₁ cell₂ heq₁ heq₂ hcast_m
  exact ⟨fun a ha => unified_cox_backlog_tail_le hsw0 hswm hlam hc₁ hc₂ hnn₁ hnn₂ hb₁ hb₂
      (fun m => (hm₁ m).le) (fun m => (hm₂ m).le) hind hlaw₁ hlaw₂ hα hαM hstab ha hmean_le
      hload_tot,
    unified_cox_backlog_lintegral_le hsw0 hswm hlam hc₁ hc₂ hnn₁ hnn₂ hb₁ hb₂
      (fun m => (hm₁ m).le) (fun m => (hm₂ m).le) hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hα hαM hstab
      hmean_le hload_tot,
    unified_cox_backlog_sq_lintegral_lt_top hsw0 hswm hlam hc₁ hc₂ hnn₁ hnn₂ hb₁ hb₂
      (fun m => (hm₁ m).le) (fun m => (hm₂ m).le) hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hα hαM hstab
      hmean_le hload_tot⟩

private theorem continuous_softmaxLoad_fin2' {a : Time → Fin 2 → ℝ}
    (ha0 : Continuous fun t => a t 0) (ha1 : Continuous fun t => a t 1) (k : Fin 2) :
    Continuous fun t => softmaxLoad (a t) k := by
  unfold softmaxLoad; simp_rw [Fin.sum_univ_two]
  have hnum : Continuous fun t => Real.exp (a t k) := by
    fin_cases k; exacts [Real.continuous_exp.comp ha0, Real.continuous_exp.comp ha1]
  exact hnum.div (continuous_const.add ((Real.continuous_exp.comp ha0).add
    (Real.continuous_exp.comp ha1))) fun t => by
    linarith [Real.exp_pos (a t 0), Real.exp_pos (a t 1)]

private theorem continuous_hostBlockLoad' (θ : HyperSpace H R) (h : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.hostBlockLoad (extractHyper θ) h m t k := by
  unfold PathSample.hostBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2' ?_ ?_ k) <;>
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] <;>
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
      ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))

private theorem continuous_linkBlockLoad' (θ : HyperSpace H R) (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.linkBlockLoad (extractHyper θ) i j m t k := by
  unfold PathSample.linkBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2' ?_ ?_ k) <;>
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] <;>
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
      ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))

/-- Concrete Cramér–Lundberg tail + 1st/2nd moments for `PathSample.hostPaused` under `dynMeasure`.
-/
theorem unified_hostPaused_backlog_bounds (θ : HyperSpace H R) (h : H) (t : Time) {M : ℝ}
    (hM : 0 < M)
    (hm : ∀ m ≤ PathSample.hostRegime (extractHyper θ) h t,
      PathSample.hostPauseMean₁ (extractHyper θ) h m ≤ M
        ∧ PathSample.hostPauseMean₂ (extractHyper θ) h m ≤ M) :
    let α := 3 / (4 * M)
    (∀ a, 0 ≤ a → dynMeasure {ω : DynSpace H R |
        a < backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) h) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) h) t) ∂dynMeasure
        ≤ ENNReal.ofReal (4 * M / 3))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          ((backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) h) t) ^ 2) ∂dynMeasure
        < ⊤) := by
  intro α
  have hαM : α * M = 3 / 4 := by dsimp only [α]; field_simp [hM.ne']
  have hres := unified_twoPhase_cox_bounds (H := H) (R := R)
    (sw := extractHyper θ (.swHostCells h)) (pausedPath_zero _) (pausedPath_monotone _)
    (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
    (load := fun m u => PathSample.hostBlockLoad (extractHyper θ) h m u 0)
    (mean₁ := PathSample.hostPauseMean₁ (extractHyper θ) h)
    (mean₂ := PathSample.hostPauseMean₂ (extractHyper θ) h)
    (w := PathSample.hostPauseWeight (extractHyper θ) h) (ρ := 1 / 4) (M := M) (α := α) (t := t)
    (fun m => continuous_hostBlockLoad' θ h m 0)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 0)).le)
    (fun m u => (hostBlockLoad_lt_quarter (extractHyper θ) h m u 0).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (idx := fun ph m => .hostPauseCells h ph m) (fun _ _ => rfl)
    (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl)
    (fun ω m => ω (.hostPauseCells h 0 m)) (fun ω m => ω (.hostPauseCells h 1 m))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m))
    (fun m => hasLaw_dynCoord (.hostPauseCells h 0 m))
    (fun m => hasLaw_dynCoord (.hostPauseCells h 1 m))
    (by dsimp only [α]; positivity) (by linarith) (by linarith) hm
  exact ⟨hres.1, hres.2.1.trans_eq (by congr 1; dsimp only [α]; field_simp [hM.ne']), hres.2.2⟩

/-- Concrete Cramér–Lundberg tail + 1st/2nd moments for `PathSample.outage` under `dynMeasure`. -/
theorem unified_outage_backlog_bounds (θ : HyperSpace H R) (i j : H) (t : Time) {M : ℝ}
    (hM : 0 < M)
    (hm : ∀ m ≤ PathSample.linkRegime (extractHyper θ) i j t,
      PathSample.outageMean₁ (extractHyper θ) i j m ≤ M
        ∧ PathSample.outageMean₂ (extractHyper θ) i j m ≤ M) :
    let α := 3 / (4 * M)
    (∀ a, 0 ≤ a → dynMeasure {ω : DynSpace H R |
        a < backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) t) ∂dynMeasure
        ≤ ENNReal.ofReal (4 * M / 3))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          ((backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) t) ^ 2) ∂dynMeasure
        < ⊤) := by
  intro α
  have hαM : α * M = 3 / 4 := by dsimp only [α]; field_simp [hM.ne']
  have hres := unified_twoPhase_cox_bounds (H := H) (R := R)
    (sw := extractHyper θ (.swLinkCells i j)) (pausedPath_zero _) (pausedPath_monotone _)
    (lamSw := PathSample.linkSwRate (extractHyper θ) i j) (PathSample.logNorm_pos _ _ _).le
    (load := fun m u => PathSample.linkBlockLoad (extractHyper θ) i j m u 1)
    (mean₁ := PathSample.outageMean₁ (extractHyper θ) i j)
    (mean₂ := PathSample.outageMean₂ (extractHyper θ) i j)
    (w := PathSample.outageWeight (extractHyper θ) i j) (ρ := 1 / 4) (M := M) (α := α) (t := t)
    (fun m => continuous_linkBlockLoad' θ i j m 1)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 1)).le)
    (fun m u => (linkBlockLoad_lt_quarter (extractHyper θ) i j m u 1).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (idx := fun ph m => .outageCells i j ph m) (fun _ _ => rfl)
    (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl)
    (fun ω m => ω (.outageCells i j 0 m)) (fun ω m => ω (.outageCells i j 1 m))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 1 m))
    (fun m => hasLaw_dynCoord (.outageCells i j 0 m))
    (fun m => hasLaw_dynCoord (.outageCells i j 1 m))
    (by dsimp only [α]; positivity) (by linarith) (by linarith) hm
  exact ⟨hres.1, hres.2.1.trans_eq (by congr 1; dsimp only [α]; field_simp [hM.ne']), hres.2.2⟩

/-- Concrete Cramér–Lundberg tail + 1st/2nd moments for `PathSample.linkPaused` under `dynMeasure`.
-/
theorem unified_linkPaused_backlog_bounds (θ : HyperSpace H R) (i j : H) (t : Time) {M : ℝ}
    (hM : 0 < M)
    (hm : ∀ m ≤ PathSample.linkRegime (extractHyper θ) i j t,
      PathSample.linkPauseMean₁ (extractHyper θ) i j m ≤ M
        ∧ PathSample.linkPauseMean₂ (extractHyper θ) i j m ≤ M) :
    let α := 3 / (4 * M)
    (∀ a, 0 ≤ a → dynMeasure {ω : DynSpace H R |
        a < backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j) t) ∂dynMeasure
        ≤ ENNReal.ofReal (4 * M / 3))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          ((backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j) t) ^ 2) ∂dynMeasure
        < ⊤) := by
  intro α
  have hαM : α * M = 3 / 4 := by dsimp only [α]; field_simp [hM.ne']
  have hres := unified_twoPhase_cox_bounds (H := H) (R := R)
    (sw := extractHyper θ (.swLinkCells i j)) (pausedPath_zero _) (pausedPath_monotone _)
    (lamSw := PathSample.linkSwRate (extractHyper θ) i j) (PathSample.logNorm_pos _ _ _).le
    (load := fun m u => PathSample.linkBlockLoad (extractHyper θ) i j m u 0)
    (mean₁ := PathSample.linkPauseMean₁ (extractHyper θ) i j)
    (mean₂ := PathSample.linkPauseMean₂ (extractHyper θ) i j)
    (w := PathSample.linkPauseWeight (extractHyper θ) i j) (ρ := 1 / 4) (M := M) (α := α) (t := t)
    (fun m => continuous_linkBlockLoad' θ i j m 0)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 0)).le)
    (fun m u => (linkBlockLoad_lt_quarter (extractHyper θ) i j m u 0).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (idx := fun ph m => .linkPauseCells i j ph m) (fun _ _ => rfl)
    (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl)
    (fun ω m => ω (.linkPauseCells i j 0 m)) (fun ω m => ω (.linkPauseCells i j 1 m))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 1 m))
    (fun m => hasLaw_dynCoord (.linkPauseCells i j 0 m))
    (fun m => hasLaw_dynCoord (.linkPauseCells i j 1 m))
    (by dsimp only [α]; positivity) (by linarith) (by linarith) hm
  exact ⟨hres.1, hres.2.1.trans_eq (by congr 1; dsimp only [α]; field_simp [hM.ne']), hres.2.2⟩

/-- Concrete Cramér–Lundberg tail + 1st/2nd moments for `PathSample.mediumStorm` under `dynMeasure`.
-/
theorem unified_mediumStorm_backlog_bounds (θ : HyperSpace H R) (h : H) (t : Time) {M : ℝ}
    (hM : 0 < M)
    (hm : ∀ m ≤ PathSample.hostRegime (extractHyper θ) h t,
      PathSample.hostStormMean₁ (extractHyper θ) h m ≤ M
        ∧ PathSample.hostStormMean₂ (extractHyper θ) h m ≤ M) :
    let α := 3 / (4 * M)
    (∀ a, 0 ≤ a → dynMeasure {ω : DynSpace H R |
        a < backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) h) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) h) t) ∂dynMeasure
        ≤ ENNReal.ofReal (4 * M / 3))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          ((backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) h) t) ^ 2) ∂dynMeasure
        < ⊤) := by
  intro α
  have hαM : α * M = 3 / 4 := by dsimp only [α]; field_simp [hM.ne']
  have hres := unified_twoPhase_cox_bounds (H := H) (R := R)
    (sw := extractHyper θ (.swHostCells h)) (pausedPath_zero _) (pausedPath_monotone _)
    (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
    (load := fun m u => PathSample.hostBlockLoad (extractHyper θ) h m u 1)
    (mean₁ := PathSample.hostStormMean₁ (extractHyper θ) h)
    (mean₂ := PathSample.hostStormMean₂ (extractHyper θ) h)
    (w := PathSample.hostStormWeight (extractHyper θ) h) (ρ := 1 / 4) (M := M) (α := α) (t := t)
    (fun m => continuous_hostBlockLoad' θ h m 1)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 1)).le)
    (fun m u => (hostBlockLoad_lt_quarter (extractHyper θ) h m u 1).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (idx := fun ph m => .hostStormCells h ph m) (fun _ _ => rfl)
    (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl)
    (fun ω m => ω (.hostStormCells h 0 m)) (fun ω m => ω (.hostStormCells h 1 m))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 0 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 1 m))
    (fun m => hasLaw_dynCoord (.hostStormCells h 0 m))
    (fun m => hasLaw_dynCoord (.hostStormCells h 1 m))
    (by dsimp only [α]; positivity) (by linarith) (by linarith) hm
  exact ⟨hres.1, hres.2.1.trans_eq (by congr 1; dsimp only [α]; field_simp [hM.ne']), hres.2.2⟩

/-- Concrete Cramér–Lundberg tail + 1st/2nd moments for `PathSample.channelStorm` under
`dynMeasure`. -/
theorem unified_channelStorm_backlog_bounds (θ : HyperSpace H R) (t : Time) {M : ℝ} (hM : 0 < M)
    (hm : ∀ m ≤ PathSample.chRegime (extractHyper θ) t,
      PathSample.logNorm (Real.log (45 / 1000) + (2 / 5) * PathSample.xiCh (extractHyper θ))
          (2 / 5) (θ (.chRegimeParam 2 m)) ≤ M
        ∧ PathSample.logNorm (Real.log (350 / 1000) + (2 / 5) * PathSample.xiCh (extractHyper θ))
          (2 / 5) (θ (.chRegimeParam 3 m)) ≤ M) :
    let α := 3 / (4 * M)
    (∀ a, 0 ≤ a → dynMeasure {ω : DynSpace H R |
        a < backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) t) ∂dynMeasure
        ≤ ENNReal.ofReal (4 * M / 3))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          ((backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) t) ^ 2) ∂dynMeasure
        < ⊤) := by
  intro α
  have hαM : α * M = 3 / 4 := by dsimp only [α]; field_simp [hM.ne']
  have hres := unified_twoPhase_cox_bounds (H := H) (R := R)
    (sw := extractHyper θ .swChannelCells) (pausedPath_zero _) (pausedPath_monotone _)
    (lamSw := PathSample.chSwRate (extractHyper θ)) (PathSample.logNorm_pos _ _ _).le
    (load := channelStormLoad (extractHyper θ))
    (mean₁ := fun m => PathSample.logNorm
      (Real.log (45 / 1000) + (2 / 5) * PathSample.xiCh (extractHyper θ)) (2 / 5)
      (θ (.chRegimeParam 2 m)))
    (mean₂ := fun m => PathSample.logNorm
      (Real.log (350 / 1000) + (2 / 5) * PathSample.xiCh (extractHyper θ)) (2 / 5)
      (θ (.chRegimeParam 3 m)))
    (w := fun m => sigmoid (3 / 2 - (1 / 3) * PathSample.xiCh (extractHyper θ)
      + (1 / 2) * θ (.chRegimeParam 4 m)))
    (ρ := 1 / 4) (M := M) (α := α) (t := t)
    (fun _ => continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
      (continuous_const.mul (continuous_tanh.comp
        ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)))))))
    (fun m u => (channelStormLoad_pos (extractHyper θ) m u).le)
    (fun m u => (channelStormLoad_lt_quarter (extractHyper θ) m u).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (idx := fun ph m => .chStormCells ph m) (fun _ _ => rfl)
    (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl)
    (fun ω m => ω (.chStormCells 0 m)) (fun ω m => ω (.chStormCells 1 m))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
    (fun m => measurable_pi_apply (DynCoord.chStormCells 0 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 1 m))
    (fun m => hasLaw_dynCoord (.chStormCells 0 m))
    (fun m => hasLaw_dynCoord (.chStormCells 1 m))
    (by dsimp only [α]; positivity) (by linarith) (by linarith) hm
  exact ⟨hres.1, hres.2.1.trans_eq (by congr 1; dsimp only [α]; field_simp [hM.ne']), hres.2.2⟩

/-- Concrete Cramér–Lundberg tail + 1st/2nd moments for `PathSample.stormLoss` under `dynMeasure`.
-/
theorem unified_stormLoss_backlog_bounds (θ : HyperSpace H R) (i j : H) (t : Time) {M : ℝ}
    (hM : 0 < M)
    (hm : ∀ m ≤ PathSample.linkRegime (extractHyper θ) i j t,
      PathSample.logNorm (Real.log (25 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 12 m)) ≤ M
        ∧ PathSample.logNorm (Real.log (60 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 13 m)) ≤ M) :
    let α := 1 / (2 * M)
    (∀ a, 0 ≤ a → dynMeasure {ω : DynSpace H R |
        a < backlog (PathSample.stormLoss (extractHyper θ) (extractDyn ω) i j) t}
      ≤ ENNReal.ofReal (Real.exp (-α * a)))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (backlog (PathSample.stormLoss (extractHyper θ) (extractDyn ω) i j) t) ∂dynMeasure
        ≤ ENNReal.ofReal (2 * M))
      ∧ (∫⁻ ω : DynSpace H R, ENNReal.ofReal
          ((backlog (PathSample.stormLoss (extractHyper θ) (extractDyn ω) i j) t) ^ 2) ∂dynMeasure
        < ⊤) := by
  intro α
  have hαM : α * M = 1 / 2 := by dsimp only [α]; field_simp [hM.ne']
  have hres := unified_twoPhase_cox_bounds (H := H) (R := R)
    (sw := extractHyper θ (.swLinkCells i j)) (pausedPath_zero _) (pausedPath_monotone _)
    (lamSw := PathSample.linkSwRate (extractHyper θ) i j) (PathSample.logNorm_pos _ _ _).le
    (load := stormLossLoad (extractHyper θ) i j)
    (mean₁ := fun m => PathSample.logNorm (Real.log (25 / 1000)) (2 / 5)
      (θ (.linkRegimeParam i j 12 m)))
    (mean₂ := fun m => PathSample.logNorm (Real.log (60 / 1000)) (2 / 5)
      (θ (.linkRegimeParam i j 13 m)))
    (w := fun m => sigmoid (3 / 2 + (1 / 2) * θ (.linkRegimeParam i j 14 m)))
    (ρ := 1 / 2) (M := M) (α := α) (t := t)
    (fun _ => continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
      (continuous_const.mul (continuous_tanh.comp
        ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)))))))
    (fun m u => (stormLossLoad_pos (extractHyper θ) i j m u).le)
    (fun m u => (stormLossLoad_lt_half (extractHyper θ) i j m u).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (idx := fun ph m => .stormLossCells i j ph m) (fun _ _ => rfl)
    (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl)
    (fun ω m => ω (.stormLossCells i j 0 m)) (fun ω m => ω (.stormLossCells i j 1 m))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id)
    (fun m => measurable_pi_apply (DynCoord.stormLossCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.stormLossCells i j 1 m))
    (fun m => hasLaw_dynCoord (.stormLossCells i j 0 m))
    (fun m => hasLaw_dynCoord (.stormLossCells i j 1 m))
    (by dsimp only [α]; positivity) (by linarith) (by linarith) hm
  exact ⟨hres.1, hres.2.1.trans_eq (by congr 1; dsimp only [α]; field_simp [hM.ne']), hres.2.2⟩

end CoxBacklogBounds

/-! ## Section 2 — Per-packet loss probability and delivery-delay tail/moment bounds -/

section PacketLossAndDelayBounds

/-! ### 2.1 Exact `unitUniform` / `unitExp` laws and per-packet independence -/

private theorem unitUniform_Iio {p : ℝ} (hp1 : p ≤ 1) :
    unitUniform (Set.Iio p) = ENNReal.ofReal p := by
  unfold unitUniform
  rw [cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p = Set.Ioo 0 p := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, lt_of_lt_of_le h.2 hp1⟩, h.2⟩⟩
  rw [hset, Real.volume_Ioo, sub_zero]

private theorem unitUniform_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitUniform (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  unfold unitUniform
  rw [cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  refine le_antisymm ?_ ?_
  · exact (measure_mono (Set.inter_subset_right.trans Set.Ico_subset_Icc_self)).trans_eq
      Real.volume_Icc
  · exact Real.volume_Ioo.symm.trans_le (measure_mono (s := Set.Ioo a b) fun _ hx =>
      ⟨⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩, hx.1.le, hx.2⟩)

/-- Exact independent per-packet drop trigger probability under `dynMeasure` (for any `p ≤ 1`,
in particular all `p ∈ [0, 1]`). -/
theorem unified_pktDrop_prob_eq (i j : H) (q : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    dynMeasure {ω : DynSpace H R | ω (.pktDropU i j q) < p} = ENNReal.ofReal p := by
  have hL := hasLaw_dynCoord (H := H) (R := R) (.pktDropU i j q)
  change dynMeasure ((fun ω : DynSpace H R => ω (.pktDropU i j q)) ⁻¹' Set.Iio p) = _
  rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Iio, hL.map_eq]
  exact unitUniform_Iio hp1

/-- Exact MAC retry-exhaustion trigger probability `p_mac ^ 5` under `dynMeasure`. -/
theorem unified_pktMacExhaust_prob_eq (i j : H) (q : ℕ) {p_mac : ℝ}
    (hp0 : 0 ≤ p_mac) (hp1 : p_mac ≤ 1) :
    dynMeasure {ω : DynSpace H R | ω (.pktMacU i j q) < p_mac ^ 5}
      = ENNReal.ofReal (p_mac ^ 5) := by
  have hL := hasLaw_dynCoord (H := H) (R := R) (.pktMacU i j q)
  change dynMeasure ((fun ω : DynSpace H R => ω (.pktMacU i j q)) ⁻¹' Set.Iio (p_mac ^ 5)) = _
  rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Iio, hL.map_eq]
  exact unitUniform_Iio (pow_le_one₀ hp0 hp1)

/-- Mutual independence of per-packet independent drop uniforms across all `q : ℕ`. -/
theorem unified_pktDropU_iIndepFun (i j : H) :
    iIndepFun (fun (q : ℕ) (ω : DynSpace H R) => ω (.pktDropU i j q)) dynMeasure :=
  (iIndepFun_dynCoords (H := H) (R := R)).precomp fun _ _ h => by cases h; rfl

/-- Mutual independence of per-packet MAC uniforms across all `q : ℕ`. -/
theorem unified_pktMacU_iIndepFun (i j : H) :
    iIndepFun (fun (q : ℕ) (ω : DynSpace H R) => ω (.pktMacU i j q)) dynMeasure :=
  (iIndepFun_dynCoords (H := H) (R := R)).precomp fun _ _ h => by cases h; rfl

/-- Pairwise independence of `pktDropU` across distinct packet indices `q₁ ≠ q₂`. -/
theorem unified_pktDropU_indepFun_ne (i j : H) {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    IndepFun (fun ω : DynSpace H R => ω (.pktDropU i j q₁))
      (fun ω => ω (.pktDropU i j q₂)) dynMeasure :=
  (unified_pktDropU_iIndepFun i j).indepFun hne

/-- Pairwise independence of `pktMacU` across distinct packet indices `q₁ ≠ q₂`. -/
theorem unified_pktMacU_indepFun_ne (i j : H) {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    IndepFun (fun ω : DynSpace H R => ω (.pktMacU i j q₁))
      (fun ω => ω (.pktMacU i j q₂)) dynMeasure :=
  (unified_pktMacU_iIndepFun i j).indepFun hne

/-- Joint mutual independence of per-packet `(pktDropU, pktMacU)` pairs across all `q : ℕ`. -/
theorem unified_pktDropMac_iIndepFun (i j : H) :
    iIndepFun (fun (q : ℕ) (ω : DynSpace H R) => (ω (.pktDropU i j q), ω (.pktMacU i j q)))
      dynMeasure := by
  let idx : (Σ _ : ℕ, Fin 2) → DynCoord H R := fun p =>
    if p.2 = 0 then .pktDropU i j p.1 else .pktMacU i j p.1
  have hval : ∀ p, (idx p).Val = ℝ := fun ⟨_, k⟩ => by fin_cases k <;> rfl
  have hinj : Function.Injective idx := fun ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h => by
    fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [idx] at h <;> cases h <;> rfl
  let X : ℕ → Fin 2 → DynSpace H R → ℝ := fun q k ω =>
    if k = 0 then ω (.pktDropU i j q) else ω (.pktMacU i j q)
  have hX_ind : iIndepFun (fun p : Σ _ : ℕ, Fin 2 => X p.1 p.2) dynMeasure := by
    refine (((iIndepFun_dynCoords (H := H) (R := R)).precomp hinj).comp
      (fun p x => cast (hval p) x) (fun ⟨_, k⟩ => by fin_cases k <;> exact measurable_id)).congr
      fun ⟨q, k⟩ => Eventually.of_forall fun ω => by fin_cases k <;> rfl
  have hblk := iIndepFun_blocks_local (X := X) (fun q k => by
    fin_cases k
    · exact (measurable_pi_apply (DynCoord.pktDropU i j q)).aemeasurable
    · exact (measurable_pi_apply (DynCoord.pktMacU i j q)).aemeasurable) hX_ind
  exact (hblk.comp (fun _ v => (v 0, v 1))
    (fun _ => (measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).congr fun q =>
      Eventually.of_forall fun _ => rfl

/-! ### 2.2 Exact conditional tails for `pktJitter` and `macRetryDelay` -/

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

private theorem unitExp_scale_tail_eq {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unitExp {e : ℝ | x < c * max 0 e} = ENNReal.ofReal (Real.exp (-x / c)) := by
  have hset : {e : ℝ | x < c * max 0 e} = Set.Ioi (x / c) := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · intro h
      have he : 0 < e := by
        by_contra hle; rw [max_eq_left (not_lt.mp hle), mul_zero] at h; linarith
      rw [max_eq_right he.le] at h; exact (div_lt_iff₀ hc).mpr (by linarith)
    · intro h
      have he : 0 < e := lt_of_le_of_lt (div_nonneg hx hc.le) h
      rw [max_eq_right he.le]; linarith [(div_lt_iff₀ hc).mp h]
  rw [hset, unitExp_Ioi (div_nonneg hx hc.le), neg_div]

/-- Exact exponential tail of `PathSample.pktJitter` under `dynMeasure`. -/
theorem unified_pktJitter_tail_eq (θ : HyperPaths H R) (i j : H) (t : Time) (q : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    dynMeasure {ω : DynSpace H R | x < PathSample.pktJitter θ (extractDyn ω) i j t q}
      = ENNReal.ofReal (Real.exp (-x / pktJitterScale θ i j t)) := by
  have hL := hasLaw_dynCoord (H := H) (R := R) (.pktJitExp i j q)
  have hset : {ω : DynSpace H R | x < PathSample.pktJitter θ (extractDyn ω) i j t q}
      = (fun ω : DynSpace H R => ω (.pktJitExp i j q)) ⁻¹'
          {e : ℝ | x < pktJitterScale θ i j t * max 0 e} := rfl
  have hm : MeasurableSet {e : ℝ | x < pktJitterScale θ i j t * max 0 e} :=
    measurableSet_lt measurable_const (measurable_const.mul (measurable_const.max measurable_id))
  rw [hset, ← Measure.map_apply_of_aemeasurable hL.aemeasurable hm, hL.map_eq]
  exact unitExp_scale_tail_eq (pktJitterScale_pos θ i j t) hx

/-- Exponential tail upper bound for `PathSample.pktJitter` under `dynMeasure`. -/
theorem unified_pktJitter_tail_le (θ : HyperPaths H R) (i j : H) (t : Time) (q : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    dynMeasure {ω : DynSpace H R | x < PathSample.pktJitter θ (extractDyn ω) i j t q}
      ≤ ENNReal.ofReal (Real.exp (-x / pktJitterScale θ i j t)) :=
  (unified_pktJitter_tail_eq θ i j t q hx).le

private theorem measurable_macRetryBackoff_uncurry :
    Measurable fun z : ℝ × ℝ => macRetryBackoff z.1 z.2 := by
  unfold macRetryBackoff
  refine Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.pow_const 4))
    measurable_const (Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.pow_const 3))
      measurable_const (Measurable.ite
        (measurableSet_lt measurable_snd (measurable_fst.pow_const 2))
        measurable_const (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          measurable_const measurable_const)))

private theorem macRetryBackoff_tail_eq {p τ x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hτ : 0 < τ) (hx : 0 ≤ x) :
    (unitUniform.prod unitExp) {z : ℝ × ℝ | x < macRetryBackoff p z.1 * τ * max 0 z.2}
      = ENNReal.ofReal (p ^ 4 * Real.exp (-x / (8 * τ))
          + (p ^ 3 - p ^ 4) * Real.exp (-x / (4 * τ))
          + (p ^ 2 - p ^ 3) * Real.exp (-x / (2 * τ))
          + (p - p ^ 2) * Real.exp (-x / τ)) := by
  have hm_b : Measurable (macRetryBackoff p) :=
    measurable_macRetryBackoff_uncurry.comp (measurable_const.prodMk measurable_id)
  have hA : MeasurableSet {z : ℝ × ℝ | x < macRetryBackoff p z.1 * τ * max 0 z.2} :=
    measurableSet_lt measurable_const (((hm_b.comp measurable_fst).mul measurable_const).mul
      (measurable_const.max measurable_snd))
  have hp43 : p ^ 4 ≤ p ^ 3 := by nlinarith [pow_nonneg hp0 3, sq_nonneg p]
  have hp32 : p ^ 3 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
  have hp21 : p ^ 2 ≤ p := by nlinarith
  have hslice : ∀ u : ℝ,
      unitExp ((fun e => (u, e)) ⁻¹' {z : ℝ × ℝ | x < macRetryBackoff p z.1 * τ * max 0 z.2})
        = (Set.Iio (p ^ 4)).indicator (fun _ => ENNReal.ofReal (Real.exp (-x / (8 * τ)))) u
          + (Set.Ico (p ^ 4) (p ^ 3)).indicator
              (fun _ => ENNReal.ofReal (Real.exp (-x / (4 * τ)))) u
          + (Set.Ico (p ^ 3) (p ^ 2)).indicator
              (fun _ => ENNReal.ofReal (Real.exp (-x / (2 * τ)))) u
          + (Set.Ico (p ^ 2) p).indicator (fun _ => ENNReal.ofReal (Real.exp (-x / τ))) u := by
    intro u
    by_cases h4 : u < p ^ 4
    · have hmb : macRetryBackoff p u = 8 := by unfold macRetryBackoff; exact ite_eq_left h4
      have h0 : u ∈ Set.Iio (p ^ 4) := Set.mem_Iio.mpr h4
      have h1 : u ∉ Set.Ico (p ^ 4) (p ^ 3) := fun h => not_le.mpr h4 h.1
      have h2 : u ∉ Set.Ico (p ^ 3) (p ^ 2) := fun h => not_le.mpr (h4.trans_le hp43) h.1
      have h3 : u ∉ Set.Ico (p ^ 2) p := fun h => not_le.mpr (h4.trans_le (hp43.trans hp32)) h.1
      simp only [Set.preimage, Set.mem_ofPred_eq, hmb, Set.indicator_of_mem h0,
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
        add_zero]
      exact unitExp_scale_tail_eq (by positivity : 0 < 8 * τ) hx
    · have hn0 : u ∉ Set.Iio (p ^ 4) := Set.notMem_Iio.mpr (not_lt.mp h4)
      by_cases h3 : u < p ^ 3
      · have hmb : macRetryBackoff p u = 4 := by
          unfold macRetryBackoff; rw [ite_eq_right h4, ite_eq_left h3]
        have hm2 : u ∈ Set.Ico (p ^ 4) (p ^ 3) := ⟨not_lt.mp h4, h3⟩
        have hn3 : u ∉ Set.Ico (p ^ 3) (p ^ 2) := fun h => not_le.mpr h3 h.1
        have hn4 : u ∉ Set.Ico (p ^ 2) p := fun h => not_le.mpr (h3.trans_le hp32) h.1
        simp only [Set.preimage, Set.mem_ofPred_eq, hmb, Set.indicator_of_notMem hn0,
          Set.indicator_of_mem hm2, Set.indicator_of_notMem hn3, Set.indicator_of_notMem hn4,
          zero_add, add_zero]
        exact unitExp_scale_tail_eq (by positivity : 0 < 4 * τ) hx
      · by_cases h2 : u < p ^ 2
        · have hmb : macRetryBackoff p u = 2 := by
            unfold macRetryBackoff; rw [ite_eq_right h4, ite_eq_right h3, ite_eq_left h2]
          have hn2 : u ∉ Set.Ico (p ^ 4) (p ^ 3) := fun h => h3 h.2
          have hm3 : u ∈ Set.Ico (p ^ 3) (p ^ 2) := ⟨not_lt.mp h3, h2⟩
          have hn4 : u ∉ Set.Ico (p ^ 2) p := fun h => not_le.mpr h2 h.1
          simp only [Set.preimage, Set.mem_ofPred_eq, hmb, Set.indicator_of_notMem hn0,
            Set.indicator_of_notMem hn2, Set.indicator_of_mem hm3, Set.indicator_of_notMem hn4,
            zero_add, add_zero]
          exact unitExp_scale_tail_eq (by positivity : 0 < 2 * τ) hx
        · by_cases h1 : u < p
          · have hmb : macRetryBackoff p u = 1 := by
              unfold macRetryBackoff
              rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_left h1]
            have hn2 : u ∉ Set.Ico (p ^ 4) (p ^ 3) := fun h => h3 h.2
            have hn3 : u ∉ Set.Ico (p ^ 3) (p ^ 2) := fun h => h2 h.2
            have hm4 : u ∈ Set.Ico (p ^ 2) p := ⟨not_lt.mp h2, h1⟩
            simp only [Set.preimage, Set.mem_ofPred_eq, hmb, one_mul, Set.indicator_of_notMem hn0,
              Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3, Set.indicator_of_mem hm4,
              zero_add]
            exact unitExp_scale_tail_eq hτ hx
          · have hmb : macRetryBackoff p u = 0 := by
              unfold macRetryBackoff
              rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
            have hn2 : u ∉ Set.Ico (p ^ 4) (p ^ 3) := fun h => h3 h.2
            have hn3 : u ∉ Set.Ico (p ^ 3) (p ^ 2) := fun h => h2 h.2
            have hn4 : u ∉ Set.Ico (p ^ 2) p := fun h => h1 h.2
            have hemp : {e : ℝ | x < (0 : ℝ) * τ * max 0 e} = ∅ :=
              Set.eq_empty_of_forall_notMem fun _ he => by simp at he; linarith
            simp only [Set.preimage, Set.mem_ofPred_eq, hmb, hemp, measure_empty,
              Set.indicator_of_notMem hn0, Set.indicator_of_notMem hn2,
              Set.indicator_of_notMem hn3, Set.indicator_of_notMem hn4, add_zero]
  rw [Measure.prod_apply hA]
  simp_rw [hslice]
  have hm1 : Measurable ((Set.Iio (p ^ 4)).indicator
      fun _ : ℝ => ENNReal.ofReal (Real.exp (-x / (8 * τ)))) :=
    measurable_const.indicator measurableSet_Iio
  have hm2 : Measurable ((Set.Ico (p ^ 4) (p ^ 3)).indicator
      fun _ : ℝ => ENNReal.ofReal (Real.exp (-x / (4 * τ)))) :=
    measurable_const.indicator measurableSet_Ico
  have hm3 : Measurable ((Set.Ico (p ^ 3) (p ^ 2)).indicator
      fun _ : ℝ => ENNReal.ofReal (Real.exp (-x / (2 * τ)))) :=
    measurable_const.indicator measurableSet_Ico
  rw [lintegral_add_left' ((hm1.fun_add hm2).fun_add hm3).aemeasurable,
    lintegral_add_left' (hm1.fun_add hm2).aemeasurable, lintegral_add_left' hm1.aemeasurable,
    lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const measurableSet_Ico,
    lintegral_indicator_const measurableSet_Ico, lintegral_indicator_const measurableSet_Ico,
    unitUniform_Iio (pow_le_one₀ hp0 hp1),
    unitUniform_Ico (pow_nonneg hp0 4) (pow_le_one₀ hp0 hp1),
    unitUniform_Ico (pow_nonneg hp0 3) (pow_le_one₀ hp0 hp1),
    unitUniform_Ico (pow_nonneg hp0 2) hp1]
  simp only [mul_comm (ENNReal.ofReal (Real.exp _)),
    ← ENNReal.ofReal_mul (pow_nonneg hp0 4),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp43),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp32),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp21),
    ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg hp0 4) (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr hp43) (Real.exp_pos _).le),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (pow_nonneg hp0 4) (Real.exp_pos _).le)
        (mul_nonneg (sub_nonneg.mpr hp43) (Real.exp_pos _).le))
      (mul_nonneg (sub_nonneg.mpr hp32) (Real.exp_pos _).le),
    ← ENNReal.ofReal_add
      (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hp0 4) (Real.exp_pos _).le)
          (mul_nonneg (sub_nonneg.mpr hp43) (Real.exp_pos _).le))
        (mul_nonneg (sub_nonneg.mpr hp32) (Real.exp_pos _).le))
      (mul_nonneg (sub_nonneg.mpr hp21) (Real.exp_pos _).le)]

private theorem macRetryBackoff_tail_le {p τ x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hτ : 0 < τ) (hx : 0 ≤ x) :
    (unitUniform.prod unitExp) {z : ℝ × ℝ | x < macRetryBackoff p z.1 * τ * max 0 z.2}
      ≤ ENNReal.ofReal (p * Real.exp (-x / (8 * τ))) := by
  rw [macRetryBackoff_tail_eq hp0 hp1 hτ hx]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp43 : p ^ 4 ≤ p ^ 3 := by nlinarith [pow_nonneg hp0 3, sq_nonneg p]
  have hp32 : p ^ 3 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
  have hp21 : p ^ 2 ≤ p := by nlinarith
  have he4 : Real.exp (-x / (4 * τ)) ≤ Real.exp (-x / (8 * τ)) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx (by positivity) (by linarith))
  have he2 : Real.exp (-x / (2 * τ)) ≤ Real.exp (-x / (8 * τ)) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx (by positivity) (by linarith))
  have he1 : Real.exp (-x / τ) ≤ Real.exp (-x / (8 * τ)) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx hτ (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left he4 (sub_nonneg.mpr hp43),
    mul_le_mul_of_nonneg_left he2 (sub_nonneg.mpr hp32),
    mul_le_mul_of_nonneg_left he1 (sub_nonneg.mpr hp21)]

private theorem hasLaw_pktMacPair (i j : H) (q : ℕ) :
    HasLaw (fun ω : DynSpace H R => (ω (.pktMacU i j q), ω (.pktMacExp i j q)))
      (unitUniform.prod unitExp) dynMeasure := by
  have hind : IndepFun (fun ω : DynSpace H R => ω (.pktMacU i j q))
      (fun ω => ω (.pktMacExp i j q)) dynMeasure :=
    (iIndepFun_dynCoords (H := H) (R := R)).indepFun (by intro h; cases h)
  have hm1 : Measurable fun ω : DynSpace H R => ω (.pktMacU i j q) := measurable_pi_apply _
  have hm2 : Measurable fun ω : DynSpace H R => ω (.pktMacExp i j q) := measurable_pi_apply _
  refine ⟨(hm1.prodMk hm2).aemeasurable, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    (hasLaw_dynCoord (.pktMacU i j q)).map_eq, (hasLaw_dynCoord (.pktMacExp i j q)).map_eq]
  rfl

/-- Exact 4-tier discrete-exponential tail of `PathSample.macRetryDelay` under `dynMeasure`. -/
theorem unified_macRetryDelay_tail_eq (θ : HyperPaths H R) (i j : H)
    (rel ct sb chb : Time) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let p := PathSample.macFailProb θ i j rel ct sb chb
    let τ := PathSample.macRetrySlot θ i j rel
    dynMeasure {ω : DynSpace H R |
        x < PathSample.macRetryDelay θ (extractDyn ω) i j rel ct sb chb q}
      = ENNReal.ofReal (p ^ 4 * Real.exp (-x / (8 * τ))
          + (p ^ 3 - p ^ 4) * Real.exp (-x / (4 * τ))
          + (p ^ 2 - p ^ 3) * Real.exp (-x / (2 * τ))
          + (p - p ^ 2) * Real.exp (-x / τ)) := by
  intro p τ
  have hp0 : 0 ≤ p := mul_nonneg (by norm_num) (sigmoid_pos _).le
  have hp1 : p ≤ 1 := by
    unfold p PathSample.macFailProb
    exact (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le (by norm_num)).trans (by norm_num)
  have hτ : 0 < τ := PathSample.logNorm_pos _ _ _
  have hL := hasLaw_pktMacPair (H := H) (R := R) i j q
  have hA : MeasurableSet {z : ℝ × ℝ | x < macRetryBackoff p z.1 * τ * max 0 z.2} :=
    measurableSet_lt measurable_const
      (((measurable_macRetryBackoff_uncurry.comp (measurable_const.prodMk measurable_fst)).mul
        measurable_const).mul (measurable_const.max measurable_snd))
  change dynMeasure ((fun ω : DynSpace H R => (ω (.pktMacU i j q), ω (.pktMacExp i j q))) ⁻¹'
    {z : ℝ × ℝ | x < macRetryBackoff p z.1 * τ * max 0 z.2}) = _
  rw [← Measure.map_apply_of_aemeasurable hL.aemeasurable hA, hL.map_eq]
  exact macRetryBackoff_tail_eq hp0 hp1 hτ hx

/-- Closed-form exponential tail bound for `PathSample.macRetryDelay` under `dynMeasure`. -/
theorem unified_macRetryDelay_tail_le (θ : HyperPaths H R) (i j : H)
    (rel ct sb chb : Time) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    dynMeasure {ω : DynSpace H R |
        x < PathSample.macRetryDelay θ (extractDyn ω) i j rel ct sb chb q}
      ≤ ENNReal.ofReal (PathSample.macFailProb θ i j rel ct sb chb
          * Real.exp (-x / (8 * PathSample.macRetrySlot θ i j rel))) := by
  have hp0 : 0 ≤ PathSample.macFailProb θ i j rel ct sb chb :=
    mul_nonneg (by norm_num) (sigmoid_pos _).le
  have hp1 : PathSample.macFailProb θ i j rel ct sb chb ≤ 1 := by
    unfold PathSample.macFailProb; linarith [sigmoid_lt_one (
      (-16 / 5 + 2 * PathSample.xiPairNet θ i j
        + (1 / 2) * θ (.linkRegimeParam i j 28 (PathSample.linkRegime θ i j rel)))
      + (1 / 2) * Real.tanh (PathSample.linkGP θ i j 6 rel)
      + (1 / 3) * Real.tanh (PathSample.chGP θ ct)
      + ((if 0 < sb then (1 : ℝ) else 0) + (if 0 < chb then (1 : ℝ) else 0)))]
  have hτ : 0 < PathSample.macRetrySlot θ i j rel := PathSample.logNorm_pos _ _ _
  rw [unified_macRetryDelay_tail_eq θ i j rel ct sb chb q hx,
    ← macRetryBackoff_tail_eq hp0 hp1 hτ hx]
  exact macRetryBackoff_tail_le hp0 hp1 hτ hx

/-! ### 2.3 Fixed-`θ` environment measurability, `unified_lost_prob_le`, and delay tails -/

private theorem measurable_dropProbAt_time (θ : HyperSpace H R) (i j : H) :
    Measurable fun t : Time => PathSample.dropProbAt (extractHyper θ) i j t := by
  unfold PathSample.dropProbAt
  have hreg : Measurable fun t : Time => PathSample.linkRegime (extractHyper θ) i j t :=
    (regimeIdx_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le).measurable
  have hm1 : Measurable fun t : Time =>
      -25 / 2 + 3 * PathSample.xiPairNet (extractHyper θ) i j
        + (4 / 5) * θ (.linkRegimeParam i j 26 (PathSample.linkRegime (extractHyper θ) i j t)) :=
    measurable_const.add (measurable_const.mul
      ((measurable_of_countable fun m : ℤ => θ (.linkRegimeParam i j 26 m)).comp hreg))
  have hm2 : Measurable fun t : Time =>
      sigmoid ((1 / 2) * θ (.linkRegimeParam i j 27
        (PathSample.linkRegime (extractHyper θ) i j t))) :=
    measurable_sigmoid.comp (measurable_const.mul
      ((measurable_of_countable fun m : ℤ => θ (.linkRegimeParam i j 27 m)).comp hreg))
  have hm3 : Measurable fun t : Time => Real.tanh (PathSample.linkGP (extractHyper θ) i j 6 t) :=
    continuous_tanh.measurable.comp
      ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)).measurable
  exact measurable_sigmoid.comp (hm1.add (hm2.mul hm3))

private theorem measurable_macFailProb_env (θ : HyperSpace H R) (i j : H) :
    Measurable fun e : Time × Time × Time × Time =>
      PathSample.macFailProb (extractHyper θ) i j e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  unfold PathSample.macFailProb
  have hreg : Measurable fun e : Time × Time × Time × Time =>
      PathSample.linkRegime (extractHyper θ) i j e.1 :=
    (regimeIdx_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le).measurable.comp
      measurable_fst
  have hm1 : Measurable fun e : Time × Time × Time × Time =>
      -16 / 5 + 2 * PathSample.xiPairNet (extractHyper θ) i j
        + (1 / 2) * θ (.linkRegimeParam i j 28
          (PathSample.linkRegime (extractHyper θ) i j e.1)) :=
    measurable_const.add (measurable_const.mul
      ((measurable_of_countable fun m : ℤ => θ (.linkRegimeParam i j 28 m)).comp hreg))
  have hm2 : Measurable fun e : Time × Time × Time × Time =>
      (1 / 2) * Real.tanh (PathSample.linkGP (extractHyper θ) i j 6 e.1) :=
    measurable_const.mul (continuous_tanh.measurable.comp
      (((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)).measurable.comp
        measurable_fst))
  have hm3 : Measurable fun e : Time × Time × Time × Time =>
      (1 / 3) * Real.tanh (PathSample.chGP (extractHyper θ) e.2.1) :=
    measurable_const.mul (continuous_tanh.measurable.comp
      (((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)).measurable.comp
        (measurable_fst.comp measurable_snd)))
  have hm4 : Measurable fun e : Time × Time × Time × Time =>
      (if 0 < e.2.2.1 then (1 : ℝ) else 0) + (if 0 < e.2.2.2 then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_lt measurable_const
        (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
        measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_const
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const
        measurable_const)
  exact measurable_const.mul (measurable_sigmoid.comp (((hm1.add hm2).add hm3).add hm4))

private theorem measurable_macRetrySlot_time (θ : HyperSpace H R) (i j : H) :
    Measurable fun t : Time => PathSample.macRetrySlot (extractHyper θ) i j t :=
  (measurable_of_countable fun m : ℤ =>
    PathSample.logNorm
      (Real.log (5 / 10000) + (11 / 10) * PathSample.xiPairNet (extractHyper θ) i j)
      (7 / 20) (θ (.linkRegimeParam i j 29 m))).comp
    (regimeIdx_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le).measurable

private theorem measurable_pktJitterScale_time (θ : HyperSpace H R) (i j : H) :
    Measurable fun t : Time => pktJitterScale (extractHyper θ) i j t := by
  unfold pktJitterScale
  have hreg : Measurable fun t : Time => PathSample.linkRegime (extractHyper θ) i j t :=
    (regimeIdx_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le).measurable
  have hm1 : Measurable fun t : Time =>
      PathSample.logNorm
        (Real.log (8 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
        (7 / 20) (θ (.linkRegimeParam i j 22 (PathSample.linkRegime (extractHyper θ) i j t))) :=
    (measurable_of_countable fun m : ℤ =>
      PathSample.logNorm
        (Real.log (8 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
        (7 / 20) (θ (.linkRegimeParam i j 22 m))).comp hreg
  have hm2 : Measurable fun t : Time =>
      sigmoid (-1 / 2 + (1 / 2) * θ (.linkRegimeParam i j 23
        (PathSample.linkRegime (extractHyper θ) i j t))) :=
    measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_of_countable fun m : ℤ => θ (.linkRegimeParam i j 23 m)).comp hreg)))
  have hm3 : Measurable fun t : Time => Real.tanh (PathSample.linkGP (extractHyper θ) i j 5 t) :=
    continuous_tanh.measurable.comp
      ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)).measurable
  exact hm1.mul ((hm2.mul hm3).exp)

private def twoPhaseCox (sw : Time → ℝ) (lamSw : ℝ) (load : ℤ → Time → ℝ)
    (mean₁ mean₂ w : ℤ → ℝ) (cell₁ cell₂ : ℤ → Cells) : Time → ℝ :=
  switchedCox sw lamSw
    (fun m u => w m * load m u / (w m * mean₁ m + (1 - w m) * mean₂ m))
    (fun m u => (1 - w m) * load m u / (w m * mean₁ m + (1 - w m) * mean₂ m))
    mean₁ mean₂ (fun m => pausedPath (cell₁ m)) (fun m => pausedPath (cell₂ m))

private theorem measurable_twoPhase_backlog_on {Ω : Type*} [MeasurableSpace Ω]
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {load : ℤ → Time → ℝ} {mean₁ mean₂ w : ℤ → ℝ} {ρ : ℝ}
    (hload_cont : ∀ m, Continuous (load m))
    (hload_nn : ∀ m u, 0 ≤ load m u) (hload_le : ∀ m u, load m u ≤ ρ)
    (hm₁ : ∀ m, 0 < mean₁ m) (hm₂ : ∀ m, 0 < mean₂ m)
    (hw0 : ∀ m, 0 < w m) (hw1 : ∀ m, w m < 1)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun x => cell₁ x m)
    (hcell₂_m : ∀ m, Measurable fun x => cell₂ x m) :
    Measurable fun p : Ω × Time =>
      backlog (twoPhaseCox sw lamSw load mean₁ mean₂ w (cell₁ p.1) (cell₂ p.1)) p.2 := by
  have hμ : ∀ m, 0 < w m * mean₁ m + (1 - w m) * mean₂ m := fun m =>
    add_pos (mul_pos (hw0 m) (hm₁ m)) (mul_pos (sub_pos.mpr (hw1 m)) (hm₂ m))
  exact measurable_switchedCox_backlog hsw0 hswm hlam
    (fun m => (continuous_const.mul (hload_cont m)).div_const _)
    (fun m => (continuous_const.mul (hload_cont m)).div_const _)
    (fun m u => div_nonneg (mul_nonneg (hw0 m).le (hload_nn m u)) (hμ m).le)
    (fun m u => div_nonneg (mul_nonneg (sub_pos.mpr (hw1 m)).le (hload_nn m u)) (hμ m).le)
    (M₁ := fun m => w m * ρ / (w m * mean₁ m + (1 - w m) * mean₂ m))
    (M₂ := fun m => (1 - w m) * ρ / (w m * mean₁ m + (1 - w m) * mean₂ m))
    (fun m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le m u) (hw0 m).le) (hμ m).le)
    (fun m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le m u) (sub_pos.mpr (hw1 m)).le) (hμ m).le)
    (fun m => (hm₁ m).le) (fun m => (hm₂ m).le) hcell₁_m hcell₂_m

private theorem switchedCox_congr {sw : Time → ℝ} {lamSw : ℝ}
    {r₁ r₁' r₂ r₂' : ℤ → Time → ℝ} {μ₁ μ₁' μ₂ μ₂' : ℤ → ℝ}
    {X₁ X₁' X₂ X₂' : ℤ → Time → ℝ}
    (hr₁ : ∀ m u, r₁ m u = r₁' m u) (hr₂ : ∀ m u, r₂ m u = r₂' m u)
    (hμ₁ : ∀ m, μ₁ m = μ₁' m) (hμ₂ : ∀ m, μ₂ m = μ₂' m)
    (hX₁ : ∀ m, X₁ m = X₁' m) (hX₂ : ∀ m, X₂ m = X₂' m) :
    switchedCox sw lamSw r₁ r₂ μ₁ μ₂ X₁ X₂ = switchedCox sw lamSw r₁' r₂' μ₁' μ₂' X₁' X₂' := by
  have h1 : r₁ = r₁' := funext fun m => funext (hr₁ m)
  have h2 : r₂ = r₂' := funext fun m => funext (hr₂ m)
  have h3 : μ₁ = μ₁' := funext hμ₁
  have h4 : μ₂ = μ₂' := funext hμ₂
  have h5 : X₁ = X₁' := funext hX₁
  have h6 : X₂ = X₂' := funext hX₂
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

private theorem measurable_hostPaused_on (θ : HyperSpace H R) (i : H) {T : Set (DynCoord H R)}
    (hhp : ∀ ph m, DynCoord.hostPauseCells i ph m ∈ T) :
    ∃ f : ((c : T) → c.1.Val) × Time → ℝ, Measurable f ∧ ∀ ω t,
      backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) i) t
        = f (fun c => ω c.1, t) := by
  have hf := measurable_twoPhase_backlog_on (Ω := (c : T) → c.1.Val)
    (sw := extractHyper θ (.swHostCells i))
    (lamSw := PathSample.hostSwRate (extractHyper θ) i)
    (load := fun m u => PathSample.hostBlockLoad (extractHyper θ) i m u 0)
    (mean₁ := PathSample.hostPauseMean₁ (extractHyper θ) i)
    (mean₂ := PathSample.hostPauseMean₂ (extractHyper θ) i)
    (w := PathSample.hostPauseWeight (extractHyper θ) i)
    (cell₁ := fun x m => x ⟨.hostPauseCells i 0 m, hhp 0 m⟩)
    (cell₂ := fun x m => x ⟨.hostPauseCells i 1 m, hhp 1 m⟩)
    (pausedPath_zero _) (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
    (ρ := 1 / 4) (fun m => continuous_hostBlockLoad' θ i m 0)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 0)).le)
    (fun m u => (hostBlockLoad_lt_quarter (extractHyper θ) i m u 0).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (fun m => measurable_pi_apply (⟨.hostPauseCells i 0 m, hhp 0 m⟩ : T))
    (fun m => measurable_pi_apply (⟨.hostPauseCells i 1 m, hhp 1 m⟩ : T))
  refine ⟨_, hf, fun ω t => congrArg (fun X => backlog X t) ?_⟩
  unfold PathSample.hostPaused twoPhaseCox
  exact switchedCox_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

private theorem measurable_linkPaused_on (θ : HyperSpace H R) (i j : H) {T : Set (DynCoord H R)}
    (hlp : ∀ ph m, DynCoord.linkPauseCells i j ph m ∈ T) :
    ∃ f : ((c : T) → c.1.Val) × Time → ℝ, Measurable f ∧ ∀ ω t,
      backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j) t
        = f (fun c => ω c.1, t) := by
  have hf := measurable_twoPhase_backlog_on (Ω := (c : T) → c.1.Val)
    (sw := extractHyper θ (.swLinkCells i j))
    (lamSw := PathSample.linkSwRate (extractHyper θ) i j)
    (load := fun m u => PathSample.linkBlockLoad (extractHyper θ) i j m u 0)
    (mean₁ := PathSample.linkPauseMean₁ (extractHyper θ) i j)
    (mean₂ := PathSample.linkPauseMean₂ (extractHyper θ) i j)
    (w := PathSample.linkPauseWeight (extractHyper θ) i j)
    (cell₁ := fun x m => x ⟨.linkPauseCells i j 0 m, hlp 0 m⟩)
    (cell₂ := fun x m => x ⟨.linkPauseCells i j 1 m, hlp 1 m⟩)
    (pausedPath_zero _) (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
    (ρ := 1 / 4) (fun m => continuous_linkBlockLoad' θ i j m 0)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 0)).le)
    (fun m u => (linkBlockLoad_lt_quarter (extractHyper θ) i j m u 0).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (fun m => measurable_pi_apply (⟨.linkPauseCells i j 0 m, hlp 0 m⟩ : T))
    (fun m => measurable_pi_apply (⟨.linkPauseCells i j 1 m, hlp 1 m⟩ : T))
  refine ⟨_, hf, fun ω t => congrArg (fun X => backlog X t) ?_⟩
  unfold PathSample.linkPaused twoPhaseCox
  exact switchedCox_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

private theorem measurable_mediumStorm_on (θ : HyperSpace H R) (i : H) {T : Set (DynCoord H R)}
    (hhs : ∀ ph m, DynCoord.hostStormCells i ph m ∈ T) :
    ∃ f : ((c : T) → c.1.Val) × Time → ℝ, Measurable f ∧ ∀ ω t,
      backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) t
        = f (fun c => ω c.1, t) := by
  have hf := measurable_twoPhase_backlog_on (Ω := (c : T) → c.1.Val)
    (sw := extractHyper θ (.swHostCells i))
    (lamSw := PathSample.hostSwRate (extractHyper θ) i)
    (load := fun m u => PathSample.hostBlockLoad (extractHyper θ) i m u 1)
    (mean₁ := PathSample.hostStormMean₁ (extractHyper θ) i)
    (mean₂ := PathSample.hostStormMean₂ (extractHyper θ) i)
    (w := PathSample.hostStormWeight (extractHyper θ) i)
    (cell₁ := fun x m => x ⟨.hostStormCells i 0 m, hhs 0 m⟩)
    (cell₂ := fun x m => x ⟨.hostStormCells i 1 m, hhs 1 m⟩)
    (pausedPath_zero _) (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
    (ρ := 1 / 4) (fun m => continuous_hostBlockLoad' θ i m 1)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 1)).le)
    (fun m u => (hostBlockLoad_lt_quarter (extractHyper θ) i m u 1).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (fun m => measurable_pi_apply (⟨.hostStormCells i 0 m, hhs 0 m⟩ : T))
    (fun m => measurable_pi_apply (⟨.hostStormCells i 1 m, hhs 1 m⟩ : T))
  refine ⟨_, hf, fun ω t => congrArg (fun X => backlog X t) ?_⟩
  unfold PathSample.mediumStorm twoPhaseCox
  exact switchedCox_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

private theorem measurable_channelStorm_on (θ : HyperSpace H R) {T : Set (DynCoord H R)}
    (hcs : ∀ ph m, DynCoord.chStormCells ph m ∈ T) :
    ∃ f : ((c : T) → c.1.Val) × Time → ℝ, Measurable f ∧ ∀ ω t,
      backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) t
        = f (fun c => ω c.1, t) := by
  have hf := measurable_twoPhase_backlog_on (Ω := (c : T) → c.1.Val)
    (sw := extractHyper θ .swChannelCells)
    (lamSw := PathSample.chSwRate (extractHyper θ))
    (load := channelStormLoad (extractHyper θ))
    (mean₁ := fun m => PathSample.logNorm
      (Real.log (45 / 1000) + (2 / 5) * PathSample.xiCh (extractHyper θ)) (2 / 5)
      (θ (.chRegimeParam 2 m)))
    (mean₂ := fun m => PathSample.logNorm
      (Real.log (350 / 1000) + (2 / 5) * PathSample.xiCh (extractHyper θ)) (2 / 5)
      (θ (.chRegimeParam 3 m)))
    (w := fun m => sigmoid (3 / 2 - (1 / 3) * PathSample.xiCh (extractHyper θ)
      + (1 / 2) * θ (.chRegimeParam 4 m)))
    (cell₁ := fun x m => x ⟨.chStormCells 0 m, hcs 0 m⟩)
    (cell₂ := fun x m => x ⟨.chStormCells 1 m, hcs 1 m⟩)
    (pausedPath_zero _) (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
    (ρ := 1 / 4)
    (fun _ => continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
      (continuous_const.mul (continuous_tanh.comp
        ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)))))))
    (fun m u => (channelStormLoad_pos (extractHyper θ) m u).le)
    (fun m u => (channelStormLoad_lt_quarter (extractHyper θ) m u).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (fun m => measurable_pi_apply (⟨.chStormCells 0 m, hcs 0 m⟩ : T))
    (fun m => measurable_pi_apply (⟨.chStormCells 1 m, hcs 1 m⟩ : T))
  refine ⟨_, hf, fun ω t => congrArg (fun X => backlog X t) ?_⟩
  unfold PathSample.channelStorm twoPhaseCox channelStormLoad
  exact switchedCox_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

private theorem measurable_outage_on (θ : HyperSpace H R) (i j : H) {T : Set (DynCoord H R)}
    (hout : ∀ ph m, DynCoord.outageCells i j ph m ∈ T) :
    ∃ f : ((c : T) → c.1.Val) × Time → ℝ, Measurable f ∧ ∀ ω t,
      backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) t
        = f (fun c => ω c.1, t) := by
  have hf := measurable_twoPhase_backlog_on (Ω := (c : T) → c.1.Val)
    (sw := extractHyper θ (.swLinkCells i j))
    (lamSw := PathSample.linkSwRate (extractHyper θ) i j)
    (load := fun m u => PathSample.linkBlockLoad (extractHyper θ) i j m u 1)
    (mean₁ := PathSample.outageMean₁ (extractHyper θ) i j)
    (mean₂ := PathSample.outageMean₂ (extractHyper θ) i j)
    (w := PathSample.outageWeight (extractHyper θ) i j)
    (cell₁ := fun x m => x ⟨.outageCells i j 0 m, hout 0 m⟩)
    (cell₂ := fun x m => x ⟨.outageCells i j 1 m, hout 1 m⟩)
    (pausedPath_zero _) (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le
    (ρ := 1 / 4) (fun m => continuous_linkBlockLoad' θ i j m 1)
    (fun _ _ => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (softmaxLoad_pos _ 1)).le)
    (fun m u => (linkBlockLoad_lt_quarter (extractHyper θ) i j m u 1).le)
    (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
    (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
    (fun m => measurable_pi_apply (⟨.outageCells i j 0 m, hout 0 m⟩ : T))
    (fun m => measurable_pi_apply (⟨.outageCells i j 1 m, hout 1 m⟩ : T))
  refine ⟨_, hf, fun ω t => congrArg (fun X => backlog X t) ?_⟩
  unfold PathSample.outage twoPhaseCox
  exact switchedCox_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

private theorem measurable_packet_env_on [DecidableEq H] (θ : HyperSpace H R)
    (dep : Deployment H R) (i j : H) (s : Time) {T : Set (DynCoord H R)}
    (hhp : ∀ ph m, DynCoord.hostPauseCells i ph m ∈ T)
    (hlp : ∀ ph m, DynCoord.linkPauseCells i j ph m ∈ T)
    (hhs : ∀ ph m, DynCoord.hostStormCells i ph m ∈ T)
    (hcs : ∀ ph m, DynCoord.chStormCells ph m ∈ T)
    (hps : ∀ z, DynCoord.pairSplitG z ∈ T) :
    ∃ env' : ((c : T) → c.1.Val) → Time × Time × Time × Time,
      Measurable env' ∧ ∀ ω : DynSpace H R,
        let lv := PathSample.leaves (extractHyper θ) (extractDyn ω) i s
        let rel := PathSample.released (extractHyper θ) (extractDyn ω) i j s
        let ct := PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s
        (rel, ct,
          backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) lv,
          backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) ct)
        = env' fun c => ω c.1 := by
  let ΩT := (c : T) → c.1.Val
  obtain ⟨fhp, hfhp_m, hfhp_eq⟩ := measurable_hostPaused_on θ i hhp
  obtain ⟨flp, hflp_m, hflp_eq⟩ := measurable_linkPaused_on θ i j hlp
  obtain ⟨fms, hfms_m, hfms_eq⟩ := measurable_mediumStorm_on θ i hhs
  obtain ⟨fcs, hfcs_m, hfcs_eq⟩ := measurable_channelStorm_on θ hcs
  let lv' : ΩT → Time := fun x => s + fhp (x, s)
  have hlv' : Measurable lv' :=
    measurable_const.add (hfhp_m.comp (measurable_id.prodMk measurable_const))
  let rel' : ΩT → Time := fun x => lv' x + flp (x, lv' x)
  have hrel' : Measurable rel' := hlv'.add (hflp_m.comp (measurable_id.prodMk hlv'))
  let split' : ΩT → ℝ := fun x =>
    if h : i = dep.sender then 1 / 2
    else
      let z := pairOf i dep.sender h
      let eta := PathSample.splitSpread (extractHyper θ) i dep.sender * x ⟨.pairSplitG z, hps z⟩
      if (GenerativeWorld.refOrientation H z).1 = (i, dep.sender)
      then sigmoid eta else sigmoid (-eta)
  have hsplit' : Measurable split' := by
    unfold split'
    by_cases h : i = dep.sender
    · simp only [h, ↓reduceDIte]; exact measurable_const
    · simp only [h, ↓reduceDIte]
      split_ifs
      · exact measurable_sigmoid.comp (by fun_prop)
      · exact measurable_sigmoid.comp (by fun_prop)
  let ct' : ΩT → Time := fun x =>
    lv' x + split' x * PathSample.baseRtt (extractHyper θ) i dep.sender
  have hct' : Measurable ct' := hlv'.add (hsplit'.mul measurable_const)
  refine ⟨fun x => (rel' x, ct' x, fms (x, lv' x), fcs (x, ct' x)),
    hrel'.prodMk (hct'.prodMk ((hfms_m.comp (measurable_id.prodMk hlv')).prodMk
      (hfcs_m.comp (measurable_id.prodMk hct')))), fun ω => ?_⟩
  have hlv : PathSample.leaves (extractHyper θ) (extractDyn ω) i s = lv' (fun c => ω c.1) := by
    dsimp only [lv', PathSample.leaves]; rw [hfhp_eq]
  have hrel :
      PathSample.released (extractHyper θ) (extractDyn ω) i j s = rel' (fun c => ω c.1) := by
    dsimp only [rel', PathSample.released]; rw [hlv, hflp_eq]
  have hsp : PathSample.baseSplit (extractHyper θ) (extractDyn ω) i dep.sender
      = split' (fun c => ω c.1) := rfl
  have hct : PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s
      = ct' (fun c => ω c.1) := by
    dsimp only [ct', PathSample.channelTime]; rw [hlv, hsp]
  dsimp only; rw [hrel, hct, hlv, hfms_eq, hfcs_eq]

private theorem measurable_and_indep_packet_env [DecidableEq H] (θ : HyperSpace H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let env : DynSpace H R → Time × Time × Time × Time := fun ω =>
      let lv := PathSample.leaves (extractHyper θ) (extractDyn ω) i s
      let rel := PathSample.released (extractHyper θ) (extractDyn ω) i j s
      let ct := PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s
      (rel, ct,
        backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) lv,
        backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) ct)
    Measurable env
      ∧ IndepFun (fun ω : DynSpace H R => ω (.pktDropU i j q)) env dynMeasure
      ∧ IndepFun (fun ω : DynSpace H R => ω (.pktMacU i j q)) env dynMeasure
      ∧ IndepFun (fun ω : DynSpace H R => ω (.pktJitExp i j q)) env dynMeasure
      ∧ IndepFun (fun ω : DynSpace H R => (ω (.pktMacU i j q), ω (.pktMacExp i j q)))
          env dynMeasure := by
  intro env
  let T : Set (DynCoord H R) := {c | c ≠ .pktDropU i j q ∧ c ≠ .pktMacU i j q
    ∧ c ≠ .pktJitExp i j q ∧ c ≠ .pktMacExp i j q}
  obtain ⟨env', henv'_m, henv_eq⟩ := measurable_packet_env_on θ dep i j s (T := T)
    (fun _ _ => ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩)
    (fun _ _ => ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩)
    (fun _ _ => ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩)
    (fun _ _ => ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩)
    (fun _ => ⟨(by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩)
  have henv_m : Measurable env := by
    have : env = env' ∘ fun ω (c : T) => ω c.1 := funext henv_eq
    rw [this]; exact henv'_m.comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  refine ⟨henv_m, ?_, ?_, ?_, ?_⟩
  · exact indepFun_dyn_of_disjoint
      (S := {.pktDropU i j q}) (T := T)
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1)
      (f' := fun x => x ⟨.pktDropU i j q, rfl⟩) (g' := env')
      (fun _ => rfl) henv_eq (measurable_pi_apply _) henv'_m
  · exact indepFun_dyn_of_disjoint
      (S := {.pktMacU i j q}) (T := T)
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2.1 h1)
      (f' := fun x => x ⟨.pktMacU i j q, rfl⟩) (g' := env')
      (fun _ => rfl) henv_eq (measurable_pi_apply _) henv'_m
  · exact indepFun_dyn_of_disjoint
      (S := {.pktJitExp i j q}) (T := T)
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2.1 h1)
      (f' := fun x => x ⟨.pktJitExp i j q, rfl⟩) (g' := env')
      (fun _ => rfl) henv_eq (measurable_pi_apply _) henv'_m
  · exact indepFun_dyn_of_disjoint
      (S := {.pktMacU i j q, .pktMacExp i j q}) (T := T)
      (Set.disjoint_left.mpr fun _ h1 h2 => h1.elim h2.2.1 h2.2.2.2)
      (f' := fun x => (x ⟨.pktMacU i j q, Or.inl rfl⟩, x ⟨.pktMacExp i j q, Or.inr rfl⟩))
      (g' := env') (fun _ => rfl) henv_eq
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) henv'_m

/-- **Unconditional per-packet loss probability upper bound (`unified_lost_prob_le`):**
for every `θ : HyperSpace H R` (zero extra hypotheses), decomposes `dynMeasure {PathSample.lost}`
into outage occupancy + exact conditional MAC retry-exhaustion probability `E[p_mac⁵]` + exact
conditional independent drop probability `E[p_drop]` + storm-gated burst-loss occupancy. -/
theorem unified_lost_prob_le [DecidableEq H] (θ : HyperSpace H R) (dep : Deployment H R)
    (i j : H) (s : Time) (q : ℕ) :
    dynMeasure {ω : DynSpace H R |
        PathSample.lost (extractHyper θ) (extractDyn ω) dep i j s q}
      ≤ dynMeasure {ω : DynSpace H R |
          0 < backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j)
            (PathSample.released (extractHyper θ) (extractDyn ω) i j s)}
        + (∫⁻ ω : DynSpace H R, ENNReal.ofReal
            (PathSample.macFailProb (extractHyper θ) i j
              (PathSample.released (extractHyper θ) (extractDyn ω) i j s)
              (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)
              (backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s))
              (backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
                (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)) ^ 5)
            ∂dynMeasure)
        + (∫⁻ ω : DynSpace H R, ENNReal.ofReal
            (PathSample.dropProbAt (extractHyper θ) i j
              (PathSample.released (extractHyper θ) (extractDyn ω) i j s)) ∂dynMeasure)
        + dynMeasure {ω : DynSpace H R |
            (0 < backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)
              ∨ 0 < backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
                (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s))
            ∧ 0 < backlog (PathSample.stormLoss (extractHyper θ) (extractDyn ω) i j)
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)} := by
  obtain ⟨henv_m, hind_drop, hind_mac, -, -⟩ :=
    measurable_and_indep_packet_env θ dep i j s q
  let env : DynSpace H R → Time × Time × Time × Time := fun ω =>
    let lv := PathSample.leaves (extractHyper θ) (extractDyn ω) i s
    let rel := PathSample.released (extractHyper θ) (extractDyn ω) i j s
    let ct := PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s
    (rel, ct,
      backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) lv,
      backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) ct)
  have hmac_eq : dynMeasure {ω : DynSpace H R |
        ω (.pktMacU i j q) < PathSample.macFailProb (extractHyper θ) i j
          (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 ^ 5}
      = ∫⁻ ω, ENNReal.ofReal (PathSample.macFailProb (extractHyper θ) i j
          (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 ^ 5) ∂dynMeasure := by
    let A : Set (ℝ × (Time × Time × Time × Time)) := {z |
      z.1 < PathSample.macFailProb (extractHyper θ) i j z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 5}
    have hA : MeasurableSet A := measurableSet_lt measurable_fst
      (((measurable_macFailProb_env θ i j).comp measurable_snd).pow_const 5)
    change dynMeasure {ω : DynSpace H R | (ω (.pktMacU i j q), env ω) ∈ A} = _
    rw [measure_prod_of_indepFun (measurable_pi_apply _) henv_m hind_mac hA,
      (hasLaw_dynCoord (.pktMacU i j q)).map_eq]
    refine lintegral_congr fun ω => ?_
    have hp0 : 0 ≤ PathSample.macFailProb (extractHyper θ) i j
        (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 :=
      mul_nonneg (by norm_num) (sigmoid_pos _).le
    have hp1 : PathSample.macFailProb (extractHyper θ) i j
        (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 ≤ 1 := by
      unfold PathSample.macFailProb
      exact (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le (by norm_num)).trans (by norm_num)
    exact unitUniform_Iio (pow_le_one₀ hp0 hp1)
  have hdrop_eq : dynMeasure {ω : DynSpace H R |
        ω (.pktDropU i j q) < PathSample.dropProbAt (extractHyper θ) i j (env ω).1}
      = ∫⁻ ω, ENNReal.ofReal (PathSample.dropProbAt (extractHyper θ) i j (env ω).1)
          ∂dynMeasure := by
    let A : Set (ℝ × (Time × Time × Time × Time)) := {z |
      z.1 < PathSample.dropProbAt (extractHyper θ) i j z.2.1}
    have hA : MeasurableSet A := measurableSet_lt measurable_fst
      ((measurable_dropProbAt_time θ i j).comp (measurable_fst.comp measurable_snd))
    change dynMeasure {ω : DynSpace H R | (ω (.pktDropU i j q), env ω) ∈ A} = _
    rw [measure_prod_of_indepFun (measurable_pi_apply _) henv_m hind_drop hA,
      (hasLaw_dynCoord (.pktDropU i j q)).map_eq]
    refine lintegral_congr fun ω => ?_
    change unitUniform (Set.Iio (PathSample.dropProbAt (extractHyper θ) i j (env ω).1)) = _
    exact unitUniform_Iio (sigmoid_lt_one _).le
  have hcov : {ω : DynSpace H R | PathSample.lost (extractHyper θ) (extractDyn ω) dep i j s q}
      ⊆ {ω | 0 < backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) (env ω).1}
        ∪ {ω | ω (.pktMacU i j q) < PathSample.macFailProb (extractHyper θ) i j
            (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 ^ 5}
        ∪ {ω | ω (.pktDropU i j q) < PathSample.dropProbAt (extractHyper θ) i j (env ω).1}
        ∪ {ω | ((0 < (env ω).2.2.1 ∨ 0 < (env ω).2.2.2)
            ∧ 0 < backlog (PathSample.stormLoss (extractHyper θ) (extractDyn ω) i j)
              (PathSample.leaves (extractHyper θ) (extractDyn ω) i s))} := fun ω h => by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4
  refine (measure_mono hcov).trans ?_
  calc dynMeasure _
      ≤ dynMeasure _ + dynMeasure _ := measure_union_le _ _
    _ ≤ (dynMeasure _ + dynMeasure _) + dynMeasure _ := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ((dynMeasure _ + dynMeasure _) + dynMeasure _) + dynMeasure _ :=
        add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = _ := by rw [hmac_eq, hdrop_eq]

/-- Deterministic-given-`θ` base propagation ceiling `(1/2) hostNicScale i + (1/2) hostNicScale j
+ baseRtt i j`, bounding `txNicBase i + rxNicBase j + baseSplit i j * baseRtt i j` everywhere. -/
def basePropCap [DecidableEq H] (θ : HyperPaths H R) (i j : H) : ℝ :=
  (1 / 2) * PathSample.hostNicScale θ i + (1 / 2) * PathSample.hostNicScale θ j
    + PathSample.baseRtt θ i j

theorem baseProp_le_basePropCap [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    PathSample.txNicBase θ ω i + PathSample.rxNicBase θ ω j
      + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j ≤ basePropCap θ i j := by
  unfold PathSample.txNicBase PathSample.rxNicBase basePropCap
  have h1 : (1 / 2) * PathSample.hostNicScale θ i * sigmoid ((1 / 2) * ω (.hostNicSplitG i))
      ≤ (1 / 2) * PathSample.hostNicScale θ i :=
    (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le
      (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)).trans_eq (mul_one _)
  have h2 : (1 / 2) * PathSample.hostNicScale θ j * sigmoid (-(1 / 2) * ω (.hostNicSplitG j))
      ≤ (1 / 2) * PathSample.hostNicScale θ j :=
    (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le
      (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)).trans_eq (mul_one _)
  have h3 : PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j ≤ PathSample.baseRtt θ i j :=
    (mul_le_mul_of_nonneg_right (PathSample.baseSplit_lt_one θ ω i j).le
      (PathSample.baseRtt_pos θ i j).le).trans_eq (one_mul _)
  linarith

/-- **Unconditional delivery-delay union-bound tail (`unified_observed_sub_tail_le`):**
for any `θ : HyperSpace H R` and any budget allocation exceeding `basePropCap θ i j`, decomposes
`dynMeasure {D < PathSample.observed ... i j s q - s}` into the 5 Cox backlog tails, dynamic base
delay tail, exact integrated exponential MAC retry-delay tail, exact integrated exponential
per-packet jitter tail, and shared jitter tails. -/
theorem unified_observed_sub_tail_le [DecidableEq H] (θ : HyperSpace H R) (dep : Deployment H R)
    (i j : H) (s : Time) (q : ℕ)
    {D d_hp d_lp d_hol d_bc d_sb d_chb d_rxp d_dyn d_mac d_txj d_ownj d_pktj d_rxj : ℝ}
    (hd_mac : 0 ≤ d_mac) (hd_pktj : 0 ≤ d_pktj)
    (hD : basePropCap (extractHyper θ) i j + d_hp + d_lp + d_hol + d_bc + d_sb + d_chb + d_rxp
      + d_dyn + d_mac + d_txj + d_ownj + d_pktj + d_rxj ≤ D) :
    dynMeasure {ω : DynSpace H R |
        D < PathSample.observed (extractHyper θ) (extractDyn ω) dep i j s q - s}
      ≤ dynMeasure {ω : DynSpace H R |
          d_hp < backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) i) s}
        + dynMeasure {ω : DynSpace H R |
          d_lp < backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j)
            (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)}
        + dynMeasure {ω : DynSpace H R |
          d_hol < backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j)
            (PathSample.released (extractHyper θ) (extractDyn ω) i j s)}
        + dynMeasure {ω : DynSpace H R |
          d_bc < PathSample.beaconWait (extractHyper θ) (extractDyn ω) i j
            (PathSample.released (extractHyper θ) (extractDyn ω) i j s
              + backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j)
                  (PathSample.released (extractHyper θ) (extractDyn ω) i j s))}
        + dynMeasure {ω : DynSpace H R |
          d_sb < PathSample.stormCouplingAt (extractHyper θ) i
              (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)
            * backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
              (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)}
        + dynMeasure {ω : DynSpace H R |
          d_chb < PathSample.channelCouplingAt (extractHyper θ) i j
              (PathSample.released (extractHyper θ) (extractDyn ω) i j s)
              (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)
            * backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
              (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)}
        + dynMeasure {ω : DynSpace H R |
          d_rxp < backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) j)
            (PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q)}
        + dynMeasure {ω : DynSpace H R |
          d_dyn < PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω) i j
            (PathSample.released (extractHyper θ) (extractDyn ω) i j s)
            (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)}
        + (∫⁻ ω : DynSpace H R, ENNReal.ofReal
            (PathSample.macFailProb (extractHyper θ) i j
                (PathSample.released (extractHyper θ) (extractDyn ω) i j s)
                (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)
                (backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
                  (PathSample.leaves (extractHyper θ) (extractDyn ω) i s))
                (backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
                  (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s))
              * Real.exp (-d_mac / (8 * PathSample.macRetrySlot (extractHyper θ) i j
                  (PathSample.released (extractHyper θ) (extractDyn ω) i j s)))) ∂dynMeasure)
        + dynMeasure {ω : DynSpace H R |
          d_txj < PathSample.txJitter (extractHyper θ) (extractDyn ω) i
            (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)}
        + dynMeasure {ω : DynSpace H R |
          d_ownj < (1
              + (if 0 < backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
                  (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)
                then PathSample.stormJitterFactorAt (extractHyper θ) i
                  (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) else 0)
              + (if 0 < backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
                  (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s)
                then PathSample.channelJitterFactorAt (extractHyper θ) i j
                  (PathSample.released (extractHyper θ) (extractDyn ω) i j s)
                  (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s) else 0))
            * PathSample.ownJitter (extractHyper θ) (extractDyn ω) i j
              (PathSample.released (extractHyper θ) (extractDyn ω) i j s)}
        + (∫⁻ ω : DynSpace H R, ENNReal.ofReal
            (Real.exp (-d_pktj / pktJitterScale (extractHyper θ) i j
              (PathSample.released (extractHyper θ) (extractDyn ω) i j s))) ∂dynMeasure)
        + dynMeasure {ω : DynSpace H R |
          d_rxj < PathSample.rxJitter (extractHyper θ) (extractDyn ω) j
            (PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q)} := by
  obtain ⟨henv_m, -, -, hind_jit, hind_mac⟩ :=
    measurable_and_indep_packet_env θ dep i j s q
  let env : DynSpace H R → Time × Time × Time × Time := fun ω =>
    let lv := PathSample.leaves (extractHyper θ) (extractDyn ω) i s
    let rel := PathSample.released (extractHyper θ) (extractDyn ω) i j s
    let ct := PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i s
    (rel, ct,
      backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) lv,
      backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) ct)
  have hmac_le : dynMeasure {ω : DynSpace H R |
        d_mac < PathSample.macRetryDelay (extractHyper θ) (extractDyn ω) i j
          (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 q}
      ≤ ∫⁻ ω, ENNReal.ofReal (PathSample.macFailProb (extractHyper θ) i j
          (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2
          * Real.exp (-d_mac / (8 * PathSample.macRetrySlot (extractHyper θ) i j (env ω).1)))
          ∂dynMeasure := by
    let A : Set ((ℝ × ℝ) × (Time × Time × Time × Time)) := {z |
      d_mac < macRetryBackoff (PathSample.macFailProb (extractHyper θ) i j
          z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) z.1.1
        * PathSample.macRetrySlot (extractHyper θ) i j z.2.1 * max 0 z.1.2}
    have hA : MeasurableSet A := measurableSet_lt measurable_const
      (((measurable_macRetryBackoff_uncurry.comp
          (((measurable_macFailProb_env θ i j).comp measurable_snd).prodMk
            (measurable_fst.comp measurable_fst))).mul
          ((measurable_macRetrySlot_time θ i j).comp (measurable_fst.comp measurable_snd))).mul
        (measurable_const.max (measurable_snd.comp measurable_fst)))
    change dynMeasure {ω : DynSpace H R |
      ((ω (.pktMacU i j q), ω (.pktMacExp i j q)), env ω) ∈ A} ≤ _
    rw [measure_prod_of_indepFun ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      henv_m hind_mac hA, (hasLaw_pktMacPair i j q).map_eq]
    refine lintegral_mono fun ω => ?_
    have hp0 : 0 ≤ PathSample.macFailProb (extractHyper θ) i j
        (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 :=
      mul_nonneg (by norm_num) (sigmoid_pos _).le
    have hp1 : PathSample.macFailProb (extractHyper θ) i j
        (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 ≤ 1 := by
      unfold PathSample.macFailProb
      exact (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le (by norm_num)).trans (by norm_num)
    change (unitUniform.prod unitExp) {z : ℝ × ℝ |
      d_mac < macRetryBackoff (PathSample.macFailProb (extractHyper θ) i j
          (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2) z.1
        * PathSample.macRetrySlot (extractHyper θ) i j (env ω).1 * max 0 z.2} ≤ _
    exact macRetryBackoff_tail_le hp0 hp1 (PathSample.logNorm_pos _ _ _) hd_mac
  have hpkj_eq : dynMeasure {ω : DynSpace H R |
        d_pktj < PathSample.pktJitter (extractHyper θ) (extractDyn ω) i j (env ω).1 q}
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (-d_pktj
          / pktJitterScale (extractHyper θ) i j (env ω).1)) ∂dynMeasure := by
    let A : Set (ℝ × (Time × Time × Time × Time)) := {z |
      d_pktj < pktJitterScale (extractHyper θ) i j z.2.1 * max 0 z.1}
    have hA : MeasurableSet A := measurableSet_lt measurable_const
      (((measurable_pktJitterScale_time θ i j).comp (measurable_fst.comp measurable_snd)).mul
        (measurable_const.max measurable_fst))
    change dynMeasure {ω : DynSpace H R | (ω (.pktJitExp i j q), env ω) ∈ A} = _
    rw [measure_prod_of_indepFun (measurable_pi_apply _) henv_m hind_jit hA,
      (hasLaw_dynCoord (.pktJitExp i j q)).map_eq]
    refine lintegral_congr fun ω => ?_
    change unitExp {e : ℝ | d_pktj < pktJitterScale (extractHyper θ) i j (env ω).1 * max 0 e} = _
    exact unitExp_scale_tail_eq (pktJitterScale_pos (extractHyper θ) i j (env ω).1) hd_pktj
  let E₁ : Set (DynSpace H R) :=
    {ω | d_hp < backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) i) s}
  let E₂ : Set (DynSpace H R) :=
    {ω | d_lp < backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j)
      (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)}
  let E₂a : Set (DynSpace H R) :=
    {ω | d_hol < backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j)
      (env ω).1}
  let E₂b : Set (DynSpace H R) :=
    {ω | d_bc < PathSample.beaconWait (extractHyper θ) (extractDyn ω) i j
      ((env ω).1 + backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j)
        (env ω).1)}
  let E₃ : Set (DynSpace H R) :=
    {ω | d_sb < PathSample.stormCouplingAt (extractHyper θ) i
      (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) * (env ω).2.2.1}
  let E₄ : Set (DynSpace H R) :=
    {ω | d_chb < PathSample.channelCouplingAt (extractHyper θ) i j (env ω).1 (env ω).2.1
      * (env ω).2.2.2}
  let E₅ : Set (DynSpace H R) :=
    {ω | d_rxp < backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) j)
      (PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q)}
  let E₆ : Set (DynSpace H R) :=
    {ω | d_dyn < PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω) i j
      (env ω).1 (env ω).2.1}
  let E₇ : Set (DynSpace H R) :=
    {ω | d_mac < PathSample.macRetryDelay (extractHyper θ) (extractDyn ω) i j
      (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 q}
  let E₈ : Set (DynSpace H R) :=
    {ω | d_txj < PathSample.txJitter (extractHyper θ) (extractDyn ω) i
      (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)}
  let E₉ : Set (DynSpace H R) :=
    {ω | d_ownj < (1 + (if 0 < (env ω).2.2.1 then PathSample.stormJitterFactorAt (extractHyper θ) i
          (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) else 0)
        + (if 0 < (env ω).2.2.2 then PathSample.channelJitterFactorAt (extractHyper θ) i j
          (env ω).1 (env ω).2.1 else 0))
      * PathSample.ownJitter (extractHyper θ) (extractDyn ω) i j (env ω).1}
  let E₁₀ : Set (DynSpace H R) :=
    {ω | d_pktj < PathSample.pktJitter (extractHyper θ) (extractDyn ω) i j (env ω).1 q}
  let E₁₁ : Set (DynSpace H R) :=
    {ω | d_rxj < PathSample.rxJitter (extractHyper θ) (extractDyn ω) j
      (PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q)}
  have hcov :
      {ω : DynSpace H R | D < PathSample.observed (extractHyper θ) (extractDyn ω) dep i j s q - s}
      ⊆ (((((((((((E₁ ∪ E₂) ∪ E₂a) ∪ E₂b) ∪ E₃) ∪ E₄) ∪ E₅) ∪ E₆) ∪ E₇) ∪ E₈) ∪ E₉)
          ∪ E₁₀) ∪ E₁₁ := by
    intro ω hlt
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, E₂a, E₂b, E₃, E₄, E₅, E₆, E₇, E₈, E₉, E₁₀, E₁₁,
      Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h2a⟩, h2b⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hnot
    have hbp := baseProp_le_basePropCap (extractHyper θ) (extractDyn ω) i j
    have hobs : PathSample.observed (extractHyper θ) (extractDyn ω) dep i j s q - s
        = (PathSample.txNicBase (extractHyper θ) (extractDyn ω) i
            + PathSample.rxNicBase (extractHyper θ) (extractDyn ω) j
            + PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j
                * PathSample.baseRtt (extractHyper θ) i j)
          + backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) i) s
          + backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j)
              (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)
          + backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j) (env ω).1
          + PathSample.beaconWait (extractHyper θ) (extractDyn ω) i j
              ((env ω).1 + backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j)
                (env ω).1)
          + PathSample.stormCouplingAt (extractHyper θ) i
              (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) * (env ω).2.2.1
          + PathSample.channelCouplingAt (extractHyper θ) i j (env ω).1 (env ω).2.1 * (env ω).2.2.2
          + backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) j)
              (PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q)
          + PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω) i j (env ω).1 (env ω).2.1
          + PathSample.macRetryDelay (extractHyper θ) (extractDyn ω) i j
              (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 q
          + PathSample.txJitter (extractHyper θ) (extractDyn ω) i
              (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)
          + (1 + (if 0 < (env ω).2.2.1 then PathSample.stormJitterFactorAt (extractHyper θ) i
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) else 0)
              + (if 0 < (env ω).2.2.2 then PathSample.channelJitterFactorAt (extractHyper θ) i j
                (env ω).1 (env ω).2.1 else 0))
            * PathSample.ownJitter (extractHyper θ) (extractDyn ω) i j (env ω).1
          + PathSample.pktJitter (extractHyper θ) (extractDyn ω) i j (env ω).1 q
          + PathSample.rxJitter (extractHyper θ) (extractDyn ω) j
              (PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q) := by
      have hrel_eq : PathSample.released (extractHyper θ) (extractDyn ω) i j s
          = s + backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) i) s
            + backlog (PathSample.linkPaused (extractHyper θ) (extractDyn ω) i j)
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) := rfl
      have h1_eq : PathSample.observed (extractHyper θ) (extractDyn ω) dep i j s q
          = PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q
            + backlog (PathSample.hostPaused (extractHyper θ) (extractDyn ω) j)
                (PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q) := rfl
      have h2_eq : PathSample.reaches (extractHyper θ) (extractDyn ω) dep i j s q
          = PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q
            + PathSample.rxNicBase (extractHyper θ) (extractDyn ω) j
            + PathSample.rxJitter (extractHyper θ) (extractDyn ω) j
                (PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q) := rfl
      have h3_eq : PathSample.arrivesAtRx (extractHyper θ) (extractDyn ω) dep i j s q
          = (env ω).1
            + backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j) (env ω).1
            + PathSample.beaconWait (extractHyper θ) (extractDyn ω) i j
                ((env ω).1 + backlog (PathSample.macHolPaused (extractHyper θ) (extractDyn ω) i j)
                  (env ω).1)
            + PathSample.txNicBase (extractHyper θ) (extractDyn ω) i
            + PathSample.stormCouplingAt (extractHyper θ) i
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) * (env ω).2.2.1
            + PathSample.channelCouplingAt (extractHyper θ) i j (env ω).1 (env ω).2.1
                * (env ω).2.2.2
            + PathSample.txJitter (extractHyper θ) (extractDyn ω) i
                (PathSample.leaves (extractHyper θ) (extractDyn ω) i s)
            + PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j
                * PathSample.baseRtt (extractHyper θ) i j
            + PathSample.dynBaseDelay (extractHyper θ) (extractDyn ω) i j (env ω).1 (env ω).2.1
            + PathSample.macRetryDelay (extractHyper θ) (extractDyn ω) i j
                (env ω).1 (env ω).2.1 (env ω).2.2.1 (env ω).2.2.2 q
            + (1 + (if 0 < (env ω).2.2.1 then PathSample.stormJitterFactorAt (extractHyper θ) i
                  (PathSample.leaves (extractHyper θ) (extractDyn ω) i s) else 0)
                + (if 0 < (env ω).2.2.2 then PathSample.channelJitterFactorAt (extractHyper θ) i j
                  (env ω).1 (env ω).2.1 else 0))
              * PathSample.ownJitter (extractHyper θ) (extractDyn ω) i j (env ω).1
            + PathSample.pktJitter (extractHyper θ) (extractDyn ω) i j (env ω).1 q := rfl
      have hrel_env : (env ω).1 = PathSample.released (extractHyper θ) (extractDyn ω) i j s := rfl
      linarith
    change D < PathSample.observed (extractHyper θ) (extractDyn ω) dep i j s q - s at hlt
    linarith
  have hu : dynMeasure ((((((((((((E₁ ∪ E₂) ∪ E₂a) ∪ E₂b) ∪ E₃) ∪ E₄) ∪ E₅) ∪ E₆) ∪ E₇) ∪ E₈)
          ∪ E₉) ∪ E₁₀) ∪ E₁₁)
      ≤ dynMeasure E₁ + dynMeasure E₂ + dynMeasure E₂a + dynMeasure E₂b + dynMeasure E₃
        + dynMeasure E₄ + dynMeasure E₅ + dynMeasure E₆ + dynMeasure E₇ + dynMeasure E₈
        + dynMeasure E₉ + dynMeasure E₁₀ + dynMeasure E₁₁ := by
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  refine ((measure_mono hcov).trans hu).trans ?_
  rw [hpkj_eq]
  gcongr

/-! ### 2.4 Finite 2nd moment of per-packet non-Cox delay components over `unifiedMeasure` -/

private theorem indepFun_hyper_of_disjoint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S T : Set (HyperCoord H R)} (hdisj : Disjoint S T)
    {f : HyperSpace H R → α} {g : HyperSpace H R → β}
    {f' : ((c : S) → c.1.Val) → α} {g' : ((c : T) → c.1.Val) → β}
    (hf_eq : ∀ θ, f θ = f' fun c => θ c.1) (hg_eq : ∀ θ, g θ = g' fun c => θ c.1)
    (hf' : Measurable f') (hg' : Measurable g') :
    IndepFun f g (hyperMeasure (H := H) (R := R)) := by
  have hind := (iIndepFun_hyperCoords (H := H) (R := R)).indepFun_set S T hdisj
    (fun c => measurable_pi_apply c)
  have hcomp := hind.comp hf' hg'
  have hfe : f' ∘ (fun θ (c : S) => θ c.1) = f := funext fun θ => (hf_eq θ).symm
  have hge : g' ∘ (fun θ (c : T) => θ c.1) = g := funext fun θ => (hg_eq θ).symm
  rwa [hfe, hge] at hcomp

private theorem lintegral_ofReal_mul_lt_top_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_m : Measurable f)
    (hf2 : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P < ⊤)
    (hg2 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂P < ⊤ := by
  have hle : ∀ ω, ENNReal.ofReal (f ω * g ω)
      ≤ ENNReal.ofReal (f ω ^ 2) + ENNReal.ofReal (g ω ^ 2) := fun ω =>
    (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω + g ω)])).trans
      (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).le
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hm : Measurable fun ω => ENNReal.ofReal (f ω ^ 2) :=
    ENNReal.measurable_ofReal.comp (hf_m.pow_const 2)
  rw [lintegral_add_left hm _]
  exact ENNReal.add_lt_top.mpr ⟨hf2, hg2⟩

private theorem lintegral_exp_gaussian_lt_top {X : HyperSpace H R → ℝ}
    (hL : HasLaw X (gaussianReal 0 1) hyperMeasure) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure < ⊤ := by
  have h1 := hL.lintegral_comp (f := fun g : ℝ => ENNReal.ofReal (Real.exp (0 + a * g) ^ 1))
    (by fun_prop : Measurable fun g : ℝ => ENNReal.ofReal (Real.exp (0 + a * g) ^ 1)).aemeasurable
  simp only [zero_add, pow_one] at h1
  rw [h1]
  simpa using logNorm_lintegral_pow_lt_top 0 a 1

private theorem lintegral_exp_xiNet_lt_top (h : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h))
      ∂hyperMeasure < ⊤ := by
  have hrew : ∀ θ : HyperSpace H R, Real.exp (a * PathSample.xiNet (extractHyper θ) h)
      = Real.exp ((4 / 5 * a) * θ .xiGlobalNet) * Real.exp ((3 / 5 * a) * θ (.xiHostNet h)) := by
    intro θ; unfold PathSample.xiNet; dsimp only [extractHyper, extractHyperCoord, id]
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hrew]
  refine lintegral_ofReal_mul_lt_top_local (by fun_prop) ?_ ?_
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_gaussian_lt_top (hasLaw_hyperCoord .xiGlobalNet) (2 * (4 / 5) * a)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_gaussian_lt_top (hasLaw_hyperCoord (.xiHostNet h)) (2 * (3 / 5) * a)

private theorem lintegral_exp_xiPairNet_lt_top (i j : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
      ∂hyperMeasure < ⊤ := by
  have hle : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
        ≤ ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i))
          + ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j)) := fun θ => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.xiPairNet
    rcases le_total (PathSample.xiNet (extractHyper θ) i)
      (PathSample.xiNet (extractHyper θ) j) with h | h
    · rw [max_eq_right h]; linarith [Real.exp_pos (a * PathSample.xiNet (extractHyper θ) i)]
    · rw [max_eq_left h]; linarith [Real.exp_pos (a * PathSample.xiNet (extractHyper θ) j)]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hm : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i)) := by
    unfold PathSample.xiNet
    show Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a * ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))))
    fun_prop
  rw [lintegral_add_left hm _]
  exact ENNReal.add_lt_top.mpr ⟨lintegral_exp_xiNet_lt_top i a, lintegral_exp_xiNet_lt_top j a⟩

private theorem lintegral_exp_regParam_lt_top {reg : HyperSpace H R → ℤ}
    (hreg_m : Measurable reg) {param : ℤ → HyperSpace H R → ℝ}
    (hparam_m : ∀ m, Measurable (param m))
    (hparam_law : ∀ m, HasLaw (param m) (gaussianReal 0 1) hyperMeasure)
    (hparam_ind : ∀ m, IndepFun (param m) reg hyperMeasure) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * param (reg θ) θ)) ∂hyperMeasure < ⊤ := by
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * param (reg θ) θ))
        = ∑' m : ℤ, ENNReal.ofReal (Real.exp (a * param m θ))
            * ({θ' : HyperSpace H R | reg θ' = m}.indicator 1 θ) := fun θ => by
    rw [tsum_eq_single (reg θ)]
    · simp
    · intro m hm
      rw [Set.indicator_of_notMem (show θ ∉ {θ' | reg θ' = m} from fun h => hm h.symm), mul_zero]
  have hf_m : ∀ m : ℤ, Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a * param m θ)) := fun m =>
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (hparam_m m)).exp)
  have hind_m : ∀ m : ℤ,
      Measurable ({θ' : HyperSpace H R | reg θ' = m}.indicator (1 : HyperSpace H R → ℝ≥0∞)) :=
    fun m => measurable_const.indicator ((measurableSet_singleton m).preimage hreg_m)
  have hprod_m : ∀ m : ℤ, Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a * param m θ))
        * ({θ' : HyperSpace H R | reg θ' = m}.indicator 1 θ) := fun m => (hf_m m).mul (hind_m m)
  simp_rw [hpt]
  rw [lintegral_tsum fun m => (hprod_m m).aemeasurable]
  let C := ENNReal.ofReal (Real.exp (a ^ 2 / 2))
  have hterm : ∀ m : ℤ,
      ∫⁻ θ, ENNReal.ofReal (Real.exp (a * param m θ))
          * ({θ' : HyperSpace H R | reg θ' = m}.indicator 1 θ) ∂hyperMeasure
        = C * hyperMeasure {θ' : HyperSpace H R | reg θ' = m} := fun m => by
    have hind : IndepFun (fun θ => ENNReal.ofReal (Real.exp (a * param m θ)))
        ({θ' : HyperSpace H R | reg θ' = m}.indicator (1 : HyperSpace H R → ℝ≥0∞)) hyperMeasure :=
      (hparam_ind m).comp (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x)))
        (measurable_const.indicator (measurableSet_singleton m))
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf_m m) (hind_m m) hind
    dsimp only [Pi.mul_apply] at hmul
    have hset_m : MeasurableSet {θ' : HyperSpace H R | reg θ' = m} :=
      (measurableSet_singleton m).preimage hreg_m
    rw [hmul, lintegral_indicator_one hset_m]
    congr 1
    have h1 := (hparam_law m).lintegral_comp
      (f := fun g : ℝ => ENNReal.ofReal (Real.exp (0 + a * g) ^ 1))
      (by fun_prop : Measurable fun g : ℝ => ENNReal.ofReal (Real.exp (0 + a * g) ^ 1)).aemeasurable
    simp only [zero_add, pow_one] at h1
    rw [h1]
    simpa [C] using logNorm_lintegral_pow_eq 0 a 1
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ => {θ' : HyperSpace H R | reg θ' = m}) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
  rw [← measure_iUnion hdisj (fun m => (measurableSet_singleton m).preimage hreg_m),
    show (⋃ m : ℤ, {θ' : HyperSpace H R | reg θ' = m}) = Set.univ by ext _; simp,
    measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

private theorem measurable_linkRegime_hyper (i j : H) (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.linkRegime (extractHyper θ) i j t := by
  have heq : (fun θ : HyperSpace H R => PathSample.linkRegime (extractHyper θ) i j t)
      = (fun p : HyperSpace H R × Time =>
          regimeIdx (pausedPath (p.1 (.swLinkCells i j)))
            (Real.exp (Real.log (1 / 300) + 1 * p.1 (.swLinkRateG i j))) p.2)
          ∘ fun θ => (θ, t) := rfl
  rw [heq]
  exact (measurable_regimeIdx_uncurry (Θ := HyperSpace H R)
    (sw := fun θ => pausedPath (θ (.swLinkCells i j)))
    (lamSw := fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)))
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ => pausedPath_rightContinuous _) (by fun_prop)).comp
      (measurable_id.prodMk measurable_const)

private theorem measurable_hostRegime_hyper (h : H) (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h t := by
  have heq : (fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h t)
      = (fun p : HyperSpace H R × Time =>
          regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (Real.exp (Real.log (1 / 300) + 1 * p.1 (.swHostRateG h))) p.2)
          ∘ fun θ => (θ, t) := rfl
  rw [heq]
  exact (measurable_regimeIdx_uncurry (Θ := HyperSpace H R)
    (sw := fun θ => pausedPath (θ (.swHostCells h)))
    (lamSw := fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG h)))
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ => pausedPath_rightContinuous _) (by fun_prop)).comp
      (measurable_id.prodMk measurable_const)

private theorem indepFun_linkRegimeParam_linkRegime (i j : H) (k : Fin 30) (m : ℤ) (t : Time) :
    IndepFun (fun θ : HyperSpace H R => θ (.linkRegimeParam i j k m))
      (fun θ => PathSample.linkRegime (extractHyper θ) i j t) hyperMeasure := by
  let Ssw : Set (HyperCoord H R) := {.swLinkCells i j, .swLinkRateG i j}
  let reg' : ((c : Ssw) → c.1.Val) → ℤ := fun s =>
    regimeIdx (pausedPath (s ⟨.swLinkCells i j, Or.inl rfl⟩))
      (Real.exp (Real.log (1 / 300) + 1 * s ⟨.swLinkRateG i j, Or.inr rfl⟩)) t
  have hreg'_m : Measurable reg' :=
    (measurable_regimeIdx_uncurry (Θ := (c : Ssw) → c.1.Val)
      (sw := fun s => pausedPath (s ⟨.swLinkCells i j, Or.inl rfl⟩))
      (lamSw := fun s => Real.exp (Real.log (1 / 300) + 1 * s ⟨.swLinkRateG i j, Or.inr rfl⟩))
      (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
      (fun _ => pausedPath_rightContinuous _) (by fun_prop)).comp
        (measurable_id.prodMk measurable_const)
  exact indepFun_hyper_of_disjoint (S := {.linkRegimeParam i j k m}) (T := Ssw)
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.elim (fun h => by rw [h1] at h; cases h)
      (fun h => by rw [h1] at h; cases h))
    (f' := fun s => s ⟨.linkRegimeParam i j k m, rfl⟩) (g' := reg')
    (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) hreg'_m

private theorem indepFun_hostRegimeParam_hostRegime (h : H) (k : Fin 18) (m : ℤ) (t : Time) :
    IndepFun (fun θ : HyperSpace H R => θ (.hostRegimeParam h k m))
      (fun θ => PathSample.hostRegime (extractHyper θ) h t) hyperMeasure := by
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  let reg' : ((c : Ssw) → c.1.Val) → ℤ := fun s =>
    regimeIdx (pausedPath (s ⟨.swHostCells h, Or.inl rfl⟩))
      (Real.exp (Real.log (1 / 300) + 1 * s ⟨.swHostRateG h, Or.inr rfl⟩)) t
  have hreg'_m : Measurable reg' :=
    (measurable_regimeIdx_uncurry (Θ := (c : Ssw) → c.1.Val)
      (sw := fun s => pausedPath (s ⟨.swHostCells h, Or.inl rfl⟩))
      (lamSw := fun s => Real.exp (Real.log (1 / 300) + 1 * s ⟨.swHostRateG h, Or.inr rfl⟩))
      (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
      (fun _ => pausedPath_rightContinuous _) (by fun_prop)).comp
        (measurable_id.prodMk measurable_const)
  exact indepFun_hyper_of_disjoint (S := {.hostRegimeParam h k m}) (T := Ssw)
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.elim (fun h => by rw [h1] at h; cases h)
      (fun h => by rw [h1] at h; cases h))
    (f' := fun s => s ⟨.hostRegimeParam h k m, rfl⟩) (g' := reg')
    (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) hreg'_m

private theorem measurable_cumIntensity_hyper
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {rate : HyperSpace H R → ℤ → ℝ}
    (hsw_m : ∀ u, Measurable fun θ => sw θ u)
    (hsw_rc : ∀ θ u, ContinuousWithinAt (sw θ) (Set.Ici u) u)
    (hlam_m : Measurable lamSw)
    (hrate_m : ∀ m, Measurable fun θ => rate θ m) (t : Time) :
    Measurable fun θ : HyperSpace H R => cumIntensity (sw θ) (lamSw θ) (rate θ) t := by
  have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  let F : ℤ × HyperSpace H R → ℝ := fun q => rate q.2 q.1
  have hF : Measurable F := measurable_from_prod_countable_right hrate_m
  have hint_m : Measurable fun p : HyperSpace H R × Time =>
      rate p.1 (regimeIdx (sw p.1) (lamSw p.1) p.2) :=
    hF.comp (hreg.prodMk measurable_fst)
  rcases le_total 0 t with ht | ht
  · have heq : (fun θ : HyperSpace H R => cumIntensity (sw θ) (lamSw θ) (rate θ) t)
        = fun θ => ∫ u, rate θ (regimeIdx (sw θ) (lamSw θ) u)
            ∂(volume.restrict (Set.Ioc 0 t)) := by
      funext θ; unfold cumIntensity; exact intervalIntegral.integral_of_le ht
    rw [heq]; exact hint_m.stronglyMeasurable.integral_prod_right'.measurable
  · have heq : (fun θ : HyperSpace H R => cumIntensity (sw θ) (lamSw θ) (rate θ) t)
        = fun θ => -(∫ u, rate θ (regimeIdx (sw θ) (lamSw θ) u)
            ∂(volume.restrict (Set.Ioc t 0))) := by
      funext θ; unfold cumIntensity
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    rw [heq]; exact hint_m.stronglyMeasurable.integral_prod_right'.measurable.neg

private theorem lintegral_dynExpAtCount_sq {cnt : DynSpace H R → Cells} (hcnt_m : Measurable cnt)
    {expAt : ℤ → DynSpace H R → ℝ} (hexp_m : ∀ k, Measurable (expAt k))
    (hexp_law : ∀ k, HasLaw (expAt k) unitExp dynMeasure)
    (hexp_ind : ∀ k, IndepFun (expAt k) cnt dynMeasure) (c : ℝ) :
    let K : DynSpace H R → ℤ := fun ω => ⌊pausedPath (cnt ω) c⌋
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal ((max 0 (expAt (K ω) ω)) ^ 2) ∂dynMeasure
      = ENNReal.ofReal 2 := by
  intro K
  have hK_m : Measurable K := Int.measurable_floor.comp ((measurable_pausedPath c).comp hcnt_m)
  have hf_m : ∀ n : ℤ, Measurable fun ω : DynSpace H R =>
      ENNReal.ofReal ((max 0 (expAt n ω)) ^ 2) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_const.max (hexp_m n)).pow_const 2)
  have hind_m : ∀ n : ℤ,
      Measurable ({ω' : DynSpace H R | K ω' = n}.indicator (1 : DynSpace H R → ℝ≥0∞)) :=
    fun n => measurable_const.indicator ((measurableSet_singleton n).preimage hK_m)
  have hpt : ∀ ω : DynSpace H R,
      ENNReal.ofReal ((max 0 (expAt (K ω) ω)) ^ 2)
        = ∑' n : ℤ, ENNReal.ofReal ((max 0 (expAt n ω)) ^ 2)
            * ({ω' : DynSpace H R | K ω' = n}.indicator 1 ω) := fun ω => by
    rw [tsum_eq_single (K ω)]
    · simp
    · intro n hn
      rw [Set.indicator_of_notMem (show ω ∉ {ω' | K ω' = n} from fun h => hn h.symm), mul_zero]
  have hprod_m : ∀ n : ℤ, Measurable fun ω : DynSpace H R =>
      ENNReal.ofReal ((max 0 (expAt n ω)) ^ 2)
        * ({ω' : DynSpace H R | K ω' = n}.indicator 1 ω) := fun n => (hf_m n).mul (hind_m n)
  simp_rw [hpt]
  rw [lintegral_tsum fun n => (hprod_m n).aemeasurable]
  have hterm : ∀ n : ℤ,
      ∫⁻ ω, ENNReal.ofReal ((max 0 (expAt n ω)) ^ 2)
          * ({ω' : DynSpace H R | K ω' = n}.indicator 1 ω) ∂dynMeasure
        = ENNReal.ofReal 2 * dynMeasure {ω' : DynSpace H R | K ω' = n} := fun n => by
    have hind : IndepFun (fun ω : DynSpace H R => ENNReal.ofReal ((max 0 (expAt n ω)) ^ 2))
        ({ω' : DynSpace H R | K ω' = n}.indicator (1 : DynSpace H R → ℝ≥0∞)) dynMeasure :=
      (hexp_ind n).comp
        (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ 2))
        (measurable_const.indicator
          ((measurableSet_singleton n).preimage
            (Int.measurable_floor.comp (measurable_pausedPath c))))
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf_m n) (hind_m n) hind
    dsimp only [Pi.mul_apply] at hmul
    have hset_m : MeasurableSet {ω' : DynSpace H R | K ω' = n} :=
      (measurableSet_singleton n).preimage hK_m
    rw [hmul, lintegral_indicator_one hset_m]
    congr 1
    have h1 := (hexp_law n).lintegral_comp (f := fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ 2))
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ 2)).aemeasurable
    rw [h1, unitExp_lintegral_pow 2]; norm_num
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ => {ω' : DynSpace H R | K ω' = n}) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
  rw [← measure_iUnion hdisj (fun n => (measurableSet_singleton n).preimage hK_m),
    show (⋃ n : ℤ, {ω' : DynSpace H R | K ω' = n}) = Set.univ by ext _; simp,
    measure_univ, mul_one]

private structure HasSqMajorant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ f ω
  exists_maj : ∃ F : Ω → ℝ, (∀ ω, f ω ≤ F ω) ∧ Measurable F
    ∧ ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P < ⊤

private theorem HasSqMajorant.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : HasSqMajorant P f) (hg : HasSqMajorant P g) :
    HasSqMajorant P (fun ω => f ω + g ω) := by
  obtain ⟨F, hF_le, hF_m, hF2⟩ := hf.exists_maj
  obtain ⟨G, hG_le, hG_m, hG2⟩ := hg.exists_maj
  refine ⟨fun ω => add_nonneg (hf.nonneg ω) (hg.nonneg ω),
    ⟨fun ω => F ω + G ω, fun ω => add_le_add (hF_le ω) (hG_le ω), hF_m.add hG_m, ?_⟩⟩
  have hle : ∀ ω, ENNReal.ofReal ((F ω + G ω) ^ 2)
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (F ω ^ 2)
        + ENNReal.ofReal 2 * ENNReal.ofReal (G ω ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F ω - G ω)])
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hmF : Measurable fun ω => ENNReal.ofReal 2 * ENNReal.ofReal (F ω ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hF_m.pow_const 2))
  rw [lintegral_add_left hmF _, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF2,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG2⟩

private theorem HasSqMajorant.lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : HasSqMajorant P f) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P < ⊤ := by
  obtain ⟨F, hF_le, -, hF2⟩ := hf.exists_maj
  exact lt_of_le_of_lt (lintegral_mono fun ω =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf.nonneg ω) (hF_le ω) 2)) hF2

private theorem HasSqMajorant.of_hyper {f : UnifiedSpace H R → ℝ} (A : HyperSpace H R → ℝ)
    (hf_nn : ∀ p, 0 ≤ f p) (hf_le : ∀ p, f p ≤ A p.1) (hA_m : Measurable A)
    (hA2 : ∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure < ⊤) :
    HasSqMajorant unifiedMeasure f := by
  refine ⟨hf_nn, ⟨fun p => A p.1, hf_le, hA_m.comp measurable_fst, ?_⟩⟩
  have hm : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p.1 ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hA_m.comp measurable_fst).pow_const 2)
  unfold unifiedMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  simpa [lintegral_const, measure_univ] using hA2

private theorem HasSqMajorant.of_hyper_mul_dynExp {f : UnifiedSpace H R → ℝ}
    (A : HyperSpace H R → ℝ) {expRV : DynSpace H R → ℝ} (hexp_m : Measurable expRV)
    (hexp_law : HasLaw expRV unitExp dynMeasure) (hf_nn : ∀ p, 0 ≤ f p)
    (hf_le : ∀ p, f p ≤ A p.1 * max 0 (expRV p.2)) (hA_m : Measurable A)
    (hA2 : ∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure < ⊤) :
    HasSqMajorant unifiedMeasure f := by
  have he_m : Measurable fun ω : DynSpace H R => max 0 (expRV ω) :=
    measurable_const.max hexp_m
  refine ⟨hf_nn, ⟨fun p => A p.1 * max 0 (expRV p.2), hf_le,
    (hA_m.comp measurable_fst).mul (he_m.comp measurable_snd), ?_⟩⟩
  have hprod_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((A p.1 * max 0 (expRV p.2)) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((hA_m.comp measurable_fst).mul (he_m.comp measurable_snd)).pow_const 2)
  unfold unifiedMeasure
  rw [lintegral_prod _ hprod_m.aemeasurable]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ ω, ENNReal.ofReal ((A θ * max 0 (expRV ω)) ^ 2) ∂dynMeasure
        = ENNReal.ofReal (A θ ^ 2) * ENNReal.ofReal 2 := fun θ => by
    have hrew : ∀ ω, ENNReal.ofReal ((A θ * max 0 (expRV ω)) ^ 2)
        = ENNReal.ofReal (A θ ^ 2) * ENNReal.ofReal ((max 0 (expRV ω)) ^ 2) := fun ω => by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h1 := hexp_law.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ 2))
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ 2)).aemeasurable
    rw [h1, unitExp_lintegral_pow 2]; norm_num
  simp_rw [hinner]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top hA2 ENNReal.ofReal_lt_top

private theorem HasSqMajorant.of_hyper_mul_dynExpAtCount {f : UnifiedSpace H R → ℝ}
    (A clk : HyperSpace H R → ℝ) {cnt : DynSpace H R → Cells} (hcnt_m : Measurable cnt)
    {expAt : ℤ → DynSpace H R → ℝ} (hexp_m : ∀ k, Measurable (expAt k))
    (hexp_law : ∀ k, HasLaw (expAt k) unitExp dynMeasure)
    (hexp_ind : ∀ k, IndepFun (expAt k) cnt dynMeasure) (hf_nn : ∀ p, 0 ≤ f p)
    (hf_le : ∀ p, f p ≤ A p.1 * max 0 (expAt ⌊pausedPath (cnt p.2) (clk p.1)⌋ p.2))
    (hA_m : Measurable A) (hclk_m : Measurable clk)
    (hA2 : ∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure < ⊤) :
    HasSqMajorant unifiedMeasure f := by
  let K : UnifiedSpace H R → ℤ := fun p => ⌊pausedPath (cnt p.2) (clk p.1)⌋
  have hK_m : Measurable K := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
    ((hcnt_m.comp measurable_snd).prodMk (hclk_m.comp measurable_fst)))
  let E : ℤ × DynSpace H R → ℝ := fun q => max 0 (expAt q.1 q.2)
  have hE_m : Measurable E := measurable_from_prod_countable_right fun k =>
    measurable_const.max (hexp_m k)
  have hF_m : Measurable fun p : UnifiedSpace H R => A p.1 * E (K p, p.2) :=
    (hA_m.comp measurable_fst).mul (hE_m.comp (hK_m.prodMk measurable_snd))
  refine ⟨hf_nn, ⟨fun p => A p.1 * E (K p, p.2), hf_le, hF_m, ?_⟩⟩
  have hprod_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((A p.1 * E (K p, p.2)) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hF_m.pow_const 2)
  unfold unifiedMeasure
  rw [lintegral_prod _ hprod_m.aemeasurable]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ ω, ENNReal.ofReal ((A θ * E (K (θ, ω), ω)) ^ 2) ∂dynMeasure
        = ENNReal.ofReal (A θ ^ 2) * ENNReal.ofReal 2 := fun θ => by
    have hrew : ∀ ω, ENNReal.ofReal ((A θ * E (K (θ, ω), ω)) ^ 2)
        = ENNReal.ofReal (A θ ^ 2) * ENNReal.ofReal (E (K (θ, ω), ω) ^ 2) := fun ω => by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hrew]
    have hEm : Measurable fun ω : DynSpace H R => ENNReal.ofReal (E (K (θ, ω), ω) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((hE_m.comp ((hK_m.comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_id)).pow_const 2)
    rw [lintegral_const_mul _ hEm]
    exact congrArg (ENNReal.ofReal (A θ ^ 2) * ·)
      (lintegral_dynExpAtCount_sq hcnt_m hexp_m hexp_law hexp_ind (clk θ))
  simp_rw [hinner]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top hA2 ENNReal.ofReal_lt_top

private theorem lintegral_linkRegimeScale_sq_lt_top (i j : H) (k : Fin 30) (t : Time)
    (c₀ a σ : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
      ((Real.exp c₀ * PathSample.logNorm (a * PathSample.xiPairNet (extractHyper θ) i j) σ
        (θ (.linkRegimeParam i j k (PathSample.linkRegime (extractHyper θ) i j t)))) ^ 2)
      ∂hyperMeasure < ⊤ := by
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal ((Real.exp c₀ * PathSample.logNorm
          (a * PathSample.xiPairNet (extractHyper θ) i j) σ
        (θ (.linkRegimeParam i j k (PathSample.linkRegime (extractHyper θ) i j t)))) ^ 2)
        = ENNReal.ofReal (Real.exp (2 * c₀))
          * ENNReal.ofReal (Real.exp ((2 * a) * PathSample.xiPairNet (extractHyper θ) i j)
            * Real.exp ((2 * σ) * θ (.linkRegimeParam i j k
                (PathSample.linkRegime (extractHyper θ) i j t)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; unfold PathSample.logNorm
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_ofReal_mul_lt_top_local (by
      show Measurable fun θ : HyperSpace H R => Real.exp ((2 * a) *
        max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
          ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)))
      fun_prop) ?_ ?_)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_xiPairNet_lt_top i j (2 * 2 * a)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_regParam_lt_top (measurable_linkRegime_hyper i j t)
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j k m))
      (fun m => hasLaw_hyperCoord (.linkRegimeParam i j k m))
      (fun m => indepFun_linkRegimeParam_linkRegime i j k m t) (2 * 2 * σ)

private theorem lintegral_hostRegimeScale_sq_lt_top (h : H) (k : Fin 18) (t : Time)
    (c₀ a σ : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
      ((Real.exp c₀ * PathSample.logNorm (a * PathSample.xiNet (extractHyper θ) h) σ
        (θ (.hostRegimeParam h k (PathSample.hostRegime (extractHyper θ) h t)))) ^ 2)
      ∂hyperMeasure < ⊤ := by
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal ((Real.exp c₀ * PathSample.logNorm (a * PathSample.xiNet (extractHyper θ) h) σ
        (θ (.hostRegimeParam h k (PathSample.hostRegime (extractHyper θ) h t)))) ^ 2)
        = ENNReal.ofReal (Real.exp (2 * c₀))
          * ENNReal.ofReal (Real.exp ((2 * a) * PathSample.xiNet (extractHyper θ) h)
            * Real.exp ((2 * σ) * θ (.hostRegimeParam h k
                (PathSample.hostRegime (extractHyper θ) h t)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; unfold PathSample.logNorm
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_ofReal_mul_lt_top_local (by
      show Measurable fun θ : HyperSpace H R => Real.exp ((2 * a) *
        ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h)))
      fun_prop) ?_ ?_)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_xiNet_lt_top h (2 * 2 * a)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_regParam_lt_top (measurable_hostRegime_hyper h t)
      (fun m => measurable_pi_apply (HyperCoord.hostRegimeParam h k m))
      (fun m => hasLaw_hyperCoord (.hostRegimeParam h k m))
      (fun m => indepFun_hostRegimeParam_hostRegime h k m t) (2 * 2 * σ)

private theorem measurable_linkRegimeScale (i j : H) (k : Fin 30) (t : Time) (c₀ a σ : ℝ) :
    Measurable fun θ : HyperSpace H R =>
      Real.exp c₀ * PathSample.logNorm (a * PathSample.xiPairNet (extractHyper θ) i j) σ
        (θ (.linkRegimeParam i j k (PathSample.linkRegime (extractHyper θ) i j t))) := by
  let F : ℤ × HyperSpace H R → ℝ := fun q =>
    Real.exp c₀ * PathSample.logNorm (a * PathSample.xiPairNet (extractHyper q.2) i j) σ
      (q.2 (.linkRegimeParam i j k q.1))
  have hF : Measurable F := measurable_from_prod_countable_right fun m => by
    show Measurable fun θ : HyperSpace H R => Real.exp c₀ * Real.exp (a *
      max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
        ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
      + σ * θ (.linkRegimeParam i j k m))
    fun_prop
  have heq : (fun θ : HyperSpace H R =>
        Real.exp c₀ * PathSample.logNorm (a * PathSample.xiPairNet (extractHyper θ) i j) σ
          (θ (.linkRegimeParam i j k (PathSample.linkRegime (extractHyper θ) i j t))))
      = F ∘ fun θ => (PathSample.linkRegime (extractHyper θ) i j t, θ) := rfl
  rw [heq]
  exact hF.comp ((measurable_linkRegime_hyper i j t).prodMk measurable_id)

private theorem measurable_hostRegimeScale (h : H) (k : Fin 18) (t : Time) (c₀ a σ : ℝ) :
    Measurable fun θ : HyperSpace H R =>
      Real.exp c₀ * PathSample.logNorm (a * PathSample.xiNet (extractHyper θ) h) σ
        (θ (.hostRegimeParam h k (PathSample.hostRegime (extractHyper θ) h t))) := by
  let F : ℤ × HyperSpace H R → ℝ := fun q =>
    Real.exp c₀ * PathSample.logNorm (a * PathSample.xiNet (extractHyper q.2) h) σ
      (q.2 (.hostRegimeParam h k q.1))
  have hF : Measurable F := measurable_from_prod_countable_right fun m => by
    show Measurable fun θ : HyperSpace H R => Real.exp c₀ * Real.exp (a *
      ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h))
      + σ * θ (.hostRegimeParam h k m))
    fun_prop
  have heq : (fun θ : HyperSpace H R =>
        Real.exp c₀ * PathSample.logNorm (a * PathSample.xiNet (extractHyper θ) h) σ
          (θ (.hostRegimeParam h k (PathSample.hostRegime (extractHyper θ) h t))))
      = F ∘ fun θ => (PathSample.hostRegime (extractHyper θ) h t, θ) := rfl
  rw [heq]
  exact hF.comp ((measurable_hostRegime_hyper h t).prodMk measurable_id)

private theorem hasSqMajorant_nicBase (h : H) (f : UnifiedSpace H R → ℝ)
    (hnn : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ (1 / 2) * PathSample.hostNicScale (extractHyper p.1) h) :
    HasSqMajorant unifiedMeasure f := by
  refine HasSqMajorant.of_hyper (fun θ => (1 / 2) * PathSample.hostNicScale (extractHyper θ) h)
    hnn hle (by
      show Measurable fun θ : HyperSpace H R =>
        (1 / 2) * Real.exp (Real.log (1 / 20000) + (1 / 2) * ((4 / 5) * θ .xiGlobalNet
          + (3 / 5) * θ (.xiHostNet h)) + (2 / 5) * θ (.hostNicScaleG h))
      fun_prop) ?_
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (((1 / 2) * PathSample.hostNicScale (extractHyper θ) h) ^ 2)
        = ENNReal.ofReal (((1 / 2) * Real.exp (Real.log (1 / 20000))) ^ 2)
          * ENNReal.ofReal (Real.exp (1 * PathSample.xiNet (extractHyper θ) h)
            * Real.exp ((4 / 5) * θ (.hostNicScaleG h))) := fun θ => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; unfold PathSample.hostNicScale PathSample.logNorm
    dsimp only [extractHyper, extractHyperCoord, id]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  simp_rw [hrew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_ofReal_mul_lt_top_local (by
      show Measurable fun θ : HyperSpace H R =>
        Real.exp (1 * ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h)))
      fun_prop) ?_ ?_)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_xiNet_lt_top h (2 * 1)
  · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact lintegral_exp_gaussian_lt_top (hasLaw_hyperCoord (.hostNicScaleG h)) (2 * (4 / 5))

private theorem hasSqMajorant_baseSplit_baseRtt [DecidableEq H] (i j : H) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
        * PathSample.baseRtt (extractHyper p.1) i j := by
  have hbr_m : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    unfold PathSample.baseRtt
    by_cases h : i = j
    · simp only [h, ↓reduceDIte]; exact measurable_const
    · simp only [h, ↓reduceDIte]
      show Measurable fun θ : HyperSpace H R => Real.exp (Real.log (1 / 1000) + (7 / 5) *
        (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
          + (7 / 20) * θ (.xiPairRoute (pairOf i j h)))
        + (7 / 20) * θ (.pairBaseRttG (pairOf i j h)))
      fun_prop
  refine HasSqMajorant.of_hyper (fun θ => PathSample.baseRtt (extractHyper θ) i j)
    (fun p => mul_nonneg (PathSample.baseSplit_pos _ _ i j).le (PathSample.baseRtt_pos _ i j).le)
    (fun p => (mul_le_mul_of_nonneg_right (PathSample.baseSplit_lt_one _ _ i j).le
      (PathSample.baseRtt_pos _ i j).le).trans_eq (one_mul _)) hbr_m ?_
  unfold PathSample.baseRtt
  by_cases h : i = j
  · simp [h]; norm_num
  · simp only [h, ↓reduceDIte]
    set z := pairOf i j h
    have hrew : ∀ θ : HyperSpace H R,
        ENNReal.ofReal ((PathSample.logNorm (Real.log (1 / 1000) + (7 / 5) *
            (PathSample.xiPairNet (extractHyper θ) i j
              + (7 / 20) * extractHyper θ (.xiPairRoute z)))
            (7 / 20) (extractHyper θ (.pairBaseRttG z))) ^ 2)
          = ENNReal.ofReal (Real.exp (2 * Real.log (1 / 1000)))
            * ENNReal.ofReal (Real.exp ((14 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
              * (Real.exp ((49 / 50) * θ (.xiPairRoute z))
                * Real.exp ((7 / 10) * θ (.pairBaseRttG z)))) := fun θ => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; unfold PathSample.logNorm; dsimp only [extractHyper, extractHyperCoord, id]
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_ofReal_mul_lt_top_local (by
        show Measurable fun θ : HyperSpace H R => Real.exp ((14 / 5) *
          max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)))
        fun_prop) ?_ ?_)
    · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
      exact lintegral_exp_xiPairNet_lt_top i j (2 * (14 / 5))
    · simp_rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
      refine lintegral_ofReal_mul_lt_top_local (by fun_prop) ?_ ?_
      · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
        exact lintegral_exp_gaussian_lt_top (hasLaw_hyperCoord (.xiPairRoute z)) (2 * 2 * (49 / 50))
      · simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
        exact lintegral_exp_gaussian_lt_top (hasLaw_hyperCoord (.pairBaseRttG z)) (2 * 2 * (7 / 10))

private theorem hasSqMajorant_dynBaseDelay [DecidableEq H] (i j : H) (t_rel t_ct : Time) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.dynBaseDelay (extractHyper p.1) (extractDyn p.2) i j t_rel t_ct := by
  have hp1 : HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.logNorm
        (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j) (7 / 20)
        (p.1 (.linkRegimeParam i j 15 (PathSample.linkRegime (extractHyper p.1) i j t_rel)))
        * unitMod (PathSample.pairGP (extractHyper p.1) i j t_ct) :=
    HasSqMajorant.of_hyper
      (fun θ => Real.exp (Real.log (4 / 100000))
        * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
            (θ (.linkRegimeParam i j 15 (PathSample.linkRegime (extractHyper θ) i j t_rel))))
      (fun _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (unitMod_pos _).le)
      (fun p => ((mul_le_mul_of_nonneg_left
          (unitMod_lt_one (PathSample.pairGP (extractHyper p.1) i j t_ct)).le
          (PathSample.logNorm_pos _ _ _).le).trans_eq (mul_one _)).trans_eq (by
        unfold PathSample.logNorm; rw [← Real.exp_add]; congr 1; ring))
      (measurable_linkRegimeScale i j 15 t_rel (Real.log (4 / 100000)) (8 / 5) (7 / 20))
      (lintegral_linkRegimeScale_sq_lt_top i j 15 t_rel (Real.log (4 / 100000)) (8 / 5) (7 / 20))
  have hp2 : HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.logNorm
        (Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j
          + (3 / 10) * PathSample.xiPair (extractHyper p.1) i j)) (7 / 20)
        (p.1 (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper p.1) i j t_rel)))
        * unitMod (PathSample.linkGP (extractHyper p.1) i j 3 t_rel) := by
    let A : HyperSpace H R → ℝ := fun θ =>
      Real.exp ((12 / 25) * PathSample.xiPair (extractHyper θ) i j)
        * (Real.exp (Real.log (2 / 100000))
          * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
              (θ (.linkRegimeParam i j 16 (PathSample.linkRegime (extractHyper θ) i j t_rel))))
    have hxiP_m : Measurable fun θ : HyperSpace H R =>
        Real.exp ((12 / 25) * PathSample.xiPair (extractHyper θ) i j) := by
      unfold PathSample.xiPair
      by_cases h : i = j
      · simp only [h, ↓reduceDIte]; exact measurable_const
      · simp only [h, ↓reduceDIte]; dsimp only [extractHyper, extractHyperCoord, id]; fun_prop
    refine HasSqMajorant.of_hyper A
      (fun _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (unitMod_pos _).le)
      (fun p => ((mul_le_mul_of_nonneg_left
          (unitMod_lt_one (PathSample.linkGP (extractHyper p.1) i j 3 t_rel)).le
          (PathSample.logNorm_pos _ _ _).le).trans_eq (mul_one _)).trans_eq (by
        dsimp only [A]; unfold PathSample.logNorm; rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring))
      (hxiP_m.mul
        (measurable_linkRegimeScale i j 16 t_rel (Real.log (2 / 100000)) (8 / 5) (7 / 20)))
      ?_
    have hrew : ∀ θ, A θ ^ 2 = Real.exp ((24 / 25) * PathSample.xiPair (extractHyper θ) i j)
        * (Real.exp (Real.log (2 / 100000))
          * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
              (θ (.linkRegimeParam i j 16
                (PathSample.linkRegime (extractHyper θ) i j t_rel)))) ^ 2 :=
      fun θ => by dsimp only [A]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    simp_rw [hrew]
    refine lintegral_ofReal_mul_lt_top_local (by
      unfold PathSample.xiPair
      by_cases h : i = j
      · simp only [h, ↓reduceDIte]; exact measurable_const
      · simp only [h, ↓reduceDIte]; dsimp only [extractHyper, extractHyperCoord, id]
        fun_prop) ?_ ?_
    · unfold PathSample.xiPair
      by_cases h : i = j
      · simp [h]
      · simp only [h, ↓reduceDIte, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
        dsimp only [extractHyper, extractHyperCoord, id]
        exact lintegral_exp_gaussian_lt_top (hasLaw_hyperCoord (.xiPairRoute (pairOf i j h)))
          (2 * (24 / 25))
    · have h4 : ∀ θ : HyperSpace H R,
          ((Real.exp (Real.log (2 / 100000))
            * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
                (θ (.linkRegimeParam i j 16
                  (PathSample.linkRegime (extractHyper θ) i j t_rel)))) ^ 2) ^ 2
          = (Real.exp (2 * Real.log (2 / 100000))
            * PathSample.logNorm ((16 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 10)
                (θ (.linkRegimeParam i j 16
                  (PathSample.linkRegime (extractHyper θ) i j t_rel)))) ^ 2 :=
        fun θ => by
          unfold PathSample.logNorm
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
            ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
            ← Real.exp_natCast_mul]
          congr 1; congr 1; push_cast; ring
      simp_rw [h4]
      exact lintegral_linkRegimeScale_sq_lt_top i j 16 t_rel (2 * Real.log (2 / 100000))
        (16 / 5) (7 / 10)
  have hp3 : HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.logNorm
        (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j) (7 / 20)
        (p.1 (.linkRegimeParam i j 18 (PathSample.linkRegime (extractHyper p.1) i j t_rel)))
        * max 0 (p.2 (.routeJumpExp i j ⌊pausedPath (p.2 (.routeJumpCount i j))
            (cumIntensity (extractHyper p.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p.1) i j)
              (PathSample.routeJumpRate (extractHyper p.1) i j) t_rel)⌋)) :=
    HasSqMajorant.of_hyper_mul_dynExpAtCount
      (fun θ => Real.exp (Real.log (4 / 100000))
        * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
            (θ (.linkRegimeParam i j 18 (PathSample.linkRegime (extractHyper θ) i j t_rel))))
      (fun θ => cumIntensity (extractHyper θ (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper θ) i j)
        (PathSample.routeJumpRate (extractHyper θ) i j) t_rel)
      (cnt := fun ω => ω (.routeJumpCount i j)) (measurable_pi_apply _)
      (expAt := fun k ω => ω (.routeJumpExp i j k)) (fun _ => measurable_pi_apply _)
      (fun k => hasLaw_dynCoord (.routeJumpExp i j k))
      (fun k => (iIndepFun_dynCoords (H := H) (R := R)).indepFun (by intro h; cases h))
      (fun _ => mul_nonneg (PathSample.logNorm_pos _ _ _).le (le_max_left _ _))
      (fun p => le_of_eq (by
        congr 1; unfold PathSample.logNorm; rw [← Real.exp_add]; congr 1; ring))
      (measurable_linkRegimeScale i j 18 t_rel (Real.log (4 / 100000)) (8 / 5) (7 / 20))
      (measurable_cumIntensity_hyper
        (sw := fun θ => pausedPath (θ (.swLinkCells i j)))
        (lamSw := fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)))
        (rate := fun θ m => Real.exp (Real.log (1 / 120) + (4 / 5) * θ (.linkRegimeParam i j 17 m)))
        (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
        (fun _ => pausedPath_rightContinuous _) (by fun_prop) (fun m => by fun_prop) t_rel)
      (lintegral_linkRegimeScale_sq_lt_top i j 18 t_rel (Real.log (4 / 100000)) (8 / 5) (7 / 20))
  exact (hp1.add hp2).add hp3

private theorem hasSqMajorant_macRetryDelay (i j : H) (t_rel t_ct sb chb : Time) (q : ℕ) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.macRetryDelay (extractHyper p.1) (extractDyn p.2) i j t_rel t_ct sb chb q :=
  HasSqMajorant.of_hyper_mul_dynExp
    (fun θ => Real.exp (Real.log 8 + Real.log (5 / 10000))
      * PathSample.logNorm ((11 / 10) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
          (θ (.linkRegimeParam i j 29 (PathSample.linkRegime (extractHyper θ) i j t_rel))))
    (expRV := fun ω => ω (.pktMacExp i j q)) (measurable_pi_apply _)
    (hasLaw_dynCoord (.pktMacExp i j q))
    (fun _ => PathSample.macRetryDelay_nonneg _ _ _ _ _ _ _ _ _)
    (fun p => by
      unfold PathSample.macRetryDelay PathSample.macRetrySlot PathSample.logNorm
      dsimp only [extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
      have h8 : Real.exp (Real.log 8 + Real.log (5 / 10000))
          = 8 * Real.exp (Real.log (5 / 10000)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      have hsc : Real.exp (Real.log 8 + Real.log (5 / 10000))
          * Real.exp ((11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j
            + (7 / 20) * p.1 (.linkRegimeParam i j 29
                (PathSample.linkRegime (extractHyper p.1) i j t_rel)))
          = 8 * Real.exp (Real.log (5 / 10000)
            + (11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j
            + (7 / 20) * p.1 (.linkRegimeParam i j 29
                (PathSample.linkRegime (extractHyper p.1) i j t_rel))) := by
        rw [h8, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hsc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (macRetryBackoff_le _ _)
        (Real.exp_pos _).le) (le_max_left _ _))
    (measurable_linkRegimeScale i j 29 t_rel (Real.log 8 + Real.log (5 / 10000)) (11 / 10) (7 / 20))
    (lintegral_linkRegimeScale_sq_lt_top i j 29 t_rel (Real.log 8 + Real.log (5 / 10000))
      (11 / 10) (7 / 20))

private theorem hasSqMajorant_ownJitter (i j : H) (t_rel : Time) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.ownJitter (extractHyper p.1) (extractDyn p.2) i j t_rel := by
  have hclk_m : Measurable fun θ : HyperSpace H R =>
      cumIntensity (extractHyper θ (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper θ) i j)
        (PathSample.ownJitRate (extractHyper θ) i j) t_rel := by
    have heq : (fun θ : HyperSpace H R => cumIntensity (extractHyper θ (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper θ) i j)
          (PathSample.ownJitRate (extractHyper θ) i j) t_rel)
        = fun θ => cumIntensity (pausedPath (θ (.swLinkCells i j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)))
          (fun m => Real.exp (Real.log 15 + (1 / 2) *
            max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (2 / 5) * θ (.linkRegimeParam i j 19 m))) t_rel := rfl
    rw [heq]
    exact measurable_cumIntensity_hyper
      (sw := fun θ => pausedPath (θ (.swLinkCells i j)))
      (lamSw := fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)))
      (rate := fun θ m => Real.exp (Real.log 15 + (1 / 2) *
        max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
          ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
        + (2 / 5) * θ (.linkRegimeParam i j 19 m)))
      (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
      (fun _ => pausedPath_rightContinuous _) (by fun_prop) (fun m => by fun_prop) t_rel
  exact HasSqMajorant.of_hyper_mul_dynExpAtCount
    (fun θ => Real.exp (1 + Real.log (1 / 10000))
      * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
          (θ (.linkRegimeParam i j 20 (PathSample.linkRegime (extractHyper θ) i j t_rel))))
    (fun θ => cumIntensity (extractHyper θ (.swLinkCells i j))
      (PathSample.linkSwRate (extractHyper θ) i j)
      (PathSample.ownJitRate (extractHyper θ) i j) t_rel)
    (cnt := fun ω => ω (.ownJitCount i j)) (measurable_pi_apply _)
    (expAt := fun k ω => ω (.ownJitExp i j k)) (fun _ => measurable_pi_apply _)
    (fun k => hasLaw_dynCoord (.ownJitExp i j k))
    (fun k => (iIndepFun_dynCoords (H := H) (R := R)).indepFun (by intro h; cases h))
    (fun _ => PathSample.ownJitter_nonneg _ _ _ _ _)
    (fun p => by
      unfold PathSample.ownJitter PathSample.logNorm
      dsimp only [extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hv : Real.exp (sigmoid (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j 21
            (PathSample.linkRegime (extractHyper p.1) i j t_rel)))
          * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 4 t_rel)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by
          have := (abs_le.mp (abs_tanh_le_one (PathSample.linkGP (extractHyper p.1) i j 4 t_rel))).2
          nlinarith [sigmoid_pos (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j 21
            (PathSample.linkRegime (extractHyper p.1) i j t_rel))),
            sigmoid_lt_one (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j 21
              (PathSample.linkRegime (extractHyper p.1) i j t_rel)))])
      refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    (measurable_linkRegimeScale i j 20 t_rel (1 + Real.log (1 / 10000)) (8 / 5) (7 / 20))
    hclk_m
    (lintegral_linkRegimeScale_sq_lt_top i j 20 t_rel (1 + Real.log (1 / 10000)) (8 / 5) (7 / 20))

private theorem hasSqMajorant_pktJitter (i j : H) (t_rel : Time) (q : ℕ) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t_rel q :=
  HasSqMajorant.of_hyper_mul_dynExp
    (fun θ => Real.exp (1 + Real.log (8 / 100000))
      * PathSample.logNorm ((8 / 5) * PathSample.xiPairNet (extractHyper θ) i j) (7 / 20)
          (θ (.linkRegimeParam i j 22 (PathSample.linkRegime (extractHyper θ) i j t_rel))))
    (expRV := fun ω => ω (.pktJitExp i j q)) (measurable_pi_apply _)
    (hasLaw_dynCoord (.pktJitExp i j q))
    (fun _ => PathSample.pktJitter_nonneg _ _ _ _ _ _)
    (fun p => by
      unfold PathSample.pktJitter PathSample.logNorm
      dsimp only [extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hv : Real.exp (sigmoid (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j 23
            (PathSample.linkRegime (extractHyper p.1) i j t_rel)))
          * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 5 t_rel)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by
          have := (abs_le.mp (abs_tanh_le_one (PathSample.linkGP (extractHyper p.1) i j 5 t_rel))).2
          nlinarith [sigmoid_pos (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j 23
            (PathSample.linkRegime (extractHyper p.1) i j t_rel))),
            sigmoid_lt_one (-1 / 2 + (1 / 2) * p.1 (.linkRegimeParam i j 23
              (PathSample.linkRegime (extractHyper p.1) i j t_rel)))])
      refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    (measurable_linkRegimeScale i j 22 t_rel (1 + Real.log (8 / 100000)) (8 / 5) (7 / 20))
    (lintegral_linkRegimeScale_sq_lt_top i j 22 t_rel (1 + Real.log (8 / 100000)) (8 / 5) (7 / 20))

private theorem hasSqMajorant_txJitter (i : H) (t_lv : Time) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.txJitter (extractHyper p.1) (extractDyn p.2) i t_lv := by
  have hclk_m : Measurable fun θ : HyperSpace H R =>
      cumIntensity (extractHyper θ (.swHostCells i))
        (PathSample.hostSwRate (extractHyper θ) i)
        (PathSample.txJitRate (extractHyper θ) i) t_lv := by
    have heq : (fun θ : HyperSpace H R => cumIntensity (extractHyper θ (.swHostCells i))
          (PathSample.hostSwRate (extractHyper θ) i)
          (PathSample.txJitRate (extractHyper θ) i) t_lv)
        = fun θ => cumIntensity (pausedPath (θ (.swHostCells i)))
          (Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG i)))
          (fun m => Real.exp (Real.log 10 + (1 / 2) *
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            + (2 / 5) * θ (.hostRegimeParam i 10 m))) t_lv := rfl
    rw [heq]
    exact measurable_cumIntensity_hyper
      (sw := fun θ => pausedPath (θ (.swHostCells i)))
      (lamSw := fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG i)))
      (rate := fun θ m => Real.exp (Real.log 10 + (1 / 2) *
        ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
        + (2 / 5) * θ (.hostRegimeParam i 10 m)))
      (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
      (fun _ => pausedPath_rightContinuous _) (by fun_prop) (fun m => by fun_prop) t_lv
  exact HasSqMajorant.of_hyper_mul_dynExpAtCount
    (fun θ => Real.exp (1 + Real.log (8 / 100000))
      * PathSample.logNorm ((8 / 5) * PathSample.xiNet (extractHyper θ) i) (7 / 20)
          (θ (.hostRegimeParam i 11 (PathSample.hostRegime (extractHyper θ) i t_lv))))
    (fun θ => cumIntensity (extractHyper θ (.swHostCells i))
      (PathSample.hostSwRate (extractHyper θ) i)
      (PathSample.txJitRate (extractHyper θ) i) t_lv)
    (cnt := fun ω => ω (.txJitCount i)) (measurable_pi_apply _)
    (expAt := fun k ω => ω (.txJitExp i k)) (fun _ => measurable_pi_apply _)
    (fun k => hasLaw_dynCoord (.txJitExp i k))
    (fun k => (iIndepFun_dynCoords (H := H) (R := R)).indepFun (by intro h; cases h))
    (fun _ => PathSample.txJitter_nonneg _ _ _ _)
    (fun p => by
      unfold PathSample.txJitter PathSample.logNorm
      dsimp only [extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hv : Real.exp (sigmoid (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam i 12
            (PathSample.hostRegime (extractHyper p.1) i t_lv)))
          * Real.tanh (PathSample.hostGP (extractHyper p.1) i 2 t_lv)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by
          have := (abs_le.mp (abs_tanh_le_one (PathSample.hostGP (extractHyper p.1) i 2 t_lv))).2
          nlinarith [sigmoid_pos (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam i 12
            (PathSample.hostRegime (extractHyper p.1) i t_lv))),
            sigmoid_lt_one (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam i 12
              (PathSample.hostRegime (extractHyper p.1) i t_lv)))])
      refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    (measurable_hostRegimeScale i 11 t_lv (1 + Real.log (8 / 100000)) (8 / 5) (7 / 20))
    hclk_m
    (lintegral_hostRegimeScale_sq_lt_top i 11 t_lv (1 + Real.log (8 / 100000)) (8 / 5) (7 / 20))

private theorem hasSqMajorant_rxJitter (j : H) (t_arr : Time) :
    HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.rxJitter (extractHyper p.1) (extractDyn p.2) j t_arr := by
  have hclk_m : Measurable fun θ : HyperSpace H R =>
      cumIntensity (extractHyper θ (.swHostCells j))
        (PathSample.hostSwRate (extractHyper θ) j)
        (PathSample.rxJitRate (extractHyper θ) j) t_arr := by
    have heq : (fun θ : HyperSpace H R => cumIntensity (extractHyper θ (.swHostCells j))
          (PathSample.hostSwRate (extractHyper θ) j)
          (PathSample.rxJitRate (extractHyper θ) j) t_arr)
        = fun θ => cumIntensity (pausedPath (θ (.swHostCells j)))
          (Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG j)))
          (fun m => Real.exp (Real.log 10 + (1 / 2) *
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (2 / 5) * θ (.hostRegimeParam j 13 m))) t_arr := rfl
    rw [heq]
    exact measurable_cumIntensity_hyper
      (sw := fun θ => pausedPath (θ (.swHostCells j)))
      (lamSw := fun θ => Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG j)))
      (rate := fun θ m => Real.exp (Real.log 10 + (1 / 2) *
        ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
        + (2 / 5) * θ (.hostRegimeParam j 13 m)))
      (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
      (fun _ => pausedPath_rightContinuous _) (by fun_prop) (fun m => by fun_prop) t_arr
  exact HasSqMajorant.of_hyper_mul_dynExpAtCount
    (fun θ => Real.exp (1 + Real.log (8 / 100000))
      * PathSample.logNorm ((8 / 5) * PathSample.xiNet (extractHyper θ) j) (7 / 20)
          (θ (.hostRegimeParam j 14 (PathSample.hostRegime (extractHyper θ) j t_arr))))
    (fun θ => cumIntensity (extractHyper θ (.swHostCells j))
      (PathSample.hostSwRate (extractHyper θ) j)
      (PathSample.rxJitRate (extractHyper θ) j) t_arr)
    (cnt := fun ω => ω (.rxJitCount j)) (measurable_pi_apply _)
    (expAt := fun k ω => ω (.rxJitExp j k)) (fun _ => measurable_pi_apply _)
    (fun k => hasLaw_dynCoord (.rxJitExp j k))
    (fun k => (iIndepFun_dynCoords (H := H) (R := R)).indepFun (by intro h; cases h))
    (fun _ => PathSample.rxJitter_nonneg _ _ _ _)
    (fun p => by
      unfold PathSample.rxJitter PathSample.logNorm
      dsimp only [extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      have hv : Real.exp (sigmoid (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam j 15
            (PathSample.hostRegime (extractHyper p.1) j t_arr)))
          * Real.tanh (PathSample.hostGP (extractHyper p.1) j 3 t_arr)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by
          have := (abs_le.mp (abs_tanh_le_one (PathSample.hostGP (extractHyper p.1) j 3 t_arr))).2
          nlinarith [sigmoid_pos (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam j 15
            (PathSample.hostRegime (extractHyper p.1) j t_arr))),
            sigmoid_lt_one (-1 / 2 + (1 / 2) * p.1 (.hostRegimeParam j 15
              (PathSample.hostRegime (extractHyper p.1) j t_arr)))])
      refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    (measurable_hostRegimeScale j 14 t_arr (1 + Real.log (8 / 100000)) (8 / 5) (7 / 20))
    hclk_m
    (lintegral_hostRegimeScale_sq_lt_top j 14 t_arr (1 + Real.log (8 / 100000)) (8 / 5) (7 / 20))

/-- **Finite 2nd moment of per-packet non-Cox delay components over `unifiedMeasure`
(`unified_observed_sub_sq_lintegral_lt_top`):** proves
`∫⁻ (txNicBase + rxNicBase + baseSplit * baseRtt + dynBaseDelay + macRetryDelay + ownJitter
  + pktJitter + txJitter + rxJitter)² ∂unifiedMeasure < ⊤` unconditionally across the full
hierarchical hyperprior and dynamic process product measure. -/
theorem unified_observed_sub_sq_lintegral_lt_top [DecidableEq H] (i j : H)
    (t_lv t_rel t_ct t_arr sb chb : Time) (q : ℕ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
      ((PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) i
        + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j
        + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
            * PathSample.baseRtt (extractHyper p.1) i j
        + PathSample.dynBaseDelay (extractHyper p.1) (extractDyn p.2) i j t_rel t_ct
        + PathSample.macRetryDelay (extractHyper p.1) (extractDyn p.2) i j t_rel t_ct sb chb q
        + PathSample.ownJitter (extractHyper p.1) (extractDyn p.2) i j t_rel
        + PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t_rel q
        + PathSample.txJitter (extractHyper p.1) (extractDyn p.2) i t_lv
        + PathSample.rxJitter (extractHyper p.1) (extractDyn p.2) j t_arr) ^ 2)
      ∂unifiedMeasure < ⊤ := by
  have h1 : HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) i :=
    hasSqMajorant_nicBase i _ (fun p => (PathSample.txNicBase_pos _ _ i).le) fun p =>
      (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)).trans_eq (mul_one _)
  have h2 : HasSqMajorant unifiedMeasure fun p : UnifiedSpace H R =>
      PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j :=
    hasSqMajorant_nicBase j _ (fun p => (PathSample.rxNicBase_pos _ _ j).le) fun p =>
      (mul_le_mul_of_nonneg_left (sigmoid_lt_one _).le
        (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)).trans_eq (mul_one _)
  exact ((((((((h1.add h2).add (hasSqMajorant_baseSplit_baseRtt i j)).add
    (hasSqMajorant_dynBaseDelay i j t_rel t_ct)).add
    (hasSqMajorant_macRetryDelay i j t_rel t_ct sb chb q)).add
    (hasSqMajorant_ownJitter i j t_rel)).add
    (hasSqMajorant_pktJitter i j t_rel q)).add
    (hasSqMajorant_txJitter i t_lv)).add
    (hasSqMajorant_rxJitter j t_arr)).lt_top

end PacketLossAndDelayBounds

/-! ## Section 3 — MDS-FEC `(fecK + fecParities, fecK)` + paced ARQ block recovery bounds -/

section MdsFecArqBounds

/-- **Pure combinatorial / union-bound MDS-FEC recovery theorem
(`mdsFec_group_fail_prob_le_of_inter`):** if `n = k + r` symbol failure events satisfy the
`(r + 1)`-wise intersection bound `P (⋂ i ∈ S, {fail i = true}) ≤ p ^ (r + 1)` for every
`(r + 1)`-subset `S` (holding under independence or negative association), then the probability
that strictly more than `r` symbols fail is at most `((k + r).choose (r + 1) : ℝ) * p ^ (r + 1)`.
-/
theorem mdsFec_group_fail_prob_le_of_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k r : ℕ} {p : ℝ} {fail : Fin (k + r) → Ω → Bool}
    (hinter : ∀ S ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard (r + 1),
      P (⋂ i ∈ S, {ω | fail i ω = true}) ≤ ENNReal.ofReal (p ^ (r + 1))) :
    P {ω | r < (Finset.univ.filter fun i : Fin (k + r) => fail i ω = true).card}
      ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p ^ (r + 1)) := by
  have heq : {ω | r < (Finset.univ.filter fun i : Fin (k + r) => fail i ω = true).card}
      = {ω | ¬ MdsFecRecoverable (fun i => fail i ω)} := by
    ext ω; simp [MdsFecRecoverable, Unisono.Solutions.Optimal.V2.mdsErasureCount]
  rw [heq, mdsFec_unrecovered_eq_biUnion]
  refine ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hinter)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Independent MDS-FEC `(k + r, k)` block failure probability bound
(`mdsFec_group_fail_prob_le`):** if `n = k + r` independent symbol failure events each have
probability `≤ p`, then the probability that strictly more than `r` symbols fail is at most
`((k + r).choose (r + 1) : ℝ) * p ^ (r + 1)`. -/
theorem mdsFec_group_fail_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k r : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {fail : Fin (k + r) → Ω → Bool} (hind : iIndepFun fail P)
    (hfail : ∀ i : Fin (k + r), P {ω | fail i ω = true} ≤ ENNReal.ofReal p) :
    P {ω | r < (Finset.univ.filter fun i : Fin (k + r) => fail i ω = true).card}
      ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p ^ (r + 1)) := by
  have heq : {ω | r < (Finset.univ.filter fun i : Fin (k + r) => fail i ω = true).card}
      = {ω | ¬ MdsFecRecoverable (fun i => fail i ω)} := by
    ext ω; simp [MdsFecRecoverable, Unisono.Solutions.Optimal.V2.mdsErasureCount]
  rw [heq]
  exact mdsFec_block_unrecovered_le hp hind hfail

/-- **Combined `(fecK + fecParities, fecK)` MDS-FEC + `m`-attempt ARQ unrecovered block bound
(`mdsFec_arq_block_miss_prob_le`):** if the initial `fecK + fecParities` coded symbols and `m`
additional independent ARQ retransmission attempts all fail independently with probability `≤ p`,
then the probability that the block remains unrecovered (strictly more than `fecParities` initial
symbols lost AND all `m` ARQ attempts lost) is at most
`((fecK + fecParities).choose (fecParities + 1) : ℝ) * p ^ (fecParities + 1 + m)`. -/
theorem mdsFec_arq_block_miss_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {fecK fecParities m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {failFec : Fin (fecK + fecParities) → Ω → Bool} {failArq : Fin m → Ω → Bool}
    (hind : iIndepFun (Sum.elim failFec failArq) P)
    (hFec : ∀ i : Fin (fecK + fecParities), P {ω | failFec i ω = true} ≤ ENNReal.ofReal p)
    (hArq : ∀ j : Fin m, P {ω | failArq j ω = true} ≤ ENNReal.ofReal p) :
    P {ω | fecParities < (Finset.univ.filter fun i : Fin (fecK + fecParities) =>
          failFec i ω = true).card
        ∧ ∀ j : Fin m, failArq j ω = true}
      ≤ ENNReal.ofReal
          (((fecK + fecParities).choose (fecParities + 1) : ℝ) * p ^ (fecParities + 1 + m)) := by
  let inlE : Fin (fecK + fecParities) ↪ Fin (fecK + fecParities) ⊕ Fin m :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : Fin m ↪ Fin (fecK + fecParities) ⊕ Fin m := ⟨Sum.inr, Sum.inr_injective⟩
  let PCard := (Finset.univ : Finset (Fin (fecK + fecParities))).powersetCard (fecParities + 1)
  let U : Finset (Fin (fecK + fecParities)) → Finset (Fin (fecK + fecParities) ⊕ Fin m) :=
    fun S => S.map inlE ∪ Finset.univ.map inrE
  have heq : {ω | fecParities < (Finset.univ.filter fun i : Fin (fecK + fecParities) =>
          failFec i ω = true).card
        ∧ ∀ j : Fin m, failArq j ω = true}
      = ⋃ S ∈ PCard, ⋂ x ∈ U S, (Sum.elim failFec failArq x) ⁻¹' {true} := by
    have hfec : {ω | fecParities < (Finset.univ.filter fun i : Fin (fecK + fecParities) =>
          failFec i ω = true).card}
        = {ω | ¬ MdsFecRecoverable (fun i => failFec i ω)} := by
      ext ω; simp [MdsFecRecoverable, Unisono.Solutions.Optimal.V2.mdsErasureCount]
    ext ω
    have hmem : (fecParities < (Finset.univ.filter fun i : Fin (fecK + fecParities) =>
          failFec i ω = true).card)
        ↔ ω ∈ ⋃ S ∈ PCard, ⋂ i ∈ S, {ω | failFec i ω = true} := by
      rw [← mdsFec_unrecovered_eq_biUnion, ← hfec]; rfl
    simp only [Set.mem_ofPred_eq, hmem, Set.mem_iUnion, Set.mem_iInter, U, Finset.mem_union,
      Finset.mem_map, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨S, hS, hF⟩, hA⟩ => ⟨S, hS, fun x hx => by
        rcases hx with ⟨i, hi, rfl⟩ | ⟨j, -, rfl⟩
        · exact hF i hi
        · exact hA j⟩,
      fun ⟨S, hS, hall⟩ => ⟨⟨S, hS, fun i hi => hall (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩)⟩,
        fun j => hall (Sum.inr j) (Or.inr ⟨j, Finset.mem_univ j, rfl⟩)⟩⟩
  rw [heq]
  refine ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
  rw [hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton true)]
  have hdisj : Disjoint (S.map inlE) (Finset.univ.map inrE) := Finset.disjoint_left.mpr
    fun _ h1 h2 => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h2
      dsimp only [inlE, inrE, Function.Embedding.coeFn_mk] at hj; cases hj
  have hcard : (U S).card = fecParities + 1 + m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      (Finset.mem_powersetCard.mp hS).2, Finset.card_univ, Fintype.card_fin]
  exact (Finset.prod_le_prod (g := fun _ => ENNReal.ofReal p) fun x _ => by
    cases x with | inl i => exact hFec i | inr j => exact hArq j).trans_eq
    (by rw [Finset.prod_const, hcard, ENNReal.ofReal_pow hp])

/-- **MDS-FEC + ARQ strictly beats `NoArq` (pure MDS-FEC, `m = 0`):** whenever `1 ≤ fecK`,
`1 ≤ m`, and `0 < p < 1`. -/
theorem mdsFec_arq_strictly_beats_noArq {fecK fecParities m : ℕ} (hk : 1 ≤ fecK) (hm : 1 ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((fecK + fecParities).choose (fecParities + 1) : ℝ) * p ^ (fecParities + 1 + m)
      < ((fecK + fecParities).choose (fecParities + 1) : ℝ) * p ^ (fecParities + 1) :=
  hybridFecArq_drop_lt_pureFec hk hm hp0 hp1

/-- **MDS-FEC + ARQ strictly beats `NoFec` (pure ARQ, `p ^ m`):** whenever `0 < p` and the
initial `(fecK + fecParities, fecK)` MDS-FEC failure bound is `< 1`. -/
theorem mdsFec_arq_strictly_beats_noFec {fecK fecParities m : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hfec : ((fecK + fecParities).choose (fecParities + 1) : ℝ) * p ^ (fecParities + 1) < 1) :
    ((fecK + fecParities).choose (fecParities + 1) : ℝ) * p ^ (fecParities + 1 + m) < p ^ m :=
  hybridFecArq_drop_lt_pureArq hp0 hfec

/-- **Clean no-outage, no-storm, bounded-drop/MAC-rate event** on link `(i, j)` across a family
of send times `sendAt : ι → Time`. Depends exclusively on non-packet dynamic coordinates. -/
def unifiedCleanBlockEvent [DecidableEq H] {ι : Type*} (θ : HyperSpace H R)
    (dep : Deployment H R) (i j : H) (sendAt : ι → Time) (p_drop p_mac : ℝ) :
    Set (DynSpace H R) :=
  {ω : DynSpace H R | ∀ a : ι,
    let lv := PathSample.leaves (extractHyper θ) (extractDyn ω) i (sendAt a)
    let rel := PathSample.released (extractHyper θ) (extractDyn ω) i j (sendAt a)
    let ct := PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i (sendAt a)
    ¬ 0 < backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) rel
      ∧ ¬ 0 < backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) lv
      ∧ ¬ 0 < backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) ct
      ∧ PathSample.dropProbAt (extractHyper θ) i j rel ≤ p_drop
      ∧ PathSample.macFailProb (extractHyper θ) i j rel ct 0 0 ≤ p_mac}

private def pktEnvCoords (i j : H) : Set (DynCoord H R) :=
  {c : DynCoord H R | (∀ q, c ≠ .pktDropU i j q) ∧ (∀ q, c ≠ .pktMacU i j q)}

private def pktDropMacCoords (i j : H) : Set (DynCoord H R) :=
  {c : DynCoord H R | (∃ q, c = .pktDropU i j q) ∨ (∃ q, c = .pktMacU i j q)}

private theorem disjoint_pktEnv_pktDropMac (i j : H) :
    Disjoint (pktEnvCoords (H := H) (R := R) i j) (pktDropMacCoords i j) :=
  Set.disjoint_left.mpr fun _ ⟨hnd, hnm⟩ h2 => by
    rcases h2 with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact hnd q rfl
    · exact hnm q rfl

private theorem measurable_unifiedCleanBlockEvent_on [DecidableEq H] {ι : Type*} [Fintype ι]
    (θ : HyperSpace H R) (dep : Deployment H R) (i j : H) (sendAt : ι → Time)
    (p_drop p_mac : ℝ) :
    ∃ A : Set ((c : pktEnvCoords (H := H) (R := R) i j) → c.1.Val), MeasurableSet A ∧
      unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac
        = (fun ω (c : pktEnvCoords i j) => ω c.1) ⁻¹' A := by
  let T := pktEnvCoords (H := H) (R := R) i j
  let ΩT := (c : T) → c.1.Val
  have hhp : ∀ ph m, DynCoord.hostPauseCells i ph m ∈ T :=
    fun _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hlp : ∀ ph m, DynCoord.linkPauseCells i j ph m ∈ T :=
    fun _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hhs : ∀ ph m, DynCoord.hostStormCells i ph m ∈ T :=
    fun _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hcs : ∀ ph m, DynCoord.chStormCells ph m ∈ T :=
    fun _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hps : ∀ z, DynCoord.pairSplitG z ∈ T :=
    fun _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hout : ∀ ph m, DynCoord.outageCells i j ph m ∈ T :=
    fun _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨fout, hfout_m, hfout_eq⟩ := measurable_outage_on θ i j hout
  have hstep : ∀ a : ι, ∃ Aa : Set ΩT, MeasurableSet Aa ∧
      {ω : DynSpace H R |
        let lv := PathSample.leaves (extractHyper θ) (extractDyn ω) i (sendAt a)
        let rel := PathSample.released (extractHyper θ) (extractDyn ω) i j (sendAt a)
        let ct := PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i (sendAt a)
        ¬ 0 < backlog (PathSample.outage (extractHyper θ) (extractDyn ω) i j) rel
          ∧ ¬ 0 < backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i) lv
          ∧ ¬ 0 < backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω)) ct
          ∧ PathSample.dropProbAt (extractHyper θ) i j rel ≤ p_drop
          ∧ PathSample.macFailProb (extractHyper θ) i j rel ct 0 0 ≤ p_mac}
      = (fun ω (c : T) => ω c.1) ⁻¹' Aa := fun a => by
    obtain ⟨env', henv'_m, henv'_eq⟩ :=
      measurable_packet_env_on θ dep i j (sendAt a) hhp hlp hhs hcs hps
    have hrel_m : Measurable fun x : ΩT => (env' x).1 := measurable_fst.comp henv'_m
    have hct_m : Measurable fun x : ΩT => (env' x).2.1 :=
      measurable_fst.comp (measurable_snd.comp henv'_m)
    have hsb_m : Measurable fun x : ΩT => (env' x).2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp henv'_m))
    have hchb_m : Measurable fun x : ΩT => (env' x).2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp henv'_m))
    have hout_m : Measurable fun x : ΩT => fout (x, (env' x).1) :=
      hfout_m.comp (measurable_id.prodMk hrel_m)
    have hdrop_m : Measurable fun x : ΩT => PathSample.dropProbAt (extractHyper θ) i j (env' x).1 :=
      (measurable_dropProbAt_time θ i j).comp hrel_m
    have hmac_m : Measurable fun x : ΩT =>
        PathSample.macFailProb (extractHyper θ) i j (env' x).1 (env' x).2.1 0 0 :=
      (measurable_macFailProb_env θ i j).comp
        (hrel_m.prodMk (hct_m.prodMk (measurable_const.prodMk measurable_const)))
    let Aa : Set ΩT := {x | ¬ 0 < fout (x, (env' x).1)}
      ∩ {x | ¬ 0 < (env' x).2.2.1}
      ∩ {x | ¬ 0 < (env' x).2.2.2}
      ∩ {x | PathSample.dropProbAt (extractHyper θ) i j (env' x).1 ≤ p_drop}
      ∩ {x | PathSample.macFailProb (extractHyper θ) i j (env' x).1 (env' x).2.1 0 0 ≤ p_mac}
    refine ⟨Aa, ((((measurableSet_lt measurable_const hout_m).compl.inter
      (measurableSet_lt measurable_const hsb_m).compl).inter
      (measurableSet_lt measurable_const hchb_m).compl).inter
      (measurableSet_le hdrop_m measurable_const)).inter
      (measurableSet_le hmac_m measurable_const), ?_⟩
    ext ω
    have he := henv'_eq ω
    have hrel_eq : PathSample.released (extractHyper θ) (extractDyn ω) i j (sendAt a)
        = (env' fun c => ω c.1).1 := congrArg Prod.fst he
    have hct_eq : PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i (sendAt a)
        = (env' fun c => ω c.1).2.1 := congrArg (fun p => p.2.1) he
    have hsb_eq : backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
          (PathSample.leaves (extractHyper θ) (extractDyn ω) i (sendAt a))
        = (env' fun c => ω c.1).2.2.1 := congrArg (fun p => p.2.2.1) he
    have hchb_eq : backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
          (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i (sendAt a))
        = (env' fun c => ω c.1).2.2.2 := congrArg (fun p => p.2.2.2) he
    have hout_eq := hfout_eq ω
      (PathSample.released (extractHyper θ) (extractDyn ω) i j (sendAt a))
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Aa, Set.mem_inter_iff]
    rw [hout_eq, hchb_eq, hrel_eq, hct_eq, hsb_eq]
    tauto
  choose Aa hAa_m hAa_eq using hstep
  refine ⟨⋂ a : ι, Aa a, MeasurableSet.iInter hAa_m, ?_⟩
  ext ω
  simp only [unifiedCleanBlockEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter]
  exact forall_congr' fun a => by
    have h := congrFun (congrArg Membership.mem (hAa_eq a)) ω
    exact iff_of_eq (by simpa only [Set.mem_ofPred_eq, Set.mem_preimage] using h)

private theorem unified_clean_cond_and_joint_le [DecidableEq H] {ι : Type*} [Fintype ι]
    (θ : HyperSpace H R) (dep : Deployment H R) (i j : H) (sendAt : ι → Time)
    (p_drop p_mac : ℝ) {E B : Set (DynSpace H R)}
    (hB : ∃ B' : Set ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val),
      MeasurableSet B' ∧ B = (fun ω (c : pktDropMacCoords i j) => ω c.1) ⁻¹' B')
    (hsub : unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac ∩ E
      ⊆ unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac ∩ B) :
    let clean := unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac
    ProbabilityTheory.cond dynMeasure clean E ≤ dynMeasure B
      ∧ dynMeasure (clean ∩ E) ≤ dynMeasure B := by
  intro clean
  obtain ⟨A, hA_m, hA_eq⟩ :=
    measurable_unifiedCleanBlockEvent_on θ dep i j sendAt p_drop p_mac
  obtain ⟨B', hB'_m, hB_eq⟩ := hB
  have hclean_m : MeasurableSet clean := by
    rw [show clean = (fun ω (c : pktEnvCoords i j) => ω c.1) ⁻¹' A from hA_eq]
    exact hA_m.preimage (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hind := indepFun_dyn_of_disjoint (H := H) (R := R) (disjoint_pktEnv_pktDropMac i j)
    (f := fun ω (c : pktEnvCoords i j) => ω c.1)
    (g := fun ω (c : pktDropMacCoords i j) => ω c.1)
    (f' := id) (g' := id) (fun _ => rfl) (fun _ => rfl) measurable_id measurable_id
  have hmul : dynMeasure (clean ∩ B) = dynMeasure clean * dynMeasure B := by
    rw [show clean = (fun ω (c : pktEnvCoords i j) => ω c.1) ⁻¹' A from hA_eq, hB_eq]
    exact hind.measure_inter_preimage_eq_mul A B' hA_m hB'_m
  have hjoint : dynMeasure (clean ∩ E) ≤ dynMeasure B := by
    calc dynMeasure (clean ∩ E) ≤ dynMeasure (clean ∩ B) := measure_mono hsub
      _ = dynMeasure clean * dynMeasure B := hmul
      _ ≤ 1 * dynMeasure B := mul_le_mul_of_nonneg_right prob_le_one bot_le
      _ = dynMeasure B := one_mul _
  refine ⟨?_, hjoint⟩
  rw [ProbabilityTheory.cond_apply hclean_m]
  by_cases hc0 : dynMeasure clean = 0
  · have hzero : dynMeasure (clean ∩ E) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hc0) bot_le
    rw [hzero, mul_zero]; exact bot_le
  · calc (dynMeasure clean)⁻¹ * dynMeasure (clean ∩ E)
        ≤ (dynMeasure clean)⁻¹ * dynMeasure (clean ∩ B) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
      _ = (dynMeasure clean)⁻¹ * (dynMeasure clean * dynMeasure B) := by rw [hmul]
      _ = ((dynMeasure clean)⁻¹ * dynMeasure clean) * dynMeasure B := by rw [mul_assoc]
      _ = 1 * dynMeasure B := by rw [ENNReal.inv_mul_cancel hc0 (measure_ne_top _ _)]
      _ = dynMeasure B := one_mul _

private theorem unified_lost_imp_symFail_of_clean [DecidableEq H] {ι : Type*}
    (θ : HyperSpace H R) (dep : Deployment H R) (i j : H) (sendAt : ι → Time)
    (p_drop p_mac : ℝ) {ω : DynSpace H R}
    (hclean : ω ∈ unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac)
    (a : ι) (q : ℕ)
    (hlost : PathSample.lost (extractHyper θ) (extractDyn ω) dep i j (sendAt a) q) :
    ω (.pktMacU i j q) < p_mac ^ 5 ∨ ω (.pktDropU i j q) < p_drop := by
  obtain ⟨hout, hsb, hchb, hdrop, hmac⟩ := hclean a
  have hsb0 : backlog (PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i)
      (PathSample.leaves (extractHyper θ) (extractDyn ω) i (sendAt a)) = 0 :=
    le_antisymm (not_lt.mp hsb) (backlog_nonneg _ _)
  have hchb0 : backlog (PathSample.channelStorm (extractHyper θ) (extractDyn ω))
      (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i (sendAt a)) = 0 :=
    le_antisymm (not_lt.mp hchb) (backlog_nonneg _ _)
  unfold PathSample.lost at hlost
  dsimp only [extractDyn, extractDynCoord, id] at hlost
  rcases hlost with h1 | h2 | h3 | ⟨h4 | h4, -⟩
  · exact (hout h1).elim
  · left
    rw [hsb0, hchb0] at h2
    have hmac_nn : 0 ≤ PathSample.macFailProb (extractHyper θ) i j
        (PathSample.released (extractHyper θ) (extractDyn ω) i j (sendAt a))
        (PathSample.channelTime (extractHyper θ) (extractDyn ω) dep i (sendAt a)) 0 0 := by
      unfold PathSample.macFailProb; exact mul_nonneg (by norm_num) (sigmoid_pos _).le
    exact lt_of_lt_of_le h2 (pow_le_pow_left₀ hmac_nn hmac 5)
  · right
    exact lt_of_lt_of_le h3 hdrop
  · exact (hsb h4).elim
  · exact (hchb h4).elim

private def unifiedSymFail (i j : H) (p_drop p_mac : ℝ) (q : ℕ) (ω : DynSpace H R) : Bool :=
  decide (ω (.pktMacU i j q) < p_mac ^ 5 ∨ ω (.pktDropU i j q) < p_drop)

private theorem unifiedSymFail_iIndepFun (i j : H) (p_drop p_mac : ℝ)
    {ι : Type*} {seq : ι → ℕ} (hseq : Function.Injective seq) :
    iIndepFun (fun a ω => unifiedSymFail (H := H) (R := R) i j p_drop p_mac (seq a) ω)
      dynMeasure := by
  let g : ℝ × ℝ → Bool := fun x => decide (x.2 < p_mac ^ 5 ∨ x.1 < p_drop)
  have hg_m : Measurable g := by
    have hm : MeasurableSet {x : ℝ × ℝ | x.2 < p_mac ^ 5 ∨ x.1 < p_drop} :=
      (measurableSet_lt measurable_snd measurable_const).union
        (measurableSet_lt measurable_fst measurable_const)
    have hite : g = fun x => if x.2 < p_mac ^ 5 ∨ x.1 < p_drop then true else false := by
      funext x; dsimp only [g]
      by_cases h : x.2 < p_mac ^ 5 ∨ x.1 < p_drop
      · rw [decide_eq_true h, ite_eq_left h]
      · rw [decide_eq_false h, ite_eq_right h]
    rw [hite]
    exact Measurable.ite hm measurable_const measurable_const
  exact ((unified_pktDropMac_iIndepFun (H := H) (R := R) i j).precomp hseq).comp
    (fun _ => g) (fun _ => hg_m)

private theorem unifiedSymFail_prob_le (i j : H) {p_drop p_mac : ℝ}
    (hp_drop0 : 0 ≤ p_drop) (hp_drop1 : p_drop ≤ 1)
    (hp_mac0 : 0 ≤ p_mac) (hp_mac1 : p_mac ≤ 1) (q : ℕ) :
    dynMeasure {ω : DynSpace H R | unifiedSymFail i j p_drop p_mac q ω = true}
      ≤ ENNReal.ofReal (p_mac ^ 5 + p_drop) := by
  have heq : {ω : DynSpace H R | unifiedSymFail i j p_drop p_mac q ω = true}
      = {ω | ω (.pktMacU i j q) < p_mac ^ 5} ∪ {ω | ω (.pktDropU i j q) < p_drop} := by
    ext ω; simp [unifiedSymFail]
  rw [heq]
  refine (measure_union_le _ _).trans_eq ?_
  rw [unified_pktMacExhaust_prob_eq i j q hp_mac0 hp_mac1,
    unified_pktDrop_prob_eq i j q hp_drop1,
    ← ENNReal.ofReal_add (pow_nonneg hp_mac0 5) hp_drop0]

private theorem measurable_unifiedSymFail_on_pkt (i j : H) (p_drop p_mac : ℝ) (q : ℕ) :
    ∃ g : ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val) → Bool,
      Measurable g ∧ ∀ ω, unifiedSymFail i j p_drop p_mac q ω = g fun c => ω c.1 := by
  let T := pktDropMacCoords (H := H) (R := R) i j
  let ΩT := (c : T) → c.1.Val
  let cd : T := ⟨.pktDropU i j q, Or.inl ⟨q, rfl⟩⟩
  let cm : T := ⟨.pktMacU i j q, Or.inr ⟨q, rfl⟩⟩
  let g : ΩT → Bool := fun x => decide (x cm < p_mac ^ 5 ∨ x cd < p_drop)
  have hm : MeasurableSet {x : ΩT | x cm < p_mac ^ 5 ∨ x cd < p_drop} :=
    (measurableSet_lt (measurable_pi_apply cm) measurable_const).union
      (measurableSet_lt (measurable_pi_apply cd) measurable_const)
  have hg_m : Measurable g := by
    have hite : g = fun x => if x cm < p_mac ^ 5 ∨ x cd < p_drop then true else false := by
      funext x; dsimp only [g]
      by_cases h : x cm < p_mac ^ 5 ∨ x cd < p_drop
      · rw [decide_eq_true h, ite_eq_left h]
      · rw [decide_eq_false h, ite_eq_right h]
    rw [hite]
    exact Measurable.ite hm measurable_const measurable_const
  exact ⟨g, hg_m, fun _ => rfl⟩

open Classical in
/-- **`UnifiedWorld` MDS-FEC `(fecK + fecParities, fecK)` block failure probability bound
(`unified_indep_pktLoss_mdsFec_le`):** directly connects `unifiedSolution`'s
`(fecK + fecParities, fecK)` systematic+parity coding group (`paramsOfDeployment`) to
`UnifiedWorld`'s exact `pktDropU` / `pktMacU` independence across distinct sequence numbers `seq`.
Conditional on no outage/storm and channel rates `≤ (p_drop, p_mac)` during the block's
transmission (`unifiedCleanBlockEvent`), both the conditional probability under
`ProbabilityTheory.cond dynMeasure clean` and the joint probability `dynMeasure (clean ∩ unrec)`
satisfy
`≤ ((fecK + fecParities).choose (fecParities + 1) : ℝ) * (p_mac ^ 5 + p_drop) ^ (fecParities + 1)`.
-/
theorem unified_indep_pktLoss_mdsFec_le [DecidableEq H] (θ : HyperSpace H R)
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ)
    (i j : H)
    (seq : Fin ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecK
      + (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecParities) → ℕ)
    (hseq : Function.Injective seq)
    (sendAt : Fin ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecK
      + (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecParities) → Time)
    {p_drop p_mac : ℝ}
    (hp_drop0 : 0 ≤ p_drop) (hp_drop1 : p_drop ≤ 1)
    (hp_mac0 : 0 ≤ p_mac) (hp_mac1 : p_mac ≤ 1) :
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let k : ℕ := up.base.fecK
    let r : ℕ := up.base.fecParities
    let p_sym : ℝ := p_mac ^ 5 + p_drop
    let clean := unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac
    let unrec : Set (DynSpace H R) := {ω : DynSpace H R |
      r < (Finset.univ.filter fun a : Fin (k + r) =>
        PathSample.lost (extractHyper θ) (extractDyn ω) dep i j (sendAt a) (seq a)).card}
    ProbabilityTheory.cond dynMeasure clean unrec
        ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p_sym ^ (r + 1))
      ∧ dynMeasure (clean ∩ unrec)
        ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p_sym ^ (r + 1)) := by
  intro up k r p_sym clean unrec
  let symFail : Fin (k + r) → DynSpace H R → Bool :=
    fun a ω => unifiedSymFail i j p_drop p_mac (seq a) ω
  let symUnrec : Set (DynSpace H R) :=
    {ω : DynSpace H R | r < (Finset.univ.filter fun a : Fin (k + r) => symFail a ω = true).card}
  have hB : ∃ B' : Set ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val),
      MeasurableSet B' ∧ symUnrec = (fun ω (c : pktDropMacCoords i j) => ω c.1) ⁻¹' B' := by
    choose g hg_m hg_eq using fun a : Fin (k + r) =>
      measurable_unifiedSymFail_on_pkt (H := H) (R := R) i j p_drop p_mac (seq a)
    let B' : Set ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val) :=
      ⋃ S ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard (r + 1),
        ⋂ a ∈ S, g a ⁻¹' {true}
    refine ⟨B', Finset.measurableSet_biUnion _ fun S _ =>
      Finset.measurableSet_biInter _ fun a _ => hg_m a (measurableSet_singleton true), ?_⟩
    have h1 : symUnrec = {ω | ¬ MdsFecRecoverable (fun a => symFail a ω)} := by
      ext ω; simp [symUnrec, MdsFecRecoverable, Unisono.Solutions.Optimal.V2.mdsErasureCount]
    rw [h1, mdsFec_unrecovered_eq_biUnion]
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, B',
      Set.mem_singleton_iff, ← hg_eq, symFail]
  have hsub : clean ∩ unrec ⊆ clean ∩ symUnrec := fun ω ⟨hc, hu⟩ => by
    refine ⟨hc, lt_of_lt_of_le hu (Finset.card_le_card fun a ha => ?_)⟩
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    simp only [symFail, unifiedSymFail, decide_eq_true_eq]
    exact unified_lost_imp_symFail_of_clean θ dep i j sendAt p_drop p_mac hc a (seq a) ha.2
  have hcj := unified_clean_cond_and_joint_le θ dep i j sendAt p_drop p_mac hB hsub
  have hp_sym0 : 0 ≤ p_sym := add_nonneg (pow_nonneg hp_mac0 5) hp_drop0
  have hmds : dynMeasure symUnrec
      ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p_sym ^ (r + 1)) :=
    mdsFec_group_fail_prob_le hp_sym0
      (unifiedSymFail_iIndepFun i j p_drop p_mac hseq)
      (fun a => unifiedSymFail_prob_le i j hp_drop0 hp_drop1 hp_mac0 hp_mac1 (seq a))
  exact ⟨hcj.1.trans hmds, hcj.2.trans hmds⟩

open Classical in
/-- **`UnifiedWorld` MDS-FEC `(fecK + fecParities, fecK)` + `m`-attempt ARQ recovery bound
(`unified_indep_pktLoss_mdsFec_arq_le`):** extends `unified_indep_pktLoss_mdsFec_le` with `m`
additional independent ARQ retransmission attempts at pairwise distinct sequence numbers
`Sum.elim seq arqSeq`, yielding the bound
`((fecK + fecParities).choose (fecParities + 1) : ℝ) * (p_mac ^ 5 + p_drop) ^ (fecParities + 1 + m)`
both conditionally on `unifiedCleanBlockEvent` and jointly under `dynMeasure`. -/
theorem unified_indep_pktLoss_mdsFec_arq_le [DecidableEq H] (θ : HyperSpace H R)
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ)
    (i j : H) {m : ℕ}
    (seq : Fin ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecK
      + (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecParities) → ℕ)
    (arqSeq : Fin m → ℕ)
    (hinj : Function.Injective (Sum.elim seq arqSeq))
    (sendAt : Fin ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecK
      + (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.fecParities) → Time)
    (arqAt : Fin m → Time)
    {p_drop p_mac : ℝ}
    (hp_drop0 : 0 ≤ p_drop) (hp_drop1 : p_drop ≤ 1)
    (hp_mac0 : 0 ≤ p_mac) (hp_mac1 : p_mac ≤ 1) :
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let k : ℕ := up.base.fecK
    let r : ℕ := up.base.fecParities
    let p_sym : ℝ := p_mac ^ 5 + p_drop
    let clean := unifiedCleanBlockEvent θ dep i j (Sum.elim sendAt arqAt) p_drop p_mac
    let miss : Set (DynSpace H R) := {ω : DynSpace H R |
      r < (Finset.univ.filter fun a : Fin (k + r) =>
          PathSample.lost (extractHyper θ) (extractDyn ω) dep i j (sendAt a) (seq a)).card
        ∧ ∀ b : Fin m,
          PathSample.lost (extractHyper θ) (extractDyn ω) dep i j (arqAt b) (arqSeq b)}
    ProbabilityTheory.cond dynMeasure clean miss
        ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p_sym ^ (r + 1 + m))
      ∧ dynMeasure (clean ∩ miss)
        ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p_sym ^ (r + 1 + m)) := by
  intro up k r p_sym clean miss
  let failFec : Fin (k + r) → DynSpace H R → Bool :=
    fun a ω => unifiedSymFail i j p_drop p_mac (seq a) ω
  let failArq : Fin m → DynSpace H R → Bool :=
    fun b ω => unifiedSymFail i j p_drop p_mac (arqSeq b) ω
  let symMiss : Set (DynSpace H R) := {ω : DynSpace H R |
    r < (Finset.univ.filter fun a : Fin (k + r) => failFec a ω = true).card
      ∧ ∀ b : Fin m, failArq b ω = true}
  have hB : ∃ B' : Set ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val),
      MeasurableSet B' ∧ symMiss = (fun ω (c : pktDropMacCoords i j) => ω c.1) ⁻¹' B' := by
    choose gF hgF_m hgF_eq using fun a : Fin (k + r) =>
      measurable_unifiedSymFail_on_pkt (H := H) (R := R) i j p_drop p_mac (seq a)
    choose gA hgA_m hgA_eq using fun b : Fin m =>
      measurable_unifiedSymFail_on_pkt (H := H) (R := R) i j p_drop p_mac (arqSeq b)
    let BF : Set ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val) :=
      ⋃ S ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard (r + 1),
        ⋂ a ∈ S, gF a ⁻¹' {true}
    let BA : Set ((c : pktDropMacCoords (H := H) (R := R) i j) → c.1.Val) :=
      ⋂ b : Fin m, gA b ⁻¹' {true}
    refine ⟨BF ∩ BA,
      (Finset.measurableSet_biUnion _ fun S _ =>
        Finset.measurableSet_biInter _ fun a _ =>
          hgF_m a (measurableSet_singleton true)).inter
        (MeasurableSet.iInter fun b => hgA_m b (measurableSet_singleton true)), ?_⟩
    have hfec_eq : {ω | r < (Finset.univ.filter fun a : Fin (k + r) => failFec a ω = true).card}
        = ⋃ S ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard (r + 1),
            ⋂ a ∈ S, {ω | failFec a ω = true} := by
      rw [← mdsFec_unrecovered_eq_biUnion]
      ext ω; simp [MdsFecRecoverable, Unisono.Solutions.Optimal.V2.mdsErasureCount]
    ext ω
    have hmem : (r < (Finset.univ.filter fun a : Fin (k + r) => failFec a ω = true).card)
        ↔ ω ∈ ⋃ S ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard (r + 1),
            ⋂ a ∈ S, {ω | failFec a ω = true} := by rw [← hfec_eq]; rfl
    simp only [symMiss, Set.mem_ofPred_eq, hmem, Set.mem_preimage, Set.mem_inter_iff, BF, BA,
      Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff, ← hgF_eq, ← hgA_eq, failFec, failArq]
  have hsub : clean ∩ miss ⊆ clean ∩ symMiss := fun ω ⟨hc, hm_fec, hm_arq⟩ => by
    refine ⟨hc, lt_of_lt_of_le hm_fec (Finset.card_le_card fun a ha => ?_), fun b => ?_⟩
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      simp only [failFec, unifiedSymFail, decide_eq_true_eq]
      exact unified_lost_imp_symFail_of_clean θ dep i j (Sum.elim sendAt arqAt) p_drop p_mac
        hc (Sum.inl a) (seq a) ha.2
    · simp only [failArq, unifiedSymFail, decide_eq_true_eq]
      exact unified_lost_imp_symFail_of_clean θ dep i j (Sum.elim sendAt arqAt) p_drop p_mac
        hc (Sum.inr b) (arqSeq b) (hm_arq b)
  have hcj :=
    unified_clean_cond_and_joint_le θ dep i j (Sum.elim sendAt arqAt) p_drop p_mac hB hsub
  have hp_sym0 : 0 ≤ p_sym := add_nonneg (pow_nonneg hp_mac0 5) hp_drop0
  have hind_all : iIndepFun (Sum.elim failFec failArq) dynMeasure := by
    have h := unifiedSymFail_iIndepFun (H := H) (R := R) i j p_drop p_mac hinj
    refine h.congr fun x => Eventually.of_forall fun ω => ?_
    cases x <;> rfl
  have hmds : dynMeasure symMiss
      ≤ ENNReal.ofReal (((k + r).choose (r + 1) : ℝ) * p_sym ^ (r + 1 + m)) :=
    mdsFec_arq_block_miss_prob_le hp_sym0 hind_all
      (fun a => unifiedSymFail_prob_le i j hp_drop0 hp_drop1 hp_mac0 hp_mac1 (seq a))
      (fun b => unifiedSymFail_prob_le i j hp_drop0 hp_drop1 hp_mac0 hp_mac1 (arqSeq b))
  exact ⟨hcj.1.trans hmds, hcj.2.trans hmds⟩

end MdsFecArqBounds

end Unisono.Solutions.Adaptive.Unified
