/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWiredDet
public import Unisono.Solutions.Adaptive.RunDeliveryBound
public import Unisono.Solutions.Adaptive.RunMessageNumbers
public import Unisono.Solutions.Adaptive.ProbeSlot

/-!
# Wired-Regime Probabilistic Tools & Fresh-Symbol Delay Tail

Provides the reusable probabilistic lemmas and honest `ChosenMessages` wired fresh-own-symbol delay
bound used by `RunArqDrainWiredArq` to close unconditional per-block delivery on wired links:

* **Section 1:** `eraseOutage` & `measure_inter_outage_pos_eq_mul` (exact factoring against active
  outage), `measure_redrawn_sup_gt_le` (exact Poisson supremum tail of redrawn jitters over
  `[τ, τ + W]`), `measure_outage0_inter_past_active_le`, and `measure_outage0_inter_later_jump_le`.
* **Section 1b:** `keepDraw` & `indepFun_keepDraw_of_disjoint` (general part-subset independence),
  `ae_backlog_eq_zero_of_rate_zero`, `doubleLeavesTail`, `windowTail`, and
  `measure_chosen_freshOwn_delay_wired_le` (honest `ChosenMessages` staircase convolution for the
  fresh own symbol on any wired link).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open GenerativeWorld (refOrientation)

/-! ## Section 1 — `eraseOutage`, Redrawn Supremum, Past-Active Outage & Fresh Delay -/

section WiredProbHelpers

variable {H : Type} {R : ℕ}

/-- Replace the single coordinate `.outage i j` in `PartsSpace H R` by the zero path. -/
def eraseOutagePart [DecidableEq H] (i j : H) (x : PartsSpace H R) : PartsSpace H R := by
  classical
  exact Function.update x (.outage i j) (fun _ : Time => (0 : ℝ))

/-- Replace `d.outage i j` by `0` in a `Draw H R` (leaving every other field unchanged). -/
def eraseOutage [DecidableEq H] (i j : H) (d : Draw H R) : Draw H R :=
  Draw.ofParts (eraseOutagePart i j (d.part (refOrientation H)))

theorem measurable_eraseOutagePart [DecidableEq H] (i j : H) :
    Measurable (eraseOutagePart (H := H) (R := R) i j) := by
  classical
  refine measurable_pi_iff.mpr fun p => ?_
  by_cases hp : p = .outage i j
  · subst hp
    have hfun : (fun x : PartsSpace H R => eraseOutagePart i j x (.outage i j))
        = fun _ => (fun _ : Time => (0 : ℝ)) := by
      funext x; simp [eraseOutagePart]
    rw [hfun]; exact measurable_const
  · have hfun : (fun x : PartsSpace H R => eraseOutagePart i j x p) = fun x => x p := by
      funext x; simp [eraseOutagePart, hp]
    rw [hfun]; exact measurable_pi_apply p

theorem measurable_eraseOutage [DecidableEq H] (i j : H) :
    Measurable (eraseOutage (H := H) (R := R) i j) :=
  measurable_ofParts.comp ((measurable_eraseOutagePart i j).comp
    (measurable_pi_iff.mpr (measurable_part _)))

/-- Under `Prior m f P D`, `eraseOutage i j ∘ D` is independent of `fun ω => (D ω).outage i j`. -/
theorem indepFun_eraseOutage_outage [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) :
    IndepFun (fun ω => eraseOutage i j (D ω)) (fun ω => (D ω).outage i j) P := by
  classical
  have _ := hD.prob
  obtain ⟨hY, hν, -, -⟩ := prior_parts hD
  have _ : IsProbabilityMeasure (P.map (partsOf D)) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  let S : Set (Part H R) := {p | p ≠ .outage i j}
  let T : Set (Part H R) := {.outage i j}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_singleton_right]; exact fun h => h rfl
  have h1 : Indep (⨆ p ∈ S, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance)
      (⨆ p ∈ T, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance)
      (P.map (partsOf D)) :=
    indep_iSup_of_disjoint (fun p => (measurable_pi_apply p).comap_le) hν hdisj
  have hind_parts : IndepFun (Draw.ofParts ∘ eraseOutagePart i j)
      (fun x : PartsSpace H R => x (.outage i j)) (P.map (partsOf D)) := by
    change Indep _ _ (P.map (partsOf D))
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
    · exact le_iSup₂_of_le (.outage i j) (Set.mem_singleton _) le_rfl
    · have hle : MeasurableSpace.comap (eraseOutagePart (H := H) (R := R) i j) MeasurableSpace.pi
          ≤ ⨆ p ∈ S, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance := by
        rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        refine iSup_le fun p => ?_
        rw [MeasurableSpace.comap_comp]
        by_cases hp : p = .outage i j
        · subst hp
          have hfun : ((fun b : PartsSpace H R => b (.outage i j)) ∘ eraseOutagePart i j)
              = fun _ => (fun _ : Time => (0 : ℝ)) := by
            funext x; simp [eraseOutagePart]
          rw [hfun]; exact (measurable_const.comap_le).trans bot_le
        · have hfun : ((fun b : PartsSpace H R => b p) ∘ eraseOutagePart i j) = fun x => x p := by
            funext x; simp [eraseOutagePart, hp]
          rw [hfun]
          exact le_iSup₂_of_le p hp le_rfl
      rw [← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono measurable_ofParts.comap_le).trans hle
  exact indepFun_comp_of_map hY (measurable_ofParts.comp (measurable_eraseOutagePart i j))
    (measurable_pi_apply (.outage i j)) hind_parts

/-- For any measurable `τ` and measurable event `E` that do not read `d.outage i j`, the event
`{D ω ∈ E ∧ 0 < backlogM ((D ω).outage i j) (τ (D ω))}` factors exactly as
`P {D ω ∈ E} * P {0 < backlogM ((D ω).outage i j) 0}`. -/
theorem measure_inter_outage_pos_eq_mul [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_inv : ∀ d, τ (eraseOutage i j d) = τ d)
    {E : Set (Draw H R)} (hE : MeasurableSet E)
    (hE_inv : ∀ d, eraseOutage i j d ∈ E ↔ d ∈ E) :
    P {ω | D ω ∈ E ∧ 0 < backlogM ((D ω).outage i j) (τ (D ω))}
      = P {ω | D ω ∈ E} * P {ω | 0 < backlogM ((D ω).outage i j) 0} := by
  have _ := hD.prob
  have hX := episodeProcess_outage hD i j
  have hind0 := indepFun_eraseOutage_outage hD i j
  let Z : Ω → Draw H R := fun ω => eraseOutage i j (D ω)
  have hZm : AEMeasurable Z P := (measurable_eraseOutage i j).comp_aemeasurable hD.aemeasurable
  have hτZ : AEMeasurable (fun ω => τ (Z ω)) P := hτ.comp_aemeasurable hZm
  have hind : IndepFun (fun ω => (Z ω, τ (Z ω))) (fun ω => (D ω).outage i j) P :=
    hind0.comp (measurable_id.prodMk hτ) measurable_id
  have heq := measure_inter_backlogM_gt_eq hX (hD.outage_law i j).aemeasurable_path hZm hτZ
    hind hE 0
  have hL : {ω | D ω ∈ E ∧ 0 < backlogM ((D ω).outage i j) (τ (D ω))}
      = {ω | Z ω ∈ E} ∩ {ω | 0 < backlogM ((D ω).outage i j) (τ (Z ω))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Z, hE_inv, hτ_inv]
  have hR : {ω | Z ω ∈ E} = {ω | D ω ∈ E} := by
    ext ω; simp only [Set.mem_ofPred_eq, Z, hE_inv]
  rw [hL, heq, hR]

/-- Elementary `sumLaw` for unit point mass `Measure.dirac 1`. -/
private theorem sumLaw_dirac1 : ∀ n : ℕ,
    GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ)
  | 0 => by simp [GenerativeWorld.sumLaw]
  | n + 1 => by
    simp only [GenerativeWorld.sumLaw, sumLaw_dirac1 n, Measure.dirac_conv_dirac,
      Nat.cast_add, Nat.cast_one]

/-- Exact mean of a Poisson count: `∑' n, (n + 1) * poissonMeasure c {n} = 1 + c`. -/
private theorem tsum_succ_mul_poissonMeasure (c : ℝ≥0) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure c {n} = 1 + (c : ℝ≥0∞) := by
  have hsplit : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure c {n}
      = poissonMeasure c {n} + (n : ℝ≥0∞) * poissonMeasure c {n} := fun n => by
    push_cast; rw [add_mul, one_mul, add_comm]
  simp_rw [hsplit]
  rw [tsum_add, tsum_poissonMeasure_singleton]
  congr 1
  have hzero_shift : ∑' n : ℕ, (n : ℝ≥0∞) * poissonMeasure c {n}
      = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * poissonMeasure c {k + 1} := by
    refine le_antisymm ?_ ?_
    · rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      cases N with
      | zero => simp
      | succ M =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact sum_le_tsum (Finset.range M)
    · rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun M => ?_
      have hle : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ≥0∞) * poissonMeasure c {k + 1}
          = ∑ n ∈ Finset.range (M + 1), (n : ℝ≥0∞) * poissonMeasure c {n} := by
        rw [Finset.sum_range_succ']; simp
      rw [hle]
      exact sum_le_tsum (Finset.range (M + 1))
  rw [hzero_shift]
  have hshift : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * poissonMeasure c {k + 1}
      = (c : ℝ≥0∞) * poissonMeasure c {k} := fun k => by
    rw [poissonMeasure_singleton_eq, poissonMeasure_singleton_eq, Nat.factorial_succ, pow_succ',
      ← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
    congr 1
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  simp_rw [hshift, ENNReal.tsum_mul_left, tsum_poissonMeasure_singleton, mul_one]

/-- **Exact supremum tail over `[τ, τ + W]` for a redrawn jitter process**
(`measure_redrawn_sup_gt_le`): if `C` is a unit-jump Poisson count process of rate `r ≥ 0`,
`level` is i.i.d. with law `μ`, `τ` is independent of `(C, level)`, and `C` is independent of
`level`, then
`P {ω | ∃ t ∈ [τ ω, τ ω + W], B < redrawn (C ω) (level ω) t} ≤ (1 + ofReal (r * W)) * μ (Ioi B)`. -/
theorem measure_redrawn_sup_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r W : ℝ} (hW : 0 ≤ W) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {C : Ω → Time → ℝ} {level : Ω → ℤ → ℝ}
    (hC : EpisodeProcess r (Measure.dirac 1) C P) (hCm : AEMeasurable C P)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P)
    (hindCL : IndepFun C level P)
    {τ : Ω → Time} (hτ : AEMeasurable τ P) (hindτ : IndepFun τ (fun ω => (C ω, level ω)) P)
    (B : ℝ) :
    P {ω | ∃ t ∈ Set.Icc (τ ω) (τ ω + W), B < redrawn (C ω) (level ω) t}
      ≤ (1 + ENNReal.ofReal (r * W)) * μ (Set.Ioi B) := by
  let S' : Set (Time × ((Time → ℝ) × (ℤ → ℝ))) :=
    {q | ∃ a : ℤ, ∃ k : ℕ, ⌊valueAfter q.2.1 q.1⌋ = a
      ∧ valueAfter q.2.1 (q.1 + W) - valueAfter q.2.1 q.1 = (k : ℝ)
      ∧ ∃ i : Fin (k + 1), B < q.2.2 (a + (i.val : ℤ))}
  have hm_v0 : Measurable fun q : Time × ((Time → ℝ) × (ℤ → ℝ)) =>
      ⌊valueAfter q.2.1 q.1⌋ :=
    Int.measurable_floor.comp
      (measurable_valueAfter_comp (measurable_fst.comp measurable_snd) measurable_fst)
  have hm_va0 : Measurable fun q : Time × ((Time → ℝ) × (ℤ → ℝ)) => valueAfter q.2.1 q.1 :=
    measurable_valueAfter_comp (measurable_fst.comp measurable_snd) measurable_fst
  have hm_va1 : Measurable fun q : Time × ((Time → ℝ) × (ℤ → ℝ)) => valueAfter q.2.1 (q.1 + W) :=
    measurable_valueAfter_comp (measurable_fst.comp measurable_snd) (measurable_fst.add_const W)
  have hSm' : MeasurableSet S' := by
    have : S' = ⋃ (a : ℤ) (k : ℕ),
        ((fun q => ⌊valueAfter q.2.1 q.1⌋) ⁻¹' {a}
          ∩ (fun q => valueAfter q.2.1 (q.1 + W) - valueAfter q.2.1 q.1) ⁻¹' {(k : ℝ)}
          ∩ ⋃ i : Fin (k + 1),
              (fun q : Time × ((Time → ℝ) × (ℤ → ℝ)) => q.2.2 (a + (i.val : ℤ))) ⁻¹'
                Set.Ioi B) := by
      ext q; simp [S']
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun k =>
      ((hm_v0 (measurableSet_singleton a)).inter
        ((hm_va1.sub hm_va0) (measurableSet_singleton (k : ℝ)))).inter
        (MeasurableSet.iUnion fun i =>
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)) measurableSet_Ioi)
  let S_nat : Set (Time × ((Time → ℝ) × (ℤ → ℝ))) :=
    {q | ¬ ∃ k : ℕ, valueAfter q.2.1 (q.1 + W) - valueAfter q.2.1 q.1 = (k : ℝ)}
  have hSnat : MeasurableSet S_nat := by
    have : S_nat = ((fun q => valueAfter q.2.1 (q.1 + W) - valueAfter q.2.1 q.1) ⁻¹'
        Set.range (fun k : ℕ => (k : ℝ)))ᶜ := by
      ext q; simp [S_nat, eq_comm]
    rw [this]
    exact ((hm_va1.sub hm_va0) (Set.Countable.measurableSet (Set.countable_range _))).compl
  have hP_nonnat : P {ω | (τ ω, (C ω, level ω)) ∈ S_nat} = 0 := by
    refine le_antisymm ?_ zero_le
    refine measure_mem_le_of_indepFun hτ (hCm.prodMk hlevel.aemeasurable) hindτ hSnat fun t₀ => ?_
    let cnt : ℝ≥0 := Real.toNNReal (r * W)
    have hlaw_inc : HasLaw (fun ω => C ω (t₀ + W) - C ω t₀)
        (GenerativeWorld.pauseLaw cnt (Measure.dirac 1)) P := by
      have h := hC.law t₀ (t₀ + W) (by linarith)
      simpa [cnt, add_sub_cancel_left] using h
    have hEq : {ω | (t₀, (C ω, level ω)) ∈ S_nat}
        = ((fun ω => C ω (t₀ + W) - C ω t₀) ⁻¹' Set.range (fun k : ℕ => (k : ℝ)))ᶜ := by
      ext ω; simp [S_nat, valueAfter_eq (hC.rightContinuous ω _), eq_comm]
    let rng : Set ℝ := Set.range fun k : ℕ => (k : ℝ)
    have hmrng : MeasurableSet rng := Set.Countable.measurableSet (Set.countable_range _)
    rw [hEq, prob_compl_eq_one_sub₀ (hlaw_inc.aemeasurable.nullMeasurable hmrng)]
    have h1 : P ((fun ω => C ω (t₀ + W) - C ω t₀) ⁻¹' rng) = 1 := by
      rw [← Measure.map_apply_of_aemeasurable hlaw_inc.aemeasurable hmrng, hlaw_inc.map_eq,
        GenerativeWorld.pauseLaw, Measure.sum_apply _ hmrng]
      have ht : ∀ k : ℕ, (poissonMeasure cnt {k}
          • GenerativeWorld.sumLaw (Measure.dirac 1) k) rng = poissonMeasure cnt {k} := fun k => by
        rw [smul_apply, smul_eq_mul, sumLaw_dirac1 k, Measure.dirac_apply' _ hmrng,
          Set.indicator_of_mem (show (k : ℝ) ∈ rng from ⟨k, rfl⟩), Pi.one_apply, mul_one]
      simp_rw [ht]; exact tsum_poissonMeasure_singleton cnt
    rw [h1, tsub_self]
  have hcov_rand : {ω | ∃ t ∈ Set.Icc (τ ω) (τ ω + W), B < redrawn (C ω) (level ω) t}
      ⊆ {ω | (τ ω, (C ω, level ω)) ∈ S'} ∪ {ω | (τ ω, (C ω, level ω)) ∈ S_nat} := by
    intro ω ⟨t, ⟨ht1, ht2⟩, hlt⟩
    by_cases hnat : ∃ k : ℕ, valueAfter (C ω) (τ ω + W) - valueAfter (C ω) (τ ω) = (k : ℝ)
    · left
      obtain ⟨k, hk⟩ := hnat
      have hk' : C ω (τ ω + W) - C ω (τ ω) = (k : ℝ) := by
        rwa [valueAfter_eq (hC.rightContinuous ω _), valueAfter_eq (hC.rightContinuous ω _)] at hk
      refine ⟨⌊C ω (τ ω)⌋, k, by rw [valueAfter_eq (hC.rightContinuous ω _)], hk, ?_⟩
      have hf1 : ⌊C ω (τ ω)⌋ ≤ ⌊C ω t⌋ := Int.floor_mono (hC.monotone ω ht1)
      have hf2 : ⌊C ω t⌋ ≤ ⌊C ω (τ ω)⌋ + (k : ℤ) := by
        have hEq : C ω (τ ω + W) = C ω (τ ω) + (k : ℝ) := by linarith
        have hf_eq : ⌊C ω (τ ω + W)⌋ = ⌊C ω (τ ω)⌋ + (k : ℤ) := by
          rw [hEq, ← Int.cast_natCast k, Int.floor_add_intCast]
        exact (Int.floor_mono (hC.monotone ω ht2)).trans hf_eq.le
      refine ⟨⟨(⌊C ω t⌋ - ⌊C ω (τ ω)⌋).toNat, by omega⟩, ?_⟩
      have hidx : ⌊C ω (τ ω)⌋ + (((⌊C ω t⌋ - ⌊C ω (τ ω)⌋).toNat : ℕ) : ℤ) = ⌊C ω t⌋ := by omega
      rwa [hidx]
    · exact Or.inr hnat
  refine ((measure_mono hcov_rand).trans (measure_union_le _ _)).trans ?_
  rw [hP_nonnat, add_zero]
  refine measure_mem_le_of_indepFun hτ (hCm.prodMk hlevel.aemeasurable) hindτ hSm' fun t₀ => ?_
  have hsub_fix : {ω | (t₀, (C ω, level ω)) ∈ S'}
      ⊆ ⋃ (a : ℤ) (k : ℕ),
        ({ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)}
          ∩ {ω | ∃ i : Fin (k + 1), B < level ω (a + (i.val : ℤ))}) := by
    intro ω ⟨a, k, ha, hk, hi⟩
    dsimp only at ha hk hi
    rw [valueAfter_eq (hC.rightContinuous ω _)] at ha
    rw [valueAfter_eq (hC.rightContinuous ω _), valueAfter_eq (hC.rightContinuous ω _)] at hk
    exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨k, ⟨ha, hk⟩, hi⟩⟩
  let cnt : ℝ≥0 := Real.toNNReal (r * W)
  have hlaw_inc : HasLaw (fun ω => C ω (t₀ + W) - C ω t₀)
      (GenerativeWorld.pauseLaw cnt (Measure.dirac 1)) P := by
    have h := hC.law t₀ (t₀ + W) (by linarith)
    simpa [cnt, add_sub_cancel_left] using h
  have hm_n0 : Measurable fun f : Time → ℝ => ⌊f t₀⌋ :=
    Int.measurable_floor.comp (measurable_pi_apply t₀)
  have hm_inc : Measurable fun f : Time → ℝ => f (t₀ + W) - f t₀ :=
    (measurable_pi_apply (t₀ + W)).sub (measurable_pi_apply t₀)
  have hterm : ∀ (a : ℤ) (k : ℕ),
      P ({ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)}
          ∩ {ω | ∃ i : Fin (k + 1), B < level ω (a + (i.val : ℤ))})
        ≤ P {ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)}
          * (((k + 1 : ℕ) : ℝ≥0∞) * μ (Set.Ioi B)) := by
    intro a k
    let S_c : Set (Time → ℝ) := {f | ⌊f t₀⌋ = a ∧ f (t₀ + W) - f t₀ = (k : ℝ)}
    let S_l : Set (ℤ → ℝ) := {g | ∃ i : Fin (k + 1), B < g (a + (i.val : ℤ))}
    have hSc : MeasurableSet S_c :=
      (hm_n0 (measurableSet_singleton a)).inter (hm_inc (measurableSet_singleton (k : ℝ)))
    have hSl : MeasurableSet S_l := by
      have : S_l = ⋃ i : Fin (k + 1), (fun g : ℤ → ℝ => g (a + (i.val : ℤ))) ⁻¹' Set.Ioi B := by
        ext g; simp [S_l]
      rw [this]
      exact MeasurableSet.iUnion fun i => measurable_pi_apply _ measurableSet_Ioi
    change P (C ⁻¹' S_c ∩ level ⁻¹' S_l) ≤ _
    rw [hindCL.measure_inter_preimage_eq_mul S_c S_l hSc hSl]
    refine mul_le_mul' le_rfl ?_
    have hsub : level ⁻¹' S_l = ⋃ i : Fin (k + 1),
        level ⁻¹' ((fun g : ℤ → ℝ => g (a + (i.val : ℤ))) ⁻¹' Set.Ioi B) := by
      ext ω; simp [S_l]
    rw [hsub]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have heach : ∀ i : Fin (k + 1),
        P (level ⁻¹' ((fun g : ℤ → ℝ => g (a + (i.val : ℤ))) ⁻¹' Set.Ioi B))
          = μ (Set.Ioi B) := fun i => by
      rw [← Measure.map_apply_of_aemeasurable hlevel.aemeasurable
        (measurable_pi_apply _ measurableSet_Ioi), hlevel.map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) _).measure_preimage
          measurableSet_Ioi.nullMeasurableSet]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_rfl
  have hsum_a : ∀ k : ℕ,
      (∑' a : ℤ, P {ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)})
        = P {ω | C ω (t₀ + W) - C ω t₀ = (k : ℝ)} := fun k => by
    have hdisj_a : Pairwise fun a₁ a₂ : ℤ =>
        Disjoint {ω | ⌊C ω t₀⌋ = a₁ ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)}
          {ω | ⌊C ω t₀⌋ = a₂ ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)} := fun a₁ a₂ hne =>
      Set.disjoint_left.2 fun ω h1 h2 => hne (h1.1.symm.trans h2.1)
    rw [← measure_iUnion₀ (fun a₁ a₂ hne => (hdisj_a hne).aedisjoint)
      (fun a => hCm.nullMeasurable ((hm_n0 (measurableSet_singleton a)).inter
        (hm_inc (measurableSet_singleton (k : ℝ)))))]
    congr 1; ext ω; simp
  have hp_k : ∀ k : ℕ, P {ω | C ω (t₀ + W) - C ω t₀ = (k : ℝ)} = poissonMeasure cnt {k} := by
    intro k
    change P ((fun ω => C ω (t₀ + W) - C ω t₀) ⁻¹' {(k : ℝ)}) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw_inc.aemeasurable (measurableSet_singleton _),
      hlaw_inc.map_eq, GenerativeWorld.pauseLaw, Measure.sum_apply _ (measurableSet_singleton _)]
    have ht : ∀ m : ℕ, (poissonMeasure cnt {m}
        • GenerativeWorld.sumLaw (Measure.dirac 1) m) {(k : ℝ)}
        = if m = k then poissonMeasure cnt {k} else 0 := fun m => by
      rw [smul_apply, smul_eq_mul, sumLaw_dirac1 m,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases hmk : m = k
      · subst hmk; simp
      · have hne : (m : ℝ) ≠ (k : ℝ) := by exact_mod_cast hmk
        simp [hmk, hne]
    simp_rw [ht]
    rw [tsum_eq_single k (fun m hm => ite_eq_right hm), ite_eq_left rfl]
  calc P {ω | (t₀, (C ω, level ω)) ∈ S'}
      ≤ ∑' a : ℤ, ∑' k : ℕ,
          P ({ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)}
            ∩ {ω | ∃ i : Fin (k + 1), B < level ω (a + (i.val : ℤ))}) :=
        (measure_mono hsub_fix).trans ((measure_iUnion_le _).trans
          (tsum_le_tsum fun a => measure_iUnion_le _))
    _ ≤ ∑' a : ℤ, ∑' k : ℕ,
          P {ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)}
            * (((k + 1 : ℕ) : ℝ≥0∞) * μ (Set.Ioi B)) :=
        tsum_le_tsum fun a => tsum_le_tsum fun k => hterm a k
    _ = ∑' k : ℕ, (∑' a : ℤ, P {ω | ⌊C ω t₀⌋ = a ∧ C ω (t₀ + W) - C ω t₀ = (k : ℝ)})
          * (((k + 1 : ℕ) : ℝ≥0∞) * μ (Set.Ioi B)) := by
        rw [tsum_comm]; simp_rw [ENNReal.tsum_mul_right]
    _ = (∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * poissonMeasure cnt {k}) * μ (Set.Ioi B) := by
        simp_rw [hsum_a, hp_k, ← mul_assoc, mul_comm (poissonMeasure cnt _)]
        rw [ENNReal.tsum_mul_right]
    _ = (1 + ENNReal.ofReal (r * W)) * μ (Set.Ioi B) := by
        rw [tsum_succ_mul_poissonMeasure]
        simp [cnt, ENNReal.ofReal]

/-- **Past-active outage intersection bound (`measure_outage0_inter_past_active_le`):**
for `0 ≤ g_lo ≤ g_hi` and `t₀` independent of `X`,
`P {ω | 0 < backlogM (X ω) (t₀ ω) ∧ ∃ s ∈ [t₀ ω - g_hi, t₀ ω - g_lo], 0 < backlogM (X ω) s}`
is at most `ofReal (epTwiceElem e E g_lo) + ofReal (e.load * (e.load + e.rate * (g_hi - g_lo)))`. -/
theorem measure_outage0_inter_past_active_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {t₀ : Ω → Time} (ht₀ : AEMeasurable t₀ P) (hind : IndepFun t₀ X P)
    {g_lo g_hi : ℝ} (hg_lo : 0 ≤ g_lo) (hgh : g_lo ≤ g_hi) :
    P {ω | 0 < backlogM (X ω) (t₀ ω)
        ∧ ∃ s ∈ Set.Icc (t₀ ω - g_hi) (t₀ ω - g_lo), 0 < backlogM (X ω) s}
      ≤ ENNReal.ofReal (epTwiceElem e E g_lo)
        + ENNReal.ofReal (e.load * (e.load + e.rate * (g_hi - g_lo))) := by
  have _ := hX.prob
  have htame_ae : ∀ᵐ ω ∂P, Tame (X ω) := ae_tame_of_subExp hX hv.subExp hv.stable
  have hcov : {ω | 0 < backlogM (X ω) (t₀ ω)
        ∧ ∃ s ∈ Set.Icc (t₀ ω - g_hi) (t₀ ω - g_lo), 0 < backlogM (X ω) s}
      ⊆ {ω | 0 < backlogM (X ω) (t₀ ω - g_lo) ∧ 0 < backlogM (X ω) (t₀ ω)}
        ∪ {ω | backlogM (X ω) (t₀ ω - g_lo) = 0 ∧ 0 < backlogM (X ω) (t₀ ω)
            ∧ (0 < backlogM (X ω) (t₀ ω - g_hi)
              ∨ 0 < X ω (t₀ ω - g_lo) - X ω (t₀ ω - g_hi))} := by
    intro ω ⟨h0, s, ⟨hs1, hs2⟩, hspos⟩
    by_cases hcut : 0 < backlogM (X ω) (t₀ ω - g_lo)
    · exact Or.inl ⟨hcut, h0⟩
    · have hcut0 : backlogM (X ω) (t₀ ω - g_lo) = 0 :=
        le_antisymm (not_lt.1 hcut) (backlogM_nonneg (hX.rightContinuous ω) _)
      refine Or.inr ⟨hcut0, h0, ?_⟩
      by_contra hneither
      push Not at hneither
      have hu0 : backlogM (X ω) (t₀ ω - g_hi) = 0 :=
        le_antisymm hneither.1 (backlogM_nonneg (hX.rightContinuous ω) _)
      have hno : X ω (t₀ ω - g_lo) = X ω (t₀ ω - g_hi) :=
        le_antisymm (by linarith [hneither.2]) (hX.monotone ω (by linarith))
      have hz := backlog_zero_on_Icc (hX.monotone ω) (hX.rightContinuous ω) hs1 hs2
        (by rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)]; exact hu0) hno
      rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hz
      linarith
  have hp1 : P {ω | 0 < backlogM (X ω) (t₀ ω - g_lo) ∧ 0 < backlogM (X ω) (t₀ ω)}
      ≤ ENNReal.ofReal (epTwiceElem e E g_lo) := by
    have h := measure_epTwo_elem_at_le hv hE hX hXm ht₀ hind
      (d₁ := -g_lo) (d₂ := 0) (by linarith)
    have hd : (0 : ℝ) - (-g_lo) = g_lo := by ring
    rw [hd] at h
    convert h using 2
    ext ω; simp [sub_eq_add_neg]
  let S2 : Set (Time × (Time → ℝ)) :=
    {q | backlogM q.2 (q.1 - g_lo) = 0 ∧ 0 < backlogM q.2 q.1
      ∧ (0 < backlogM q.2 (q.1 - g_hi)
        ∨ 0 < valueAfter q.2 (q.1 - g_lo) - valueAfter q.2 (q.1 - g_hi))}
  have hm_cut : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 - g_lo) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.sub_const g_lo)
  have hm_now : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 q.1 :=
    measurable_backlogM_comp measurable_snd measurable_fst
  have hm_hi : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 - g_hi) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.sub_const g_hi)
  have hm_vlo : Measurable fun q : Time × (Time → ℝ) => valueAfter q.2 (q.1 - g_lo) :=
    measurable_valueAfter_comp measurable_snd (measurable_fst.sub_const g_lo)
  have hm_vhi : Measurable fun q : Time × (Time → ℝ) => valueAfter q.2 (q.1 - g_hi) :=
    measurable_valueAfter_comp measurable_snd (measurable_fst.sub_const g_hi)
  have hS2m : MeasurableSet S2 :=
    (hm_cut (measurableSet_singleton 0)).inter
      ((measurableSet_Ioi (a := (0 : ℝ)).preimage hm_now).inter
        ((measurableSet_Ioi (a := (0 : ℝ)).preimage hm_hi).union
          (measurableSet_Ioi (a := (0 : ℝ)).preimage (hm_vlo.sub hm_vhi))))
  have hp2 : P {ω | (t₀ ω, X ω) ∈ S2}
      ≤ ENNReal.ofReal (e.load * (e.load + e.rate * (g_hi - g_lo))) := by
    refine measure_mem_le_of_indepFun ht₀ hXm hind hS2m fun t => ?_
    have hcov2 : {ω | (t, X ω) ∈ S2}
        ≤ᵐ[P] {ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω (t - g_lo) - X ω (t - g_hi)}
          ∩ {ω | 0 < backlogM (postPath (X ω) (t - g_lo)) t} := by
      filter_upwards [htame_ae] with ω htame ⟨hcut0, hnow, hpast⟩
      rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)] at hpast
      refine ⟨hpast, ?_⟩
      change 0 < backlogM (postPath (X ω) (t - g_lo)) t
      rwa [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
        (by linarith) hcut0]
    have hindPF := indepFun_past_future_increments hX (t - g_lo)
      (a₁ := fun p : Option {q : ℚ // 0 ≤ q} =>
        match p with | none => t - g_hi | some q => (t - g_hi) - (q : ℚ))
      (b₁ := fun p : Option {q : ℚ // 0 ≤ q} =>
        match p with | none => t - g_lo | some _ => t - g_hi)
      (a₂ := fun q : {q : ℚ // 0 ≤ q} => max (t - (q : ℚ)) (t - g_lo))
      (b₂ := fun _ => t)
      (fun p => by
        cases p with
        | none => exact ⟨by linarith, le_rfl⟩
        | some q =>
          have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2
          exact ⟨by linarith, by linarith⟩)
      (fun q => ⟨le_max_right _ _, max_le
        (by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith) (by linarith)⟩)
    let φ₁ : (Option {q : ℚ // 0 ≤ q} → ℝ) → ℝ × ℝ := fun g =>
      (⨆ q : {q : ℚ // 0 ≤ q}, g (some q) - (q : ℚ), g none)
    let φ₂ : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g =>
      ⨆ q : {q : ℚ // 0 ≤ q}, g q - (q : ℚ)
    have hmφ₁ : Measurable φ₁ :=
      (Measurable.iSup fun q => (measurable_pi_apply (some q)).sub measurable_const).prodMk
        (measurable_pi_apply none)
    have hmφ₂ : Measurable φ₂ :=
      Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
    have hindB : IndepFun (fun ω => (backlogM (X ω) (t - g_hi), X ω (t - g_lo) - X ω (t - g_hi)))
        (fun ω => backlogM (postPath (X ω) (t - g_lo)) t) P := by
      refine (hindPF.comp hmφ₁ hmφ₂).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · refine Prod.ext ?_ rfl
        exact (backlogM_eq_iSup (hX.rightContinuous ω) (t - g_hi)).symm
      · dsimp only [Function.comp_apply, φ₂]
        rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) (t - g_lo)) t]
        refine iSup_congr fun q => ?_
        dsimp only [postPath]; rw [max_eq_left (show t - g_lo ≤ t by linarith)]; ring
    let A1 : Set (ℝ × ℝ) := {z | 0 < z.1 ∨ 0 < z.2}
    have hA1 : MeasurableSet A1 :=
      (measurableSet_Ioi (a := (0 : ℝ)).preimage measurable_fst).union
        (measurableSet_Ioi (a := (0 : ℝ)).preimage measurable_snd)
    have hmul : P ({ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω (t - g_lo) - X ω (t - g_hi)}
          ∩ {ω | 0 < backlogM (postPath (X ω) (t - g_lo)) t})
        = P {ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω (t - g_lo) - X ω (t - g_hi)}
          * P {ω | 0 < backlogM (postPath (X ω) (t - g_lo)) t} :=
      hindB.measure_inter_preimage_eq_mul A1 (Set.Ioi 0) hA1 measurableSet_Ioi
    refine (measure_mono_ae hcov2).trans ?_
    rw [hmul]
    have hpost : P {ω | 0 < backlogM (postPath (X ω) (t - g_lo)) t} ≤ ENNReal.ofReal e.load := by
      refine (measure_mono_ae ?_).trans (hv.measure_pos_le hX t)
      filter_upwards [htame_ae] with ω htame hlt
      exact lt_of_lt_of_le hlt
        (backlogM_postPath_le (hX.monotone ω) (hX.rightContinuous ω) htame (by linarith))
    have hpast_le : P {ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω (t - g_lo) - X ω (t - g_hi)}
        ≤ ENNReal.ofReal (e.load + e.rate * (g_hi - g_lo)) := by
      have h1 := hv.measure_pos_le hX (t - g_hi)
      have h2 : P {ω | 0 < X ω (t - g_lo) - X ω (t - g_hi)}
          ≤ ENNReal.ofReal (e.rate * (g_hi - g_lo)) := by
        have hinc := measure_increment_pos_le hX (t - g_hi) (sub_nonneg.2 hgh)
        have heq : t - g_hi + (g_hi - g_lo) = t - g_lo := by ring
        rw [heq] at hinc
        refine hinc.trans (ENNReal.ofReal_le_ofReal ?_)
        linarith [Real.add_one_le_exp (-(e.rate * (g_hi - g_lo)))]
      rw [ENNReal.ofReal_add hv.load_nonneg (mul_nonneg hv.rate_nonneg (sub_nonneg.2 hgh))]
      exact (measure_union_le _ _).trans (add_le_add h1 h2)
    have hprod := mul_le_mul' hpost hpast_le
    rw [mul_comm (P _), ← ENNReal.ofReal_mul hv.load_nonneg] at hprod
    exact hprod
  have hS2_eq : {ω | backlogM (X ω) (t₀ ω - g_lo) = 0 ∧ 0 < backlogM (X ω) (t₀ ω)
      ∧ (0 < backlogM (X ω) (t₀ ω - g_hi) ∨ 0 < X ω (t₀ ω - g_lo) - X ω (t₀ ω - g_hi))}
      = {ω | (t₀ ω, X ω) ∈ S2} := by
    ext ω; simp [S2, valueAfter_eq (hX.rightContinuous ω _)]
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [hS2_eq]
  exact add_le_add hp1 hp2

/-- **Later-jump outage intersection bound (`measure_outage0_inter_later_jump_le`):**
for `0 ≤ W` and `t₀` independent of `X`,
`P {ω | 0 < backlogM (X ω) (t₀ ω) ∧ 0 < X ω (t₀ ω + W) - X ω (t₀ ω)}`
is at most `ofReal (e.load * (e.rate * W))`. -/
theorem measure_outage0_inter_later_jump_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {t₀ : Ω → Time} (ht₀ : AEMeasurable t₀ P) (hind : IndepFun t₀ X P)
    {W : ℝ} (hW : 0 ≤ W) :
    P {ω | 0 < backlogM (X ω) (t₀ ω) ∧ 0 < X ω (t₀ ω + W) - X ω (t₀ ω)}
      ≤ ENNReal.ofReal (e.load * (e.rate * W)) := by
  have _ := hX.prob
  let S : Set (Time × (Time → ℝ)) :=
    {q | 0 < backlogM q.2 q.1 ∧ 0 < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1}
  have hm1 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 q.1 :=
    measurable_backlogM_comp measurable_snd measurable_fst
  have hm2 : Measurable fun q : Time × (Time → ℝ) =>
      valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1 :=
    (measurable_valueAfter_comp measurable_snd (measurable_fst.add_const W)).sub
      (measurable_valueAfter_comp measurable_snd measurable_fst)
  have hSm : MeasurableSet S :=
    (measurableSet_Ioi (a := (0 : ℝ)).preimage hm1).inter
      (measurableSet_Ioi (a := (0 : ℝ)).preimage hm2)
  have hEq : {ω | 0 < backlogM (X ω) (t₀ ω) ∧ 0 < X ω (t₀ ω + W) - X ω (t₀ ω)}
      = {ω | (t₀ ω, X ω) ∈ S} := by
    ext ω; simp [S, valueAfter_eq (hX.rightContinuous ω _)]
  rw [hEq]
  refine measure_mem_le_of_indepFun ht₀ hXm hind hSm fun t => ?_
  have hEq_t : {ω | (t, X ω) ∈ S}
      = ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi 0)
        ∩ ((fun ω => X ω (t + W) - X ω t) ⁻¹' Set.Ioi 0) := by
    ext ω; simp [S, valueAfter_eq (hX.rightContinuous ω _)]
  have hind_t := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hW
  rw [hEq_t, hind_t.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
    ENNReal.ofReal_mul hv.load_nonneg]
  refine mul_le_mul' (hv.measure_pos_le hX t)
    ((measure_increment_pos_le hX t hW).trans (ENNReal.ofReal_le_ofReal ?_))
  linarith [Real.add_one_le_exp (-(e.rate * W))]

end WiredProbHelpers

/-! ## Section 1b — `keepDraw`, Zero-Rate Episodes, Double-`leaves`, & Wired Fresh-Delay Tail -/

section WiredFreshDelay

variable {H : Type} {R : ℕ}

/-- Constant default coordinate in `p.Val` for every `Part H R`. -/
def wiredZeroVal : (p : Part H R) → p.Val
  | .split _ => 0
  | .offset _ => 0
  | .logRate _ => 0
  | .wander _ _ => fun _ => 0
  | .deviceLogRate _ => 0
  | .deviceWander _ _ => fun _ => 0
  | .reportError _ => fun _ => 0
  | .deviceJitter _ => fun _ => 0
  | .jitterCount _ _ => fun _ => 0
  | .jitterLevel _ _ => fun _ => 0
  | .linkPaused _ _ => fun _ => 0
  | .outage _ _ => fun _ => 0
  | .dropped _ _ _ => false
  | .hostPaused _ => fun _ => 0
  | .reportQuant _ => fun _ => 0
  | .reportOutlier _ => fun _ => 0
  | .txJitterCount _ => fun _ => 0
  | .txJitterLevel _ => fun _ => 0
  | .rxJitterCount _ => fun _ => 0
  | .rxJitterLevel _ => fun _ => 0
  | .pktJitter _ _ => fun _ => 0
  | .mediumStorm _ => fun _ => 0
  | .stormLoss _ _ => fun _ => 0
  | .channelStorm => fun _ => 0

/-- Keep only coordinates in `S : Set (Part H R)`, replacing all others with `wiredZeroVal`. -/
def keepParts (S : Set (Part H R)) (x : PartsSpace H R) : PartsSpace H R := by
  classical exact fun p => if p ∈ S then x p else wiredZeroVal p

/-- Keep only coordinates in `S` of a draw `d : Draw H R`. -/
def keepDraw [DecidableEq H] (S : Set (Part H R)) (d : Draw H R) : Draw H R :=
  Draw.ofParts (keepParts S (d.part (refOrientation H)))

theorem measurable_keepParts (S : Set (Part H R)) : Measurable (keepParts (H := H) (R := R) S) := by
  classical
  refine measurable_pi_iff.mpr fun p => ?_
  by_cases hp : p ∈ S
  · have hfun : (fun x : PartsSpace H R => keepParts S x p) = fun x => x p := by
      funext x; simp [keepParts, hp]
    rw [hfun]; exact measurable_pi_apply p
  · have hfun : (fun x : PartsSpace H R => keepParts S x p) = fun _ => wiredZeroVal p := by
      funext x; simp [keepParts, hp]
    rw [hfun]; exact measurable_const

theorem measurable_keepDraw [DecidableEq H] (S : Set (Part H R)) :
    Measurable (keepDraw (H := H) (R := R) S) :=
  measurable_ofParts.comp
    ((measurable_keepParts S).comp (measurable_pi_iff.mpr (measurable_part _)))

/-- Under `Prior m f P D`, `keepDraw S ∘ D` and `keepDraw T ∘ D` are independent for any disjoint
`S, T : Set (Part H R)`. -/
theorem indepFun_keepDraw_of_disjoint [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {S T : Set (Part H R)} (hdisj : Disjoint S T) :
    IndepFun (fun ω => keepDraw S (D ω)) (fun ω => keepDraw T (D ω)) P := by
  classical
  have _ := hD.prob
  obtain ⟨hY, hν, -, -⟩ := prior_parts hD
  have _ : IsProbabilityMeasure (P.map (partsOf D)) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have h1 : Indep (⨆ p ∈ S, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance)
      (⨆ p ∈ T, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance)
      (P.map (partsOf D)) :=
    indep_iSup_of_disjoint (fun p => (measurable_pi_apply p).comap_le) hν hdisj
  have hcomap : ∀ U : Set (Part H R),
      MeasurableSpace.comap (Draw.ofParts ∘ keepParts (H := H) (R := R) U) inferInstance
        ≤ ⨆ p ∈ U, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance := by
    intro U
    rw [← MeasurableSpace.comap_comp]
    refine (MeasurableSpace.comap_mono measurable_ofParts.comap_le).trans ?_
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun p => ?_
    rw [MeasurableSpace.comap_comp]
    by_cases hp : p ∈ U
    · have hfun : ((fun b : PartsSpace H R => b p) ∘ keepParts U) = fun x => x p := by
        funext x; simp [keepParts, hp]
      rw [hfun]; exact le_iSup₂_of_le p hp le_rfl
    · have hfun : ((fun b : PartsSpace H R => b p) ∘ keepParts U) = fun _ => wiredZeroVal p := by
        funext x; simp [keepParts, hp]
      rw [hfun]; exact (measurable_const.comap_le).trans bot_le
  have hind_parts : IndepFun (Draw.ofParts ∘ keepParts (H := H) (R := R) S)
      (Draw.ofParts ∘ keepParts (H := H) (R := R) T) (P.map (partsOf D)) :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 (hcomap T)) (hcomap S)
  exact indepFun_comp_of_map hY (measurable_ofParts.comp (measurable_keepParts S))
    (measurable_ofParts.comp (measurable_keepParts T)) hind_parts

/-- If `S` contains no `.pktJitter` and no `.dropped`, `keepDraw S` is `maskDraw`-invariant. -/
theorem keepDraw_maskDraw [DecidableEq H] {S : Set (Part H R)}
    (hJ : ∀ i j, Part.pktJitter i j ∉ S) (hDr : ∀ i j q, Part.dropped i j q ∉ S)
    (c : H × H → ℕ) (d : Draw H R) :
    keepDraw S (maskDraw c d) = keepDraw S d := by
  classical
  unfold keepDraw
  congr 1
  funext p
  unfold keepParts
  by_cases hp : p ∈ S
  · simp only [hp, ↓reduceIte]
    cases p with
    | pktJitter i j => exact absurd hp (hJ i j)
    | dropped i j q => exact absurd hp (hDr i j q)
    | _ => rfl
  · simp only [hp, ↓reduceIte]

/-- The set of clock and capture/speaker device-jitter parts (disjoint from all network, pause,
outage, jitter, storm, drop, and split parts). -/
def clockDevParts (H : Type) (R : ℕ) : Set (Part H R) :=
  {p | match p with
    | .offset _ | .logRate _ | .wander _ _ | .deviceLogRate _ | .deviceWander _ _
    | .deviceJitter _ => True
    | _ => False}

theorem keepDraw_clockDev_subset [DecidableEq H] {S : Set (Part H R)}
    (hS : clockDevParts H R ⊆ S) (d : Draw H R) :
    keepDraw (clockDevParts H R) (keepDraw S d) = keepDraw (clockDevParts H R) d := by
  classical
  unfold keepDraw; congr 1; funext q; unfold keepParts
  by_cases hq : q ∈ clockDevParts H R
  · have hqS : q ∈ S := hS hq
    simp only [hq, ↓reduceIte]
    cases q with
    | offset _ | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _
    | deviceJitter _ =>
      simp [Draw.ofParts, Draw.part, hqS]
    | _ => simp [clockDevParts] at hq
  · simp only [hq, ↓reduceIte]

theorem keepDraw_clockDev_timeOfM [DecidableEq H] {m : Told H R} (f : Member m) (d : Draw H R)
    (h : H) (c : ℝ) :
    (keepDraw (clockDevParts H R) d).timeOfM f h c = d.timeOfM f h c := by
  classical
  have h1 : (keepDraw (clockDevParts H R) d).offset = d.offset := by
    funext x; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  have h2 : (keepDraw (clockDevParts H R) d).logRate = d.logRate := by
    funext x; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  have h3 : (keepDraw (clockDevParts H R) d).wander = d.wander := by
    funext x k; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  unfold Draw.timeOfM Draw.clockAdvanceM Draw.logRateAtM
  simp only [h1, h2, h3]

theorem keepDraw_clockDev_readingAtM [DecidableEq H] {m : Told H R} (f : Member m) (d : Draw H R)
    (h : H) (t : Time) :
    (keepDraw (clockDevParts H R) d).readingAtM f h t = d.readingAtM f h t := by
  classical
  have h1 : (keepDraw (clockDevParts H R) d).offset = d.offset := by
    funext x; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  have h2 : (keepDraw (clockDevParts H R) d).logRate = d.logRate := by
    funext x; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  have h3 : (keepDraw (clockDevParts H R) d).wander = d.wander := by
    funext x k; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  unfold Draw.readingAtM Draw.clockAdvanceM Draw.logRateAtM
  simp only [h1, h2, h3]

theorem keepDraw_clockDev_captureAtM [DecidableEq H] {m : Told H R} (f : Member m) (d : Draw H R)
    (n : ℕ) :
    (keepDraw (clockDevParts H R) d).captureAtM f n = d.captureAtM f n := by
  classical
  have h4 : (keepDraw (clockDevParts H R) d).deviceLogRate = d.deviceLogRate := by
    funext x; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  have h5 : (keepDraw (clockDevParts H R) d).deviceWander = d.deviceWander := by
    funext x k; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  have hdev : (keepDraw (clockDevParts H R) d).deviceReadingM f none = d.deviceReadingM f none := by
    funext t; unfold Draw.deviceReadingM Draw.deviceLogRateAtM; simp only [h4, h5]
  unfold Draw.captureAtM Draw.deviceReadingAtM
  simp only [keepDraw_clockDev_timeOfM, hdev]

theorem keepDraw_clockDev_readyAtM [DecidableEq H] {m : Told H R} (f : Member m) (b : ℕ)
    (d : Draw H R) :
    readyAtM f b (keepDraw (clockDevParts H R) d) = readyAtM f b d := by
  classical
  have h6 : (keepDraw (clockDevParts H R) d).deviceJitter = d.deviceJitter := by
    funext x; simp [keepDraw, keepParts, clockDevParts, Draw.ofParts, Draw.part]
  unfold readyAtM fifoMax
  simp only [keepDraw_clockDev_captureAtM, h6]

theorem measurable_readyAtM {m : Told H R} (f : Member m) (b : ℕ) :
    Measurable (readyAtM f b) := by
  have hm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      d.captureAtM f ((k + 1) * m.devBlockSize none - 1) + d.deviceJitter none k := fun k =>
    (measurable_captureAtM f _).add
      ((measurable_pi_apply k).comp ((measurable_pi_apply none).comp measurable_draw_deviceJitter))
  unfold readyAtM fifoMax
  induction b with
  | zero => simpa using hm 0
  | succ b ih =>
    let g : ℕ → Draw H R → ℝ := fun b' d =>
      d.captureAtM f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b'
    have hsup : (fun d : Draw H R => Finset.sup' (Finset.range (b + 1 + 1))
          (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)) (fun b' => g b' d))
        = fun d => max (Finset.sup' (Finset.range (b + 1))
            (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)) (fun b' => g b' d))
          (g (b + 1) d) := by
      funext d
      refine le_antisymm (Finset.sup'_le _ _ fun k hk => ?_) (max_le ?_ ?_)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hk) with hlt | rfl
        · exact le_max_of_le_left (Finset.le_sup' (fun b' => g b' d) (Finset.mem_range.2 hlt))
        · exact le_max_right _ _
      · exact Finset.sup'_le _ _ fun k hk =>
          Finset.le_sup' (fun b' => g b' d)
            (Finset.mem_range.2 ((Finset.mem_range.1 hk).trans (Nat.lt_succ_self _)))
      · exact Finset.le_sup' (fun b' => g b' d) (Finset.mem_range.2 (Nat.lt_succ_self _))
    rw [hsup]
    exact ih.max (hm (b + 1))

/-- **Zero-rate episode process has identically zero backlog almost surely**
(`ae_backlog_eq_zero_of_rate_zero`). -/
theorem ae_backlog_eq_zero_of_rate_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess 0 μ X P) :
    ∀ᵐ ω ∂P, ∀ t : Time, GenerativeWorld.backlog (X ω) t = 0 := by
  have _ := hX.prob
  have hrat : ∀ a b : ℚ, a ≤ b → ∀ᵐ ω ∂P, X ω b = X ω a := by
    intro a b hab
    have hle : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.2 (Rat.cast_le.2 hab)
    have hp := measure_increment_pos_le hX (a : ℝ) hle
    have hsub : (a : ℝ) + ((b : ℝ) - (a : ℝ)) = (b : ℝ) := by ring
    rw [hsub, zero_mul, neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero] at hp
    have hzero : P {ω | 0 < X ω (b : ℝ) - X ω (a : ℝ)} = 0 := le_antisymm hp zero_le
    filter_upwards [compl_mem_ae_iff.2 hzero] with ω hω
    have hge : X ω (a : ℝ) ≤ X ω (b : ℝ) := hX.monotone ω (Rat.cast_le.2 hab)
    have hnot : ¬ (0 < X ω (b : ℝ) - X ω (a : ℝ)) := hω
    linarith
  have hall : ∀ᵐ ω ∂P, ∀ a b : ℚ, a ≤ b → X ω b = X ω a :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      by by_cases h : a ≤ b; · filter_upwards [hrat a b h] with ω hω _; exact hω
         · exact ae_of_all _ fun _ h' => absurd h' h
  filter_upwards [hall] with ω hω t
  have hconst : ∀ s : Time, s ≤ t → X ω s = X ω t := by
    intro s hst
    obtain ⟨a, ha⟩ := exists_rat_lt s
    obtain ⟨b, hb⟩ := exists_rat_gt t
    have hab : a ≤ b := Rat.cast_le.1 (ha.le.trans (hst.trans hb.le))
    have h1 : X ω (a : ℝ) ≤ X ω s := hX.monotone ω ha.le
    have h2 : X ω s ≤ X ω t := hX.monotone ω hst
    have h3 : X ω t ≤ X ω (b : ℝ) := hX.monotone ω hb.le
    have heq := hω a b hab
    linarith
  rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω),
    backlogM_eq_iSup (hX.rightContinuous ω)]
  refine le_antisymm (ciSup_le fun q => ?_) ?_
  · have hq0 : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2
    rw [hconst (t - (q : ℚ)) (by linarith), sub_self, zero_sub]
    linarith
  · exact le_trans (by simp) (le_ciSup (by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      dsimp only
      have hq0 : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2
      rw [hconst (t - (q : ℚ)) (by linarith)]; linarith) ⟨0, le_rfl⟩)

/-- Staircase upper bound on `d.leaves i (d.leaves i t₀) - t₀ = X₁ + backlogM hp (t₀ + X₁)`
where `X₁ = backlogM hp t₀`. -/
def doubleLeavesTail (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  min e.load (e.longer E x)
    + ∑ k : Fin m,
        min e.load (e.longer E (uniformGridPts m x k.castSucc))
          * epIncTail e E Ep (uniformGridPts m x k.succ) (x - uniformGridPts m x k.succ)

theorem doubleLeavesTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hEp : ∀ s, 0 ≤ s → s ≤ x →
      Real.exp (e.rate * s * (e.mgf - 1)) ≤ Ep (e.rate * s * (e.mgf - 1))) :
    0 ≤ doubleLeavesTail e E Ep m x := by
  refine add_nonneg (le_min hv.load_nonneg (hv.longer_nonneg hE hx))
    (Finset.sum_nonneg fun k _ => ?_)
  have hk0 : 0 ≤ uniformGridPts m x k.castSucc :=
    uniformGridPts_zero m x ▸ uniformGridPts_mono hx (Fin.zero_le _)
  have hk1 : 0 ≤ uniformGridPts m x k.succ :=
    uniformGridPts_zero m x ▸ uniformGridPts_mono hx (Fin.zero_le _)
  have hk1_le : uniformGridPts m x k.succ ≤ x := by
    by_cases hm : 0 < m
    · exact (uniformGridPts_mono hx (Fin.le_last _)).trans_eq (uniformGridPts_last hm x)
    · exact absurd k.isLt (by omega)
  exact mul_nonneg (le_min hv.load_nonneg (hv.longer_nonneg hE hk0))
    (epIncTail_nonneg hv hE hk1 (sub_nonneg.2 hk1_le) (hEp _ hk1 hk1_le))

/-- **Double-`leaves` tail bound (`measure_doubleLeaves_sub_gt_le`):**
for `t₀` independent of `X` (`EpisodeProcess e.rate e.law X P`),
`P {ω | x < backlogM (X ω) (t₀ ω) + backlogM (X ω) (t₀ ω + backlogM (X ω) (t₀ ω))}` is at most
`ofReal (doubleLeavesTail e E Ep m x)`. -/
theorem measure_doubleLeaves_sub_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {m : ℕ} (hm : 0 < m)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {t₀ : Ω → Time} (ht₀ : AEMeasurable t₀ P) (hind : IndepFun t₀ X P)
    {x : ℝ} (hx : 0 ≤ x)
    (hEp : ∀ s, 0 ≤ s → s ≤ x →
      Real.exp (e.rate * s * (e.mgf - 1)) ≤ Ep (e.rate * s * (e.mgf - 1))) :
    P {ω | x < backlogM (X ω) (t₀ ω) + backlogM (X ω) (t₀ ω + backlogM (X ω) (t₀ ω))}
      ≤ ENNReal.ofReal (doubleLeavesTail e E Ep m x) := by
  have _ := hX.prob
  set a := uniformGridPts m x
  have ha0 : a 0 = 0 := uniformGridPts_zero m x
  have ham : Monotone a := uniformGridPts_mono hx
  have halast : a (Fin.last m) = x := uniformGridPts_last hm x
  have hcov : {ω | x < backlogM (X ω) (t₀ ω) + backlogM (X ω) (t₀ ω + backlogM (X ω) (t₀ ω))}
      ⊆ {ω | x < backlogM (X ω) (t₀ ω)}
        ∪ ⋃ k : Fin m, {ω | a k.castSucc < backlogM (X ω) (t₀ ω)
            ∧ x - a k.succ < X ω (t₀ ω + a k.succ) - X ω (t₀ ω)} := by
    intro ω hlt
    change x < backlogM (X ω) (t₀ ω) + backlogM (X ω) (t₀ ω + backlogM (X ω) (t₀ ω)) at hlt
    by_cases h1 : x < backlogM (X ω) (t₀ ω)
    · exact Or.inl h1
    · right
      have hX1_le : backlogM (X ω) (t₀ ω) ≤ x := not_lt.1 h1
      have hX1_pos : 0 < backlogM (X ω) (t₀ ω) := by
        by_contra hle
        have h0 : backlogM (X ω) (t₀ ω) = 0 :=
          le_antisymm (not_lt.1 hle) (backlogM_nonneg (hX.rightContinuous ω) _)
        rw [h0, add_zero, zero_add] at hlt
        linarith
      have hex : ∃ k : Fin m, a k.castSucc < backlogM (X ω) (t₀ ω)
          ∧ backlogM (X ω) (t₀ ω) ≤ a k.succ := by
        have hP : ∃ j : ℕ, ∃ hjm : j < m, backlogM (X ω) (t₀ ω) ≤ a ⟨j + 1, Nat.succ_lt_succ hjm⟩ :=
          ⟨m - 1, Nat.sub_lt hm Nat.one_pos, by
            have : (⟨m - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hm Nat.one_pos)⟩ : Fin (m + 1))
                = Fin.last m := by ext; simp; omega
            rw [this, halast]; exact hX1_le⟩
        let j := Nat.find hP
        obtain ⟨hjm, hj2⟩ := Nat.find_spec hP
        refine ⟨⟨j, hjm⟩, ?_, hj2⟩
        by_cases hj0 : j = 0
        · have heq : (⟨j, hjm⟩ : Fin m).castSucc = 0 := by ext; exact hj0
          rw [heq, ha0]; exact hX1_pos
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hlt_find := Nat.find_min hP (Nat.sub_lt hjpos Nat.one_pos)
          push Not at hlt_find
          have hprev := hlt_find (Nat.lt_of_lt_of_le (Nat.sub_lt hjpos Nat.one_pos) hjm.le)
          have hfin : (⟨j - 1 + 1, Nat.succ_lt_succ
              (Nat.lt_of_lt_of_le (Nat.sub_lt hjpos Nat.one_pos) hjm.le)⟩ : Fin (m + 1))
              = (⟨j, hjm⟩ : Fin m).castSucc := by ext; simp; omega
          rwa [hfin] at hprev
      obtain ⟨k, hk1, hk2⟩ := hex
      refine Set.mem_iUnion.2 ⟨k, hk1, ?_⟩
      have hinc := backlogM_leaves_le_inc (hX.monotone ω) (hX.rightContinuous ω) (t₀ ω)
      have hmono_inc : X ω (t₀ ω + backlogM (X ω) (t₀ ω)) ≤ X ω (t₀ ω + a k.succ) :=
        hX.monotone ω (by linarith)
      linarith
  have hm_b : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 q.1 :=
    measurable_backlogM_comp measurable_snd measurable_fst
  have hp1 : P {ω | x < backlogM (X ω) (t₀ ω)}
      ≤ ENNReal.ofReal (min e.load (e.longer E x)) := by
    let S : Set (Time × (Time → ℝ)) := {q | x < backlogM q.2 q.1}
    have hSm : MeasurableSet S := measurableSet_Ioi (a := x).preimage hm_b
    change P {ω | (t₀ ω, X ω) ∈ S} ≤ _
    refine measure_mem_le_of_indepFun ht₀ hXm hind hSm fun t => ?_
    rw [ENNReal.ofReal_min]
    refine le_min ?_ (hv.measure_gt_le hE hX t hx)
    exact (measure_mono fun ω hω => lt_of_le_of_lt hx hω).trans (hv.measure_pos_le hX t)
  have hpk : ∀ k : Fin m,
      P {ω | a k.castSucc < backlogM (X ω) (t₀ ω)
          ∧ x - a k.succ < X ω (t₀ ω + a k.succ) - X ω (t₀ ω)}
        ≤ ENNReal.ofReal (min e.load (e.longer E (a k.castSucc))
            * epIncTail e E Ep (a k.succ) (x - a k.succ)) := fun k => by
    have hk0 : 0 ≤ a k.castSucc := ha0 ▸ ham (Fin.zero_le _)
    have hk1 : 0 ≤ a k.succ := ha0 ▸ ham (Fin.zero_le _)
    have hk1_le : a k.succ ≤ x := halast ▸ ham (Fin.le_last _)
    let Sk : Set (Time × (Time → ℝ)) :=
      {q | a k.castSucc < backlogM q.2 q.1
        ∧ x - a k.succ < valueAfter q.2 (q.1 + a k.succ) - valueAfter q.2 q.1}
    have hm_inc : Measurable fun q : Time × (Time → ℝ) =>
        valueAfter q.2 (q.1 + a k.succ) - valueAfter q.2 q.1 :=
      (measurable_valueAfter_comp measurable_snd (measurable_fst.add_const (a k.succ))).sub
        (measurable_valueAfter_comp measurable_snd measurable_fst)
    have hSkm : MeasurableSet Sk :=
      (measurableSet_Ioi (a := a k.castSucc).preimage hm_b).inter
        (measurableSet_Ioi (a := x - a k.succ).preimage hm_inc)
    have hEq : {ω | a k.castSucc < backlogM (X ω) (t₀ ω)
          ∧ x - a k.succ < X ω (t₀ ω + a k.succ) - X ω (t₀ ω)}
        = {ω | (t₀ ω, X ω) ∈ Sk} := by
      ext ω; simp [Sk, valueAfter_eq (hX.rightContinuous ω _)]
    rw [hEq]
    refine measure_mem_le_of_indepFun ht₀ hXm hind hSkm fun t => ?_
    have hEq_t : {ω | (t, X ω) ∈ Sk}
        = ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi (a k.castSucc))
          ∩ ((fun ω => X ω (t + a k.succ) - X ω t) ⁻¹' Set.Ioi (x - a k.succ)) := by
      ext ω; simp [Sk, valueAfter_eq (hX.rightContinuous ω _)]
    have hind_t := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hk1
    rw [hEq_t, hind_t.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      ENNReal.ofReal_mul (le_min hv.load_nonneg (hv.longer_nonneg hE hk0))]
    refine mul_le_mul' ?_ (measure_epInc_gt_le hv hE hX t hk1 (sub_nonneg.2 hk1_le)
      (hEp _ hk1 hk1_le))
    rw [ENNReal.ofReal_min]
    refine le_min ?_ (hv.measure_gt_le hE hX t hk0)
    exact (measure_mono fun ω hω => lt_of_le_of_lt hk0 hω).trans (hv.measure_pos_le hX t)
  have hsum_nn : ∀ k : Fin m, 0 ≤ min e.load (e.longer E (a k.castSucc))
      * epIncTail e E Ep (a k.succ) (x - a k.succ) := fun k => by
    have hk0 : 0 ≤ a k.castSucc := ha0 ▸ ham (Fin.zero_le _)
    have hk1 : 0 ≤ a k.succ := ha0 ▸ ham (Fin.zero_le _)
    have hk1_le : a k.succ ≤ x := halast ▸ ham (Fin.le_last _)
    exact mul_nonneg (le_min hv.load_nonneg (hv.longer_nonneg hE hk0))
      (epIncTail_nonneg hv hE hk1 (sub_nonneg.2 hk1_le) (hEp _ hk1 hk1_le))
  calc P {ω | x < backlogM (X ω) (t₀ ω) + backlogM (X ω) (t₀ ω + backlogM (X ω) (t₀ ω))}
      ≤ P {ω | x < backlogM (X ω) (t₀ ω)}
        + ∑ k : Fin m, P {ω | a k.castSucc < backlogM (X ω) (t₀ ω)
            ∧ x - a k.succ < X ω (t₀ ω + a k.succ) - X ω (t₀ ω)} :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_fintype_le _ _)))
    _ ≤ ENNReal.ofReal (min e.load (e.longer E x))
        + ∑ k : Fin m, ENNReal.ofReal (min e.load (e.longer E (a k.castSucc))
            * epIncTail e E Ep (a k.succ) (x - a k.succ)) :=
        add_le_add hp1 (Finset.sum_le_sum fun k _ => hpk k)
    _ = ENNReal.ofReal (doubleLeavesTail e E Ep m x) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hsum_nn k),
          ← ENNReal.ofReal_add (le_min hv.load_nonneg (hv.longer_nonneg hE hx))
            (Finset.sum_nonneg fun k _ => hsum_nn k)]
        rfl

/-- Staircase upper bound on `backlogM X t + (X (t + C) - X t)` at a fixed time `t`. -/
def windowTail (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (m : ℕ) (C y : ℝ) : ℝ :=
  min (e.load + e.rate * C)
    (staircaseStep m (fun z => min e.load (e.longer E z)) (epIncTail e E Ep C) y)

theorem windowTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid)
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (m : ℕ) {C y : ℝ}
    (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hEp : Real.exp (e.rate * C * (e.mgf - 1)) ≤ Ep (e.rate * C * (e.mgf - 1))) :
    0 ≤ windowTail e E Ep m C y :=
  le_min (add_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg hC))
    (staircaseStep_nonneg hy
      (fun _ hz => le_min hv.load_nonneg (hv.longer_nonneg hE hz))
      (fun _ hz => epIncTail_nonneg hv hE hC hz hEp))

/-- Tail of `backlogM X t + (X (t + C) - X t)` at a fixed time `t`. -/
theorem measure_backlog_window_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {m : ℕ} (hm : 0 < m)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P) (t : Time)
    {C y : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hEp : Real.exp (e.rate * C * (e.mgf - 1)) ≤ Ep (e.rate * C * (e.mgf - 1))) :
    P {ω | y < backlogM (X ω) t + (X ω (t + C) - X ω t)}
      ≤ ENNReal.ofReal (windowTail e E Ep m C y) := by
  have _ := hX.prob
  rw [windowTail, ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · have hcov : {ω | y < backlogM (X ω) t + (X ω (t + C) - X ω t)}
        ⊆ {ω | 0 < backlogM (X ω) t} ∪ {ω | 0 < X ω (t + C) - X ω t} := by
      intro ω hlt
      change y < backlogM (X ω) t + (X ω (t + C) - X ω t) at hlt
      by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
      linarith
    rw [ENNReal.ofReal_add hv.load_nonneg (mul_nonneg hv.rate_nonneg hC)]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      (hv.measure_pos_le hX t)
      ((measure_increment_pos_le hX t hC).trans (ENNReal.ofReal_le_ofReal ?_))))
    linarith [Real.add_one_le_exp (-(e.rate * C))]
  · have hlast := uniformGridPts_last hm y
    have hstep := measure_add_gt_le_staircase (P := P) (m := m)
      (U := fun ω => backlogM (X ω) t) (V := fun ω => X ω (t + C) - X ω t)
      (tU := fun z => min e.load (e.longer E z)) (tV := epIncTail e E Ep C)
      (a := uniformGridPts m y) (uniformGridPts_zero m y) (uniformGridPts_mono hy)
      (fun _ hz => le_min hv.load_nonneg (hv.longer_nonneg hE hz))
      (fun _ hz => epIncTail_nonneg hv hE hC hz hEp)
      (fun z hz => by
        rw [ENNReal.ofReal_min]
        refine le_min ?_ (hv.measure_gt_le hE hX t hz)
        exact (measure_mono fun ω hω => lt_of_le_of_lt hz hω).trans (hv.measure_pos_le hX t))
      (fun z hz => measure_epInc_gt_le hv hE hX t hC hz hEp)
      (fun k => by
        have hind := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hC
        have hrem : 0 ≤ uniformGridPts m y (Fin.last m) - uniformGridPts m y k.succ :=
          sub_nonneg.2 (uniformGridPts_mono hy (Fin.le_last _))
        change P (((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi _)
            ∩ ((fun ω => X ω (t + C) - X ω t) ⁻¹' Set.Ioi _)) ≤ _
        rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
        exact mul_le_mul' le_rfl (measure_epInc_gt_le hv hE hX t hC hrem hEp))
    simpa only [hlast, staircaseStep] using hstep

/-- Staircase convolution of an independent random nonnegative delay `U` with
`backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω))` where `(U, τ)` is independent of `X`. -/
theorem measure_add_backlog_window_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g m : ℕ} (hg : 0 < g) (hm : 0 < m)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {U : Ω → ℝ} {τ : Ω → Time} (hUm : AEMeasurable U P) (hτm : AEMeasurable τ P)
    (hind : IndepFun (fun ω => (U ω, τ ω)) X P)
    {tU : ℝ → ℝ} (htU0 : ∀ x, 0 ≤ x → 0 ≤ tU x)
    (hU : ∀ x, 0 ≤ x → P {ω | x < U ω} ≤ ENNReal.ofReal (tU x))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hEp : Real.exp (e.rate * C * (e.mgf - 1)) ≤ Ep (e.rate * C * (e.mgf - 1))) :
    P {ω | B < U ω + (backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω)))}
      ≤ ENNReal.ofReal (staircaseStep g tU (windowTail e E Ep m C) B) := by
  have hm_w : Measurable fun q : (ℝ × Time) × (Time → ℝ) =>
      backlogM q.2 q.1.2 + (valueAfter q.2 (q.1.2 + C) - valueAfter q.2 q.1.2) :=
    (measurable_backlogM_comp measurable_snd (measurable_snd.comp measurable_fst)).add
      ((measurable_valueAfter_comp measurable_snd
        ((measurable_snd.comp measurable_fst).add_const C)).sub
        (measurable_valueAfter_comp measurable_snd (measurable_snd.comp measurable_fst)))
  have hV_cond : ∀ (x y : ℝ), 0 ≤ y →
      P ({ω | x < U ω} ∩ {ω | y < backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω))})
        ≤ P {ω | x < U ω} * ENNReal.ofReal (windowTail e E Ep m C y) := by
    intro x y hy
    let S : Set ((ℝ × Time) × (Time → ℝ)) :=
      {q | x < q.1.1 ∧ y < backlogM q.2 q.1.2
        + (valueAfter q.2 (q.1.2 + C) - valueAfter q.2 q.1.2)}
    have hSm : MeasurableSet S :=
      (measurableSet_Ioi (a := x).preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_Ioi (a := y).preimage hm_w)
    have hEq : ({ω | x < U ω}
          ∩ {ω | y < backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω))})
        = (fun ω => ((U ω, τ ω), X ω)) ⁻¹' S := by
      ext ω; simp [S, valueAfter_eq (hX.rightContinuous ω _)]
    have hZ := hUm.prodMk hτm
    rw [hEq, ← Measure.map_apply_of_aemeasurable (hZ.prodMk hXm) hSm,
      (indepFun_iff_map_prod_eq_prod_map_map hZ hXm).mp hind, Measure.prod_apply hSm]
    have hsect : ∀ z : ℝ × Time, P.map X (Prod.mk z ⁻¹' S)
        ≤ Set.indicator {z : ℝ × Time | x < z.1}
            (fun _ => ENNReal.ofReal (windowTail e E Ep m C y)) z := by
      intro ⟨u, t⟩
      by_cases hu : x < u
      · rw [Set.indicator_of_mem hu]
        have hEq_t : Prod.mk (u, t) ⁻¹' S
            = {f : Time → ℝ | y < backlogM f t + (valueAfter f (t + C) - valueAfter f t)} := by
          ext f; simp [S, hu]
        have hmq : MeasurableSet {f : Time → ℝ | y < backlogM f t
              + (valueAfter f (t + C) - valueAfter f t)} :=
          measurableSet_Ioi (a := y).preimage
            ((measurable_backlogM_comp measurable_id measurable_const).add
              ((measurable_valueAfter_comp measurable_id measurable_const).sub
                (measurable_valueAfter_comp measurable_id measurable_const)))
        rw [hEq_t, Measure.map_apply_of_aemeasurable hXm hmq]
        have hEq' : X ⁻¹' {f : Time → ℝ | y < backlogM f t
              + (valueAfter f (t + C) - valueAfter f t)}
            = {ω | y < backlogM (X ω) t + (X ω (t + C) - X ω t)} := by
          ext ω; simp [valueAfter_eq (hX.rightContinuous ω _)]
        rw [hEq']
        exact measure_backlog_window_gt_le hv hE hm hX t hC hy hEp
      · rw [Set.indicator_of_notMem hu]
        have hemp : Prod.mk (u, t) ⁻¹' S = ∅ := by ext f; simp [S, hu]
        rw [hemp, measure_empty]
    have hmx : MeasurableSet {z : ℝ × Time | x < z.1} :=
      measurableSet_Ioi (a := x).preimage measurable_fst
    calc ∫⁻ z, P.map X (Prod.mk z ⁻¹' S) ∂(P.map fun ω => (U ω, τ ω))
        ≤ ∫⁻ z, Set.indicator {z : ℝ × Time | x < z.1}
            (fun _ => ENNReal.ofReal (windowTail e E Ep m C y)) z
            ∂(P.map fun ω => (U ω, τ ω)) := lintegral_mono hsect
      _ = ENNReal.ofReal (windowTail e E Ep m C y)
          * P.map (fun ω => (U ω, τ ω)) {z : ℝ × Time | x < z.1} := by
          rw [lintegral_indicator hmx, setLIntegral_const]
      _ = P {ω | x < U ω} * ENNReal.ofReal (windowTail e E Ep m C y) := by
          rw [mul_comm, Measure.map_apply_of_aemeasurable hZ hmx]
          rfl
  have hV_marg : ∀ y, 0 ≤ y →
      P {ω | y < backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω))}
        ≤ ENNReal.ofReal (windowTail e E Ep m C y) := by
    intro y hy
    let S : Set ((ℝ × Time) × (Time → ℝ)) :=
      {q | y < backlogM q.2 q.1.2 + (valueAfter q.2 (q.1.2 + C) - valueAfter q.2 q.1.2)}
    have hSm : MeasurableSet S := measurableSet_Ioi (a := y).preimage hm_w
    have hEq : {ω | y < backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω))}
        = {ω | ((U ω, τ ω), X ω) ∈ S} := by
      ext ω; simp [S, valueAfter_eq (hX.rightContinuous ω _)]
    rw [hEq]
    refine measure_mem_le_of_indepFun (hUm.prodMk hτm) hXm hind hSm fun ⟨u, t⟩ => ?_
    have hEq_t : {ω | ((u, t), X ω) ∈ S}
        = {ω | y < backlogM (X ω) t + (X ω (t + C) - X ω t)} := by
      ext ω; simp [S, valueAfter_eq (hX.rightContinuous ω _)]
    rw [hEq_t]
    exact measure_backlog_window_gt_le hv hE hm hX t hC hy hEp
  have hlast := uniformGridPts_last hg B
  have hst := measure_add_gt_le_staircase (P := P) (m := g)
    (U := U) (V := fun ω => backlogM (X ω) (τ ω) + (X ω (τ ω + C) - X ω (τ ω)))
    (tU := tU) (tV := windowTail e E Ep m C)
    (a := uniformGridPts g B) (uniformGridPts_zero g B) (uniformGridPts_mono hB)
    htU0 (fun _ hy => windowTail_nonneg hv hE m hC hy hEp) hU hV_marg
    (fun k => hV_cond (uniformGridPts g B k.castSucc)
      (uniformGridPts g B (Fin.last g) - uniformGridPts g B k.succ)
      (sub_nonneg.2 (uniformGridPts_mono hB (Fin.le_last _))))
  simpa only [hlast, staircaseStep] using hst

/-- Helper: double-`leaves` delay `W₁(d) = d.leaves m.sender (d.leaves m.sender t₀) - t₀`. -/
def wiredW1Of {m : Told H R} (f : Member m) (b : ℕ) (d : Draw H R) : ℝ :=
  let t := readyAtM f b d
  backlogM (d.hostPaused m.sender) t
    + backlogM (d.hostPaused m.sender) (t + backlogM (d.hostPaused m.sender) t)

/-- Helper: link-pause delay `W₂(d) = backlogM (linkPaused m.sender j) (t₀ + W₁(d))`. -/
def wiredW2Of {m : Told H R} (f : Member m) (j : H) (b : ℕ) (d : Draw H R) : ℝ :=
  backlogM (d.linkPaused m.sender j) (readyAtM f b d + wiredW1Of f b d)

private theorem measurable_wiredW1Of {m : Told H R} (f : Member m) (b : ℕ) :
    Measurable (wiredW1Of f b) := by
  have hm_t : Measurable (readyAtM f b) := measurable_readyAtM f b
  have hm_hp : Measurable fun d : Draw H R => d.hostPaused m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
  have hm_b1 : Measurable fun d : Draw H R => backlogM (d.hostPaused m.sender) (readyAtM f b d) :=
    measurable_backlogM_comp hm_hp hm_t
  exact hm_b1.add (measurable_backlogM_comp hm_hp (hm_t.add hm_b1))

private theorem measurable_wiredW2Of {m : Told H R} (f : Member m) (j : H) (b : ℕ) :
    Measurable (wiredW2Of f j b) := by
  have hm_lp : Measurable fun d : Draw H R => d.linkPaused m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
  exact measurable_backlogM_comp hm_lp ((measurable_readyAtM f b).add (measurable_wiredW1Of f b))

private theorem wiredW1Of_keepDraw [DecidableEq H] {m : Told H R} (f : Member m) (b : ℕ)
    {S : Set (Part H R)} (hcd : clockDevParts H R ⊆ S) (hhp : .hostPaused m.sender ∈ S)
    (d : Draw H R) : wiredW1Of f b (keepDraw S d) = wiredW1Of f b d := by
  classical
  have hrt : readyAtM f b (keepDraw S d) = readyAtM f b d := by
    rw [← keepDraw_clockDev_readyAtM f b (keepDraw S d), keepDraw_clockDev_subset hcd d,
      keepDraw_clockDev_readyAtM]
  have hhp' : (keepDraw S d).hostPaused m.sender = d.hostPaused m.sender := by
    simp [keepDraw, keepParts, hhp, Draw.ofParts, Draw.part]
  unfold wiredW1Of; simp only [hrt, hhp']

private theorem wiredW2Of_keepDraw [DecidableEq H] {m : Told H R} (f : Member m) (j : H) (b : ℕ)
    {S : Set (Part H R)} (hcd : clockDevParts H R ⊆ S) (hhp : .hostPaused m.sender ∈ S)
    (hlp : .linkPaused m.sender j ∈ S) (d : Draw H R) :
    wiredW2Of f j b (keepDraw S d) = wiredW2Of f j b d := by
  classical
  have hrt : readyAtM f b (keepDraw S d) = readyAtM f b d := by
    rw [← keepDraw_clockDev_readyAtM f b (keepDraw S d), keepDraw_clockDev_subset hcd d,
      keepDraw_clockDev_readyAtM]
  have hlp' : (keepDraw S d).linkPaused m.sender j = d.linkPaused m.sender j := by
    simp [keepDraw, keepParts, hlp, Draw.ofParts, Draw.part]
  unfold wiredW2Of
  rw [hrt, wiredW1Of_keepDraw f b hcd hhp d, hlp']

private theorem measure_wired_ep_gt_le [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {j : H} (hj : j ≠ m.sender) (b : ℕ)
    (ep : DelayEpisodeSpecs m f m.sender j) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {m₁ g₁ m₂ g₂ : ℕ} (hm₁ : 0 < m₁) (hg₁ : 0 < g₁) (hm₂ : 0 < m₂) (hg₂ : 0 < g₂)
    {B_ep C_j : ℝ} (hB_ep : 0 ≤ B_ep) (hCj0 : 0 ≤ C_j)
    (hEp_tx : ∀ s, 0 ≤ s → s ≤ B_ep →
      Real.exp (ep.hostTx.rate * s * (ep.hostTx.mgf - 1))
        ≤ Ep (ep.hostTx.rate * s * (ep.hostTx.mgf - 1)))
    (hEp_rx : Real.exp (ep.hostRx.rate * C_j * (ep.hostRx.mgf - 1))
      ≤ Ep (ep.hostRx.rate * C_j * (ep.hostRx.mgf - 1))) :
    P {ω | B_ep < (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))
        + (backlogM ((D ω).hostPaused j)
            (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
          + ((D ω).hostPaused j
              (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) + C_j)
            - (D ω).hostPaused j
              (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))))}
      ≤ ENNReal.ofReal (staircaseStep g₂
          (staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁) (scaledLonger 1 ep.linkPause E))
          (windowTail ep.hostRx E Ep m₂ C_j) B_ep) := by
  have _ := hD.prob
  have hX1 : EpisodeProcess ep.hostTx.rate ep.hostTx.law
      (fun ω => (D ω).hostPaused m.sender) P := by
    rw [ep.hostTx_rate, ep.hostTx_law]; exact episodeProcess_hostPaused hD m.sender
  have hX2 : EpisodeProcess ep.linkPause.rate ep.linkPause.law
      (fun ω => (D ω).linkPaused m.sender j) P := by
    rw [ep.linkPause_rate, ep.linkPause_law]; exact episodeProcess_linkPaused hD m.sender j
  have hX3 : EpisodeProcess ep.hostRx.rate ep.hostRx.law (fun ω => (D ω).hostPaused j) P := by
    rw [ep.hostRx_rate, ep.hostRx_law]; exact episodeProcess_hostPaused hD j
  have hm_hp : ∀ h, Measurable fun d : Draw H R => d.hostPaused h := fun h =>
    (measurable_pi_apply h).comp measurable_draw_hostPaused
  have hm_lp : Measurable fun d : Draw H R => d.linkPaused m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
  have ht0_aem : AEMeasurable (fun ω => readyAtM f b (D ω)) P :=
    (measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable
  have hind_t0_hp0 : IndepFun (fun ω => readyAtM f b (D ω))
      (fun ω => (D ω).hostPaused m.sender) P := by
    have hdisj : Disjoint (clockDevParts H R) {.hostPaused m.sender} := by
      rw [Set.disjoint_singleton_right]; simp [clockDevParts]
    exact ((indepFun_keepDraw_of_disjoint hD hdisj).comp (measurable_readyAtM f b)
      (hm_hp m.sender)).congr
      (ae_of_all _ fun ω => keepDraw_clockDev_readyAtM f b (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  let tW1_safe : ℝ → ℝ := fun x =>
    if x ≤ B_ep then doubleLeavesTail ep.hostTx E Ep m₁ x else 1
  have htW1_nn : ∀ x, 0 ≤ x → 0 ≤ tW1_safe x := fun x hx => by
    dsimp only [tW1_safe]; split_ifs with hle
    · exact doubleLeavesTail_nonneg ep.hostTx_valid hE m₁ hx
        (fun s hs1 hs2 => hEp_tx s hs1 (hs2.trans hle))
    · exact zero_le_one
  have hW1_le : ∀ x, 0 ≤ x → P {ω | x < wiredW1Of f b (D ω)}
      ≤ ENNReal.ofReal (tW1_safe x) := fun x hx => by
    dsimp only [tW1_safe]; split_ifs with hle
    · exact measure_doubleLeaves_sub_gt_le ep.hostTx_valid hE hm₁ hX1
        (hD.hostPaused_law m.sender).aemeasurable_path ht0_aem hind_t0_hp0 hx
        (fun s hs1 hs2 => hEp_tx s hs1 (hs2.trans hle))
    · rw [ENNReal.ofReal_one]; exact prob_le_one
  have hW1_aem : AEMeasurable (fun ω => wiredW1Of f b (D ω)) P :=
    (measurable_wiredW1Of f b).comp_aemeasurable hD.aemeasurable
  have htlv_aem : AEMeasurable (fun ω => readyAtM f b (D ω) + wiredW1Of f b (D ω)) P :=
    ht0_aem.add hW1_aem
  have hind_lv_lp : IndepFun (fun ω => (wiredW1Of f b (D ω),
        readyAtM f b (D ω) + wiredW1Of f b (D ω)))
      (fun ω => (D ω).linkPaused m.sender j) P := by
    let S₁ : Set (Part H R) := clockDevParts H R ∪ {.hostPaused m.sender}
    have hdisj : Disjoint S₁ {.linkPaused m.sender j} := by
      rw [Set.disjoint_singleton_right]; simp [S₁, clockDevParts]
    exact ((indepFun_keepDraw_of_disjoint hD hdisj).comp
      ((measurable_wiredW1Of f b).prodMk ((measurable_readyAtM f b).add (measurable_wiredW1Of f b)))
      hm_lp).congr
      (ae_of_all _ fun ω => Prod.ext
        (wiredW1Of_keepDraw f b Set.subset_union_left (Or.inr rfl) (D ω))
        (by
          dsimp only [Function.comp_apply, Pi.add_apply]
          rw [← keepDraw_clockDev_readyAtM f b (keepDraw S₁ (D ω)),
            keepDraw_clockDev_subset Set.subset_union_left (D ω), keepDraw_clockDev_readyAtM,
            wiredW1Of_keepDraw f b Set.subset_union_left (Or.inr rfl) (D ω)]))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  have hW12_le : ∀ y, 0 ≤ y → P {ω | y < wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)}
      ≤ ENNReal.ofReal (staircaseStep g₁ tW1_safe (scaledLonger 1 ep.linkPause E) y) := by
    intro y hy
    have hEq : {ω | y < wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)}
        = {ω | y < wiredW1Of f b (D ω)
            + 1 * backlogM ((D ω).linkPaused m.sender j)
                (readyAtM f b (D ω) + wiredW1Of f b (D ω))} := by
      ext ω; simp [wiredW2Of]
    rw [hEq]
    exact measure_add_scaled_backlogM_gt_le hg₁ ep.linkPause_valid hE hX2
      (hD.linkPaused_law m.sender j).aemeasurable_path hW1_aem htlv_aem hind_lv_lp
      htW1_nn hW1_le zero_le_one hy
  have hW12_aem : AEMeasurable (fun ω => wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) P :=
    hW1_aem.add ((measurable_wiredW2Of f j b).comp_aemeasurable hD.aemeasurable)
  have htrel_aem : AEMeasurable (fun ω =>
      readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))) P :=
    ht0_aem.add hW12_aem
  have hind_rel_hpj : IndepFun (fun ω => (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω),
        readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))))
      (fun ω => (D ω).hostPaused j) P := by
    let S₂ : Set (Part H R) := clockDevParts H R ∪ {.hostPaused m.sender, .linkPaused m.sender j}
    have hdisj : Disjoint S₂ {.hostPaused j} := by
      rw [Set.disjoint_singleton_right]; simp [S₂, clockDevParts, hj]
    exact ((indepFun_keepDraw_of_disjoint hD hdisj).comp
      (((measurable_wiredW1Of f b).add (measurable_wiredW2Of f j b)).prodMk
        ((measurable_readyAtM f b).add
          ((measurable_wiredW1Of f b).add (measurable_wiredW2Of f j b))))
      (hm_hp j)).congr
      (ae_of_all _ fun ω => by
        have hhp2 : Part.hostPaused m.sender ∈ S₂ := Or.inr (Set.mem_insert _ _)
        have hlp2 : Part.linkPaused m.sender j ∈ S₂ :=
          Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hw1 := wiredW1Of_keepDraw f b Set.subset_union_left hhp2 (D ω)
        have hw2 := wiredW2Of_keepDraw f j b Set.subset_union_left hhp2 hlp2 (D ω)
        have hrt : readyAtM f b (keepDraw S₂ (D ω)) = readyAtM f b (D ω) := by
          rw [← keepDraw_clockDev_readyAtM f b (keepDraw S₂ (D ω)),
            keepDraw_clockDev_subset Set.subset_union_left (D ω), keepDraw_clockDev_readyAtM]
        exact Prod.ext (by dsimp only [Function.comp_apply, Pi.add_apply]; rw [hw1, hw2])
          (by dsimp only [Function.comp_apply, Pi.add_apply]; rw [hrt, hw1, hw2]))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  have hst1_congr : ∀ y, 0 ≤ y → y ≤ B_ep →
      staircaseStep g₁ tW1_safe (scaledLonger 1 ep.linkPause E) y
        = staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁)
            (scaledLonger 1 ep.linkPause E) y := fun y hy hyB => by
    unfold staircaseStep staircaseSumBound
    have hle_pt : ∀ k : Fin (g₁ + 1), uniformGridPts g₁ y k ≤ B_ep := fun k =>
      ((uniformGridPts_mono hy (Fin.le_last k)).trans_eq (uniformGridPts_last hg₁ y)).trans hyB
    rw [show tW1_safe (uniformGridPts g₁ y (Fin.last g₁))
        = doubleLeavesTail ep.hostTx E Ep m₁ (uniformGridPts g₁ y (Fin.last g₁))
      from ite_eq_left (hle_pt _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show tW1_safe (uniformGridPts g₁ y k.castSucc)
        = doubleLeavesTail ep.hostTx E Ep m₁ (uniformGridPts g₁ y k.castSucc)
      from ite_eq_left (hle_pt _)]
  have hst2_eq : staircaseStep g₂
        (staircaseStep g₁ tW1_safe (scaledLonger 1 ep.linkPause E))
        (windowTail ep.hostRx E Ep m₂ C_j) B_ep
      = staircaseStep g₂
        (staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁) (scaledLonger 1 ep.linkPause E))
        (windowTail ep.hostRx E Ep m₂ C_j) B_ep := by
    rw [staircaseStep, staircaseStep, staircaseSumBound, staircaseSumBound]
    have h0 : ∀ k : Fin (g₂ + 1), 0 ≤ uniformGridPts g₂ B_ep k := fun k =>
      uniformGridPts_zero g₂ B_ep ▸ uniformGridPts_mono hB_ep (Fin.zero_le k)
    have hle : ∀ k : Fin (g₂ + 1), uniformGridPts g₂ B_ep k ≤ B_ep := fun k =>
      (uniformGridPts_mono hB_ep (Fin.le_last k)).trans_eq (uniformGridPts_last hg₂ B_ep)
    rw [hst1_congr _ (h0 _) (hle _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hst1_congr _ (h0 _) (hle _)]
  rw [← hst2_eq]
  exact measure_add_backlog_window_gt_le hg₂ hm₂ ep.hostRx_valid hE hX3
    (hD.hostPaused_law j).aemeasurable_path hW12_aem htrel_aem hind_rel_hpj
    (fun _ hy => staircaseStep_nonneg hy htW1_nn
      (fun _ hz => scaledLonger_nonneg ep.linkPause_valid hE hz))
    hW12_le hCj0 hB_ep hEp_rx

private theorem measure_wired_tx_gt_le [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {j : H} (b : ℕ) (jb : JitterTailBounds m f m.sender j)
    {b_tx : ℝ} (htx : 0 ≤ b_tx) :
    P {ω | b_tx < (D ω).txJitter m.sender (readyAtM f b (D ω) + wiredW1Of f b (D ω))}
      ≤ ENNReal.ofReal (jb.txTail b_tx) := by
  have _ := hD.prob
  have _ := f.txJitterLaw_prob m.sender
  let S_tx : Set (Part H R) :=
    clockDevParts H R ∪ {.hostPaused m.sender, .txJitterCount m.sender}
  have hdisj : Disjoint S_tx {.txJitterLevel m.sender} := by
    rw [Set.disjoint_singleton_right]; simp [S_tx, clockDevParts]
  have hm_tc : Measurable fun d : Draw H R => d.txJitterCount m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_txJitterCount
  have hm_tl : Measurable fun d : Draw H R => d.txJitterLevel m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_txJitterLevel
  have hind : IndepFun (fun ω => ((D ω).txJitterCount m.sender,
        readyAtM f b (D ω) + wiredW1Of f b (D ω)))
      (fun ω => (D ω).txJitterLevel m.sender) P :=
    ((indepFun_keepDraw_of_disjoint hD hdisj).comp
      (hm_tc.prodMk ((measurable_readyAtM f b).add (measurable_wiredW1Of f b))) hm_tl).congr
      (ae_of_all _ fun ω => by
        classical
        have hrt : readyAtM f b (keepDraw S_tx (D ω)) = readyAtM f b (D ω) := by
          rw [← keepDraw_clockDev_readyAtM f b (keepDraw S_tx (D ω)),
            keepDraw_clockDev_subset Set.subset_union_left (D ω), keepDraw_clockDev_readyAtM]
        have hhp_tx : Part.hostPaused m.sender ∈ S_tx := Or.inr (Set.mem_insert _ _)
        have hw1 := wiredW1Of_keepDraw f b Set.subset_union_left hhp_tx (D ω)
        have htc : (keepDraw S_tx (D ω)).txJitterCount m.sender
            = (D ω).txJitterCount m.sender := by
          simp [keepDraw, keepParts, S_tx, Draw.ofParts, Draw.part]
        exact Prod.ext htc (by dsimp only [Function.comp_apply, Pi.add_apply]; rw [hrt, hw1]))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  have htlv_aem : AEMeasurable (fun ω => readyAtM f b (D ω) + wiredW1Of f b (D ω)) P :=
    ((measurable_readyAtM f b).add (measurable_wiredW1Of f b)).comp_aemeasurable hD.aemeasurable
  exact (measure_redrawn_mem_eq_of_indep (hD.txJitterCount_law m.sender).aemeasurable_path
    htlv_aem (fun ω t => (hD.shaped ω).txJitterCount_right m.sender t)
    (hD.txJitterLevel_law m.sender) hind measurableSet_Ioi).le.trans (jb.tx_le _ htx)

private theorem measure_wired_op_gt_le [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ)
    (jb : JitterTailBounds m f m.sender (m.host r))
    {m_op : ℕ} (hm_op : 0 < m_op) {b_op : ℝ} (hop : 0 ≤ b_op) :
    let p := paramsOfTold m lookahead c u adaptTime
    let j := m.host r
    P {ω | CanSend (ToldConfig.ofTold m) p (world ω) la j b
        ∧ b_op < (D ω).jitter m.sender j
            (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
          + (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω))}
      ≤ ENNReal.ofReal (staircaseStep m_op jb.ownTail jb.pktTail b_op) := by
  classical
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have _ := hD.prob
  have _ := f.jitterLaw_prob m.sender (m.host r)
  have _ := f.pktJitterLaw_prob m.sender (m.host r)
  intro p j
  set cfg := ToldConfig.ofTold m
  let trOf : Draw H R → Time := fun d => readyAtM f b d + (wiredW1Of f b d + wiredW2Of f j b d)
  have hm_tr : Measurable trOf :=
    (measurable_readyAtM f b).add ((measurable_wiredW1Of f b).add (measurable_wiredW2Of f j b))
  have hm_jc : Measurable fun d : Draw H R => d.jitterCount m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount)
  have hm_jl : Measurable fun d : Draw H R => d.jitterLevel m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel)
  have hown_le : ∀ x, 0 ≤ x → P {ω | x < (D ω).jitter m.sender j (trOf (D ω))}
      ≤ ENNReal.ofReal (jb.ownTail x) := fun x hx => by
    let S_own : Set (Part H R) :=
      clockDevParts H R ∪ {.hostPaused m.sender, .linkPaused m.sender j, .jitterCount m.sender j}
    have hdisj : Disjoint S_own {.jitterLevel m.sender j} := by
      rw [Set.disjoint_singleton_right]; simp [S_own, clockDevParts]
    have hind : IndepFun (fun ω => ((D ω).jitterCount m.sender j, trOf (D ω)))
        (fun ω => (D ω).jitterLevel m.sender j) P :=
      ((indepFun_keepDraw_of_disjoint hD hdisj).comp (hm_jc.prodMk hm_tr) hm_jl).congr
        (ae_of_all _ fun ω => by
          classical
          have hrt : readyAtM f b (keepDraw S_own (D ω)) = readyAtM f b (D ω) := by
            rw [← keepDraw_clockDev_readyAtM f b (keepDraw S_own (D ω)),
              keepDraw_clockDev_subset Set.subset_union_left (D ω), keepDraw_clockDev_readyAtM]
          have hhp_o : Part.hostPaused m.sender ∈ S_own := Or.inr (Set.mem_insert _ _)
          have hlp_o : Part.linkPaused m.sender j ∈ S_own :=
            Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hw1 := wiredW1Of_keepDraw f b Set.subset_union_left hhp_o (D ω)
          have hw2 := wiredW2Of_keepDraw f j b Set.subset_union_left hhp_o hlp_o (D ω)
          have hjc : (keepDraw S_own (D ω)).jitterCount m.sender j
              = (D ω).jitterCount m.sender j := by
            simp [keepDraw, keepParts, S_own, Draw.ofParts, Draw.part]
          exact Prod.ext hjc (by dsimp only [Function.comp_apply, trOf]; rw [hrt, hw1, hw2]))
        (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
    exact (measure_redrawn_mem_eq_of_indep (hD.jitterCount_law m.sender j).aemeasurable_path
      (hm_tr.comp_aemeasurable hD.aemeasurable)
      (fun ω t => (hD.shaped ω).jitterCount_right m.sender j t)
      (hD.jitterLevel_law m.sender j) hind measurableSet_Ioi).le.trans (jb.own_le _ hx)
  have hσ := adaptiveCodedSolution_codedMeasurable cfg p
  have hhd : ∀ b', (handoverRule f p j b').Decided := fun b' => handoverRule_decided f p j b'
  let V_pkt : Ω → ℝ := fun ω =>
    if CanSend cfg p (world ω) la j b
    then (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω)) else 0
  have hV_sub : ∀ y, 0 ≤ y → {ω | y < V_pkt ω}
      ≤ᵐ[P] {ω | D ω ∈ ((handoverRule f p j b).message hσ m f la (hhd b)).sentIn
          Set.univ (Set.Ioi y ×ˢ Set.univ)} := fun y hy => by
    filter_upwards [ae_runOfDraw hD hB hex lookahead c u hadapt la] with ω hR hlt
    change y < V_pkt ω at hlt
    have hcan : CanSend cfg p (world ω) la j b := by
      by_contra hc; simp only [V_pkt, hc, ↓reduceIte] at hlt; linarith
    simp only [V_pkt, hcan, ↓reduceIte] at hlt
    obtain ⟨n, l, hfirst, -, -, -, -⟩ := handoverNumber_spec hR (host_mem_remotes hr) hcan
    refine ⟨toLex (n, l), trivial, hfirst, ?_, trivial⟩
    change y < (D ω).pktJitter m.sender j
      (sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n, l)) (D ω) (m.sender, j))
    rwa [← handoverNumber_eq hfirst]
  have hdraw_le : ∀ y, 0 ≤ y → drawLaw f (m.sender, j) (Set.Ioi y ×ˢ (Set.univ : Set Bool))
      ≤ ENNReal.ofReal (jb.pktTail y) := fun y hy => by
    have hpr : drawLaw f (m.sender, j) (Set.Ioi y ×ˢ (Set.univ : Set Bool))
        = (f.pktJitterLaw m.sender j) (Set.Ioi y) := by
      unfold drawLaw; rw [Measure.prod_prod, measure_univ, mul_one]
    rw [hpr]; exact jb.pkt_le y hy
  have hE_sub : {ω | CanSend cfg p (world ω) la j b
        ∧ b_op < (D ω).jitter m.sender j (trOf (D ω))
          + (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω))}
      ⊆ {ω | b_op < (D ω).jitter m.sender j (trOf (D ω)) + V_pkt ω} := by
    intro ω ⟨hcan, hlt⟩
    change b_op < (D ω).jitter m.sender j (trOf (D ω)) + V_pkt ω
    simp only [V_pkt, hcan, ↓reduceIte]
    exact hlt
  have hlast := uniformGridPts_last hm_op b_op
  have hst := measure_add_gt_le_staircase (P := P) (m := m_op)
    (U := fun ω => (D ω).jitter m.sender j (trOf (D ω))) (V := V_pkt)
    (tU := jb.ownTail) (tV := jb.pktTail)
    (a := uniformGridPts m_op b_op) (uniformGridPts_zero m_op b_op) (uniformGridPts_mono hop)
    (fun _ hx => jb.own_nonneg _ hx) (fun _ hy => jb.pkt_nonneg _ hy) hown_le
    (fun y hy => (measure_mono_ae (hV_sub y hy)).trans (by
      have hF : MaskInvariant (Set.univ : Set (Draw H R)) :=
        ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩
      have hb := measure_freshOwn_subproduct_le hD hσ la p cfg.capBlock m.sender j hhd
        (measurableSet_Ioi.prod MeasurableSet.univ) (hdraw_le y hy) {b} hF
      have hEqU : {ω | D ω ∈ Set.univ ∧ ∀ b' ∈ ({b} : Finset ℕ),
            D ω ∈ ((handoverRule f p j b').message hσ m f la (hhd b')).sentIn
              Set.univ (Set.Ioi y ×ˢ Set.univ)}
          = {ω | D ω ∈ ((handoverRule f p j b).message hσ m f la (hhd b)).sentIn
              Set.univ (Set.Ioi y ×ˢ Set.univ)} := by
        ext ω; simp
      rw [← hEqU]
      exact hb.trans (by simp [measure_univ])))
    (fun k => by
      set x := uniformGridPts m_op b_op k.castSucc
      set y := uniformGridPts m_op b_op (Fin.last m_op) - uniformGridPts m_op b_op k.succ
      have hy : 0 ≤ y := sub_nonneg.2 (uniformGridPts_mono hop (Fin.le_last _))
      let F_x : Set (Draw H R) := {d | ∃ a : ℤ,
        ⌊valueAfter (d.jitterCount m.sender j) (trOf d)⌋ = a ∧ x < d.jitterLevel m.sender j a}
      have hm_fl : Measurable fun d : Draw H R =>
          ⌊valueAfter (d.jitterCount m.sender j) (trOf d)⌋ :=
        Int.measurable_floor.comp (measurable_valueAfter_comp hm_jc hm_tr)
      have hF_meas : MeasurableSet F_x := by
        have hEq : F_x = ⋃ a : ℤ,
            ((fun d : Draw H R => ⌊valueAfter (d.jitterCount m.sender j) (trOf d)⌋) ⁻¹' {a})
            ∩ ((fun d : Draw H R => d.jitterLevel m.sender j a) ⁻¹' Set.Ioi x) := by
          ext d; simp [F_x]
        rw [hEq]
        exact MeasurableSet.iUnion fun a =>
          (hm_fl (measurableSet_singleton a)).inter (((measurable_pi_apply a).comp hm_jl)
            measurableSet_Ioi)
      have hF_inv : MaskInvariant F_x := ⟨hF_meas, fun _ _ => Iff.rfl⟩
      have hF_eq : ∀ ω, D ω ∈ F_x ↔ x < (D ω).jitter m.sender j (trOf (D ω)) := fun ω => by
        have hv := valueAfter_eq ((hD.shaped ω).jitterCount_right m.sender j (trOf (D ω)))
        simp only [F_x, Set.mem_ofPred_eq, hv, Draw.jitter, redrawn, exists_eq_left']
      have hsub_k : ({ω | x < (D ω).jitter m.sender j (trOf (D ω))} ∩ {ω | y < V_pkt ω})
          ≤ᵐ[P] {ω | D ω ∈ F_x ∧ ∀ b' ∈ ({b} : Finset ℕ),
            D ω ∈ ((handoverRule f p j b').message hσ m f la (hhd b')).sentIn
              Set.univ (Set.Ioi y ×ˢ Set.univ)} := by
        filter_upwards [hV_sub y hy] with ω hVy ⟨hUx, hVω⟩
        exact ⟨(hF_eq ω).2 hUx, fun b' hb' => by rw [Finset.mem_singleton.1 hb']; exact hVy hVω⟩
      have hb := measure_freshOwn_subproduct_le hD hσ la p cfg.capBlock m.sender j hhd
        (measurableSet_Ioi.prod MeasurableSet.univ) (hdraw_le y hy) {b} hF_inv
      have hF_set : {ω | D ω ∈ F_x} = {ω | x < (D ω).jitter m.sender j (trOf (D ω))} := by
        ext ω; exact hF_eq ω
      refine (measure_mono_ae hsub_k).trans (hb.trans ?_)
      rw [hF_set, Finset.card_singleton, pow_one])
  refine (measure_mono hE_sub).trans ?_
  simpa only [hlast, staircaseStep] using hst

private theorem measure_wired_rx_gt_le [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {j : H} (b : ℕ) (jb : JitterTailBounds m f m.sender j)
    {W_rx b_rx : ℝ} (hWrx0 : 0 ≤ W_rx) (hrx : 0 ≤ b_rx) :
    P {ω | ∃ t ∈ Set.Icc (readyAtM f b (D ω)) (readyAtM f b (D ω) + W_rx),
        b_rx < (D ω).rxJitter j t}
      ≤ ENNReal.ofReal ((1 + f.rxJitterRate j * W_rx) * jb.rxTail b_rx) := by
  have _ := hD.prob
  have _ := f.rxJitterLaw_prob j
  have hm_rc : Measurable fun d : Draw H R => d.rxJitterCount j :=
    (measurable_pi_apply j).comp measurable_draw_rxJitterCount
  have hm_rl : Measurable fun d : Draw H R => d.rxJitterLevel j :=
    (measurable_pi_apply j).comp measurable_draw_rxJitterLevel
  have hind_rx_cl : IndepFun (fun ω => (D ω).rxJitterCount j)
      (fun ω => (D ω).rxJitterLevel j) P := by
    have hdisj : Disjoint ({Part.rxJitterCount j} : Set (Part H R)) {.rxJitterLevel j} := by
      rw [Set.disjoint_singleton_right]; simp
    exact ((indepFun_keepDraw_of_disjoint hD hdisj).comp hm_rc hm_rl).congr
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  have hind_t0_rx : IndepFun (fun ω => readyAtM f b (D ω))
      (fun ω => ((D ω).rxJitterCount j, (D ω).rxJitterLevel j)) P := by
    have hdisj : Disjoint (clockDevParts H R) {.rxJitterCount j, .rxJitterLevel j} := by
      rw [Set.disjoint_iff]
      rintro q ⟨h1, h2 | h2⟩ <;> subst h2 <;> exact h1
    exact ((indepFun_keepDraw_of_disjoint hD hdisj).comp (measurable_readyAtM f b)
      (hm_rc.prodMk hm_rl)).congr
      (ae_of_all _ fun ω => keepDraw_clockDev_readyAtM f b (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  have hsup := measure_redrawn_sup_gt_le hWrx0
    (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j))
    (hD.rxJitterCount_law j).aemeasurable_path
    (hD.rxJitterLevel_law j) hind_rx_cl
    ((measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable) hind_t0_rx b_rx
  refine hsup.trans ?_
  rw [ENNReal.ofReal_mul (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg j) hWrx0)),
    ENNReal.ofReal_add zero_le_one (mul_nonneg (f.rxJitterRate_nonneg j) hWrx0), ENNReal.ofReal_one]
  exact mul_le_mul' le_rfl (jb.rx_le _ hrx)

/-- Closed-form wired fresh-own-symbol delay tail bound (honest `ChosenMessages` for `pktJitter`,
redrawn supremum for `rxJitter`, windowed `hostPaused j`, and double-`leaves` staircase for
`hostPaused m.sender + linkPaused m.sender j`). -/
def wiredFreshDelayBound {m : Told H R} (f : Member m) {j : H}
    (ep : DelayEpisodeSpecs m f m.sender j) (jb : JitterTailBounds m f m.sender j)
    (E Ep : ℝ → ℝ) (m₁ g₁ m₂ g₂ m_op : ℕ) (B_ep b_tx b_op b_rx : ℝ) : ℝ :=
  let C_j := b_tx + f.roundTrip m.sender j + b_op + b_rx
  let W_rx := B_ep + b_tx + f.roundTrip m.sender j + b_op
  staircaseStep g₂
      (staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁) (scaledLonger 1 ep.linkPause E))
      (windowTail ep.hostRx E Ep m₂ C_j) B_ep
    + jb.txTail b_tx
    + staircaseStep m_op jb.ownTail jb.pktTail b_op
    + (1 + f.rxJitterRate j * W_rx) * jb.rxTail b_rx

/-- **Honest `ChosenMessages` fresh-own-symbol delay tail on a wired link**
(`measure_chosen_freshOwn_delay_wired_le`): for a wired link `(m.sender, j)` (`j ≠ m.sender`,
zero storm couplings and storm jitter factors), bounds the probability that `CanSend` holds for
block `b` and its fresh systematic symbol is observed after `readyAtM f b + L_net` by
`ENNReal.ofReal (wiredFreshDelayBound ...)`. -/
theorem measure_chosen_freshOwn_delay_wired_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ)
    (hsc : f.stormCoupling m.sender (m.host r) = 0)
    (hcc : f.channelCoupling m.sender (m.host r) = 0)
    (hsjf : f.stormJitterFactor m.sender (m.host r) = 0)
    (hcjf : f.channelJitterFactor m.sender (m.host r) = 0)
    (ep : DelayEpisodeSpecs m f m.sender (m.host r))
    (jb : JitterTailBounds m f m.sender (m.host r))
    {E Ep : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {m₁ g₁ m₂ g₂ m_op : ℕ} (hm₁ : 0 < m₁) (hg₁ : 0 < g₁) (hm₂ : 0 < m₂) (hg₂ : 0 < g₂)
    (hm_op : 0 < m_op) {B_ep b_tx b_op b_rx L_net : ℝ}
    (hB_ep : 0 ≤ B_ep) (htx : 0 ≤ b_tx) (hop : 0 ≤ b_op) (hrx : 0 ≤ b_rx)
    (hsum : B_ep + b_tx + f.roundTrip m.sender (m.host r) + b_op + b_rx ≤ L_net)
    (hEp_tx : ∀ s, 0 ≤ s → s ≤ B_ep →
      Real.exp (ep.hostTx.rate * s * (ep.hostTx.mgf - 1))
        ≤ Ep (ep.hostTx.rate * s * (ep.hostTx.mgf - 1)))
    (hEp_rx : Real.exp (ep.hostRx.rate
        * (b_tx + f.roundTrip m.sender (m.host r) + b_op + b_rx) * (ep.hostRx.mgf - 1))
      ≤ Ep (ep.hostRx.rate
        * (b_tx + f.roundTrip m.sender (m.host r) + b_op + b_rx) * (ep.hostRx.mgf - 1))) :
    let p := paramsOfTold m lookahead c u adaptTime
    let j := m.host r
    P {ω | CanSend (ToldConfig.ofTold m) p (world ω) la j b
        ∧ readyAtM f b (D ω) + L_net
            < (D ω).observed f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω))}
      ≤ ENNReal.ofReal
          (wiredFreshDelayBound f ep jb E Ep m₁ g₁ m₂ g₂ m_op B_ep b_tx b_op b_rx) := by
  intro p j
  set cfg := ToldConfig.ofTold m
  set C_j : ℝ := b_tx + f.roundTrip m.sender j + b_op + b_rx
  set W_rx : ℝ := B_ep + b_tx + f.roundTrip m.sender j + b_op
  have hCj0 : 0 ≤ C_j := by have := (f.roundTrip_pos m.sender j).le; linarith
  have hWrx0 : 0 ≤ W_rx := by have := (f.roundTrip_pos m.sender j).le; linarith
  let E_ep : Set Ω := {ω | B_ep < (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))
    + (backlogM ((D ω).hostPaused j)
        (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
      + ((D ω).hostPaused j
          (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) + C_j)
        - (D ω).hostPaused j
          (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))))}
  let E_tx : Set Ω :=
    {ω | b_tx < (D ω).txJitter m.sender (readyAtM f b (D ω) + wiredW1Of f b (D ω))}
  let E_op : Set Ω := {ω | CanSend cfg p (world ω) la j b
    ∧ b_op < (D ω).jitter m.sender j
        (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
      + (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω))}
  let E_rx : Set Ω := {ω | ∃ t ∈ Set.Icc (readyAtM f b (D ω)) (readyAtM f b (D ω) + W_rx),
    b_rx < (D ω).rxJitter j t}
  have hcov : {ω | CanSend cfg p (world ω) la j b
        ∧ readyAtM f b (D ω) + L_net
            < (D ω).observed f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω))}
      ≤ᵐ[P] ((E_ep ∪ E_tx) ∪ E_op) ∪ E_rx := by
    filter_upwards [hD.ae_regular] with ω hd ⟨hcan, hobs_gt⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hep, htx_n⟩, hop_n⟩, hrx_n⟩ := hnot
    have hsh := hD.shaped ω
    have hhand : (world ω).source.handed b = (D ω).leaves m.sender (readyAtM f b (D ω)) := by
      rw [handed_eq_handedAtM (hB ω) hex hd hsh b]
      unfold Draw.handedAtM Draw.leaves readyAtM
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      rfl
    have hlv_eq : (D ω).leaves m.sender ((world ω).source.handed b)
        = readyAtM f b (D ω) + wiredW1Of f b (D ω) := by
      rw [hhand]
      unfold Draw.leaves wiredW1Of
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
        backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      ring
    have hrel_eq : (D ω).released m.sender j ((world ω).source.handed b)
        = readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) := by
      unfold Draw.released wiredW2Of
      rw [hlv_eq, backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j)]
      ring
    have hW1_nn : 0 ≤ wiredW1Of f b (D ω) :=
      add_nonneg (backlogM_nonneg (hsh.hostPaused_right m.sender) _)
        (backlogM_nonneg (hsh.hostPaused_right m.sender) _)
    have hW2_nn : 0 ≤ wiredW2Of f j b (D ω) := backlogM_nonneg (hsh.linkPaused_right m.sender j) _
    have hHj_nn : 0 ≤ backlogM ((D ω).hostPaused j)
          (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
        + ((D ω).hostPaused j
            (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) + C_j)
          - (D ω).hostPaused j
            (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))) :=
      add_nonneg (backlogM_nonneg (hsh.hostPaused_right j) _)
        (sub_nonneg.2 (hsh.hostPaused_monotone j (by linarith)))
    have hhep : (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))
        + (backlogM ((D ω).hostPaused j)
            (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
          + ((D ω).hostPaused j
              (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) + C_j)
            - (D ω).hostPaused j
              (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))))
        ≤ B_ep := not_lt.1 hep
    have hhtx : (D ω).txJitter m.sender (readyAtM f b (D ω) + wiredW1Of f b (D ω)) ≤ b_tx :=
      not_lt.1 htx_n
    have hhop : (D ω).jitter m.sender j
          (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
        + (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω)) ≤ b_op :=
      not_lt.1 fun h => hop_n ⟨hcan, h⟩
    have htx_nn : 0 ≤ (D ω).txJitter m.sender (readyAtM f b (D ω) + wiredW1Of f b (D ω)) :=
      hD.txJitterLevel_nonneg ω m.sender _
    have hown_nn : 0 ≤ (D ω).jitter m.sender j
        (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))) :=
      hD.jitterLevel_nonneg ω m.sender j _
    have hpkt_nn : 0 ≤ (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω)) :=
      hD.pktJitter_nonneg ω m.sender j _
    have hsplit_nn : 0 ≤ (D ω).split m.sender j := (hsh.split_mem m.sender j).1.le
    have hsplit_le : (D ω).split m.sender j ≤ 1 := (hsh.split_mem m.sender j).2.le
    have hrtt_pos := (f.roundTrip_pos m.sender j).le
    have harr_eq : (D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
          (handoverNumber f p la j b (D ω))
        = (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
          + (D ω).txJitter m.sender (readyAtM f b (D ω) + wiredW1Of f b (D ω))
          + (D ω).split m.sender j * f.roundTrip m.sender j
          + (D ω).jitter m.sender j
              (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))
          + (D ω).pktJitter m.sender j (handoverNumber f p la j b (D ω)) := by
      unfold Draw.arrivesAtRx
      rw [hlv_eq, hrel_eq, hsc, hcc, hsjf, hcjf]
      simp only [zero_mul, ite_self, add_zero, one_mul]
    have harr_ge : readyAtM f b (D ω) ≤ (D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
        (handoverNumber f p la j b (D ω)) := by rw [harr_eq]; nlinarith
    have harr_le : (D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
        (handoverNumber f p la j b (D ω)) ≤ readyAtM f b (D ω) + W_rx := by
      rw [harr_eq]; dsimp only [W_rx]; nlinarith
    have hhrx : (D ω).rxJitter j ((D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
        (handoverNumber f p la j b (D ω))) ≤ b_rx :=
      not_lt.1 fun h => hrx_n ⟨_, ⟨harr_ge, harr_le⟩, h⟩
    have hrx_nn : 0 ≤ (D ω).rxJitter j ((D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
        (handoverNumber f p la j b (D ω))) := hD.rxJitterLevel_nonneg ω j _
    have hre : (D ω).reaches f m.sender j ((world ω).source.handed b)
          (handoverNumber f p la j b (D ω))
        = (D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
            (handoverNumber f p la j b (D ω))
          + (D ω).rxJitter j ((D ω).arrivesAtRx f m.sender j ((world ω).source.handed b)
            (handoverNumber f p la j b (D ω))) := rfl
    have hrch_ge : readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω))
        ≤ (D ω).reaches f m.sender j ((world ω).source.handed b)
            (handoverNumber f p la j b (D ω)) := by nlinarith
    have hrch_le : (D ω).reaches f m.sender j ((world ω).source.handed b)
          (handoverNumber f p la j b (D ω))
        ≤ readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) + C_j := by
      dsimp only [C_j]; nlinarith
    have hhpj_le := backlog_le_window_of_mem (hsh.hostPaused_monotone j) hrch_ge hrch_le
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j),
      backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)] at hhpj_le
    have hobs_le : (D ω).observed f m.sender j ((world ω).source.handed b)
        (handoverNumber f p la j b (D ω)) ≤ readyAtM f b (D ω) + L_net := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      nlinarith
    linarith
  have hP_ep := measure_wired_ep_gt_le hD hr b ep hE hm₁ hg₁ hm₂ hg₂ hB_ep hCj0 hEp_tx hEp_rx
  have hP_tx := measure_wired_tx_gt_le hD b jb htx
  have hP_op := measure_wired_op_gt_le hD hB hex lookahead c u hadapt la hr b jb hm_op hop
  have hP_rx := measure_wired_rx_gt_le hD b jb hWrx0 hrx
  have h1_nn : 0 ≤ staircaseStep g₂
      (staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁) (scaledLonger 1 ep.linkPause E))
      (windowTail ep.hostRx E Ep m₂ C_j) B_ep := by
    have hst1_nn : ∀ y, 0 ≤ y → y ≤ B_ep →
        0 ≤ staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁)
            (scaledLonger 1 ep.linkPause E) y := fun y hy hyB => by
      unfold staircaseStep staircaseSumBound
      have hle_pt : ∀ k : Fin (g₁ + 1), uniformGridPts g₁ y k ≤ B_ep := fun k =>
        ((uniformGridPts_mono hy (Fin.le_last k)).trans_eq (uniformGridPts_last hg₁ y)).trans hyB
      have h0_pt : ∀ k : Fin (g₁ + 1), 0 ≤ uniformGridPts g₁ y k := fun k =>
        uniformGridPts_zero g₁ y ▸ uniformGridPts_mono hy (Fin.zero_le k)
      refine add_nonneg (add_nonneg
        (doubleLeavesTail_nonneg ep.hostTx_valid hE m₁ (h0_pt _)
          (fun s hs1 hs2 => hEp_tx s hs1 (hs2.trans (hle_pt _))))
        (scaledLonger_nonneg ep.linkPause_valid hE (h0_pt _)))
        (Finset.sum_nonneg fun k _ => mul_nonneg
          (doubleLeavesTail_nonneg ep.hostTx_valid hE m₁ (h0_pt _)
            (fun s hs1 hs2 => hEp_tx s hs1 (hs2.trans (hle_pt _))))
          (scaledLonger_nonneg ep.linkPause_valid hE
            (sub_nonneg.2 (uniformGridPts_mono hy (Fin.le_last _)))))
    unfold staircaseStep staircaseSumBound
    have hle2 : ∀ k : Fin (g₂ + 1), uniformGridPts g₂ B_ep k ≤ B_ep := fun k =>
      (uniformGridPts_mono hB_ep (Fin.le_last k)).trans_eq (uniformGridPts_last hg₂ B_ep)
    have h02 : ∀ k : Fin (g₂ + 1), 0 ≤ uniformGridPts g₂ B_ep k := fun k =>
      uniformGridPts_zero g₂ B_ep ▸ uniformGridPts_mono hB_ep (Fin.zero_le k)
    refine add_nonneg (add_nonneg (hst1_nn _ (h02 _) (hle2 _))
      (windowTail_nonneg ep.hostRx_valid hE m₂ hCj0 (h02 _) hEp_rx))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hst1_nn _ (h02 _) (hle2 _))
        (windowTail_nonneg ep.hostRx_valid hE m₂ hCj0
          (sub_nonneg.2 (uniformGridPts_mono hB_ep (Fin.le_last _))) hEp_rx))
  have h2_nn : 0 ≤ jb.txTail b_tx := jb.tx_nonneg _ htx
  have h3_nn : 0 ≤ staircaseStep m_op jb.ownTail jb.pktTail b_op :=
    staircaseStep_nonneg hop (fun _ hx => jb.own_nonneg _ hx) (fun _ hy => jb.pkt_nonneg _ hy)
  have h4_nn : 0 ≤ (1 + f.rxJitterRate j * W_rx) * jb.rxTail b_rx :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg j) hWrx0))
      (jb.rx_nonneg _ hrx)
  calc P {ω | CanSend cfg p (world ω) la j b
          ∧ readyAtM f b (D ω) + L_net
              < (D ω).observed f m.sender j ((world ω).source.handed b)
                  (handoverNumber f p la j b (D ω))}
      ≤ P (((E_ep ∪ E_tx) ∪ E_op) ∪ E_rx) := measure_mono_ae hcov
    _ ≤ ((P E_ep + P E_tx) + P E_op) + P E_rx :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ((ENNReal.ofReal (staircaseStep g₂
            (staircaseStep g₁ (doubleLeavesTail ep.hostTx E Ep m₁) (scaledLonger 1 ep.linkPause E))
            (windowTail ep.hostRx E Ep m₂ C_j) B_ep)
          + ENNReal.ofReal (jb.txTail b_tx))
          + ENNReal.ofReal (staircaseStep m_op jb.ownTail jb.pktTail b_op))
          + ENNReal.ofReal ((1 + f.rxJitterRate j * W_rx) * jb.rxTail b_rx) :=
        add_le_add (add_le_add (add_le_add hP_ep hP_tx) hP_op) hP_rx
    _ = ENNReal.ofReal
          (wiredFreshDelayBound f ep jb E Ep m₁ g₁ m₂ g₂ m_op B_ep b_tx b_op b_rx) := by
        rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) h3_nn,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1_nn h2_nn) h3_nn) h4_nn]
        rfl

end WiredFreshDelay

end Unisono.Solutions.Adaptive
