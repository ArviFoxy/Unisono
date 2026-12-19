/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunLyap
public import Unisono.Solutions.Adaptive.RunArqDrainWiredProb

/-!
# `MaskInvariant`-Weighted `ChosenMessages` & Two-Phase `EpisodeProcess` Renewal Chain

Bridges `ChosenMessages` (`measure_chosen_sentIn_le`, `measure_chosen_groups_le`),
`RunArqDrainRunCore`, and `RunArqDrainRunLyap` into the two reusable probabilistic engines shared
by `RunArqDrainRunPiece0` and `RunArqDrainRun`:

* **Section 1 — `MaskInvariant`-Weighted `ChosenMessages` (`MaskInvariantChosen`):**
  - `MaskInvariantFun`: functions on `Draw H R` invariant under `maskDraw`.
  - `lintegral_maskInvariant_chosen_sentIn_le`: `SimpleFunc.eapprox` lifting of
    `measure_chosen_sentIn_le` to arbitrary measurable `MaskInvariantFun` weights `f`.
  - `lintegral_maskInvariant_chosen_binom_mgf_le`: exact Binomial MGF
    `(1 + p * (exp (θ * a) - 1))^|ι|` for pairwise disjoint `ChosenMessage` counts, weighted by
    any `MaskInvariantFun` `f` (used for `W_jit_post`, `EvRevPos`, `EvRevDrop`, `Q_drop`).
  - `lintegral_maskInvariant_chosen_geom_mgf_le`: exact Geometric MGF
    `(1 - p) / (1 - p * exp (θ * a))` for consecutive-hit counts (used for `E_b`).
  - `measure_maskInvariant_subset_drop_le`: `subsetConv` lifting of `measure_chosen_groups_le`
    for `∀ i : Fin m, EpFail i ∨ DropFail i`.
* **Section 2 — Generic Two-Phase `EpisodeProcess` Renewal Chain (`EpisodeRenewalChain`):**
  - `twoPhasePoisTail`, `pauseLaw_twoPhase_Ioi_zero`, `pauseLaw_twoPhase_Ioi_le`: exact tail of
    `pauseLaw c e.law` for any `TwoPhaseEpisodes` `e` via `pauseLaw_twoPhase_eq_conv` and
    `abelGridConv_sound`.
  - `twoPhase_lastZero_bin_le`: canonical 4-fold product transfer of
    `measure_lastZero_bin_twoPhase_le` to any single `EpisodeProcess` with `TwoPhaseEpisodes` law
    (zero path splitting!).
  - `epStepGapGen`, `epStepGapGen_sound`, `epStepHitZeroGen_sound`, `epStepHitPosGen_sound`:
    1-step renewal DP supporting BOTH 1-phase and 2-phase `TwoPhaseEpisodes` AND `[g_min, g_max]`
    clock-tolerance envelopes.
  - `epChainProb`, `epChainProb_sound`, `epSubsetTable`, `epSubsetTable_sound`: inductive
    multi-checkpoint renewal DP for arbitrary `Finset (Fin m)` checkpoint subsets.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (pauseLaw pauseLaw_zero)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `MaskInvariant`-Weighted `ChosenMessages` Toolkit -/

section MaskInvariantChosen

variable {H : Type} {R : ℕ}

/-- A function on `Draw H R` is `MaskInvariantFun` if masking packet jitters and drops leaves it
unchanged. -/
def MaskInvariantFun {α : Type*} (f : Draw H R → α) : Prop :=
  ∀ c : H × H → ℕ, ∀ d : Draw H R, f (maskDraw c d) = f d

theorem MaskInvariantFun.preimage_maskInvariant {α : Type*} [MeasurableSpace α]
    {f : Draw H R → α} (hf : Measurable f) (hinv : MaskInvariantFun f)
    {s : Set α} (hs : MeasurableSet s) :
    MaskInvariant (f ⁻¹' s) :=
  ⟨hf hs, fun c d => by simp only [Set.mem_preimage, hinv c d]⟩

theorem MaskInvariantFun.const {α : Type*} (a : α) :
    MaskInvariantFun (fun _ : Draw H R => a) := fun _ _ => rfl

theorem MaskInvariantFun.comp {α β : Type*} {f : Draw H R → α} (g : α → β)
    (hf : MaskInvariantFun f) : MaskInvariantFun (fun d => g (f d)) :=
  fun c d => congrArg g (hf c d)

theorem MaskInvariantFun.mul_ennreal {f g : Draw H R → ℝ≥0∞}
    (hf : MaskInvariantFun f) (hg : MaskInvariantFun g) :
    MaskInvariantFun (fun d => f d * g d) :=
  fun c d => by dsimp only; rw [hf c d, hg c d]

/-- `ChosenMessage.sentIn Set.univ A` is measurable when `T` is countable and each `q t` is
measurable. -/
theorem ChosenMessage.measurableSet_sentIn {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ} (hqm : ∀ t, Measurable (q t)) (x : ChosenMessage q)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) :
    MeasurableSet (x.sentIn Set.univ A) := by
  have heq : x.sentIn Set.univ A
      = ⋃ t : T, (x.isAt t ∩ {d | drawOf x.link (q t d x.link) d ∈ A}) := by
    ext d; simp [ChosenMessage.sentIn]
  rw [heq]
  refine MeasurableSet.iUnion fun t => (x.known t).measurable.inter ?_
  have hm : Measurable fun d : Draw H R => drawOf x.link (q t d x.link) d := by
    have h : Measurable fun p : Draw H R × ℕ => drawOf x.link p.2 p.1 :=
      measurable_from_prod_countable_left fun n => measurable_drawOf x.link n
    exact h.comp (measurable_id.prodMk ((measurable_pi_apply x.link).comp (hqm t)))
  exact hm hA

private theorem lintegral_finset_sum_aem {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Weighted `measure_chosen_sentIn_le` (`lintegral_maskInvariant_chosen_sentIn_le`):**
for any measurable `MaskInvariantFun` weight `f : Draw H R → ℝ≥0∞` and pairwise disjoint
`ChosenMessage`s `x`, integrating `f ∘ D` over `{∀ a ∈ U, D ω ∈ (x a).sentIn univ A}` factors
cleanly by `∏ a ∈ U, p a`. -/
theorem lintegral_maskInvariant_chosen_sentIn_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {T : Type} [LinearOrder T] [Countable T] {q : T → Draw H R → H × H → ℕ}
    (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ]
    (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {p : κ → ℝ≥0∞}
    (hp : ∀ a, drawLaw f (x a).link A ≤ p a) (U : Finset κ)
    {w : Draw H R → ℝ≥0∞} (hwm : Measurable w) (hwinv : MaskInvariantFun w) :
    ∫⁻ ω in {ω | ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ A}, w (D ω) ∂P
      ≤ (∏ a ∈ U, p a) * ∫⁻ ω, w (D ω) ∂P := by
  let _ : Countable H := Finite.to_countable
  have hDaem : AEMeasurable D P := hD.aemeasurable
  let E : Set Ω := {ω | ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ A}
  let s : ℕ → SimpleFunc ℝ≥0∞ ℝ≥0∞ := SimpleFunc.eapprox (id : ℝ≥0∞ → ℝ≥0∞)
  have hstep : ∀ n : ℕ,
      ∫⁻ ω in E, s n (w (D ω)) ∂P ≤ (∏ a ∈ U, p a) * ∫⁻ ω, s n (w (D ω)) ∂P := by
    intro n
    have hdecomp : ∀ x' : ℝ≥0∞, s n x'
        = ∑ y ∈ (s n).range, (s n ⁻¹' {y}).indicator (fun _ => y) x' := by
      intro x'
      rw [Finset.sum_eq_single (s n x')]
      · rw [Set.indicator_of_mem rfl]
      · intro y _ hne
        rw [Set.indicator_of_notMem (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hne.symm)]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self (s n) x') hnot
    have hfun : (fun ω => s n (w (D ω)))
        = fun ω => ∑ y ∈ (s n).range, (D ⁻¹' (w ⁻¹' (s n ⁻¹' {y}))).indicator (fun _ => y) ω := by
      funext ω; rw [hdecomp (w (D ω))]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : s n (w (D ω)) = y
      · have h1 : w (D ω) ∈ s n ⁻¹' {y} := hy
        have h2 : ω ∈ D ⁻¹' (w ⁻¹' (s n ⁻¹' {y})) := hy
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : w (D ω) ∉ s n ⁻¹' {y} := hy
        have h2 : ω ∉ D ⁻¹' (w ⁻¹' (s n ⁻¹' {y})) := hy
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hfun]
    have hm_fib : ∀ y, NullMeasurableSet (D ⁻¹' (w ⁻¹' (s n ⁻¹' {y}))) P := fun y =>
      hDaem.nullMeasurableSet_preimage (hwm ((s n).measurableSet_fiber y))
    have hm_ind : ∀ y ∈ (s n).range,
        AEMeasurable ((D ⁻¹' (w ⁻¹' (s n ⁻¹' {y}))).indicator (fun _ : Ω => y)) P := fun y _ =>
      aemeasurable_const.indicator₀ (hm_fib y)
    have hm_indE : ∀ y ∈ (s n).range,
        AEMeasurable ((D ⁻¹' (w ⁻¹' (s n ⁻¹' {y}))).indicator (fun _ : Ω => y)) (P.restrict E) :=
      fun y hy => (hm_ind y hy).restrict
    rw [lintegral_finset_sum_aem (P.restrict E) _ _ hm_indE,
      lintegral_finset_sum_aem P _ _ hm_ind, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hm_fibE : NullMeasurableSet (D ⁻¹' (w ⁻¹' (s n ⁻¹' {y}))) (P.restrict E) :=
      (hm_fib y).mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [lintegral_indicator_const₀ hm_fibE, lintegral_indicator_const₀ (hm_fib y)]
    rw [Measure.restrict_apply₀ hm_fibE]
    have hset : D ⁻¹' (w ⁻¹' (s n ⁻¹' {y})) ∩ E
        = {ω | D ω ∈ w ⁻¹' (s n ⁻¹' {y}) ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ A} := rfl
    rw [hset]
    have hF_inv : MaskInvariant (w ⁻¹' (s n ⁻¹' {y})) :=
      MaskInvariantFun.preimage_maskInvariant hwm hwinv ((s n).measurableSet_fiber y)
    have hch := measure_chosen_sentIn_le hD hq hqm hmono x hdis hA hp U hF_inv
    calc y * P {ω | D ω ∈ w ⁻¹' (s n ⁻¹' {y}) ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ A}
        ≤ y * (P {ω | D ω ∈ w ⁻¹' (s n ⁻¹' {y})} * ∏ a ∈ U, p a) := mul_le_mul_right hch y
      _ = (∏ a ∈ U, p a) * (y * P (D ⁻¹' (w ⁻¹' (s n ⁻¹' {y})))) := by
          change y * (P (D ⁻¹' (w ⁻¹' (s n ⁻¹' {y}))) * ∏ a ∈ U, p a) = _
          ring
  have hmono_s : Monotone fun n (ω : Ω) => s n (w (D ω)) := fun a b hab ω =>
    SimpleFunc.monotone_eapprox id hab (w (D ω))
  have hm_s : ∀ n, AEMeasurable (fun ω => s n (w (D ω))) P := fun n =>
    ((s n).measurable.comp hwm).comp_aemeasurable hDaem
  have hsup : ∀ ω, (⨆ n, s n (w (D ω))) = w (D ω) := fun ω =>
    SimpleFunc.iSup_eapprox_apply measurable_id (w (D ω))
  have hL : ∫⁻ ω in E, w (D ω) ∂P = ⨆ n, ∫⁻ ω in E, s n (w (D ω)) ∂P := by
    rw [← lintegral_iSup' (fun n => (hm_s n).restrict) (ae_of_all _ fun ω a b hab => hmono_s hab ω)]
    simp_rw [hsup]
  have hR : ∫⁻ ω, w (D ω) ∂P = ⨆ n, ∫⁻ ω, s n (w (D ω)) ∂P := by
    rw [← lintegral_iSup' hm_s (ae_of_all _ fun ω a b hab => hmono_s hab ω)]
    simp_rw [hsup]
  rw [hL, hR]
  refine iSup_le fun n => (hstep n).trans ?_
  exact mul_le_mul_right (le_iSup (fun k => ∫⁻ ω, s k (w (D ω)) ∂P) n) _

/-- **Weighted Binomial MGF for pairwise disjoint `ChosenMessage`s
(`lintegral_maskInvariant_chosen_binom_mgf_le`):**
for `Fintype ι`, pairwise disjoint `x : ι → ChosenMessage q`, `drawLaw ≤ ofReal p`, `0 ≤ p, θ, a`,
and measurable `MaskInvariantFun` `w`:
`∫⁻ ω, ofReal (exp (θ * a * C (D ω))) * w (D ω) ≤ ofReal ((1 + p * (exp (θ * a) - 1))^|ι|) * ∫⁻ w`. -/
theorem lintegral_maskInvariant_chosen_binom_mgf_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {T : Type} [LinearOrder T] [Countable T] {q : T → Draw H R → H × H → ℕ}
    (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {p θ a : ℝ}
    (hp0 : 0 ≤ p) (hθ0 : 0 ≤ θ) (ha0 : 0 ≤ a)
    (hp : ∀ i, drawLaw f (x i).link A ≤ ENNReal.ofReal p)
    {w : Draw H R → ℝ≥0∞} (hwm : Measurable w) (hwinv : MaskInvariantFun w) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * a * ((@Finset.filter ι
        (fun i : ι => D ω ∈ (x i).sentIn Set.univ A) (Classical.decPred _)
        Finset.univ).card : ℝ))) * w (D ω) ∂P
      ≤ ENNReal.ofReal ((1 + p * (Real.exp (θ * a) - 1)) ^ Fintype.card ι)
          * ∫⁻ ω, w (D ω) ∂P := by
  let _ : Countable H := Finite.to_countable
  have hDaem : AEMeasurable D P := hD.aemeasurable
  set δ : ℝ := Real.exp (θ * a) - 1
  have hθa_nn : 0 ≤ θ * a := mul_nonneg hθ0 ha0
  have hδ_nn : 0 ≤ δ := sub_nonneg.2 (Real.one_le_exp hθa_nn)
  let E : ι → Set (Draw H R) := fun i => (x i).sentIn Set.univ A
  have hEm : ∀ i, MeasurableSet (E i) := fun i => (x i).measurableSet_sentIn hqm hA
  have hexpand : ∀ d : Draw H R,
      ENNReal.ofReal (Real.exp (θ * a * ((@Finset.filter ι (fun i : ι => d ∈ E i)
          (Classical.decPred _) Finset.univ).card : ℝ))) * w d
      = ∑ S : Finset ι,
          {d' | ∀ i ∈ S, d' ∈ E i}.indicator (fun d' => ENNReal.ofReal (δ ^ S.card) * w d') d := by
    intro d
    let _ : DecidablePred (fun i : ι => d ∈ E i) := Classical.decPred _
    have hprod_eq : Real.exp (θ * a * ((Finset.univ.filter fun i : ι => d ∈ E i).card : ℝ))
        = ∏ i : ι, ((if d ∈ E i then δ else 0) + 1) := by
      have h1 : ∀ i : ι, ((if d ∈ E i then δ else 0) + 1)
          = if d ∈ E i then Real.exp (θ * a) else 1 := fun i => by
        dsimp only [δ]; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        ← Real.exp_natCast_mul]
      congr 1; ring
    have hsum_eq : ∏ i : ι, ((if d ∈ E i then δ else 0) + 1)
        = ∑ S : Finset ι, if ∀ i ∈ S, d ∈ E i then δ ^ S.card else 0 := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Finset.prod_const_one, mul_one]
      by_cases hS : ∀ i ∈ S, d ∈ E i
      · rw [ite_eq_left hS]
        have h1 : ∀ i ∈ S, (if d ∈ E i then δ else 0) = δ := fun i hi => ite_eq_left (hS i hi)
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      · rw [ite_eq_right hS]
        push Not at hS
        obtain ⟨i₀, hi₀S, hi₀n⟩ := hS
        exact Finset.prod_eq_zero hi₀S (show (if d ∈ E i₀ then δ else 0) = 0 from ite_eq_right hi₀n)
    rw [hprod_eq, hsum_eq,
      ENNReal.ofReal_sum_of_nonneg (fun S _ => by split_ifs; exact pow_nonneg hδ_nn _; exact le_rfl),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : ∀ i ∈ S, d ∈ E i
    · rw [Set.indicator_of_mem hS, ite_eq_left hS]
    · rw [Set.indicator_of_notMem hS, ite_eq_right hS, ENNReal.ofReal_zero, zero_mul]
  have hgoal_eq : (fun ω => ENNReal.ofReal (Real.exp (θ * a * ((@Finset.filter ι
        (fun i : ι => D ω ∈ (x i).sentIn Set.univ A) (Classical.decPred _)
        Finset.univ).card : ℝ))) * w (D ω))
      = fun ω => ∑ S : Finset ι,
          {d' | ∀ i ∈ S, d' ∈ E i}.indicator (fun d' => ENNReal.ofReal (δ ^ S.card) * w d') (D ω) :=
    funext fun ω => hexpand (D ω)
  rw [hgoal_eq]
  have hSm_set : ∀ S : Finset ι, MeasurableSet {d' : Draw H R | ∀ i ∈ S, d' ∈ E i} := fun S => by
    have heq : {d' : Draw H R | ∀ i ∈ S, d' ∈ E i} = ⋂ i ∈ S, E i := by ext d; simp
    rw [heq]; exact Finset.measurableSet_biInter S fun i _ => hEm i
  have hm_term : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      AEMeasurable (fun ω => ({d' | ∀ i ∈ S, d' ∈ E i}.indicator
        (fun d' => ENNReal.ofReal (δ ^ S.card) * w d')) (D ω)) P := fun S _ =>
    ((measurable_const.mul hwm).indicator (hSm_set S)).comp_aemeasurable hDaem
  rw [lintegral_finset_sum_aem P _ _ hm_term]
  have hS_bd : ∀ S : Finset ι,
      ∫⁻ ω, ({d' | ∀ i ∈ S, d' ∈ E i}.indicator
          (fun d' => ENNReal.ofReal (δ ^ S.card) * w d')) (D ω) ∂P
        ≤ ENNReal.ofReal ((p * δ) ^ S.card) * ∫⁻ ω, w (D ω) ∂P := fun S => by
    have hSm : NullMeasurableSet {ω | ∀ i ∈ S, D ω ∈ E i} P :=
      hDaem.nullMeasurableSet_preimage (hSm_set S)
    have hfun : (fun ω => ({d' | ∀ i ∈ S, d' ∈ E i}.indicator
          (fun d' => ENNReal.ofReal (δ ^ S.card) * w d')) (D ω))
        = {ω | ∀ i ∈ S, D ω ∈ E i}.indicator
            (fun ω => ENNReal.ofReal (δ ^ S.card) * w (D ω)) := by
      funext ω; by_cases h : ∀ i ∈ S, D ω ∈ E i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hfun, lintegral_indicator₀ hSm,
      lintegral_const_mul'' (f := fun ω => w (D ω)) _ (hwm.comp_aemeasurable hDaem).restrict]
    have hch := lintegral_maskInvariant_chosen_sentIn_le hD hq hqm hmono x hdis hA hp S hwm hwinv
    rw [Finset.prod_const, ← ENNReal.ofReal_pow hp0] at hch
    calc ENNReal.ofReal (δ ^ S.card) * ∫⁻ ω in {ω | ∀ i ∈ S, D ω ∈ E i}, w (D ω) ∂P
        ≤ ENNReal.ofReal (δ ^ S.card)
            * (ENNReal.ofReal (p ^ S.card) * ∫⁻ ω, w (D ω) ∂P) := mul_le_mul_right hch _
      _ = ENNReal.ofReal ((p * δ) ^ S.card) * ∫⁻ ω, w (D ω) ∂P := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hδ_nn _), ← mul_pow, mul_comm δ p]
  refine (Finset.sum_le_sum fun S _ => hS_bd S).trans ?_
  rw [← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun S _ => pow_nonneg (mul_nonneg hp0 hδ_nn) _)]
  have hbinom : ∑ S : Finset ι, (p * δ) ^ S.card = (1 + p * δ) ^ Fintype.card ι := by
    have h1 := (Finset.prod_add (fun _ : ι => p * δ) (fun _ : ι => (1 : ℝ)) Finset.univ).symm
    simp only [Finset.prod_const, Finset.card_univ, one_pow, mul_one, Finset.powerset_univ] at h1
    rw [add_comm 1, ← h1]
  rw [hbinom]

/-- **Weighted Geometric MGF for consecutive-hit `ChosenMessage` chains
(`lintegral_maskInvariant_chosen_geom_mgf_le`):**
for pairwise disjoint `x : ℕ → ChosenMessage q`, measurable `C : Draw H R → ℕ` with `C d ≤ N`
and `k ≤ C d → ∀ r < k, d ∈ (x r).sentIn univ A`, `p * exp (θ * a) < 1`, and measurable
`MaskInvariantFun` `w`:
`∫⁻ ω, ofReal (exp (θ * a * C (D ω))) * w (D ω) ≤ ofReal ((1 - p)/(1 - p * exp (θ * a))) * ∫⁻ w`. -/
theorem lintegral_maskInvariant_chosen_geom_mgf_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {T : Type} [LinearOrder T] [Countable T] {q : T → Draw H R → H × H → ℕ}
    (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) (x : ℕ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {C : Draw H R → ℕ} (hCm : Measurable C)
    {N : ℕ} (hC_le : ∀ d, C d ≤ N)
    (hchain : ∀ k ≤ N, ∀ d, k ≤ C d → ∀ r < k, d ∈ (x r).sentIn Set.univ A)
    {p θ a : ℝ} (hp0 : 0 ≤ p) (hθ0 : 0 ≤ θ) (ha0 : 0 ≤ a)
    (hlt1 : p * Real.exp (θ * a) < 1)
    (hp : ∀ r, drawLaw f (x r).link A ≤ ENNReal.ofReal p)
    {w : Draw H R → ℝ≥0∞} (hwm : Measurable w) (hwinv : MaskInvariantFun w) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * a * (C (D ω) : ℝ))) * w (D ω) ∂P
      ≤ ENNReal.ofReal ((1 - p) / (1 - p * Real.exp (θ * a))) * ∫⁻ ω, w (D ω) ∂P := by
  let _ : Countable H := Finite.to_countable
  have hDaem : AEMeasurable D P := hD.aemeasurable
  have hθa_nn : 0 ≤ θ * a := mul_nonneg hθ0 ha0
  let diff : ℕ → ℝ := fun k => Real.exp (θ * a * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * a * (k : ℝ))
  have hdiff_nn : ∀ k, 0 ≤ diff k := fun k => sub_nonneg.2 (Real.exp_le_exp.2 (by
    push_cast; nlinarith))
  have htel : ∀ d : Draw H R,
      ENNReal.ofReal (Real.exp (θ * a * (C d : ℝ))) * w d
        = w d + ∑ k ∈ Finset.range N,
            ({d' | k + 1 ≤ C d'}.indicator (fun d' => ENNReal.ofReal (diff k) * w d')) d := by
    intro d
    have hsum_real : Real.exp (θ * a * (C d : ℝ))
        = 1 + ∑ k ∈ Finset.range N, if k + 1 ≤ C d then diff k else 0 := by
      have hfilt : (∑ k ∈ Finset.range N, if k + 1 ≤ C d then diff k else 0)
          = ∑ k ∈ Finset.range (C d), diff k := by
        rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, h⟩ => by omega, fun h => ⟨lt_of_lt_of_le h (hC_le d), h⟩⟩
      rw [hfilt]
      have hsub := Finset.sum_range_sub (fun k : ℕ => Real.exp (θ * a * (k : ℝ))) (C d)
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at hsub
      dsimp only [diff]; linarith
    rw [hsum_real, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => by
        split_ifs; exact hdiff_nn k; exact le_rfl), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs; exact hdiff_nn k; exact le_rfl),
      add_mul, one_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k + 1 ≤ C d
    · rw [Set.indicator_of_mem hk, ite_eq_left hk]
    · rw [Set.indicator_of_notMem hk, ite_eq_right hk, ENNReal.ofReal_zero, zero_mul]
  simp_rw [htel]
  have hm_ind : ∀ k ∈ Finset.range N,
      AEMeasurable (fun ω => ({d' | k + 1 ≤ C d'}.indicator
        (fun d' => ENNReal.ofReal (diff k) * w d')) (D ω)) P := fun k _ =>
    ((measurable_const.mul hwm).indicator (hCm (measurableSet_Ici (a := k + 1)))).comp_aemeasurable
      hDaem
  rw [lintegral_add_left' (f := fun ω => w (D ω)) (hwm.comp_aemeasurable hDaem),
    lintegral_finset_sum_aem P _ _ hm_ind]
  have hstep : ∀ k ∈ Finset.range N,
      ∫⁻ ω, ({d' | k + 1 ≤ C d'}.indicator
          (fun d' => ENNReal.ofReal (diff k) * w d')) (D ω) ∂P
        ≤ ENNReal.ofReal (p ^ (k + 1) * diff k) * ∫⁻ ω, w (D ω) ∂P := fun k hk => by
    have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
    have hSm : NullMeasurableSet {ω | k + 1 ≤ C (D ω)} P :=
      hDaem.nullMeasurableSet_preimage (hCm (measurableSet_Ici (a := k + 1)))
    have hfun : (fun ω => ({d' | k + 1 ≤ C d'}.indicator
          (fun d' => ENNReal.ofReal (diff k) * w d')) (D ω))
        = {ω | k + 1 ≤ C (D ω)}.indicator
            (fun ω => ENNReal.ofReal (diff k) * w (D ω)) := by
      funext ω; by_cases h : k + 1 ≤ C (D ω)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hfun, lintegral_indicator₀ hSm,
      lintegral_const_mul'' (f := fun ω => w (D ω)) _ (hwm.comp_aemeasurable hDaem).restrict]
    have hsub : {ω | k + 1 ≤ C (D ω)}
        ⊆ {ω | ∀ r ∈ Finset.range (k + 1), D ω ∈ (x r).sentIn Set.univ A} := fun ω hω r hr =>
      hchain (k + 1) hkN (D ω) hω r (Finset.mem_range.1 hr)
    have hch := lintegral_maskInvariant_chosen_sentIn_le hD hq hqm hmono x hdis hA hp
      (Finset.range (k + 1)) hwm hwinv
    rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow hp0] at hch
    calc ENNReal.ofReal (diff k) * ∫⁻ ω in {ω | k + 1 ≤ C (D ω)}, w (D ω) ∂P
        ≤ ENNReal.ofReal (diff k)
            * ∫⁻ ω in {ω | ∀ r ∈ Finset.range (k + 1), D ω ∈ (x r).sentIn Set.univ A},
                w (D ω) ∂P :=
          mul_le_mul_right (lintegral_mono_set hsub) _
      _ ≤ ENNReal.ofReal (diff k)
            * (ENNReal.ofReal (p ^ (k + 1)) * ∫⁻ ω, w (D ω) ∂P) := mul_le_mul_right hch _
      _ = ENNReal.ofReal (p ^ (k + 1) * diff k) * ∫⁻ ω, w (D ω) ∂P := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (hdiff_nn k), mul_comm (diff k)]
  refine (add_le_add le_rfl (Finset.sum_le_sum hstep)).trans ?_
  rw [← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hp0 _) (hdiff_nn k))]
  have h1mul : ∫⁻ ω, w (D ω) ∂P = ENNReal.ofReal 1 * ∫⁻ ω, w (D ω) ∂P := by
    rw [ENNReal.ofReal_one, one_mul]
  nth_rw 1 [h1mul]
  rw [← add_mul, ← ENNReal.ofReal_add zero_le_one
    (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hp0 _) (hdiff_nn k))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  set qg := p * Real.exp (θ * a)
  have hq0 : 0 ≤ qg := mul_nonneg hp0 (Real.exp_pos _).le
  have h1q : 0 < 1 - qg := sub_pos.2 hlt1
  have hsum_geom : ∑ k ∈ Finset.range N, p ^ (k + 1) * diff k
      = p * (Real.exp (θ * a) - 1) * ∑ k ∈ Finset.range N, qg ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [diff, qg]
    have he1 : Real.exp (θ * a * ((k + 1 : ℕ) : ℝ))
        = Real.exp (θ * a * (k : ℝ)) * Real.exp (θ * a) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have he2 : Real.exp (θ * a * (k : ℝ)) = Real.exp (θ * a) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [he1, he2, mul_pow]; ring
  have hgeom_le : ∑ k ∈ Finset.range N, qg ^ k ≤ 1 / (1 - qg) := by
    rw [geom_sum_eq (ne_of_lt hlt1)]
    have hqN : 0 ≤ qg ^ N := pow_nonneg hq0 N
    have heq : (qg ^ N - 1) / (qg - 1) = (1 - qg ^ N) / (1 - qg) := by
      have hne : 1 - qg ≠ 0 := h1q.ne'
      have hne' : qg - 1 ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) h1q.le
  rw [hsum_geom]
  have hpe_nn : 0 ≤ p * (Real.exp (θ * a) - 1) :=
    mul_nonneg hp0 (sub_nonneg.2 (Real.one_le_exp hθa_nn))
  have hstep1 : 1 + p * (Real.exp (θ * a) - 1) * ∑ k ∈ Finset.range N, qg ^ k
      ≤ 1 + p * (Real.exp (θ * a) - 1) * (1 / (1 - qg)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom_le hpe_nn)
  have hident : 1 + p * (Real.exp (θ * a) - 1) * (1 / (1 - qg)) = (1 - p) / (1 - qg) := by
    dsimp only [qg] at h1q ⊢; field_simp [h1q.ne']; ring
  linarith

/-- **Subset-convolution lifting of `measure_chosen_groups_le`
(`measure_maskInvariant_subset_drop_le`):**
if every checkpoint `i : Fin k` fails either a `MaskInvariant` episode event `EpFail i` or some
chosen message in its group `M i` (disjoint across `i`), then
`P (∀ i, EpFail i ∨ Drop i) ≤ ofReal (subsetConv epBound (fun T => ∏ i ∈ T, p_drop i) univ)`. -/
theorem measure_maskInvariant_subset_drop_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {T : Type} [LinearOrder T] [Countable T] {q : T → Draw H R → H × H → ℕ}
    (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ]
    (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {pm : κ → ℝ≥0∞}
    (hpm : ∀ a, drawLaw f (x a).link A ≤ pm a)
    {k : ℕ} {EpFail : Fin k → Set (Draw H R)} (hEp : ∀ i, MaskInvariant (EpFail i))
    {M : Fin k → Finset κ} (hM : ∀ i j : Fin k, i ≠ j → Disjoint (M i) (M j))
    {p_drop : Fin k → ℝ} (hp_nn : ∀ i, 0 ≤ p_drop i)
    (hp_sum : ∀ i, ∑ a ∈ M i, pm a ≤ ENNReal.ofReal (p_drop i))
    {epBound : Finset (Fin k) → ℝ} (heb_nn : ∀ S, 0 ≤ epBound S)
    (heb : ∀ S : Finset (Fin k), P {ω | ∀ i ∈ S, D ω ∈ EpFail i} ≤ ENNReal.ofReal (epBound S)) :
    P {ω | ∀ i : Fin k, D ω ∈ EpFail i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A}
      ≤ ENNReal.ofReal
          (subsetConv epBound (fun U : Finset (Fin k) => ∏ i ∈ U, p_drop i) Finset.univ) := by
  have _ := hD.prob
  unfold subsetConv
  rcases le_total 1 (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      epBound S * ∏ i ∈ Finset.univ \ S, p_drop i) with hmin | hmin
  · rw [min_eq_left hmin, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hmin]
  have hcov : {ω | ∀ i : Fin k, D ω ∈ EpFail i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A}
      ⊆ ⋃ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          {ω | (∀ i ∈ S, D ω ∈ EpFail i)
            ∧ ∀ i ∈ Finset.univ \ S, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A} := by
    classical
    intro ω hω
    let S : Finset (Fin k) := Finset.univ.filter fun i => D ω ∈ EpFail i
    refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_powerset.2 (Finset.subset_univ S),
      fun i hi => (Finset.mem_filter.1 hi).2, fun i hi => ?_⟩
    have hn : D ω ∉ EpFail i := fun h => (Finset.mem_sdiff.1 hi).2
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    exact (hω i).resolve_left hn
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ =>
    mul_nonneg (heb_nn S) (Finset.prod_nonneg fun i _ => hp_nn i))]
  refine Finset.sum_le_sum fun S _ => ?_
  let F : Set (Draw H R) := ⋂ i ∈ S, EpFail i
  have hF_inv : MaskInvariant F := by
    refine ⟨Finset.measurableSet_biInter S fun i _ => (hEp i).1, fun c d => ?_⟩
    simp only [F, Set.mem_iInter]
    exact forall₂_congr fun i _ => (hEp i).2 c d
  let J : Finset ℕ := (Finset.univ \ S).image Fin.val
  let M' : ℕ → Finset κ := fun n => if h : n < k then M ⟨n, h⟩ else ∅
  have hM' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (M' i) (M' j) := by
    intro i hi j hj hij
    obtain ⟨fi, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨fj, -, rfl⟩ := Finset.mem_image.1 hj
    simp only [M', fi.isLt, fj.isLt, ↓reduceDIte]
    exact hM fi fj (fun h => hij (congrArg Fin.val h))
  have hsub_ev : {ω | (∀ i ∈ S, D ω ∈ EpFail i)
        ∧ ∀ i ∈ Finset.univ \ S, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A}
      ⊆ {ω | D ω ∈ F ∧ (∀ n ∈ J, ∃ a ∈ M' n, D ω ∈ (x a).sentIn Set.univ A)
          ∧ ∀ a ∈ (∅ : Finset κ), D ω ∈ (x a).sentIn Set.univ A} := by
    intro ω ⟨hS, hC⟩
    refine ⟨Set.mem_iInter₂.2 hS, fun n hn => ?_, fun _ ha => absurd ha (Finset.notMem_empty _)⟩
    obtain ⟨fi, hfi, rfl⟩ := Finset.mem_image.1 hn
    simp only [M', fi.isLt, ↓reduceDIte]
    exact hC fi hfi
  have hgrp := measure_chosen_groups_le hD hq hqm hmono x hdis hA hpm J M' ∅ hM'
    (fun _ _ => Finset.disjoint_empty_right _) hF_inv
  simp only [Finset.prod_empty, mul_one] at hgrp
  have hprod_le : ∏ n ∈ J, ∑ a ∈ M' n, pm a
      ≤ ENNReal.ofReal (∏ i ∈ Finset.univ \ S, p_drop i) := by
    rw [Finset.prod_image (fun a _ b _ h => Fin.ext h)]
    have heq : ∀ i ∈ Finset.univ \ S, ∑ a ∈ M' i.val, pm a = ∑ a ∈ M i, pm a := fun i _ => by
      simp only [M', i.isLt, ↓reduceDIte]
    rw [Finset.prod_congr rfl heq, ENNReal.ofReal_prod_of_nonneg (fun i _ => hp_nn i)]
    exact Finset.prod_le_prod fun i _ => hp_sum i
  have hF_eq : {ω | D ω ∈ F} = {ω | ∀ i ∈ S, D ω ∈ EpFail i} := by ext ω; simp [F]
  rw [hF_eq] at hgrp
  rw [ENNReal.ofReal_mul (heb_nn S)]
  exact (measure_mono hsub_ev).trans (hgrp.trans (mul_le_mul' (heb S) hprod_le))

end MaskInvariantChosen

/-! ## Section 2 — Generic Two-Phase `EpisodeProcess` Renewal Chain -/

section EpisodeRenewalChain

/-- Exact computable upper bound on `(pauseLaw (e.rate * w) e.law) (Set.Ioi u)` for any
`TwoPhaseEpisodes` `e`, via `pauseLaw_twoPhase_eq_conv` and `abelGridConv_sound`. -/
def twoPhasePoisTail (e : TwoPhaseEpisodes) (w u : ℝ) (N_ab kmax : ℕ) : ℝ :=
  if w ≤ 0 then (if u < 0 then 1 else 0)
  else if u < 0 then 1
  else if u = 0 then 1 - Real.exp (-(e.rate * w))
  else
    let c1 := e.weight * (e.rate * w)
    let c2 := (1 - e.weight) * (e.rate * w)
    if e.weight = 1 then poisErlangTail c1 e.rate₁ 0 u kmax
    else if e.weight = 0 then poisErlangTail c2 e.rate₂ 0 u kmax
    else abelGridConv
      (fun j => poisErlangTail c1 e.rate₁ 0 ((j : ℝ) * (u / (N_ab : ℝ))) kmax)
      (fun j => poisErlangTail c2 e.rate₂ 0 ((j : ℝ) * (u / (N_ab : ℝ))) kmax) N_ab

theorem twoPhasePoisTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {w u : ℝ}
    (N_ab kmax : ℕ) : 0 ≤ twoPhasePoisTail e w u N_ab kmax := by
  unfold twoPhasePoisTail
  split_ifs with hw hu hu0 hw1 hw0
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact sub_nonneg.2 (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg hv.rate_nonneg (not_le.1 hw).le)))
  · exact poisErlangTail_nonneg
      (mul_nonneg hv.weight_nonneg (mul_nonneg hv.rate_nonneg (not_le.1 hw).le))
      hv.rate₁_pos.le kmax
  · exact poisErlangTail_nonneg
      (mul_nonneg hv.one_sub_weight_nonneg (mul_nonneg hv.rate_nonneg (not_le.1 hw).le))
      hv.rate₂_pos.le kmax
  · exact abelGridConvRestr_nonneg le_rfl zero_le_one
      (fun _ _ => poisErlangTail_nonneg
        (mul_nonneg hv.weight_nonneg (mul_nonneg hv.rate_nonneg (not_le.1 hw).le))
        hv.rate₁_pos.le kmax)
      (poisErlangTail_nonneg
        (mul_nonneg hv.one_sub_weight_nonneg (mul_nonneg hv.rate_nonneg (not_le.1 hw).le))
        hv.rate₂_pos.le kmax)
      (poisErlangTail_le_one kmax)
      (poisErlangTail_nonneg
        (mul_nonneg hv.one_sub_weight_nonneg (mul_nonneg hv.rate_nonneg (not_le.1 hw).le))
        hv.rate₂_pos.le kmax)

theorem twoPhasePoisTail_le_one (e : TwoPhaseEpisodes) (w u : ℝ) (N_ab kmax : ℕ) :
    twoPhasePoisTail e w u N_ab kmax ≤ 1 := by
  unfold twoPhasePoisTail
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · linarith [Real.exp_pos (-(e.rate * w))]
  · exact poisErlangTail_le_one kmax
  · exact poisErlangTail_le_one kmax
  · exact abelGridConvRestr_le N_ab

theorem twoPhasePoisTail_antitone {e : TwoPhaseEpisodes} (hv : e.Valid) {w : ℝ}
    (N_ab kmax : ℕ) (hN : 1 ≤ N_ab) :
    Antitone (fun u => twoPhasePoisTail e w u N_ab kmax) := by
  intro u₁ u₂ hu
  by_cases hw : w ≤ 0
  · simp only [twoPhasePoisTail, hw, ↓reduceIte]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  by_cases h1lt : u₁ < 0
  · dsimp only
    rw [show twoPhasePoisTail e w u₁ N_ab kmax = 1 from by unfold twoPhasePoisTail; simp [hw, h1lt]]
    exact twoPhasePoisTail_le_one e w u₂ N_ab kmax
  have h2lt : ¬ u₂ < 0 := not_lt.2 ((not_lt.1 h1lt).trans hu)
  by_cases h2eq : u₂ = 0
  · have h1eq : u₁ = 0 := le_antisymm (h2eq ▸ hu) (not_lt.1 h1lt)
    rw [h1eq, h2eq]
  have hu2 : 0 < u₂ := lt_of_le_of_ne (not_lt.1 h2lt) (Ne.symm h2eq)
  have hwpos : 0 < w := not_le.1 hw
  have hM1 : 0 ≤ e.weight * (e.rate * w) :=
    mul_nonneg hv.weight_nonneg (mul_nonneg hv.rate_nonneg hwpos.le)
  have hM2 : 0 ≤ (1 - e.weight) * (e.rate * w) :=
    mul_nonneg hv.one_sub_weight_nonneg (mul_nonneg hv.rate_nonneg hwpos.le)
  by_cases h1eq : u₁ = 0
  · simp only [twoPhasePoisTail, hw, h2lt, h1eq, h2eq, lt_irrefl, ↓reduceIte]
    have hpe_le : ∀ {M μ x : ℝ}, 0 ≤ M → 0 < μ → 0 ≤ x →
        poisErlangTail M μ 0 x kmax ≤ 1 - Real.exp (-M) := by
      intro M μ x hM hμ hx
      unfold poisErlangTail
      refine (min_le_right _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ico 1 (kmax + 1),
          Real.exp (-M) * M ^ k / (k.factorial : ℝ) * erlangTail k μ (x - (k : ℝ) * 0)
            ≤ Real.exp (-M) * M ^ k / (k.factorial : ℝ) := fun k _ =>
        mul_le_of_le_one_right (by positivity) (erlangTail_le_one hμ.le)
      have hsum := Finset.sum_le_sum hterm
      have hsplit := Finset.sum_range_eq_add_Ico
        (fun k => Real.exp (-M) * M ^ k / (k.factorial : ℝ)) (Nat.succ_pos kmax)
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
      linarith
    split_ifs with hw1 hw0
    · rw [hw1, one_mul]; exact hpe_le (mul_nonneg hv.rate_nonneg hwpos.le) hv.rate₁_pos hu2.le
    · rw [hw0, sub_zero, one_mul]
      exact hpe_le (mul_nonneg hv.rate_nonneg hwpos.le) hv.rate₂_pos hu2.le
    · unfold abelGridConv abelGridConvRestr
      rw [ite_eq_right (by omega : N_ab ≠ 0), one_mul]
      refine (min_le_right _ _).trans ?_
      set A := fun j : ℕ => poisErlangTail (e.weight * (e.rate * w)) e.rate₁ 0
        ((j : ℝ) * (u₂ / (N_ab : ℝ))) kmax
      set B := fun j : ℕ => poisErlangTail ((1 - e.weight) * (e.rate * w)) e.rate₂ 0
        ((j : ℝ) * (u₂ / (N_ab : ℝ))) kmax
      have hA_anti : ∀ j ≤ N_ab, A j ≤ A 0 := fun j _ =>
        poisErlangTail_antitone hM1 hv.rate₁_pos kmax (by
          rw [Nat.cast_zero, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hu2.le (Nat.cast_nonneg _)))
      have hB_anti : ∀ j < N_ab, B (j + 1) ≤ B j := fun j _ =>
        poisErlangTail_antitone hM2 hv.rate₂_pos kmax (by
          have : 0 ≤ u₂ / (N_ab : ℝ) := div_nonneg hu2.le (Nat.cast_nonneg _)
          push_cast; nlinarith)
      have hB_nn : ∀ j, 0 ≤ B j := fun j => poisErlangTail_nonneg hM2 hv.rate₂_pos.le kmax
      have hB0_le1 : B 0 ≤ 1 := poisErlangTail_le_one kmax
      have hstep : B N_ab + (1 - B 0) * A N_ab
            + ∑ j ∈ Finset.range N_ab, max 0 (B j - B (j + 1)) * A (N_ab - 1 - j)
          ≤ B N_ab + (1 - B 0) * A 0 + (B 0 - B N_ab) * A 0 := by
        have hsum_le : ∑ j ∈ Finset.range N_ab, max 0 (B j - B (j + 1)) * A (N_ab - 1 - j)
            ≤ ∑ j ∈ Finset.range N_ab, (B j - B (j + 1)) * A 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjN : j < N_ab := Finset.mem_range.1 hj
          rw [max_eq_right (sub_nonneg.2 (hB_anti j hjN))]
          exact mul_le_mul_of_nonneg_left (hA_anti _ (by omega)) (sub_nonneg.2 (hB_anti j hjN))
        rw [← Finset.sum_mul, Finset.sum_range_sub' B N_ab] at hsum_le
        linarith [mul_le_mul_of_nonneg_left (hA_anti N_ab le_rfl) (sub_nonneg.2 hB0_le1)]
      have hB_le_B0 : B N_ab ≤ B 0 :=
        poisErlangTail_antitone hM2 hv.rate₂_pos kmax (by
          rw [Nat.cast_zero, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hu2.le (Nat.cast_nonneg _)))
      have hA0_le : A 0 ≤ 1 - Real.exp (-(e.weight * (e.rate * w))) :=
        hpe_le hM1 hv.rate₁_pos (by simp)
      have hB0_le : B 0 ≤ 1 - Real.exp (-((1 - e.weight) * (e.rate * w))) :=
        hpe_le hM2 hv.rate₂_pos (by simp)
      have hA0_le1 : A 0 ≤ 1 := poisErlangTail_le_one kmax
      have hprod : (1 - A 0) * (1 - B 0) ≥ Real.exp (-(e.rate * w)) := by
        have heq : Real.exp (-(e.rate * w))
            = Real.exp (-(e.weight * (e.rate * w)))
              * Real.exp (-((1 - e.weight) * (e.rate * w))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        exact mul_le_mul (by linarith) (by linarith) (Real.exp_pos _).le (by linarith)
      have hlin : B N_ab + (1 - B 0) * A 0 + (B 0 - B N_ab) * A 0 ≤ A 0 + B 0 - A 0 * B 0 := by
        nlinarith [sub_nonneg.2 hA0_le1, sub_nonneg.2 hB_le_B0]
      linarith
  · simp only [twoPhasePoisTail, hw, h1lt, h2lt, h1eq, h2eq, ↓reduceIte]
    have hu1 : 0 < u₁ := lt_of_le_of_ne (not_lt.1 h1lt) (Ne.symm h1eq)
    split_ifs with hw1 hw0
    · exact poisErlangTail_antitone hM1 hv.rate₁_pos kmax hu
    · exact poisErlangTail_antitone hM2 hv.rate₂_pos kmax hu
    · unfold abelGridConv abelGridConvRestr
      simp_rw [ite_eq_right (by omega : N_ab ≠ 0), one_mul]
      refine min_le_min le_rfl ?_
      set A₁ := fun j : ℕ => poisErlangTail (e.weight * (e.rate * w)) e.rate₁ 0
        ((j : ℝ) * (u₁ / (N_ab : ℝ))) kmax
      set B₁ := fun j : ℕ => poisErlangTail ((1 - e.weight) * (e.rate * w)) e.rate₂ 0
        ((j : ℝ) * (u₁ / (N_ab : ℝ))) kmax
      set A₂ := fun j : ℕ => poisErlangTail (e.weight * (e.rate * w)) e.rate₁ 0
        ((j : ℝ) * (u₂ / (N_ab : ℝ))) kmax
      set B₂ := fun j : ℕ => poisErlangTail ((1 - e.weight) * (e.rate * w)) e.rate₂ 0
        ((j : ℝ) * (u₂ / (N_ab : ℝ))) kmax
      have hA_le : ∀ j, A₂ j ≤ A₁ j := fun j =>
        poisErlangTail_antitone hM1 hv.rate₁_pos kmax (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have hB_le : ∀ j, B₂ j ≤ B₁ j := fun j =>
        poisErlangTail_antitone hM2 hv.rate₂_pos kmax (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have hB1_anti : ∀ j < N_ab, B₁ (j + 1) ≤ B₁ j := fun j _ =>
        poisErlangTail_antitone hM2 hv.rate₂_pos kmax (by
          have : 0 ≤ u₁ / (N_ab : ℝ) := div_nonneg hu1.le (Nat.cast_nonneg _)
          push_cast; nlinarith)
      have hB2_anti : ∀ j < N_ab, B₂ (j + 1) ≤ B₂ j := fun j _ =>
        poisErlangTail_antitone hM2 hv.rate₂_pos kmax (by
          have : 0 ≤ u₂ / (N_ab : ℝ) := div_nonneg hu2.le (Nat.cast_nonneg _)
          push_cast; nlinarith)
      have hA1_anti : ∀ j < N_ab, A₁ (j + 1) ≤ A₁ j := fun j _ =>
        poisErlangTail_antitone hM1 hv.rate₁_pos kmax (by
          have : 0 ≤ u₁ / (N_ab : ℝ) := div_nonneg hu1.le (Nat.cast_nonneg _)
          push_cast; nlinarith)
      have hB1_le1 : B₁ 0 ≤ 1 := poisErlangTail_le_one kmax
      have hB2_le1 : B₂ 0 ≤ 1 := poisErlangTail_le_one kmax
      have hA1_le1 : A₁ 0 ≤ 1 := poisErlangTail_le_one kmax
      have hrew : ∀ (A B : ℕ → ℝ), (∀ j < N_ab, B (j + 1) ≤ B j) →
          B N_ab + (1 - B 0) * A N_ab
            + ∑ j ∈ Finset.range N_ab, max 0 (B j - B (j + 1)) * A (N_ab - 1 - j)
          = A N_ab + B N_ab * (1 - A 0)
            + ∑ j ∈ Finset.range N_ab, B j * (A (N_ab - 1 - j) - A (N_ab - j)) := by
        intro A B hBa
        have hmx : ∑ j ∈ Finset.range N_ab, max 0 (B j - B (j + 1)) * A (N_ab - 1 - j)
            = ∑ j ∈ Finset.range N_ab, (B j - B (j + 1)) * A (N_ab - 1 - j) :=
          Finset.sum_congr rfl fun j hj => by
            rw [max_eq_right (sub_nonneg.2 (hBa j (Finset.mem_range.1 hj)))]
        rw [hmx]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_ab ≠ 0)
        have h1 : ∑ j ∈ Finset.range (m + 1), (B j - B (j + 1)) * A (m - j)
            = (∑ j ∈ Finset.range (m + 1), B j * A (m - j))
              - ∑ j ∈ Finset.range (m + 1), B (j + 1) * A (m - j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j ∈ Finset.range (m + 1), B (j + 1) * A (m - j)
            = B (m + 1) * A 0 + ∑ j ∈ Finset.range m, B (j + 1) * A (m - j) := by
          rw [Finset.sum_range_succ, Nat.sub_self, add_comm]
        have h3 : ∑ j ∈ Finset.range (m + 1), B j * A (m + 1 - j)
            = B 0 * A (m + 1) + ∑ j ∈ Finset.range m, B (j + 1) * A (m - j) := by
          rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => by
            have : m + 1 - (j + 1) = m - j := by omega
            rw [this]
        have h4 : ∑ j ∈ Finset.range (m + 1), B j * (A (m - j) - A (m + 1 - j))
            = (∑ j ∈ Finset.range (m + 1), B j * A (m - j))
              - ∑ j ∈ Finset.range (m + 1), B j * A (m + 1 - j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [show ∀ j, m + 1 - 1 - j = m - j from fun _ => rfl]
        linarith
      -- First decrease `A` (`A₂ ≤ A₁`) at fixed `B₂`, then decrease `B` (`B₂ ≤ B₁`) at fixed `A₁`!
      have hstepA : B₂ N_ab + (1 - B₂ 0) * A₂ N_ab
            + ∑ j ∈ Finset.range N_ab, max 0 (B₂ j - B₂ (j + 1)) * A₂ (N_ab - 1 - j)
          ≤ B₂ N_ab + (1 - B₂ 0) * A₁ N_ab
            + ∑ j ∈ Finset.range N_ab, max 0 (B₂ j - B₂ (j + 1)) * A₁ (N_ab - 1 - j) := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hA_le N_ab)
          (sub_nonneg.2 hB2_le1))) (Finset.sum_le_sum fun j hj => ?_)
        exact mul_le_mul_of_nonneg_left (hA_le _) (le_max_left _ _)
      have hstepB : B₂ N_ab + (1 - B₂ 0) * A₁ N_ab
            + ∑ j ∈ Finset.range N_ab, max 0 (B₂ j - B₂ (j + 1)) * A₁ (N_ab - 1 - j)
          ≤ B₁ N_ab + (1 - B₁ 0) * A₁ N_ab
            + ∑ j ∈ Finset.range N_ab, max 0 (B₁ j - B₁ (j + 1)) * A₁ (N_ab - 1 - j) := by
        rw [hrew A₁ B₂ hB2_anti, hrew A₁ B₁ hB1_anti]
        refine add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (hB_le N_ab) (sub_nonneg.2 hA1_le1)))
          (Finset.sum_le_sum fun j hj => ?_)
        have hjN : j < N_ab := Finset.mem_range.1 hj
        have hdiff : 0 ≤ A₁ (N_ab - 1 - j) - A₁ (N_ab - j) := sub_nonneg.2 (by
          have : N_ab - j = (N_ab - 1 - j) + 1 := by omega
          rw [this]; exact hA1_anti (N_ab - 1 - j) (by omega))
        exact mul_le_mul_of_nonneg_right (hB_le j) hdiff
      exact hstepA.trans hstepB

private theorem indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext ⟨a, b⟩; simp
  have h2 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  have h3 : (Prod.snd : α × β → β) ⁻¹' t = Set.univ ×ˢ t := by ext ⟨a, b⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private theorem ae_prod_both {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : α → Prop} {q : β → Prop} (hp : ∀ᵐ x ∂μ, p x) (hq : ∀ᵐ y ∂ν, q y) :
    ∀ᵐ z : α × β ∂(μ.prod ν), p z.1 ∧ q z.2 := by
  rw [ae_iff] at hp hq ⊢
  refine measure_mono_null (t := ({x | ¬ p x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y | ¬ q y})) ?_
    (measure_union_null (by rw [Measure.prod_prod, hp, zero_mul])
      (by rw [Measure.prod_prod, hq, mul_zero]))
  rintro ⟨a, b⟩ hab
  simp only [Set.mem_ofPred_eq, not_and_or] at hab
  rcases hab with ha | hb
  · exact Or.inl ⟨ha, trivial⟩
  · exact Or.inr ⟨trivial, hb⟩

private theorem pauseLaw_expMeasure_ae_nonneg (c : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(pauseLaw c (expMeasure r)), 0 ≤ x := by
  have := isProbabilityMeasure_expMeasure hr
  have h0 : expMeasure r (Set.Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ y in Set.Iio 0, exponentialPDF r y
        ≤ ∫⁻ y in Set.Iic 0, exponentialPDF r y := lintegral_mono_set Set.Iio_subset_Iic_self
      _ = 0 := by rw [lintegral_exponentialPDF_eq_antiDeriv hr 0]; simp
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [hset]; unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
  exact tsum_eq_zero_iff.2 fun n => by simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero h0 n]

/-- Exact positivity probability of `pauseLaw c e.law` for any `TwoPhaseEpisodes` `e`. -/
theorem pauseLaw_twoPhase_Ioi_zero {e : TwoPhaseEpisodes} (hv : e.Valid) (c : ℝ≥0) :
    pauseLaw c e.law (Set.Ioi 0) = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
  have := isProbabilityMeasure_expMeasure hv.rate₁_pos
  have := isProbabilityMeasure_expMeasure hv.rate₂_pos
  have h1 : expMeasure e.rate₁ (Set.Iic 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic 0, exponentialPDF e.rate₁ y = 0
    rw [lintegral_exponentialPDF_eq_antiDeriv hv.rate₁_pos 0]; simp
  have h2 : expMeasure e.rate₂ (Set.Iic 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic 0, exponentialPDF e.rate₂ y = 0
    rw [lintegral_exponentialPDF_eq_antiDeriv hv.rate₂_pos 0]; simp
  have hconv := pauseLaw_twoPhase_eq_conv c hv.weight_nonneg hv.weight_le_one
    (expMeasure e.rate₁) (expMeasure e.rate₂)
  set c₁ : ℝ≥0 := Real.toNNReal (e.weight * (c : ℝ))
  set c₂ : ℝ≥0 := Real.toNNReal ((1 - e.weight) * (c : ℝ))
  have hc1_val : (c₁ : ℝ) = e.weight * (c : ℝ) :=
    Real.coe_toNNReal _ (mul_nonneg hv.weight_nonneg c.coe_nonneg)
  have hc2_val : (c₂ : ℝ) = (1 - e.weight) * (c : ℝ) :=
    Real.coe_toNNReal _ (mul_nonneg hv.one_sub_weight_nonneg c.coe_nonneg)
  have := (⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c₁ (expMeasure e.rate₁)⟩ :
    IsProbabilityMeasure (pauseLaw c₁ (expMeasure e.rate₁)))
  have := (⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c₂ (expMeasure e.rate₂)⟩ :
    IsProbabilityMeasure (pauseLaw c₂ (expMeasure e.rate₂)))
  have := hv.subExp.prob
  have := (⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c e.law⟩ :
    IsProbabilityMeasure (pauseLaw c e.law))
  -- Compute `(pauseLaw c₁ ∗ pauseLaw c₂) (Iic 0) = exp(-c₁) * exp(-c₂) = exp(-c)`!
  have hIic : pauseLaw c e.law (Set.Iic 0) = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
    change pauseLaw c (ENNReal.ofReal e.weight • expMeasure e.rate₁
      + ENNReal.ofReal (1 - e.weight) • expMeasure e.rate₂) (Set.Iic 0) = _
    rw [hconv]
    have hnn1 : ∀ᵐ x ∂(pauseLaw c₁ (expMeasure e.rate₁)), 0 ≤ x := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
      rw [hset]; unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
      exact tsum_eq_zero_iff.2 fun n => by
        simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero (measure_mono_null Set.Iio_subset_Iic_self h1)]
    have hnn2 : ∀ᵐ y ∂(pauseLaw c₂ (expMeasure e.rate₂)), 0 ≤ y := by
      rw [ae_iff]
      have hset : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
      rw [hset]; unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
      exact tsum_eq_zero_iff.2 fun n => by
        simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero (measure_mono_null Set.Iio_subset_Iic_self h2)]
    rw [Measure.conv,
      Measure.map_apply (f := fun p : ℝ × ℝ => p.1 + p.2) (measurable_fst.add measurable_snd)
        measurableSet_Iic]
    have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 0
        =ᵐ[(pauseLaw c₁ (expMeasure e.rate₁)).prod (pauseLaw c₂ (expMeasure e.rate₂))]
          Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ) := by
      have hae := ae_prod_both hnn1 hnn2
      refine hae.mono fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod]
      constructor
      · intro h; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1', h2'⟩; linarith
    rw [measure_congr hpre, Measure.prod_prod]
    have hle1 : pauseLaw c₁ (expMeasure e.rate₁) (Set.Iic 0)
        = ENNReal.ofReal (Real.exp (-(c₁ : ℝ))) := by
      have hc' : Set.Iic (0 : ℝ) = (Set.Ioi 0)ᶜ := by ext x; simp
      rw [hc', prob_compl_eq_one_sub measurableSet_Ioi, pauseLaw_expMeasure_Ioi_zero hv.rate₁_pos,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [c₁.coe_nonneg])))]
    have hle2 : pauseLaw c₂ (expMeasure e.rate₂) (Set.Iic 0)
        = ENNReal.ofReal (Real.exp (-(c₂ : ℝ))) := by
      have hc' : Set.Iic (0 : ℝ) = (Set.Ioi 0)ᶜ := by ext x; simp
      rw [hc', prob_compl_eq_one_sub measurableSet_Ioi, pauseLaw_expMeasure_Ioi_zero hv.rate₂_pos,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [c₂.coe_nonneg])))]
    rw [hle1, hle2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hc1_val, hc2_val]
    congr 2; ring
  have hc_set : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext x; simp
  rw [hc_set, prob_compl_eq_one_sub measurableSet_Iic, hIic,
    ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]

/-- **Soundness of `twoPhasePoisTail` (`pauseLaw_twoPhase_Ioi_le`):**
for any `TwoPhaseEpisodes` `e` (`hv : e.Valid`), `w ≥ 0`, `N_ab ≥ 1`, `kmax`, and any `u : ℝ`:
`pauseLaw (toNNReal (e.rate * w)) e.law (Set.Ioi u) ≤ ofReal (twoPhasePoisTail e w u N_ab kmax)`. -/
theorem pauseLaw_twoPhase_Ioi_le {e : TwoPhaseEpisodes} (hv : e.Valid) {w : ℝ} (hw : 0 ≤ w)
    (u : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    pauseLaw (Real.toNNReal (e.rate * w)) e.law (Set.Ioi u)
      ≤ ENNReal.ofReal (twoPhasePoisTail e w u N_ab kmax) := by
  have := isProbabilityMeasure_expMeasure hv.rate₁_pos
  have := isProbabilityMeasure_expMeasure hv.rate₂_pos
  have := hv.subExp.prob
  set c : ℝ≥0 := Real.toNNReal (e.rate * w)
  have hc_val : (c : ℝ) = e.rate * w := Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hw)
  have := (⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c e.law⟩ :
    IsProbabilityMeasure (pauseLaw c e.law))
  unfold twoPhasePoisTail
  rcases hw.eq_or_lt with rfl | hwpos
  · simp only [le_rfl, ↓reduceIte]
    have hc0 : c = 0 := by ext; simp [c]
    rw [hc0, pauseLaw_zero]
    split_ifs with hu
    · rw [ENNReal.ofReal_one]; exact prob_le_one
    · rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (by simpa using hu),
        ENNReal.ofReal_zero]
  rw [ite_eq_right (not_le.2 hwpos)]
  by_cases hu_lt : u < 0
  · rw [ite_eq_left hu_lt, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hu_lt]
  by_cases hu0 : u = 0
  · rw [ite_eq_left hu0, hu0, pauseLaw_twoPhase_Ioi_zero hv c, hc_val]
  rw [ite_eq_right hu0]
  have hupos : 0 < u := lt_of_le_of_ne (not_lt.1 hu_lt) (Ne.symm hu0)
  have hconv := pauseLaw_twoPhase_eq_conv c hv.weight_nonneg hv.weight_le_one
    (expMeasure e.rate₁) (expMeasure e.rate₂)
  set c₁ : ℝ≥0 := Real.toNNReal (e.weight * (c : ℝ))
  set c₂ : ℝ≥0 := Real.toNNReal ((1 - e.weight) * (c : ℝ))
  have hc1_val : (c₁ : ℝ) = e.weight * (e.rate * w) := by
    rw [Real.coe_toNNReal _ (mul_nonneg hv.weight_nonneg c.coe_nonneg), hc_val]
  have hc2_val : (c₂ : ℝ) = (1 - e.weight) * (e.rate * w) := by
    rw [Real.coe_toNNReal _ (mul_nonneg hv.one_sub_weight_nonneg c.coe_nonneg), hc_val]
  change pauseLaw c (ENNReal.ofReal e.weight • expMeasure e.rate₁
    + ENNReal.ofReal (1 - e.weight) • expMeasure e.rate₂) (Set.Ioi u) ≤ _
  rw [hconv]
  by_cases hw1 : e.weight = 1
  · rw [ite_eq_left hw1]
    have hc20 : c₂ = 0 := by ext; simp [c₂, hw1]
    rw [hc20, pauseLaw_zero, Measure.conv_dirac_zero]
    have h1 := pauseLaw_expMeasure_Ioi_le (c := c₁) hv.rate₁_pos hupos.le kmax
    rwa [hc1_val] at h1
  rw [ite_eq_right hw1]
  by_cases hw0 : e.weight = 0
  · rw [ite_eq_left hw0]
    have hc10 : c₁ = 0 := by ext; simp [c₁, hw0]
    rw [hc10, pauseLaw_zero, Measure.dirac_zero_conv]
    have h2 := pauseLaw_expMeasure_Ioi_le (c := c₂) hv.rate₂_pos hupos.le kmax
    rwa [hc2_val] at h2
  rw [ite_eq_right hw0]
  -- Apply `abelGridConv_sound` on canonical product `(pauseLaw c₁) × (pauseLaw c₂)`!
  let ν₁ := pauseLaw c₁ (expMeasure e.rate₁)
  let ν₂ := pauseLaw c₂ (expMeasure e.rate₂)
  have : IsProbabilityMeasure ν₁ := ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  have : IsProbabilityMeasure ν₂ := ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  have hQ_eq : (ν₁ ∗ ν₂) (Set.Ioi u)
      = (ν₁.prod ν₂) {p : ℝ × ℝ | u < p.1 + p.2} := by
    rw [Measure.conv,
      Measure.map_apply (f := fun p : ℝ × ℝ => p.1 + p.2) (measurable_fst.add measurable_snd)
        measurableSet_Ioi]
    rfl
  rw [hQ_eq]
  have hstep_pos : 0 < u / (N_ab : ℝ) := div_pos hupos (by exact_mod_cast (by omega : 0 < N_ab))
  have hgrid : (N_ab : ℝ) * (u / (N_ab : ℝ)) = u := by
    have hne : (N_ab : ℝ) ≠ 0 := by exact_mod_cast (by omega : N_ab ≠ 0)
    field_simp [hne]
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (ν₁.prod ν₂) :=
    indepFun_prod_fst_snd
  have hXnn : ∀ᵐ p : ℝ × ℝ ∂(ν₁.prod ν₂), 0 ≤ p.1 :=
    (ae_prod_both (pauseLaw_expMeasure_ae_nonneg c₁ hv.rate₁_pos)
      (pauseLaw_expMeasure_ae_nonneg c₂ hv.rate₂_pos)).mono fun _ h => h.1
  have hYnn : ∀ᵐ p : ℝ × ℝ ∂(ν₁.prod ν₂), 0 ≤ p.2 :=
    (ae_prod_both (pauseLaw_expMeasure_ae_nonneg c₁ hv.rate₁_pos)
      (pauseLaw_expMeasure_ae_nonneg c₂ hv.rate₂_pos)).mono fun _ h => h.2
  have hA_bd : ∀ j ≤ N_ab, (ν₁.prod ν₂) {p : ℝ × ℝ | (j : ℝ) * (u / (N_ab : ℝ)) < p.1}
      ≤ ENNReal.ofReal (poisErlangTail (e.weight * (e.rate * w)) e.rate₁ 0
          ((j : ℝ) * (u / (N_ab : ℝ))) kmax) := fun j _ => by
    have hset : {p : ℝ × ℝ | (j : ℝ) * (u / (N_ab : ℝ)) < p.1}
        = Set.Ioi ((j : ℝ) * (u / (N_ab : ℝ))) ×ˢ Set.univ := by ext ⟨a, b⟩; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
    have h1 := pauseLaw_expMeasure_Ioi_le (c := c₁) hv.rate₁_pos
      (mul_nonneg (Nat.cast_nonneg j) hstep_pos.le) kmax
    rwa [hc1_val] at h1
  have hB_bd : ∀ j ≤ N_ab, (ν₁.prod ν₂) {p : ℝ × ℝ | (j : ℝ) * (u / (N_ab : ℝ)) < p.2}
      ≤ ENNReal.ofReal (poisErlangTail ((1 - e.weight) * (e.rate * w)) e.rate₂ 0
          ((j : ℝ) * (u / (N_ab : ℝ))) kmax) := fun j _ => by
    have hset : {p : ℝ × ℝ | (j : ℝ) * (u / (N_ab : ℝ)) < p.2}
        = Set.univ ×ˢ Set.Ioi ((j : ℝ) * (u / (N_ab : ℝ))) := by ext ⟨a, b⟩; simp
    rw [hset, Measure.prod_prod, measure_univ, one_mul]
    have h2 := pauseLaw_expMeasure_Ioi_le (c := c₂) hv.rate₂_pos
      (mul_nonneg (Nat.cast_nonneg j) hstep_pos.le) kmax
    rwa [hc2_val] at h2
  have hsub := abelGridConv_sound (P := ν₁.prod ν₂) measurable_snd hXnn hYnn hind hstep_pos
    (fun _ _ => poisErlangTail_nonneg (mul_nonneg hv.weight_nonneg
      (mul_nonneg hv.rate_nonneg hwpos.le)) hv.rate₁_pos.le kmax)
    (fun _ _ => poisErlangTail_le_one kmax)
    (fun i j hij _ => poisErlangTail_antitone (mul_nonneg hv.weight_nonneg
      (mul_nonneg hv.rate_nonneg hwpos.le)) hv.rate₁_pos kmax
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hstep_pos.le))
    (fun _ _ => poisErlangTail_nonneg (mul_nonneg hv.one_sub_weight_nonneg
      (mul_nonneg hv.rate_nonneg hwpos.le)) hv.rate₂_pos.le kmax)
    hA_bd hB_bd (k := N_ab) le_rfl
  rwa [hgrid] at hsub

/-- **Canonical 4-fold product transfer of `measure_lastZero_bin_twoPhase_le`
(`twoPhase_lastZero_bin_le`):**
applies `measure_lastZero_bin_twoPhase_le` to ANY two independent increments `Y₁, Y₂` of a single
`TwoPhaseEpisodes` `EpisodeProcess` (with `e.rate₂ < e.rate₁`, ZERO path splitting!). -/
theorem twoPhase_lastZero_bin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {Y₁ Y₂ : Ω → ℝ} (hY₁m : Measurable Y₁) (hY₂m : Measurable Y₂) (hind : IndepFun Y₁ Y₂ P)
    {s_lo w_bin u : ℝ} (hslo : 0 ≤ s_lo) (hw : 0 < w_bin) (hu : 0 ≤ u) (Nf Ns : ℕ)
    (hY₁law : Measure.map Y₁ P = pauseLaw (Real.toNNReal (e.rate * w_bin)) e.law)
    (hY₂law : Measure.map Y₂ P = pauseLaw (Real.toNNReal (e.rate * s_lo)) e.law) :
    P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω}
      ≤ ENNReal.ofReal (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
          ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin u Nf Ns) := by
  have := isProbabilityMeasure_expMeasure hv.rate₁_pos
  have := isProbabilityMeasure_expMeasure hv.rate₂_pos
  set cf₁ : ℝ≥0 := Real.toNNReal (e.weight * e.rate * w_bin)
  set cf₂ : ℝ≥0 := Real.toNNReal (e.weight * e.rate * s_lo)
  set cs₁ : ℝ≥0 := Real.toNNReal ((1 - e.weight) * e.rate * w_bin)
  set cs₂ : ℝ≥0 := Real.toNNReal ((1 - e.weight) * e.rate * s_lo)
  have : IsProbabilityMeasure (pauseLaw cf₁ (expMeasure e.rate₁)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  have : IsProbabilityMeasure (pauseLaw cf₂ (expMeasure e.rate₁)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  have : IsProbabilityMeasure (pauseLaw cs₁ (expMeasure e.rate₂)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  have : IsProbabilityMeasure (pauseLaw cs₂ (expMeasure e.rate₂)) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
  let Qf : Measure (ℝ × ℝ) :=
    (pauseLaw cf₁ (expMeasure e.rate₁)).prod (pauseLaw cf₂ (expMeasure e.rate₁))
  let Qs : Measure (ℝ × ℝ) :=
    (pauseLaw cs₁ (expMeasure e.rate₂)).prod (pauseLaw cs₂ (expMeasure e.rate₂))
  let Q : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := Qf.prod Qs
  let φ : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun z => (z.1.1 + z.2.1, z.1.2 + z.2.2)
  have hφm : Measurable φ :=
    ((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))
  have hY1_conv : Measure.map Y₁ P
      = pauseLaw cf₁ (expMeasure e.rate₁) ∗ pauseLaw cs₁ (expMeasure e.rate₂) := by
    rw [hY₁law]; change pauseLaw _ (ENNReal.ofReal e.weight • expMeasure e.rate₁
      + ENNReal.ofReal (1 - e.weight) • expMeasure e.rate₂) = _
    rw [pauseLaw_twoPhase_eq_conv _ hv.weight_nonneg hv.weight_le_one]
    have h1 : Real.toNNReal (e.weight * ((Real.toNNReal (e.rate * w_bin) : ℝ≥0) : ℝ)) = cf₁ := by
      ext; simp only [cf₁, Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hw.le),
        Real.coe_toNNReal _ (mul_nonneg hv.weight_nonneg (mul_nonneg hv.rate_nonneg hw.le)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg) hw.le)]
      ring
    have h2 : Real.toNNReal ((1 - e.weight) * ((Real.toNNReal (e.rate * w_bin) : ℝ≥0) : ℝ))
        = cs₁ := by
      ext; simp only [cs₁, Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hw.le),
        Real.coe_toNNReal _ (mul_nonneg hv.one_sub_weight_nonneg (mul_nonneg hv.rate_nonneg hw.le)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.one_sub_weight_nonneg hv.rate_nonneg) hw.le)]
      ring
    rw [h1, h2]
  have hY2_conv : Measure.map Y₂ P
      = pauseLaw cf₂ (expMeasure e.rate₁) ∗ pauseLaw cs₂ (expMeasure e.rate₂) := by
    rw [hY₂law]; change pauseLaw _ (ENNReal.ofReal e.weight • expMeasure e.rate₁
      + ENNReal.ofReal (1 - e.weight) • expMeasure e.rate₂) = _
    rw [pauseLaw_twoPhase_eq_conv _ hv.weight_nonneg hv.weight_le_one]
    have h1 : Real.toNNReal (e.weight * ((Real.toNNReal (e.rate * s_lo) : ℝ≥0) : ℝ)) = cf₂ := by
      ext; simp only [cf₂, Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hslo),
        Real.coe_toNNReal _ (mul_nonneg hv.weight_nonneg (mul_nonneg hv.rate_nonneg hslo)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg) hslo)]
      ring
    have h2 : Real.toNNReal ((1 - e.weight) * ((Real.toNNReal (e.rate * s_lo) : ℝ≥0) : ℝ))
        = cs₂ := by
      ext; simp only [cs₂, Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hslo),
        Real.coe_toNNReal _ (mul_nonneg hv.one_sub_weight_nonneg (mul_nonneg hv.rate_nonneg hslo)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.one_sub_weight_nonneg hv.rate_nonneg) hslo)]
      ring
    rw [h1, h2]
  have hmap_eq : Measure.map (fun ω => (Y₁ ω, Y₂ ω)) P = Measure.map φ Q := by
    have hL := (indepFun_iff_map_prod_eq_prod_map_map hY₁m.aemeasurable hY₂m.aemeasurable).1 hind
    rw [hL, hY1_conv, hY2_conv]
    let swap : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
    have hswap_m : Measurable swap :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hmap_swap : Measure.map swap Q
        = ((pauseLaw cf₁ (expMeasure e.rate₁)).prod (pauseLaw cs₁ (expMeasure e.rate₂))).prod
            ((pauseLaw cf₂ (expMeasure e.rate₁)).prod (pauseLaw cs₂ (expMeasure e.rate₂))) := by
      symm
      refine Measure.prod_eq fun A B hAm hBm => ?_
      rw [Measure.map_apply hswap_m (hAm.prod hBm)]
      let μ₁ := pauseLaw cf₁ (expMeasure e.rate₁)
      let μ₂ := pauseLaw cf₂ (expMeasure e.rate₁)
      let ν₁ := pauseLaw cs₁ (expMeasure e.rate₂)
      let ν₂ := pauseLaw cs₂ (expMeasure e.rate₂)
      have hQ_ind : Q (swap ⁻¹' (A ×ˢ B))
          = ∫⁻ z, (A ×ˢ B).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (swap z) ∂Q := by
        rw [← lintegral_indicator_one (hswap_m (hAm.prod hBm))]
        refine lintegral_congr fun z => ?_
        by_cases h : swap z ∈ A ×ˢ B <;> simp [Set.indicator, h]
      rw [hQ_ind]
      have hprod_ind : ∀ z : (ℝ × ℝ) × (ℝ × ℝ),
          (A ×ˢ B).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (swap z)
            = A.indicator 1 (z.1.1, z.2.1) * B.indicator 1 (z.1.2, z.2.2) := fun z => by
        by_cases h1 : (z.1.1, z.2.1) ∈ A <;> by_cases h2 : (z.1.2, z.2.2) ∈ B <;>
          simp [swap, Set.indicator, Set.mem_prod, h1, h2]
      simp_rw [hprod_ind]
      have hm_top : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z.1.1, z.2.1)
            * B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z.1.2, z.2.2) :=
        ((measurable_const.indicator hAm).comp
            ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
          ((measurable_const.indicator hBm).comp
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
      rw [lintegral_prod _ hm_top.aemeasurable]
      have hinner : ∀ x : ℝ × ℝ,
          ∫⁻ y : ℝ × ℝ, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x.1, y.1)
              * B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x.2, y.2) ∂Qs
            = (∫⁻ y₁ : ℝ, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x.1, y₁) ∂ν₁)
              * (∫⁻ y₂ : ℝ, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x.2, y₂) ∂ν₂) := fun x => by
        have hm1 : Measurable fun y₁ : ℝ => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x.1, y₁) :=
          (measurable_const.indicator hAm).comp (measurable_const.prodMk measurable_id)
        have hm2 : Measurable fun y₂ : ℝ => B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x.2, y₂) :=
          (measurable_const.indicator hBm).comp (measurable_const.prodMk measurable_id)
        exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
      simp_rw [hinner]
      have hmA_l : Measurable fun x₁ : ℝ =>
          ∫⁻ y₁ : ℝ, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x₁, y₁) ∂ν₁ :=
        (measurable_const.indicator hAm).lintegral_prod_right'
      have hmB_l : Measurable fun x₂ : ℝ =>
          ∫⁻ y₂ : ℝ, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x₂, y₂) ∂ν₂ :=
        (measurable_const.indicator hBm).lintegral_prod_right'
      have hA_eq : (∫⁻ x : ℝ, ∫⁻ y₁ : ℝ, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y₁) ∂ν₁ ∂μ₁)
          = (μ₁.prod ν₁) A := by
        rw [← lintegral_prod (A.indicator (1 : ℝ × ℝ → ℝ≥0∞))
          (measurable_const.indicator hAm).aemeasurable, lintegral_indicator_one hAm]
      have hB_eq : (∫⁻ x : ℝ, ∫⁻ y₂ : ℝ, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y₂) ∂ν₂ ∂μ₂)
          = (μ₂.prod ν₂) B := by
        rw [← lintegral_prod (B.indicator (1 : ℝ × ℝ → ℝ≥0∞))
          (measurable_const.indicator hBm).aemeasurable, lintegral_indicator_one hBm]
      rw [lintegral_prod_mul hmA_l.aemeasurable hmB_l.aemeasurable, hA_eq, hB_eq]
    have hφ_comp : φ = Prod.map (fun p : ℝ × ℝ => p.1 + p.2) (fun p : ℝ × ℝ => p.1 + p.2) ∘ swap := rfl
    have hadd_m : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    rw [hφ_comp, ← Measure.map_map (hadd_m.prodMap hadd_m) hswap_m, hmap_swap,
      ← Measure.map_prod_map _ _ hadd_m hadd_m]
    rfl
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ u < p.1 + p.2}
  have hSm : MeasurableSet S :=
    (measurable_fst measurableSet_Ioi).inter ((measurable_fst.add measurable_snd) measurableSet_Ioi)
  have hP_eq : P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω} = Q (φ ⁻¹' S) := by
    have h1 : {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω} = (fun ω => (Y₁ ω, Y₂ ω)) ⁻¹' S := rfl
    rw [h1, ← Measure.map_apply (hY₁m.prodMk hY₂m) hSm, hmap_eq, Measure.map_apply hφm hSm]
  rw [hP_eq]
  have hQ_set : φ ⁻¹' S
      = {z : (ℝ × ℝ) × (ℝ × ℝ) | 0 < z.1.1 + z.2.1 ∧ u < (z.1.1 + z.1.2) + (z.2.1 + z.2.2)} := by
    ext z; simp only [Set.mem_preimage, φ, S, Set.mem_ofPred_eq]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
  rw [hQ_set]
  have hmap_fst_Q : Measure.map (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) Q = Qf := by
    simp [Q, Measure.map_fst_prod]
  have hmap_snd_Q : Measure.map (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) Q = Qs := by
    simp [Q, Measure.map_snd_prod]
  have hind_fs : IndepFun (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.1.2))
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.2.1, z.2.2)) Q := indepFun_prod_fst_snd
  have hind_f : IndepFun (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1)
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2) Q := by
    have h1 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) Qf := indepFun_prod_fst_snd
    exact indepFun_comp_of_map measurable_fst.aemeasurable measurable_fst measurable_snd
      (hmap_fst_Q ▸ h1)
  have hind_s : IndepFun (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1)
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) Q := by
    have h1 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) Qs := indepFun_prod_fst_snd
    exact indepFun_comp_of_map measurable_snd.aemeasurable measurable_fst measurable_snd
      (hmap_snd_Q ▸ h1)
  exact measure_lastZero_bin_twoPhase_le (P := Q)
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    hind_fs hind_f hind_s
    (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
    (mul_nonneg hv.one_sub_weight_nonneg hv.rate_nonneg)
    hv.rate₂_pos hμlt hslo hw hu Nf Ns
    (by rw [← Measure.map_map measurable_fst measurable_fst, hmap_fst_Q]; simp [Qf, Measure.map_fst_prod]; rfl)
    (by rw [← Measure.map_map measurable_snd measurable_fst, hmap_fst_Q]; simp [Qf, Measure.map_snd_prod]; rfl)
    (by rw [← Measure.map_map measurable_fst measurable_snd, hmap_snd_Q]; simp [Qs, Measure.map_fst_prod]; rfl)
    (by rw [← Measure.map_map measurable_snd measurable_snd, hmap_snd_Q]; simp [Qs, Measure.map_snd_prod]; rfl)

/-- Generalized conditional transition kernel `epStepQGen` across a gap `g ≥ g_min ≥ 0`
using any antitone upper bound `F_Y` on `X(b + g) - X(b)` and `F_On` on `backlogOn X b g`. -/
def epStepQGen (F_Y F_On : ℝ → ℝ) (g_min v x_hi : ℝ) : ℝ :=
  if v + g_min < x_hi then 1
  else if g_min < x_hi then F_Y (v + g_min - x_hi)
  else min (F_Y v) (F_On v + F_Y (v + g_min - x_hi))

theorem epStepQGen_le_one {F_Y F_On : ℝ → ℝ} (hFY_le1 : ∀ u, F_Y u ≤ 1) (g_min v x_hi : ℝ) :
    epStepQGen F_Y F_On g_min v x_hi ≤ 1 := by
  unfold epStepQGen; split_ifs
  · exact le_rfl
  · exact hFY_le1 _
  · exact (min_le_left _ _).trans (hFY_le1 _)

theorem epStepQGen_ge_FOn {F_Y F_On : ℝ → ℝ} (hFY_nn : ∀ u, 0 ≤ F_Y u)
    (hFY_anti : Antitone F_Y) (hFOn_le : ∀ u, F_On u ≤ F_Y u) (hFOn_le1 : ∀ u, F_On u ≤ 1)
    {g_min v x_hi : ℝ} :
    F_On v ≤ epStepQGen F_Y F_On g_min v x_hi := by
  unfold epStepQGen; split_ifs with h1 h2
  · exact hFOn_le1 v
  · exact (hFOn_le v).trans (hFY_anti (by linarith))
  · exact le_min (hFOn_le v) (by linarith [hFY_nn (v + g_min - x_hi)])

theorem epStepQGen_mono {F_Y F_On : ℝ → ℝ} (hFY_le1 : ∀ u, F_Y u ≤ 1) (hFY_anti : Antitone F_Y)
    (g_min v : ℝ) : Monotone (fun x_hi => epStepQGen F_Y F_On g_min v x_hi) := by
  intro x₁ x₂ hx; dsimp only; unfold epStepQGen
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · linarith
  · linarith
  · exact hFY_le1 _
  · exact hFY_anti (by linarith)
  · linarith
  · exact (min_le_left _ _).trans (hFY_le1 _)
  · exact (min_le_left _ _).trans (hFY_anti (by linarith))
  · exact min_le_min le_rfl (add_le_add le_rfl (hFY_anti (by linarith)))

/-- Generalized 1-step gap propagation `epStepGapGen` supporting BOTH 1-phase and 2-phase
`TwoPhaseEpisodes` and `[g_min, g_max]` clock-tolerance envelopes. -/
def epStepGapGen (M : ℕ) (vs : ℕ → ℝ) (F_Y F_On : ℝ → ℝ) (g_min : ℝ)
    (p_tot : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  let pb := F_On (vs r)
  min p_tot (p_tot * pb + f M * (1 - pb)
    + ∑ j ∈ Finset.range M, max 0 (f j - f (j + 1))
        * max 0 (epStepQGen F_Y F_On g_min (vs r) (vs (j + 1)) - pb))

theorem epStepGapGen_nn {M : ℕ} {vs : ℕ → ℝ} {F_Y F_On : ℝ → ℝ} {g_min p_tot : ℝ}
    {f : ℕ → ℝ} (hp0 : 0 ≤ p_tot) (hfM : 0 ≤ f M) (hFOn_nn : ∀ u, 0 ≤ F_On u)
    (hFOn_le1 : ∀ u, F_On u ≤ 1) (r : ℕ) :
    0 ≤ epStepGapGen M vs F_Y F_On g_min p_tot f r := by
  unfold epStepGapGen
  refine le_min hp0 (add_nonneg (add_nonneg (mul_nonneg hp0 (hFOn_nn _))
    (mul_nonneg hfM (sub_nonneg.2 (hFOn_le1 _))))
    (Finset.sum_nonneg fun j _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)))

theorem epStepGapGen_le_ptot {M : ℕ} {vs : ℕ → ℝ} {F_Y F_On : ℝ → ℝ} {g_min p_tot : ℝ}
    {f : ℕ → ℝ} (r : ℕ) :
    epStepGapGen M vs F_Y F_On g_min p_tot f r ≤ p_tot :=
  min_le_left _ _

/-- **Generalized 1-step gap propagation soundness (`epStepGapGen_sound`):**
works for ANY `EpisodeProcess` (1-phase or 2-phase) and ANY actual gap `g ≥ g_min ≥ 0`, using
antitone bounds `F_Y` on `X(b + g) - X(b)` and `F_On` on `backlogOn X b g`. -/
theorem epStepGapGen_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hEm : MeasurableSet E)
    {X : Ω → Time → ℝ} {b g g_min : ℝ} (hg_min : 0 ≤ g_min) (hg : g_min ≤ g)
    (hX_path : ∀ᵐ ω ∂P, Monotone (X ω) ∧ (∀ t, ContinuousWithinAt (X ω) (Set.Ici t) t)
      ∧ GenerativeWorld.Tame (X ω))
    (hBm : Measurable fun ω => backlogM (X ω) b)
    (hind : ∀ (S₁ : Set ℝ) (S₂ : Set (ℝ × ℝ)), MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E ∩ (fun ω => backlogM (X ω) b) ⁻¹' S₁)
          ∩ (fun ω => (X ω (b + g) - X ω b, backlogOn (X ω) b g)) ⁻¹' S₂)
        = P (E ∩ (fun ω => backlogM (X ω) b) ⁻¹' S₁)
          * P ((fun ω => (X ω (b + g) - X ω b, backlogOn (X ω) b g)) ⁻¹' S₂))
    {F_Y F_On : ℝ → ℝ}
    (hFY_nn : ∀ u, 0 ≤ F_Y u) (hFY_le1 : ∀ u, F_Y u ≤ 1) (hFY_anti : Antitone F_Y)
    (hFOn_nn : ∀ u, 0 ≤ F_On u) (hFOn_le_FY : ∀ u, F_On u ≤ F_Y u)
    (hY_tail : ∀ u ≥ 0, P {ω | u < X ω (b + g) - X ω b} ≤ ENNReal.ofReal (F_Y u))
    {M : ℕ} {vs f : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {p_tot : ℝ} (hp0 : 0 ≤ p_tot) (hPE : P E ≤ ENNReal.ofReal p_tot)
    (hf_nn : ∀ j ≤ M, 0 ≤ f j)
    (hB_tail : ∀ j ≤ M, P (E ∩ {ω | vs j < backlogM (X ω) b}) ≤ ENNReal.ofReal (f j))
    (hOn_tail : ∀ r ≤ M, P {ω | vs r < backlogOn (X ω) b g} ≤ ENNReal.ofReal (F_On (vs r)))
    {r : ℕ} (hr : r ≤ M) :
    P (E ∩ {ω | vs r < backlogM (X ω) (b + g)})
      ≤ ENNReal.ofReal (epStepGapGen M vs F_Y F_On g_min p_tot f r) := by
  have hg_nn : 0 ≤ g := hg_min.trans hg
  have hFOn_le1 : ∀ u, F_On u ≤ 1 := fun u => (hFOn_le_FY u).trans (hFY_le1 u)
  unfold epStepGapGen
  set v := vs r
  have hv0 : 0 ≤ v := hvs0 ▸ hvs_mono 0 r (Nat.zero_le r) hr
  set pb := F_On v
  set rhs := p_tot * pb + f M * (1 - pb)
    + ∑ j ∈ Finset.range M, max 0 (f j - f (j + 1))
        * max 0 (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb) with hrhs
  rcases le_total p_tot rhs with hmin | hmin
  · rw [min_eq_left hmin]; exact (measure_mono Set.inter_subset_left).trans hPE
  rw [min_eq_right hmin]
  let B : Ω → ℝ := fun ω => backlogM (X ω) b
  let Y : Ω → ℝ := fun ω => X ω (b + g) - X ω b
  let Z : Ω → ℝ := fun ω => backlogOn (X ω) b g
  let qB : ℕ → ℝ := fun j => (P (E ∩ {ω | vs j < B ω})).toReal
  have hqB_nn : ∀ j, 0 ≤ qB j := fun _ => ENNReal.toReal_nonneg
  have hqB_le_f : ∀ j ≤ M, qB j ≤ f j := fun j hj =>
    ENNReal.toReal_le_of_le_ofReal (hf_nn j hj) (hB_tail j hj)
  have hqB_ofReal : ∀ j, ENNReal.ofReal (qB j) = P (E ∩ {ω | vs j < B ω}) := fun j =>
    ENNReal.ofReal_toReal (measure_ne_top P _)
  have hqB_anti : ∀ j < M, qB (j + 1) ≤ qB j := fun j hj =>
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩)
  have hpE_ofReal : ENNReal.ofReal (P E).toReal = P E := ENNReal.ofReal_toReal (measure_ne_top P _)
  have hpE_le : (P E).toReal ≤ p_tot := ENNReal.toReal_le_of_le_ofReal hp0 hPE
  have hB0_eq : P (E ∩ B ⁻¹' Set.Iic 0) = ENNReal.ofReal ((P E).toReal - qB 0) := by
    have hsub : E ∩ {ω | vs 0 < B ω} ⊆ E := Set.inter_subset_left
    have hdiff : E ∩ B ⁻¹' Set.Iic 0 = E \ (E ∩ {ω | vs 0 < B ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_sdiff,
        Set.mem_ofPred_eq, hvs0, not_and, not_lt]
      exact ⟨fun ⟨hE, h0⟩ => ⟨hE, fun _ => h0⟩, fun ⟨hE, h0⟩ => ⟨hE, h0 hE⟩⟩
    have hm1 : MeasurableSet (E ∩ {ω | vs 0 < B ω}) := hEm.inter (hBm measurableSet_Ioi)
    rw [hdiff, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ENNReal.ofReal_sub _ (hqB_nn 0), hpE_ofReal, hqB_ofReal 0]
  have hB_slice : ∀ j < M, P (E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1)))
      = ENNReal.ofReal (qB j - qB (j + 1)) := fun j hj => by
    have hsub : E ∩ {ω | vs (j + 1) < B ω} ⊆ E ∩ {ω | vs j < B ω} := fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩
    have hdiff : E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1))
        = (E ∩ {ω | vs j < B ω}) \ (E ∩ {ω | vs (j + 1) < B ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff,
        Set.mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨hE, h1, h2⟩ => ⟨⟨hE, h1⟩, fun _ => h2⟩, fun ⟨⟨hE, h1⟩, h2⟩ => ⟨hE, h1, h2 hE⟩⟩
    have hm1 : MeasurableSet (E ∩ {ω | vs (j + 1) < B ω}) := hEm.inter (hBm measurableSet_Ioi)
    rw [hdiff, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ← hqB_ofReal j, ← hqB_ofReal (j + 1), ENNReal.ofReal_sub _ (hqB_nn (j + 1))]
  have hS_bin : ∀ j < M,
      P ((fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g_min - vs (j + 1) < p.1})
        ≤ ENNReal.ofReal (epStepQGen F_Y F_On g_min v (vs (j + 1))) := by
    intro j hj
    set x_hi := vs (j + 1)
    unfold epStepQGen
    split_ifs with h1 h2
    · rw [ENNReal.ofReal_one]; exact prob_le_one
    · have hsub : ∀ᵐ ω ∂P,
          ω ∈ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g_min - x_hi < p.1} →
          ω ∈ {ω | v + g_min - x_hi < Y ω} := hX_path.mono fun ω ⟨hm, hrc, _⟩ h => by
        rcases h with hZ | hY
        · exact lt_of_lt_of_le ((show v + g_min - x_hi < v by linarith).trans hZ)
            (backlogOn_le_sub hm hrc b hg_nn)
        · exact hY
      exact (measure_mono_ae hsub).trans (hY_tail (v + g_min - x_hi) (by linarith))
    · have hnn : 0 ≤ v + g_min - x_hi := by linarith
      rcases le_total (F_Y v) (pb + F_Y (v + g_min - x_hi)) with hmin' | hmin'
      · rw [min_eq_left hmin']
        have hsub : ∀ᵐ ω ∂P,
            ω ∈ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g_min - x_hi < p.1} →
            ω ∈ {ω | v < Y ω} := hX_path.mono fun ω ⟨hm, hrc, _⟩ h => by
          rcases h with hZ | hY
          · exact lt_of_lt_of_le hZ (backlogOn_le_sub hm hrc b hg_nn)
          · exact show v < Y ω by dsimp only at hY; linarith
        exact (measure_mono_ae hsub).trans (hY_tail v hv0)
      · rw [min_eq_right hmin']
        have hun : (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g_min - x_hi < p.1}
            = {ω | v < Z ω} ∪ {ω | v + g_min - x_hi < Y ω} := by ext ω; simp
        rw [hun, ENNReal.ofReal_add (hFOn_nn v) (hFY_nn _)]
        exact (measure_union_le _ _).trans (add_le_add (hOn_tail r hr) (hY_tail _ hnn))
  have hcov : ∀ᵐ ω ∂P, ω ∈ E ∩ {ω | v < backlogM (X ω) (b + g)} →
      ω ∈ ((E ∩ B ⁻¹' Set.Ioi (vs M)) ∩ (fun ω => (Y ω, Z ω)) ⁻¹' Set.univ)
        ∪ ((E ∩ B ⁻¹' Set.Iic 0) ∩ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2})
        ∪ ⋃ j ∈ Finset.range M,
            ((E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1)))
              ∩ (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2 ∨ v + g_min - vs (j + 1) < p.1}) :=
    hX_path.mono fun ω ⟨hm, hrc, htm⟩ ⟨hE, hgt⟩ => by
      have hmax := backlogM_add_eq_max hm hrc htm b hg_nn
      change v < backlogM (X ω) (b + g) at hgt
      rw [hmax, lt_max_iff] at hgt
      by_cases hhi : vs M < B ω
      · exact Or.inl (Or.inl ⟨⟨hE, hhi⟩, trivial⟩)
      · by_cases h0 : B ω ≤ 0
        · refine Or.inl (Or.inr ⟨⟨hE, h0⟩, ?_⟩)
          rcases hgt with hlin | hZ
          · rcases hg_nn.eq_or_lt with hg0 | hgpos
            · have hY0 : Y ω = 0 := by dsimp only [Y]; rw [← hg0, add_zero, sub_self]
              linarith
            · have hle_on : Y ω - g ≤ Z ω := by
                have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g} =>
                    X ω (b + g) - X ω (b + g - (q.1 : ℝ)) - (q.1 : ℝ)) := ⟨X ω (b + g) - X ω b, by
                  rintro _ ⟨q, rfl⟩
                  have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
                  linarith [hm (show b ≤ b + g - (q.1 : ℝ) by linarith [q.2.2])]⟩
                have hle_ep : ∀ ε > 0, Y ω - g - ε ≤ Z ω := fun ε hε => by
                  obtain ⟨δ, hδ_pos, hδ⟩ :=
                    Metric.continuousWithinAt_iff.1 (hrc b) (ε / 2) (by linarith)
                  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (g - min (ε / 2) δ) < g from
                    max_lt hgpos (by linarith [lt_min (show (0 : ℝ) < ε / 2 by linarith) hδ_pos]))
                  have hq0 : (0 : ℚ) ≤ q := by
                    have : (0 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
                    exact_mod_cast this
                  have h1 : X ω (b + g) - X ω (b + g - (q : ℝ)) - (q : ℝ) ≤ Z ω := by
                    dsimp only [Z]; rw [backlogOn_eq_iSup hrc]
                    exact le_ciSup hbdd ⟨q, hq0, hq2.le⟩
                  have hdist : dist (b + g - (q : ℝ)) b < δ := by
                    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
                    have hq_lo : g - min (ε / 2) δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
                    linarith [min_le_right (ε / 2) δ]
                  have hrc_b := hδ (show b + g - (q : ℝ) ∈ Set.Ici b by simp; linarith) hdist
                  rw [Real.dist_eq] at hrc_b
                  have hX_close : X ω (b + g - (q : ℝ)) - X ω b < ε / 2 := (abs_lt.1 hrc_b).2
                  have hq_eps : g - (q : ℝ) < ε / 2 := by
                    have hq_lo : g - min (ε / 2) δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
                    linarith [min_le_left (ε / 2) δ]
                  dsimp only [Y]; linarith
                exact le_of_forall_pos_le_add fun ε hε => by linarith [hle_ep ε hε]
              exact lt_of_lt_of_le (by linarith) hle_on
          · exact hZ
        · push Not at hhi h0
          right
          have hbin : ∀ m ≤ M, vs 0 < B ω → B ω ≤ vs m →
              ∃ j < m, vs j < B ω ∧ B ω ≤ vs (j + 1) := by
            intro m
            induction m with
            | zero => intro _ h1 h2; linarith
            | succ k ih =>
              intro hk h1 h2
              by_cases h : vs k < B ω
              · exact ⟨k, Nat.lt_succ_self k, h, h2⟩
              · obtain ⟨j, hj, hlo, hhi'⟩ := ih (Nat.le_of_succ_le hk) h1 (not_lt.1 h)
                exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi'⟩
          obtain ⟨j, hj, hlo, hhi'⟩ := hbin M le_rfl (by rw [hvs0]; exact h0) hhi
          refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, ⟨hE, hlo, hhi'⟩, ?_⟩
          rcases hgt with hlin | hZ
          · exact Or.inr (by change v < B ω + Y ω - g at hlin; linarith)
          · exact Or.inl hZ
  have hmeas_u : P (E ∩ {ω | v < backlogM (X ω) (b + g)})
      ≤ ENNReal.ofReal (qB M)
        + ENNReal.ofReal (((P E).toReal - qB 0) * pb)
        + ∑ j ∈ Finset.range M, ENNReal.ofReal ((qB j - qB (j + 1))
            * epStepQGen F_Y F_On g_min v (vs (j + 1))) := by
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ?_)
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [Set.preimage_univ, Set.inter_univ]; exact le_of_eq (hqB_ofReal M).symm
    · have hmZ : MeasurableSet {p : ℝ × ℝ | v < p.2} := measurable_snd measurableSet_Ioi
      rw [hind _ _ measurableSet_Iic hmZ, hB0_eq,
        show (fun ω => (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | v < p.2} = {ω | v < Z ω} from rfl,
        ENNReal.ofReal_mul (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top P _)
          (measure_mono Set.inter_subset_left)))]
      exact mul_le_mul_right (hOn_tail r hr) _
    · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjM : j < M := Finset.mem_range.1 hj
      have hmS : MeasurableSet {p : ℝ × ℝ | v < p.2 ∨ v + g_min - vs (j + 1) < p.1} :=
        (measurable_snd measurableSet_Ioi).union (measurable_fst measurableSet_Ioi)
      rw [hind _ _ measurableSet_Ioc hmS, hB_slice j hjM,
        ENNReal.ofReal_mul (sub_nonneg.2 (hqB_anti j hjM))]
      exact mul_le_mul_right (hS_bin j hjM) _
  have hreal_le : qB M + ((P E).toReal - qB 0) * pb
        + ∑ j ∈ Finset.range M, (qB j - qB (j + 1)) * epStepQGen F_Y F_On g_min v (vs (j + 1))
      ≤ rhs := by
    have hsplit : ∀ (pE_v : ℝ) (q : ℕ → ℝ),
        q M + (pE_v - q 0) * pb
          + ∑ j ∈ Finset.range M, (q j - q (j + 1)) * epStepQGen F_Y F_On g_min v (vs (j + 1))
        = pE_v * pb + q M * (1 - pb)
          + ∑ j ∈ Finset.range M,
              (q j - q (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb) := by
      intro pE_v q
      have htel : ∑ j ∈ Finset.range M, (q j - q (j + 1)) = q 0 - q M := by
        have := Finset.sum_range_sub' q M; linarith
      have hsum : ∑ j ∈ Finset.range M,
            (q j - q (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb)
          = (∑ j ∈ Finset.range M, (q j - q (j + 1)) * epStepQGen F_Y F_On g_min v (vs (j + 1)))
            - (∑ j ∈ Finset.range M, (q j - q (j + 1))) * pb := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, htel]; ring
    rw [hsplit (P E).toReal qB]
    let c : ℕ → ℝ := fun j =>
      if j = 0 then 0
      else if j ≤ M then epStepQGen F_Y F_On g_min v (vs j) - pb
      else 1 - pb
    have hc_nn : ∀ j, 0 ≤ c j := fun j => by
      dsimp only [c]; split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 (epStepQGen_ge_FOn hFY_nn hFY_anti hFOn_le_FY hFOn_le1)
      · exact sub_nonneg.2 (hFOn_le1 v)
    have hc_mono : ∀ j < M, c (j + 1) ≤ c (j + 2) := fun j hj => by
      dsimp only [c]
      have h1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have h2 : j + 2 ≠ 0 := Nat.succ_ne_zero (j + 1)
      have h3 : j + 1 ≤ M := Nat.succ_le_of_lt hj
      simp only [h1, h2, h3, ↓reduceIte]
      split_ifs with h4
      · exact sub_le_sub_right (epStepQGen_mono hFY_le1 hFY_anti g_min v
          (hvs_mono (j + 1) (j + 2) (Nat.le_succ _) h4)) pb
      · exact sub_le_sub_right (epStepQGen_le_one hFY_le1 g_min v _) pb
    have hq_le_f_step : p_tot * pb + qB M * (1 - pb)
          + ∑ j ∈ Finset.range M,
              (qB j - qB (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb)
        ≤ p_tot * pb + f M * (1 - pb)
          + ∑ j ∈ Finset.range M,
              (f j - f (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb) := by
      cases M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hqB_le_f 0 le_rfl)
          (sub_nonneg.2 (hFOn_le1 v)))
      | succ m =>
        have hrew : ∀ q : ℕ → ℝ,
            q (m + 1) * (1 - pb)
              + ∑ j ∈ Finset.range (m + 1),
                  (q j - q (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb)
            = q (m + 1) * (1 - epStepQGen F_Y F_On g_min v (vs (m + 1)))
              + (q (m + 1) * c (m + 1)
                  + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)) := by
          intro q
          have hcm : c (m + 1) = epStepQGen F_Y F_On g_min v (vs (m + 1)) - pb := by
            dsimp only [c]; simp
          have hcsum : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = ∑ j ∈ Finset.range (m + 1),
                  (q j - q (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb) :=
            Finset.sum_congr rfl fun j hj => by
              have hle : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
              dsimp only [c]; simp [hle]
          rw [hcm, hcsum]; ring
        have habel : ∀ q : ℕ → ℝ,
            q (m + 1) * c (m + 1) + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1)) := by
          intro q
          have h1 : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = (∑ j ∈ Finset.range (m + 1), q j * c (j + 1))
                - ∑ j ∈ Finset.range (m + 1), q (j + 1) * c (j + 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ j ∈ Finset.range (m + 1), q j * c (j + 1)
              = q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * c (j + 2) := by
            rw [Finset.sum_range_succ', add_comm]
          have h3 : ∑ j ∈ Finset.range (m + 1), q (j + 1) * c (j + 1)
              = q (m + 1) * c (m + 1) + ∑ j ∈ Finset.range m, q (j + 1) * c (j + 1) := by
            rw [Finset.sum_range_succ, add_comm]
          have h4 : ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1))
              = (∑ j ∈ Finset.range m, q (j + 1) * c (j + 2))
                - ∑ j ∈ Finset.range m, q (j + 1) * c (j + 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hL := hrew qB; have hR := hrew f
        rw [habel qB] at hL; rw [habel f] at hR
        have hdiff_le : qB (m + 1) * (1 - epStepQGen F_Y F_On g_min v (vs (m + 1)))
              + (qB 0 * c 1 + ∑ j ∈ Finset.range m, qB (j + 1) * (c (j + 2) - c (j + 1)))
            ≤ f (m + 1) * (1 - epStepQGen F_Y F_On g_min v (vs (m + 1)))
              + (f 0 * c 1 + ∑ j ∈ Finset.range m, f (j + 1) * (c (j + 2) - c (j + 1))) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (hqB_le_f (m + 1) le_rfl)
            (sub_nonneg.2 (epStepQGen_le_one hFY_le1 g_min v _)))
            (add_le_add (mul_le_mul_of_nonneg_right (hqB_le_f 0 (Nat.zero_le _)) (hc_nn 1))
              (Finset.sum_le_sum fun j hj => ?_))
          have hjm : j < m := Finset.mem_range.1 hj
          exact mul_le_mul_of_nonneg_right (hqB_le_f (j + 1) (by omega))
            (sub_nonneg.2 (hc_mono j (by omega)))
        linarith
    have hpE_step : (P E).toReal * pb ≤ p_tot * pb :=
      mul_le_mul_of_nonneg_right hpE_le (hFOn_nn v)
    have hmax_step : p_tot * pb + f M * (1 - pb)
          + ∑ j ∈ Finset.range M,
              (f j - f (j + 1)) * (epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb)
        ≤ rhs := by
      rw [hrhs]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      have hq_nn : 0 ≤ epStepQGen F_Y F_On g_min v (vs (j + 1)) - pb :=
        sub_nonneg.2 (epStepQGen_ge_FOn hFY_nn hFY_anti hFOn_le_FY hFOn_le1)
      rw [max_eq_right hq_nn]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn
    linarith
  refine hmeas_u.trans ?_
  have h1_nn : 0 ≤ ((P E).toReal - qB 0) * pb :=
    mul_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono Set.inter_subset_left))) (hFOn_nn v)
  have h2_nn : ∀ j ∈ Finset.range M,
      0 ≤ (qB j - qB (j + 1)) * epStepQGen F_Y F_On g_min v (vs (j + 1)) := fun j hj =>
    mul_nonneg (sub_nonneg.2 (hqB_anti j (Finset.mem_range.1 hj)))
      ((hFOn_nn v).trans (epStepQGen_ge_FOn hFY_nn hFY_anti hFOn_le_FY hFOn_le1))
  rw [← ENNReal.ofReal_sum_of_nonneg h2_nn, ← ENNReal.ofReal_add (hqB_nn M) h1_nn,
    ← ENNReal.ofReal_add (add_nonneg (hqB_nn M) h1_nn) (Finset.sum_nonneg h2_nn)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Unified 1-step window-hit bound `epStepSumGen` bounding `P(E ∩ {thr < B + Y})` for ANY
`thr ≥ 0`, handling BOTH `h = 0` (`epStepHitZeroP`) AND `h > 0` (`thr = max h (vs r)`). -/
def epStepSumGen (M : ℕ) (vs : ℕ → ℝ) (F_Y : ℝ → ℝ) (p_tot : ℝ) (f : ℕ → ℝ) (thr : ℝ) : ℝ :=
  let pb := F_Y thr
  min p_tot (p_tot * pb + f M * (1 - pb)
    + ∑ j ∈ Finset.range M, max 0 (f j - f (j + 1))
        * max 0 ((if thr < vs (j + 1) then 1 else F_Y (thr - vs (j + 1))) - pb))

theorem epStepSumGen_nn {M : ℕ} {vs : ℕ → ℝ} {F_Y : ℝ → ℝ} {p_tot : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p_tot) (hfM : 0 ≤ f M) (hFY_nn : ∀ u, 0 ≤ F_Y u) (hFY_le1 : ∀ u, F_Y u ≤ 1)
    (thr : ℝ) :
    0 ≤ epStepSumGen M vs F_Y p_tot f thr := by
  unfold epStepSumGen
  refine le_min hp0 (add_nonneg (add_nonneg (mul_nonneg hp0 (hFY_nn _))
    (mul_nonneg hfM (sub_nonneg.2 (hFY_le1 _))))
    (Finset.sum_nonneg fun j _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)))

theorem epStepSumGen_le_ptot {M : ℕ} {vs : ℕ → ℝ} {F_Y : ℝ → ℝ} {p_tot : ℝ} {f : ℕ → ℝ}
    (thr : ℝ) :
    epStepSumGen M vs F_Y p_tot f thr ≤ p_tot :=
  min_le_left _ _

/-- **Soundness of unified window-hit bound (`epStepSumGen_sound`):**
for `B, Y ≥ 0` a.e. with `(E, B) ⟂ᵢ Y`, `P {u < Y} ≤ ofReal (F_Y u)` (`F_Y` antitone in `[0, 1]`),
and `∀ j ≤ M, P (E ∩ {vs j < B}) ≤ ofReal (f j)`:
`P (E ∩ {thr < B + Y}) ≤ ofReal (epStepSumGen M vs F_Y p_tot f thr)` for ALL `thr ≥ 0`! -/
theorem epStepSumGen_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hEm : MeasurableSet E)
    {B Y : Ω → ℝ} (hBm : Measurable B) (_hYm : Measurable Y)
    (hind : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E ∩ B ⁻¹' S₁) ∩ Y ⁻¹' S₂) = P (E ∩ B ⁻¹' S₁) * P (Y ⁻¹' S₂))
    {F_Y : ℝ → ℝ} (hFY_nn : ∀ u, 0 ≤ F_Y u) (hFY_le1 : ∀ u, F_Y u ≤ 1) (hFY_anti : Antitone F_Y)
    (hY_tail : ∀ u ≥ 0, P {ω | u < Y ω} ≤ ENNReal.ofReal (F_Y u))
    {M : ℕ} {vs f : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {p_tot : ℝ} (hp0 : 0 ≤ p_tot) (hPE : P E ≤ ENNReal.ofReal p_tot)
    (hf_nn : ∀ j ≤ M, 0 ≤ f j)
    (hB_tail : ∀ j ≤ M, P (E ∩ {ω | vs j < B ω}) ≤ ENNReal.ofReal (f j))
    {thr : ℝ} (hthr : 0 ≤ thr) :
    P (E ∩ {ω | thr < B ω + Y ω}) ≤ ENNReal.ofReal (epStepSumGen M vs F_Y p_tot f thr) := by
  unfold epStepSumGen
  set pb := F_Y thr
  let qK : ℝ → ℝ := fun x_hi => if thr < x_hi then 1 else F_Y (thr - x_hi)
  have hqK_le1 : ∀ x, qK x ≤ 1 := fun x => by dsimp only [qK]; split_ifs; exact le_rfl; exact hFY_le1 _
  have hqK_ge : ∀ x, 0 ≤ x → pb ≤ qK x := fun x hx => by
    dsimp only [qK]; split_ifs; exact hFY_le1 _; exact hFY_anti (by linarith)
  have hqK_mono : Monotone qK := fun x₁ x₂ hx => by
    dsimp only [qK]; split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · exact hFY_le1 _
    · exact hFY_anti (by linarith)
  set rhs := p_tot * pb + f M * (1 - pb)
    + ∑ j ∈ Finset.range M, max 0 (f j - f (j + 1)) * max 0 (qK (vs (j + 1)) - pb) with hrhs
  rcases le_total p_tot rhs with hmin | hmin
  · rw [min_eq_left hmin]; exact (measure_mono Set.inter_subset_left).trans hPE
  rw [min_eq_right hmin]
  let qB : ℕ → ℝ := fun j => (P (E ∩ {ω | vs j < B ω})).toReal
  have hqB_nn : ∀ j, 0 ≤ qB j := fun _ => ENNReal.toReal_nonneg
  have hqB_le_f : ∀ j ≤ M, qB j ≤ f j := fun j hj =>
    ENNReal.toReal_le_of_le_ofReal (hf_nn j hj) (hB_tail j hj)
  have hqB_ofReal : ∀ j, ENNReal.ofReal (qB j) = P (E ∩ {ω | vs j < B ω}) := fun j =>
    ENNReal.ofReal_toReal (measure_ne_top P _)
  have hqB_anti : ∀ j < M, qB (j + 1) ≤ qB j := fun j hj =>
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩)
  have hpE_ofReal : ENNReal.ofReal (P E).toReal = P E := ENNReal.ofReal_toReal (measure_ne_top P _)
  have hpE_le : (P E).toReal ≤ p_tot := ENNReal.toReal_le_of_le_ofReal hp0 hPE
  have hB0_eq : P (E ∩ B ⁻¹' Set.Iic 0) = ENNReal.ofReal ((P E).toReal - qB 0) := by
    have hsub : E ∩ {ω | vs 0 < B ω} ⊆ E := Set.inter_subset_left
    have hdiff : E ∩ B ⁻¹' Set.Iic 0 = E \ (E ∩ {ω | vs 0 < B ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_sdiff,
        Set.mem_ofPred_eq, hvs0, not_and, not_lt]
      exact ⟨fun ⟨hE, h0⟩ => ⟨hE, fun _ => h0⟩, fun ⟨hE, h0⟩ => ⟨hE, h0 hE⟩⟩
    have hm1 : MeasurableSet (E ∩ {ω | vs 0 < B ω}) := hEm.inter (hBm measurableSet_Ioi)
    rw [hdiff, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ENNReal.ofReal_sub _ (hqB_nn 0), hpE_ofReal, hqB_ofReal 0]
  have hB_slice : ∀ j < M, P (E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1)))
      = ENNReal.ofReal (qB j - qB (j + 1)) := fun j hj => by
    have hsub : E ∩ {ω | vs (j + 1) < B ω} ⊆ E ∩ {ω | vs j < B ω} := fun ω ⟨hE, hgt⟩ =>
      ⟨hE, lt_of_le_of_lt (hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)) hgt⟩
    have hdiff : E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1))
        = (E ∩ {ω | vs j < B ω}) \ (E ∩ {ω | vs (j + 1) < B ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff,
        Set.mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨hE, h1, h2⟩ => ⟨⟨hE, h1⟩, fun _ => h2⟩, fun ⟨⟨hE, h1⟩, h2⟩ => ⟨hE, h1, h2 hE⟩⟩
    have hm1 : MeasurableSet (E ∩ {ω | vs (j + 1) < B ω}) := hEm.inter (hBm measurableSet_Ioi)
    rw [hdiff, measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top P _),
      ← hqB_ofReal j, ← hqB_ofReal (j + 1), ENNReal.ofReal_sub _ (hqB_nn (j + 1))]
  have hcov : E ∩ {ω | thr < B ω + Y ω}
      ⊆ ((E ∩ B ⁻¹' Set.Ioi (vs M)) ∩ Y ⁻¹' Set.univ)
        ∪ ((E ∩ B ⁻¹' Set.Iic 0) ∩ Y ⁻¹' Set.Ioi thr)
        ∪ ⋃ j ∈ Finset.range M,
            ((E ∩ B ⁻¹' Set.Ioc (vs j) (vs (j + 1)))
              ∩ Y ⁻¹' Set.Ioi (thr - vs (j + 1))) := by
    intro ω ⟨hE, hgt⟩
    change thr < B ω + Y ω at hgt
    by_cases hhi : vs M < B ω
    · exact Or.inl (Or.inl ⟨⟨hE, hhi⟩, trivial⟩)
    · by_cases h0 : B ω ≤ 0
      · exact Or.inl (Or.inr ⟨⟨hE, h0⟩, by change thr < Y ω; linarith⟩)
      · push Not at hhi h0
        right
        have hbin : ∀ m ≤ M, vs 0 < B ω → B ω ≤ vs m →
            ∃ j < m, vs j < B ω ∧ B ω ≤ vs (j + 1) := by
          intro m
          induction m with
          | zero => intro _ h1 h2; linarith
          | succ k ih =>
            intro hk h1 h2
            by_cases h : vs k < B ω
            · exact ⟨k, Nat.lt_succ_self k, h, h2⟩
            · obtain ⟨j, hj, hlo, hhi'⟩ := ih (Nat.le_of_succ_le hk) h1 (not_lt.1 h)
              exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi'⟩
        obtain ⟨j, hj, hlo, hhi'⟩ := hbin M le_rfl (by rw [hvs0]; exact h0) hhi
        exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, ⟨hE, hlo, hhi'⟩,
          by change thr - vs (j + 1) < Y ω; linarith⟩
  have hS_bin : ∀ j < M, P (Y ⁻¹' Set.Ioi (thr - vs (j + 1))) ≤ ENNReal.ofReal (qK (vs (j + 1))) := by
    intro j _
    dsimp only [qK]
    split_ifs with hlt
    · rw [ENNReal.ofReal_one]; exact prob_le_one
    · exact hY_tail (thr - vs (j + 1)) (by linarith)
  have hmeas_u : P (E ∩ {ω | thr < B ω + Y ω})
      ≤ ENNReal.ofReal (qB M)
        + ENNReal.ofReal (((P E).toReal - qB 0) * pb)
        + ∑ j ∈ Finset.range M, ENNReal.ofReal ((qB j - qB (j + 1)) * qK (vs (j + 1))) := by
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [Set.preimage_univ, Set.inter_univ]; exact le_of_eq (hqB_ofReal M).symm
    · rw [hind _ _ measurableSet_Iic measurableSet_Ioi, hB0_eq,
        ENNReal.ofReal_mul (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top P _)
          (measure_mono Set.inter_subset_left)))]
      exact mul_le_mul_right (hY_tail thr hthr) _
    · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjM : j < M := Finset.mem_range.1 hj
      rw [hind _ _ measurableSet_Ioc measurableSet_Ioi, hB_slice j hjM,
        ENNReal.ofReal_mul (sub_nonneg.2 (hqB_anti j hjM))]
      exact mul_le_mul_right (hS_bin j hjM) _
  have hvs_nn : ∀ j ≤ M, 0 ≤ vs j := fun j hj => hvs0 ▸ hvs_mono 0 j (Nat.zero_le j) hj
  have hreal_le : qB M + ((P E).toReal - qB 0) * pb
        + ∑ j ∈ Finset.range M, (qB j - qB (j + 1)) * qK (vs (j + 1))
      ≤ rhs := by
    have hsplit : ∀ (pE_v : ℝ) (q : ℕ → ℝ),
        q M + (pE_v - q 0) * pb + ∑ j ∈ Finset.range M, (q j - q (j + 1)) * qK (vs (j + 1))
        = pE_v * pb + q M * (1 - pb)
          + ∑ j ∈ Finset.range M, (q j - q (j + 1)) * (qK (vs (j + 1)) - pb) := by
      intro pE_v q
      have htel : ∑ j ∈ Finset.range M, (q j - q (j + 1)) = q 0 - q M := by
        have := Finset.sum_range_sub' q M; linarith
      have hsum : ∑ j ∈ Finset.range M, (q j - q (j + 1)) * (qK (vs (j + 1)) - pb)
          = (∑ j ∈ Finset.range M, (q j - q (j + 1)) * qK (vs (j + 1)))
            - (∑ j ∈ Finset.range M, (q j - q (j + 1))) * pb := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, htel]; ring
    rw [hsplit (P E).toReal qB]
    let c : ℕ → ℝ := fun j =>
      if j = 0 then 0 else if j ≤ M then qK (vs j) - pb else 1 - pb
    have hc_nn : ∀ j, 0 ≤ c j := fun j => by
      dsimp only [c]; split_ifs with h0 hle
      · exact le_rfl
      · exact sub_nonneg.2 (hqK_ge _ (hvs_nn j hle))
      · exact sub_nonneg.2 (hFY_le1 thr)
    have hc_mono : ∀ j < M, c (j + 1) ≤ c (j + 2) := fun j hj => by
      dsimp only [c]
      have h1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have h2 : j + 2 ≠ 0 := Nat.succ_ne_zero (j + 1)
      have h3 : j + 1 ≤ M := Nat.succ_le_of_lt hj
      simp only [h1, h2, h3, ↓reduceIte]
      split_ifs with h4
      · exact sub_le_sub_right (hqK_mono (hvs_mono (j + 1) (j + 2) (Nat.le_succ _) h4)) pb
      · exact sub_le_sub_right (hqK_le1 _) pb
    have hq_le_f_step : p_tot * pb + qB M * (1 - pb)
          + ∑ j ∈ Finset.range M, (qB j - qB (j + 1)) * (qK (vs (j + 1)) - pb)
        ≤ p_tot * pb + f M * (1 - pb)
          + ∑ j ∈ Finset.range M, (f j - f (j + 1)) * (qK (vs (j + 1)) - pb) := by
      cases M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hqB_le_f 0 le_rfl)
          (sub_nonneg.2 (hFY_le1 thr)))
      | succ m =>
        have hrew : ∀ q : ℕ → ℝ,
            q (m + 1) * (1 - pb)
              + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * (qK (vs (j + 1)) - pb)
            = q (m + 1) * (1 - qK (vs (m + 1)))
              + (q (m + 1) * c (m + 1)
                  + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)) := by
          intro q
          have hcm : c (m + 1) = qK (vs (m + 1)) - pb := by dsimp only [c]; simp
          have hcsum : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * (qK (vs (j + 1)) - pb) :=
            Finset.sum_congr rfl fun j hj => by
              have hle : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
              dsimp only [c]; simp [hle]
          rw [hcm, hcsum]; ring
        have habel : ∀ q : ℕ → ℝ,
            q (m + 1) * c (m + 1) + ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1)) := by
          intro q
          have h1 : ∑ j ∈ Finset.range (m + 1), (q j - q (j + 1)) * c (j + 1)
              = (∑ j ∈ Finset.range (m + 1), q j * c (j + 1))
                - ∑ j ∈ Finset.range (m + 1), q (j + 1) * c (j + 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ j ∈ Finset.range (m + 1), q j * c (j + 1)
              = q 0 * c 1 + ∑ j ∈ Finset.range m, q (j + 1) * c (j + 2) := by
            rw [Finset.sum_range_succ', add_comm]
          have h3 : ∑ j ∈ Finset.range (m + 1), q (j + 1) * c (j + 1)
              = q (m + 1) * c (m + 1) + ∑ j ∈ Finset.range m, q (j + 1) * c (j + 1) := by
            rw [Finset.sum_range_succ, add_comm]
          have h4 : ∑ j ∈ Finset.range m, q (j + 1) * (c (j + 2) - c (j + 1))
              = (∑ j ∈ Finset.range m, q (j + 1) * c (j + 2))
                - ∑ j ∈ Finset.range m, q (j + 1) * c (j + 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hL := hrew qB; have hR := hrew f
        rw [habel qB] at hL; rw [habel f] at hR
        have hdiff_le : qB (m + 1) * (1 - qK (vs (m + 1)))
              + (qB 0 * c 1 + ∑ j ∈ Finset.range m, qB (j + 1) * (c (j + 2) - c (j + 1)))
            ≤ f (m + 1) * (1 - qK (vs (m + 1)))
              + (f 0 * c 1 + ∑ j ∈ Finset.range m, f (j + 1) * (c (j + 2) - c (j + 1))) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (hqB_le_f (m + 1) le_rfl)
            (sub_nonneg.2 (hqK_le1 _)))
            (add_le_add (mul_le_mul_of_nonneg_right (hqB_le_f 0 (Nat.zero_le _)) (hc_nn 1))
              (Finset.sum_le_sum fun j hj => ?_))
          have hjm : j < m := Finset.mem_range.1 hj
          exact mul_le_mul_of_nonneg_right (hqB_le_f (j + 1) (by omega))
            (sub_nonneg.2 (hc_mono j (by omega)))
        linarith
    have hpE_step : (P E).toReal * pb ≤ p_tot * pb :=
      mul_le_mul_of_nonneg_right hpE_le (hFY_nn thr)
    have hmax_step : p_tot * pb + f M * (1 - pb)
          + ∑ j ∈ Finset.range M, (f j - f (j + 1)) * (qK (vs (j + 1)) - pb)
        ≤ rhs := by
      rw [hrhs]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
      have hq_nn : 0 ≤ qK (vs (j + 1)) - pb :=
        sub_nonneg.2 (hqK_ge _ (hvs_nn (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hj))))
      rw [max_eq_right hq_nn]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn
    linarith
  refine hmeas_u.trans ?_
  have h1_nn : 0 ≤ ((P E).toReal - qB 0) * pb :=
    mul_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono Set.inter_subset_left))) (hFY_nn thr)
  have h2_nn : ∀ j ∈ Finset.range M, 0 ≤ (qB j - qB (j + 1)) * qK (vs (j + 1)) := fun j hj =>
    mul_nonneg (sub_nonneg.2 (hqB_anti j (Finset.mem_range.1 hj)))
      ((hFY_nn thr).trans (hqK_ge _ (hvs_nn (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))))
  rw [← ENNReal.ofReal_sum_of_nonneg h2_nn, ← ENNReal.ofReal_add (hqB_nn M) h1_nn,
    ← ENNReal.ofReal_add (add_nonneg (hqB_nn M) h1_nn) (Finset.sum_nonneg h2_nn)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Past/future independence for any `EpisodeProcess` at a cut `cut : Time`:
any family of `backlogM` values at times `ts i ≤ cut` and past increments `X (b j) - X (a j)`
(`a j ≤ b j ≤ cut`) is independent of `(X (cut + g) - X cut, backlogOn X cut g)` for `g ≥ 0`. -/
theorem indepFun_ep_past_future {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess rate μ X P)
    {cut g : ℝ} (hg : 0 ≤ g) {n m : ℕ}
    (ts : Fin n → Time) (hts : ∀ i, ts i ≤ cut)
    (a_s b_s : Fin m → Time) (habs : ∀ j, a_s j ≤ b_s j ∧ b_s j ≤ cut) :
    IndepFun
      (fun ω => (fun i : Fin n => backlogM (X ω) (ts i),
                 fun j : Fin m => X ω (b_s j) - X ω (a_s j)))
      (fun ω => (X ω (cut + g) - X ω cut, backlogOn (X ω) cut g)) P := by
  let ι₁ := (Fin n × {q : ℚ // 0 ≤ q}) ⊕ Fin m
  let a₁ : ι₁ → Time
    | Sum.inl (i, q) => ts i - (q.1 : ℝ)
    | Sum.inr j => a_s j
  let b₁ : ι₁ → Time
    | Sum.inl (i, _) => ts i
    | Sum.inr j => b_s j
  have h₁ : ∀ p : ι₁, a₁ p ≤ b₁ p ∧ b₁ p ≤ cut := by
    rintro (⟨i, q⟩ | j)
    · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
      exact ⟨by dsimp only [a₁, b₁]; linarith, hts i⟩
    · exact habs j
  let ι₂ := Unit ⊕ {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g}
  let a₂ : ι₂ → Time
    | Sum.inl () => cut
    | Sum.inr q => cut + g - (q.1 : ℝ)
  let b₂ : ι₂ → Time
    | Sum.inl () => cut + g
    | Sum.inr _ => cut + g
  have h₂ : ∀ p : ι₂, cut ≤ a₂ p ∧ a₂ p ≤ b₂ p := by
    rintro (⟨⟩ | q)
    · exact ⟨le_rfl, by dsimp only [a₂, b₂]; linarith⟩
    · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
      exact ⟨by dsimp only [a₂]; linarith [q.2.2], by dsimp only [a₂, b₂]; linarith⟩
  have hind := indepFun_past_future_increments hX cut a₁ b₁ a₂ b₂ h₁ h₂
  let φ₁ : (ι₁ → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) := fun f =>
    (fun i => ⨆ q : {q : ℚ // 0 ≤ q}, f (Sum.inl (i, q)) - (q.1 : ℝ),
     fun j => f (Sum.inr j))
  let φ₂ : (ι₂ → ℝ) → ℝ × ℝ := fun f =>
    (f (Sum.inl ()), ⨆ q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g}, f (Sum.inr q) - (q.1 : ℝ))
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_iff.2 fun i => Measurable.iSup fun q =>
      (measurable_pi_apply (Sum.inl (i, q))).sub_const _).prodMk
      (measurable_pi_iff.2 fun j => measurable_pi_apply (Sum.inr j))
  have hφ₂ : Measurable φ₂ :=
    (measurable_pi_apply (Sum.inl ())).prodMk
      (Measurable.iSup fun q => (measurable_pi_apply (Sum.inr q)).sub_const _)
  have hcomp := hind.comp hφ₁ hφ₂
  have heq₁ : (fun ω => (fun i => backlogM (X ω) (ts i), fun j => X ω (b_s j) - X ω (a_s j)))
      = (φ₁ ∘ fun ω p => X ω (b₁ p) - X ω (a₁ p)) := by
    funext ω; ext i
    · dsimp only [Function.comp, φ₁, a₁, b₁]
      rw [backlogM_eq_iSup (hX.rightContinuous ω)]
    · rfl
  have heq₂ : (fun ω => (X ω (cut + g) - X ω cut, backlogOn (X ω) cut g))
      = (φ₂ ∘ fun ω p => X ω (b₂ p) - X ω (a₂ p)) := by
    funext ω; ext
    · rfl
    · dsimp only [Function.comp, φ₂, a₂, b₂]
      rw [backlogOn_eq_iSup (hX.rightContinuous ω)]
  rwa [heq₁, heq₂]

/-- Multi-checkpoint renewal DP state update for a single checkpoint `(w_max, g_min, g_max, h)`:
propagates `(p_tot, f)` across gap `[g_min, g_max]` (using `epStepGapGen`) and then across window
of width `≤ w_max` with threshold `h` (using `epStepSumGen`). -/
def epChainStep (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ)
    (st : ℝ × (ℕ → ℝ)) (w_max g_min g_max h : ℝ) : ℝ × (ℕ → ℝ) :=
  let F_gap := fun u => twoPhasePoisTail e g_max u N_ab kmax
  let F_on := fun u => min (F_gap u) (e.longer (fun z => Real.exp (-z)) u)
  let f_g := fun r => epStepGapGen M vs F_gap F_on g_min st.1 st.2 r
  let F_win := fun u => twoPhasePoisTail e w_max u N_ab kmax
  let F_won := fun u => min (F_win u) (e.longer (fun z => Real.exp (-z)) u)
  let p_next := epStepSumGen M vs F_win st.1 f_g h
  let f_next := fun r => min p_next
    (min (epStepGapGen M vs F_win F_won w_max st.1 f_g r)
      (epStepSumGen M vs F_win st.1 f_g (max h (vs r))))
  (p_next, f_next)

/-- Inductive multi-checkpoint renewal DP bound `epChainProb` on a list of checkpoints
`[(w_0, 0, 0, h_0), (w_1, g_min_1, g_max_1, h_1), ...]`. -/
def epChainState (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ) :
    List (ℝ × ℝ × ℝ × ℝ) → ℝ × (ℕ → ℝ)
  | [] => (1, fun r => min 1 (e.longer (fun z => Real.exp (-z)) (vs r)))
  | (w_max, g_min, g_max, h) :: rest =>
      let prev := epChainState e M N_ab kmax vs rest
      epChainStep e M N_ab kmax vs prev w_max g_min g_max h

/-- Note: `epChainState` processes checkpoints in reverse list order (head = latest checkpoint),
so `epChainProb` reverses the chronological list before calling `epChainState`. -/
def epChainProb (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ)
    (cps : List (ℝ × ℝ × ℝ × ℝ)) : ℝ :=
  (epChainState e M N_ab kmax vs cps.reverse).1

/-- Pointwise state invariant for `epChainState` on a chronological chain of `k` checkpoints
`(a i, b i, h i)` (`a i ≤ b i`, `b i ≤ a (i+1)`). -/
theorem epChainProb_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : Measurable X)
    {M N_ab kmax : ℕ} (hN : 1 ≤ N_ab) {vs : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {k : ℕ} (a b h w_max g_min g_max : Fin k → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hw_eq : ∀ i, b i - a i = w_max i)
    (hg_lo : ∀ (i : ℕ) (hi : i + 1 < k), g_min ⟨i + 1, hi⟩ ≤ a ⟨i + 1, hi⟩ - b ⟨i, by omega⟩)
    (hg_hi : ∀ (i : ℕ) (hi : i + 1 < k), a ⟨i + 1, hi⟩ - b ⟨i, by omega⟩ ≤ g_max ⟨i + 1, hi⟩)
    (hg0 : ∀ i, 0 ≤ g_min i)
    (hh0 : ∀ i, 0 ≤ h i)
    (hfirst_g : ∀ h0 : 0 < k, g_min ⟨0, h0⟩ = 0 ∧ g_max ⟨0, h0⟩ = 0) :
    let cps := List.ofFn fun i : Fin k => (w_max i, g_min i, g_max i, h i)
    P {ω | ∀ i : Fin k, ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
      ≤ ENNReal.ofReal (epChainProb e M N_ab kmax vs cps) := by
  have _ := hX.prob
  have hEexp : ∀ z, 0 ≤ z → Real.exp (-z) ≤ Real.exp (-z) := fun _ _ => le_rfl
  have htame_ae : ∀ᵐ ω ∂P, GenerativeWorld.Tame (X ω) :=
    ae_tame_of_subExp hX hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)
  have hlonger_nn_all : ∀ u : ℝ, 0 ≤ e.longer (fun z => Real.exp (-z)) u := fun u => by
    unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
    have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg
    have h3 := hv.one_sub_weight_nonneg; have h4 := hv.rate₁_pos
    have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg; have h7 := hv.ratio_lt_one
    positivity
  -- Prove the stronger inductive state invariant for every prefix `m ≤ k`!
  have hpref : ∀ m (hm : m ≤ k),
      let cps_m := (List.ofFn fun i : Fin m =>
        (w_max ⟨i.1, lt_of_lt_of_le i.2 hm⟩, g_min ⟨i.1, lt_of_lt_of_le i.2 hm⟩,
         g_max ⟨i.1, lt_of_lt_of_le i.2 hm⟩, h ⟨i.1, lt_of_lt_of_le i.2 hm⟩)).reverse
      let st := epChainState e M N_ab kmax vs cps_m
      let E_m : Set Ω := {ω | ∀ i : Fin m,
        h ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 hm⟩)
            + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 hm⟩) - X ω (a ⟨i.1, lt_of_lt_of_le i.2 hm⟩))}
      0 ≤ st.1
      ∧ (∀ r ≤ M, 0 ≤ st.2 r)
      ∧ P E_m ≤ ENNReal.ofReal st.1
      ∧ ∀ (hm_pos : 0 < m), ∀ r ≤ M,
          P (E_m ∩ {ω | vs r < backlogM (X ω) (b ⟨m - 1, by omega⟩)})
            ≤ ENNReal.ofReal (st.2 r) := by
    intro m
    induction m with
    | zero =>
      intro hm cps_m st E_m
      have hst : st = (1, fun r => min 1 (e.longer (fun z => Real.exp (-z)) (vs r))) := rfl
      rw [hst]
      refine ⟨zero_le_one, fun r _ => le_min zero_le_one (hlonger_nn_all (vs r)),
        by rw [ENNReal.ofReal_one]; exact prob_le_one, fun h0 => absurd h0 (lt_irrefl 0)⟩
    | succ m ih =>
      intro hm cps_m st E_m
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hlt_m : m < k := hm
      obtain ⟨hp_nn, hf_nn, hPE_prev, hB_prev⟩ := ih hm_le
      let cps_prev := (List.ofFn fun i : Fin m =>
        (w_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, g_min ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩,
         g_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)).reverse
      have hcps_eq : cps_m = (w_max ⟨m, hlt_m⟩, g_min ⟨m, hlt_m⟩, g_max ⟨m, hlt_m⟩, h ⟨m, hlt_m⟩)
          :: cps_prev := by
        dsimp only [cps_m, cps_prev]
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        rfl
      let prev := epChainState e M N_ab kmax vs cps_prev
      have hst_eq : st = epChainStep e M N_ab kmax vs prev
          (w_max ⟨m, hlt_m⟩) (g_min ⟨m, hlt_m⟩) (g_max ⟨m, hlt_m⟩) (h ⟨m, hlt_m⟩) := by
        dsimp only [st, prev]; rw [hcps_eq]; rfl
      let E_prev : Set Ω := {ω | ∀ i : Fin m,
        h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
          < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
            + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩) - X ω (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩))}
      have hE_prev_m : MeasurableSet E_prev := by
        have heq : E_prev = ⋂ i : Fin m, {ω | h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
            < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
              + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
                - X ω (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩))} := by ext ω; simp [E_prev]
        rw [heq]
        exact MeasurableSet.iInter fun i =>
          measurableSet_Ioi.preimage ((measurable_backlogM_comp hXm measurable_const).add
            (((measurable_pi_apply _).comp hXm).sub ((measurable_pi_apply _).comp hXm)))
      set wm := w_max ⟨m, hlt_m⟩
      set gmin := g_min ⟨m, hlt_m⟩
      set gmax := g_max ⟨m, hlt_m⟩
      set hm_thr := h ⟨m, hlt_m⟩
      set am := a ⟨m, hlt_m⟩
      set bm := b ⟨m, hlt_m⟩
      have hw_act : 0 ≤ bm - am := sub_nonneg.2 (hab ⟨m, hlt_m⟩)
      have hwm_nn : 0 ≤ wm := hw_act.trans (hw_eq ⟨m, hlt_m⟩).le
      let F_gap := fun u => twoPhasePoisTail e gmax u N_ab kmax
      let F_on := fun u => min (F_gap u) (e.longer (fun z => Real.exp (-z)) u)
      let f_g := fun r => epStepGapGen M vs F_gap F_on gmin prev.1 prev.2 r
      let F_win := fun u => twoPhasePoisTail e wm u N_ab kmax
      have hFwin_nn : ∀ u, 0 ≤ F_win u := fun _ => twoPhasePoisTail_nonneg hv N_ab kmax
      have hFwin_le1 : ∀ u, F_win u ≤ 1 := fun _ => twoPhasePoisTail_le_one e wm _ N_ab kmax
      have hFwin_anti : Antitone F_win := twoPhasePoisTail_antitone hv N_ab kmax hN
      have hfg_nn : ∀ r ≤ M, 0 ≤ f_g r := fun r _ =>
        epStepGapGen_nn hp_nn (hf_nn M le_rfl)
          (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn_all u))
          (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e gmax _ N_ab kmax)) r
      -- Step A: Show `∀ r ≤ M, P (E_prev ∩ {vs r < backlogM X am}) ≤ ofReal (f_g r)`!
      have hB_at_am : ∀ r ≤ M, P (E_prev ∩ {ω | vs r < backlogM (X ω) am})
          ≤ ENNReal.ofReal (f_g r) := by
        intro r hr
        cases m with
        | zero =>
          -- `m = 0`: `E_prev = univ`, `prev = (1, min 1 (e.longer (vs ·)))`, `gmin = gmax = 0`!
          have ⟨hgmin0, hgmax0⟩ := hfirst_g hlt_m
          have hE0 : E_prev = Set.univ := by ext ω; simp [E_prev]
          have hprev_eq : prev = (1, fun j => min 1 (e.longer (fun z => Real.exp (-z)) (vs j))) := rfl
          have hFg_eq : ∀ u ≥ 0, F_gap u = 0 := fun u hu => by
            dsimp only [F_gap, gmax]; rw [hgmax0]; unfold twoPhasePoisTail; simp [not_lt.2 hu]
          have hpb0 : F_on (vs r) = 0 := by
            have hvr0 : 0 ≤ vs r := hvs0 ▸ hvs_mono 0 r (Nat.zero_le r) hr
            dsimp only [F_on]; rw [hFg_eq (vs r) hvr0]
            exact min_eq_left (hlonger_nn_all (vs r))
          -- Direct stationary bound `P {vs r < backlogM X am} ≤ min 1 (e.longer (vs r))`
          -- and show `prev.2 r ≤ f_g r`!
          have hstat : P (E_prev ∩ {ω | vs r < backlogM (X ω) am})
              ≤ ENNReal.ofReal (prev.2 r) := by
            rw [hE0, Set.univ_inter, hprev_eq]; dsimp only
            rcases le_total 1 (e.longer (fun z => Real.exp (-z)) (vs r)) with hm1 | hm1
            · rw [min_eq_left hm1, ENNReal.ofReal_one]; exact prob_le_one
            · rw [min_eq_right hm1]
              exact hv.measure_gt_le hEexp hX am (hvs0 ▸ hvs_mono 0 r (Nat.zero_le r) hr)
          refine hstat.trans (ENNReal.ofReal_le_ofReal ?_)
          -- Since `gmin = 0, pb = 0`, `epStepGapGen` evaluates to `≥ prev.2 r`!
          dsimp only [f_g]; unfold epStepGapGen; dsimp only
          rw [hpb0, mul_zero, zero_add, sub_zero, mul_one, hprev_eq]; dsimp only
          refine le_min (min_le_left _ _) ?_
          set ff := fun j => min 1 (e.longer (fun z => Real.exp (-z)) (vs j))
          have hge_tail : ff r ≤ ff M + ∑ j ∈ Finset.Ico r M, (ff j - ff (j + 1)) := by
            have h1 := Finset.sum_range_sub' ff M
            have h2 := Finset.sum_range_sub' ff r
            have h3 := Finset.sum_range_add_sum_Ico (fun j => ff j - ff (j + 1)) hr
            linarith
          have hsub_sum : ∑ j ∈ Finset.Ico r M, (ff j - ff (j + 1))
              ≤ ∑ j ∈ Finset.range M, max 0 (ff j - ff (j + 1))
                  * max 0 (epStepQGen F_gap F_on gmin (vs r) (vs (j + 1)) - 0) := by
            have hanti_ff : ∀ j < M, ff (j + 1) ≤ ff j := fun j hj => by
              refine min_le_min le_rfl ?_
              unfold TwoPhaseEpisodes.longer; dsimp only
              have hle := hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)
              have h1 := Real.exp_le_exp.2 (show -(e.rate₁ * vs (j + 1)) ≤ -(e.rate₁ * vs j) by
                nlinarith [hv.rate₁_pos])
              have h2 := Real.exp_le_exp.2 (show -(e.rate₂ * vs (j + 1)) ≤ -(e.rate₂ * vs j) by
                nlinarith [hv.rate₂_pos])
              have h3 := Real.exp_le_exp.2 (show -(e.tilt * vs (j + 1)) ≤ -(e.tilt * vs j) by
                nlinarith [hv.tilt_pos])
              have h4 := hv.rate_nonneg; have h5 := hv.weight_nonneg
              have h6 := hv.one_sub_weight_nonneg; have h7 := hv.rate₁_pos
              have h8 := hv.rate₂_pos; have h9 := hv.ratio_nonneg; have h10 := hv.ratio_lt_one
              have h11 := hv.load_nonneg
              have hd1 : 0 ≤ e.weight / e.rate₁ := div_nonneg h5 h7.le
              have hd2 : 0 ≤ (1 - e.weight) / e.rate₂ := div_nonneg h6 h8.le
              have hd3 : 0 ≤ e.load / (1 - e.ratio) * e.ratio :=
                mul_nonneg (div_nonneg h11 (sub_pos.2 h10).le) h9
              exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left h1 hd1) (mul_le_mul_of_nonneg_left h2 hd2)) h4)
                (mul_le_mul_of_nonneg_left h3 hd3)
            have hIco_sub : Finset.Ico r M ⊆ Finset.range M := fun j hj =>
              Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
            refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
              hIco_sub fun j _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _))
            have hjr : r ≤ j := (Finset.mem_Ico.1 hj).1
            have hjM : j < M := (Finset.mem_Ico.1 hj).2
            have hdiff_nn : 0 ≤ ff j - ff (j + 1) := sub_nonneg.2 (hanti_ff j hjM)
            rw [max_eq_right hdiff_nn, sub_zero]
            by_cases hlt : vs r < vs (j + 1)
            · have hq1 : epStepQGen F_gap F_on gmin (vs r) (vs (j + 1)) = 1 := by
                simp only [epStepQGen, gmin, hgmin0, add_zero, hlt, ↓reduceIte]
              rw [hq1, max_eq_right zero_le_one, mul_one]
            · -- `vs (j + 1) = vs r`, so `ff j - ff (j+1) = 0`!
              have hle1 : vs r ≤ vs j := hvs_mono r j hjr hjM.le
              have hle2 : vs j ≤ vs (j + 1) := hvs_mono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hjM)
              have heq_v : vs j = vs (j + 1) := le_antisymm hle2 (le_trans (not_lt.1 hlt) hle1)
              have h0 : ff j - ff (j + 1) = 0 := by dsimp only [ff]; rw [heq_v, sub_self]
              rw [h0, zero_mul]
          linarith
        | succ m' =>
          -- `m = m' + 1 ≥ 1`: apply `epStepGapGen_sound` across gap `[b m', a (m' + 1)]`!
          set b_prev := b ⟨m', by omega⟩
          set g_act := am - b_prev
          have hg_lo' : gmin ≤ g_act := hg_lo m' hlt_m
          have hg_hi' : g_act ≤ gmax := hg_hi m' hlt_m
          have hg_nn : 0 ≤ g_act := (hg0 ⟨m' + 1, hlt_m⟩).trans hg_lo'
          have hadd_eq : b_prev + g_act = am := by dsimp only [g_act]; ring
          have hE_prev_le : ∀ i : Fin (m' + 1), b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ ≤ b_prev := by
            intro i
            have hb_mono : ∀ u v (hu : u < k) (hv' : v < k), u ≤ v → b ⟨u, hu⟩ ≤ b ⟨v, hv'⟩ := by
              intro u v hu hv' huv
              induction v with
              | zero =>
                have : u = 0 := by omega
                subst this; exact le_rfl
              | succ w ihw =>
                rcases huv.eq_or_lt with rfl | hlt'
                · exact le_rfl
                · have h1 := ihw (by omega) (Nat.le_of_lt_succ hlt')
                  have h2 := (hg0 ⟨w + 1, hv'⟩).trans (hg_lo w hv')
                  have h3 := hab ⟨w + 1, hv'⟩
                  linarith
            exact hb_mono i.1 m' _ _ (Nat.lt_succ_iff.1 i.2)
          have hind_gap : ∀ (S₁ : Set ℝ) (S₂ : Set (ℝ × ℝ)), MeasurableSet S₁ → MeasurableSet S₂ →
              P ((E_prev ∩ (fun ω => backlogM (X ω) b_prev) ⁻¹' S₁)
                  ∩ (fun ω => (X ω (b_prev + g_act) - X ω b_prev,
                      backlogOn (X ω) b_prev g_act)) ⁻¹' S₂)
                = P (E_prev ∩ (fun ω => backlogM (X ω) b_prev) ⁻¹' S₁)
                  * P ((fun ω => (X ω (b_prev + g_act) - X ω b_prev,
                      backlogOn (X ω) b_prev g_act)) ⁻¹' S₂) := by
            intro S₁ S₂ hS₁ hS₂
            let ts : Fin (m' + 2) → Time := fun i =>
              if hi : i.1 < m' + 1 then a ⟨i.1, by omega⟩ else b_prev
            let as' : Fin (m' + 1) → Time := fun i => a ⟨i.1, by omega⟩
            let bs' : Fin (m' + 1) → Time := fun i => b ⟨i.1, by omega⟩
            have hts : ∀ i, ts i ≤ b_prev := fun i => by
              dsimp only [ts]; split_ifs with hi
              · exact (hab ⟨i.1, by omega⟩).trans (hE_prev_le ⟨i.1, hi⟩)
              · exact le_rfl
            have habs' : ∀ i, as' i ≤ bs' i ∧ bs' i ≤ b_prev := fun i =>
              ⟨hab ⟨i.1, by omega⟩, hE_prev_le i⟩
            have hind_base := indepFun_ep_past_future hX hg_nn ts hts as' bs' habs'
            let T₁ : Set ((Fin (m' + 2) → ℝ) × (Fin (m' + 1) → ℝ)) :=
              {p | (∀ i : Fin (m' + 1), h ⟨i.1, by omega⟩ < p.1 ⟨i.1, by omega⟩ + p.2 i)
                ∧ p.1 ⟨m' + 1, by omega⟩ ∈ S₁}
            have hT₁m : MeasurableSet T₁ := by
              rw [show T₁ = (⋂ i : Fin (m' + 1),
                    (((fun p : (Fin (m' + 2) → ℝ) × (Fin (m' + 1) → ℝ) =>
                        p.1 ⟨i.1, by omega⟩ + p.2 i) ⁻¹' Set.Ioi (h ⟨i.1, by omega⟩))))
                  ∩ ((fun p : (Fin (m' + 2) → ℝ) × (Fin (m' + 1) → ℝ) =>
                        p.1 ⟨m' + 1, by omega⟩) ⁻¹' S₁) from by ext p; simp [T₁]]
              exact (MeasurableSet.iInter fun i : Fin (m' + 1) =>
                measurableSet_Ioi.preimage (((measurable_pi_apply (⟨i.1, by omega⟩ : Fin (m' + 2))).comp
                  measurable_fst).add ((measurable_pi_apply i).comp measurable_snd))).inter
                (((measurable_pi_apply (⟨m' + 1, by omega⟩ : Fin (m' + 2))).comp measurable_fst) hS₁)
            have hpre₁ : (fun ω => (fun i => backlogM (X ω) (ts i),
                  fun j => X ω (bs' j) - X ω (as' j))) ⁻¹' T₁
                = E_prev ∩ (fun ω => backlogM (X ω) b_prev) ⁻¹' S₁ := by
              ext ω; simp only [Set.mem_preimage, T₁, Set.mem_ofPred_eq, Set.mem_inter_iff,
                E_prev, ts, as', bs', Fin.isLt, ↓reduceDIte, lt_irrefl]
            rw [← hpre₁]
            exact hind_base.measure_inter_preimage_eq_mul T₁ S₂ hT₁m hS₂
          have hY_tail_gap : ∀ u ≥ 0,
              P {ω | u < X ω (b_prev + g_act) - X ω b_prev} ≤ ENNReal.ofReal (F_gap u) := by
            intro u _
            have hlaw := (hX.law b_prev (b_prev + g_act) (by linarith)).map_eq
            rw [show b_prev + g_act - b_prev = g_act by ring] at hlaw
            have hmap := Measure.map_apply (f := fun ω => X ω (b_prev + g_act) - X ω b_prev)
              (((measurable_pi_apply (b_prev + g_act)).comp hXm).sub
                ((measurable_pi_apply b_prev).comp hXm)) (measurableSet_Ioi (a := u)) (μ := P)
            have h1 : P {ω | u < X ω (b_prev + g_act) - X ω b_prev}
                = pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi u) := by
              change P ((fun ω => X ω (b_prev + g_act) - X ω b_prev) ⁻¹' Set.Ioi u) = _
              rw [← hmap, hlaw]
            rw [h1]
            have hmono_g : pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi u)
                ≤ pauseLaw (Real.toNNReal (e.rate * gmax)) e.law (Set.Ioi u) := by
              have hc_add : Real.toNNReal (e.rate * gmax)
                  = Real.toNNReal (e.rate * (gmax - g_act)) + Real.toNNReal (e.rate * g_act) := by
                ext; simp only [NNReal.coe_add,
                  Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg (hg_nn.trans hg_hi')),
                  Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hg_nn),
                  Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg (sub_nonneg.2 hg_hi'))]
                ring
              have := hv.subExp.prob
              have := (⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ
                (Real.toNNReal (e.rate * g_act)) e.law⟩ :
                IsProbabilityMeasure (pauseLaw _ e.law))
              have := (⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ
                (Real.toNNReal (e.rate * (gmax - g_act))) e.law⟩ :
                IsProbabilityMeasure (pauseLaw _ e.law))
              rw [hc_add, pauseLaw_add_eq_conv, conv_Ioi_eq_lintegral]
              have hnn_d : ∀ᵐ y ∂(pauseLaw (Real.toNNReal (e.rate * (gmax - g_act))) e.law),
                  0 ≤ y := by
                have hIio : e.law (Set.Iio 0) = 0 := by
                  have h1' := (expMeasure_subExp hv.rate₁_pos hv.tilt_pos hv.tilt_lt₁).nonneg
                  have h2' := (expMeasure_subExp hv.rate₂_pos hv.tilt_pos hv.tilt_lt₂).nonneg
                  simp [TwoPhaseEpisodes.law, h1', h2']
                rw [ae_iff]
                have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext x; simp
                rw [hset]; unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
                exact tsum_eq_zero_iff.2 fun n => by simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero hIio n]
              have hge : ∀ᵐ y ∂(pauseLaw (Real.toNNReal (e.rate * (gmax - g_act))) e.law),
                  pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi u)
                    ≤ pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi (u - y)) :=
                hnn_d.mono fun y hy => measure_mono (Set.Ioi_subset_Ioi (by linarith))
              calc pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi u)
                  = ∫⁻ _y, pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi u)
                      ∂(pauseLaw (Real.toNNReal (e.rate * (gmax - g_act))) e.law) := by
                    rw [lintegral_const, measure_univ, mul_one]
                _ ≤ ∫⁻ y, pauseLaw (Real.toNNReal (e.rate * g_act)) e.law (Set.Ioi (u - y))
                      ∂(pauseLaw (Real.toNNReal (e.rate * (gmax - g_act))) e.law) :=
                    lintegral_mono_ae hge
            exact hmono_g.trans (pauseLaw_twoPhase_Ioi_le hv (hg_nn.trans hg_hi') u hN kmax)
          have hOn_tail_gap : ∀ j ≤ M,
              P {ω | vs j < backlogOn (X ω) b_prev g_act} ≤ ENNReal.ofReal (F_on (vs j)) := by
            intro j hj
            have hvj0 : 0 ≤ vs j := hvs0 ▸ hvs_mono 0 j (Nat.zero_le j) hj
            dsimp only [F_on]
            rcases le_total (F_gap (vs j)) (e.longer (fun z => Real.exp (-z)) (vs j)) with hm' | hm'
            · rw [min_eq_left hm']
              refine (measure_mono fun ω hω => lt_of_lt_of_le hω
                (backlogOn_le_sub (hX.monotone ω) (hX.rightContinuous ω) b_prev hg_nn)).trans
                (hY_tail_gap (vs j) hvj0)
            · rw [min_eq_right hm']
              have hsub_ae : ({ω | vs j < backlogOn (X ω) b_prev g_act} : Set Ω)
                  ≤ᵐ[P] {ω | vs j < backlogM (X ω) (b_prev + g_act)} :=
                htame_ae.mono fun ω htame hω => lt_of_lt_of_le hω
                  (backlogOn_le_backlogM (hX.monotone ω) (hX.rightContinuous ω) htame b_prev hg_nn)
              exact (measure_mono_ae hsub_ae).trans
                (hv.measure_gt_le hEexp hX (b_prev + g_act) hvj0)
          have hgap := epStepGapGen_sound hE_prev_m (hg0 ⟨m' + 1, hlt_m⟩) hg_lo'
            (htame_ae.mono fun ω htame => ⟨hX.monotone ω, hX.rightContinuous ω, htame⟩)
            (measurable_backlogM_comp hXm measurable_const)
            hind_gap (fun _ => twoPhasePoisTail_nonneg hv N_ab kmax)
            (fun _ => twoPhasePoisTail_le_one e gmax _ N_ab kmax)
            (twoPhasePoisTail_antitone hv N_ab kmax hN)
            (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn_all u))
            (fun u => min_le_left _ _)
            hY_tail_gap hvs0 hvs_mono hp_nn hPE_prev hf_nn
            (fun j hj => hB_prev (Nat.succ_pos m') j hj) hOn_tail_gap hr
          rwa [hadd_eq] at hgap
      -- Step B: Apply `epStepSumGen_sound` and `epStepGapGen_sound` on window `[am, bm]`!
      have hind_win_gap : ∀ (S₁ : Set ℝ) (S₂ : Set (ℝ × ℝ)), MeasurableSet S₁ → MeasurableSet S₂ →
          P ((E_prev ∩ (fun ω => backlogM (X ω) am) ⁻¹' S₁)
              ∩ (fun ω => (X ω (am + (bm - am)) - X ω am, backlogOn (X ω) am (bm - am))) ⁻¹' S₂)
            = P (E_prev ∩ (fun ω => backlogM (X ω) am) ⁻¹' S₁)
              * P ((fun ω => (X ω (am + (bm - am)) - X ω am,
                  backlogOn (X ω) am (bm - am))) ⁻¹' S₂) := by
        intro S₁ S₂ hS₁ hS₂
        have hb_le_am : ∀ i : Fin m, b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ ≤ am := by
          intro i
          have hb_mono : ∀ u v (hu : u < k) (hv' : v < k), u ≤ v → b ⟨u, hu⟩ ≤ b ⟨v, hv'⟩ := by
            intro u v hu hv' huv
            induction v with
            | zero =>
              have : u = 0 := by omega
              subst this; exact le_rfl
            | succ w ihw =>
              rcases huv.eq_or_lt with rfl | hlt'
              · exact le_rfl
              · have h1 := ihw (by omega) (Nat.le_of_lt_succ hlt')
                have h2 := (hg0 ⟨w + 1, hv'⟩).trans (hg_lo w hv')
                have h3 := hab ⟨w + 1, hv'⟩
                linarith
          have hi_lt : i.1 < m := i.2
          have h1 := hb_mono i.1 (m - 1) (lt_of_lt_of_le i.2 hm_le) (by omega) (by omega)
          have h2 : g_min ⟨m, hlt_m⟩ ≤ am - b ⟨m - 1, by omega⟩ := by
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            exact hg_lo m' hlt_m
          linarith [hg0 ⟨m, hlt_m⟩]
        let ts : Fin (m + 1) → Time := fun i =>
          if hi : i.1 < m then a ⟨i.1, by omega⟩ else am
        let as' : Fin m → Time := fun i => a ⟨i.1, by omega⟩
        let bs' : Fin m → Time := fun i => b ⟨i.1, by omega⟩
        have hts : ∀ i, ts i ≤ am := fun i => by
          dsimp only [ts]; split_ifs with hi
          · exact (hab ⟨i.1, by omega⟩).trans (hb_le_am ⟨i.1, hi⟩)
          · exact le_rfl
        have habs' : ∀ i, as' i ≤ bs' i ∧ bs' i ≤ am := fun i => ⟨hab _, hb_le_am i⟩
        have hind_base := indepFun_ep_past_future hX hw_act ts hts as' bs' habs'
        let T₁ : Set ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) :=
          {p | (∀ i : Fin m, h ⟨i.1, by omega⟩ < p.1 ⟨i.1, by omega⟩ + p.2 i)
            ∧ p.1 ⟨m, by omega⟩ ∈ S₁}
        have hT₁m : MeasurableSet T₁ := by
          rw [show T₁ = (⋂ i : Fin m,
                (((fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) =>
                    p.1 ⟨i.1, by omega⟩ + p.2 i) ⁻¹' Set.Ioi (h ⟨i.1, by omega⟩))))
              ∩ ((fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) =>
                    p.1 ⟨m, by omega⟩) ⁻¹' S₁) from by ext p; simp [T₁]]
          exact (MeasurableSet.iInter fun i : Fin m =>
            measurableSet_Ioi.preimage (((measurable_pi_apply (⟨i.1, by omega⟩ : Fin (m + 1))).comp
              measurable_fst).add ((measurable_pi_apply i).comp measurable_snd))).inter
            (((measurable_pi_apply (⟨m, by omega⟩ : Fin (m + 1))).comp measurable_fst) hS₁)
        have hpre₁ : (fun ω => (fun i => backlogM (X ω) (ts i),
              fun j => X ω (bs' j) - X ω (as' j))) ⁻¹' T₁
            = E_prev ∩ (fun ω => backlogM (X ω) am) ⁻¹' S₁ := by
          ext ω; simp only [Set.mem_preimage, T₁, Set.mem_ofPred_eq, Set.mem_inter_iff,
            E_prev, ts, as', bs', Fin.isLt, ↓reduceDIte, lt_irrefl]
        rw [← hpre₁]
        exact hind_base.measure_inter_preimage_eq_mul T₁ S₂ hT₁m hS₂
      have hind_win : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
          P ((E_prev ∩ (fun ω => backlogM (X ω) am) ⁻¹' S₁)
              ∩ (fun ω => X ω bm - X ω am) ⁻¹' S₂)
            = P (E_prev ∩ (fun ω => backlogM (X ω) am) ⁻¹' S₁)
              * P ((fun ω => X ω bm - X ω am) ⁻¹' S₂) := by
        intro S₁ S₂ hS₁ hS₂
        have hadd_b : am + (bm - am) = bm := by ring
        have hpre₂ : (fun ω => (X ω (am + (bm - am)) - X ω am,
              backlogOn (X ω) am (bm - am))) ⁻¹' (Prod.fst ⁻¹' S₂)
            = (fun ω => X ω bm - X ω am) ⁻¹' S₂ := by
          ext ω; simp only [Set.mem_preimage, hadd_b]
        rw [← hpre₂]
        exact hind_win_gap S₁ (Prod.fst ⁻¹' S₂) hS₁ (measurable_fst hS₂)
      have hY_tail_win : ∀ u ≥ 0, P {ω | u < X ω bm - X ω am} ≤ ENNReal.ofReal (F_win u) := by
        intro u _
        have hlaw := (hX.law am bm (hab ⟨m, hlt_m⟩)).map_eq
        have hmap := Measure.map_apply (f := fun ω => X ω bm - X ω am)
          (((measurable_pi_apply bm).comp hXm).sub ((measurable_pi_apply am).comp hXm))
          (measurableSet_Ioi (a := u)) (μ := P)
        have h1 : P {ω | u < X ω bm - X ω am}
            = pauseLaw (Real.toNNReal (e.rate * (bm - am))) e.law (Set.Ioi u) := by
          change P ((fun ω => X ω bm - X ω am) ⁻¹' Set.Ioi u) = _
          rw [← hmap, hlaw]
        rw [h1, hw_eq ⟨m, hlt_m⟩]
        exact pauseLaw_twoPhase_Ioi_le hv hwm_nn u hN kmax
      have hE_split : E_m = E_prev ∩ {ω | hm_thr < backlogM (X ω) am + (X ω bm - X ω am)} := by
        ext ω; simp only [E_m, E_prev, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h1
          exact ⟨fun i => h1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h1 ⟨m, Nat.lt_succ_self m⟩⟩
        · rintro ⟨h1, h2⟩ i
          rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with hi | hi
          · exact h1 ⟨i.1, hi⟩
          · have hi' : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin k) = ⟨m, hlt_m⟩ := Fin.ext hi
            rw [hi']; exact h2
      have hPE_m : P E_m ≤ ENNReal.ofReal (epStepSumGen M vs F_win prev.1 f_g hm_thr) := by
        rw [hE_split]
        exact epStepSumGen_sound hE_prev_m (measurable_backlogM_comp hXm measurable_const)
          (((measurable_pi_apply bm).comp hXm).sub ((measurable_pi_apply am).comp hXm))
          hind_win hFwin_nn hFwin_le1 hFwin_anti hY_tail_win hvs0 hvs_mono
          hp_nn hPE_prev hfg_nn hB_at_am (hh0 ⟨m, hlt_m⟩)
      rw [hst_eq]; unfold epChainStep
      let F_won := fun u => min (F_win u) (e.longer (fun z => Real.exp (-z)) u)
      have hFwon_nn : ∀ u, 0 ≤ F_won u := fun u => le_min (hFwin_nn u) (hlonger_nn_all u)
      have hFwon_le : ∀ u, F_won u ≤ F_win u := fun u => min_le_left _ _
      have hgp_nn : ∀ r, 0 ≤ epStepGapGen M vs F_win F_won wm prev.1 f_g r := fun r =>
        epStepGapGen_nn hp_nn (hfg_nn M le_rfl) hFwon_nn
          (fun u => (hFwon_le u).trans (hFwin_le1 u)) r
      refine ⟨epStepSumGen_nn hp_nn (hfg_nn M le_rfl) hFwin_nn hFwin_le1 hm_thr,
        fun r _ => le_min (epStepSumGen_nn hp_nn (hfg_nn M le_rfl) hFwin_nn hFwin_le1 hm_thr)
          (le_min (hgp_nn r) (epStepSumGen_nn hp_nn (hfg_nn M le_rfl) hFwin_nn hFwin_le1 _)),
        hPE_m, fun _ r hr => ?_⟩
      change P (E_m ∩ {ω | vs r < backlogM (X ω) bm}) ≤ _
      dsimp only
      rw [ENNReal.ofReal_min, ENNReal.ofReal_min]
      refine le_min ((measure_mono Set.inter_subset_left).trans hPE_m) (le_min ?_ ?_)
      · have hOn_tail_win : ∀ j ≤ M, P {ω | vs j < backlogOn (X ω) am (bm - am)}
            ≤ ENNReal.ofReal (F_won (vs j)) := fun j hj => by
          have hvj0 : 0 ≤ vs j := hvs0 ▸ hvs_mono 0 j (Nat.zero_le j) hj
          dsimp only [F_won]
          rcases le_total (F_win (vs j)) (e.longer (fun z => Real.exp (-z)) (vs j)) with h1 | h1
          · rw [min_eq_left h1]
            have hsub : {ω | vs j < backlogOn (X ω) am (bm - am)}
                ⊆ {ω | vs j < X ω bm - X ω am} := by
              intro ω hω
              have hle := backlogOn_le_sub (hX.monotone ω) (hX.rightContinuous ω) am hw_act
              rw [show am + (bm - am) = bm by ring] at hle; exact lt_of_lt_of_le hω hle
            exact (measure_mono hsub).trans (hY_tail_win (vs j) hvj0)
          · rw [min_eq_right h1]
            have hsub_ae : ∀ᵐ ω ∂P, ω ∈ {ω | vs j < backlogOn (X ω) am (bm - am)} →
                ω ∈ {ω | vs j < backlogM (X ω) (am + (bm - am))} :=
              htame_ae.mono fun ω htame hω => lt_of_lt_of_le hω
                (backlogOn_le_backlogM (hX.monotone ω) (hX.rightContinuous ω) htame am hw_act)
            exact (measure_mono_ae hsub_ae).trans (hv.measure_gt_le hEexp hX (am + (bm - am)) hvj0)
        have hY_tail_win' : ∀ u ≥ 0, P {ω | u < X ω (am + (bm - am)) - X ω am}
            ≤ ENNReal.ofReal (F_win u) := by simpa only [add_sub_cancel] using hY_tail_win
        have hsub_em : E_m ∩ {ω | vs r < backlogM (X ω) bm}
            ⊆ E_prev ∩ {ω | vs r < backlogM (X ω) (am + (bm - am))} := by
          rw [add_sub_cancel, hE_split]
          exact fun ω ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
        exact (measure_mono hsub_em).trans (epStepGapGen_sound hE_prev_m hwm_nn
          (hw_eq ⟨m, hlt_m⟩).ge
          (htame_ae.mono fun ω htame => ⟨hX.monotone ω, hX.rightContinuous ω, htame⟩)
          (measurable_backlogM_comp hXm measurable_const) hind_win_gap
          hFwin_nn hFwin_le1 hFwin_anti hFwon_nn hFwon_le hY_tail_win'
          hvs0 hvs_mono hp_nn hPE_prev hfg_nn hB_at_am hOn_tail_win hr)
      · have hsub : E_m ∩ {ω | vs r < backlogM (X ω) bm}
            ⊆ E_prev ∩ {ω | max hm_thr (vs r) < backlogM (X ω) am + (X ω bm - X ω am)} := by
          intro ω ⟨hEm', hvr⟩
          rw [hE_split] at hEm'
          refine ⟨hEm'.1, show max hm_thr (vs r) < backlogM (X ω) am + (X ω bm - X ω am)
            from max_lt hEm'.2 ?_⟩
          have hbl := backlog_le_add_sub (hX.monotone ω) (hab ⟨m, hlt_m⟩)
          rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω),
            backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hbl
          change vs r < backlogM (X ω) bm at hvr
          change backlogM (X ω) bm ≤ backlogM (X ω) am + (X ω bm - X ω am) at hbl
          linarith
        exact (measure_mono hsub).trans (epStepSumGen_sound hE_prev_m
          (measurable_backlogM_comp hXm measurable_const)
          (((measurable_pi_apply bm).comp hXm).sub ((measurable_pi_apply am).comp hXm))
          hind_win hFwin_nn hFwin_le1 hFwin_anti hY_tail_win hvs0 hvs_mono
          hp_nn hPE_prev hfg_nn hB_at_am (le_max_of_le_left (hh0 ⟨m, hlt_m⟩)))
  have hcov : {ω | ∀ i : Fin k, ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
      ⊆ {ω | ∀ i : Fin k, h i < backlogM (X ω) (a i) + (X ω (b i) - X ω (a i))} := by
    intro ω hω i
    obtain ⟨t, ⟨ht1, ht2⟩, hgt⟩ := hω i
    have hbl := backlog_le_add_sub (hX.monotone ω) ht1
    rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω),
      backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hbl
    linarith [hX.monotone ω ht2]
  exact (measure_mono hcov).trans (hpref k le_rfl).2.2.1

/-- Recursive checkpoint-list builder from a sorted list of checkpoint indices `ls : List (Fin k)`
using pairwise gap envelopes `(g_lo, g_hi)`. -/
def epSubsetCpsGo {k : ℕ} (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ) :
    Fin k → List (Fin k) → List (ℝ × ℝ × ℝ × ℝ)
  | _, [] => []
  | prev, j :: rest => (w_max j, g_lo prev j, g_hi prev j, h j) :: epSubsetCpsGo w_max h g_lo g_hi j rest

/-- Checkpoint list for a subset `S : Finset (Fin k)` in chronological order. -/
def epSubsetCps {k : ℕ} (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (S : Finset (Fin k)) : List (ℝ × ℝ × ℝ × ℝ) :=
  match S.sort (· ≤ ·) with
  | [] => []
  | i₀ :: rest => (w_max i₀, 0, 0, h i₀) :: epSubsetCpsGo w_max h g_lo g_hi i₀ rest

/-- Subset-indexed renewal DP table `epSubsetTable` for `subsetConv_sound`. -/
def epSubsetTable (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ)
    {k : ℕ} (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (S : Finset (Fin k)) : ℝ :=
  epChainProb e M N_ab kmax vs (epSubsetCps w_max h g_lo g_hi S)

/-- Nonnegativity of `epChainState` when `vs 0 = 0`, `vs` monotone, and `e.Valid`. -/
theorem epChainState_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (M N_ab kmax : ℕ)
    {vs : ℕ → ℝ} (cps : List (ℝ × ℝ × ℝ × ℝ)) :
    0 ≤ (epChainState e M N_ab kmax vs cps).1
      ∧ ∀ r ≤ M, 0 ≤ (epChainState e M N_ab kmax vs cps).2 r := by
  have hlonger_nn : ∀ u : ℝ, 0 ≤ e.longer (fun z => Real.exp (-z)) u := fun u => by
    unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
    have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg
    have h3 := hv.one_sub_weight_nonneg; have h4 := hv.rate₁_pos
    have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg; have h7 := hv.ratio_lt_one
    positivity
  induction cps with
  | nil =>
    exact ⟨zero_le_one, fun r _ => le_min zero_le_one (hlonger_nn (vs r))⟩
  | cons cp rest ih =>
    rcases cp with ⟨wm, gmin, gmax, hm⟩
    unfold epChainState epChainStep
    have hfg : ∀ r ≤ M, 0 ≤ epStepGapGen M vs (fun u => twoPhasePoisTail e gmax u N_ab kmax)
        (fun u => min (twoPhasePoisTail e gmax u N_ab kmax) (e.longer (fun z => Real.exp (-z)) u))
        gmin (epChainState e M N_ab kmax vs rest).1 (epChainState e M N_ab kmax vs rest).2 r :=
      fun r _ => epStepGapGen_nn ih.1 (ih.2 M le_rfl)
        (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
        (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e gmax u N_ab kmax)) r
    have h1 := epStepSumGen_nn (vs := vs) ih.1 (hfg M le_rfl)
      (fun u => twoPhasePoisTail_nonneg hv N_ab kmax)
      (fun u => twoPhasePoisTail_le_one e wm u N_ab kmax) hm
    refine ⟨h1, fun r _ => le_min h1 (le_min
      (epStepGapGen_nn ih.1 (hfg M le_rfl)
        (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
        (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e wm u N_ab kmax)) r)
      (epStepSumGen_nn (vs := vs) ih.1 (hfg M le_rfl)
        (fun u => twoPhasePoisTail_nonneg hv N_ab kmax)
        (fun u => twoPhasePoisTail_le_one e wm u N_ab kmax) (max hm (vs r))))⟩

theorem epSubsetTable_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (M N_ab kmax : ℕ)
    {vs : ℕ → ℝ} {k : ℕ} (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (S : Finset (Fin k)) :
    0 ≤ epSubsetTable e M N_ab kmax vs w_max h g_lo g_hi S :=
  (epChainState_nonneg hv M N_ab kmax _).1

private theorem list_ofFn_eq_epSubsetCps {k : ℕ} (w_max h : Fin k → ℝ)
    (g_lo g_hi : Fin k → Fin k → ℝ) (ls : List (Fin k)) :
    List.ofFn (fun r : Fin ls.length =>
      (w_max ls[r.1],
       if hr : 0 < r.1 then g_lo ls[r.1 - 1] ls[r.1] else 0,
       if hr : 0 < r.1 then g_hi ls[r.1 - 1] ls[r.1] else 0,
       h ls[r.1]))
    = match ls with
      | [] => []
      | i₀ :: rest => (w_max i₀, 0, 0, h i₀) :: epSubsetCpsGo w_max h g_lo g_hi i₀ rest := by
  have hgo : ∀ (prev : Fin k) (l : List (Fin k)),
      List.ofFn (fun r : Fin l.length =>
        (w_max l[r.1],
         g_lo (if hr : 0 < r.1 then l[r.1 - 1] else prev) l[r.1],
         g_hi (if hr : 0 < r.1 then l[r.1 - 1] else prev) l[r.1],
         h l[r.1]))
      = epSubsetCpsGo w_max h g_lo g_hi prev l := by
    intro prev l
    induction l generalizing prev with
    | nil => rfl
    | cons x xs ih =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, List.getElem_cons_zero, epSubsetCpsGo]
      congr 1
      rw [← ih x]
      congr 1; funext ⟨v, hv⟩
      cases v <;> simp
  cases ls with
  | nil => rfl
  | cons i₀ rest =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, List.getElem_cons_zero]
    congr 1
    rw [← hgo i₀ rest]
    congr 1; funext ⟨v, hv⟩
    cases v <;> simp

/-- Soundness of `epSubsetTable` for ANY subset `S : Finset (Fin k)` of chronological checkpoints. -/
theorem epSubsetTable_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : Measurable X)
    {M N_ab kmax : ℕ} (hN : 1 ≤ N_ab) {vs : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {k : ℕ} (a b h w_max : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (hab : ∀ i, a i ≤ b i) (hw_eq : ∀ i, b i - a i = w_max i)
    (hg_lo : ∀ i j : Fin k, i < j → g_lo i j ≤ a j - b i)
    (hg_hi : ∀ i j : Fin k, i < j → a j - b i ≤ g_hi i j)
    (hg0 : ∀ i j : Fin k, i < j → 0 ≤ g_lo i j)
    (hh0 : ∀ i, 0 ≤ h i) (S : Finset (Fin k)) :
    P {ω | ∀ i ∈ S, ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
      ≤ ENNReal.ofReal (epSubsetTable e M N_ab kmax vs w_max h g_lo g_hi S) := by
  let ls : List (Fin k) := S.sort (· ≤ ·)
  let m : ℕ := ls.length
  let idx : Fin m → Fin k := fun r => ls[r.1]
  have hnodup : ls.Nodup := S.sort_nodup (· ≤ ·)
  have hpair_le : ls.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hstrict : ∀ (i j : ℕ) (hi : i < m) (hj : j < m), i < j → idx ⟨i, hi⟩ < idx ⟨j, hj⟩ := by
    intro i j hi hj hij
    have hle : ls[i] ≤ ls[j] := List.pairwise_iff_getElem.1 hpair_le i j hi hj hij
    have hne : ls[i] ≠ ls[j] := fun heq => by
      have hfin : (⟨i, hi⟩ : Fin ls.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.1 hnodup heq
      exact hij.ne (congrArg Fin.val hfin)
    exact lt_of_le_of_ne hle hne
  let g_min' : Fin m → ℝ := fun r =>
    if hr : 0 < r.1 then g_lo (idx ⟨r.1 - 1, by omega⟩) (idx r) else 0
  let g_max' : Fin m → ℝ := fun r =>
    if hr : 0 < r.1 then g_hi (idx ⟨r.1 - 1, by omega⟩) (idx r) else 0
  have hcps_eq : (List.ofFn fun r : Fin m =>
        (w_max (idx r), g_min' r, g_max' r, h (idx r)))
      = epSubsetCps w_max h g_lo g_hi S :=
    list_ofFn_eq_epSubsetCps w_max h g_lo g_hi ls
  have hset_eq : {ω | ∀ i ∈ S, ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
      = {ω | ∀ r : Fin m, ∃ t ∈ Set.Icc (a (idx r)) (b (idx r)), h (idx r) < backlogM (X ω) t} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hS r
      exact hS (idx r) ((S.mem_sort (· ≤ ·)).1 (List.getElem_mem r.2))
    · intro hm i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((S.mem_sort (· ≤ ·)).2 hi)
      exact hm ⟨j, hj⟩
  rw [hset_eq, epSubsetTable, ← hcps_eq]
  exact epChainProb_sound hv hX hXm hN hvs0 hvs_mono
    (fun r => a (idx r)) (fun r => b (idx r)) (fun r => h (idx r))
    (fun r => w_max (idx r)) g_min' g_max'
    (fun r => hab (idx r)) (fun r => hw_eq (idx r))
    (fun i hi => by
      dsimp only [g_min']; simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      exact hg_lo _ _ (hstrict i (i + 1) (by omega) hi (Nat.lt_succ_self i)))
    (fun i hi => by
      dsimp only [g_max']; simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      exact hg_hi _ _ (hstrict i (i + 1) (by omega) hi (Nat.lt_succ_self i)))
    (fun r => by
      dsimp only [g_min']; split_ifs with hr
      · exact hg0 _ _ (hstrict (r.1 - 1) r.1 (by omega) r.2 (by omega))
      · exact le_rfl)
    (fun r => hh0 (idx r))
    (fun h0 => by dsimp only [g_min', g_max']; simp)

end EpisodeRenewalChain

end Unisono.Solutions.Adaptive
