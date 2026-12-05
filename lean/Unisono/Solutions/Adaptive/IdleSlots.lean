/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ForwardDeliveryTail

/-!
# Idle slots of several independent queues

Time is cut into slots of one length from a fixed time on. A slot is idle for a family of
independent processes of episodes when no episode of any process begins in it and the backlog of
every process is zero from a fixed time after its start. The number of idle slots among the first `N` is large with a
probability that tends to one exponentially fast in `N`: the mean of `q` to the power of that number
is at most `2 (1 - (1 - q) κ) ^ N` for every `q` in `[0, 1)`, with one `κ > 0`.

* `drivenState`, `lintegral_prod_weight_le`: a recursion driven by independent innovations, and
  the bound of the mean of a product of weights along it when one step of the recursion contracts
  a potential.
* `indepFun_pi_of_iIndepFun_prod`: independent pairs with independent components have independent
  families of first and of second components.
* `IdleSlot`, `lintegral_prod_idleSlot_le`: the idle slots and the bound.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## A product of weights along a recursion -/

section Weighted

/-- The state after `k` steps of the recursion that starts at `z₀` and is driven by `e`. -/
def drivenState {α β : Type*} (step : α → β → α) (z₀ : α) (e : ℕ → β) : ℕ → α
  | 0 => z₀
  | k + 1 => step (drivenState step z₀ e k) (e k)

/-- **The mean of a product of weights along a recursion** (`lintegral_prod_weight_le`): when
every innovation is independent of the start and of the earlier innovations, and one step
multiplies the mean of the weight times `1 + V` of the new state by at most `γ`, the mean of the
product of the first `M` weights is at most `γ ^ M` times the mean of `1 + V` at the start. -/
theorem lintegral_prod_weight_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Ω → α} {E : ℕ → Ω → β} {step : α → β → α}
    (hZ₀ : AEMeasurable Z₀ P) (hE : ∀ j, AEMeasurable (E j) P)
    (hstep : Measurable (Function.uncurry step))
    (hind : ∀ k, IndepFun (fun ω => (Z₀ ω, fun j : Fin k => E j.val ω)) (E k) P)
    {V : α → ℝ≥0∞} (hV : Measurable V)
    {wgt : α → β → ℝ≥0∞} (hwgt : Measurable (Function.uncurry wgt)) {γ : ℝ≥0∞}
    (hdrift : ∀ k (z : α),
      ∫⁻ ω, (1 + V (step z (E k ω))) * wgt z (E k ω) ∂P ≤ γ * (1 + V z)) (M : ℕ) :
    ∫⁻ ω, ∏ j ∈ Finset.range M,
        wgt (drivenState step (Z₀ ω) (fun j => E j ω) j) (E j ω) ∂P
      ≤ γ ^ M * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := by
  let Z : ℕ → Ω → α := fun k ω => drivenState step (Z₀ ω) (fun j => E j ω) k
  let prefixState : ∀ k, α × (Fin k → β) → α × ℝ≥0∞ := fun k =>
    Nat.rec (fun p => (p.1, 1))
      (fun m rec p =>
        let prev := rec (p.1, fun j : Fin m => p.2 j.castSucc)
        let ek := p.2 (Fin.last m)
        (step prev.1 ek, prev.2 * wgt prev.1 ek)) k
  have hpref_m : ∀ k, Measurable (prefixState k) := fun k => by
    induction k with
    | zero => exact measurable_fst.prodMk measurable_const
    | succ m ih =>
        have hproj : Measurable fun p : α × (Fin (m + 1) → β) =>
            (p.1, fun j : Fin m => p.2 j.castSucc) :=
          measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
            (measurable_pi_apply j.castSucc).comp measurable_snd)
        have hrec := ih.comp hproj
        have hek : Measurable fun p : α × (Fin (m + 1) → β) => p.2 (Fin.last m) :=
          (measurable_pi_apply (Fin.last m)).comp measurable_snd
        exact (hstep.comp (hrec.fst.prodMk hek)).prodMk
          (hrec.snd.mul (hwgt.comp (hrec.fst.prodMk hek)))
  have hpref_eq : ∀ k ω,
      prefixState k (Z₀ ω, fun j : Fin k => E j.val ω)
        = (Z k ω, ∏ j ∈ Finset.range k, wgt (Z j ω) (E j ω)) := fun k ω => by
    induction k with
    | zero => simp [prefixState, Z, drivenState]
    | succ m ih =>
        change (step (prefixState m (Z₀ ω, fun j : Fin m => E j.val ω)).1 (E m ω),
            (prefixState m (Z₀ ω, fun j : Fin m => E j.val ω)).2
              * wgt (prefixState m (Z₀ ω, fun j : Fin m => E j.val ω)).1 (E m ω))
          = (step (Z m ω) (E m ω), ∏ j ∈ Finset.range (m + 1), wgt (Z j ω) (E j ω))
        rw [ih, Finset.prod_range_succ]
  let Φ : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    (1 + V (Z k ω)) * ∏ j ∈ Finset.range k, wgt (Z j ω) (E j ω)
  have hstep_int : ∀ k, ∫⁻ ω, Φ (k + 1) ω ∂P ≤ γ * ∫⁻ ω, Φ k ω ∂P := fun k => by
    set Past : Ω → α × ℝ≥0∞ := fun ω => prefixState k (Z₀ ω, fun j : Fin k => E j.val ω)
    have hPast_aem : AEMeasurable Past P :=
      (hpref_m k).comp_aemeasurable (hZ₀.prodMk (aemeasurable_pi_iff.mpr fun j => hE j.val))
    have hPast_ind : IndepFun Past (E k) P := (hind k).comp (hpref_m k) measurable_id
    have _ : IsProbabilityMeasure (P.map Past) :=
      (Measure.isProbabilityMeasure_map_iff hPast_aem).mpr inferInstance
    have _ : IsProbabilityMeasure (P.map (E k)) :=
      (Measure.isProbabilityMeasure_map_iff (hE k)).mpr inferInstance
    let G : (α × ℝ≥0∞) × β → ℝ≥0∞ := fun p =>
      p.1.2 * ((1 + V (step p.1.1 p.2)) * wgt p.1.1 p.2)
    have hG : Measurable G :=
      measurable_fst.snd.mul
        ((measurable_const.add (hV.comp (hstep.comp (measurable_fst.fst.prodMk
          measurable_snd)))).mul (hwgt.comp (measurable_fst.fst.prodMk measurable_snd)))
    have hΦ_eq : ∀ ω, Φ (k + 1) ω = G (Past ω, E k ω) := fun ω => by
      dsimp only [Φ, G, Past]
      rw [hpref_eq k ω, Finset.prod_range_succ]
      change (1 + V (step (Z k ω) (E k ω)))
          * ((∏ j ∈ Finset.range k, wgt (Z j ω) (E j ω)) * wgt (Z k ω) (E k ω))
        = (∏ j ∈ Finset.range k, wgt (Z j ω) (E j ω))
          * ((1 + V (step (Z k ω) (E k ω))) * wgt (Z k ω) (E k ω))
      ring
    simp_rw [hΦ_eq]
    rw [← lintegral_map' hG.aemeasurable (hPast_aem.prodMk (hE k)),
      (indepFun_iff_map_prod_eq_prod_map_map hPast_aem (hE k)).mp hPast_ind,
      lintegral_prod G hG.aemeasurable]
    have hslice : ∀ p : α × ℝ≥0∞,
        ∫⁻ e, G (p, e) ∂(P.map (E k)) ≤ γ * ((1 + V p.1) * p.2) := fun p => by
      have hG_p : Measurable fun e : β => (1 + V (step p.1 e)) * wgt p.1 e :=
        (measurable_const.add (hV.comp (hstep.comp (measurable_const.prodMk measurable_id)))).mul
          (hwgt.comp (measurable_const.prodMk measurable_id))
      change ∫⁻ e, p.2 * ((1 + V (step p.1 e)) * wgt p.1 e) ∂(P.map (E k)) ≤ _
      rw [lintegral_const_mul _ hG_p, lintegral_map' hG_p.aemeasurable (hE k)]
      calc p.2 * ∫⁻ ω, (1 + V (step p.1 (E k ω))) * wgt p.1 (E k ω) ∂P
          ≤ p.2 * (γ * (1 + V p.1)) := mul_le_mul' le_rfl (hdrift k p.1)
        _ = γ * ((1 + V p.1) * p.2) := by ring
    have hpull : ∫⁻ p, (1 + V p.1) * p.2 ∂(P.map Past) = ∫⁻ ω, Φ k ω ∂P := by
      have hm : Measurable fun p : α × ℝ≥0∞ => (1 + V p.1) * p.2 :=
        (measurable_const.add (hV.comp measurable_fst)).mul measurable_snd
      rw [lintegral_map' hm.aemeasurable hPast_aem]
      refine lintegral_congr fun ω => ?_
      dsimp only [Past, Φ]; rw [hpref_eq k ω]
    calc ∫⁻ p, ∫⁻ e, G (p, e) ∂(P.map (E k)) ∂(P.map Past)
        ≤ ∫⁻ p, γ * ((1 + V p.1) * p.2) ∂(P.map Past) := lintegral_mono hslice
      _ = γ * ∫⁻ p, (1 + V p.1) * p.2 ∂(P.map Past) :=
          lintegral_const_mul _ ((measurable_const.add (hV.comp measurable_fst)).mul measurable_snd)
      _ = γ * ∫⁻ ω, Φ k ω ∂P := by rw [hpull]
  have hind_M : ∀ M : ℕ, ∫⁻ ω, Φ M ω ∂P ≤ γ ^ M * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := fun M => by
    induction M with
    | zero => simp [Φ, Z, drivenState]
    | succ m ih =>
        calc ∫⁻ ω, Φ (m + 1) ω ∂P
            ≤ γ * ∫⁻ ω, Φ m ω ∂P := hstep_int m
          _ ≤ γ * (γ ^ m * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P) := mul_le_mul' le_rfl ih
          _ = γ ^ (m + 1) * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := by rw [pow_succ', mul_assoc]
  refine (lintegral_mono fun ω => ?_).trans (hind_M M)
  change ∏ j ∈ Finset.range M, wgt (Z j ω) (E j ω)
    ≤ (1 + V (Z M ω)) * ∏ j ∈ Finset.range M, wgt (Z j ω) (E j ω)
  exact le_mul_of_one_le_left' le_self_add

end Weighted

/-! ## Independent pairs with independent components -/

/-- **Independent pairs with independent components** (`indepFun_pi_of_iIndepFun_prod`): the family
of the first components is independent of the family of the second components. -/
theorem indepFun_pi_of_iIndepFun_prod {Ω ι α β : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ι → Ω → α} {V : ι → Ω → β} (hU : ∀ i, AEMeasurable (U i) P)
    (hV : ∀ i, AEMeasurable (V i) P) (hind : iIndepFun (fun i ω => (U i ω, V i ω)) P)
    (hpair : ∀ i, IndepFun (U i) (V i) P) :
    IndepFun (fun ω i => U i ω) (fun ω i => V i ω) P := by
  have _ : ∀ i, IsProbabilityMeasure (P.map (U i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hU i)).mpr inferInstance
  have _ : ∀ i, IsProbabilityMeasure (P.map (V i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hV i)).mpr inferInstance
  have hUV : ∀ i, AEMeasurable (fun ω => (U i ω, V i ω)) P := fun i => (hU i).prodMk (hV i)
  have hUi : iIndepFun U P := hind.comp (fun _ => Prod.fst) fun _ => measurable_fst
  have hVi : iIndepFun V P := hind.comp (fun _ => Prod.snd) fun _ => measurable_snd
  have h1 : P.map (fun ω i => (U i ω, V i ω))
      = Measure.pi fun i => (P.map (U i)).prod (P.map (V i)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hUV).mp hind]
    exact congrArg _ (funext fun i =>
      (indepFun_iff_map_prod_eq_prod_map_map (hU i) (hV i)).mp (hpair i))
  have hall : AEMeasurable (fun ω i => (U i ω, V i ω)) P := AEMeasurable.of_eval hUV
  rw [indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.of_eval hU)
    (AEMeasurable.of_eval hV), (iIndepFun_iff_map_fun_eq_pi_map hU).mp hUi,
    (iIndepFun_iff_map_fun_eq_pi_map hV).mp hVi,
    ← (measurePreserving_arrowProdEquivProdArrow α β ι _ _).map_eq, ← h1,
    AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι).measurable.aemeasurable hall]
  rfl

/-! ## Idle slots -/

section Idle

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- **Slot `j` is idle** (`IdleSlot`): slots have the length `Wd + Wu` and start at `t₀`; no
episode of any process begins in slot `j`, and the backlog of every process is zero at `Wd` after
its start, hence until its end. -/
def IdleSlot (X : ι → ℝ → ℝ) (t₀ Wd Wu : ℝ) (j : ℕ) : Prop :=
  ∀ i, backlogM (X i) (t₀ + (j : ℝ) * (Wd + Wu) + Wd) = 0
    ∧ X i (t₀ + ((j + 1 : ℕ) : ℝ) * (Wd + Wu)) - X i (t₀ + (j : ℝ) * (Wd + Wu)) = 0

/-- A lower bound of the probability that no episode of any process begins in a time of length
`W`. -/
def idleProb (rate : ι → ℝ) (W : ℝ) : ℝ := ∏ i, Real.exp (-(rate i * W))

theorem idleProb_le_one {rate : ι → ℝ} (hr : ∀ i, 0 ≤ rate i) {W : ℝ} (hW : 0 ≤ W) :
    idleProb rate W ≤ 1 := by
  rw [idleProb, ← Real.exp_sum]
  exact Real.exp_le_one_iff.2 (Finset.sum_nonpos fun i _ => neg_nonpos.2 (mul_nonneg (hr i) hW))

/-- The backlogs of the processes at the start of the first slot. -/
def slotStart (X : ι → Ω → ℝ → ℝ) (t₀ : ℝ) (ω : Ω) : ι → ℝ := fun i => backlogM (X i ω) t₀

/-- What slot `j` adds to every process: the lengths of the episodes that begin in it, and the
backlog at its end of these episodes alone. -/
def slotInput (X : ι → Ω → ℝ → ℝ) (t₀ W : ℝ) (j : ℕ) (ω : Ω) : ι → ℝ × ℝ := fun i =>
  (X i ω (t₀ + ((j + 1 : ℕ) : ℝ) * W) - X i ω (t₀ + (j : ℝ) * W),
    backlogH (X i ω) W (t₀ + ((j + 1 : ℕ) : ℝ) * W))

/-- An upper bound of the backlogs at the end of a slot from one at its start. -/
def slotStep (W : ℝ) (z : ι → ℝ) (e : ι → ℝ × ℝ) : ι → ℝ := fun i =>
  max (z i + (e i).1 - W) (e i).2

/-- The potential of the backlogs. -/
def slotPotential (ε θ : ℝ) (z : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ε * ∑ i, Real.exp (θ / 2 * z i))

open Classical in
/-- The weight `q` of a slot in which no episode begins and at whose start every backlog is at most
`Wd`, and the weight one of every other slot. -/
def slotWeight (Wd q : ℝ) (z : ι → ℝ) (e : ι → ℝ × ℝ) : ℝ≥0∞ :=
  if ∀ i, z i ≤ Wd ∧ (e i).1 = 0 then ENNReal.ofReal q else 1

omit [Fintype ι] in
theorem measurable_slotStep (W : ℝ) : Measurable (Function.uncurry (slotStep (ι := ι) W)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable fun p : (ι → ℝ) × (ι → ℝ × ℝ) => p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable fun p : (ι → ℝ) × (ι → ℝ × ℝ) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((h1.add h2.fst).sub_const W).max h2.snd

theorem measurable_slotPotential (ε θ : ℝ) : Measurable (slotPotential (ι := ι) ε θ) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))))

theorem measurable_slotWeight (Wd q : ℝ) :
    Measurable (Function.uncurry (slotWeight (ι := ι) Wd q)) := by
  classical
  have hQ : MeasurableSet {p : (ι → ℝ) × (ι → ℝ × ℝ) | ∀ i, p.1 i ≤ Wd ∧ (p.2 i).1 = 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun i => ?_
    have h1 : Measurable fun p : (ι → ℝ) × (ι → ℝ × ℝ) => p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable fun p : (ι → ℝ) × (ι → ℝ × ℝ) => p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    exact (measurableSet_le h1 measurable_const).inter
      (measurableSet_eq_fun h2.fst measurable_const)
  exact Measurable.ite hQ measurable_const measurable_const

theorem slotWeight_le_one (Wd : ℝ) {q : ℝ} (hq : q ≤ 1) (z : ι → ℝ) (e : ι → ℝ × ℝ) :
    slotWeight Wd q z e ≤ 1 := by
  unfold slotWeight
  split_ifs
  exacts [ENNReal.ofReal_le_one.2 hq, le_rfl]

variable {P : Measure Ω} {rate : ι → ℝ} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ → ℝ}

omit [Fintype ι] in
/-- The start and the slots of one process are a measurable function of its path. -/
theorem slot_summary_eq (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (t₀ : ℝ) {W : ℝ}
    (hW : 0 ≤ W) (k : ℕ) (i : ι) (ω : Ω) :
    epPathSummary t₀ W k (X i ω)
      = ((slotStart X t₀ ω i, fun j : Fin k => slotInput X t₀ W j.val ω i),
        slotInput X t₀ W k ω i) :=
  epPathSummary_eq (hX i) t₀ hW k ω

theorem aemeasurable_slotStart (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P)
    (hXm : ∀ i, AEMeasurable (X i) P) (t₀ : ℝ) : AEMeasurable (slotStart X t₀) P :=
  AEMeasurable.of_eval fun i =>
    ((measurable_epPathSummary t₀ 0 0).fst.fst.comp_aemeasurable (hXm i)).congr
      (ae_of_all _ fun ω => congrArg (fun p => p.1.1) (slot_summary_eq hX t₀ le_rfl 0 i ω))

theorem aemeasurable_slotInput (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P)
    (hXm : ∀ i, AEMeasurable (X i) P) (t₀ : ℝ) {W : ℝ} (hW : 0 ≤ W) (j : ℕ) :
    AEMeasurable (slotInput X t₀ W j) P :=
  AEMeasurable.of_eval fun i =>
    ((measurable_epPathSummary t₀ W j).snd.comp_aemeasurable (hXm i)).congr
      (ae_of_all _ fun ω => congrArg Prod.snd (slot_summary_eq hX t₀ hW j i ω))

/-- **What a slot adds is independent of the start and of the earlier slots.** -/
theorem indepFun_slotInput [IsProbabilityMeasure P]
    (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) (t₀ : ℝ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    IndepFun (fun ω => (slotStart X t₀ ω, fun j : Fin k => slotInput X t₀ W j.val ω))
      (slotInput X t₀ W k) P := by
  have hS : Measurable (epPathSummary t₀ W k) := measurable_epPathSummary t₀ W k
  have hpairs : iIndepFun (fun i ω => ((epPathSummary t₀ W k (X i ω)).1,
      (epPathSummary t₀ W k (X i ω)).2)) P :=
    hind.comp (fun _ => epPathSummary t₀ W k) fun _ => hS
  have hpair : ∀ i, IndepFun (fun ω => (epPathSummary t₀ W k (X i ω)).1)
      (fun ω => (epPathSummary t₀ W k (X i ω)).2) P := fun i => by
    have h : IndepFun _ _ P := episode_past_indep_step (hX i) t₀ hW k
    refine h.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact (congrArg Prod.fst (epPathSummary_eq (hX i) t₀ hW k ω)).symm
    · exact (congrArg Prod.snd (epPathSummary_eq (hX i) t₀ hW k ω)).symm
  have hprod := indepFun_pi_of_iIndepFun_prod (fun i => hS.fst.comp_aemeasurable (hXm i))
    (fun i => hS.snd.comp_aemeasurable (hXm i)) hpairs hpair
  let φ : (ι → ℝ × (Fin k → ℝ × ℝ)) → (ι → ℝ) × (Fin k → ι → ℝ × ℝ) := fun u =>
    (fun i => (u i).1, fun j i => (u i).2 j)
  have hφ : Measurable φ := (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst).prodMk
    (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply j).comp (measurable_pi_apply i).snd)
  refine (hprod.comp hφ measurable_id).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
    · exact congrArg (fun p => p.1.1) (slot_summary_eq hX t₀ hW k i ω)
    · exact congrArg (fun p => p.1.2 j) (slot_summary_eq hX t₀ hW k i ω)
  · exact funext fun i => congrArg Prod.snd (slot_summary_eq hX t₀ hW k i ω)

omit [Fintype ι] in
/-- **The recursion bounds the backlogs at the start of every slot.** -/
theorem backlogM_le_drivenState (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (t₀ : ℝ)
    {W : ℝ} (hW : 0 ≤ W) (ω : Ω) (j : ℕ) (i : ι) :
    backlogM (X i ω) (t₀ + (j : ℝ) * W)
      ≤ drivenState (slotStep W) (slotStart X t₀ ω) (fun j => slotInput X t₀ W j ω) j i := by
  induction j with
  | zero => simp [drivenState, slotStart]
  | succ j ih =>
    have h := backlogM_add_le_max_backlogH ((hX i).monotone ω) ((hX i).rightContinuous ω)
      (t₀ + (j : ℝ) * W) hW
    have hsucc : t₀ + ((j + 1 : ℕ) : ℝ) * W = t₀ + (j : ℝ) * W + W := by push_cast; ring
    change _ ≤ max (_ + (X i ω (t₀ + ((j + 1 : ℕ) : ℝ) * W) - X i ω (t₀ + (j : ℝ) * W)) - W)
      (backlogH (X i ω) W (t₀ + ((j + 1 : ℕ) : ℝ) * W))
    rw [hsucc]
    exact h.trans (max_le_max (by linarith) le_rfl)

open Classical in
/-- **A slot with the weight `q` is idle.** -/
theorem idleWeight_le_slotWeight (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (t₀ : ℝ)
    {Wd Wu : ℝ} (hWd : 0 ≤ Wd) (hWu : 0 ≤ Wu) {q : ℝ} (hq : q ≤ 1) (ω : Ω) (j : ℕ) :
    (if IdleSlot (fun i => X i ω) t₀ Wd Wu j then ENNReal.ofReal q else 1)
      ≤ slotWeight Wd q (drivenState (slotStep (Wd + Wu)) (slotStart X t₀ ω)
          (fun j => slotInput X t₀ (Wd + Wu) j ω) j) (slotInput X t₀ (Wd + Wu) j ω) := by
  have hq1 : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq
  by_cases h2 : ∀ i, drivenState (slotStep (Wd + Wu)) (slotStart X t₀ ω)
      (fun j => slotInput X t₀ (Wd + Wu) j ω) j i ≤ Wd ∧ (slotInput X t₀ (Wd + Wu) j ω i).1 = 0
  · have hend : t₀ + (j : ℝ) * (Wd + Wu) + Wd ≤ t₀ + ((j + 1 : ℕ) : ℝ) * (Wd + Wu) := by
      push_cast
      linarith
    have hidle : IdleSlot (fun i => X i ω) t₀ Wd Wu j := fun i =>
      ⟨backlogM_eq_zero_of_no_arrivals ((hX i).monotone ω) ((hX i).rightContinuous ω)
        ((backlogM_le_drivenState hX t₀ (add_nonneg hWd hWu) ω j i).trans (h2 i).1) (h2 i).2
        le_rfl hend hWd, (h2 i).2⟩
    rw [slotWeight, ite_eq_left h2, ite_eq_left hidle]
  · rw [slotWeight, ite_eq_right h2]
    split_ifs
    exacts [hq1, le_rfl]

/-- **The potential after one slot.** -/
theorem lintegral_slotPotential_step_le (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P)
    (hXm : ∀ i, AEMeasurable (X i) P) {θ M : ℝ} (hμ : ∀ i, SubExpLaw (μ i) θ M)
    (hst : ∀ i, rate i * (M - 1) ≤ θ) {M' : ι → ℝ} (hμ' : ∀ i, SubExpLaw (μ i) (θ / 2) (M' i))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδi : ∀ i, δ ≤ θ / 2 - rate i * (M' i - 1)) {Wd W : ℝ}
    (hWd_ep : Real.exp (-δ * Wd) ≤ 1 / 4) (hWs_ge : Wd ≤ W) (hWs_pos : 0 < W) (t₀ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (z : ι → ℝ) :
    ∫⁻ ω, slotPotential ε θ (slotStep W z (slotInput X t₀ W k ω)) ∂P
      ≤ ENNReal.ofReal (1 / 4 * (ε * ∑ i, Real.exp (θ / 2 * z i))
        + 2 * (Fintype.card ι : ℝ) * ε) := by
  have hsucc : t₀ + ((k + 1 : ℕ) : ℝ) * W = t₀ + (k : ℝ) * W + W := by push_cast; ring
  have hpt : ∀ ω, slotPotential ε θ (slotStep W z (slotInput X t₀ W k ω))
      = ∑ i, ENNReal.ofReal ε * ENNReal.ofReal (Real.exp (θ / 2
        * max (z i + (slotInput X t₀ W k ω i).1 - W) (slotInput X t₀ W k ω i).2)) := fun ω => by
    unfold slotPotential slotStep
    rw [ENNReal.ofReal_mul hε, ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le,
      Finset.mul_sum]
  have haem : ∀ i, AEMeasurable (fun ω => ENNReal.ofReal ε * ENNReal.ofReal (Real.exp (θ / 2
      * max (z i + (slotInput X t₀ W k ω i).1 - W) (slotInput X t₀ W k ω i).2))) P := fun i =>
    have h2 : Measurable fun e : ι → ℝ × ℝ => e i := measurable_pi_apply i
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (((measurable_const.add h2.fst).sub_const W).max h2.snd)))).const_mul _).comp_aemeasurable
      (aemeasurable_slotInput hX hXm t₀ hWs_pos.le k)
  have hconv : ∀ i, ENNReal.ofReal ε * (ENNReal.ofReal (1 / 4)
      * ENNReal.ofReal (Real.exp (θ / 2 * z i)) + 2)
        = ENNReal.ofReal (1 / 4 * (ε * Real.exp (θ / 2 * z i)) + 2 * ε) := fun i => by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul hε]
    congr 1
    ring
  simp_rw [hpt]
  rw [lintegral_finsetSum' _ fun i _ => haem i]
  calc ∑ i, ∫⁻ ω, ENNReal.ofReal ε * ENNReal.ofReal (Real.exp (θ / 2
        * max (z i + (slotInput X t₀ W k ω i).1 - W) (slotInput X t₀ W k ω i).2)) ∂P
      ≤ ∑ i, ENNReal.ofReal (1 / 4 * (ε * Real.exp (θ / 2 * z i)) + 2 * ε) :=
        Finset.sum_le_sum fun i _ => by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hconv i]
          refine mul_le_mul' le_rfl ?_
          have h := fixedCap_ep_coord_drift (hX i) (hμ i) (hst i) (hμ' i) hδ_pos (hδi i) hWd_ep
            hWs_ge hWs_pos (t₀ + (k : ℝ) * W) (z i)
          simpa only [slotInput, hsucc] using h
    _ = ENNReal.ofReal (1 / 4 * (ε * ∑ i, Real.exp (θ / 2 * z i))
        + 2 * (Fintype.card ι : ℝ) * ε) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hε (Real.exp_pos _).le))
          (mul_nonneg (by norm_num) hε)]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring

/-- **No episode of any process begins in a slot** with probability at least `idleProb`. -/
theorem measure_no_arrivals_ge [IsProbabilityMeasure P]
    (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (hind : iIndepFun X P) (t₀ : ℝ) {W : ℝ}
    (hW : 0 ≤ W) (k : ℕ) :
    ENNReal.ofReal (idleProb rate W) ≤ P {ω | ∀ i, (slotInput X t₀ W k ω i).1 = 0} := by
  have hΔ : iIndepFun (fun i ω => (slotInput X t₀ W k ω i).1) P :=
    hind.comp (fun _ x => x (t₀ + ((k + 1 : ℕ) : ℝ) * W) - x (t₀ + (k : ℝ) * W))
      fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hset : {ω | ∀ i, (slotInput X t₀ W k ω i).1 = 0}
      = ⋂ i, (fun ω => (slotInput X t₀ W k ω i).1) ⁻¹' {0} := by
    ext ω
    simp
  rw [hset, hΔ.meas_iInter fun i => ⟨{0}, measurableSet_singleton 0, rfl⟩, idleProb,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun i _ => ?_
  have hle : t₀ + (k : ℝ) * W ≤ t₀ + ((k + 1 : ℕ) : ℝ) * W := by
    push_cast
    nlinarith
  have hlaw := (hX i).law _ _ hle
  have hsub : t₀ + ((k + 1 : ℕ) : ℝ) * W - (t₀ + (k : ℝ) * W) = W := by push_cast; ring
  rw [hsub] at hlaw
  have h0 := pauseLaw_singleton_zero_ge (Real.toNNReal (rate i * W)) (μ i)
  rw [Real.coe_toNNReal _ (mul_nonneg (hX i).rate_nonneg hW), ← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0)] at h0
  exact h0

/-- The mean of the weight `q` with probability `x` and one otherwise, for `x` at least `π₀`. -/
theorem ofReal_mul_add_one_sub_le {q π₀ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {x : ℝ≥0∞}
    (hx : ENNReal.ofReal π₀ ≤ x) (hx1 : x ≤ 1) :
    ENNReal.ofReal q * x + (1 - x) ≤ ENNReal.ofReal (1 - (1 - q) * π₀) := by
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx1
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = ENNReal.ofReal y :=
    ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hxt).symm⟩
  have hπ : π₀ ≤ y := (ENNReal.ofReal_le_ofReal_iff hy0).1 hx
  have hy1 : y ≤ 1 := ENNReal.ofReal_le_one.1 hx1
  rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hy0,
    ← ENNReal.ofReal_add (mul_nonneg hq0 hy0) (sub_nonneg.2 hy1)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The mean weight of a slot at whose start every backlog is at most `Wd`.** -/
theorem lintegral_slotWeight_le [IsProbabilityMeasure P]
    (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) (t₀ : ℝ) {W : ℝ} (hW : 0 ≤ W) {Wd q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k : ℕ) {z : ι → ℝ} (hz : ∀ i, z i ≤ Wd) :
    ∫⁻ ω, slotWeight Wd q z (slotInput X t₀ W k ω) ∂P
      ≤ ENNReal.ofReal (1 - (1 - q) * idleProb rate W) := by
  classical
  have hE := aemeasurable_slotInput hX hXm t₀ hW k
  have _ : IsProbabilityMeasure (P.map (slotInput X t₀ W k)) :=
    (Measure.isProbabilityMeasure_map_iff hE).mpr inferInstance
  have hQ : MeasurableSet {e : ι → ℝ × ℝ | ∀ i, (e i).1 = 0} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have h2 : Measurable fun e : ι → ℝ × ℝ => e i := measurable_pi_apply i
    exact measurableSet_eq_fun h2.fst measurable_const
  have hf : Measurable fun e : ι → ℝ × ℝ => slotWeight Wd q z e :=
    (measurable_slotWeight Wd q).comp (measurable_const.prodMk measurable_id)
  have hpt : ∀ e : ι → ℝ × ℝ, slotWeight Wd q z e
      = {e : ι → ℝ × ℝ | ∀ i, (e i).1 = 0}.indicator (fun _ => ENNReal.ofReal q) e
        + {e : ι → ℝ × ℝ | ∀ i, (e i).1 = 0}ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) e := fun e => by
    by_cases he : ∀ i, (e i).1 = 0
    · have h1 : ∀ i, z i ≤ Wd ∧ (e i).1 = 0 := fun i => ⟨hz i, he i⟩
      rw [slotWeight, ite_eq_left h1, Set.indicator_of_mem he,
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 he), add_zero]
    · have h1 : ¬ ∀ i, z i ≤ Wd ∧ (e i).1 = 0 := fun h => he fun i => (h i).2
      rw [slotWeight, ite_eq_right h1, Set.indicator_of_notMem he,
        Set.indicator_of_mem (Set.mem_compl he), zero_add]
  have hx : ENNReal.ofReal (idleProb rate W)
      ≤ P.map (slotInput X t₀ W k) {e : ι → ℝ × ℝ | ∀ i, (e i).1 = 0} := by
    rw [Measure.map_apply_of_aemeasurable hE hQ]
    exact measure_no_arrivals_ge hX hind t₀ hW k
  rw [← lintegral_map' hf.aemeasurable hE]
  simp_rw [hpt]
  rw [lintegral_add_left ((measurable_const.indicator hQ)), lintegral_indicator_const hQ,
    lintegral_indicator_const hQ.compl, one_mul, prob_compl_eq_one_sub hQ]
  exact ofReal_mul_add_one_sub_le hq0 hq1 hx prob_le_one

/-- **The potential at the start.** -/
theorem lintegral_slotPotential_start_le [IsProbabilityMeasure P]
    (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (hXm : ∀ i, AEMeasurable (X i) P)
    {θ M : ℝ} (hμ : ∀ i, SubExpLaw (μ i) θ M) (hst : ∀ i, rate i * (M - 1) ≤ θ) (t₀ : ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : 2 * (Fintype.card ι : ℝ) * ε ≤ 1) :
    ∫⁻ ω, (1 + slotPotential ε θ (slotStart X t₀ ω)) ∂P ≤ 2 := by
  have hZ := aemeasurable_slotStart hX hXm t₀
  have haem : ∀ i, AEMeasurable (fun ω => ENNReal.ofReal ε
      * ENNReal.ofReal (Real.exp (θ / 2 * slotStart X t₀ ω i))) P := fun i =>
    have h2 : Measurable fun z : ι → ℝ => z i := measurable_pi_apply i
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul h2))).const_mul _).comp_aemeasurable hZ
  have hpt : ∀ ω, slotPotential ε θ (slotStart X t₀ ω)
      = ∑ i, ENNReal.ofReal ε * ENNReal.ofReal (Real.exp (θ / 2 * slotStart X t₀ ω i)) :=
    fun ω => by
      unfold slotPotential
      rw [ENNReal.ofReal_mul hε0, ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le,
        Finset.mul_sum]
  have hsum : ∑ i, ∫⁻ ω, ENNReal.ofReal ε
      * ENNReal.ofReal (Real.exp (θ / 2 * slotStart X t₀ ω i)) ∂P ≤ 1 := by
    calc ∑ i, ∫⁻ ω, ENNReal.ofReal ε
          * ENNReal.ofReal (Real.exp (θ / 2 * slotStart X t₀ ω i)) ∂P
        ≤ ∑ _i : ι, ENNReal.ofReal ε * 2 := Finset.sum_le_sum fun i _ => by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (lintegral_exp_half_backlogM_le_two (hX i) (hμ i) (hst i) t₀)
      _ = ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * ε) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul hε0, ← ENNReal.ofReal_natCast (Fintype.card ι),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
      _ ≤ 1 := ENNReal.ofReal_le_one.2 hε
  rw [lintegral_add_left' aemeasurable_const, lintegral_one, measure_univ]
  simp_rw [hpt]
  rw [lintegral_finsetSum' _ fun i _ => haem i]
  exact (add_le_add le_rfl hsum).trans_eq one_add_one_eq_two

/-- **One slot contracts the potential** times the weight of the slot. -/
theorem slot_drift [IsProbabilityMeasure P] [Nonempty ι]
    (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) {θ M : ℝ} (hμ : ∀ i, SubExpLaw (μ i) θ M)
    (hst : ∀ i, rate i * (M - 1) ≤ θ) {M' : ι → ℝ} (hμ' : ∀ i, SubExpLaw (μ i) (θ / 2) (M' i))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδi : ∀ i, δ ≤ θ / 2 - rate i * (M' i - 1)) {Wd Wu : ℝ}
    (hWd_ep : Real.exp (-δ * Wd) ≤ 1 / 4) (hWd : 0 < Wd) (hWu : 0 ≤ Wu)
    (hWdR : 2 / θ * Real.log (8 * (Fintype.card ι : ℝ)) ≤ Wd) (t₀ : ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) {p : ℝ} (hp : p = (1 - q) * idleProb rate (Wd + Wu) / 2) (k : ℕ)
    (z : ι → ℝ) :
    ∫⁻ ω, (1 + slotPotential (p / (8 * (Fintype.card ι : ℝ))) θ
          (slotStep (Wd + Wu) z (slotInput X t₀ (Wd + Wu) k ω)))
        * slotWeight Wd q z (slotInput X t₀ (Wd + Wu) k ω) ∂P
      ≤ ENNReal.ofReal (1 - p / 4)
        * (1 + slotPotential (p / (8 * (Fintype.card ι : ℝ))) θ z) := by
  have hθ : 0 < θ := (hμ (Classical.arbitrary ι)).θ_pos
  have hn : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.2 Fintype.card_pos
  have hW : 0 < Wd + Wu := by linarith
  have hidle0 : 0 < idleProb rate (Wd + Wu) := Finset.prod_pos fun i _ => Real.exp_pos _
  have hidle1 : idleProb rate (Wd + Wu) ≤ 1 :=
    idleProb_le_one (fun i => (hX i).rate_nonneg) hW.le
  have hp_pos : 0 < p := by rw [hp]; exact div_pos (mul_pos (sub_pos.2 hq1) hidle0) two_pos
  have hp2 : p ≤ 1 / 2 := by
    have : (1 - q) * idleProb rate (Wd + Wu) ≤ 1 * 1 :=
      mul_le_mul (sub_le_self 1 hq0) hidle1 hidle0.le zero_le_one
    rw [hp]
    linarith
  have hε0 : 0 ≤ p / (8 * (Fintype.card ι : ℝ)) := div_nonneg hp_pos.le (by linarith)
  have h2ε : 2 * (Fintype.card ι : ℝ) * (p / (8 * (Fintype.card ι : ℝ))) = p / 4 := by
    field_simp
    ring
  have hS_pos : 0 < ∑ i, Real.exp (θ / 2 * z i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hE := aemeasurable_slotInput hX hXm t₀ hW.le k
  let Vf : Ω → ℝ≥0∞ := fun ω => slotPotential (p / (8 * (Fintype.card ι : ℝ))) θ
    (slotStep (Wd + Wu) z (slotInput X t₀ (Wd + Wu) k ω))
  let Wf : Ω → ℝ≥0∞ := fun ω => slotWeight Wd q z (slotInput X t₀ (Wd + Wu) k ω)
  have haemW : AEMeasurable Wf P :=
    ((measurable_slotWeight Wd q).comp (measurable_const.prodMk measurable_id)).comp_aemeasurable
      hE
  have hw1 : ∀ ω, Wf ω ≤ 1 := fun ω => slotWeight_le_one Wd hq1.le z _
  have hB : ∫⁻ ω, Vf ω ∂P ≤ ENNReal.ofReal (1 / 4)
      * ENNReal.ofReal (p / (8 * (Fintype.card ι : ℝ)) * ∑ i, Real.exp (θ / 2 * z i))
      + ENNReal.ofReal (p / 4) := by
    have h := lintegral_slotPotential_step_le hX hXm hμ hst hμ' hδ_pos hδi hWd_ep
      (by linarith : Wd ≤ Wd + Wu) hW t₀ hε0 k z
    rw [h2ε, ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hε0 hS_pos.le))
      (by linarith), ENNReal.ofReal_mul (by norm_num)] at h
    exact h
  have hbig : ∫⁻ ω, (1 + Vf ω) * Wf ω ∂P ≤ 1 + ∫⁻ ω, Vf ω ∂P := by
    refine (lintegral_mono fun ω => mul_le_of_le_one_right' (hw1 ω)).trans_eq ?_
    rw [lintegral_add_left' aemeasurable_const, lintegral_one, measure_univ]
  have hsmall : ∑ i, Real.exp (θ / 2 * z i) ≤ 8 * (Fintype.card ι : ℝ) →
      ∫⁻ ω, (1 + Vf ω) * Wf ω ∂P ≤ ENNReal.ofReal (1 - p) + ∫⁻ ω, Vf ω ∂P := fun hS8 => by
    have hz : ∀ i, z i ≤ Wd := fun i => by
      have h1 : Real.exp (θ / 2 * z i) ≤ 8 * (Fintype.card ι : ℝ) :=
        (Finset.single_le_sum (f := fun i => Real.exp (θ / 2 * z i))
          (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans hS8
      have h2 : θ / 2 * z i ≤ Real.log (8 * (Fintype.card ι : ℝ)) :=
        (Real.le_log_iff_exp_le (by linarith)).2 h1
      have h3 : z i = 2 / θ * (θ / 2 * z i) := by field_simp
      rw [h3]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hWdR
    have hle : 1 - (1 - q) * idleProb rate (Wd + Wu) ≤ 1 - p := by
      have ha : 0 ≤ (1 - q) * idleProb rate (Wd + Wu) := mul_nonneg (by linarith) hidle0.le
      rw [hp]
      linarith
    have hWle := (lintegral_slotWeight_le hX hXm hind t₀ hW.le hq0 hq1.le k hz).trans
      (ENNReal.ofReal_le_ofReal hle)
    refine (lintegral_mono (g := fun ω => Wf ω + Vf ω) fun ω => ?_).trans ?_
    · change (1 + Vf ω) * Wf ω ≤ Wf ω + Vf ω
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right' (hw1 ω))
    · rw [lintegral_add_left' haemW]
      exact add_le_add hWle le_rfl
  exact lyapunov_drift_combine rfl (by linarith) hp_pos hp2 hS_pos hB (fun _ => hbig) hsmall

open Classical in
/-- **Few idle slots are unlikely** (`lintegral_prod_idleSlot_le`): for independent processes of
episodes that are stable, there is a time `Wd` such that, for slots of the length `Wd + Wu` from
any time on, the mean of `q` to the power of the number of idle slots among the first `N` is at
most `2 (1 - (1 - q) κ) ^ N`, with `κ` an eighth of `idleProb`. -/
theorem lintegral_prod_idleSlot_le [IsProbabilityMeasure P] [Nonempty ι]
    (hX : ∀ i, EpisodeProcess (rate i) (μ i) (X i) P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) {θ M : ℝ} (hμ : ∀ i, SubExpLaw (μ i) θ M)
    (hst : ∀ i, rate i * (M - 1) ≤ θ) :
    ∃ Wd : ℝ, 1 ≤ Wd ∧ ∀ Wu : ℝ, 0 ≤ Wu → ∀ t₀ q : ℝ, 0 ≤ q → q < 1 → ∀ N : ℕ,
      ∫⁻ ω, ∏ j ∈ Finset.range N,
          (if IdleSlot (fun i => X i ω) t₀ Wd Wu j then ENNReal.ofReal q else 1) ∂P
        ≤ 2 * ENNReal.ofReal (1 - (1 - q) * (idleProb rate (Wd + Wu) / 8)) ^ N := by
  have hθ : 0 < θ := (hμ (Classical.arbitrary ι)).θ_pos
  choose M' hμ' hst' using fun i => subExpLaw_half_strict (hμ i) (hX i).rate_nonneg (hst i)
  obtain ⟨δ, hδ_pos, hδi⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ θ / 2 - rate i * (M' i - 1) :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun i => θ / 2 - rate i * (M' i - 1),
      (Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (hst' i),
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨max 1 (max (Real.log 4 / δ) (2 / θ * Real.log (8 * (Fintype.card ι : ℝ)))),
    le_max_left _ _, fun Wu hWu t₀ q hq0 hq1 N => ?_⟩
  set Wd := max 1 (max (Real.log 4 / δ) (2 / θ * Real.log (8 * (Fintype.card ι : ℝ))))
  have hWd1 : 1 ≤ Wd := le_max_left _ _
  have hWd_ep : Real.exp (-δ * Wd) ≤ 1 / 4 := by
    have h1 : Real.log 4 ≤ Wd * δ :=
      (div_le_iff₀ hδ_pos).1 ((le_max_left _ _).trans (le_max_right _ _))
    calc Real.exp (-δ * Wd) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hWdR : 2 / θ * Real.log (8 * (Fintype.card ι : ℝ)) ≤ Wd :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hW : 0 ≤ Wd + Wu := by linarith
  have hn : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.2 Fintype.card_pos
  have hidle0 : 0 < idleProb rate (Wd + Wu) := Finset.prod_pos fun i _ => Real.exp_pos _
  have hidle1 : idleProb rate (Wd + Wu) ≤ 1 := idleProb_le_one (fun i => (hX i).rate_nonneg) hW
  set p : ℝ := (1 - q) * idleProb rate (Wd + Wu) / 2 with hp
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg (sub_nonneg.2 hq1.le) hidle0.le) two_pos.le
  have hp2 : p ≤ 1 / 2 := by
    have : (1 - q) * idleProb rate (Wd + Wu) ≤ 1 * 1 :=
      mul_le_mul (sub_le_self 1 hq0) hidle1 hidle0.le zero_le_one
    rw [hp]
    linarith
  have h2ε : 2 * (Fintype.card ι : ℝ) * (p / (8 * (Fintype.card ι : ℝ))) = p / 4 := by
    field_simp
    ring
  have hmain := lintegral_prod_weight_le (aemeasurable_slotStart hX hXm t₀)
    (fun j => aemeasurable_slotInput hX hXm t₀ hW j) (measurable_slotStep (Wd + Wu))
    (fun k => indepFun_slotInput hX hXm hind t₀ hW k)
    (measurable_slotPotential (p / (8 * (Fintype.card ι : ℝ))) θ) (measurable_slotWeight Wd q)
    (fun k z => slot_drift hX hXm hind hμ hst hμ' hδ_pos hδi hWd_ep (by linarith) hWu hWdR t₀
      hq0 hq1 hp k z) N
  have hinit := lintegral_slotPotential_start_le hX hXm hμ hst t₀
    (ε := p / (8 * (Fintype.card ι : ℝ))) (div_nonneg hp0 (by linarith))
    (by rw [h2ε]; linarith)
  have hγ : 1 - (1 - q) * (idleProb rate (Wd + Wu) / 8) = 1 - p / 4 := by rw [hp]; ring
  rw [hγ, mul_comm]
  exact (lintegral_mono fun ω => Finset.prod_le_prod fun j _ =>
    idleWeight_le_slotWeight hX t₀ (by linarith) hWu hq1.le ω j).trans
      (hmain.trans (mul_le_mul' le_rfl hinit))

end Idle

end Unisono.Solutions.Adaptive
