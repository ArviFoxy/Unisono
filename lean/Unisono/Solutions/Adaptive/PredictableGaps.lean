/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ErgodicBridgesV2

/-!
# Values read at predictable indices that exist only for some positions

Let `X 0, X 1, …` be independent draws with law `μ`, each independent of the
information `G` and of the draws before it. For every position `b` a set `K b` of
values of `G` says whether the position is **kept**. For a kept position an index
`Q b` is chosen; the index is *predictable* (whether `Q b = j` is decided by `G` and
the draws before `j`, up to an event of probability zero) and almost surely strictly
increasing along the kept positions. Nothing is assumed about `Q b` at a position that
is not kept.

The sequence that carries `X (Q b)` at each kept position and a fixed value elsewhere
then has, jointly with `G`, the same law as the sequence that carries `X b` at each
kept position (`map_keptEval_eq`).

This is optional skipping for a sender that numbers only the messages it sends: a
bound proven for the draws at the fixed indices `0, 1, 2, …` holds for the draws at the
indices the sender really used.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open Unisono.Solutions.Optimal.V2 (pastOf comap_pastOf_mono measurableSet_eval_pastOf)

section KeptIndices

variable {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]

open Classical in
/-- The sequence that carries `X (Q b)` at each kept position `b` (one with
`G ω ∈ K b`) and the fixed value `dflt` at every other position. -/
def keptEval (K : ℕ → Set γ) (dflt : α) (G : Ω → γ) (X : Ω → ℕ → α) (Q : ℕ → Ω → ℕ)
    (ω : Ω) (b : ℕ) : α :=
  if G ω ∈ K b then X ω (Q b ω) else dflt

omit [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ] in
theorem keptEval_of_mem {K : ℕ → Set γ} {dflt : α} {G : Ω → γ} {X : Ω → ℕ → α}
    {Q : ℕ → Ω → ℕ} {ω : Ω} {b : ℕ} (h : G ω ∈ K b) :
    keptEval K dflt G X Q ω b = X ω (Q b ω) := ite_eq_left h

omit [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ] in
theorem keptEval_of_notMem {K : ℕ → Set γ} {dflt : α} {G : Ω → γ} {X : Ω → ℕ → α}
    {Q : ℕ → Ω → ℕ} {ω : Ω} {b : ℕ} (h : G ω ∉ K b) :
    keptEval K dflt G X Q ω b = dflt := ite_eq_right h

/-- The indices `Q b` are predictable at the kept positions and strictly increasing
along them, both up to an event of probability zero. -/
structure KeptPredictable (P : Measure Ω) (K : ℕ → Set γ) (G : Ω → γ) (X : Ω → ℕ → α)
    (Q : ℕ → Ω → ℕ) : Prop where
  /-- Whether a position is kept and has index `j` is, up to an event of probability
  zero, decided by `G` and the draws before `j`. -/
  pred : ∀ b j, ∃ S, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] S
    ∧ S =ᵐ[P] (G ⁻¹' K b ∩ {ω | Q b ω = j} : Set Ω)
  /-- Almost surely the indices increase strictly along the kept positions. -/
  mono : ∀ᵐ ω ∂P, ∀ b b', b < b' → G ω ∈ K b → G ω ∈ K b' → Q b ω < Q b' ω

/-- The fixed indices `Q b = b` are predictable and increasing. -/
theorem keptPredictable_id (P : Measure Ω) {K : ℕ → Set γ} (hK : ∀ b, MeasurableSet (K b))
    (G : Ω → γ) (X : Ω → ℕ → α) : KeptPredictable P K G X (fun b _ => b) where
  pred b j := by
    refine ⟨_, ?_, Filter.EventuallyEqSet.rfl⟩
    have hpast : MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance]
        (G ⁻¹' K b) :=
      MeasurableSpace.measurableSet_comap.mpr
        ⟨K b ×ˢ Set.univ, (hK b).prod MeasurableSet.univ, by ext ω; simp [pastOf]⟩
    by_cases h : b = j
    · have : {ω : Ω | b = j} = Set.univ := by ext; simp [h]
      rw [this, Set.inter_univ]; exact hpast
    · have : {ω : Ω | b = j} = ∅ := by ext; simp [h]
      rw [this, Set.inter_empty]
      exact @MeasurableSet.empty Ω (MeasurableSpace.comap (pastOf G X j) inferInstance)
  mono := Filter.Eventually.of_forall fun _ _ _ h _ _ => h

variable {P : Measure Ω} {μ : Measure α}
  {G : Ω → γ} {X : Ω → ℕ → α} {K : ℕ → Set γ} {dflt : α}

/-- The sequence read at the chosen indices is almost everywhere measurable. -/
theorem aemeasurable_keptEval (hG : AEMeasurable G P) (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hK : ∀ b, MeasurableSet (K b)) {Q : ℕ → Ω → ℕ} (hQ : KeptPredictable P K G X Q) :
    AEMeasurable (keptEval K dflt G X Q) P := by
  classical
  have hpast : ∀ j, AEMeasurable (pastOf G X j) P := fun j =>
    hG.prodMk (aemeasurable_pi_iff.mpr fun i => (hX i).aemeasurable)
  have hnull : ∀ j S, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] S →
      NullMeasurableSet S P := fun j S hS => by
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    exact (hpast j).nullMeasurable hT
  refine aemeasurable_pi_iff.mpr fun b => ?_
  set Q' : Ω → ℕ := fun ω => if G ω ∈ K b then Q b ω else 0
  have hQm : AEMeasurable Q' P := by
    refine NullMeasurable.aemeasurable fun s _ => ?_
    have heq : Q' ⁻¹' s = (⋃ j ∈ s, (G ⁻¹' K b ∩ {ω | Q b ω = j}))
        ∪ ((G ⁻¹' K b)ᶜ ∩ {_ω | 0 ∈ s}) := by
      ext ω
      by_cases hk : G ω ∈ K b <;> simp [Q', hk]
    rw [heq]
    refine (NullMeasurableSet.biUnion (Set.to_countable s) fun j _ => ?_).union
      ((hG.nullMeasurable (hK b)).compl.inter (MeasurableSet.const _).nullMeasurableSet)
    obtain ⟨S, hS, hSe⟩ := hQ.pred b j
    exact (hnull j S hS).congr hSe
  have hproj : AEMeasurable (fun ω => (Q' ω, fun j => X ω j)) P :=
    hQm.prodMk (aemeasurable_pi_iff.mpr fun j => (hX j).aemeasurable)
  have heval : Measurable fun p : ℕ × (ℕ → α) => p.2 p.1 :=
    measurable_from_prod_countable_right fun j => measurable_pi_apply j
  have hψ : Measurable fun p : γ × α => if p.1 ∈ K b then p.2 else dflt :=
    Measurable.ite (measurable_fst (hK b)) measurable_snd measurable_const
  have hcomp := hψ.comp_aemeasurable (hG.prodMk (heval.comp_aemeasurable hproj))
  refine hcomp.congr (Filter.Eventually.of_forall fun ω => ?_)
  by_cases hk : G ω ∈ K b <;> simp [keptEval, Q', hk]

/-- **One more kept position.** On information in `B ⊆ K n`, requiring the value at
position `n` to lie in `A n` multiplies the probability by `μ (A n)`. -/
theorem measure_keptEval_succ_of_kept (hG : AEMeasurable G P)
    (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hind : ∀ j, IndepFun (fun ω => X ω j) (pastOf G X j) P)
    (hK : ∀ b, MeasurableSet (K b)) {Q : ℕ → Ω → ℕ} (hQ : KeptPredictable P K G X Q)
    {B : Set γ} (hB : MeasurableSet B) (n : ℕ) (hBK : B ⊆ K n) {A : ℕ → Set α}
    (hA : ∀ b, MeasurableSet (A b)) :
    P (G ⁻¹' B ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b})
      = P (G ⁻¹' B ∩ {ω | ∀ b < n, keptEval K dflt G X Q ω b ∈ A b}) * μ (A n) := by
  have hpast : ∀ j, AEMeasurable (pastOf G X j) P := fun j =>
    hG.prodMk (aemeasurable_pi_iff.mpr fun i => (hX i).aemeasurable)
  have hnull : ∀ j S, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] S →
      NullMeasurableSet S P := fun j S hS => by
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    exact (hpast j).nullMeasurable hT
  have hG_past : ∀ j (T : Set γ), MeasurableSet T →
      MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] (G ⁻¹' T) :=
    fun j T hT => MeasurableSpace.measurableSet_comap.mpr
      ⟨T ×ˢ Set.univ, hT.prod MeasurableSet.univ, by ext ω; simp [pastOf]⟩
  set E := G ⁻¹' B ∩ {ω | ∀ b < n, keptEval K dflt G X Q ω b ∈ A b} with hE
  choose S hSm hSe using hQ.pred
  have hgood : ∀ᵐ ω ∂P, (∀ b b', b < b' → G ω ∈ K b → G ω ∈ K b' → Q b ω < Q b' ω)
      ∧ ∀ b i, (ω ∈ S b i ↔ G ω ∈ K b ∧ Q b ω = i) := by
    refine hQ.mono.and (ae_all_iff.mpr fun b => ae_all_iff.mpr fun i => ?_)
    filter_upwards [Filter.eventuallyEqSet_iff.mp (hSe b i)] with ω hω
    exact hω
  -- Up to an event of probability zero, `{Q n = j} ∩ E` is decided by the past of `j`.
  have hT : ∀ j, ∃ T, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] T
      ∧ T =ᵐ[P] ({ω | Q n ω = j} ∩ E : Set Ω) := by
    intro j
    refine ⟨(S n j ∩ G ⁻¹' B) ∩ ⋂ b ∈ Finset.range n,
        (((G ⁻¹' K b)ᶜ ∩ {_ω | dflt ∈ A b}) ∪ ⋃ i ∈ Finset.range j,
          (S b i ∩ {ω | X ω i ∈ A b})), ?_, ?_⟩
    · refine ((hSm n j).inter (hG_past j B hB)).inter
        (Finset.measurableSet_biInter _ fun b _ => ?_)
      refine ((hG_past j _ (hK b)).compl.inter (MeasurableSet.const _)).union
        (Finset.measurableSet_biUnion _ fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      exact (comap_pastOf_mono G X hi'.le _ (hSm b i)).inter
        (measurableSet_eval_pastOf G X hi' (hA b))
    · refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hgood] with ω ⟨hmono, hS⟩
      simp only [hE, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter,
        Set.mem_iUnion, Finset.mem_range, Set.mem_union, Set.mem_compl_iff, hS]
      constructor
      · rintro ⟨⟨⟨-, hj⟩, hBg⟩, h⟩
        refine ⟨hj, hBg, fun b hb => ?_⟩
        rcases h b hb with ⟨hk, hd⟩ | ⟨i, -, ⟨hk, hi⟩, hx⟩
        · rw [keptEval_of_notMem hk]; exact hd
        · rw [keptEval_of_mem hk, hi]; exact hx
      · rintro ⟨hj, hBg, h⟩
        refine ⟨⟨⟨hBK hBg, hj⟩, hBg⟩, fun b hb => ?_⟩
        by_cases hk : G ω ∈ K b
        · refine Or.inr ⟨Q b ω, hj ▸ hmono b n hb hk (hBK hBg), ⟨hk, rfl⟩, ?_⟩
          have := h b hb
          rwa [keptEval_of_mem hk] at this
        · refine Or.inl ⟨hk, ?_⟩
          have := h b hb
          rwa [keptEval_of_notMem hk] at this
  choose T hTm hTe using hT
  have hS : ∀ j, NullMeasurableSet ({ω | Q n ω = j} ∩ E) P := fun j =>
    (hnull j _ (hTm j)).congr (hTe j)
  have hdisj : Pairwise (Function.onFun Disjoint fun j => {ω | Q n ω = j} ∩ E) :=
    fun a b hab => Set.disjoint_left.mpr fun ω ha hb => hab (ha.1.symm.trans hb.1)
  have hsplit : G ⁻¹' B ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b}
      = ⋃ j, ({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n := by
    ext ω
    simp only [hE, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hBg, h⟩
      refine ⟨Q n ω, ⟨rfl, hBg, fun b hb => h b (Nat.lt_succ_of_lt hb)⟩, ?_⟩
      have := h n (Nat.lt_succ_self n)
      rwa [keptEval_of_mem (hBK hBg)] at this
    · rintro ⟨j, ⟨hj, hBg, h⟩, hx⟩
      refine ⟨hBg, fun b hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
      · exact h b hb
      · rw [keptEval_of_mem (hBK hBg), hj]; exact hx
  have hE_eq : E = ⋃ j, {ω | Q n ω = j} ∩ E := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨Q n ω, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hterm : ∀ j, P (({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n)
      = P ({ω | Q n ω = j} ∩ E) * μ (A n) := fun j => by
    have h1 : (({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n : Set Ω)
        =ᵐ[P] (T j ∩ (fun ω => X ω j) ⁻¹' A n : Set Ω) :=
      ae_eq_set_inter (hTe j).symm Filter.EventuallyEqSet.rfl
    rw [measure_congr h1, ← measure_congr (hTe j)]
    obtain ⟨T', hT', hTeq⟩ := MeasurableSpace.measurableSet_comap.mp (hTm j)
    rw [← hTeq, Set.inter_comm, (hind j).measure_inter_preimage_eq_mul _ _ (hA n) hT',
      ← Measure.map_apply_of_aemeasurable (hX j).aemeasurable (hA n), (hX j).map_eq,
      mul_comm]
  rw [hsplit, measure_iUnion₀ ((hdisj.mono fun a b h =>
      h.mono Set.inter_subset_left Set.inter_subset_left).mono fun _ _ h => h.aedisjoint)
    (fun j => (hS j).inter ((hX j).aemeasurable.nullMeasurable (hA n)))]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint)
    (fun j => hS j), ← hE_eq]

omit [MeasurableSpace α] [MeasurableSpace γ] in
/-- **One more position that is not kept.** On information in `B` disjoint from `K n`
the value at position `n` is the fixed value. -/
theorem measure_keptEval_succ_of_not_kept {Q : ℕ → Ω → ℕ} {B : Set γ} (n : ℕ)
    (hBK : Disjoint B (K n)) (A : ℕ → Set α) :
    P (G ⁻¹' B ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b})
      = P ((G ⁻¹' B ∩ {ω | ∀ b < n, keptEval K dflt G X Q ω b ∈ A b}) ∩ {_ω | dflt ∈ A n}) := by
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hBg, h⟩
    refine ⟨⟨hBg, fun b hb => h b (Nat.lt_succ_of_lt hb)⟩, ?_⟩
    have := h n (Nat.lt_succ_self n)
    rwa [keptEval_of_notMem (Set.disjoint_left.mp hBK hBg)] at this
  · rintro ⟨⟨hBg, h⟩, hd⟩
    refine ⟨hBg, fun b hb => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · exact h b hb
    · rw [keptEval_of_notMem (Set.disjoint_left.mp hBK hBg)]; exact hd

/-- Two families of predictable increasing indices give the same probability to every
event that fixes the information and the values at the first `n` positions. -/
theorem measure_keptEval_prefix_eq (hG : AEMeasurable G P)
    (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hind : ∀ j, IndepFun (fun ω => X ω j) (pastOf G X j) P)
    (hK : ∀ b, MeasurableSet (K b)) {Q Q' : ℕ → Ω → ℕ} (hQ : KeptPredictable P K G X Q)
    (hQ' : KeptPredictable P K G X Q') {A : ℕ → Set α} (hA : ∀ b, MeasurableSet (A b)) (n : ℕ)
    {B : Set γ} (hB : MeasurableSet B) :
    P (G ⁻¹' B ∩ {ω | ∀ b < n, keptEval K dflt G X Q ω b ∈ A b})
      = P (G ⁻¹' B ∩ {ω | ∀ b < n, keptEval K dflt G X Q' ω b ∈ A b}) := by
  classical
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
      have hcut : ∀ (Q : ℕ → Ω → ℕ),
          P (G ⁻¹' B ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b})
            = P (G ⁻¹' (B ∩ K n) ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b})
              + P (G ⁻¹' (B \ K n) ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b}) := by
        intro Q
        rw [← measure_inter_add_sdiff₀
          (G ⁻¹' B ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b})
          (hG.nullMeasurable (hK n))]
        congr 2
        · ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
        · ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff]
          tauto
      have hnot : ∀ (Q : ℕ → Ω → ℕ),
          P (G ⁻¹' (B \ K n) ∩ {ω | ∀ b < n + 1, keptEval K dflt G X Q ω b ∈ A b})
            = P (G ⁻¹' (if dflt ∈ A n then B \ K n else ∅)
                ∩ {ω | ∀ b < n, keptEval K dflt G X Q ω b ∈ A b}) := by
        intro Q
        rw [measure_keptEval_succ_of_not_kept n Set.disjoint_sdiff_left A]
        congr 1
        by_cases hd : dflt ∈ A n <;> simp [hd]
      have hBd : MeasurableSet (if dflt ∈ A n then B \ K n else ∅) := by
        split_ifs
        · exact hB.diff (hK n)
        · exact MeasurableSet.empty
      rw [hcut Q, hcut Q',
        measure_keptEval_succ_of_kept hG hX hind hK hQ (hB.inter (hK n)) n
          Set.inter_subset_right hA,
        measure_keptEval_succ_of_kept hG hX hind hK hQ' (hB.inter (hK n)) n
          Set.inter_subset_right hA,
        hnot Q, hnot Q', ih (hB.inter (hK n)), ih hBd]

/-- **Same joint law for two families of indices.** The information together with the
sequence read at predictable increasing indices has the same law for any two such
families of indices. -/
theorem map_keptEval_eq_of_keptPredictable [IsFiniteMeasure P] (hG : AEMeasurable G P)
    (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hind : ∀ j, IndepFun (fun ω => X ω j) (pastOf G X j) P)
    (hK : ∀ b, MeasurableSet (K b)) {Q Q' : ℕ → Ω → ℕ} (hQ : KeptPredictable P K G X Q)
    (hQ' : KeptPredictable P K G X Q') :
    P.map (fun ω => (G ω, keptEval K dflt G X Q ω))
      = P.map (fun ω => (G ω, keptEval K dflt G X Q' ω)) := by
  have hZ := aemeasurable_keptEval (dflt := dflt) hG hX hK hQ
  have hZ' := aemeasurable_keptEval (dflt := dflt) hG hX hK hQ'
  -- For fixed information `B`, the two laws of the sequence agree on every box.
  have hbox : ∀ B : Set γ, MeasurableSet B →
      (P.restrict (G ⁻¹' B)).map (keptEval K dflt G X Q)
        = (P.restrict (G ⁻¹' B)).map (keptEval K dflt G X Q') := by
    intro B hB
    have hZr := hZ.mono_measure (Measure.restrict_le_self (s := G ⁻¹' B))
    have hZr' := hZ'.mono_measure (Measure.restrict_le_self (s := G ⁻¹' B))
    refine ext_of_generate_finite (squareCylinders fun _ : ℕ => {s : Set α | MeasurableSet s})
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        fun _ => MeasurableSet.univ) ?_ ?_
    · rintro S ⟨s, t, ht, rfl⟩
      have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
      have hmeas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
        MeasurableSet.pi s.countable_toSet fun i _ => ht' i
      rw [Measure.map_apply_of_aemeasurable hZr hmeas,
        Measure.map_apply_of_aemeasurable hZr' hmeas,
        Measure.restrict_apply₀' (hG.nullMeasurable hB),
        Measure.restrict_apply₀' (hG.nullMeasurable hB)]
      classical
      set n := s.sup id + 1
      let A : ℕ → Set α := fun b => if b ∈ s then t b else Set.univ
      have hAm : ∀ b, MeasurableSet (A b) := fun b => by
        dsimp only [A]; split_ifs
        · exact ht' b
        · exact MeasurableSet.univ
      have hset : ∀ Q : ℕ → Ω → ℕ, keptEval K dflt G X Q ⁻¹' Set.pi (↑s) t ∩ G ⁻¹' B
          = G ⁻¹' B ∩ {ω | ∀ b < n, keptEval K dflt G X Q ω b ∈ A b} := by
        intro Q
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
          Set.mem_ofPred_eq, A]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, fun b _ => ?_⟩
          split_ifs with hb
          · exact h1 b hb
          · exact Set.mem_univ _
        · rintro ⟨h2, h1⟩
          refine ⟨fun b hb => ?_, h2⟩
          have hbn : b < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hb)
          have := h1 b hbn
          rwa [ite_eq_left hb] at this
      rw [hset Q, hset Q']
      exact measure_keptEval_prefix_eq hG hX hind hK hQ hQ' hAm n hB
    · rw [Measure.map_apply_of_aemeasurable hZr MeasurableSet.univ,
        Measure.map_apply_of_aemeasurable hZr' MeasurableSet.univ]
      rfl
  refine Measure.ext_prod fun {B C} hB hC => ?_
  have h : (P.restrict (G ⁻¹' B)).map (keptEval K dflt G X Q) C
      = (P.restrict (G ⁻¹' B)).map (keptEval K dflt G X Q') C := by rw [hbox B hB]
  rw [Measure.map_apply_of_aemeasurable
      (hZ.mono_measure (Measure.restrict_le_self (s := G ⁻¹' B))) hC,
    Measure.map_apply_of_aemeasurable
      (hZ'.mono_measure (Measure.restrict_le_self (s := G ⁻¹' B))) hC,
    Measure.restrict_apply₀' (hG.nullMeasurable hB),
    Measure.restrict_apply₀' (hG.nullMeasurable hB)] at h
  rw [Measure.map_apply_of_aemeasurable (hG.prodMk hZ) (hB.prod hC),
    Measure.map_apply_of_aemeasurable (hG.prodMk hZ') (hB.prod hC)]
  have hpre : ∀ Q : ℕ → Ω → ℕ, (fun ω => (G ω, keptEval K dflt G X Q ω)) ⁻¹' (B ×ˢ C)
      = keptEval K dflt G X Q ⁻¹' C ∩ G ⁻¹' B := fun Q => by
    ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]; tauto
  rw [hpre Q, hpre Q']
  exact h

/-- **Optional skipping for indices that exist only at kept positions.** The
information together with the sequence read at predictable increasing indices has the
same law as the information together with the sequence read at the fixed indices
`0, 1, 2, …`. -/
theorem map_keptEval_eq [IsFiniteMeasure P] (hG : AEMeasurable G P)
    (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hind : ∀ j, IndepFun (fun ω => X ω j) (pastOf G X j) P)
    (hK : ∀ b, MeasurableSet (K b)) {Q : ℕ → Ω → ℕ} (hQ : KeptPredictable P K G X Q) :
    P.map (fun ω => (G ω, keptEval K dflt G X Q ω))
      = P.map (fun ω => (G ω, keptEval K dflt G X (fun b _ => b) ω)) :=
  map_keptEval_eq_of_keptPredictable hG hX hind hK hQ (keptPredictable_id P hK G X)

end KeptIndices

end Unisono.Solutions.Adaptive
