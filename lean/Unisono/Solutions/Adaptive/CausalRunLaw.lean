/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.OptionalSkipping
public import Unisono.Spec.Models.StreamingCodedMeasurable

/-!
# The law of the draws a run consumes

A run of a solution in the streaming world sends messages on the links between hosts. Its
message number `q` on the link `(i, j)` consumes two draws of the prior: the extra jitter
`pktJitter i j q` and the drop `dropped i j q`. A run chooses when and on which links to send
from what it has seen, so the draws it consumes are read at random indices. This file proves that
the draws read at indices chosen without looking ahead are independent, with the laws of the
prior, and independent of the rest of the draw.

* `hasLaw_stepConsumed_fin`, `indep_stepConsumed_fin`: for i.i.d. sequences `X ℓ` indexed by a
  finite set of links, independent of each other and of a σ-algebra `m₀`, the draws read at
  count vectors `N k` that are decided by `m₀` and the draws below them (`sigmaBelow`) have the
  product law and are independent of `m₀`.
* `statesM_eq_of_maskDraw_eq`, `codedStatesM_eq_of_maskDraw_eq`: a run reads only the draws of
  the messages it has sent. Two draws that agree once the draws of the messages `q ≥ c (i, j)`
  are replaced by fixed values (`maskDraw c`) give the same run for as long as the run has sent
  at most `c (i, j)` messages on each link `(i, j)`.
* `streaming_stopping_pktJitter_dropped_iid_of_prior`: the one-link result of
  `OptionalSkipping` under the prior alone, without measurability of the draw.
* `streaming_causalCounts_iid`, `streaming_codedRun_stepConsumed_iid`: the draws at causal count
  vectors, in particular those a coded run consumes after its stopping steps, are i.i.d. with the
  laws of the prior and independent of the draw with the draws of all messages replaced.

The prior makes the draw only almost everywhere measurable, and some of its fields repeat others.
The proofs therefore work on the space of the parts of the draw (`PartsSpace`), where the parts
are independent coordinates and the draw is rebuilt by `Draw.ofParts`, and carry the results back
along `partsOf`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
/-! ## Draws from several sequences at predictable count vectors -/

section MultiIndex

variable {Ω ι α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {P : Measure Ω}

/-- An event is the disjoint union of its parts on which a random element of a countable type
takes each of its values. -/
theorem measure_eq_tsum_inter_eq_of_countable {κ : Type*} [Countable κ] {G : Set Ω}
    {q : Ω → κ} (hG : ∀ c, MeasurableSet (G ∩ {ω | q ω = c})) :
    P G = ∑' c, P (G ∩ {ω | q ω = c}) := by
  have hset : G = ⋃ c, G ∩ {ω | q ω = c} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨q ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  conv_lhs => rw [hset]
  exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun ω ha hb =>
    hab ((show q ω = a from ha.2).symm.trans (show q ω = b from hb.2))) hG

/-- **One draw at a predictable count vector** (`measure_inter_eval_counts_eq`). Let `𝒢 c` be
what is known once `c ℓ` draws of each sequence `ℓ` are read, with the next draw `X ℓ (c ℓ)` of
each sequence independent of it and of law `μ ℓ`. If, for every `c`, the part of an event `G` on
which the count vector `q` is `c` is known at `c`, the probability that `G` happens and the next
draw of the sequence `ℓ` at `q` lies in `A` is `P G * μ ℓ A`. -/
theorem measure_inter_eval_counts_eq [Finite ι] (𝒢 : (ι → ℕ) → MeasurableSpace Ω)
    (h𝒢 : ∀ c, 𝒢 c ≤ mΩ) {X : ι → ℕ → Ω → α} (hX : ∀ ℓ q, Measurable (X ℓ q))
    (hind : ∀ c ℓ, Indep (MeasurableSpace.comap (X ℓ (c ℓ)) inferInstance) (𝒢 c) P)
    {μ : ι → Measure α} (hlaw : ∀ ℓ q, P.map (X ℓ q) = μ ℓ) {q : Ω → ι → ℕ} {G : Set Ω}
    (hG : ∀ c, MeasurableSet[𝒢 c] (G ∩ {ω | q ω = c})) (ℓ : ι) {A : Set α}
    (hA : MeasurableSet A) :
    P (G ∩ {ω | X ℓ (q ω ℓ) ω ∈ A}) = P G * μ ℓ A := by
  have hset : G ∩ {ω | X ℓ (q ω ℓ) ω ∈ A} = ⋃ c, (G ∩ {ω | q ω = c}) ∩ X ℓ (c ℓ) ⁻¹' A := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro h
      exact ⟨q ω, ⟨h.1, rfl⟩, h.2⟩
    · rintro ⟨c, ⟨h1, rfl⟩, h3⟩
      exact ⟨h1, h3⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun c => (G ∩ {ω | q ω = c}) ∩ X ℓ (c ℓ) ⁻¹' A) :=
    fun a b hab => Set.disjoint_left.mpr fun ω ha hb =>
      hab ((show q ω = a from ha.1.2).symm.trans (show q ω = b from hb.1.2))
  have hterm : ∀ c, P ((G ∩ {ω | q ω = c}) ∩ X ℓ (c ℓ) ⁻¹' A)
      = P (G ∩ {ω | q ω = c}) * μ ℓ A := fun c => by
    rw [Set.inter_comm (G ∩ {ω | q ω = c}) (X ℓ (c ℓ) ⁻¹' A),
      (Indep_iff _ _ _).1 (hind c ℓ) _ _ ⟨A, hA, rfl⟩ (hG c), mul_comm, ← hlaw ℓ (c ℓ),
      Measure.map_apply (hX ℓ (c ℓ)) hA]
  rw [hset, measure_iUnion hdisj fun c => (h𝒢 c _ (hG c)).inter (hX ℓ (c ℓ) hA)]
  simp only [hterm]
  rw [ENNReal.tsum_mul_right, ← measure_eq_tsum_inter_eq_of_countable fun c => h𝒢 c _ (hG c)]

/-- If each count vector lies below the next, strictly in the sequence `L k` read at it, then
each lies below all later ones, strictly in `L k`. -/
theorem counts_lt_of_lt {N : ℕ → Ω → ι → ℕ} {L : ℕ → ι}
    (hN : ∀ k ω, N k ω ≤ N (k + 1) ω ∧ N k ω (L k) < N (k + 1) ω (L k)) (ω : Ω) {k K : ℕ}
    (hkK : k < K) : N k ω ≤ N K ω ∧ N k ω (L k) < N K ω (L k) := by
  induction K with
  | zero => exact absurd hkK (Nat.not_lt_zero k)
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkK with h | h
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨h1.trans (hN K ω).1, lt_of_lt_of_le h2 ((hN K ω).1 (L k))⟩
    · subst h
      exact hN k ω

/-- **What is known at the `K`-th count vector.** If an event `F` is known at the start, the
event that `F` happens and the draws at the first `K` count vectors lie in given sets, restricted
to the `K`-th count vector being `c`, is known at `c`: the earlier count vectors lie below `c`,
strictly in the sequence read at each. -/
theorem measurableSet_counts_inter_eq [Finite ι] (𝒢 : (ι → ℕ) → MeasurableSpace Ω)
    (h𝒢mono : Monotone 𝒢) {X : ι → ℕ → Ω → α}
    (hX𝒢 : ∀ ℓ q c, q < c ℓ → Measurable[𝒢 c] (X ℓ q)) {N : ℕ → Ω → ι → ℕ} {L : ℕ → ι}
    (hN : ∀ k c, MeasurableSet[𝒢 c] {ω | N k ω = c})
    (hNmono : ∀ k ω, N k ω ≤ N (k + 1) ω ∧ N k ω (L k) < N (k + 1) ω (L k))
    {F : Set Ω} (hF : MeasurableSet[𝒢 0] F) {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    (K : ℕ) (c : ι → ℕ) :
    MeasurableSet[𝒢 c] ((F ∩ ⋂ k ∈ Finset.range K, {ω | X (L k) (N k ω (L k)) ω ∈ A k})
      ∩ {ω | N K ω = c}) := by
  have hset : (F ∩ ⋂ k ∈ Finset.range K, {ω | X (L k) (N k ω (L k)) ω ∈ A k})
        ∩ {ω | N K ω = c}
      = (F ∩ {ω | N K ω = c}) ∩ ⋂ k ∈ Finset.range K,
        ⋃ m ∈ {m : ι → ℕ | m ≤ c ∧ m (L k) < c (L k)},
          ({ω | N k ω = m} ∩ X (L k) (m (L k)) ⁻¹' A k) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_preimage, Finset.mem_range]
    constructor
    · rintro ⟨⟨hF, hk⟩, hK⟩
      refine ⟨⟨hF, hK⟩, fun k hkK => ⟨N k ω, ?_, rfl, hk k hkK⟩⟩
      rw [← hK]
      exact counts_lt_of_lt hNmono ω hkK
    · rintro ⟨⟨hF, hK⟩, hk⟩
      refine ⟨⟨hF, fun k hkK => ?_⟩, hK⟩
      obtain ⟨m, -, hm, hAm⟩ := hk k hkK
      rw [hm]
      exact hAm
  rw [hset]
  refine ((h𝒢mono (fun ℓ => Nat.zero_le (c ℓ)) _ hF).inter (hN K c)).inter
    (Finset.measurableSet_biInter _ fun k _ =>
      MeasurableSet.biUnion (Set.to_countable _) fun m hm => ?_)
  exact (h𝒢mono hm.1 _ (hN k m)).inter (hX𝒢 (L k) (m (L k)) c hm.2 (hA k))

/-- **Draws at predictable count vectors are independent with the laws of their sequences**
(`measure_iInter_counts_eq`). Let `𝒢 c` be what is known once `c ℓ` draws of each sequence `ℓ`
are read: monotone in `c`, with `X ℓ q` known once more than `q` draws of `ℓ` are, and the next
draw `X ℓ (c ℓ)` independent of `𝒢 c` with law `μ ℓ`. Let the count vectors `N 0, N 1, …` be
predictable (`{N k = c}` is known at `c`) and grow, the `k`-th strictly in the sequence `L k` it
reads. Then the probability that an event `F` known at the start happens and the draw at each
of the first `K` count vectors lies in `A k` is `P F` times the product of the
`μ (L k) (A k)`. -/
theorem measure_iInter_counts_eq [Finite ι] (𝒢 : (ι → ℕ) → MeasurableSpace Ω)
    (h𝒢mono : Monotone 𝒢) (h𝒢 : ∀ c, 𝒢 c ≤ mΩ) {X : ι → ℕ → Ω → α}
    (hX𝒢 : ∀ ℓ q c, q < c ℓ → Measurable[𝒢 c] (X ℓ q))
    (hind : ∀ c ℓ, Indep (MeasurableSpace.comap (X ℓ (c ℓ)) inferInstance) (𝒢 c) P)
    {μ : ι → Measure α} (hlaw : ∀ ℓ q, P.map (X ℓ q) = μ ℓ) {N : ℕ → Ω → ι → ℕ} {L : ℕ → ι}
    (hN : ∀ k c, MeasurableSet[𝒢 c] {ω | N k ω = c})
    (hNmono : ∀ k ω, N k ω ≤ N (k + 1) ω ∧ N k ω (L k) < N (k + 1) ω (L k))
    {F : Set Ω} (hF : MeasurableSet[𝒢 0] F) {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    (K : ℕ) :
    P (F ∩ ⋂ k ∈ Finset.range K, {ω | X (L k) (N k ω (L k)) ω ∈ A k})
      = P F * ∏ k ∈ Finset.range K, μ (L k) (A k) := by
  have hX : ∀ ℓ q, Measurable (X ℓ q) := fun ℓ q =>
    (hX𝒢 ℓ q (fun _ => q + 1) (Nat.lt_succ_self q)).mono (h𝒢 _) le_rfl
  induction K with
  | zero => simp only [Finset.range_zero, Finset.notMem_empty, isEmpty_Prop, not_false_eq_true,
      Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ, Finset.prod_empty, mul_one]
  | succ K ih =>
    rw [inter_biInter_range_succ, Finset.prod_range_succ, ← mul_assoc, ← ih]
    exact measure_inter_eval_counts_eq 𝒢 h𝒢 hX hind hlaw
      (measurableSet_counts_inter_eq 𝒢 h𝒢mono hX𝒢 hN hNmono hF hA K) (L K) (hA K)

omit [MeasurableSpace α] in
/-- The values `Z k`, `k < K`, lie in the sets `s k` when each lies in the set extended by the
whole space beyond `K`. -/
theorem preimage_pi_eq_biInter {Z : ℕ → Ω → α} (K : ℕ) (s : Fin K → Set α) :
    (fun ω (k : Fin K) => Z k ω) ⁻¹' Set.univ.pi s
      = ⋂ k ∈ Finset.range K, {ω | Z k ω ∈ (if h : k < K then s ⟨k, h⟩ else Set.univ)} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Finset.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · intro h k hk
    rw [dite_eq_left hk]
    exact h ⟨k, hk⟩
  · intro h k
    have hk := h k k.isLt
    rwa [dite_eq_left k.isLt] at hk

/-- The product over `k < K` of measures of the sets extended by the whole space is the product
over `Fin K`. -/
theorem prod_range_dite_family (ν : ℕ → Measure α) (K : ℕ) (s : Fin K → Set α) :
    ∏ k ∈ Finset.range K, ν k (if h : k < K then s ⟨k, h⟩ else Set.univ)
      = ∏ k : Fin K, ν k (s k) := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => ν k (if h : k < K then s ⟨k, h⟩ else Set.univ)) K]
  refine Finset.prod_congr rfl fun k _ => ?_
  show ν k (if h : (k : ℕ) < K then s ⟨k, h⟩ else Set.univ) = ν k (s k)
  rw [dite_eq_left k.isLt]

/-- **The draws at the first `K` predictable count vectors have the product of the laws of their
sequences, and are independent of what is known at the start** (`hasLaw_counts_fin`). Under the
conditions of `measure_iInter_counts_eq`, the draws at the first `K` count vectors have the law
`Measure.pi fun k => μ (L k)` and are independent of `𝒢 0`. -/
theorem hasLaw_counts_fin [IsProbabilityMeasure P] [Finite ι] (𝒢 : (ι → ℕ) → MeasurableSpace Ω)
    (h𝒢mono : Monotone 𝒢) (h𝒢 : ∀ c, 𝒢 c ≤ mΩ) {X : ι → ℕ → Ω → α}
    (hX𝒢 : ∀ ℓ q c, q < c ℓ → Measurable[𝒢 c] (X ℓ q))
    (hind : ∀ c ℓ, Indep (MeasurableSpace.comap (X ℓ (c ℓ)) inferInstance) (𝒢 c) P)
    {μ : ι → Measure α} (hlaw : ∀ ℓ q, P.map (X ℓ q) = μ ℓ) {N : ℕ → Ω → ι → ℕ} {L : ℕ → ι}
    (hN : ∀ k c, MeasurableSet[𝒢 c] {ω | N k ω = c})
    (hNmono : ∀ k ω, N k ω ≤ N (k + 1) ω ∧ N k ω (L k) < N (k + 1) ω (L k)) (K : ℕ) :
    HasLaw (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω) (Measure.pi fun k : Fin K => μ (L k)) P
      ∧ Indep (𝒢 0) (MeasurableSpace.comap
        (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω) inferInstance) P := by
  have hX : ∀ ℓ q, Measurable (X ℓ q) := fun ℓ q =>
    (hX𝒢 ℓ q (fun _ => q + 1) (Nat.lt_succ_self q)).mono (h𝒢 _) le_rfl
  have hμ : ∀ ℓ, IsProbabilityMeasure (μ ℓ) := fun ℓ => by
    rw [← hlaw ℓ 0]
    exact (Measure.isProbabilityMeasure_map_iff (hX ℓ 0).aemeasurable).mpr inferInstance
  have hm : Measurable fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω :=
    measurable_pi_iff.mpr fun k => measurable_eval_index (hX (L k))
      ((measurable_pi_apply (L k)).comp
        (measurable_to_countable' fun c => h𝒢 c _ (hN k c)))
  have hA : ∀ s : Fin K → Set α, (∀ k, MeasurableSet (s k)) →
      ∀ k, MeasurableSet (if h : k < K then s ⟨k, h⟩ else Set.univ) := fun s hs k => by
    split_ifs with h
    exacts [hs _, MeasurableSet.univ]
  have hbox : ∀ {F : Set Ω}, MeasurableSet[𝒢 0] F → ∀ s : Fin K → Set α,
      (∀ k, MeasurableSet (s k)) → P (F ∩ (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω) ⁻¹'
        Set.univ.pi s) = P F * ∏ k : Fin K, μ (L k) (s k) := fun hF s hs => by
    rw [preimage_pi_eq_biInter (Z := fun k ω => X (L k) (N k ω (L k)) ω),
      measure_iInter_counts_eq 𝒢 h𝒢mono h𝒢 hX𝒢 hind hlaw hN hNmono hF (hA s hs) K,
      prod_range_dite_family (fun k => μ (L k))]
  refine ⟨⟨hm.aemeasurable, (Measure.pi_eq fun s hs => ?_).symm⟩, ?_⟩
  · rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), ← Set.univ_inter (_ ⁻¹' _),
      hbox MeasurableSet.univ s hs, measure_univ, one_mul]
  · refine IndepSets.indep (h𝒢 0) hm.comap_le (@MeasurableSpace.isPiSystem_measurableSet Ω (𝒢 0))
      ((isPiSystem_pi (α := fun _ : Fin K => α)).comap
        fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω)
      (@MeasurableSpace.generateFrom_measurableSet Ω (𝒢 0)).symm ?_ ?_
    · rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
      rfl
    · rw [IndepSets_iff]
      rintro F _ hF ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hs' : ∀ k, MeasurableSet (s k) := fun k => hs k (Set.mem_univ _)
      rw [hbox hF s hs', ← Set.univ_inter (_ ⁻¹' _), hbox MeasurableSet.univ s hs', measure_univ,
        one_mul]

end MultiIndex

/-! ## Independent i.i.d. sequences read at predictable count vectors -/

section CountVectors

variable {Ω ι α : Type*} [MeasurableSpace α]

/-- What is known once the first `c ℓ` draws of each sequence `X ℓ` have been read: the
σ-algebra of `m₀` and of the draws `X ℓ q` with `q < c ℓ`. -/
abbrev sigmaBelow (m₀ : MeasurableSpace Ω) (X : ι → ℕ → Ω → α) (c : ι → ℕ) :
    MeasurableSpace Ω :=
  m₀ ⊔ ⨆ ℓ, ⨆ q, ⨆ (_ : q < c ℓ), MeasurableSpace.comap (X ℓ q) inferInstance

omit [MeasurableSpace α] in
/-- A draw below the count vector is known. -/
theorem comap_le_sigmaBelow [MeasurableSpace α] (m₀ : MeasurableSpace Ω) (X : ι → ℕ → Ω → α)
    {c : ι → ℕ} {ℓ : ι} {q : ℕ} (hq : q < c ℓ) :
    MeasurableSpace.comap (X ℓ q) inferInstance ≤ sigmaBelow m₀ X c :=
  le_sup_of_le_right (le_iSup_of_le ℓ (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))

/-- If `Y` and `B` are independent and both lie in a σ-algebra `M` independent of `C`, then `Y`
is independent of `B ⊔ C`. -/
theorem indep_sup_of_le {Y B M C mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : Y ≤ M) (hB : B ≤ M) (hM : M ≤ mΩ) (hC : C ≤ mΩ) (hYB : Indep Y B P)
    (hMC : Indep M C P) : Indep Y (B ⊔ C) P := by
  set p : Set (Set Ω) := {s | ∃ b c, MeasurableSet[B] b ∧ MeasurableSet[C] c ∧ s = b ∩ c}
  have hp : IsPiSystem p := by
    rintro _ ⟨b, c, hb, hc, rfl⟩ _ ⟨b', c', hb', hc', rfl⟩ _
    exact ⟨b ∩ b', c ∩ c', hb.inter hb', hc.inter hc', Set.inter_inter_inter_comm b c b' c'⟩
  have hgen : B ⊔ C = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le (fun b hb => ?_) fun c hc => ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨b, Set.univ, hb, MeasurableSet.univ, (Set.inter_univ b).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩
    · rintro _ ⟨b, c, hb, hc, rfl⟩
      exact (le_sup_left (b := C) _ hb).inter (le_sup_right (a := B) _ hc)
  refine IndepSets.indep (hY.trans hM) (sup_le (hB.trans hM) hC)
    (@MeasurableSpace.isPiSystem_measurableSet Ω Y) hp
    (@MeasurableSpace.generateFrom_measurableSet Ω Y).symm hgen ?_
  rw [IndepSets_iff]
  rintro a _ ha ⟨b, c, hb, hc, rfl⟩
  rw [← Set.inter_assoc, (Indep_iff _ _ _).1 hMC _ _ ((hY _ ha).inter (hB _ hb)) hc,
    (Indep_iff _ _ _).1 hYB _ _ ha hb, (Indep_iff _ _ _).1 hMC _ _ (hB _ hb) hc, mul_assoc]

variable [Finite ι] {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ι → ℕ → Ω → α} {μ : ι → Measure α} {N : ℕ → Ω → ι → ℕ} {L : ℕ → ι}
  (h₀ : m₀ ≤ mΩ) (hX : ∀ ℓ q, Measurable[mΩ] (X ℓ q))
  (hseq : ∀ ℓ, iIndep (fun q => MeasurableSpace.comap (X ℓ q) inferInstance) P)
  (hsep : ∀ ℓ, Indep (⨆ q, MeasurableSpace.comap (X ℓ q) inferInstance)
    (m₀ ⊔ ⨆ ℓ', ⨆ (_ : ℓ' ≠ ℓ), ⨆ q, MeasurableSpace.comap (X ℓ' q) inferInstance) P)
  (hlaw : ∀ ℓ q, P.map (X ℓ q) = μ ℓ)
  (hN : ∀ k c, MeasurableSet[sigmaBelow m₀ X c] {ω | N k ω = c})
  (hNmono : ∀ k ω, N k ω ≤ N (k + 1) ω ∧ N k ω (L k) < N (k + 1) ω (L k))

include h₀ hX hseq hsep hlaw hN hNmono

/-- The draws at the count vectors: their law, and their independence from `m₀`. -/
theorem hasLaw_indep_stepConsumed (K : ℕ) :
    HasLaw (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω) (Measure.pi fun k : Fin K => μ (L k)) P
      ∧ Indep m₀ (MeasurableSpace.comap
        (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω) inferInstance) P := by
  have hle : ∀ ℓ, (⨆ q, MeasurableSpace.comap (X ℓ q) inferInstance) ≤ mΩ := fun ℓ =>
    iSup_le fun q => (hX ℓ q).comap_le
  have hmono : Monotone (sigmaBelow m₀ X) := fun c c' h =>
    sup_le_sup_left (iSup_mono fun ℓ => iSup₂_le fun q hq => le_iSup₂_of_le
      (f := fun q (_ : q < c' ℓ) => MeasurableSpace.comap (X ℓ q) inferInstance) q
      (hq.trans_le (h ℓ)) le_rfl) m₀
  have hle' : ∀ c, sigmaBelow m₀ X c ≤ mΩ := fun c =>
    sup_le h₀ (iSup_le fun ℓ => iSup₂_le fun q _ => (hX ℓ q).comap_le)
  have hX𝒢 : ∀ ℓ q c, q < c ℓ → Measurable[sigmaBelow m₀ X c] (X ℓ q) := fun ℓ q c hq =>
    (comap_measurable (X ℓ q)).mono (comap_le_sigmaBelow m₀ X hq) le_rfl
  have hind : ∀ c ℓ, Indep (MeasurableSpace.comap (X ℓ (c ℓ)) inferInstance)
      (sigmaBelow m₀ X c) P := fun c ℓ => by
    have hYB : Indep (⨆ q ∈ ({c ℓ} : Set ℕ), MeasurableSpace.comap (X ℓ q) inferInstance)
        (⨆ q ∈ {q | q < c ℓ}, MeasurableSpace.comap (X ℓ q) inferInstance) P :=
      indep_iSup_of_disjoint (fun q => (hX ℓ q).comap_le) (hseq ℓ)
        (Set.disjoint_singleton_left.mpr (lt_irrefl (c ℓ)))
    have h1 := indep_sup_of_le (Y := MeasurableSpace.comap (X ℓ (c ℓ)) inferInstance)
      (B := ⨆ q ∈ {q | q < c ℓ}, MeasurableSpace.comap (X ℓ q) inferInstance)
      (M := ⨆ q, MeasurableSpace.comap (X ℓ q) inferInstance)
      (C := m₀ ⊔ ⨆ ℓ', ⨆ (_ : ℓ' ≠ ℓ), ⨆ q, MeasurableSpace.comap (X ℓ' q) inferInstance)
      (le_iSup_of_le (c ℓ) le_rfl) (iSup₂_le fun q _ => le_iSup_of_le q le_rfl) (hle ℓ)
      (sup_le h₀ (iSup₂_le fun ℓ' _ => hle ℓ'))
      (indep_of_indep_of_le_left hYB (le_iSup₂_of_le (c ℓ) rfl le_rfl)) (hsep ℓ)
    refine indep_of_indep_of_le_right h1 (sup_le (le_sup_of_le_right le_sup_left)
      (iSup_le fun ℓ' => ?_))
    by_cases h : ℓ' = ℓ
    · subst h
      exact le_sup_of_le_left le_rfl
    · exact le_sup_of_le_right (le_sup_of_le_right (iSup₂_le fun q _ =>
        le_iSup₂_of_le ℓ' h (le_iSup_of_le q le_rfl)))
  have h := hasLaw_counts_fin (sigmaBelow m₀ X) hmono hle' hX𝒢 hind hlaw hN hNmono K
  exact ⟨h.1, indep_of_indep_of_le_left h.2 le_sup_left⟩

/-- **Draws read at predictable count vectors of independent i.i.d. sequences have the product
law** (`hasLaw_stepConsumed_fin`). Let the sequences `X ℓ`, for `ℓ` in a finite set, be i.i.d.
with the laws `μ ℓ` (`hseq`, `hlaw`), each independent of the others and of an outside
σ-algebra `m₀` (`hsep`). Let the count vectors `N k` grow, the count of the link `L k` growing
strictly from `N k` to `N (k + 1)` (`hNmono`), and let whether `N k = c` be decided by `m₀` and
the draws below `c` (`hN`, `sigmaBelow`). Then the draws `X (L k) (N k (L k))`, `k < K`, are
independent with the laws `μ (L k)`. -/
theorem hasLaw_stepConsumed_fin (K : ℕ) :
    HasLaw (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω)
      (Measure.pi fun k : Fin K => μ (L k)) P :=
  (hasLaw_indep_stepConsumed h₀ hX hseq hsep hlaw hN hNmono K).1

/-- **Draws read at predictable count vectors are independent of the outside σ-algebra**
(`indep_stepConsumed_fin`): under the conditions of `hasLaw_stepConsumed_fin`, the draws
`X (L k) (N k (L k))`, `k < K`, are independent of `m₀`. -/
theorem indep_stepConsumed_fin (K : ℕ) :
    Indep m₀ (MeasurableSpace.comap
      (fun ω (k : Fin K) => X (L k) (N k ω (L k)) ω) inferInstance) P :=
  (hasLaw_indep_stepConsumed h₀ hX hseq hsep hlaw hN hNmono K).2

end CountVectors

/-! ## A run reads the draws of the messages it has sent -/

section Causality

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

variable {H : Type} {R : ℕ} {Msg : Type}

/-- The draw `d` with the extra jitters and the drops of the messages `q ≥ c (i, j)` of each link
`(i, j)` replaced by `0` and `false`. -/
def maskDraw (c : H × H → ℕ) (d : Draw H R) : Draw H R :=
  { d with
    pktJitter := fun i j q => if q < c (i, j) then d.pktJitter i j q else 0
    dropped := fun i j q => if q < c (i, j) then d.dropped i j q else false }

variable {m : Told H R} {f : Member m}

/-- The arrival of a message whose draws are kept by the mask is unchanged. -/
theorem maskDraw_reachesAtM (c : H × H → ℕ) (d : Draw H R) {i j : H} {q : ℕ}
    (hq : q < c (i, j)) (t : Time) :
    (maskDraw c d).reachesAtM f i j t q = d.reachesAtM f i j t q := by
  have hp : (maskDraw c d).pktJitter i j q = d.pktJitter i j q := ite_eq_left hq
  simp only [Draw.reachesAtM, Draw.arrivesAtRxAtM, hp]
  rfl

/-- The delivery of a message whose draws are kept by the mask is unchanged. -/
theorem maskDraw_deliveryAtM (c : H × H → ℕ) (d : Draw H R) {i j : H} {q : ℕ}
    (hq : q < c (i, j)) (t : Time) :
    (maskDraw c d).deliveryAtM f i j t q = d.deliveryAtM f i j t q := by
  have hp : (maskDraw c d).dropped i j q = d.dropped i j q := ite_eq_left hq
  simp only [Draw.deliveryAtM, Draw.observedAtM, maskDraw_reachesAtM c d hq, hp]
  rfl

/-- The mask leaves the clocks, the devices and the times of all events other than arrivals
unchanged. -/
theorem maskDraw_nonLink (c : H × H → ℕ) (d : Draw H R) :
    (maskDraw c d).readingAtM f = d.readingAtM f ∧ (maskDraw c d).timeOfM f = d.timeOfM f
      ∧ (maskDraw c d).outAtM f = d.outAtM f ∧ (maskDraw c d).handedAtM f = d.handedAtM f
      ∧ (maskDraw c d).askedAtM f = d.askedAtM f
      ∧ (maskDraw c d).captureReportedAtM f = d.captureReportedAtM f
      ∧ (maskDraw c d).speakerReportedAtM f = d.speakerReportedAtM f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The mask leaves what the handover of a capture block brings unchanged. -/
theorem maskDraw_bringsAtM (c : H × H → ℕ) (d : Draw H R) :
    (maskDraw c d).bringsAtM f = d.bringsAtM f := rfl

variable [DecidableEq H]

/-- Sending a message whose draws are kept by the mask gives the same state. -/
theorem sendM_maskDraw (c : H × H → ℕ) (d : Draw H R) (st : State H R Msg) (h : H) (t : Time)
    (j : H) (contents : Msg) (frames : Finset ℕ) (hq : st.sentCount h j < c (h, j)) :
    sendM m f (maskDraw c d) st h t j contents frames = sendM m f d st h t j contents frames := by
  unfold sendM
  rw [maskDraw_deliveryAtM c d hq, maskDraw_reachesAtM c d hq]

/-- Sending does not lower the numbers of messages sent, and raises that of the link used. -/
theorem sendM_sentCount_ge (d : Draw H R) (st : State H R Msg) (h : H) (t : Time) (j : H)
    (contents : Msg) (frames : Finset ℕ) :
    st.sentCount ≤ (sendM m f d st h t j contents frames).sentCount
      ∧ (sendM m f d st h t j contents frames).sentCount h j = st.sentCount h j + 1 := by
  refine ⟨fun a b => ?_, by simp only [sendM, Function.update_self]⟩
  by_cases ha : a = h
  · subst ha
    by_cases hb : b = j
    · subst hb
      simp only [sendM, Function.update_self]
      exact Nat.le_succ _
    · simp only [sendM, Function.update_self, Function.update_of_ne hb, le_refl]
  · simp only [sendM, Function.update_of_ne ha, le_refl]

/-- The numbers of messages sent after sending a list of messages do not depend on the draw. -/
theorem sendAllM_sentCount (d d' : Draw H R) {st st' : State H R Msg}
    (hst : st.sentCount = st'.sentCount) (h : H) (t : Time) (held : Finset ℕ)
    (sends : List (H × Msg × Finset ℕ)) :
    (sendAllM m f d st h t held sends).sentCount
      = (sendAllM m f d' st' h t held sends).sentCount := by
  induction sends generalizing st st' with
  | nil => exact hst
  | cons msg l ih =>
    exact ih (by simp only [sendM, hst])

/-- Sending a list of messages does not lower the numbers of messages sent. -/
theorem sendAllM_sentCount_ge (d : Draw H R) {st₀ st : State H R Msg}
    (h₀ : st₀.sentCount ≤ st.sentCount) (h : H) (t : Time) (held : Finset ℕ)
    (sends : List (H × Msg × Finset ℕ)) :
    st₀.sentCount ≤ (sendAllM m f d st h t held sends).sentCount := by
  induction sends generalizing st with
  | nil => exact h₀
  | cons msg l ih => exact ih (h₀.trans (sendM_sentCount_ge d st h t _ _ _).1)

/-- Sending a list of messages whose draws are kept by the mask gives the same state. -/
theorem sendAllM_maskDraw (c : H × H → ℕ) (d : Draw H R) (st : State H R Msg) (h : H)
    (t : Time) (held : Finset ℕ) (sends : List (H × Msg × Finset ℕ))
    (hc : Function.uncurry (sendAllM m f d st h t held sends).sentCount ≤ c) :
    sendAllM m f (maskDraw c d) st h t held sends = sendAllM m f d st h t held sends := by
  induction sends generalizing st with
  | nil => rfl
  | cons msg l ih =>
    have h1 : (sendM m f d st h t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held))).sentCount h msg.1
        = st.sentCount h msg.1 + 1 := (sendM_sentCount_ge d st h t _ _ _).2
    have h2 : (sendM m f d st h t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held))).sentCount h msg.1
        ≤ (sendAllM m f d (sendM m f d st h t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held)))
          h t held l).sentCount h msg.1 := sendAllM_sentCount_ge d le_rfl h t held l h msg.1
    have h3 : (sendAllM m f d (sendM m f d st h t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held)))
        h t held l).sentCount h msg.1 ≤ c (h, msg.1) := hc (h, msg.1)
    have hlt : st.sentCount h msg.1 < c (h, msg.1) := by omega
    change sendAllM m f (maskDraw c d) (sendM m f (maskDraw c d) st h t _ _ _) h t held l
      = sendAllM m f d (sendM m f d st h t _ _ _) h t held l
    rw [sendM_maskDraw c d st h t _ _ _ hlt]
    exact ih _ hc

/-- One handled event with the draw masked: the same numbers of messages sent, the same state
when those numbers are within the mask, and numbers that do not decrease. -/
theorem handleM_maskDraw (σ : Solution H R Msg) (la : ℕ+) (c : H × H → ℕ) (d : Draw H R)
    (st : State H R Msg) (h : H) (t : Time) (obs : Observation H R Msg) :
    (handleM σ m f la (maskDraw c d) st h t obs).sentCount
        = (handleM σ m f la d st h t obs).sentCount
      ∧ (Function.uncurry (handleM σ m f la d st h t obs).sentCount ≤ c →
        handleM σ m f la (maskDraw c d) st h t obs = handleM σ m f la d st h t obs)
      ∧ st.sentCount ≤ (handleM σ m f la d st h t obs).sentCount := by
  refine ⟨sendAllM_sentCount _ _ rfl _ _ _ _, fun hc => ?_, sendAllM_sentCount_ge _ ?_ _ _ _ _⟩
  · simp only [handleM, maskDraw_nonLink c d]
    rw [sendAllM_maskDraw c d]
    exact hc
  · exact le_rfl

/-- One step with the draw masked: the same numbers of messages sent, the same state when those
numbers are within the mask, and numbers that do not decrease. -/
theorem stepM_maskDraw (σ : Solution H R Msg) (la : ℕ+) (c : H × H → ℕ) (d : Draw H R)
    (st : State H R Msg) :
    (stepM σ m f la (maskDraw c d) st).sentCount = (stepM σ m f la d st).sentCount
      ∧ (Function.uncurry (stepM σ m f la d st).sentCount ≤ c →
        stepM σ m f la (maskDraw c d) st = stepM σ m f la d st)
      ∧ st.sentCount ≤ (stepM σ m f la d st).sentCount := by
  have hkey : keyM m f (maskDraw c d) st = keyM m f d st := by
    funext e
    cases e <;> rfl
  simp only [stepM, hkey]
  generalize earliest (keyM m f d st) st.due = e
  rcases e with _ | ⟨b⟩ | ⟨r, b⟩ | ⟨p⟩ | ⟨p⟩
  · exact ⟨rfl, fun _ => rfl, le_rfl⟩
  · obtain ⟨h1, h2, h3⟩ := handleM_maskDraw σ la c d st m.sender (d.handedAtM f b)
      (.handed (d.bringsAtM f b) (d.captureReportedAtM f b))
    exact ⟨h1, fun hc => by
      simp only [stepDispatch, maskDraw_nonLink c d, maskDraw_bringsAtM c d, h2 hc], h3⟩
  · obtain ⟨h1, h2, h3⟩ := handleM_maskDraw σ la c d st (m.host r) (d.askedAtM f r b)
      (.asked r (List.range' (b * m.devBlockSize (some (m.device r)))
        (m.devBlockSize (some (m.device r)))) (d.speakerReportedAtM f r b))
    exact ⟨h1, fun hc => by simp only [stepDispatch, maskDraw_nonLink c d, h2 hc], h3⟩
  · cases hp : st.inFlight[p]? with
    | none => simp only [stepDispatch, hp, le_refl, implies_true, and_self]
    | some msg =>
      simp only [stepDispatch, hp, maskDraw_nonLink c d]
      exact handleM_maskDraw σ la c d _ _ _ _
  · cases hp : st.timers[p]? with
    | none => simp only [stepDispatch, hp, le_refl, implies_true, and_self]
    | some u =>
      simp only [stepDispatch, hp]
      exact handleM_maskDraw σ la c d _ _ _ _

/-- The numbers of messages sent along a run do not decrease. -/
theorem statesM_sentCount_mono (σ : Solution H R Msg) (la : ℕ+) (d : Draw H R) {s t : ℕ}
    (hst : s ≤ t) : (statesM σ m f la s d).sentCount ≤ (statesM σ m f la t d).sentCount := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stepM_maskDraw σ la 0 d _).2.2

/-- **A run reads only the draws of the messages it has sent** (`statesM_eq_of_maskDraw_eq`). If
two draws agree once the jitters and the drops of the messages `q ≥ c (i, j)` of every link
`(i, j)` are masked (`maskDraw c`), and the run on the first draw has sent at most `c (i, j)`
messages on each link `(i, j)` in its first `n` steps, then the two runs agree for `n` steps. -/
theorem statesM_eq_of_maskDraw_eq (σ : Solution H R Msg) (la : ℕ+) {c : H × H → ℕ}
    {d₁ d₂ : Draw H R} (hd : maskDraw c d₁ = maskDraw c d₂) (n : ℕ)
    (hc : Function.uncurry (statesM σ m f la n d₁).sentCount ≤ c) :
    statesM σ m f la n d₁ = statesM σ m f la n d₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := stepM_maskDraw (m := m) (f := f) σ la c d₁ (statesM σ m f la n d₁)
    have h' := stepM_maskDraw (m := m) (f := f) σ la c d₂ (statesM σ m f la n d₁)
    have hn := ih fun ℓ => (h3 ℓ.1 ℓ.2).trans (hc ℓ)
    have hc' : Function.uncurry (stepM σ m f la d₂ (statesM σ m f la n d₁)).sentCount ≤ c := by
      rw [← h'.1, ← hd, h1]
      exact hc
    change stepM σ m f la d₁ (statesM σ m f la n d₁) = stepM σ m f la d₂ (statesM σ m f la n d₂)
    rw [← hn, ← h2 hc, hd, h'.2.1 hc']

/-- **A coded run reads only the draws of the messages it has sent**: the case of
`statesM_eq_of_maskDraw_eq` for the run `codedStatesM` of a coded solution. -/
theorem codedStatesM_eq_of_maskDraw_eq (τ : CodedSolution H R Msg) (la : ℕ+) {c : H × H → ℕ}
    {d₁ d₂ : Draw H R} (hd : maskDraw c d₁ = maskDraw c d₂) (n : ℕ)
    (hc : Function.uncurry (codedStatesM τ m f la n d₁).sentCount ≤ c) :
    codedStatesM τ m f la n d₁ = codedStatesM τ m f la n d₂ :=
  congrArg (codedReconstructState τ) (statesM_eq_of_maskDraw_eq _ la hd n hc)

end Causality

/-! ## The parts of a draw as the sample space -/

section PartsSpace

open Unisono.Spec Unisono.Spec.StreamingWorld

variable {H : Type} {R : ℕ}

/-- `measurable_pi_iff` for a σ-algebra on the domain given explicitly. -/
theorem measurable_pi_iff_of {β δ : Type*} {X : δ → Type*} [∀ a, MeasurableSpace (X a)]
    (mβ : MeasurableSpace β) {g : β → ∀ a, X a} :
    Measurable[mβ] g ↔ ∀ a, Measurable[mβ] fun x => g x a :=
  @measurable_pi_iff β δ X mβ _ g

/-- The values of all the parts of a draw, with the product σ-algebra. -/
abbrev PartsSpace (H : Type) (R : ℕ) : Type := (p : Part H R) → p.Val

/-- The part `p` with the extra jitters and the drops of the messages `q ≥ c (i, j)` of each
link `(i, j)` replaced by `0` and `false`. -/
def maskPart (c : H × H → ℕ) : (p : Part H R) → p.Val → p.Val
  | .pktJitter i j => fun v q => if q < c (i, j) then v q else 0
  | .dropped i j q => fun v => if q < c (i, j) then v else false
  | _ => id

/-- The mask changes only the parts of the links. -/
theorem maskPart_eq_id {p : Part H R} (hJ : ∀ i j, p ≠ .pktJitter i j)
    (hD : ∀ i j q, p ≠ .dropped i j q) (c : H × H → ℕ) : maskPart c p = id := by
  cases p <;> first | rfl | exact absurd rfl (hJ _ _) | exact absurd rfl (hD _ _ _)

/-- All the parts, each masked by `maskPart c`. -/
def maskParts (c : H × H → ℕ) (x : PartsSpace H R) : PartsSpace H R :=
  fun p => maskPart c p (x p)

/-- The extra jitter of message `q` on the link `ℓ`, and whether it is dropped, read from the
parts. -/
def linkCoord (ℓ : H × H) (q : ℕ) (x : PartsSpace H R) : ℝ × Bool :=
  (x (.pktJitter ℓ.1 ℓ.2) q, x (.dropped ℓ.1 ℓ.2 q))

/-- Reading the draw of a message from the parts is measurable. -/
theorem measurable_linkCoord (ℓ : H × H) (q : ℕ) : Measurable (linkCoord (R := R) ℓ q) :=
  ((measurable_pi_apply q).comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _)

/-- A part in `S` is measurable for the σ-algebra of the parts in `S`. -/
theorem measurable_coord_iSup {S : Set (Part H R)} {p : Part H R} (hp : p ∈ S) :
    Measurable[⨆ p ∈ S, MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance]
      (fun x : PartsSpace H R => x p) :=
  (comap_measurable _).mono (le_iSup₂_of_le (f := fun p (_ : p ∈ S) =>
    MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance) p hp le_rfl) le_rfl

/-- The draw rebuilt from masked parts is the masked rebuilt draw. -/
theorem ofParts_maskParts [DecidableEq H] (c : H × H → ℕ) (x : PartsSpace H R) :
    Draw.ofParts (maskParts c x) = maskDraw c (Draw.ofParts x) := rfl

/-- Masking a part is measurable. -/
theorem measurable_maskPart (c : H × H → ℕ) (p : Part H R) : Measurable (maskPart c p) := by
  cases p
  case pktJitter i j =>
    refine measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q < c (i, j) <;> simp only [maskPart, hq, ↓reduceIte]
    exacts [measurable_pi_apply q, measurable_const]
  case dropped i j q =>
    by_cases hq : q < c (i, j) <;> simp only [maskPart, hq, ↓reduceIte]
    exacts [measurable_id, measurable_const]
  all_goals exact measurable_id

/-- The σ-algebra of the parts other than the extra jitters and the drops of the links. -/
abbrev sigmaNonLink : MeasurableSpace (PartsSpace H R) :=
  MeasurableSpace.comap (maskParts 0) inferInstance

/-- **The masked parts are known once the draws below the mask are**: `maskParts c` is
measurable for the σ-algebra of the parts other than those of the links and of the draws
`linkCoord ℓ q` with `q < c ℓ`. -/
theorem measurable_maskParts (c : H × H → ℕ) :
    Measurable[sigmaBelow sigmaNonLink linkCoord c] (maskParts (R := R) c) := by
  have hlink : ∀ ℓ q, q < c ℓ →
      Measurable[sigmaBelow sigmaNonLink linkCoord c] (linkCoord (R := R) ℓ q) :=
    fun ℓ q hq => (comap_measurable _).mono (comap_le_sigmaBelow _ _ hq) le_rfl
  refine (measurable_pi_iff_of _).2 fun p => ?_
  by_cases hJ : ∃ i j, p = .pktJitter i j
  · obtain ⟨i, j, rfl⟩ := hJ
    refine (measurable_pi_iff_of _).2 fun q => ?_
    by_cases hq : q < c (i, j) <;> simp only [maskParts, maskPart, hq, ↓reduceIte]
    exacts [measurable_fst.comp (hlink (i, j) q hq), measurable_const]
  by_cases hD : ∃ i j q, p = .dropped i j q
  · obtain ⟨i, j, q, rfl⟩ := hD
    by_cases hq : q < c (i, j) <;> simp only [maskParts, maskPart, hq, ↓reduceIte]
    exacts [measurable_snd.comp (hlink (i, j) q hq), measurable_const]
  simp only [not_exists] at hJ hD
  have h0 := (measurable_pi_iff_of (sigmaBelow sigmaNonLink linkCoord c)).1
    ((comap_measurable (maskParts (R := R) 0)).mono le_sup_left le_rfl) p
  simp only [maskParts, maskPart_eq_id hJ hD, id_eq] at h0 ⊢
  exact h0

variable {m : Told H R} {f : Member m} {ν : Measure (PartsSpace H R)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The extra jitters of a link are independent of its drops, for independent parts. -/
theorem indepFun_pktJitter_dropped (hν : iIndepFun (fun p (x : PartsSpace H R) => x p) ν)
    (ℓ : H × H) :
    IndepFun (fun x : PartsSpace H R => x (.pktJitter ℓ.1 ℓ.2))
      (fun x n => x (.dropped ℓ.1 ℓ.2 n)) ν := by
  have h := (hν.indepFun_set₀ (I := {.pktJitter ℓ.1 ℓ.2}) (J := Set.range (Part.dropped ℓ.1 ℓ.2))
    (Set.disjoint_left.mpr fun _ hp ⟨_, hn⟩ => (nomatch hn.trans (Set.mem_singleton_iff.mp hp)))
    fun p => (measurable_pi_apply p).aemeasurable).comp
    (measurable_pi_apply (⟨.pktJitter ℓ.1 ℓ.2, rfl⟩ :
      ↥({Part.pktJitter ℓ.1 ℓ.2} : Set (Part H R))))
    (measurable_pi_iff.mpr fun n => measurable_pi_apply
      (⟨.dropped ℓ.1 ℓ.2 n, n, rfl⟩ : ↥(Set.range (Part.dropped (R := R) ℓ.1 ℓ.2))))
  exact h

/-- The draws of the messages on one link are independent, for independent parts with i.i.d.
extra jitters. -/
theorem iIndep_linkCoord (hν : iIndepFun (fun p (x : PartsSpace H R) => x p) ν) (ℓ : H × H)
    (hJ : HasLaw (fun x : PartsSpace H R => x (.pktJitter ℓ.1 ℓ.2))
      (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw ℓ.1 ℓ.2) ν) :
    iIndep (fun q => MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance) ν :=
  (iIndepFun_iff_iIndep _ _ _).1 (Optimal.V2.iIndepFun_prodMk_of_measurable
    (fun n => (measurable_pi_apply n).comp (measurable_pi_apply _))
    (fun _ => measurable_pi_apply _) (Optimal.V2.iIndepFun_eval_injective hJ Function.injective_id)
    (hν.precomp (g := fun n => Part.dropped ℓ.1 ℓ.2 n) fun _ _ h => (Part.dropped.inj h).2.2)
    (indepFun_pktJitter_dropped hν ℓ))

/-- The law of the draw of one message: its extra jitter and its drop are independent, with the
laws of the prior. -/
theorem map_linkCoord (hν : iIndepFun (fun p (x : PartsSpace H R) => x p) ν) (ℓ : H × H)
    (hJ : HasLaw (fun x : PartsSpace H R => x (.pktJitter ℓ.1 ℓ.2))
      (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw ℓ.1 ℓ.2) ν)
    (hDr : ∀ q, HasLaw (fun x : PartsSpace H R => x (.dropped ℓ.1 ℓ.2 q))
      (dropLaw (f.lossProbability ℓ.1 ℓ.2)) ν) (q : ℕ) :
    ν.map (linkCoord ℓ q)
      = (f.pktJitterLaw ℓ.1 ℓ.2).prod (dropLaw (f.lossProbability ℓ.1 ℓ.2)) := by
  rw [← ((measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw ℓ.1 ℓ.2)
    q).hasLaw.fun_comp hJ).map_eq, ← (hDr q).map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_pi_apply q).comp (measurable_pi_apply _)).aemeasurable
    (measurable_pi_apply _).aemeasurable).mp
    ((indepFun_pktJitter_dropped hν ℓ).comp (measurable_pi_apply q) (measurable_pi_apply q))

omit [IsProbabilityMeasure ν] in
/-- The draws of a link are independent of the parts other than that link's. -/
theorem indep_linkCoord_otherParts (hν : iIndepFun (fun p (x : PartsSpace H R) => x p) ν)
    (ℓ : H × H) :
    Indep (⨆ q, MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance)
      (⨆ p ∈ otherParts (R := R) ℓ.1 ℓ.2,
        MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance) ν := by
  refine indep_of_indep_of_le_left (indep_iSup_of_disjoint
    (m := fun p => MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance)
    (fun p => (measurable_pi_apply p).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hν)
    (S := (otherParts ℓ.1 ℓ.2)ᶜ) (T := otherParts ℓ.1 ℓ.2) disjoint_compl_left)
    (iSup_le fun q => measurable_iff_comap_le.mp ?_)
  exact ((measurable_pi_apply q).comp (measurable_coord_iSup (S := (otherParts ℓ.1 ℓ.2)ᶜ)
    (p := .pktJitter ℓ.1 ℓ.2) fun h => h.1 rfl)).prodMk (measurable_coord_iSup
    (S := (otherParts ℓ.1 ℓ.2)ᶜ) (p := .dropped ℓ.1 ℓ.2 q) fun h => h.2 q rfl)

/-- The parts other than those of the links, and the draws of the links other than `ℓ`, are
parts other than those of `ℓ`. -/
theorem sigmaNonLink_sup_le (ℓ : H × H) :
    (sigmaNonLink ⊔ ⨆ ℓ', ⨆ (_ : ℓ' ≠ ℓ), ⨆ q,
        MeasurableSpace.comap (linkCoord (R := R) ℓ' q) inferInstance)
      ≤ ⨆ p ∈ otherParts (R := R) ℓ.1 ℓ.2,
        MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance := by
  refine sup_le (measurable_iff_comap_le.mp ((measurable_pi_iff_of _).2 fun p => ?_))
    (iSup₂_le fun ℓ' hne => iSup_le fun q => measurable_iff_comap_le.mp
      (((measurable_pi_apply q).comp (measurable_coord_iSup (S := otherParts (R := R) ℓ.1 ℓ.2)
        (p := .pktJitter ℓ'.1 ℓ'.2) ⟨fun h => hne ?_, fun _ h => nomatch h⟩)).prodMk
        (measurable_coord_iSup (S := otherParts (R := R) ℓ.1 ℓ.2) (p := .dropped ℓ'.1 ℓ'.2 q)
          ⟨fun h => (nomatch h), fun _ h => hne ?_⟩)))
  · by_cases hp : p ∈ otherParts (R := R) ℓ.1 ℓ.2
    · exact (measurable_maskPart 0 p).comp (measurable_coord_iSup hp)
    · simp only [otherParts, Set.mem_ofPred_eq, not_and_or, not_not, not_forall] at hp
      rcases hp with rfl | ⟨q, rfl⟩
      all_goals
        simp only [maskParts, maskPart, Pi.zero_apply, Nat.not_lt_zero, ↓reduceIte]
        exact measurable_const
  · exact Prod.ext (Part.pktJitter.inj h).1 (Part.pktJitter.inj h).2
  · exact Prod.ext (Part.dropped.inj h).1 (Part.dropped.inj h).2.1

/-- **Draws read at predictable count vectors of the parts have the law of the prior**: under
independent parts with the laws of the prior, the draws at the count vectors `N k` have the
product law and are independent of the parts other than those of the links. -/
theorem parts_hasLaw_indep [Finite H] (hν : iIndepFun (fun p (x : PartsSpace H R) => x p) ν)
    (hJ : ∀ ℓ : H × H, HasLaw (fun x : PartsSpace H R => x (.pktJitter ℓ.1 ℓ.2))
      (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw ℓ.1 ℓ.2) ν)
    (hDr : ∀ (ℓ : H × H) q, HasLaw (fun x : PartsSpace H R => x (.dropped ℓ.1 ℓ.2 q))
      (dropLaw (f.lossProbability ℓ.1 ℓ.2)) ν)
    {N : ℕ → PartsSpace H R → H × H → ℕ} {L : ℕ → H × H}
    (hN : ∀ k c, MeasurableSet[sigmaBelow sigmaNonLink linkCoord c] {x | N k x = c})
    (hNmono : ∀ k x, N k x ≤ N (k + 1) x ∧ N k x (L k) < N (k + 1) x (L k)) (K : ℕ) :
    HasLaw (fun x (k : Fin K) => linkCoord (L k) (N k x (L k)) x) (Measure.pi fun k : Fin K =>
        (f.pktJitterLaw (L k).1 (L k).2).prod (dropLaw (f.lossProbability (L k).1 (L k).2))) ν
      ∧ Indep sigmaNonLink (MeasurableSpace.comap
        (fun x (k : Fin K) => linkCoord (L k) (N k x (L k)) x) inferInstance) ν :=
  hasLaw_indep_stepConsumed (m₀ := sigmaNonLink) (X := linkCoord)
    (μ := fun ℓ => (f.pktJitterLaw ℓ.1 ℓ.2).prod (dropLaw (f.lossProbability ℓ.1 ℓ.2)))
    (N := N) (L := L) (measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun p =>
      (measurable_maskPart 0 p).comp (measurable_pi_apply p)))
    (fun ℓ q => measurable_linkCoord ℓ q)
    (fun ℓ => iIndep_linkCoord hν ℓ (hJ ℓ))
    (fun ℓ => indep_of_indep_of_le_right (indep_linkCoord_otherParts hν ℓ) (sigmaNonLink_sup_le ℓ))
    (fun ℓ q => map_linkCoord hν ℓ (hJ ℓ) (hDr ℓ) q) hN hNmono K

end PartsSpace

/-! ## The draws that runs of the streaming world consume -/

section Streaming

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open scoped Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ} {Msg : Type} {m : Told H R} {f : Member m} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- The parts of the draw `D ω`. -/
def partsOf (D : Ω → Draw H R) (ω : Ω) : PartsSpace H R :=
  (D ω).part (GenerativeWorld.refOrientation H)

/-- Under the prior, the parts of the draw are independent, with the laws of the prior. -/
theorem prior_parts [Countable H] (hD : Prior m f P D) :
    AEMeasurable (partsOf D) P ∧ iIndepFun (fun p (x : PartsSpace H R) => x p) (P.map (partsOf D))
      ∧ (∀ ℓ : H × H, HasLaw (fun x : PartsSpace H R => x (.pktJitter ℓ.1 ℓ.2))
        (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw ℓ.1 ℓ.2) (P.map (partsOf D)))
      ∧ ∀ (ℓ : H × H) q, HasLaw (fun x : PartsSpace H R => x (.dropped ℓ.1 ℓ.2 q))
        (dropLaw (f.lossProbability ℓ.1 ℓ.2)) (P.map (partsOf D)) := by
  have _ := hD.prob
  have hY : AEMeasurable (partsOf D) P :=
    (measurable_pi_iff.mpr (measurable_part _)).comp_aemeasurable hD.aemeasurable
  have e : ∀ p, (P.map (partsOf D)).map (fun x : PartsSpace H R => x p)
      = P.map fun ω => (D ω).part (GenerativeWorld.refOrientation H) p := fun p =>
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable hY
  have hmap : P.map (partsOf D) = Measure.infinitePi fun p =>
      P.map fun ω => (D ω).part (GenerativeWorld.refOrientation H) p :=
    (hD.independent _).map_fun_eq_infinitePi_map₀ hY
  refine ⟨hY, hmap ▸ iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id,
    fun ℓ => ⟨(measurable_pi_apply _).aemeasurable, (e _).trans (hD.pktJitter_law _ _).map_eq⟩,
    fun ℓ q => ⟨(measurable_pi_apply _).aemeasurable, (e _).trans (hD.dropped_law _ _ q).map_eq⟩⟩

/-- Independence under the law of `Y` gives independence of the compositions with `Y`. -/
theorem indepFun_comp_of_map [IsFiniteMeasure P] {β γ δ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {Y : Ω → β} (hY : AEMeasurable Y P) {A : β → γ}
    {B : β → δ} (hA : Measurable A) (hB : Measurable B) (h : IndepFun A B (P.map Y)) :
    IndepFun (A ∘ Y) (B ∘ Y) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.comp_aemeasurable hY) (hB.comp_aemeasurable hY),
    ← AEMeasurable.map_map_of_aemeasurable hA.aemeasurable hY,
    ← AEMeasurable.map_map_of_aemeasurable hB.aemeasurable hY,
    ← (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp h]
  exact (AEMeasurable.map_map_of_aemeasurable (hA.prodMk hB).aemeasurable hY).symm

/-- **The jitters and drops of the messages chosen on a link are i.i.d. under the prior, without
measurability of the draw** (`streaming_stopping_pktJitter_dropped_iid_of_prior`). Let the indices
`q 0 < q 1 < …` of messages on the link from `i` to `j` be read from the parts of the draw
(`partsOf`), so that whether the `k`-th index is `n` is decided by the other parts (those of the
other links included) and the draws of the messages before `n` on this link. Then the draws of
the first `N` chosen messages are independent, each with the law `pktJitterLaw i j` times
`dropLaw (lossProbability i j)`, and independent of the other parts. -/
theorem streaming_stopping_pktJitter_dropped_iid_of_prior [Countable H] (hD : Prior m f P D)
    (i j : H) {q : ℕ → PartsSpace H R → ℕ}
    (hq : ∀ k n, MeasurableSet[sigmaBefore (⨆ p ∈ otherParts (R := R) i j,
      MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance) (linkCoord (i, j)) n]
      {x | q k x = n})
    (hqmono : ∀ k x, q k x < q (k + 1) x) (N : ℕ) :
    HasLaw (fun ω (k : Fin N) => linkDraw D i j (q k (partsOf D ω)) ω)
        (Measure.pi fun _ : Fin N => (f.pktJitterLaw i j).prod (dropLaw (f.lossProbability i j))) P
      ∧ IndepFun (fun ω (p : otherParts (R := R) i j) => partsOf D ω p)
        (fun ω (k : Fin N) => linkDraw D i j (q k (partsOf D ω)) ω) P := by
  obtain ⟨hY, hν, hJ, hDr⟩ := prior_parts hD
  have _ := hD.prob
  have h₀ : (⨆ p ∈ otherParts (R := R) i j,
      MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance) ≤ MeasurableSpace.pi :=
    iSup₂_le fun p _ => (measurable_pi_apply p).comap_le
  have hX := measurable_linkCoord (R := R) (i, j)
  have hind := indep_sigmaBefore h₀ hX (iIndep_linkCoord hν (i, j) (hJ (i, j)))
    (indep_linkCoord_otherParts hν (i, j)).symm
  have hlaw := map_linkCoord hν (i, j) (hJ (i, j)) (hDr (i, j))
  have hB : Measurable fun x (k : Fin N) => linkCoord (R := R) (i, j) (q k x) x :=
    measurable_pi_iff.mpr fun k => measurable_eval_index hX
      (measurable_to_countable' fun n => (filtrationBefore h₀ hX).le n _ (hq k n))
  have hrest : Measurable[⨆ p ∈ otherParts (R := R) i j,
      MeasurableSpace.comap (fun x : PartsSpace H R => x p) inferInstance]
      fun x (p : otherParts (R := R) i j) => x p :=
    (measurable_pi_iff_of _).2 fun p => measurable_coord_iSup p.2
  refine ⟨(hasLaw_stopping_fin (filtrationBefore h₀ hX) (measurable_sigmaBefore_succ _ _) hind
    hlaw hq hqmono N).comp ⟨hY, rfl⟩, indepFun_comp_of_map hY
    (measurable_pi_iff.mpr fun p : otherParts (R := R) i j => measurable_pi_apply p.1) hB ?_⟩
  exact indep_of_indep_of_le_left (indep_stopping_fin (filtrationBefore h₀ hX)
    (measurable_sigmaBefore_succ _ _) hind hlaw hq hqmono N)
    (le_sup_of_le_left (measurable_iff_comap_le.mp hrest))

/-- **Draws consumed at causal count vectors are i.i.d. under the prior**
(`streaming_causalCounts_iid`). Let the count vectors `N k d` be read causally from the draw `d`:
whether `N k d = c` is decided by the draw with the jitters and drops of the messages
`q ≥ c (i, j)` of each link masked (`maskDraw c`). Let them grow, with the count of the link `L k`
growing strictly from `N k` to `N (k + 1)`. Then the jitters and drops of the messages
`N k (D ω) (L k)` on the links `L k`, `k < K`, are independent with the laws of the prior, and
independent of the draw with the jitters and drops of all messages masked (`maskDraw 0`). -/
theorem streaming_causalCounts_iid [Finite H] [DecidableEq H] (hD : Prior m f P D)
    {N : ℕ → Draw H R → H × H → ℕ} (hNm : ∀ k, Measurable (N k))
    (hcausal : ∀ k c d, N k (maskDraw c d) = c ↔ N k d = c) {L : ℕ → H × H}
    (hgrow : ∀ k d, N k d ≤ N (k + 1) d ∧ N k d (L k) < N (k + 1) d (L k)) (K : ℕ) :
    HasLaw (fun ω (k : Fin K) => linkDraw D (L k).1 (L k).2 (N k (D ω) (L k)) ω)
        (Measure.pi fun k : Fin K => (f.pktJitterLaw (L k).1 (L k).2).prod
          (dropLaw (f.lossProbability (L k).1 (L k).2))) P
      ∧ IndepFun (fun ω => maskDraw 0 (D ω))
        (fun ω (k : Fin K) => linkDraw D (L k).1 (L k).2 (N k (D ω) (L k)) ω) P := by
  obtain ⟨hY, hν, hJ, hDr⟩ := prior_parts hD
  have _ := hD.prob
  have hYD : ∀ ω, Draw.ofParts (partsOf D ω) = D ω := fun ω =>
    Draw.ofParts_eq _ (hD.split_swap ω)
  have hN : ∀ k c, MeasurableSet[sigmaBelow sigmaNonLink linkCoord c]
      {x : PartsSpace H R | N k (Draw.ofParts x) = c} := fun k c => by
    have hset : {x : PartsSpace H R | N k (Draw.ofParts x) = c}
        = maskParts c ⁻¹' {x | N k (Draw.ofParts x) = c} :=
      Set.ext fun x => (hcausal k c (Draw.ofParts x)).symm
    rw [hset]
    exact measurable_maskParts c (((hNm k).comp measurable_ofParts) (measurableSet_singleton c))
  obtain ⟨hlaw, hind⟩ := parts_hasLaw_indep hν hJ hDr hN (fun k x => hgrow k (Draw.ofParts x)) K
  have hB : Measurable fun x (k : Fin K) =>
      linkCoord (R := R) (L k) (N k (Draw.ofParts x) (L k)) x :=
    measurable_pi_iff.mpr fun k => measurable_eval_index
      (X := fun n => linkCoord (R := R) (L k) n) (measurable_linkCoord (L k))
      ((measurable_pi_apply (L k)).comp ((hNm k).comp measurable_ofParts))
  have hind' : IndepFun (maskParts (R := R) 0)
      (fun x (k : Fin K) => linkCoord (L k) (N k (Draw.ofParts x) (L k)) x)
      (P.map (partsOf D)) := hind
  have e1 : (fun ω (k : Fin K) => linkDraw D (L k).1 (L k).2 (N k (D ω) (L k)) ω)
      = (fun x (k : Fin K) => linkCoord (L k) (N k (Draw.ofParts x) (L k)) x) ∘ partsOf D := by
    funext ω k
    simp only [Function.comp_apply, hYD]
    rfl
  have e2 : (fun ω => maskDraw 0 (D ω)) = (Draw.ofParts ∘ maskParts 0) ∘ partsOf D := by
    funext ω
    simp only [Function.comp_apply, ofParts_maskParts, hYD]
  rw [e1, e2]
  exact ⟨hlaw.comp ⟨hY, rfl⟩, indepFun_comp_of_map hY (measurable_ofParts.comp
    (measurable_pi_iff.mpr fun p => (measurable_maskPart 0 p).comp (measurable_pi_apply p))) hB
    (hind'.comp measurable_ofParts measurable_id)⟩

/-- Masking twice with the same counts masks once. -/
theorem maskDraw_maskDraw (c : H × H → ℕ) (d : Draw H R) :
    maskDraw c (maskDraw c d) = maskDraw c d := by
  simp only [maskDraw]
  congr 1 <;> funext i j q <;> split_ifs <;> rfl

/-- **The draws a coded run consumes after its stopping steps are i.i.d. under the prior**
(`streaming_codedRun_stepConsumed_iid`). Let `S k` be steps of the run `codedStatesM τ` of a
measurable coded solution, each decided by the run up to it (`hstop`), and `L k` links, such that
`S k ≤ S (k + 1)` and the run sends on the link `L k` between the steps `S k` and `S (k + 1)`.
Then the jitters and drops of the next messages on the links `L k` after the steps `S k` (the
message number `sentCount (L k)` at step `S k`), `k < K`, are independent with the laws of the
prior, and independent of the draw with the jitters and drops of all messages masked. -/
theorem streaming_codedRun_stepConsumed_iid [Finite H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] [MeasurableSpace Msg] (hD : Prior m f P D)
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    {S : ℕ → Draw H R → ℕ} (hSm : ∀ k, Measurable (S k))
    (hstop : ∀ k d d', (∀ t ≤ S k d, codedStatesM τ m f la t d' = codedStatesM τ m f la t d) →
      S k d' = S k d) {L : ℕ → H × H}
    (hgrow : ∀ k d, S k d ≤ S (k + 1) d ∧
      (codedStatesM τ m f la (S k d) d).sentCount (L k).1 (L k).2
        < (codedStatesM τ m f la (S (k + 1) d) d).sentCount (L k).1 (L k).2) (K : ℕ) :
    HasLaw (fun ω (k : Fin K) => linkDraw D (L k).1 (L k).2
        ((codedStatesM τ m f la (S k (D ω)) (D ω)).sentCount (L k).1 (L k).2) ω)
        (Measure.pi fun k : Fin K => (f.pktJitterLaw (L k).1 (L k).2).prod
          (dropLaw (f.lossProbability (L k).1 (L k).2))) P
      ∧ IndepFun (fun ω => maskDraw 0 (D ω)) (fun ω (k : Fin K) => linkDraw D (L k).1 (L k).2
        ((codedStatesM τ m f la (S k (D ω)) (D ω)).sentCount (L k).1 (L k).2) ω) P := by
  have hmono : ∀ d {s t}, s ≤ t → (codedStatesM τ m f la s d).sentCount
      ≤ (codedStatesM τ m f la t d).sentCount := fun d _ _ h =>
    statesM_sentCount_mono (codedSimUncoded τ la) la d h
  have key : ∀ k c d₁ d₂, maskDraw c d₁ = maskDraw c d₂ →
      Function.uncurry (codedStatesM τ m f la (S k d₁) d₁).sentCount = c →
      Function.uncurry (codedStatesM τ m f la (S k d₂) d₂).sentCount = c := by
    intro k c d₁ d₂ hd h
    have hrun : ∀ t ≤ S k d₁, codedStatesM τ m f la t d₂ = codedStatesM τ m f la t d₁ :=
      fun t ht => (codedStatesM_eq_of_maskDraw_eq τ la hd t fun ℓ =>
        (hmono d₁ ht ℓ.1 ℓ.2).trans (congrFun h ℓ).le).symm
    rw [hstop k d₁ d₂ hrun, hrun _ le_rfl]
    exact h
  have hst : Measurable fun cst : CodedState H R Msg => cst.toState := (comap_measurable _).fst
  have hsc : Measurable fun st : State H R (Msg × CodedSend) => st.sentCount :=
    (comap_measurable _).snd.snd.snd.snd.snd.fst
  have hNm : ∀ k, Measurable fun d =>
      Function.uncurry (codedStatesM τ m f la (S k d) d).sentCount :=
    fun k => measurable_eval_index (fun n => (measurable_pi_iff.mpr fun ℓ : H × H =>
      (measurable_pi_apply ℓ.2).comp ((measurable_pi_apply ℓ.1).comp
        (hsc.comp hst))).comp (hτ.states_measurable m f la n)) (hSm k)
  exact streaming_causalCounts_iid hD hNm (fun k c d => ⟨key k c _ d (maskDraw_maskDraw c d),
    key k c d _ (maskDraw_maskDraw c d).symm⟩) (fun k d => ⟨fun ℓ => hmono d (hgrow k d).1 ℓ.1 ℓ.2,
      (hgrow k d).2⟩) K

end Streaming

end Unisono.Solutions.Adaptive
