/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.DependentConcentrationV2

/-!
# Draws at predictable indices

A run reads the draws of a sequence `X 0, X 1, …` at indices `Q 0 < Q 1 < …` that it chooses
as it goes: whether the `k`-th index is `n` is decided before the `n`-th draw is seen. If each
draw is independent of what is known before it and has law `μ`, the draws at the chosen indices
are again independent with law `μ`, and independent of what is known at the start (optional
skipping).

## The general statement

Let `𝒢 n` be what is known before the `n`-th draw: a filtration with `X n` known at `n + 1` and
independent of `𝒢 n`. Let `{Q k = n}` be known before the `n`-th draw. Splitting an event over
the values of the `k`-th index, the draw at that index factors off
(`measure_inter_eval_stopping_eq_tsum`, `indep_stopping_eval`, `hasLaw_stopping_eval`). By
induction over the indices, the probability that an event known at the start happens and the
draws at the first `N` indices lie in given sets is the product of the probabilities
(`measure_iInter_stopping_eq`), and at most the product of bounds when the laws differ
(`measure_iInter_adapted_le`). So the draws at the first `N` indices have the law
`Measure.pi fun _ => μ` (`hasLaw_stopping_fin`), all of them the law
`Measure.infinitePi fun _ => μ` (`hasLaw_stopping_infinitePi`), and they are independent of what
is known at the start (`indep_stopping_fin`).

## Independent draws and an independent outside σ-algebra

For mutually independent draws and an outside σ-algebra `m₀` independent of all of them, the
σ-algebras `sigmaBefore m₀ X n` of `m₀` and the first `n` draws form such a filtration
(`filtrationBefore`, `indep_sigmaBefore`).

## The streaming prior

On a link, the per-message jitter and drop of message `n` form a draw of this kind, with the other
parts of the draw as the outside σ-algebra. So the jitters and drops of the messages that a run
chooses to send, at indices it decides before seeing their draws, are independent with the law of
one message, and independent of the other parts of the draw
(`streaming_stopping_pktJitter_dropped_iid`). The run may read the other parts, those of the other
links included, in any order.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## The general statement -/

section Core

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {P : Measure Ω}

/-- An event is the disjoint union of its parts on which an index takes each of its values. -/
theorem measure_eq_tsum_inter_eq {G : Set Ω} {q : Ω → ℕ}
    (hG : ∀ n, MeasurableSet (G ∩ {ω | q ω = n})) :
    P G = ∑' n, P (G ∩ {ω | q ω = n}) := by
  have hset : G = ⋃ n, G ∩ {ω | q ω = n} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨q ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  conv_lhs => rw [hset]
  exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun ω ha hb =>
    hab (ha.2.symm.trans hb.2)) hG

/-- **The draw at a random index, split over the values of the index**
(`measure_inter_eval_stopping_eq_tsum`). Let `X n` be known at `n + 1` and independent of what
is known before it, and let the part of an event `G` on which the index `q` is `n` be known
before the `n`-th draw, for every `n`. Then the probability that `G` happens and the draw at `q`
lies in `S q` is the sum over `n` of the probability that `G` happens with `q = n`, times the
probability that the `n`-th draw lies in `S n`. -/
theorem measure_inter_eval_stopping_eq_tsum (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {q : Ω → ℕ}
    {G : Set Ω} (hG : ∀ n, MeasurableSet[𝒢 n] (G ∩ {ω | q ω = n})) {S : ℕ → Set α}
    (hS : ∀ n, MeasurableSet (S n)) :
    P (G ∩ {ω | X (q ω) ω ∈ S (q ω)}) = ∑' n, P (G ∩ {ω | q ω = n}) * P (X n ⁻¹' S n) := by
  have hset : G ∩ {ω | X (q ω) ω ∈ S (q ω)} = ⋃ n, (G ∩ {ω | q ω = n}) ∩ X n ⁻¹' S n := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro h
      exact ⟨q ω, ⟨h.1, rfl⟩, h.2⟩
    · rintro ⟨n, ⟨h1, rfl⟩, h3⟩
      exact ⟨h1, h3⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n => (G ∩ {ω | q ω = n}) ∩ X n ⁻¹' S n) :=
    fun a b hab => Set.disjoint_left.mpr fun ω ha hb =>
      hab ((show q ω = a from ha.1.2).symm.trans (show q ω = b from hb.1.2))
  rw [hset, measure_iUnion hdisj fun n => (𝒢.le n _ (hG n)).inter (𝒢.le (n + 1) _ (hX n (hS n)))]
  refine tsum_congr fun n => ?_
  rw [Set.inter_comm (G ∩ {ω | q ω = n}) (X n ⁻¹' S n),
    (Indep_iff _ _ _).1 (hind n) _ _ ⟨S n, hS n, rfl⟩ (hG n), mul_comm]

/-- **The draw at a random index has the law of one draw and is independent of what is known
when the index is chosen** (`indep_stopping_eval`). Under the conditions of
`measure_inter_eval_stopping_eq_tsum`, if every draw has law `μ`, the probability that `G`
happens and the draw at `q` lies in `A` is `P G * μ A`. -/
theorem indep_stopping_eval (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {μ : Measure α}
    (hlaw : ∀ n, P.map (X n) = μ) {q : Ω → ℕ} {G : Set Ω}
    (hG : ∀ n, MeasurableSet[𝒢 n] (G ∩ {ω | q ω = n})) {A : Set α} (hA : MeasurableSet A) :
    P (G ∩ {ω | X (q ω) ω ∈ A}) = P G * μ A := by
  have h : P (G ∩ {ω | X (q ω) ω ∈ A}) = ∑' n, P (G ∩ {ω | q ω = n}) * P (X n ⁻¹' A) :=
    measure_inter_eval_stopping_eq_tsum 𝒢 hX hind hG (S := fun _ => A) fun _ => hA
  have hXn : ∀ n, P (X n ⁻¹' A) = μ A := fun n => by
    rw [← hlaw n, Measure.map_apply ((hX n).mono (𝒢.le _) le_rfl) hA]
  simp only [hXn] at h
  rw [h, ENNReal.tsum_mul_right, ← measure_eq_tsum_inter_eq fun n => 𝒢.le n _ (hG n)]

/-- The draw at a random index lies in a set with probability at most a bound on the probability
for every single draw, on any event known when the index is chosen. -/
theorem measure_inter_eval_stopping_le (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {q : Ω → ℕ}
    {G : Set Ω} (hG : ∀ n, MeasurableSet[𝒢 n] (G ∩ {ω | q ω = n})) {S : ℕ → Set α}
    (hS : ∀ n, MeasurableSet (S n)) {p : ℝ≥0∞} (hp : ∀ n, P (X n ⁻¹' S n) ≤ p) :
    P (G ∩ {ω | X (q ω) ω ∈ S (q ω)}) ≤ P G * p := by
  rw [measure_inter_eval_stopping_eq_tsum 𝒢 hX hind hG hS,
    measure_eq_tsum_inter_eq (P := P) fun n => 𝒢.le n _ (hG n), ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun n => mul_le_mul' le_rfl (hp n)

/-- **What is known before the `N`-th index is chosen.** If an event `F` is known at the start,
the event that `F` happens and the draws at the first `N` indices lie in given sets, restricted
to the `N`-th index being `n`, is known before the `n`-th draw: the first `N` indices are less
than `n` there, and each is decided before its own draw. -/
theorem measurableSet_stopping_inter_eq (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n)) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[𝒢 n] {ω | Q k ω = n}) (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω)
    {F : Set Ω} (hF : MeasurableSet[𝒢 0] F) {S : ℕ → ℕ → Set α}
    (hS : ∀ k n, MeasurableSet (S k n)) (N n : ℕ) :
    MeasurableSet[𝒢 n] ((F ∩ ⋂ k ∈ Finset.range N, {ω | X (Q k ω) ω ∈ S k (Q k ω)})
      ∩ {ω | Q N ω = n}) := by
  have hset : (F ∩ ⋂ k ∈ Finset.range N, {ω | X (Q k ω) ω ∈ S k (Q k ω)}) ∩ {ω | Q N ω = n}
      = (F ∩ {ω | Q N ω = n})
        ∩ ⋂ k ∈ Finset.range N, ⋃ m ∈ Finset.range n, ({ω | Q k ω = m} ∩ X m ⁻¹' S k m) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_preimage, Finset.mem_range]
    constructor
    · rintro ⟨⟨hF, hk⟩, hN⟩
      refine ⟨⟨hF, hN⟩, fun k hkN => ⟨Q k ω, ?_, rfl, hk k hkN⟩⟩
      rw [← hN]
      exact strictMono_nat_of_lt_succ (fun k => hQmono k ω) hkN
    · rintro ⟨⟨hF, hN⟩, hk⟩
      refine ⟨⟨hF, fun k hkN => ?_⟩, hN⟩
      obtain ⟨m, -, hm, hSm⟩ := hk k hkN
      rw [hm]
      exact hSm
  rw [hset]
  refine ((𝒢.mono (Nat.zero_le n) _ hF).inter (hQ N n)).inter
    (Finset.measurableSet_biInter _ fun k _ => Finset.measurableSet_biUnion _ fun m hm => ?_)
  have hmn : m + 1 ≤ n := Finset.mem_range.mp hm
  exact (𝒢.mono (Nat.le_of_succ_le hmn) _ (hQ k m)).inter (𝒢.mono hmn _ (hX m (hS k m)))

/-- The event of the first `N + 1` draws, split off the last. -/
theorem inter_biInter_range_succ (F : Set Ω) (A : ℕ → Set Ω) (N : ℕ) :
    F ∩ ⋂ k ∈ Finset.range (N + 1), A k = (F ∩ ⋂ k ∈ Finset.range N, A k) ∩ A N := by
  rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_left_comm, Set.inter_comm]

/-- **Draws at predictable increasing indices, with bounds** (`measure_iInter_adapted_le`). Let
`X n` be known at `n + 1` and independent of what is known before it, let the indices
`Q 0 < Q 1 < …` be predictable (`{Q k = n}` is known before the `n`-th draw), and let every
draw lie in the set `S k n` of step `k` with probability at most `p k`. Then the probability
that an event `F` known at the start happens and the draw at each of the first `N` indices
`Q k` lies in `S k (Q k)` is at most `P F` times the product of the `p k`. -/
theorem measure_iInter_adapted_le (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[𝒢 n] {ω | Q k ω = n}) (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω)
    {F : Set Ω} (hF : MeasurableSet[𝒢 0] F) {S : ℕ → ℕ → Set α}
    (hS : ∀ k n, MeasurableSet (S k n)) {p : ℕ → ℝ≥0∞} (hp : ∀ k n, P (X n ⁻¹' S k n) ≤ p k)
    (N : ℕ) :
    P (F ∩ ⋂ k ∈ Finset.range N, {ω | X (Q k ω) ω ∈ S k (Q k ω)})
      ≤ P F * ∏ k ∈ Finset.range N, p k := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.notMem_empty, isEmpty_Prop, not_false_eq_true,
      Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ, Finset.prod_empty, mul_one, le_refl]
  | succ N ih =>
    rw [inter_biInter_range_succ, Finset.prod_range_succ, ← mul_assoc]
    exact (measure_inter_eval_stopping_le 𝒢 hX hind
      (measurableSet_stopping_inter_eq 𝒢 hX hQ hQmono hF hS N) (hS N) (hp N)).trans
      (mul_le_mul' ih le_rfl)

/-- **Draws at predictable increasing indices are independent with the law of one draw**
(`measure_iInter_stopping_eq`). Under the conditions of `measure_iInter_adapted_le`, if every
draw has law `μ`, the probability that an event `F` known at the start happens and the draw at
each of the first `N` indices `Q k` lies in `A k` is `P F` times the product of the `μ (A k)`. -/
theorem measure_iInter_stopping_eq (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {μ : Measure α}
    (hlaw : ∀ n, P.map (X n) = μ) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[𝒢 n] {ω | Q k ω = n}) (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω)
    {F : Set Ω} (hF : MeasurableSet[𝒢 0] F) {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    (N : ℕ) :
    P (F ∩ ⋂ k ∈ Finset.range N, {ω | X (Q k ω) ω ∈ A k})
      = P F * ∏ k ∈ Finset.range N, μ (A k) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.notMem_empty, isEmpty_Prop, not_false_eq_true,
      Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ, Finset.prod_empty, mul_one]
  | succ N ih =>
    rw [inter_biInter_range_succ, Finset.prod_range_succ, ← mul_assoc, ← ih]
    exact indep_stopping_eval 𝒢 hX hind hlaw
      (measurableSet_stopping_inter_eq 𝒢 hX hQ hQmono hF (S := fun k _ => A k)
        (fun k _ => hA k) N) (hA N)

end Core

/-! ## The law of the draws at predictable indices -/

section Laws

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {P : Measure Ω}

/-- The draw at a random index is measurable when the draws and the index are. -/
theorem measurable_eval_index {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n)) {q : Ω → ℕ}
    (hq : Measurable q) : Measurable fun ω => X (q ω) ω := by
  have h : Measurable fun p : Ω × ℕ => X p.2 p.1 :=
    measurable_from_prod_countable_left fun n => hX n
  exact h.comp (measurable_id.prodMk hq)

/-- **The draw at a predictable index has the law of one draw** (`hasLaw_stopping_eval`): the
case of `indep_stopping_eval` for the whole space. -/
theorem hasLaw_stopping_eval [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {μ : Measure α}
    (hlaw : ∀ n, P.map (X n) = μ) {q : Ω → ℕ} (hq : ∀ n, MeasurableSet[𝒢 n] {ω | q ω = n}) :
    HasLaw (fun ω => X (q ω) ω) μ P := by
  have hXm : ∀ n, Measurable (X n) := fun n => (hX n).mono (𝒢.le _) le_rfl
  have hm : Measurable fun ω => X (q ω) ω :=
    measurable_eval_index hXm (measurable_to_countable' fun n => 𝒢.le n _ (hq n))
  refine ⟨hm.aemeasurable, Measure.ext fun A hA => ?_⟩
  have h := indep_stopping_eval 𝒢 hX hind hlaw (G := Set.univ)
    (fun n => by rw [Set.univ_inter]; exact hq n) hA
  rw [Set.univ_inter, measure_univ, one_mul] at h
  rw [Measure.map_apply hm hA]
  exact h

omit [MeasurableSpace α] in
/-- The draws at the first `N` indices lie in the sets `s k` when the draw at each index `k < N`
lies in the set extended by the whole space beyond `N`. -/
theorem preimage_pi_stopping (X : ℕ → Ω → α) (Q : ℕ → Ω → ℕ) (N : ℕ) (s : Fin N → Set α) :
    (fun ω (k : Fin N) => X (Q k ω) ω) ⁻¹' Set.univ.pi s
      = ⋂ k ∈ Finset.range N,
        {ω | X (Q k ω) ω ∈ (if h : k < N then s ⟨k, h⟩ else Set.univ)} := by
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

/-- The product over `k < N` of the sets extended by the whole space is the product over
`Fin N`. -/
theorem prod_range_dite (μ : Measure α) (N : ℕ) (s : Fin N → Set α) :
    ∏ k ∈ Finset.range N, μ (if h : k < N then s ⟨k, h⟩ else Set.univ)
      = ∏ k : Fin N, μ (s k) := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => μ (if h : k < N then s ⟨k, h⟩ else Set.univ)) N]
  refine Finset.prod_congr rfl fun k _ => ?_
  show μ (if h : (k : ℕ) < N then s ⟨k, h⟩ else Set.univ) = μ (s k)
  rw [dite_eq_left k.isLt]

/-- **The draws at the first `N` predictable indices have the law of `N` independent draws**
(`hasLaw_stopping_fin`). Under the conditions of `measure_iInter_stopping_eq`, the draws
`X (Q 0), …, X (Q (N - 1))` have the law `Measure.pi fun _ => μ`. -/
theorem hasLaw_stopping_fin [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {μ : Measure α}
    (hlaw : ∀ n, P.map (X n) = μ) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[𝒢 n] {ω | Q k ω = n}) (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω)
    (N : ℕ) : HasLaw (fun ω (k : Fin N) => X (Q k ω) ω) (Measure.pi fun _ : Fin N => μ) P := by
  have hXm : ∀ n, Measurable (X n) := fun n => (hX n).mono (𝒢.le _) le_rfl
  have : IsProbabilityMeasure μ := by
    rw [← hlaw 0]
    exact (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  have hm : Measurable fun ω (k : Fin N) => X (Q k ω) ω := measurable_pi_iff.mpr fun k =>
    measurable_eval_index hXm (measurable_to_countable' fun n => 𝒢.le n _ (hQ k n))
  refine ⟨hm.aemeasurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hA : ∀ k, MeasurableSet (if h : k < N then s ⟨k, h⟩ else Set.univ) := fun k => by
    split_ifs with h
    exacts [hs _, MeasurableSet.univ]
  have h := measure_iInter_stopping_eq 𝒢 hX hind hlaw hQ hQmono MeasurableSet.univ hA N
  rw [Set.univ_inter, measure_univ, one_mul, prod_range_dite] at h
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), preimage_pi_stopping, h]

/-- **The draws at the first `N` predictable indices are independent of what is known at the
start** (`indep_stopping_fin`). Under the conditions of `measure_iInter_stopping_eq`, the draws
`X (Q 0), …, X (Q (N - 1))` are independent of `𝒢 0`. -/
theorem indep_stopping_fin [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {μ : Measure α}
    (hlaw : ∀ n, P.map (X n) = μ) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[𝒢 n] {ω | Q k ω = n}) (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω)
    (N : ℕ) :
    Indep (𝒢 0) (MeasurableSpace.comap (fun ω (k : Fin N) => X (Q k ω) ω) inferInstance) P := by
  have hXm : ∀ n, Measurable (X n) := fun n => (hX n).mono (𝒢.le _) le_rfl
  have hm : Measurable fun ω (k : Fin N) => X (Q k ω) ω := measurable_pi_iff.mpr fun k =>
    measurable_eval_index hXm (measurable_to_countable' fun n => 𝒢.le n _ (hQ k n))
  refine IndepSets.indep (𝒢.le 0) hm.comap_le (@MeasurableSpace.isPiSystem_measurableSet Ω (𝒢 0))
    ((isPiSystem_pi (α := fun _ : Fin N => α)).comap fun ω (k : Fin N) => X (Q k ω) ω)
    (@MeasurableSpace.generateFrom_measurableSet Ω (𝒢 0)).symm ?_ ?_
  · rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
    rfl
  · rw [IndepSets_iff]
    rintro F _ hF ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hA : ∀ k, MeasurableSet (if h : k < N then s ⟨k, h⟩ else Set.univ) := fun k => by
      split_ifs with h
      exacts [hs _ (Set.mem_univ _), MeasurableSet.univ]
    have hF' := measure_iInter_stopping_eq 𝒢 hX hind hlaw hQ hQmono hF hA N
    have hU := measure_iInter_stopping_eq 𝒢 hX hind hlaw hQ hQmono MeasurableSet.univ hA N
    rw [Set.univ_inter, measure_univ, one_mul] at hU
    rw [preimage_pi_stopping, hF', hU]

/-- **All the draws at predictable indices have the law of an independent sequence**
(`hasLaw_stopping_infinitePi`). Under the conditions of `measure_iInter_stopping_eq`, the draws
`X (Q 0), X (Q 1), …` have the law `Measure.infinitePi fun _ => μ`. -/
theorem hasLaw_stopping_infinitePi [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ)
    {X : ℕ → Ω → α} (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P) {μ : Measure α}
    (hlaw : ∀ n, P.map (X n) = μ) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[𝒢 n] {ω | Q k ω = n}) (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω) :
    HasLaw (fun ω k => X (Q k ω) ω) (Measure.infinitePi fun _ : ℕ => μ) P := by
  classical
  have hXm : ∀ n, Measurable (X n) := fun n => (hX n).mono (𝒢.le _) le_rfl
  have : IsProbabilityMeasure μ := by
    rw [← hlaw 0]
    exact (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  have hm : Measurable fun ω k => X (Q k ω) ω := measurable_pi_iff.mpr fun k =>
    measurable_eval_index hXm (measurable_to_countable' fun n => 𝒢.le n _ (hQ k n))
  refine ⟨hm.aemeasurable, Measure.eq_infinitePi (fun _ : ℕ => μ) fun s t ht => ?_⟩
  set N := s.sup id + 1 with hN
  have hsN : s ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hA : ∀ k, MeasurableSet (if k ∈ s then t k else Set.univ) := fun k => by
    split_ifs with h
    exacts [ht k, MeasurableSet.univ]
  have hset : (fun ω k => X (Q k ω) ω) ⁻¹' Set.pi (↑s) t
      = ⋂ k ∈ Finset.range N, {ω | X (Q k ω) ω ∈ (if k ∈ s then t k else Set.univ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iInter, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · intro h k _
      split_ifs with hk
      exacts [h k hk, Set.mem_univ _]
    · intro h k hk
      have h' := h k (Finset.mem_range.mp (hsN hk))
      rwa [ite_eq_left hk] at h'
  have h := measure_iInter_stopping_eq 𝒢 hX hind hlaw hQ hQmono MeasurableSet.univ hA N
  rw [Set.univ_inter, measure_univ, one_mul] at h
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k), hset, h,
    ← Finset.prod_subset hsN fun k _ hk => by rw [ite_eq_right hk, measure_univ]]
  exact Finset.prod_congr rfl fun k hk => by rw [ite_eq_left hk]

end Laws

/-! ## Independent draws and an independent outside σ-algebra -/

section Before

variable {Ω α : Type*} [MeasurableSpace α]

/-- The σ-algebra of an outside σ-algebra `m₀` and of the first `n` draws `X 0, …, X (n - 1)`. -/
abbrev sigmaBefore (m₀ : MeasurableSpace Ω) (X : ℕ → Ω → α) (n : ℕ) : MeasurableSpace Ω :=
  m₀ ⊔ ⨆ k ∈ Finset.range n, MeasurableSpace.comap (X k) inferInstance

/-- The σ-algebras `sigmaBefore` grow with the number of draws. -/
theorem sigmaBefore_mono (m₀ : MeasurableSpace Ω) (X : ℕ → Ω → α) :
    Monotone (sigmaBefore m₀ X) := fun _ b hab =>
  sup_le_sup_left (iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.range b) =>
    MeasurableSpace.comap (X k) inferInstance) k
    (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hab)) le_rfl) _

/-- The filtration of the σ-algebras `sigmaBefore`, for an outside σ-algebra and draws that are
measurable. -/
def filtrationBefore {m₀ mΩ : MeasurableSpace Ω} (h₀ : m₀ ≤ mΩ) {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable[mΩ] (X n)) : Filtration ℕ mΩ where
  seq := sigmaBefore m₀ X
  mono' := sigmaBefore_mono m₀ X
  le' := fun _ => sup_le h₀ (iSup₂_le fun k _ => (hX k).comap_le)

/-- The `n`-th draw is known once the first `n + 1` draws are. -/
theorem measurable_sigmaBefore_succ (m₀ : MeasurableSpace Ω) (X : ℕ → Ω → α) (n : ℕ) :
    Measurable[sigmaBefore m₀ X (n + 1)] (X n) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_right
    (le_iSup₂_of_le n (Finset.mem_range.mpr n.lt_succ_self) le_rfl))

/-- The product over a finite set of options, without the empty option, is the product over the
values. -/
theorem prod_erase_none {M : Type*} [CommMonoid M] (s : Finset (Option ℕ)) (g : Option ℕ → M) :
    ∏ i ∈ s.erase none, g i = ∏ k ∈ s.eraseNone, g (some k) := by
  classical
  rw [← Finset.map_some_eraseNone, Finset.prod_map]
  rfl

/-- **An outside σ-algebra independent of independent σ-algebras joins them**
(`iIndep_option`). If the σ-algebras `m k` are independent and `m₀` is independent of all of them
together, the family of `m₀` and the `m k` is independent. -/
theorem iIndep_option {m₀ : MeasurableSpace Ω} {m : ℕ → MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : iIndep m P) (h₀ : Indep m₀ (⨆ k, m k) P) :
    iIndep (fun i : Option ℕ => i.elim m₀ m) P := by
  classical
  rw [iIndep_iff]
  intro s f hf
  have hsome : P (⋂ k ∈ s.eraseNone, f (some k)) = ∏ k ∈ s.eraseNone, P (f (some k)) :=
    (iIndep_iff _ _).1 hm _ fun k hk => hf (some k) (Finset.mem_eraseNone.mp hk)
  by_cases hn : none ∈ s
  · have hinter : ⋂ i ∈ s, f i = f none ∩ ⋂ k ∈ s.eraseNone, f (some k) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_eraseNone]
      constructor
      · intro h
        exact ⟨h none hn, fun k hk => h (some k) hk⟩
      · rintro ⟨h1, h2⟩ (_ | k) hi
        exacts [h1, h2 k hi]
    have hmeas : MeasurableSet[⨆ k, m k] (⋂ k ∈ s.eraseNone, f (some k)) :=
      Finset.measurableSet_biInter _ fun k hk =>
        le_iSup m k _ (hf (some k) (Finset.mem_eraseNone.mp hk))
    calc P (⋂ i ∈ s, f i) = P (f none) * ∏ k ∈ s.eraseNone, P (f (some k)) := by
          rw [hinter, (Indep_iff _ _ _).1 h₀ _ _ (hf none hn) hmeas, hsome]
      _ = P (f none) * ∏ i ∈ s.erase none, P (f i) := by rw [prod_erase_none]
      _ = ∏ i ∈ s, P (f i) := Finset.mul_prod_erase s (fun i => P (f i)) hn
  · have hinter : ⋂ i ∈ s, f i = ⋂ k ∈ s.eraseNone, f (some k) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_eraseNone]
      constructor
      · exact fun h k hk => h (some k) hk
      · rintro h (_ | k) hi
        exacts [absurd hi hn, h k hi]
    calc P (⋂ i ∈ s, f i) = ∏ k ∈ s.eraseNone, P (f (some k)) := by rw [hinter, hsome]
      _ = ∏ i ∈ s.erase none, P (f i) := (prod_erase_none s fun i => P (f i)).symm
      _ = ∏ i ∈ s, P (f i) := by rw [Finset.erase_eq_of_notMem hn]

/-- **The draws of an independent sequence are independent of the outside σ-algebra and the
draws before them** (`indep_sigmaBefore`), when the outside σ-algebra is independent of all the
draws together. -/
theorem indep_sigmaBefore {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} (h₀ : m₀ ≤ mΩ)
    {X : ℕ → Ω → α} (hX : ∀ n, Measurable[mΩ] (X n))
    (hind : iIndep (fun k => MeasurableSpace.comap (X k) inferInstance) P)
    (hind₀ : Indep m₀ (⨆ k, MeasurableSpace.comap (X k) inferInstance) P) (n : ℕ) :
    Indep (MeasurableSpace.comap (X n) inferInstance) (sigmaBefore m₀ X n) P := by
  have hle : ∀ i : Option ℕ,
      (i.elim m₀ fun k => MeasurableSpace.comap (X k) inferInstance) ≤ mΩ := by
    rintro (_ | k)
    exacts [h₀, (hX k).comap_le]
  have h := indep_iSup_of_disjoint hle (iIndep_option hind hind₀) (S := {some n})
    (T := {i | i = none ∨ ∃ k < n, i = some k}) (Set.disjoint_singleton_left.mpr fun h => by
      rcases h with h | ⟨k, hk, hkn⟩
      · exact Option.some_ne_none n h
      · exact absurd (Option.some_injective _ hkn) (ne_of_gt hk))
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_)
    (le_iSup₂_of_le (some n) rfl le_rfl)
  exact sup_le (le_iSup₂_of_le none (Or.inl rfl) le_rfl) (iSup₂_le fun k hk =>
    le_iSup₂_of_le (some k) (Or.inr ⟨k, Finset.mem_range.mp hk, rfl⟩) le_rfl)

end Before

/-! ## The streaming prior -/

section Streaming

open Unisono.Spec

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- The parts of the draw other than the per-message jitters and drops of the link from `i`
to `j`. -/
def otherParts (i j : H) : Set (StreamingWorld.Part H R) :=
  {p | p ≠ .pktJitter i j ∧ ∀ q, p ≠ .dropped i j q}

/-- The σ-algebra of the parts of the draw `D` other than the per-message jitters and drops of
the link from `i` to `j`. -/
abbrev otherPartsSigma (D : Ω → StreamingWorld.Draw H R) (i j : H) : MeasurableSpace Ω :=
  ⨆ p ∈ otherParts (R := R) i j,
    MeasurableSpace.comap (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p) inferInstance

/-- The draw of message `n` on the link from `i` to `j`: its extra jitter, and whether it is
dropped. -/
def linkDraw (D : Ω → StreamingWorld.Draw H R) (i j : H) (n : ℕ) (ω : Ω) : ℝ × Bool :=
  ((D ω).pktJitter i j n, (D ω).dropped i j n)

/-- **The jitters and drops of the messages a run chooses on a link are independent, with the
law of one message, and independent of the rest of the draw**
(`streaming_stopping_pktJitter_dropped_iid`). Let the draw be measurable, and let a run choose
the indices `Q 0 < Q 1 < …` of messages on the link from `i` to `j` so that whether the `k`-th
index is `n` is decided from the other parts of the draw (`otherPartsSigma`, those of the other
links included) and the jitters and drops of the messages before `n` on this link
(`sigmaBefore`). Then the jitters and drops of the first `N` chosen messages are independent,
each with the law `pktJitterLaw i j` times `dropLaw (lossProbability i j)`, and independent of
the other parts of the draw. -/
theorem streaming_stopping_pktJitter_dropped_iid [Countable H]
    (hD : StreamingWorld.Prior m f P D) (hDm : Measurable D) (i j : H) {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k n, MeasurableSet[sigmaBefore (otherPartsSigma D i j) (linkDraw D i j) n]
      {ω | Q k ω = n})
    (hQmono : ∀ k ω, Q k ω < Q (k + 1) ω) (N : ℕ) :
    HasLaw (fun ω (k : Fin N) => linkDraw D i j (Q k ω) ω)
        (Measure.pi fun _ : Fin N =>
          (f.pktJitterLaw i j).prod (StreamingWorld.dropLaw (f.lossProbability i j))) P
      ∧ Indep (otherPartsSigma D i j)
        (MeasurableSpace.comap (fun ω (k : Fin N) => linkDraw D i j (Q k ω) ω) inferInstance)
        P := by
  have _ := hD.prob
  set o := GenerativeWorld.refOrientation H with ho
  have hpm : ∀ p, Measurable fun ω => (D ω).part o p := fun p =>
    (StreamingWorld.measurable_part o p).comp hDm
  have hJm : Measurable fun ω => (D ω).pktJitter i j :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_pktJitter)).comp hDm
  have hDrm : ∀ n, Measurable fun ω => (D ω).dropped i j n := fun n =>
    ((measurable_pi_apply n).comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_dropped))).comp hDm
  have hXm : ∀ n, Measurable (linkDraw D i j n) := fun n =>
    ((measurable_pi_apply n).comp hJm).prodMk (hDrm n)
  have h₀ : otherPartsSigma D i j ≤ ‹MeasurableSpace Ω› := iSup₂_le fun p _ => (hpm p).comap_le
  -- the jitters and the drops of the link, as whole sequences, are independent
  have hJD : IndepFun (fun ω => (D ω).pktJitter i j) (fun ω => (D ω).dropped i j) P :=
    Optimal.V2.streaming_indepFun_parts hD (S := {.pktJitter i j})
      (T := Set.range (StreamingWorld.Part.dropped i j))
      (Set.disjoint_left.mpr fun p hp hp' => by
        obtain ⟨n, rfl⟩ := hp'
        exact absurd (Set.mem_singleton_iff.mp hp) fun h => by cases h)
      (measurable_pi_apply (⟨.pktJitter i j, rfl⟩ :
        ↥({StreamingWorld.Part.pktJitter i j} : Set (StreamingWorld.Part H R))))
      (measurable_pi_iff.mpr fun n => measurable_pi_apply
        (⟨.dropped i j n, n, rfl⟩ : ↥(Set.range (StreamingWorld.Part.dropped (R := R) i j))))
  -- the draws of the messages are independent
  have hdrop : iIndepFun (fun n ω => (D ω).dropped i j n) P :=
    (hD.independent o).precomp (g := fun n => StreamingWorld.Part.dropped i j n)
      fun a b h => (StreamingWorld.Part.dropped.inj h).2.2
  have hXi : iIndep (fun n => MeasurableSpace.comap (linkDraw D i j n) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).1 (Optimal.V2.iIndepFun_prodMk_of_measurable
      (fun n => (measurable_pi_apply n).comp hJm) hDrm
      (Optimal.V2.iIndepFun_eval_injective (hD.pktJitter_law i j) Function.injective_id)
      hdrop hJD)
  -- the other parts of the draw are independent of all the draws of the link
  set T : Set (StreamingWorld.Part H R) := {p | p = .pktJitter i j ∨ ∃ q, p = .dropped i j q}
    with hT
  have hX₀ : Indep (otherPartsSigma D i j)
      (⨆ n, MeasurableSpace.comap (linkDraw D i j n) inferInstance) P := by
    refine indep_of_indep_of_le_right (indep_iSup_of_disjoint (fun p => (hpm p).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 (hD.independent o)) (S := otherParts i j) (T := T)
      (Set.disjoint_left.mpr fun p hp hpT => hpT.elim hp.1 fun ⟨q, hq⟩ => hp.2 q hq)) ?_
    refine iSup_le fun n => measurable_iff_comap_le.mp ?_
    have h1 := (comap_measurable (m := inferInstance) fun ω => (D ω).part o (.pktJitter i j)).mono
      (le_iSup₂_of_le (f := fun p (_ : p ∈ T) => MeasurableSpace.comap
        (fun ω => (D ω).part o p) inferInstance) (.pktJitter i j) (Or.inl rfl) le_rfl) le_rfl
    have h2 := (comap_measurable (m := inferInstance) fun ω => (D ω).part o (.dropped i j n)).mono
      (le_iSup₂_of_le (f := fun p (_ : p ∈ T) => MeasurableSpace.comap
        (fun ω => (D ω).part o p) inferInstance) (.dropped i j n) (Or.inr ⟨n, rfl⟩) le_rfl) le_rfl
    exact ((measurable_pi_apply n).comp h1).prodMk h2
  -- the law of the draw of one message
  have hlaw : ∀ n, P.map (linkDraw D i j n)
      = (f.pktJitterLaw i j).prod (StreamingWorld.dropLaw (f.lossProbability i j)) := fun n => by
    have h1 : P.map (fun ω => (D ω).pktJitter i j n) = f.pktJitterLaw i j :=
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw i j) n).hasLaw.fun_comp
        (hD.pktJitter_law i j)).map_eq
    have h2 := (hD.dropped_law i j n).map_eq
    have hind : IndepFun (fun ω => (D ω).pktJitter i j n) (fun ω => (D ω).dropped i j n) P :=
      hJD.comp (measurable_pi_apply n) (measurable_pi_apply n)
    rw [← h1, ← h2]
    exact (indepFun_iff_map_prod_eq_prod_map_map ((measurable_pi_apply n).comp hJm).aemeasurable
      (hDrm n).aemeasurable).mp hind
  have hind' := indep_sigmaBefore h₀ hXm hXi hX₀
  refine ⟨hasLaw_stopping_fin (filtrationBefore h₀ hXm) (measurable_sigmaBefore_succ _ _) hind'
    hlaw hQ hQmono N, ?_⟩
  exact indep_of_indep_of_le_left (indep_stopping_fin (filtrationBefore h₀ hXm)
    (measurable_sigmaBefore_succ _ _) hind' hlaw hQ hQmono N) le_sup_left

end Streaming

end Unisono.Solutions.Adaptive
