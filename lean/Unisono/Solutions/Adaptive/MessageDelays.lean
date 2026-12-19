/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RequestRounds

/-!
# Messages that are lost or late

The probability that attempts at a block are lost or late, where the delays of the messages are part
of the attempts. A message fails when it is dropped or its own jitter is above a limit `J`; these
draws are i.i.d. over the messages whatever the run does. An attempt also fails when a process that
it shares with other messages, an episode of a link, of a host or of the shared channel, or a shared
jitter, loses or delays messages too much in a window of time; such windows start at times that do
not depend on the network, so these events do not depend on the draws of the messages.

* `attemptsBoundBy`, `chosen_attempts_fail_by_le`: the bound `attemptsBound` for attempts with
  different failure probabilities.
* `waitIn`, `overIn`, `overTwice`: the wait in a window, and bounds of the probability that it is
  above a limit in one window and in two (`measure_waitIn_gt_le`, `measure_two_waitIn_gt_le`).
* `LevelIn`, `measure_levelIn_le`: a redrawn jitter is above a limit in a window.
* `DelayProc`, `OnBase`: the processes that lose or delay messages between two hosts, and quantities
  that do not depend on any of them, such as captures and the times at which a clock reads a value.
* `DelayWindows`, `fails`, `failBound`, `pairBound`: limits and windows for the processes; an
  attempt may be lost or late; bounds of the probability for one attempt and for two
  (`measure_fails_le`, `measure_two_fails_le`), in terms of two-phase episodes (`DelayEpisodes`).
* `not_lost_and_observed_le`: a message whose processes stay below their limits, that is not dropped
  and has a jitter of at most `J` is not lost and is handled within `DelayWindows.delay`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## Attempts with different failure probabilities -/

section Attempts

/-- The attempts of `range K` before attempt `a` and after attempt `a + s`. -/
def outerAttempts (K a s : ℕ) : Finset ℕ := (Finset.range K).filter fun i => i < a ∨ a + s < i

/-- **The bound for attempts that differ** (`attemptsBoundBy`): for `K` attempts, attempt `i` of
which is dropped with probability at most `p i`, and `n` other symbols of the code block, of which
`r` must fail too and each is dropped with probability at most `pO`; `d a s` bounds the probability
that the attempts `a` and `a + s` both fail at their times, and `dO` that another symbol does. -/
def attemptsBoundBy (K n r : ℕ) (p : ℕ → ℝ) (pO dO : ℝ) (d : ℕ → ℕ → ℝ) : ℝ :=
  (∏ i ∈ Finset.range K, p i) * ((n.choose r : ℝ) * pO ^ r + n * dO)
    + ∑ s ∈ Finset.range K, ∑ a ∈ Finset.range (K - s), (∏ i ∈ outerAttempts K a s, p i) * d a s

/-- The number of attempts before `a` and after `a + s`. -/
theorem card_outerAttempts {K a s : ℕ} (h : a + s < K) :
    (outerAttempts K a s).card = K - 1 - s := by
  have hset : outerAttempts K a s = Finset.range a ∪ Finset.Ico (a + s + 1) K := by
    ext i
    simp only [outerAttempts, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ico]
    omega
  rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hi hi' => by
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hi'
    omega), Finset.card_range, Nat.card_Ico]
  omega

/-- With the same bounds for all attempts, `attemptsBoundBy` is at most `attemptsBound`. -/
theorem attemptsBoundBy_le (K n r : ℕ) {p : ℕ → ℝ} {p' pO dO : ℝ} {d : ℕ → ℕ → ℝ} {d' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hpp : ∀ i < K, p i ≤ p') (hO : 0 ≤ pO) (hOp : pO ≤ p') (hdO : 0 ≤ dO)
    (hdO' : dO ≤ d' 0) (hd : ∀ a s, 0 ≤ d a s) (hdd : ∀ a s, a + s < K → d a s ≤ d' s) :
    attemptsBoundBy K n r p pO dO d ≤ attemptsBound K n r p' d' := by
  have hp' : 0 ≤ p' := hO.trans hOp
  have hprod : ∀ s : Finset ℕ, (∀ i ∈ s, i < K) → ∏ i ∈ s, p i ≤ p' ^ s.card := fun s hs =>
    (Finset.prod_le_prod₀ (fun i _ => hp i) fun i hi => hpp i (hs i hi)).trans_eq
      (Finset.prod_const p')
  unfold attemptsBoundBy attemptsBound
  refine add_le_add ?_ (Finset.sum_le_sum fun s hs => ?_)
  · refine mul_le_mul ?_ (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hO hOp r)
      (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left hdO' (Nat.cast_nonneg _))) ?_
      (pow_nonneg hp' _)
    · have h := hprod (Finset.range K) fun i hi => Finset.mem_range.1 hi
      rwa [Finset.card_range] at h
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hO _))
        (mul_nonneg (Nat.cast_nonneg _) hdO)
  · rw [Finset.mem_range] at hs
    have h : ∀ a ∈ Finset.range (K - s), (∏ i ∈ outerAttempts K a s, p i) * d a s
        ≤ p' ^ (K - 1 - s) * d' s := fun a ha => by
      rw [Finset.mem_range] at ha
      have has : a + s < K := by omega
      have h1 := hprod (outerAttempts K a s) fun i hi =>
        Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      rw [card_outerAttempts has] at h1
      exact mul_le_mul h1 (hdd a s has) (hd a s) (pow_nonneg hp' _)
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul, mul_assoc]

variable {H : Type} {R : ℕ} {T : Type} [LinearOrder T] {q : T → Draw H R → H × H → ℕ}
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {D : Ω → Draw H R}

/-- Where every attempt is dropped or fails at its times, all are dropped, or a first and a last one
fail at their times and those before and after them are dropped. -/
private theorem attempts_cases_outer {K : ℕ} {timed dropped : ℕ → Prop}
    (h : ∀ i < K, timed i ∨ dropped i) :
    (∀ i < K, dropped i) ∨ ∃ s < K, ∃ a < K - s, timed a ∧ timed (a + s)
      ∧ ∀ i ∈ outerAttempts K a s, dropped i := by
  classical
  set N : Finset ℕ := (Finset.range K).filter timed with hN
  rcases N.eq_empty_or_nonempty with hne | hne
  · exact Or.inl fun i hi => (h i hi).resolve_left fun ht =>
      Finset.notMem_empty i (hne ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ht⟩)
  · have ha := Finset.mem_filter.1 (N.min'_mem hne)
    have hb := Finset.mem_filter.1 (N.max'_mem hne)
    have hle : N.min' hne ≤ N.max' hne := N.min'_le_max' hne
    have hbK := Finset.mem_range.1 hb.1
    refine Or.inr ⟨N.max' hne - N.min' hne, by omega, N.min' hne, by omega, ha.2, ?_,
      fun i hi => ?_⟩
    · rw [Nat.add_sub_cancel' hle]
      exact hb.2
    · obtain ⟨hiK, hout⟩ := Finset.mem_filter.1 hi
      refine (h i (Finset.mem_range.1 hiK)).resolve_left fun ht => ?_
      have hiN : i ∈ N := Finset.mem_filter.2 ⟨hiK, ht⟩
      have h₁ := N.min'_le i hiN
      have h₂ := N.le_max' i hiN
      omega

/-- **All attempts of a run and the code block fail** (`chosen_attempts_fail_by_le`): the bound
`chosen_attempts_fail_le` for attempts with different drop probabilities and different probabilities
to fail at their times. -/
theorem chosen_attempts_fail_by_le [Finite H] [DecidableEq H] [Countable T]
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t)) {A : Set (ℝ × Bool)}
    (hA : MeasurableSet A) {pm : κ → ℝ≥0∞} (hpm : ∀ a, drawLaw f (x a).link A ≤ pm a)
    {K r : ℕ} {M : ℕ → Finset κ} {O : Finset κ}
    (hM : ∀ i < K, ∀ i' < K, i ≠ i' → Disjoint (M i) (M i')) (hO : ∀ i < K, Disjoint (M i) O)
    {TA : ℕ → Set (Draw H R)} {TO : κ → Set (Draw H R)} (hTA : ∀ i, MaskInvariant (TA i))
    (hTO : ∀ a, MaskInvariant (TO a)) {p : ℕ → ℝ} (hp0 : ∀ i, 0 ≤ p i) {pO : ℝ} (hpO0 : 0 ≤ pO)
    (hpM : ∀ i < K, ∑ a ∈ M i, pm a ≤ ENNReal.ofReal (p i))
    (hpO : ∀ a ∈ O, pm a ≤ ENNReal.ofReal pO) {dO : ℝ} (hdO0 : 0 ≤ dO) {d : ℕ → ℕ → ℝ}
    (hd0 : ∀ a s, 0 ≤ d a s)
    (hd : ∀ a s, a + s < K → P {ω | D ω ∈ TA a ∩ TA (a + s)} ≤ ENNReal.ofReal (d a s))
    (hdO : ∀ a ∈ O, P {ω | D ω ∈ TO a} ≤ ENNReal.ofReal dO) :
    P {ω | (∀ i < K, D ω ∈ TA i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ a ∈ S, D ω ∈ TO a ∨ D ω ∈ (x a).sentIn Set.univ A}
      ≤ ENNReal.ofReal (attemptsBoundBy K O.card r p pO dO d) := by
  classical
  have _ := hD.prob
  have huniv : MaskInvariant (Set.univ : Set (Draw H R)) := ⟨.univ, fun _ _ => Iff.rfl⟩
  have hgroups := fun (J : Finset ℕ) (S : Finset κ) (hJ : ∀ i ∈ J, i < K) (hSO : S ⊆ O)
      {F : Set (Draw H R)} (hF : MaskInvariant F) =>
    (measure_chosen_groups_le hD hq hqm hmono x hdis hA hpm J M S
      (fun i hi i' hi' => hM i (hJ i hi) i' (hJ i' hi'))
      (fun i hi => (hO i (hJ i hi)).mono_right hSO) hF).trans (mul_le_mul' le_rfl (mul_le_mul'
        (Finset.prod_le_prod fun i hi => hpM i (hJ i hi))
        (Finset.prod_le_prod fun a ha => hpO a (hSO ha))))
  simp only [← ENNReal.ofReal_prod_of_nonneg fun i _ => hp0 i, Finset.prod_const,
    ← ENNReal.ofReal_pow hpO0] at hgroups
  set G₁ : Finset κ → Set Ω := fun S => {ω | D ω ∈ Set.univ
    ∧ (∀ i ∈ Finset.range K, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
    ∧ ∀ a ∈ S, D ω ∈ (x a).sentIn Set.univ A}
  set G₂ : κ → Set Ω := fun b => {ω | D ω ∈ TO b
    ∧ (∀ i ∈ Finset.range K, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
    ∧ ∀ a ∈ (∅ : Finset κ), D ω ∈ (x a).sentIn Set.univ A}
  set G₃ : ℕ → ℕ → Set Ω := fun s a => {ω | D ω ∈ TA a ∩ TA (a + s)
    ∧ (∀ i ∈ outerAttempts K a s, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
    ∧ ∀ a ∈ (∅ : Finset κ), D ω ∈ (x a).sentIn Set.univ A}
  have hcover : {ω | (∀ i < K, D ω ∈ TA i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ a ∈ S, D ω ∈ TO a ∨ D ω ∈ (x a).sentIn Set.univ A}
      ⊆ ((⋃ S ∈ O.powersetCard r, G₁ S) ∪ ⋃ b ∈ O, G₂ b)
        ∪ ⋃ s ∈ Finset.range K, ⋃ a ∈ Finset.range (K - s), G₃ s a := by
    rintro ω ⟨hall, S, hSO, hSr, hS⟩
    rcases attempts_cases_outer hall with hU | ⟨s, hs, a, ha, hta, htb, hU⟩
    · have hU' : ∀ i ∈ Finset.range K, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A := fun i hi =>
        hU i (Finset.mem_range.1 hi)
      refine Or.inl ?_
      by_cases hx : ∃ a ∈ S, D ω ∈ TO a
      · obtain ⟨a, haS, haT⟩ := hx
        exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (hSO haS)) ⟨haT, hU', by simp⟩)
      · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨hSO, hSr⟩))
          ⟨trivial, hU', fun a ha => (hS a ha).resolve_left fun h => hx ⟨a, ha, h⟩⟩)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hs)) (Set.mem_biUnion
        (Finset.mem_coe.2 (Finset.mem_range.2 ha)) ⟨⟨hta, htb⟩, hU, by simp⟩))
  have hpr : ∀ J : Finset ℕ, 0 ≤ ∏ i ∈ J, p i := fun J => Finset.prod_nonneg fun i _ => hp0 i
  have h₁ : ∀ S ∈ O.powersetCard r,
      P (G₁ S) ≤ ENNReal.ofReal ((∏ i ∈ Finset.range K, p i) * pO ^ r) := fun S hS => by
    obtain ⟨hSO, hSr⟩ := Finset.mem_powersetCard.1 hS
    refine (hgroups (Finset.range K) S (fun i hi => Finset.mem_range.1 hi) hSO huniv).trans ?_
    rw [hSr, ← ENNReal.ofReal_mul (hpr _)]
    exact (mul_le_mul' prob_le_one le_rfl).trans_eq (one_mul _)
  have h₂ : ∀ b ∈ O, P (G₂ b) ≤ ENNReal.ofReal ((∏ i ∈ Finset.range K, p i) * dO) := fun b hb => by
    refine (hgroups (Finset.range K) ∅ (fun i hi => Finset.mem_range.1 hi)
      (Finset.empty_subset _) (hTO b)).trans ?_
    rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one, mul_one, mul_comm _ dO,
      ENNReal.ofReal_mul hdO0]
    exact mul_le_mul' (hdO b hb) le_rfl
  have h₃ : ∀ s ∈ Finset.range K, ∀ a ∈ Finset.range (K - s),
      P (G₃ s a) ≤ ENNReal.ofReal ((∏ i ∈ outerAttempts K a s, p i) * d a s) := fun s hs a ha => by
    rw [Finset.mem_range] at hs ha
    refine (hgroups (outerAttempts K a s) ∅
      (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1) (Finset.empty_subset _)
      (F := TA a ∩ TA (a + s)) ⟨(hTA a).1.inter (hTA (a + s)).1, fun c d =>
        and_congr ((hTA a).2 c d) ((hTA (a + s)).2 c d)⟩).trans ?_
    rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one, mul_one, mul_comm _ (d a s),
      ENNReal.ofReal_mul (hd0 a s)]
    exact mul_le_mul' (hd a s (by omega)) le_rfl
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _)
      (measure_biUnion_finset_le _ _))) ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun s _ => measure_biUnion_finset_le _ _))).trans ?_))
  refine (add_le_add (add_le_add (Finset.sum_le_sum h₁) (Finset.sum_le_sum h₂))
    (Finset.sum_le_sum fun s hs => Finset.sum_le_sum (h₃ s hs))).trans_eq ?_
  have hp1 : 0 ≤ (∏ i ∈ Finset.range K, p i) * pO ^ r := mul_nonneg (hpr _) (pow_nonneg hpO0 _)
  have hp2 : 0 ≤ (∏ i ∈ Finset.range K, p i) * dO := mul_nonneg (hpr _) hdO0
  have hp3 : ∀ s a, 0 ≤ (∏ i ∈ outerAttempts K a s, p i) * d a s := fun s a =>
    mul_nonneg (hpr _) (hd0 a s)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hp1, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => hp2,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => hp1) (Finset.sum_nonneg fun _ _ => hp2)]
  simp only [← ENNReal.ofReal_sum_of_nonneg fun a _ => hp3 _ a]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun a _ => hp3 s a,
    ← ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun _ _ => hp1)
      (Finset.sum_nonneg fun _ _ => hp2))
      (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => hp3 s a)]
  congr 1
  simp only [attemptsBoundBy, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

end Attempts

/-! ## The wait in a window -/

section Waits

/-- **The wait in a window** (`waitIn`): the backlog of the path `x` at `t` plus the growth of the
path over the window `[t, t + β]`, a bound of its backlog at every time of the window
(`backlogM_le_waitIn`). -/
def waitIn (x : ℝ → ℝ) (t β : ℝ) : ℝ := backlogM x t + (valueAfter x (t + β) - valueAfter x t)

/-- The backlog at a time of the window is at most the wait in the window. -/
theorem backlogM_le_waitIn {x : ℝ → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) {t β τ : ℝ} (h₁ : t ≤ τ) (h₂ : τ ≤ t + β) :
    backlogM x τ ≤ waitIn x t β := by
  have hle := backlogM_add_le hmono hright t (sub_nonneg.2 h₁)
  rw [add_sub_cancel] at hle
  have hmax : max 0 (backlogM x t - (τ - t)) ≤ backlogM x t :=
    max_le (backlogM_nonneg hright t) (by linarith)
  rw [waitIn, valueAfter_eq (hright _), valueAfter_eq (hright _)]
  linarith [hmono h₂]

/-- A window with a positive wait is active. -/
theorem activeIn_of_waitIn_pos {x : ℝ → ℝ} {t β : ℝ} (h : 0 < waitIn x t β) : ActiveIn x t β := by
  by_contra hnot
  simp only [ActiveIn, not_or, not_lt] at hnot
  unfold waitIn at h
  linarith [hnot.1, hnot.2]

/-- The wait in a window is a measurable function of the path and of the start of the window. -/
theorem measurable_waitIn_comp {α : Type*} [MeasurableSpace α] {x : α → ℝ → ℝ} {t : α → ℝ}
    (hx : Measurable x) (ht : Measurable t) (β : ℝ) : Measurable fun a => waitIn (x a) (t a) β :=
  (measurable_backlogM_comp hx ht).add ((measurable_valueAfter_comp hx (ht.add_const β)).sub
    (measurable_valueAfter_comp hx ht))

/-- The masses of the Poisson law. -/
theorem poissonMeasure_singleton_eq (c : NNReal) (n : ℕ) : poissonMeasure c {n}
    = ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / n.factorial) := by
  rw [poissonMeasure_singleton]

/-- The masses of the Poisson law sum to one. -/
theorem tsum_poissonMeasure_singleton (c : NNReal) : ∑' n, poissonMeasure c {n} = 1 := by
  simp only [poissonMeasure_singleton_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (hasSum_one_poissonMeasure c).summable, (hasSum_one_poissonMeasure c).tsum_eq,
    ENNReal.ofReal_one]

/-- **The compound Poisson law above `s`**: at most the mean number `c` of episodes times the
probability that one of them is above `s`, plus `c²` for two and more. -/
theorem pauseLaw_Ioi_le (c : NNReal) (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ}
    (hs : 0 ≤ s) :
    GenerativeWorld.pauseLaw c μ (Set.Ioi s) ≤ c * μ (Set.Ioi s) + c * c := by
  have hpois := poissonMeasure_singleton_eq c
  have h0 : GenerativeWorld.sumLaw μ 0 (Set.Ioi s) = 0 := by
    simp [GenerativeWorld.sumLaw, not_lt.2 hs]
  have h1 : GenerativeWorld.sumLaw μ 1 = μ := by
    rw [GenerativeWorld.sumLaw, GenerativeWorld.sumLaw, Measure.dirac_zero_conv]
  rw [GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Ioi]
  simp only [smul_apply, smul_eq_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable, h0,
    mul_zero, zero_add, zero_add, h1]
  refine add_le_add (mul_le_mul' ?_ le_rfl) ?_
  · rw [hpois, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact mul_le_of_le_one_left c.coe_nonneg (Real.exp_le_one_iff.2 (neg_nonpos.2 c.coe_nonneg))
  · have hterm : ∀ n, poissonMeasure c {n + 1 + 1}
        * GenerativeWorld.sumLaw μ (n + 1 + 1) (Set.Ioi s) ≤ c * c * poissonMeasure c {n} :=
      fun n => by
        have _ := GenerativeWorld.sumLaw_prob μ (n + 1 + 1)
        refine (mul_le_mul' le_rfl prob_le_one).trans ?_
        rw [mul_one, hpois, hpois, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul c.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfac : (n.factorial : ℝ) ≤ (n + 1 + 1).factorial :=
          Nat.cast_le.2 (Nat.factorial_le (by omega))
        rw [show (c : ℝ) * c * (Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / n.factorial)
          = Real.exp (-(c : ℝ)) * (c : ℝ) ^ (n + 1 + 1) / n.factorial by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    refine (tsum_le_tsum hterm).trans_eq ?_
    rw [ENNReal.tsum_mul_left, tsum_poissonMeasure_singleton, mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The bound of the probability that one episode is longer than `s`, with an upper bound `E x` of
`e^(-x)`. -/
def tailIn (E : ℝ → ℝ) (e : TwoPhaseEpisodes) (s : ℝ) : ℝ :=
  e.weight * E (e.rate₁ * s) + (1 - e.weight) * E (e.rate₂ * s)

/-- **The bound of the probability that the wait in a window of length `β` is above `s`**
(`overIn`): the smaller of the bound of an active window, and of the bound that the backlog at the
start is above `s` or that an episode begins in the window that is longer than `s` or meets another
one. -/
def overIn (E : ℝ → ℝ) (e : TwoPhaseEpisodes) (s β : ℝ) : ℝ :=
  min (onceIn e β) (e.longer E s + e.rate * β * (tailIn E e s + e.load + e.rate * β))

/-- **The bound of the probability that the waits in two windows are above their limits**
(`overTwice`), for windows of lengths `β` and `β'`, the second with the limit `s'` and starting at
least `g` after the end of the first. -/
def overTwice (E : ℝ → ℝ) (e : TwoPhaseEpisodes) (β s' β' g : ℝ) : ℝ :=
  e.longer E (e.used g + s') + onceIn e β * (e.rate * (e.used g + β'))

variable {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
  (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
include hv hE

/-- `tailIn` is nonnegative. -/
theorem tailIn_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tailIn E e s :=
  have hE0 : ∀ x, 0 ≤ x → 0 ≤ E x := fun x hx => (Real.exp_pos _).le.trans (hE x hx)
  add_nonneg (mul_nonneg hv.weight_nonneg (hE0 _ (mul_nonneg hv.rate₁_pos.le hs)))
    (mul_nonneg hv.one_sub_weight_nonneg (hE0 _ (mul_nonneg hv.rate₂_pos.le hs)))

/-- `overIn` is nonnegative. -/
theorem overIn_nonneg {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) : 0 ≤ overIn E e s β :=
  have hr := mul_nonneg hv.rate_nonneg hβ
  le_min (onceIn_nonneg hv hβ) (add_nonneg (hv.longer_nonneg hE hs) (mul_nonneg hr
    (add_nonneg (add_nonneg (tailIn_nonneg hv hE hs) hv.load_nonneg) hr)))

/-- `overTwice` is nonnegative. -/
theorem overTwice_nonneg {β s' β' g : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s') (hβ' : 0 ≤ β') (hg : 0 ≤ g) :
    0 ≤ overTwice E e β s' β' g :=
  have hu := hv.used_nonneg hg
  add_nonneg (hv.longer_nonneg hE (add_nonneg hu hs)) (mul_nonneg (onceIn_nonneg hv hβ)
    (mul_nonneg hv.rate_nonneg (add_nonneg hu hβ')))

/-- An episode is longer than `s ≥ 0` with probability at most `tailIn`. -/
theorem law_Ioi_le {s : ℝ} (hs : 0 ≤ s) : e.law (Set.Ioi s) ≤ ENNReal.ofReal (tailIn E e s) := by
  have hw := hv.one_sub_weight_nonneg
  have hE0 : ∀ x, 0 ≤ x → 0 ≤ E x := fun x hx => (Real.exp_pos _).le.trans (hE x hx)
  have h₁ := mul_nonneg hv.rate₁_pos.le hs
  have h₂ := mul_nonneg hv.rate₂_pos.le hs
  simp only [TwoPhaseEpisodes.law, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [expMeasure_Ioi hv.rate₁_pos hs, expMeasure_Ioi hv.rate₂_pos hs, tailIn,
    ENNReal.ofReal_add (mul_nonneg hv.weight_nonneg (hE0 _ h₁)) (mul_nonneg hw (hE0 _ h₂)),
    ENNReal.ofReal_mul hv.weight_nonneg, ENNReal.ofReal_mul hw, neg_mul, neg_mul]
  exact add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hE _ h₁)))
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hE _ h₂)))

variable {X : Ω → ℝ → ℝ} (hX : EpisodeProcess e.rate e.law X P)
include hX

/-- **The path grows by more than `s` over a window of length `β`** with probability at most
`rate β (tailIn + rate β)`. -/
theorem measure_increment_gt_le (t : ℝ) {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) :
    P {ω | s < X ω (t + β) - X ω t}
      ≤ ENNReal.ofReal (e.rate * β * (tailIn E e s + e.rate * β)) := by
  have _ := hv.subExp.prob
  have hr := mul_nonneg hv.rate_nonneg hβ
  have hlaw := hX.law t (t + β) (by linarith)
  rw [add_sub_cancel_left] at hlaw
  change P ((fun ω => X ω (t + β) - X ω t) ⁻¹' Set.Ioi s) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
  refine (pauseLaw_Ioi_le _ _ hs).trans ?_
  have hc : ((Real.toNNReal (e.rate * β) : NNReal) : ℝ≥0∞) = ENNReal.ofReal (e.rate * β) := rfl
  rw [hc, mul_add, ENNReal.ofReal_add (mul_nonneg hr (tailIn_nonneg hv hE hs)) (mul_nonneg hr hr),
    ENNReal.ofReal_mul hr, ENNReal.ofReal_mul hr]
  exact add_le_add (mul_le_mul' le_rfl (law_Ioi_le hv hE hs)) le_rfl

/-- **The wait in a window is above `s` with probability at most `overIn`.** -/
theorem measure_waitIn_gt_le (t : ℝ) {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) :
    P {ω | s < waitIn (X ω) t β} ≤ ENNReal.ofReal (overIn E e s β) := by
  have hr := mul_nonneg hv.rate_nonneg hβ
  unfold overIn
  rw [ENNReal.ofReal_min]
  refine le_min ((measure_mono fun ω hω => activeIn_of_waitIn_pos (hs.trans_lt hω)).trans
    (measure_activeIn_le hv hX t hβ)) ?_
  have hcover : {ω | s < waitIn (X ω) t β} ⊆ ({ω | s < backlogM (X ω) t}
      ∪ ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi 0
        ∩ (fun ω => X ω (t + β) - X ω t) ⁻¹' Set.Ioi 0)) ∪ {ω | s < X ω (t + β) - X ω t} := by
    intro ω hω
    have h0 := backlogM_nonneg (hX.rightContinuous ω) t
    have hI : 0 ≤ X ω (t + β) - X ω t := sub_nonneg.2 (hX.monotone ω (by linarith))
    simp only [waitIn, valueAfter_eq (hX.rightContinuous ω _), Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq,
      not_or, not_and_or, not_lt] at hnot
    rcases hnot with ⟨⟨h1, h2 | h2⟩, h3⟩ <;> linarith
  have hboth : P ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi 0
      ∩ (fun ω => X ω (t + β) - X ω t) ⁻¹' Set.Ioi 0)
      ≤ ENNReal.ofReal (e.load * (e.rate * β)) := by
    rw [(indepFun_backlogM_later_increment hX le_rfl hβ).measure_inter_preimage_eq_mul _ _
      measurableSet_Ioi measurableSet_Ioi, ENNReal.ofReal_mul hv.load_nonneg]
    exact mul_le_mul' (hv.measure_pos_le hX t) (measure_increment_pos_le_mul hX t hβ)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (hv.measure_gt_le hE hX t hs) hboth))
    (measure_increment_gt_le hv hE hX t hs hβ)).trans_eq ?_))
  have h1 := hv.longer_nonneg hE hs
  have h2 := mul_nonneg hv.load_nonneg hr
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2)
    (mul_nonneg hr (add_nonneg (tailIn_nonneg hv hE hs) hr))]
  congr 1
  ring

/-- **The waits in two windows are above `s` and above `s'` with probability at most `overTwice`**,
when the second starts at least `g` after the end of the first. -/
theorem measure_two_waitIn_gt_le {t t' s s' β β' g : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (hg : 0 ≤ g) (ht : t + β + g ≤ t') :
    P {ω | s < waitIn (X ω) t β ∧ s' < waitIn (X ω) t' β'}
      ≤ ENNReal.ofReal (overTwice E e β s' β' g) := by
  have _ := hX.prob
  set u := e.used g with hu
  have hu0 : 0 ≤ u := hv.used_nonneg hg
  have hug : u ≤ g := TwoPhaseEpisodes.used_le g
  set I : Set Ω := (fun ω => X ω (t' - u + (u + β')) - X ω (t' - u)) ⁻¹' Set.Ioi 0 with hI
  have hIP : P I ≤ ENNReal.ofReal (e.rate * (u + β')) :=
    measure_increment_pos_le_mul hX (t' - u) (add_nonneg hu0 hβ')
  have hcover : {ω | s < waitIn (X ω) t β ∧ s' < waitIn (X ω) t' β'}
      ⊆ ({ω | u + s' < backlogM (X ω) (t' - u)} ∪ ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi 0 ∩ I))
        ∪ ((fun ω => X ω (t + β) - X ω t) ⁻¹' Set.Ioi 0 ∩ I) := by
    rintro ω ⟨h₁, h₂⟩
    have hmono := hX.monotone ω
    have hact := activeIn_of_waitIn_pos (hs.trans_lt h₁)
    simp only [ActiveIn, valueAfter_eq (hX.rightContinuous ω _)] at hact
    simp only [waitIn, valueAfter_eq (hX.rightContinuous ω _)] at h₂
    have hcase : u + s' < backlogM (X ω) (t' - u) ∨ ω ∈ I := by
      by_contra hnot
      simp only [not_or, not_lt, hI, Set.mem_preimage, Set.mem_Ioi] at hnot
      rw [show t' - u + (u + β') = t' + β' by ring] at hnot
      have hle := backlogM_add_le hmono (hX.rightContinuous ω) (t' - u) hu0
      rw [sub_add_cancel] at hle
      have h3 : X ω t' ≤ X ω (t' + β') := hmono (by linarith)
      have h4 : X ω (t' - u) ≤ X ω t' := hmono (by linarith)
      have h5 : max 0 (backlogM (X ω) (t' - u) - u) ≤ s' := max_le hs' (by linarith [hnot.1])
      linarith [hnot.2]
    rcases hcase with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases hact with h | h
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inr ⟨sub_pos.2 h, hc⟩
  have hr : 0 ≤ e.rate * (u + β') := mul_nonneg hv.rate_nonneg (add_nonneg hu0 hβ')
  have hA : P ((fun ω => backlogM (X ω) t) ⁻¹' Set.Ioi 0 ∩ I)
      ≤ ENNReal.ofReal (e.load * (e.rate * (u + β'))) := by
    rw [(indepFun_backlogM_later_increment hX (show t ≤ t' - u by linarith)
      (add_nonneg hu0 hβ')).measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      ENNReal.ofReal_mul hv.load_nonneg]
    exact mul_le_mul' (hv.measure_pos_le hX t) hIP
  have hB : P ((fun ω => X ω (t + β) - X ω t) ⁻¹' Set.Ioi 0 ∩ I)
      ≤ ENNReal.ofReal (e.rate * β * (e.rate * (u + β'))) := by
    let τ : ℕ → ℝ := fun n => match n with
      | 0 => t
      | 1 => t + β
      | 2 => t' - u
      | _ => t' - u + (u + β')
    have hτ : Monotone τ := monotone_nat_of_le_succ fun n => by
      match n with
      | 0 => exact (by linarith : t ≤ t + β)
      | 1 => exact (by linarith : t + β ≤ t' - u)
      | 2 => exact (by linarith : t' - u ≤ t' - u + (u + β'))
      | _ + 3 => exact le_rfl
    have hind : IndepFun (fun ω => X ω (t + β) - X ω t)
        (fun ω => X ω (t' - u + (u + β')) - X ω (t' - u)) P :=
      (hX.increments.nat hτ).indepFun (show (0 : ℕ) ≠ 2 by norm_num)
    rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      ENNReal.ofReal_mul (mul_nonneg hv.rate_nonneg hβ)]
    exact mul_le_mul' (measure_increment_pos_le_mul hX t hβ) hIP
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (hv.measure_gt_le hE hX (t' - u)
      (add_nonneg hu0 hs')) hA)) hB).trans_eq ?_))
  have h1 := hv.longer_nonneg hE (add_nonneg hu0 hs')
  have h2 := mul_nonneg hv.load_nonneg hr
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hβ) hr)]
  congr 1
  rw [overTwice, onceIn, ← hu]
  ring

end Waits

/-! ## The jitters in a window -/

section Levels

/-- **A value that is redrawn at the jumps of a count is above `s` in a window** (`LevelIn`): one of
the levels from the one at the start of the window `[t, t + β]` to the one at its end is. -/
def LevelIn (y : (ℝ → ℝ) × (ℤ → ℝ)) (s t β : ℝ) : Prop :=
  ∃ n : ℤ, ⌊valueAfter y.1 t⌋ ≤ n ∧ n ≤ ⌊valueAfter y.1 (t + β)⌋ ∧ s < y.2 n

/-- A redrawn value is at most `s` at every time of a window in which it is not above `s`. -/
theorem redrawn_le_of_not_levelIn {y : (ℝ → ℝ) × (ℤ → ℝ)} (hmono : Monotone y.1)
    (hright : ∀ t, ContinuousWithinAt y.1 (Set.Ici t) t) {s t β τ : ℝ} (h₁ : t ≤ τ)
    (h₂ : τ ≤ t + β) (h : ¬ LevelIn y s t β) : redrawn y.1 y.2 τ ≤ s := by
  by_contra hlt
  refine h ⟨⌊y.1 τ⌋, ?_, ?_, not_le.1 hlt⟩
  · rw [valueAfter_eq (hright _)]
    exact Int.floor_mono (hmono h₁)
  · rw [valueAfter_eq (hright _)]
    exact Int.floor_mono (hmono h₂)

/-- Whether a redrawn value is above `s` in a window is a measurable property. -/
theorem measurableSet_levelIn {α : Type*} [MeasurableSpace α] {y : α → (ℝ → ℝ) × (ℤ → ℝ)}
    {t : α → ℝ} (hy : Measurable y) (ht : Measurable t) (s β : ℝ) :
    MeasurableSet {a | LevelIn (y a) s (t a) β} := by
  have hset : {a | LevelIn (y a) s (t a) β} = ⋃ n : ℤ, {a | ⌊valueAfter (y a).1 (t a)⌋ ≤ n}
      ∩ ({a | n ≤ ⌊valueAfter (y a).1 (t a + β)⌋} ∩ {a | s < (y a).2 n}) := by
    ext a
    simp only [LevelIn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [hset]
  refine MeasurableSet.iUnion fun n => ?_
  have h₁ : Measurable fun a => ⌊valueAfter (y a).1 (t a)⌋ := Int.measurable_floor.comp
    (measurable_valueAfter_comp (measurable_fst.comp hy) ht)
  have h₂ : Measurable fun a => ⌊valueAfter (y a).1 (t a + β)⌋ := Int.measurable_floor.comp
    (measurable_valueAfter_comp (measurable_fst.comp hy) (ht.add_const β))
  exact (measurableSet_le h₁ measurable_const).inter ((measurableSet_le measurable_const h₂).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply n).comp (measurable_snd.comp hy))))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **An event of independent quantities, one value at a time**: where an event of `Y` has
probability at most `b x` for every fixed value `x` of `τ`, its probability at a random `τ`
independent of `Y` is at most the mean of `b`. -/
theorem measure_mem_le_lintegral_of_indepFun {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [IsProbabilityMeasure P] {τ : Ω → γ} {Y : Ω → β} (hτ : AEMeasurable τ P)
    (hY : AEMeasurable Y P) (hind : IndepFun τ Y P) {S : Set (γ × β)} (hS : MeasurableSet S)
    {b : γ → ℝ≥0∞} (hbm : Measurable b) (hb : ∀ x, P {ω | (x, Y ω) ∈ S} ≤ b x) :
    P {ω | (τ ω, Y ω) ∈ S} ≤ ∫⁻ ω, b (τ ω) ∂P := by
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  change P ((fun ω => (τ ω, Y ω)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply_of_aemeasurable (hτ.prodMk hY) hS,
    (indepFun_iff_map_prod_eq_prod_map_map hτ hY).mp hind, Measure.prod_apply hS,
    ← lintegral_map' hbm.aemeasurable hτ]
  refine lintegral_mono fun x => ?_
  rw [Measure.map_apply_of_aemeasurable hY (measurable_prodMk_left hS)]
  exact hb x

/-- **A further condition on an independent quantity**: where an event of `Y` has probability at
most `c` for every fixed value of `τ`, it keeps that factor jointly with an event of `τ`. -/
theorem measure_mem_inter_le_of_indepFun {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [IsProbabilityMeasure P] {τ : Ω → γ} {Y : Ω → β} (hτ : AEMeasurable τ P)
    (hY : AEMeasurable Y P) (hind : IndepFun τ Y P) {S : Set (γ × β)} (hS : MeasurableSet S)
    {B : Set γ} (hB : MeasurableSet B) {c : ℝ≥0∞} (hb : ∀ x, P {ω | (x, Y ω) ∈ S} ≤ c) :
    P {ω | τ ω ∈ B ∧ (τ ω, Y ω) ∈ S} ≤ P {ω | τ ω ∈ B} * c := by
  refine (measure_mem_le_lintegral_of_indepFun hτ hY hind ((measurable_fst hB).inter hS)
    (b := B.indicator fun _ => c) (measurable_const.indicator hB) fun x => ?_).trans ?_
  · by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      refine (measure_mono ?_).trans (hb x)
      exact fun ω hω => hω.2
    · rw [Set.indicator_of_notMem hx, nonpos_iff_eq_zero]
      refine measure_mono_null ?_ measure_empty
      exact fun ω hω => hx hω.1
  · have hfun : (fun ω => B.indicator (fun _ => c) (τ ω)) = (τ ⁻¹' B).indicator fun _ => c := rfl
    rw [hfun, lintegral_indicator_const₀ (hτ.nullMeasurableSet_preimage hB), mul_comm]
    exact le_rfl

/-- The mean number of jumps of a Poisson count. -/
theorem lintegral_pauseLaw_dirac_one (c : NNReal) :
    ∫⁻ x, ENNReal.ofReal x ∂(GenerativeWorld.pauseLaw c (Measure.dirac 1)) = c := by
  have hpois := poissonMeasure_singleton_eq c
  rw [GenerativeWorld.pauseLaw, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, StreamingWorld.sumLaw_dirac_one,
    lintegral_dirac' _ ENNReal.measurable_ofReal]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hterm : ∀ n : ℕ, poissonMeasure c {n + 1} * ENNReal.ofReal ((n + 1 : ℕ) : ℝ)
      = c * poissonMeasure c {n} := fun n => by
    rw [hpois, hpois, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul c.coe_nonneg]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp only [hterm, Nat.cast_zero, ENNReal.ofReal_zero, mul_zero, zero_add]
  rw [ENNReal.tsum_mul_left, tsum_poissonMeasure_singleton, mul_one]

/-- **A redrawn value is above `s` in a window of length `β`** with probability at most `1 + rate β`
times that of one level: its levels in the window are one more than the jumps of the count in it. -/
theorem measure_levelIn_le [IsProbabilityMeasure P] {rate : ℝ} (hrate : 0 ≤ rate) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {count : Ω → ℝ → ℝ} {level : Ω → ℤ → ℝ}
    (hcount : IsEpisodePath rate (Measure.dirac 1) (fun t ω => count ω t) P)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P)
    (hind : IndepFun count level P) (s t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    P {ω | LevelIn (count ω, level ω) s t β} ≤ ENNReal.ofReal (1 + rate * β) * μ (Set.Ioi s) := by
  have hr := mul_nonneg hrate hβ
  have hva : ∀ ω r, valueAfter (count ω) r = count ω r := fun ω r =>
    valueAfter_eq (hcount.rightContinuous ω r)
  have hcm : AEMeasurable count P := hcount.aemeasurable_path
  have hfl : ∀ r : ℝ, Measurable fun x : ℝ → ℝ => ⌊x r⌋ := fun r =>
    Int.measurable_floor.comp (measurable_pi_apply r)
  set τ : Ω → ℤ × ℤ := fun ω => (⌊count ω t⌋, ⌊count ω (t + β)⌋) with hτ
  have hτm : AEMeasurable τ P := ((hfl t).prodMk (hfl (t + β))).comp_aemeasurable hcm
  have hτi : IndepFun τ level P := hind.comp ((hfl t).prodMk (hfl (t + β))) measurable_id
  set S : Set ((ℤ × ℤ) × (ℤ → ℝ)) := ⋃ n : ℤ, {q | q.1.1 ≤ n ∧ n ≤ q.1.2 ∧ s < q.2 n} with hS
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun n =>
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply n).comp measurable_snd)))
  have hlev : ∀ n : ℤ, P {ω | s < level ω n} = μ (Set.Ioi s) := fun n => by
    change P (level ⁻¹' ((fun g : ℤ → ℝ => g n) ⁻¹' Set.Ioi s)) = _
    rw [← Measure.map_apply_of_aemeasurable hlevel.aemeasurable
      (measurable_pi_apply n measurableSet_Ioi), hlevel.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) n).measure_preimage
        measurableSet_Ioi.nullMeasurableSet]
  have hb : ∀ k : ℤ × ℤ, P {ω | (k, level ω) ∈ S}
      ≤ ((k.2 + 1 - k.1).toNat : ℝ≥0∞) * μ (Set.Ioi s) := fun k => by
    have hsub : {ω | (k, level ω) ∈ S} ⊆ ⋃ n ∈ Finset.Icc k.1 k.2, {ω | s < level ω n} := by
      intro ω hω
      obtain ⟨n, h1, h2, h3⟩ := Set.mem_iUnion.1 hω
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩)) h3
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [hlev, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, le_refl]
  have hset : {ω | LevelIn (count ω, level ω) s t β} = {ω | (τ ω, level ω) ∈ S} := by
    ext ω
    simp only [LevelIn, hva, hS, hτ, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hset]
  refine (measure_mem_le_lintegral_of_indepFun hτm hlevel.aemeasurable hτi hSm
    (b := fun k => ((k.2 + 1 - k.1).toNat : ℝ≥0∞) * μ (Set.Ioi s)) .of_discrete hb).trans ?_
  rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine mul_le_mul' ?_ le_rfl
  have hlaw := hcount.law t (t + β) (by linarith)
  rw [add_sub_cancel_left] at hlaw
  have hN : ∀ᵐ ω ∂P, ((((τ ω).2 + 1 - (τ ω).1).toNat : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal (count ω (t + β) - count ω t) + 1 := by
    filter_upwards [hcount.ae_int_at_dirac_one t, hcount.ae_int_at_dirac_one (t + β)]
      with ω ⟨a, ha⟩ ⟨b, hb⟩
    have hle : count ω t ≤ count ω (t + β) := hcount.monotone ω (by linarith)
    simp only [hτ, ha, hb, Int.floor_intCast] at hle ⊢
    have hab : a ≤ b := by exact_mod_cast hle
    have hcast : (((b + 1 - a).toNat : ℕ) : ℝ) = (b : ℝ) - a + 1 := by
      have h1 : (((b + 1 - a).toNat : ℕ) : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
      have h2 : (((b + 1 - a).toNat : ℕ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast h1
      rw [h2]
      push_cast
      ring
    rw [← ENNReal.ofReal_natCast, hcast, ENNReal.ofReal_add (by linarith) zero_le_one,
      ENNReal.ofReal_one]
  refine (lintegral_mono_ae hN).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← lintegral_map' ENNReal.measurable_ofReal.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
    lintegral_pauseLaw_dirac_one, add_comm, ENNReal.ofReal_add zero_le_one hr, ENNReal.ofReal_one]
  exact le_rfl

end Levels

/-! ## The processes that lose or delay messages -/

/-- The host `i` (`true`) or the host `j` (`false`). -/
def sideHost {H : Type} (i j : H) : Bool → H
  | true => i
  | false => j

/-- **The processes that lose or delay the messages between two hosts** (`DelayProc`). Side `true`
is that of host `i` and of the link from `i` to `j`, side `false` that of host `j` and of the link
from `j` to `i`: the outages of a link (`out`), the storms on the medium of a host (`med`) and on
the shared channel (`chan`), the bursts of losses of a link (`burst`), the pauses of a host (`host`)
and of a link (`link`), the jitter that a host's outgoing (`tx`) or incoming (`rx`) messages share,
and the link's own jitter (`own`). -/
inductive DelayProc
  | out (s : Bool)
  | med (s : Bool)
  | burst (s : Bool)
  | chan
  | host (s : Bool)
  | link (s : Bool)
  | tx (s : Bool)
  | own (s : Bool)
  | rx (s : Bool)
  deriving DecidableEq, Fintype

namespace DelayProc

/-- Whether a process is a jitter. -/
def jitter : DelayProc → Bool
  | tx _ => true
  | own _ => true
  | rx _ => true
  | _ => false

/-- Whether a process is a storm. -/
def storm : DelayProc → Bool
  | med _ => true
  | chan => true
  | _ => false

variable {H : Type} {R : ℕ}

/-- The path of a process in a draw and, for a jitter, its levels. -/
def value (i j : H) (d : Draw H R) : DelayProc → (Time → ℝ) × (ℤ → ℝ)
  | out s => (d.outage (sideHost i j s) (sideHost i j !s), 0)
  | med s => (d.mediumStorm (sideHost i j s), 0)
  | burst s => (d.stormLoss (sideHost i j s) (sideHost i j !s), 0)
  | chan => (d.channelStorm, 0)
  | host s => (d.hostPaused (sideHost i j s), 0)
  | link s => (d.linkPaused (sideHost i j s) (sideHost i j !s), 0)
  | tx s => (d.txJitterCount (sideHost i j s), d.txJitterLevel (sideHost i j s))
  | own s => (d.jitterCount (sideHost i j s) (sideHost i j !s),
      d.jitterLevel (sideHost i j s) (sideHost i j !s))
  | rx s => (d.rxJitterCount (sideHost i j s), d.rxJitterLevel (sideHost i j s))

/-- The path of a process does not depend on the jitters and drops of the messages. -/
theorem value_maskDraw [DecidableEq H] (i j : H) (c : H × H → ℕ) (d : Draw H R) (x : DelayProc) :
    value i j (maskDraw c d) x = value i j d x := by
  cases x <;> rfl

/-- The path of a process of a regular draw is nondecreasing. -/
theorem value_monotone {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Shaped f) (i j : H)
    (x : DelayProc) : Monotone (value i j d x).1 := by
  cases x
  exacts [hd.outage_monotone _ _, hd.mediumStorm_monotone _, hd.stormLoss_monotone _ _,
    hd.channelStorm_monotone, hd.hostPaused_monotone _, hd.linkPaused_monotone _ _,
    hd.txJitterCount_monotone _, hd.jitterCount_monotone _ _, hd.rxJitterCount_monotone _]

/-- The path of a process of a regular draw is right-continuous. -/
theorem value_right {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Shaped f) (i j : H)
    (x : DelayProc) (t : Time) : ContinuousWithinAt (value i j d x).1 (Set.Ici t) t := by
  cases x
  exacts [hd.outage_right _ _ t, hd.mediumStorm_right _ t, hd.stormLoss_right _ _ t,
    hd.channelStorm_right t, hd.hostPaused_right _ t, hd.linkPaused_right _ _ t,
    hd.txJitterCount_right _ t, hd.jitterCount_right _ _ t, hd.rxJitterCount_right _ t]

/-- **A process is above its limit `s` in the window `[t, t + β]`** (`Above`): for episodes, the
wait in the window is; for a jitter, a level in the window is. -/
def Above (x : DelayProc) (s β t : ℝ) (y : (Time → ℝ) × (ℤ → ℝ)) : Prop :=
  if x.jitter = true then LevelIn y s t β else s < waitIn y.1 t β

/-- Whether a process is above its limit is a measurable property of the window and of the
process. -/
theorem measurableSet_above (x : DelayProc) (s β : ℝ) {α : Type*} [MeasurableSpace α] {t : α → ℝ}
    {y : α → (Time → ℝ) × (ℤ → ℝ)} (ht : Measurable t) (hy : Measurable y) :
    MeasurableSet {a | x.Above s β (t a) (y a)} := by
  by_cases hx : x.jitter = true
  · simp only [Above, hx, ↓reduceIte]
    exact measurableSet_levelIn hy ht s β
  · simp only [Above, hx, Bool.false_eq_true, ↓reduceIte]
    exact measurableSet_lt measurable_const (measurable_waitIn_comp (measurable_fst.comp hy) ht β)

/-- A process is above every lower limit too. -/
theorem Above.mono {x : DelayProc} {s s' β t : ℝ} {y : (Time → ℝ) × (ℤ → ℝ)}
    (h : x.Above s β t y) (hs : s' ≤ s) : x.Above s' β t y := by
  unfold Above at h ⊢
  split_ifs at h ⊢
  · obtain ⟨n, h1, h2, h3⟩ := h
    exact ⟨n, h1, h2, hs.trans_lt h3⟩
  · exact hs.trans_lt h

/-! ### Parts of the draw -/

variable [DecidableEq H]

/-- The side of a host. -/
def hostSide (i j a : H) : Option Bool :=
  if a = i then some true else if a = j then some false else none

/-- The side of a link. -/
def linkSide (i j a b : H) : Option Bool :=
  if a = i ∧ b = j then some true else if a = j ∧ b = i then some false else none

/-- The side of the host of a side. -/
theorem hostSide_sideHost {i j : H} (hij : i ≠ j) (s : Bool) :
    hostSide i j (sideHost i j s) = some s := by
  cases s <;> simp [hostSide, sideHost, hij.symm]

/-- The side of the link of a side. -/
theorem linkSide_sideHost {i j : H} (hij : i ≠ j) (s : Bool) :
    linkSide i j (sideHost i j s) (sideHost i j !s) = some s := by
  cases s <;> simp [linkSide, sideHost, hij.symm]

/-- The process that a part of the draw belongs to. -/
def owner (i j : H) : Part H R → Option DelayProc
  | .outage a b => (linkSide i j a b).map out
  | .mediumStorm a => (hostSide i j a).map med
  | .stormLoss a b => (linkSide i j a b).map burst
  | .channelStorm => some chan
  | .hostPaused a => (hostSide i j a).map host
  | .linkPaused a b => (linkSide i j a b).map link
  | .txJitterCount a => (hostSide i j a).map tx
  | .txJitterLevel a => (hostSide i j a).map tx
  | .jitterCount a b => (linkSide i j a b).map own
  | .jitterLevel a b => (linkSide i j a b).map own
  | .rxJitterCount a => (hostSide i j a).map rx
  | .rxJitterLevel a => (hostSide i j a).map rx
  | _ => none

/-- The parts of the draw of the processes of a set. -/
def parts (R : ℕ) (i j : H) (A : Set DelayProc) : Set (Part H R) :=
  {p | ∃ x ∈ A, owner i j p = some x}

/-- The parts of the processes of disjoint sets are disjoint. -/
theorem disjoint_parts (i j : H) {A B : Set DelayProc} (h : Disjoint A B) :
    Disjoint (parts R i j A) (parts R i j B) :=
  Set.disjoint_left.2 fun p ⟨x, hx, hpx⟩ ⟨y, hy, hpy⟩ => by
    obtain rfl := Option.some.inj (hpx.symm.trans hpy)
    exact Set.disjoint_left.1 h hx hy

end DelayProc

variable {H : Type} {R : ℕ}

/-- **A quantity that depends on given parts of the draw only** (`OnParts`), for the draws whose
splits of a round trip sum to one. -/
def OnParts (S : Set (Part H R)) {α : Type*} [MeasurableSpace α] (W : Draw H R → α) : Prop :=
  ∃ φ : ((p : S) → p.1.Val) → α, Measurable φ ∧ ∀ d : Draw H R,
    (∀ a b, d.split a b + d.split b a = 1) →
      W d = φ fun p => d.part (GenerativeWorld.refOrientation H) p.1

/-- Quantities that depend on disjoint parts of the draw are independent. -/
theorem OnParts.indepFun {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {S S' : Set (Part H R)}
    (hS : Disjoint S S') {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {W : Draw H R → α} {W' : Draw H R → β} (hW : OnParts S W) (hW' : OnParts S' W') :
    IndepFun (fun ω => W (D ω)) (fun ω => W' (D ω)) P := by
  obtain ⟨φ, hφ, hφe⟩ := hW
  obtain ⟨φ', hφ', hφe'⟩ := hW'
  exact (indepFun_parts_of_disjoint hD (GenerativeWorld.refOrientation H) hS hφ hφ').congr
    (ae_of_all _ fun ω => (hφe (D ω) (hD.split_swap ω)).symm)
    (ae_of_all _ fun ω => (hφe' (D ω) (hD.split_swap ω)).symm)

/-- Two quantities that depend on given parts depend on the union of the parts together. -/
theorem OnParts.prodMk {S S' : Set (Part H R)} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {W : Draw H R → α} {W' : Draw H R → β} (hW : OnParts S W)
    (hW' : OnParts S' W') : OnParts (S ∪ S') fun d => (W d, W' d) := by
  obtain ⟨φ, hφ, hφe⟩ := hW
  obtain ⟨φ', hφ', hφe'⟩ := hW'
  have h₁ : Measurable fun z : (p : ↑(S ∪ S')) → p.1.Val => φ fun p : S => z ⟨p.1, Or.inl p.2⟩ :=
    hφ.comp (measurable_pi_iff.2 fun p => measurable_pi_apply (⟨p.1, Or.inl p.2⟩ : ↑(S ∪ S')))
  have h₂ : Measurable fun z : (p : ↑(S ∪ S')) → p.1.Val => φ' fun p : S' => z ⟨p.1, Or.inr p.2⟩ :=
    hφ'.comp (measurable_pi_iff.2 fun p => measurable_pi_apply (⟨p.1, Or.inr p.2⟩ : ↑(S ∪ S')))
  exact ⟨_, h₁.prodMk h₂, fun d hd => Prod.ext (hφe d hd) (hφe' d hd)⟩

section Base

variable [DecidableEq H]

/-- The path of a process depends on its parts of the draw only. -/
theorem DelayProc.onParts_value {i j : H} (hij : i ≠ j) (x : DelayProc) :
    OnParts (parts R i j {x}) fun d : Draw H R => x.value i j d := by
  have hh := hostSide_sideHost hij
  have hl := linkSide_sideHost hij
  have hmem : ∀ {p : Part H R}, owner i j p = some x → p ∈ parts R i j {x} := fun h =>
    ⟨x, rfl, h⟩
  cases x with
  | out s => exact ⟨fun z => (z ⟨.outage (sideHost i j s) (sideHost i j !s),
      hmem (by simp [owner, hl])⟩, 0), (measurable_pi_apply _).prodMk measurable_const,
      fun d _ => rfl⟩
  | med s => exact ⟨fun z => (z ⟨.mediumStorm (sideHost i j s), hmem (by simp [owner, hh])⟩, 0),
      (measurable_pi_apply _).prodMk measurable_const, fun d _ => rfl⟩
  | burst s => exact ⟨fun z => (z ⟨.stormLoss (sideHost i j s) (sideHost i j !s),
      hmem (by simp [owner, hl])⟩, 0), (measurable_pi_apply _).prodMk measurable_const,
      fun d _ => rfl⟩
  | chan => exact ⟨fun z => (z ⟨.channelStorm, hmem rfl⟩, 0),
      (measurable_pi_apply _).prodMk measurable_const, fun d _ => rfl⟩
  | host s => exact ⟨fun z => (z ⟨.hostPaused (sideHost i j s), hmem (by simp [owner, hh])⟩, 0),
      (measurable_pi_apply _).prodMk measurable_const, fun d _ => rfl⟩
  | link s => exact ⟨fun z => (z ⟨.linkPaused (sideHost i j s) (sideHost i j !s),
      hmem (by simp [owner, hl])⟩, 0), (measurable_pi_apply _).prodMk measurable_const,
      fun d _ => rfl⟩
  | tx s => exact ⟨fun z => (z ⟨.txJitterCount (sideHost i j s), hmem (by simp [owner, hh])⟩,
      z ⟨.txJitterLevel (sideHost i j s), hmem (by simp [owner, hh])⟩),
      (measurable_pi_apply _).prodMk (measurable_pi_apply _), fun d _ => rfl⟩
  | own s => exact ⟨fun z => (z ⟨.jitterCount (sideHost i j s) (sideHost i j !s),
      hmem (by simp [owner, hl])⟩, z ⟨.jitterLevel (sideHost i j s) (sideHost i j !s),
      hmem (by simp [owner, hl])⟩), (measurable_pi_apply _).prodMk (measurable_pi_apply _),
      fun d _ => rfl⟩
  | rx s => exact ⟨fun z => (z ⟨.rxJitterCount (sideHost i j s), hmem (by simp [owner, hh])⟩,
      z ⟨.rxJitterLevel (sideHost i j s), hmem (by simp [owner, hh])⟩),
      (measurable_pi_apply _).prodMk (measurable_pi_apply _), fun d _ => rfl⟩

/-- The parts of the draw that neither lose nor delay messages: splits, clocks and audio devices. -/
def basePart : Part H R → Bool
  | .jitterCount _ _ => false
  | .jitterLevel _ _ => false
  | .linkPaused _ _ => false
  | .outage _ _ => false
  | .dropped _ _ _ => false
  | .hostPaused _ => false
  | .txJitterCount _ => false
  | .txJitterLevel _ => false
  | .rxJitterCount _ => false
  | .rxJitterLevel _ => false
  | .pktJitter _ _ => false
  | .mediumStorm _ => false
  | .stormLoss _ _ => false
  | .channelStorm => false
  | _ => true

/-- The draw without anything that loses or delays messages. -/
def baseDraw (d : Draw H R) : Draw H R :=
  { d with
    jitterCount := fun _ _ _ => 0
    jitterLevel := fun _ _ _ => 0
    linkPaused := fun _ _ _ => 0
    outage := fun _ _ _ => 0
    dropped := fun _ _ _ => false
    hostPaused := fun _ _ => 0
    txJitterCount := fun _ _ => 0
    txJitterLevel := fun _ _ => 0
    rxJitterCount := fun _ _ => 0
    rxJitterLevel := fun _ _ => 0
    pktJitter := fun _ _ _ => 0
    mediumStorm := fun _ _ => 0
    stormLoss := fun _ _ _ => 0
    channelStorm := fun _ => 0 }

/-- **A measurable quantity that does not depend on what loses or delays messages** (`OnBase`). -/
def OnBase {α : Type*} [MeasurableSpace α] (W : Draw H R → α) : Prop :=
  Measurable W ∧ ∀ d, W (baseDraw d) = W d

/-- Such a quantity depends on the base parts of the draw only. -/
theorem OnBase.onParts {α : Type*} [MeasurableSpace α] {W : Draw H R → α} (hW : OnBase W) :
    OnParts {p | basePart p = true} W := by
  refine ⟨fun z => W (Draw.ofParts fun p => if hp : basePart p = true then z ⟨p, hp⟩
    else zeroPart p), hW.1.comp (measurable_ofParts.comp (measurable_pi_iff.2 fun p => ?_)),
    fun d hd => ?_⟩
  · by_cases hp : basePart p = true
    · simp only [hp, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [hp, Bool.false_eq_true, ↓reduceDIte]
      exact measurable_const
  · have hpart : (fun p => if hp : basePart p = true then
        (fun p : {p : Part H R | basePart p = true} =>
          d.part (GenerativeWorld.refOrientation H) p.1) ⟨p, hp⟩ else zeroPart p)
        = (baseDraw d).part (GenerativeWorld.refOrientation H) := by
      funext p
      cases p <;> rfl
    dsimp only
    rw [hpart, Draw.ofParts_eq (baseDraw d) hd, hW.2]

/-- The base parts of the draw belong to no process. -/
theorem DelayProc.owner_of_basePart (i j : H) {p : Part H R} (hp : basePart p = true) :
    DelayProc.owner i j p = none := by
  cases p <;> first
    | rfl
    | simp [basePart] at hp

/-- The base parts of the draw are not parts of a process. -/
theorem disjoint_basePart_parts (i j : H) (A : Set DelayProc) :
    Disjoint {p : Part H R | basePart p = true} (DelayProc.parts R i j A) :=
  Set.disjoint_left.2 fun _ hp ⟨x, _, hx⟩ =>
    Option.some_ne_none x (hx.symm.trans (DelayProc.owner_of_basePart i j hp))

end Base

/-! ## The probability that an attempt is lost or late -/

section Fails

variable {H : Type} {R : ℕ}

/-- The tail of a sub-exponential law at `J ≥ 0`, with an upper bound `E x` of `e^(-x)`. -/
theorem subExpLaw_Ioi_le_of_exp_le {μ : Measure ℝ} {θ M : ℝ} (hμ : SubExpLaw μ θ M) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {J : ℝ} (hJ : 0 ≤ J) :
    μ (Set.Ioi J) ≤ ENNReal.ofReal (M * E (θ * J)) := by
  refine (subExpLaw_Ioi_le hμ J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans hμ.one_le_M)))
  rw [neg_mul]
  exact hE _ (mul_nonneg hμ.θ_pos.le hJ)

/-- **The episodes of the links and hosts of two hosts, with two-phase lengths** (`DelayEpisodes`):
those that lose messages, as in `TwoPhaseLinkEpisodes`, for the link and for its reverse link, and
the pauses of the hosts and of the links, which delay messages. -/
structure DelayEpisodes (m : Told H R) (f : Member m) (i j : H) where
  /-- The episodes that lose messages on the link from `i` to `j`. -/
  forward : TwoPhaseLinkEpisodes m f i j
  /-- Those on the link from `j` to `i`. -/
  backward : TwoPhaseLinkEpisodes m f j i
  /-- The pauses of the hosts. -/
  host : Bool → TwoPhaseEpisodes
  host_valid : ∀ s, (host s).Valid
  host_rate : ∀ s, (host s).rate = f.hostPauseRate (sideHost i j s)
  host_law : ∀ s, (host s).law = f.hostPauseLength (sideHost i j s)
  /-- The pauses of the links. -/
  link : Bool → TwoPhaseEpisodes
  link_valid : ∀ s, (link s).Valid
  link_rate : ∀ s, (link s).rate = f.linkPauseRate (sideHost i j s) (sideHost i j !s)
  link_law : ∀ s, (link s).law = f.linkPauseLength (sideHost i j s) (sideHost i j !s)

/-- **Limits and windows for the delays of a message** (`DelayWindows`), for every process: a limit
of its wait, or of its jitter; the length of the window in which it should stay below; and, for a
jitter, a bound of the probability that one of its levels is above the limit. -/
structure DelayWindows where
  /-- The limits. -/
  limit : DelayProc → ℝ
  /-- The lengths of the windows. -/
  length : DelayProc → ℝ
  /-- The tails of the jitters at their limits. -/
  tail : DelayProc → ℝ

variable {m : Told H R} {f : Member m} {i j : H}

namespace DelayProc

/-- The law of the levels of a jitter. -/
def level (f : Member m) (i j : H) : DelayProc → Measure ℝ
  | tx s => f.txJitterLaw (sideHost i j s)
  | own s => f.jitterLaw (sideHost i j s) (sideHost i j !s)
  | rx s => f.rxJitterLaw (sideHost i j s)
  | _ => 0

/-- The rate at which a jitter is redrawn. -/
def redraws (f : Member m) (i j : H) : DelayProc → ℝ
  | tx s => f.txJitterRate (sideHost i j s)
  | own s => f.jitterRate (sideHost i j s) (sideHost i j !s)
  | rx s => f.rxJitterRate (sideHost i j s)
  | _ => 0

end DelayProc

/-- The parameters of the episodes of a process. -/
def DelayEpisodes.proc (e : DelayEpisodes m f i j) : DelayProc → TwoPhaseEpisodes
  | .out true => e.forward.outage
  | .out false => e.backward.outage
  | .med true => e.forward.medium
  | .med false => e.backward.medium
  | .burst true => e.forward.burst
  | .burst false => e.backward.burst
  | .chan => e.forward.channel
  | .host s => e.host s
  | .link s => e.link s
  | _ => e.forward.outage

/-- The parameters of the episodes of every process are admissible. -/
theorem DelayEpisodes.valid (e : DelayEpisodes m f i j) (x : DelayProc) : (e.proc x).Valid := by
  rcases x with (_ | _) | (_ | _) | (_ | _) | _ | s | s | _ | _ | _
  exacts [e.backward.outage_valid, e.forward.outage_valid, e.backward.medium_valid,
    e.forward.medium_valid, e.backward.burst_valid, e.forward.burst_valid, e.forward.channel_valid,
    e.host_valid s, e.link_valid s, e.forward.outage_valid, e.forward.outage_valid,
    e.forward.outage_valid]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- The path of every process of episodes is one of episodes with these parameters. -/
theorem DelayEpisodes.episodeProcess (e : DelayEpisodes m f i j) (hD : Prior m f P D)
    {x : DelayProc} (hx : x.jitter = false) :
    EpisodeProcess (e.proc x).rate (e.proc x).law (fun ω => (x.value i j (D ω)).1) P := by
  rcases x with (_ | _) | (_ | _) | (_ | _) | _ | s | s | _ | _ | _ <;>
    simp only [DelayEpisodes.proc, DelayProc.value]
  · rw [e.backward.outage_rate, e.backward.outage_law]; exact episodeProcess_outage hD j i
  · rw [e.forward.outage_rate, e.forward.outage_law]; exact episodeProcess_outage hD i j
  · rw [e.backward.medium_rate, e.backward.medium_law]; exact episodeProcess_mediumStorm hD j
  · rw [e.forward.medium_rate, e.forward.medium_law]; exact episodeProcess_mediumStorm hD i
  · rw [e.backward.burst_rate, e.backward.burst_law]; exact episodeProcess_stormLoss hD j i
  · rw [e.forward.burst_rate, e.forward.burst_law]; exact episodeProcess_stormLoss hD i j
  · rw [e.forward.channel_rate, e.forward.channel_law]; exact episodeProcess_channelStorm hD
  · rw [e.host_rate, e.host_law]; exact episodeProcess_hostPaused hD _
  · rw [e.link_rate, e.link_law]; exact episodeProcess_linkPaused hD _ _
  all_goals exact absurd hx (by simp [DelayProc.jitter])

namespace DelayWindows

/-- **Admissible limits and windows** (`Valid`): they are nonnegative, outages have the limit zero,
and the tails bound those of the jitters. -/
structure Valid (f : Member m) (i j : H) (w : DelayWindows) : Prop where
  limit_nonneg : ∀ x, 0 ≤ w.limit x
  limit_out : ∀ s, w.limit (.out s) = 0
  length_nonneg : ∀ x, 0 ≤ w.length x
  tail_nonneg : ∀ x, 0 ≤ w.tail x
  tail_le : ∀ x, x.level f i j (Set.Ioi (w.limit x)) ≤ ENNReal.ofReal (w.tail x)

/-- The bound of the probability that a process is above its limit in its window. -/
def once (w : DelayWindows) (e : DelayEpisodes m f i j) (E : ℝ → ℝ) (x : DelayProc) : ℝ :=
  if x.jitter = true then (1 + x.redraws f i j * w.length x) * w.tail x
  else overIn E (e.proc x) (w.limit x) (w.length x)

/-- The limit of a process, or zero for a storm. -/
def low (w : DelayWindows) (x : DelayProc) : ℝ := if x.storm = true then 0 else w.limit x

/-- The bound of the probability that a process is above its limit in its window, or active for a
storm. -/
def active (w : DelayWindows) (e : DelayEpisodes m f i j) (E : ℝ → ℝ) (x : DelayProc) : ℝ :=
  if x.storm = true then onceIn (e.proc x) (w.length x) else w.once e E x

/-- The bound of the probability that a process is above its limit, or active for a storm, in two
windows, the second one with the limits and lengths of `w'` and at least `g` after the first: for a
jitter, or where `g` is negative, that of the first window. -/
def both (w : DelayWindows) (e : DelayEpisodes m f i j) (E : ℝ → ℝ) (w' : DelayWindows)
    (g : DelayProc → ℝ) (x : DelayProc) : ℝ :=
  if x.jitter = true ∨ g x < 0 then w.active e E x
  else overTwice E (e.proc x) (w.length x) (w'.low x) (w'.length x) (g x)

/-- The processes whose delays and losses concern the messages on the links of the sides `S`. -/
def procs (S : Finset Bool) : Finset DelayProc :=
  S.biUnion fun s => {.out s, .med s, .chan, .host s, .host !s, .link s, .tx s, .own s, .rx !s}

/-- The storms on the sides `S`, with the bursts of losses that they let through. -/
def bursts (S : Finset Bool) : Finset (DelayProc × DelayProc) :=
  S.biUnion fun s => {(.med s, .burst s), (.chan, .burst s)}

/-- **An attempt may be lost or late** (`fails`), for messages on the links of the sides `S` and
windows that start at `T`: a process is above its limit, or a storm and a burst of losses are both
active. -/
def fails (w : DelayWindows) (i j : H) (S : Finset Bool) (T : Draw H R → Time) :
    Set (Draw H R) :=
  {d | (∃ x ∈ procs S, x.Above (w.limit x) (w.length x) (T d) (x.value i j d))
    ∨ ∃ z ∈ bursts S, z.1.Above 0 (w.length z.1) (T d) (z.1.value i j d)
      ∧ z.2.Above 0 (w.length z.2) (T d) (z.2.value i j d)}

/-- **The bound of the probability that an attempt may be lost or late.** -/
def failBound (w : DelayWindows) (e : DelayEpisodes m f i j) (E : ℝ → ℝ) (S : Finset Bool) : ℝ :=
  ∑ x ∈ procs S, w.once e E x
    + ∑ z ∈ bursts S, onceIn (e.proc z.1) (w.length z.1) * onceIn (e.proc z.2) (w.length z.2)

/-- **The bound of the probability that two attempts may be lost or late**, the second one with the
limits and windows of `w'` on the sides `S'`, the window of a process `x` at least `g x` after that
of the first: for different processes, the product of the bounds, where a storm counts as soon as it
is active in the second window; for the same process, the bound for two windows. -/
def pairBound (w : DelayWindows) (e : DelayEpisodes m f i j) (E : ℝ → ℝ) (S : Finset Bool)
    (w' : DelayWindows) (S' : Finset Bool) (g : DelayProc → ℝ) : ℝ :=
  w.failBound e E S * ∑ y ∈ procs S', w'.active e E y
    + ∑ x ∈ procs S ∩ procs S', w.both e E w' g x

/-- The processes of a message are not bursts of losses. -/
theorem ne_burst_of_mem_procs {S : Finset Bool} {x : DelayProc} (hx : x ∈ procs S) (s : Bool) :
    x ≠ .burst s := by
  obtain ⟨s', -, h⟩ := Finset.mem_biUnion.1 hx
  rintro rfl
  simp at h

/-- A storm with a burst of losses. -/
theorem of_mem_bursts {S : Finset Bool} {z : DelayProc × DelayProc} (hz : z ∈ bursts S) :
    z.1 ∈ procs S ∧ z.1.storm = true ∧ z.1.jitter = false ∧ ∃ s, z.2 = .burst s := by
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hz
  rcases Finset.mem_insert.1 h with rfl | h
  · exact ⟨Finset.mem_biUnion.2 ⟨s, hs, by simp⟩, rfl, rfl, s, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 h
    exact ⟨Finset.mem_biUnion.2 ⟨s, hs, by simp⟩, rfl, rfl, s, rfl⟩

end DelayWindows

/-- The path of a process is a measurable function of the draw. -/
theorem DelayProc.measurable_value (i j : H) (x : DelayProc) :
    Measurable fun d : Draw H R => x.value i j d := by
  have hp := fun p : Part H R => measurable_part (GenerativeWorld.refOrientation H) p
  cases x
  exacts [(hp (.outage _ _)).prodMk measurable_const, (hp (.mediumStorm _)).prodMk measurable_const,
    (hp (.stormLoss _ _)).prodMk measurable_const, (hp .channelStorm).prodMk measurable_const,
    (hp (.hostPaused _)).prodMk measurable_const, (hp (.linkPaused _ _)).prodMk measurable_const,
    (hp (.txJitterCount _)).prodMk (hp (.txJitterLevel _)),
    (hp (.jitterCount _ _)).prodMk (hp (.jitterLevel _ _)),
    (hp (.rxJitterCount _)).prodMk (hp (.rxJitterLevel _))]

/-! ### One window at a fixed time -/

variable {w w' : DelayWindows} (hD : Prior m f P D) (hw : w.Valid f i j)
  (e : DelayEpisodes m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)

include hD hw in
/-- **A jitter is above its limit in a fixed window** with probability at most its bound. -/
theorem measure_jitter_above_le {x : DelayProc} (hx : x.jitter = true) (t : Time) :
    P {ω | x.Above (w.limit x) (w.length x) t (x.value i j (D ω))}
      ≤ ENNReal.ofReal ((1 + x.redraws f i j * w.length x) * w.tail x) := by
  have _ := hD.prob
  have hind : ∀ {p q : Part H R}, p ≠ q →
      IndepFun (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p)
        (fun ω => (D ω).part (GenerativeWorld.refOrientation H) q) P := fun hpq =>
    (hD.independent _).indepFun hpq
  have hβ := hw.length_nonneg x
  have key : ∀ {rate : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {count : Ω → ℝ → ℝ}
      {level : Ω → ℤ → ℝ}, 0 ≤ rate →
      IsEpisodePath rate (Measure.dirac 1) (fun t ω => count ω t) P →
      HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P → IndepFun count level P →
      μ (Set.Ioi (w.limit x)) ≤ ENNReal.ofReal (w.tail x) →
      P {ω | LevelIn (count ω, level ω) (w.limit x) t (w.length x)}
        ≤ ENNReal.ofReal ((1 + rate * w.length x) * w.tail x) :=
    fun hr hc hl hi ht => by
      rw [ENNReal.ofReal_mul (add_nonneg zero_le_one (mul_nonneg hr hβ))]
      exact (measure_levelIn_le hr hc hl hi _ t hβ).trans (mul_le_mul' le_rfl ht)
  have ht := hw.tail_le x
  simp only [DelayProc.Above, hx, ↓reduceIte]
  cases x with
  | tx s =>
    exact key (f.txJitterRate_nonneg _) (hD.txJitterCount_law _) (hD.txJitterLevel_law _)
      (hind (p := .txJitterCount _) (q := .txJitterLevel _) nofun) ht
  | own s =>
    exact key (f.jitterRate_pos _ _).le (hD.jitterCount_law _ _) (hD.jitterLevel_law _ _)
      (hind (p := .jitterCount _ _) (q := .jitterLevel _ _) nofun) ht
  | rx s =>
    exact key (f.rxJitterRate_nonneg _) (hD.rxJitterCount_law _) (hD.rxJitterLevel_law _)
      (hind (p := .rxJitterCount _) (q := .rxJitterLevel _) nofun) ht
  | _ => exact absurd hx (by simp [DelayProc.jitter])

include hD hw hE in
/-- **A process is above its limit in a fixed window** with probability at most its bound. -/
theorem measure_above_le (x : DelayProc) (t : Time) :
    P {ω | x.Above (w.limit x) (w.length x) t (x.value i j (D ω))}
      ≤ ENNReal.ofReal (w.once e E x) := by
  unfold DelayWindows.once
  split_ifs with hx
  · exact measure_jitter_above_le hD hw hx t
  · have hx' := Bool.not_eq_true _ ▸ hx
    simp only [DelayProc.Above, hx, Bool.false_eq_true, ↓reduceIte]
    exact measure_waitIn_gt_le (e.valid x) hE (e.episodeProcess hD hx') t (hw.limit_nonneg x)
      (hw.length_nonneg x)

include hD hw in
/-- **Episodes are active in a fixed window** with probability at most `onceIn`. -/
theorem measure_above_zero_le {x : DelayProc} (hx : x.jitter = false) (t : Time) :
    P {ω | x.Above 0 (w.length x) t (x.value i j (D ω))}
      ≤ ENNReal.ofReal (onceIn (e.proc x) (w.length x)) := by
  simp only [DelayProc.Above, hx, Bool.false_eq_true, ↓reduceIte]
  refine (measure_mono ?_).trans (measure_activeIn_le (e.valid x) (e.episodeProcess hD hx) t
    (hw.length_nonneg x))
  exact fun ω hω => activeIn_of_waitIn_pos hω

include hD hw hE in
/-- **A process is above its limit, or active for a storm**, with probability at most its bound. -/
theorem measure_low_above_le (x : DelayProc) (t : Time) :
    P {ω | x.Above (w.low x) (w.length x) t (x.value i j (D ω))}
      ≤ ENNReal.ofReal (w.active e E x) := by
  unfold DelayWindows.low DelayWindows.active
  split_ifs with hx
  · refine measure_above_zero_le hD hw e ?_ t
    cases x <;> first
      | rfl
      | exact absurd hx (by simp [DelayProc.storm])
  · exact measure_above_le hD hw e hE x t

include hw in
/-- The limit of a process, or zero for a storm, is nonnegative. -/
theorem DelayWindows.Valid.low_nonneg (x : DelayProc) : 0 ≤ w.low x := by
  unfold DelayWindows.low
  split_ifs
  · exact le_rfl
  · exact hw.limit_nonneg x

include hw in
/-- It is at most the limit. -/
theorem DelayWindows.Valid.low_le (x : DelayProc) : w.low x ≤ w.limit x := by
  unfold DelayWindows.low
  split_ifs
  · exact hw.limit_nonneg x
  · exact le_rfl

include hD hw hE in
/-- **A process is above its limit, or active for a storm, in two fixed windows** that are at least
`g x` apart, with probability at most its bound for both. -/
theorem measure_two_above_le (hw' : w'.Valid f i j) {g : DelayProc → ℝ} (x : DelayProc)
    {t t' : Time} (ht : 0 ≤ g x → t + w.length x + g x ≤ t') :
    P {ω | x.Above (w.low x) (w.length x) t (x.value i j (D ω))
        ∧ x.Above (w'.low x) (w'.length x) t' (x.value i j (D ω))}
      ≤ ENNReal.ofReal (w.both e E w' g x) := by
  unfold DelayWindows.both
  split_ifs with hx
  · refine (measure_mono ?_).trans (measure_low_above_le hD hw e hE x t)
    exact fun ω hω => hω.1
  · rw [not_or, not_lt, Bool.not_eq_true] at hx
    simp only [DelayProc.Above, hx.1, Bool.false_eq_true, ↓reduceIte]
    exact measure_two_waitIn_gt_le (e.valid x) hE (e.episodeProcess hD hx.1) (hw.low_nonneg x)
      (hw'.low_nonneg x) (hw.length_nonneg x) (hw'.length_nonneg x) hx.2 (ht hx.2)

/-! ### Windows at times that do not depend on the network -/

/-- The rate at which a jitter is redrawn is nonnegative. -/
theorem DelayProc.redraws_nonneg (f : Member m) (i j : H) (x : DelayProc) :
    0 ≤ x.redraws f i j := by
  cases x
  exacts [le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, f.txJitterRate_nonneg _,
    (f.jitterRate_pos _ _).le, f.rxJitterRate_nonneg _]

include hw hE in
/-- The bounds of a process are nonnegative. -/
theorem DelayWindows.Valid.bounds_nonneg (hw' : w'.Valid f i j) (g : DelayProc → ℝ)
    (x : DelayProc) : 0 ≤ w.once e E x ∧ 0 ≤ w.active e E x ∧ 0 ≤ w.both e E w' g x := by
  have hβ := hw.length_nonneg x
  have h₁ : 0 ≤ w.once e E x := by
    unfold DelayWindows.once
    split_ifs
    · exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg (x.redraws_nonneg f i j) hβ))
        (hw.tail_nonneg x)
    · exact overIn_nonneg (e.valid x) hE (hw.limit_nonneg x) hβ
  have h₂ : 0 ≤ w.active e E x := by
    unfold DelayWindows.active
    split_ifs
    · exact onceIn_nonneg (e.valid x) hβ
    · exact h₁
  refine ⟨h₁, h₂, ?_⟩
  unfold DelayWindows.both
  split_ifs with hx
  · exact h₂
  · exact overTwice_nonneg (e.valid x) hE hβ (hw'.low_nonneg x) (hw'.length_nonneg x)
      (not_lt.1 (not_or.1 hx).2)

include hw hE in
/-- `failBound` is nonnegative. -/
theorem DelayWindows.Valid.failBound_nonneg (S : Finset Bool) : 0 ≤ w.failBound e E S :=
  add_nonneg (Finset.sum_nonneg fun x _ => (hw.bounds_nonneg e hE hw (fun _ => 0) x).1)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (onceIn_nonneg (e.valid _) (hw.length_nonneg _))
      (onceIn_nonneg (e.valid _) (hw.length_nonneg _)))

include hw hE in
/-- `pairBound` is nonnegative. -/
theorem DelayWindows.Valid.pairBound_nonneg (hw' : w'.Valid f i j) (g : DelayProc → ℝ)
    (S S' : Finset Bool) : 0 ≤ w.pairBound e E S w' S' g :=
  add_nonneg (mul_nonneg (hw.failBound_nonneg e hE S) (Finset.sum_nonneg fun y _ =>
    (hw'.bounds_nonneg e hE hw g y).2.1))
    (Finset.sum_nonneg fun x _ => (hw.bounds_nonneg e hE hw' g x).2.2)

variable [DecidableEq H] (hij : i ≠ j) {T T' : Draw H R → Time}

include hD hij in
/-- **A process is above a limit in a window that starts at a random time**, jointly with an event
of quantities that do not depend on its path. -/
theorem measure_inter_above_le [Countable H] {α : Type*} [MeasurableSpace α]
    {S₀ : Set (Part H R)} {W : Draw H R → α} (hWm : Measurable W) (hW : OnParts S₀ W)
    {y : DelayProc} (hS₀ : Disjoint S₀ (DelayProc.parts R i j {y})) {t : α → Time}
    (ht : Measurable t) {B : Set α} (hB : MeasurableSet B) {s β : ℝ} {c : ℝ≥0∞}
    (hc : ∀ r, P {ω | y.Above s β r (y.value i j (D ω))} ≤ c) :
    P {ω | W (D ω) ∈ B ∧ y.Above s β (t (W (D ω))) (y.value i j (D ω))}
      ≤ P {ω | W (D ω) ∈ B} * c := by
  have _ := hD.prob
  exact measure_mem_inter_le_of_indepFun (τ := fun ω => W (D ω))
    (Y := fun ω => y.value i j (D ω)) (hWm.comp_aemeasurable hD.aemeasurable)
    ((y.measurable_value i j).comp_aemeasurable hD.aemeasurable)
    (hW.indepFun hD hS₀ (y.onParts_value hij)) (S := {q | y.Above s β (t q.1) q.2})
    (y.measurableSet_above s β (ht.comp measurable_fst) measurable_snd) hB fun x => hc (t x)

include hD hij in
/-- **A process is above a limit in a window that starts at a base time**, with at most the
probability for fixed windows. -/
theorem measure_above_at_le [Countable H] (hT : OnBase T) {x : DelayProc} {s β : ℝ} {c : ℝ≥0∞}
    (hc : ∀ r, P {ω | x.Above s β r (x.value i j (D ω))} ≤ c) :
    P {ω | x.Above s β (T (D ω)) (x.value i j (D ω))} ≤ c := by
  have _ := hD.prob
  have h := measure_inter_above_le hD hij hT.1 hT.onParts (disjoint_basePart_parts i j {x})
    (t := fun r => r) measurable_id (B := Set.univ) .univ hc
  simp only [Set.mem_univ, true_and] at h
  exact h.trans ((mul_le_mul' prob_le_one le_rfl).trans_eq (one_mul c))

omit [DecidableEq H] in
/-- Two quantities that do not depend on the network do not together. -/
theorem OnBase.prodMk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {W : Draw H R → α}
    {W' : Draw H R → β} (hW : OnBase W) (hW' : OnBase W') : OnBase fun d => (W d, W' d) :=
  ⟨hW.1.prodMk hW'.1, fun d => Prod.ext (hW.2 d) (hW'.2 d)⟩

include hD hij in
/-- **Two different processes are above limits** in windows that start at base times, with at most
the product of the probabilities. -/
theorem measure_two_above_at_le [Countable H] (hT : OnBase T) (hT' : OnBase T') {x y : DelayProc}
    (hxy : x ≠ y) {s β s' β' : ℝ} {c c' : ℝ≥0∞}
    (hc : ∀ r, P {ω | x.Above s β r (x.value i j (D ω))} ≤ c)
    (hc' : ∀ r, P {ω | y.Above s' β' r (y.value i j (D ω))} ≤ c') :
    P {ω | x.Above s β (T (D ω)) (x.value i j (D ω))
      ∧ y.Above s' β' (T' (D ω)) (y.value i j (D ω))} ≤ c * c' :=
  (measure_inter_above_le hD hij ((hT.1.prodMk hT'.1).prodMk (x.measurable_value i j))
    ((hT.prodMk hT').onParts.prodMk (x.onParts_value hij))
    (Set.disjoint_union_left.2 ⟨disjoint_basePart_parts i j {y},
      DelayProc.disjoint_parts i j (Set.disjoint_singleton.2 hxy)⟩)
    (t := fun q => q.1.2) (measurable_snd.comp measurable_fst)
    (B := {q | x.Above s β q.1.1 q.2})
    (x.measurableSet_above s β (measurable_fst.comp measurable_fst) measurable_snd) hc').trans
    (mul_le_mul' (measure_above_at_le hD hij hT hc) le_rfl)

include hD hij in
/-- **Three different processes are above limits**, the first two in windows that start at the same
base time. -/
theorem measure_three_above_at_le [Countable H] (hT : OnBase T) (hT' : OnBase T')
    {x x' y : DelayProc} (hxx : x ≠ x') (hxy : x ≠ y) (hxy' : x' ≠ y)
    {s β r γ s' β' : ℝ} {c₁ c₂ c' : ℝ≥0∞}
    (hc₁ : ∀ t, P {ω | x.Above s β t (x.value i j (D ω))} ≤ c₁)
    (hc₂ : ∀ t, P {ω | x'.Above r γ t (x'.value i j (D ω))} ≤ c₂)
    (hc' : ∀ t, P {ω | y.Above s' β' t (y.value i j (D ω))} ≤ c') :
    P {ω | (x.Above s β (T (D ω)) (x.value i j (D ω))
        ∧ x'.Above r γ (T (D ω)) (x'.value i j (D ω)))
      ∧ y.Above s' β' (T' (D ω)) (y.value i j (D ω))} ≤ c₁ * c₂ * c' :=
  (measure_inter_above_le hD hij ((hT.1.prodMk hT'.1).prodMk
    ((x.measurable_value i j).prodMk (x'.measurable_value i j)))
    ((hT.prodMk hT').onParts.prodMk ((x.onParts_value hij).prodMk (x'.onParts_value hij)))
    (Set.disjoint_union_left.2 ⟨disjoint_basePart_parts i j {y}, Set.disjoint_union_left.2
      ⟨DelayProc.disjoint_parts i j (Set.disjoint_singleton.2 hxy),
        DelayProc.disjoint_parts i j (Set.disjoint_singleton.2 hxy')⟩⟩)
    (t := fun q => q.1.2) (measurable_snd.comp measurable_fst)
    (B := {q | x.Above s β q.1.1 q.2.1 ∧ x'.Above r γ q.1.1 q.2.2})
    ((x.measurableSet_above s β (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter (x'.measurableSet_above r γ
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_snd))) hc').trans
    (mul_le_mul' (measure_two_above_at_le hD hij hT hT hxx hc₁ hc₂) le_rfl)

include hD hw hE hij in
/-- **An attempt may be lost or late with probability at most `failBound`.** -/
theorem measure_fails_le [Countable H] (S : Finset Bool) (hT : OnBase T) :
    P {ω | D ω ∈ w.fails i j S T} ≤ ENNReal.ofReal (w.failBound e E S) := by
  have hcover : {ω | D ω ∈ w.fails i j S T}
      ⊆ (⋃ x ∈ DelayWindows.procs S,
          {ω | x.Above (w.limit x) (w.length x) (T (D ω)) (x.value i j (D ω))})
        ∪ ⋃ z ∈ DelayWindows.bursts S, {ω | z.1.Above 0 (w.length z.1) (T (D ω))
          (z.1.value i j (D ω)) ∧ z.2.Above 0 (w.length z.2) (T (D ω)) (z.2.value i j (D ω))} := by
    rintro ω (⟨x, hx, h⟩ | ⟨z, hz, h⟩)
    · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hx) h)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hz) h)
  have hone := fun x : DelayProc => onceIn_nonneg (e.valid x) (hw.length_nonneg x)
  have hnn := fun x : DelayProc => (hw.bounds_nonneg e hE hw (fun _ => 0) x).1
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)).trans ?_))
  rw [DelayWindows.failBound, ENNReal.ofReal_add (Finset.sum_nonneg fun x _ => hnn x)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hone z.1) (hone z.2)),
    ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x,
    ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hone z.1) (hone z.2)]
  refine add_le_add (Finset.sum_le_sum fun x _ => measure_above_at_le hD hij hT
    (measure_above_le hD hw e hE x)) (Finset.sum_le_sum fun z hz => ?_)
  obtain ⟨hz₁, -, hj, s, hs⟩ := DelayWindows.of_mem_bursts hz
  rw [ENNReal.ofReal_mul (hone z.1)]
  refine measure_two_above_at_le hD hij hT hT (hs ▸ DelayWindows.ne_burst_of_mem_procs hz₁ s)
    (measure_above_zero_le hD hw e hj) (measure_above_zero_le hD hw e ?_)
  rw [hs]
  rfl

/-- That an attempt may be lost or late does not depend on the jitters and drops of the messages. -/
theorem maskInvariant_fails (w : DelayWindows) (i j : H) (S : Finset Bool) (hT : OnBase T) :
    MaskInvariant (w.fails i j S T) := by
  have hTc : ∀ (c : H × H → ℕ) (d : Draw H R), T (maskDraw c d) = T d := fun c d => by
    rw [← hT.2 (maskDraw c d), ← hT.2 d]
    rfl
  refine ⟨?_, fun c d => by
    simp only [DelayWindows.fails, Set.mem_ofPred_eq, hTc, DelayProc.value_maskDraw]⟩
  have hab : ∀ (x : DelayProc) (s β : ℝ),
      MeasurableSet {d : Draw H R | x.Above s β (T d) (x.value i j d)} := fun x s β =>
    x.measurableSet_above s β hT.1 (x.measurable_value i j)
  have hset : w.fails i j S T = (⋃ x ∈ DelayWindows.procs S,
        {d | x.Above (w.limit x) (w.length x) (T d) (x.value i j d)})
      ∪ ⋃ z ∈ DelayWindows.bursts S, ({d | z.1.Above 0 (w.length z.1) (T d) (z.1.value i j d)}
        ∩ {d | z.2.Above 0 (w.length z.2) (T d) (z.2.value i j d)}) := by
    ext d
    simp only [DelayWindows.fails, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop,
      Set.mem_inter_iff]
  rw [hset]
  exact (Finset.measurableSet_biUnion _ fun x _ => hab x _ _).union
    (Finset.measurableSet_biUnion _ fun z _ => (hab _ _ _).inter (hab _ _ _))

omit [DecidableEq H] in
include hw in
/-- **What is above its limit when two attempts may be lost or late**: a process of the second one,
or a storm that is active there, and in the first one another process, another storm with a burst of
losses, or the same process. -/
theorem DelayWindows.Valid.fails_cases (hw' : w'.Valid f i j) {S S' : Finset Bool} {d : Draw H R}
    (h : d ∈ w.fails i j S T) (h' : d ∈ w'.fails i j S' T') :
    ∃ y ∈ procs S', y.Above (w'.low y) (w'.length y) (T' d) (y.value i j d)
      ∧ ((∃ x ∈ procs S, x ≠ y ∧ x.Above (w.limit x) (w.length x) (T d) (x.value i j d))
        ∨ (∃ z ∈ bursts S, (z.1 ≠ y ∧ z.2 ≠ y)
          ∧ z.1.Above 0 (w.length z.1) (T d) (z.1.value i j d)
          ∧ z.2.Above 0 (w.length z.2) (T d) (z.2.value i j d))
        ∨ (y ∈ procs S ∧ y.Above (w.low y) (w.length y) (T d) (y.value i j d))) := by
  obtain ⟨y, hy, hyA⟩ : ∃ y ∈ procs S',
      y.Above (w'.low y) (w'.length y) (T' d) (y.value i j d) := by
    rcases h' with ⟨x, hx, hA⟩ | ⟨z, hz, hA, -⟩
    · exact ⟨x, hx, hA.mono (hw'.low_le x)⟩
    · obtain ⟨hz₁, hst, -, -⟩ := of_mem_bursts hz
      refine ⟨z.1, hz₁, ?_⟩
      rw [show w'.low z.1 = 0 from ite_eq_left hst]
      exact hA
  refine ⟨y, hy, hyA, ?_⟩
  rcases h with ⟨x, hx, hA⟩ | ⟨z, hz, hA, hB⟩
  · by_cases hxy : x = y
    · exact Or.inr (Or.inr ⟨hxy ▸ hx, hxy ▸ hA.mono (hw.low_le x)⟩)
    · exact Or.inl ⟨x, hx, hxy, hA⟩
  · obtain ⟨hz₁, hst, -, s, hs⟩ := of_mem_bursts hz
    by_cases hxy : z.1 = y
    · subst hxy
      refine Or.inr (Or.inr ⟨hz₁, ?_⟩)
      rw [show w.low z.1 = 0 from ite_eq_left hst]
      exact hA
    · exact Or.inr (Or.inl ⟨z, hz, ⟨hxy, hs ▸ (ne_burst_of_mem_procs hy s).symm⟩, hA, hB⟩)

include hD hw hE hij in
/-- **Two attempts may both be lost or late with probability at most `pairBound`**, when the window
of every process `x` with `0 ≤ g x` starts at least `g x` after the end of that of the first
attempt. -/
theorem measure_two_fails_le [Countable H] (hw' : w'.Valid f i j) (g : DelayProc → ℝ)
    (S S' : Finset Bool) (hT : OnBase T) (hT' : OnBase T') :
    P {ω | (D ω ∈ w.fails i j S T ∧ D ω ∈ w'.fails i j S' T')
        ∧ ∀ x, 0 ≤ g x → T (D ω) + w.length x + g x ≤ T' (D ω)}
      ≤ ENNReal.ofReal (w.pairBound e E S w' S' g) := by
  have _ := hD.prob
  have hone := fun x : DelayProc => onceIn_nonneg (e.valid x) (hw.length_nonneg x)
  have hnn := fun x : DelayProc => hw.bounds_nonneg e hE hw' g x
  have hnn' := fun x : DelayProc => (hw'.bounds_nonneg e hE hw g x).2.1
  set C₁ : DelayProc → DelayProc → Set Ω := fun x y => {ω | x ≠ y
    ∧ x.Above (w.limit x) (w.length x) (T (D ω)) (x.value i j (D ω))
    ∧ y.Above (w'.low y) (w'.length y) (T' (D ω)) (y.value i j (D ω))} with hC₁
  set C₂ : DelayProc × DelayProc → DelayProc → Set Ω := fun z y => {ω | (z.1 ≠ y ∧ z.2 ≠ y)
    ∧ (z.1.Above 0 (w.length z.1) (T (D ω)) (z.1.value i j (D ω))
      ∧ z.2.Above 0 (w.length z.2) (T (D ω)) (z.2.value i j (D ω)))
    ∧ y.Above (w'.low y) (w'.length y) (T' (D ω)) (y.value i j (D ω))} with hC₂
  set C₃ : DelayProc → Set Ω := fun y => {ω | (0 ≤ g y → T (D ω) + w.length y + g y ≤ T' (D ω))
    ∧ y.Above (w.low y) (w.length y) (T (D ω)) (y.value i j (D ω))
    ∧ y.Above (w'.low y) (w'.length y) (T' (D ω)) (y.value i j (D ω))} with hC₃
  have hcover : {ω | (D ω ∈ w.fails i j S T ∧ D ω ∈ w'.fails i j S' T')
        ∧ ∀ x, 0 ≤ g x → T (D ω) + w.length x + g x ≤ T' (D ω)}
      ⊆ (⋃ y ∈ DelayWindows.procs S', ((⋃ x ∈ DelayWindows.procs S, C₁ x y)
          ∪ ⋃ z ∈ DelayWindows.bursts S, C₂ z y))
        ∪ ⋃ y ∈ DelayWindows.procs S ∩ DelayWindows.procs S', C₃ y := by
    rintro ω ⟨⟨h, h'⟩, hsp⟩
    obtain ⟨y, hy, hyA, ⟨x, hx, hxy, hA⟩ | ⟨z, hz, hzy, hA⟩ | ⟨hyS, hA⟩⟩ :=
      hw.fails_cases hw' h h'
    · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hy) (Or.inl
        (Set.mem_biUnion (Finset.mem_coe.2 hx) ⟨hxy, hA, hyA⟩)))
    · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hy) (Or.inr
        (Set.mem_biUnion (Finset.mem_coe.2 hz) ⟨hzy, hA, hyA⟩)))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hyS, hy⟩))
        ⟨hsp y, hA, hyA⟩)
  have h₁ : ∀ x y, P (C₁ x y) ≤ ENNReal.ofReal (w.once e E x) * ENNReal.ofReal (w'.active e E y) :=
    fun x y => by
      by_cases hxy : x = y
      · refine (measure_mono_null ?_ measure_empty).trans_le zero_le
        exact fun ω hω => hω.1 hxy
      · refine (measure_mono ?_).trans (measure_two_above_at_le hD hij hT hT' hxy
          (measure_above_le hD hw e hE x) (measure_low_above_le hD hw' e hE y))
        exact fun ω hω => hω.2
  have h₂ : ∀ z ∈ DelayWindows.bursts S, ∀ y, P (C₂ z y)
      ≤ ENNReal.ofReal (onceIn (e.proc z.1) (w.length z.1) * onceIn (e.proc z.2) (w.length z.2))
        * ENNReal.ofReal (w'.active e E y) := fun z hz y => by
    obtain ⟨hz₁, -, hj, s, hs⟩ := DelayWindows.of_mem_bursts hz
    by_cases hxy : z.1 ≠ y ∧ z.2 ≠ y
    · rw [ENNReal.ofReal_mul (hone z.1)]
      refine (measure_mono ?_).trans (measure_three_above_at_le hD hij hT hT'
        (hs ▸ DelayWindows.ne_burst_of_mem_procs hz₁ s) hxy.1 hxy.2
        (measure_above_zero_le hD hw e hj) (measure_above_zero_le hD hw e (by rw [hs]; rfl))
        (measure_low_above_le hD hw' e hE y))
      exact fun ω hω => hω.2
    · refine (measure_mono_null ?_ measure_empty).trans_le zero_le
      exact fun ω hω => hxy hω.1
  have h₃ : ∀ y, P (C₃ y) ≤ ENNReal.ofReal (w.both e E w' g y) := fun y => by
    refine measure_mem_le_of_indepFun (τ := fun ω => (T (D ω), T' (D ω)))
      (Y := fun ω => y.value i j (D ω)) (S := {q | (0 ≤ g y → q.1.1 + w.length y + g y ≤ q.1.2)
        ∧ y.Above (w.low y) (w.length y) q.1.1 q.2 ∧ y.Above (w'.low y) (w'.length y) q.1.2 q.2})
      ((hT.1.prodMk hT'.1).comp_aemeasurable hD.aemeasurable)
      ((y.measurable_value i j).comp_aemeasurable hD.aemeasurable)
      ((hT.prodMk hT').onParts.indepFun hD (disjoint_basePart_parts i j {y})
        (y.onParts_value hij)) ?_ fun t => ?_
    · have ht₁ : Measurable fun q : (Time × Time) × ((Time → ℝ) × (ℤ → ℝ)) => q.1.1 :=
        measurable_fst.comp measurable_fst
      have ht₂ : Measurable fun q : (Time × Time) × ((Time → ℝ) × (ℤ → ℝ)) => q.1.2 :=
        measurable_snd.comp measurable_fst
      exact (MeasurableSet.imp (MeasurableSet.const _)
        (measurableSet_le ((ht₁.add_const _).add_const _) ht₂)).inter
        ((y.measurableSet_above _ _ ht₁ measurable_snd).inter
          (y.measurableSet_above _ _ ht₂ measurable_snd))
    · by_cases ht : 0 ≤ g y → t.1 + w.length y + g y ≤ t.2
      · refine (measure_mono ?_).trans (measure_two_above_le hD hw e hE hw' y ht)
        exact fun ω hω => hω.2
      · refine (measure_mono_null ?_ measure_empty).trans_le zero_le
        exact fun ω hω => ht hω.1
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ =>
      (measure_union_le _ _).trans (add_le_add ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun x _ => h₁ x y)) ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun z hz => h₂ z hz y)))))
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => h₃ y))).trans_eq ?_))
  rw [DelayWindows.pairBound, ENNReal.ofReal_add (mul_nonneg (hw.failBound_nonneg e hE S)
      (Finset.sum_nonneg fun y _ => hnn' y)) (Finset.sum_nonneg fun x _ => (hnn x).2.2),
    ENNReal.ofReal_mul (hw.failBound_nonneg e hE S),
    ENNReal.ofReal_sum_of_nonneg fun y _ => hnn' y,
    ENNReal.ofReal_sum_of_nonneg fun x _ => (hnn x).2.2, DelayWindows.failBound,
    ENNReal.ofReal_add (Finset.sum_nonneg fun x _ => (hnn x).1)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hone z.1) (hone z.2)),
    ENNReal.ofReal_sum_of_nonneg fun x _ => (hnn x).1,
    ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hone z.1) (hone z.2), Finset.mul_sum]
  simp only [← Finset.sum_mul, add_mul]

/-! ### The sums over the processes, and windows with sub-exponential jitters -/

namespace DelayWindows

/-- The sum over the processes of the messages on the link from `i` to `j`. -/
theorem sum_procs_true (g : DelayProc → ℝ) : ∑ x ∈ procs {true}, g x
    = g (.out true) + g (.med true) + g .chan + g (.host true) + g (.host false) + g (.link true)
      + g (.tx true) + g (.own true) + g (.rx false) := by
  rw [show procs {true} = {.out true, .med true, .chan, .host true, .host false, .link true,
    .tx true, .own true, .rx false} by decide]
  simp [Finset.sum_insert, add_assoc]

/-- The sum over the processes of the messages on both links. -/
theorem sum_procs_univ (g : DelayProc → ℝ) : ∑ x ∈ procs Finset.univ, g x
    = g (.out true) + g (.out false) + g (.med true) + g (.med false) + g .chan + g (.host true)
      + g (.host false) + g (.link true) + g (.link false) + g (.tx true) + g (.tx false)
      + g (.own true) + g (.own false) + g (.rx true) + g (.rx false) := by
  rw [show procs Finset.univ = {.out true, .out false, .med true, .med false, .chan, .host true,
    .host false, .link true, .link false, .tx true, .tx false, .own true, .own false, .rx true,
    .rx false} by decide]
  simp [Finset.sum_insert, add_assoc]

/-- The processes of the messages on the link from `i` to `j` are among those on both links. -/
theorem procs_true_inter_univ : procs {true} ∩ procs Finset.univ = procs {true} := by decide

/-- The sum over the storms and bursts of losses of the link from `i` to `j`. -/
theorem sum_bursts_true (g : DelayProc × DelayProc → ℝ) : ∑ z ∈ bursts {true}, g z
    = g (.med true, .burst true) + g (.chan, .burst true) := by
  rw [show bursts {true} = {(.med true, .burst true), (.chan, .burst true)} by decide]
  simp

/-- The sum over the storms and bursts of losses of both links. -/
theorem sum_bursts_univ (g : DelayProc × DelayProc → ℝ) : ∑ z ∈ bursts Finset.univ, g z
    = g (.med true, .burst true) + g (.chan, .burst true) + g (.med false, .burst false)
      + g (.chan, .burst false) := by
  rw [show bursts Finset.univ = {(.med true, .burst true), (.chan, .burst true),
    (.med false, .burst false), (.chan, .burst false)} by decide]
  simp [Finset.sum_insert, add_assoc]

/-- **Limits and windows with sub-exponential jitters** (`ofSubExp`): the tail of a jitter with
exponent `θ x` and moment bound `M x` at its limit, with an upper bound `E x` of `e^(-x)`. -/
def ofSubExp (E : ℝ → ℝ) (θ M limit length : DelayProc → ℝ) : DelayWindows where
  limit := limit
  length := length
  tail x := if x.jitter = true then M x * E (θ x * limit x) else 0

omit [DecidableEq H] in
/-- Such limits and windows are admissible. -/
theorem valid_ofSubExp {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {θ M limit length : DelayProc → ℝ} (hlimit : ∀ x, 0 ≤ limit x)
    (hout : ∀ s, limit (.out s) = 0) (hlength : ∀ x, 0 ≤ length x)
    (hμ : ∀ x, x.jitter = true → SubExpLaw (x.level f i j) (θ x) (M x)) :
    (ofSubExp E θ M limit length).Valid f i j where
  limit_nonneg := hlimit
  limit_out := hout
  length_nonneg := hlength
  tail_nonneg x := by
    unfold ofSubExp
    dsimp only
    split_ifs with hx
    · have h := mul_nonneg (hμ x hx).θ_pos.le (hlimit x)
      exact mul_nonneg (zero_le_one.trans (hμ x hx).one_le_M)
        ((Real.exp_pos _).le.trans (hE _ h))
    · exact le_rfl
  tail_le x := by
    unfold ofSubExp
    dsimp only
    split_ifs with hx
    · exact subExpLaw_Ioi_le_of_exp_le (hμ x hx) hE (hlimit x)
    · have h0 : x.level f i j = 0 := by
        cases x <;> first
          | rfl
          | exact absurd rfl hx
      rw [h0, FunLike.coe_zero, Pi.zero_apply]
      exact zero_le

end DelayWindows

end Fails

/-! ## A message whose processes stay below their limits -/

section Message

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {i j : H}
  {w : DelayWindows}

namespace DelayWindows

/-- The bound of the time from the sending of a message on the link of side `s` until it reaches the
interface of the receiver, for a jitter of the message of at most `J`. -/
def travel (w : DelayWindows) (f : Member m) (i j : H) (J : ℝ) (s : Bool) : ℝ :=
  w.limit (.host s) + w.limit (.link s)
    + f.stormCoupling (sideHost i j s) (sideHost i j !s) * w.limit (.med s)
    + f.channelCoupling (sideHost i j s) (sideHost i j !s) * w.limit .chan + w.limit (.tx s)
    + f.roundTrip (sideHost i j s) (sideHost i j !s)
    + maxJitterScale f (sideHost i j s) (sideHost i j !s) * w.limit (.own s) + J

/-- **The bound of the delay of a message on the link of side `s`** (`delay`), from its sending
until the receiver handles it. -/
def delay (w : DelayWindows) (f : Member m) (i j : H) (J : ℝ) (s : Bool) : ℝ :=
  w.travel f i j J s + w.limit (.rx !s) + w.limit (.host !s)

/-- **The windows hold the message times** (`Fits`) of a message on the link of side `s` that is
sent at most `σ` after their start, when its processes stay below their limits and its jitter is at
most `J`. -/
structure Fits (w : DelayWindows) (f : Member m) (i j : H) (J σ : ℝ) (s : Bool) : Prop where
  send : σ ≤ w.length (.host s)
  leave : ∀ x ∈ ([.link s, .med s, .burst s, .tx s] : List DelayProc),
    σ + w.limit (.host s) ≤ w.length x
  release : ∀ x ∈ ([.out s, .own s] : List DelayProc),
    σ + w.limit (.host s) + w.limit (.link s) ≤ w.length x
  channel : σ + w.limit (.host s) + f.roundTrip (sideHost i j s) m.sender ≤ w.length .chan
  arrive : σ + w.travel f i j J s ≤ w.length (.rx !s)
  reach : σ + w.travel f i j J s + w.limit (.rx !s) ≤ w.length (.host !s)

end DelayWindows

namespace DelayProc

/-- A process of episodes that is not above its limit in a window has at most that backlog at every
time of the window. -/
theorem backlog_le_of_not_above (hd : d.Shaped f) {x : DelayProc} (hx : x.jitter = false)
    {s β t τ : ℝ} (h : ¬ x.Above s β t (x.value i j d)) (h₁ : t ≤ τ) (h₂ : τ ≤ t + β) :
    GenerativeWorld.backlog (x.value i j d).1 τ ≤ s := by
  simp only [Above, hx, Bool.false_eq_true, ↓reduceIte, not_lt] at h
  rw [backlog_eq_backlogM (value_monotone hd i j x) (value_right hd i j x)]
  exact (backlogM_le_waitIn (value_monotone hd i j x) (value_right hd i j x) h₁ h₂).trans h

/-- A jitter that is not above its limit in a window is at most the limit at every time of the
window. -/
theorem redrawn_le_of_not_above (hd : d.Shaped f) {x : DelayProc} (hx : x.jitter = true)
    {s β t τ : ℝ} (h : ¬ x.Above s β t (x.value i j d)) (h₁ : t ≤ τ) (h₂ : τ ≤ t + β) :
    redrawn (x.value i j d).1 (x.value i j d).2 τ ≤ s := by
  simp only [Above, hx, ↓reduceIte] at h
  exact redrawn_le_of_not_levelIn (value_monotone hd i j x) (value_right hd i j x) h₁ h₂ h

end DelayProc

variable {J σ : ℝ} {s : Bool} {S : Finset Bool} {T : Draw H R → Time} {t : Time} {q : ℕ}

/-- **The times of a message whose processes stay below their limits** lie in the windows: when it
leaves the host, when it is released onto the link, and when it uses the shared channel. -/
theorem message_times_le (hd : d.Shaped f) (hfit : w.Fits f i j J σ s) (hs : s ∈ S)
    (hok : d ∉ w.fails i j S T) (h₁ : T d ≤ t) (h₂ : t ≤ T d + σ) :
    (T d ≤ d.leaves (sideHost i j s) t
        ∧ d.leaves (sideHost i j s) t ≤ t + w.limit (.host s))
      ∧ (T d ≤ d.released (sideHost i j s) (sideHost i j !s) t
        ∧ d.released (sideHost i j s) (sideHost i j !s) t
          ≤ t + w.limit (.host s) + w.limit (.link s))
      ∧ T d ≤ d.channelTime f (sideHost i j s) t
      ∧ d.channelTime f (sideHost i j s) t
        ≤ t + w.limit (.host s) + f.roundTrip (sideHost i j s) m.sender := by
  have hno : ∀ x ∈ ({.host s, .link s} : Finset DelayProc),
      ¬ x.Above (w.limit x) (w.length x) (T d) (x.value i j d) := fun x hx h => by
    refine hok (Or.inl ⟨x, Finset.mem_biUnion.2 ⟨s, hs, ?_⟩, h⟩)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp
    · rw [Finset.mem_singleton.1 hx]
      simp
  have hB₁ : GenerativeWorld.backlog (d.hostPaused (sideHost i j s)) t ≤ w.limit (.host s) :=
    DelayProc.backlog_le_of_not_above hd rfl (hno (.host s) (by simp)) h₁
      (h₂.trans (add_le_add le_rfl hfit.send))
  have hB₁0 := backlog_nonneg (d.hostPaused (sideHost i j s)) t
  have hlv : d.leaves (sideHost i j s) t
      = t + GenerativeWorld.backlog (d.hostPaused (sideHost i j s)) t := rfl
  have hlv₁ : T d ≤ d.leaves (sideHost i j s) t := by linarith
  have hlv₂ : d.leaves (sideHost i j s) t ≤ t + w.limit (.host s) := by linarith
  have hB₂ : GenerativeWorld.backlog (d.linkPaused (sideHost i j s) (sideHost i j !s))
      (d.leaves (sideHost i j s) t) ≤ w.limit (.link s) :=
    DelayProc.backlog_le_of_not_above hd rfl (hno (.link s) (by simp)) hlv₁
      (by linarith [hfit.leave (.link s) (by simp)])
  have hB₂0 := backlog_nonneg (d.linkPaused (sideHost i j s) (sideHost i j !s))
    (d.leaves (sideHost i j s) t)
  have hrel : d.released (sideHost i j s) (sideHost i j !s) t = d.leaves (sideHost i j s) t
      + GenerativeWorld.backlog (d.linkPaused (sideHost i j s) (sideHost i j !s))
        (d.leaves (sideHost i j s) t) := rfl
  have hct : d.channelTime f (sideHost i j s) t = d.leaves (sideHost i j s) t
      + d.split (sideHost i j s) m.sender * f.roundTrip (sideHost i j s) m.sender := rfl
  have hsp := hd.split_mem (sideHost i j s) m.sender
  have hrt := f.roundTrip_pos (sideHost i j s) m.sender
  refine ⟨⟨hlv₁, hlv₂⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · linarith [mul_nonneg hsp.1.le hrt.le]
  · linarith [mul_le_of_le_one_left hrt.le hsp.2.le]

/-- **A message whose processes stay below their limits is not lost**, when it is not dropped. -/
theorem not_lost_of_not_fails (hd : d.Shaped f) (hw : w.Valid f i j) (hfit : w.Fits f i j J σ s)
    (hs : s ∈ S) (hok : d ∉ w.fails i j S T) (h₁ : T d ≤ t) (h₂ : t ≤ T d + σ)
    (hdrop : d.dropped (sideHost i j s) (sideHost i j !s) q = false) :
    ¬ d.lost f (sideHost i j s) (sideHost i j !s) t q := by
  obtain ⟨⟨hlv₁, hlv₂⟩, ⟨hrel₁, hrel₂⟩, hct₁, hct₂⟩ := message_times_le hd hfit hs hok h₁ h₂
  have hactive : ∀ x : DelayProc, x.jitter = false → ∀ τ, T d ≤ τ → τ ≤ T d + w.length x →
      0 < GenerativeWorld.backlog (x.value i j d).1 τ →
      x.Above 0 (w.length x) (T d) (x.value i j d) := fun x hx τ hτ₁ hτ₂ hpos => by
    by_contra h
    exact absurd (DelayProc.backlog_le_of_not_above hd hx h hτ₁ hτ₂) (not_le.2 hpos)
  have hburst : 0 < GenerativeWorld.backlog (d.stormLoss (sideHost i j s) (sideHost i j !s))
      (d.leaves (sideHost i j s) t) → (DelayProc.burst s).Above 0 (w.length (.burst s)) (T d)
        ((DelayProc.burst s).value i j d) :=
    hactive (.burst s) rfl _ hlv₁ (by linarith [hfit.leave (.burst s) (by simp)])
  rintro (hout | hd' | ⟨hst, hbu⟩)
  · refine hok (Or.inl ⟨.out s, Finset.mem_biUnion.2 ⟨s, hs, by simp⟩, ?_⟩)
    rw [hw.limit_out]
    exact hactive (.out s) rfl _ hrel₁ (by linarith [hfit.release (.out s) (by simp)]) hout
  · exact absurd (hd'.symm.trans hdrop) nofun
  · rcases hst with hst | hst
    · exact hok (Or.inr ⟨(.med s, .burst s), Finset.mem_biUnion.2 ⟨s, hs, by simp⟩,
        hactive (.med s) rfl _ hlv₁ (by linarith [hfit.leave (.med s) (by simp)]) hst,
        hburst hbu⟩)
    · exact hok (Or.inr ⟨(.chan, .burst s), Finset.mem_biUnion.2 ⟨s, hs, by simp⟩,
        hactive .chan rfl _ hct₁ (by linarith [hfit.channel]) hst, hburst hbu⟩)

/-- **A message whose processes stay below their limits reaches the receiver in time**, when its own
jitter is at most `J`. -/
theorem arrivesAtRx_le_of_not_fails (hd : d.Shaped f) (hfit : w.Fits f i j J σ s) (hs : s ∈ S)
    (hok : d ∉ w.fails i j S T) (h₁ : T d ≤ t) (h₂ : t ≤ T d + σ)
    (hJ : d.pktJitter (sideHost i j s) (sideHost i j !s) q ≤ J) :
    T d ≤ d.arrivesAtRx f (sideHost i j s) (sideHost i j !s) t q
      ∧ d.arrivesAtRx f (sideHost i j s) (sideHost i j !s) t q ≤ t + w.travel f i j J s := by
  obtain ⟨⟨hlv₁, hlv₂⟩, ⟨hrel₁, hrel₂⟩, hct₁, hct₂⟩ := message_times_le hd hfit hs hok h₁ h₂
  set a := sideHost i j s with ha
  set b := sideHost i j !s with hb
  have hno : ∀ x ∈ DelayWindows.procs S,
      ¬ x.Above (w.limit x) (w.length x) (T d) (x.value i j d) := fun x hx h =>
    hok (Or.inl ⟨x, hx, h⟩)
  have hmem : ∀ x ∈ ({.med s, .chan, .tx s, .own s} : Finset DelayProc),
      x ∈ DelayWindows.procs S := fun x hx => by
    refine Finset.mem_biUnion.2 ⟨s, hs, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hmed : GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a t) ≤ w.limit (.med s) :=
    DelayProc.backlog_le_of_not_above hd rfl (hno (.med s) (hmem _ (by simp))) hlv₁
      (by linarith [hfit.leave (.med s) (by simp)])
  have hch : GenerativeWorld.backlog d.channelStorm (d.channelTime f a t) ≤ w.limit .chan :=
    DelayProc.backlog_le_of_not_above (i := i) (j := j) hd rfl (hno .chan (hmem _ (by simp))) hct₁
      (by linarith [hfit.channel])
  have htx : d.txJitter a (d.leaves a t) ≤ w.limit (.tx s) :=
    DelayProc.redrawn_le_of_not_above hd rfl (hno (.tx s) (hmem _ (by simp))) hlv₁
      (by linarith [hfit.leave (.tx s) (by simp)])
  have hown : d.jitter a b (d.released a b t) ≤ w.limit (.own s) :=
    DelayProc.redrawn_le_of_not_above hd rfl (hno (.own s) (hmem _ (by simp))) hrel₁
      (by linarith [hfit.release (.own s) (by simp)])
  have hown0 : 0 ≤ d.jitter a b (d.released a b t) := hd.jitterLevel_nonneg a b _
  set c : ℝ := 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a t)
      then f.stormJitterFactor a b else 0)
    + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f a t)
      then f.channelJitterFactor a b else 0) with hc
  have hcb : 0 ≤ c ∧ c ≤ maxJitterScale f a b := by
    have := f.stormJitterFactor_nonneg a b
    have := f.channelJitterFactor_nonneg a b
    rw [hc, maxJitterScale]
    constructor <;> split_ifs <;> linarith
  have harr : d.arrivesAtRx f a b t q = d.released a b t
      + f.stormCoupling a b * GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a t)
      + f.channelCoupling a b * GenerativeWorld.backlog d.channelStorm (d.channelTime f a t)
      + d.txJitter a (d.leaves a t) + d.split a b * f.roundTrip a b
      + c * d.jitter a b (d.released a b t) + d.pktJitter a b q := rfl
  have htravel : w.travel f i j J s = w.limit (.host s) + w.limit (.link s)
    + f.stormCoupling a b * w.limit (.med s) + f.channelCoupling a b * w.limit .chan
    + w.limit (.tx s) + f.roundTrip a b + maxJitterScale f a b * w.limit (.own s) + J := rfl
  have e₁ := mul_nonneg (f.stormCoupling_nonneg a b)
    (backlog_nonneg (d.mediumStorm a) (d.leaves a t))
  have e₂ := mul_nonneg (f.channelCoupling_nonneg a b)
    (backlog_nonneg d.channelStorm (d.channelTime f a t))
  have e₃ := mul_nonneg (hd.split_mem a b).1.le (f.roundTrip_pos a b).le
  have e₄ := mul_nonneg hcb.1 hown0
  have e₅ : 0 ≤ d.txJitter a (d.leaves a t) := hd.txJitterLevel_nonneg a _
  have b₁ := mul_le_mul_of_nonneg_left hmed (f.stormCoupling_nonneg a b)
  have b₂ := mul_le_mul_of_nonneg_left hch (f.channelCoupling_nonneg a b)
  have b₃ := mul_le_of_le_one_left (f.roundTrip_pos a b).le (hd.split_mem a b).2.le
  have b₄ := mul_le_mul hcb.2 hown hown0 (hcb.1.trans hcb.2)
  constructor
  · linarith [hd.pktJitter_nonneg a b q]
  · rw [htravel]
    linarith

/-- **A message whose processes stay below their limits is not lost and not late**
(`not_lost_and_observed_le`): when the attempt with windows from `T` cannot be lost or late, a
message on the link of side `s` that is sent at most `σ` after `T`, is not dropped and has a jitter
of at most `J` is not lost, and the receiver handles it within the bound of the delay. -/
theorem not_lost_and_observed_le (hd : d.Shaped f) (hw : w.Valid f i j) (hfit : w.Fits f i j J σ s)
    (hs : s ∈ S) (hok : d ∉ w.fails i j S T) (h₁ : T d ≤ t) (h₂ : t ≤ T d + σ)
    (hdrop : d.dropped (sideHost i j s) (sideHost i j !s) q = false)
    (hJ : d.pktJitter (sideHost i j s) (sideHost i j !s) q ≤ J) :
    ¬ d.lost f (sideHost i j s) (sideHost i j !s) t q
      ∧ d.observed f (sideHost i j s) (sideHost i j !s) t q ≤ t + w.delay f i j J s := by
  obtain ⟨harr₁, harr₂⟩ := arrivesAtRx_le_of_not_fails hd hfit hs hok h₁ h₂ hJ
  set a := sideHost i j s with ha
  set b := sideHost i j !s with hb
  have hno : ∀ x ∈ ({.rx !s, .host !s} : Finset DelayProc),
      ¬ x.Above (w.limit x) (w.length x) (T d) (x.value i j d) := fun x hx h => by
    refine hok (Or.inl ⟨x, Finset.mem_biUnion.2 ⟨s, hs, ?_⟩, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hrx : d.rxJitter b (d.arrivesAtRx f a b t q) ≤ w.limit (.rx !s) :=
    DelayProc.redrawn_le_of_not_above hd rfl (hno (.rx !s) (by simp)) harr₁
      (by linarith [hfit.arrive])
  have hrx0 : 0 ≤ d.rxJitter b (d.arrivesAtRx f a b t q) := hd.rxJitterLevel_nonneg b _
  have hreach : d.reaches f a b t q
      = d.arrivesAtRx f a b t q + d.rxJitter b (d.arrivesAtRx f a b t q) := rfl
  have hB₃ : GenerativeWorld.backlog (d.hostPaused b) (d.reaches f a b t q)
      ≤ w.limit (.host !s) :=
    DelayProc.backlog_le_of_not_above hd rfl (hno (.host !s) (by simp)) (by linarith)
      (by linarith [hfit.reach])
  have hobs : d.observed f a b t q = d.reaches f a b t q
      + GenerativeWorld.backlog (d.hostPaused b) (d.reaches f a b t q) := rfl
  refine ⟨not_lost_of_not_fails hd hw hfit hs hok h₁ h₂ hdrop, ?_⟩
  rw [DelayWindows.delay]
  linarith

end Message

end Unisono.Solutions.Adaptive

end
