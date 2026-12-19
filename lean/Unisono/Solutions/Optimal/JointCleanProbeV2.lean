/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.CleanProbeTailV2
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Solutions.Optimal.ErgodicBridgesV2
public import Unisono.Solutions.Optimal.ErgodicUpperV2
public import Unisono.Spec.Models.StreamingWorld

/-!
# Empty backlogs of several independent episode processes, and redrawn levels

This file extends the single-process tails of `CleanProbeTailV2` to several independent
processes at once, and proves the conditioning step for values that are redrawn at random times.

* `iIndepFun_pairs`: if processes `Z p` are independent and, for each `p`, the values
  `g p k (Z p)` are independent over `k`, then the values over all pairs `(p, k)` are independent.
* `measure_no_success_le_of_indep`: let each trial be independent of its past (`F k`), succeed on
  an event of its own σ-algebra `G k` except with probability at most `q`, and be eligible on an
  event of its past. Then the probability that no eligible trial among the first `N` succeeds
  while at least `n` of them are eligible is at most `q ^ n`.
* `measure_no_joint_zero_backlog_le`: for finitely many independent compound-Poisson episode
  processes `X p`, with sub-exponential lengths `(θ p, M p)` and `rate p (M p - 1) ≤ θ p`, the
  probability that at every one of `N` probe times some backlog is positive is at most
  `∑ p, (exp (-θ p β p) + exp (rate p N Δ (M p - 1) - θ p S p)) + (1 - exp (-(∑ p, rate p) Δ)) ^ n`
  whenever `n Δ + ∑ p, (β p + S p) ≤ N Δ`. When `rate p (M p - 1) < θ p` for every `p`, choosing
  `β p` and `S p` proportional to `N Δ` makes it decay exponentially in `N`.
  `streaming_no_joint_zero_backlog_le` is its instance for the six pause and outage backlogs
  between two hosts of the streaming prior (`pairPath`).
* `measure_fresh_levels_fail_le`: levels with independent coordinates of law `ν`, read at the
  increasing indices of the fresh slots that an independent random choice selects, miss a set
  `A` at every one of at least `r` fresh slots with probability at most `ν Aᶜ ^ r`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## Independence of values grouped by process -/

/-- **Independence over processes and slots** (`iIndepFun_pairs`). Let `Z p` (`p : ι`) be
independent random variables and `g p k` measurable functions such that, for each `p`, the values
`g p k (Z p)` (`k : κ`) are independent. Then the values `g p k (Z p)` over all pairs `(p, k)` are
independent. -/
theorem iIndepFun_pairs {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ι → Type*}
    [∀ p, MeasurableSpace (γ p)] {Z : ∀ p, Ω → γ p} (hZ : iIndepFun Z P)
    {g : ∀ p, κ → γ p → ℝ} (hg : ∀ p k, Measurable (g p k))
    (hin : ∀ p, iIndepFun (fun k ω => g p k (Z p ω)) P) :
    iIndepFun (fun (pk : ι × κ) ω => g pk.1 pk.2 (Z pk.1 ω)) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  set T : Finset ι := S.image Prod.fst with hT
  set B : ∀ p, Set (γ p) := fun p =>
    ⋂ pk ∈ S.filter (fun pk => pk.1 = p), (g p pk.2) ⁻¹' (A pk) with hB_def
  have hB : ∀ p, MeasurableSet (B p) := fun p =>
    Finset.measurableSet_biInter _ fun pk hpk => hg p pk.2 (hA pk (Finset.mem_filter.1 hpk).1)
  have hset : (⋂ pk ∈ S, (fun ω => g pk.1 pk.2 (Z pk.1 ω)) ⁻¹' A pk) = ⋂ p ∈ T, Z p ⁻¹' B p := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, hT, hB_def, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro h p ⟨pk, hpk, rfl⟩ pk' ⟨hpk', hp'⟩
      obtain ⟨a, b⟩ := pk'
      simp only at hp'
      subst hp'
      exact h _ hpk'
    · intro h pk hpk
      exact h pk.1 ⟨pk, hpk, rfl⟩ pk ⟨hpk, rfl⟩
  have hfac : ∀ p, P (Z p ⁻¹' B p)
      = ∏ pk ∈ S.filter (fun pk => pk.1 = p), P ((fun ω => g pk.1 pk.2 (Z pk.1 ω)) ⁻¹' A pk) := by
    intro p
    set K : Finset κ := (S.filter fun pk => pk.1 = p).image Prod.snd with hK
    have hinj : Set.InjOn Prod.snd (↑(S.filter fun pk => pk.1 = p) : Set (ι × κ)) := by
      intro x hx y hy hxy
      have hx1 : x.1 = p := (Finset.mem_filter.1 hx).2
      have hy1 : y.1 = p := (Finset.mem_filter.1 hy).2
      exact Prod.ext (hx1.trans hy1.symm) hxy
    have hmemK : ∀ k ∈ K, (p, k) ∈ S := fun k hk => by
      obtain ⟨pk, hpk, rfl⟩ := Finset.mem_image.1 hk
      have h1 := (Finset.mem_filter.1 hpk)
      have e : (p, pk.2) = pk := Prod.ext h1.2.symm rfl
      rw [e]
      exact h1.1
    have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (hin p)) K
      (sets := fun k => A (p, k)) fun k hk => hA (p, k) (hmemK k hk)
    have hBK : Z p ⁻¹' B p = ⋂ k ∈ K, (fun ω => g p k (Z p ω)) ⁻¹' A (p, k) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, hB_def, hK, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · rintro h k ⟨pk, ⟨hpk, hp⟩, rfl⟩
        have e : (p, pk.2) = pk := Prod.ext hp.symm rfl
        rw [e]
        exact h pk ⟨hpk, hp⟩
      · intro h pk ⟨hpk, hp⟩
        have e : (p, pk.2) = pk := Prod.ext hp.symm rfl
        have := h pk.2 ⟨pk, ⟨hpk, hp⟩, rfl⟩
        rwa [e] at this
    rw [hBK, hind, hK, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun pk hpk => ?_
    have hp : pk.1 = p := (Finset.mem_filter.1 hpk).2
    obtain ⟨a, b⟩ := pk
    simp only at hp
    subst hp
    rfl
  rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hZ) T (fun p _ => hB p)]
  rw [Finset.prod_congr rfl fun p _ => hfac p]
  exact Finset.prod_fiberwise_of_maps_to (fun pk hpk => Finset.mem_image_of_mem Prod.fst hpk) _

/-! ## Trials whose eligibility a filtration decides -/

section FiltrationTrials

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The weight of a sample after the first `k` trials, for success events `succ` and eligibility
events `elig`: zero once an eligible trial has succeeded, and otherwise `q⁻¹` raised to the number
of eligible trials so far (`eventTrialWeight_eq`). -/
noncomputable def eventTrialWeight (succ elig : ℕ → Set Ω) (q : ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun ω => eventTrialWeight succ elig q k ω
      * ((elig k)ᶜ.indicator 1 ω + (elig k ∩ (succ k)ᶜ).indicator (fun _ => q⁻¹) ω)

/-- The weight after `k` trials is measurable with respect to the past `F k`. -/
theorem measurable_eventTrialWeight {F G : ℕ → MeasurableSpace Ω} (hFmono : Monotone F)
    (hGF : ∀ k, G k ≤ F (k + 1)) {succ elig : ℕ → Set Ω}
    (hsucc : ∀ k, MeasurableSet[G k] (succ k)) (helig : ∀ k, MeasurableSet[F k] (elig k))
    (q : ℝ≥0∞) (k : ℕ) : Measurable[F k] (eventTrialWeight succ elig q k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : MeasurableSet[F (k + 1)] (elig k) := hFmono (Nat.le_succ k) _ (helig k)
    have h2 : MeasurableSet[F (k + 1)] (succ k) := hGF k _ (hsucc k)
    have ih' : Measurable[F (k + 1)] (eventTrialWeight succ elig q k) :=
      ih.mono (hFmono (Nat.le_succ k)) le_rfl
    exact ih'.mul ((measurable_const.indicator h1.compl).add
      (measurable_const.indicator (h1.inter h2.compl)))

omit mΩ in
/-- The weight of a sample in which no eligible trial has succeeded. -/
theorem eventTrialWeight_eq {succ elig : ℕ → Set Ω} {q : ℝ≥0∞} (k : ℕ) {ω : Ω}
    (hω : ∀ j < k, ω ∈ elig j → ω ∉ succ j) :
    eventTrialWeight succ elig q k ω
      = q⁻¹ ^ (∑ j ∈ Finset.range k, (elig j).indicator (fun _ => (1 : ℕ)) ω) := by
  induction k with
  | zero => simp [eventTrialWeight]
  | succ k ih =>
    have hω' : ∀ j < k, ω ∈ elig j → ω ∉ succ j := fun j hj => hω j (Nat.lt_succ_of_lt hj)
    show eventTrialWeight succ elig q k ω
        * ((elig k)ᶜ.indicator 1 ω + (elig k ∩ (succ k)ᶜ).indicator (fun _ => q⁻¹) ω) = _
    rw [ih hω', Finset.sum_range_succ]
    by_cases h1 : ω ∈ elig k
    · have h2 : ω ∉ succ k := hω k (Nat.lt_succ_self k) h1
      have h3 : ω ∈ elig k ∩ (succ k)ᶜ := ⟨h1, h2⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h1), Set.indicator_of_mem h3,
        Set.indicator_of_mem h1, zero_add, pow_succ]
    · have h3 : ω ∉ elig k ∩ (succ k)ᶜ := fun h => h1 h.1
      rw [Set.indicator_of_mem (Set.mem_compl h1), Set.indicator_of_notMem h3,
        Set.indicator_of_notMem h1, add_zero, add_zero, Pi.one_apply, mul_one]

/-- One more trial does not raise the mean weight. -/
theorem lintegral_eventTrialWeight_succ_le {P : Measure Ω} {F G : ℕ → MeasurableSpace Ω}
    (hF : ∀ k, F k ≤ mΩ) (hG : ∀ k, G k ≤ mΩ) (hFmono : Monotone F)
    (hGF : ∀ k, G k ≤ F (k + 1)) (hind : ∀ k, Indep (F k) (G k) P) {succ elig : ℕ → Set Ω}
    (hsucc : ∀ k, MeasurableSet[G k] (succ k)) (helig : ∀ k, MeasurableSet[F k] (elig k))
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq1 : q ≤ 1) (hq : ∀ k, P (succ k)ᶜ ≤ q) (k : ℕ) :
    ∫⁻ ω, eventTrialWeight succ elig q (k + 1) ω ∂P
      ≤ ∫⁻ ω, eventTrialWeight succ elig q k ω ∂P := by
  have hqtop : q ≠ ⊤ := (hq1.trans_lt ENNReal.one_lt_top).ne
  set V := eventTrialWeight succ elig q k with hV_def
  have hVm : Measurable[F k] V := measurable_eventTrialWeight hFmono hGF hsucc helig q k
  have hV : Measurable V := hVm.mono (hF k) le_rfl
  have hE : MeasurableSet (elig k) := hF k _ (helig k)
  have hS : MeasurableSet (succ k)ᶜ := (hG k _ (hsucc k)).compl
  have hsplit : ∀ ω, eventTrialWeight succ elig q (k + 1) ω
      = (elig k)ᶜ.indicator V ω
        + (elig k).indicator (fun ω => V ω * q⁻¹) ω
          * (succ k)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    show V ω * ((elig k)ᶜ.indicator 1 ω + (elig k ∩ (succ k)ᶜ).indicator (fun _ => q⁻¹) ω)
      = _
    by_cases h1 : ω ∈ elig k
    · by_cases h2 : ω ∈ succ k
      · simp [Set.indicator, h1, h2]
      · simp [Set.indicator, h1, h2]
    · simp [Set.indicator, h1]
  rw [lintegral_congr hsplit, lintegral_add_left (hV.indicator hE.compl),
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (hF k) (hG k)
      (hind k) ((hVm.mul_const _).indicator (helig k))
      (measurable_const.indicator (hsucc k).compl),
    lintegral_indicator_const hS, one_mul]
  calc ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P
        + (∫⁻ ω, (elig k).indicator (fun ω => V ω * q⁻¹) ω ∂P) * P (succ k)ᶜ
      ≤ ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P
        + (∫⁻ ω, (elig k).indicator (fun ω => V ω * q⁻¹) ω ∂P) * q := by
        gcongr
        exact hq k
    _ = ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P + ∫⁻ ω, (elig k).indicator V ω ∂P := by
        rw [lintegral_indicator hE, lintegral_indicator hE,
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hq0), mul_assoc,
          ENNReal.inv_mul_cancel hq0 hqtop, mul_one]
    _ = ∫⁻ ω, V ω ∂P := by
        rw [← lintegral_add_left (hV.indicator hE.compl)]
        exact lintegral_congr fun ω => Set.indicator_compl_add_self_apply _ _ _

/-- **Trials whose eligibility a filtration decides** (`measure_no_success_le_of_indep`). Let
`F k` (the past before trial `k`) be nondecreasing sub-σ-algebras, `G k` (trial `k`) be
independent of `F k` and contained in `F (k + 1)`, let trial `k` succeed on `succ k ∈ G k`, which
fails to happen with probability at most `q ≤ 1`, and let its eligibility `elig k` lie in `F k`.
Then the probability that no eligible trial among the first `N` succeeds while at least `n` of
them are eligible is at most `q ^ n`. -/
theorem measure_no_success_le_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : ℕ → MeasurableSpace Ω} (hF : ∀ k, F k ≤ mΩ) (hG : ∀ k, G k ≤ mΩ)
    (hFmono : Monotone F) (hGF : ∀ k, G k ≤ F (k + 1)) (hind : ∀ k, Indep (F k) (G k) P)
    {succ elig : ℕ → Set Ω} (hsucc : ∀ k, MeasurableSet[G k] (succ k))
    (helig : ∀ k, MeasurableSet[F k] (elig k)) {q : ℝ≥0∞} (hq1 : q ≤ 1)
    (hq : ∀ k, P (succ k)ᶜ ≤ q) (N n : ℕ) :
    P {ω | (∀ k < N, ω ∈ elig k → ω ∉ succ k)
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω} ≤ q ^ n := by
  by_cases hq0 : q = 0
  · subst hq0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      exact prob_le_one
    · rw [zero_pow hn.ne', nonpos_iff_eq_zero]
      refine measure_mono_null (t := ⋃ k, (succ k)ᶜ) (fun ω hω => ?_)
        (measure_iUnion_null fun k => le_antisymm (hq k) zero_le)
      obtain ⟨h1, h2⟩ := hω
      have hpos : 0 < ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω :=
        lt_of_lt_of_le hn h2
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hel : ω ∈ elig k := by
        by_contra hne
        exact hk' (Set.indicator_of_notMem hne _)
      exact Set.mem_iUnion.2 ⟨k, h1 k (Finset.mem_range.1 hk) hel⟩
  have hqtop : q ≠ ⊤ := (hq1.trans_lt ENNReal.one_lt_top).ne
  have hint : ∀ k, ∫⁻ ω, eventTrialWeight succ elig q k ω ∂P ≤ 1 := by
    intro k
    induction k with
    | zero => simp [eventTrialWeight]
    | succ k ih =>
      exact (lintegral_eventTrialWeight_succ_le hF hG hFmono hGF hind hsucc helig hq0 hq1 hq
        k).trans ih
  have hVm : Measurable (eventTrialWeight succ elig q N) :=
    (measurable_eventTrialWeight hFmono hGF hsucc helig q N).mono (hF N) le_rfl
  have hsub : {ω | (∀ k < N, ω ∈ elig k → ω ∉ succ k)
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ⊆ {ω | 1 ≤ q ^ n * eventTrialWeight succ elig q N ω} := by
    rintro ω ⟨h1, h2⟩
    show 1 ≤ q ^ n * eventTrialWeight succ elig q N ω
    rw [eventTrialWeight_eq N h1]
    calc (1 : ℝ≥0∞) = q ^ n * q⁻¹ ^ n := by
          rw [← mul_pow, ENNReal.mul_inv_cancel hq0 hqtop, one_pow]
      _ ≤ q ^ n * q⁻¹ ^ (∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω) := by
          gcongr
          · exact ENNReal.one_le_inv.2 hq1
  calc P {ω | (∀ k < N, ω ∈ elig k → ω ∉ succ k)
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ≤ P {ω | 1 ≤ q ^ n * eventTrialWeight succ elig q N ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, q ^ n * eventTrialWeight succ elig q N ω ∂P) / 1 :=
        meas_ge_le_lintegral_div (hVm.const_mul _).aemeasurable one_ne_zero ENNReal.one_ne_top
    _ = q ^ n * ∫⁻ ω, eventTrialWeight succ elig q N ω ∂P := by
        rw [div_one, lintegral_const_mul _ hVm]
    _ ≤ q ^ n * 1 := by gcongr; exact hint N
    _ = q ^ n := mul_one _

end FiltrationTrials

/-! ## Past and present of values indexed by process and slot -/

section Slots

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- The σ-algebra of the values `Y (p, j)` of all processes `p` at the slots `j < k`. -/
abbrev slotPast (Y : ι × ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ pk : ι × ℕ, ⨆ (_ : pk.2 < k), MeasurableSpace.comap (Y pk) inferInstance

/-- The σ-algebra of the values `Y (p, k)` of all processes `p` at the slot `k`. -/
abbrev slotPresent (Y : ι × ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ pk : ι × ℕ, ⨆ (_ : pk.2 = k), MeasurableSpace.comap (Y pk) inferInstance

/-- The past of measurable values is a sub-σ-algebra. -/
theorem slotPast_le {Y : ι × ℕ → Ω → ℝ} (hY : ∀ pk, Measurable (Y pk)) (k : ℕ) :
    slotPast Y k ≤ mΩ :=
  iSup₂_le fun pk _ => (hY pk).comap_le

/-- The present of measurable values is a sub-σ-algebra. -/
theorem slotPresent_le {Y : ι × ℕ → Ω → ℝ} (hY : ∀ pk, Measurable (Y pk)) (k : ℕ) :
    slotPresent Y k ≤ mΩ :=
  iSup₂_le fun pk _ => (hY pk).comap_le

/-- The past grows with time. -/
theorem slotPast_mono (Y : ι × ℕ → Ω → ℝ) : Monotone (slotPast Y) := fun _k l hkl =>
  iSup₂_le fun pk hpk => le_iSup₂ (f := fun pk (_ : pk.2 < l) =>
    MeasurableSpace.comap (Y pk) (inferInstance : MeasurableSpace ℝ)) pk (lt_of_lt_of_le hpk hkl)

/-- The present of a slot is part of the past of the next slot. -/
theorem slotPresent_le_slotPast_succ (Y : ι × ℕ → Ω → ℝ) (k : ℕ) :
    slotPresent Y k ≤ slotPast Y (k + 1) :=
  iSup₂_le fun pk hpk => le_iSup₂ (f := fun pk (_ : pk.2 < k + 1) =>
    MeasurableSpace.comap (Y pk) (inferInstance : MeasurableSpace ℝ)) pk (by omega)

/-- A value at an earlier slot is measurable with respect to the past. -/
theorem comap_le_slotPast (Y : ι × ℕ → Ω → ℝ) {j k : ℕ} (hjk : j < k) (p : ι) :
    MeasurableSpace.comap (Y (p, j)) inferInstance ≤ slotPast Y k :=
  le_iSup₂ (f := fun pk (_ : pk.2 < k) =>
    MeasurableSpace.comap (Y pk) (inferInstance : MeasurableSpace ℝ)) (p, j) hjk

/-- A value at the slot is measurable with respect to the present. -/
theorem comap_le_slotPresent (Y : ι × ℕ → Ω → ℝ) (k : ℕ) (p : ι) :
    MeasurableSpace.comap (Y (p, k)) inferInstance ≤ slotPresent Y k :=
  le_iSup₂ (f := fun pk (_ : pk.2 = k) =>
    MeasurableSpace.comap (Y pk) (inferInstance : MeasurableSpace ℝ)) (p, k) rfl

/-- For independent values, the past of a slot is independent of its present. -/
theorem indep_slotPast_slotPresent {P : Measure Ω} {Y : ι × ℕ → Ω → ℝ}
    (hY : ∀ pk, Measurable (Y pk)) (hind : iIndepFun Y P) (k : ℕ) :
    Indep (slotPast Y k) (slotPresent Y k) P :=
  indep_iSup_of_disjoint (m := fun pk => MeasurableSpace.comap (Y pk)
      (inferInstance : MeasurableSpace ℝ)) (fun pk => (hY pk).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) (S := {pk | pk.2 < k}) (T := {pk | pk.2 = k})
    (Set.disjoint_left.2 fun pk h1 h2 => by
      have h1' : pk.2 < k := h1
      have h2' : pk.2 = k := h2
      omega)

end Slots

/-! ## Several backlogs empty at once -/

/-- **Some probe time finds several independent backlogs empty at once**
(`measure_no_joint_zero_backlog_le`). Let `X p` (`p` in a finite type `ι`) be independent
compound-Poisson episode processes, with rates `rate p`, sub-exponential lengths
`(θ p, M p)` and `rate p (M p - 1) ≤ θ p`, and probe at `t₀ + (k + 1) Δ` for `k < N`, `Δ > 0`.
For `β p ≥ 0`, `S p` and `n` with `n Δ + ∑ p, (β p + S p) ≤ N Δ`, the probability that at every
probe time some backlog is positive is at most
`∑ p, (exp (-θ p β p) + exp (rate p N Δ (M p - 1) - θ p S p)) + (1 - exp (-(∑ p, rate p) Δ)) ^ n`.
`β p` bounds the backlog of `X p` at `t₀` and `S p` its growth over the window; then at least `n`
slots begin with every backlog below `Δ`, and each of them, independently of the past, has no
new episode of any process with probability at least `exp (-(∑ p, rate p) Δ)` and ends with every
backlog empty. -/
theorem measure_no_joint_zero_backlog_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {rate θ M : ι → ℝ} {μ : ι → Measure ℝ}
    {X : ι → Ω → ℝ → ℝ} (hX : ∀ p, EpisodeProcess (rate p) (μ p) (X p) P)
    (hind : iIndepFun X P) (hμ : ∀ p, SubExpLaw (μ p) (θ p) (M p))
    (hstab : ∀ p, rate p * (M p - 1) ≤ θ p) (t₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (N n : ℕ)
    {β S : ι → ℝ} (hβ : ∀ p, 0 ≤ β p) (hnN : n * Δ + ∑ p, (β p + S p) ≤ N * Δ) :
    P {ω | ∀ k < N, ∃ p, 0 < GenerativeWorld.backlog (X p ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ ∑ p, (ENNReal.ofReal (Real.exp (-θ p * β p))
          + ENNReal.ofReal (Real.exp (rate p * (N * Δ) * (M p - 1) - θ p * S p)))
        + ENNReal.ofReal (1 - Real.exp (-((∑ p, rate p) * Δ))) ^ n := by
  classical
  set t : ℕ → ℝ := fun k => t₀ + (k : ℝ) * Δ with ht
  have htmono : Monotone t := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [ht]
    nlinarith
  have htsucc : ∀ k, t k + Δ = t (k + 1) := fun k => by
    simp only [ht]
    push_cast
    ring
  -- the increments of every process over the probe slots, and measurable versions of them
  set J : ι × ℕ → Ω → ℝ := fun pk ω => X pk.1 ω (t (pk.2 + 1)) - X pk.1 ω (t pk.2) with hJ_def
  have hJind : iIndepFun J P :=
    iIndepFun_pairs hind (g := fun _ k path => path (t (k + 1)) - path (t k))
      (fun _ _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
      (fun p => (hX p).increments.nat htmono)
  have hJae : ∀ pk, AEMeasurable (J pk) P := fun pk =>
    ((hX pk.1).aemeasurable_eval _).sub ((hX pk.1).aemeasurable_eval _)
  set J' : ι × ℕ → Ω → ℝ := fun pk => (hJae pk).mk (J pk) with hJ'_def
  have hJ'm : ∀ pk, Measurable (J' pk) := fun pk => (hJae pk).measurable_mk
  have hJJ' : ∀ pk, J pk =ᵐ[P] J' pk := fun pk => (hJae pk).ae_eq_mk
  have hJ'ind : iIndepFun J' P := hJind.congr hJJ'
  -- the recursions that dominate the backlogs, and the slots they let clear
  set B : ι → ℕ → Ω → ℝ := fun p k ω => lindleyFrom (β p) Δ (fun j => J' (p, j) ω) k
    with hB_def
  have hBm : ∀ p k, Measurable[slotPast J' k] (B p k) := by
    intro p k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hY : Measurable[slotPast J' (k + 1)] (J' (p, k)) :=
        measurable_iff_comap_le.2 (comap_le_slotPast J' (Nat.lt_succ_self k) p)
      have ih' : Measurable[slotPast J' (k + 1)] (B p k) :=
        ih.mono (slotPast_mono J' (Nat.le_succ k)) le_rfl
      show Measurable[slotPast J' (k + 1)] fun ω => max (B p k ω - Δ) 0 + max (J' (p, k) ω) 0
      exact ((ih'.sub_const Δ).max measurable_const).add (hY.max measurable_const)
  set elig : ℕ → Set Ω := fun k => {ω | ∀ p, B p k ω ≤ Δ} with helig_def
  set succ : ℕ → Set Ω := fun k => {ω | ∀ p, J' (p, k) ω = 0} with hsucc_def
  have helig : ∀ k, MeasurableSet[slotPast J' k] (elig k) := fun k => by
    have e : elig k = ⋂ p, {ω | B p k ω ≤ Δ} := by
      ext ω
      simp [helig_def]
    rw [e]
    exact MeasurableSet.iInter fun p => measurableSet_le (hBm p k) measurable_const
  have hsucc : ∀ k, MeasurableSet[slotPresent J' k] (succ k) := fun k => by
    have e : succ k = ⋂ p, J' (p, k) ⁻¹' {0} := by
      ext ω
      simp [hsucc_def]
    rw [e]
    exact MeasurableSet.iInter fun p =>
      comap_le_slotPresent J' k p _ ⟨{0}, measurableSet_singleton 0, rfl⟩
  -- a slot in which no process has a new episode
  set q : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-((∑ p, rate p) * Δ))) with hq_def
  have hq1 : q ≤ 1 := by
    rw [hq_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-((∑ p, rate p) * Δ))])
  have hqk : ∀ k, P (succ k)ᶜ ≤ q := by
    intro k
    have hsm : MeasurableSet (succ k) := slotPresent_le hJ'm k _ (hsucc k)
    rw [prob_compl_eq_one_sub hsm]
    have hindk : iIndepFun (fun p => J' (p, k)) P :=
      hJ'ind.precomp (g := fun p => (p, k)) fun a b h => (Prod.ext_iff.1 h).1
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hindk) Finset.univ
      (sets := fun _ => ({0} : Set ℝ)) (fun _ _ => measurableSet_singleton 0)
    have hsucc_eq : P (succ k) = ∏ p, P (J' (p, k) ⁻¹' {0}) := by
      calc P (succ k)
          = P (⋂ p ∈ (Finset.univ : Finset ι), (fun p => J' (p, k)) p ⁻¹' ({0} : Set ℝ)) := by
            congr 1
            ext ω
            simp [hsucc_def]
        _ = ∏ p, P (J' (p, k) ⁻¹' {0}) := hprod
    have hlow : ∀ p, ENNReal.ofReal (Real.exp (-(rate p * Δ))) ≤ P (J' (p, k) ⁻¹' {0}) := by
      intro p
      have h := le_measure_inc_eq_zero (hX p) (t k) hΔ.le
      rw [htsucc k] at h
      rwa [Measure.map_congr (hJJ' (p, k)),
        Measure.map_apply (hJ'm (p, k)) (measurableSet_singleton 0)] at h
    have h0 : ENNReal.ofReal (Real.exp (-((∑ p, rate p) * Δ))) ≤ P (succ k) := by
      rw [hsucc_eq]
      calc ENNReal.ofReal (Real.exp (-((∑ p, rate p) * Δ)))
          = ∏ p, ENNReal.ofReal (Real.exp (-(rate p * Δ))) := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le),
              ← Real.exp_sum]
            congr 2
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ ≤ ∏ p, P (J' (p, k) ⁻¹' {0}) := Finset.prod_le_prod fun p _ => hlow p
    rw [hq_def, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h0 1
  have htrials := measure_no_success_le_of_indep (slotPast_le hJ'm) (slotPresent_le hJ'm)
    (slotPast_mono J') (slotPresent_le_slotPast_succ J') (indep_slotPast_slotPresent hJ'm hJ'ind)
    hsucc helig hq1 hqk N n
  -- the events that the bound pays for
  set E₁ := ⋃ p, {ω | β p < backlogM (X p ω) t₀} with hE₁
  set E₂ := ⋃ p, {ω | S p < X p ω (t₀ + N * Δ) - X p ω t₀} with hE₂
  set E₃ := ⋃ pk, {ω | J pk ω ≠ J' pk ω} with hE₃
  set E₄ := {ω | (∀ k < N, ω ∈ elig k → ω ∉ succ k)
      ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω} with hE₄
  have hE₃null : P E₃ = 0 := measure_iUnion_null fun pk => ae_iff.1 (hJJ' pk)
  have hcover : {ω | ∀ k < N, ∃ p,
      0 < GenerativeWorld.backlog (X p ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ⊆ ((E₁ ∪ E₂) ∪ E₃) ∪ E₄ := by
    intro ω hω
    have hω' : ∀ k < N, ∃ p, 0 < GenerativeWorld.backlog (X p ω) (t (k + 1)) := hω
    by_contra hnot
    have h1 : ω ∉ E₁ := fun h => hnot (Or.inl (Or.inl (Or.inl h)))
    have h2 : ω ∉ E₂ := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have h3 : ω ∉ E₃ := fun h => hnot (Or.inl (Or.inr h))
    apply hnot
    right
    have hβ' : ∀ p, GenerativeWorld.backlog (X p ω) t₀ ≤ β p := fun p => by
      have h : ¬ β p < backlogM (X p ω) t₀ := fun h => h1 (Set.mem_iUnion.2 ⟨p, h⟩)
      rw [backlogM_eq_backlog ((hX p).monotone ω) ((hX p).rightContinuous ω)] at h
      exact not_lt.1 h
    have hS' : ∀ p, X p ω (t₀ + N * Δ) - X p ω t₀ ≤ S p := fun p =>
      not_lt.1 fun h => h2 (Set.mem_iUnion.2 ⟨p, h⟩)
    have hJJ : ∀ pk, J pk ω = J' pk ω := fun pk => by
      by_contra hne
      exact h3 (Set.mem_iUnion.2 ⟨pk, hne⟩)
    have hJnn : ∀ pk, 0 ≤ J pk ω := fun pk =>
      sub_nonneg.2 ((hX pk.1).monotone ω (htmono (Nat.le_succ pk.2)))
    have hmaxJ : ∀ p k, max (J' (p, k) ω) 0 = J (p, k) ω := fun p k => by
      rw [← hJJ (p, k), max_eq_left (hJnn (p, k))]
    have hdom : ∀ p k, GenerativeWorld.backlog (X p ω) (t k) ≤ B p k ω := by
      intro p k
      induction k with
      | zero =>
        have e : t 0 = t₀ := by simp [ht]
        rw [e]
        exact hβ' p
      | succ k ih =>
        have hL := backlog_add_le ((hX p).monotone ω) (t k) hΔ.le
        rw [htsucc k] at hL
        show GenerativeWorld.backlog (X p ω) (t (k + 1))
          ≤ max (B p k ω - Δ) 0 + max (J' (p, k) ω) 0
        rw [hmaxJ p k]
        exact hL.trans (add_le_add_left (max_le_max (sub_le_sub_right ih Δ) le_rfl) _)
    refine ⟨fun k hk hel hsc => ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hω' k hk
      have hel' : B p k ω ≤ Δ := hel p
      have hsc' : J' (p, k) ω = 0 := hsc p
      have hBk1 : B p (k + 1) ω = 0 := by
        show max (B p k ω - Δ) 0 + max (J' (p, k) ω) 0 = 0
        rw [hsc', max_self, add_zero, max_eq_right (by linarith)]
      have := hdom p (k + 1)
      rw [hBk1] at this
      exact absurd hp (not_lt.2 this)
    · have hbusy : ∀ p, (((Finset.range N).filter fun k => Δ ≤ B p k ω).card : ℝ) * Δ
          ≤ β p + S p := by
        intro p
        have h := card_busy_mul_le_of_lindley (b := fun k => B p k ω)
          (J := fun k => max (J' (p, k) ω) 0) hΔ.le (fun k => lindleyFrom_nonneg (hβ p) Δ _ k)
          (fun k => le_rfl) N
        have hsumJ : ∑ k ∈ Finset.range N, max (J' (p, k) ω) 0
            = X p ω (t₀ + N * Δ) - X p ω t₀ := by
          simp_rw [hmaxJ p]
          rw [Finset.sum_range_sub (fun k => X p ω (t k))]
          simp [ht]
        have hB0 : B p 0 ω = β p := rfl
        simp only [hB0, hsumJ] at h
        linarith [hS' p]
      have hpt : ∀ k, (elig k).indicator (fun _ => (1 : ℕ)) ω
          + (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω = 1 := fun k =>
        Set.indicator_self_add_compl_apply _ _ _
      have hsum1 : ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω
          + ∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω = N := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hpt k]
        simp
      have hnotle : ∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω
          ≤ ∑ p, ((Finset.range N).filter fun k => Δ ≤ B p k ω).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases h : ω ∈ elig k
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
          exact Nat.zero_le _
        · have hex : ∃ p, Δ < B p k ω := by
            by_contra hne
            exact h fun p => not_lt.1 fun hp => hne ⟨p, hp⟩
          obtain ⟨p, hp⟩ := hex
          rw [Set.indicator_of_mem (Set.mem_compl h)]
          calc 1 = (if Δ ≤ B p k ω then 1 else 0) := by rw [ite_eq_left hp.le]
            _ ≤ ∑ p', (if Δ ≤ B p' k ω then 1 else 0) :=
                Finset.single_le_sum (f := fun p' => if Δ ≤ B p' k ω then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      have hcast : ((∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
          * Δ ≤ ∑ p, (β p + S p) := by
        have h1 : ((∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
            ≤ ∑ p, (((Finset.range N).filter fun k => Δ ≤ B p k ω).card : ℝ) := by
          exact_mod_cast hnotle
        calc ((∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ) * Δ
            ≤ (∑ p, (((Finset.range N).filter fun k => Δ ≤ B p k ω).card : ℝ)) * Δ :=
              mul_le_mul_of_nonneg_right h1 hΔ.le
          _ = ∑ p, (((Finset.range N).filter fun k => Δ ≤ B p k ω).card : ℝ) * Δ :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ p, (β p + S p) := Finset.sum_le_sum fun p _ => hbusy p
      have hsum1' : ((∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
          + ((∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
          = N := by exact_mod_cast hsum1
      have hfin : (n : ℝ) * Δ
          ≤ ((∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ) * Δ := by
        nlinarith
      exact_mod_cast le_of_mul_le_mul_right hfin hΔ
  calc P {ω | ∀ k < N, ∃ p,
        0 < GenerativeWorld.backlog (X p ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ P (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) := measure_mono hcover
    _ ≤ P E₁ + P E₂ + P E₃ + P E₄ := by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        exact measure_union_le _ _
    _ ≤ (∑ p, ENNReal.ofReal (Real.exp (-θ p * β p)))
        + (∑ p, ENNReal.ofReal (Real.exp (rate p * (N * Δ) * (M p - 1) - θ p * S p))) + 0
        + q ^ n := by
        gcongr
        · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
            measure_backlogM_gt_le_of_subExp (hX p) (hμ p) (hstab p) t₀ (hβ p))
        · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
            measure_inc_gt_le_of_subExp (hX p) (hμ p) t₀ (by positivity) (S p))
        · exact hE₃null.le
    _ = _ := by rw [add_zero, ← Finset.sum_add_distrib]

/-! ## The six pause and outage backlogs between two hosts of the streaming model -/

section StreamingPair

variable {H : Type} {R : ℕ}

/-- The value of a part of a draw as a function of time when the part is one (a wander, a report
error, a jitter count, a paused time or an outage time), and zero otherwise. -/
def partPath : (p : Part H R) → p.Val → (Time → ℝ)
  | .wander _ _ => id
  | .deviceWander _ _ => id
  | .reportError _ => id
  | .jitterCount _ _ => id
  | .linkPaused _ _ => id
  | .outage _ _ => id
  | .hostPaused _ => id
  | .txJitterCount _ => id
  | .rxJitterCount _ => id
  | _ => fun _ _ => 0

/-- `partPath` is measurable. -/
theorem measurable_partPath (p : Part H R) : Measurable (partPath p) := by
  cases p <;> first | exact measurable_id | exact measurable_const

/-- The six pause and outage parts between hosts `i` and `j`: the pauses of `i` and of `j`, the
pauses of the links `(i, j)` and `(j, i)`, and the outages of these links. -/
def pairPauseParts (i j : H) : Fin 6 → Part H R :=
  ![.hostPaused i, .hostPaused j, .linkPaused i j, .linkPaused j i, .outage i j, .outage j i]

/-- For distinct hosts the six parts are distinct. -/
theorem pairPauseParts_injective {i j : H} (hij : i ≠ j) :
    Function.Injective (pairPauseParts (R := R) i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pairPauseParts, eq_comm]

/-- The paused or outage time of the `p`-th of the six parts between `i` and `j` in draw `d`
(`pairPath_eq`). -/
noncomputable def pairPath (i j : H) (p : Fin 6) (d : Draw H R) : Time → ℝ :=
  partPath (pairPauseParts i j p) (d.part (GenerativeWorld.refOrientation H) (pairPauseParts i j p))

/-- The six paths between `i` and `j`. -/
theorem pairPath_eq (i j : H) (d : Draw H R) :
    pairPath i j 0 d = d.hostPaused i ∧ pairPath i j 1 d = d.hostPaused j
      ∧ pairPath i j 2 d = d.linkPaused i j ∧ pairPath i j 3 d = d.linkPaused j i
      ∧ pairPath i j 4 d = d.outage i j ∧ pairPath i j 5 d = d.outage j i :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The episode rates of the six parts between `i` and `j`. -/
def pairPauseRate {m : Told H R} (f : Member m) (i j : H) : Fin 6 → ℝ :=
  ![f.hostPauseRate i, f.hostPauseRate j, f.linkPauseRate i j, f.linkPauseRate j i,
    f.outageRate i j, f.outageRate j i]

/-- The laws of the episode lengths of the six parts between `i` and `j`. -/
def pairPauseLength {m : Told H R} (f : Member m) (i j : H) : Fin 6 → Measure ℝ :=
  ![f.hostPauseLength i, f.hostPauseLength j, f.linkPauseLength i j, f.linkPauseLength j i,
    f.outageLength i j, f.outageLength j i]

variable {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
  {D : Ω → Draw H R}

/-- The six paths between distinct hosts are independent under the streaming prior. -/
theorem iIndepFun_pairPath (hD : Prior m f P D) {i j : H} (hij : i ≠ j) :
    iIndepFun (fun p ω => pairPath i j p (D ω)) P :=
  ((hD.independent (GenerativeWorld.refOrientation H)).precomp
    (pairPauseParts_injective hij)).comp (fun p => partPath (pairPauseParts i j p))
    fun _ => measurable_partPath _

/-- Each of the six paths is a compound-Poisson episode process. -/
theorem episodeProcess_pairPath (hD : Prior m f P D) (i j : H) (p : Fin 6) :
    EpisodeProcess (pairPauseRate f i j p) (pairPauseLength f i j p)
      (fun ω => pairPath i j p (D ω)) P := by
  fin_cases p
  · exact streaming_hostPaused_episode hD i
  · exact streaming_hostPaused_episode hD j
  · exact streaming_linkPaused_episode hD i j
  · exact streaming_linkPaused_episode hD j i
  · exact streaming_outage_episode hD i j
  · exact streaming_outage_episode hD j i

/-- **Some probe time finds all six backlogs between two hosts empty**
(`streaming_no_joint_zero_backlog_le`). In the streaming prior, for distinct hosts `i` and `j`
of a member with sub-exponential episode lengths `(θ, M)` and `rate (M - 1) ≤ θ` for every
episode, and probe times `t₀ + (k + 1) Δ` for `k < N`: the probability that at every probe time
one of the six backlogs of `pairPath i j` (the pauses of `i` and `j`, of the links `(i, j)` and
`(j, i)`, and the outages of these links) is positive is at most
`∑ p, (exp (-θ β p) + exp (rate p N Δ (M - 1) - θ S p)) + (1 - exp (-(∑ p, rate p) Δ)) ^ n`,
for the rates `pairPauseRate f i j`, whenever `n Δ + ∑ p, (β p + S p) ≤ N Δ` and `β ≥ 0`. -/
theorem streaming_no_joint_zero_backlog_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) {i j : H} (hij : i ≠ j) (t₀ : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (N n : ℕ) {β S : Fin 6 → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (hnN : n * Δ + ∑ p, (β p + S p) ≤ N * Δ) :
    P {ω | ∀ k < N, ∃ p : Fin 6,
        0 < GenerativeWorld.backlog (pairPath i j p (D ω)) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ ∑ p, (ENNReal.ofReal (Real.exp (-θ * β p))
          + ENNReal.ofReal (Real.exp (pairPauseRate f i j p * (N * Δ) * (M - 1) - θ * S p)))
        + ENNReal.ofReal (1 - Real.exp (-((∑ p, pairPauseRate f i j p) * Δ))) ^ n := by
  have _ := hD.prob
  have hμ : ∀ p, SubExpLaw (pairPauseLength f i j p) θ M := by
    intro p
    fin_cases p
    · exact hsub.host i
    · exact hsub.host j
    · exact hsub.link i j
    · exact hsub.link j i
    · exact hsub.outage i j
    · exact hsub.outage j i
  have hstab : ∀ p, pairPauseRate f i j p * (M - 1) ≤ θ := by
    intro p
    fin_cases p
    · exact hst.host i
    · exact hst.host j
    · exact hst.link i j
    · exact hst.link j i
    · exact hst.outage i j
    · exact hst.outage j i
  exact measure_no_joint_zero_backlog_le (θ := fun _ => θ) (M := fun _ => M)
    (episodeProcess_pairPath hD i j) (iIndepFun_pairPath hD hij) hμ hstab t₀ hΔ N n hβ hnN

end StreamingPair

/-! ## Levels redrawn at increasing indices -/

/-- **Fresh levels at increasing indices** (`measure_fresh_levels_fail_le`). Let `L` be levels
indexed by `ℤ` whose coordinates are independent with law `ν`, and let `Q` choose, for each slot
`k < N`, an index `(Q ω k).1` and whether the slot is fresh, `(Q ω k).2`, measurably and
independently of `L`, with the indices of fresh slots increasing almost surely. Then the
probability that at least `r` slots are fresh and the level at every fresh slot's index misses
the measurable set `A` is at most `ν Aᶜ ^ r`. This is the step that conditions on the times at
which redrawn values change: given them, the levels in force at fresh slots are distinct
coordinates of `L`. -/
theorem measure_fresh_levels_fail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : Ω → ℤ → ℝ}
    (hL : HasLaw L (Measure.infinitePi fun _ : ℤ => ν) P) {N : ℕ} {Q : Ω → Fin N → ℤ × Bool}
    (hQ : AEMeasurable Q P) (hind : IndepFun Q L P)
    (hinc : ∀ᵐ ω ∂P, ∀ j k : Fin N, j < k → (Q ω j).2 = true → (Q ω k).2 = true →
      (Q ω j).1 < (Q ω k).1)
    {A : Set ℝ} (hA : MeasurableSet A) (r : ℕ) :
    P {ω | r ≤ (Finset.univ.filter fun k => (Q ω k).2 = true).card
        ∧ ∀ k, (Q ω k).2 = true → L ω (Q ω k).1 ∉ A} ≤ ν Aᶜ ^ r := by
  classical
  set Inc : (Fin N → ℤ × Bool) → Prop := fun v => ∀ j k : Fin N, j < k → (v j).2 = true →
    (v k).2 = true → (v j).1 < (v k).1 with hInc
  set Good : (Fin N → ℤ × Bool) → Prop := fun v =>
    r ≤ (Finset.univ.filter fun k => (v k).2 = true).card ∧ Inc v with hGood
  set I : (Fin N → ℤ × Bool) → Finset ℤ := fun v =>
    (Finset.univ.filter fun k => (v k).2 = true).image fun k => (v k).1 with hI
  set Av : (Fin N → ℤ × Bool) → Set (ℤ → ℝ) := fun v =>
    {l | ∀ k, (v k).2 = true → l (v k).1 ∉ A} with hAv
  have hAv_pi : ∀ v, Av v = Set.pi ↑(I v) fun _ => Aᶜ := by
    intro v
    ext l
    simp only [hAv, hI, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Set.mem_image,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
    constructor
    · rintro h c ⟨k, hk, rfl⟩
      exact h k hk
    · intro h k hk
      exact h _ ⟨k, hk, rfl⟩
  have hAv_meas : ∀ v, MeasurableSet (Av v) := fun v => by
    rw [hAv_pi]
    exact MeasurableSet.pi (Set.to_countable _) fun _ _ => hA.compl
  have hcard : ∀ v, Inc v →
      (I v).card = (Finset.univ.filter fun k => (v k).2 = true).card := by
    intro v hv
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have ha' : (v a).2 = true := (Finset.mem_filter.1 ha).2
    have hb' : (v b).2 = true := (Finset.mem_filter.1 hb).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hab (hv a b h ha' hb').ne
    · exact absurd hab (hv b a h hb' ha').ne'
  have hlaw : ∀ v, Good v → P (L ⁻¹' Av v) ≤ ν Aᶜ ^ r := by
    intro v hv
    rw [← Measure.map_apply_of_aemeasurable hL.aemeasurable (hAv_meas v), hL.map_eq, hAv_pi,
      Measure.infinitePi_pi _ fun _ _ => hA.compl, Finset.prod_const, hcard v hv.2]
    exact pow_le_pow_of_le_one (zero_le) prob_le_one hv.1
  set T : Set Ω := {ω | Inc (Q ω)} with hT
  have hTnull : P Tᶜ = 0 := by
    rw [← ae_iff.1 hinc]
    rfl
  have hsub : {ω | r ≤ (Finset.univ.filter fun k => (Q ω k).2 = true).card
        ∧ ∀ k, (Q ω k).2 = true → L ω (Q ω k).1 ∉ A}
      ⊆ (⋃ v : Fin N → ℤ × Bool, if Good v then Q ⁻¹' {v} ∩ L ⁻¹' Av v else ∅) ∪ Tᶜ := by
    rintro ω ⟨h1, h2⟩
    by_cases hω : ω ∈ T
    · left
      refine Set.mem_iUnion.2 ⟨Q ω, ?_⟩
      have hg : Good (Q ω) := ⟨h1, hω⟩
      rw [ite_eq_left hg]
      exact ⟨rfl, h2⟩
    · exact Or.inr hω
  have hpiece : ∀ v : Fin N → ℤ × Bool,
      P (if Good v then Q ⁻¹' {v} ∩ L ⁻¹' Av v else ∅) ≤ P (Q ⁻¹' {v}) * ν Aᶜ ^ r := by
    intro v
    split_ifs with hv
    · rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton v) (hAv_meas v)]
      gcongr
      exact hlaw v hv
    · simp
  have hsum : ∑' v : Fin N → ℤ × Bool, P (Q ⁻¹' {v}) ≤ 1 := by
    rw [← measure_iUnion₀ (f := fun v : Fin N → ℤ × Bool => Q ⁻¹' {v}) (fun v w hvw =>
      Disjoint.aedisjoint
      (Set.disjoint_left.2 fun ω h1 h2 => hvw ((Set.mem_singleton_iff.1 h1).symm.trans
        (Set.mem_singleton_iff.1 h2))))
      fun v => hQ.nullMeasurable (measurableSet_singleton v)]
    exact prob_le_one
  calc P {ω | r ≤ (Finset.univ.filter fun k => (Q ω k).2 = true).card
        ∧ ∀ k, (Q ω k).2 = true → L ω (Q ω k).1 ∉ A}
      ≤ P (⋃ v : Fin N → ℤ × Bool, if Good v then Q ⁻¹' {v} ∩ L ⁻¹' Av v else ∅) + P Tᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑' v : Fin N → ℤ × Bool, P (Q ⁻¹' {v}) * ν Aᶜ ^ r + 0 :=
        add_le_add ((measure_iUnion_le _).trans (tsum_le_tsum hpiece)) hTnull.le
    _ = (∑' v : Fin N → ℤ × Bool, P (Q ⁻¹' {v})) * ν Aᶜ ^ r := by
        rw [add_zero, ENNReal.tsum_mul_right]
    _ ≤ 1 * ν Aᶜ ^ r := by gcongr
    _ = ν Aᶜ ^ r := one_mul _

end Unisono.Solutions.Optimal.V2
