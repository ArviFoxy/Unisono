/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainComb

/-!
# Unified Stride Product-MGF Engine and `K`-Fold Hölder Wrapper

Self-contained product-MGF engine for 3-component `Redrawn` `sup`-RX evaluators with monotone-cut
`stepWeight`:

1. **`stepWeight_pow_eq`**: `(stepWeight c w x) ^ K = stepWeight c (fun k => (w k) ^ K) x`.
2. **`lintegral_prod_redrawn3_sup_stepWeight_stride_le`**: unified stride product-MGF engine with
   `use1 use3 : Bool` covering all 4 reverse-link jitter configurations (`comb3_sup`,
   `comb3_sup_eq`, `comb2_sup`, and `comb2`).
3. **`lintegral_prod_stepWeight_stride_holder_le`**: `K`-fold Hölder wrapper partitioning
   consecutive ticks into `K` stride classes and applying `stepWeight_pow_eq`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

section StrideHelpers

private theorem lintegral_mul_indep_s {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P) :
    ∫⁻ ω, f ω * g ω ∂P = (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg hind

private theorem ennreal_finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ih]

/-- Mutual independence of disjoint finite blocks of an `iIndepFun` family. -/
private theorem iIndepFun_finsets {Ω ι κ : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {α : Type*} [MeasurableSpace α]
    {X : ι → Ω → α} (hX : iIndepFun X P) (hmX : ∀ i, Measurable (X i))
    (blk : κ → Finset ι) (hdisj : Pairwise fun a b => Disjoint (blk a) (blk b)) :
    iIndepFun (fun a : κ => fun ω (z : blk a) => X z.1 ω) P := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun s sets hsets => ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hdisj_at : Disjoint (blk a) (t.biUnion blk) :=
      (Finset.disjoint_biUnion_right (blk a) t blk).2 fun b hb => hdisj fun h => hat (h ▸ hb)
    have hind := hX.indepFun_finset (blk a) (t.biUnion blk) hdisj_at hmX
    let restSet : Set (t.biUnion blk → α) :=
      ⋂ b : t, (fun (v : t.biUnion blk → α) (z : blk b.1) =>
        v ⟨z.1, Finset.mem_biUnion.2 ⟨b.1, b.2, z.2⟩⟩) ⁻¹' sets b.1
    have hproj_m : ∀ b : t, Measurable (fun (v : t.biUnion blk → α) (z : blk b.1) =>
        v ⟨z.1, Finset.mem_biUnion.2 ⟨b.1, b.2, z.2⟩⟩) := fun _ =>
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    have hm_rest : MeasurableSet restSet :=
      MeasurableSet.iInter fun b : t => (hproj_m b) (hsets b.1 (Finset.mem_insert_of_mem b.2))
    have hinter_eq : (⋂ b ∈ insert a t, (fun ω (z : blk b) => X z.1 ω) ⁻¹' sets b)
        = (fun ω (z : blk a) => X z.1 ω) ⁻¹' sets a
          ∩ (fun ω (z : t.biUnion blk) => X z.1 ω) ⁻¹' restSet := by
      ext ω; simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
        restSet, Subtype.forall]
      constructor
      · intro h; refine ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩
      · rintro ⟨ha1, ht1⟩ b (rfl | hb)
        · exact ha1
        · exact ht1 b hb
    have hrest_pre : (fun ω (z : t.biUnion blk) => X z.1 ω) ⁻¹' restSet
        = ⋂ b ∈ t, (fun ω (z : blk b) => X z.1 ω) ⁻¹' sets b := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iInter, restSet, Subtype.forall]
    rw [hinter_eq, indepFun_iff_measure_inter_preimage_eq_mul.1 hind _ _
        (hsets a (Finset.mem_insert_self a t)) hm_rest,
      hrest_pre, ih fun b hb => hsets b (Finset.mem_insert_of_mem hb)]

private theorem sumLaw_dirac_one (n : ℕ) :
    GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [GenerativeWorld.sumLaw]
  | succ n ih =>
    simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add, Nat.cast_one]

private theorem episode_dirac_ae_nat' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {C : Ω → Time → ℝ}
    (hEp : EpisodeProcess r (Measure.dirac 1) C P) {s t : Time} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, C ω t - C ω s = (n : ℝ) := by
  have hlaw := hEp.law s t hst
  let S : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))
  have hmS : MeasurableSet S := Set.Countable.measurableSet (Set.countable_range _)
  let cnt : ℝ≥0 := Real.toNNReal (r * (t - s))
  have hS1 : GenerativeWorld.pauseLaw cnt (Measure.dirac 1) S = 1 := by
    unfold GenerativeWorld.pauseLaw
    rw [Measure.sum_apply _ hmS]
    have hterm : ∀ n : ℕ, (poissonMeasure cnt {n}
        • GenerativeWorld.sumLaw (Measure.dirac 1) n) S = poissonMeasure cnt {n} := fun n => by
      rw [smul_apply, smul_eq_mul, sumLaw_dirac_one n, Measure.dirac_apply' _ hmS,
        Set.indicator_of_mem (show (n : ℝ) ∈ S from ⟨n, rfl⟩), Pi.one_apply, mul_one]
    simp_rw [hterm]
    exact tsum_poissonMeasure_singleton cnt
  have hP1 : P ((fun ω => C ω t - C ω s) ⁻¹' S) = 1 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmS, hlaw.map_eq]; exact hS1
  have h0 : P ((fun ω => C ω t - C ω s) ⁻¹' S)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub₀ (hlaw.aemeasurable.nullMeasurable hmS), hP1, tsub_self]
  exact ae_iff.2 (by convert h0 using 2; ext ω; simp [S, eq_comm])

private theorem episode_dirac_lt_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {C : Ω → Time → ℝ} {a b_t Δ : Time}
    (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (hab : a + Δ ≤ b_t)
    (hEp : EpisodeProcess r (Measure.dirac 1) C P) :
    P {ω | C ω b_t - C ω a < 1} ≤ ENNReal.ofReal (Real.exp (-r * Δ)) := by
  have hlaw := hEp.law a b_t (by linarith)
  have hpre : {ω | C ω b_t - C ω a < 1} = (fun ω => C ω b_t - C ω a) ⁻¹' Set.Iio 1 := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
    hlaw.map_eq, GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Iio]
  have hterm : ∀ n : ℕ, (poissonMeasure (Real.toNNReal (r * (b_t - a))) {n}
        • GenerativeWorld.sumLaw (Measure.dirac 1) n) (Set.Iio 1)
      = if n = 0 then poissonMeasure (Real.toNNReal (r * (b_t - a))) {0} else 0 := fun n => by
    rw [smul_apply, smul_eq_mul, sumLaw_dirac_one n, Measure.dirac_apply' _ measurableSet_Iio]
    cases n with
    | zero => simp
    | succ k =>
      have hnot : ¬ (((k + 1 : ℕ) : ℝ) < 1) := by push_cast; linarith
      simp
  simp_rw [hterm]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn]), ite_eq_left rfl, poissonMeasure_singleton_eq]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    Real.coe_toNNReal (r * (b_t - a)) (mul_nonneg hr (by linarith))]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))

private theorem floor_lt_of_sub_ge_one {x y : ℝ} (h : 1 ≤ y - x) : ⌊x⌋ < ⌊y⌋ := by
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have h3 : (⌊x⌋ : ℝ) < (⌊y⌋ : ℝ) := by linarith
  exact_mod_cast h3

private theorem fin_sum_succ_sub_castSucc {L : ℕ} (g : Fin (L + 1) → ℝ) :
    ∀ n : ℕ, (hn : n ≤ L) →
      g 0 + ∑ k : Fin L, (if k.1 < n then g k.succ - g k.castSucc else 0) = g ⟨n, by omega⟩ := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ihn =>
    intro hn
    let kn : Fin L := ⟨n, by omega⟩
    have hstep : ∀ k : Fin L,
        (if k.1 < n + 1 then g k.succ - g k.castSucc else 0)
          = (if k.1 < n then g k.succ - g k.castSucc else 0)
            + (if k = kn then g kn.succ - g kn.castSucc else 0) := fun k => by
      by_cases hk1 : k.1 < n
      · have hk2 : k.1 < n + 1 := by omega
        have hne : k ≠ kn := fun h => by have := congrArg Fin.val h; dsimp only [kn] at this; omega
        simp [hk1, hk2, hne]
      · by_cases hk2 : k = kn
        · rw [hk2]; dsimp only [kn]; simp
        · have hnv : k.1 ≠ n := fun h => hk2 (Fin.ext h)
          have hk3 : ¬ k.1 < n + 1 := by omega
          simp [hk1, hk2, hk3]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hprev := ihn (by omega)
    have hcast : kn.castSucc = ⟨n, by omega⟩ := rfl
    have hsucc : kn.succ = ⟨n + 1, by omega⟩ := rfl
    rw [hcast, hsucc]; linarith

private theorem fin_sum_succ_sub_castSucc_full {L : ℕ} (g : Fin (L + 1) → ℝ) :
    g 0 + ∑ k : Fin L, (g k.succ - g k.castSucc) = g (Fin.last L) := by
  have hL := fin_sum_succ_sub_castSucc g L le_rfl
  have hif : ∀ k : Fin L, (if k.1 < L then g k.succ - g k.castSucc else 0)
      = g k.succ - g k.castSucc := fun k => ite_eq_left k.2
  simp_rw [hif] at hL; exact hL

open Classical in
/-- Mutual independence of the inter-gap increments of an `EpisodeProcess` on `seq : Fin N → ℤ`. -/
private theorem iIndepFun_gap_episode_inc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r Δ : ℝ} {C : Ω → Time → ℝ} {N : ℕ}
    (hΔ : 0 ≤ Δ) (hEp : EpisodeProcess r (Measure.dirac 1) C P)
    {u : ℤ → Time} (hu : Monotone u) {seq : Fin N → ℤ} (hseq : StrictMono seq)
    (hsep : ∀ i j : Fin N, i < j → u (seq i + 1) + Δ ≤ u (seq j)) :
    iIndepFun (fun i : Fin N => fun ω =>
      if h : 0 < i.1 then C ω (u (seq i)) - C ω (u (seq ⟨i.1 - 1, by omega⟩ + 1)) else 1) P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun s _ _ => by
      have hs : s = ∅ := Finset.eq_empty_of_isEmpty s; subst hs; simp
  let t : Fin (2 * N) → Time := fun j =>
    if j.1 % 2 = 0 then u (seq ⟨j.1 / 2, by omega⟩) else u (seq ⟨j.1 / 2, by omega⟩ + 1)
  have ht_mono : Monotone t := fun a b hab => by
    dsimp only [t]
    have hdiv : a.1 / 2 ≤ b.1 / 2 := Nat.div_le_div_right hab
    by_cases heq : a.1 / 2 = b.1 / 2
    · have hfin : (⟨a.1 / 2, by omega⟩ : Fin N) = ⟨b.1 / 2, by omega⟩ := Fin.ext heq
      split_ifs with ha hb hb
      · rw [hfin]
      · rw [hfin]; exact hu (by omega)
      · omega
      · rw [hfin]
    · have hlt : (⟨a.1 / 2, by omega⟩ : Fin N) < ⟨b.1 / 2, by omega⟩ :=
        Fin.lt_def.2 (by dsimp only; omega)
      have hs := hsep _ _ hlt
      have h1 := hu (show seq ⟨a.1 / 2, by omega⟩ ≤ seq ⟨a.1 / 2, by omega⟩ + 1 by omega)
      have h2 := hu (show seq ⟨b.1 / 2, by omega⟩ ≤ seq ⟨b.1 / 2, by omega⟩ + 1 by omega)
      split_ifs <;> linarith
  have hraw := hEp.increments (2 * N - 1) (fun j => t ⟨j.1, by omega⟩)
    (fun a b hab => ht_mono (Fin.le_iff_val_le_val.2 hab))
  have hodd : iIndepFun (fun i : Fin N => if h : 0 < i.1 then
      (fun ω => C ω (t ⟨2 * i.1, by omega⟩) - C ω (t ⟨2 * i.1 - 1, by omega⟩))
      else fun _ => (1 : ℝ)) P := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun s sets hsets => ?_
    let s' : Finset (Fin N) := s.filter fun i => 0 < i.1
    have hzero_term : ∀ i ∈ s \ s',
        (if h : 0 < i.1 then fun ω => C ω (t ⟨2 * i.1, by omega⟩)
          - C ω (t ⟨2 * i.1 - 1, by omega⟩) else fun _ => (1 : ℝ)) ⁻¹' sets i
        = if (1 : ℝ) ∈ sets i then Set.univ else ∅ := fun i hi => by
      have h0 : ¬ 0 < i.1 := fun hp => (Finset.mem_sdiff.1 hi).2
        (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, hp⟩)
      rw [dite_eq_right h0]; ext ω; by_cases h1 : (1 : ℝ) ∈ sets i <;> simp [h1]
    by_cases hall1 : ∀ i ∈ s \ s', (1 : ℝ) ∈ sets i
    · have hinter : (⋂ i ∈ s, (if h : 0 < i.1 then fun ω => C ω (t ⟨2 * i.1, by omega⟩)
            - C ω (t ⟨2 * i.1 - 1, by omega⟩) else fun _ => (1 : ℝ)) ⁻¹' sets i)
          = ⋂ i ∈ s', (fun ω => C ω (t ⟨2 * i.1, by omega⟩)
              - C ω (t ⟨2 * i.1 - 1, by omega⟩)) ⁻¹' sets i := by
        ext ω; simp only [Set.mem_iInter]; constructor
        · intro h i hi
          have hi1 := (Finset.mem_filter.1 hi).1; have hi2 := (Finset.mem_filter.1 hi).2
          have := h i hi1; rwa [dite_eq_left hi2] at this
        · intro h i hi
          by_cases hp : 0 < i.1
          · rw [dite_eq_left hp]; exact h i (Finset.mem_filter.2 ⟨hi, hp⟩)
          · rw [dite_eq_right hp]
            exact hall1 i (Finset.mem_sdiff.2 ⟨hi, fun hf => hp (Finset.mem_filter.1 hf).2⟩)
      rw [hinter]
      let f_emb : Fin N → Fin (2 * N - 1) := fun i =>
        if h : 0 < i.1 then ⟨2 * i.1 - 1, by omega⟩ else ⟨0, by omega⟩
      have hinj : Set.InjOn f_emb s' := fun a ha b hb heq => by
        have ha0 := (Finset.mem_filter.1 ha).2; have hb0 := (Finset.mem_filter.1 hb).2
        dsimp only [f_emb] at heq; rw [dite_eq_left ha0, dite_eq_left hb0] at heq
        have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
      have hraw_s := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hraw (s'.image f_emb)
        (sets := fun j => if hj : ∃ i ∈ s', f_emb i = j then sets hj.choose else Set.univ)
        (fun j _ => by
          split_ifs with hj
          · exact hsets hj.choose (Finset.mem_filter.1 hj.choose_spec.1).1
          · exact MeasurableSet.univ)
      have hbi : (⋂ j ∈ s'.image f_emb,
            (fun ω => C ω (t ⟨j.succ.1, by omega⟩) - C ω (t ⟨j.castSucc.1, by omega⟩)) ⁻¹'
              (if hj : ∃ i ∈ s', f_emb i = j then sets hj.choose else Set.univ))
          = ⋂ i ∈ s', (fun ω => C ω (t ⟨2 * i.1, by omega⟩)
              - C ω (t ⟨2 * i.1 - 1, by omega⟩)) ⁻¹' sets i := by
        ext ω; simp only [Set.mem_iInter, Finset.mem_image]; constructor
        · intro h i hi
          have hj : ∃ i' ∈ s', f_emb i' = f_emb i := ⟨i, hi, rfl⟩
          have hcho : hj.choose = i := hinj hj.choose_spec.1 hi hj.choose_spec.2
          have h1 := h (f_emb i) ⟨i, hi, rfl⟩; rw [dite_eq_left hj, hcho] at h1
          have hi0 := (Finset.mem_filter.1 hi).2
          have hfe : (f_emb i).1 = 2 * i.1 - 1 := by dsimp only [f_emb]; rw [dite_eq_left hi0]
          have hidx1 : (⟨(f_emb i).succ.1, by omega⟩ : Fin (2 * N)) = ⟨2 * i.1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          have hidx0 : (⟨(f_emb i).castSucc.1, by omega⟩ : Fin (2 * N))
              = ⟨2 * i.1 - 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          rw [hidx1, hidx0] at h1; exact h1
        · rintro h j ⟨i, hi, rfl⟩
          have hj : ∃ i' ∈ s', f_emb i' = f_emb i := ⟨i, hi, rfl⟩
          have hcho : hj.choose = i := hinj hj.choose_spec.1 hi hj.choose_spec.2
          rw [dite_eq_left hj, hcho]
          have hi0 := (Finset.mem_filter.1 hi).2
          have hfe : (f_emb i).1 = 2 * i.1 - 1 := by dsimp only [f_emb]; rw [dite_eq_left hi0]
          have hidx1 : (⟨(f_emb i).succ.1, by omega⟩ : Fin (2 * N)) = ⟨2 * i.1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          have hidx0 : (⟨(f_emb i).castSucc.1, by omega⟩ : Fin (2 * N))
              = ⟨2 * i.1 - 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          rw [hidx1, hidx0]; exact h i hi
      rw [← hbi, hraw_s, Finset.prod_image hinj]
      have hs_part : s = s' ∪ (s \ s') :=
        (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      rw [hs_part, Finset.prod_union Finset.disjoint_sdiff]
      have hprod1 : ∏ i ∈ s \ s', P ((if h : 0 < i.1 then fun ω => C ω (t ⟨2 * i.1, by omega⟩)
            - C ω (t ⟨2 * i.1 - 1, by omega⟩) else fun _ => (1 : ℝ)) ⁻¹' sets i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          rw [hzero_term i hi, ite_eq_left (hall1 i hi), measure_univ]
      rw [hprod1, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 := (Finset.mem_filter.1 hi).2
      have hj : ∃ i' ∈ s', f_emb i' = f_emb i := ⟨i, hi, rfl⟩
      have hcho : hj.choose = i := hinj hj.choose_spec.1 hi hj.choose_spec.2
      rw [dite_eq_left hj, hcho, dite_eq_left hi0]
      have hfe : (f_emb i).1 = 2 * i.1 - 1 := by dsimp only [f_emb]; rw [dite_eq_left hi0]
      have hidx1 : (⟨(f_emb i).succ.1, by omega⟩ : Fin (2 * N)) = ⟨2 * i.1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      have hidx0 : (⟨(f_emb i).castSucc.1, by omega⟩ : Fin (2 * N))
          = ⟨2 * i.1 - 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_castSucc]; omega)
      congr 1; ext ω
      change C ω (t ⟨(f_emb i).succ.1, _⟩) - C ω (t ⟨(f_emb i).castSucc.1, _⟩) ∈ sets i
        ↔ C ω (t ⟨2 * i.1, _⟩) - C ω (t ⟨2 * i.1 - 1, _⟩) ∈ sets i
      rw [hidx1, hidx0]
    · push Not at hall1
      obtain ⟨i₀, hi₀_sd, hi₀_not⟩ := hall1
      have hi₀_s : i₀ ∈ s := (Finset.mem_sdiff.1 hi₀_sd).1
      have hemp : (⋂ i ∈ s, (if h : 0 < i.1 then fun ω => C ω (t ⟨2 * i.1, by omega⟩)
            - C ω (t ⟨2 * i.1 - 1, by omega⟩) else fun _ => (1 : ℝ)) ⁻¹' sets i) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        have h1 := Set.mem_iInter₂.1 hω i₀ hi₀_s
        rw [hzero_term i₀ hi₀_sd, ite_eq_right hi₀_not] at h1; exact h1
      rw [hemp, measure_empty]; symm
      refine Finset.prod_eq_zero hi₀_s ?_
      rw [hzero_term i₀ hi₀_sd, ite_eq_right hi₀_not, measure_empty]
  convert hodd using 1; funext i ω
  split_ifs with h0
  · dsimp only [t]
    have hm0 : (2 * i.1) % 2 = 0 := by omega
    have hm1 : (2 * i.1 - 1) % 2 ≠ 0 := by omega
    have hfe0 : (⟨2 * i.1 / 2, by omega⟩ : Fin N) = i := Fin.ext (by dsimp only; omega)
    have hfe1 : (⟨(2 * i.1 - 1) / 2, by omega⟩ : Fin N) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [hm0, hm1, ↓reduceIte, hfe0, hfe1]
  · rfl

private theorem measurableSet_fresh_triple {α : Type*} [MeasurableSpace α]
    (use1 use3 : Bool) (h0 : Prop) [Decidable h0]
    {f1 f2 f3 : α → ℝ} (hf1 : Measurable f1) (hf2 : Measurable f2) (hf3 : Measurable f3) :
    MeasurableSet {x : α | (if h0 then decide ((use1 = true → 1 ≤ f1 x) ∧ 1 ≤ f2 x
        ∧ (use3 = true → 1 ≤ f3 x)) else true) = true} := by
  by_cases hh : h0
  · simp only [hh, ↓reduceIte]
    have heq : {x : α | decide ((use1 = true → 1 ≤ f1 x) ∧ 1 ≤ f2 x
            ∧ (use3 = true → 1 ≤ f3 x)) = true}
        = (if use1 then {x | 1 ≤ f1 x} else Set.univ)
          ∩ {x | 1 ≤ f2 x}
          ∩ (if use3 then {x | 1 ≤ f3 x} else Set.univ) := by
      ext x; simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_inter_iff]
      cases use1 <;> cases use3 <;> simp
    rw [heq]
    have hm1 : MeasurableSet (if use1 then {x | 1 ≤ f1 x} else Set.univ) := by
      cases use1
      · exact MeasurableSet.univ
      · exact measurableSet_le measurable_const hf1
    have hm3 : MeasurableSet (if use3 then {x | 1 ≤ f3 x} else Set.univ) := by
      cases use3
      · exact MeasurableSet.univ
      · exact measurableSet_le measurable_const hf3
    exact (hm1.inter (measurableSet_le measurable_const hf2)).inter hm3
  · simp [hh]

end StrideHelpers

section StrideEngine

/-- **Power identity for monotone-cut `stepWeight` (`stepWeight_pow_eq`):**
when `Monotone c`, `(stepWeight c w x) ^ K = stepWeight c (fun k => (w k) ^ K) x`. -/
theorem stepWeight_pow_eq {L : ℕ} {c : Fin L → ℝ} (hc : Monotone c) (w : Fin (L + 1) → ℝ)
    (K : ℕ) (x : ℝ) :
    (stepWeight c w x) ^ K = stepWeight c (fun k => (w k) ^ K) x := by
  have hval : ∀ (g : Fin (L + 1) → ℝ), ∃ idx : Fin (L + 1),
      (∀ k : Fin L, c k < x ↔ k.1 < idx.1) ∧ stepWeight c g x = g idx := by
    intro g
    let S := (Finset.univ : Finset (Fin L)).filter fun k => c k < x
    have hcard_le : S.card ≤ L := (Finset.card_le_univ S).trans_eq (Fintype.card_fin L)
    let idx : Fin (L + 1) := ⟨S.card, Nat.lt_succ_of_le hcard_le⟩
    have hdown : ∀ k : Fin L, c k < x ↔ k.1 < S.card := fun k => by
      have hsub_iff : ∀ a b : Fin L, a ≤ b → c b < x → c a < x := fun a b hab hb =>
        lt_of_le_of_lt (hc hab) hb
      constructor
      · intro hk
        have hsub : (Finset.univ.filter fun j : Fin L => j.1 ≤ k.1) ⊆ S := fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
          exact hsub_iff j k (Fin.le_iff_val_le_val.2 hj) hk
        have hcard_l : (Finset.univ.filter fun j : Fin L => j.1 ≤ k.1).card = k.1 + 1 := by
          calc (Finset.univ.filter fun j : Fin L => j.1 ≤ k.1).card
              = (Finset.range (k.1 + 1)).card :=
                Finset.card_bij (fun (j : Fin L) _ => j.1)
                  (fun j hj => Finset.mem_range.2 (by
                    have := (Finset.mem_filter.1 hj).2; omega))
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun a ha => ⟨⟨a, by have := Finset.mem_range.1 ha; omega⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                      have := Finset.mem_range.1 ha; dsimp only; omega⟩, rfl⟩)
            _ = k.1 + 1 := Finset.card_range _
        have := Finset.card_le_card hsub; omega
      · intro hlt; by_contra hnot
        have hsub : S ⊆ Finset.univ.filter fun j : Fin L => j.1 < k.1 := fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
          by_contra hge; push Not at hge
          exact hnot (hsub_iff k j (Fin.le_iff_val_le_val.2 hge) hj)
        have hcard_l : (Finset.univ.filter fun j : Fin L => j.1 < k.1).card = k.1 := by
          calc (Finset.univ.filter fun j : Fin L => j.1 < k.1).card
              = (Finset.range k.1).card :=
                Finset.card_bij (fun (j : Fin L) _ => j.1)
                  (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun a ha => ⟨⟨a, by have := Finset.mem_range.1 ha; omega⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ha⟩, rfl⟩)
            _ = k.1 := Finset.card_range _
        have := Finset.card_le_card hsub; omega
    refine ⟨idx, hdown, ?_⟩
    unfold stepWeight
    have hsum_eq : (∑ k : Fin L, if c k < x then g k.succ - g k.castSucc else 0)
        = ∑ k : Fin L, if k.1 < idx.1 then g k.succ - g k.castSucc else 0 :=
      Finset.sum_congr rfl fun k _ => by simp [hdown k, idx]
    rw [hsum_eq, fin_sum_succ_sub_castSucc g S.card hcard_le]
  obtain ⟨idx₁, hiff₁, heq₁⟩ := hval w
  obtain ⟨idx₂, hiff₂, heq₂⟩ := hval (fun k => (w k) ^ K)
  have hidx : idx₁ = idx₂ := by
    apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hkL : idx₁.1 < L := lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 idx₂.2)
      let k : Fin L := ⟨idx₁.1, hkL⟩
      exact (lt_irrefl idx₁.1) ((hiff₁ k).1 ((hiff₂ k).2 hlt))
    · have hkL : idx₂.1 < L := lt_of_lt_of_le hgt (Nat.lt_succ_iff.1 idx₁.2)
      let k : Fin L := ⟨idx₂.1, hkL⟩
      exact (lt_irrefl idx₂.1) ((hiff₂ k).1 ((hiff₁ k).2 hgt))
  rw [heq₁, heq₂, hidx]

/-- **Unified stride product-MGF bound for 3-component `Redrawn` `sup`-RX evaluators**
(`lintegral_prod_redrawn3_sup_stepWeight_stride_le`):
handles all 4 regime configurations (`comb3_sup`, `comb3_sup_eq`, `comb2_sup` with `use1 = false`,
and `comb2` with `use3 = false`) in a single engine. -/
theorem lintegral_prod_redrawn3_sup_stepWeight_stride_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C₁ C₂ C₃ : Ω → Time → ℝ} {L₁ L₂ L₃ : Ω → ℤ → ℝ}
    {r₁ r₂ r₃ W Δ₁₂ Δ₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (hW : 0 ≤ W) (hΔ₁₂ : 0 ≤ Δ₁₂) (hΔ₃ : 0 ≤ Δ₃)
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂) (hmC₃ : Measurable C₃)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hC₁_ep : EpisodeProcess r₁ (Measure.dirac 1) C₁ P)
    (hC₂_ep : EpisodeProcess r₂ (Measure.dirac 1) C₂ P)
    (hC₃_ep : EpisodeProcess r₃ (Measure.dirac 1) C₃ P)
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₃_iid : iIndepFun (fun z ω => L₃ ω z) P)
    (hind_C_L : IndepFun (fun ω => (C₁ ω, C₂ ω, C₃ ω)) (fun ω => (L₁ ω, L₂ ω, L₃ ω)) P)
    (hind_C₁_C₂₃ : IndepFun C₁ (fun ω => (C₂ ω, C₃ ω)) P)
    (hind_C₂_C₃ : IndepFun C₂ C₃ P)
    (hind_L₁_L₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P)
    (hind_L₂_L₃ : IndepFun L₂ L₃ P)
    (use1 use3 : Bool)
    {u : ℤ → Time} (hu : Monotone u)
    {S : Finset ℤ}
    (hsep₁₂ : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ < m₂ → u (m₁ + 1) + Δ₁₂ ≤ u m₂)
    (hsep₃ : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ < m₂ → u m₁ + W + Δ₃ ≤ u m₂)
    {eval : (ℤ → ℝ) → (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℝ}
    (hm_eval : ∀ i₁ j₁ i₂ j₂ i₃ j₃,
      Measurable fun p : (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) => eval p.1 p.2.1 p.2.2 i₁ j₁ i₂ j₂ i₃ j₃)
    (heval_loc : ∀ i₁ j₁ i₂ j₂ i₃ j₃ f₁ f₁' f₂ f₂' f₃ f₃',
      (use1 = true → f₁ i₁ = f₁' i₁ ∧ f₁ j₁ = f₁' j₁) →
      (f₂ i₂ = f₂' i₂ ∧ f₂ j₂ = f₂' j₂) →
      (use3 = true → ∀ z, i₃ ≤ z → z ≤ j₃ → f₃ z = f₃' z) →
      eval f₁ f₂ f₃ i₁ j₁ i₂ j₂ i₃ j₃ = eval f₁' f₂' f₃' i₁ j₁ i₂ j₂ i₃ j₃)
    {L : ℕ} {c : Fin L → ℝ} {w : Fin (L + 1) → ℝ} (hw0 : 0 ≤ w 0) (hwm : Monotone w)
    {t₀ t₁ : Fin L → ℝ} (ht₀ : ∀ k, 0 ≤ t₀ k) (ht₁ : ∀ k, 0 ≤ t₁ k)
    (htail : ∀ i₁ j₁ i₂ j₂ i₃ j₃, i₁ ≤ j₁ → i₂ ≤ j₂ → i₃ ≤ j₃ → ∀ k : Fin L,
      P {ω | c k < eval (L₁ ω) (L₂ ω) (L₃ ω) i₁ j₁ i₂ j₂ i₃ j₃}
        ≤ ENNReal.ofReal (t₀ k + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * t₁ k)) :
    let p_nr := (if use1 then Real.exp (-r₁ * Δ₁₂) else 0) + Real.exp (-r₂ * Δ₁₂)
        + (if use3 then Real.exp (-r₃ * Δ₃) else 0)
    let M_fresh := w 0 + ∑ k : Fin L, (w k.succ - w k.castSucc)
        * min 1 (t₀ k + (1 + r₃ * W) * t₁ k)
    ∫⁻ ω, (∏ m ∈ S, ENNReal.ofReal (stepWeight c w (eval (L₁ ω) (L₂ ω) (L₃ ω)
        ⌊C₁ ω (u m)⌋ ⌊C₁ ω (u (m + 1))⌋ ⌊C₂ ω (u m)⌋ ⌊C₂ ω (u (m + 1))⌋
        ⌊C₃ ω (u m)⌋ ⌊C₃ ω (u m + W)⌋))) ∂P
      ≤ ENNReal.ofReal ((1 - min 1 p_nr) * M_fresh + min 1 p_nr * w (Fin.last L)) ^ S.card := by
  intro p_nr M_fresh
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hScard_pos : 0 < S.card := Finset.card_pos.2 hSne
  let seq : Fin S.card → ℤ := fun i => (S.orderEmbOfFin rfl) i
  have hseq_mem : ∀ i : Fin S.card, seq i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hseq_strict : StrictMono seq := (S.orderEmbOfFin rfl).strictMono
  have hprod_seq : ∀ (f : ℤ → ℝ≥0∞), ∏ m ∈ S, f m = ∏ i : Fin S.card, f (seq i) := fun f => by
    have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by
      ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
      · intro hz
        have : z ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hz
        exact this
    conv_lhs => rw [← hmap]
    rw [Finset.prod_map]; rfl
  let idxType := Fin S.card → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
  let G : Ω → idxType := fun ω i =>
    ((⌊C₁ ω (u (seq i))⌋, ⌊C₁ ω (u (seq i + 1))⌋),
     (⌊C₂ ω (u (seq i))⌋, ⌊C₂ ω (u (seq i + 1))⌋),
     (⌊C₃ ω (u (seq i))⌋, ⌊C₃ ω (u (seq i) + W)⌋))
  have hmG_of_C : Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
      (fun i : Fin S.card =>
        ((⌊C.1 (u (seq i))⌋, ⌊C.1 (u (seq i + 1))⌋),
         (⌊C.2.1 (u (seq i))⌋, ⌊C.2.1 (u (seq i + 1))⌋),
         (⌊C.2.2 (u (seq i))⌋, ⌊C.2.2 (u (seq i) + W)⌋)) : idxType) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hf1 : ∀ t, Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊C.1 t⌋ :=
      fun t => Int.measurable_floor.comp ((measurable_pi_apply t).comp measurable_fst)
    have hf2 : ∀ t, Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊C.2.1 t⌋ :=
      fun t => Int.measurable_floor.comp
        ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))
    have hf3 : ∀ t, Measurable fun C : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊C.2.2 t⌋ :=
      fun t => Int.measurable_floor.comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
    exact ((hf1 _).prodMk (hf1 _)).prodMk (((hf2 _).prodMk (hf2 _)).prodMk ((hf3 _).prodMk (hf3 _)))
  have hmG : Measurable G := hmG_of_C.comp (hmC₁.prodMk (hmC₂.prodMk hmC₃))
  have hind_GL : IndepFun G (fun ω => (L₁ ω, L₂ ω, L₃ ω)) P := hind_C_L.comp hmG_of_C measurable_id
  let validG : idxType → Prop := fun g =>
    (∀ i, (g i).1.1 ≤ (g i).1.2 ∧ (g i).2.1.1 ≤ (g i).2.1.2 ∧ (g i).2.2.1 ≤ (g i).2.2.2)
    ∧ (∀ i j : Fin S.card, i < j →
        (g i).1.2 ≤ (g j).1.1 ∧ (g i).2.1.2 ≤ (g j).2.1.1 ∧ (g i).2.2.2 ≤ (g j).2.2.1)
  let freshG : idxType → Fin S.card → Bool := fun g i =>
    if h : 0 < i.1 then
      decide ((use1 = true → (g ⟨i.1 - 1, by omega⟩).1.2 < (g i).1.1)
        ∧ (g ⟨i.1 - 1, by omega⟩).2.1.2 < (g i).2.1.1
        ∧ (use3 = true → (g ⟨i.1 - 1, by omega⟩).2.2.2 < (g i).2.2.1))
    else true
  have hG_valid : ∀ ω, validG (G ω) := fun ω => by
    refine ⟨fun i => ⟨Int.floor_mono (hC₁_ep.monotone ω (hu (by omega))),
        Int.floor_mono (hC₂_ep.monotone ω (hu (by omega))),
        Int.floor_mono (hC₃_ep.monotone ω (by linarith))⟩, fun i j hij => ?_⟩
    have hlt := hseq_strict hij
    have h12 := hsep₁₂ (seq i) (hseq_mem i) (seq j) (hseq_mem j) hlt
    have h3 := hsep₃ (seq i) (hseq_mem i) (seq j) (hseq_mem j) hlt
    exact ⟨Int.floor_mono (hC₁_ep.monotone ω (by linarith)),
      Int.floor_mono (hC₂_ep.monotone ω (by linarith)),
      Int.floor_mono (hC₃_ep.monotone ω (by linarith))⟩
  let termG : idxType → Fin S.card → ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ)) → ℝ≥0∞ := fun g i Lall =>
    ENNReal.ofReal (stepWeight c w (eval Lall.1 Lall.2.1 Lall.2.2
      (g i).1.1 (g i).1.2 (g i).2.1.1 (g i).2.1.2 (g i).2.2.1 (g i).2.2.2))
  have hm_termG : ∀ g i, Measurable (termG g i) := fun g i =>
    ENNReal.measurable_ofReal.comp ((measurable_stepWeight c w).comp (hm_eval _ _ _ _ _ _))
  let exprG : idxType → ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ)) → ℝ≥0∞ := fun g Lall =>
    ∏ i : Fin S.card, termG g i Lall
  have hm_exprG : ∀ g, Measurable (exprG g) := fun g =>
    Finset.measurable_prod _ fun i _ => hm_termG g i
  -- Step 1: Disintegrate over the countable discrete `G`:
  have hdisint : ∫⁻ ω, exprG (G ω) (L₁ ω, L₂ ω, L₃ ω) ∂P
      = ∑' g : idxType, P {ω | G ω = g} * ∫⁻ ω, exprG g (L₁ ω, L₂ ω, L₃ ω) ∂P := by
    have hdisj : Pairwise fun g₁ g₂ : idxType => Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
      fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
    have huniv : (⋃ g : idxType, G ⁻¹' {g}) = Set.univ := by ext ω; simp
    rw [← setLIntegral_univ, ← huniv,
      lintegral_iUnion (fun g => hmG (measurableSet_singleton g)) hdisj]
    refine tsum_congr fun g => ?_
    let ind_g : idxType → ℝ≥0∞ := ({g} : Set idxType).indicator (fun _ => 1)
    have hm_ind_g : Measurable ind_g := measurable_const.indicator (measurableSet_singleton g)
    have hcon : ∫⁻ ω in G ⁻¹' {g}, exprG (G ω) (L₁ ω, L₂ ω, L₃ ω) ∂P
        = ∫⁻ ω, ind_g (G ω) * exprG g (L₁ ω, L₂ ω, L₃ ω) ∂P := by
      rw [← lintegral_indicator (hmG (measurableSet_singleton g))]
      refine lintegral_congr fun ω => ?_
      by_cases h : G ω = g
      · rw [Set.indicator_of_mem (show ω ∈ G ⁻¹' {g} from h), h]; simp [ind_g]
      · rw [Set.indicator_of_notMem (show ω ∉ G ⁻¹' {g} from h)]; simp [ind_g, h]
    have hm1 : Measurable fun ω => ind_g (G ω) := hm_ind_g.comp hmG
    have hm2 : Measurable fun ω => exprG g (L₁ ω, L₂ ω, L₃ ω) :=
      (hm_exprG g).comp (hmL₁.prodMk (hmL₂.prodMk hmL₃))
    rw [hcon, lintegral_mul_indep_s hm1 hm2 (hind_GL.comp hm_ind_g (hm_exprG g))]
    have hI1 : ∫⁻ ω, ind_g (G ω) ∂P = P {ω | G ω = g} := by
      have heq : (fun ω => ind_g (G ω)) = (G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω; by_cases h : G ω = g <;> simp [ind_g, h]
      rw [heq, lintegral_indicator (hmG (measurableSet_singleton g)), setLIntegral_one]; rfl
    rw [hI1]
  -- Step 2: For any valid `g`, bound `∫⁻ ω, exprG g (L₁, L₂, L₃) ∂P` by product of fresh bounds:
  let freshBnd : ℕ → ℝ := fun N =>
    w 0 + ∑ k : Fin L, (w k.succ - w k.castSucc) * min 1 (t₀ k + ((N + 1 : ℕ) : ℝ) * t₁ k)
  let wG_i : idxType → Fin S.card → ℝ≥0∞ := fun g i =>
    if freshG g i = true then ENNReal.ofReal (freshBnd ((g i).2.2.2 - (g i).2.2.1).toNat)
    else ENNReal.ofReal (w (Fin.last L))
  have hL_bound : ∀ g : idxType, validG g →
      ∫⁻ ω, exprG g (L₁ ω, L₂ ω, L₃ ω) ∂P ≤ ∏ i : Fin S.card, wG_i g i := by
    intro g hg
    let Fr : Finset (Fin S.card) := Finset.univ.filter fun i => freshG g i = true
    have hpt_le : ∀ ω, exprG g (L₁ ω, L₂ ω, L₃ ω)
        ≤ (∏ i ∈ Fr, termG g i (L₁ ω, L₂ ω, L₃ ω))
          * (∏ i ∈ Frᶜ, ENNReal.ofReal (w (Fin.last L))) := fun ω => by
      dsimp only [exprG]
      rw [← Finset.prod_mul_prod_compl Fr]
      exact mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ =>
        ENNReal.ofReal_le_ofReal (stepWeight_le_last c hwm _))
    let I1_set : Fin S.card → Finset ℤ := fun i => if use1 then {(g i).1.1, (g i).1.2} else ∅
    let I2_set : Fin S.card → Finset ℤ := fun i => {(g i).2.1.1, (g i).2.1.2}
    let I3_set : Fin S.card → Finset ℤ := fun i =>
      if use3 then Finset.Icc (g i).2.2.1 (g i).2.2.2 else ∅
    have hstep_gap : ∀ {i j : Fin S.card}, i < j → j ∈ Fr →
        (use1 = true → (g i).1.2 < (g j).1.1)
        ∧ (g i).2.1.2 < (g j).2.1.1
        ∧ (use3 = true → (g i).2.2.2 < (g j).2.2.1) := by
      intro i j hlt hj
      have hjF := (Finset.mem_filter.1 hj).2
      have hlt_v : i.1 < j.1 := Fin.lt_def.1 hlt
      have hjpos : 0 < j.1 := by omega
      dsimp only [freshG] at hjF; rw [dite_eq_left hjpos, decide_eq_true_eq] at hjF
      let prev : Fin S.card := ⟨j.1 - 1, by omega⟩
      have hle_prev : (g i).1.2 ≤ (g prev).1.2 ∧ (g i).2.1.2 ≤ (g prev).2.1.2
          ∧ (g i).2.2.2 ≤ (g prev).2.2.2 := by
        by_cases heq : i = prev
        · rw [heq]; exact ⟨le_rfl, le_rfl, le_rfl⟩
        · have hnv : i.1 ≠ j.1 - 1 := fun h => heq (Fin.ext h)
          have hlt' : i < prev := Fin.lt_def.2 (by dsimp only [prev]; omega)
          exact ⟨(hg.2 i prev hlt').1.trans (hg.1 prev).1,
            (hg.2 i prev hlt').2.1.trans (hg.1 prev).2.1,
            (hg.2 i prev hlt').2.2.trans (hg.1 prev).2.2⟩
      exact ⟨fun hu1 => lt_of_le_of_lt hle_prev.1 (hjF.1 hu1),
        lt_of_le_of_lt hle_prev.2.1 hjF.2.1,
        fun hu3 => lt_of_le_of_lt hle_prev.2.2 (hjF.2.2 hu3)⟩
    have hdisj1 : Set.PairwiseDisjoint (Fr : Set (Fin S.card)) I1_set := by
      intro i hi j hj hne; rw [Function.onFun]; dsimp only [I1_set]
      split_ifs with hu1
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg1 := (hstep_gap hlt hj).1 hu1; have hi1 := (hg.1 i).1; have hj1 := (hg.1 j).1
          exact Finset.disjoint_left.2 fun z hz1 hz2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2; omega
        · have hg1 := (hstep_gap hgt hi).1 hu1; have hi1 := (hg.1 i).1; have hj1 := (hg.1 j).1
          exact Finset.disjoint_left.2 fun z hz1 hz2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2; omega
      · exact Finset.disjoint_empty_left _
    have hdisj2 : Set.PairwiseDisjoint (Fr : Set (Fin S.card)) I2_set := by
      intro i hi j hj hne; rw [Function.onFun]; dsimp only [I2_set]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg2 := (hstep_gap hlt hj).2.1; have hi2 := (hg.1 i).2.1; have hj2 := (hg.1 j).2.1
        exact Finset.disjoint_left.2 fun z hz1 hz2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2; omega
      · have hg2 := (hstep_gap hgt hi).2.1; have hi2 := (hg.1 i).2.1; have hj2 := (hg.1 j).2.1
        exact Finset.disjoint_left.2 fun z hz1 hz2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2; omega
    have hdisj3 : Set.PairwiseDisjoint (Fr : Set (Fin S.card)) I3_set := by
      intro i hi j hj hne; rw [Function.onFun]; dsimp only [I3_set]
      split_ifs with hu3
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg3 := (hstep_gap hlt hj).2.2 hu3
          exact Finset.disjoint_left.2 fun z hz1 hz2 => by
            have := (Finset.mem_Icc.1 hz1).2; have := (Finset.mem_Icc.1 hz2).1; omega
        · have hg3 := (hstep_gap hgt hi).2.2 hu3
          exact Finset.disjoint_left.2 fun z hz1 hz2 => by
            have := (Finset.mem_Icc.1 hz1).1; have := (Finset.mem_Icc.1 hz2).2; omega
      · exact Finset.disjoint_empty_left _
    have hmL₁z : ∀ z, Measurable fun ω => L₁ ω z := fun z => (measurable_pi_apply z).comp hmL₁
    have hmL₂z : ∀ z, Measurable fun ω => L₂ ω z := fun z => (measurable_pi_apply z).comp hmL₂
    have hmL₃z : ∀ z, Measurable fun ω => L₃ ω z := fun z => (measurable_pi_apply z).comp hmL₃
    let V1 : ∀ i : Fr, Ω → (I1_set i.1 → ℝ) := fun i ω z => L₁ ω z.1
    let V2 : ∀ i : Fr, Ω → (I2_set i.1 → ℝ) := fun i ω z => L₂ ω z.1
    let V3 : ∀ i : Fr, Ω → (I3_set i.1 → ℝ) := fun i ω z => L₃ ω z.1
    have hind_V1 : iIndepFun V1 P := iIndepFun_finsets hL₁_iid hmL₁z (fun i : Fr => I1_set i.1)
      (fun i j hne => hdisj1 i.2 j.2 (fun h => hne (Subtype.ext h)))
    have hind_V2 : iIndepFun V2 P := iIndepFun_finsets hL₂_iid hmL₂z (fun i : Fr => I2_set i.1)
      (fun i j hne => hdisj2 i.2 j.2 (fun h => hne (Subtype.ext h)))
    have hind_V3 : iIndepFun V3 P := iIndepFun_finsets hL₃_iid hmL₃z (fun i : Fr => I3_set i.1)
      (fun i j hne => hdisj3 i.2 j.2 (fun h => hne (Subtype.ext h)))
    have hmV1 : ∀ i : Fr, Measurable (V1 i) := fun i => measurable_pi_iff.2 fun z => hmL₁z z.1
    have hmV2 : ∀ i : Fr, Measurable (V2 i) := fun i => measurable_pi_iff.2 fun z => hmL₂z z.1
    have hmV3 : ∀ i : Fr, Measurable (V3 i) := fun i => measurable_pi_iff.2 fun z => hmL₃z z.1
    have hind_V23 : iIndepFun (fun i : Fr => fun ω => (V2 i ω, V3 i ω)) P :=
      iIndepFun_prodMk (fun i => (hmV2 i).aemeasurable) (fun i => (hmV3 i).aemeasurable)
        hind_V2 hind_V3 (hind_L₂_L₃.comp
          (measurable_pi_iff.2 fun i : Fr => measurable_pi_iff.2 fun z : I2_set i.1 =>
            measurable_pi_apply z.1)
          (measurable_pi_iff.2 fun i : Fr => measurable_pi_iff.2 fun z : I3_set i.1 =>
            measurable_pi_apply z.1))
    have hm_proj23 : Measurable fun p : (ℤ → ℝ) × (ℤ → ℝ) =>
        fun i : Fr => ((fun z : I2_set i.1 => p.1 z.1), (fun z : I3_set i.1 => p.2 z.1)) :=
      measurable_pi_iff.2 fun i : Fr =>
        (measurable_pi_iff.2 fun z : I2_set i.1 =>
          (measurable_pi_apply z.1).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun z : I3_set i.1 =>
          (measurable_pi_apply z.1).comp measurable_snd)
    have hind_V123 : iIndepFun (fun i : Fr => fun ω => (V1 i ω, (V2 i ω, V3 i ω))) P :=
      iIndepFun_prodMk (fun i => (hmV1 i).aemeasurable)
        (fun i => ((hmV2 i).prodMk (hmV3 i)).aemeasurable) hind_V1 hind_V23
        (hind_L₁_L₂₃.comp
          (measurable_pi_iff.2 fun i : Fr => measurable_pi_iff.2 fun z : I1_set i.1 =>
            measurable_pi_apply z.1) hm_proj23)
    let extOf : ∀ (T : Finset ℤ), (T → ℝ) → (ℤ → ℝ) := fun T v z =>
      if hz : z ∈ T then v ⟨z, hz⟩ else 0
    have hm_extOf : ∀ T : Finset ℤ, Measurable (extOf T) := fun T =>
      measurable_pi_iff.2 fun z => by
        dsimp only [extOf]; by_cases hz : z ∈ T
        · simp only [hz, ↓reduceDIte]; exact measurable_pi_apply _
        · simp only [hz, ↓reduceDIte]; exact measurable_const
    let ψ_i : ∀ i : Fr, ((I1_set i.1 → ℝ) × ((I2_set i.1 → ℝ) × (I3_set i.1 → ℝ))) → ℝ≥0∞ :=
      fun i p => termG g i.1 (extOf (I1_set i.1) p.1, extOf (I2_set i.1) p.2.1,
        extOf (I3_set i.1) p.2.2)
    have hm_ψi : ∀ i : Fr, Measurable (ψ_i i) := fun i =>
      (hm_termG g i.1).comp (((hm_extOf _).comp measurable_fst).prodMk
        (((hm_extOf _).comp (measurable_fst.comp measurable_snd)).prodMk
          ((hm_extOf _).comp (measurable_snd.comp measurable_snd))))
    have hψ_eq : ∀ (i : Fr) ω,
        termG g i.1 (L₁ ω, L₂ ω, L₃ ω) = ψ_i i (V1 i ω, (V2 i ω, V3 i ω)) := fun i ω => by
      dsimp only [ψ_i, termG]; congr 2
      refine heval_loc _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
      · intro hu1
        have hm1 : (g i.1).1.1 ∈ I1_set i.1 := by simp [I1_set, hu1]
        have hm2 : (g i.1).1.2 ∈ I1_set i.1 := by simp [I1_set, hu1]
        simp [extOf, V1, hm1, hm2]
      · have hm1 : (g i.1).2.1.1 ∈ I2_set i.1 := by simp [I2_set]
        have hm2 : (g i.1).2.1.2 ∈ I2_set i.1 := by simp [I2_set]
        simp [extOf, V2, hm1, hm2]
      · intro hu3 z hz1 hz2
        have hmz : z ∈ I3_set i.1 := by simp [I3_set, hu3, Finset.mem_Icc, hz1, hz2]
        simp [extOf, V3, hmz]
    have hind_term : iIndepFun (fun i : Fr => fun ω => termG g i.1 (L₁ ω, L₂ ω, L₃ ω)) P := by
      have h1 := hind_V123.comp ψ_i hm_ψi
      convert h1 using 1; funext i ω; exact hψ_eq i ω
    have hsingle : ∀ i ∈ Fr, ∫⁻ ω, termG g i (L₁ ω, L₂ ω, L₃ ω) ∂P
        ≤ ENNReal.ofReal (freshBnd ((g i).2.2.2 - (g i).2.2.1).toNat) := fun i _ => by
      dsimp only [termG, freshBnd]
      let ev_i : Ω → ℝ := fun ω => eval (L₁ ω) (L₂ ω) (L₃ ω)
        (g i).1.1 (g i).1.2 (g i).2.1.1 (g i).2.1.2 (g i).2.2.1 (g i).2.2.2
      have hm_ev : Measurable ev_i := (hm_eval _ _ _ _ _ _).comp (hmL₁.prodMk (hmL₂.prodMk hmL₃))
      have hpt_sw : ∀ ω, ENNReal.ofReal (stepWeight c w (ev_i ω))
          = ENNReal.ofReal (w 0) + ∑ k : Fin L, ENNReal.ofReal (w k.succ - w k.castSucc)
              * {ω | c k < ev_i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
        unfold stepWeight
        have hnn : ∀ k : Fin L, 0 ≤ if c k < ev_i ω then w k.succ - w k.castSucc else 0 :=
          fun k => by
            split_ifs
            · exact sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))
            · exact le_rfl
        rw [ENNReal.ofReal_add hw0 (Finset.sum_nonneg fun k _ => hnn k),
          ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : c k < ev_i ω
        · rw [ite_eq_left hk, Set.indicator_of_mem hk, mul_one]
        · rw [ite_eq_right hk, Set.indicator_of_notMem hk, mul_zero, ENNReal.ofReal_zero]
      change ∫⁻ ω, ENNReal.ofReal (stepWeight c w (ev_i ω)) ∂P ≤ _
      simp_rw [hpt_sw]
      have hm_sk : ∀ k : Fin L, Measurable fun ω => ENNReal.ofReal (w k.succ - w k.castSucc)
          * {ω | c k < ev_i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := fun k =>
        measurable_const.mul (measurable_const.indicator (measurableSet_lt measurable_const hm_ev))
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_finset_sum_aem P Finset.univ _ fun k _ => (hm_sk k).aemeasurable]
      have htk : ∀ k : Fin L, ∫⁻ ω, ENNReal.ofReal (w k.succ - w k.castSucc)
            * {ω | c k < ev_i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
          ≤ ENNReal.ofReal ((w k.succ - w k.castSucc)
              * min 1 (t₀ k + (((g i).2.2.2 - (g i).2.2.1).toNat + 1 : ℕ) * t₁ k)) := fun k => by
        rw [lintegral_const_mul _ (measurable_const.indicator
            (measurableSet_lt measurable_const hm_ev)),
          lintegral_indicator_const (measurableSet_lt measurable_const hm_ev), one_mul]
        have hmin : P {ω | c k < ev_i ω}
            ≤ ENNReal.ofReal (min 1
                (t₀ k + (((g i).2.2.2 - (g i).2.2.1).toNat + 1 : ℕ) * t₁ k)) := by
          by_cases h1 : 1 ≤ t₀ k + (((g i).2.2.2 - (g i).2.2.1).toNat + 1 : ℕ) * t₁ k
          · rw [min_eq_left h1, ENNReal.ofReal_one]; exact prob_le_one
          · rw [min_eq_right (le_of_not_ge h1)]
            exact htail _ _ _ _ _ _ (hg.1 i).1 (hg.1 i).2.1 (hg.1 i).2.2 k
        exact (mul_le_mul_right hmin _).trans_eq
          (ENNReal.ofReal_mul (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))).symm
      have hmin_nn : ∀ k : Fin L,
          0 ≤ min 1 (t₀ k + (((g i).2.2.2 - (g i).2.2.1).toNat + 1 : ℕ) * t₁ k) := fun k =>
        le_min zero_le_one (add_nonneg (ht₀ k) (mul_nonneg (Nat.cast_nonneg _) (ht₁ k)))
      calc ENNReal.ofReal (w 0) + ∑ k : Fin L, ∫⁻ ω, ENNReal.ofReal (w k.succ - w k.castSucc)
              * {ω | c k < ev_i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
          ≤ ENNReal.ofReal (w 0) + ∑ k : Fin L, ENNReal.ofReal ((w k.succ - w k.castSucc)
              * min 1 (t₀ k + (((g i).2.2.2 - (g i).2.2.1).toNat + 1 : ℕ) * t₁ k)) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => htk k)
        _ = ENNReal.ofReal (w 0 + ∑ k : Fin L, (w k.succ - w k.castSucc)
              * min 1 (t₀ k + (((g i).2.2.2 - (g i).2.2.1).toNat + 1 : ℕ) * t₁ k)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
                mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
                  (hmin_nn k),
              ← ENNReal.ofReal_add hw0 (Finset.sum_nonneg fun k _ =>
                mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
                  (hmin_nn k))]
    calc ∫⁻ ω, exprG g (L₁ ω, L₂ ω, L₃ ω) ∂P
        ≤ ∫⁻ ω, (∏ i ∈ Fr, termG g i (L₁ ω, L₂ ω, L₃ ω))
            * (∏ i ∈ Frᶜ, ENNReal.ofReal (w (Fin.last L))) ∂P := lintegral_mono hpt_le
      _ = (∫⁻ ω, ∏ i ∈ Fr, termG g i (L₁ ω, L₂ ω, L₃ ω) ∂P)
            * (∏ i ∈ Frᶜ, ENNReal.ofReal (w (Fin.last L))) := lintegral_mul_const _
            (Finset.measurable_prod _ fun i _ =>
              (hm_termG g i).comp (hmL₁.prodMk (hmL₂.prodMk hmL₃)))
      _ = (∏ i ∈ Fr, ∫⁻ ω, termG g i (L₁ ω, L₂ ω, L₃ ω) ∂P)
            * (∏ i ∈ Frᶜ, ENNReal.ofReal (w (Fin.last L))) := by
          congr 1
          have hatt : ∀ ω, (∏ i ∈ Fr, termG g i (L₁ ω, L₂ ω, L₃ ω))
              = ∏ i : Fr, termG g i.1 (L₁ ω, L₂ ω, L₃ ω) := fun ω =>
            (Finset.prod_coe_sort Fr fun i => termG g i (L₁ ω, L₂ ω, L₃ ω)).symm
          simp_rw [hatt]
          rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_term
            (fun i => (hm_termG g i.1).comp (hmL₁.prodMk (hmL₂.prodMk hmL₃)))]
          exact Finset.prod_coe_sort Fr fun i => ∫⁻ ω, termG g i (L₁ ω, L₂ ω, L₃ ω) ∂P
      _ ≤ (∏ i ∈ Fr, ENNReal.ofReal (freshBnd ((g i).2.2.2 - (g i).2.2.1).toNat))
            * (∏ i ∈ Frᶜ, ENNReal.ofReal (w (Fin.last L))) :=
          mul_le_mul' (Finset.prod_le_prod hsingle) le_rfl
      _ = ∏ i : Fin S.card, wG_i g i := by
          rw [← Finset.prod_mul_prod_compl Fr]
          congr 1
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hfi := (Finset.mem_filter.1 hi).2; simp [wG_i, hfi]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hfi : freshG g i ≠ true := fun ht =>
              (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
            simp [wG_i, hfi]
  -- Step 3: Reassemble over `G` and bound by independent increment factors `F_inc i`:
  have hreass : ∫⁻ ω, exprG (G ω) (L₁ ω, L₂ ω, L₃ ω) ∂P
      ≤ ∫⁻ ω, (∏ i : Fin S.card, wG_i (G ω) i) ∂P := by
    rw [hdisint]
    have hterm_g : ∀ g : idxType,
        P {ω | G ω = g} * ∫⁻ ω, exprG g (L₁ ω, L₂ ω, L₃ ω) ∂P
          ≤ P {ω | G ω = g} * ∏ i : Fin S.card, wG_i g i := fun g => by
      by_cases hv : validG g
      · exact mul_le_mul_right (hL_bound g hv) _
      · have hemp : {ω | G ω = g} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
          hv (hω ▸ hG_valid ω)
        rw [hemp, measure_empty, zero_mul, zero_mul]
    calc ∑' g : idxType, P {ω | G ω = g} * ∫⁻ ω, exprG g (L₁ ω, L₂ ω, L₃ ω) ∂P
        ≤ ∑' g : idxType, P {ω | G ω = g} * ∏ i : Fin S.card, wG_i g i := tsum_le_tsum hterm_g
      _ = ∫⁻ ω, (∏ i : Fin S.card, wG_i (G ω) i) ∂P := by
          have hdisj : Pairwise fun g₁ g₂ : idxType => Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
            fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
          have huniv : (⋃ g : idxType, G ⁻¹' {g}) = Set.univ := by ext ω; simp
          rw [← setLIntegral_univ, ← huniv,
            lintegral_iUnion (fun g => hmG (measurableSet_singleton g)) hdisj]
          refine tsum_congr fun g => ?_
          rw [setLIntegral_congr_fun (hmG (measurableSet_singleton g))
            (g := fun _ => ∏ i : Fin S.card, wG_i g i) (fun ω (hω : G ω = g) => by rw [hω]),
            setLIntegral_const, mul_comm]; rfl
  let inc1 : Fin S.card → Ω → ℝ := fun i ω =>
    if h : 0 < i.1 then C₁ ω (u (seq i)) - C₁ ω (u (seq ⟨i.1 - 1, by omega⟩ + 1)) else 1
  let inc2 : Fin S.card → Ω → ℝ := fun i ω =>
    if h : 0 < i.1 then C₂ ω (u (seq i)) - C₂ ω (u (seq ⟨i.1 - 1, by omega⟩ + 1)) else 1
  let inc3g : Fin S.card → Ω → ℝ := fun i ω =>
    if h : 0 < i.1 then C₃ ω (u (seq i)) - C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W) else 1
  let inc3w : Fin S.card → Ω → ℝ := fun i ω => C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))
  let isFreshInc : Fin S.card → Ω → Bool := fun i ω =>
    if h : 0 < i.1 then
      decide ((use1 = true → 1 ≤ inc1 i ω) ∧ 1 ≤ inc2 i ω ∧ (use3 = true → 1 ≤ inc3g i ω))
    else true
  let F_inc : Fin S.card → Ω → ℝ≥0∞ := fun i ω =>
    if isFreshInc i ω = true then ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat)
    else ENNReal.ofReal (w (Fin.last L))
  have hfreshBnd_le : ∀ N, freshBnd N ≤ w (Fin.last L) := fun N => by
    dsimp only [freshBnd]
    have hsum : ∑ k : Fin L, (w k.succ - w k.castSucc) * min 1 (t₀ k + ((N + 1 : ℕ) : ℝ) * t₁ k)
        ≤ ∑ k : Fin L, (w k.succ - w k.castSucc) := Finset.sum_le_sum fun k _ => by
      have hwk : 0 ≤ w k.succ - w k.castSucc :=
        sub_nonneg.2 (hwm (show k.castSucc ≤ k.succ from Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))
      have hm1 : min 1 (t₀ k + ((N + 1 : ℕ) : ℝ) * t₁ k) ≤ 1 := min_le_left _ _
      nlinarith
    linarith [fin_sum_succ_sub_castSucc_full w]
  have hae_le : ∀ᵐ ω ∂P, ∀ i : Fin S.card, wG_i (G ω) i ≤ F_inc i ω := by
    have hae_int : ∀ᵐ ω ∂P, ∀ i : Fin S.card,
        ∃ n : ℕ, C₃ ω (u (seq i) + W) - C₃ ω (u (seq i)) = (n : ℝ) :=
      ae_all_iff.2 fun i => episode_dirac_ae_nat' hC₃_ep (by linarith)
    filter_upwards [hae_int] with ω hint i
    have hN3_eq : ((G ω i).2.2.2 - (G ω i).2.2.1).toNat = ⌊inc3w i ω⌋.toNat := by
      obtain ⟨n, hn⟩ := hint i; dsimp only [G, inc3w]
      have hadd : C₃ ω (u (seq i) + W) = C₃ ω (u (seq i)) + (n : ℝ) := by linarith
      rw [hadd, Int.floor_add_natCast, add_sub_cancel_left, Int.toNat_natCast,
        add_sub_cancel_left, Int.floor_natCast, Int.toNat_natCast]
    have hfresh_imp : isFreshInc i ω = true → freshG (G ω) i = true := by
      intro hf; dsimp only [isFreshInc, freshG] at hf ⊢
      by_cases h0 : 0 < i.1
      · rw [dite_eq_left h0, decide_eq_true_eq] at hf ⊢
        refine ⟨fun hu1 => floor_lt_of_sub_ge_one ?_, floor_lt_of_sub_ge_one ?_,
          fun hu3 => floor_lt_of_sub_ge_one ?_⟩
        · simpa [inc1, h0] using hf.1 hu1
        · simpa [inc2, h0] using hf.2.1
        · simpa [inc3g, h0] using hf.2.2 hu3
      · rw [dite_eq_right h0]
    dsimp only [wG_i, F_inc]
    by_cases hf : isFreshInc i ω = true
    · rw [ite_eq_left hf, ite_eq_left (hfresh_imp hf), hN3_eq]
    · rw [ite_eq_right hf]; split_ifs
      · exact ENNReal.ofReal_le_ofReal (hfreshBnd_le _)
      · exact le_rfl
  have hm_inc1 : ∀ i, Measurable (inc1 i) := fun i => by
    dsimp only [inc1]; split_ifs
    · exact ((measurable_pi_apply _).comp hmC₁).sub ((measurable_pi_apply _).comp hmC₁)
    · exact measurable_const
  have hm_inc2 : ∀ i, Measurable (inc2 i) := fun i => by
    dsimp only [inc2]; split_ifs
    · exact ((measurable_pi_apply _).comp hmC₂).sub ((measurable_pi_apply _).comp hmC₂)
    · exact measurable_const
  have hm_inc3g : ∀ i, Measurable (inc3g i) := fun i => by
    dsimp only [inc3g]; split_ifs
    · exact ((measurable_pi_apply _).comp hmC₃).sub ((measurable_pi_apply _).comp hmC₃)
    · exact measurable_const
  have hm_inc3w : ∀ i, Measurable (inc3w i) := fun i =>
    ((measurable_pi_apply _).comp hmC₃).sub ((measurable_pi_apply _).comp hmC₃)
  have hsep_fin : ∀ i j : Fin S.card, i < j → u (seq i + 1) + Δ₁₂ ≤ u (seq j) := fun i j hij =>
    hsep₁₂ (seq i) (hseq_mem i) (seq j) (hseq_mem j) (hseq_strict hij)
  have hind_inc1 : iIndepFun inc1 P :=
    iIndepFun_gap_episode_inc hΔ₁₂ hC₁_ep hu hseq_strict hsep_fin
  have hind_inc2 : iIndepFun inc2 P :=
    iIndepFun_gap_episode_inc hΔ₁₂ hC₂_ep hu hseq_strict hsep_fin
  let t3 : Fin (2 * S.card) → Time := fun j =>
    if j.1 % 2 = 0 then u (seq ⟨j.1 / 2, by omega⟩) else u (seq ⟨j.1 / 2, by omega⟩) + W
  have ht3_mono : Monotone t3 := fun a b hab => by
    dsimp only [t3]
    have hdiv : a.1 / 2 ≤ b.1 / 2 := Nat.div_le_div_right hab
    by_cases heq : a.1 / 2 = b.1 / 2
    · have hfin : (⟨a.1 / 2, by omega⟩ : Fin S.card) = ⟨b.1 / 2, by omega⟩ := Fin.ext heq
      split_ifs with ha hb hb
      · rw [hfin]
      · rw [hfin]; linarith
      · omega
      · rw [hfin]
    · have hlt : (⟨a.1 / 2, by omega⟩ : Fin S.card) < ⟨b.1 / 2, by omega⟩ :=
        Fin.lt_def.2 (by dsimp only; omega)
      have hsep := hsep₃ _ (hseq_mem _) _ (hseq_mem _) (hseq_strict hlt)
      split_ifs <;> linarith
  have hraw3 := hC₃_ep.increments (2 * S.card - 1) (fun j => t3 ⟨j.1, by omega⟩) (fun a b hab =>
    ht3_mono (Fin.le_iff_val_le_val.2 hab))
  let d3 : Fin (2 * S.card - 1) → Ω → ℝ := fun j ω =>
    C₃ ω (t3 ⟨j.1 + 1, by omega⟩) - C₃ ω (t3 ⟨j.1, by omega⟩)
  have hm_d3 : ∀ j, Measurable (d3 j) := fun j =>
    ((measurable_pi_apply _).comp hmC₃).sub ((measurable_pi_apply _).comp hmC₃)
  have hind_d3 : iIndepFun d3 P := by
    convert hraw3 using 1
    funext j ω; dsimp only [d3]; rfl
  have hinc3w_eq : ∀ i : Fin S.card, inc3w i = d3 ⟨2 * i.1, by omega⟩ := fun i => by
    funext ω; dsimp only [inc3w, d3, t3]
    have hm0 : (2 * i.1) % 2 = 0 := by omega
    have hm1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    have hfe0 : (⟨2 * i.1 / 2, by omega⟩ : Fin S.card) = i := Fin.ext (by dsimp only; omega)
    have hfe1 : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin S.card) = i := Fin.ext (by dsimp only; omega)
    simp only [hm0, hm1, ↓reduceIte, hfe0, hfe1]
  have hinc3g_eq : ∀ (i : Fin S.card) (h0 : 0 < i.1), inc3g i = d3 ⟨2 * i.1 - 1, by omega⟩ := by
    intro i h0; funext ω; dsimp only [inc3g, d3, t3]; rw [dite_eq_left h0]
    have hm0 : (2 * i.1 - 1 + 1) % 2 = 0 := by omega
    have hm1 : (2 * i.1 - 1) % 2 ≠ 0 := by omega
    have hfe0 : (⟨(2 * i.1 - 1 + 1) / 2, by omega⟩ : Fin S.card) = i :=
      Fin.ext (by dsimp only; omega)
    have hfe1 : (⟨(2 * i.1 - 1) / 2, by omega⟩ : Fin S.card) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [hm0, hm1, ↓reduceIte, hfe0, hfe1]
  have hind_inc3_pair : iIndepFun (fun i : Fin S.card => fun ω => (inc3g i ω, inc3w i ω)) P := by
    let blk3 : Fin S.card → Finset (Fin (2 * S.card - 1)) := fun i =>
      if h : 0 < i.1 then {⟨2 * i.1 - 1, by omega⟩, ⟨2 * i.1, by omega⟩}
      else {⟨2 * i.1, by omega⟩}
    have hdisj_b3 : Pairwise fun i j : Fin S.card => Disjoint (blk3 i) (blk3 j) := by
      intro i j hne
      have hnv : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      have hmem_val : ∀ (k : Fin S.card) (z : Fin (2 * S.card - 1)), z ∈ blk3 k →
          (0 < k.1 ∧ z.1 = 2 * k.1 - 1) ∨ z.1 = 2 * k.1 := fun k z hz => by
        dsimp only [blk3] at hz; split_ifs at hz with hk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h1 | h1
          · exact Or.inl ⟨hk, by rw [h1]⟩
          · exact Or.inr (by rw [h1])
        · simp only [Finset.mem_singleton] at hz
          exact Or.inr (by rw [hz])
      exact Finset.disjoint_left.2 fun z hz1 hz2 => by
        rcases hmem_val i z hz1 with ⟨hi, h1⟩ | h1 <;>
          rcases hmem_val j z hz2 with ⟨hj, h2⟩ | h2 <;> omega
    have hblk := iIndepFun_finsets hind_d3 hm_d3 blk3 hdisj_b3
    let φ3 : ∀ i : Fin S.card, (blk3 i → ℝ) → ℝ × ℝ := fun i v =>
      if h : 0 < i.1 then
        (v ⟨⟨2 * i.1 - 1, by omega⟩, by simp [blk3, h]⟩,
         v ⟨⟨2 * i.1, by omega⟩, by simp [blk3, h]⟩)
      else (1, v ⟨⟨2 * i.1, by omega⟩, by simp [blk3, h]⟩)
    have hmφ3 : ∀ i : Fin S.card, Measurable (φ3 i) := fun i => by
      dsimp only [φ3]; split_ifs
      · exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      · exact measurable_const.prodMk (measurable_pi_apply _)
    have hcomp := hblk.comp φ3 hmφ3
    convert hcomp using 1; funext i ω; dsimp only [φ3, Function.comp_apply]
    split_ifs with h0
    · ext
      · exact congrFun (hinc3g_eq i h0) ω
      · exact congrFun (hinc3w_eq i) ω
    · ext
      · simp [inc3g, h0]
      · exact congrFun (hinc3w_eq i) ω
  let inc12Fn : (Time → ℝ) → Fin S.card → ℝ := fun f i =>
    if h : 0 < i.1 then f (u (seq i)) - f (u (seq ⟨i.1 - 1, by omega⟩ + 1)) else 1
  let inc3Fn : (Time → ℝ) → Fin S.card → ℝ × ℝ := fun f i =>
    (if h : 0 < i.1 then f (u (seq i)) - f (u (seq ⟨i.1 - 1, by omega⟩) + W) else 1,
     f (u (seq i) + W) - f (u (seq i)))
  have hm_inc12Fn : Measurable inc12Fn := measurable_pi_iff.2 fun i => by
    dsimp only [inc12Fn]; split_ifs
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    · exact measurable_const
  have hm_inc3Fn : Measurable inc3Fn := measurable_pi_iff.2 fun i =>
    (show Measurable fun f : Time → ℝ =>
        if h : 0 < i.1 then f (u (seq i)) - f (u (seq ⟨i.1 - 1, by omega⟩) + W) else 1 by
      split_ifs
      · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
      · exact measurable_const).prodMk ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hind_Finc : iIndepFun F_inc P := by
    have hind23_pair : iIndepFun (fun i : Fin S.card => fun ω =>
        (inc2 i ω, (inc3g i ω, inc3w i ω))) P :=
      iIndepFun_prodMk (fun i => (hm_inc2 i).aemeasurable)
        (fun i => ((hm_inc3g i).prodMk (hm_inc3w i)).aemeasurable) hind_inc2 hind_inc3_pair
        (hind_C₂_C₃.comp hm_inc12Fn hm_inc3Fn)
    have hm_pair23Fn : Measurable fun p : (Time → ℝ) × (Time → ℝ) =>
        fun i : Fin S.card => (inc12Fn p.1 i, inc3Fn p.2 i) :=
      measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply i).comp (hm_inc12Fn.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp (hm_inc3Fn.comp measurable_snd))
    have hind123_pair : iIndepFun (fun i : Fin S.card => fun ω =>
        (inc1 i ω, (inc2 i ω, (inc3g i ω, inc3w i ω)))) P :=
      iIndepFun_prodMk (fun i => (hm_inc1 i).aemeasurable)
        (fun i => ((hm_inc2 i).prodMk ((hm_inc3g i).prodMk (hm_inc3w i))).aemeasurable)
        hind_inc1 hind23_pair (hind_C₁_C₂₃.comp hm_inc12Fn hm_pair23Fn)
    let ψF : ∀ i : Fin S.card, (ℝ × ℝ × ℝ × ℝ) → ℝ≥0∞ := fun i p =>
      if (if 0 < i.1 then decide ((use1 = true → 1 ≤ p.1) ∧ 1 ≤ p.2.1
          ∧ (use3 = true → 1 ≤ p.2.2.1)) else true) = true
      then ENNReal.ofReal (freshBnd ⌊p.2.2.2⌋.toNat) else ENNReal.ofReal (w (Fin.last L))
    have hmψF : ∀ i, Measurable (ψF i) := fun i =>
      Measurable.ite (measurableSet_fresh_triple use1 use3 (0 < i.1) measurable_fst
          (measurable_fst.comp measurable_snd)
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        ((measurable_from_top (f := fun n : ℕ => ENNReal.ofReal (freshBnd n))).comp
          ((measurable_from_top (f := Int.toNat)).comp
            (Int.measurable_floor.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
        measurable_const
    have hcomp := hind123_pair.comp ψF hmψF
    convert hcomp using 1; funext i ω; dsimp only [F_inc, ψF, isFreshInc, Function.comp_apply]
    split_ifs <;> rfl
  have hm_Finc : ∀ i, Measurable (F_inc i) := fun i =>
    Measurable.ite (measurableSet_fresh_triple use1 use3 (0 < i.1)
        (hm_inc1 i) (hm_inc2 i) (hm_inc3g i))
      ((measurable_from_top (f := fun n : ℕ => ENNReal.ofReal (freshBnd n))).comp
        ((measurable_from_top (f := Int.toNat)).comp (Int.measurable_floor.comp (hm_inc3w i))))
      measurable_const
  -- Step 4: Bound each single factor `∫⁻ ω, F_inc i ω ∂P`:
  have hsingle_F : ∀ i : Fin S.card,
      ∫⁻ ω, F_inc i ω ∂P
        ≤ ENNReal.ofReal ((1 - min 1 p_nr) * M_fresh + min 1 p_nr * w (Fin.last L)) := by
    intro i
    have hind_fw : IndepFun (isFreshInc i) (inc3w i) P := by
      have hind_12_3 : IndepFun (fun ω => (inc1 i ω, inc2 i ω))
          (fun ω => (inc3g i ω, inc3w i ω)) P :=
        (indepFun_fst_snd_thd hmC₁ hmC₂ hmC₃ hind_C₁_C₂₃ hind_C₂_C₃).comp
          (((measurable_pi_apply i).comp (hm_inc12Fn.comp measurable_fst)).prodMk
            ((measurable_pi_apply i).comp (hm_inc12Fn.comp measurable_snd)))
          ((measurable_pi_apply i).comp hm_inc3Fn)
      have hind_3gw : IndepFun (inc3g i) (inc3w i) P := by
        by_cases h0 : 0 < i.1
        · rw [hinc3g_eq i h0, hinc3w_eq i]
          exact hind_d3.indepFun (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        · have hconst : inc3g i = fun _ => (1 : ℝ) := by funext ω; simp [inc3g, h0]
          rw [hconst]
          exact indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t _ _ => by
            by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]
      have hind_123g_3w : IndepFun (fun ω => ((inc1 i ω, inc2 i ω), inc3g i ω)) (inc3w i) P :=
        indepFun_fst_snd_thd ((hm_inc1 i).prodMk (hm_inc2 i)) (hm_inc3g i) (hm_inc3w i)
          hind_12_3 hind_3gw
      have hm_fr_fn : Measurable fun p : (ℝ × ℝ) × ℝ =>
          if 0 < i.1 then decide ((use1 = true → 1 ≤ p.1.1) ∧ 1 ≤ p.1.2
            ∧ (use3 = true → 1 ≤ p.2)) else true := by
        have hmt := measurableSet_fresh_triple use1 use3 (0 < i.1)
          (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
        have heq : (fun p : (ℝ × ℝ) × ℝ => if 0 < i.1 then decide ((use1 = true → 1 ≤ p.1.1)
              ∧ 1 ≤ p.1.2 ∧ (use3 = true → 1 ≤ p.2)) else true)
            = fun p => if (if 0 < i.1 then decide ((use1 = true → 1 ≤ p.1.1) ∧ 1 ≤ p.1.2
                ∧ (use3 = true → 1 ≤ p.2)) else true) = true then true else false := by
          funext p; split_ifs with h1 h2 <;> simp_all
        rw [heq]; exact Measurable.ite hmt measurable_const measurable_const
      have hcomp := hind_123g_3w.comp hm_fr_fn measurable_id
      have hfn_eq : (fun p : (ℝ × ℝ) × ℝ => if 0 < i.1 then decide ((use1 = true → 1 ≤ p.1.1)
            ∧ 1 ≤ p.1.2 ∧ (use3 = true → 1 ≤ p.2)) else true)
            ∘ (fun ω => ((inc1 i ω, inc2 i ω), inc3g i ω)) = isFreshInc i := by
        funext ω; dsimp only [isFreshInc, Function.comp_apply]; split_ifs <;> rfl
      rwa [hfn_eq] at hcomp
    have hE_fresh : ∫⁻ ω, ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat) ∂P
        ≤ ENNReal.ofReal M_fresh := by
      have hlaw3 := hC₃_ep.law (u (seq i)) (u (seq i) + W) (by linarith)
      have hdiff3 : u (seq i) + W - u (seq i) = W := by ring
      rw [hdiff3] at hlaw3
      have hE_N : ∫⁻ ω, (((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ≥0∞)) ∂P
          = ENNReal.ofReal (1 + r₃ * W) := by
        let gN : ℝ → ℝ≥0∞ := fun x => ((⌊x⌋.toNat + 1 : ℕ) : ℝ≥0∞)
        have hmgN : Measurable gN :=
          (measurable_from_top (f := fun z : ℤ => ((z.toNat + 1 : ℕ) : ℝ≥0∞))).comp
            Int.measurable_floor
        change ∫⁻ ω, gN (inc3w i ω) ∂P = _
        rw [← lintegral_map' hmgN.aemeasurable hlaw3.aemeasurable, hlaw3.map_eq,
          GenerativeWorld.pauseLaw, lintegral_sum_measure]
        have hterm : ∀ n : ℕ, ∫⁻ x, gN x ∂(poissonMeasure (Real.toNNReal (r₃ * W)) {n}
              • GenerativeWorld.sumLaw (Measure.dirac 1) n)
            = ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure (Real.toNNReal (r₃ * W)) {n} := fun n => by
          rw [lintegral_smul_measure, smul_eq_mul, sumLaw_dirac_one n, lintegral_dirac' _ hmgN]
          dsimp only [gN]; rw [Int.floor_natCast, Int.toNat_natCast, mul_comm]
        simp_rw [hterm]
        have hpoi := lintegral_poisson_add_one (Real.toNNReal (r₃ * W))
        rw [lintegral_countable'] at hpoi
        rw [hpoi, Real.coe_toNNReal _ (mul_nonneg hr₃ hW)]
      have hpt_f : ∀ ω, ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat)
          = ENNReal.ofReal (w 0) + ∑ k : Fin L, ENNReal.ofReal (w k.succ - w k.castSucc)
              * ENNReal.ofReal (min 1
                  (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) := fun ω => by
        dsimp only [freshBnd]
        have hnn : ∀ k : Fin L, 0 ≤ (w k.succ - w k.castSucc)
            * min 1 (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k) := fun k =>
          mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
            (le_min zero_le_one (add_nonneg (ht₀ k) (mul_nonneg (Nat.cast_nonneg _) (ht₁ k))))
        rw [ENNReal.ofReal_add hw0 (Finset.sum_nonneg fun k _ => hnn k),
          ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
        congr 1; refine Finset.sum_congr rfl fun k _ =>
          ENNReal.ofReal_mul (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
      simp_rw [hpt_f]
      have hm_tk : ∀ k : Fin L, Measurable fun ω => ENNReal.ofReal (w k.succ - w k.castSucc)
          * ENNReal.ofReal (min 1 (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) := fun k =>
        measurable_const.mul ((measurable_from_top (f := fun n : ℕ =>
          ENNReal.ofReal (min 1 (t₀ k + ((n + 1 : ℕ) : ℝ) * t₁ k)))).comp
          ((measurable_from_top (f := Int.toNat)).comp (Int.measurable_floor.comp (hm_inc3w i))))
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_finset_sum_aem P Finset.univ _ fun k _ => (hm_tk k).aemeasurable]
      have hterm_k : ∀ k : Fin L,
          ∫⁻ ω, ENNReal.ofReal (w k.succ - w k.castSucc)
              * ENNReal.ofReal (min 1 (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) ∂P
            ≤ ENNReal.ofReal ((w k.succ - w k.castSucc) * min 1 (t₀ k + (1 + r₃ * W) * t₁ k)) := by
        intro k
        have hm_mink : Measurable fun ω =>
            ENNReal.ofReal (min 1 (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) :=
          (measurable_from_top (f := fun n : ℕ =>
            ENNReal.ofReal (min 1 (t₀ k + ((n + 1 : ℕ) : ℝ) * t₁ k)))).comp
            ((measurable_from_top (f := Int.toNat)).comp (Int.measurable_floor.comp (hm_inc3w i)))
        rw [lintegral_const_mul _ hm_mink,
          ENNReal.ofReal_mul (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))]
        refine mul_le_mul_right ?_ _
        by_cases h1 : 1 ≤ t₀ k + (1 + r₃ * W) * t₁ k
        · rw [min_eq_left h1, ENNReal.ofReal_one]
          calc ∫⁻ ω, ENNReal.ofReal (min 1
                  (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) ∂P
              ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω => by
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = 1 := by simp
        · rw [min_eq_right (le_of_not_ge h1)]
          calc ∫⁻ ω, ENNReal.ofReal (min 1
                  (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) ∂P
              ≤ ∫⁻ ω, (ENNReal.ofReal (t₀ k)
                  + (((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (t₁ k)) ∂P :=
                lintegral_mono fun ω => by
                  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
                  rw [ENNReal.ofReal_add (ht₀ k) (mul_nonneg (Nat.cast_nonneg _) (ht₁ k)),
                    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ = ENNReal.ofReal (t₀ k) + ENNReal.ofReal (1 + r₃ * W) * ENNReal.ofReal (t₁ k) := by
                have hm_N : Measurable fun ω => ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ≥0∞) :=
                  (measurable_from_top (f := fun z : ℤ =>
                    ((z.toNat + 1 : ℕ) : ℝ≥0∞))).comp (Int.measurable_floor.comp (hm_inc3w i))
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_mul_const _ hm_N, hE_N]
            _ = ENNReal.ofReal (t₀ k + (1 + r₃ * W) * t₁ k) := by
                rw [← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (ht₀ k) (mul_nonneg (by positivity) (ht₁ k))]
      have hmin_nn : ∀ k : Fin L, 0 ≤ min 1 (t₀ k + (1 + r₃ * W) * t₁ k) := fun k =>
        le_min zero_le_one (add_nonneg (ht₀ k) (mul_nonneg (by positivity) (ht₁ k)))
      calc ENNReal.ofReal (w 0) + ∑ k : Fin L, ∫⁻ ω, ENNReal.ofReal (w k.succ - w k.castSucc)
              * ENNReal.ofReal (min 1 (t₀ k + ((⌊inc3w i ω⌋.toNat + 1 : ℕ) : ℝ) * t₁ k)) ∂P
          ≤ ENNReal.ofReal (w 0) + ∑ k : Fin L,
              ENNReal.ofReal ((w k.succ - w k.castSucc) * min 1 (t₀ k + (1 + r₃ * W) * t₁ k)) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => hterm_k k)
        _ = ENNReal.ofReal M_fresh := by
            dsimp only [M_fresh]
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
                mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
                  (hmin_nn k),
              ← ENNReal.ofReal_add hw0 (Finset.sum_nonneg fun k _ =>
                mul_nonneg (sub_nonneg.2 (hwm (Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
                  (hmin_nn k))]
    have hP_nr : P {ω | isFreshInc i ω = false} ≤ ENNReal.ofReal (min 1 p_nr) := by
      by_cases hp1 : 1 ≤ p_nr
      · rw [min_eq_left hp1, ENNReal.ofReal_one]; exact prob_le_one
      · rw [min_eq_right (le_of_not_ge hp1)]
        by_cases h0 : 0 < i.1
        · let prev : Fin S.card := ⟨i.1 - 1, by omega⟩
          have hlt_pi : prev < i := Fin.lt_def.2 (by dsimp only [prev]; omega)
          have h12 := hsep₁₂ (seq prev) (hseq_mem prev) (seq i) (hseq_mem i) (hseq_strict hlt_pi)
          have h3 := hsep₃ (seq prev) (hseq_mem prev) (seq i) (hseq_mem i) (hseq_strict hlt_pi)
          have hcov : {ω | isFreshInc i ω = false}
              ⊆ (if use1 then {ω | inc1 i ω < 1} else ∅)
                ∪ {ω | inc2 i ω < 1}
                ∪ (if use3 then {ω | inc3g i ω < 1} else ∅) := by
            intro ω hω; dsimp only [isFreshInc, Set.mem_ofPred_eq] at hω
            rw [dite_eq_left h0, decide_eq_false_iff_not] at hω
            by_cases h2 : inc2 i ω < 1
            · exact Or.inl (Or.inr h2)
            · push Not at h2
              by_cases h1 : use1 = true ∧ inc1 i ω < 1
              · exact Or.inl (Or.inl (by simp [h1.1, h1.2]))
              · right
                have hu3 : use3 = true := by
                  by_contra hnu3; apply hω
                  refine ⟨fun hu1 => ?_, h2, fun hu => absurd hu hnu3⟩
                  by_contra hlt; exact h1 ⟨hu1, not_le.1 hlt⟩
                have hlt3 : inc3g i ω < 1 := by
                  by_contra hge; push Not at hge; apply hω
                  refine ⟨fun hu1 => ?_, h2, fun _ => hge⟩
                  by_contra hlt; exact h1 ⟨hu1, not_le.1 hlt⟩
                simp [hu3, hlt3]
          have hp1' : P (if use1 then {ω | inc1 i ω < 1} else ∅)
              ≤ ENNReal.ofReal (if use1 then Real.exp (-r₁ * Δ₁₂) else 0) := by
            cases use1
            · simp
            · simp only [↓reduceIte, inc1, dite_eq_left h0]
              exact episode_dirac_lt_one_le hr₁ hΔ₁₂ h12 hC₁_ep
          have hp2 : P {ω | inc2 i ω < 1} ≤ ENNReal.ofReal (Real.exp (-r₂ * Δ₁₂)) := by
            simp only [inc2, dite_eq_left h0]; exact episode_dirac_lt_one_le hr₂ hΔ₁₂ h12 hC₂_ep
          have hp3 : P (if use3 then {ω | inc3g i ω < 1} else ∅)
              ≤ ENNReal.ofReal (if use3 then Real.exp (-r₃ * Δ₃) else 0) := by
            cases use3
            · simp
            · simp only [↓reduceIte, inc3g, dite_eq_left h0]
              exact episode_dirac_lt_one_le hr₃ hΔ₃ h3 hC₃_ep
          have hnn1 : 0 ≤ (if use1 then Real.exp (-r₁ * Δ₁₂) else 0) := by
            cases use1 <;> [exact le_rfl; exact (Real.exp_pos _).le]
          have hnn3 : 0 ≤ (if use3 then Real.exp (-r₃ * Δ₃) else 0) := by
            cases use3 <;> [exact le_rfl; exact (Real.exp_pos _).le]
          calc P {ω | isFreshInc i ω = false}
              ≤ P ((if use1 then {ω | inc1 i ω < 1} else ∅) ∪ {ω | inc2 i ω < 1})
                  + P (if use3 then {ω | inc3g i ω < 1} else ∅) :=
                (measure_mono hcov).trans (measure_union_le _ _)
            _ ≤ (P (if use1 then {ω | inc1 i ω < 1} else ∅) + P {ω | inc2 i ω < 1})
                  + P (if use3 then {ω | inc3g i ω < 1} else ∅) :=
                add_le_add (measure_union_le _ _) le_rfl
            _ ≤ ENNReal.ofReal (if use1 then Real.exp (-r₁ * Δ₁₂) else 0)
                  + ENNReal.ofReal (Real.exp (-r₂ * Δ₁₂))
                  + ENNReal.ofReal (if use3 then Real.exp (-r₃ * Δ₃) else 0) :=
                add_le_add (add_le_add hp1' hp2) hp3
            _ = ENNReal.ofReal p_nr := by
                rw [← ENNReal.ofReal_add hnn1 (Real.exp_pos _).le,
                  ← ENNReal.ofReal_add (add_nonneg hnn1 (Real.exp_pos _).le) hnn3]
        · have hemp : {ω | isFreshInc i ω = false} = ∅ := by ext ω; simp [isFreshInc, h0]
          rw [hemp, measure_empty]; exact bot_le
    have hsplit_F : ∀ ω, F_inc i ω
        = (if isFreshInc i ω = true then (1 : ℝ≥0∞) else 0)
            * ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat)
          + (if isFreshInc i ω = false then (1 : ℝ≥0∞) else 0)
            * ENNReal.ofReal (w (Fin.last L)) := fun ω => by
      dsimp only [F_inc]; cases isFreshInc i ω <;> simp
    simp_rw [hsplit_F]
    have hm_fr_bool : Measurable (isFreshInc i) := by
      have hmt := measurableSet_fresh_triple use1 use3 (0 < i.1)
        (hm_inc1 i) (hm_inc2 i) (hm_inc3g i)
      have heq : isFreshInc i = fun ω => if isFreshInc i ω = true then true else false := by
        funext ω; cases isFreshInc i ω <;> rfl
      rw [heq]; exact Measurable.ite hmt measurable_const measurable_const
    have hm_indT : Measurable fun b : Bool => if b = true then (1 : ℝ≥0∞) else 0 :=
      measurable_from_top
    have hm_indF : Measurable fun b : Bool => if b = false then (1 : ℝ≥0∞) else 0 :=
      measurable_from_top
    have hm_fb : Measurable fun x : ℝ => ENNReal.ofReal (freshBnd ⌊x⌋.toNat) :=
      (measurable_from_top (f := fun n : ℕ => ENNReal.ofReal (freshBnd n))).comp
        ((measurable_from_top (f := Int.toNat)).comp Int.measurable_floor)
    have hm_t1 : Measurable fun ω => if isFreshInc i ω = true then (1 : ℝ≥0∞) else 0 :=
      hm_indT.comp hm_fr_bool
    have hm_t2 : Measurable fun ω => ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat) :=
      hm_fb.comp (hm_inc3w i)
    have hm_t12 : Measurable fun ω =>
        (if isFreshInc i ω = true then (1 : ℝ≥0∞) else 0)
          * ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat) := hm_t1.mul hm_t2
    have hm_f1 : Measurable fun ω => if isFreshInc i ω = false then (1 : ℝ≥0∞) else 0 :=
      hm_indF.comp hm_fr_bool
    rw [lintegral_add_left hm_t12,
      lintegral_mul_indep_s hm_t1 hm_t2 (hind_fw.comp hm_indT hm_fb),
      lintegral_mul_const _ hm_f1]
    have hmT : MeasurableSet {ω | isFreshInc i ω = true} :=
      hm_fr_bool (measurableSet_singleton true)
    have hmF : MeasurableSet {ω | isFreshInc i ω = false} :=
      hm_fr_bool (measurableSet_singleton false)
    have hIT : ∫⁻ ω, (if isFreshInc i ω = true then (1 : ℝ≥0∞) else 0) ∂P
        = P {ω | isFreshInc i ω = true} := by
      have heq : (fun ω => if isFreshInc i ω = true then (1 : ℝ≥0∞) else 0)
          = ({ω | isFreshInc i ω = true}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω; by_cases h : isFreshInc i ω = true <;> simp [h]
      rw [heq, lintegral_indicator hmT, setLIntegral_one]
    have hIF : ∫⁻ ω, (if isFreshInc i ω = false then (1 : ℝ≥0∞) else 0) ∂P
        = P {ω | isFreshInc i ω = false} := by
      have heq : (fun ω => if isFreshInc i ω = false then (1 : ℝ≥0∞) else 0)
          = ({ω | isFreshInc i ω = false}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω; by_cases h : isFreshInc i ω = false <;> simp [h]
      rw [heq, lintegral_indicator hmF, setLIntegral_one]
    rw [hIT, hIF]
    have hMf_le : M_fresh ≤ w (Fin.last L) := by
      dsimp only [M_fresh]
      have hsum : ∑ k : Fin L, (w k.succ - w k.castSucc) * min 1 (t₀ k + (1 + r₃ * W) * t₁ k)
          ≤ ∑ k : Fin L, (w k.succ - w k.castSucc) := Finset.sum_le_sum fun k _ => by
        have hwk : 0 ≤ w k.succ - w k.castSucc :=
          sub_nonneg.2 (hwm (show k.castSucc ≤ k.succ from
            Fin.le_iff_val_le_val.2 (Nat.le_succ k.1)))
        have hm1 : min 1 (t₀ k + (1 + r₃ * W) * t₁ k) ≤ 1 := min_le_left _ _
        nlinarith
      linarith [fin_sum_succ_sub_castSucc_full w]
    have hMf_nn : 0 ≤ M_fresh := add_nonneg hw0 (Finset.sum_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.2 (hwm (show k.castSucc ≤ k.succ from
          Fin.le_iff_val_le_val.2 (Nat.le_succ k.1))))
        (le_min zero_le_one (add_nonneg (ht₀ k) (mul_nonneg (by positivity) (ht₁ k)))))
    have hP_compl : P {ω | isFreshInc i ω = true} = 1 - P {ω | isFreshInc i ω = false} := by
      have heq : {ω | isFreshInc i ω = true} = {ω | isFreshInc i ω = false}ᶜ := by ext ω; simp
      rw [heq, prob_compl_eq_one_sub hmF]
    set pf : ℝ := (P {ω | isFreshInc i ω = false}).toReal
    have hpf0 : 0 ≤ pf := ENNReal.toReal_nonneg
    have hpf1 : pf ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := P) (s := {ω | isFreshInc i ω = false}))
      simpa [pf] using this
    have hpf_le : pf ≤ min 1 p_nr := by
      have hq_nn : 0 ≤ min 1 p_nr := le_min zero_le_one (by
        have h1 : 0 ≤ (if use1 then Real.exp (-r₁ * Δ₁₂) else 0) := by
          cases use1 <;> [exact le_rfl; exact (Real.exp_pos _).le]
        have h3 : 0 ≤ (if use3 then Real.exp (-r₃ * Δ₃) else 0) := by
          cases use3 <;> [exact le_rfl; exact (Real.exp_pos _).le]
        linarith [Real.exp_pos (-r₂ * Δ₁₂)])
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_nr
      rwa [ENNReal.toReal_ofReal hq_nn] at this
    have hP_eq : P {ω | isFreshInc i ω = false} = ENNReal.ofReal pf :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    have hP_T_eq : P {ω | isFreshInc i ω = true} = ENNReal.ofReal (1 - pf) := by
      rw [hP_compl, hP_eq, ENNReal.ofReal_sub _ hpf0, ENNReal.ofReal_one]
    calc P {ω | isFreshInc i ω = true} * ∫⁻ ω, ENNReal.ofReal (freshBnd ⌊inc3w i ω⌋.toNat) ∂P
            + P {ω | isFreshInc i ω = false} * ENNReal.ofReal (w (Fin.last L))
        ≤ ENNReal.ofReal (1 - pf) * ENNReal.ofReal M_fresh
            + ENNReal.ofReal pf * ENNReal.ofReal (w (Fin.last L)) := by
          rw [hP_T_eq, hP_eq]; exact add_le_add (mul_le_mul_right hE_fresh _) le_rfl
      _ = ENNReal.ofReal ((1 - pf) * M_fresh + pf * w (Fin.last L)) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.2 hpf1), ← ENNReal.ofReal_mul hpf0,
            ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hpf1) hMf_nn)
              (mul_nonneg hpf0 (hMf_nn.trans hMf_le))]
      _ ≤ ENNReal.ofReal ((1 - min 1 p_nr) * M_fresh + min 1 p_nr * w (Fin.last L)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  -- Final assembly:
  have hprod_eq : ∀ ω, (∏ m ∈ S, ENNReal.ofReal (stepWeight c w (eval (L₁ ω) (L₂ ω) (L₃ ω)
        ⌊C₁ ω (u m)⌋ ⌊C₁ ω (u (m + 1))⌋ ⌊C₂ ω (u m)⌋ ⌊C₂ ω (u (m + 1))⌋
        ⌊C₃ ω (u m)⌋ ⌊C₃ ω (u m + W)⌋))) = exprG (G ω) (L₁ ω, L₂ ω, L₃ ω) := fun ω =>
    hprod_seq _
  simp_rw [hprod_eq]
  calc ∫⁻ ω, exprG (G ω) (L₁ ω, L₂ ω, L₃ ω) ∂P
      ≤ ∫⁻ ω, (∏ i : Fin S.card, wG_i (G ω) i) ∂P := hreass
    _ ≤ ∫⁻ ω, (∏ i : Fin S.card, F_inc i ω) ∂P :=
        lintegral_mono_ae (hae_le.mono fun ω hω => Finset.prod_le_prod fun i _ => hω i)
    _ = ∏ i : Fin S.card, ∫⁻ ω, F_inc i ω ∂P :=
        lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_Finc hm_Finc
    _ ≤ ∏ _i : Fin S.card,
          ENNReal.ofReal ((1 - min 1 p_nr) * M_fresh + min 1 p_nr * w (Fin.last L)) :=
        Finset.prod_le_prod fun i _ => hsingle_F i
    _ = ENNReal.ofReal ((1 - min 1 p_nr) * M_fresh + min 1 p_nr * w (Fin.last L)) ^ S.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **`K`-fold Hölder product wrapper for monotone-cut `stepWeight`**
(`lintegral_prod_stepWeight_stride_holder_le`):
partitions a `Finset ℤ` of consecutive indices `m₀ + k` (`k ∈ range M`) into `K` residue classes
mod `K`, raises each factor to the `K`-th power (`stepWeight_pow_eq`), and applies
`lintegral_prod_rpow_inv_le`. -/
theorem lintegral_prod_stepWeight_stride_holder_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K M : ℕ} (hK : 1 ≤ K) (m₀ : ℤ)
    {L : ℕ} {c : Fin L → ℝ} (hc : Monotone c) {w : Fin (L + 1) → ℝ} (hw0 : 0 ≤ w 0)
    (hwm : Monotone w) {X : ℤ → Ω → ℝ} (hmX : ∀ m, Measurable (X m))
    {B : ℝ} (hB0 : 0 < B)
    (hstride : ∀ r : Fin K,
      let S : Finset ℤ := ((Finset.range M).filter fun k => k % K = r.1).image
        (fun k : ℕ => m₀ + (k : ℤ))
      ∫⁻ ω, (∏ m ∈ S, ENNReal.ofReal (stepWeight c (fun j => (w j) ^ K) (X m ω))) ∂P
        ≤ ENNReal.ofReal B ^ S.card) :
    ∫⁻ ω, (∏ k ∈ Finset.range M, ENNReal.ofReal (stepWeight c w (X (m₀ + (k : ℤ)) ω))) ∂P
      ≤ ENNReal.ofReal (B ^ ((M : ℝ) / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let Sk : Fin K → Finset ℕ := fun r => (Finset.range M).filter fun k => k % K = r.1
  let Sz : Fin K → Finset ℤ := fun r => (Sk r).image fun k : ℕ => m₀ + (k : ℤ)
  have hinj : Function.Injective (fun k : ℕ => m₀ + (k : ℤ)) := fun a b h =>
    Int.ofNat.inj (add_left_cancel h)
  have hcard_z : ∀ r : Fin K, (Sz r).card = (Sk r).card := fun r =>
    Finset.card_image_of_injective _ hinj
  let f : Fin K → Ω → ℝ≥0∞ := fun r ω =>
    ∏ m ∈ Sz r, ENNReal.ofReal (stepWeight c (fun j => (w j) ^ K) (X m ω))
  have hpart : ∀ ω, (∏ k ∈ Finset.range M, ENNReal.ofReal (stepWeight c w (X (m₀ + (k : ℤ)) ω)))
      = ∏ r : Fin K, f r ω ^ (K : ℝ)⁻¹ := fun ω => by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) Sk := fun r₁ _ r₂ _ hne =>
      Finset.disjoint_filter.2 fun k _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
    have hunion : (Finset.univ : Finset (Fin K)).biUnion Sk = Finset.range M := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sk, Finset.mem_filter]
      exact ⟨fun ⟨_, h, _⟩ => h, fun hk => ⟨⟨k % K, Nat.mod_lt k hK⟩, hk, rfl⟩⟩
    rw [← hunion, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [f, Sz]
    rw [Finset.prod_image (fun _ _ _ _ h => hinj h),
      ennreal_finset_prod_rpow _ _ (inv_pos.2 hKpos)]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hnn : 0 ≤ stepWeight c w (X (m₀ + (k : ℤ)) ω) := stepWeight_nonneg c hw0 hwm _
    rw [← stepWeight_pow_eq hc w K _, ENNReal.ofReal_pow hnn, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hKpos.ne', ENNReal.rpow_one]
  have hmf : ∀ r : Fin K, AEMeasurable (f r) P := fun r =>
    (Finset.measurable_prod _ fun m _ => ENNReal.measurable_ofReal.comp
      ((measurable_stepWeight c _).comp (hmX m))).aemeasurable
  have hcard_sum : ∑ r : Fin K, (Sk r).card = M := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) Sk := fun r₁ _ r₂ _ hne =>
      Finset.disjoint_filter.2 fun k _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
    have hunion : (Finset.univ : Finset (Fin K)).biUnion Sk = Finset.range M := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sk, Finset.mem_filter]
      exact ⟨fun ⟨_, h, _⟩ => h, fun hk => ⟨⟨k % K, Nat.mod_lt k hK⟩, hk, rfl⟩⟩
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_range]
  simp_rw [hpart]
  calc ∫⁻ ω, ∏ r : Fin K, f r ω ^ (K : ℝ)⁻¹ ∂P
      ≤ ∏ r : Fin K, (∫⁻ ω, f r ω ∂P) ^ (K : ℝ)⁻¹ := lintegral_prod_rpow_inv_le hK f hmf
    _ ≤ ∏ r : Fin K, (ENNReal.ofReal B ^ (Sz r).card) ^ (K : ℝ)⁻¹ :=
        Finset.prod_le_prod fun r _ => ENNReal.rpow_le_rpow (hstride r) (inv_nonneg.2 hKpos.le)
    _ = ∏ r : Fin K, ENNReal.ofReal (B ^ (((Sk r).card : ℝ) / (K : ℝ))) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [hcard_z r, ← ENNReal.ofReal_pow hB0.le, ENNReal.ofReal_rpow_of_pos (pow_pos hB0 _),
          ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, div_eq_mul_inv]
    _ = ENNReal.ofReal (B ^ ((M : ℝ) / (K : ℝ))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.rpow_nonneg hB0.le _,
          ← Real.rpow_sum_of_pos hB0, ← Finset.sum_div, ← Nat.cast_sum, hcard_sum]

end StrideEngine

end Unisono.Solutions.Adaptive
