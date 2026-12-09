/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDisturbanceWindow

/-!
# Per-cell spliced disturbance lower bounds in `StreamingWorld`

Combines `StreamingSplice.Prior.map_spliceLinkAndHost` with the pathwise
disjoint firing windows of `StreamingDisturbanceWindow` to prove the three
per-cell expectation lower bounds for any `Compared` solution `τ`:

* `cell_spliced_host_lower`: sender host pauses (`hostPaused m.sender`),
* `cell_spliced_link_lower`: link FIFO pauses (`linkPaused`) + burst outages
  (`outage`), conditioned on `hostClearSet`,
* `cell_spliced_jitter_lower`: redrawn link jitter (`jitterCount` /
  `jitterLevel`), conditioned on `hostClearSet ∩ linkIdleSet`.

Each bound holds on any measurable set `I : Set (Draw H R)` invariant under
`spliceLinkAndHost` (in particular `interiorOffsets m f ∩ edgeSplits ⁻¹' E`),
and its discrete curve converges monotonically to the exact continuous raw
disturbance curve (`hostDisturbanceRaw`, `linkSlowDisturbanceRaw`,
`jitterDisturbanceRaw`) as `ℓ → 0⁺`, `M * ℓ → ∞`, and `C_cap → ∞`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation backlogM Tame pauseLaw)

variable {H : Type} {R : ℕ}

/-! ## Shifted `expTruncate` identity and universal geometric-survival integral -/

/-- Exact shift identity for `expTruncate`: for `a ≥ 0` and `g` vanishing on `(-∞, 0]`,
`expTruncate lam (fun t => g (t - a)) (L + a) = exp (-lam * a) * expTruncate lam g L`. -/
theorem expTruncate_shift_arg {lam a : ℝ} (_hlam : 0 ≤ lam) (ha : 0 ≤ a)
    {g : ℝ → ℝ≥0∞} (hg0 : ∀ t ≤ 0, g t = 0) (L : ℝ) :
    expTruncate lam (fun t => g (t - a)) (L + a)
      = ENNReal.ofReal (Real.exp (-lam * a)) * expTruncate lam g L := by
  by_cases hL : L ≤ 0
  · unfold expTruncate
    rw [ite_eq_left hL, mul_zero]
    split_ifs with hLa
    · rfl
    · have h1 : g (L + a - a) = 0 := by rw [add_sub_cancel_right]; exact hg0 L hL
      have h2 : ∫⁻ t in Set.Ioo 0 (L + a),
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - a) ∂volume = 0 :=
        setLIntegral_eq_zero measurableSet_Ioo fun t ht => by
          simp only [Pi.zero_apply]
          rw [hg0 (t - a) (by linarith [ht.2]), mul_zero]
      dsimp only
      rw [h1, mul_zero, h2, add_zero]
  · have hLpos : 0 < L := not_le.mp hL
    have hLapos : 0 < L + a := by linarith
    unfold expTruncate
    dsimp only
    rw [ite_eq_right (not_le.mpr hLapos), ite_eq_right hL, add_sub_cancel_right, mul_add (ENNReal.ofReal _)]
    congr 1
    · have harg : -lam * (L + a) = -lam * a + -lam * L := by ring
      rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    · -- Split `Ioo 0 (L + a)` into `Ioo 0 a` (integrand 0) and `Ioo a (L + a)` (shift by `a`).
      have hI1 : ∫⁻ t in Set.Ioo 0 a,
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - a) ∂volume = 0 :=
        setLIntegral_eq_zero measurableSet_Ioo fun t ht => by
          simp only [Pi.zero_apply]
          rw [hg0 (t - a) (by linarith [ht.2]), mul_zero]
      have hI2 : ENNReal.ofReal (Real.exp (-lam * a))
            * ∫⁻ u in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * u)) * g u ∂volume
          = ∫⁻ t in Set.Ioo a (L + a),
              ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - a) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        have hadd := MeasureTheory.lintegral_add_right_eq_self (μ := volume)
          (f := fun t => (Set.Ioo a (L + a)).indicator
            (fun t => ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - a)) t) a
        rw [← hadd]
        refine lintegral_congr fun u => ?_
        by_cases hu : u ∈ Set.Ioo 0 L
        · have hu' : u + a ∈ Set.Ioo a (L + a) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', add_sub_cancel_right, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 2
          rw [show -lam * (u + a) = -lam * a + -lam * u by ring, Real.exp_add]; ring
        · have hu' : u + a ∉ Set.Ioo a (L + a) := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hsub : Set.Ioo 0 a ∪ Set.Ioo a (L + a) ⊆ Set.Ioo 0 (L + a) := by
          rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith, h2⟩
        have hdiff : Set.Ioo 0 (L + a) \ (Set.Ioo 0 a ∪ Set.Ioo a (L + a)) ⊆ {a} := by
          intro t ⟨ht, hnot⟩
          simp only [Set.mem_union, Set.mem_Ioo, not_or] at hnot
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hnot.1 ⟨ht.1, hlt⟩
          · exact hnot.2 ⟨hgt, ht.2⟩
        have hae : (Set.Ioo 0 (L + a) : Set ℝ) =ᵐ[volume] Set.Ioo 0 a ∪ Set.Ioo a (L + a) := by
          rw [MeasureTheory.ae_eq_set]
          exact ⟨measure_mono_null hdiff (by simp),
            measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp)⟩
        rw [setLIntegral_congr hae,
          lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]),
          hI1, zero_add, hI2]

/-- **Universal geometric-survival integral:** any `ℕ`-valued random variable `Z`
supported in `[1, M]` with geometric survival probabilities `exp (-lam * k * ℓ)`
for `1 ≤ k < M` evaluates `∫⁻ ω, g (min L ((Z ω - 1) * ℓ))` to `discreteCellSum`. -/
theorem lintegral_eq_discreteCellSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam ℓ : ℝ} (hlam : 0 ≤ lam) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {Z : Ω → ℕ} (hZm : Measurable Z)
    (hZ1 : ∀ ω, 1 ≤ Z ω) (hZM : ∀ ω, Z ω ≤ M)
    (hsurv : ∀ k ∈ Finset.Ico 1 M,
      P {ω | k < Z ω} = ENNReal.ofReal (Real.exp (-lam * (k : ℝ) * ℓ)))
    (g : ℝ → ℝ≥0∞) (L : ℝ) :
    ∫⁻ ω, g (min L (((Z ω - 1 : ℕ) : ℝ) * ℓ)) ∂P = discreteCellSum lam ℓ M g L := by
  let h : ℕ → ℝ≥0∞ := fun k => g (min L (((k - 1 : ℕ) : ℝ) * ℓ))
  have hpart : ∀ ω, h (Z ω)
      = ∑ k ∈ Finset.Icc 1 M, (Z ⁻¹' {k}).indicator (fun _ => h k) ω := fun ω => by
    have hmem : Z ω ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hZ1 ω, hZM ω⟩
    rw [Finset.sum_eq_single (Z ω)]
    · rw [Set.indicator_of_mem (show ω ∈ Z ⁻¹' {Z ω} from rfl)]
    · intro k _ hne
      exact Set.indicator_of_notMem (show ω ∉ Z ⁻¹' {k} from fun h => hne h.symm) (fun _ => h k)
    · intro hnot; exact absurd hmem hnot
  have heq_fn : (fun ω => g (min L (((Z ω - 1 : ℕ) : ℝ) * ℓ)))
      = fun ω => ∑ k ∈ Finset.Icc 1 M, (Z ⁻¹' {k}).indicator (fun _ => h k) ω :=
    funext hpart
  rw [heq_fn, lintegral_finsetSum _ fun k _ =>
    measurable_const.indicator ((measurableSet_singleton k).preimage hZm)]
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      ∫⁻ ω, (Z ⁻¹' {k}).indicator (fun _ => h k) ω ∂P
        = P {ω | Z ω = k} * h k := fun k _ => by
    rw [lintegral_indicator_const ((measurableSet_singleton k).preimage hZm), mul_comm]
    rfl
  rw [Finset.sum_congr rfl hterm]
  -- Split off `k = M` from `Finset.Icc 1 M = insert M (Finset.Ico 1 M)`.
  have hIcc : Finset.Icc 1 M = insert M (Finset.Ico 1 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]
  unfold discreteCellSum
  -- Compute `P {Z = k}` for `k ∈ Ico 1 M` and `k = M`.
  have hsurv0 : P {ω | 0 < Z ω} = ENNReal.ofReal (Real.exp (-lam * (0 : ℝ) * ℓ)) := by
    have huniv : {ω | 0 < Z ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; have := hZ1 ω; omega
    rw [huniv, measure_univ]; simp
  have hsurv_all : ∀ k, k < M →
      P {ω | k < Z ω} = ENNReal.ofReal (Real.exp (-lam * (k : ℝ) * ℓ)) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simpa using hsurv0
    · exact hsurv k (Finset.mem_Ico.mpr ⟨hpos, hk⟩)
  have hPM : P {ω | Z ω = M} = ENNReal.ofReal (Real.exp (-lam * ((M - 1 : ℕ) : ℝ) * ℓ)) := by
    have heq : {ω | Z ω = M} = {ω | M - 1 < Z ω} := by
      ext ω; simp only [Set.mem_ofPred_eq]; have := hZM ω; omega
    rw [heq, hsurv_all (M - 1) (by omega)]
  have hPk : ∀ k ∈ Finset.Ico 1 M,
      P {ω | Z ω = k} = ENNReal.ofReal (Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ)
        * (1 - Real.exp (-lam * ℓ))) := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkM : k < M := (Finset.mem_Ico.mp hk).2
    have hunion : {ω | k - 1 < Z ω} = {ω | Z ω = k} ∪ {ω | k < Z ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
    have hdisj : Disjoint {ω | Z ω = k} {ω | k < Z ω} :=
      Set.disjoint_left.mpr fun ω h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hm2 : MeasurableSet {ω | k < Z ω} := measurableSet_lt measurable_const hZm
    have hadd : P {ω | k - 1 < Z ω} = P {ω | Z ω = k} + P {ω | k < Z ω} := by
      rw [hunion, measure_union hdisj hm2]
    rw [hsurv_all (k - 1) (by omega), hsurv_all k hkM] at hadd
    have hdiff : Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ))
        + Real.exp (-lam * (k : ℝ) * ℓ)
        = Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ) := by
      have hkcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [hkcast, show -lam * (((k - 1 : ℕ) : ℝ) + 1) * ℓ
            = -lam * ((k - 1 : ℕ) : ℝ) * ℓ + -lam * ℓ by ring, Real.exp_add]
      ring
    have hnn1 : 0 ≤ Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ)) := by
      have h1 : Real.exp (-lam * ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hsum_enn : ENNReal.ofReal (Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ)))
          + ENNReal.ofReal (Real.exp (-lam * (k : ℝ) * ℓ))
        = ENNReal.ofReal (Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ)) := by
      rw [← ENNReal.ofReal_add hnn1 (Real.exp_pos _).le, hdiff]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.symm.trans hsum_enn.symm)
  rw [hPM]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [hPk k hk]

/-! ## Independence helpers for episode increments and independent parts -/

/-- Combining two independent pairs `(X₁, Y₁) ⊥ (X₂, Y₂)` with `X₁ ⊥ Y₁` and
`X₂ ⊥ Y₂` yields `(X₁, X₂) ⊥ (Y₁, Y₂)`. -/
theorem indepFun_prod_of_indepFun {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {Y₁ : Ω → β₁} {X₂ : Ω → α₂} {Y₂ : Ω → β₂}
    (hX₁ : AEMeasurable X₁ P) (hY₁ : AEMeasurable Y₁ P)
    (hX₂ : AEMeasurable X₂ P) (hY₂ : AEMeasurable Y₂ P)
    (h1 : IndepFun X₁ Y₁ P) (h2 : IndepFun X₂ Y₂ P)
    (h12 : IndepFun (fun ω => (X₁ ω, Y₁ ω)) (fun ω => (X₂ ω, Y₂ ω)) P) :
    IndepFun (fun ω => (X₁ ω, X₂ ω)) (fun ω => (Y₁ ω, Y₂ ω)) P := by
  have _ : IsProbabilityMeasure (P.map X₁) := (Measure.isProbabilityMeasure_map_iff hX₁).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y₁) := (Measure.isProbabilityMeasure_map_iff hY₁).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map X₂) := (Measure.isProbabilityMeasure_map_iff hX₂).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y₂) := (Measure.isProbabilityMeasure_map_iff hY₂).mpr inferInstance
  have h12_law : P.map (fun ω => ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω)))
      = ((P.map X₁).prod (P.map Y₁)).prod ((P.map X₂).prod (P.map Y₂)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hY₁) (hX₂.prodMk hY₂)).mp h12,
      (indepFun_iff_map_prod_eq_prod_map_map hX₁ hY₁).mp h1,
      (indepFun_iff_map_prod_eq_prod_map_map hX₂ hY₂).mp h2]
  have hX12_ind : IndepFun X₁ X₂ P := h12.comp measurable_fst measurable_fst
  have hY12_ind : IndepFun Y₁ Y₂ P := h12.comp measurable_snd measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hX₂) (hY₁.prodMk hY₂),
    (indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).mp hX12_ind,
    (indepFun_iff_map_prod_eq_prod_map_map hY₁ hY₂).mp hY12_ind]
  let swap : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswap_m : Measurable swap :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hcomp : (fun ω => ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)))
      = swap ∘ fun ω => ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hswap_m.aemeasurable
    ((hX₁.prodMk hY₁).prodMk (hX₂.prodMk hY₂)), h12_law]
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  set μ₁ := P.map X₁
  set ν₁ := P.map Y₁
  set μ₂ := P.map X₂
  set ν₂ := P.map Y₂
  rw [Measure.map_apply hswap_m (hA.prod hB)]
  have hS : MeasurableSet (swap ⁻¹' (A ×ˢ B)) := hswap_m (hA.prod hB)
  have hind_eq : ∀ (a₁ : α₁) (b₁ : β₁) (a₂ : α₂) (b₂ : β₂),
      (swap ⁻¹' (A ×ˢ B)).indicator (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) ((a₁, b₁), (a₂, b₂))
        = A.indicator (1 : α₁ × α₂ → ℝ≥0∞) (a₁, a₂)
          * B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (b₁, b₂) := fun a₁ b₁ a₂ b₂ => by
    by_cases h1 : (a₁, a₂) ∈ A <;> by_cases h2 : (b₁, b₂) ∈ B
    · have hm : ((a₁, b₁), (a₂, b₂)) ∈ swap ⁻¹' (A ×ˢ B) := ⟨h1, h2⟩
      simp [hm, h1, h2]
    · have hm : ((a₁, b₁), (a₂, b₂)) ∉ swap ⁻¹' (A ×ˢ B) := fun h => h2 h.2
      simp [hm, h1, h2]
    · have hm : ((a₁, b₁), (a₂, b₂)) ∉ swap ⁻¹' (A ×ˢ B) := fun h => h1 h.1
      simp [hm, h1, h2]
    · have hm : ((a₁, b₁), (a₂, b₂)) ∉ swap ⁻¹' (A ×ˢ B) := fun h => h1 h.1
      simp [hm, h1, h2]
  rw [← lintegral_indicator_one hS]
  have hmS : Measurable ((swap ⁻¹' (A ×ˢ B)).indicator (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞)) :=
    (show Measurable (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) from measurable_const).indicator hS
  rw [MeasureTheory.lintegral_prod _ hmS.aemeasurable]
  have hinner : ∀ p₁ : α₁ × β₁,
      ∫⁻ p₂, (swap ⁻¹' (A ×ˢ B)).indicator (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) (p₁, p₂) ∂(μ₂.prod ν₂)
        = (∫⁻ a₂, A.indicator (1 : α₁ × α₂ → ℝ≥0∞) (p₁.1, a₂) ∂μ₂)
          * (∫⁻ b₂, B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (p₁.2, b₂) ∂ν₂) := fun ⟨a₁, b₁⟩ => by
    have hm2 : Measurable fun p₂ : α₂ × β₂ =>
        (swap ⁻¹' (A ×ˢ B)).indicator (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) ((a₁, b₁), p₂) :=
      hmS.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.lintegral_prod _ hm2.aemeasurable]
    have hstep1 : ∀ a₂ : α₂,
        ∫⁻ b₂, (swap ⁻¹' (A ×ˢ B)).indicator (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) ((a₁, b₁), (a₂, b₂)) ∂ν₂
          = A.indicator (1 : α₁ × α₂ → ℝ≥0∞) (a₁, a₂)
            * ∫⁻ b₂, B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (b₁, b₂) ∂ν₂ := fun a₂ => by
      simp_rw [hind_eq a₁ b₁ a₂]
      exact lintegral_const_mul' _ _ (by
        by_cases h : (a₁, a₂) ∈ A <;> simp [h])
    simp_rw [hstep1]
    have hBfin : ∫⁻ b₂, B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (b₁, b₂) ∂ν₂ ≠ ⊤ := by
      have hle : ∫⁻ b₂, B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (b₁, b₂) ∂ν₂ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν₂ :=
        lintegral_mono fun b₂ => by by_cases h : (b₁, b₂) ∈ B <;> simp [h]
      rw [lintegral_const, one_mul, measure_univ] at hle
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    exact lintegral_mul_const' _ _ hBfin
  simp_rw [hinner]
  have hmA : Measurable fun a₁ : α₁ => ∫⁻ a₂, A.indicator (1 : α₁ × α₂ → ℝ≥0∞) (a₁, a₂) ∂μ₂ :=
    ((show Measurable (1 : α₁ × α₂ → ℝ≥0∞) from measurable_const).indicator hA).lintegral_prod_right'
  have hmB : Measurable fun b₁ : β₁ => ∫⁻ b₂, B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (b₁, b₂) ∂ν₂ :=
    ((show Measurable (1 : β₁ × β₂ → ℝ≥0∞) from measurable_const).indicator hB).lintegral_prod_right'
  rw [lintegral_prod_mul hmA.aemeasurable hmB.aemeasurable]
  have hB2_eq : ∫⁻ b₁, ∫⁻ b₂, B.indicator (1 : β₁ × β₂ → ℝ≥0∞) (b₁, b₂) ∂ν₂ ∂ν₁ = (ν₁.prod ν₂) B := by
    have hmB1 : Measurable (B.indicator (1 : β₁ × β₂ → ℝ≥0∞)) :=
      (show Measurable (1 : β₁ × β₂ → ℝ≥0∞) from measurable_const).indicator hB
    rw [← MeasureTheory.lintegral_prod _ hmB1.aemeasurable, lintegral_indicator_one hB]
  have hA2_eq : ∫⁻ a₁, ∫⁻ a₂, A.indicator (1 : α₁ × α₂ → ℝ≥0∞) (a₁, a₂) ∂μ₂ ∂μ₁ = (μ₁.prod μ₂) A := by
    have hmA1 : Measurable (A.indicator (1 : α₁ × α₂ → ℝ≥0∞)) :=
      (show Measurable (1 : α₁ × α₂ → ℝ≥0∞) from measurable_const).indicator hA
    rw [← MeasureTheory.lintegral_prod _ hmA1.aemeasurable, lintegral_indicator_one hA]
  rw [hA2_eq, hB2_eq]

/-- Zero-increment probability for an `IsEpisodePath`. -/
theorem IsEpisodePath.measure_sub_eq_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rate : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hrate : 0 ≤ rate) (hFpos : F (Set.Iic 0) = 0)
    {X : Time → Ω → ℝ} (hX : IsEpisodePath rate F X P) {a b : Time} (hab : a ≤ b) :
    P {ω | X b ω - X a ω = 0} = ENNReal.ofReal (Real.exp (-rate * (b - a))) := by
  have hlaw := hX.law a b hab
  have hpre : {ω | X b ω - X a ω = 0} = (fun ω => X b ω - X a ω) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq, pauseLaw_singleton_zero hFpos,
    Real.coe_toNNReal _ (mul_nonneg hrate (sub_nonneg.mpr hab))]
  congr 2; ring

/-- For any monotone `X`, zero increment across each of the `n` sub-cells
`[t₀ + (k-1)*ℓ, t₀ + k*ℓ]` (`1 ≤ k ≤ n`) is equivalent to `X (t₀ + n*ℓ) - X t₀ = 0`. -/
theorem forall_subcell_nonpos_iff {X : Time → ℝ} (hmono : Monotone X) (t₀ : Time)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    (∀ k ∈ Finset.Ico 1 (n + 1),
        ¬ (0 < X (t₀ + (k : ℝ) * ℓ) - X (t₀ + ((k - 1 : ℕ) : ℝ) * ℓ)))
      ↔ X (t₀ + (n : ℝ) * ℓ) - X t₀ = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      have hprev : X (t₀ + (n : ℝ) * ℓ) - X t₀ = 0 :=
        ih.mp fun k hk => h k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
          Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)
      have hlast := h (n + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      simp only [Nat.add_sub_cancel] at hlast
      have hm := hmono (show t₀ + (n : ℝ) * ℓ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * ℓ by push_cast; linarith)
      linarith
    · intro h k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      have hm1 := hmono (show t₀ ≤ t₀ + ((k - 1 : ℕ) : ℝ) * ℓ by
        have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ.le
        linarith)
      have hm2 := hmono (show t₀ + (k : ℝ) * ℓ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * ℓ by
        have : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hkle
        nlinarith)
      linarith

/-- For an `IsEpisodePath`, cell `j`'s increment is independent of all future
cell increments `(j + 1, ..., j + M - 1)`. -/
theorem IsEpisodePath.indepFun_cell_future {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rate : ℝ} {F : Measure ℝ} {X : Time → Ω → ℝ}
    (hX : IsEpisodePath rate F X P) {ℓ : ℝ} (hℓ : 0 < ℓ) (j M : ℕ) :
    IndepFun (fun ω => cellInc ℓ (fun t => X t ω) j)
      (fun ω (k : Fin M) => cellInc ℓ (fun t => X t ω) (j + (k : ℕ) + 1)) P := by
  let t : Fin (M + 2) → Time := fun i => ((j + (i : ℕ) : ℕ) : ℝ) * ℓ
  have hmono_t : Monotone t := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hab j) hℓ.le
  have hi := hX.increments (M + 1) t hmono_t
  have hdisj : Disjoint ({(0 : Fin (M + 1))} : Set (Fin (M + 1)))
      ({i : Fin (M + 1) | 0 < (i : ℕ)}) := by
    rw [Set.disjoint_singleton_left]; simp
  have hm_inc : ∀ i : Fin (M + 1),
      AEMeasurable (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) P := fun i =>
    (hX.law (t i.castSucc) (t i.succ) (hmono_t (Fin.castSucc_le_succ i))).aemeasurable
  have hind := iIndepFun.indepFun_set₀ hdisj hi hm_inc
  let φ : ((i : ({(0 : Fin (M + 1))} : Set (Fin (M + 1)))) → ℝ) → ℝ :=
    fun v => v ⟨0, rfl⟩
  let ψ : ((i : ({i : Fin (M + 1) | 0 < (i : ℕ)} : Set (Fin (M + 1)))) → ℝ) → (Fin M → ℝ) :=
    fun v k => v ⟨k.succ, Nat.succ_pos _⟩
  have hφ : Measurable φ := measurable_pi_apply (⟨0, rfl⟩ : ({(0 : Fin (M + 1))} : Set (Fin (M + 1))))
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun k =>
    measurable_pi_apply (⟨k.succ, Nat.succ_pos _⟩ : ({i : Fin (M + 1) | 0 < (i : ℕ)} : Set (Fin (M + 1))))
  have hcomp := hind.comp hφ hψ
  refine hcomp.congr (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
  · simp [φ, t, cellInc]
  · funext k; simp only [ψ, Function.comp_apply, t, cellInc, Fin.val_succ, Fin.val_castSucc]
    congr 2

/-! ## Almost-sure tameness of `outage` under `Prior` -/

theorem Prior.ae_outage_tame [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) :
    ∀ᵐ ω ∂P, Tame ((D ω).outage i j) := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  have := f.outageLength_prob i j
  let S_tame : Set (Draw H R) :=
    {d | ∃ B : ℕ, ∀ n : ℕ, d.outage i j 0 - d.outage i j (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)}
  have hSm : MeasurableSet S_tame := by
    have hmO : ∀ t, Measurable fun d : Draw H R => d.outage i j t := fun t =>
      (measurable_pi_apply t).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp measurable_draw_outage))
    have heq : S_tame = ⋃ B : ℕ, ⋂ n : ℕ,
        {d : Draw H R | d.outage i j 0 - d.outage i j (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
      ext d; simp [S_tame]
    rw [heq]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (((hmO 0).sub (hmO (-(n : ℝ)))).sub measurable_const) measurable_const
  rw [ae_iff]
  have hpre : {ω | ¬ Tame ((D ω).outage i j)} = D ⁻¹' S_tameᶜ := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hm hSm.compl,
    hD.map_draw_eq (canonicalDraw_prior m f),
    Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hSm.compl]
  -- On `canonicalDraw`, `outage i j` is `tamePath` of `y (.outage i j)`, which is ALWAYS tame!
  have h_empty : canonicalDraw (H := H) (R := R) f ⁻¹' S_tameᶜ = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, S_tame, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact GenerativeWorld.tamePath_tame (y (.outage i j))
  rw [h_empty, measure_empty]

/-! ## Full measurable null set for `Compared` (including `playsSG`) -/

/-- Extends `exists_measurableNull_of_compared` with measurable playback witnesses
`(S, G)` such that outside a single measurable null set `N`, every regular shaped
draw satisfies `τ.plays = playsSG S G`, `τ.cost = F`, `WithinStep`, and `WithinBudget`. -/
theorem exists_measurableNull_of_compared_full [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
      (F : Draw H R → ℝ≥0∞) (N : Set (Draw H R)),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
      Measurable F ∧ MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
        (world : Ω → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, τ.cost (world ω) lookahead c = F (D ω)) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
        (world : Ω → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, ∀ r k, τ.plays (world ω) lookahead r k = playsSG S G (D ω) r k) ∧
      ∀ (d : Draw H R) (hr : d.Regular f), d.Shaped f → d ∉ N →
        τ.cost (drawWorld m f hex d hr) lookahead c = F d
          ∧ (∀ r k, τ.plays (drawWorld m f hex d hr) lookahead r k = playsSG S G d r k)
          ∧ τ.WithinStep (drawWorld m f hex d hr) lookahead u
          ∧ τ.WithinBudget (drawWorld m f hex d hr) lookahead m.messages m.frames := by
  obtain ⟨F, N₀, hFm, hN₀m, hN₀0, hFeq, hN₀ok⟩ := exists_measurableNull_of_compared hτ hex
  obtain ⟨S, G, hSm, hGm, hPeq⟩ := hτ.playsMeasurable
  have hP := shapedPrior m f
  have hplays_ae : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
      (world : Ω → World H R),
      Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
        ∀ᵐ ω ∂P, ∀ r k, τ.plays (world ω) lookahead r k = playsSG S G (D ω) r k := by
    intro Ω _ P D world hD hB
    have hall : ∀ᵐ ω ∂P, ∀ r k x,
        τ.plays (world ω) lookahead r k = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x :=
      ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => hPeq Ω P D world hD hB r k
    filter_upwards [hall] with ω hω r k
    unfold playsSG
    by_cases hmem : D ω ∈ S r k
    · rw [ite_eq_left hmem]
      exact (hω r k (G r k (D ω))).mpr ⟨hmem, rfl⟩
    · rw [ite_eq_right hmem]
      cases hval : τ.plays (world ω) lookahead r k with
      | none => rfl
      | some x => exact absurd ((hω r k x).mp hval).1 hmem
  have hae_sh := hplays_ae (ShapedDraw m f) (shapedMeasure m f) Subtype.val
    (fun x => drawWorld m f hex x.1 x.2.1) hP (fun x => drawWorld_builds m f hex x.1 x.2.1)
  rw [ae_iff] at hae_sh
  obtain ⟨M₁, hsub₁, hM₁m, hM₁0⟩ := exists_measurable_superset_of_null hae_sh
  rcases MeasurableSpace.measurableSet_comap.mp hM₁m with ⟨N₁, hN₁m, hN₁pre⟩
  refine ⟨S, G, F, N₀ ∪ N₁, hSm, hGm, hFm, hN₀m.union hN₁m, ?_, hFeq, hplays_ae, ?_⟩
  · intro Ω _ P D hD
    have hN₁0 : P (D ⁻¹' N₁) = 0 := by
      have hmap := hD.map_draw_eq hP
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₁m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₁m, hN₁pre]
      exact hM₁0
    exact measure_union_null (hN₀0 Ω P D hD) hN₁0
  · intro d hr hs hdN
    have hd0 : d ∉ N₀ := fun h => hdN (Or.inl h)
    have hd1 : d ∉ N₁ := fun h => hdN (Or.inr h)
    obtain ⟨h1, h2, h3⟩ := hN₀ok d hr hs hd0
    refine ⟨h1, ?_, h2, h3⟩
    by_contra hnot
    have hmem : (⟨d, hr, hs⟩ : ShapedDraw m f) ∈ M₁ := hsub₁ hnot
    rw [← hN₁pre] at hmem
    exact hd1 hmem

/-! ## Measurability of firing windows and per-type firing costs -/

private theorem measurable_cellInc_linkPaused (m : Told H R) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => cellInc ℓ (d.linkPaused m.sender (m.host r)) j := by
  unfold cellInc
  have hm : Measurable fun d : Draw H R => d.linkPaused m.sender (m.host r) :=
    (measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
  exact ((measurable_pi_apply _).comp hm).sub ((measurable_pi_apply _).comp hm)

private theorem measurable_cellInc_outage (m : Told H R) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => cellInc ℓ (d.outage m.sender (m.host r)) j := by
  unfold cellInc
  have hm : Measurable fun d : Draw H R => d.outage m.sender (m.host r) :=
    (measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
  exact ((measurable_pi_apply _).comp hm).sub ((measurable_pi_apply _).comp hm)

private theorem measurable_cellInc_hostPaused (m : Told H R) (ℓ : ℝ) (j : ℕ) :
    Measurable fun d : Draw H R => cellInc ℓ (d.hostPaused m.sender) j := by
  unfold cellInc
  have hm : Measurable fun d : Draw H R => d.hostPaused m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
  exact ((measurable_pi_apply _).comp hm).sub ((measurable_pi_apply _).comp hm)

private theorem measurable_cellInc_jitterCount (m : Told H R) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => cellInc ℓ (d.jitterCount m.sender (m.host r)) j := by
  unfold cellInc
  have hm : Measurable fun d : Draw H R => d.jitterCount m.sender (m.host r) :=
    (measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount)
  exact ((measurable_pi_apply _).comp hm).sub ((measurable_pi_apply _).comp hm)

theorem measurable_firstSlowJumpAfter (m : Told H R) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => firstSlowJumpAfter m ℓ M r d j := by
  unfold firstSlowJumpAfter
  refine measurable_firstJumpOffset M fun k => ?_
  exact (measurableSet_lt measurable_const (measurable_cellInc_linkPaused m ℓ r (j + k))).union
    ((measurableSet_lt measurable_const (measurable_cellInc_outage m ℓ r (j + k))).union
      (measurableSet_lt measurable_const (measurable_cellInc_hostPaused m ℓ (j + k))))

theorem measurable_firstLinkSlowJumpAfter (m : Told H R) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => firstLinkSlowJumpAfter m ℓ M r d j := by
  unfold firstLinkSlowJumpAfter
  refine measurable_firstJumpOffset M fun k => ?_
  exact (measurableSet_lt measurable_const (measurable_cellInc_linkPaused m ℓ r (j + k))).union
    (measurableSet_lt measurable_const (measurable_cellInc_outage m ℓ r (j + k)))

theorem measurable_firstLinkAllJumpAfter (m : Told H R) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => firstLinkAllJumpAfter m ℓ M r d j := by
  unfold firstLinkAllJumpAfter
  refine measurable_firstJumpOffset M fun k => ?_
  exact (measurableSet_lt measurable_const (measurable_cellInc_linkPaused m ℓ r (j + k))).union
    ((measurableSet_lt measurable_const (measurable_cellInc_outage m ℓ r (j + k))).union
      (measurableSet_lt measurable_const (measurable_cellInc_jitterCount m ℓ r (j + k))))

theorem measurable_firstHostJumpAfterRtt (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ)
    (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => firstHostJumpAfterRtt m f ℓ M r d j := by
  unfold firstHostJumpAfterRtt
  split_ifs
  · exact measurable_const
  · have hm : Measurable fun d : Draw H R => d.hostPaused m.sender :=
      (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
    refine measurable_firstJumpOffset M fun k => ?_
    exact measurableSet_lt measurable_const
      (((measurable_pi_apply _).comp hm).sub ((measurable_pi_apply _).comp hm))

theorem measurableSet_fireKindOf_eq (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ)
    (k : Option FireKind) :
    MeasurableSet {d : Draw H R | fireKindOf m f ℓ r d j = k} := by
  classical
  set s := m.sender
  set h := m.host r
  set θ := (j : ℝ) * ℓ
  let pA : Set (Draw H R) := {d | 0 < f.hostPauseRate s ∧ cellInc ℓ (d.linkPaused s h) j = 0
    ∧ cellInc ℓ (d.outage s h) j = 0 ∧ 0 < cellInc ℓ (d.hostPaused s) j}
  let pB : Set (Draw H R) := {d | d ∈ hostClearSet m f r θ
    ∧ 0 < cellInc ℓ (d.linkPaused s h) j ∧ cellInc ℓ (d.outage s h) j = 0}
  let pC : Set (Draw H R) := {d | d ∈ hostClearSet m f r θ
    ∧ cellInc ℓ (d.linkPaused s h) j = 0 ∧ 0 < cellInc ℓ (d.outage s h) j}
  let pD : Set (Draw H R) := {d | d ∈ hostClearSet m f r θ ∧ d ∈ linkIdleSet m r θ
    ∧ cellInc ℓ (d.linkPaused s h) j = 0 ∧ cellInc ℓ (d.outage s h) j = 0
    ∧ cellInc ℓ (d.jitterCount s h) j = 1}
  have hmP := measurable_cellInc_linkPaused m ℓ r j
  have hmO := measurable_cellInc_outage m ℓ r j
  have hmH := measurable_cellInc_hostPaused m ℓ j
  have hmJ := measurable_cellInc_jitterCount m ℓ r j
  have hA : MeasurableSet pA :=
    (MeasurableSet.const _).inter (((measurableSet_singleton 0).preimage hmP).inter
      (((measurableSet_singleton 0).preimage hmO).inter (measurableSet_lt measurable_const hmH)))
  have hB : MeasurableSet pB :=
    (measurableSet_hostClearSet m f r θ).inter
      ((measurableSet_lt measurable_const hmP).inter ((measurableSet_singleton 0).preimage hmO))
  have hC : MeasurableSet pC :=
    (measurableSet_hostClearSet m f r θ).inter
      (((measurableSet_singleton 0).preimage hmP).inter (measurableSet_lt measurable_const hmO))
  have hD : MeasurableSet pD :=
    (measurableSet_hostClearSet m f r θ).inter ((measurableSet_linkIdleSet m r θ).inter
      (((measurableSet_singleton 0).preimage hmP).inter
        (((measurableSet_singleton 0).preimage hmO).inter ((measurableSet_singleton 1).preimage hmJ))))
  have hfk : ∀ d : Draw H R,
      fireKindOf m f ℓ r d j =
        if d ∈ pA then some .hostPause
        else if d ∈ pB then some .linkPause
        else if d ∈ pC then some .outage
        else if d ∈ pD then some .jitter
        else none := fun d => by
    unfold fireKindOf
    rfl
  cases k with
  | none =>
    have heq : {d | fireKindOf m f ℓ r d j = none} = pAᶜ ∩ pBᶜ ∩ pCᶜ ∩ pDᶜ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hfk]
      by_cases h1 : d ∈ pA
      · simp [h1]
      · by_cases h2 : d ∈ pB
        · simp [h1, h2]
        · by_cases h3 : d ∈ pC
          · simp [h1, h2, h3]
          · by_cases h4 : d ∈ pD <;> simp [h1, h2, h3, h4]
    rw [heq]; exact ((hA.compl.inter hB.compl).inter hC.compl).inter hD.compl
  | some fk =>
    cases fk with
    | hostPause =>
      have heq : {d | fireKindOf m f ℓ r d j = some .hostPause} = pA := by
        ext d; simp only [Set.mem_ofPred_eq, hfk]
        by_cases h1 : d ∈ pA
        · simp [h1]
        · by_cases h2 : d ∈ pB
          · simp [h1, h2]
          · by_cases h3 : d ∈ pC
            · simp [h1, h2, h3]
            · by_cases h4 : d ∈ pD <;> simp [h1, h2, h3, h4]
      rw [heq]; exact hA
    | linkPause =>
      have heq : {d | fireKindOf m f ℓ r d j = some .linkPause} = pAᶜ ∩ pB := by
        ext d; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hfk]
        by_cases h1 : d ∈ pA
        · simp [h1]
        · by_cases h2 : d ∈ pB
          · simp [h1, h2]
          · by_cases h3 : d ∈ pC
            · simp [h1, h2, h3]
            · by_cases h4 : d ∈ pD <;> simp [h1, h2, h3, h4]
      rw [heq]; exact hA.compl.inter hB
    | outage =>
      have heq : {d | fireKindOf m f ℓ r d j = some .outage} = pAᶜ ∩ pBᶜ ∩ pC := by
        ext d; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hfk]
        by_cases h1 : d ∈ pA
        · simp [h1]
        · by_cases h2 : d ∈ pB
          · simp [h1, h2]
          · by_cases h3 : d ∈ pC
            · simp [h1, h2, h3]
            · by_cases h4 : d ∈ pD <;> simp [h1, h2, h3, h4]
      rw [heq]; exact (hA.compl.inter hB.compl).inter hC
    | jitter =>
      have heq : {d | fireKindOf m f ℓ r d j = some .jitter} = pAᶜ ∩ pBᶜ ∩ pCᶜ ∩ pD := by
        ext d; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hfk]
        by_cases h1 : d ∈ pA
        · simp [h1]
        · by_cases h2 : d ∈ pB
          · simp [h1, h2]
          · by_cases h3 : d ∈ pC
            · simp [h1, h2, h3]
            · by_cases h4 : d ∈ pD <;> simp [h1, h2, h3, h4]
      rw [heq]; exact ((hA.compl.inter hB.compl).inter hC.compl).inter hD

theorem measurable_fireCutTime (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => fireCutTime m f ℓ r d j := by
  have heq : (fun d : Draw H R => fireCutTime m f ℓ r d j)
      = fun d => if fireKindOf m f ℓ r d j = some .hostPause then (j : ℝ) * ℓ
          else (j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) := by
    funext d; unfold fireCutTime; dsimp only
    cases fireKindOf m f ℓ r d j with
    | none => simp
    | some fk => cases fk <;> simp
  rw [heq]
  have hsp : Measurable fun d : Draw H R =>
      (j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    measurable_const.add (((measurable_pi_apply (m.host r)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul measurable_const)
  exact Measurable.ite (measurableSet_fireKindOf_eq m f ℓ r j (some .hostPause))
    measurable_const hsp

theorem measurable_fireAvailLen (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => fireAvailLen m f ℓ M r d j := by
  set s := m.sender
  set h := m.host r
  set sep := if f.hostPauseRate s = 0 then (0 : ℝ) else f.roundTrip s h
  let fH : Draw H R → ℝ := fun d =>
    min (cellInc ℓ (d.hostPaused s) j) (((firstSlowJumpAfter m ℓ M r d j - 1 : ℕ) : ℝ) * ℓ - sep)
  let fP : Draw H R → ℝ := fun d =>
    min (cellInc ℓ (d.linkPaused s h) j)
      (((min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) * ℓ - ℓ)
  let fO : Draw H R → ℝ := fun d =>
    min (cellInc ℓ (d.outage s h) j)
      (((min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) * ℓ - ℓ)
  let fJ : Draw H R → ℝ := fun d =>
    min (d.jitterLevel s h ⌊d.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ)⌋)
      (((min (firstLinkAllJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) * ℓ - ℓ)
  have heq : (fun d : Draw H R => fireAvailLen m f ℓ M r d j)
      = fun d =>
          if fireKindOf m f ℓ r d j = some .hostPause then fH d
          else if fireKindOf m f ℓ r d j = some .linkPause then fP d
          else if fireKindOf m f ℓ r d j = some .outage then fO d
          else if fireKindOf m f ℓ r d j = some .jitter then fJ d
          else 0 := by
    funext d; unfold fireAvailLen; dsimp only
    cases fireKindOf m f ℓ r d j with
    | none => simp
    | some fk => cases fk <;> simp [fH, fP, fO, fJ, s, h, sep]
  rw [heq]
  have hmH_len : Measurable fH := (measurable_cellInc_hostPaused m ℓ j).min
    ((((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_firstSlowJumpAfter m ℓ M r j).sub measurable_const)).mul
      measurable_const).sub measurable_const)
  have hmLS : Measurable fun d : Draw H R =>
      (((min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) * ℓ - ℓ) :=
    (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (((measurable_firstLinkSlowJumpAfter m ℓ M r j).min
      (measurable_firstHostJumpAfterRtt m f ℓ M r j)).sub measurable_const)).mul
      measurable_const).sub measurable_const
  have hmP_len : Measurable fP := (measurable_cellInc_linkPaused m ℓ r j).min hmLS
  have hmO_len : Measurable fO := (measurable_cellInc_outage m ℓ r j).min hmLS
  have hmJ_val : Measurable fun d : Draw H R =>
      d.jitterLevel s h ⌊d.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ)⌋ := by
    have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
      measurable_from_prod_countable_left fun z => measurable_pi_apply z
    exact heval.comp
      (((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_jitterLevel)).prodMk
        (Int.measurable_floor.comp ((measurable_pi_apply _).comp
          ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_jitterCount)))))
  have hmLA : Measurable fun d : Draw H R =>
      (((min (firstLinkAllJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) * ℓ - ℓ) :=
    (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (((measurable_firstLinkAllJumpAfter m ℓ M r j).min
      (measurable_firstHostJumpAfterRtt m f ℓ M r j)).sub measurable_const)).mul
      measurable_const).sub measurable_const
  have hmJ_len : Measurable fJ := hmJ_val.min hmLA
  exact Measurable.ite (measurableSet_fireKindOf_eq m f ℓ r j (some .hostPause)) hmH_len
    (Measurable.ite (measurableSet_fireKindOf_eq m f ℓ r j (some .linkPause)) hmP_len
      (Measurable.ite (measurableSet_fireKindOf_eq m f ℓ r j (some .outage)) hmO_len
        (Measurable.ite (measurableSet_fireKindOf_eq m f ℓ r j (some .jitter)) hmJ_len measurable_const)))

theorem measurable_fireEndTime (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => fireEndTime m f ℓ M r d j := by
  unfold fireEndTime
  exact ((measurable_const.add (((measurable_pi_apply (m.host r)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul measurable_const)).add
    (measurable_fireAvailLen m f ℓ M r j)).sub measurable_const

theorem measurable_fireStartSample (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => fireStartSample m f ℓ r d j :=
  measurable_outSampleFromM f r (measurable_fireCutTime m f ℓ r j)

theorem measurable_fireEndSample (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => fireEndSample m f ℓ M r d j :=
  (measurable_outSampleAfterM f r (measurable_fireEndTime m f ℓ M r j)).sub measurable_const

private theorem measurable_eval_countable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {f : α → β → γ} (hf : ∀ b, Measurable fun a => f a b)
    {k : α → β} (hk : Measurable k) :
    Measurable fun a => f a (k a) := by
  intro s hs
  have heq : (fun a => f a (k a)) ⁻¹' s = ⋃ b : β, (k ⁻¹' {b}) ∩ ((fun a => f a b) ⁻¹' s) := by
    ext a; simp
  rw [heq]
  exact MeasurableSet.iUnion fun b => (hk (measurableSet_singleton b)).inter (hf b hs)

theorem measurableSet_fireNonempty (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R) (j : ℕ) :
    MeasurableSet {d : Draw H R | fireNonempty m f ℓ M r d j} := by
  have heq : {d : Draw H R | fireNonempty m f ℓ M r d j}
      = ({d | fireKindOf m f ℓ r d j = none}ᶜ
        ∩ {d | 1 ≤ fireStartSample m f ℓ r d j})
        ∩ {d | d.outAtM f r (fireStartSample m f ℓ r d j) ≤ fireEndTime m f ℓ M r d j} := by
    ext d
    change fireNonempty m f ℓ M r d j ↔ _
    unfold fireNonempty
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Option.isSome_iff_ne_none,
      and_assoc]
  rw [heq]
  have hout_m : Measurable fun d : Draw H R => d.outAtM f r (fireStartSample m f ℓ r d j) :=
    measurable_eval_countable (fun k => measurable_outAtM f r k) (measurable_fireStartSample m f ℓ r j)
  exact ((measurableSet_fireKindOf_eq m f ℓ r j none).compl.inter
    (measurableSet_le measurable_const (measurable_fireStartSample m f ℓ r j))).inter
    (measurableSet_le hout_m (measurable_fireEndTime m f ℓ M r j))

/-- Measurable firing-window cost evaluated on `playsSG S G d r`. -/
def fireWindowCostSG (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (j : ℕ) : ℝ≥0∞ := by
  classical
  exact @cellWindowCost wM wD (playsSG S G d r)
    (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
    (fireNonempty m f ℓ M r d j) (Classical.propDecidable _)

/-- Firing-window cost restricted to a single disturbance kind `fk`. -/
def fireKindCostSG (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (fk : FireKind) (d : Draw H R) (j : ℕ) : ℝ≥0∞ :=
  if fireKindOf m f ℓ r d j = some fk then fireWindowCostSG m f ℓ M r wM wD S G d j else 0

theorem fireWindowCostSG_eq_sum (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (j : ℕ) :
    fireWindowCostSG m f ℓ M r wM wD S G d j
      = fireKindCostSG m f ℓ M r wM wD S G .hostPause d j
        + fireKindCostSG m f ℓ M r wM wD S G .linkPause d j
        + fireKindCostSG m f ℓ M r wM wD S G .outage d j
        + fireKindCostSG m f ℓ M r wM wD S G .jitter d j := by
  unfold fireKindCostSG
  cases hk : fireKindOf m f ℓ r d j with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    unfold fireWindowCostSG cellWindowCost
    refine ite_eq_right fun hne => ?_
    have := hne.1
    rw [hk] at this
    exact absurd this (by decide)
  | some fk =>
    cases fk <;> simp

private theorem measurableSet_playsContinuously_SG {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ} (hS : ∀ r k, MeasurableSet (S r k))
    (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    MeasurableSet {d : Draw H R | PlaysContinuously (playsSG S G d r) k} := by
  have heq : {d : Draw H R | PlaysContinuously (playsSG S G d r) k}
      = S r k ∩ S r (k + 1) ∩ {d | G r k d < G r (k + 1) d}
        ∩ {d | G r (k + 1) d < G r k d + 2} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, PlaysContinuously, playsSG]
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2⟩
      have hSk : d ∈ S r k := by by_contra h; simp [h] at hx
      have hSk1 : d ∈ S r (k + 1) := by by_contra h; simp [h] at hy
      have hxG : G r k d = x := by simpa [hSk] using hx
      have hyG : G r (k + 1) d = y := by simpa [hSk1] using hy
      exact ⟨⟨⟨hSk, hSk1⟩, hxG.symm ▸ hyG.symm ▸ h1⟩, hxG.symm ▸ hyG.symm ▸ h2⟩
    · rintro ⟨⟨⟨hSk, hSk1⟩, h1⟩, h2⟩
      exact ⟨G r k d, G r (k + 1) d, by simp [hSk], by simp [hSk1], h1, h2⟩
  rw [heq]
  exact (((hS r k).inter (hS r (k + 1))).inter (measurableSet_lt (hG r k) (hG r (k + 1)))).inter
    (measurableSet_lt (hG r (k + 1)) ((hG r k).add measurable_const))

theorem measurable_missedAt_SG_pub {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ} (hS : ∀ r k, MeasurableSet (S r k))
    (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun d : Draw H R => (missedAt (playsSG S G d r) k : ℝ≥0∞) := by
  classical
  let lastSet : ℕ → Set (Draw H R) := fun j => S r j ∩ ⋂ i ∈ Finset.Ioo j k, (S r i)ᶜ
  have hlast : ∀ j, MeasurableSet (lastSet j) := fun j =>
    (hS r j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hS r i).compl)
  let missWith : ℕ → Draw H R → ℝ≥0∞ := fun j d =>
    ((((⌊G r k d - G r j d - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat
      + ⌊1 - (G r k d - G r j d)⌋.toNat : ℕ) : ℝ≥0∞))
  have hmissWith : ∀ j, Measurable (missWith j) := fun j => by
    have hdiff : Measurable fun d => G r k d - G r j d := (hG r k).sub (hG r j)
    have h1 : Measurable fun d => (⌊G r k d - G r j d - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        ((Int.measurable_floor.comp (hdiff.sub measurable_const)).sub measurable_const)
    have h2 : Measurable fun d => ⌊1 - (G r k d - G r j d)⌋.toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (Int.measurable_floor.comp (measurable_const.sub hdiff))
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (h1.add h2)
  have heq : (fun d : Draw H R => (missedAt (playsSG S G d r) k : ℝ≥0∞))
      = fun d => if d ∈ S r k then
          ∑ j ∈ Finset.range k, if d ∈ lastSet j then missWith j d else 0
        else 1 := by
    funext d
    unfold missedAt
    by_cases hSk : d ∈ S r k
    · rw [ite_eq_left hSk]
      have hpk : playsSG S G d r k = some (G r k d) := by simp [playsSG, hSk]
      rw [hpk]; dsimp only
      by_cases hex : ∃ j < k, (playsSG S G d r j).isSome
      · rw [ite_eq_left hex]
        set j₀ := Nat.findGreatest (fun j => (playsSG S G d r j).isSome) (k - 1)
        obtain ⟨j₁, hj₁lt, hj₁s⟩ := hex
        have hj₀_le : j₀ ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hj₀_lt : j₀ < k := by omega
        have hj₀_some : (playsSG S G d r j₀).isSome :=
          Nat.findGreatest_spec (P := fun j => (playsSG S G d r j).isSome)
            (m := j₁) (by omega) hj₁s
        have hSj₀ : d ∈ S r j₀ := by by_contra h; simp [playsSG, h] at hj₀_some
        have hpj₀ : playsSG S G d r j₀ = some (G r j₀ d) := by simp [playsSG, hSj₀]
        have hmem₀ : d ∈ lastSet j₀ := by
          refine ⟨hSj₀, Set.mem_iInter₂.mpr fun i hi => ?_⟩
          rw [Finset.mem_Ioo] at hi
          intro hSi
          have his : (playsSG S G d r i).isSome := by simp [playsSG, hSi]
          have hle := Nat.le_findGreatest (P := fun j => (playsSG S G d r j).isSome)
            (n := k - 1) (by omega) his
          omega
        have huniq : ∀ j ∈ Finset.range k, d ∈ lastSet j → j = j₀ := by
          intro j hj hlj
          rw [Finset.mem_range] at hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Set.mem_iInter₂.mp hlj.2 j₀ (Finset.mem_Ioo.mpr ⟨hlt, hj₀_lt⟩) hSj₀
          · have hjs : (playsSG S G d r j).isSome := by simp [playsSG, hlj.1]
            have hle := Nat.le_findGreatest (P := fun i => (playsSG S G d r i).isSome)
              (n := k - 1) (by omega) hjs
            omega
        rw [hpj₀, Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
        · intro j hj hne; rw [ite_eq_right (fun h => hne (huniq j hj h))]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      · rw [ite_eq_right hex, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hlj => ?_
        exact hex ⟨j, Finset.mem_range.mp hj, by simp [playsSG, hlj.1]⟩
    · rw [ite_eq_right hSk]
      have hpk : playsSG S G d r k = none := by simp [playsSG, hSk]
      rw [hpk]; simp
  rw [heq]
  exact Measurable.ite (hS r k)
    (Finset.measurable_sum _ fun j _ => Measurable.ite (hlast j) (hmissWith j) measurable_const)
    measurable_const

theorem measurable_discontinuityAt_SG_pub {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ} (hS : ∀ r k, MeasurableSet (S r k))
    (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun d : Draw H R => (discontinuityAt (playsSG S G d r) k : ℝ≥0∞) := by
  classical
  have hset : MeasurableSet (S r k ∩ {d | PlaysContinuously (playsSG S G d r) k}ᶜ) :=
    (hS r k).inter (measurableSet_playsContinuously_SG hS hG r k).compl
  have heq : (fun d : Draw H R => (discontinuityAt (playsSG S G d r) k : ℝ≥0∞))
      = fun d => if d ∈ S r k ∩ {d | PlaysContinuously (playsSG S G d r) k}ᶜ then 1 else 0 := by
    funext d
    unfold discontinuityAt
    by_cases h1 : d ∈ S r k
    · by_cases h2 : PlaysContinuously (playsSG S G d r) k <;> simp [playsSG, h1, h2]
    · simp [playsSG, h1]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

theorem measurable_fireWindowCostSG (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (wM wD : ℝ) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (j : ℕ) :
    Measurable fun d : Draw H R => fireWindowCostSG m f ℓ M r wM wD S G d j := by
  classical
  unfold fireWindowCostSG cellWindowCost
  have hsumM : Measurable fun d : Draw H R =>
      ∑ k ∈ Finset.Ico (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j + 1),
        (missedAt (playsSG S G d r) k : ℝ≥0∞) :=
    measurable_eval_countable
      (f := fun (d : Draw H R) (ab : ℕ × ℕ) =>
        ∑ k ∈ Finset.Ico ab.1 (ab.2 + 1), (missedAt (playsSG S G d r) k : ℝ≥0∞))
      (fun ⟨a, b⟩ => Finset.measurable_sum (Finset.Ico a (b + 1)) fun k _ =>
        measurable_missedAt_SG_pub hS hG r k)
      ((measurable_fireStartSample m f ℓ r j).prodMk (measurable_fireEndSample m f ℓ M r j))
  have hsumD : Measurable fun d : Draw H R =>
      ∑ k ∈ Finset.Ico (fireStartSample m f ℓ r d j - 1) (fireEndSample m f ℓ M r d j),
        (discontinuityAt (playsSG S G d r) k : ℝ≥0∞) :=
    measurable_eval_countable
      (f := fun (d : Draw H R) (ab : ℕ × ℕ) =>
        ∑ k ∈ Finset.Ico (ab.1 - 1) ab.2, (discontinuityAt (playsSG S G d r) k : ℝ≥0∞))
      (fun ⟨a, b⟩ => Finset.measurable_sum (Finset.Ico (a - 1) b) fun k _ =>
        measurable_discontinuityAt_SG_pub hS hG r k)
      ((measurable_fireStartSample m f ℓ r j).prodMk (measurable_fireEndSample m f ℓ M r j))
  exact Measurable.ite (measurableSet_fireNonempty m f ℓ M r j)
    ((measurable_const.mul hsumM).add (measurable_const.mul hsumD)) measurable_const

theorem measurable_fireKindCostSG (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (wM wD : ℝ) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k))
    (fk : FireKind) (j : ℕ) :
    Measurable fun d : Draw H R => fireKindCostSG m f ℓ M r wM wD S G fk d j :=
  Measurable.ite (measurableSet_fireKindOf_eq m f ℓ r j (some fk))
    (measurable_fireWindowCostSG m f ℓ M r wM wD hS hG j) measurable_const

/-! ## Discrete minorant curves and their exact continuous limits -/

theorem discreteCellSum_mono_L {lam ℓ : ℝ} {M : ℕ} {g : ℝ → ℝ≥0∞} (hg : Monotone g)
    {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    discreteCellSum lam ℓ M g L₁ ≤ discreteCellSum lam ℓ M g L₂ := by
  unfold discreteCellSum
  refine add_le_add
    (Finset.sum_le_sum fun k _ => mul_le_mul_right (hg (min_le_min hL le_rfl)) _)
    (mul_le_mul_right (hg (min_le_min hL le_rfl)) _)

theorem exp_mul_expTruncate_min_le_discreteCellSum {lam ℓ : ℝ} (hlam : 0 ≤ lam) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {g : ℝ → ℝ≥0∞} (hg : Monotone g) (hg0 : ∀ t ≤ 0, g t = 0) (L : ℝ) :
    ENNReal.ofReal (Real.exp (-lam * ℓ))
        * expTruncate lam g (min L (((M - 1 : ℕ) : ℝ) * ℓ) - ℓ)
      ≤ discreteCellSum lam ℓ M g L :=
  (exp_mul_expTruncate_le_discreteCellSum hlam hℓ hM hg hg0 (min_le_right _ _)).trans
    (discreteCellSum_mono_L hg (min_le_left _ _))

/-- Discrete minorant curve for sender host pauses (`hostDisturbanceRaw`). -/
def hostCurveDisc [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u C_cap ℓ : ℝ)
    (M : ℕ) (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let lamS := slowRate m f r
    let sep := if f.hostPauseRate m.sender = 0 then 0 else f.roundTrip m.sender (m.host r)
    let R_M := ((M - 1 : ℕ) : ℝ) * ℓ
    ENNReal.ofReal (f.hostPauseRate m.sender * Real.exp (-lamS * sep) * Real.exp (-2 * lamS * ℓ))
      * ∫⁻ L, expTruncate lamS
          (eventStallCap m wM wD u C_cap B (hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ))
          (min (L - ℓ) (R_M - sep - ℓ))
        ∂(f.hostPauseLength m.sender)

/-- Discrete minorant curve for link pauses + burst outages (`linkSlowDisturbanceRaw`). -/
def linkSlowCurveDisc [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u C_cap ℓ : ℝ)
    (M : ℕ) (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let lamS := slowRate m f r
    let R_M := ((M - 1 : ℕ) : ℝ) * ℓ
    ENNReal.ofReal (f.linkPauseRate m.sender (m.host r) * Real.exp (-3 * lamS * ℓ))
      * ∫⁻ L, expTruncate lamS
          (eventStallCap m wM wD u C_cap B (Real.exp m.clockTolerance * ℓ))
          (min (L - ℓ) (R_M - 2 * ℓ))
        ∂(f.linkPauseLength m.sender (m.host r))
    + ENNReal.ofReal (f.outageRate m.sender (m.host r) * Real.exp (-3 * lamS * ℓ))
      * ∫⁻ L, expTruncate lamS
          (eventStallCap m wM wD u C_cap B (Real.exp m.clockTolerance * ℓ))
          (min (L - ℓ) (R_M - 2 * ℓ))
        ∂(f.outageLength m.sender (m.host r))

/-- Discrete minorant curve for redrawn link jitter (`jitterDisturbanceRaw`). -/
def jitterCurveDisc [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u C_cap ℓ : ℝ)
    (M : ℕ) (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let lamA := allRate m f r
    let R_M := ((M - 1 : ℕ) : ℝ) * ℓ
    ENNReal.ofReal (f.jitterRate m.sender (m.host r) * Real.exp (-3 * lamA * ℓ))
      * ∫⁻ J, expTruncate lamA
          (eventStallCap m wM wD u C_cap B (Real.exp m.clockTolerance * ℓ))
          (min (J - ℓ) (R_M - 2 * ℓ))
        ∂(f.jitterLaw m.sender (m.host r))

private theorem eventStallCap_antitone_B (m : Told H R) {wM wD u C_cap off L : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    eventStallCap m wM wD u C_cap B₂ off L ≤ eventStallCap m wM wD u C_cap B₁ off L := by
  unfold eventStallCap eventStall
  refine min_le_min le_rfl (ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1 ?_))
  unfold eventExcess
  have h1 : Real.exp m.clockTolerance * B₁ ≤ Real.exp m.clockTolerance * B₂ :=
    mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
  nlinarith [m.rate_pos]

private theorem expTruncate_antitone_g {lam : ℝ} {g₁ g₂ : ℝ → ℝ≥0∞}
    (hg : ∀ t, g₁ t ≤ g₂ t) (L : ℝ) :
    expTruncate lam g₁ L ≤ expTruncate lam g₂ L := by
  unfold expTruncate
  split_ifs
  · exact le_rfl
  · exact add_le_add (mul_le_mul_right (hg L) _)
      (setLIntegral_mono' measurableSet_Ioo fun t _ => mul_le_mul_right (hg t) _)

private theorem expTruncate_mono_L {lam : ℝ} (hlam : 0 ≤ lam) {g : ℝ → ℝ≥0∞}
    (hg : Monotone g) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    expTruncate lam g L₁ ≤ expTruncate lam g L₂ := by
  by_cases h1 : L₁ ≤ 0
  · unfold expTruncate; rw [ite_eq_left h1]; exact zero_le
  · have h1pos : 0 < L₁ := not_le.mp h1
    have h2pos : 0 < L₂ := lt_of_lt_of_le h1pos hL
    unfold expTruncate
    rw [ite_eq_right h1, ite_eq_right (not_le.mpr h2pos)]
    have hsplit : ∫⁻ t in Set.Ioo 0 L₂, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume
        = (∫⁻ t in Set.Ioo 0 L₁, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume)
          + ∫⁻ t in Set.Ioo L₁ L₂, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume := by
      have hsub : Set.Ioo 0 L₁ ∪ Set.Ioo L₁ L₂ ⊆ Set.Ioo 0 L₂ := by
        rintro t (⟨a, b⟩ | ⟨a, b⟩)
        · exact ⟨a, lt_of_lt_of_le b hL⟩
        · exact ⟨lt_trans h1pos a, b⟩
      have hdiff : Set.Ioo 0 L₂ \ (Set.Ioo 0 L₁ ∪ Set.Ioo L₁ L₂) ⊆ {L₁} := by
        intro t ⟨ht, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, not_or] at hnot
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot.1 ⟨ht.1, hlt⟩
        · exact hnot.2 ⟨hgt, ht.2⟩
      have hae : (Set.Ioo 0 L₂ : Set ℝ) =ᵐ[volume] Set.Ioo 0 L₁ ∪ Set.Ioo L₁ L₂ := by
        rw [MeasureTheory.ae_eq_set]
        exact ⟨measure_mono_null hdiff (by simp),
          measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp)⟩
      rw [setLIntegral_congr hae,
        lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun t a b => by linarith [a.2, b.1])]
    rw [hsplit]
    have hmid : ENNReal.ofReal (Real.exp (-lam * L₁) - Real.exp (-lam * L₂)) * g L₁
        ≤ ∫⁻ t in Set.Ioo L₁ L₂, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume := by
      rw [← lintegral_exp_density_Ioo hlam hL, ← lintegral_mul_const _ (by fun_prop)]
      exact setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_right (hg ht.1.le) _
    have hadd_exp : ENNReal.ofReal (Real.exp (-lam * L₁))
        = ENNReal.ofReal (Real.exp (-lam * L₂))
          + ENNReal.ofReal (Real.exp (-lam * L₁) - Real.exp (-lam * L₂)) := by
      have hd : 0 ≤ Real.exp (-lam * L₁) - Real.exp (-lam * L₂) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le hd]
      congr 1; ring
    have htail : ENNReal.ofReal (Real.exp (-lam * L₁)) * g L₁
        ≤ ENNReal.ofReal (Real.exp (-lam * L₂)) * g L₂
          + ∫⁻ t in Set.Ioo L₁ L₂, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume := by
      rw [hadd_exp, add_mul]
      exact add_le_add (mul_le_mul_right (hg hL) _) hmid
    calc ENNReal.ofReal (Real.exp (-lam * L₁)) * g L₁
          + ∫⁻ t in Set.Ioo 0 L₁, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume
        ≤ (ENNReal.ofReal (Real.exp (-lam * L₂)) * g L₂
            + ∫⁻ t in Set.Ioo L₁ L₂, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume)
          + ∫⁻ t in Set.Ioo 0 L₁, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume :=
            add_le_add_left htail _
      _ = ENNReal.ofReal (Real.exp (-lam * L₂)) * g L₂
          + ((∫⁻ t in Set.Ioo 0 L₁, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume)
            + ∫⁻ t in Set.Ioo L₁ L₂, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume) := by
            ac_rfl

theorem hostCurveDisc_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap ℓ : ℝ) (M : ℕ) (r : Fin R) :
    Antitone (hostCurveDisc m f wM wD u C_cap ℓ M r) := fun B₁ B₂ hB => by
  unfold hostCurveDisc
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    exact mul_le_mul_right (lintegral_mono fun L =>
      expTruncate_antitone_g (fun t => eventStallCap_antitone_B m hwM hwD hu1 hB) _) _

theorem linkSlowCurveDisc_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap ℓ : ℝ) (M : ℕ) (r : Fin R) :
    Antitone (linkSlowCurveDisc m f wM wD u C_cap ℓ M r) := fun B₁ B₂ hB => by
  unfold linkSlowCurveDisc
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    exact add_le_add
      (mul_le_mul_right (lintegral_mono fun L =>
        expTruncate_antitone_g (fun t => eventStallCap_antitone_B m hwM hwD hu1 hB) _) _)
      (mul_le_mul_right (lintegral_mono fun L =>
        expTruncate_antitone_g (fun t => eventStallCap_antitone_B m hwM hwD hu1 hB) _) _)

theorem jitterCurveDisc_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap ℓ : ℝ) (M : ℕ) (r : Fin R) :
    Antitone (jitterCurveDisc m f wM wD u C_cap ℓ M r) := fun B₁ B₂ hB => by
  unfold jitterCurveDisc
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    exact mul_le_mul_right (lintegral_mono fun J =>
      expTruncate_antitone_g (fun t => eventStallCap_antitone_B m hwM hwD hu1 hB) _) _

theorem hostCurveDisc_le_raw [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    {C_cap ℓ : ℝ} (hℓ : 0 ≤ ℓ) (M : ℕ) (r : Fin R) (B : ℝ) :
    hostCurveDisc m f wM wD u C_cap ℓ M r B ≤ hostDisturbanceRaw m f wM wD u r B := by
  unfold hostCurveDisc hostDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono fun L => ?_)
    · have h1 : Real.exp (-2 * slowRate m f r * ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [slowRate_nonneg m f r])
      have h2 : 0 ≤ f.hostPauseRate m.sender * Real.exp (-slowRate m f r *
          (if f.hostPauseRate m.sender = 0 then 0 else f.roundTrip m.sender (m.host r))) :=
        mul_nonneg (f.hostPauseRate_nonneg _) (Real.exp_pos _).le
      nlinarith
    · refine (expTruncate_mono_L (slowRate_nonneg m f r)
        (eventStallCap_mono_L m hwM hwD hu1 C_cap B _) (L₂ := L)
        ((min_le_left _ _).trans (by linarith))).trans ?_
      refine expTruncate_antitone_g (fun t => (min_le_right _ _).trans ?_) L
      unfold eventStall
      exact ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1
        (eventExcess_antitone_off m u B t (by linarith [mul_nonneg (Real.exp_pos m.clockTolerance).le hℓ])))

theorem linkSlowCurveDisc_le_raw [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    {C_cap ℓ : ℝ} (hℓ : 0 ≤ ℓ) (M : ℕ) (r : Fin R) (B : ℝ) :
    linkSlowCurveDisc m f wM wD u C_cap ℓ M r B ≤ linkSlowDisturbanceRaw m f wM wD u r B := by
  unfold linkSlowCurveDisc linkSlowDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    have hexp : Real.exp (-3 * slowRate m f r * ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [slowRate_nonneg m f r])
    have hinner : ∀ L, expTruncate (slowRate m f r)
          (eventStallCap m wM wD u C_cap B (Real.exp m.clockTolerance * ℓ))
          (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
        ≤ expTruncate (slowRate m f r) (eventStall m wM wD u B 0) L := fun L => by
      refine (expTruncate_mono_L (slowRate_nonneg m f r)
        (eventStallCap_mono_L m hwM hwD hu1 C_cap B _) (L₂ := L)
        ((min_le_left _ _).trans (by linarith))).trans ?_
      refine expTruncate_antitone_g (fun t => (min_le_right _ _).trans ?_) L
      unfold eventStall
      exact ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1
        (eventExcess_antitone_off m u B t (mul_nonneg (Real.exp_pos m.clockTolerance).le hℓ)))
    exact add_le_add
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [f.linkPauseRate_nonneg m.sender (m.host r)]))
        (lintegral_mono hinner))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [f.outageRate_nonneg m.sender (m.host r)]))
        (lintegral_mono hinner))

theorem jitterCurveDisc_le_raw [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    {C_cap ℓ : ℝ} (hℓ : 0 ≤ ℓ) (M : ℕ) (r : Fin R) (B : ℝ) :
    jitterCurveDisc m f wM wD u C_cap ℓ M r B ≤ jitterDisturbanceRaw m f wM wD u r B := by
  unfold jitterCurveDisc jitterDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    have hexp : Real.exp (-3 * allRate m f r * ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(allRate_pos m f r).le])
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [(f.jitterRate_pos m.sender (m.host r)).le]))
      (lintegral_mono fun J => ?_)
    refine (expTruncate_mono_L (allRate_pos m f r).le
      (eventStallCap_mono_L m hwM hwD hu1 C_cap B _) (L₂ := J)
      ((min_le_left _ _).trans (by linarith))).trans ?_
    refine expTruncate_antitone_g (fun t => (min_le_right _ _).trans ?_) J
    unfold eventStall
    exact ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1
      (eventExcess_antitone_off m u B t (mul_nonneg (Real.exp_pos m.clockTolerance).le hℓ)))

/-- Generic convergence of a capped, truncated, `ℓ`-discretized `expTruncate` integral
to its continuous uncapped `expTruncate` integral along any schedule with
`ℓ n → 0⁺`, `((M n - 1) : ℝ) * ℓ n → +∞`, and `C n → +∞`. -/
theorem tendsto_lintegral_expTruncate_disc (m : Told H R) {wM wD u lam B off c_off c_R c_e : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (hlam : 0 ≤ lam)
    (hc_off : 0 ≤ c_off) (_hc_R : 0 ≤ c_R) (hc_e : 0 ≤ c_e)
    {F : Measure ℝ} [IsProbabilityMeasure F]
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) :
    Tendsto (fun n =>
        ENNReal.ofReal (Real.exp (-c_e * lam * ℓ n))
          * ∫⁻ L, expTruncate lam
              (eventStallCap m wM wD u (C n) B (off + c_off * ℓ n))
              (min (L - ℓ n) (((M n - 1 : ℕ) : ℝ) * ℓ n - c_R - ℓ n)) ∂F)
      atTop (𝓝 (∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F)) := by
  have hle_all : ∀ n,
      ENNReal.ofReal (Real.exp (-c_e * lam * ℓ n))
          * ∫⁻ L, expTruncate lam
              (eventStallCap m wM wD u (C n) B (off + c_off * ℓ n))
              (min (L - ℓ n) (((M n - 1 : ℕ) : ℝ) * ℓ n - c_R - ℓ n)) ∂F
        ≤ ∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F := fun n => by
    have he1 : ENNReal.ofReal (Real.exp (-c_e * lam * ℓ n)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc_e hlam, hℓ0 n]))
    calc _ ≤ 1 * ∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F :=
          mul_le_mul' he1 (lintegral_mono fun L => by
            refine (expTruncate_mono_L hlam (eventStallCap_mono_L m hwM hwD hu1 (C n) B _) (L₂ := L)
              ((min_le_left _ _).trans (by linarith [hℓ0 n]))).trans ?_
            refine expTruncate_antitone_g (fun t => (min_le_right _ _).trans ?_) L
            unfold eventStall
            exact ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1
              (eventExcess_antitone_off m u B t (by nlinarith [hℓ0 n]))))
      _ = _ := one_mul _
  -- By `tendsto_order`, it suffices to show `limsup ≤ lim` (from `hle_all`) and `lim ≤ liminf`.
  -- For `lim ≤ liminf`, fix any `C₀ ≥ 0` and `R₀ ≥ 0`, apply Fatou + `tendsto_expTruncate_eventStallCap`,
  -- then take `⨆ C₀ : ℕ` and `⨆ R₀ : ℕ` via monotone convergence (`lintegral_iSup`)!
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun n => lt_of_le_of_lt (hle_all n) hb⟩
  -- Monotone convergence over `k : ℕ`: `C₀ = k`, `R₀ = k`.
  have hsup : (⨆ k : ℕ, ∫⁻ L, expTruncate lam (eventStallCap m wM wD u (k : ℝ) B off) (min L (k : ℝ)) ∂F)
      = ∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F := by
    have hmono_k : Monotone fun k : ℕ => fun L : ℝ =>
        expTruncate lam (eventStallCap m wM wD u (k : ℝ) B off) (min L (k : ℝ)) := by
      intro k₁ k₂ hk L
      have hcast : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
      refine (expTruncate_mono_L hlam (eventStallCap_mono_L m hwM hwD hu1 (k₁ : ℝ) B off)
        (min_le_min le_rfl hcast)).trans ?_
      exact expTruncate_antitone_g (fun t => min_le_min (ENNReal.ofReal_le_ofReal hcast) le_rfl) _
    have hm_k : ∀ k : ℕ, Measurable fun L : ℝ =>
        expTruncate lam (eventStallCap m wM wD u (k : ℝ) B off) (min L (k : ℝ)) := fun k =>
      (show Monotone fun x => expTruncate lam (eventStallCap m wM wD u (k : ℝ) B off) x from
        fun _ _ h => expTruncate_mono_L hlam (eventStallCap_mono_L m hwM hwD hu1 (k : ℝ) B off) h).measurable.comp
        (measurable_id.min measurable_const)
    rw [← lintegral_iSup hm_k hmono_k]
    refine lintegral_congr fun L => ?_
    apply le_antisymm
    · refine iSup_le fun k => ?_
      exact (expTruncate_mono_L hlam (eventStallCap_mono_L m hwM hwD hu1 (k : ℝ) B off)
        (min_le_left _ _)).trans (expTruncate_antitone_g (fun t => min_le_right _ _) L)
    · -- Show `expTruncate lam (eventStall ...) L ≤ ⨆ k, expTruncate lam (eventStallCap k) (min L k)`.
      -- Choose `k₀ ≥ max L 0` and take `k → ∞`: `min L k = L`, `eventStallCap k ↑ eventStall`.
      by_cases hL : L ≤ 0
      · unfold expTruncate; rw [ite_eq_left hL]; exact zero_le
      · have hLpos : 0 < L := not_le.mp hL
        obtain ⟨k₀, hk₀⟩ := exists_nat_ge L
        have hcap_sup : ∀ t, (⨆ k : ℕ, eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off t)
            = eventStall m wM wD u B off t := fun t => by
          apply le_antisymm
          · exact iSup_le fun k => min_le_right _ _
          · unfold eventStall eventStallCap
            obtain ⟨m₁, hm₁⟩ := exists_nat_ge (stallSampleCost wM wD u (eventExcess m u B off t))
            refine le_trans ?_ (le_iSup (fun k : ℕ =>
              min (ENNReal.ofReal ((k₀ + k : ℕ) : ℝ))
                (ENNReal.ofReal (stallSampleCost wM wD u (eventExcess m u B off t)))) m₁)
            refine le_min (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have : (m₁ : ℝ) ≤ ((k₀ + m₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m₁ k₀
            linarith
        have hlim_k : (⨆ k : ℕ, expTruncate lam
              (eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off) L)
            = expTruncate lam (eventStall m wM wD u B off) L := by
          unfold expTruncate
          simp_rw [ite_eq_right hL]
          let u1 : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-lam * L))
              * eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off L
          let u2 : ℕ → ℝ≥0∞ := fun k => ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off t ∂volume
          have hadd_sup : (⨆ k, (u1 k + u2 k)) = (⨆ k, u1 k) + ⨆ k, u2 k := by
            have hm1 : Monotone u1 := fun a b hab =>
              mul_le_mul_right (min_le_min (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.add_le_add_left hab k₀)) le_rfl) _
            have hm2 : Monotone u2 := fun a b hab =>
              setLIntegral_mono' measurableSet_Ioo fun t _ =>
                mul_le_mul_right (min_le_min (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.add_le_add_left hab k₀)) le_rfl) _
            apply le_antisymm
            · exact iSup_le fun k => add_le_add (le_iSup u1 k) (le_iSup u2 k)
            · rw [ENNReal.iSup_add]
              refine iSup_le fun a => ?_
              rw [ENNReal.add_iSup]
              refine iSup_le fun b => ?_
              exact (add_le_add (hm1 (le_max_left a b)) (hm2 (le_max_right a b))).trans
                (le_iSup (fun k => u1 k + u2 k) (max a b))
          change (⨆ k, (u1 k + u2 k)) = _
          rw [hadd_sup]
          change (⨆ k, ENNReal.ofReal (Real.exp (-lam * L))
              * eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off L)
            + (⨆ k, ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off t ∂volume) = _
          rw [← ENNReal.mul_iSup, hcap_sup L]
          congr 1
          have hmono_fn : Monotone fun k : ℕ => fun t : ℝ =>
              ENNReal.ofReal (lam * Real.exp (-lam * t))
                * eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off t := fun a b hab t =>
            mul_le_mul_right (min_le_min (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.add_le_add_left hab k₀)) le_rfl) _
          have hm_fn : ∀ k : ℕ, Measurable fun t : ℝ =>
              ENNReal.ofReal (lam * Real.exp (-lam * t))
                * eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off t := fun k =>
            (by fun_prop : Measurable fun t => ENNReal.ofReal (lam * Real.exp (-lam * t))).mul
              (measurable_eventStallCap m wM wD u ((k₀ + k : ℕ) : ℝ) B off)
          rw [← lintegral_iSup hm_fn hmono_fn]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
          rw [← ENNReal.mul_iSup, hcap_sup t]
        rw [← hlim_k]
        refine iSup_le fun k => ?_
        have hmin : min L ((k₀ + k : ℕ) : ℝ) = L := min_eq_left (hk₀.trans (by exact_mod_cast Nat.le_add_right k₀ k))
        conv_lhs => rw [← hmin]
        exact le_iSup (fun n : ℕ => expTruncate lam (eventStallCap m wM wD u (n : ℝ) B off) (min L (n : ℝ))) (k₀ + k)
  rw [← hsup] at ha
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp ha
  -- For fixed `k`, show the lower bound converges to `∫⁻ L, expTruncate lam (eventStallCap k) (min L k) ∂F`.
  have hevC : ∀ᶠ n in atTop, (k : ℝ) ≤ C n := hC_lim.eventually (eventually_ge_atTop (k : ℝ))
  have hevR : ∀ᶠ n in atTop, (k : ℝ) + c_R ≤ ((M n - 1 : ℕ) : ℝ) * ℓ n :=
    hRM_lim.eventually (eventually_ge_atTop ((k : ℝ) + c_R))
  have hexp_lim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-c_e * lam * ℓ n))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (-c_e * lam) * ℓ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -c_e * lam)).mul hℓ_lim
    have h1 : Tendsto (fun n => Real.exp ((-c_e * lam) * ℓ n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  have hint_lim : Tendsto (fun n =>
        ∫⁻ L, ENNReal.ofReal (Real.exp (-lam * ℓ n))
            * expTruncate lam (eventStallCap m wM wD u (k : ℝ) B (off + c_off * ℓ n))
                (min L (k : ℝ) - ℓ n) ∂F)
      atTop (𝓝 (∫⁻ L, expTruncate lam (eventStallCap m wM wD u (k : ℝ) B off) (min L (k : ℝ)) ∂F)) := by
    refine MeasureTheory.tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (k : ℝ))
      (fun n => measurable_const.mul
        ((show Monotone fun x => expTruncate lam (eventStallCap m wM wD u (k : ℝ) B (off + c_off * ℓ n)) x from
          fun _ _ h => expTruncate_mono_L hlam (eventStallCap_mono_L m hwM hwD hu1 (k : ℝ) B _) h).measurable.comp
          ((measurable_id.min measurable_const).sub measurable_const)))
      (fun n => Eventually.of_forall fun L => by
        have he1 : ENNReal.ofReal (Real.exp (-lam * ℓ n)) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [hℓ0 n]))
        calc _ ≤ 1 * expTruncate lam (eventStallCap m wM wD u (k : ℝ) B (off + c_off * ℓ n))
              (min L (k : ℝ) - ℓ n) := mul_le_mul_left he1 _
          _ = _ := one_mul _
          _ ≤ eventStallCap m wM wD u (k : ℝ) B (off + c_off * ℓ n) (min L (k : ℝ) - ℓ n) :=
              expTruncate_le_self' hlam (eventStallCap_mono_L m hwM hwD hu1 (k : ℝ) B _) _
          _ ≤ ENNReal.ofReal (k : ℝ) := min_le_left _ _)
      (by simp)
      (Eventually.of_forall fun L => by
        simpa only [one_mul] using tendsto_expTruncate_eventStallCap m hu1 hlam hc_off zero_le_one
          hℓ0 hℓ_lim (min L (k : ℝ)))
  have hprod_lim : Tendsto (fun n =>
        ENNReal.ofReal (Real.exp (-c_e * lam * ℓ n))
          * ∫⁻ L, ENNReal.ofReal (Real.exp (-lam * ℓ n))
              * expTruncate lam (eventStallCap m wM wD u (k : ℝ) B (off + c_off * ℓ n))
                  (min L (k : ℝ) - ℓ n) ∂F)
      atTop (𝓝 (∫⁻ L, expTruncate lam (eventStallCap m wM wD u (k : ℝ) B off) (min L (k : ℝ)) ∂F)) := by
    have h1 := ENNReal.Tendsto.mul hexp_lim (Or.inl one_ne_zero) hint_lim (Or.inr ENNReal.one_ne_top)
    simpa only [one_mul] using h1
  have hev_gt : ∀ᶠ n in atTop,
      a < ENNReal.ofReal (Real.exp (-c_e * lam * ℓ n))
        * ∫⁻ L, ENNReal.ofReal (Real.exp (-lam * ℓ n))
            * expTruncate lam (eventStallCap m wM wD u (k : ℝ) B (off + c_off * ℓ n))
                (min L (k : ℝ) - ℓ n) ∂F :=
    hprod_lim.eventually (Ioi_mem_nhds hk)
  filter_upwards [hev_gt, hevC, hevR] with n hgt hCn hRn
  refine lt_of_lt_of_le hgt (mul_le_mul_right (lintegral_mono fun L => ?_) _)
  have he1 : ENNReal.ofReal (Real.exp (-lam * ℓ n)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [hℓ0 n]))
  refine (mul_le_mul_left he1 _).trans ?_
  rw [one_mul]
  refine (expTruncate_mono_L hlam (eventStallCap_mono_L m hwM hwD hu1 (k : ℝ) B _) ?_).trans
    (expTruncate_antitone_g (fun t => min_le_min (ENNReal.ofReal_le_ofReal hCn) le_rfl) _)
  exact le_min (by linarith [min_le_left L (k : ℝ)]) (by linarith [min_le_right L (k : ℝ)])

theorem tendsto_hostCurveDisc [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) (B : ℝ) :
    Tendsto (fun n => hostCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
      atTop (𝓝 (hostDisturbanceRaw m f wM wD u r B)) := by
  unfold hostCurveDisc hostDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]; exact tendsto_const_nhds
  · simp_rw [ite_eq_right hr]
    have := f.hostPauseLength_prob m.sender
    set lamS := slowRate m f r
    set sep := if f.hostPauseRate m.sender = 0 then (0 : ℝ) else f.roundTrip m.sender (m.host r)
    have hsep : 0 ≤ sep := by
      unfold sep
      by_cases h0 : f.hostPauseRate m.sender = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]; exact (f.roundTrip_pos _ _).le
    have hlim := tendsto_lintegral_expTruncate_disc m hwM hwD hu1 (slowRate_nonneg m f r)
      (Real.exp_pos m.clockTolerance).le hsep (by norm_num : (0 : ℝ) ≤ 2)
      (F := f.hostPauseLength m.sender) hℓ0 hℓ_lim hRM_lim hC_lim
      (B := B) (off := hostDriftOffset m f u r)
    have hconst := ENNReal.Tendsto.const_mul hlim (a := ENNReal.ofReal (f.hostPauseRate m.sender * Real.exp (-lamS * sep)))
      (Or.inr ENNReal.ofReal_ne_top)
    refine hconst.congr fun n => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (f.hostPauseRate_nonneg _) (Real.exp_pos _).le)]

theorem tendsto_linkSlowCurveDisc [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) (B : ℝ) :
    Tendsto (fun n => linkSlowCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
      atTop (𝓝 (linkSlowDisturbanceRaw m f wM wD u r B)) := by
  unfold linkSlowCurveDisc linkSlowDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]; exact tendsto_const_nhds
  · simp_rw [ite_eq_right hr]
    have := f.linkPauseLength_prob m.sender (m.host r)
    have := f.outageLength_prob m.sender (m.host r)
    set lamS := slowRate m f r
    have hside : ∀ (rate : ℝ) (hrate : 0 ≤ rate) (F : Measure ℝ) [IsProbabilityMeasure F],
        Tendsto (fun n =>
          ENNReal.ofReal (rate * Real.exp (-3 * lamS * ℓ n))
            * ∫⁻ L, expTruncate lamS
                (eventStallCap m wM wD u (C n) B (Real.exp m.clockTolerance * ℓ n))
                (min (L - ℓ n) (((M n - 1 : ℕ) : ℝ) * ℓ n - 2 * ℓ n)) ∂F)
          atTop (𝓝 (ENNReal.ofReal rate * ∫⁻ L, expTruncate lamS (eventStall m wM wD u B 0) L ∂F)) := by
      intro rate hrate F _
      have hlim0 := tendsto_lintegral_expTruncate_disc m hwM hwD hu1 (slowRate_nonneg m f r)
        (Real.exp_pos m.clockTolerance).le zero_le_one (by norm_num : (0 : ℝ) ≤ 3)
        (F := F) hℓ0 hℓ_lim hRM_lim hC_lim (B := B) (off := 0)
      have hlow : Tendsto (fun n =>
            ENNReal.ofReal rate * (ENNReal.ofReal (Real.exp (-3 * lamS * ℓ n))
              * ∫⁻ L, expTruncate lamS
                  (eventStallCap m wM wD u (C n) B (0 + Real.exp m.clockTolerance * ℓ n))
                  (min (L - ℓ n) (((M n - 1 : ℕ) : ℝ) * ℓ n - 1 - ℓ n)) ∂F))
          atTop (𝓝 (ENNReal.ofReal rate * ∫⁻ L, expTruncate lamS (eventStall m wM wD u B 0) L ∂F)) :=
        ENNReal.Tendsto.const_mul hlim0 (Or.inr ENNReal.ofReal_ne_top)
      have hev1 : ∀ᶠ n in atTop, ℓ n ≤ 1 := hℓ_lim.eventually (Iic_mem_nhds zero_lt_one)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [hev1] with n hn
        rw [← mul_assoc, ← ENNReal.ofReal_mul hrate, zero_add]
        exact mul_le_mul_right (lintegral_mono fun L =>
          expTruncate_mono_L (slowRate_nonneg m f r)
            (eventStallCap_mono_L m hwM hwD hu1 (C n) B _) (min_le_min le_rfl (by linarith))) _
      · refine Eventually.of_forall fun n => ?_
        have he1 : Real.exp (-3 * lamS * ℓ n) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [slowRate_nonneg m f r, hℓ0 n])
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) (lintegral_mono fun L => ?_)
        refine (expTruncate_mono_L (slowRate_nonneg m f r)
          (eventStallCap_mono_L m hwM hwD hu1 (C n) B _) (L₂ := L)
          ((min_le_left _ _).trans (by linarith [hℓ0 n]))).trans ?_
        refine expTruncate_antitone_g (fun t => (min_le_right _ _).trans ?_) L
        unfold eventStall
        exact ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1
          (eventExcess_antitone_off m u B t (mul_nonneg (Real.exp_pos m.clockTolerance).le (hℓ0 n))))
    exact (hside _ (f.linkPauseRate_nonneg _ _) _).add (hside _ (f.outageRate_nonneg _ _) _)

theorem tendsto_jitterCurveDisc [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) (B : ℝ) :
    Tendsto (fun n => jitterCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
      atTop (𝓝 (jitterDisturbanceRaw m f wM wD u r B)) := by
  unfold jitterCurveDisc jitterDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]; exact tendsto_const_nhds
  · simp_rw [ite_eq_right hr]
    have := f.jitterLaw_prob m.sender (m.host r)
    set lamA := allRate m f r
    have hrate : 0 ≤ f.jitterRate m.sender (m.host r) := (f.jitterRate_pos _ _).le
    have hlim0 := tendsto_lintegral_expTruncate_disc m hwM hwD hu1 (allRate_pos m f r).le
      (Real.exp_pos m.clockTolerance).le zero_le_one (by norm_num : (0 : ℝ) ≤ 3)
      (F := f.jitterLaw m.sender (m.host r)) hℓ0 hℓ_lim hRM_lim hC_lim (B := B) (off := 0)
    have hlow := ENNReal.Tendsto.const_mul hlim0 (a := ENNReal.ofReal (f.jitterRate m.sender (m.host r)))
      (Or.inr ENNReal.ofReal_ne_top)
    have hev1 : ∀ᶠ n in atTop, ℓ n ≤ 1 := hℓ_lim.eventually (Iic_mem_nhds zero_lt_one)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev1] with n hn
      rw [← mul_assoc, ← ENNReal.ofReal_mul hrate, zero_add]
      exact mul_le_mul_right (lintegral_mono fun J =>
        expTruncate_mono_L (allRate_pos m f r).le
          (eventStallCap_mono_L m hwM hwD hu1 (C n) B _) (min_le_min le_rfl (by linarith))) _
    · refine Eventually.of_forall fun n => ?_
      have he1 : Real.exp (-3 * lamA * ℓ n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(allRate_pos m f r).le, hℓ0 n])
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) (lintegral_mono fun J => ?_)
      refine (expTruncate_mono_L (allRate_pos m f r).le
        (eventStallCap_mono_L m hwM hwD hu1 (C n) B _) (L₂ := J)
        ((min_le_left _ _).trans (by linarith [hℓ0 n]))).trans ?_
      refine expTruncate_antitone_g (fun t => (min_le_right _ _).trans ?_) J
      unfold eventStall
      exact ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1
        (eventExcess_antitone_off m u B t (mul_nonneg (Real.exp_pos m.clockTolerance).le (hℓ0 n))))

end Unisono.Spec.StreamingWorld
