/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunRevDiff

/-!
# Multi-Coordinate Abel Convolution, 3-Tier Centered Peeling & `(txR, ownR)` Tail

Provides the three remaining building blocks needed by `RunArqDrainRun` to close the unconditional
Wi-Fi / hybrid / clustered-Wi-Fi block-delivery theorem:

* **Section 1 — Two-Restricted & `n`-Coordinate Abel Convolution (`abelGridConvRestr2`,
  `abelConvFin`, `abelConvFin_sound`):**
  extends `abelGridConvRestr_sound_aem` to pairs of restricted independent coordinates (`E₁, E₂`),
  then folds inductively across any `n` mutually independent coordinates with arbitrary per-coord
  restrictions (covering 0, 1, or 2 restricted coordinates across all 7 `b0_lost_six_cases`).
* **Section 2 — 3-Tier Centered `ChosenMessage` Peeling (`chosenBinomGeom3Bound`,
  `measure_chosen_binom_geom_3tier_centered_le`):**
  simultaneously peels forced drops `xf`, heterogeneous Binomials `x`, geometric trigger chain `y`,
  and a 3-tier reverse-feedback `ChosenMessage` family `z`:
  - Tier 1 (`EvRevDiff`, weight `a₁`, `L_bins`-quantized `MaskInvariant` threshold `thr1`);
  - Tier 2 (`EvRevDrop`, weight `a₂`, fixed drop set `A2` with prob `p₂`);
  - Tier 3 (`EvRevPos`, weight `a₃`, `K_3`-level `MaskInvariant` threshold `g3 (idx3 k d)`,
    exact with zero bin discretization error).
* **Section 3 — Coordinate-13 `(txR, ownR)` Tail (`revDiffLindleyPostTail`, `revPos3Thr`) &
  Shifted `Q_low` / `QRem(-2)` Pre-`0` Boundary Helpers:**
  bounds `Q_pre(revDiffAB) + X_post(revDiffAB)` via `realLindley_unroll` +
  `lintegral_exp_revDiffAB_sum_le`, splits `EvRevPos` via the 3-step `ownR` staircase, and proves
  `realLindley_qLow_shift_le` plus `qRem_zero_le_qRem_neg_two_add_five`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Two-Restricted & `n`-Coordinate Abel Convolution -/

section MultiAbel

/-- Two-restricted 1D discrete Abel grid convolution for `P (E₁ ∩ E₂ ∩ {k * h < X + Y})` when
`(E₁, X)` is independent of `(E₂, Y)`, `P E₁ ≤ p₁`, `P E₂ ≤ p₂`, `P (E₁ ∩ {j * h < X}) ≤ A j`,
and `P (E₂ ∩ {j * h < Y}) ≤ B j` with `0 ≤ A j ≤ p₁`, `0 ≤ B j ≤ p₂`.
Reduces identically to `abelGridConvRestr p₁ A B k` when `p₂ = 1`. -/
def abelGridConvRestr2 (p₁ p₂ : ℝ) (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then min (p₁ * p₂) (A 0 * p₂ + p₁ * B 0)
  else min (p₁ * p₂) (p₁ * B k + (p₂ - B 0) * A k
    + ∑ j ∈ Finset.range k, max 0 (B j - B (j + 1)) * A (k - 1 - j))

theorem abelGridConvRestr2_nonneg {p₁ p₂ : ℝ} {A B : ℕ → ℝ} {N k : ℕ} (hk : k ≤ N)
    (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hA : ∀ j ≤ N, 0 ≤ A j)
    (hB0 : 0 ≤ B 0) (hB0_le : B 0 ≤ p₂) (hBk : 0 ≤ B k) :
    0 ≤ abelGridConvRestr2 p₁ p₂ A B k := by
  unfold abelGridConvRestr2
  split_ifs with h0
  · exact le_min (mul_nonneg hp1 hp2)
      (add_nonneg (mul_nonneg (hA 0 (Nat.zero_le N)) hp2) (mul_nonneg hp1 hB0))
  · refine le_min (mul_nonneg hp1 hp2) (add_nonneg (add_nonneg (mul_nonneg hp1 hBk)
      (mul_nonneg (sub_nonneg.2 hB0_le) (hA k hk))) (Finset.sum_nonneg fun j hj => ?_))
    exact mul_nonneg (le_max_left _ _) (hA _ (by have := Finset.mem_range.1 hj; omega))

theorem abelGridConvRestr2_le {p₁ p₂ : ℝ} {A B : ℕ → ℝ} (k : ℕ) :
    abelGridConvRestr2 p₁ p₂ A B k ≤ p₁ * p₂ := by
  unfold abelGridConvRestr2; split_ifs <;> exact min_le_left _ _

/-- Soundness of two-restricted 1D discrete Abel grid convolution (`abelGridConvRestr2_sound_aem`):
reduces to `abelGridConvRestr_sound_aem` under the conditional probability measure `P[|E₂]`. -/
theorem abelGridConvRestr2_sound_aem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω}
    (hE1m : NullMeasurableSet E₁ P) (_hE2m : NullMeasurableSet E₂ P)
    {X Y : Ω → ℝ} (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    (hXnn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hind : IndepFun (fun ω => (E₁.indicator (fun _ => (1 : ℝ)) ω, X ω))
      (fun ω => (E₂.indicator (fun _ => (1 : ℝ)) ω, Y ω)) P)
    {h p₁ p₂ : ℝ} (hh : 0 < h) (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂)
    (hPE1 : P E₁ ≤ ENNReal.ofReal p₁) (hPE2 : P E₂ ≤ ENNReal.ofReal p₂)
    {N : ℕ} {A B : ℕ → ℝ}
    (hA_nn : ∀ j ≤ N, 0 ≤ A j) (hA_le : ∀ j ≤ N, A j ≤ p₁)
    (hA_anti : ∀ i j, i ≤ j → j ≤ N → A j ≤ A i)
    (hB_nn : ∀ j ≤ N, 0 ≤ B j) (hB_le : ∀ j ≤ N, B j ≤ p₂)
    (hX_tail : ∀ j ≤ N, P (E₁ ∩ {ω | (j : ℝ) * h < X ω}) ≤ ENNReal.ofReal (A j))
    (hY_tail : ∀ j ≤ N, P (E₂ ∩ {ω | (j : ℝ) * h < Y ω}) ≤ ENNReal.ofReal (B j))
    {k : ℕ} (hk : k ≤ N) :
    P ((E₁ ∩ E₂) ∩ {ω | (k : ℝ) * h < X ω + Y ω})
      ≤ ENNReal.ofReal (abelGridConvRestr2 p₁ p₂ A B k) := by
  by_cases hE2_0 : P E₂ = 0
  · have h0 : P ((E₁ ∩ E₂) ∩ {ω | (k : ℝ) * h < X ω + Y ω}) = 0 :=
      le_antisymm ((measure_mono (Set.inter_subset_left.trans Set.inter_subset_right)).trans
        hE2_0.le) (bot_le)
    rw [h0]; exact bot_le
  have hE2_fin : P E₂ ≠ ⊤ := measure_ne_top P E₂
  set q₂ : ℝ := (P E₂).toReal
  have hq2_pos : 0 < q₂ := ENNReal.toReal_pos hE2_0 hE2_fin
  have hq2_eq : ENNReal.ofReal q₂ = P E₂ := ENNReal.ofReal_toReal hE2_fin
  have hq2_le : q₂ ≤ p₂ :=
    (ENNReal.ofReal_le_ofReal_iff hp2).1 (hq2_eq.trans_le hPE2)
  let Q : Measure Ω := P[|E₂]
  have _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure hE2_0
  have hQ_apply : ∀ {S : Set Ω}, NullMeasurableSet S P → Q S = (P E₂)⁻¹ * P (E₂ ∩ S) :=
    fun {S} hSm => by
      dsimp only [Q, ProbabilityTheory.cond]
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply₀ (hSm.mono_ac Measure.restrict_le_self.absolutelyContinuous),
        Set.inter_comm]
  have hQ_ac : Q ≪ P := cond_absolutelyContinuous
  have hind_sets : ∀ {S₁ S₂ : Set ℝ} {useE2 : Bool},
      MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E₁ ∩ X ⁻¹' S₁) ∩ (if useE2 then E₂ ∩ Y ⁻¹' S₂ else Y ⁻¹' S₂))
        = P (E₁ ∩ X ⁻¹' S₁) * P (if useE2 then E₂ ∩ Y ⁻¹' S₂ else Y ⁻¹' S₂) := by
    intro S₁ S₂ useE2 hS1 hS2
    let U₁ : Set (ℝ × ℝ) := ({1} : Set ℝ) ×ˢ S₁
    let U₂ : Set (ℝ × ℝ) := (if useE2 then ({1} : Set ℝ) else Set.univ) ×ˢ S₂
    have hmU1 : MeasurableSet U₁ := (measurableSet_singleton (1 : ℝ)).prod hS1
    have hmU2 : MeasurableSet U₂ := by
      dsimp only [U₂]; split_ifs
      · exact (measurableSet_singleton (1 : ℝ)).prod hS2
      · exact MeasurableSet.univ.prod hS2
    have hp1_eq :
        (fun ω => (E₁.indicator (fun _ => (1 : ℝ)) ω, X ω)) ⁻¹' U₁ = E₁ ∩ X ⁻¹' S₁ := by
      ext ω
      simp only [U₁, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_inter_iff]
      by_cases h1 : ω ∈ E₁ <;> simp [h1]
    have hp2_eq : (fun ω => (E₂.indicator (fun _ => (1 : ℝ)) ω, Y ω)) ⁻¹' U₂
        = if useE2 then E₂ ∩ Y ⁻¹' S₂ else Y ⁻¹' S₂ := by
      ext ω; cases useE2 <;>
        simp only [U₂, ↓reduceIte, Bool.false_eq_true, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_univ, true_and]
      by_cases h2 : ω ∈ E₂ <;> simp [h2]
    have hfac := indepFun_iff_measure_inter_preimage_eq_mul.1 hind U₁ U₂ hmU1 hmU2
    rwa [hp1_eq, hp2_eq] at hfac
  have hind_E1_E2 : P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    have h := hind_sets (S₁ := Set.univ) (S₂ := Set.univ) (useE2 := true)
      MeasurableSet.univ MeasurableSet.univ
    simpa [Set.inter_univ] using h
  have hQ_E1 : Q E₁ = P E₁ := by
    rw [hQ_apply hE1m, Set.inter_comm, hind_E1_E2, mul_comm (P E₁), ← mul_assoc,
      ENNReal.inv_mul_cancel hE2_0 hE2_fin, one_mul]
  have hQ_X_eq : ∀ {S₁ : Set ℝ}, MeasurableSet S₁ → Q (E₁ ∩ X ⁻¹' S₁) = P (E₁ ∩ X ⁻¹' S₁) := by
    intro S₁ hS1
    have h := hind_sets (S₁ := S₁) (S₂ := Set.univ) (useE2 := true) hS1 MeasurableSet.univ
    simp only [↓reduceIte, Set.preimage_univ, Set.inter_univ] at h
    rw [hQ_apply (hE1m.inter (hXm.nullMeasurable hS1)), Set.inter_comm E₂, h,
      mul_comm (P (E₁ ∩ X ⁻¹' S₁)), ← mul_assoc, ENNReal.inv_mul_cancel hE2_0 hE2_fin, one_mul]
  have hQ_ind : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      Q ((E₁ ∩ X ⁻¹' S₁) ∩ Y ⁻¹' S₂) = Q (E₁ ∩ X ⁻¹' S₁) * Q (Y ⁻¹' S₂) := by
    intro S₁ S₂ hS1 hS2
    have h := hind_sets (S₁ := S₁) (S₂ := S₂) (useE2 := true) hS1 hS2
    simp only [↓reduceIte] at h
    rw [hQ_apply ((hE1m.inter (hXm.nullMeasurable hS1)).inter (hYm.nullMeasurable hS2)),
      hQ_X_eq hS1, hQ_apply (hYm.nullMeasurable hS2)]
    have hrw : E₂ ∩ ((E₁ ∩ X ⁻¹' S₁) ∩ Y ⁻¹' S₂) = (E₁ ∩ X ⁻¹' S₁) ∩ (E₂ ∩ Y ⁻¹' S₂) := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [hrw, h]; ring
  let B' : ℕ → ℝ := fun j => min (B j) q₂ / q₂
  have hB'_nn : ∀ j ≤ N, 0 ≤ B' j := fun j hj =>
    div_nonneg (le_min (hB_nn j hj) hq2_pos.le) hq2_pos.le
  have hB'_tail : ∀ j ≤ N, Q {ω | (j : ℝ) * h < Y ω} ≤ ENNReal.ofReal (B' j) := fun j hj => by
    have hm_y : NullMeasurableSet {ω | (j : ℝ) * h < Y ω} P := hYm.nullMeasurable measurableSet_Ioi
    rw [hQ_apply hm_y]
    have h1 : P (E₂ ∩ {ω | (j : ℝ) * h < Y ω}) ≤ ENNReal.ofReal (min (B j) q₂) := by
      rw [ENNReal.ofReal_min, hq2_eq]
      exact le_min (hY_tail j hj) (measure_mono Set.inter_subset_left)
    have h2 : ENNReal.ofReal (B' j) = (P E₂)⁻¹ * ENNReal.ofReal (min (B j) q₂) := by
      dsimp only [B']
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hq2_pos.le),
        ENNReal.ofReal_inv_of_pos hq2_pos, hq2_eq]
    rw [h2]
    exact mul_le_mul_right h1 _
  have hQ_conv := abelGridConvRestr_sound_aem (P := Q) (hE1m.mono_ac hQ_ac)
    (hXm.mono_ac hQ_ac) (hYm.mono_ac hQ_ac) (hQ_ac hXnn) (hQ_ac hYnn) hQ_ind hh hp1
    (hQ_E1.symm ▸ hPE1) hA_nn hA_le hA_anti hB'_nn
    (fun j hj => by
      have hm : MeasurableSet (Set.Ioi ((j : ℝ) * h)) := measurableSet_Ioi
      have heq : {ω | (j : ℝ) * h < X ω} = X ⁻¹' Set.Ioi ((j : ℝ) * h) := rfl
      rw [heq, hQ_X_eq hm]; exact hX_tail j hj)
    hB'_tail hk
  have hP_eq : P ((E₁ ∩ E₂) ∩ {ω | (k : ℝ) * h < X ω + Y ω})
      = P E₂ * Q (E₁ ∩ {ω | (k : ℝ) * h < X ω + Y ω}) := by
    have hm_s : NullMeasurableSet (E₁ ∩ {ω | (k : ℝ) * h < X ω + Y ω}) P :=
      hE1m.inter ((hXm.add hYm).nullMeasurable measurableSet_Ioi)
    rw [hQ_apply hm_s, ← mul_assoc, ENNReal.mul_inv_cancel hE2_0 hE2_fin, one_mul]
    congr 1; ext ω; simp only [Set.mem_inter_iff]; tauto
  have hscale_le : q₂ * abelGridConvRestr p₁ A B' k ≤ abelGridConvRestr2 p₁ p₂ A B k := by
    have hB0'_le : min (B 0) q₂ ≤ B 0 := min_le_left _ _
    have hBk'_le : min (B k) q₂ ≤ B k := min_le_left _ _
    unfold abelGridConvRestr abelGridConvRestr2
    split_ifs with h0
    · rw [mul_min_of_nonneg _ _ hq2_pos.le]
      refine min_le_min (by nlinarith) ?_
      have hmul : q₂ * (A 0 + p₁ * B' 0) = A 0 * q₂ + p₁ * min (B 0) q₂ := by
        dsimp only [B']; field_simp [hq2_pos.ne']
      rw [hmul]
      nlinarith [hA_nn 0 (Nat.zero_le N)]
    · rw [mul_min_of_nonneg _ _ hq2_pos.le]
      refine min_le_min (by nlinarith) ?_
      have hmul : q₂ * (p₁ * B' k + (1 - B' 0) * A k
            + ∑ j ∈ Finset.range k, max 0 (B' j - B' (j + 1)) * A (k - 1 - j))
          = p₁ * min (B k) q₂ + (q₂ - min (B 0) q₂) * A k
            + ∑ j ∈ Finset.range k, max 0 (min (B j) q₂ - min (B (j + 1)) q₂) * A (k - 1 - j) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        have ht1 : q₂ * (p₁ * B' k) = p₁ * min (B k) q₂ := by
          dsimp only [B']; field_simp [hq2_pos.ne']
        have ht2 : q₂ * ((1 - B' 0) * A k) = (q₂ - min (B 0) q₂) * A k := by
          dsimp only [B']; field_simp [hq2_pos.ne']
        have ht3 : ∀ j ∈ Finset.range k,
            q₂ * (max 0 (B' j - B' (j + 1)) * A (k - 1 - j))
              = max 0 (min (B j) q₂ - min (B (j + 1)) q₂) * A (k - 1 - j) := fun j _ => by
          rw [← mul_assoc, mul_max_of_nonneg _ _ hq2_pos.le, mul_zero]
          congr 2; dsimp only [B']; field_simp [hq2_pos.ne']
        rw [ht1, ht2, Finset.sum_congr rfl ht3]
      rw [hmul]
      have hmid : q₂ - min (B 0) q₂ ≤ p₂ - B 0 := by
        rcases le_total (B 0) q₂ with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith [hB_le 0 (Nat.zero_le N)]
      have hsum_le : ∑ j ∈ Finset.range k,
            max 0 (min (B j) q₂ - min (B (j + 1)) q₂) * A (k - 1 - j)
          ≤ ∑ j ∈ Finset.range k, max 0 (B j - B (j + 1)) * A (k - 1 - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hAj : 0 ≤ A (k - 1 - j) := hA_nn _ (by have := Finset.mem_range.1 hj; omega)
        refine mul_le_mul_of_nonneg_right ?_ hAj
        rcases le_total (B (j + 1)) q₂ with h | h
        · rw [min_eq_left h]; exact max_le_max_left 0 (by linarith [min_le_left (B j) q₂])
        · rw [min_eq_right h, max_eq_left (sub_nonpos.2 (min_le_right _ _))]
          exact le_max_left _ _
      nlinarith [hA_nn k hk]
  calc P ((E₁ ∩ E₂) ∩ {ω | (k : ℝ) * h < X ω + Y ω})
      = P E₂ * Q (E₁ ∩ {ω | (k : ℝ) * h < X ω + Y ω}) := hP_eq
    _ ≤ ENNReal.ofReal q₂ * ENNReal.ofReal (abelGridConvRestr p₁ A B' k) := by
        rw [hq2_eq]; exact mul_le_mul_right hQ_conv _
    _ = ENNReal.ofReal (q₂ * abelGridConvRestr p₁ A B' k) :=
        (ENNReal.ofReal_mul hq2_pos.le).symm
    _ ≤ ENNReal.ofReal (abelGridConvRestr2 p₁ p₂ A B k) :=
        ENNReal.ofReal_le_ofReal hscale_le

/-- Recursive `n`-coordinate restricted Abel grid convolution fold (`abelConvFin`):
folds `antiEnv` + `abelGridConvRestr2` across `n` independent coordinates with per-coordinate
restriction probability caps `pE : Fin n → ℝ` and grid tails `A : Fin n → ℕ → ℝ`. -/
def abelConvFin : ∀ (n : ℕ), (Fin n → ℝ) → (Fin n → ℕ → ℝ) → ℕ → ℝ
  | 0, _, _, _ => 0
  | 1, pE, A, k => antiEnv (fun j => min (pE 0) (A 0 j)) k
  | n + 2, pE, A, k =>
    let p_pref : ℝ := ∏ i : Fin (n + 1), pE i.castSucc
    let A_pref : ℕ → ℝ := abelConvFin (n + 1) (fun i => pE i.castSucc) (fun i => A i.castSucc)
    let A_last : ℕ → ℝ := fun j => min (pE (Fin.last (n + 1))) (A (Fin.last (n + 1)) j)
    antiEnv (abelGridConvRestr2 p_pref (pE (Fin.last (n + 1))) A_pref A_last) k

theorem abelConvFin_antitone : ∀ (n : ℕ) (pE : Fin n → ℝ) (A : Fin n → ℕ → ℝ) {i j : ℕ},
    i ≤ j → abelConvFin n pE A j ≤ abelConvFin n pE A i
  | 0, _, _, _, _, _ => le_rfl
  | 1, _, _, _, _, hij => antiEnv_antitone _ hij
  | _ + 2, _, _, _, _, hij => antiEnv_antitone _ hij

theorem abelConvFin_nonneg : ∀ (n : ℕ) {pE : Fin n → ℝ} {A : Fin n → ℕ → ℝ} {N : ℕ},
    (∀ i, 0 ≤ pE i) → (∀ i, ∀ j ≤ N, 0 ≤ A i j) →
    ∀ k ≤ N, 0 ≤ abelConvFin n pE A k
  | 0, _, _, _, _, _, _, _ => le_rfl
  | 1, pE, A, N, hp, hA, k, hk =>
    antiEnv_nonneg (N := N) (fun j hj => le_min (hp 0) (hA 0 j hj)) k hk
  | n + 2, pE, A, N, hp, hA, k, hk => by
    unfold abelConvFin; dsimp only
    have hp_pref : 0 ≤ ∏ i : Fin (n + 1), pE i.castSucc :=
      Finset.prod_nonneg fun i _ => hp i.castSucc
    have hA_pref : ∀ j ≤ N,
        0 ≤ abelConvFin (n + 1) (fun i => pE i.castSucc) (fun i => A i.castSucc) j :=
      abelConvFin_nonneg (n + 1) (fun i => hp i.castSucc) (fun i j hj => hA i.castSucc j hj)
    refine antiEnv_nonneg (N := N) (fun j hj => ?_) k hk
    exact abelGridConvRestr2_nonneg hj hp_pref (hp (Fin.last (n + 1))) hA_pref
      (le_min (hp _) (hA _ 0 (Nat.zero_le N))) (min_le_left _ _)
      (le_min (hp _) (hA _ j hj))

theorem abelConvFin_le : ∀ (n : ℕ) {pE : Fin n → ℝ} {A : Fin n → ℕ → ℝ},
    (∀ i, 0 ≤ pE i) → ∀ k : ℕ, abelConvFin n pE A k ≤ ∏ i : Fin n, pE i
  | 0, _, _, _, _ => by simp [abelConvFin]
  | 1, pE, A, _, k => by
    rw [Fin.prod_univ_one]
    exact antiEnv_le_const (min_le_left _ _) k
  | n + 2, pE, A, _, k => by
    rw [Fin.prod_univ_castSucc]
    exact antiEnv_le_const (abelGridConvRestr2_le 0) k

/-- **Soundness of `n`-coordinate restricted Abel convolution (`abelConvFin_sound`):**
for `n ≥ 1` mutually independent measurable pairs `(R i, Z i)` (`Z i ≥ 0` a.e.) with
`P (R i) ≤ ofReal (pE i)` and `P (R i ∩ {j * h < Z i}) ≤ ofReal (A i j)` for all `j ≤ N`:
`P ((⋂ i, R i) ∩ {k * h < ∑ i, Z i}) ≤ ofReal (abelConvFin n pE A k)` for every `k ≤ N`. -/
theorem abelConvFin_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ {n : ℕ} (_hn : 1 ≤ n) {R : Fin n → Set Ω} {Z : Fin n → Ω → ℝ}
      {pE : Fin n → ℝ} {A : Fin n → ℕ → ℝ} {h : ℝ} {N : ℕ},
      0 < h → (∀ i, MeasurableSet (R i)) → (∀ i, Measurable (Z i)) →
      (∀ i, ∀ᵐ ω ∂P, 0 ≤ Z i ω) →
      iIndepFun (fun i ω => ((R i).indicator (fun _ => (1 : ℝ)) ω, Z i ω)) P →
      (∀ i, 0 ≤ pE i) → (∀ i, P (R i) ≤ ENNReal.ofReal (pE i)) →
      (∀ i, ∀ j ≤ N, 0 ≤ A i j) →
      (∀ i, ∀ j ≤ N, P (R i ∩ {ω | (j : ℝ) * h < Z i ω}) ≤ ENNReal.ofReal (A i j)) →
      ∀ k ≤ N, P ((⋂ i : Fin n, R i) ∩ {ω | (k : ℝ) * h < ∑ i : Fin n, Z i ω})
        ≤ ENNReal.ofReal (abelConvFin n pE A k)
  | 0, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, _, R, Z, pE, A, h, N, hh, _, _, _, _, _, hPR, _, hZ_tail, k, hk => by
    have hset : (⋂ i : Fin 1, R i) ∩ {ω | (k : ℝ) * h < ∑ i : Fin 1, Z i ω}
        = R 0 ∩ {ω | (k : ℝ) * h < Z 0 ω} := by ext ω; simp
    rw [hset]
    exact antiEnv_sound hh (fun j hj => by
      rw [ENNReal.ofReal_min]
      exact le_min ((measure_mono Set.inter_subset_left).trans (hPR 0)) (hZ_tail 0 j hj)) k hk
  | n + 2, _, R, Z, pE, A, h, N, hh, hRm, hZm, hZnn, hind, hpE, hPR, hA_nn, hZ_tail, k, hk => by
    let R_pref : Set Ω := ⋂ i : Fin (n + 1), R i.castSucc
    let Z_pref : Ω → ℝ := fun ω => ∑ i : Fin (n + 1), Z i.castSucc ω
    let R_last : Set Ω := R (Fin.last (n + 1))
    let Z_last : Ω → ℝ := Z (Fin.last (n + 1))
    let p_pref : ℝ := ∏ i : Fin (n + 1), pE i.castSucc
    let A_pref : ℕ → ℝ := abelConvFin (n + 1) (fun i => pE i.castSucc) (fun i => A i.castSucc)
    let A_last : ℕ → ℝ := fun j => min (pE (Fin.last (n + 1))) (A (Fin.last (n + 1)) j)
    have hRpref_m : MeasurableSet R_pref := MeasurableSet.iInter fun i => hRm i.castSucc
    have hZpref_m : Measurable Z_pref := Finset.measurable_sum Finset.univ fun i _ => hZm i.castSucc
    have hZpref_nn : ∀ᵐ ω ∂P, 0 ≤ Z_pref ω := by
      filter_upwards [ae_all_iff.2 fun i : Fin (n + 1) => hZnn i.castSucc] with ω hω
      exact Finset.sum_nonneg fun i _ => hω i
    have hdisj : Disjoint (Finset.univ.image (Fin.castSucc : Fin (n + 1) → Fin (n + 2)))
        ({Fin.last (n + 1)} : Finset (Fin (n + 2))) :=
      Finset.disjoint_singleton_right.2 fun hmem => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
        have := congrArg Fin.val hi; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
    have hm_pair : ∀ i : Fin (n + 2),
        Measurable (fun ω => ((R i).indicator (fun _ => (1 : ℝ)) ω, Z i ω)) := fun i =>
      (measurable_const.indicator (hRm i)).prodMk (hZm i)
    let φ_pref : (∀ _ : Finset.univ.image (Fin.castSucc : Fin (n + 1) → Fin (n + 2)), ℝ × ℝ)
        → ℝ × ℝ := fun f =>
      (∏ i : Fin (n + 1), (f ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).1,
       ∑ i : Fin (n + 1), (f ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).2)
    let φ_last : (∀ _ : ({Fin.last (n + 1)} : Finset (Fin (n + 2))), ℝ × ℝ) → ℝ × ℝ :=
      fun f => f ⟨Fin.last (n + 1), Finset.mem_singleton_self _⟩
    have hm_φpref : Measurable φ_pref :=
      (Finset.measurable_prod _ fun (i : Fin (n + 1)) _ =>
        measurable_fst.comp (measurable_pi_apply _)).prodMk
      (Finset.measurable_sum _ fun (i : Fin (n + 1)) _ =>
        measurable_snd.comp (measurable_pi_apply _))
    have hm_φlast : Measurable φ_last := measurable_pi_apply _
    have hind_raw := (hind.indepFun_finset _ _ hdisj hm_pair).comp hm_φpref hm_φlast
    have hprod_ind : ∀ ω, (∏ i : Fin (n + 1), (R i.castSucc).indicator (fun _ => (1 : ℝ)) ω)
        = R_pref.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
      by_cases hmem : ω ∈ R_pref
      · rw [Set.indicator_of_mem hmem]
        exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (Set.mem_iInter.1 hmem i) _
      · rw [Set.indicator_of_notMem hmem]
        simp only [R_pref, Set.mem_iInter, not_forall] at hmem
        obtain ⟨i₀, hi₀⟩ := hmem
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    have hind_pair : IndepFun (fun ω => (R_pref.indicator (fun _ => (1 : ℝ)) ω, Z_pref ω))
        (fun ω => (R_last.indicator (fun _ => (1 : ℝ)) ω, Z_last ω)) P := by
      have heq1 : (φ_pref ∘ fun ω (i : Finset.univ.image (Fin.castSucc : Fin (n + 1) → Fin (n + 2)))
            => ((R i.1).indicator (fun _ => (1 : ℝ)) ω, Z i.1 ω))
          = fun ω => (R_pref.indicator (fun _ => (1 : ℝ)) ω, Z_pref ω) :=
        funext fun ω => Prod.ext (hprod_ind ω) rfl
      have heq2 : (φ_last ∘ fun ω (i : ({Fin.last (n + 1)} : Finset (Fin (n + 2))))
            => ((R i.1).indicator (fun _ => (1 : ℝ)) ω, Z i.1 ω))
          = fun ω => (R_last.indicator (fun _ => (1 : ℝ)) ω, Z_last ω) := rfl
      simpa only [heq1, heq2] using hind_raw
    have hPR_pref : P R_pref ≤ ENNReal.ofReal p_pref := by
      have hind_R : iIndepFun (fun (i : Fin (n + 1)) ω =>
            (R i.castSucc).indicator (fun _ => (1 : ℝ)) ω) P :=
        (hind.precomp (Fin.castSucc_injective (n + 1))).comp (fun _ => Prod.fst)
          (fun _ => measurable_fst)
      have hpre_eq : R_pref = ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          (fun ω => (R i.castSucc).indicator (fun _ => (1 : ℝ)) ω) ⁻¹' {1} := by
        ext ω; simp only [R_pref, Set.mem_iInter, Finset.mem_univ, forall_true_left,
          Set.mem_preimage, Set.mem_singleton_iff]
        refine forall_congr' fun i => ?_
        by_cases hi : ω ∈ R i.castSucc <;> simp [hi]
      rw [hpre_eq, iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind_R Finset.univ
        (sets := fun _ => {1}) (fun _ _ => measurableSet_singleton 1)]
      have hprod_p : ENNReal.ofReal p_pref = ∏ i : Fin (n + 1), ENNReal.ofReal (pE i.castSucc) :=
        ENNReal.ofReal_prod_of_nonneg fun i _ => hpE i.castSucc
      rw [hprod_p]
      refine Finset.prod_le_prod fun i _ => ?_
      have heq_i : ((fun ω => (R i.castSucc).indicator (fun _ => (1 : ℝ)) ω) ⁻¹' {1})
          = R i.castSucc := by
        ext ω; by_cases hi : ω ∈ R i.castSucc <;> simp [hi]
      rw [heq_i]; exact hPR i.castSucc
    have hpref_tail : ∀ j ≤ N, P (R_pref ∩ {ω | (j : ℝ) * h < Z_pref ω})
        ≤ ENNReal.ofReal (A_pref j) := fun j hj =>
      abelConvFin_sound (Nat.succ_pos n) hh (fun i => hRm i.castSucc) (fun i => hZm i.castSucc)
        (fun i => hZnn i.castSucc) (hind.precomp (Fin.castSucc_injective (n + 1)))
        (fun i => hpE i.castSucc) (fun i => hPR i.castSucc)
        (fun i l hl => hA_nn i.castSucc l hl) (fun i l hl => hZ_tail i.castSucc l hl) j hj
    have hlast_tail : ∀ j ≤ N, P (R_last ∩ {ω | (j : ℝ) * h < Z_last ω})
        ≤ ENNReal.ofReal (A_last j) := fun j hj => by
      dsimp only [A_last]; rw [ENNReal.ofReal_min]
      exact le_min ((measure_mono Set.inter_subset_left).trans (hPR _)) (hZ_tail _ j hj)
    have hR_eq : (⋂ i : Fin (n + 2), R i) = R_pref ∩ R_last := by
      ext ω; simp only [R_pref, R_last, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ']
    have hZ_eq : ∀ ω, (∑ i : Fin (n + 2), Z i ω) = Z_pref ω + Z_last ω := fun ω =>
      Fin.sum_univ_castSucc (fun i => Z i ω)
    have hset_eq : (⋂ i : Fin (n + 2), R i) ∩ {ω | (k : ℝ) * h < ∑ i : Fin (n + 2), Z i ω}
        = (R_pref ∩ R_last) ∩ {ω | (k : ℝ) * h < Z_pref ω + Z_last ω} := by
      rw [hR_eq]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, hZ_eq ω]
    rw [hset_eq]
    have hp_pref_nn : 0 ≤ p_pref := Finset.prod_nonneg fun i _ => hpE i.castSucc
    refine antiEnv_sound hh (fun j hj => ?_) k hk
    exact abelGridConvRestr2_sound_aem hRpref_m.nullMeasurableSet (hRm _).nullMeasurableSet
      hZpref_m.aemeasurable (hZm _).aemeasurable hZpref_nn (hZnn _) hind_pair hh hp_pref_nn
      (hpE _) hPR_pref (hPR _)
      (fun l hl => abelConvFin_nonneg (n + 1) (fun i => hpE i.castSucc)
        (fun i m hm => hA_nn i.castSucc m hm) l hl)
      (fun l _ => abelConvFin_le (n + 1) (fun i => hpE i.castSucc) l)
      (fun l₁ l₂ hl _ => abelConvFin_antitone (n + 1) _ _ hl)
      (fun l hl => le_min (hpE _) (hA_nn _ l hl))
      (fun l _ => min_le_left _ _)
      hpref_tail hlast_tail hj

end MultiAbel

/-! ## Section 2 — 3-Tier Centered `ChosenMessage` Peeling -/

section Chosen3Tier

private theorem sum_measure_inter_partition₀_c {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (E : Set Ω) (B : ι → Set Ω) (hBm : ∀ i, NullMeasurableSet (B i) P)
    (hBdisj : Pairwise fun i j => Disjoint (B i) (B j)) (hBuniv : (⋃ i, B i) = Set.univ) :
    ∑ i : ι, P (E ∩ B i) = P E := by
  classical
  have haux : ∀ s : Finset ι, ∑ i ∈ s, P (E ∩ B i) = P (E ∩ ⋃ i ∈ s, B i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
        Set.disjoint_iUnion₂_right.2 fun i hi => hBdisj (fun h => ha (h ▸ hi))
      have hunion : E ∩ ⋃ i ∈ insert a s, B i = (E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        constructor
        · rintro ⟨hE, i, rfl | his, hBi⟩
          · exact Or.inl ⟨hE, hBi⟩
          · exact Or.inr ⟨hE, i, his, hBi⟩
        · rintro (⟨hE, hBa⟩ | ⟨hE, i, his, hBi⟩)
          · exact ⟨hE, a, Or.inl rfl, hBa⟩
          · exact ⟨hE, i, Or.inr his, hBi⟩
      rw [hunion]
      have hsplit := measure_inter_add_sdiff₀ ((E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i)) (hBm a)
      have hL : ((E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i)) ∩ B a = E ∩ B a := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨hE, _⟩ | ⟨hE, _⟩, hBa⟩ <;> exact ⟨hE, hBa⟩
        · rintro ⟨hE, hBa⟩; exact ⟨Or.inl ⟨hE, hBa⟩, hBa⟩
      have hR : ((E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i)) \ B a = E ∩ ⋃ i ∈ s, B i := by
        ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨_, hBa⟩ | h2, hnBa⟩
          · exact absurd hBa hnBa
          · exact h2
        · rintro ⟨hE, i, hi, hBi⟩
          exact ⟨Or.inr ⟨hE, i, hi, hBi⟩, fun hBa =>
            Set.disjoint_left.1 hdisj hBa (Set.mem_iUnion₂.2 ⟨i, hi, hBi⟩)⟩
      rw [hL, hR] at hsplit; exact hsplit
  rw [haux Finset.univ]
  have : (⋃ i ∈ (Finset.univ : Finset ι), B i) = Set.univ := by simpa using hBuniv
  rw [this, Set.inter_univ]

/-- Closed-form MGF upper bound for 3-tier centered `ChosenMessage` peeling:
equals `chosenBinomGeomBound` times the deterministic Tier-2 (`EvRevDrop`) factor
`exp (M_d * p_2 * (exp (θ * a_2) - 1))`. -/
def chosenBinomGeom3Bound {ι : Type} [Fintype ι] {n_f : ℕ}
    (pf : Fin n_f → ℝ) (p_x a_x : ι → ℝ) (p_y a_y : ℝ) (N M_d : ℕ)
    (p_2 a_2 θ t_thr : ℝ) : ℝ :=
  chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N)
    * Real.exp ((M_d : ℝ) * p_2 * (Real.exp (θ * a_2) - 1))

theorem chosenBinomGeom3Bound_nonneg {ι : Type} [Fintype ι] {n_f : ℕ}
    {pf : Fin n_f → ℝ} {p_x a_x : ι → ℝ} {p_y a_y : ℝ} {N M_d : ℕ}
    {p_2 a_2 θ t_thr : ℝ}
    (hpf : ∀ r, 0 ≤ pf r) (hpx : ∀ i, 0 ≤ p_x i) (hax : ∀ i, 0 ≤ a_x i)
    (hpy : 0 ≤ p_y) (hay : 0 ≤ a_y) (hθ : 0 ≤ θ) :
    0 ≤ chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p_2 a_2 θ t_thr :=
  mul_nonneg (chosenBinomGeomBound_nonneg hpf hpx hax hpy hay hθ) (Real.exp_pos _).le

private def tierWt (a₁ a₂ a₃ θ : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Real.exp (θ * a₁) - 1
  | ⟨2, _⟩ => Real.exp (θ * a₂) - 1
  | ⟨3, _⟩ => Real.exp (θ * a₃) - 1

private theorem tierWt_nonneg {a₁ a₂ a₃ θ : ℝ} (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (ha3 : 0 ≤ a₃)
    (hθ : 0 ≤ θ) (s : Fin 4) : 0 ≤ tierWt a₁ a₂ a₃ θ s := by
  fin_cases s
  · exact zero_le_one
  · exact sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha1))
  · exact sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha2))
  · exact sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha3))

private def tierSet {M_d : ℕ} (A₁ A₂ A₃ : Fin M_d → Set (ℝ × Bool)) (k : Fin M_d) :
    Fin 4 → Set (ℝ × Bool)
  | ⟨0, _⟩ => Set.univ
  | ⟨1, _⟩ => A₁ k
  | ⟨2, _⟩ => A₂ k
  | ⟨3, _⟩ => A₃ k

private def tierProb {M_d : ℕ} (p₁ p₂ p₃ : Fin M_d → ℝ) (k : Fin M_d) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => p₁ k
  | ⟨2, _⟩ => p₂ k
  | ⟨3, _⟩ => p₃ k

open Classical in
private theorem exp_three_tier_le {a₁ a₂ a₃ θ : ℝ} (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (ha3 : 0 ≤ a₃)
    (hθ : 0 ≤ θ) (P₁ P₂ P₃ : Prop) :
    Real.exp (θ * (if P₃ then a₃ else if P₂ then a₂ else if P₁ then a₁ else 0))
      ≤ ∑ s : Fin 4, tierWt a₁ a₂ a₃ θ s
          * (if match s with
                | ⟨0, _⟩ => True | ⟨1, _⟩ => P₁ | ⟨2, _⟩ => P₂ | ⟨3, _⟩ => P₃
              then (1 : ℝ) else 0) := by
  have h1 : 0 ≤ Real.exp (θ * a₁) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha1))
  have h2 : 0 ≤ Real.exp (θ * a₂) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha2))
  have h3 : 0 ≤ Real.exp (θ * a₃) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha3))
  rw [Fin.sum_univ_four]
  simp only [tierWt, ↓reduceIte, mul_one]
  by_cases hp3 : P₃
  · simp only [hp3, ↓reduceIte, mul_one]
    have ht1 : 0 ≤ (Real.exp (θ * a₁) - 1) * (if P₁ then (1 : ℝ) else 0) :=
      mul_nonneg h1 (by split_ifs <;> norm_num)
    have ht2 : 0 ≤ (Real.exp (θ * a₂) - 1) * (if P₂ then (1 : ℝ) else 0) :=
      mul_nonneg h2 (by split_ifs <;> norm_num)
    linarith
  · simp only [hp3, ↓reduceIte, mul_zero, add_zero]
    by_cases hp2 : P₂
    · simp only [hp2, ↓reduceIte, mul_one]
      have ht1 : 0 ≤ (Real.exp (θ * a₁) - 1) * (if P₁ then (1 : ℝ) else 0) :=
        mul_nonneg h1 (by split_ifs <;> norm_num)
      linarith
    · simp only [hp2, ↓reduceIte, mul_zero, add_zero]
      by_cases hp1 : P₁ <;> simp [hp1]

private theorem lintegral_finset_sum_aem_c {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (P : Measure Ω) (s : Finset α) (g : α → Ω → ℝ≥0∞) (hg : ∀ a ∈ s, AEMeasurable (g a) P) :
    ∫⁻ ω, ∑ a ∈ s, g a ω ∂P = ∑ a ∈ s, ∫⁻ ω, g a ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω => ∑ b ∈ insert a s, g b ω) = fun ω => g a ω + ∑ b ∈ s, g b ω :=
      funext fun ω => Finset.sum_insert ha
    rw [h1, lintegral_add_left' (hg a (Finset.mem_insert_self a s)),
      Finset.sum_insert ha, ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]

private theorem aemeasurable_finset_sum_c {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (P : Measure Ω) (s : Finset α) (g : α → Ω → ℝ≥0∞) (hg : ∀ a ∈ s, AEMeasurable (g a) P) :
    AEMeasurable (fun ω => ∑ a ∈ s, g a ω) P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω => ∑ b ∈ insert a s, g b ω) = fun ω => g a ω + ∑ b ∈ s, g b ω :=
      funext fun ω => Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem finset_prod_one_add_c {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.2 fun t ht1 ht2 => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ht2
        exact ha (Finset.mem_powerset.1 ht1 (Finset.mem_insert_self a u))),
      Finset.sum_image (fun u hu v hv huv => by
        have hau : a ∉ u := fun h => ha (Finset.mem_powerset.1 hu h)
        have hav : a ∉ v := fun h => ha (Finset.mem_powerset.1 hv h)
        simpa [Finset.erase_insert hau, Finset.erase_insert hav] using congrArg (·.erase a) huv)]
    have hmul : ∑ u ∈ s.powerset, ∏ i ∈ insert a u, f i
        = f a * ∑ u ∈ s.powerset, ∏ i ∈ u, f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => Finset.prod_insert fun h =>
        ha (Finset.mem_powerset.1 hu h)
    rw [hmul]; ring

private theorem geom_pow_eq_one_add_sum_c (u : ℝ) {N c : ℕ} (hc : c ≤ N) :
    u ^ c = 1 + ∑ k : Fin N, if k.1 + 1 ≤ c then (u - 1) * u ^ k.1 else 0 := by
  have h1 : ∑ k : Fin N, (if k.1 + 1 ≤ c then (u - 1) * u ^ k.1 else 0)
      = ∑ k ∈ Finset.range c, (u ^ (k + 1) - u ^ k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 ≤ c then (u - 1) * u ^ k else 0) N]
    have hsplit : Finset.range N = Finset.range c ∪ Finset.Ico c N := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range c) (Finset.Ico c N) :=
      Finset.disjoint_left.2 fun k hk1 hk2 => by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ k ∈ Finset.Ico c N, (if k + 1 ≤ c then (u - 1) * u ^ k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have := (Finset.mem_Ico.1 hk).1
        rw [ite_eq_right (by omega)]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [ite_eq_left (by omega : k + 1 ≤ c), pow_succ]; ring
  rw [h1, Finset.sum_range_sub (fun k => u ^ k) c, pow_zero]; ring

open Classical in
/-- Fixed-profile 3-tier `ChosenMessage` peeling against any `MaskInvariant` event `F`:
simultaneously peels `xf` (forced), `x` (heterogeneous Binomial), `y` (geometric chain), and
`z` (3-tier weighted messages with fixed measurable sets `A₁ k, A₂ k, A₃ k`). -/
theorem measure_chosen_binom_geom_3tier_fixed_le {H : Type} {R : ℕ} [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d)
    {n_f N M_d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (xf : Fin n_f → ChosenMessage q) (Af : Fin n_f → Set (ℝ × Bool)) (pf : Fin n_f → ℝ)
    (hAf : ∀ r, MeasurableSet (Af r)) (hpf_nn : ∀ r, 0 ≤ pf r)
    (hpf : ∀ r, drawLaw f (xf r).link (Af r) ≤ ENNReal.ofReal (pf r))
    (x : ι → ChosenMessage q) (A : ι → Set (ℝ × Bool)) (p_x a_x : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hpx_nn : ∀ i, 0 ≤ p_x i) (hax_nn : ∀ i, 0 ≤ a_x i)
    (hpx : ∀ i, drawLaw f (x i).link (A i) ≤ ENNReal.ofReal (p_x i))
    (y : Fin N → ChosenMessage q) (B_y : Fin N → Set (ℝ × Bool)) (p_y a_y : ℝ)
    (hBy : ∀ k, MeasurableSet (B_y k)) (hpy_nn : 0 ≤ p_y) (hay_nn : 0 ≤ a_y)
    (hpy : ∀ k, drawLaw f (y k).link (B_y k) ≤ ENNReal.ofReal p_y)
    (z : Fin M_d → ChosenMessage q)
    (A₁ A₂ A₃ : Fin M_d → Set (ℝ × Bool)) (p₁ p₂ p₃ : Fin M_d → ℝ) (a₁ a₂ a₃ : ℝ)
    (hA1 : ∀ k, MeasurableSet (A₁ k)) (hA2 : ∀ k, MeasurableSet (A₂ k))
    (hA3 : ∀ k, MeasurableSet (A₃ k))
    (hp1_nn : ∀ k, 0 ≤ p₁ k) (hp2_nn : ∀ k, 0 ≤ p₂ k) (hp3_nn : ∀ k, 0 ≤ p₃ k)
    (ha1_nn : 0 ≤ a₁) (ha2_nn : 0 ≤ a₂) (ha3_nn : 0 ≤ a₃)
    (hp1 : ∀ k, drawLaw f (z k).link (A₁ k) ≤ ENNReal.ofReal (p₁ k))
    (hp2 : ∀ k, drawLaw f (z k).link (A₂ k) ≤ ENNReal.ofReal (p₂ k))
    (hp3 : ∀ k, drawLaw f (z k).link (A₃ k) ≤ ENNReal.ofReal (p₃ k))
    (hdis : ∀ u v : Fin n_f ⊕ (ι ⊕ Fin M_d) ⊕ Fin N, u ≠ v → ∀ t,
      Disjoint ((Sum.elim xf (Sum.elim (Sum.elim x z) y) u).isAt t)
        ((Sum.elim xf (Sum.elim (Sum.elim x z) y) v).isAt t))
    (C : Draw H R → ℕ) (hC_le : ∀ d, C d ≤ N)
    (hC_chain : ∀ d (k : Fin N), k.1 + 1 ≤ C d →
      ∀ j : Fin N, j.1 ≤ k.1 → d ∈ (y j).sentIn Set.univ (B_y j))
    {F : Set (Draw H R)} (hF : MaskInvariant F)
    {θ : ℝ} (hθ : 0 ≤ θ) (t_thr : ℝ) :
    P {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
        ∧ t_thr ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            + (C (D ω) : ℝ) * a_y
            + ∑ k : Fin M_d,
                if D ω ∈ (z k).sentIn Set.univ (A₃ k) then a₃
                else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
                else if D ω ∈ (z k).sentIn Set.univ (A₁ k) then a₁ else 0}
      ≤ ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N)
          * ∏ k : Fin M_d, (1 + p₁ k * (Real.exp (θ * a₁) - 1)
              + p₂ k * (Real.exp (θ * a₂) - 1) + p₃ k * (Real.exp (θ * a₃) - 1)))
          * P {ω | D ω ∈ F} := by
  let κ := Fin n_f ⊕ (ι ⊕ Fin M_d) ⊕ Fin N
  let allX : κ → ChosenMessage q := Sum.elim xf (Sum.elim (Sum.elim x z) y)
  let wtX : Finset ι → ℝ := fun S => ∏ i ∈ S, (Real.exp (θ * a_x i) - 1)
  let wtY : Option (Fin N) → ℝ := fun opt => match opt with
    | none => 1 | some k => (Real.exp (θ * a_y) - 1) * Real.exp (θ * a_y) ^ k.1
  let wtZ : (Fin M_d → Fin 4) → ℝ := fun σ => ∏ k : Fin M_d, tierWt a₁ a₂ a₃ θ (σ k)
  have hwtX_nn : ∀ S, 0 ≤ wtX S := fun S =>
    Finset.prod_nonneg fun i _ => sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ (hax_nn i)))
  have hwtY_nn : ∀ opt : Option (Fin N), 0 ≤ wtY opt
    | none => zero_le_one
    | some k => mul_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ hay_nn)))
        (pow_nonneg (Real.exp_pos _).le _)
  have hwtZ_nn : ∀ σ, 0 ≤ wtZ σ := fun σ =>
    Finset.prod_nonneg fun k _ => tierWt_nonneg ha1_nn ha2_nn ha3_nn hθ (σ k)
  let setU : Finset ι → Option (Fin N) → (Fin M_d → Fin 4) → Finset κ := fun S opt σ =>
    (Finset.univ.image Sum.inl)
      ∪ (S.image fun i => Sum.inr (Sum.inl (Sum.inl i)))
      ∪ ((Finset.univ.filter fun k : Fin M_d => σ k ≠ 0).image
          fun k => Sum.inr (Sum.inl (Sum.inr k)))
      ∪ match opt with
        | none => ∅
        | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
            fun j => Sum.inr (Sum.inr j)
  let allA : (Fin M_d → Fin 4) → κ → Set (ℝ × Bool) := fun σ =>
    Sum.elim Af (Sum.elim (Sum.elim A (fun k => tierSet A₁ A₂ A₃ k (σ k))) B_y)
  let allP : (Fin M_d → Fin 4) → κ → ℝ≥0∞ := fun σ =>
    Sum.elim (fun r => ENNReal.ofReal (pf r))
      (Sum.elim (Sum.elim (fun i => ENNReal.ofReal (p_x i))
        (fun k => ENNReal.ofReal (tierProb p₁ p₂ p₃ k (σ k))))
        (fun _ => ENNReal.ofReal p_y))
  have hallA : ∀ σ u, MeasurableSet (allA σ u) := fun σ u => by
    rcases u with r | (i | k) | j
    · exact hAf r
    · exact hA i
    · dsimp only [allA, Sum.elim_inr, Sum.elim_inl, tierSet]
      generalize σ k = s
      fin_cases s
      · exact MeasurableSet.univ
      · exact hA1 k
      · exact hA2 k
      · exact hA3 k
    · exact hBy j
  have hallP : ∀ σ u, drawLaw f (allX u).link (allA σ u) ≤ allP σ u := fun σ u => by
    rcases u with r | (i | k) | j
    · exact hpf r
    · exact hpx i
    · dsimp only [allA, allP, allX, Sum.elim_inr, Sum.elim_inl, tierSet, tierProb]
      generalize σ k = s
      fin_cases s
      · have _ : IsProbabilityMeasure (f.pktJitterLaw (z k).link.1 (z k).link.2) :=
          f.pktJitterLaw_prob _ _
        have _ : IsProbabilityMeasure (drawLaw f (z k).link) := by
          unfold drawLaw; infer_instance
        rw [ENNReal.ofReal_one]; exact prob_le_one
      · exact hp1 k
      · exact hp2 k
      · exact hp3 k
    · exact hpy j
  let E_term : Finset ι → Option (Fin N) → (Fin M_d → Fin 4) → Set Ω := fun S opt σ =>
    {ω | D ω ∈ F ∧ ∀ u ∈ setU S opt σ, D ω ∈ (allX u).sentIn Set.univ (allA σ u)}
  let E_tgt : Set Ω :=
    {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
      ∧ t_thr ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
          + (C (D ω) : ℝ) * a_y
          + ∑ k : Fin M_d,
              if D ω ∈ (z k).sentIn Set.univ (A₃ k) then a₃
              else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
              else if D ω ∈ (z k).sentIn Set.univ (A₁ k) then a₁ else 0}
  let idx := Finset ι × Option (Fin N) × (Fin M_d → Fin 4)
  let wtAll : idx → ℝ := fun p => wtX p.1 * wtY p.2.1 * wtZ p.2.2
  have hwtAll_nn : ∀ p : idx, 0 ≤ wtAll p := fun p =>
    mul_nonneg (mul_nonneg (hwtX_nn p.1) (hwtY_nn p.2.1)) (hwtZ_nn p.2.2)
  let f_rhs : Ω → ℝ≥0∞ := fun ω =>
    ∑ p : idx, ENNReal.ofReal (wtAll p) * (E_term p.1 p.2.1 p.2.2).indicator (1 : Ω → ℝ≥0∞) ω
  have hcov_f : E_tgt ⊆ {ω | ENNReal.ofReal (Real.exp (θ * t_thr)) ≤ f_rhs ω} := by
    intro ω ⟨hFω, hfor, hge⟩
    have hexp_le : Real.exp (θ * t_thr)
        ≤ Real.exp (θ * ∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
          * Real.exp (θ * ((C (D ω) : ℝ) * a_y))
          * Real.exp (θ * ∑ k : Fin M_d,
              if D ω ∈ (z k).sentIn Set.univ (A₃ k) then a₃
              else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
              else if D ω ∈ (z k).sentIn Set.univ (A₁ k) then a₁ else 0) := by
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hge hθ)
    have hbin : Real.exp (θ * ∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
        = ∑ S : Finset ι, wtX S
            * (if ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Real.exp_sum]
      have hfac : ∀ i : ι,
          Real.exp (θ * if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            = 1 + if D ω ∈ (x i).sentIn Set.univ (A i) then Real.exp (θ * a_x i) - 1 else 0 :=
        fun i => by by_cases h : D ω ∈ (x i).sentIn Set.univ (A i) <;> simp [h]
      simp_rw [hfac]; rw [finset_prod_one_add_c, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hall : ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i)
      · rw [ite_eq_left hall, mul_one]
        exact Finset.prod_congr rfl fun i hi => ite_eq_left (hall i hi)
      · rw [ite_eq_right hall, mul_zero]
        push Not at hall; obtain ⟨i₀, hi₀S, hi₀⟩ := hall
        exact Finset.prod_eq_zero hi₀S (ite_eq_right hi₀)
    let okOpt : Option (Fin N) → Prop := fun opt =>
      match opt with | none => True | some k => k.1 + 1 ≤ C (D ω)
    have hgeom : Real.exp (θ * ((C (D ω) : ℝ) * a_y))
        = ∑ opt : Option (Fin N), wtY opt * (if okOpt opt then (1 : ℝ) else 0) := by
      have hpow : Real.exp (θ * ((C (D ω) : ℝ) * a_y)) = (Real.exp (θ * a_y)) ^ C (D ω) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hpow, geom_pow_eq_one_add_sum_c (Real.exp (θ * a_y)) (hC_le (D ω)), Fintype.sum_option]
      dsimp only [okOpt, wtY]; simp only [↓reduceIte, mul_one]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.1 + 1 ≤ C (D ω) <;> simp [hk]
    let okZ : (Fin M_d → Fin 4) → Prop := fun σ => ∀ k : Fin M_d,
      match σ k with
      | ⟨0, _⟩ => True
      | ⟨1, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₁ k)
      | ⟨2, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₂ k)
      | ⟨3, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₃ k)
    have htier : Real.exp (θ * ∑ k : Fin M_d,
            if D ω ∈ (z k).sentIn Set.univ (A₃ k) then a₃
            else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
            else if D ω ∈ (z k).sentIn Set.univ (A₁ k) then a₁ else 0)
        ≤ ∑ σ : Fin M_d → Fin 4, wtZ σ * (if okZ σ then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Real.exp_sum]
      calc ∏ k : Fin M_d, Real.exp (θ *
              if D ω ∈ (z k).sentIn Set.univ (A₃ k) then a₃
              else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
              else if D ω ∈ (z k).sentIn Set.univ (A₁ k) then a₁ else 0)
          ≤ ∏ k : Fin M_d, ∑ s : Fin 4, tierWt a₁ a₂ a₃ θ s * (if match s with
                | ⟨0, _⟩ => True
                | ⟨1, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₁ k)
                | ⟨2, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₂ k)
                | ⟨3, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₃ k) then (1 : ℝ) else 0) :=
            Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k _ =>
              exp_three_tier_le ha1_nn ha2_nn ha3_nn hθ _ _ _
        _ = ∑ σ : Fin M_d → Fin 4, ∏ k : Fin M_d, tierWt a₁ a₂ a₃ θ (σ k) * (if match σ k with
                | ⟨0, _⟩ => True
                | ⟨1, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₁ k)
                | ⟨2, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₂ k)
                | ⟨3, _⟩ => D ω ∈ (z k).sentIn Set.univ (A₃ k) then (1 : ℝ) else 0) :=
            Fintype.prod_sum _
        _ = ∑ σ : Fin M_d → Fin 4, wtZ σ * (if okZ σ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            by_cases hok : okZ σ
            · rw [ite_eq_left hok]
              exact Finset.prod_eq_one fun k _ => ite_eq_left (hok k)
            · rw [ite_eq_right hok]
              simp only [okZ, not_forall] at hok
              obtain ⟨k₀, hk₀⟩ := hok
              exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)
    have hreal : Real.exp (θ * t_thr)
        ≤ ∑ p : idx, wtAll p * (if ω ∈ E_term p.1 p.2.1 p.2.2 then (1 : ℝ) else 0) := by
      have h1 : Real.exp (θ * t_thr)
          ≤ (∑ S : Finset ι, wtX S * (if ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i) then 1 else 0))
            * (∑ opt : Option (Fin N), wtY opt * (if okOpt opt then 1 else 0))
            * (∑ σ : Fin M_d → Fin 4, wtZ σ * (if okZ σ then 1 else 0)) := by
        have hpos12 : 0 ≤ Real.exp (θ * ∑ i : ι,
              if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            * Real.exp (θ * ((C (D ω) : ℝ) * a_y)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left htier hpos12
        exact (hexp_le.trans hmul).trans_eq (by rw [hbin, hgeom])
      refine h1.trans ?_
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun opt _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← mul_assoc]
      by_cases hgood : (∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i)) ∧ okOpt opt ∧ okZ σ
      · have hmem : ω ∈ E_term S opt σ := by
          refine ⟨hFω, fun u hu => ?_⟩
          simp only [setU, Finset.mem_union] at hu
          rcases hu with ((hfu | hsu) | hzu) | hoptu
          · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hfu; exact hfor r
          · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hsu; exact hgood.1 i hiS
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hzu
            have hne : σ k ≠ 0 := (Finset.mem_filter.1 hk).2
            have hok := hgood.2.2 k
            dsimp only [allX, allA, Sum.elim_inr, Sum.elim_inl, tierSet]
            generalize hsk : σ k = s at hne hok ⊢
            fin_cases s
            · exact absurd rfl hne
            · exact hok
            · exact hok
            · exact hok
          · cases opt with
            | none => simp at hoptu
            | some k =>
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hoptu
              exact hC_chain (D ω) k hgood.2.1 j (Finset.mem_filter.1 hj).2
        simp only [ite_eq_left hgood.1, hgood.2.1, hgood.2.2, hmem, ↓reduceIte, mul_one, wtAll]
        exact le_rfl
      · have hzero : (if ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i) then (1 : ℝ) else 0)
            * (if okOpt opt then (1 : ℝ) else 0) * (if okZ σ then (1 : ℝ) else 0) = 0 := by
          by_cases h1 : ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i)
          · by_cases h2 : okOpt opt
            · have h3 : ¬ okZ σ := fun h3 => hgood ⟨h1, h2, h3⟩
              simp [h3]
            · simp [h2]
          · simp [h1]
        have hlhs0 : wtX S * (if ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i) then (1 : ℝ) else 0)
              * (wtY opt * (if okOpt opt then (1 : ℝ) else 0))
              * (wtZ σ * (if okZ σ then (1 : ℝ) else 0)) = 0 := by
          calc _ = wtAll (S, opt, σ)
                * ((if ∀ i ∈ S, D ω ∈ (x i).sentIn Set.univ (A i) then (1 : ℝ) else 0)
                  * (if okOpt opt then (1 : ℝ) else 0) * (if okZ σ then (1 : ℝ) else 0)) := by
                  dsimp only [wtAll]; ring
            _ = 0 := by rw [hzero, mul_zero]
        rw [hlhs0]
        exact mul_nonneg (hwtAll_nn (S, opt, σ)) (by split_ifs <;> norm_num)
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
      mul_nonneg (hwtAll_nn p) (by split_ifs <;> norm_num))]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hmem : ω ∈ E_term p.1 p.2.1 p.2.2
    · rw [ite_eq_left hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_one]
    · rw [ite_eq_right hmem, Set.indicator_of_notMem hmem, mul_zero, mul_zero, ENNReal.ofReal_zero]
  have hsentM : ∀ σ u, MeasurableSet ((allX u).sentIn Set.univ (allA σ u)) := fun σ u => by
    have heq : (allX u).sentIn Set.univ (allA σ u)
        = ⋃ t : T, (allX u).isAt t
            ∩ {d | drawOf (allX u).link (q t d (allX u).link) d ∈ allA σ u} := by
      ext d; simp [ChosenMessage.sentIn]
    rw [heq]
    refine MeasurableSet.iUnion fun t => ((allX u).known t).measurable.inter ?_
    have hdraw : Measurable fun d : Draw H R => drawOf (allX u).link (q t d (allX u).link) d :=
      (measurable_from_prod_countable_left (f := fun p : Draw H R × ℕ =>
        drawOf (allX u).link p.2 p.1) fun n => measurable_drawOf (allX u).link n).comp
        (measurable_id.prodMk ((measurable_pi_apply (allX u).link).comp (hqm t)))
    exact hdraw (hallA σ u)
  have hm_term : ∀ p : idx, NullMeasurableSet (E_term p.1 p.2.1 p.2.2) P := fun p => by
    have hEq : E_term p.1 p.2.1 p.2.2 = D ⁻¹' (F ∩ ⋂ u ∈ setU p.1 p.2.1 p.2.2,
        (allX u).sentIn Set.univ (allA p.2.2 u)) := by ext ω; simp [E_term]
    rw [hEq]
    exact hD.aemeasurable.nullMeasurable
      (hF.1.inter (Finset.measurableSet_biInter _ fun u _ => hsentM p.2.2 u))
  have hf_term_aem : ∀ p : idx,
      AEMeasurable (fun ω => ENNReal.ofReal (wtAll p)
        * (E_term p.1 p.2.1 p.2.2).indicator (1 : Ω → ℝ≥0∞) ω) P := fun p =>
    aemeasurable_const.mul (aemeasurable_const.indicator₀ (hm_term p))
  have hf_aem : AEMeasurable f_rhs P :=
    aemeasurable_finset_sum_c P Finset.univ _ fun p _ => hf_term_aem p
  have hint_le : ENNReal.ofReal (Real.exp (θ * t_thr)) * P E_tgt
      ≤ ∑ p : idx, ENNReal.ofReal (wtAll p) * P (E_term p.1 p.2.1 p.2.2) := by
    refine (mul_le_mul_right (measure_mono hcov_f) _).trans
      ((mul_meas_ge_le_lintegral₀ hf_aem _).trans_eq ?_)
    dsimp only [f_rhs]
    rw [lintegral_finset_sum_aem_c P Finset.univ _ fun p _ => hf_term_aem p]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1eq : (1 : Ω → ℝ≥0∞) = fun _ => (1 : ℝ≥0∞) := rfl
    rw [h1eq, lintegral_const_mul'' _ (aemeasurable_const.indicator₀ (hm_term p)),
      lintegral_indicator₀ (hm_term p), setLIntegral_one]
  have hprod_setU : ∀ S opt σ,
      ∏ u ∈ setU S opt σ, allP σ u
        = ENNReal.ofReal ((∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i)
            * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1))
            * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k)) := by
    intro S opt σ
    have hd1 : Disjoint (Finset.univ.image (Sum.inl : Fin n_f → κ))
        (S.image fun i => (Sum.inr (Sum.inl (Sum.inl i)) : κ)) :=
      Finset.disjoint_left.2 fun u h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2; cases h
    have hd2 : Disjoint ((Finset.univ.image (Sum.inl : Fin n_f → κ))
          ∪ (S.image fun i => (Sum.inr (Sum.inl (Sum.inl i)) : κ)))
        ((Finset.univ.filter fun k : Fin M_d => σ k ≠ 0).image
          fun k => (Sum.inr (Sum.inl (Sum.inr k)) : κ)) :=
      Finset.disjoint_left.2 fun u h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h2
        rcases Finset.mem_union.1 h1 with h1a | h1b
        · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1a; cases h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1b; cases h
    have hd3 : Disjoint (((Finset.univ.image (Sum.inl : Fin n_f → κ))
          ∪ (S.image fun i => (Sum.inr (Sum.inl (Sum.inl i)) : κ)))
          ∪ ((Finset.univ.filter fun k : Fin M_d => σ k ≠ 0).image
            fun k => (Sum.inr (Sum.inl (Sum.inr k)) : κ)))
        (match opt with
          | none => ∅
          | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
              fun j => (Sum.inr (Sum.inr j) : κ)) :=
      Finset.disjoint_left.2 fun u h1 h2 => by
        cases opt with
        | none => simp at h2
        | some k =>
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h2
          rcases Finset.mem_union.1 h1 with h1ab | h1c
          · rcases Finset.mem_union.1 h1ab with h1a | h1b
            · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1a; cases h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1b; cases h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1c; cases h
    dsimp only [setU]
    rw [Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
    have hpf_p : ∏ u ∈ Finset.univ.image (Sum.inl : Fin n_f → κ), allP σ u
        = ENNReal.ofReal (∏ r : Fin n_f, pf r) := by
      rw [Finset.prod_image (fun a _ b _ h => Sum.inl.inj h)]
      simp only [allP, Sum.elim_inl]
      exact (ENNReal.ofReal_prod_of_nonneg fun r _ => hpf_nn r).symm
    have hpx_p : ∏ u ∈ S.image (fun i => (Sum.inr (Sum.inl (Sum.inl i)) : κ)), allP σ u
        = ENNReal.ofReal (∏ i ∈ S, p_x i) := by
      rw [Finset.prod_image (fun a _ b _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))]
      simp only [allP, Sum.elim_inr, Sum.elim_inl]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hpx_nn i).symm
    have hpz_nn : ∀ k : Fin M_d, 0 ≤ tierProb p₁ p₂ p₃ k (σ k) := fun k => by
      dsimp only [tierProb]; generalize σ k = s; fin_cases s
      · exact zero_le_one
      · exact hp1_nn k
      · exact hp2_nn k
      · exact hp3_nn k
    have hpz_p : ∏ u ∈ (Finset.univ.filter fun k : Fin M_d => σ k ≠ 0).image
            (fun k => (Sum.inr (Sum.inl (Sum.inr k)) : κ)), allP σ u
        = ENNReal.ofReal (∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k)) := by
      rw [Finset.prod_image (fun a _ b _ h => Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h)))]
      simp only [allP, Sum.elim_inr, Sum.elim_inl]
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => hpz_nn k]
      congr 1
      have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin M_d))
        (fun k => σ k ≠ 0) (fun k => tierProb p₁ p₂ p₃ k (σ k))
      rw [← hpart]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin M_d => ¬ σ k ≠ 0),
            tierProb p₁ p₂ p₃ k (σ k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have h0 : σ k = 0 := not_not.1 (Finset.mem_filter.1 hk).2
          rw [h0]; rfl
      rw [h1, mul_one]
    have hpy_p : ∏ u ∈ (match opt with
          | none => ∅
          | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
              fun j => (Sum.inr (Sum.inr j) : κ)), allP σ u
        = ENNReal.ofReal (match opt with | none => 1 | some k => p_y ^ (k.1 + 1)) := by
      cases opt with
      | none => simp
      | some k =>
        rw [Finset.prod_image (fun a _ b _ h => Sum.inr.inj (Sum.inr.inj h))]
        simp only [allP, Sum.elim_inr, Finset.prod_const]
        have hcard : (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).card = k.1 + 1 := by
          have hbij : (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image Fin.val
              = Finset.range (k.1 + 1) := by
            ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro hn; exact ⟨⟨n, by omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
        rw [hcard, ← ENNReal.ofReal_pow hpy_nn]
    rw [hpf_p, hpx_p, hpz_p, hpy_p]
    have h1 : 0 ≤ ∏ r : Fin n_f, pf r := Finset.prod_nonneg fun r _ => hpf_nn r
    have h2 : 0 ≤ ∏ i ∈ S, p_x i := Finset.prod_nonneg fun i _ => hpx_nn i
    have h3 : 0 ≤ ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k) := Finset.prod_nonneg fun k _ => hpz_nn k
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 h2) h3)]
    congr 1; cases opt <;> ring
  have hterm_le : ∀ p : idx, P (E_term p.1 p.2.1 p.2.2)
      ≤ P {ω | D ω ∈ F}
          * ENNReal.ofReal ((∏ r : Fin n_f, pf r) * (∏ i ∈ p.1, p_x i)
              * (match p.2.1 with | none => 1 | some k => p_y ^ (k.1 + 1))
              * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (p.2.2 k)) := fun p => by
    have hv := measure_chosen_sentIn_vary_le hD hq hqm hmono allX hdis (hallA p.2.2)
      (hallP p.2.2) (setU p.1 p.2.1 p.2.2) hF
    rwa [hprod_setU p.1 p.2.1 p.2.2] at hv
  have hfac_sum : ∑ p : idx, wtAll p * ((∏ r : Fin n_f, pf r) * (∏ i ∈ p.1, p_x i)
        * (match p.2.1 with | none => 1 | some k => p_y ^ (k.1 + 1))
        * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (p.2.2 k))
      = (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * (∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
          * ∏ k : Fin M_d, (1 + p₁ k * (Real.exp (θ * a₁) - 1)
              + p₂ k * (Real.exp (θ * a₂) - 1) + p₃ k * (Real.exp (θ * a₃) - 1)) := by
    have hX_sum : ∑ S : Finset ι, wtX S * ∏ i ∈ S, p_x i
        = ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) := by
      have h1 : ∀ S : Finset ι, wtX S * ∏ i ∈ S, p_x i
          = ∏ i ∈ S, (p_x i * (Real.exp (θ * a_x i) - 1)) := fun S => by
        dsimp only [wtX]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => mul_comm _ _
      simp_rw [h1]; rw [← Finset.powerset_univ, ← finset_prod_one_add_c]
    have hY_sum : ∑ opt : Option (Fin N), wtY opt
          * (match opt with | none => (1 : ℝ) | some k => p_y ^ (k.1 + 1))
        = geomChainMgf p_y a_y θ N := by
      rw [Fintype.sum_option]; dsimp only [wtY, geomChainMgf]; rw [mul_one]; congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (Real.exp (θ * a_y) - 1) * Real.exp (θ * a_y) ^ k * p_y ^ (k + 1)) N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, mul_pow]; ring
    have hZ_sum : ∑ σ : Fin M_d → Fin 4, wtZ σ * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k)
        = ∏ k : Fin M_d, (1 + p₁ k * (Real.exp (θ * a₁) - 1)
            + p₂ k * (Real.exp (θ * a₂) - 1) + p₃ k * (Real.exp (θ * a₃) - 1)) := by
      have h1 : ∀ σ : Fin M_d → Fin 4, wtZ σ * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k)
          = ∏ k : Fin M_d, (tierWt a₁ a₂ a₃ θ (σ k) * tierProb p₁ p₂ p₃ k (σ k)) := fun σ => by
        dsimp only [wtZ]; rw [← Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun k s => tierWt a₁ a₂ a₃ θ s * tierProb p₁ p₂ p₃ k s)]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_four]; simp only [tierWt, tierProb]; ring
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsplit : ∀ S opt σ, wtAll (S, opt, σ) * ((∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i)
          * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1))
          * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k))
        = (∏ r : Fin n_f, pf r) * ((wtX S * ∏ i ∈ S, p_x i)
          * ((wtY opt * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1)))
          * (wtZ σ * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (σ k)))) := fun _ _ _ => by
      dsimp only [wtAll]; ring
    simp_rw [hsplit, ← Finset.mul_sum, hZ_sum, ← Finset.sum_mul, hY_sum]
    rw [hX_sum]; ring
  have hsum_le : ENNReal.ofReal (Real.exp (θ * t_thr)) * P E_tgt
      ≤ ENNReal.ofReal ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * (∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
          * ∏ k : Fin M_d, (1 + p₁ k * (Real.exp (θ * a₁) - 1)
              + p₂ k * (Real.exp (θ * a₂) - 1) + p₃ k * (Real.exp (θ * a₃) - 1)))
        * P {ω | D ω ∈ F} := by
    calc ENNReal.ofReal (Real.exp (θ * t_thr)) * P E_tgt
        ≤ ∑ p : idx, ENNReal.ofReal (wtAll p) * P (E_term p.1 p.2.1 p.2.2) := hint_le
      _ ≤ ∑ p : idx, ENNReal.ofReal (wtAll p) * (P {ω | D ω ∈ F}
            * ENNReal.ofReal ((∏ r : Fin n_f, pf r) * (∏ i ∈ p.1, p_x i)
                * (match p.2.1 with | none => 1 | some k => p_y ^ (k.1 + 1))
                * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (p.2.2 k))) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_right (hterm_le p) _
      _ = (∑ p : idx, ENNReal.ofReal (wtAll p * ((∏ r : Fin n_f, pf r) * (∏ i ∈ p.1, p_x i)
              * (match p.2.1 with | none => 1 | some k => p_y ^ (k.1 + 1))
              * ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (p.2.2 k)))) * P {ω | D ω ∈ F} := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [ENNReal.ofReal_mul (hwtAll_nn p)]; ring
      _ = ENNReal.ofReal ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
            * (∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * ∏ k : Fin M_d, (1 + p₁ k * (Real.exp (θ * a₁) - 1)
                + p₂ k * (Real.exp (θ * a₂) - 1) + p₃ k * (Real.exp (θ * a₃) - 1)))
          * P {ω | D ω ∈ F} := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by
            have h1 := hwtAll_nn p
            have h2 : 0 ≤ ∏ r : Fin n_f, pf r := Finset.prod_nonneg fun r _ => hpf_nn r
            have h3 : 0 ≤ ∏ i ∈ p.1, p_x i := Finset.prod_nonneg fun i _ => hpx_nn i
            have h4 : 0 ≤ match p.2.1 with | none => (1 : ℝ) | some k => p_y ^ (k.1 + 1) := by
              cases p.2.1 with | none => exact zero_le_one | some k => exact pow_nonneg hpy_nn _
            have h5 : 0 ≤ ∏ k : Fin M_d, tierProb p₁ p₂ p₃ k (p.2.2 k) :=
              Finset.prod_nonneg fun k _ => by
                dsimp only [tierProb]; generalize p.2.2 k = s; fin_cases s
                exacts [zero_le_one, hp1_nn k, hp2_nn k, hp3_nn k]
            positivity), hfac_sum]
  have hexp_pos : 0 < Real.exp (θ * t_thr) := Real.exp_pos _
  have hinv_eq : (ENNReal.ofReal (Real.exp (θ * t_thr)))⁻¹
      = ENNReal.ofReal (Real.exp (-θ * t_thr)) := by
    rw [← ENNReal.ofReal_inv_of_pos hexp_pos, ← Real.exp_neg, neg_mul]
  have hmul_inv := mul_le_mul_right hsum_le (ENNReal.ofReal (Real.exp (θ * t_thr)))⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hexp_pos).ne'
    ENNReal.ofReal_ne_top, one_mul, hinv_eq, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul_inv
  refine hmul_inv.trans_eq ?_
  congr 2; unfold chosenBinomGeomBound; ring

open Classical in
/-- **3-tier centered `MaskInvariant`-threshold `ChosenMessage` peeling
(`measure_chosen_binom_geom_3tier_centered_le`):**
extends `measure_chosen_binom_geom_3tier_fixed_le` with:
- Tier 1 (`a₁`, `MaskInvariant` threshold `thr1 k d`, quantized on `[0, t_max]` with `L_bins` bins),
- Tier 2 (`a₂`, fixed set `A₂ k` with prob `≤ p₂`),
- Tier 3 (`a₃`, `K₃`-level `MaskInvariant` threshold `g₃ (idx3 k d)`, zero discretization error).
Both Tier 1 and Tier 3 cancel identically against their centered subtractions on every finite
profile `(Fin M_d → Fin (L_bins + 1) × Fin K₃)`, leaving `chosenBinomGeom3Bound`! -/
theorem measure_chosen_binom_geom_3tier_centered_le {H : Type} {R : ℕ} [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d)
    {n_f N M_d L_bins K₃ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hL_pos : 0 < L_bins)
    (xf : Fin n_f → ChosenMessage q) (Af : Fin n_f → Set (ℝ × Bool)) (pf : Fin n_f → ℝ)
    (hAf : ∀ r, MeasurableSet (Af r)) (hpf_nn : ∀ r, 0 ≤ pf r)
    (hpf : ∀ r, drawLaw f (xf r).link (Af r) ≤ ENNReal.ofReal (pf r))
    (x : ι → ChosenMessage q) (A : ι → Set (ℝ × Bool)) (p_x a_x : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hpx_nn : ∀ i, 0 ≤ p_x i) (hax_nn : ∀ i, 0 ≤ a_x i)
    (hpx : ∀ i, drawLaw f (x i).link (A i) ≤ ENNReal.ofReal (p_x i))
    (y : Fin N → ChosenMessage q) (B_y : Fin N → Set (ℝ × Bool)) (p_y a_y : ℝ)
    (hBy : ∀ k, MeasurableSet (B_y k)) (hpy_nn : 0 ≤ p_y) (hay_nn : 0 ≤ a_y)
    (hpy : ∀ k, drawLaw f (y k).link (B_y k) ≤ ENNReal.ofReal p_y)
    (z : Fin M_d → ChosenMessage q)
    (thr1 : Fin M_d → Draw H R → ℝ) (hthr1_m : ∀ k, Measurable (thr1 k))
    (hthr1_mask : ∀ k, MaskInvariantFun (thr1 k))
    (A₂ : Fin M_d → Set (ℝ × Bool)) (hA2 : ∀ k, MeasurableSet (A₂ k))
    {p₂ : ℝ} (hp2_nn : 0 ≤ p₂)
    (hp2 : ∀ k, drawLaw f (z k).link (A₂ k) ≤ ENNReal.ofReal p₂)
    (idx3 : Fin M_d → Draw H R → Fin K₃) (hidx3_m : ∀ k, Measurable (idx3 k))
    (hidx3_mask : ∀ k, MaskInvariantFun (idx3 k))
    (g₃ : Fin K₃ → ℝ) (hg3_nn : ∀ s, 0 ≤ g₃ s)
    {a_pkt t_max a₁ a₂ a₃ θ : ℝ}
    (ha_pkt : 0 < a_pkt) (ht_max : 0 < t_max)
    (ha1_nn : 0 ≤ a₁) (ha2_nn : 0 ≤ a₂) (ha3_nn : 0 ≤ a₃) (hθ : 0 < θ)
    (hz_tail : ∀ k (g : ℝ), 0 ≤ g →
      drawLaw f (z k).link {u : ℝ × Bool | g ≤ u.1} ≤ ENNReal.ofReal (Real.exp (-a_pkt * g)))
    (hdis : ∀ u v : Fin n_f ⊕ (ι ⊕ Fin M_d) ⊕ Fin N, u ≠ v → ∀ t,
      Disjoint ((Sum.elim xf (Sum.elim (Sum.elim x z) y) u).isAt t)
        ((Sum.elim xf (Sum.elim (Sum.elim x z) y) v).isAt t))
    (C : Draw H R → ℕ) (hC_le : ∀ d, C d ≤ N)
    (hC_chain : ∀ d (k : Fin N), k.1 + 1 ≤ C d →
      ∀ j : Fin N, j.1 ≤ k.1 → d ∈ (y j).sentIn Set.univ (B_y j))
    {F : Set (Draw H R)} (hF : MaskInvariant F) (t_thr : ℝ) :
    let δ_g : ℝ := t_max / (L_bins : ℝ)
    let α₁ : ℝ := (Real.exp (θ * a₁) - 1) / θ
    let α₃ : ℝ := (Real.exp (θ * a₃) - 1) / θ
    let bad1 : Fin M_d → Draw H R → Prop := fun k d =>
      d ∈ (z k).sentIn Set.univ {u : ℝ × Bool | max 0 (thr1 k d) ≤ u.1}
    let bad3 : Fin M_d → Draw H R → Prop := fun k d =>
      d ∈ (z k).sentIn Set.univ {u : ℝ × Bool | g₃ (idx3 k d) ≤ u.1}
    P {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
        ∧ t_thr + α₁ * Real.exp (a_pkt * δ_g)
              * ∑ k : Fin M_d, Real.exp (-a_pkt * min t_max (max 0 (thr1 k (D ω))))
            + α₃ * ∑ k : Fin M_d, Real.exp (-a_pkt * g₃ (idx3 k (D ω)))
          ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            + (C (D ω) : ℝ) * a_y
            + ∑ k : Fin M_d,
                if bad3 k (D ω) then a₃
                else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
                else if bad1 k (D ω) then a₁ else 0}
      ≤ ENNReal.ofReal (chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr)
          * P {ω | D ω ∈ F} := by
  intro δ_g α₁ α₃ bad1 bad3
  have hδ_pos : 0 < δ_g := div_pos ht_max (Nat.cast_pos.2 hL_pos)
  have hα1_nn : 0 ≤ α₁ :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha1_nn))) hθ.le
  have hα3_nn : 0 ≤ α₃ :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha3_nn))) hθ.le
  let bin : Fin M_d → Draw H R → Fin (L_bins + 1) := fun k d =>
    ⟨min L_bins (Nat.floor (max 0 (thr1 k d) / δ_g)), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hbin_m : ∀ k, Measurable (bin k) := fun k => by
    have hfl : Measurable fun d : Draw H R => Nat.floor (max 0 (thr1 k d) / δ_g) :=
      Nat.measurable_floor.comp ((measurable_const.max (hthr1_m k)).div_const δ_g)
    exact (measurable_from_top (f := fun n : ℕ =>
      (⟨min L_bins n, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ : Fin (L_bins + 1)))).comp hfl
  have hbin_mask : ∀ k, MaskInvariantFun (bin k) := fun k c d => by
    dsimp only [bin]; rw [hthr1_mask k c d]
  have hbin_le : ∀ k d, ((bin k d).1 : ℝ) * δ_g ≤ max 0 (thr1 k d) := fun k d => by
    dsimp only [bin]
    have h1 : ((min L_bins (Nat.floor (max 0 (thr1 k d) / δ_g)) : ℕ) : ℝ)
        ≤ (Nat.floor (max 0 (thr1 k d) / δ_g) : ℝ) := by
      exact_mod_cast Nat.min_le_right L_bins (Nat.floor (max 0 (thr1 k d) / δ_g))
    have h2 : (Nat.floor (max 0 (thr1 k d) / δ_g) : ℝ) ≤ max 0 (thr1 k d) / δ_g :=
      Nat.floor_le (div_nonneg (le_max_left _ _) hδ_pos.le)
    exact (le_div_iff₀ hδ_pos).1 (h1.trans h2)
  have hbin_ge : ∀ k d, min t_max (max 0 (thr1 k d)) - δ_g ≤ ((bin k d).1 : ℝ) * δ_g := by
    intro k d; dsimp only [bin]
    by_cases hcap : L_bins ≤ Nat.floor (max 0 (thr1 k d) / δ_g)
    · rw [min_eq_left hcap]
      have hmul : (L_bins : ℝ) * δ_g = t_max := by
        dsimp only [δ_g]; field_simp [(Nat.cast_pos (α := ℝ).2 hL_pos).ne']
      rw [hmul]; linarith [min_le_left t_max (max 0 (thr1 k d))]
    · push Not at hcap; rw [min_eq_right hcap.le]
      have h1 : max 0 (thr1 k d) < ((Nat.floor (max 0 (thr1 k d) / δ_g) : ℝ) + 1) * δ_g :=
        (div_lt_iff₀ hδ_pos).1 (Nat.lt_floor_add_one _)
      linarith [min_le_right t_max (max 0 (thr1 k d))]
  let profOf : Draw H R → (Fin M_d → Fin (L_bins + 1) × Fin K₃) := fun d k => (bin k d, idx3 k d)
  have hm_prof : Measurable profOf := measurable_pi_iff.2 fun k => (hbin_m k).prodMk (hidx3_m k)
  let E_all : Set Ω :=
    {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
      ∧ t_thr + α₁ * Real.exp (a_pkt * δ_g)
            * ∑ k : Fin M_d, Real.exp (-a_pkt * min t_max (max 0 (thr1 k (D ω))))
          + α₃ * ∑ k : Fin M_d, Real.exp (-a_pkt * g₃ (idx3 k (D ω)))
        ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
          + (C (D ω) : ℝ) * a_y
          + ∑ k : Fin M_d,
              if bad3 k (D ω) then a₃
              else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
              else if bad1 k (D ω) then a₁ else 0}
  let B_prof : (Fin M_d → Fin (L_bins + 1) × Fin K₃) → Set Ω :=
    fun prof => {ω | profOf (D ω) = prof}
  have hBm : ∀ prof, NullMeasurableSet (B_prof prof) P := fun prof =>
    hD.aemeasurable.nullMeasurable (hm_prof (measurableSet_singleton prof))
  have hBdisj : Pairwise fun p₁ p₂ => Disjoint (B_prof p₁) (B_prof p₂) :=
    fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
  have hBuniv : (⋃ prof, B_prof prof) = Set.univ := by ext ω; simp [B_prof]
  have hslice : ∀ prof : Fin M_d → Fin (L_bins + 1) × Fin K₃,
      P (E_all ∩ B_prof prof)
        ≤ ENNReal.ofReal (chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr)
            * P ({ω | D ω ∈ F} ∩ B_prof prof) := by
    intro prof
    let F_p : Set (Draw H R) := F ∩ {d | profOf d = prof}
    have hFp_mask : MaskInvariant F_p :=
      ⟨hF.1.inter (hm_prof (measurableSet_singleton prof)), fun c d => by
        have hpc : profOf (maskDraw c d) = profOf d := funext fun k =>
          Prod.ext (hbin_mask k c d) (hidx3_mask k c d)
        simp only [F_p, Set.mem_inter_iff, Set.mem_ofPred_eq, hpc, hF.2 c d]⟩
    let g1_p : Fin M_d → ℝ := fun k => ((prof k).1.1 : ℝ) * δ_g
    let g3_p : Fin M_d → ℝ := fun k => g₃ (prof k).2
    let p1_p : Fin M_d → ℝ := fun k => Real.exp (-a_pkt * g1_p k)
    let p3_p : Fin M_d → ℝ := fun k => Real.exp (-a_pkt * g3_p k)
    let A1_p : Fin M_d → Set (ℝ × Bool) := fun k => {u : ℝ × Bool | g1_p k ≤ u.1}
    let A3_p : Fin M_d → Set (ℝ × Bool) := fun k => {u : ℝ × Bool | g3_p k ≤ u.1}
    have hA1m : ∀ k, MeasurableSet (A1_p k) := fun k =>
      measurableSet_le measurable_const measurable_fst
    have hA3m : ∀ k, MeasurableSet (A3_p k) := fun k =>
      measurableSet_le measurable_const measurable_fst
    let t_p : ℝ := t_thr + α₁ * ∑ k : Fin M_d, p1_p k + α₃ * ∑ k : Fin M_d, p3_p k
    have hsub : E_all ∩ B_prof prof
        ⊆ {ω | D ω ∈ F_p ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
            ∧ t_p ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
                + (C (D ω) : ℝ) * a_y
                + ∑ k : Fin M_d,
                    if D ω ∈ (z k).sentIn Set.univ (A3_p k) then a₃
                    else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
                    else if D ω ∈ (z k).sentIn Set.univ (A1_p k) then a₁ else 0} := by
      intro ω ⟨⟨hFω, hxf, hsum⟩, hprofω⟩
      refine ⟨⟨hFω, hprofω⟩, hxf, ?_⟩
      have htp_le : t_p ≤ t_thr + α₁ * Real.exp (a_pkt * δ_g)
            * ∑ k : Fin M_d, Real.exp (-a_pkt * min t_max (max 0 (thr1 k (D ω))))
          + α₃ * ∑ k : Fin M_d, Real.exp (-a_pkt * g₃ (idx3 k (D ω))) := by
        have h1 : ∑ k : Fin M_d, p1_p k
            ≤ Real.exp (a_pkt * δ_g)
              * ∑ k : Fin M_d, Real.exp (-a_pkt * min t_max (max 0 (thr1 k (D ω)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hpk : bin k (D ω) = (prof k).1 := congrArg Prod.fst (congrFun hprofω k)
          have hge := hbin_ge k (D ω); rw [hpk] at hge
          dsimp only [p1_p, g1_p]; rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        have h3 : ∑ k : Fin M_d, p3_p k = ∑ k : Fin M_d, Real.exp (-a_pkt * g₃ (idx3 k (D ω))) :=
          Finset.sum_congr rfl fun k _ => by
            have hpk : idx3 k (D ω) = (prof k).2 := congrArg Prod.snd (congrFun hprofω k)
            dsimp only [p3_p, g3_p]; rw [hpk]
        dsimp only [t_p]; rw [h3, mul_assoc α₁]
        linarith [mul_le_mul_of_nonneg_left h1 hα1_nn]
      have hz_le : ∑ k : Fin M_d, (if bad3 k (D ω) then a₃
              else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
              else if bad1 k (D ω) then a₁ else 0)
          ≤ ∑ k : Fin M_d, (if D ω ∈ (z k).sentIn Set.univ (A3_p k) then a₃
              else if D ω ∈ (z k).sentIn Set.univ (A₂ k) then a₂
              else if D ω ∈ (z k).sentIn Set.univ (A1_p k) then a₁ else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hpk1 : bin k (D ω) = (prof k).1 := congrArg Prod.fst (congrFun hprofω k)
        have hpk3 : idx3 k (D ω) = (prof k).2 := congrArg Prod.snd (congrFun hprofω k)
        have h3_iff : bad3 k (D ω) ↔ D ω ∈ (z k).sentIn Set.univ (A3_p k) := by
          dsimp only [bad3, A3_p, g3_p]; rw [hpk3]
        have h1_imp : bad1 k (D ω) → D ω ∈ (z k).sentIn Set.univ (A1_p k) := fun hb => by
          obtain ⟨t, ht, hsent, hu⟩ := hb
          have hle_t := hbin_le k (D ω); rw [hpk1] at hle_t
          exact ⟨t, ht, hsent, hle_t.trans hu⟩
        by_cases h3 : bad3 k (D ω)
        · rw [ite_eq_left h3, ite_eq_left (h3_iff.1 h3)]
        · rw [ite_eq_right h3, ite_eq_right (mt h3_iff.2 h3)]
          by_cases h2 : D ω ∈ (z k).sentIn Set.univ (A₂ k)
          · rw [ite_eq_left h2, ite_eq_left h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h1 : bad1 k (D ω)
            · rw [ite_eq_left h1, ite_eq_left (h1_imp h1)]
            · rw [ite_eq_right h1]; split_ifs <;> linarith
      linarith
    have hpeel := measure_chosen_binom_geom_3tier_fixed_le hD hq hqm hmono
      xf Af pf hAf hpf_nn hpf x A p_x a_x hA hpx_nn hax_nn hpx y B_y p_y a_y hBy hpy_nn hay_nn hpy
      z A1_p A₂ A3_p p1_p (fun _ => p₂) p3_p a₁ a₂ a₃ hA1m hA2 hA3m
      (fun k => (Real.exp_pos _).le) (fun _ => hp2_nn) (fun k => (Real.exp_pos _).le)
      ha1_nn ha2_nn ha3_nn
      (fun k => hz_tail k (g1_p k) (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le))
      hp2 (fun k => hz_tail k (g3_p k) (hg3_nn _))
      hdis C hC_le hC_chain hFp_mask hθ.le t_p
    have hbound_le : chosenBinomGeomBound pf p_x a_x p_y a_y θ t_p (N := N)
          * ∏ k : Fin M_d, (1 + p1_p k * (Real.exp (θ * a₁) - 1)
              + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))
        ≤ chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr := by
      unfold chosenBinomGeom3Bound chosenBinomGeomBound
      have hc1 : 0 ≤ Real.exp (θ * a₁) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha1_nn))
      have hc2 : 0 ≤ Real.exp (θ * a₂) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha2_nn))
      have hc3 : 0 ≤ Real.exp (θ * a₃) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha3_nn))
      have hprod_le : ∏ k : Fin M_d, (1 + p1_p k * (Real.exp (θ * a₁) - 1)
              + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))
          ≤ Real.exp (∑ k : Fin M_d, (p1_p k * (Real.exp (θ * a₁) - 1)
              + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))) := by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun k _ => by
          have hp1 := (Real.exp_pos (-a_pkt * g1_p k)).le
          have hp3 := (Real.exp_pos (-a_pkt * g3_p k)).le
          nlinarith [mul_nonneg hp1 hc1, mul_nonneg hp2_nn hc2, mul_nonneg hp3 hc3])
          (fun k _ => by
            have := Real.add_one_le_exp (p1_p k * (Real.exp (θ * a₁) - 1)
              + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))
            linarith)
      have hcancel : Real.exp (-θ * t_p)
            * ∏ k : Fin M_d, (1 + p1_p k * (Real.exp (θ * a₁) - 1)
                + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))
          ≤ Real.exp (-θ * t_thr) * Real.exp ((M_d : ℝ) * p₂ * (Real.exp (θ * a₂) - 1)) := by
        calc Real.exp (-θ * t_p)
              * ∏ k : Fin M_d, (1 + p1_p k * (Real.exp (θ * a₁) - 1)
                  + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))
            ≤ Real.exp (-θ * t_p)
                * Real.exp (∑ k : Fin M_d, (p1_p k * (Real.exp (θ * a₁) - 1)
                  + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
          _ = Real.exp (-θ * t_thr) * Real.exp ((M_d : ℝ) * p₂ * (Real.exp (θ * a₂) - 1)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.sum_mul, ← Finset.sum_mul]
              dsimp only [t_p, α₁, α₃]; field_simp [hθ.ne']; ring
      have hfac_nn : 0 ≤ (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) := by
        have h1 : 0 ≤ ∏ r : Fin n_f, pf r := Finset.prod_nonneg fun r _ => hpf_nn r
        have h2 := geomChainMgf_nonneg hpy_nn hay_nn hθ.le N
        have h3 : 0 ≤ ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) :=
          Finset.prod_nonneg fun i _ => by
            have := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le (hax_nn i)))
            nlinarith [hpx_nn i]
        positivity
      calc Real.exp (-θ * t_p) * (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
            * (∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * ∏ k : Fin M_d, (1 + p1_p k * (Real.exp (θ * a₁) - 1)
                + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))
          = ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
              * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * (Real.exp (-θ * t_p)
              * ∏ k : Fin M_d, (1 + p1_p k * (Real.exp (θ * a₁) - 1)
                + p₂ * (Real.exp (θ * a₂) - 1) + p3_p k * (Real.exp (θ * a₃) - 1))) := by ring
        _ ≤ ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
              * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * (Real.exp (-θ * t_thr) * Real.exp ((M_d : ℝ) * p₂ * (Real.exp (θ * a₂) - 1))) :=
            mul_le_mul_of_nonneg_left hcancel hfac_nn
        _ = Real.exp (-θ * t_thr) * (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
            * (∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * Real.exp ((M_d : ℝ) * p₂ * (Real.exp (θ * a₂) - 1)) := by ring
    have hFp_eq : {ω | D ω ∈ F_p} = {ω | D ω ∈ F} ∩ B_prof prof := rfl
    calc P (E_all ∩ B_prof prof)
        ≤ _ := measure_mono hsub
      _ ≤ _ := hpeel
      _ ≤ ENNReal.ofReal (chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr)
            * P ({ω | D ω ∈ F} ∩ B_prof prof) := by
          rw [hFp_eq]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbound_le) _
  calc P E_all = ∑ prof, P (E_all ∩ B_prof prof) :=
        (sum_measure_inter_partition₀_c P E_all B_prof hBm hBdisj hBuniv).symm
    _ ≤ ∑ prof, ENNReal.ofReal (chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr)
          * P ({ω | D ω ∈ F} ∩ B_prof prof) := Finset.sum_le_sum fun prof _ => hslice prof
    _ = ENNReal.ofReal (chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr)
          * ∑ prof, P ({ω | D ω ∈ F} ∩ B_prof prof) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal (chosenBinomGeom3Bound pf p_x a_x p_y a_y N M_d p₂ a₂ θ t_thr)
          * P {ω | D ω ∈ F} := by
        rw [sum_measure_inter_partition₀_c P {ω | D ω ∈ F} B_prof hBm hBdisj hBuniv]

end Chosen3Tier

/-! ## Section 3 — `(txR, ownR)` `EvRevDiff`/`EvRevPos` Tails & Shifted `Q_low` / `QRem(-2)` -/

section RevPairAndShift

/-- Single-window Chernoff bound from `lintegral_exp_revDiffAB_sum_le`:
for effective single-tick probability `p_eff`, tilt `η ≥ 0`, window length `L_win`, and threshold
`thr`, bounds `P {thr < ∑_{k < L_win} Y_k}` by
`min 1 (exp (-η * thr) * (1 + (exp η - 1) * p_eff) ^ L_win)`. -/
def revDiffBlockTail (p_eff η : ℝ) (L_win : ℕ) (thr : ℝ) : ℝ :=
  if thr < 0 then 1
  else min 1 (Real.exp (-η * thr) * (1 + (Real.exp η - 1) * p_eff) ^ L_win)

theorem revDiffBlockTail_nonneg {p_eff η : ℝ} (hp : 0 ≤ p_eff) (hη : 0 ≤ η) (L_win : ℕ)
    (thr : ℝ) : 0 ≤ revDiffBlockTail p_eff η L_win thr := by
  unfold revDiffBlockTail
  split_ifs
  · exact zero_le_one
  · have he : 0 ≤ Real.exp η - 1 := sub_nonneg.2 (Real.one_le_exp hη)
    have h1 : 0 ≤ 1 + (Real.exp η - 1) * p_eff := by nlinarith
    exact le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (pow_nonneg h1 _))

/-- Contiguous-window pre+post Lindley tail for the redraw-masked `EvRevDiff` `(txR, ownR)` sum. -/
def revDiffLindleyPostTail (r₁ a₁ r₂ a_pkt stepHi t_diff c w_pre w_post A₀ : ℝ) (K M : ℕ)
    (η_m0 η₀ : ℝ) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ) (ηb : Fin nBlk → ℝ) (z : ℝ) : ℝ :=
  if z < 0 then 1
  else
    let p_eff := revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff
    let w_max := max w_pre w_post
    min 1 (
      revDiffBlockTail p_eff η_m0 M (z / w_post)
      + revDiffBlockTail p_eff η₀ (K + M) ((z + (K : ℝ) * c - A₀) / w_max)
      + ∑ b : Fin nBlk,
        revDiffBlockTail p_eff (ηb b) (blkHi b + M) ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / w_max))

theorem revDiffLindleyPostTail_nonneg {r₁ a₁ r₂ a_pkt stepHi t_diff c w_pre w_post A₀ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha₁ : 0 < a₁) (hap : 0 < a_pkt) (hle : a_pkt ≤ a₁)
    (hs : 0 ≤ stepHi) (ht : 0 ≤ t_diff) (K M : ℕ) {η_m0 η₀ : ℝ} (hη_m0 : 0 ≤ η_m0)
    (hη₀ : 0 ≤ η₀) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ) {ηb : Fin nBlk → ℝ}
    (hηb : ∀ b, 0 ≤ ηb b) (z : ℝ) :
    0 ≤ revDiffLindleyPostTail r₁ a₁ r₂ a_pkt stepHi t_diff c w_pre w_post A₀ K M η_m0 η₀
        blkLo blkHi ηb z := by
  have hp := revDiffEffProb_nonneg hr₁ hr₂ ha₁ hap hle hs ht
  unfold revDiffLindleyPostTail; split_ifs
  · exact zero_le_one
  · dsimp only
    exact le_min zero_le_one (add_nonneg (add_nonneg
      (revDiffBlockTail_nonneg hp hη_m0 _ _) (revDiffBlockTail_nonneg hp hη₀ _ _))
      (Finset.sum_nonneg fun b _ => revDiffBlockTail_nonneg hp (hηb b) _ _))

open Classical in
private theorem revDiff_ico_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L_tot a_idx b_idx : ℕ} (hab : a_idx ≤ b_idx) (hbL : b_idx ≤ L_tot)
    {u : Fin (L_tot + 1) → Time} {stepHi : ℝ}
    (hu_mono : ∀ k : Fin L_tot, u k.castSucc ≤ u k.succ)
    (hu_step : ∀ k : Fin L_tot, u k.succ - u k.castSucc ≤ stepHi)
    {C₁ C₂ : Ω → Time → ℝ} {L₁ L₂ : Ω → ℤ → ℝ} {r₁ a₁ r₂ a_pkt t_diff w η : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha₁ : 0 < a₁) (hap : 0 < a_pkt) (hle : a_pkt ≤ a₁)
    (ht : 0 ≤ t_diff) (hw : 0 < w) (hη : 0 ≤ η)
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂) (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂)
    (hC₁ : EpisodeProcess r₁ (Measure.dirac 1) C₁ P)
    (hC₂ : EpisodeProcess r₂ (Measure.dirac 1) C₂ P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a₁) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure a_pkt) P)
    (hL₁_ind : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₂_ind : iIndepFun (fun z ω => L₂ ω z) P)
    (hind_C_L : IndepFun (fun ω => (C₁ ω, C₂ ω)) (fun ω => (L₁ ω, L₂ ω)) P)
    (hind_C : IndepFun C₁ C₂ P) (hind_L : IndepFun L₁ L₂ P) (thr : ℝ) :
    let Y : ℕ → Ω → ℝ := fun i ω =>
      if hi : i < L_tot then
        let u0 := u ⟨i, by omega⟩
        let u1 := u ⟨i + 1, by omega⟩
        let A := if ⌊C₁ ω u0⌋ < ⌊C₁ ω u1⌋ then L₁ ω ⌊C₁ ω u0⌋ else 0
        let B := if ⌊C₂ ω u0⌋ < ⌊C₂ ω u1⌋ then L₂ ω ⌊C₂ ω u0⌋ else 0
        Real.exp (-a_pkt * max 0 (t_diff - (A + B)))
      else 0
    P {ω | thr < w * ∑ i ∈ Finset.Ico a_idx b_idx, Y i ω}
      ≤ ENNReal.ofReal (revDiffBlockTail (revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff)
          η (b_idx - a_idx) (thr / w)) := by
  intro Y
  unfold revDiffBlockTail
  by_cases hneg : thr / w < 0
  · rw [ite_eq_left hneg, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hneg, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  set len : ℕ := b_idx - a_idx
  let u' : Fin (len + 1) → Time := fun i => u ⟨a_idx + i.1, by omega⟩
  have hu'_mono : ∀ k : Fin len, u' k.castSucc ≤ u' k.succ := fun k => by
    have hk : a_idx + k.1 < L_tot := by omega
    have h1 : (⟨a_idx + k.castSucc.1, by omega⟩ : Fin (L_tot + 1))
        = (⟨a_idx + k.1, hk⟩ : Fin L_tot).castSucc := Fin.ext rfl
    have h2 : (⟨a_idx + k.succ.1, by omega⟩ : Fin (L_tot + 1))
        = (⟨a_idx + k.1, hk⟩ : Fin L_tot).succ := Fin.ext (by simp [add_assoc])
    dsimp only [u']; rw [h1, h2]; exact hu_mono ⟨a_idx + k.1, hk⟩
  have hu'_step : ∀ k : Fin len, u' k.succ - u' k.castSucc ≤ stepHi := fun k => by
    have hk : a_idx + k.1 < L_tot := by omega
    have h1 : (⟨a_idx + k.castSucc.1, by omega⟩ : Fin (L_tot + 1))
        = (⟨a_idx + k.1, hk⟩ : Fin L_tot).castSucc := Fin.ext rfl
    have h2 : (⟨a_idx + k.succ.1, by omega⟩ : Fin (L_tot + 1))
        = (⟨a_idx + k.1, hk⟩ : Fin L_tot).succ := Fin.ext (by simp [add_assoc])
    dsimp only [u']; rw [h1, h2]; exact hu_step ⟨a_idx + k.1, hk⟩
  let Y' : Fin len → Ω → ℝ := fun k ω =>
    let A := if ⌊C₁ ω (u' k.castSucc)⌋ < ⌊C₁ ω (u' k.succ)⌋
      then L₁ ω ⌊C₁ ω (u' k.castSucc)⌋ else 0
    let B := if ⌊C₂ ω (u' k.castSucc)⌋ < ⌊C₂ ω (u' k.succ)⌋
      then L₂ ω ⌊C₂ ω (u' k.castSucc)⌋ else 0
    Real.exp (-a_pkt * max 0 (t_diff - (A + B)))
  have hsum_eq : ∀ ω, ∑ i ∈ Finset.Ico a_idx b_idx, Y i ω = ∑ k : Fin len, Y' k ω := fun ω => by
    refine Finset.sum_bij (fun i hi => ⟨i - a_idx, by
      have := Finset.mem_Ico.1 hi; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_Ico.1 hi₁).1; have h2 := (Finset.mem_Ico.1 hi₂).1
      have := congrArg Fin.val heq; dsimp only at this; omega
    · intro k _
      exact ⟨a_idx + k.1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · intro i hi
      have h1 := (Finset.mem_Ico.1 hi).1; have h2 := (Finset.mem_Ico.1 hi).2
      have hiL : i < L_tot := by omega
      have hadd : a_idx + (i - a_idx) = i := by omega
      have hadd1 : a_idx + (i - a_idx + 1) = i + 1 := by omega
      dsimp only [Y, Y', u', Fin.val_castSucc, Fin.val_succ]
      rw [dite_eq_left hiL]; simp only [hadd, hadd1]
  have hmgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (η * ∑ k : Fin len, Y' k ω)) ∂P
      ≤ ENNReal.ofReal ((1 + (Real.exp η - 1)
          * revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) ^ len) :=
    lintegral_exp_revDiffAB_sum_le hu'_mono hu'_step hr₁ hr₂ ha₁ hap hle ht hη
      hmC₁ hmC₂ hmL₁ hmL₂ hC₁ hC₂ hL₁_law hL₂_law hL₁_ind hL₂_ind hind_C_L hind_C hind_L
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (η * ∑ k : Fin len, Y' k ω))
  have hm_g : Measurable g := by
    have hm_eval : Measurable fun p : (ℤ → ℝ) × ℤ => p.1 p.2 :=
      measurable_from_prod_countable_left fun z => measurable_pi_apply z
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)))
    have hfl1 : ∀ i : Fin (len + 1), Measurable fun ω => ⌊C₁ ω (u' i)⌋ := fun i =>
      Int.measurable_floor.comp ((measurable_pi_apply (u' i)).comp hmC₁)
    have hfl2 : ∀ i : Fin (len + 1), Measurable fun ω => ⌊C₂ ω (u' i)⌋ := fun i =>
      Int.measurable_floor.comp ((measurable_pi_apply (u' i)).comp hmC₂)
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.max
      (measurable_const.sub ((Measurable.ite (measurableSet_lt (hfl1 k.castSucc) (hfl1 k.succ))
        (hm_eval.comp (hmL₁.prodMk (hfl1 k.castSucc))) measurable_const).add
      (Measurable.ite (measurableSet_lt (hfl2 k.castSucc) (hfl2 k.succ))
        (hm_eval.comp (hmL₂.prodMk (hfl2 k.castSucc))) measurable_const)))))
  have hcov : {ω | thr < w * ∑ i ∈ Finset.Ico a_idx b_idx, Y i ω}
      ⊆ {ω | ENNReal.ofReal (Real.exp (η * (thr / w))) ≤ g ω} := by
    intro ω hω
    have hlt : thr / w < ∑ k : Fin len, Y' k ω := by
      rw [← hsum_eq ω]; exact (div_lt_iff₀ hw).2 (by simpa [mul_comm] using hω)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlt.le hη))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hm_g.aemeasurable
    (ENNReal.ofReal (Real.exp (η * (thr / w))))
  have h1 := (mul_le_mul_right (measure_mono hcov) _).trans (hmarkov.trans hmgf)
  have hexp_pos : 0 < Real.exp (η * (thr / w)) := Real.exp_pos _
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (η * (thr / w))))⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hexp_pos).ne'
    ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_inv_of_pos hexp_pos, ← Real.exp_neg,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← neg_mul] at h2
  exact h2

open Classical in
/-- **Contiguous-window pre+post tail for the centered `(txR, ownR)` `EvRevDiff` sum
(`measure_revDiff_lindley_post_tail_le`):**
combines `realLindley_unroll` with `lintegral_exp_revDiffAB_sum_le` across `[0, K + M)`! -/
theorem measure_revDiff_lindley_post_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K M : ℕ} {u : Fin (K + M + 1) → Time} {stepHi : ℝ}
    (hu_mono : ∀ k : Fin (K + M), u k.castSucc ≤ u k.succ)
    (hu_step : ∀ k : Fin (K + M), u k.succ - u k.castSucc ≤ stepHi)
    {C₁ C₂ : Ω → Time → ℝ} {L₁ L₂ : Ω → ℤ → ℝ}
    {r₁ a₁ r₂ a_pkt t_diff A₀ c B w_pre w_post : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha₁ : 0 < a₁) (hap : 0 < a_pkt) (hle : a_pkt ≤ a₁)
    (ht : 0 ≤ t_diff) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B)
    (hw_pre : 0 < w_pre) (hw_post : 0 < w_post) (hs_nn : 0 ≤ stepHi)
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂) (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂)
    (hC₁ : EpisodeProcess r₁ (Measure.dirac 1) C₁ P)
    (hC₂ : EpisodeProcess r₂ (Measure.dirac 1) C₂ P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a₁) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure a_pkt) P)
    (hL₁_ind : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₂_ind : iIndepFun (fun z ω => L₂ ω z) P)
    (hind_C_L : IndepFun (fun ω => (C₁ ω, C₂ ω)) (fun ω => (L₁ ω, L₂ ω)) P)
    (hind_C : IndepFun C₁ C₂ P) (hind_L : IndepFun L₁ L₂ P)
    {η_m0 η₀ : ℝ} (hη_m0 : 0 ≤ η_m0) (hη₀ : 0 ≤ η₀)
    {nBlk : ℕ} {blkLo blkHi : Fin nBlk → ℕ}
    (hblk_hi : ∀ b, blkHi b ≤ K)
    (hblk_cov : ∀ m, 1 ≤ m → m ≤ K → ∃ b : Fin nBlk, blkLo b ≤ m ∧ m ≤ blkHi b)
    {ηb : Fin nBlk → ℝ} (hηb : ∀ b, 0 ≤ ηb b) (z : ℝ) :
    let Y : ℕ → Ω → ℝ := fun i ω =>
      if hi : i < K + M then
        let u0 := u ⟨i, by omega⟩
        let u1 := u ⟨i + 1, by omega⟩
        let A := if ⌊C₁ ω u0⌋ < ⌊C₁ ω u1⌋ then L₁ ω ⌊C₁ ω u0⌋ else 0
        let B := if ⌊C₂ ω u0⌋ < ⌊C₂ ω u1⌋ then L₂ ω ⌊C₂ ω u0⌋ else 0
        Real.exp (-a_pkt * max 0 (t_diff - (A + B)))
      else 0
    P {ω | z < realLindley A₀ c B (fun _ => True) (fun i => w_pre * Y i ω) K
          + w_post * ∑ i ∈ Finset.Ico K (K + M), Y i ω}
      ≤ ENNReal.ofReal (revDiffLindleyPostTail r₁ a₁ r₂ a_pkt stepHi t_diff c w_pre w_post A₀ K M
          η_m0 η₀ blkLo blkHi ηb z) := by
  intro Y
  unfold revDiffLindleyPostTail
  by_cases hz : z < 0
  · rw [ite_eq_left hz, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hz]; dsimp only
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  set w_max : ℝ := max w_pre w_post
  have hw_max : 0 < w_max := lt_of_lt_of_le hw_pre (le_max_left _ _)
  have hYnn : ∀ i ω, 0 ≤ Y i ω := fun i ω => by dsimp only [Y]; split_ifs <;> positivity
  let Q : Ω → ℝ := fun ω => realLindley A₀ c B (fun _ => True) (fun i => w_pre * Y i ω) K
  let XP : Ω → ℝ := fun ω => w_post * ∑ i ∈ Finset.Ico K (K + M), Y i ω
  let E_m0 : Set Ω := {ω | z < XP ω}
  let E_init : Set Ω := {ω | z + (K : ℝ) * c - A₀ < w_max * ∑ i ∈ Finset.Ico 0 (K + M), Y i ω}
  let E_blk : Fin nBlk → Set Ω := fun b =>
    {ω | z + ((blkLo b - 1 : ℕ) : ℝ) * c < w_max * ∑ i ∈ Finset.Ico (K - blkHi b) (K + M), Y i ω}
  have hcov : {ω | z < Q ω + XP ω} ⊆ E_m0 ∪ E_init ∪ ⋃ b : Fin nBlk, E_blk b := by
    intro ω hω
    have hXnn : ∀ i, 0 ≤ w_pre * Y i ω := fun i => mul_nonneg hw_pre.le (hYnn i ω)
    have hsplit : ∀ a ≤ K,
        w_pre * ∑ i ∈ Finset.Ico a K, Y i ω + XP ω
          ≤ w_max * ∑ i ∈ Finset.Ico a (K + M), Y i ω := fun a ha => by
      have hu : Finset.Ico a K ∪ Finset.Ico K (K + M) = Finset.Ico a (K + M) :=
        Finset.Ico_union_Ico_eq_Ico ha (Nat.le_add_right K M)
      have hd : Disjoint (Finset.Ico a K) (Finset.Ico K (K + M)) :=
        Finset.Ico_disjoint_Ico_consecutive a K (K + M)
      dsimp only [XP]; rw [← hu, Finset.sum_union hd, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun i _ => hYnn i ω))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun i _ => hYnn i ω))
    rcases realLindley_unroll hA0 hc0 hcB (fun _ => True) hXnn K with
      h0 | hinit | ⟨m, hm1, hmK, hrec⟩
    · left; left; change z < XP ω; change z < Q ω + XP ω at hω; dsimp only [Q] at hω; linarith
    · left; right
      have hIco : Finset.range K = Finset.Ico 0 K := by simp [Nat.Ico_zero_eq_range]
      simp only [↓reduceIte, zero_add, hIco, ← Finset.mul_sum] at hinit
      have hsp := hsplit 0 (Nat.zero_le K)
      change z + (K : ℝ) * c - A₀ < _; change z < Q ω + XP ω at hω; dsimp only [Q] at hω; linarith
    · right
      obtain ⟨b, hb1, hb2⟩ := hblk_cov m hm1 hmK
      refine Set.mem_iUnion.2 ⟨b, ?_⟩
      simp only [↓reduceIte, zero_add, ← Finset.mul_sum] at hrec
      have hsub : ∑ i ∈ Finset.Ico (K - m) K, Y i ω ≤ ∑ i ∈ Finset.Ico (K - blkHi b) K, Y i ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
          (fun i _ _ => hYnn i ω)
      have hsp := hsplit (K - blkHi b) (Nat.sub_le K _)
      have hLb : ((blkLo b - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : blkLo b - 1 ≤ m - 1)
      change z + ((blkLo b - 1 : ℕ) : ℝ) * c < _
      change z < Q ω + XP ω at hω; dsimp only [Q] at hω
      nlinarith [mul_le_mul_of_nonneg_left hsub hw_pre.le]
  have hp_eff_nn := revDiffEffProb_nonneg hr₁ hr₂ ha₁ hap hle hs_nn ht
  have hP_m0 : P E_m0 ≤ ENNReal.ofReal (revDiffBlockTail
      (revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) η_m0 M (z / w_post)) := by
    have h1 := revDiff_ico_tail_le (L_tot := K + M) (a_idx := K) (b_idx := K + M)
      (Nat.le_add_right K M) le_rfl hu_mono hu_step hr₁ hr₂ ha₁ hap hle ht hw_post hη_m0
      hmC₁ hmC₂ hmL₁ hmL₂ hC₁ hC₂ hL₁_law hL₂_law hL₁_ind hL₂_ind hind_C_L hind_C hind_L z
    have hsub : K + M - K = M := by omega
    simpa only [E_m0, XP, hsub] using h1
  have hP_init : P E_init ≤ ENNReal.ofReal (revDiffBlockTail
      (revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) η₀ (K + M)
        ((z + (K : ℝ) * c - A₀) / w_max)) := by
    have h1 := revDiff_ico_tail_le (L_tot := K + M) (a_idx := 0) (b_idx := K + M)
      (Nat.zero_le _) le_rfl hu_mono hu_step hr₁ hr₂ ha₁ hap hle ht hw_max hη₀
      hmC₁ hmC₂ hmL₁ hmL₂ hC₁ hC₂ hL₁_law hL₂_law hL₁_ind hL₂_ind hind_C_L hind_C hind_L
      (z + (K : ℝ) * c - A₀)
    simpa only [E_init, Nat.sub_zero] using h1
  have hP_blk : ∀ b : Fin nBlk, P (E_blk b) ≤ ENNReal.ofReal (revDiffBlockTail
      (revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) (ηb b) (blkHi b + M)
        ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / w_max)) := fun b => by
    have h1 := revDiff_ico_tail_le (L_tot := K + M) (a_idx := K - blkHi b) (b_idx := K + M)
      (by have := hblk_hi b; omega) le_rfl hu_mono hu_step hr₁ hr₂ ha₁ hap hle ht hw_max (hηb b)
      hmC₁ hmC₂ hmL₁ hmL₂ hC₁ hC₂ hL₁_law hL₂_law hL₁_ind hL₂_ind hind_C_L hind_C hind_L
      (z + ((blkLo b - 1 : ℕ) : ℝ) * c)
    have hlen : K + M - (K - blkHi b) = blkHi b + M := by have := hblk_hi b; omega
    simpa only [E_blk, hlen] using h1
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hP_m0 hP_init))
    ((measure_iUnion_fintype_le P E_blk).trans (Finset.sum_le_sum fun b _ => hP_blk b))).trans ?_
  have hnn_m0 := revDiffBlockTail_nonneg hp_eff_nn hη_m0 M (z / w_post)
  have hnn_0 := revDiffBlockTail_nonneg hp_eff_nn hη₀ (K + M) ((z + (K : ℝ) * c - A₀) / w_max)
  have hnn_b : ∀ b : Fin nBlk, 0 ≤ revDiffBlockTail (revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff)
      (ηb b) (blkHi b + M) ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / w_max) := fun b =>
    revDiffBlockTail_nonneg hp_eff_nn (hηb b) _ _
  rw [← ENNReal.ofReal_add hnn_m0 hnn_0,
    ← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn_b b),
    ← ENNReal.ofReal_add (add_nonneg hnn_m0 hnn_0) (Finset.sum_nonneg fun b _ => hnn_b b)]

/-- 3-level staircase index on `ownR` (`Fin 3`): `0` if `ownR ≤ y₁`, `1` if `y₁ < ownR ≤ y₂`,
`2` if `y₂ < ownR`. -/
def revPos3Idx (y₁ y₂ ownR : ℝ) : Fin 3 :=
  if ownR ≤ y₁ then ⟨0, by omega⟩
  else if ownR ≤ y₂ then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- Threshold lookup `g₃ : Fin 3 → ℝ` for the 3-level `EvRevPos` staircase on `ownR`. -/
def revPos3Thr (d₁ d₂ d₃ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => d₁
  | ⟨1, _⟩ => d₂
  | ⟨2, _⟩ => d₃

/-- Pointwise 3-level `ownR` staircase decomposition for `EvRevPos`:
if `txR + ownR + rx0 + pktR > B_rev_pos` with `d₁ = B_rev_pos - d_rx - x₁ - y₁`,
`d₂ = B_rev_pos - d_rx - x₁ - y₂`, `d₃ = B_rev_pos - d_rx - x₁ - y₃`, then either `rx0 > d_rx`,
`txR > x₁`, `ownR > y₃`, or `revPos3Thr d₁ d₂ d₃ (revPos3Idx y₁ y₂ ownR) ≤ pktR`. -/
theorem revPos_staircase_split {B_rev_pos d_rx x₁ y₁ y₂ y₃ txR ownR rx0 pktR : ℝ}
    (_hy12 : y₁ ≤ y₂) (_hy23 : y₂ ≤ y₃) (hgt : B_rev_pos < txR + ownR + rx0 + pktR) :
    d_rx < rx0 ∨ x₁ < txR ∨ y₃ < ownR
      ∨ revPos3Thr (B_rev_pos - d_rx - x₁ - y₁) (B_rev_pos - d_rx - x₁ - y₂)
          (B_rev_pos - d_rx - x₁ - y₃) (revPos3Idx y₁ y₂ ownR) ≤ pktR := by
  by_cases hrx : d_rx < rx0
  · exact Or.inl hrx
  by_cases htx : x₁ < txR
  · exact Or.inr (Or.inl htx)
  by_cases hy3 : y₃ < ownR
  · exact Or.inr (Or.inr (Or.inl hy3))
  right; right; right
  push Not at hrx htx hy3
  unfold revPos3Idx
  by_cases h1 : ownR ≤ y₁
  · rw [ite_eq_left h1]; dsimp only [revPos3Thr]; linarith
  · rw [ite_eq_right h1]
    by_cases h2 : ownR ≤ y₂
    · rw [ite_eq_left h2]; dsimp only [revPos3Thr]; linarith
    · rw [ite_eq_right h2]; dsimp only [revPos3Thr]; linarith

/-- Pointwise linear upper bound on `exp (-a_pkt * revPos3Thr d₁ d₂ d₃ (revPos3Idx y₁ y₂ ownR))`
in terms of two indicators `1_{y₁ < ownR}` and `1_{y₂ < ownR}`. -/
theorem exp_revPos3Thr_le {a_pkt y₁ y₂ d₁ d₂ d₃ ownR : ℝ} :
    Real.exp (-a_pkt * revPos3Thr d₁ d₂ d₃ (revPos3Idx y₁ y₂ ownR))
      ≤ Real.exp (-a_pkt * d₁)
        + (if y₁ < ownR then Real.exp (-a_pkt * d₂) else 0)
        + (if y₂ < ownR then Real.exp (-a_pkt * d₃) else 0) := by
  unfold revPos3Idx
  by_cases h1 : ownR ≤ y₁
  · rw [ite_eq_left h1]; dsimp only [revPos3Thr]
    have hnn1 : 0 ≤ if y₁ < ownR then Real.exp (-a_pkt * d₂) else 0 := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ if y₂ < ownR then Real.exp (-a_pkt * d₃) else 0 := by
      split_ifs <;> positivity
    linarith
  · rw [ite_eq_right h1]
    have h1lt : y₁ < ownR := not_le.1 h1
    by_cases h2 : ownR ≤ y₂
    · rw [ite_eq_left h2, ite_eq_left h1lt]; dsimp only [revPos3Thr]
      have hnn0 : 0 ≤ Real.exp (-a_pkt * d₁) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ if y₂ < ownR then Real.exp (-a_pkt * d₃) else 0 := by
        split_ifs <;> positivity
      linarith
    · rw [ite_eq_right h2, ite_eq_left (not_le.1 h2)]; dsimp only [revPos3Thr]
      have hnn0 : 0 ≤ Real.exp (-a_pkt * d₁) := (Real.exp_pos _).le
      have hnn1 : 0 ≤ if y₁ < ownR then Real.exp (-a_pkt * d₂) else 0 := by
        rw [ite_eq_left h1lt]; positivity
      linarith

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Shifted deterministic `Q_low` bound (`realLindley_qLow_shift_le`):**
same as `realLindley_qLow_le`, starting at ANY tick `k₀ : ℤ` and running for ANY `K_len : ℕ`
(used on `Ico (-K_start) (-2)` of length `K_start - 2`). -/
theorem realLindley_qLow_shift_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start K_len q_skip : ℕ}
    (k₀ : ℤ) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    {B : ℝ} (hq_le_B : (q_skip : ℝ) ≤ B) :
    let qLowArr : ℕ → ℝ := fun n =>
      let k : ℤ := k₀ + (n : ℤ)
      (((QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
          \ QLoss pl w la W_cut W_rx W_own_lp b K_start d k).filter
            fun s => pl.slotOf s d < q_skip).card : ℝ)
    realLindley 0 (q_skip : ℝ) B (fun _ => True) qLowArr K_len
      ≤ (q_skip : ℝ) * ((trigLagTicks pl + 2 : ℕ) : ℝ) := by
  classical
  intro qLowArr
  have hXnn : ∀ n, 0 ≤ qLowArr n := fun n => Nat.cast_nonneg _
  have hsum_ico : ∀ a c : ℕ, a ≤ c →
      ∑ n ∈ Finset.Ico a c, qLowArr n
        ≤ (q_skip : ℝ) * (((c - a) + trigLagTicks pl + 1 : ℕ) : ℝ) := by
    intro a c hac
    let Sset : ℕ → Finset ℕ := fun n =>
      let k : ℤ := k₀ + (n : ℤ)
      (QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
        \ QLoss pl w la W_cut W_rx W_own_lp b K_start d k).filter fun s => pl.slotOf s d < q_skip
    have hdisj : Set.PairwiseDisjoint (Finset.Ico a c : Set ℕ) Sset := by
      intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.2 fun s hs1 hs2 => ?_
      have h1 := Finset.mem_sdiff.1 (Finset.mem_filter.1 hs1).1
      have h2 := Finset.mem_sdiff.1 (Finset.mem_filter.1 hs2).1
      have hA1 := (Finset.mem_filter.1 h1.1).1
      have hA2 := (Finset.mem_filter.1 h2.1).1
      have hloss := (Finset.mem_filter.1 h1.1).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid : s ∈ QAlive pl w la b d (pl.z0 b d + (k₀ + (n₂ : ℤ))) :=
          QAlive_interval pl su.htick hd (z₁ := pl.z0 b d + (k₀ + (n₁ : ℤ) + 1))
            (z₂ := pl.z0 b d + (k₀ + (n₂ : ℤ)))
            (z₃ := pl.z0 b d + (k₀ + (n₂ : ℤ) + 1)) (by omega) (by omega) hA1 hA2
        exact h2.2 (Finset.mem_filter.2 ⟨hmid, hloss⟩)
      · have hmid : s ∈ QAlive pl w la b d (pl.z0 b d + (k₀ + (n₁ : ℤ))) :=
          QAlive_interval pl su.htick hd (z₁ := pl.z0 b d + (k₀ + (n₂ : ℤ) + 1))
            (z₂ := pl.z0 b d + (k₀ + (n₁ : ℤ)))
            (z₃ := pl.z0 b d + (k₀ + (n₁ : ℤ) + 1)) (by omega) (by omega) hA2 hA1
        exact h1.2 (Finset.mem_filter.2 ⟨hmid, hloss⟩)
    let U := (Finset.Ico a c).biUnion Sset
    have hsum_eq : ∑ n ∈ Finset.Ico a c, (Sset n).card = U.card :=
      (Finset.card_biUnion fun n₁ hn₁ n₂ hn₂ hne => hdisj hn₁ hn₂ hne).symm
    let kLo : ℤ := pl.z0 b d + (k₀ + (a : ℤ)) - (trigLagTicks pl : ℤ)
    let kHi : ℤ := pl.z0 b d + (k₀ + (c : ℤ)) + 1
    let target := Finset.Ico kLo kHi ×ˢ Finset.range q_skip
    let g : ℕ → ℤ × ℕ := fun s => (pl.nextGrid s d, pl.slotOf s d)
    have hsub : U.image g ⊆ target := by
      intro y hy
      obtain ⟨s, hsU, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n, hn, hsSn⟩ := Finset.mem_biUnion.1 hsU
      obtain ⟨hsDiff, hslot⟩ := Finset.mem_filter.1 hsSn
      have hst := (qLoss_dirty_step pl su.htick hd (k₀ + (n : ℤ))).2 s hsDiff
      have hng := nextGrid_bounds_of_sTrig_Ico pl su hd hsh hblk_trig hst.2.1 hst.2.2.1
      have ha_le : (a : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      have hn_lt : (n : ℤ) + 1 ≤ (c : ℤ) := by exact_mod_cast (Finset.mem_Ico.1 hn).2
      exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨by dsimp only [kLo, g]; omega,
        by dsimp only [kHi, g]; omega⟩, Finset.mem_range.2 hslot⟩
    have hinj : Set.InjOn g (U : Set ℕ) := by
      intro s₁ _ s₂ _ heq
      have hng_eq : pl.nextGrid s₁ d = pl.nextGrid s₂ d := congrArg Prod.fst heq
      have hsl_eq : pl.slotOf s₁ d = pl.slotOf s₂ d := congrArg Prod.snd heq
      have hmono := (pl.slotOf_props su.htick su.hj hd hsh).2.1
      rcases lt_trichotomy s₁ s₂ with hlt | h | hgt
      · exact absurd (hmono s₁ s₂ hlt hng_eq) (by omega)
      · exact h
      · exact absurd (hmono s₂ s₁ hgt hng_eq.symm) (by omega)
    have hcard_U : U.card ≤ q_skip * ((c - a) + trigLagTicks pl + 1) := by
      calc U.card = (U.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ target.card := Finset.card_le_card hsub
        _ = (Finset.Ico kLo kHi).card * q_skip := by rw [Finset.card_product, Finset.card_range]
        _ = ((c - a) + trigLagTicks pl + 1) * q_skip := by
            congr 1; rw [Int.card_Ico]; dsimp only [kLo, kHi]; omega
        _ = q_skip * ((c - a) + trigLagTicks pl + 1) := Nat.mul_comm _ _
    have hcast : ∑ n ∈ Finset.Ico a c, qLowArr n = (U.card : ℝ) := by
      dsimp only [qLowArr]; rw [← Nat.cast_sum, hsum_eq]
    rw [hcast]; exact_mod_cast hcard_U
  rcases realLindley_unroll le_rfl (Nat.cast_nonneg q_skip) hq_le_B (fun _ => True) hXnn K_len with
    h0 | hinit | ⟨k, hk1, hkK, hrec⟩
  · rw [h0]; positivity
  · simp only [↓reduceIte, zero_add, ← Nat.Ico_zero_eq_range] at hinit
    have hs := hsum_ico 0 K_len (Nat.zero_le K_len)
    rw [Nat.sub_zero] at hs
    push_cast at hs ⊢; nlinarith
  · simp only [↓reduceIte, zero_add] at hrec
    have hs := hsum_ico (K_len - k) K_len (Nat.sub_le K_len k)
    have hsub : K_len - (K_len - k) = k := by omega
    rw [hsub] at hs
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (k - 1) + 1)
      linarith
    rw [hkm1] at hrec; push_cast at hs ⊢; nlinarith

omit [DecidableEq H] in
/-- For every pre-`0` tick `k ≤ -3` with `1 ≤ blockCountAtM (u_k - D_trig)`, `pl.sTrig b k d < b`
deterministically once `blkHi1 m < pl.tickLo`, so
`preTrigOpt pl b K_start k d = some (pl.sTrig b k d)`. -/
theorem sTrig_lt_b_of_le_neg_three {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {k : ℤ}
    {d : Draw H R} (hd : d.Regular f) (hblk_lt : blkHi1 m < pl.tickLo) (hk : k ≤ -3)
    (hbc : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)) :
    pl.sTrig b k d < b := by
  have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hu_m2_le : pl.gridTime b (-2) d
      ≤ d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
    unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
    refine hsm_j.le_iff_le.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    set q0 := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
    have hadd : (⌊q0⌋ + 2 + (-2 : ℤ) : ℤ) = ⌊q0⌋ := by omega
    rw [hadd]; exact (le_div_iff₀ htick).1 (Int.floor_le q0)
  have hstep := (pl.gridTime_diff_bounds htick hd b (k₁ := k) (k₂ := -2) (by omega)).1
  have h1 : (1 : ℝ) ≤ ((-2 - k : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -2 - k)
  have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos (-m.clockTolerance)) htick
  have hu_k_le : pl.gridTime b k d - pl.D_trig
      ≤ d.captureAt f ((b + 2) * m.devBlockSize none) - pl.tickLo := by nlinarith
  have hcap_diff : d.captureAt f ((b + 2) * m.devBlockSize none)
        - d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ blkHi1 m := by
    have hbs := m.devBlockSize_pos none
    have hle_n : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
      have : (b + 1) * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le)).2
    have hsub_n : (b + 2) * m.devBlockSize none - ((b + 1) * m.devBlockSize none - 1)
        = m.devBlockSize none + 1 := by
      have hpos : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
      have hmul : (b + 2) * m.devBlockSize none
          = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
      omega
    have hgap : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        = (((m.devBlockSize none + 1 : ℕ) : ℝ)) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_n, hsub_n]
    unfold Draw.captureAt at hdev ⊢; unfold blkHi1; rw [hgap] at hdev; exact hdev
  have hlt_cap : pl.gridTime b k d - pl.D_trig
      < d.captureAt f ((b + 1) * m.devBlockSize none - 1) := by linarith
  have hcap_le := (blockCountAtM_pred_bounds hd hbc).1
  by_contra hge; push Not at hge
  have hle_c := (captureAt_blockEnd_diff_bounds hd hge).1
  have hnn : 0 ≤ (((pl.sTrig b k d - b : ℕ) : ℝ) * (m.devBlockSize none : ℝ) / m.rate) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) m.rate_pos.le
  have hge_c : d.captureAt f ((b + 1) * m.devBlockSize none - 1)
      ≤ d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1) := by
    nlinarith [Real.exp_pos (-m.clockTolerance)]
  have hst_eq : pl.sTrig b k d = blockCountAtM f d (pl.gridTime b k d - pl.D_trig) - 1 := rfl
  rw [hst_eq] at hge_c; linarith

/-- **Two-tick boundary reduction (`qRem_zero_le_qRem_neg_two_add_five`):**
since `b < pl.sTrig b (-1) d`, `QLoss(0) \ QLoss(-1) = ∅`, and `(QLoss(-1) \ QLoss(-2)).card ≤ 5`,
yielding `(QRem 0).card ≤ (QRem (-2)).card + 5` deterministically! -/
theorem qRem_zero_le_qRem_neg_two_add_five [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    (htick : 0 < p.tick) {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ}
    {d : Draw H R} (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) :
    (QRem pl w la W_cut W_rx W_own_lp b K_start d 0).card
      ≤ (QRem pl w la W_cut W_rx W_own_lp b K_start d (-2)).card + 5 := by
  classical
  have hd := hR.regular
  have hstep1 : (QRem pl w la W_cut W_rx W_own_lp b K_start d 0).card
      ≤ (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)).card := by
    have hdiff_empty : QLoss pl w la W_cut W_rx W_own_lp b K_start d 0
        \ QLoss pl w la W_cut W_rx W_own_lp b K_start d (-1) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun s hs => ?_
      have h0 : (-1 : ℤ) + 1 = 0 := by ring
      rw [← h0] at hs
      obtain ⟨hs_lt, hst_le, -, -⟩ := (qLoss_dirty_step pl htick hd (-1)).2 s hs
      have hgt := (sTrig_gt_b_of_ge_neg_one pl htick (b := b) hd le_rfl).2
      omega
    have hsub := QRem_sdiff_subset_QLoss pl hR (W_cut := W_cut) (W_rx := W_rx)
      (W_own_lp := W_own_lp) (b := b) (K_start := K_start) (-1)
    have h0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [h0, hdiff_empty] at hsub
    have h1 := Finset.card_sdiff_add_card_inter
      (QRem pl w la W_cut W_rx W_own_lp b K_start d 0)
      (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1))
    have h2 : (QRem pl w la W_cut W_rx W_own_lp b K_start d 0
        ∩ QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)).card
        ≤ (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : (QRem pl w la W_cut W_rx W_own_lp b K_start d 0
        \ QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)).card = 0 :=
      Nat.eq_zero_of_le_zero (Finset.card_le_card hsub)
    omega
  have hstep2 : (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)).card
      ≤ (QRem pl w la W_cut W_rx W_own_lp b K_start d (-2)).card + 5 := by
    have hsub := QRem_sdiff_subset_QLoss pl hR (W_cut := W_cut) (W_rx := W_rx)
      (W_own_lp := W_own_lp) (b := b) (K_start := K_start) (-2)
    have h0 : (-2 : ℤ) + 1 = -1 := by ring
    rw [h0] at hsub
    have hcard_q : (QLoss pl w la W_cut W_rx W_own_lp b K_start d (-1)
        \ QLoss pl w la W_cut W_rx W_own_lp b K_start d (-2)).card ≤ 5 := by
      have hsub_ico : QLoss pl w la W_cut W_rx W_own_lp b K_start d (-1)
            \ QLoss pl w la W_cut W_rx W_own_lp b K_start d (-2)
          ⊆ Finset.Ico (pl.sTrig b (-2) d) (pl.sTrig b (-1) d) := fun s hs => by
        rw [← h0] at hs
        obtain ⟨-, h1, h2, -⟩ := (qLoss_dirty_step pl htick hd (-2)).2 s hs
        rw [h0] at h2
        exact Finset.mem_Ico.2 ⟨h1, h2⟩
      have h5' := sTrig_step_card_le_five pl htick (b := b) hd (-2)
      rw [h0] at h5'
      exact (Finset.card_le_card hsub_ico).trans (by rw [Nat.card_Ico]; exact h5')
    have h1 := Finset.card_sdiff_add_card_inter
      (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1))
      (QRem pl w la W_cut W_rx W_own_lp b K_start d (-2))
    have h2 : (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)
        ∩ QRem pl w la W_cut W_rx W_own_lp b K_start d (-2)).card
        ≤ (QRem pl w la W_cut W_rx W_own_lp b K_start d (-2)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : (QRem pl w la W_cut W_rx W_own_lp b K_start d (-1)
        \ QRem pl w la W_cut W_rx W_own_lp b K_start d (-2)).card ≤ 5 :=
      (Finset.card_le_card hsub).trans hcard_q
    omega
  omega

/-- Pure-delay age count anchored at `t_anc` for an episode process `X`: counts blocks `s < b`
whose `readyAtM` is `≤ t_anc` and whose `X`-delay pushes strictly past `t_anc` (forcing
`0 < backlogM X r` for all `r ∈ [rd + c_shift, t_anc + c_shift]`). -/
def pureDelayAgeCard {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (X : Time → ℝ) (c_shift : ℝ) (t_anc : Time)
    (d : Draw H R) : ℝ := by
  classical
  exact (((Finset.range b).filter fun s =>
    readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ readyAtM f s d ≤ t_anc
      ∧ t_anc + c_shift < readyAtM f s d + c_shift
          + backlogM X (readyAtM f s d + c_shift)).card : ℝ)

omit [DecidableEq H] in
theorem pureDelayAgeCard_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (X : Time → ℝ) (c_shift : ℝ) (t_anc : Time)
    (d : Draw H R) : 0 ≤ pureDelayAgeCard pl b X c_shift t_anc d := by
  unfold pureDelayAgeCard; exact Nat.cast_nonneg _

omit [DecidableEq H] in
/-- If `backlogM X (t_anc + c_shift) = 0`, `pureDelayAgeCard = 0`; and if `T ≤ t_anc + c_shift`
satisfies `backlogM X T = 0`, then
`pureDelayAgeCard ≤ Nat.floor ((t_anc + c_shift - T + pl.τ_can) / pl.blkLo) + 1`. -/
theorem pureDelayAgeCard_le_of_lastZero {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {c_shift : ℝ} {t_anc : Time} {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) :
    (backlogM X (t_anc + c_shift) = 0 → pureDelayAgeCard pl b X c_shift t_anc d = 0)
    ∧ (∀ {T : Time}, T ≤ t_anc + c_shift → backlogM X T = 0 →
        pureDelayAgeCard pl b X c_shift t_anc d
          ≤ ((Nat.floor ((t_anc + c_shift - T + pl.τ_can) / pl.blkLo) + 1 : ℕ) : ℝ)) := by
  classical
  have hpush_le : ∀ {r u : Time}, r ≤ u → backlogM X u = 0 → r + backlogM X r ≤ u := by
    intro r u hru hu0
    by_contra hgt; push Not at hgt
    have hbl_eq_r := backlog_eq_backlogM hmono hrc r
    have hbl_eq_u := backlog_eq_backlogM hmono hrc u
    have his_u := GenerativeWorld.isBacklog_backlog htame hmono u
    have his_r := GenerativeWorld.isBacklog_backlog htame hmono r
    have hge_r : ∀ s ≤ r, X r - X s - (r - s) ≤ u - r := fun s hsr => by
      have h1 : X u - X s - (u - s) ≤ 0 := by
        have := his_u.1 ⟨s, hsr.trans hru, rfl⟩; linarith
      have hm := hmono hru
      linarith
    have hle : backlogM X r ≤ u - r := by
      rw [← hbl_eq_r]
      exact his_r.2 (by rintro _ ⟨s, hsr, rfl⟩; exact hge_r s hsr)
    linarith
  refine ⟨fun h0 => ?_, fun {T} hT hT0 => ?_⟩
  · unfold pureDelayAgeCard
    have hemp : ((Finset.range b).filter fun s =>
        readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
          ∧ readyAtM f s d ≤ t_anc
          ∧ t_anc + c_shift < readyAtM f s d + c_shift
              + backlogM X (readyAtM f s d + c_shift)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun s hs => ?_
      obtain ⟨-, -, hrd_le, hgt⟩ := Finset.mem_filter.1 hs
      have := hpush_le (by linarith : readyAtM f s d + c_shift ≤ t_anc + c_shift) h0
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  · unfold pureDelayAgeCard
    let S := (Finset.range b).filter fun s =>
      readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
        ∧ readyAtM f s d ≤ t_anc
        ∧ t_anc + c_shift < readyAtM f s d + c_shift + backlogM X (readyAtM f s d + c_shift)
    have hcard := card_blocks_in_age_le pl hd (t_cut := t_anc) (a := t_anc + c_shift - T)
      (sub_nonneg.2 hT) (S := S) fun s hs => by
        obtain ⟨-, hrd_ub, hrd_le, hgt⟩ := Finset.mem_filter.1 hs
        have hcap_le_rd : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d := by
          have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
          rw [sub_self, mul_zero, add_zero] at h0; exact h0
        have hT_le_rd : T ≤ readyAtM f s d + c_shift := by
          by_contra hlt; push Not at hlt
          have := hpush_le hlt.le hT0
          linarith
        exact ⟨by linarith, hcap_le_rd.trans hrd_le⟩
    exact_mod_cast hcard

/-- **Pure-delay `QDelay(0)` upper bound (`qDelay_z0_card_le_three_age`):**
when `hp1 = 0` on `[u_0 - Δ, u_0]`, `rd(b) ≤ cap(b) + τ_can`, `pl.τ_can ≤ pl.blkLo`, and
`sp.W_cut ≤ pl.blkLo + pl.D_trig + pl.tickLo - pl.τ_can`, every `s ∈ QDelay(0)` satisfies
`rd(s) ≤ t_b0 := readyAtM f b d ≤ u_0 - sp.W_cut`, so `(QDelay 0).card` is bounded by the sum of
the three independent `pureDelayAgeCard`s for `lpF`, `ms0`, and `cs` anchored at `t_b0`! -/
theorem qDelay_z0_card_le_three_age [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    (sp : WifiSlackParams pl) (cp : WifiConsParams pl) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hWcut_b0 : sp.W_cut ≤ pl.blkLo + pl.D_trig + pl.tickLo - pl.τ_can)
    (hτ_le_blk : pl.τ_can ≤ pl.blkLo)
    (hrd_b0 : readyAtM f b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    (hhp1_0 : ∀ t, pl.gridTime b 0 d - pl.Δ ≤ t → t ≤ pl.gridTime b 0 d →
      backlogM (d.hostPaused j) t = 0) :
    let t_b0 := readyAtM f b d
    let c0 := (1 / 2 : ℝ) * f.roundTrip m.sender m.sender
    ((QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d 0).card : ℝ)
      ≤ pureDelayAgeCard pl b (d.linkPaused m.sender j) 0 t_b0 d
        + pureDelayAgeCard pl b (d.mediumStorm m.sender) 0 t_b0 d
        + pureDelayAgeCard pl b d.channelStorm c0 t_b0 d := by
  classical
  intro t_b0 c0
  have hd := hR.regular
  have hsh := hR.shaped
  have hs0 : d.split m.sender m.sender = 1 / 2 := by linarith [hsh.split_swap m.sender m.sender]
  have hblk_pos : 0 < pl.blkLo :=
    mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
  have hWcut_z0 : sp.W_cut ≤ 2 * pl.blkLo + pl.D_trig + pl.tickLo - pl.τ_can := by linarith
  have htb0_le_cut : t_b0 ≤ pl.gridTime b 0 d - sp.W_cut := by
    have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hu_m1_gt : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
        < pl.gridTime b (-1) d := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      refine hsm_j.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
      rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
      set q0 := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
      have h1 : q0 < (⌊q0⌋ : ℝ) + 1 := Int.lt_floor_add_one q0
      have h2 : (⌊q0⌋ : ℝ) + 1 = (((⌊q0⌋ + 2 + (-1 : ℤ) : ℤ) : ℝ)) := by push_cast; ring
      rw [← h2]; exact (div_lt_iff₀ su.htick).1 h1
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -1) (k₂ := 0) (by omega)).1
    have h1z : ((0 - (-1 : ℤ) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [h1z, one_mul] at hstep
    have hcap_gap : d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.blkLo
        ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
      have hbs := m.devBlockSize_pos none
      have hle_n : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
        have : (b + 1) * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le)).1
      have hsub_ge : m.devBlockSize none
          ≤ (b + 2) * m.devBlockSize none - ((b + 1) * m.devBlockSize none - 1) := by
        have hpos : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
        have hmul : (b + 2) * m.devBlockSize none
            = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
        omega
      have hgap : (m.devBlockSize none : ℝ) / m.rate
          ≤ (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
            - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
        rw [← sub_div, ← Nat.cast_sub hle_n]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsub_ge) m.rate_pos.le
      have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
      unfold Draw.captureAt at hdev ⊢; unfold WifiArqPlan.blkLo; linarith
    linarith
  let S_lp := (Finset.range b).filter fun s =>
    readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ readyAtM f s d ≤ t_b0
      ∧ t_b0 + 0 < readyAtM f s d + 0 + backlogM (d.linkPaused m.sender j) (readyAtM f s d + 0)
  let S_ms := (Finset.range b).filter fun s =>
    readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ readyAtM f s d ≤ t_b0
      ∧ t_b0 + 0 < readyAtM f s d + 0 + backlogM (d.mediumStorm m.sender) (readyAtM f s d + 0)
  let S_cs := (Finset.range b).filter fun s =>
    readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ readyAtM f s d ≤ t_b0
      ∧ t_b0 + c0 < readyAtM f s d + c0 + backlogM d.channelStorm (readyAtM f s d + c0)
  have hsub : QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d 0 ⊆ S_lp ∪ S_ms ∪ S_cs := by
    intro s hs
    obtain ⟨hs_lt, -, hrd_ub, -, hcases⟩ :=
      qDelay_z0_mem_cases sp cp su hB hR hcms hcch hWcut_z0 hjit hs
    have hcap_b_le : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ t_b0 := by
      have h0 := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rw [sub_self, mul_zero, add_zero] at h0; exact h0
    have hdiff := (captureAt_blockEnd_diff_bounds hd (Nat.le_of_lt hs_lt)).1
    have h1 : (1 : ℝ) ≤ ((b - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - s)
    have hgap : pl.blkLo ≤ Real.exp (-m.clockTolerance)
        * (((b - s : ℕ) : ℝ) * (m.devBlockSize none : ℝ) / m.rate) := by
      have hmul : pl.blkLo
          = Real.exp (-m.clockTolerance) * (1 * (m.devBlockSize none : ℝ) / m.rate) := by
        unfold WifiArqPlan.blkLo; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) m.rate_pos.le) (Real.exp_pos _).le
    have hrd_le_tb0 : readyAtM f s d ≤ t_b0 := by linarith
    rcases hcases with ⟨t, ht1, ht2, hpos⟩ | hlp | hms | hcs
    · exact absurd (hhp1_0 t ht1 ht2) hpos.ne'
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_range.2 hs_lt, hrd_ub, hrd_le_tb0, by simp only [add_zero]; linarith⟩))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_range.2 hs_lt, hrd_ub, hrd_le_tb0, by simp only [add_zero]; linarith⟩))
    · rw [hs0] at hcs
      refine Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_range.2 hs_lt, hrd_ub, hrd_le_tb0, by dsimp only [c0]; linarith⟩)
  have hcard : (QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d 0).card
      ≤ S_lp.card + S_ms.card + S_cs.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  unfold pureDelayAgeCard
  exact_mod_cast hcard

omit [DecidableEq H] in
/-- Monotonicity of `pureDelayAgeCard` under scaling `X ↦ s * X` with `1 ≤ s`. -/
theorem pureDelayAgeCard_le_scale {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {s : ℝ} (hs1 : 1 ≤ s) (htame_s : GenerativeWorld.Tame (fun t => s * X t))
    (c_shift : ℝ) (t_anc : Time) (d : Draw H R) :
    pureDelayAgeCard pl b X c_shift t_anc d
      ≤ pureDelayAgeCard pl b (fun t => s * X t) c_shift t_anc d := by
  classical
  unfold pureDelayAgeCard
  refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
  obtain ⟨hrng, h1, h2, h3⟩ := Finset.mem_filter.1 hu
  have hge := backlogM_const_mul_ge hmono hrc htame hs1 htame_s (readyAtM f u d + c_shift)
  have hnn := backlogM_nonneg hrc (readyAtM f u d + c_shift)
  exact Finset.mem_filter.2 ⟨hrng, h1, h2, by nlinarith⟩

end RevPairAndShift

end Unisono.Solutions.Adaptive

