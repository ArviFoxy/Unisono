/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece1Peel

/-!
# Piece-1 Pre+Post Tails: Antitone Envelope, `AEMeasurable` Abel Convolution & 3-Way Post Tails

Bridges the pure-probability building blocks (`RunArqDrainRunPiece1Prob`,
`RunArqDrainRunPiece1Peel`) with the full post-`0` Wi-Fi ARQ conservation theorem
(`RunArqDrainWifiPost`):

* `antiEnv`: forward prefix-min antitone envelope removing monotonicity proof obligations.
* `abelGridConvRestr_sound_aem`: `AEMeasurable` wrapper around `abelGridConvRestr_sound`.
* `epLindleyPostTail`, `measure_ep_lindley_add_post_tail_le`: zero-overlap contiguous-window
  bound on `Q_pre(K) + X_post(M)` for a 1D `TwoPhaseEpisodes` `EpisodeProcess`.
* `lastZeroPostTail`, `measure_lastZero_coupled_post_tail_le`: 3-way independent Past × Middle ×
  Future Abel-grid convolution bound on
  `{e_thresh < backlogM X u_anchor ∧ z < Q_pre + D_age + X_post}`.
* `redrawnLindleyPostTail`, `measure_redrawn_lindley_add_post_tail_le`: contiguous-window
  bound on `Q_red(K) + X_post_red(M)` for a `Redrawn` jitter process.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Antitone Envelope, `AEMeasurable` Abel Convolution & Pre+Post Tails -/

section PrePostTails

/-- Forward prefix-min antitone envelope of any `f : ℕ → ℝ`. -/
def antiEnv (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k + 1 => min (antiEnv f k) (f (k + 1))

theorem antiEnv_le_self (f : ℕ → ℝ) : ∀ k : ℕ, antiEnv f k ≤ f k
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

theorem antiEnv_antitone (f : ℕ → ℝ) : ∀ {i j : ℕ}, i ≤ j → antiEnv f j ≤ antiEnv f i := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih => exact (min_le_left _ _).trans ih

theorem antiEnv_nonneg {f : ℕ → ℝ} {N : ℕ} (hf : ∀ j ≤ N, 0 ≤ f j) :
    ∀ j ≤ N, 0 ≤ antiEnv f j := by
  intro j
  induction j with
  | zero => intro h; exact hf 0 h
  | succ k ih => intro h; exact le_min (ih (Nat.le_of_succ_le h)) (hf (k + 1) h)

theorem antiEnv_le_const {f : ℕ → ℝ} {p : ℝ} (h0 : f 0 ≤ p) (j : ℕ) : antiEnv f j ≤ p :=
  (antiEnv_antitone f (Nat.zero_le j)).trans h0

theorem antiEnv_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {X : Ω → ℝ}
    {h : ℝ} (hh : 0 < h) {N : ℕ} {f : ℕ → ℝ}
    (hX : ∀ j ≤ N, P (E ∩ {ω | (j : ℝ) * h < X ω}) ≤ ENNReal.ofReal (f j)) :
    ∀ j ≤ N, P (E ∩ {ω | (j : ℝ) * h < X ω}) ≤ ENNReal.ofReal (antiEnv f j) := by
  intro j
  induction j with
  | zero => intro hj; exact hX 0 hj
  | succ k ih =>
    intro hk
    have hprev : P (E ∩ {ω | ((k + 1 : ℕ) : ℝ) * h < X ω})
        ≤ P (E ∩ {ω | (k : ℝ) * h < X ω}) :=
      measure_mono fun ω ⟨hE, hgt⟩ => ⟨hE, by
        have hlt : (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith
        exact hlt.trans hgt⟩
    rw [antiEnv, ENNReal.ofReal_min]
    exact le_min (hprev.trans (ih (Nat.le_of_succ_le hk))) (hX (k + 1) hk)

/-- `AEMeasurable` wrapper for `abelGridConvRestr_sound` (requiring only `NullMeasurableSet E`
and `AEMeasurable X`, `AEMeasurable Y`). -/
theorem abelGridConvRestr_sound_aem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hEm : NullMeasurableSet E P)
    {X Y : Ω → ℝ} (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    (hXnn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hind : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      P ((E ∩ X ⁻¹' S₁) ∩ Y ⁻¹' S₂) = P (E ∩ X ⁻¹' S₁) * P (Y ⁻¹' S₂))
    {h pE : ℝ} (hh : 0 < h) (hpE0 : 0 ≤ pE) (hPE : P E ≤ ENNReal.ofReal pE)
    {N : ℕ} {A B : ℕ → ℝ}
    (hA_nn : ∀ j ≤ N, 0 ≤ A j) (hA_le : ∀ j ≤ N, A j ≤ pE)
    (hA_anti : ∀ i j, i ≤ j → j ≤ N → A j ≤ A i)
    (hB_nn : ∀ j ≤ N, 0 ≤ B j)
    (hX_tail : ∀ j ≤ N, P (E ∩ {ω | (j : ℝ) * h < X ω}) ≤ ENNReal.ofReal (A j))
    (hY_tail : ∀ j ≤ N, P {ω | (j : ℝ) * h < Y ω} ≤ ENNReal.ofReal (B j))
    {k : ℕ} (hk : k ≤ N) :
    P (E ∩ {ω | (k : ℝ) * h < X ω + Y ω}) ≤ ENNReal.ofReal (abelGridConvRestr pE A B k) := by
  let φ : Ω → ℝ × ℝ × ℝ := fun ω => (E.indicator (fun _ => (1 : ℝ)) ω, X ω, Y ω)
  have hφ : AEMeasurable φ P :=
    (aemeasurable_const.indicator₀ hEm).prodMk (hXm.prodMk hYm)
  let Q : Measure (ℝ × ℝ × ℝ) := P.map φ
  have _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hφ).2 inferInstance
  let E' : Set (ℝ × ℝ × ℝ) := {p | p.1 = 1}
  have hE'm : MeasurableSet E' := measurableSet_eq_fun measurable_fst measurable_const
  have hE'_pre : φ ⁻¹' E' = E := by
    ext ω; dsimp only [φ, E', Set.mem_preimage, Set.mem_ofPred_eq]
    by_cases hω : ω ∈ E <;> simp [hω]
  have hQ_E : Q E' = P E := by
    rw [Measure.map_apply_of_aemeasurable hφ hE'm, hE'_pre]
  have hQ_Xnn : ∀ᵐ p ∂Q, 0 ≤ p.2.1 :=
    (ae_map_iff hφ (measurableSet_le measurable_const
      (measurable_fst.comp measurable_snd))).2 hXnn
  have hQ_Ynn : ∀ᵐ p ∂Q, 0 ≤ p.2.2 :=
    (ae_map_iff hφ (measurableSet_le measurable_const
      (measurable_snd.comp measurable_snd))).2 hYnn
  have hQ_ind : ∀ (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      Q ((E' ∩ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' S₁) ∩ (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' S₂)
        = Q (E' ∩ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' S₁)
          * Q ((fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' S₂) := by
    intro S₁ S₂ hS₁ hS₂
    have hm1 : MeasurableSet ((fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' S₁) :=
      hS₁.preimage (measurable_fst.comp measurable_snd)
    have hm2 : MeasurableSet ((fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' S₂) :=
      hS₂.preimage (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply_of_aemeasurable hφ ((hE'm.inter hm1).inter hm2),
      Measure.map_apply_of_aemeasurable hφ (hE'm.inter hm1),
      Measure.map_apply_of_aemeasurable hφ hm2]
    have hp1 : φ ⁻¹' (E' ∩ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' S₁) = E ∩ X ⁻¹' S₁ := by
      rw [Set.preimage_inter, hE'_pre]; rfl
    have hp2 : φ ⁻¹' ((fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' S₂) = Y ⁻¹' S₂ := rfl
    rw [Set.preimage_inter, hp1, hp2]
    exact hind S₁ S₂ hS₁ hS₂
  have hQ_X : ∀ j ≤ N, Q (E' ∩ {p | (j : ℝ) * h < p.2.1}) ≤ ENNReal.ofReal (A j) := fun j hj => by
    have hm : MeasurableSet (E' ∩ {p : ℝ × ℝ × ℝ | (j : ℝ) * h < p.2.1}) :=
      hE'm.inter (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
    rw [Measure.map_apply_of_aemeasurable hφ hm, Set.preimage_inter, hE'_pre]
    exact hX_tail j hj
  have hQ_Y : ∀ j ≤ N, Q {p | (j : ℝ) * h < p.2.2} ≤ ENNReal.ofReal (B j) := fun j hj => by
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | (j : ℝ) * h < p.2.2} :=
      measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply_of_aemeasurable hφ hm]
    exact hY_tail j hj
  have hmain := abelGridConvRestr_sound (P := Q) (E := E')
    (X := fun p : ℝ × ℝ × ℝ => p.2.1) (Y := fun p : ℝ × ℝ × ℝ => p.2.2)
    (measurable_snd.comp measurable_snd) hQ_Xnn hQ_Ynn hQ_ind hh hpE0 (hQ_E ▸ hPE)
    hA_nn hA_le hA_anti hB_nn hQ_X hQ_Y hk
  have hm_tgt : MeasurableSet (E' ∩ {p : ℝ × ℝ × ℝ | (k : ℝ) * h < p.2.1 + p.2.2}) :=
    hE'm.inter (measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))
  rw [Measure.map_apply_of_aemeasurable hφ hm_tgt, Set.preimage_inter, hE'_pre] at hmain
  exact hmain

/-- Closed-form contiguous-window tail bound on `Q_pre(K) + X_post(M)` for a 1D episode. -/
def epLindleyPostTail (e : TwoPhaseEpisodes) (δ stepHi c w_pre w_post A₀ : ℝ)
    (m_step s_shift K M : ℕ) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ)
    (z : ℝ) (N_ab kmax : ℕ) : ℝ :=
  if z < 0 then 1
  else
    let w_max := max w_pre w_post
    min 1 (
      actPotPlusPaddedTail e δ (s_shift + m_step)
        (Nat.floor (((M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
        ((m_step : ℝ) * δ / w_post * z) N_ab kmax
      + actPotPlusPaddedTail e δ (s_shift + m_step)
        (Nat.floor (((K + M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
        ((m_step : ℝ) * δ / w_max * (z + (K : ℝ) * c - A₀)) N_ab kmax
      + ∑ b : Fin nBlk,
        actPotPlusPaddedTail e δ (s_shift + m_step)
          (Nat.floor (((blkHi b + M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
          ((m_step : ℝ) * δ / w_max * (z + ((blkLo b - 1 : ℕ) : ℝ) * c)) N_ab kmax)

theorem epLindleyPostTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {δ : ℝ} (hδ : 0 < δ)
    (stepHi c w_pre w_post A₀ : ℝ) (m_step s_shift K M : ℕ) {nBlk : ℕ}
    (blkLo blkHi : Fin nBlk → ℕ) (z : ℝ) (N_ab kmax : ℕ) :
    0 ≤ epLindleyPostTail e δ stepHi c w_pre w_post A₀ m_step s_shift K M blkLo blkHi
        z N_ab kmax := by
  unfold epLindleyPostTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (add_nonneg (add_nonneg
      (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)
      (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _))
      (Finset.sum_nonneg fun _ _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _))

open Classical in
private theorem ep_ico_card_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ w : ℝ} (hstepLo : 0 < stepLo) (hδ : 0 < δ)
    (hw : 0 < w) {m_step s_shift L_tot a_idx b_idx : ℕ} (hm : 1 ≤ m_step)
    (hmδ : (m_step : ℝ) * δ ≤ stepLo) (hab : a_idx < b_idx) (hbL : b_idx ≤ L_tot)
    (hu_win : ∀ i < L_tot, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ (s_shift : ℝ) * δ)
    (hu_step : ∀ i, i + 1 < L_tot → stepLo ≤ u_hi (i + 1) - u_hi i ∧ u_hi (i + 1) - u_hi i ≤ stepHi)
    (thr : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | thr < w * (((Finset.Ico a_idx b_idx).filter fun i =>
        ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
      ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ (s_shift + m_step)
          (Nat.floor (((b_idx - a_idx - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
          ((m_step : ℝ) * δ / w * thr) N_ab kmax) := by
  have hu_diff : ∀ i j, i ≤ j → j < L_tot →
      ((j - i : ℕ) : ℝ) * stepLo ≤ u_hi j - u_hi i
        ∧ u_hi j - u_hi i ≤ ((j - i : ℕ) : ℝ) * stepHi := by
    intro i j hij hjL
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp
      · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
        obtain ⟨hs1, hs2⟩ := hu_step m hjL
        have hsub : ((m + 1 - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + 1 := by
          have : m + 1 - i = (m - i) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hsub]; constructor <;> nlinarith
  set a : Time := u_hi a_idx
  set len : ℕ := b_idx - a_idx
  set N_cells : ℕ := Nat.floor (((len - 1 : ℕ) : ℝ) * stepHi / δ) + 1
  have hM_eq : N_cells + m_step - 1 = Nat.floor (((len - 1 : ℕ) : ℝ) * stepHi / δ) + m_step := by
    dsimp only [N_cells]; omega
  have hcov : {ω | thr < w * (((Finset.Ico a_idx b_idx).filter fun i =>
        ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
      ⊆ {ω | (m_step : ℝ) * δ / w * thr
          < actPot (X ω) δ (s_shift + m_step) a
            + ∑ k ∈ Finset.range (N_cells + m_step - 1),
                paddedIncK (X ω) δ (s_shift + m_step + 1) (a + (k : ℝ) * δ)} := by
    intro ω hω
    let S := (Finset.Ico a_idx b_idx).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i
    have hcard := card_shifted_spaced_active_of_cleanPast (hX.monotone ω) (hX.rightContinuous ω)
      hδ hm (a := a) (N := N_cells) (S := S) (u_lo := u_lo) (u_hi := u_hi)
      (fun i hi => by
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
        obtain ⟨hd1, hd2⟩ := hu_diff a_idx i hi1 (lt_of_lt_of_le hi2 hbL)
        have hlt_N : ((len - 1 : ℕ) : ℝ) * stepHi < (N_cells : ℝ) * δ := by
          have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (((len - 1 : ℕ) : ℝ) * stepHi / δ))
          dsimp only [N_cells]; push_cast; linarith
        have hnn_lo : 0 ≤ ((i - a_idx : ℕ) : ℝ) * stepLo := by positivity
        refine ⟨by dsimp only [a]; linarith, ?_⟩
        dsimp only [a]
        rcases eq_or_lt_of_le (show 0 ≤ (len - 1 : ℕ) from Nat.zero_le _) with hL0 | hL_pos
        · have hi_eq : i = a_idx := by dsimp only [len] at hL0; omega
          subst hi_eq; linarith [show (0 : ℝ) < (N_cells : ℝ) * δ by positivity]
        · have hdiff_le : ((i - a_idx : ℕ) : ℝ) ≤ ((len - 1 : ℕ) : ℝ) := by
            dsimp only [len]; exact_mod_cast (by omega : i - a_idx ≤ b_idx - a_idx - 1)
          have hsh_nn : 0 ≤ stepHi := by
            have := hu_step a_idx (by dsimp only [len] at hL_pos; omega); linarith
          nlinarith [mul_le_mul_of_nonneg_right hdiff_le hsh_nn])
      (fun i hi => hu_win i (lt_of_lt_of_le (Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1).2 hbL))
      (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun i hi j hj hne => by
        have hiL := lt_of_lt_of_le (Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1).2 hbL
        have hjL := lt_of_lt_of_le (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2 hbL
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hd := (hu_diff i j hij.le hjL).1
          have h1 : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith
        · have hd := (hu_diff j i hji.le hiL).1
          have h1 : (1 : ℝ) ≤ ((i - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - j)
          rw [abs_of_nonneg (by nlinarith)]; nlinarith)
    have hsum := activeCellDur_sum_le (hX.monotone ω) (hX.rightContinuous ω) a hδ
      (s_shift + m_step) (N_cells + m_step - 1)
    have hmul_pos : 0 < (m_step : ℝ) * δ / w := by positivity
    have hlt := mul_lt_mul_of_pos_left hω hmul_pos
    have hsimp : (m_step : ℝ) * δ / w * (w * (S.card : ℝ)) = (m_step : ℝ) * δ * (S.card : ℝ) := by
      field_simp [hw.ne']
    rw [hsimp] at hlt
    change (m_step : ℝ) * δ / w * thr < _
    linarith
  refine (measure_mono hcov).trans ?_
  rw [hM_eq]
  exact measure_actPot_add_paddedIncK_gt_le hv hX a hδ (s_shift + m_step) _ _ hN kmax

open Classical in
/-- **Zero-overlap contiguous-window pre+post 1D episode tail
(`measure_ep_lindley_add_post_tail_le`):**
bounds `P {ω | z < Q_pre(K) + w_post * |{k ∈ Ico K (K + M) | ¬ cleanPast X u_lo u_hi k}|}`
with ONE `actPotPlusPaddedTail` per block across the contiguous window `[K - R_b, K + M)`! -/
theorem measure_ep_lindley_add_post_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ A₀ c B a_step w_post : ℝ}
    (hstepLo : 0 < stepLo) (hδ : 0 < δ) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B)
    (ha0 : 0 ≤ a_step) (hw_pre : 0 < B + a_step) (hw_post : 0 < w_post)
    {m_step s_shift K M : ℕ} (hm : 1 ≤ m_step) (hmδ : (m_step : ℝ) * δ ≤ stepLo) (hM : 1 ≤ M)
    (hu_win : ∀ i < K + M, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ (s_shift : ℝ) * δ)
    (hu_step : ∀ i, i + 1 < K + M →
      stepLo ≤ u_hi (i + 1) - u_hi i ∧ u_hi (i + 1) - u_hi i ≤ stepHi)
    {nBlk : ℕ} {blkLo blkHi : Fin nBlk → ℕ}
    (hblk_hi : ∀ b, blkHi b ≤ K)
    (hblk_cov : ∀ m, 1 ≤ m → m ≤ K → ∃ b : Fin nBlk, blkLo b ≤ m ∧ m ≤ blkHi b)
    (z : ℝ) {N_ab : ℕ} (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | z < realLindley A₀ c B (cleanPast (X ω) u_lo u_hi)
            (fun i => if cleanPast (X ω) u_lo u_hi i then 0 else a_step) K
          + w_post * (((Finset.Ico K (K + M)).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
      ≤ ENNReal.ofReal (epLindleyPostTail e δ stepHi c (B + a_step) w_post A₀ m_step s_shift K M
          blkLo blkHi z N_ab kmax) := by
  unfold epLindleyPostTail
  by_cases hz : z < 0
  · rw [ite_eq_left hz, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hz]; dsimp only
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  set w_pre : ℝ := B + a_step
  set w_max : ℝ := max w_pre w_post
  have hw_max : 0 < w_max := lt_of_lt_of_le hw_pre (le_max_left _ _)
  let Q : Ω → ℝ := fun ω => realLindley A₀ c B (cleanPast (X ω) u_lo u_hi)
    (fun i => if cleanPast (X ω) u_lo u_hi i then 0 else a_step) K
  let XP : Ω → ℝ := fun ω => w_post * (((Finset.Ico K (K + M)).filter fun i =>
    ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
  let E_m0 : Set Ω := {ω | z < XP ω}
  let E_init : Set Ω := {ω | z + (K : ℝ) * c - A₀
      < w_max * (((Finset.Ico 0 (K + M)).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
  let E_blk : Fin nBlk → Set Ω := fun b => {ω | z + ((blkLo b - 1 : ℕ) : ℝ) * c
      < w_max * (((Finset.Ico (K - blkHi b) (K + M)).filter fun i =>
          ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)}
  have hcov : {ω | z < Q ω + XP ω} ⊆ E_m0 ∪ E_init ∪ ⋃ b : Fin nBlk, E_blk b := by
    intro ω hω
    have hXnn : ∀ n, 0 ≤ if cleanPast (X ω) u_lo u_hi n then 0 else a_step := fun n => by
      split_ifs <;> linarith
    have hstep_eq : ∀ s : Finset ℕ,
        ∑ i ∈ s, ((if cleanPast (X ω) u_lo u_hi i then 0 else B)
          + (if cleanPast (X ω) u_lo u_hi i then 0 else a_step))
        = w_pre * ((s.filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) := fun s => by
      have hterm : ∀ i, (if cleanPast (X ω) u_lo u_hi i then 0 else B)
          + (if cleanPast (X ω) u_lo u_hi i then 0 else a_step)
          = if ¬ cleanPast (X ω) u_lo u_hi i then w_pre else 0 := fun i => by
        by_cases h : cleanPast (X ω) u_lo u_hi i <;> simp [h, w_pre]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    have hdisj_union : ∀ a ≤ K,
        (((Finset.Ico a K).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
          + (((Finset.Ico K (K + M)).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
        = (((Finset.Ico a (K + M)).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) := by
      intro a ha
      have hu : Finset.Ico a K ∪ Finset.Ico K (K + M) = Finset.Ico a (K + M) :=
        Finset.Ico_union_Ico_eq_Ico ha (Nat.le_add_right K M)
      have hd : Disjoint ((Finset.Ico a K).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i)
          ((Finset.Ico K (K + M)).filter fun i => ¬ cleanPast (X ω) u_lo u_hi i) :=
        Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a K (K + M))
      have hfu : (Finset.Ico a K).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i)
            ∪ (Finset.Ico K (K + M)).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i)
          = (Finset.Ico a (K + M)).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i) := by
        rw [← Finset.filter_union, hu]
      rw [← hfu, Finset.card_union_of_disjoint hd]; push_cast; rfl
    rcases realLindley_unroll hA0 hc0 hcB (cleanPast (X ω) u_lo u_hi) hXnn K with
      h0 | hinit | ⟨m, hm1, hmK, hrec⟩
    · left; left; change z < XP ω; change z < Q ω + XP ω at hω; dsimp only [Q] at hω; linarith
    · left; right
      have hIco : Finset.range K = Finset.Ico 0 K := by simp [Nat.Ico_zero_eq_range]
      rw [hIco, hstep_eq] at hinit
      have hdu := hdisj_union 0 (Nat.zero_le K)
      have hcomb : w_pre * (((Finset.Ico 0 K).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
            + XP ω
          ≤ w_max * (((Finset.Ico 0 (K + M)).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) := by
        dsimp only [XP]; rw [← hdu, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
      change z + (K : ℝ) * c - A₀ < _
      change z < Q ω + XP ω at hω; dsimp only [Q] at hω; linarith
    · right
      obtain ⟨b, hb1, hb2⟩ := hblk_cov m hm1 hmK
      refine Set.mem_iUnion.2 ⟨b, ?_⟩
      rw [hstep_eq] at hrec
      have hsub_s : (Finset.Ico (K - m) K).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i)
          ⊆ (Finset.Ico (K - blkHi b) K).filter (fun i => ¬ cleanPast (X ω) u_lo u_hi i) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (by omega))
      have hcard_le : (((Finset.Ico (K - m) K).filter fun i =>
            ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
          ≤ (((Finset.Ico (K - blkHi b) K).filter fun i =>
            ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub_s
      have hdu := hdisj_union (K - blkHi b) (Nat.sub_le K _)
      have hcomb : w_pre * (((Finset.Ico (K - blkHi b) K).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ)
            + XP ω
          ≤ w_max * (((Finset.Ico (K - blkHi b) (K + M)).filter fun i =>
              ¬ cleanPast (X ω) u_lo u_hi i).card : ℝ) := by
        dsimp only [XP]; rw [← hdu, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
      have hLb_le : ((blkLo b - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : blkLo b - 1 ≤ m - 1)
      change z + ((blkLo b - 1 : ℕ) : ℝ) * c < _
      change z < Q ω + XP ω at hω; dsimp only [Q] at hω; nlinarith
  have hP_m0 : P E_m0 ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ (s_shift + m_step)
      (Nat.floor (((M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
      ((m_step : ℝ) * δ / w_post * z) N_ab kmax) := by
    have h1 := ep_ico_card_tail_le hv hX hstepLo hδ hw_post hm hmδ (L_tot := K + M)
      (a_idx := K) (b_idx := K + M) (by omega) le_rfl hu_win hu_step z hN kmax
    have hsub : K + M - K = M := by omega
    simpa only [E_m0, XP, hsub] using h1
  have hP_init : P E_init ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ (s_shift + m_step)
      (Nat.floor (((K + M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
      ((m_step : ℝ) * δ / w_max * (z + (K : ℝ) * c - A₀)) N_ab kmax) := by
    have h1 := ep_ico_card_tail_le hv hX hstepLo hδ hw_max hm hmδ (L_tot := K + M)
      (a_idx := 0) (b_idx := K + M) (by omega) le_rfl hu_win hu_step (z + (K : ℝ) * c - A₀)
      hN kmax
    simpa only [E_init, Nat.sub_zero] using h1
  have hP_blk : ∀ b : Fin nBlk, P (E_blk b)
      ≤ ENNReal.ofReal (actPotPlusPaddedTail e δ (s_shift + m_step)
          (Nat.floor (((blkHi b + M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
          ((m_step : ℝ) * δ / w_max * (z + ((blkLo b - 1 : ℕ) : ℝ) * c)) N_ab kmax) := fun b => by
    have h1 := ep_ico_card_tail_le hv hX hstepLo hδ hw_max hm hmδ (L_tot := K + M)
      (a_idx := K - blkHi b) (b_idx := K + M) (by omega) le_rfl hu_win hu_step
      (z + ((blkLo b - 1 : ℕ) : ℝ) * c) hN kmax
    have hlen : K + M - (K - blkHi b) = blkHi b + M := by have := hblk_hi b; omega
    simpa only [E_blk, hlen] using h1
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hP_m0 hP_init))
    ((measure_iUnion_fintype_le P E_blk).trans (Finset.sum_le_sum fun b _ => hP_blk b))).trans ?_
  have hnn_s : 0 ≤ ∑ b : Fin nBlk, actPotPlusPaddedTail e δ (s_shift + m_step)
      (Nat.floor (((blkHi b + M - 1 : ℕ) : ℝ) * stepHi / δ) + m_step)
      ((m_step : ℝ) * δ / w_max * (z + ((blkLo b - 1 : ℕ) : ℝ) * c)) N_ab kmax :=
    Finset.sum_nonneg fun b _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _
  rw [← ENNReal.ofReal_add (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)
      (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _),
    ← ENNReal.ofReal_add (add_nonneg (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)
      (actPotPlusPaddedTail_nonneg hv hδ _ _ _ _ _)) hnn_s]

/-- Single-bin 3-way independent Past × Middle × Future Abel-grid tail for `lastZeroPostTail`. -/
def lastZeroPostBinTail (e : TwoPhaseEpisodes) (s_lo w_bin e_thresh : ℝ)
    (δ stepHi c_pre w_pre w_post A₀ : ℝ) (m_step s_shift s_shift_post K_pre N_post_cells : ℕ)
    {nBlk_pre : ℕ} (blkLo_pre blkHi_pre : Fin nBlk_pre → ℕ)
    (h_grid : ℝ) (N_grid N_ab kmax Nf Ns : ℕ) (z_rem : ℝ) : ℝ :=
  let pE := twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
    ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin (s_lo + e_thresh) Nf Ns
  if z_rem < 0 then pE
  else
    let α := w_post / ((m_step : ℝ) * δ)
    let p_post := s_shift_post + m_step
    let A_mid : ℕ → ℝ := fun j =>
      min pE (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
        ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin
        (max (s_lo + e_thresh) ((j : ℝ) * h_grid / α)) Nf Ns)
    let B_fut : ℕ → ℝ := fun j =>
      min 1 (twoPhasePaddedTail e (((N_post_cells + m_step - 1 : ℕ) : ℝ) * δ)
        (((p_post + 1 : ℕ) : ℝ) * δ) ((j : ℝ) * h_grid / α) N_ab kmax)
    let A_mf : ℕ → ℝ := fun j => abelGridConvRestr pE (antiEnv A_mid) B_fut j
    let B_past : ℕ → ℝ := fun j =>
      epLindleyTail e δ stepHi c_pre w_pre A₀ m_step s_shift K_pre
        blkLo_pre blkHi_pre ((j : ℝ) * h_grid) N_ab kmax
    abelGridConvRestr pE (antiEnv A_mf) B_past (min N_grid (Nat.floor (z_rem / h_grid)))

theorem lastZeroPostBinTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {s_lo w_bin e_thresh δ : ℝ} (hslo : 0 ≤ s_lo) (hw : 0 < w_bin) (hδ : 0 < δ)
    (stepHi c_pre w_pre w_post A₀ : ℝ) (m_step s_shift s_shift_post K_pre N_post_cells : ℕ)
    {nBlk_pre : ℕ} (blkLo_pre blkHi_pre : Fin nBlk_pre → ℕ)
    (h_grid : ℝ) (N_grid N_ab kmax Nf Ns : ℕ) (z_rem : ℝ) :
    0 ≤ lastZeroPostBinTail e s_lo w_bin e_thresh δ stepHi c_pre w_pre w_post A₀
        m_step s_shift s_shift_post K_pre N_post_cells blkLo_pre blkHi_pre
        h_grid N_grid N_ab kmax Nf Ns z_rem := by
  have hpE := twoPhaseLastZeroTail_nonneg (u := s_lo + e_thresh)
    (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
    (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt hslo hw Nf Ns
  unfold lastZeroPostBinTail; dsimp only
  split_ifs
  · exact hpE
  · have hAmid_nn : ∀ j ≤ N_grid, 0 ≤ min
        (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
          ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin (s_lo + e_thresh) Nf Ns)
        (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
          ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin
          (max (s_lo + e_thresh) ((j : ℝ) * h_grid / (w_post / ((m_step : ℝ) * δ)))) Nf Ns) :=
      fun j _ => le_min hpE (twoPhaseLastZeroTail_nonneg
        (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
        (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt hslo hw Nf Ns)
    have hBfut_nn : ∀ j ≤ N_grid, 0 ≤ min 1 (twoPhasePaddedTail e
        (((N_post_cells + m_step - 1 : ℕ) : ℝ) * δ)
        (((s_shift_post + m_step + 1 : ℕ) : ℝ) * δ)
        ((j : ℝ) * h_grid / (w_post / ((m_step : ℝ) * δ))) N_ab kmax) := fun _ _ =>
      le_min zero_le_one (twoPhasePaddedTail_nonneg hv (by positivity) N_ab kmax)
    have hAmf_nn : ∀ j ≤ N_grid, 0 ≤ abelGridConvRestr
        (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
          ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin (s_lo + e_thresh) Nf Ns)
        (antiEnv fun j => min
          (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
            ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin (s_lo + e_thresh) Nf Ns)
          (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
            ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin
            (max (s_lo + e_thresh) ((j : ℝ) * h_grid / (w_post / ((m_step : ℝ) * δ)))) Nf Ns))
        (fun j => min 1 (twoPhasePaddedTail e (((N_post_cells + m_step - 1 : ℕ) : ℝ) * δ)
          (((s_shift_post + m_step + 1 : ℕ) : ℝ) * δ)
          ((j : ℝ) * h_grid / (w_post / ((m_step : ℝ) * δ))) N_ab kmax)) j := fun j hj => by
      have h1 : ∀ k ≤ N_grid, 0 ≤ antiEnv _ k := antiEnv_nonneg hAmid_nn
      unfold abelGridConvRestr
      split_ifs with h0
      · exact le_min hpE (add_nonneg (h1 0 (Nat.zero_le _))
          (mul_nonneg hpE (hBfut_nn 0 (Nat.zero_le _))))
      · refine le_min hpE (add_nonneg (add_nonneg (mul_nonneg hpE (hBfut_nn j hj)) ?_)
          (Finset.sum_nonneg fun r hr => mul_nonneg (le_max_left _ _)
            (h1 (j - 1 - r) (by omega))))
        exact mul_nonneg (sub_nonneg.2 (min_le_left _ _)) (h1 j hj)
    have hBpast_nn : ∀ j ≤ N_grid, 0 ≤ epLindleyTail e δ stepHi c_pre w_pre A₀ m_step s_shift K_pre
        blkLo_pre blkHi_pre ((j : ℝ) * h_grid) N_ab kmax := fun _ _ =>
      epLindleyTail_nonneg hv hδ _ _ _ _ _ _ _ _ _ _ _ _
    have hBpast0_le1 : epLindleyTail e δ stepHi c_pre w_pre A₀ m_step s_shift K_pre
        blkLo_pre blkHi_pre (((0 : ℕ) : ℝ) * h_grid) N_ab kmax ≤ 1 := by
      unfold epLindleyTail
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have h1 : ∀ k ≤ N_grid, 0 ≤ antiEnv _ k := antiEnv_nonneg hAmf_nn
    set k := min N_grid (Nat.floor (z_rem / h_grid))
    have hkN : k ≤ N_grid := min_le_left _ _
    unfold abelGridConvRestr
    split_ifs with h0
    · exact le_min hpE (add_nonneg (h1 0 (Nat.zero_le _))
        (mul_nonneg hpE (hBpast_nn 0 (Nat.zero_le _))))
    · exact le_min hpE (add_nonneg (add_nonneg (mul_nonneg hpE (hBpast_nn k hkN))
        (mul_nonneg (sub_nonneg.2 hBpast0_le1) (h1 k hkN)))
        (Finset.sum_nonneg fun r hr => mul_nonneg (le_max_left _ _)
          (h1 (k - 1 - r) (by omega))))

/-- Full coupled `lastZero` + pre-cut `realLindley` + pure-delay age + post-`0` episode tail. -/
def lastZeroPostTail (e : TwoPhaseEpisodes) (M_s : ℕ) (s : ℕ → ℝ) (s_trunc e_thresh : ℝ)
    (δ stepHi c_pre w_pre w_post A₀ : ℝ) (m_step s_shift s_shift_post K N_post_cells : ℕ)
    (k_cut : Fin M_s → ℕ) (f_age : Fin M_s → ℝ)
    (nBlk_i : Fin M_s → ℕ) (blkLo_i blkHi_i : ∀ i : Fin M_s, Fin (nBlk_i i) → ℕ)
    (h_grid : ℝ) (N_grid m_grid N_ab kmax Nf Ns : ℕ) (z : ℝ) : ℝ :=
  let α := w_post / ((m_step : ℝ) * δ)
  let p_post := s_shift_post + m_step
  min 1 (hpjWindowTail e m_grid N_ab kmax (s M_s) s_trunc
    + ∑ i : Fin M_s,
      lastZeroPostBinTail e (s i.1) (s (i.1 + 1) - s i.1) e_thresh δ stepHi c_pre w_pre w_post A₀
        m_step s_shift s_shift_post (K - k_cut i) N_post_cells (blkLo_i i) (blkHi_i i)
        h_grid N_grid N_ab kmax Nf Ns
        (z - f_age i - (k_cut i : ℝ) * (w_pre - c_pre) - α * ((p_post : ℝ) * δ)))

theorem lastZeroPostTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {M_s : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_strict : ∀ i < M_s, s i < s (i + 1))
    {s_trunc : ℝ} (hstr0 : 0 ≤ s_trunc) (e_thresh : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (stepHi c_pre w_pre w_post A₀ : ℝ) (m_step s_shift s_shift_post K N_post_cells : ℕ)
    (k_cut : Fin M_s → ℕ) (f_age : Fin M_s → ℝ)
    (nBlk_i : Fin M_s → ℕ) (blkLo_i blkHi_i : ∀ i : Fin M_s, Fin (nBlk_i i) → ℕ)
    (h_grid : ℝ) (N_grid m_grid N_ab kmax Nf Ns : ℕ) (z : ℝ) :
    0 ≤ lastZeroPostTail e M_s s s_trunc e_thresh δ stepHi c_pre w_pre w_post A₀
        m_step s_shift s_shift_post K N_post_cells k_cut f_age nBlk_i blkLo_i blkHi_i
        h_grid N_grid m_grid N_ab kmax Nf Ns z := by
  have hs_nn : ∀ i ≤ M_s, 0 ≤ s i := by
    intro i hi; induction i with
    | zero => rw [hs0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hi)).trans (hs_strict k hi).le
  unfold lastZeroPostTail; dsimp only
  exact le_min zero_le_one (add_nonneg (hpjWindowTail_nonneg hv m_grid N_ab kmax (s M_s) hstr0)
    (Finset.sum_nonneg fun i _ => lastZeroPostBinTail_nonneg hv hμlt (hs_nn i.1 i.2.le)
      (sub_pos.2 (hs_strict i.1 i.2)) hδ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

open Classical in
private theorem lastZero_bin_3way_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    (u_anchor : Time) {s_lo w_bin e_thresh : ℝ} (hslo : 0 ≤ s_lo) (hw : 0 < w_bin)
    (he : 0 ≤ e_thresh)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ A₀ c_pre B_pre a_step w_post : ℝ}
    (hstepLo : 0 < stepLo) (hδ : 0 < δ) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c_pre) (hcB : c_pre ≤ B_pre)
    (ha0 : 0 ≤ a_step) (hw_pre : 0 < B_pre + a_step) (hw_post : 0 < w_post)
    {m_step s_shift s_shift_post K_pre N_post_cells : ℕ} (hm : 1 ≤ m_step)
    (hmδ : (m_step : ℝ) * δ ≤ stepLo)
    (hu_win : ∀ j < K_pre, u_lo j ≤ u_hi j ∧ u_hi j - u_lo j ≤ (s_shift : ℝ) * δ)
    (hu_step : ∀ j, j + 1 < K_pre →
      stepLo ≤ u_hi (j + 1) - u_hi j ∧ u_hi (j + 1) - u_hi j ≤ stepHi)
    (hpast : ∀ j < K_pre, u_hi j ≤ u_anchor - (s_lo + w_bin))
    {nBlk_pre : ℕ} {blkLo_pre blkHi_pre : Fin nBlk_pre → ℕ}
    (hblk_lo : ∀ b, 1 ≤ blkLo_pre b) (hblk_le : ∀ b, blkLo_pre b ≤ blkHi_pre b)
    (hblk_hi : ∀ b, blkHi_pre b ≤ K_pre)
    (hblk_cov : ∀ m, 1 ≤ m → m ≤ K_pre → ∃ b : Fin nBlk_pre, blkLo_pre b ≤ m ∧ m ≤ blkHi_pre b)
    {h_grid : ℝ} (hh : 0 < h_grid) (N_grid : ℕ) {N_ab : ℕ} (hN : 1 ≤ N_ab)
    (kmax Nf Ns : ℕ) (z_rem : ℝ) :
    let α := w_post / ((m_step : ℝ) * δ)
    let p_post := s_shift_post + m_step
    let Y₁ : Ω → ℝ := fun ω => X ω (u_anchor - s_lo) - X ω (u_anchor - (s_lo + w_bin))
    let Y₂ : Ω → ℝ := fun ω => X ω u_anchor - X ω (u_anchor - s_lo)
    let U_fut : Ω → ℝ := fun ω => α * ∑ j ∈ Finset.range (N_post_cells + m_step - 1),
      paddedIncK (X ω) δ (p_post + 1) (u_anchor + (j : ℝ) * δ)
    let Q_pre : Ω → ℝ := fun ω =>
      realLindley A₀ c_pre B_pre (cleanPast (X ω) u_lo u_hi)
        (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) K_pre
    P {ω | 0 < Y₁ ω ∧ s_lo + e_thresh < Y₁ ω + Y₂ ω
        ∧ z_rem < Q_pre ω + α * (Y₁ ω + Y₂ ω) + U_fut ω}
      ≤ ENNReal.ofReal (lastZeroPostBinTail e s_lo w_bin e_thresh δ stepHi c_pre (B_pre + a_step)
          w_post A₀ m_step s_shift s_shift_post K_pre N_post_cells blkLo_pre blkHi_pre
          h_grid N_grid N_ab kmax Nf Ns z_rem) := by
  intro α p_post Y₁ Y₂ U_fut Q_pre
  have hα : 0 < α := by dsimp only [α]; positivity
  set s_hi : ℝ := s_lo + w_bin
  set t₁ : Time := u_anchor - s_hi
  set t₂ : Time := u_anchor
  set M_f : ℕ := N_post_cells + m_step - 1
  set pE := twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
    ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin (s_lo + e_thresh) Nf Ns
  have hpE0 : 0 ≤ pE := twoPhaseLastZeroTail_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
    (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt hslo hw Nf Ns
  let E_bin : Set Ω := {ω | 0 < Y₁ ω ∧ s_lo + e_thresh < Y₁ ω + Y₂ ω}
  -- Marginal bound on `P (E_bin ∩ {u < Y₁ + Y₂})` for any `u ≥ s_lo + e_thresh`.
  have hY1_law := hX.law t₁ (u_anchor - s_lo) (by dsimp only [t₁, s_hi]; linarith)
  have hY2_law := hX.law (u_anchor - s_lo) t₂ (by dsimp only [t₂]; linarith)
  have hd1 : u_anchor - s_lo - t₁ = w_bin := by dsimp only [t₁, s_hi]; ring
  have hd2 : t₂ - (u_anchor - s_lo) = s_lo := by dsimp only [t₂]; ring
  rw [hd1] at hY1_law; rw [hd2] at hY2_law
  have hpair_aem : AEMeasurable (fun ω => (Y₁ ω, Y₂ ω)) P :=
    hY1_law.aemeasurable.prodMk hY2_law.aemeasurable
  have hE_bin_nm : NullMeasurableSet E_bin P := by
    have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ s_lo + e_thresh < p.1 + p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    exact hpair_aem.nullMeasurable hS
  have hbin_tail : ∀ u, s_lo + e_thresh ≤ u →
      P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω}
        ≤ ENNReal.ofReal (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
            ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin u Nf Ns) := fun u hu => by
    let ts3 : Fin 3 → Time
      | ⟨0, _⟩ => t₁
      | ⟨1, _⟩ => u_anchor - s_lo
      | ⟨2, _⟩ => t₂
    have hts3_mono : Monotone ts3 := by
      intro x y hxy; fin_cases x <;> fin_cases y <;>
        simp only [ts3, t₁, t₂, s_hi] at * <;> try exact le_rfl
      all_goals first | exact absurd hxy (by decide) | linarith
    have hind12 : IndepFun Y₁ Y₂ P :=
      (hX.increments 2 ts3 hts3_mono).indepFun (show (0 : Fin 2) ≠ 1 by decide)
    let Q12 := P.map (fun ω => (Y₁ ω, Y₂ ω))
    have _ : IsProbabilityMeasure Q12 :=
      (Measure.isProbabilityMeasure_map_iff hpair_aem).2 inferInstance
    have hmap1 : Measure.map (Prod.fst : ℝ × ℝ → ℝ) Q12
        = pauseLaw (Real.toNNReal (e.rate * w_bin)) e.law := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_aem]
      exact hY1_law.map_eq
    have hmap2 : Measure.map (Prod.snd : ℝ × ℝ → ℝ) Q12
        = pauseLaw (Real.toNNReal (e.rate * s_lo)) e.law := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_aem]
      exact hY2_law.map_eq
    have hind_Q12 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) Q12 := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro A B hA hB
      rw [Measure.map_apply_of_aemeasurable hpair_aem ((hA.preimage measurable_fst).inter
          (hB.preimage measurable_snd)),
        Measure.map_apply_of_aemeasurable hpair_aem (hA.preimage measurable_fst),
        Measure.map_apply_of_aemeasurable hpair_aem (hB.preimage measurable_snd)]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.1 hind12) A B hA hB
    have hSm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ u < p.1 + p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    have hpush : P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω}
        = Q12 {p : ℝ × ℝ | 0 < p.1 ∧ u < p.1 + p.2} :=
      (Measure.map_apply_of_aemeasurable hpair_aem hSm).symm
    rw [hpush]
    exact twoPhase_lastZero_bin_le hv hμlt measurable_fst measurable_snd hind_Q12
      hslo hw (by linarith) Nf Ns hmap1 hmap2
  have hPE : P E_bin ≤ ENNReal.ofReal pE := hbin_tail (s_lo + e_thresh) le_rfl
  unfold lastZeroPostBinTail; dsimp only
  by_cases hzneg : z_rem < 0
  · rw [ite_eq_left hzneg]
    refine (measure_mono ?_).trans hPE
    intro ω h; exact ⟨h.1, h.2.1⟩
  rw [ite_eq_right hzneg]
  have hz0 : 0 ≤ z_rem := not_lt.1 hzneg
  -- Independence 1 at cut `t₂ = u_anchor`: `(Y₁, Y₂)` ⟂ᵢ `U_fut`.
  have hfut_aem : AEMeasurable U_fut P := by
    have hterm : ∀ j : ℕ, AEMeasurable (fun ω => paddedIncK (X ω) δ (p_post + 1)
        (t₂ + (j : ℝ) * δ)) P := fun j => by
      have hinc := (hX.law (t₂ + (j : ℝ) * δ) (t₂ + (j : ℝ) * δ + δ) (by linarith)).aemeasurable
      have hm_pad : Measurable fun d : ℝ => d + if 0 < d then ((p_post + 1 : ℕ) : ℝ) * δ else 0 :=
        measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
      exact hm_pad.comp_aemeasurable hinc
    have hsum : AEMeasurable (fun ω => ∑ j ∈ Finset.range M_f,
        paddedIncK (X ω) δ (p_post + 1) (t₂ + (j : ℝ) * δ)) P := by
      have haux : ∀ s : Finset ℕ, AEMeasurable (fun ω => ∑ j ∈ s,
          paddedIncK (X ω) δ (p_post + 1) (t₂ + (j : ℝ) * δ)) P := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          have h1 : (fun ω => ∑ r ∈ insert j s, paddedIncK (X ω) δ (p_post + 1)
              (t₂ + (r : ℝ) * δ)) = fun ω => paddedIncK (X ω) δ (p_post + 1) (t₂ + (j : ℝ) * δ)
                + ∑ r ∈ s, paddedIncK (X ω) δ (p_post + 1) (t₂ + (r : ℝ) * δ) :=
            funext fun ω => Finset.sum_insert hj
          rw [h1]; exact (hterm j).add ih
      exact haux (Finset.range M_f)
    exact aemeasurable_const.mul hsum
  have hind_mid_fut : IndepFun (fun ω => (Y₁ ω, Y₂ ω)) U_fut P := by
    let a1 : Fin 2 → Time | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => u_anchor - s_lo
    let b1 : Fin 2 → Time | ⟨0, _⟩ => u_anchor - s_lo | ⟨1, _⟩ => t₂
    let a2 : Fin M_f → Time := fun j => t₂ + (j.1 : ℝ) * δ
    let b2 : Fin M_f → Time := fun j => t₂ + (j.1 : ℝ) * δ + δ
    have h1 : ∀ r : Fin 2, a1 r ≤ b1 r ∧ b1 r ≤ t₂ := fun r => by
      fin_cases r <;> dsimp only [a1, b1, t₁, t₂, s_hi] <;> constructor <;> linarith
    have h2 : ∀ j : Fin M_f, t₂ ≤ a2 j ∧ a2 j ≤ b2 j := fun j => by
      have hj : (0 : ℝ) ≤ (j.1 : ℝ) * δ := by positivity
      exact ⟨by dsimp only [a2]; linarith, by dsimp only [a2, b2]; linarith⟩
    have h := indepFun_past_future_increments hX t₂ a1 b1 a2 b2 h1 h2
    let φ1 : (Fin 2 → ℝ) → ℝ × ℝ := fun g => (g 0, g 1)
    let φ2 : (Fin M_f → ℝ) → ℝ := fun g =>
      α * ∑ j : Fin M_f, (g j + if 0 < g j then ((p_post + 1 : ℕ) : ℝ) * δ else 0)
    have hφ1 : Measurable φ1 := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hφ2 : Measurable φ2 := measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_pi_apply j).add (Measurable.ite
        (measurableSet_lt measurable_const (measurable_pi_apply j))
        measurable_const measurable_const))
    have heq2 : U_fut = fun ω => φ2 (fun j => X ω (b2 j) - X ω (a2 j)) := by
      funext ω; dsimp only [U_fut, φ2, a2, b2, paddedIncK]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        X ω (t₂ + (j : ℝ) * δ + δ) - X ω (t₂ + (j : ℝ) * δ)
          + if 0 < X ω (t₂ + (j : ℝ) * δ + δ) - X ω (t₂ + (j : ℝ) * δ) then
              ((p_post + 1 : ℕ) : ℝ) * δ else 0) M_f]
    rw [heq2]; exact h.comp hφ1 hφ2
  -- Independence 2 at cut `t₁ = u_anchor - s_hi`: `Q_pre` ⟂ᵢ `((Y₁, Y₂), U_fut)`.
  let ι₁ := (Fin K_pre × {q : ℚ // 0 ≤ q}) ⊕ Fin K_pre
  let a₁ : ι₁ → Time
    | Sum.inl (j, q) => u_lo j.1 - (q.1 : ℝ)
    | Sum.inr j => u_lo j.1
  let b₁ : ι₁ → Time
    | Sum.inl (j, _) => u_lo j.1
    | Sum.inr j => u_hi j.1
  have h₁ : ∀ idx : ι₁, a₁ idx ≤ b₁ idx ∧ b₁ idx ≤ t₁ := by
    rintro (⟨j, q⟩ | j)
    · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
      exact ⟨by dsimp only [a₁, b₁]; linarith, (hu_win j.1 j.2).1.trans (hpast j.1 j.2)⟩
    · exact ⟨(hu_win j.1 j.2).1, hpast j.1 j.2⟩
  let ι₂ := Fin 2 ⊕ Fin M_f
  let a₂ : ι₂ → Time
    | Sum.inl ⟨0, _⟩ => t₁
    | Sum.inl ⟨1, _⟩ => u_anchor - s_lo
    | Sum.inr j => t₂ + (j.1 : ℝ) * δ
  let b₂ : ι₂ → Time
    | Sum.inl ⟨0, _⟩ => u_anchor - s_lo
    | Sum.inl ⟨1, _⟩ => t₂
    | Sum.inr j => t₂ + (j.1 : ℝ) * δ + δ
  have h₂ : ∀ idx : ι₂, t₁ ≤ a₂ idx ∧ a₂ idx ≤ b₂ idx := by
    rintro (r | j)
    · fin_cases r <;> dsimp only [a₂, b₂, t₁, t₂, s_hi] <;> constructor <;> linarith
    · have hj : (0 : ℝ) ≤ (j.1 : ℝ) * δ := by positivity
      exact ⟨by dsimp only [a₂, t₁, t₂, s_hi]; linarith, by dsimp only [a₂, b₂]; linarith⟩
  have hind_p_mf_raw := indepFun_past_future_increments hX t₁ a₁ b₁ a₂ b₂ h₁ h₂
  let clOf : (ι₁ → ℝ) → ℕ → Prop := fun g j =>
    if hj : j < K_pre then
      (⨆ q : {q : ℚ // 0 ≤ q}, g (Sum.inl ((⟨j, hj⟩ : Fin K_pre), q)) - (q.1 : ℝ)) = 0
        ∧ g (Sum.inr (⟨j, hj⟩ : Fin K_pre)) = 0
    else True
  have hcl_m : ∀ j < K_pre, MeasurableSet {g : ι₁ → ℝ | clOf g j} := fun j hj => by
    have heq : {g : ι₁ → ℝ | clOf g j}
        = {g : ι₁ → ℝ | (⨆ q : {q : ℚ // 0 ≤ q},
            g (Sum.inl ((⟨j, hj⟩ : Fin K_pre), q)) - (q.1 : ℝ)) = 0}
          ∩ {g : ι₁ → ℝ | g (Sum.inr (⟨j, hj⟩ : Fin K_pre)) = 0} := by ext g; simp [clOf, hj]
    rw [heq]
    have hm1 : Measurable fun g : ι₁ → ℝ =>
        ⨆ q : {q : ℚ // 0 ≤ q}, g (Sum.inl ((⟨j, hj⟩ : Fin K_pre), q)) - (q.1 : ℝ) :=
      Measurable.iSup fun q =>
        (measurable_pi_apply (Sum.inl ((⟨j, hj⟩ : Fin K_pre), q) : ι₁)).sub_const _
    exact (measurableSet_eq_fun hm1 measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply (Sum.inr (⟨j, hj⟩ : Fin K_pre) : ι₁))
        measurable_const)
  let φ_pre : (ι₁ → ℝ) → ℝ := fun g =>
    realLindley A₀ c_pre B_pre (clOf g) (fun j => if clOf g j then 0 else a_step) K_pre
  have hφ_pre_m : Measurable φ_pre := by
    have hstep : ∀ n ≤ K_pre, Measurable fun g : ι₁ → ℝ =>
        realLindley A₀ c_pre B_pre (clOf g) (fun j => if clOf g j then 0 else a_step) n := by
      intro n; induction n with
      | zero => intro _; simp [realLindley, measurable_const]
      | succ k ih =>
        intro hk; have hcm := hcl_m k hk; simp only [realLindley]
        exact ((measurable_const.max ((ih (Nat.le_of_succ_le hk)).sub
          (Measurable.ite hcm measurable_const measurable_const))).add
          (Measurable.ite hcm measurable_const measurable_const)).add
          (Measurable.ite hcm measurable_const measurable_const)
    exact hstep K_pre le_rfl
  let φ_mf : (ι₂ → ℝ) → (ℝ × ℝ) × ℝ := fun g =>
    ((g (Sum.inl 0), g (Sum.inl 1)),
      α * ∑ j : Fin M_f, (g (Sum.inr j)
        + if 0 < g (Sum.inr j) then ((p_post + 1 : ℕ) : ℝ) * δ else 0))
  have hφ_mf_m : Measurable φ_mf :=
    ((measurable_pi_apply (Sum.inl 0)).prodMk (measurable_pi_apply (Sum.inl 1))).prodMk
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply (Sum.inr j)).add (Measurable.ite
          (measurableSet_lt measurable_const (measurable_pi_apply (Sum.inr j)))
          measurable_const measurable_const)))
  have hQ_eq : Q_pre = fun ω => φ_pre (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) := by
    funext ω
    have heq_n : ∀ n ≤ K_pre,
        realLindley A₀ c_pre B_pre (cleanPast (X ω) u_lo u_hi)
          (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) n
        = realLindley A₀ c_pre B_pre (clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)))
            (fun j => if clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) j then 0 else a_step) n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hcl_iff : cleanPast (X ω) u_lo u_hi k
            ↔ clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) k := by
          unfold cleanPast; dsimp only [clOf]; rw [dite_eq_left (Nat.lt_of_succ_le hk)]
          rw [backlogM_eq_iSup (hX.rightContinuous ω) (u_lo k)]
        rw [realLindley, realLindley, ih (Nat.le_of_succ_le hk)]
        by_cases h : cleanPast (X ω) u_lo u_hi k
        · have h2 := hcl_iff.1 h; simp only [h, h2, ↓reduceIte]
        · have h2 : ¬ clOf (fun idx => X ω (b₁ idx) - X ω (a₁ idx)) k := fun hc => h (hcl_iff.2 hc)
          simp only [h, h2, ↓reduceIte]
    exact heq_n K_pre le_rfl
  have hmf_eq : (fun ω => ((Y₁ ω, Y₂ ω), U_fut ω))
      = fun ω => φ_mf (fun idx => X ω (b₂ idx) - X ω (a₂ idx)) := by
    funext ω; dsimp only [φ_mf, Y₁, Y₂, U_fut, a₂, b₂, paddedIncK]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      X ω (t₂ + (j : ℝ) * δ + δ) - X ω (t₂ + (j : ℝ) * δ)
        + if 0 < X ω (t₂ + (j : ℝ) * δ + δ) - X ω (t₂ + (j : ℝ) * δ) then
            ((p_post + 1 : ℕ) : ℝ) * δ else 0) M_f]
  have hind_pre_mf : IndepFun (fun ω => ((Y₁ ω, Y₂ ω), U_fut ω)) Q_pre P := by
    rw [hQ_eq, hmf_eq]; exact (hind_p_mf_raw.comp hφ_pre_m hφ_mf_m).symm
  have hQ_aem : AEMeasurable Q_pre P := by
    rw [hQ_eq]
    have hvec : AEMeasurable (fun ω (idx : ι₁) => X ω (b₁ idx) - X ω (a₁ idx)) P :=
      aemeasurable_pi_iff.2 fun idx => (hX.law (a₁ idx) (b₁ idx) (h₁ idx).1).aemeasurable
    exact hφ_pre_m.comp_aemeasurable hvec
  -- Step 1: Abel grid convolution of `(E_bin, α * (Y₁ + Y₂))` with independent `U_fut`.
  let A_mid : ℕ → ℝ := fun j =>
    min pE (twoPhaseLastZeroTail (e.weight * e.rate) e.rate₁
      ((1 - e.weight) * e.rate) e.rate₂ s_lo w_bin
      (max (s_lo + e_thresh) ((j : ℝ) * h_grid / α)) Nf Ns)
  let B_fut : ℕ → ℝ := fun j =>
    min 1 (twoPhasePaddedTail e ((M_f : ℝ) * δ) (((p_post + 1 : ℕ) : ℝ) * δ)
      ((j : ℝ) * h_grid / α) N_ab kmax)
  let A_mf : ℕ → ℝ := fun j => abelGridConvRestr pE (antiEnv A_mid) B_fut j
  have hAmid_nn : ∀ j ≤ N_grid, 0 ≤ A_mid j := fun _ _ =>
    le_min hpE0 (twoPhaseLastZeroTail_nonneg (mul_nonneg hv.weight_nonneg hv.rate_nonneg)
      (mul_nonneg (sub_nonneg.2 hv.weight_le_one) hv.rate_nonneg) hv.rate₂_pos hμlt hslo hw Nf Ns)
  have hBfut_nn : ∀ j ≤ N_grid, 0 ≤ B_fut j := fun _ _ =>
    le_min zero_le_one (twoPhasePaddedTail_nonneg hv (by positivity) N_ab kmax)
  have hMid_tail : ∀ j ≤ N_grid,
      P (E_bin ∩ {ω | (j : ℝ) * h_grid < α * (Y₁ ω + Y₂ ω)}) ≤ ENNReal.ofReal (A_mid j) := by
    intro j _
    rw [ENNReal.ofReal_min]
    refine le_min ((measure_mono Set.inter_subset_left).trans hPE) ?_
    have hsub : E_bin ∩ {ω | (j : ℝ) * h_grid < α * (Y₁ ω + Y₂ ω)}
        ⊆ {ω | 0 < Y₁ ω ∧ max (s_lo + e_thresh) ((j : ℝ) * h_grid / α) < Y₁ ω + Y₂ ω} := by
      rintro ω ⟨⟨h1, h2⟩, hgt⟩
      exact ⟨h1, max_lt h2 ((div_lt_iff₀' hα).2 hgt)⟩
    exact (measure_mono hsub).trans (hbin_tail _ (le_max_left _ _))
  have hFut_tail : ∀ j ≤ N_grid, P {ω | (j : ℝ) * h_grid < U_fut ω} ≤ ENNReal.ofReal (B_fut j) := by
    intro j _
    have h1 := episodeProcess_padded_sum_Ioi_le hv hX t₂ hδ
      (pad := ((p_post + 1 : ℕ) : ℝ) * δ) (by positivity) M_f ((j : ℝ) * h_grid / α) hN kmax
    have heq : {ω | (j : ℝ) * h_grid < U_fut ω}
        = {ω | (j : ℝ) * h_grid / α < ∑ r ∈ Finset.range M_f,
            if 0 < X ω (t₂ + ((r + 1 : ℕ) : ℝ) * δ) - X ω (t₂ + (r : ℝ) * δ) then
              (X ω (t₂ + ((r + 1 : ℕ) : ℝ) * δ) - X ω (t₂ + (r : ℝ) * δ))
                + ((p_post + 1 : ℕ) : ℝ) * δ
            else 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, U_fut, paddedIncK]
      rw [div_lt_iff₀' hα]
      have hsum : ∑ r ∈ Finset.range M_f,
            (X ω (t₂ + (r : ℝ) * δ + δ) - X ω (t₂ + (r : ℝ) * δ)
              + if 0 < X ω (t₂ + (r : ℝ) * δ + δ) - X ω (t₂ + (r : ℝ) * δ) then
                  ((p_post + 1 : ℕ) : ℝ) * δ else 0)
          = ∑ r ∈ Finset.range M_f,
            if 0 < X ω (t₂ + ((r + 1 : ℕ) : ℝ) * δ) - X ω (t₂ + (r : ℝ) * δ) then
              (X ω (t₂ + ((r + 1 : ℕ) : ℝ) * δ) - X ω (t₂ + (r : ℝ) * δ))
                + ((p_post + 1 : ℕ) : ℝ) * δ
            else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hstep : t₂ + (r : ℝ) * δ + δ = t₂ + ((r + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        rw [hstep]
        by_cases hdx : 0 < X ω (t₂ + ((r + 1 : ℕ) : ℝ) * δ) - X ω (t₂ + (r : ℝ) * δ)
        · rw [ite_eq_left hdx, ite_eq_left hdx]
        · have h0 : X ω (t₂ + ((r + 1 : ℕ) : ℝ) * δ) - X ω (t₂ + (r : ℝ) * δ) = 0 :=
            le_antisymm (not_lt.1 hdx) (sub_nonneg.2 (hX.monotone ω (by push_cast; linarith)))
          rw [ite_eq_right hdx, ite_eq_right hdx, h0, zero_add]
      rw [hsum]
    rw [heq]; dsimp only [B_fut]; rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact le_min prob_le_one h1
  have hmid_aem : AEMeasurable (fun ω => α * (Y₁ ω + Y₂ ω)) P :=
    aemeasurable_const.mul (hY1_law.aemeasurable.add hY2_law.aemeasurable)
  have hstep1 : ∀ j ≤ N_grid,
      P (E_bin ∩ {ω | (j : ℝ) * h_grid < α * (Y₁ ω + Y₂ ω) + U_fut ω})
        ≤ ENNReal.ofReal (A_mf j) := fun j hj =>
    abelGridConvRestr_sound_aem hE_bin_nm hmid_aem hfut_aem
      (ae_of_all _ fun ω => mul_nonneg hα.le (add_nonneg
        (sub_nonneg.2 (hX.monotone ω (by linarith)))
        (sub_nonneg.2 (hX.monotone ω (by linarith)))))
      (ae_of_all _ fun ω => mul_nonneg hα.le (Finset.sum_nonneg fun r _ => by
        unfold paddedIncK
        have h1 : 0 ≤ X ω (t₂ + (r : ℝ) * δ + δ) - X ω (t₂ + (r : ℝ) * δ) :=
          sub_nonneg.2 (hX.monotone ω (by linarith))
        split_ifs <;> positivity))
      (fun S₁ S₂ hS₁ hS₂ => by
        have hSm : MeasurableSet ({p : ℝ × ℝ | 0 < p.1 ∧ s_lo + e_thresh < p.1 + p.2}
            ∩ (fun p : ℝ × ℝ => α * (p.1 + p.2)) ⁻¹' S₁) :=
          ((measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))).inter
            (hS₁.preimage (measurable_const.mul (measurable_fst.add measurable_snd)))
        have heq : E_bin ∩ (fun ω => α * (Y₁ ω + Y₂ ω)) ⁻¹' S₁
            = (fun ω => (Y₁ ω, Y₂ ω)) ⁻¹' ({p : ℝ × ℝ | 0 < p.1 ∧ s_lo + e_thresh < p.1 + p.2}
              ∩ (fun p : ℝ × ℝ => α * (p.1 + p.2)) ⁻¹' S₁) := by ext ω; simp [E_bin]
        rw [heq]
        exact hind_mid_fut.measure_inter_preimage_eq_mul _ _ hSm hS₂)
      hh hpE0 hPE (antiEnv_nonneg hAmid_nn)
      (fun r _ => antiEnv_le_const (min_le_left _ _) r)
      (fun _ _ hij _ => antiEnv_antitone _ hij) hBfut_nn
      (antiEnv_sound hh hMid_tail) hFut_tail hj
  -- Step 2: Abel grid convolution of `(E_bin, α * (Y₁ + Y₂) + U_fut)` with independent `Q_pre`.
  let B_past : ℕ → ℝ := fun j =>
    epLindleyTail e δ stepHi c_pre (B_pre + a_step) A₀ m_step s_shift K_pre
      blkLo_pre blkHi_pre ((j : ℝ) * h_grid) N_ab kmax
  have hBpast_nn : ∀ j ≤ N_grid, 0 ≤ B_past j := fun _ _ =>
    epLindleyTail_nonneg hv hδ _ _ _ _ _ _ _ _ _ _ _ _
  have hPast_tail : ∀ j ≤ N_grid, P {ω | (j : ℝ) * h_grid < Q_pre ω} ≤ ENNReal.ofReal (B_past j) :=
    fun j _ => measure_ep_realLindley_tail_le hv hX hstepLo hδ hA0 hc0 hcB ha0 hw_pre hm hmδ
      hu_win hu_step hblk_lo hblk_le hblk_hi hblk_cov ((j : ℝ) * h_grid) hN kmax
  have hAmf_nn : ∀ j ≤ N_grid, 0 ≤ A_mf j := fun j hj => by
    have h1 := antiEnv_nonneg hAmid_nn
    have hB0_le1 : B_fut 0 ≤ 1 := min_le_left _ _
    dsimp only [A_mf]; unfold abelGridConvRestr
    split_ifs
    · exact le_min hpE0 (add_nonneg (h1 0 (Nat.zero_le _))
        (mul_nonneg hpE0 (hBfut_nn 0 (Nat.zero_le _))))
    · exact le_min hpE0 (add_nonneg (add_nonneg (mul_nonneg hpE0 (hBfut_nn j hj))
        (mul_nonneg (sub_nonneg.2 hB0_le1) (h1 j hj)))
        (Finset.sum_nonneg fun r hr => mul_nonneg (le_max_left _ _) (h1 (j - 1 - r) (by omega))))
  have hAmf0_le : A_mf 0 ≤ pE := by dsimp only [A_mf]; unfold abelGridConvRestr; simp
  set k_tgt : ℕ := min N_grid (Nat.floor (z_rem / h_grid))
  have hk_le_N : k_tgt ≤ N_grid := min_le_left _ _
  have hk_le_z : (k_tgt : ℝ) * h_grid ≤ z_rem := by
    have h1 : (k_tgt : ℝ) ≤ (Nat.floor (z_rem / h_grid) : ℝ) := by exact_mod_cast min_le_right _ _
    have h2 := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hz0 hh.le))
    nlinarith
  have hmf_aem : AEMeasurable (fun ω => α * (Y₁ ω + Y₂ ω) + U_fut ω) P :=
    hmid_aem.add hfut_aem
  have hstep2 := abelGridConvRestr_sound_aem hE_bin_nm hmf_aem hQ_aem
    (ae_of_all _ fun ω => add_nonneg (mul_nonneg hα.le (add_nonneg
      (sub_nonneg.2 (hX.monotone ω (by linarith)))
      (sub_nonneg.2 (hX.monotone ω (by linarith)))))
      (mul_nonneg hα.le (Finset.sum_nonneg fun r _ => by
        unfold paddedIncK
        have h1 : 0 ≤ X ω (t₂ + (r : ℝ) * δ + δ) - X ω (t₂ + (r : ℝ) * δ) :=
          sub_nonneg.2 (hX.monotone ω (by linarith))
        split_ifs <;> positivity)))
    (ae_of_all _ fun ω => realLindley_nonneg A₀ c_pre B_pre hcB _
      (fun j => by by_cases h : cleanPast (X ω) u_lo u_hi j <;> simp [h, ha0]) K_pre)
    (fun S₁ S₂ hS₁ hS₂ => by
      have hSm : MeasurableSet ({q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ s_lo + e_thresh < q.1.1 + q.1.2}
          ∩ (fun q : (ℝ × ℝ) × ℝ => α * (q.1.1 + q.1.2) + q.2) ⁻¹' S₁) :=
        ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
          (measurableSet_lt measurable_const
            ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)))).inter
          (hS₁.preimage ((measurable_const.mul
            ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst))).add
            measurable_snd))
      have heq : E_bin ∩ (fun ω => α * (Y₁ ω + Y₂ ω) + U_fut ω) ⁻¹' S₁
          = (fun ω => ((Y₁ ω, Y₂ ω), U_fut ω)) ⁻¹'
              ({q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ s_lo + e_thresh < q.1.1 + q.1.2}
                ∩ (fun q : (ℝ × ℝ) × ℝ => α * (q.1.1 + q.1.2) + q.2) ⁻¹' S₁) := by
        ext ω; simp [E_bin]
      rw [heq]
      exact hind_pre_mf.measure_inter_preimage_eq_mul _ _ hSm hS₂)
    hh hpE0 hPE (antiEnv_nonneg hAmf_nn)
    (fun r _ => antiEnv_le_const hAmf0_le r)
    (fun _ _ hij _ => antiEnv_antitone _ hij) hBpast_nn
    (antiEnv_sound hh hstep1) hPast_tail hk_le_N
  refine (measure_mono ?_).trans hstep2
  rintro ω ⟨h1, h2, hgt⟩
  refine ⟨⟨h1, h2⟩, ?_⟩
  change (k_tgt : ℝ) * h_grid < (α * (Y₁ ω + Y₂ ω) + U_fut ω) + Q_pre ω
  linarith

open Classical in
/-- **Coupled `lastZero` + pre-cut `realLindley` + pure-delay age + post-`0` episode tail
(`measure_lastZero_coupled_post_tail_le`):**
splits `{e_thresh < backlogM X u_anchor ∧ z < Q_pre(K) + D_age + X_post(M)}` via
`lastZero_dichotomy_with_age` into `hpjWindowTail` plus `M_s` 3-way independent Past × Middle ×
Future Abel convolutions (`lastZeroPostBinTail`). -/
theorem measure_lastZero_coupled_post_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : TwoPhaseEpisodes} (hv : e.Valid) (hμlt : e.rate₂ < e.rate₁)
    {X : Ω → Time → ℝ} (hX : EpisodeProcess e.rate e.law X P)
    (hX_tame : ∀ᵐ ω ∂P, GenerativeWorld.Tame (X ω))
    (u_anchor : Time) {e_thresh : ℝ} (he : 0 ≤ e_thresh)
    {M_s : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_strict : ∀ i < M_s, s i < s (i + 1))
    {s_trunc : ℝ} (hstr0 : 0 ≤ s_trunc) (hstr_lt : s_trunc < s M_s)
    {u_lo u_hi : ℕ → Time} {stepLo stepHi δ A₀ c_pre B_pre a_step w_post : ℝ}
    (hstepLo : 0 < stepLo) (hδ : 0 < δ) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c_pre) (hcB : c_pre ≤ B_pre)
    (ha0 : 0 ≤ a_step) (hw_pre : 0 < B_pre + a_step) (hw_post : 0 < w_post)
    {m_step s_shift s_shift_post K M_post N_post_cells : ℕ} (hm : 1 ≤ m_step)
    (hmδ : (m_step : ℝ) * δ ≤ stepLo)
    (hu_win_pre : ∀ j < K, u_lo j ≤ u_hi j ∧ u_hi j - u_lo j ≤ (s_shift : ℝ) * δ)
    (hu_win_post : ∀ j, K ≤ j → j < K + M_post →
      u_lo j ≤ u_hi j ∧ u_hi j - u_lo j ≤ (s_shift_post : ℝ) * δ
        ∧ u_anchor ≤ u_hi j ∧ u_hi j < u_anchor + (N_post_cells : ℝ) * δ)
    (hu_step : ∀ j, j + 1 < K + M_post →
      stepLo ≤ u_hi (j + 1) - u_hi j ∧ u_hi (j + 1) - u_hi j ≤ stepHi)
    {k_cut : Fin M_s → ℕ} (hcut_le : ∀ i, k_cut i ≤ K)
    (hcut_past : ∀ i : Fin M_s, ∀ j < K - k_cut i, u_hi j ≤ u_anchor - s (i.1 + 1))
    {D_age : Ω → ℝ} {f_age : Fin M_s → ℝ}
    (hD_age : ∀ ω, e_thresh < backlogM (X ω) u_anchor →
      ∃ T ≤ u_anchor, (∀ r ∈ Set.Icc T u_anchor, 0 < backlogM (X ω) r)
        ∧ ∀ i : Fin M_s, u_anchor - s (i.1 + 1) ≤ T → D_age ω ≤ f_age i)
    {nBlk_i : Fin M_s → ℕ} {blkLo_i blkHi_i : ∀ i : Fin M_s, Fin (nBlk_i i) → ℕ}
    (hblk_lo : ∀ i b, 1 ≤ blkLo_i i b) (hblk_le : ∀ i b, blkLo_i i b ≤ blkHi_i i b)
    (hblk_hi : ∀ i b, blkHi_i i b ≤ K - k_cut i)
    (hblk_cov : ∀ i m, 1 ≤ m → m ≤ K - k_cut i →
      ∃ b : Fin (nBlk_i i), blkLo_i i b ≤ m ∧ m ≤ blkHi_i i b)
    {h_grid : ℝ} (hh : 0 < h_grid) (N_grid : ℕ) {m_grid N_ab : ℕ} (hm_grid : 0 < m_grid)
    (hN : 1 ≤ N_ab) (kmax Nf Ns : ℕ) (z : ℝ) :
    P {ω | e_thresh < backlogM (X ω) u_anchor
        ∧ z < realLindley A₀ c_pre B_pre (cleanPast (X ω) u_lo u_hi)
              (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) K
            + D_age ω
            + w_post * (((Finset.Ico K (K + M_post)).filter fun j =>
                ¬ cleanPast (X ω) u_lo u_hi j).card : ℝ)}
      ≤ ENNReal.ofReal (lastZeroPostTail e M_s s s_trunc e_thresh δ stepHi c_pre
          (B_pre + a_step) w_post A₀ m_step s_shift s_shift_post K N_post_cells k_cut f_age
          nBlk_i blkLo_i blkHi_i h_grid N_grid m_grid N_ab kmax Nf Ns z) := by
  have hs_nn : ∀ i ≤ M_s, 0 ≤ s i := by
    intro i hi; induction i with
    | zero => rw [hs0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hi)).trans (hs_strict k hi).le
  have hu_diff : ∀ i j, i ≤ j → j < K + M_post → ((j - i : ℕ) : ℝ) * stepLo ≤ u_hi j - u_hi i := by
    intro i j hij hjL
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp
      · have h1 := ih (by omega) (by omega)
        have h2 := (hu_step m hjL).1
        have hsub : ((m + 1 - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + 1 := by
          have : m + 1 - i = (m - i) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hsub]; nlinarith
  set α : ℝ := w_post / ((m_step : ℝ) * δ)
  set p_post : ℕ := s_shift_post + m_step
  have hα : 0 < α := by dsimp only [α]; positivity
  unfold lastZeroPostTail; dsimp only
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  let E_trunc : Set Ω := {ω | s_trunc < backlogM (X ω) (u_anchor - s M_s)
      + (X ω u_anchor - X ω (u_anchor - s M_s))}
  let E_bin_full : Fin M_s → Set Ω := fun i =>
    let Y₁ := fun ω => X ω (u_anchor - s i.1) - X ω (u_anchor - s (i.1 + 1))
    let Y₂ := fun ω => X ω u_anchor - X ω (u_anchor - s i.1)
    let U_fut := fun ω => α * ∑ j ∈ Finset.range (N_post_cells + m_step - 1),
      paddedIncK (X ω) δ (p_post + 1) (u_anchor + (j : ℝ) * δ)
    let Q_pre := fun ω => realLindley A₀ c_pre B_pre (cleanPast (X ω) u_lo u_hi)
      (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) (K - k_cut i)
    {ω | 0 < Y₁ ω ∧ s i.1 + e_thresh < Y₁ ω + Y₂ ω
      ∧ z - f_age i - (k_cut i : ℝ) * (B_pre + a_step - c_pre) - α * ((p_post : ℝ) * δ)
          < Q_pre ω + α * (Y₁ ω + Y₂ ω) + U_fut ω}
  have hcov : {ω | e_thresh < backlogM (X ω) u_anchor
        ∧ z < realLindley A₀ c_pre B_pre (cleanPast (X ω) u_lo u_hi)
              (fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step) K
            + D_age ω
            + w_post * (((Finset.Ico K (K + M_post)).filter fun j =>
                ¬ cleanPast (X ω) u_lo u_hi j).card : ℝ)}
      ≤ᵐ[P] E_trunc ∪ ⋃ i : Fin M_s, E_bin_full i := by
    filter_upwards [hX_tame] with ω htame ⟨hbl, hz_lt⟩
    obtain ⟨T, -, hpos_age, hD_le⟩ := hD_age ω hbl
    rcases lastZero_dichotomy_with_age (hX.monotone ω) (hX.rightContinuous ω) htame he hbl
        hpos_age hs0 hs_strict with htr | ⟨i, hiM, hi_age, hbl_le_inc, hinc1, hinc2⟩
    · left; change s_trunc < _; linarith
    · right
      refine Set.mem_iUnion.2 ⟨⟨i, hiM⟩, ?_⟩
      -- Bound `X_post` via `card_shifted_spaced_active_of_cleanPast` anchored at `u_anchor`!
      let S_post := (Finset.Ico K (K + M_post)).filter fun j => ¬ cleanPast (X ω) u_lo u_hi j
      have hcard := card_shifted_spaced_active_of_cleanPast (hX.monotone ω) (hX.rightContinuous ω)
        hδ hm (a := u_anchor) (s_shift := s_shift_post) (N := N_post_cells) (S := S_post)
        (u_lo := u_lo) (u_hi := u_hi)
        (fun j hj => by
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
          exact ⟨(hu_win_post j hj1 hj2).2.2.1, (hu_win_post j hj1 hj2).2.2.2⟩)
        (fun j hj => by
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
          exact ⟨(hu_win_post j hj1 hj2).1, (hu_win_post j hj1 hj2).2.1⟩)
        (fun j hj => (Finset.mem_filter.1 hj).2)
        (fun j₁ hj₁ j₂ hj₂ hne => by
          have hj₁L := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj₁).1).2
          have hj₂L := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj₂).1).2
          rcases lt_or_gt_of_ne hne with h12 | h21
          · have hd := hu_diff j₁ j₂ h12.le hj₂L
            have h1 : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j₂ - j₁)
            rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith
          · have hd := hu_diff j₂ j₁ h21.le hj₁L
            have h1 : (1 : ℝ) ≤ ((j₁ - j₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j₁ - j₂)
            rw [abs_of_nonneg (by nlinarith)]; nlinarith)
      have hsum := activeCellDur_sum_le (hX.monotone ω) (hX.rightContinuous ω) u_anchor hδ
        p_post (N_post_cells + m_step - 1)
      have hact_le : actPot (X ω) δ p_post u_anchor
          ≤ (X ω u_anchor - X ω (u_anchor - s (i + 1))) + (p_post : ℝ) * δ := by
        unfold actPot
        have hrm : (remAct (X ω) δ p_post u_anchor : ℝ) * δ ≤ (p_post : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast remAct_le (X ω) δ p_post u_anchor) hδ.le
        linarith
      have hpost_le : w_post * (S_post.card : ℝ)
          ≤ α * ((X ω u_anchor - X ω (u_anchor - s (i + 1))) + (p_post : ℝ) * δ
              + ∑ j ∈ Finset.range (N_post_cells + m_step - 1),
                  paddedIncK (X ω) δ (p_post + 1) (u_anchor + (j : ℝ) * δ)) := by
        have hmδ_pos : 0 < (m_step : ℝ) * δ := by positivity
        have hle := mul_le_mul_of_nonneg_left
          (hcard.trans (hsum.trans (add_le_add hact_le le_rfl))) hα.le
        have hsimp : α * ((m_step : ℝ) * δ * (S_post.card : ℝ)) = w_post * (S_post.card : ℝ) := by
          dsimp only [α]; field_simp [hmδ_pos.ne']
        linarith
      have hD_i := hD_le ⟨i, hiM⟩ hi_age
      have hQ_add := realLindley_add_le (A₀ := A₀) (c := c_pre) (B := B_pre) (xMax := a_step)
        hc0 hcB (cleanPast (X ω) u_lo u_hi)
        (X := fun j => if cleanPast (X ω) u_lo u_hi j then 0 else a_step)
        (fun j => by by_cases h : cleanPast (X ω) u_lo u_hi j <;> simp [h, ha0])
        (fun j => by by_cases h : cleanPast (X ω) u_lo u_hi j <;> simp [h, ha0])
        (K - k_cut ⟨i, hiM⟩) (k_cut ⟨i, hiM⟩)
      have hK_eq : K - k_cut ⟨i, hiM⟩ + k_cut ⟨i, hiM⟩ = K := Nat.sub_add_cancel (hcut_le ⟨i, hiM⟩)
      rw [hK_eq] at hQ_add
      have hadd_Y : (X ω (u_anchor - s i) - X ω (u_anchor - s (i + 1)))
            + (X ω u_anchor - X ω (u_anchor - s i))
          = X ω u_anchor - X ω (u_anchor - s (i + 1)) := by ring
      refine ⟨hinc1, by rwa [hadd_Y], ?_⟩
      rw [hadd_Y]
      linarith
  have hP_trunc :
      P E_trunc ≤ ENNReal.ofReal (hpjWindowTail e m_grid N_ab kmax (s M_s) s_trunc) := by
    have h1 := measure_backlogM_add_inc_gt_le hv hX (u_anchor - s M_s) (hs_nn M_s le_rfl) hstr0
      hm_grid hN kmax
    have heq : u_anchor - s M_s + s M_s = u_anchor := by ring
    simpa only [E_trunc, heq] using h1
  have hP_bin : ∀ i : Fin M_s, P (E_bin_full i)
      ≤ ENNReal.ofReal (lastZeroPostBinTail e (s i.1) (s (i.1 + 1) - s i.1) e_thresh δ stepHi
          c_pre (B_pre + a_step) w_post A₀ m_step s_shift s_shift_post (K - k_cut i) N_post_cells
          (blkLo_i i) (blkHi_i i) h_grid N_grid N_ab kmax Nf Ns
          (z - f_age i - (k_cut i : ℝ) * (B_pre + a_step - c_pre) - α * ((p_post : ℝ) * δ))) := by
    intro i
    have hs_add : s i.1 + (s (i.1 + 1) - s i.1) = s (i.1 + 1) := by ring
    have h1 := lastZero_bin_3way_le hv hμlt hX u_anchor (hs_nn i.1 i.2.le)
      (sub_pos.2 (hs_strict i.1 i.2)) he hstepLo hδ hA0 hc0 hcB ha0 hw_pre hw_post hm hmδ
      (s_shift_post := s_shift_post) (N_post_cells := N_post_cells)
      (fun j hj => hu_win_pre j (lt_of_lt_of_le hj (Nat.sub_le K _)))
      (fun j hj => hu_step j (by have := Nat.sub_le K (k_cut i); omega))
      (fun j hj => by rw [hs_add]; exact hcut_past i j hj)
      (hblk_lo i) (hblk_le i) (hblk_hi i) (hblk_cov i) hh N_grid hN kmax Nf Ns
      (z - f_age i - (k_cut i : ℝ) * (B_pre + a_step - c_pre) - α * ((p_post : ℝ) * δ))
    simpa only [E_bin_full, hs_add] using h1
  refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hP_trunc ((measure_iUnion_fintype_le P E_bin_full).trans
    (Finset.sum_le_sum fun i _ => hP_bin i))).trans ?_
  have hnn_b : ∀ i : Fin M_s, 0 ≤ lastZeroPostBinTail e (s i.1) (s (i.1 + 1) - s i.1) e_thresh
      δ stepHi c_pre (B_pre + a_step) w_post A₀ m_step s_shift s_shift_post (K - k_cut i)
      N_post_cells (blkLo_i i) (blkHi_i i) h_grid N_grid N_ab kmax Nf Ns
      (z - f_age i - (k_cut i : ℝ) * (B_pre + a_step - c_pre) - α * ((p_post : ℝ) * δ)) :=
    fun i => lastZeroPostBinTail_nonneg hv hμlt (hs_nn i.1 i.2.le)
      (sub_pos.2 (hs_strict i.1 i.2)) hδ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn_b i),
    ← ENNReal.ofReal_add (hpjWindowTail_nonneg hv m_grid N_ab kmax (s M_s) hstr0)
      (Finset.sum_nonneg fun i _ => hnn_b i)]

/-- Contiguous-window pre+post redrawn-jitter `realLindley` tail (`redrawnLindleyPostTail`). -/
def redrawnLindleyPostTail (a d_thr δ_c W_cell stepHi c w_pre w_post A₀ : ℝ) (m_mult K M : ℕ)
    (θ_m0 v₀_m0 v₁_m0 ρ_m0 θ₀ v₀₀ v₁₀ ρ₀ : ℝ) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ)
    (θb v₀b v₁b ρb : Fin nBlk → ℝ) (z : ℝ) : ℝ :=
  if z < 0 then 1
  else
    let w_max := max w_pre w_post
    min 1 (
      redrawnBlockTail a d_thr θ_m0 v₀_m0 v₁_m0 ρ_m0
        (Nat.floor ((((M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
        (z / (w_post * (m_mult : ℝ)))
      + redrawnBlockTail a d_thr θ₀ v₀₀ v₁₀ ρ₀
        (Nat.floor ((((K + M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
        ((z + (K : ℝ) * c - A₀) / (w_max * (m_mult : ℝ)))
      + ∑ b : Fin nBlk,
        redrawnBlockTail a d_thr (θb b) (v₀b b) (v₁b b) (ρb b)
          (Nat.floor ((((blkHi b + M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
          ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / (w_max * (m_mult : ℝ))))

theorem redrawnLindleyPostTail_nonneg {a d_thr : ℝ} (ha : 0 < a) (hd : 0 ≤ d_thr)
    (δ_c W_cell stepHi c w_pre w_post A₀ : ℝ) (m_mult K M : ℕ)
    {θ_m0 v₀_m0 v₁_m0 ρ_m0 θ₀ v₀₀ v₁₀ ρ₀ : ℝ}
    (hv₀_m0 : 0 ≤ v₀_m0) (hv₁_m0 : 0 ≤ v₁_m0) (hρ_m0 : 0 ≤ ρ_m0)
    (hv₀₀ : 0 ≤ v₀₀) (hv₁₀ : 0 ≤ v₁₀) (hρ₀ : 0 ≤ ρ₀)
    {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ) {θb v₀b v₁b ρb : Fin nBlk → ℝ}
    (hv₀b : ∀ b, 0 ≤ v₀b b) (hv₁b : ∀ b, 0 ≤ v₁b b) (hρb : ∀ b, 0 ≤ ρb b) (z : ℝ) :
    0 ≤ redrawnLindleyPostTail a d_thr δ_c W_cell stepHi c w_pre w_post A₀ m_mult K M
        θ_m0 v₀_m0 v₁_m0 ρ_m0 θ₀ v₀₀ v₁₀ ρ₀ blkLo blkHi θb v₀b v₁b ρb z := by
  unfold redrawnLindleyPostTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (add_nonneg (add_nonneg
      (redrawnBlockTail_nonneg ha hd hv₀_m0 hv₁_m0 hρ_m0 _ _)
      (redrawnBlockTail_nonneg ha hd hv₀₀ hv₁₀ hρ₀ _ _))
      (Finset.sum_nonneg fun b _ => redrawnBlockTail_nonneg ha hd (hv₀b b) (hv₁b b) (hρb b) _ _))

open Classical in
private theorem redrawn_ico_card_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    {r a W_cell stepLo stepHi δ_c d_thr w θ v₀ v₁ ρ : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hstepLo : 0 < stepLo) (hδ : 0 < δ_c)
    (hd : 0 ≤ d_thr) (hw : 0 < w) (hθ : 0 ≤ θ) (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁) (hρ : 0 ≤ ρ)
    (hmC : Measurable C) (hmL : Measurable L)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) C P)
    (hL_iid : iIndepFun (fun z ω => L ω z) P)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    (hind_CL : IndepFun C L P)
    (hA0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ).1.1 * v₀
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ).1.2 * v₁ ≤ ρ * v₀)
    (hA1 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ).2.1 * v₀
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ).2.2 * v₁ ≤ ρ * v₁)
    {u_lo u_hi : ℕ → Time} {m_mult L_tot a_idx b_idx : ℕ} (hm : 1 ≤ m_mult)
    (hab : a_idx < b_idx) (hbL : b_idx ≤ L_tot)
    (hmult : W_cell + δ_c ≤ (m_mult : ℝ) * stepLo)
    (hu_win : ∀ i < L_tot, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ W_cell)
    (hu_step : ∀ i, i + 1 < L_tot → stepLo ≤ u_lo (i + 1) - u_lo i ∧ u_lo (i + 1) - u_lo i ≤ stepHi)
    (thr : ℝ) :
    P {ω | thr < w * (((Finset.Ico a_idx b_idx).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
      ≤ ENNReal.ofReal (redrawnBlockTail a d_thr θ v₀ v₁ ρ
          (Nat.floor ((((b_idx - a_idx - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
          (thr / (w * (m_mult : ℝ)))) := by
  -- Shift index by `a_idx` to work on `Ico 0 (b_idx - a_idx)`.
  set len : ℕ := b_idx - a_idx
  let u_lo' : ℕ → Time := fun i => u_lo (a_idx + i)
  let u_hi' : ℕ → Time := fun i => u_hi (a_idx + i)
  have hcard_eq : ∀ ω, ((Finset.Ico a_idx b_idx).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card
      = ((Finset.Ico (len - len) len).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo' u_hi' d_thr i).card := by
    intro ω
    rw [Nat.sub_self]
    refine Finset.card_bij (fun i _ => i - a_idx) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.1 h1
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, ?_⟩
      have hadd : a_idx + (i - a_idx) = i := by omega
      simpa only [redrawnWindowHit, u_lo', u_hi', hadd] using h2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hi₁).1).1
      have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hi₂).1).1
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      obtain ⟨_, hj2⟩ := Finset.mem_Ico.1 h1
      refine ⟨a_idx + j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h2⟩, by omega⟩
  have hset_eq : {ω | thr < w * (((Finset.Ico a_idx b_idx).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
      = {ω | thr < w * (((Finset.Ico (len - len) len).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo' u_hi' d_thr i).card : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hcard_eq ω]
  rw [hset_eq]
  -- Direct bound via `card_redrawn_ticks_le_mul_cells` + `lintegral_exp_redrawn1_markov_le`.
  unfold redrawnBlockTail
  by_cases hneg : thr / (w * (m_mult : ℝ)) < 0
  · rw [ite_eq_left hneg, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hneg, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hu_diff : ∀ i j, i ≤ j → j < len →
      ((j - i : ℕ) : ℝ) * stepLo ≤ u_lo' j - u_lo' i
        ∧ u_lo' j - u_lo' i ≤ ((j - i : ℕ) : ℝ) * stepHi := by
    intro i j hij hjL
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp
      · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
        obtain ⟨hs1, hs2⟩ := hu_step (a_idx + m) (by dsimp only [len] at hjL; omega)
        have hsub : ((m + 1 - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + 1 := by
          have : m + 1 - i = (m - i) + 1 := by omega
          rw [this]; push_cast; rfl
        have hadd1 : a_idx + m + 1 = a_idx + (m + 1) := by omega
        dsimp only [u_lo'] at h1 h2 ⊢; rw [hadd1] at hs1 hs2
        rw [hsub]; constructor <;> nlinarith
  set u₀ : Time := u_lo' 0
  set N_cells : ℕ := Nat.floor ((((len - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1
  let badCell : ℕ → Ω → Prop := fun k ω =>
    ∃ z : ℤ, ⌊C ω (u₀ + (k : ℝ) * δ_c)⌋ ≤ z
      ∧ z ≤ ⌊C ω (u₀ + (k : ℝ) * δ_c + δ_c)⌋ ∧ d_thr < L ω z
  set t_c : ℝ := thr / (w * (m_mult : ℝ))
  let g : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (θ * ∑ k ∈ Finset.range N_cells, if badCell k ω then (1 : ℝ) else 0))
  have hcov : {ω | thr < w * (((Finset.Ico (len - len) len).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo' u_hi' d_thr i).card : ℝ)}
      ⊆ {ω | ENNReal.ofReal (Real.exp (θ * t_c)) ≤ g ω} := by
    intro ω hω
    have hcard := card_redrawn_ticks_le_mul_cells (hC_ep.monotone ω) (L := L ω)
      (d_thr := d_thr) hstepLo hδ hmult (a := u₀) (K := len) (R := len) (N_cells := N_cells)
      (u_lo := u_lo') (u_hi := u_hi')
      (fun i hi => by
        rw [Nat.sub_self] at hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        obtain ⟨hd1, hd2⟩ := hu_diff 0 i hi1 hi2
        obtain ⟨hw1, hw2⟩ := hu_win (a_idx + i) (by dsimp only [len] at hi2; omega)
        have hnn : 0 ≤ (i : ℝ) * stepLo := by positivity
        have hlt_N : ((len - 1 : ℕ) : ℝ) * stepHi + W_cell < (N_cells : ℝ) * δ_c := by
          have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one
            ((((len - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c))
          dsimp only [N_cells]; push_cast; linarith
        refine ⟨by dsimp only [u₀]; simp at hd1; linarith, hw1, hw2, ?_⟩
        dsimp only [u₀, u_lo', u_hi'] at hd2 ⊢
        rcases eq_or_lt_of_le (show 0 ≤ (len - 1 : ℕ) from Nat.zero_le _) with hL0 | hL_pos
        · have hi0 : i = 0 := by omega
          subst hi0
          have : ((len - 1 : ℕ) : ℝ) = 0 := by exact_mod_cast hL0.symm
          rw [this, zero_mul, zero_add] at hlt_N; simp only [Nat.add_zero] at hw2 ⊢; linarith
        · have hdiff_le : (i : ℝ) ≤ ((len - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : i ≤ len - 1)
          have hsh_nn : 0 ≤ stepHi := by
            have := hu_step a_idx (by dsimp only [len] at hL_pos; omega); linarith
          simp only [Nat.sub_zero] at hd2
          nlinarith [mul_le_mul_of_nonneg_right hdiff_le hsh_nn])
      (fun i hi j hj hij => (hu_diff i j hij (Finset.mem_Ico.1 hj).2).1)
    have hsum_card : ∑ k ∈ Finset.range N_cells, (if badCell k ω then (1 : ℝ) else 0)
        = (((Finset.range N_cells).filter fun k => badCell k ω).card : ℝ) := by simp
    have hwm : 0 < w * (m_mult : ℝ) := by positivity
    have hcard_r : (((Finset.Ico (len - len) len).filter fun i =>
          redrawnWindowHit (C ω) (L ω) u_lo' u_hi' d_thr i).card : ℝ)
        ≤ (m_mult : ℝ) * (((Finset.range N_cells).filter fun k => badCell k ω).card : ℝ) := by
      exact_mod_cast hcard
    have htc_lt : t_c < ∑ k ∈ Finset.range N_cells, if badCell k ω then (1 : ℝ) else 0 := by
      rw [hsum_card]; dsimp only [t_c]
      rw [div_lt_iff₀ hwm]; change thr < _ at hω; nlinarith
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htc_lt.le hθ))
  have hmarkov := mul_meas_ge_le_lintegral₀ (f := g) (μ := P)
    (by
      have hm_bad : ∀ k : ℕ, MeasurableSet {ω | badCell k ω} := fun k => by
        have hm1 : Measurable fun ω => ⌊C ω (u₀ + (k : ℝ) * δ_c)⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC)
        have hm2 : Measurable fun ω => ⌊C ω (u₀ + (k : ℝ) * δ_c + δ_c)⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC)
        have heq : {ω | badCell k ω} = ⋃ z : ℤ,
            ({ω | ⌊C ω (u₀ + (k : ℝ) * δ_c)⌋ ≤ z}
              ∩ {ω | z ≤ ⌊C ω (u₀ + (k : ℝ) * δ_c + δ_c)⌋}
              ∩ {ω | d_thr < L ω z}) := by ext ω; simp [badCell, and_assoc]
        rw [heq]
        refine MeasurableSet.iUnion fun z => ((measurableSet_le hm1 measurable_const).inter
          (measurableSet_le measurable_const hm2)).inter
          (measurableSet_lt measurable_const ((measurable_pi_apply z).comp hmL))
      exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
          Measurable.ite (hm_bad k) measurable_const measurable_const)))).aemeasurable)
    (ENNReal.ofReal (Real.exp (θ * t_c)))
  have hmgf := lintegral_exp_redrawn1_markov_le hr ha hδ.le le_rfl hd hθ hv₀ hv₁ hρ hmC hmL
    hC_ep hL_iid hL_law hind_CL hA0 hA1 u₀ N_cells
  have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (θ * t_c)) :=
    ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hne_top : ENNReal.ofReal (Real.exp (θ * t_c)) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (measure_mono hcov).trans ?_
  have hdiv : P {ω | ENNReal.ofReal (Real.exp (θ * t_c)) ≤ g ω}
      ≤ (∫⁻ ω, g ω ∂P) / ENNReal.ofReal (Real.exp (θ * t_c)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_e.ne') (Or.inl hne_top), mul_comm]
    exact hmarkov
  refine hdiv.trans ((ENNReal.div_le_div_right hmgf _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 1; rw [show -θ * t_c = -(θ * t_c) by ring, Real.exp_neg, div_eq_mul_inv]; ring

open Classical in
/-- **Contiguous-window pre+post redrawn-jitter `realLindley` tail
(`measure_redrawn_lindley_add_post_tail_le`):**
bounds `P {ω | z < Q_red(K) + w_post * |{k ∈ Ico K (K + M) | redrawnWindowHit ... k}|}`. -/
theorem measure_redrawn_lindley_add_post_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    {r a W_cell stepLo stepHi δ_c d_thr A₀ c B a_step w_post : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hstepLo : 0 < stepLo) (hδ : 0 < δ_c)
    (hd : 0 ≤ d_thr) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B) (ha0 : 0 ≤ a_step)
    (hw_pre : 0 < B + a_step) (hw_post : 0 < w_post)
    (hmC : Measurable C) (hmL : Measurable L)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) C P)
    (hL_iid : iIndepFun (fun z ω => L ω z) P)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    (hind_CL : IndepFun C L P)
    {u_lo u_hi : ℕ → Time} {m_mult K M : ℕ} (hm : 1 ≤ m_mult) (hM : 1 ≤ M)
    (hmult : W_cell + δ_c ≤ (m_mult : ℝ) * stepLo)
    (hu_win : ∀ i < K + M, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ W_cell)
    (hu_step : ∀ i, i + 1 < K + M →
      stepLo ≤ u_lo (i + 1) - u_lo i ∧ u_lo (i + 1) - u_lo i ≤ stepHi)
    {θ_m0 v₀_m0 v₁_m0 ρ_m0 θ₀ v₀₀ v₁₀ ρ₀ : ℝ}
    (hθ_m0 : 0 ≤ θ_m0) (hv₀_m0 : 1 ≤ v₀_m0) (hv₁_m0 : 1 ≤ v₁_m0) (hρ_m0 : 0 ≤ ρ_m0)
    (hA0_m0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ_m0).1.1 * v₀_m0
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ_m0).1.2 * v₁_m0 ≤ ρ_m0 * v₀_m0)
    (hA1_m0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ_m0).2.1 * v₀_m0
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ_m0).2.2 * v₁_m0 ≤ ρ_m0 * v₁_m0)
    (hθ₀ : 0 ≤ θ₀) (hv₀₀ : 1 ≤ v₀₀) (hv₁₀ : 1 ≤ v₁₀) (hρ₀ : 0 ≤ ρ₀)
    (hA0_0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).1.1 * v₀₀
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).1.2 * v₁₀ ≤ ρ₀ * v₀₀)
    (hA1_0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).2.1 * v₀₀
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).2.2 * v₁₀ ≤ ρ₀ * v₁₀)
    {nBlk : ℕ} {blkLo blkHi : Fin nBlk → ℕ}
    (hblk_hi : ∀ b, blkHi b ≤ K)
    (hblk_cov : ∀ m, 1 ≤ m → m ≤ K → ∃ b : Fin nBlk, blkLo b ≤ m ∧ m ≤ blkHi b)
    {θb v₀b v₁b ρb : Fin nBlk → ℝ}
    (hθb : ∀ b, 0 ≤ θb b) (hv₀b : ∀ b, 1 ≤ v₀b b) (hv₁b : ∀ b, 1 ≤ v₁b b)
    (hρb : ∀ b, 0 ≤ ρb b)
    (hA0_b : ∀ b, (redrawn1MarkovMat r a δ_c δ_c d_thr (θb b)).1.1 * v₀b b
        + (redrawn1MarkovMat r a δ_c δ_c d_thr (θb b)).1.2 * v₁b b ≤ ρb b * v₀b b)
    (hA1_b : ∀ b, (redrawn1MarkovMat r a δ_c δ_c d_thr (θb b)).2.1 * v₀b b
        + (redrawn1MarkovMat r a δ_c δ_c d_thr (θb b)).2.2 * v₁b b ≤ ρb b * v₁b b)
    (z : ℝ) :
    P {ω | z < realLindley A₀ c B (fun i => ¬ redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i)
            (fun i => if ¬ redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i then 0 else a_step) K
          + w_post * (((Finset.Ico K (K + M)).filter fun i =>
              redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
      ≤ ENNReal.ofReal (redrawnLindleyPostTail a d_thr δ_c W_cell stepHi c (B + a_step) w_post A₀
          m_mult K M θ_m0 v₀_m0 v₁_m0 ρ_m0 θ₀ v₀₀ v₁₀ ρ₀ blkLo blkHi θb v₀b v₁b ρb z) := by
  unfold redrawnLindleyPostTail
  by_cases hz : z < 0
  · rw [ite_eq_left hz, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hz]; dsimp only
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  set w_pre : ℝ := B + a_step
  set w_max : ℝ := max w_pre w_post
  have hw_max : 0 < w_max := lt_of_lt_of_le hw_pre (le_max_left _ _)
  let cl : Ω → ℕ → Prop := fun ω i => ¬ redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i
  let Q : Ω → ℝ := fun ω =>
    realLindley A₀ c B (cl ω) (fun i => if cl ω i then 0 else a_step) K
  let XP : Ω → ℝ := fun ω => w_post * (((Finset.Ico K (K + M)).filter fun i =>
    redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
  let E_m0 : Set Ω := {ω | z < XP ω}
  let E_init : Set Ω := {ω | z + (K : ℝ) * c - A₀
      < w_max * (((Finset.Ico 0 (K + M)).filter fun i =>
          redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
  let E_blk : Fin nBlk → Set Ω := fun b => {ω | z + ((blkLo b - 1 : ℕ) : ℝ) * c
      < w_max * (((Finset.Ico (K - blkHi b) (K + M)).filter fun i =>
          redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
  have hcov : {ω | z < Q ω + XP ω} ⊆ E_m0 ∪ E_init ∪ ⋃ b : Fin nBlk, E_blk b := by
    intro ω hω
    have hXnn : ∀ n, 0 ≤ if cl ω n then 0 else a_step := fun n => by split_ifs <;> linarith
    have hstep_eq : ∀ s : Finset ℕ,
        ∑ i ∈ s, ((if cl ω i then 0 else B) + (if cl ω i then 0 else a_step))
        = w_pre * ((s.filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ) := by
      intro s
      have hterm : ∀ i, (if cl ω i then 0 else B) + (if cl ω i then 0 else a_step)
          = if redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i then w_pre else 0 := fun i => by
        by_cases h : redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i <;> simp [cl, h, w_pre]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    have hdisj_union : ∀ a ≤ K,
        (((Finset.Ico a K).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
          + (((Finset.Ico K (K + M)).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
        = (((Finset.Ico a (K + M)).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ) := by
      intro a ha
      have hu : Finset.Ico a K ∪ Finset.Ico K (K + M) = Finset.Ico a (K + M) :=
        Finset.Ico_union_Ico_eq_Ico ha (Nat.le_add_right K M)
      have hd : Disjoint
          ((Finset.Ico a K).filter fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i)
          ((Finset.Ico K (K + M)).filter fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i) :=
        Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a K (K + M))
      have hfu : (Finset.Ico a K).filter (fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i)
            ∪ (Finset.Ico K (K + M)).filter
                (fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i)
          = (Finset.Ico a (K + M)).filter
              (fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i) := by
        rw [← Finset.filter_union, hu]
      rw [← hfu, Finset.card_union_of_disjoint hd]; push_cast; rfl
    rcases realLindley_unroll hA0 hc0 hcB (cl ω) hXnn K with
      h0 | hinit | ⟨m, hm1, hmK, hrec⟩
    · left; left; change z < XP ω; change z < Q ω + XP ω at hω; dsimp only [Q] at hω; linarith
    · left; right
      have hIco : Finset.range K = Finset.Ico 0 K := by simp [Nat.Ico_zero_eq_range]
      have hsum_eq := hstep_eq (Finset.Ico 0 K)
      have hinit' : Q ω + (K : ℝ) * c
          ≤ A₀ + ∑ i ∈ Finset.Ico 0 K,
              ((if cl ω i then 0 else B) + (if cl ω i then 0 else a_step)) := by
        rw [← hIco]
        exact hinit.trans_eq (congrArg (A₀ + ·) (Finset.sum_congr rfl fun i _ => by
          by_cases h : cl ω i <;> simp [h]))
      have hdu := hdisj_union 0 (Nat.zero_le K)
      have hcomb : w_pre * (((Finset.Ico 0 K).filter fun i =>
              redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
            + XP ω
          ≤ w_max * (((Finset.Ico 0 (K + M)).filter fun i =>
              redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ) := by
        dsimp only [XP]; rw [← hdu, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
      change z + (K : ℝ) * c - A₀ < _
      change z < Q ω + XP ω at hω; linarith
    · right
      obtain ⟨b, hb1, hb2⟩ := hblk_cov m hm1 hmK
      refine Set.mem_iUnion.2 ⟨b, ?_⟩
      have hsum_eq := hstep_eq (Finset.Ico (K - m) K)
      have hrec' : Q ω + ((m - 1 : ℕ) : ℝ) * c
          ≤ ∑ i ∈ Finset.Ico (K - m) K,
              ((if cl ω i then 0 else B) + (if cl ω i then 0 else a_step)) :=
        hrec.trans_eq (Finset.sum_congr rfl fun i _ => by by_cases h : cl ω i <;> simp [h])
      have hsub_s : (Finset.Ico (K - m) K).filter
            (fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i)
          ⊆ (Finset.Ico (K - blkHi b) K).filter
            (fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (by omega))
      have hcard_le : (((Finset.Ico (K - m) K).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
          ≤ (((Finset.Ico (K - blkHi b) K).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub_s
      have hdu := hdisj_union (K - blkHi b) (Nat.sub_le K _)
      have hcomb : w_pre * (((Finset.Ico (K - blkHi b) K).filter fun i =>
              redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
            + XP ω
          ≤ w_max * (((Finset.Ico (K - blkHi b) (K + M)).filter fun i =>
              redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ) := by
        dsimp only [XP]; rw [← hdu, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
      have hLb_le : ((blkLo b - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : blkLo b - 1 ≤ m - 1)
      change z + ((blkLo b - 1 : ℕ) : ℝ) * c < _
      change z < Q ω + XP ω at hω; nlinarith
  have hP_m0 : P E_m0 ≤ ENNReal.ofReal (redrawnBlockTail a d_thr θ_m0 v₀_m0 v₁_m0 ρ_m0
      (Nat.floor ((((M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
      (z / (w_post * (m_mult : ℝ)))) := by
    have h1 := redrawn_ico_card_tail_le hr ha hstepLo hδ hd hw_post hθ_m0 hv₀_m0 hv₁_m0 hρ_m0
      hmC hmL hC_ep hL_iid hL_law hind_CL hA0_m0 hA1_m0 hm (L_tot := K + M)
      (a_idx := K) (b_idx := K + M) (by omega) le_rfl hmult hu_win hu_step z
    have hsub : K + M - K = M := by omega
    simpa only [E_m0, XP, hsub] using h1
  have hP_init : P E_init ≤ ENNReal.ofReal (redrawnBlockTail a d_thr θ₀ v₀₀ v₁₀ ρ₀
      (Nat.floor ((((K + M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
      ((z + (K : ℝ) * c - A₀) / (w_max * (m_mult : ℝ)))) := by
    have h1 := redrawn_ico_card_tail_le hr ha hstepLo hδ hd hw_max hθ₀ hv₀₀ hv₁₀ hρ₀
      hmC hmL hC_ep hL_iid hL_law hind_CL hA0_0 hA1_0 hm (L_tot := K + M)
      (a_idx := 0) (b_idx := K + M) (by omega) le_rfl hmult hu_win hu_step
      (z + (K : ℝ) * c - A₀)
    simpa only [E_init, Nat.sub_zero] using h1
  have hP_blk : ∀ b : Fin nBlk, P (E_blk b)
      ≤ ENNReal.ofReal (redrawnBlockTail a d_thr (θb b) (v₀b b) (v₁b b) (ρb b)
          (Nat.floor ((((blkHi b + M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
          ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / (w_max * (m_mult : ℝ)))) := fun b => by
    have h1 := redrawn_ico_card_tail_le hr ha hstepLo hδ hd hw_max (hθb b) (hv₀b b) (hv₁b b)
      (hρb b) hmC hmL hC_ep hL_iid hL_law hind_CL (hA0_b b) (hA1_b b) hm (L_tot := K + M)
      (a_idx := K - blkHi b) (b_idx := K + M) (by omega) le_rfl hmult hu_win hu_step
      (z + ((blkLo b - 1 : ℕ) : ℝ) * c)
    have hlen : K + M - (K - blkHi b) = blkHi b + M := by have := hblk_hi b; omega
    simpa only [E_blk, hlen] using h1
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hP_m0 hP_init))
    ((measure_iUnion_fintype_le P E_blk).trans (Finset.sum_le_sum fun b _ => hP_blk b))).trans ?_
  have hnn_m0 : 0 ≤ redrawnBlockTail a d_thr θ_m0 v₀_m0 v₁_m0 ρ_m0
      (Nat.floor ((((M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1) (z / (w_post * (m_mult : ℝ))) :=
    redrawnBlockTail_nonneg ha hd (by linarith) (by linarith) hρ_m0 _ _
  have hnn_0 : 0 ≤ redrawnBlockTail a d_thr θ₀ v₀₀ v₁₀ ρ₀
      (Nat.floor ((((K + M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
      ((z + (K : ℝ) * c - A₀) / (w_max * (m_mult : ℝ))) :=
    redrawnBlockTail_nonneg ha hd (by linarith) (by linarith) hρ₀ _ _
  have hnn_b : ∀ b : Fin nBlk, 0 ≤ redrawnBlockTail a d_thr (θb b) (v₀b b) (v₁b b) (ρb b)
      (Nat.floor ((((blkHi b + M - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
      ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / (w_max * (m_mult : ℝ))) := fun b =>
    redrawnBlockTail_nonneg ha hd (by linarith [hv₀b b]) (by linarith [hv₁b b]) (hρb b) _ _
  rw [← ENNReal.ofReal_add hnn_m0 hnn_0,
    ← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn_b b),
    ← ENNReal.ofReal_add (add_nonneg hnn_m0 hnn_0) (Finset.sum_nonneg fun b _ => hnn_b b)]

end PrePostTails

end Unisono.Solutions.Adaptive
