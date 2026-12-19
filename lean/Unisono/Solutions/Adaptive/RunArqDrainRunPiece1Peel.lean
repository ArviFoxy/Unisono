/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece1Prob
public import Unisono.Solutions.Adaptive.RunArqDrainMarkov

/-!
# Piece-1 Redrawn-Jitter `realLindley` Tail & Heterogeneous `ChosenMessage` Peeling

Provides the remaining two pure-probability engines used by `RunArqDrainRun`:

* **Section 1 — Redrawn-Jitter `realLindley` Tail (`measure_redrawn_realLindley_tail_le`):**
  - `redrawnWindowHit`, `card_redrawn_ticks_le_mul_cells`: covers tick windows `[u_lo i, u_hi i]`
    with uniform non-overlapping `δ_c`-cells of exact multiplicity `m_mult` (`m_mult = 1` whenever
    `W_cell + δ_c ≤ stepLo`).
  - `redrawnLindleyTail`, `measure_redrawn_realLindley_tail_le`: block-grouped Markov bound via
    `lintegral_exp_redrawn1_markov_le`.
* **Section 2 — Heterogeneous `ChosenMessage` + Geometric Chain Peeling:**
  - `geomChainMgf`, `chosenBinomGeomBound`, `measure_chosen_binom_geom_maskInvariant_le`:
    peels arbitrary pairwise-disjoint heterogeneous Binomial `ChosenMessage`s, a disjoint
    Geometric trigger chain, and `n_f` forced drop messages simultaneously against ANY
    `MaskInvariant` event `F` via `measure_chosen_sentIn_vary_le`.
  - `measure_chosen_peel_bins_le`: discretizes any nonnegative `ChosenMessage` load across a
    monotone grid against any monotone family of `MaskInvariant` events `E_ep`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Redrawn-Jitter `realLindley` Tail -/

section RedrawnLindley

/-- Window exceedance event for a `Redrawn` process `(C, L)` on `[u_lo i, u_hi i]`. -/
def redrawnWindowHit (C : Time → ℝ) (L : ℤ → ℝ) (u_lo u_hi : ℕ → Time) (d_thr : ℝ) (i : ℕ) :
    Prop :=
  ∃ z : ℤ, ⌊C (u_lo i)⌋ ≤ z ∧ z ≤ ⌊C (u_hi i)⌋ ∧ d_thr < L z

theorem redrawnWindowHit_of_exists {C : Time → ℝ} (hC : Monotone C) {L : ℤ → ℝ}
    {u_lo u_hi : ℕ → Time} {d_thr : ℝ} {i : ℕ}
    (h : ∃ t, u_lo i ≤ t ∧ t ≤ u_hi i ∧ d_thr < redrawn C L t) :
    redrawnWindowHit C L u_lo u_hi d_thr i := by
  obtain ⟨t, h1, h2, hgt⟩ := h
  refine ⟨⌊C t⌋, Int.floor_mono (hC h1), Int.floor_mono (hC h2), hgt⟩

private theorem exists_cell_of_floor_between {C : Time → ℝ} {a δ_c : ℝ} {z : ℤ} :
    ∀ d k_lo : ℕ, ⌊C (a + (k_lo : ℝ) * δ_c)⌋ ≤ z →
      z ≤ ⌊C (a + ((k_lo + d + 1 : ℕ) : ℝ) * δ_c)⌋ →
      ∃ k, k_lo ≤ k ∧ k ≤ k_lo + d
        ∧ ⌊C (a + (k : ℝ) * δ_c)⌋ ≤ z ∧ z ≤ ⌊C (a + ((k + 1 : ℕ) : ℝ) * δ_c)⌋
  | 0, k_lo, h1, h2 => ⟨k_lo, le_rfl, le_rfl, h1, h2⟩
  | d + 1, k_lo, h1, h2 => by
    by_cases hmid : z ≤ ⌊C (a + ((k_lo + 1 : ℕ) : ℝ) * δ_c)⌋
    · exact ⟨k_lo, le_rfl, by omega, h1, hmid⟩
    · have hgt : ⌊C (a + ((k_lo + 1 : ℕ) : ℝ) * δ_c)⌋ ≤ z := le_of_lt (not_le.1 hmid)
      have harg : k_lo + 1 + d + 1 = k_lo + (d + 1) + 1 := by omega
      obtain ⟨k, hk1, hk2, hlo, hhi⟩ :=
        exists_cell_of_floor_between d (k_lo + 1) hgt (harg ▸ h2)
      exact ⟨k, by omega, by omega, hlo, hhi⟩

open Classical in
/-- Exact cell-covering multiplicity bound (`card_redrawn_ticks_le_mul_cells`):
if `W_cell + δ_c ≤ m_mult * stepLo`, then every uniform `δ_c`-cell intersects at most `m_mult`
ticks `i`, so the number of bad ticks in `Ico (K - R) K` is at most `m_mult` times the number of
bad cells in `range N_cells`. -/
theorem card_redrawn_ticks_le_mul_cells {C : Time → ℝ} (hC : Monotone C) {L : ℤ → ℝ}
    {u_lo u_hi : ℕ → Time} {a stepLo δ_c W_cell d_thr : ℝ}
    (hstepLo : 0 < stepLo) (hδ : 0 < δ_c)
    {m_mult K R N_cells : ℕ}
    (hmult : W_cell + δ_c ≤ (m_mult : ℝ) * stepLo)
    (hmem : ∀ i ∈ Finset.Ico (K - R) K,
      a ≤ u_lo i ∧ u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ W_cell ∧ u_hi i < a + (N_cells : ℝ) * δ_c)
    (hsep : ∀ i ∈ Finset.Ico (K - R) K, ∀ j ∈ Finset.Ico (K - R) K,
      i ≤ j → ((j - i : ℕ) : ℝ) * stepLo ≤ u_lo j - u_lo i) :
    let badCell : ℕ → Prop := fun k =>
      ∃ z : ℤ, ⌊C (a + (k : ℝ) * δ_c)⌋ ≤ z ∧ z ≤ ⌊C (a + (k : ℝ) * δ_c + δ_c)⌋ ∧ d_thr < L z
    ((Finset.Ico (K - R) K).filter fun i => redrawnWindowHit C L u_lo u_hi d_thr i).card
      ≤ m_mult * ((Finset.range N_cells).filter badCell).card := by
  intro badCell
  let S := (Finset.Ico (K - R) K).filter fun i => redrawnWindowHit C L u_lo u_hi d_thr i
  let T := (Finset.range N_cells).filter badCell
  have hex_k : ∀ i ∈ S, ∃ k ∈ T,
      a + (k : ℝ) * δ_c - W_cell ≤ u_lo i ∧ u_lo i < a + ((k + 1 : ℕ) : ℝ) * δ_c := by
    intro i hi
    obtain ⟨hiIco, z, hz1, hz2, hL⟩ := Finset.mem_filter.1 hi
    obtain ⟨ha_lo, hlo_hi, hW, hhi_N⟩ := hmem i hiIco
    set k_lo : ℕ := Nat.floor ((u_lo i - a) / δ_c)
    set k_hi : ℕ := Nat.floor ((u_hi i - a) / δ_c)
    have hnn_lo : 0 ≤ (u_lo i - a) / δ_c := div_nonneg (sub_nonneg.2 ha_lo) hδ.le
    have hnn_hi : 0 ≤ (u_hi i - a) / δ_c := div_nonneg (sub_nonneg.2 (ha_lo.trans hlo_hi)) hδ.le
    have hkle : k_lo ≤ k_hi :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    have hkhi_lt : k_hi < N_cells := (Nat.floor_lt hnn_hi).2 ((div_lt_iff₀ hδ).2 (by linarith))
    have hlo1 : a + (k_lo : ℝ) * δ_c ≤ u_lo i := by
      have := (le_div_iff₀ hδ).1 (Nat.floor_le hnn_lo); linarith
    have hlo2 : u_lo i < a + ((k_lo + 1 : ℕ) : ℝ) * δ_c := by
      have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((u_lo i - a) / δ_c))
      push_cast; linarith
    have hhi1 : a + (k_hi : ℝ) * δ_c ≤ u_hi i := by
      have := (le_div_iff₀ hδ).1 (Nat.floor_le hnn_hi); linarith
    have hhi2 : u_hi i < a + ((k_hi + 1 : ℕ) : ℝ) * δ_c := by
      have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((u_hi i - a) / δ_c))
      push_cast; linarith
    have hfl1 : ⌊C (a + (k_lo : ℝ) * δ_c)⌋ ≤ z := (Int.floor_mono (hC hlo1)).trans hz1
    have hfl2 : z ≤ ⌊C (a + ((k_lo + (k_hi - k_lo) + 1 : ℕ) : ℝ) * δ_c)⌋ := by
      have heq : k_lo + (k_hi - k_lo) + 1 = k_hi + 1 := by omega
      rw [heq]; exact hz2.trans (Int.floor_mono (hC hhi2.le))
    obtain ⟨k, hk1, hk2, hkz1, hkz2⟩ :=
      exists_cell_of_floor_between (k_hi - k_lo) k_lo hfl1 hfl2
    have harg : a + ((k + 1 : ℕ) : ℝ) * δ_c = a + (k : ℝ) * δ_c + δ_c := by push_cast; ring
    have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      ⟨z, hkz1, harg ▸ hkz2, hL⟩⟩
    have hbound1 : a + (k : ℝ) * δ_c - W_cell ≤ u_lo i := by
      have hkle' : (k : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast (by omega : k ≤ k_hi)
      nlinarith
    have hbound2 : u_lo i < a + ((k + 1 : ℕ) : ℝ) * δ_c := by
      have hkle' : ((k_lo + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k_lo + 1 ≤ k + 1)
      nlinarith
    exact ⟨k, hkT, hbound1, hbound2⟩
  let φ : ℕ → ℕ := fun i => if hi : i ∈ S then (hex_k i hi).choose else 0
  have hφ_mem : ∀ i ∈ S, φ i ∈ T := fun i hi => by
    dsimp only [φ]; rw [dite_eq_left hi]; exact (hex_k i hi).choose_spec.1
  have hfib_le : ∀ k ∈ T, (S.filter fun i => φ i = k).card ≤ m_mult := by
    intro k _
    let F := S.filter fun i => φ i = k
    rcases F.eq_empty_or_nonempty with hemp | hne
    · change F.card ≤ m_mult; rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · set i_min := F.min' hne
      set i_max := F.max' hne
      have hmin_F : i_min ∈ F := Finset.min'_mem F hne
      have hmax_F : i_max ∈ F := Finset.max'_mem F hne
      have hmin_S : i_min ∈ S := (Finset.mem_filter.1 hmin_F).1
      have hmax_S : i_max ∈ S := (Finset.mem_filter.1 hmax_F).1
      have hmin_k : φ i_min = k := (Finset.mem_filter.1 hmin_F).2
      have hmax_k : φ i_max = k := (Finset.mem_filter.1 hmax_F).2
      have hle_mm : i_min ≤ i_max := Finset.min'_le F i_max hmax_F
      have hsp := hsep i_min (Finset.mem_filter.1 hmin_S).1 i_max
        (Finset.mem_filter.1 hmax_S).1 hle_mm
      have hb_min : a + (k : ℝ) * δ_c - W_cell ≤ u_lo i_min := by
        have h := (hex_k i_min hmin_S).choose_spec.2.1
        have heq : (hex_k i_min hmin_S).choose = k := by
          simpa [φ, hmin_S] using hmin_k
        rwa [heq] at h
      have hb_max : u_lo i_max < a + ((k + 1 : ℕ) : ℝ) * δ_c := by
        have h := (hex_k i_max hmax_S).choose_spec.2.2
        have heq : (hex_k i_max hmax_S).choose = k := by
          simpa [φ, hmax_S] using hmax_k
        rwa [heq] at h
      have hdiff_lt : ((i_max - i_min : ℕ) : ℝ) * stepLo < (m_mult : ℝ) * stepLo := by
        push_cast at hb_max; linarith
      have hnat_lt : i_max - i_min < m_mult := by
        have h1 : ((i_max - i_min : ℕ) : ℝ) < (m_mult : ℝ) :=
          (mul_lt_mul_iff_left₀ hstepLo).1 hdiff_lt
        exact_mod_cast h1
      have hsub : F ⊆ Finset.Icc i_min i_max := fun i hi =>
        Finset.mem_Icc.2 ⟨Finset.min'_le F i hi, Finset.le_max' F i hi⟩
      have hcard_Icc : (Finset.Icc i_min i_max).card = i_max + 1 - i_min := Nat.card_Icc _ _
      exact (Finset.card_le_card hsub).trans (by omega)
  have hmaps : S ⊆ T.biUnion (fun k => S.filter fun i => φ i = k) := fun i hi =>
    Finset.mem_biUnion.2 ⟨φ i, hφ_mem i hi, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
  calc S.card ≤ (T.biUnion (fun k => S.filter fun i => φ i = k)).card := Finset.card_le_card hmaps
    _ ≤ ∑ k ∈ T, (S.filter fun i => φ i = k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ T, m_mult := Finset.sum_le_sum hfib_le
    _ = m_mult * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Single-block Markov upper bound from `lintegral_exp_redrawn1_markov_le`. -/
def redrawnBlockTail (a d_thr θ v₀ v₁ ρ : ℝ) (N_cells : ℕ) (thr : ℝ) : ℝ :=
  if thr < 0 then 1
  else min 1 (Real.exp (-θ * thr)
    * ((1 - Real.exp (-a * d_thr)) * v₀ + Real.exp (-a * d_thr) * v₁) * ρ ^ N_cells)

theorem redrawnBlockTail_nonneg {a d_thr θ v₀ v₁ ρ : ℝ} (ha : 0 < a) (hd : 0 ≤ d_thr)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hρ : 0 ≤ ρ) (N_cells : ℕ) (thr : ℝ) :
    0 ≤ redrawnBlockTail a d_thr θ v₀ v₁ ρ N_cells thr := by
  have h1mp : 0 ≤ 1 - Real.exp (-a * d_thr) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
  unfold redrawnBlockTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (by positivity)

/-- Block-grouped finite-horizon redrawn-jitter `realLindley` tail (`redrawnLindleyTail`). -/
def redrawnLindleyTail (a d_thr δ_c W_cell stepHi c w A₀ : ℝ) (m_mult K : ℕ)
    (θ₀ v₀₀ v₁₀ ρ₀ : ℝ) {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ)
    (θb v₀b v₁b ρb : Fin nBlk → ℝ) (z : ℝ) : ℝ :=
  if z < 0 then 1
  else min 1 (
    redrawnBlockTail a d_thr θ₀ v₀₀ v₁₀ ρ₀
      (Nat.floor ((((K - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
      ((z + (K : ℝ) * c - A₀) / (w * (m_mult : ℝ)))
    + ∑ b : Fin nBlk,
      redrawnBlockTail a d_thr (θb b) (v₀b b) (v₁b b) (ρb b)
        (Nat.floor ((((blkHi b - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
        ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / (w * (m_mult : ℝ))))

theorem redrawnLindleyTail_nonneg {a d_thr : ℝ} (ha : 0 < a) (hd : 0 ≤ d_thr)
    (δ_c W_cell stepHi c w A₀ : ℝ) (m_mult K : ℕ) {θ₀ v₀₀ v₁₀ ρ₀ : ℝ}
    (hv₀₀ : 0 ≤ v₀₀) (hv₁₀ : 0 ≤ v₁₀) (hρ₀ : 0 ≤ ρ₀)
    {nBlk : ℕ} (blkLo blkHi : Fin nBlk → ℕ) {θb v₀b v₁b ρb : Fin nBlk → ℝ}
    (hv₀b : ∀ b, 0 ≤ v₀b b) (hv₁b : ∀ b, 0 ≤ v₁b b) (hρb : ∀ b, 0 ≤ ρb b) (z : ℝ) :
    0 ≤ redrawnLindleyTail a d_thr δ_c W_cell stepHi c w A₀ m_mult K θ₀ v₀₀ v₁₀ ρ₀
        blkLo blkHi θb v₀b v₁b ρb z := by
  unfold redrawnLindleyTail
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (add_nonneg (redrawnBlockTail_nonneg ha hd hv₀₀ hv₁₀ hρ₀ _ _)
      (Finset.sum_nonneg fun b _ => redrawnBlockTail_nonneg ha hd (hv₀b b) (hv₁b b) (hρb b) _ _))

open Classical in
private theorem redrawn_window_card_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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
    {u_lo u_hi : ℕ → Time} {m_mult K R : ℕ} (hm : 1 ≤ m_mult) (hR1 : 1 ≤ R) (hRK : R ≤ K)
    (hmult : W_cell + δ_c ≤ (m_mult : ℝ) * stepLo)
    (hu_win : ∀ i < K, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ W_cell)
    (hu_step : ∀ i, i + 1 < K → stepLo ≤ u_lo (i + 1) - u_lo i ∧ u_lo (i + 1) - u_lo i ≤ stepHi)
    (thr : ℝ) :
    P {ω | thr < w * (((Finset.Ico (K - R) K).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
      ≤ ENNReal.ofReal (redrawnBlockTail a d_thr θ v₀ v₁ ρ
          (Nat.floor ((((R - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
          (thr / (w * (m_mult : ℝ)))) := by
  unfold redrawnBlockTail
  by_cases hneg : thr / (w * (m_mult : ℝ)) < 0
  · rw [ite_eq_left hneg, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hneg, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hu_diff : ∀ i j, i ≤ j → j < K →
      ((j - i : ℕ) : ℝ) * stepLo ≤ u_lo j - u_lo i
        ∧ u_lo j - u_lo i ≤ ((j - i : ℕ) : ℝ) * stepHi := by
    intro i j hij hjK
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp
      · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
        obtain ⟨hs1, hs2⟩ := hu_step m hjK
        have hsub : ((m + 1 - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + 1 := by
          have : m + 1 - i = (m - i) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hsub]; constructor <;> nlinarith
  set u₀ : Time := u_lo (K - R)
  set N_cells : ℕ := Nat.floor ((((R - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1
  let badCell : ℕ → Ω → Prop := fun k ω =>
    ∃ z : ℤ, ⌊C ω (u₀ + (k : ℝ) * δ_c)⌋ ≤ z
      ∧ z ≤ ⌊C ω (u₀ + (k : ℝ) * δ_c + δ_c)⌋ ∧ d_thr < L ω z
  set t_c : ℝ := thr / (w * (m_mult : ℝ))
  let g : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (θ * ∑ k ∈ Finset.range N_cells, if badCell k ω then (1 : ℝ) else 0))
  have hcov : {ω | thr < w * (((Finset.Ico (K - R) K).filter fun i =>
        redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
      ⊆ {ω | ENNReal.ofReal (Real.exp (θ * t_c)) ≤ g ω} := by
    intro ω hω
    have hcard := card_redrawn_ticks_le_mul_cells (hC_ep.monotone ω) (L := L ω)
      (d_thr := d_thr) hstepLo hδ hmult (a := u₀) (N_cells := N_cells)
      (fun i hi => by
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        obtain ⟨hd1, hd2⟩ := hu_diff (K - R) i hi1 hi2
        obtain ⟨hw1, hw2⟩ := hu_win i hi2
        have hnn : 0 ≤ ((i - (K - R) : ℕ) : ℝ) * stepLo := by positivity
        have hlt_N : ((R - 1 : ℕ) : ℝ) * stepHi + W_cell < (N_cells : ℝ) * δ_c := by
          have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one
            ((((R - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c))
          dsimp only [N_cells]; push_cast; linarith
        refine ⟨by dsimp only [u₀]; linarith, hw1, hw2, ?_⟩
        dsimp only [u₀]
        rcases eq_or_lt_of_le (show 0 ≤ (R - 1 : ℕ) from Nat.zero_le _) with hR0 | _
        · have hi_eq : i = K - R := by omega
          subst hi_eq
          have : ((R - 1 : ℕ) : ℝ) = 0 := by exact_mod_cast hR0.symm
          rw [this, zero_mul, zero_add] at hlt_N; linarith
        · have hdiff_le : ((i - (K - R) : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : i - (K - R) ≤ R - 1)
          have hsh_nn : 0 ≤ stepHi := by have := hu_step (K - R) (by omega); linarith
          nlinarith [mul_le_mul_of_nonneg_right hdiff_le hsh_nn])
      (fun i hi j hj hij => (hu_diff i j hij (Finset.mem_Ico.1 hj).2).1)
    have hsum_card : ∑ k ∈ Finset.range N_cells, (if badCell k ω then (1 : ℝ) else 0)
        = (((Finset.range N_cells).filter fun k => badCell k ω).card : ℝ) := by
      simp
    have hwm : 0 < w * (m_mult : ℝ) := by positivity
    have hcard_r : (((Finset.Ico (K - R) K).filter fun i =>
          redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)
        ≤ (m_mult : ℝ) * (((Finset.range N_cells).filter fun k => badCell k ω).card : ℝ) := by
      exact_mod_cast hcard
    have htc_lt : t_c < ∑ k ∈ Finset.range N_cells, if badCell k ω then (1 : ℝ) else 0 := by
      rw [hsum_card]; dsimp only [t_c]
      rw [div_lt_iff₀ hwm]; change thr < _ at hω; nlinarith
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htc_lt.le hθ))
  have hmarkov := mul_meas_ge_le_lintegral₀
    (f := g) (μ := P)
    (by
      have hm_bad : ∀ k : ℕ, MeasurableSet {ω | badCell k ω} := fun k => by
        have hm1 : Measurable fun ω => ⌊C ω (u₀ + (k : ℝ) * δ_c)⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC)
        have hm2 : Measurable fun ω => ⌊C ω (u₀ + (k : ℝ) * δ_c + δ_c)⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC)
        have heq : {ω | badCell k ω} = ⋃ z : ℤ,
            ({ω | ⌊C ω (u₀ + (k : ℝ) * δ_c)⌋ ≤ z}
              ∩ {ω | z ≤ ⌊C ω (u₀ + (k : ℝ) * δ_c + δ_c)⌋}
              ∩ {ω | d_thr < L ω z}) := by
          ext ω; simp [badCell, and_assoc]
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
  refine hdiv.trans ?_
  have hle_rhs := ENNReal.div_le_div_right hmgf (ENNReal.ofReal (Real.exp (θ * t_c)))
  refine hle_rhs.trans_eq ?_
  have h1mp : 0 ≤ 1 - Real.exp (-a * d_thr) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
  have hrhs_nn : 0 ≤ ((1 - Real.exp (-a * d_thr)) * v₀ + Real.exp (-a * d_thr) * v₁)
      * ρ ^ N_cells := by positivity
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 1; rw [show -θ * t_c = -(θ * t_c) by ring, Real.exp_neg, div_eq_mul_inv]; ring

open Classical in
/-- **Block-grouped redrawn-jitter `realLindley` tail (`measure_redrawn_realLindley_tail_le`):**
bounds `P {ω | z < realLindley A₀ c B (fun i => ¬ redrawnWindowHit ...) (if ... then 0 else a) K}`
via `realLindley_unroll`, `card_redrawn_ticks_le_mul_cells`, and `lintegral_exp_redrawn1_markov_le`.
-/
theorem measure_redrawn_realLindley_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    {r a W_cell stepLo stepHi δ_c d_thr A₀ c B a_step : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hstepLo : 0 < stepLo) (hδ : 0 < δ_c)
    (hd : 0 ≤ d_thr) (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B) (ha0 : 0 ≤ a_step)
    (hw : 0 < B + a_step)
    (hmC : Measurable C) (hmL : Measurable L)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) C P)
    (hL_iid : iIndepFun (fun z ω => L ω z) P)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    (hind_CL : IndepFun C L P)
    {u_lo u_hi : ℕ → Time} {m_mult K : ℕ} (hm : 1 ≤ m_mult)
    (hmult : W_cell + δ_c ≤ (m_mult : ℝ) * stepLo)
    (hu_win : ∀ i < K, u_lo i ≤ u_hi i ∧ u_hi i - u_lo i ≤ W_cell)
    (hu_step : ∀ i, i + 1 < K → stepLo ≤ u_lo (i + 1) - u_lo i ∧ u_lo (i + 1) - u_lo i ≤ stepHi)
    {θ₀ v₀₀ v₁₀ ρ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hv₀₀ : 1 ≤ v₀₀) (hv₁₀ : 1 ≤ v₁₀) (hρ₀ : 0 ≤ ρ₀)
    (hA0_0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).1.1 * v₀₀
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).1.2 * v₁₀ ≤ ρ₀ * v₀₀)
    (hA1_0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).2.1 * v₀₀
        + (redrawn1MarkovMat r a δ_c δ_c d_thr θ₀).2.2 * v₁₀ ≤ ρ₀ * v₁₀)
    {nBlk : ℕ} {blkLo blkHi : Fin nBlk → ℕ}
    (hblk_lo : ∀ b, 1 ≤ blkLo b) (hblk_le : ∀ b, blkLo b ≤ blkHi b)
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
        (fun i => if ¬ redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i then 0 else a_step) K}
      ≤ ENNReal.ofReal (redrawnLindleyTail a d_thr δ_c W_cell stepHi c (B + a_step) A₀ m_mult K
          θ₀ v₀₀ v₁₀ ρ₀ blkLo blkHi θb v₀b v₁b ρb z) := by
  unfold redrawnLindleyTail
  by_cases hz : z < 0
  · rw [ite_eq_left hz, ENNReal.ofReal_one]; exact prob_le_one
  rw [ite_eq_right hz, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hz0 : 0 ≤ z := not_lt.1 hz
  set w : ℝ := B + a_step
  let cl : Ω → ℕ → Prop := fun ω i => ¬ redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i
  let Q : Ω → ℝ := fun ω =>
    realLindley A₀ c B (cl ω) (fun i => if cl ω i then 0 else a_step) K
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · by_cases hzA : z < A₀
    · have hwm : 0 < w * (m_mult : ℝ) := by positivity
      have hneg : (z + ((0 : ℕ) : ℝ) * c - A₀) / (w * (m_mult : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (by simp; linarith) hwm
      have h1 : redrawnBlockTail a d_thr θ₀ v₀₀ v₁₀ ρ₀
          (Nat.floor ((((0 - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
          ((z + ((0 : ℕ) : ℝ) * c - A₀) / (w * (m_mult : ℝ))) = 1 := by
        unfold redrawnBlockTail; rw [ite_eq_left hneg]
      have hsum_nn : 0 ≤ ∑ b : Fin nBlk, redrawnBlockTail a d_thr (θb b) (v₀b b) (v₁b b) (ρb b)
          (Nat.floor ((((blkHi b - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
          ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / (w * (m_mult : ℝ))) :=
        Finset.sum_nonneg fun b _ =>
          redrawnBlockTail_nonneg ha hd (by linarith [hv₀b b]) (by linarith [hv₁b b]) (hρb b) _ _
      rw [h1]
      exact prob_le_one.trans
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    · have hemp : {ω | z < Q ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Q,
          realLindley, max_eq_right hA0]; exact not_lt.1 hzA
      rw [hemp, measure_empty]; exact bot_le
  · let E_init : Set Ω := {ω | z + (K : ℝ) * c - A₀
        < w * (((Finset.Ico (K - K) K).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
    let E_blk : Fin nBlk → Set Ω := fun b => {ω | z + ((blkLo b - 1 : ℕ) : ℝ) * c
        < w * (((Finset.Ico (K - blkHi b) K).filter fun i =>
            redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ)}
    have hcov : {ω | z < Q ω} ⊆ E_init ∪ ⋃ b : Fin nBlk, E_blk b := by
      intro ω hω
      have hXnn : ∀ n, 0 ≤ if cl ω n then 0 else a_step := fun n => by split_ifs <;> linarith
      have hstep_eq : ∀ s : Finset ℕ,
          ∑ i ∈ s, ((if cl ω i then 0 else B) + (if cl ω i then 0 else a_step))
          = w * ((s.filter fun i => redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i).card : ℝ) := by
        intro s
        have hterm : ∀ i, (if cl ω i then 0 else B) + (if cl ω i then 0 else a_step)
            = if redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i then w else 0 := fun i => by
          by_cases h : redrawnWindowHit (C ω) (L ω) u_lo u_hi d_thr i <;> simp [cl, h, w]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      rcases realLindley_unroll hA0 hc0 hcB (cl ω) hXnn K with
        h0 | hinit | ⟨m, hm1, hmK, hrec⟩
      · exfalso; change z < Q ω at hω; dsimp only [Q] at hω; linarith
      · left
        have hIco : Finset.range K = Finset.Ico (K - K) K := by
          rw [Nat.sub_self, Nat.Ico_zero_eq_range]
        have hsum_eq := hstep_eq (Finset.Ico (K - K) K)
        have hinit' : Q ω + (K : ℝ) * c
            ≤ A₀ + ∑ i ∈ Finset.Ico (K - K) K,
              ((if cl ω i then 0 else B) + (if cl ω i then 0 else a_step)) := by
          rw [← hIco]
          refine hinit.trans_eq (congrArg (A₀ + ·) (Finset.sum_congr rfl fun i _ => ?_))
          by_cases h : cl ω i <;> simp [h]
        change z + (K : ℝ) * c - A₀ < _
        change z < Q ω at hω; linarith
      · right
        obtain ⟨b, hb1, hb2⟩ := hblk_cov m hm1 hmK
        refine Set.mem_iUnion.2 ⟨b, ?_⟩
        have hsum_eq := hstep_eq (Finset.Ico (K - m) K)
        have hrec' : Q ω + ((m - 1 : ℕ) : ℝ) * c
            ≤ ∑ i ∈ Finset.Ico (K - m) K,
              ((if cl ω i then 0 else B) + (if cl ω i then 0 else a_step)) := by
          refine hrec.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          by_cases h : cl ω i <;> simp [h]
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
        have hLb_le : ((blkLo b - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : blkLo b - 1 ≤ m - 1)
        change z + ((blkLo b - 1 : ℕ) : ℝ) * c < _
        change z < Q ω at hω; nlinarith
    have hP_init := redrawn_window_card_tail_le hr ha hstepLo hδ hd hw hθ₀ hv₀₀ hv₁₀ hρ₀
      hmC hmL hC_ep hL_iid hL_law hind_CL hA0_0 hA1_0 hm hK_pos le_rfl hmult hu_win hu_step
      (z + (K : ℝ) * c - A₀)
    have hP_blk : ∀ b : Fin nBlk, P (E_blk b)
        ≤ ENNReal.ofReal (redrawnBlockTail a d_thr (θb b) (v₀b b) (v₁b b) (ρb b)
            (Nat.floor ((((blkHi b - 1 : ℕ) : ℝ) * stepHi + W_cell) / δ_c) + 1)
            ((z + ((blkLo b - 1 : ℕ) : ℝ) * c) / (w * (m_mult : ℝ)))) := fun b =>
      redrawn_window_card_tail_le hr ha hstepLo hδ hd hw (hθb b) (hv₀b b) (hv₁b b) (hρb b)
        hmC hmL hC_ep hL_iid hL_law hind_CL (hA0_b b) (hA1_b b) hm
        ((hblk_lo b).trans (hblk_le b)) (hblk_hi b) hmult hu_win hu_step
        (z + ((blkLo b - 1 : ℕ) : ℝ) * c)
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hP_init ((measure_iUnion_fintype_le P E_blk).trans
      (Finset.sum_le_sum fun b _ => hP_blk b))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ =>
          redrawnBlockTail_nonneg ha hd (by linarith [hv₀b b]) (by linarith [hv₁b b]) (hρb b) _ _),
      ← ENNReal.ofReal_add
        (redrawnBlockTail_nonneg ha hd (by linarith) (by linarith) hρ₀ _ _)
        (Finset.sum_nonneg fun b _ =>
          redrawnBlockTail_nonneg ha hd (by linarith [hv₀b b]) (by linarith [hv₁b b]) (hρb b) _ _)]

end RedrawnLindley

/-! ## Section 2 — Heterogeneous `ChosenMessage` + Geometric Chain Peeling -/

section ChosenPeel

private theorem finset_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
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

private theorem geom_pow_eq_one_add_sum (u : ℝ) {N c : ℕ} (hc : c ≤ N) :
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

/-- Exact finite geometric-chain MGF (requires no `p_y * exp(θ * a_y) < 1` condition!). -/
def geomChainMgf (p_y a_y θ : ℝ) (N : ℕ) : ℝ :=
  1 + (Real.exp (θ * a_y) - 1) * p_y * ∑ k ∈ Finset.range N, (p_y * Real.exp (θ * a_y)) ^ k

theorem geomChainMgf_nonneg {p_y a_y θ : ℝ} (hp : 0 ≤ p_y) (ha : 0 ≤ a_y) (hθ : 0 ≤ θ) (N : ℕ) :
    0 ≤ geomChainMgf p_y a_y θ N := by
  unfold geomChainMgf
  have he1 : 0 ≤ Real.exp (θ * a_y) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha))
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, (p_y * Real.exp (θ * a_y)) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg (mul_nonneg hp (Real.exp_pos _).le) k
  have hprod : 0 ≤ (Real.exp (θ * a_y) - 1) * p_y
      * ∑ k ∈ Finset.range N, (p_y * Real.exp (θ * a_y)) ^ k := by positivity
  linarith

/-- Closed-form MGF Markov factor for heterogeneous Binomial `ChosenMessage`s + disjoint
Geometric trigger chain + `n_f` forced drop messages. -/
def chosenBinomGeomBound {ι : Type} [Fintype ι] {n_f N : ℕ} (pf : Fin n_f → ℝ)
    (p_x a_x : ι → ℝ) (p_y a_y θ t_thr : ℝ) : ℝ :=
  Real.exp (-θ * t_thr) * (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
    * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1))

theorem chosenBinomGeomBound_nonneg {ι : Type} [Fintype ι] {n_f N : ℕ} {pf : Fin n_f → ℝ}
    {p_x a_x : ι → ℝ} {p_y a_y θ t_thr : ℝ}
    (hpf : ∀ r, 0 ≤ pf r) (hpx : ∀ i, 0 ≤ p_x i) (hax : ∀ i, 0 ≤ a_x i)
    (hpy : 0 ≤ p_y) (hay : 0 ≤ a_y) (hθ : 0 ≤ θ) :
    0 ≤ chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N) := by
  unfold chosenBinomGeomBound
  have h1 : 0 ≤ ∏ r : Fin n_f, pf r := Finset.prod_nonneg fun r _ => hpf r
  have h2 : 0 ≤ geomChainMgf p_y a_y θ N := geomChainMgf_nonneg hpy hay hθ N
  have h3 : 0 ≤ ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) :=
    Finset.prod_nonneg fun i _ => by
      have he : 0 ≤ Real.exp (θ * a_x i) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ (hax i)))
      nlinarith [hpx i]
  positivity

private def chosenWt {ι : Type} {N : ℕ} (a_x : ι → ℝ) (a_y θ : ℝ)
    (S : Finset ι) (opt : Option (Fin N)) : ℝ :=
  (∏ i ∈ S, (Real.exp (θ * a_x i) - 1))
    * match opt with
      | none => 1
      | some k => (Real.exp (θ * a_y) - 1) * Real.exp (θ * a_y) ^ k.1

private theorem chosenWt_nonneg {ι : Type} {N : ℕ} {a_x : ι → ℝ} {a_y θ : ℝ}
    (hax : ∀ i, 0 ≤ a_x i) (hay : 0 ≤ a_y) (hθ : 0 ≤ θ) (S : Finset ι) (opt : Option (Fin N)) :
    0 ≤ chosenWt a_x a_y θ S opt := by
  unfold chosenWt
  have h1 : 0 ≤ ∏ i ∈ S, (Real.exp (θ * a_x i) - 1) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ (hax i)))
  have h2 : 0 ≤ match opt with
      | none => (1 : ℝ)
      | some k => (Real.exp (θ * a_y) - 1) * Real.exp (θ * a_y) ^ k.1 := by
    cases opt with
    | none => exact zero_le_one
    | some k =>
      have he : 0 ≤ Real.exp (θ * a_y) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ hay))
      positivity
  exact mul_nonneg h1 h2

open Classical in
private theorem chosen_binom_geom_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (P_x : ι → Prop) (a_x : ι → ℝ) (c : ℕ) (a_y θ t_thr : ℝ)
    (hax : ∀ i, 0 ≤ a_x i) (hay : 0 ≤ a_y) (hθ : 0 ≤ θ) (hc : c ≤ N)
    (hge : t_thr ≤ (∑ i : ι, if P_x i then a_x i else 0) + (c : ℝ) * a_y)
    {Q_term : Finset ι → Option (Fin N) → Prop}
    (hQ : ∀ S opt, (∀ i ∈ S, P_x i) →
      (match opt with | none => True | some k => k.1 + 1 ≤ c) → Q_term S opt) :
    Real.exp (θ * t_thr)
      ≤ ∑ S : Finset ι, ∑ opt : Option (Fin N),
          chosenWt a_x a_y θ S opt * (if Q_term S opt then (1 : ℝ) else 0) := by
  have hexp_le : Real.exp (θ * t_thr)
      ≤ Real.exp (θ * (∑ i : ι, if P_x i then a_x i else 0)) * Real.exp (θ * ((c : ℝ) * a_y)) := by
    rw [← Real.exp_add, ← mul_add]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hge hθ)
  have hbin : Real.exp (θ * (∑ i : ι, if P_x i then a_x i else 0))
      = ∑ S : Finset ι, (∏ i ∈ S, (Real.exp (θ * a_x i) - 1))
          * (if ∀ i ∈ S, P_x i then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, Real.exp_sum]
    have hfac : ∀ i : ι,
        Real.exp (θ * if P_x i then a_x i else 0)
          = 1 + if P_x i then Real.exp (θ * a_x i) - 1 else 0 := fun i => by
      by_cases h : P_x i <;> simp [h]
    simp_rw [hfac]
    rw [finset_prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hall : ∀ i ∈ S, P_x i
    · rw [ite_eq_left hall, mul_one]
      exact Finset.prod_congr rfl fun i hi => ite_eq_left (hall i hi)
    · rw [ite_eq_right hall, mul_zero]
      push Not at hall; obtain ⟨i₀, hi₀S, hi₀⟩ := hall
      exact Finset.prod_eq_zero hi₀S (ite_eq_right hi₀)
  let okOpt : Option (Fin N) → Prop := fun opt =>
    match opt with | none => True | some k => k.1 + 1 ≤ c
  have hgeom : Real.exp (θ * ((c : ℝ) * a_y))
      = ∑ opt : Option (Fin N),
          (match opt with
            | none => (1 : ℝ)
            | some k => (Real.exp (θ * a_y) - 1) * Real.exp (θ * a_y) ^ k.1)
          * (if okOpt opt then (1 : ℝ) else 0) := by
    have hpow : Real.exp (θ * ((c : ℝ) * a_y)) = (Real.exp (θ * a_y)) ^ c := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hpow, geom_pow_eq_one_add_sum (Real.exp (θ * a_y)) hc, Fintype.sum_option]
    dsimp only [okOpt]; simp only [↓reduceIte, mul_one]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 + 1 ≤ c <;> simp [hk]
  rw [hbin, hgeom, Finset.sum_mul] at hexp_le
  refine hexp_le.trans (Finset.sum_le_sum fun S _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun opt _ => ?_
  by_cases h1 : (∀ i ∈ S, P_x i) ∧ okOpt opt
  · rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left (hQ S opt h1.1 h1.2)]
    unfold chosenWt; linarith
  · have h0 : (if ∀ i ∈ S, P_x i then (1 : ℝ) else 0) = 0
        ∨ (if okOpt opt then (1 : ℝ) else 0) = 0 := by
      by_cases ha : ∀ i ∈ S, P_x i
      · right; exact ite_eq_right (fun hb => h1 ⟨ha, hb⟩)
      · left; exact ite_eq_right ha
    rcases h0 with h0 | h0 <;>
      (rw [h0]; simp only [mul_zero, zero_mul];
        exact mul_nonneg (chosenWt_nonneg hax hay hθ S opt) (by split_ifs <;> norm_num))

private theorem chosen_binom_geom_factor_sum {ι : Type} [Fintype ι] [DecidableEq ι] {n_f N : ℕ}
    (pf : Fin n_f → ℝ) (p_x a_x : ι → ℝ) (p_y a_y θ : ℝ) :
    ∑ S : Finset ι, ∑ opt : Option (Fin N),
        chosenWt a_x a_y θ S opt * (∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i)
          * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1))
      = (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) := by
  have hfac_S : ∀ S : Finset ι,
      ∑ opt : Option (Fin N), chosenWt a_x a_y θ S opt * (∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i)
          * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1))
      = (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * (∏ i ∈ S, (p_x i * (Real.exp (θ * a_x i) - 1))) := by
    intro S
    rw [Fintype.sum_option]
    have hprod_S : (∏ i ∈ S, (Real.exp (θ * a_x i) - 1)) * (∏ i ∈ S, p_x i)
        = ∏ i ∈ S, (p_x i * (Real.exp (θ * a_x i) - 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_comm _ _
    have hsum_k : ∑ k : Fin N,
          chosenWt a_x a_y θ S (some k) * (∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i)
            * p_y ^ (k.1 + 1)
        = (∏ r : Fin n_f, pf r) * (∏ i ∈ S, (p_x i * (Real.exp (θ * a_x i) - 1)))
            * ((Real.exp (θ * a_y) - 1) * p_y
              * ∑ k ∈ Finset.range N, (p_y * Real.exp (θ * a_y)) ^ k) := by
      unfold chosenWt
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (∏ i ∈ S, (Real.exp (θ * a_x i) - 1))
          * ((Real.exp (θ * a_y) - 1) * Real.exp (θ * a_y) ^ k)
          * (∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i) * p_y ^ (k + 1)) N]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hprod_S, pow_succ, mul_pow]; ring
    rw [hsum_k]
    unfold chosenWt geomChainMgf
    have h0 : (∏ i ∈ S, (Real.exp (θ * a_x i) - 1)) * 1 * (∏ r : Fin n_f, pf r)
          * (∏ i ∈ S, p_x i) * 1
        = (∏ r : Fin n_f, pf r) * (∏ i ∈ S, (p_x i * (Real.exp (θ * a_x i) - 1))) := by
      rw [← hprod_S]; ring
    rw [h0]; ring
  simp_rw [hfac_S, ← Finset.mul_sum]
  congr 1
  rw [finset_prod_one_add, Finset.powerset_univ]

private theorem chosen_binom_geom_prod_setU {ι : Type} [DecidableEq ι] {n_f N : ℕ}
    (pf : Fin n_f → ℝ) (p_x : ι → ℝ) (p_y : ℝ)
    (hpf_nn : ∀ r, 0 ≤ pf r) (hpx_nn : ∀ i, 0 ≤ p_x i) (hpy_nn : 0 ≤ p_y)
    (S : Finset ι) (opt : Option (Fin N)) :
    let κ := Fin n_f ⊕ ι ⊕ Fin N
    let allP : κ → ℝ≥0∞ :=
      Sum.elim (fun r => ENNReal.ofReal (pf r))
        (Sum.elim (fun i => ENNReal.ofReal (p_x i)) (fun _ => ENNReal.ofReal p_y))
    let setU : Finset κ :=
      (Finset.univ.image Sum.inl) ∪ (S.image (fun i => Sum.inr (Sum.inl i)))
        ∪ match opt with
          | none => ∅
          | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
              (fun j => Sum.inr (Sum.inr j))
    ∏ u ∈ setU, allP u
      = ENNReal.ofReal (∏ r : Fin n_f, pf r) * ENNReal.ofReal (∏ i ∈ S, p_x i)
          * ENNReal.ofReal (match opt with | none => 1 | some k => p_y ^ (k.1 + 1)) := by
  classical
  intro κ allP setU
  have hdisj1 : Disjoint (Finset.univ.image (Sum.inl : Fin n_f → κ))
      (S.image (fun i => Sum.inr (Sum.inl i))) :=
    Finset.disjoint_left.2 fun u h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2; cases h
  have hdisj2 : Disjoint ((Finset.univ.image (Sum.inl : Fin n_f → κ))
        ∪ S.image (fun i => Sum.inr (Sum.inl i)))
      (match opt with
        | none => ∅
        | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
            (fun j => Sum.inr (Sum.inr j))) := by
    cases opt with
    | none => exact Finset.disjoint_empty_right _
    | some k =>
      refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h2
      rcases Finset.mem_union.1 h1 with h1a | h1b
      · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1a; cases h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h1b; cases h
  dsimp only [setU]
  rw [Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  have hp1 : ∏ u ∈ Finset.univ.image (Sum.inl : Fin n_f → κ), allP u
      = ENNReal.ofReal (∏ r : Fin n_f, pf r) := by
    rw [Finset.prod_image (fun a _ b _ h => Sum.inl.inj h)]
    simp only [allP, Sum.elim_inl]
    exact (ENNReal.ofReal_prod_of_nonneg fun r _ => hpf_nn r).symm
  have hp2 : ∏ u ∈ S.image (fun i => (Sum.inr (Sum.inl i) : κ)), allP u
      = ENNReal.ofReal (∏ i ∈ S, p_x i) := by
    rw [Finset.prod_image (fun a _ b _ h => Sum.inl.inj (Sum.inr.inj h))]
    simp only [allP, Sum.elim_inr, Sum.elim_inl]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hpx_nn i).symm
  have hp3 : ∏ u ∈ (match opt with
        | none => ∅
        | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
            (fun j => (Sum.inr (Sum.inr j) : κ))), allP u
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
  rw [hp1, hp2, hp3]; cases opt <;> rfl

private theorem lintegral_finset_sum_aem_p1 {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (P : Measure Ω) (s : Finset α) (g : α → Ω → ℝ≥0∞) (hg : ∀ a ∈ s, AEMeasurable (g a) P) :
    ∫⁻ ω, ∑ a ∈ s, g a ω ∂P = ∑ a ∈ s, ∫⁻ ω, g a ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω => ∑ b ∈ insert a s, g b ω) = fun ω => g a ω + ∑ b ∈ s, g b ω :=
      funext fun ω => Finset.sum_insert ha
    rw [h1, lintegral_add_left' (hg a (Finset.mem_insert_self a s)),
      Finset.sum_insert ha, ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]

private theorem aemeasurable_finset_sum_p1 {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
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

open Classical in
/-- **Simultaneous heterogeneous Binomial + Geometric chain + forced-drop `ChosenMessage` peeling
(`measure_chosen_binom_geom_maskInvariant_le`):**
expands all three disjoint `ChosenMessage` groups simultaneously into a single finite sum of
`measure_chosen_sentIn_vary_le` calls against ANY `MaskInvariant` event `F`. -/
theorem measure_chosen_binom_geom_maskInvariant_le {H : Type} {R : ℕ} [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d)
    {n_f N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (xf : Fin n_f → ChosenMessage q) (Af : Fin n_f → Set (ℝ × Bool)) (pf : Fin n_f → ℝ)
    (hAf : ∀ r, MeasurableSet (Af r)) (hpf_nn : ∀ r, 0 ≤ pf r)
    (hpf : ∀ r, drawLaw f (xf r).link (Af r) ≤ ENNReal.ofReal (pf r))
    (x : ι → ChosenMessage q) (A : ι → Set (ℝ × Bool)) (p_x a_x : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hpx_nn : ∀ i, 0 ≤ p_x i) (hax_nn : ∀ i, 0 ≤ a_x i)
    (hpx : ∀ i, drawLaw f (x i).link (A i) ≤ ENNReal.ofReal (p_x i))
    (y : Fin N → ChosenMessage q) (B_y : Fin N → Set (ℝ × Bool)) (p_y a_y : ℝ)
    (hBy : ∀ k, MeasurableSet (B_y k)) (hpy_nn : 0 ≤ p_y) (hay_nn : 0 ≤ a_y)
    (hpy : ∀ k, drawLaw f (y k).link (B_y k) ≤ ENNReal.ofReal p_y)
    (hdis : ∀ u v : Fin n_f ⊕ ι ⊕ Fin N, u ≠ v → ∀ t,
      Disjoint ((Sum.elim xf (Sum.elim x y) u).isAt t)
        ((Sum.elim xf (Sum.elim x y) v).isAt t))
    (C : Draw H R → ℕ) (hC_le : ∀ d, C d ≤ N)
    (hC_chain : ∀ d (k : Fin N), k.1 + 1 ≤ C d →
      ∀ j : Fin N, j.1 ≤ k.1 → d ∈ (y j).sentIn Set.univ (B_y j))
    {F : Set (Draw H R)} (hF : MaskInvariant F)
    {θ : ℝ} (hθ : 0 ≤ θ) (t_thr : ℝ) :
    P {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
        ∧ t_thr ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            + (C (D ω) : ℝ) * a_y}
      ≤ ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
          * P {ω | D ω ∈ F} := by
  let κ := Fin n_f ⊕ ι ⊕ Fin N
  let allX : κ → ChosenMessage q := Sum.elim xf (Sum.elim x y)
  let allA : κ → Set (ℝ × Bool) := Sum.elim Af (Sum.elim A B_y)
  let allP : κ → ℝ≥0∞ :=
    Sum.elim (fun r => ENNReal.ofReal (pf r))
      (Sum.elim (fun i => ENNReal.ofReal (p_x i)) (fun _ => ENNReal.ofReal p_y))
  have hallA : ∀ u : κ, MeasurableSet (allA u) := by
    rintro (r | i | k); exacts [hAf r, hA i, hBy k]
  have hallP : ∀ u : κ, drawLaw f (allX u).link (allA u) ≤ allP u := by
    rintro (r | i | k); exacts [hpf r, hpx i, hpy k]
  let setU : Finset ι → Option (Fin N) → Finset κ := fun S opt =>
    (Finset.univ.image Sum.inl) ∪ (S.image (fun i => Sum.inr (Sum.inl i)))
      ∪ match opt with
        | none => ∅
        | some k => (Finset.univ.filter fun j : Fin N => j.1 ≤ k.1).image
            (fun j => Sum.inr (Sum.inr j))
  let E_term : Finset ι → Option (Fin N) → Set Ω := fun S opt =>
    {ω | D ω ∈ F ∧ ∀ u ∈ setU S opt, D ω ∈ (allX u).sentIn Set.univ (allA u)}
  let E_tgt : Set Ω :=
    {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
      ∧ t_thr ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
          + (C (D ω) : ℝ) * a_y}
  let f_rhs : Ω → ℝ≥0∞ := fun ω =>
    ∑ S : Finset ι, ∑ opt : Option (Fin N),
      ENNReal.ofReal (chosenWt a_x a_y θ S opt) * (E_term S opt).indicator (1 : Ω → ℝ≥0∞) ω
  have hcov_f : E_tgt ⊆ {ω | ENNReal.ofReal (Real.exp (θ * t_thr)) ≤ f_rhs ω} := by
    intro ω ⟨hFω, hfor, hge⟩
    have hreal := chosen_binom_geom_pointwise (fun i => D ω ∈ (x i).sentIn Set.univ (A i))
      a_x (C (D ω)) a_y θ t_thr hax_nn hay_nn hθ (hC_le (D ω)) hge
      (Q_term := fun S opt => ω ∈ E_term S opt) (fun S opt hS hopt => by
        refine ⟨hFω, fun u hu => ?_⟩
        simp only [setU, Finset.mem_union] at hu
        rcases hu with (hfu | hsu) | hoptu
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hfu; exact hfor r
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hsu; exact hS i hiS
        · cases opt with
          | none => simp at hoptu
          | some k =>
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hoptu
            exact hC_chain (D ω) k hopt j (Finset.mem_filter.1 hj).2)
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg fun opt _ =>
      mul_nonneg (chosenWt_nonneg hax_nn hay_nn hθ S opt) (by split_ifs <;> norm_num))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun opt _ =>
      mul_nonneg (chosenWt_nonneg hax_nn hay_nn hθ S opt) (by split_ifs <;> norm_num))]
    refine Finset.sum_congr rfl fun opt _ => ?_
    by_cases hmem : ω ∈ E_term S opt
    · rw [ite_eq_left hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_one]
    · rw [ite_eq_right hmem, Set.indicator_of_notMem hmem, mul_zero, mul_zero, ENNReal.ofReal_zero]
  have hsentM : ∀ u : κ, MeasurableSet ((allX u).sentIn Set.univ (allA u)) := fun u => by
    have heq : (allX u).sentIn Set.univ (allA u)
        = ⋃ t : T, (allX u).isAt t
            ∩ {d | drawOf (allX u).link (q t d (allX u).link) d ∈ allA u} := by
      ext d; simp [ChosenMessage.sentIn]
    rw [heq]
    refine MeasurableSet.iUnion fun t => ((allX u).known t).measurable.inter ?_
    have hdraw : Measurable fun d : Draw H R => drawOf (allX u).link (q t d (allX u).link) d :=
      (measurable_from_prod_countable_left (f := fun z : Draw H R × ℕ =>
        drawOf (allX u).link z.2 z.1) fun n => measurable_drawOf (allX u).link n).comp
        (measurable_id.prodMk ((measurable_pi_apply (allX u).link).comp (hqm t)))
    exact hdraw (hallA u)
  have hm_term : ∀ S opt, NullMeasurableSet (E_term S opt) P := fun S opt => by
    have hEq : E_term S opt = D ⁻¹' (F ∩ ⋂ u ∈ setU S opt,
        (allX u).sentIn Set.univ (allA u)) := by
      ext ω; simp [E_term]
    rw [hEq]
    exact hD.aemeasurable.nullMeasurable
      (hF.1.inter (Finset.measurableSet_biInter _ fun u _ => hsentM u))
  have hf_term_aem : ∀ S opt,
      AEMeasurable (fun ω => ENNReal.ofReal (chosenWt a_x a_y θ S opt)
        * (E_term S opt).indicator (1 : Ω → ℝ≥0∞) ω) P := fun S opt =>
    aemeasurable_const.mul (aemeasurable_const.indicator₀ (hm_term S opt))
  have hf_aem : AEMeasurable f_rhs P :=
    aemeasurable_finset_sum_p1 P Finset.univ
      (fun S ω => ∑ opt : Option (Fin N),
        ENNReal.ofReal (chosenWt a_x a_y θ S opt) * (E_term S opt).indicator (1 : Ω → ℝ≥0∞) ω)
      fun S _ => aemeasurable_finset_sum_p1 P Finset.univ
        (fun opt ω => ENNReal.ofReal (chosenWt a_x a_y θ S opt)
          * (E_term S opt).indicator (1 : Ω → ℝ≥0∞) ω)
        fun opt _ => hf_term_aem S opt
  have hint_le : ENNReal.ofReal (Real.exp (θ * t_thr)) * P E_tgt
      ≤ ∑ S : Finset ι, ∑ opt : Option (Fin N),
          ENNReal.ofReal (chosenWt a_x a_y θ S opt) * P (E_term S opt) := by
    refine (mul_le_mul_right (measure_mono hcov_f) _).trans
      ((mul_meas_ge_le_lintegral₀ hf_aem _).trans_eq ?_)
    dsimp only [f_rhs]
    rw [lintegral_finset_sum_aem_p1 P Finset.univ
      (fun S ω => ∑ opt : Option (Fin N),
        ENNReal.ofReal (chosenWt a_x a_y θ S opt) * (E_term S opt).indicator (1 : Ω → ℝ≥0∞) ω)
      fun S _ => aemeasurable_finset_sum_p1 P Finset.univ _ fun opt _ => hf_term_aem S opt]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [lintegral_finset_sum_aem_p1 P Finset.univ
      (fun opt ω => ENNReal.ofReal (chosenWt a_x a_y θ S opt)
        * (E_term S opt).indicator (1 : Ω → ℝ≥0∞) ω)
      fun opt _ => hf_term_aem S opt]
    refine Finset.sum_congr rfl fun opt _ => ?_
    have h1eq : (1 : Ω → ℝ≥0∞) = fun _ => (1 : ℝ≥0∞) := rfl
    rw [h1eq, lintegral_const_mul'' _ (aemeasurable_const.indicator₀ (hm_term S opt)),
      lintegral_indicator₀ (hm_term S opt), setLIntegral_one]
  have hterm_le : ∀ S opt, P (E_term S opt)
      ≤ P {ω | D ω ∈ F}
          * (ENNReal.ofReal (∏ r : Fin n_f, pf r) * ENNReal.ofReal (∏ i ∈ S, p_x i)
            * ENNReal.ofReal (match opt with | none => 1 | some k => p_y ^ (k.1 + 1))) := by
    intro S opt
    have hvary := measure_chosen_sentIn_vary_le hD hq hqm hmono allX hdis hallA hallP
      (setU S opt) hF
    rw [chosen_binom_geom_prod_setU pf p_x p_y hpf_nn hpx_nn hpy_nn S opt] at hvary
    exact hvary
  have hpf0 : 0 ≤ ∏ r : Fin n_f, pf r := Finset.prod_nonneg fun r _ => hpf_nn r
  have hterm_nn : ∀ (S : Finset ι) (opt : Option (Fin N)),
      0 ≤ chosenWt a_x a_y θ S opt * (∏ r : Fin n_f, pf r)
        * (∏ i ∈ S, p_x i) * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1)) := by
    intro S opt
    have h1 := chosenWt_nonneg hax_nn hay_nn hθ S opt
    have h3 : 0 ≤ ∏ i ∈ S, p_x i := Finset.prod_nonneg fun i _ => hpx_nn i
    have h4 : 0 ≤ match opt with | none => (1 : ℝ) | some k => p_y ^ (k.1 + 1) := by
      cases opt with
      | none => exact zero_le_one
      | some k => exact pow_nonneg hpy_nn _
    positivity
  have hsum_bound : ∑ S : Finset ι, ∑ opt : Option (Fin N),
        ENNReal.ofReal (chosenWt a_x a_y θ S opt) * P (E_term S opt)
      ≤ ENNReal.ofReal ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1))) * P {ω | D ω ∈ F} := by
    have h1 : ∑ S : Finset ι, ∑ opt : Option (Fin N),
          ENNReal.ofReal (chosenWt a_x a_y θ S opt) * P (E_term S opt)
        ≤ ∑ S : Finset ι, ∑ opt : Option (Fin N),
            ENNReal.ofReal (chosenWt a_x a_y θ S opt * (∏ r : Fin n_f, pf r)
              * (∏ i ∈ S, p_x i) * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1)))
              * P {ω | D ω ∈ F} := by
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun opt _ => ?_
      refine (mul_le_mul_right (hterm_le S opt) _).trans_eq ?_
      have hpx0 : 0 ≤ ∏ i ∈ S, p_x i := Finset.prod_nonneg fun i _ => hpx_nn i
      rw [← ENNReal.ofReal_mul hpf0, ← ENNReal.ofReal_mul (mul_nonneg hpf0 hpx0),
        ← mul_assoc, mul_comm (ENNReal.ofReal (chosenWt a_x a_y θ S opt)), mul_assoc,
        ← ENNReal.ofReal_mul (chosenWt_nonneg hax_nn hay_nn hθ S opt),
        mul_comm (P {ω | D ω ∈ F})]
      congr 2; ring
    refine h1.trans_eq ?_
    simp_rw [← Finset.sum_mul]
    congr 1
    have hinner : ∀ S : Finset ι,
        ∑ opt : Option (Fin N), ENNReal.ofReal (chosenWt a_x a_y θ S opt * (∏ r : Fin n_f, pf r)
            * (∏ i ∈ S, p_x i) * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1)))
        = ENNReal.ofReal (∑ opt : Option (Fin N), chosenWt a_x a_y θ S opt
            * (∏ r : Fin n_f, pf r) * (∏ i ∈ S, p_x i)
            * (match opt with | none => 1 | some k => p_y ^ (k.1 + 1))) :=
      fun S => (ENNReal.ofReal_sum_of_nonneg fun opt _ => hterm_nn S opt).symm
    simp_rw [hinner]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg fun opt _ => hterm_nn S opt),
      chosen_binom_geom_factor_sum]
  have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (θ * t_thr)) :=
    ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hne_top : ENNReal.ofReal (Real.exp (θ * t_thr)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : P E_tgt ≤ (ENNReal.ofReal ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
        * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1))) * P {ω | D ω ∈ F})
      / ENNReal.ofReal (Real.exp (θ * t_thr)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_e.ne') (Or.inl hne_top), mul_comm]
    exact hint_le.trans hsum_bound
  refine hdiv.trans_eq ?_
  rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 2; unfold chosenBinomGeomBound
  rw [show -θ * t_thr = -(θ * t_thr) by ring, Real.exp_neg, div_eq_mul_inv]; ring

/-- **Grid discretization for peeling a nonnegative `ChosenMessage` load against a monotone
`MaskInvariant` family (`measure_chosen_peel_bins_le`):**
for any grid `g : ℕ → ℝ`, monotone `E_ep : ℝ → Set (Draw H R)` (`x ≤ y → E_ep x ⊆ E_ep y`),
and any `L_ch : Draw H R → ℝ`, splits `E_top ∩ F_extra ∩ {d ∈ E_ep (L_ch d)}` into the `g 0` bin,
`J` intermediate bins `g j ≤ L_ch d ∧ d ∈ E_ep (g (j + 1))`, and the overflow bin `g J ≤ L_ch d`.
-/
theorem measure_chosen_peel_bins_le {H : Type} {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} {J : ℕ} {g : ℕ → ℝ}
    {E_top F_extra : Set (Draw H R)} {E_ep : ℝ → Set (Draw H R)}
    (hmono_E : ∀ x y, x ≤ y → E_ep x ⊆ E_ep y) (L_ch : Draw H R → ℝ) :
    P {ω | D ω ∈ E_top ∧ D ω ∈ F_extra ∧ D ω ∈ E_ep (L_ch (D ω))}
      ≤ P {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g 0)}
        + (∑ j : Fin J, P {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g (j.1 + 1)) ∧ g j.1 ≤ L_ch (D ω)})
        + P {ω | D ω ∈ F_extra ∧ D ω ∈ E_top ∧ g J ≤ L_ch (D ω)} := by
  have hcov : {ω | D ω ∈ E_top ∧ D ω ∈ F_extra ∧ D ω ∈ E_ep (L_ch (D ω))}
      ⊆ {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g 0)}
        ∪ (⋃ j : Fin J, {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g (j.1 + 1)) ∧ g j.1 ≤ L_ch (D ω)})
        ∪ {ω | D ω ∈ F_extra ∧ D ω ∈ E_top ∧ g J ≤ L_ch (D ω)} := by
    intro ω ⟨htop, hf, hep⟩
    by_cases h0 : L_ch (D ω) ≤ g 0
    · left; left; exact ⟨hf, hmono_E _ _ h0 hep⟩
    · by_cases hJ : g J < L_ch (D ω)
      · right; exact ⟨hf, htop, hJ.le⟩
      · left; right
        have hbin : ∀ m, g 0 < L_ch (D ω) → L_ch (D ω) ≤ g m →
            ∃ j < m, g j < L_ch (D ω) ∧ L_ch (D ω) ≤ g (j + 1) := by
          intro m; induction m with
          | zero => intro h1 h2; linarith
          | succ k ih =>
            intro h1 h2
            by_cases hk : g k < L_ch (D ω)
            · exact ⟨k, Nat.lt_succ_self k, hk, h2⟩
            · obtain ⟨j, hj, hlo, hhi⟩ := ih h1 (not_lt.1 hk)
              exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
        obtain ⟨j, hj, hlo, hhi⟩ := hbin J (not_le.1 h0) (not_lt.1 hJ)
        exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hf, hmono_E _ _ hhi hep, hlo.le⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl ?_)) le_rfl
  exact measure_iUnion_fintype_le P _

end ChosenPeel

end Unisono.Solutions.Adaptive
