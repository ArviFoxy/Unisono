/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunCore

/-!
# Crossing-`0` Absorption, Last-Zero-Grid, Ungated Lyapunov & Geometric Chain Engine

Provides the remaining pure-`EpisodeProcess` (`HasIndepIncrements` + `pauseLaw`) probability
primitives for `RunArqDrainRun`:

1. **Crossing-`0` backlog absorption & Last-Zero-Grid decomposition:**
   - `postPath`, `backlogM_le_postPath_of_le`, `activeCellDur_postPath_sum_le`:
     for `backlogM X u₀ ≤ e`, `postPath X u₀ e` dominates `backlogM X` on `[u₀ + e, ∞)`, is
     `(u₀, ∞)`-measurable (independent of `F_{u₀}`), and its active-cell sum is bounded by
     `pauseLaw_padded_sum_Ioi_le` with total Poisson parameter `lam * (e + K * Δ)`.
   - `lastZero_dichotomy`: for any strictly increasing grid `0 = s 0 < s 1 < ... < s M` and
     `e < backlogM X u₀`, either `backlogM X (u₀ - s M) + (X u₀ - X (u₀ - s M)) ≥ s M`, or there
     is a bin `i < M` with `0 < X (u₀ - s i) - X (u₀ - s (i + 1))` and
     `s i + e < X u₀ - X (u₀ - s (i + 1))`.
   - `poisLastZeroTail`, `measure_lastZero_bin_exp_le`, `twoPhaseLastZeroTail`,
     `measure_lastZero_bin_twoPhase_le`: exact 1-component and 2-component Poisson-Erlang bounds
     on `P (0 < Y₁ ∧ u < Y₁ + Y₂)` using `P(A ∧ B) = P(B) - P(¬A ∧ B)` and
     `measure_sum_erlang_Ioi_le`.
2. **Ungated Lyapunov contraction, padded `pauseLaw` MGF, & Geometric `ChosenMessage` chain:**
   - `remAct_pos_imp_activeCellDur_eq`: `0 < actPot X Δ p u → activeCellDur X Δ p u = Δ`.
   - `lintegral_pauseLaw_exp_padded_le`: exact exponential MGF of padded increments on a cell.
   - `lyapunov_exp_rec_le`, `lyapunov_step_disjoint_le`: finite-horizon ungated Lyapunov recursion
     with `1_{E₀} + 1_{E₁} ≤ 1`.
   - `measure_geomChain_mgf_le`: exact Geometric MGF `(1 - p) / (1 - p * exp (θ * a))` for a
     finite count `C ≤ N` satisfying `P {k ≤ C} ≤ p^k`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (sumLaw pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Crossing-`0` Absorption & Last-Zero-Grid Decomposition -/

section CrossingZeroAndLastZero

/-- Post-crossing shifted path `postShiftPath X u₀ e v := if v < u₀ + e then 0 else X v - X u₀`,
which depends exclusively on `(u₀, ∞)`-increments of `X` and absorbs any initial backlog `≤ e`. -/
def postShiftPath (X : Time → ℝ) (u₀ e : Time) (v : Time) : ℝ :=
  if v < u₀ + e then 0 else X v - X u₀

theorem postShiftPath_monotone {X : Time → ℝ} (hmono : Monotone X) (u₀ : Time) {e : ℝ} (he : 0 ≤ e) :
    Monotone (postShiftPath X u₀ e) := by
  intro a b hab
  unfold postShiftPath
  split_ifs with ha hb hb
  · exact le_rfl
  · exact sub_nonneg.2 (hmono (by linarith))
  · linarith
  · linarith [hmono hab]

theorem postShiftPath_rightContinuous {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (u₀ e : Time) :
    ∀ t, ContinuousWithinAt (postShiftPath X u₀ e) (Set.Ici t) t := by
  intro t
  by_cases ht : t < u₀ + e
  · have hconst : ∀ᶠ x in 𝓝[Set.Ici t] t, postShiftPath X u₀ e x = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with x hx
      unfold postShiftPath; rw [ite_eq_left (show x < u₀ + e from hx)]
    have h0 : postShiftPath X u₀ e t = 0 := by unfold postShiftPath; rw [ite_eq_left ht]
    exact (continuousWithinAt_const.congr_of_eventuallyEq hconst h0)
  · have hge : u₀ + e ≤ t := not_lt.1 ht
    have heq : ∀ᶠ x in 𝓝[Set.Ici t] t, postShiftPath X u₀ e x = X x - X u₀ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : u₀ + e ≤ x := hge.trans hx
      unfold postShiftPath; rw [ite_eq_right (not_lt.2 hx')]
    have ht_eq : postShiftPath X u₀ e t = X t - X u₀ := by unfold postShiftPath; rw [ite_eq_right ht]
    exact ((hright t).sub continuousWithinAt_const).congr_of_eventuallyEq heq ht_eq

theorem postShiftPath_tame {X : Time → ℝ} (hmono : Monotone X)
    (u₀ : Time) {e : ℝ} (he : 0 ≤ e) :
    GenerativeWorld.Tame (postShiftPath X u₀ e) := by
  refine ⟨⌈max 0 (X 0 - X u₀)⌉₊, fun n => ?_⟩
  have hnn : 0 ≤ postShiftPath X u₀ e (-(n : ℝ)) := by
    unfold postShiftPath; split_ifs with hlt
    · exact le_rfl
    · exact sub_nonneg.2 (hmono (by linarith))
  have h0_le : postShiftPath X u₀ e 0 ≤ max 0 (X 0 - X u₀) := by
    unfold postShiftPath; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hceil : max 0 (X 0 - X u₀) ≤ (⌈max 0 (X 0 - X u₀)⌉₊ : ℝ) := Nat.le_ceil _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- **Crossing-`0` backlog absorption (`backlogM_le_postShiftPath_of_le`):**
if `backlogM X u₀ ≤ e` (`e ≥ 0`), then for EVERY `t ≥ u₀ + e`,
`backlogM X t ≤ backlogM (postShiftPath X u₀ e) t`! -/
theorem backlogM_le_postShiftPath_of_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {u₀ e t : Time} (he : 0 ≤ e) (hbl : backlogM X u₀ ≤ e) (ht : u₀ + e ≤ t) :
    backlogM X t ≤ backlogM (postShiftPath X u₀ e) t := by
  have hm_p := postShiftPath_monotone hmono u₀ he
  have hrc_p := postShiftPath_rightContinuous hright u₀ e
  have htm_p := postShiftPath_tame hmono u₀ he
  have hle_p : ∀ s ≤ t, postShiftPath X u₀ e t - postShiftPath X u₀ e s - (t - s)
      ≤ backlogM (postShiftPath X u₀ e) t := fun s hs => by
    rw [← backlog_eq_backlogM hm_p hrc_p]
    exact le_csSup (htm_p.bddAbove hm_p t) ⟨s, hs, rfl⟩
  have hle_u0 : ∀ s ≤ u₀, X u₀ - X s - (u₀ - s) ≤ e := fun s hs => by
    refine le_trans ?_ hbl
    rw [← backlog_eq_backlogM hmono hright]
    exact le_csSup (htame.bddAbove hmono u₀) ⟨s, hs, rfl⟩
  have hbase : X t - X u₀ - (t - (u₀ + e)) ≤ backlogM (postShiftPath X u₀ e) t := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle_p (u₀ + e - ε) (by linarith)
    have hpt : postShiftPath X u₀ e t = X t - X u₀ := by
      unfold postShiftPath; rw [ite_eq_right (not_lt.2 ht)]
    have hps : postShiftPath X u₀ e (u₀ + e - ε) = 0 := by
      unfold postShiftPath; rw [ite_eq_left (by linarith)]
    rw [hpt, hps] at h1; linarith
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hright]
  refine ciSup_le fun q => ?_
  set s := t - (q.1 : ℝ)
  have hs_le : s ≤ t := by
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    dsimp only [s]; linarith
  have hq_eq : X t - X (t - (q.1 : ℝ)) - (q.1 : ℝ) = X t - X s - (t - s) := by
    dsimp only [s]; ring
  rw [hq_eq]
  by_cases h1 : s ≤ u₀
  · have h2 := hle_u0 s h1
    linarith
  · by_cases h2 : s < u₀ + e
    · have hX := hmono (le_of_not_ge h1)
      linarith
    · have hs_ge : u₀ + e ≤ s := not_lt.1 h2
      have h3 := hle_p s hs_le
      have hpt : postShiftPath X u₀ e t = X t - X u₀ := by
        unfold postShiftPath; rw [ite_eq_right (not_lt.2 ht)]
      have hps : postShiftPath X u₀ e s = X s - X u₀ := by
        unfold postShiftPath; rw [ite_eq_right (not_lt.2 hs_ge)]
      rw [hpt, hps] at h3; linarith

theorem backlogM_postShiftPath_at_start {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (u₀ : Time) {e : ℝ} (he : 0 ≤ e) :
    backlogM (postShiftPath X u₀ e) (u₀ + e) = X (u₀ + e) - X u₀ := by
  have hm_p := postShiftPath_monotone hmono u₀ he
  have hrc_p := postShiftPath_rightContinuous hright u₀ e
  have htm_p := postShiftPath_tame hmono u₀ he
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [backlogM_eq_iSup hrc_p]
    refine ciSup_le fun q => ?_
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    have hpt : postShiftPath X u₀ e (u₀ + e) = X (u₀ + e) - X u₀ := by
      unfold postShiftPath; rw [ite_eq_right (lt_irrefl _)]
    have hps_nn : 0 ≤ postShiftPath X u₀ e (u₀ + e - (q.1 : ℝ)) := by
      unfold postShiftPath; split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 (hmono (by linarith))
    rw [hpt]; linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hle_p : postShiftPath X u₀ e (u₀ + e) - postShiftPath X u₀ e (u₀ + e - ε)
          - (u₀ + e - (u₀ + e - ε))
        ≤ backlogM (postShiftPath X u₀ e) (u₀ + e) := by
      rw [← backlog_eq_backlogM hm_p hrc_p]
      exact le_csSup (htm_p.bddAbove hm_p (u₀ + e)) ⟨u₀ + e - ε, by linarith, rfl⟩
    have hpt : postShiftPath X u₀ e (u₀ + e) = X (u₀ + e) - X u₀ := by
      unfold postShiftPath; rw [ite_eq_right (lt_irrefl _)]
    have hps : postShiftPath X u₀ e (u₀ + e - ε) = 0 := by
      unfold postShiftPath; rw [ite_eq_left (by linarith)]
    rw [hpt, hps] at hle_p; linarith

/-- **Active-cell sum of `postShiftPath X u₀ e` on `K` uniform cells starting at `u₀ + e`:**
bounded directly by `if 0 < Y_0 then Y_0 + pad else 0` plus `∑ k < K, if 0 < Y_{k+1} then Y_{k+1} + pad else 0`
with `pad = (p + 1) * Δ`, matching `pauseLaw_padded_sum_Ioi_le`! -/
theorem activeCellDur_postShiftPath_sum_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (u₀ : Time) {e Δ : ℝ} (he : 0 ≤ e) (hΔ : 0 < Δ) (p K : ℕ) :
    ∑ k ∈ Finset.range K, activeCellDur (postShiftPath X u₀ e) Δ p (u₀ + e + (k : ℝ) * Δ)
      ≤ (if 0 < X (u₀ + e) - X u₀ then (X (u₀ + e) - X u₀) + ((p + 1 : ℕ) : ℝ) * Δ else 0)
        + ∑ k ∈ Finset.range K,
            if 0 < X (u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ) - X (u₀ + e + (k : ℝ) * Δ)
            then (X (u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ) - X (u₀ + e + (k : ℝ) * Δ))
              + ((p + 1 : ℕ) : ℝ) * Δ
            else 0 := by
  have hm_p := postShiftPath_monotone hmono u₀ he
  have hrc_p := postShiftPath_rightContinuous hright u₀ e
  have hsum := activeCellDur_sum_le hm_p hrc_p (u₀ + e) hΔ p K
  refine hsum.trans (add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_))
  · unfold actPot
    rw [backlogM_postShiftPath_at_start hmono hright u₀ he]
    by_cases hpos : 0 < X (u₀ + e) - X u₀
    · rw [ite_eq_left hpos]
      have hrem : (remAct (postShiftPath X u₀ e) Δ p (u₀ + e) : ℝ) ≤ (p : ℝ) :=
        Nat.cast_le.2 (remAct_le _ _ _ _)
      have h1 : (p : ℝ) * Δ ≤ ((p + 1 : ℕ) : ℝ) * Δ := by push_cast; nlinarith
      nlinarith
    · rw [ite_eq_right hpos]
      have hY0 : X (u₀ + e) - X u₀ = 0 :=
        le_antisymm (not_lt.1 hpos) (sub_nonneg.2 (hmono (by linarith)))
      have hpost0 : ∀ t ≤ u₀ + e, postShiftPath X u₀ e t = 0 := fun t ht => by
        unfold postShiftPath; split_ifs with hlt
        · rfl
        · have heq : t = u₀ + e := le_antisymm ht (not_lt.1 hlt)
          rw [heq]; exact hY0
      have hrem0 : remAct (postShiftPath X u₀ e) Δ p (u₀ + e) = 0 := by
        by_contra hne
        have hpos_r : 0 < remAct (postShiftPath X u₀ e) Δ p (u₀ + e) := Nat.pos_of_ne_zero hne
        obtain ⟨j, -, hj_act⟩ := (remAct_pos_iff (postShiftPath X u₀ e) Δ p (u₀ + e)).1 hpos_r
        have hj_le : u₀ + e - (j : ℝ) * Δ ≤ u₀ + e := by
          have : (0 : ℝ) ≤ (j : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg j) hΔ.le
          linarith
        rcases hj_act with hbl_pos | ⟨hj1, hinc_pos⟩
        · have hbl0 : backlogM (postShiftPath X u₀ e) (u₀ + e - (j : ℝ) * Δ) ≤ 0 := by
            have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
            rw [backlogM_eq_iSup hrc_p]
            refine ciSup_le fun q => ?_
            have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
            rw [hpost0 _ hj_le, hpost0 _ (by linarith)]; linarith
          linarith
        · have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          have hhi_le : u₀ + e - (j : ℝ) * Δ + Δ ≤ u₀ + e := by nlinarith
          rw [hpost0 _ hhi_le, hpost0 _ hj_le, sub_self] at hinc_pos
          linarith
      rw [hY0, hrem0]; simp
  · have hinc : postShiftPath X u₀ e (u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ)
        - postShiftPath X u₀ e (u₀ + e + (k : ℝ) * Δ)
        = X (u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ) - X (u₀ + e + (k : ℝ) * Δ) := by
      have hk1 : u₀ + e ≤ u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
        linarith
      have hk0 : u₀ + e ≤ u₀ + e + (k : ℝ) * Δ := by
        have : (0 : ℝ) ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
        linarith
      unfold postShiftPath
      rw [ite_eq_right (not_lt.2 hk1), ite_eq_right (not_lt.2 hk0)]; ring
    have heq_t : u₀ + e + (k : ℝ) * Δ + Δ = u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ := by
      push_cast; ring
    unfold paddedIncK
    rw [heq_t, hinc]
    by_cases hpos : 0 < X (u₀ + e + ((k + 1 : ℕ) : ℝ) * Δ) - X (u₀ + e + (k : ℝ) * Δ)
    · rw [ite_eq_left hpos, ite_eq_left hpos]
    · rw [ite_eq_right hpos, ite_eq_right hpos]
      linarith

/-- Helper: if `backlogM X r = 0`, `r ≤ r_star`, and `∀ w ∈ Set.Ioc r_star v, 0 < backlogM X w`,
then `v - r_star ≤ X v - X r`. -/
private theorem inc_ge_dur_of_no_zero_after {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {r r_star v : Time} (hrr : r ≤ r_star) (hrv : r_star ≤ v) (hbl_r : backlogM X r = 0)
    (hpos : ∀ w ∈ Set.Ioc r_star v, 0 < backlogM X w) :
    v - r_star ≤ X v - X r := by
  by_contra hlt; push Not at hlt
  let g : Time → ℝ := fun z => X z - z
  set bnd := g r - (r_star - r)
  have hgv_lt : g v < bnd := by dsimp only [bnd, g]; linarith
  set c : ℝ := (g v + bnd) / 2
  have hc_gt : g v < c := by dsimp only [c]; linarith
  have hc_lt : c < bnd := by dsimp only [c]; linarith
  let S : Set Time := {z ∈ Set.Icc r_star v | g z ≤ c}
  have hvS : v ∈ S := ⟨⟨hrv, le_rfl⟩, hc_gt.le⟩
  have hS_bdd : BddBelow S := ⟨r_star, fun z hz => hz.1.1⟩
  set zc := sInf S
  have hzc_ge : r_star ≤ zc := le_csInf ⟨v, hvS⟩ fun z hz => hz.1.1
  have hzc_le : zc ≤ v := csInf_le hS_bdd hvS
  have hgzc_le : g zc ≤ c := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hg_rc : ContinuousWithinAt g (Set.Ici zc) zc := (hright zc).sub continuousWithinAt_id
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hg_rc ε hε
    obtain ⟨z, hzS, hz_lt⟩ := exists_lt_of_csInf_lt ⟨v, hvS⟩ (show zc < zc + δ by linarith)
    have hz_ge : zc ≤ z := csInf_le hS_bdd hzS
    have hdist : dist z zc < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hclose := hδ hz_ge hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.1 hclose).1, hzS.2]
  have hle_pre : ∀ u ≤ r_star, bnd ≤ g u := fun u hu => by
    by_cases h1 : u ≤ r
    · have hbl0 : X r - X u - (r - u) ≤ 0 := by
        rw [← hbl_r, ← backlog_eq_backlogM hmono hright]
        exact le_csSup (htame.bddAbove hmono r) ⟨u, h1, rfl⟩
      dsimp only [bnd, g]; linarith
    · have hXr : X r ≤ X u := hmono (le_of_not_ge h1)
      dsimp only [bnd, g]; linarith
  have hzc_gt : r_star < zc := lt_of_le_of_ne hzc_ge fun h => by
    have h1 := hle_pre r_star le_rfl
    rw [← h] at hgzc_le; linarith
  have hle_u : ∀ u ≤ zc, g zc ≤ g u := fun u hu => by
    by_cases h1 : u ≤ r_star
    · linarith [hle_pre u h1]
    · by_cases h2 : u = zc
      · rw [h2]
      · have hu_lt : u < zc := lt_of_le_of_ne hu h2
        have hu_notS : u ∉ S := fun huS => not_le_of_gt hu_lt (csInf_le hS_bdd huS)
        have hgu_gt : c < g u := by
          by_contra hle; push Not at hle
          exact hu_notS ⟨⟨(not_le.1 h1).le, hu.trans hzc_le⟩, hle⟩
        linarith
  have hbl_zc : backlogM X zc ≤ 0 := by
    have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
    rw [backlogM_eq_iSup hright]
    refine ciSup_le fun q => ?_
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    have h1 := hle_u (zc - (q.1 : ℝ)) (by linarith)
    dsimp only [g] at h1; linarith
  linarith [hpos zc ⟨hzc_gt, hzc_le⟩]

/-- **Pure-`IsEpisodePath` Last-Zero-Grid dichotomy (`lastZero_dichotomy`):**
for any monotone, right-continuous, tame `X`, any strictly increasing grid
`0 = s 0 < s 1 < ... < s M`, and `e ≥ 0` with `e < backlogM X u₀`:
- either `s M ≤ backlogM X (u₀ - s M) + (X u₀ - X (u₀ - s M))` (truncation tail),
- or there exists a bin `i < M` with `0 < X (u₀ - s i) - X (u₀ - s (i + 1))` and
  `s i + e < X u₀ - X (u₀ - s (i + 1))`! -/
theorem lastZero_dichotomy {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {u₀ e : Time} (he : 0 ≤ e) (hbl_gt : e < backlogM X u₀)
    {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_strict : ∀ i < M, s i < s (i + 1)) :
    s M ≤ backlogM X (u₀ - s M) + (X u₀ - X (u₀ - s M))
      ∨ ∃ i < M, 0 < X (u₀ - s i) - X (u₀ - s (i + 1))
          ∧ s i + e < X u₀ - X (u₀ - s (i + 1)) := by
  have hbl_pos : 0 < backlogM X u₀ := lt_of_le_of_lt he hbl_gt
  have hs_mono : ∀ i j, i ≤ j → j ≤ M → s i ≤ s j := by
    intro i j hij hjM
    induction hij with
    | refl => exact le_rfl
    | @step k hik ih => exact (ih (Nat.le_of_succ_le hjM)).trans (hs_strict k hjM).le
  have hsM_nn : 0 ≤ s M := hs0 ▸ hs_mono 0 M (Nat.zero_le M) le_rfl
  cases M with
  | zero =>
    left
    rw [hs0, sub_zero, sub_self, add_zero]
    exact hbl_pos.le
  | succ M' =>
    by_cases hall : ∀ r ∈ Set.Icc (u₀ - s (M' + 1)) u₀, 0 < backlogM X r
    · left
      by_contra hlt; push Not at hlt
      let g : Time → ℝ := fun z => X z - z
      set m_pre := g (u₀ - s (M' + 1)) - backlogM X (u₀ - s (M' + 1))
      have hgu0_lt : g u₀ < m_pre := by dsimp only [m_pre, g]; linarith
      set c := (g u₀ + m_pre) / 2
      have hc_gt : g u₀ < c := by dsimp only [c]; linarith
      have hc_lt : c < m_pre := by dsimp only [c]; linarith
      let S : Set Time := {z ∈ Set.Icc (u₀ - s (M' + 1)) u₀ | g z ≤ c}
      have hu0S : u₀ ∈ S := ⟨⟨by linarith, le_rfl⟩, hc_gt.le⟩
      have hS_bdd : BddBelow S := ⟨u₀ - s (M' + 1), fun z hz => hz.1.1⟩
      set zc := sInf S
      have hzc_ge : u₀ - s (M' + 1) ≤ zc := le_csInf ⟨u₀, hu0S⟩ fun z hz => hz.1.1
      have hzc_le : zc ≤ u₀ := csInf_le hS_bdd hu0S
      have hgzc_le : g zc ≤ c := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hg_rc : ContinuousWithinAt g (Set.Ici zc) zc := (hright zc).sub continuousWithinAt_id
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hg_rc ε hε
        obtain ⟨z, hzS, hz_lt⟩ := exists_lt_of_csInf_lt ⟨u₀, hu0S⟩ (show zc < zc + δ by linarith)
        have hz_ge : zc ≤ z := csInf_le hS_bdd hzS
        have hdist : dist z zc < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have hclose := hδ hz_ge hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.1 hclose).1, hzS.2]
      have hle_u : ∀ u ≤ zc, g zc ≤ g u := fun u hu => by
        by_cases h1 : u ≤ u₀ - s (M' + 1)
        · have hbl_le : X (u₀ - s (M' + 1)) - X u - (u₀ - s (M' + 1) - u)
              ≤ backlogM X (u₀ - s (M' + 1)) := by
            rw [← backlog_eq_backlogM hmono hright]
            exact le_csSup (htame.bddAbove hmono (u₀ - s (M' + 1))) ⟨u, h1, rfl⟩
          have hm_le_gu : m_pre ≤ g u := by dsimp only [m_pre, g]; linarith
          linarith
        · by_cases h2 : u = zc
          · rw [h2]
          · have hu_lt : u < zc := lt_of_le_of_ne hu h2
            have hu_notS : u ∉ S := fun huS => not_le_of_gt hu_lt (csInf_le hS_bdd huS)
            have hgu_gt : c < g u := by
              by_contra hle; push Not at hle
              exact hu_notS ⟨⟨(not_le.1 h1).le, hu.trans hzc_le⟩, hle⟩
            linarith
      have hbl_zc : backlogM X zc ≤ 0 := by
        have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
        rw [backlogM_eq_iSup hright]
        refine ciSup_le fun q => ?_
        have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
        have h1 := hle_u (zc - (q.1 : ℝ)) (by linarith)
        dsimp only [g] at h1; linarith
      linarith [hall zc ⟨hzc_ge, hzc_le⟩]
    · right
      push Not at hall
      obtain ⟨r₀, hr₀_mem, hr₀_le⟩ := hall
      have hr₀_eq : backlogM X r₀ = 0 := le_antisymm hr₀_le (backlogM_nonneg hright r₀)
      let Z : Set Time := {r ∈ Set.Icc (u₀ - s (M' + 1)) u₀ | backlogM X r = 0}
      have hZ_ne : Z.Nonempty := ⟨r₀, hr₀_mem, hr₀_eq⟩
      have hZ_bdd : BddAbove Z := ⟨u₀, fun r hr => hr.1.2⟩
      set r_star := sSup Z
      have hr_lo : u₀ - s (M' + 1) ≤ r_star := hr₀_mem.1.trans (le_csSup hZ_bdd ⟨hr₀_mem, hr₀_eq⟩)
      have hr_hi : r_star ≤ u₀ := csSup_le hZ_ne fun r hr => hr.1.2
      have hpos_after : ∀ w ∈ Set.Ioc r_star u₀, 0 < backlogM X w := fun w hw => by
        by_contra hle; push Not at hle
        have hw0 : backlogM X w = 0 := le_antisymm hle (backlogM_nonneg hright w)
        have hwZ : w ∈ Z := ⟨⟨hr_lo.trans hw.1.le, hw.2⟩, hw0⟩
        linarith [le_csSup hZ_bdd hwZ, hw.1]
      have hex_u : ∃ u ≤ u₀, e < X u₀ - X u - (u₀ - u) := by
        have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
        rw [backlogM_eq_iSup hright] at hbl_gt
        obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hbl_gt
        have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
        exact ⟨u₀ - (q.1 : ℝ), by linarith, by linarith⟩
      obtain ⟨u, hu_le, hu_gt⟩ := hex_u
      by_cases hrZ : r_star ∈ Z
      · -- Case 1: `backlogM X r_star = 0`, so `r_star < u₀` and `0 < u₀ - r_star ≤ s (M' + 1)`.
        have hr_lt_u0 : r_star < u₀ := lt_of_le_of_ne hr_hi fun h => by
          have := hrZ.2; rw [h] at this; linarith
        have hex_bin : ∃ i < M' + 1, s i < u₀ - r_star ∧ u₀ - r_star ≤ s (i + 1) := by
          have hbin : ∀ m, s 0 < u₀ - r_star → u₀ - r_star ≤ s m →
              ∃ i < m, s i < u₀ - r_star ∧ u₀ - r_star ≤ s (i + 1) := by
            intro m
            induction m with
            | zero => intro h1 h2; linarith
            | succ k ih =>
              intro h1 h2
              by_cases hk : s k < u₀ - r_star
              · exact ⟨k, Nat.lt_succ_self k, hk, h2⟩
              · obtain ⟨i, hi, hlo, hhi⟩ := ih h1 (not_lt.1 hk)
                exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
          exact hbin (M' + 1) (by rw [hs0]; linarith) (by linarith)
        obtain ⟨i, hiM, hsi_lt, hsi_ge⟩ := hex_bin
        set t_lo := u₀ - s (i + 1)
        set t_hi := u₀ - s i
        have htlo_le : t_lo ≤ r_star := by dsimp only [t_lo]; linarith
        have hr_lt_thi : r_star < t_hi := by dsimp only [t_hi]; linarith
        have hthi_le_u0 : t_hi ≤ u₀ := by
          have hsi_nn : 0 ≤ s i := hs0 ▸ hs_mono 0 i (Nat.zero_le i) hiM.le
          dsimp only [t_hi]; linarith
        have hinc_thi : t_hi - r_star ≤ X t_hi - X r_star :=
          inc_ge_dur_of_no_zero_after hmono hright htame le_rfl hr_lt_thi.le hrZ.2
            (fun w hw => hpos_after w ⟨hw.1, hw.2.trans hthi_le_u0⟩)
        refine ⟨i, hiM, by linarith [hmono htlo_le], ?_⟩
        by_cases hur : u ≤ r_star
        · have hbl_r : X r_star - X u - (r_star - u) ≤ 0 := by
            rw [← hrZ.2, ← backlog_eq_backlogM hmono hright]
            exact le_csSup (htame.bddAbove hmono r_star) ⟨u, hur, rfl⟩
          linarith [hmono htlo_le]
        · have hru : r_star < u := not_le.1 hur
          have hinc_u : u - r_star ≤ X u - X r_star :=
            inc_ge_dur_of_no_zero_after hmono hright htame le_rfl hru.le hrZ.2
              (fun w hw => hpos_after w ⟨hw.1, hw.2.trans hu_le⟩)
          linarith [hmono htlo_le]
      · -- Case 2: `0 < backlogM X r_star`, so `u₀ - s (M' + 1) ≤ r₀ < r_star ≤ u₀`.
        have hr_pos : 0 < backlogM X r_star := by
          by_contra hle; push Not at hle
          exact hrZ ⟨⟨hr_lo, hr_hi⟩, le_antisymm hle (backlogM_nonneg hright r_star)⟩
        have hr0_lt : r₀ < r_star := lt_of_le_of_ne (le_csSup hZ_bdd ⟨hr₀_mem, hr₀_eq⟩) fun h =>
          hrZ (h ▸ ⟨hr₀_mem, hr₀_eq⟩)
        have hex_bin : ∃ i < M' + 1, s i ≤ u₀ - r_star ∧ u₀ - r_star < s (i + 1) := by
          have hbin : ∀ m, s 0 ≤ u₀ - r_star → u₀ - r_star < s m →
              ∃ i < m, s i ≤ u₀ - r_star ∧ u₀ - r_star < s (i + 1) := by
            intro m
            induction m with
            | zero => intro h1 h2; linarith
            | succ k ih =>
              intro h1 h2
              by_cases hk : s k ≤ u₀ - r_star
              · exact ⟨k, Nat.lt_succ_self k, hk, h2⟩
              · obtain ⟨i, hi, hlo, hhi⟩ := ih h1 (not_le.1 hk)
                exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
          exact hbin (M' + 1) (by rw [hs0]; linarith) (by linarith [hr₀_mem.1])
        obtain ⟨i, hiM, hsi_le, hsi_gt⟩ := hex_bin
        set t_lo := u₀ - s (i + 1)
        set t_hi := u₀ - s i
        have htlo_lt : t_lo < r_star := by dsimp only [t_lo]; linarith
        have hr_le_thi : r_star ≤ t_hi := by dsimp only [t_hi]; linarith
        obtain ⟨r₁, hr₁Z, hr₁_gt⟩ := exists_lt_of_lt_csSup hZ_ne htlo_lt
        have hr₁_le : r₁ ≤ r_star := le_csSup hZ_bdd hr₁Z
        have hinc1_pos : 0 < X t_hi - X t_lo := by
          by_contra hle; push Not at hle
          have hXeq : X r_star = X r₁ := le_antisymm
            ((hmono hr_le_thi).trans (by linarith [hmono hr₁_gt.le])) (hmono hr₁_le)
          have hbl_rstar : backlogM X r_star ≤ 0 := by
            have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
            rw [backlogM_eq_iSup hright]
            refine ciSup_le fun q => ?_
            have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
            set w := r_star - (q.1 : ℝ)
            by_cases hwr : w ≤ r₁
            · have h1 : X r₁ - X w - (r₁ - w) ≤ 0 := by
                rw [← hr₁Z.2, ← backlog_eq_backlogM hmono hright]
                exact le_csSup (htame.bddAbove hmono r₁) ⟨w, hwr, rfl⟩
              dsimp only [w] at h1 ⊢; linarith
            · have h1 : X r₁ ≤ X w := hmono (le_of_not_ge hwr)
              dsimp only [w] at h1 ⊢; linarith
          linarith
        refine ⟨i, hiM, hinc1_pos, ?_⟩
        by_cases hur : u < r_star
        · obtain ⟨r₂, hr₂Z, hr₂_gt⟩ := exists_lt_of_lt_csSup hZ_ne (max_lt htlo_lt hur)
          have hr₂_le : r₂ ≤ r_star := le_csSup hZ_bdd hr₂Z
          have hbl_r2 : X r₂ - X u - (r₂ - u) ≤ 0 := by
            rw [← hr₂Z.2, ← backlog_eq_backlogM hmono hright]
            exact le_csSup (htame.bddAbove hmono r₂) ⟨u, (le_max_right _ _).trans hr₂_gt.le, rfl⟩
          have hXtlo : X t_lo ≤ X r₂ := hmono ((le_max_left _ _).trans hr₂_gt.le)
          linarith
        · rcases (not_lt.1 hur).eq_or_lt with rfl | hru
          · linarith [hmono htlo_lt.le]
          · have hinc_u : u - r_star ≤ X u - X r₁ :=
              inc_ge_dur_of_no_zero_after hmono hright htame hr₁_le hru.le hr₁Z.2
                (fun w hw => hpos_after w ⟨hw.1, hw.2.trans hu_le⟩)
            linarith [hmono hr₁_gt.le]

/-- Exact 1-component Poisson-Erlang Last-Zero-Grid bin tail:
bounds `P (0 < Y₁ ∧ u < Y₁ + Y₂)` for independent `Y₁ ~ pauseLaw (lam * w_bin) (expMeasure μ)`
and `Y₂ ~ pauseLaw (lam * s_lo) (expMeasure μ)` (`s_lo ≥ 0`, `w_bin > 0`, `u ≥ 0`). -/
def poisLastZeroTail (lam μ s_lo w_bin u : ℝ) (kmax : ℕ) : ℝ :=
  let s_hi := s_lo + w_bin
  let M := lam * s_hi
  let r := s_lo / s_hi
  min 1 ((∑ k ∈ Finset.Ico 1 (kmax + 1),
      (Real.exp (-M) * M ^ k / (k.factorial : ℝ)) * (1 - r ^ k) * erlangTail k μ u)
    + (1 - ∑ k ∈ Finset.range (kmax + 1), Real.exp (-M) * M ^ k / (k.factorial : ℝ)))

theorem poisLastZeroTail_nonneg {lam μ s_lo w_bin u : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hslo : 0 ≤ s_lo) (hw : 0 < w_bin) (kmax : ℕ) :
    0 ≤ poisLastZeroTail lam μ s_lo w_bin u kmax := by
  unfold poisLastZeroTail
  dsimp only
  set s_hi := s_lo + w_bin
  have hshi : 0 < s_hi := by linarith
  have hM : 0 ≤ lam * s_hi := mul_nonneg hlam hshi.le
  have hr1 : s_lo / s_hi ≤ 1 := (div_le_one hshi).2 (by linarith)
  have hr0 : 0 ≤ s_lo / s_hi := div_nonneg hslo hshi.le
  refine le_min zero_le_one (add_nonneg (Finset.sum_nonneg fun k _ => ?_) ?_)
  · exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ hr0 hr1)))
      (erlangTail_nonneg hμ)
  · have hsum : ∑ k ∈ Finset.range (kmax + 1), Real.exp (-(lam * s_hi)) * (lam * s_hi) ^ k / (k.factorial : ℝ)
        = Real.exp (-(lam * s_hi)) * ∑ k ∈ Finset.range (kmax + 1), (lam * s_hi) ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hle : Real.exp (-(lam * s_hi)) * ∑ k ∈ Finset.range (kmax + 1), (lam * s_hi) ^ k / (k.factorial : ℝ) ≤ 1 := by
      calc Real.exp (-(lam * s_hi)) * ∑ k ∈ Finset.range (kmax + 1), (lam * s_hi) ^ k / (k.factorial : ℝ)
          ≤ Real.exp (-(lam * s_hi)) * Real.exp (lam * s_hi) :=
            mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hM _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith

/-- **Exact 1-component Last-Zero-Grid bin probability bound (`measure_lastZero_bin_exp_le`):**
for independent `Y₁ ~ pauseLaw (lam * w_bin) (expMeasure μ)` and `Y₂ ~ pauseLaw (lam * s_lo) (expMeasure μ)`,
`P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω} ≤ ofReal (poisLastZeroTail lam μ s_lo w_bin u kmax)`. -/
theorem measure_lastZero_bin_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ} (hY₁m : Measurable Y₁) (hY₂m : Measurable Y₂)
    (hind : IndepFun Y₁ Y₂ P)
    {lam μ s_lo w_bin u : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (hslo : 0 ≤ s_lo) (hw : 0 < w_bin)
    (hu : 0 ≤ u) (kmax : ℕ)
    (hY₁law : Measure.map Y₁ P = pauseLaw (Real.toNNReal (lam * w_bin)) (expMeasure μ))
    (hY₂law : Measure.map Y₂ P = pauseLaw (Real.toNNReal (lam * s_lo)) (expMeasure μ)) :
    P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω}
      ≤ ENNReal.ofReal (poisLastZeroTail lam μ s_lo w_bin u kmax) := by
  have := isProbabilityMeasure_expMeasure hμ
  unfold poisLastZeroTail; dsimp only
  set s_hi := s_lo + w_bin
  have hshi : 0 < s_hi := by linarith
  set c₁ : ℝ≥0 := Real.toNNReal (lam * w_bin)
  set c₂ : ℝ≥0 := Real.toNNReal (lam * s_lo)
  set C : ℝ≥0 := c₁ + c₂
  have hC_val : (C : ℝ) = lam * s_hi := by
    simp only [C, c₁, c₂, NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hlam hw.le),
      Real.coe_toNNReal _ (mul_nonneg hlam hslo), s_hi]; ring
  set M := lam * s_hi
  set r := s_lo / s_hi
  let pw : ℕ → ℝ := fun k => Real.exp (-M) * M ^ k / (k.factorial : ℝ)
  have hpw_nn : ∀ k, 0 ≤ pw k := fun k => by dsimp only [pw]; positivity
  have hr0 : 0 ≤ r := div_nonneg hslo hshi.le
  have hr1 : r ≤ 1 := (div_le_one hshi).2 (by linarith)
  rcases le_total 1 ((∑ k ∈ Finset.Ico 1 (kmax + 1), pw k * (1 - r ^ k) * erlangTail k μ u)
      + (1 - ∑ k ∈ Finset.range (kmax + 1), pw k)) with hge | hle
  · rw [min_eq_left hge, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hle]
  -- Exact nonnegativity of `Y₁` a.e.
  have hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω := by
    have hmap := Measure.map_apply hY₁m (measurableSet_Iio (a := (0 : ℝ))) (μ := P)
    have hIio : expMeasure μ (Set.Iio 0) = 0 := by
      have h1 : expMeasure μ (Set.Iic 0) = 0 := by
        rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
        change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
        rw [lintegral_exponentialPDF_eq_antiDeriv hμ 0]; simp
      exact measure_mono_null Set.Iio_subset_Iic_self h1
    have hp0 : pauseLaw c₁ (expMeasure μ) (Set.Iio 0) = 0 := by
      unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
      exact tsum_eq_zero_iff.2 fun n => by simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero hIio n]
    rw [ae_iff]
    have hset : {a : Ω | ¬ 0 ≤ Y₁ a} = Y₁ ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [hset, ← hmap, hY₁law, hp0]
  -- Exact decomposition: `{u < Y₁ + Y₂} =_{ae} {0 < Y₁ ∧ u < Y₁ + Y₂} ⊔ {Y₁ = 0 ∧ u < Y₂}`!
  have hY₁_0 : P {ω | Y₁ ω = 0} = ENNReal.ofReal (Real.exp (-(c₁ : ℝ))) := by
    have hle0 : P {ω | Y₁ ω ≤ 0} = ENNReal.ofReal (Real.exp (-(c₁ : ℝ))) := by
      have hcompl : {ω | Y₁ ω ≤ 0} = (Y₁ ⁻¹' Set.Ioi 0)ᶜ := by ext ω; simp
      rw [hcompl, prob_compl_eq_one_sub (hY₁m measurableSet_Ioi),
        ← Measure.map_apply hY₁m (measurableSet_Ioi (a := (0 : ℝ))), hY₁law,
        pauseLaw_expMeasure_Ioi_zero hμ,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [c₁.coe_nonneg])))]
    refine le_antisymm ((measure_mono (show {ω | Y₁ ω = 0} ⊆ {ω | Y₁ ω ≤ 0} from
      fun ω h => le_of_eq h)).trans hle0.le) ?_
    rw [← hle0]
    exact measure_mono_ae (hY₁_nn.mono fun ω h0 hle => le_antisymm hle h0)
  have hsum_law : Measure.map (fun ω => Y₁ ω + Y₂ ω) P = pauseLaw C (expMeasure μ) := by
    have h1 := hind.map_add_eq_map_conv_map hY₁m hY₂m
    change Measure.map (Y₁ + Y₂) P = _
    rw [h1, hY₁law, hY₂law, ← pauseLaw_add_eq_conv]
  have hadd_eq : P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω} + P {ω | Y₁ ω = 0 ∧ u < Y₂ ω}
      = P {ω | u < Y₁ ω + Y₂ ω} := by
    have hdisj : Disjoint {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω} {ω | Y₁ ω = 0 ∧ u < Y₂ ω} :=
      Set.disjoint_left.2 fun _ h1 h2 => by linarith [h1.1, h2.1]
    have hm2 : MeasurableSet {ω | Y₁ ω = 0 ∧ u < Y₂ ω} :=
      (hY₁m (measurableSet_singleton 0)).inter (hY₂m measurableSet_Ioi)
    rw [← measure_union hdisj hm2]
    refine measure_congr (hY₁_nn.mono fun ω h0 => ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, h⟩ | ⟨h1, h2⟩); exact h; linarith
    · intro h
      rcases h0.eq_or_lt with h1 | h1
      · exact Or.inr ⟨h1.symm, by linarith⟩
      · exact Or.inl ⟨h1, h⟩
  have hY₂_eq : P {ω | Y₁ ω = 0 ∧ u < Y₂ ω}
      = ENNReal.ofReal (Real.exp (-(c₁ : ℝ))) * pauseLaw c₂ (expMeasure μ) (Set.Ioi u) := by
    have heq : {ω | Y₁ ω = 0 ∧ u < Y₂ ω} = Y₁ ⁻¹' {0} ∩ Y₂ ⁻¹' Set.Ioi u := by ext ω; simp
    rw [heq, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 0) measurableSet_Ioi,
      ← Measure.map_apply hY₂m measurableSet_Ioi, hY₂law]
    exact congrArg (· * _) hY₁_0
  have hsum_eq : P {ω | u < Y₁ ω + Y₂ ω} = pauseLaw C (expMeasure μ) (Set.Ioi u) := by
    have hm : Measurable (fun ω => Y₁ ω + Y₂ ω) := hY₁m.add hY₂m
    change P ((fun ω => Y₁ ω + Y₂ ω) ⁻¹' Set.Ioi u) = _
    rw [← Measure.map_apply hm measurableSet_Ioi, hsum_law]
  -- Expand BOTH `pauseLaw` sums term-by-term and subtract!
  have hdiff_tsum : ∀ n : ℕ,
      (poissonMeasure C {n} • sumLaw (expMeasure μ) n) (Set.Ioi u)
        = ENNReal.ofReal (pw n * (1 - r ^ n) * erlangTail n μ u)
          + ENNReal.ofReal (Real.exp (-(c₁ : ℝ)))
              * (poissonMeasure c₂ {n} • sumLaw (expMeasure μ) n) (Set.Ioi u) := fun n => by
    simp only [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw_expMeasure_Ioi hμ n hu, hC_val]
    have hcoeff : Real.exp (-M) * M ^ n / (n.factorial : ℝ)
        = pw n * (1 - r ^ n)
          + Real.exp (-(c₁ : ℝ)) * (Real.exp (-(c₂ : ℝ)) * (c₂ : ℝ) ^ n / (n.factorial : ℝ)) := by
      have hc1 : (c₁ : ℝ) = lam * w_bin := Real.coe_toNNReal _ (mul_nonneg hlam hw.le)
      have hc2 : (c₂ : ℝ) = lam * s_lo := Real.coe_toNNReal _ (mul_nonneg hlam hslo)
      have hMr : M * r = lam * s_lo := by dsimp only [M, r]; field_simp [hshi.ne']
      have hexp : Real.exp (-(c₁ : ℝ)) * Real.exp (-(c₂ : ℝ)) = Real.exp (-M) := by
        rw [← Real.exp_add, hc1, hc2]; congr 1; dsimp only [M, s_hi]; ring
      have h1 : Real.exp (-(c₁ : ℝ)) * (Real.exp (-(c₂ : ℝ)) * (c₂ : ℝ) ^ n / (n.factorial : ℝ))
          = (Real.exp (-(c₁ : ℝ)) * Real.exp (-(c₂ : ℝ))) * (c₂ : ℝ) ^ n / (n.factorial : ℝ) := by
        ring
      dsimp only [pw]
      rw [h1, hexp, hc2, ← hMr, mul_pow]
      dsimp only [M]; ring
    have hnn1 : 0 ≤ pw n * (1 - r ^ n) * erlangTail n μ u :=
      mul_nonneg (mul_nonneg (hpw_nn n) (sub_nonneg.2 (pow_le_one₀ hr0 hr1)))
        (erlangTail_nonneg hμ.le)
    have hnn2 : 0 ≤ Real.exp (-(c₁ : ℝ)) * (Real.exp (-(c₂ : ℝ)) * (c₂ : ℝ) ^ n / (n.factorial : ℝ)
        * erlangTail n μ u) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (erlangTail_nonneg hμ.le))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add hnn1 hnn2]
    congr 1; nlinarith [erlangTail_nonneg hμ.le (k := n) (x := u)]
  have hP_eq : P {ω | 0 < Y₁ ω ∧ u < Y₁ ω + Y₂ ω}
      = ∑' n : ℕ, ENNReal.ofReal (pw n * (1 - r ^ n) * erlangTail n μ u) := by
    have htot : pauseLaw C (expMeasure μ) (Set.Ioi u)
        = (∑' n : ℕ, ENNReal.ofReal (pw n * (1 - r ^ n) * erlangTail n μ u))
          + ENNReal.ofReal (Real.exp (-(c₁ : ℝ))) * pauseLaw c₂ (expMeasure μ) (Set.Ioi u) := by
      unfold pauseLaw
      rw [Measure.sum_apply _ measurableSet_Ioi, Measure.sum_apply _ measurableSet_Ioi,
        ← ENNReal.tsum_mul_left, ← tsum_add]
      exact tsum_congr hdiff_tsum
    rw [hsum_eq, hY₂_eq] at hadd_eq
    have hfin : ENNReal.ofReal (Real.exp (-(c₁ : ℝ))) * pauseLaw c₂ (expMeasure μ) (Set.Ioi u) ≠ ∞ := by
      have : IsProbabilityMeasure (pauseLaw c₂ (expMeasure μ)) :=
        ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c₂ (expMeasure μ)⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    exact (ENNReal.add_left_inj hfin).1 (by rw [hadd_eq, htot])
  -- Truncate the tsum at `kmax + 1` just like `pauseLaw_expMeasure_Ioi_le`!
  rw [hP_eq, ennreal_tsum_split (fun n => ENNReal.ofReal (pw n * (1 - r ^ n) * erlangTail n μ u)) (kmax + 1)]
  have h0 : pw 0 * (1 - r ^ 0) * erlangTail 0 μ u = 0 := by simp
  have hhead : ∑ i ∈ Finset.range (kmax + 1), ENNReal.ofReal (pw i * (1 - r ^ i) * erlangTail i μ u)
      = ENNReal.ofReal (∑ k ∈ Finset.Ico 1 (kmax + 1), pw k * (1 - r ^ k) * erlangTail k μ u) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos kmax), h0, ENNReal.ofReal_zero, zero_add]
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hpw_nn k) (sub_nonneg.2 (pow_le_one₀ hr0 hr1)))
        (erlangTail_nonneg hμ.le)).symm
  have hS_le : ∑ k ∈ Finset.range (kmax + 1), pw k ≤ 1 := by
    have heq : ∑ k ∈ Finset.range (kmax + 1), pw k
        = Real.exp (-M) * ∑ k ∈ Finset.range (kmax + 1), M ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [pw]; ring
    rw [heq]
    calc Real.exp (-M) * ∑ k ∈ Finset.range (kmax + 1), M ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-M) * Real.exp M :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hlam hshi.le) _)
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have htail : ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1)) * (1 - r ^ (i + (kmax + 1)))
        * erlangTail (i + (kmax + 1)) μ u)
      ≤ ENNReal.ofReal (1 - ∑ k ∈ Finset.range (kmax + 1), pw k) := by
    refine (tsum_le_tsum (g := fun i => ENNReal.ofReal (pw (i + (kmax + 1))))
      fun i => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have h1 : (1 - r ^ (i + (kmax + 1))) * erlangTail (i + (kmax + 1)) μ u ≤ 1 := by
        have h1a : 1 - r ^ (i + (kmax + 1)) ≤ 1 := by linarith [pow_nonneg hr0 (i + (kmax + 1))]
        have h1b : erlangTail (i + (kmax + 1)) μ u ≤ 1 := erlangTail_le_one hμ.le
        nlinarith [sub_nonneg.2 (pow_le_one₀ hr0 hr1 (n := i + (kmax + 1))), erlangTail_nonneg hμ.le (k := i + (kmax + 1)) (x := u)]
      rw [mul_assoc]; exact mul_le_of_le_one_right (hpw_nn _) h1
    · have hsum1 : ∑' n : ℕ, ENNReal.ofReal (pw n) = 1 := by
        have hC_sum := hasSum_one_poissonMeasure C
        simp only [hC_val] at hC_sum
        rw [← ENNReal.ofReal_tsum_of_nonneg hpw_nn hC_sum.summable, hC_sum.tsum_eq, ENNReal.ofReal_one]
      have hsplit1 : ENNReal.ofReal (∑ k ∈ Finset.range (kmax + 1), pw k)
          + ∑' i : ℕ, ENNReal.ofReal (pw (i + (kmax + 1))) = 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hpw_nn k]
        exact (ennreal_tsum_split (fun n => ENNReal.ofReal (pw n)) (kmax + 1)).symm.trans hsum1
      rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ => hpw_nn k), ENNReal.ofReal_one]
      rw [add_comm] at hsplit1
      exact le_of_eq (ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit1)
  rw [hhead, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hpw_nn k) (sub_nonneg.2 (pow_le_one₀ hr0 hr1)))
        (erlangTail_nonneg hμ.le)) (sub_nonneg.2 hS_le)]
  exact add_le_add le_rfl htail

/-- Exact 2-component independent Poisson-Erlang Last-Zero-Grid bin tail (`μ_s < μ_f`). -/
def twoPhaseLastZeroTail (lam_f μ_f lam_s μ_s s_lo w_bin u : ℝ) (Nf Ns : ℕ) : ℝ :=
  let s_hi := s_lo + w_bin
  let Mf := lam_f * s_hi
  let Ms := lam_s * s_hi
  let r := s_lo / s_hi
  let pwf : ℕ → ℝ := fun n => Real.exp (-Mf) * Mf ^ n / (n.factorial : ℝ)
  let pws : ℕ → ℝ := fun n => Real.exp (-Ms) * Ms ^ n / (n.factorial : ℝ)
  min 1 ((∑ nf ∈ Finset.range (Nf + 1), ∑ ns ∈ Finset.range (Ns + 1),
      pwf nf * pws ns * (1 - r ^ (nf + ns))
        * min 1 (erlangTail nf μ_f u + (μ_f / (μ_f - μ_s)) ^ nf * erlangTail ns μ_s u))
    + (1 - ∑ nf ∈ Finset.range (Nf + 1), pwf nf)
    + (1 - ∑ ns ∈ Finset.range (Ns + 1), pws ns))

/-- **Exact 2-component Last-Zero-Grid bin probability bound (`measure_lastZero_bin_twoPhase_le`):**
for independent fast (`Y_{f,1}, Y_{f,2}`) and slow (`Y_{s,1}, Y_{s,2}`) increments with `μ_s < μ_f`:
`P {ω | 0 < Yf₁ ω + Ys₁ ω ∧ u < (Yf₁ ω + Yf₂ ω) + (Ys₁ ω + Ys₂ ω)}`
`≤ ofReal (twoPhaseLastZeroTail lam_f μ_f lam_s μ_s s_lo w_bin u Nf Ns)`! -/
theorem measure_lastZero_bin_twoPhase_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Yf₁ Yf₂ Ys₁ Ys₂ : Ω → ℝ}
    (hYf₁m : Measurable Yf₁) (hYf₂m : Measurable Yf₂)
    (hYs₁m : Measurable Ys₁) (hYs₂m : Measurable Ys₂)
    (hind_fs : IndepFun (fun ω => (Yf₁ ω, Yf₂ ω)) (fun ω => (Ys₁ ω, Ys₂ ω)) P)
    (hind_f : IndepFun Yf₁ Yf₂ P) (hind_s : IndepFun Ys₁ Ys₂ P)
    {lam_f μ_f lam_s μ_s s_lo w_bin u : ℝ}
    (hlf : 0 ≤ lam_f) (hls : 0 ≤ lam_s) (hμs : 0 < μ_s) (hμlt : μ_s < μ_f)
    (hslo : 0 ≤ s_lo) (hw : 0 < w_bin) (hu : 0 ≤ u) (Nf Ns : ℕ)
    (hYf₁ : Measure.map Yf₁ P = pauseLaw (Real.toNNReal (lam_f * w_bin)) (expMeasure μ_f))
    (hYf₂ : Measure.map Yf₂ P = pauseLaw (Real.toNNReal (lam_f * s_lo)) (expMeasure μ_f))
    (hYs₁ : Measure.map Ys₁ P = pauseLaw (Real.toNNReal (lam_s * w_bin)) (expMeasure μ_s))
    (hYs₂ : Measure.map Ys₂ P = pauseLaw (Real.toNNReal (lam_s * s_lo)) (expMeasure μ_s)) :
    P {ω | 0 < Yf₁ ω + Ys₁ ω ∧ u < (Yf₁ ω + Yf₂ ω) + (Ys₁ ω + Ys₂ ω)}
      ≤ ENNReal.ofReal (twoPhaseLastZeroTail lam_f μ_f lam_s μ_s s_lo w_bin u Nf Ns) := by
  have hμf : 0 < μ_f := hμs.trans hμlt
  have := isProbabilityMeasure_expMeasure hμf
  have := isProbabilityMeasure_expMeasure hμs
  unfold twoPhaseLastZeroTail; dsimp only
  set s_hi := s_lo + w_bin
  have hshi : 0 < s_hi := by linarith
  set cf₁ := Real.toNNReal (lam_f * w_bin); set cf₂ := Real.toNNReal (lam_f * s_lo)
  set cs₁ := Real.toNNReal (lam_s * w_bin); set cs₂ := Real.toNNReal (lam_s * s_lo)
  set Cf := cf₁ + cf₂; set Cs := cs₁ + cs₂
  have hCf_val : (Cf : ℝ) = lam_f * s_hi := by
    simp only [Cf, cf₁, cf₂, NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hlf hw.le),
      Real.coe_toNNReal _ (mul_nonneg hlf hslo), s_hi]; ring
  have hCs_val : (Cs : ℝ) = lam_s * s_hi := by
    simp only [Cs, cs₁, cs₂, NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hls hw.le),
      Real.coe_toNNReal _ (mul_nonneg hls hslo), s_hi]; ring
  set Mf := lam_f * s_hi; set Ms := lam_s * s_hi; set r := s_lo / s_hi
  let pwf : ℕ → ℝ := fun n => Real.exp (-Mf) * Mf ^ n / (n.factorial : ℝ)
  let pws : ℕ → ℝ := fun n => Real.exp (-Ms) * Ms ^ n / (n.factorial : ℝ)
  have hpwf_nn : ∀ n, 0 ≤ pwf n := fun n => by dsimp only [pwf]; positivity
  have hpws_nn : ∀ n, 0 ≤ pws n := fun n => by dsimp only [pws]; positivity
  have hr0 : 0 ≤ r := div_nonneg hslo hshi.le
  have hr1 : r ≤ 1 := (div_le_one hshi).2 (by linarith)
  let tl : ℕ → ℕ → ℝ := fun nf ns =>
    min 1 (erlangTail nf μ_f u + (μ_f / (μ_f - μ_s)) ^ nf * erlangTail ns μ_s u)
  have htl_nn : ∀ nf ns, 0 ≤ tl nf ns := fun nf ns =>
    le_min zero_le_one (add_nonneg (erlangTail_nonneg hμf.le)
      (mul_nonneg (pow_nonneg (div_nonneg hμf.le (sub_nonneg.2 hμlt.le)) nf)
        (erlangTail_nonneg hμs.le)))
  have htl_le1 : ∀ nf ns, tl nf ns ≤ 1 := fun _ _ => min_le_left _ _
  rcases le_total 1 ((∑ nf ∈ Finset.range (Nf + 1), ∑ ns ∈ Finset.range (Ns + 1),
        pwf nf * pws ns * (1 - r ^ (nf + ns)) * tl nf ns)
      + (1 - ∑ nf ∈ Finset.range (Nf + 1), pwf nf)
      + (1 - ∑ ns ∈ Finset.range (Ns + 1), pws ns)) with hge | hle
  · rw [min_eq_left hge, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hle]
  -- Nonnegativity of `Yf₁, Ys₁` a.e.
  have hnn_aux : ∀ {Y : Ω → ℝ} {c : ℝ≥0} {μ : ℝ} (hμp : 0 < μ) (hYm : Measurable Y)
      (hYlaw : Measure.map Y P = pauseLaw c (expMeasure μ)), ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    intro Y c μ hμp hYm hYlaw
    have := isProbabilityMeasure_expMeasure hμp
    have hIio : expMeasure μ (Set.Iio 0) = 0 := by
      have h1 : expMeasure μ (Set.Iic 0) = 0 := by
        rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
        change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
        rw [lintegral_exponentialPDF_eq_antiDeriv hμp 0]; simp
      exact measure_mono_null Set.Iio_subset_Iic_self h1
    have hp0 : pauseLaw c (expMeasure μ) (Set.Iio 0) = 0 := by
      unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
      exact tsum_eq_zero_iff.2 fun n => by simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero hIio n]
    rw [ae_iff]
    have hset : {a : Ω | ¬ 0 ≤ Y a} = Y ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [hset, ← Measure.map_apply hYm (measurableSet_Iio (a := (0 : ℝ))), hYlaw, hp0]
  have hYf₁_nn := hnn_aux hμf hYf₁m hYf₁
  have hYs₁_nn := hnn_aux hμs hYs₁m hYs₁
  have h0_aux : ∀ {Y : Ω → ℝ} {c : ℝ≥0} {μ : ℝ} (hμp : 0 < μ) (hYm : Measurable Y)
      (hYlaw : Measure.map Y P = pauseLaw c (expMeasure μ)) (hnn : ∀ᵐ ω ∂P, 0 ≤ Y ω),
      P {ω | Y ω = 0} = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
    intro Y c μ hμp hYm hYlaw hnn
    have hle0 : P {ω | Y ω ≤ 0} = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
      have hcompl : {ω | Y ω ≤ 0} = (Y ⁻¹' Set.Ioi 0)ᶜ := by ext ω; simp
      rw [hcompl, prob_compl_eq_one_sub (hYm measurableSet_Ioi),
        ← Measure.map_apply hYm (measurableSet_Ioi (a := (0 : ℝ))), hYlaw,
        pauseLaw_expMeasure_Ioi_zero hμp,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [c.coe_nonneg])))]
    refine le_antisymm ((measure_mono (show {ω | Y ω = 0} ⊆ {ω | Y ω ≤ 0} from
      fun ω h => le_of_eq h)).trans hle0.le) ?_
    rw [← hle0]; exact measure_mono_ae (hnn.mono fun ω h0 hle => le_antisymm hle h0)
  have hYf₁_0 := h0_aux hμf hYf₁m hYf₁ hYf₁_nn
  have hYs₁_0 := h0_aux hμs hYs₁m hYs₁ hYs₁_nn
  -- Exact decomposition: `{u < Zf + Zs} =_{ae} {0 < Yf₁ + Ys₁ ∧ u < Zf + Zs} ⊔ {Yf₁ = 0 ∧ Ys₁ = 0 ∧ u < Yf₂ + Ys₂}`
  let Zf : Ω → ℝ := fun ω => Yf₁ ω + Yf₂ ω
  let Zs : Ω → ℝ := fun ω => Ys₁ ω + Ys₂ ω
  have hZfm : Measurable Zf := hYf₁m.add hYf₂m
  have hZsm : Measurable Zs := hYs₁m.add hYs₂m
  have hind_Z : IndepFun Zf Zs P :=
    hind_fs.comp (measurable_fst.add measurable_snd) (measurable_fst.add measurable_snd)
  have hZf_law : Measure.map Zf P = pauseLaw Cf (expMeasure μ_f) := by
    have h1 := hind_f.map_add_eq_map_conv_map hYf₁m hYf₂m
    change Measure.map (Yf₁ + Yf₂) P = _
    rw [h1, hYf₁, hYf₂, ← pauseLaw_add_eq_conv]
  have hZs_law : Measure.map Zs P = pauseLaw Cs (expMeasure μ_s) := by
    have h1 := hind_s.map_add_eq_map_conv_map hYs₁m hYs₂m
    change Measure.map (Ys₁ + Ys₂) P = _
    rw [h1, hYs₁, hYs₂, ← pauseLaw_add_eq_conv]
  have hZsum_law : Measure.map (fun ω => Zf ω + Zs ω) P
      = pauseLaw Cf (expMeasure μ_f) ∗ pauseLaw Cs (expMeasure μ_s) := by
    have h1 := hind_Z.map_add_eq_map_conv_map hZfm hZsm
    change Measure.map (Zf + Zs) P = _
    rw [h1, hZf_law, hZs_law]
  have hadd_eq : P {ω | 0 < Yf₁ ω + Ys₁ ω ∧ u < Zf ω + Zs ω}
        + P {ω | Yf₁ ω = 0 ∧ Ys₁ ω = 0 ∧ u < Yf₂ ω + Ys₂ ω}
      = P {ω | u < Zf ω + Zs ω} := by
    have hdisj : Disjoint {ω | 0 < Yf₁ ω + Ys₁ ω ∧ u < Zf ω + Zs ω}
        {ω | Yf₁ ω = 0 ∧ Ys₁ ω = 0 ∧ u < Yf₂ ω + Ys₂ ω} :=
      Set.disjoint_left.2 fun _ h1 h2 => by linarith [h1.1, h2.1, h2.2.1]
    have hm2 : MeasurableSet {ω | Yf₁ ω = 0 ∧ Ys₁ ω = 0 ∧ u < Yf₂ ω + Ys₂ ω} :=
      (hYf₁m (measurableSet_singleton 0)).inter
        ((hYs₁m (measurableSet_singleton 0)).inter ((hYf₂m.add hYs₂m) measurableSet_Ioi))
    rw [← measure_union hdisj hm2]
    refine measure_congr ((hYf₁_nn.and hYs₁_nn).mono fun ω ⟨h0f, h0s⟩ => ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq, Zf, Zs]
    constructor
    · rintro (⟨_, h⟩ | ⟨h1, h2, h3⟩); exact h; linarith
    · intro h
      by_cases hp : 0 < Yf₁ ω + Ys₁ ω
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  -- Compute `P {Yf₁ = 0 ∧ Ys₁ = 0 ∧ u < Yf₂ + Ys₂}` directly via product measure & `conv_Ioi_eq_lintegral`!
  have hzero_eq : P {ω | Yf₁ ω = 0 ∧ Ys₁ ω = 0 ∧ u < Yf₂ ω + Ys₂ ω}
      = ENNReal.ofReal (Real.exp (-(cf₁ : ℝ))) * ENNReal.ofReal (Real.exp (-(cs₁ : ℝ)))
          * (pauseLaw cf₂ (expMeasure μ_f) ∗ pauseLaw cs₂ (expMeasure μ_s)) (Set.Ioi u) := by
    let Φ : Ω → (ℝ × ℝ) × (ℝ × ℝ) := fun ω => ((Yf₁ ω, Yf₂ ω), (Ys₁ ω, Ys₂ ω))
    have hΦm : Measurable Φ := (hYf₁m.prodMk hYf₂m).prodMk (hYs₁m.prodMk hYs₂m)
    let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 = 0 ∧ p.2.1 = 0 ∧ u < p.1.2 + p.2.2}
    have hSm : MeasurableSet S :=
      ((measurable_fst.comp measurable_fst) (measurableSet_singleton 0)).inter
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton 0)).inter
          (((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))
            measurableSet_Ioi))
    have hprod_f := (indepFun_iff_map_prod_eq_prod_map_map hYf₁m.aemeasurable hYf₂m.aemeasurable).1 hind_f
    have hprod_s := (indepFun_iff_map_prod_eq_prod_map_map hYs₁m.aemeasurable hYs₂m.aemeasurable).1 hind_s
    have hprod_fs := (indepFun_iff_map_prod_eq_prod_map_map (hYf₁m.prodMk hYf₂m).aemeasurable
      (hYs₁m.prodMk hYs₂m).aemeasurable).1 hind_fs
    have hmapΦ : Measure.map Φ P
        = ((pauseLaw cf₁ (expMeasure μ_f)).prod (pauseLaw cf₂ (expMeasure μ_f))).prod
            ((pauseLaw cs₁ (expMeasure μ_s)).prod (pauseLaw cs₂ (expMeasure μ_s))) := by
      have h1 : Measure.map Φ P = (Measure.map (fun ω => (Yf₁ ω, Yf₂ ω)) P).prod
          (Measure.map (fun ω => (Ys₁ ω, Ys₂ ω)) P) := hprod_fs
      rw [h1, hprod_f, hprod_s, hYf₁, hYf₂, hYs₁, hYs₂]
    have : IsProbabilityMeasure (pauseLaw cf₁ (expMeasure μ_f)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have : IsProbabilityMeasure (pauseLaw cf₂ (expMeasure μ_f)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have : IsProbabilityMeasure (pauseLaw cs₁ (expMeasure μ_s)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have : IsProbabilityMeasure (pauseLaw cs₂ (expMeasure μ_s)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have hpre : {ω | Yf₁ ω = 0 ∧ Ys₁ ω = 0 ∧ u < Yf₂ ω + Ys₂ ω} = Φ ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply hΦm hSm, hmapΦ, Measure.prod_apply hSm]
    have hinner : ∀ a : ℝ × ℝ,
        ((pauseLaw cs₁ (expMeasure μ_s)).prod (pauseLaw cs₂ (expMeasure μ_s))) (Prod.mk a ⁻¹' S)
          = (({(0 : ℝ)} : Set ℝ).indicator (fun _ => (pauseLaw cs₁ (expMeasure μ_s)) {0}) a.1)
            * (pauseLaw cs₂ (expMeasure μ_s)) (Set.Ioi (u - a.2)) := fun a => by
      by_cases ha1 : a.1 = 0
      · have hset : Prod.mk a ⁻¹' S = ({0} : Set ℝ) ×ˢ Set.Ioi (u - a.2) := by
          ext ⟨b₁, b₂⟩; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, ha1, true_and,
            Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
        rw [hset, Measure.prod_prod, Set.indicator_of_mem ha1]
      · have hset : Prod.mk a ⁻¹' S = ∅ := by
          ext ⟨b₁, b₂⟩; simp [S, ha1]
        rw [hset, measure_empty, Set.indicator_of_notMem ha1, zero_mul]
    simp_rw [hinner]
    have hm_ind : Measurable fun x : ℝ => ({(0 : ℝ)} : Set ℝ).indicator
        (fun _ => (pauseLaw cs₁ (expMeasure μ_s)) {0}) x :=
      measurable_const.indicator (measurableSet_singleton 0)
    have hm_tail : Measurable fun y : ℝ => (pauseLaw cs₂ (expMeasure μ_s)) (Set.Ioi (u - y)) := by
      have h1 : (fun y : ℝ => (pauseLaw cs₂ (expMeasure μ_s)) (Set.Ioi (u - y)))
          = fun y => ∫⁻ z, (Set.Ioi (u - y)).indicator (1 : ℝ → ℝ≥0∞) z
              ∂(pauseLaw cs₂ (expMeasure μ_s)) := by
        funext y; rw [lintegral_indicator_one measurableSet_Ioi]
      rw [h1]
      have h2 : Measurable (Function.uncurry fun y z : ℝ =>
          (Set.Ioi (u - y)).indicator (1 : ℝ → ℝ≥0∞) z) := by
        have hset : MeasurableSet {p : ℝ × ℝ | u - p.1 < p.2} :=
          measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd
        have heq : (Function.uncurry fun y z : ℝ => (Set.Ioi (u - y)).indicator (1 : ℝ → ℝ≥0∞) z)
            = {p : ℝ × ℝ | u - p.1 < p.2}.indicator 1 := by
          ext ⟨y, z⟩; by_cases h : u - y < z <;> simp [Set.indicator, h]
        rw [heq]; exact measurable_const.indicator hset
      exact h2.lintegral_prod_right'
    rw [lintegral_prod_mul hm_ind.aemeasurable hm_tail.aemeasurable,
      lintegral_indicator_const (measurableSet_singleton 0), ← conv_Ioi_eq_lintegral]
    have hf0 : (pauseLaw cf₁ (expMeasure μ_f)) {0} = ENNReal.ofReal (Real.exp (-(cf₁ : ℝ))) := by
      rw [← hYf₁, Measure.map_apply hYf₁m (measurableSet_singleton 0)]; exact hYf₁_0
    have hs0 : (pauseLaw cs₁ (expMeasure μ_s)) {0} = ENNReal.ofReal (Real.exp (-(cs₁ : ℝ))) := by
      rw [← hYs₁, Measure.map_apply hYs₁m (measurableSet_singleton 0)]; exact hYs₁_0
    rw [hf0, hs0, mul_comm (ENNReal.ofReal (Real.exp (-(cs₁ : ℝ))))]
  -- Expand `(pauseLaw a Ff ∗ pauseLaw b Fs) (Ioi u)` as double `tsum` over `(nf, ns)`!
  have hconv_pause : ∀ (af as_ : ℝ≥0),
      (pauseLaw af (expMeasure μ_f) ∗ pauseLaw as_ (expMeasure μ_s)) (Set.Ioi u)
        = ∑' nf : ℕ, ∑' ns : ℕ,
            poissonMeasure af {nf} * poissonMeasure as_ {ns}
              * (sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Set.Ioi u) := by
    intro af as_
    have : IsProbabilityMeasure (pauseLaw af (expMeasure μ_f)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have : IsProbabilityMeasure (pauseLaw as_ (expMeasure μ_s)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    rw [conv_Ioi_eq_lintegral]
    conv_lhs => unfold pauseLaw
    rw [lintegral_sum_measure]
    refine tsum_congr fun nf => ?_
    have := isProb_sumLaw (F := expMeasure μ_f) nf
    rw [lintegral_smul_measure, smul_eq_mul, ← conv_Ioi_eq_lintegral, Measure.conv_comm,
      conv_Ioi_eq_lintegral, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ns => ?_
    have := isProb_sumLaw (F := expMeasure μ_s) ns
    rw [lintegral_smul_measure, smul_eq_mul, ← conv_Ioi_eq_lintegral, Measure.conv_comm, mul_assoc]
  have hsum_eq : P {ω | u < Zf ω + Zs ω}
      = (pauseLaw Cf (expMeasure μ_f) ∗ pauseLaw Cs (expMeasure μ_s)) (Set.Ioi u) := by
    have hm : Measurable (fun ω => Zf ω + Zs ω) := hZfm.add hZsm
    change P ((fun ω => Zf ω + Zs ω) ⁻¹' Set.Ioi u) = _
    rw [← Measure.map_apply hm (measurableSet_Ioi (a := u)), hZsum_law]
  have hdiff_pair : ∀ nf ns : ℕ,
      poissonMeasure Cf {nf} * poissonMeasure Cs {ns}
        = ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns)))
          + ENNReal.ofReal (Real.exp (-(cf₁ : ℝ))) * ENNReal.ofReal (Real.exp (-(cs₁ : ℝ)))
              * (poissonMeasure cf₂ {nf} * poissonMeasure cs₂ {ns}) := fun nf ns => by
    simp only [poissonMeasure_singleton, hCf_val, hCs_val]
    have hcf1 : (cf₁ : ℝ) = lam_f * w_bin := Real.coe_toNNReal _ (mul_nonneg hlf hw.le)
    have hcf2 : (cf₂ : ℝ) = lam_f * s_lo := Real.coe_toNNReal _ (mul_nonneg hlf hslo)
    have hcs1 : (cs₁ : ℝ) = lam_s * w_bin := Real.coe_toNNReal _ (mul_nonneg hls hw.le)
    have hcs2 : (cs₂ : ℝ) = lam_s * s_lo := Real.coe_toNNReal _ (mul_nonneg hls hslo)
    have hMfr : Mf * r = lam_f * s_lo := by dsimp only [Mf, r]; field_simp [hshi.ne']
    have hMsr : Ms * r = lam_s * s_lo := by dsimp only [Ms, r]; field_simp [hshi.ne']
    have hexpf : Real.exp (-(cf₁ : ℝ)) * Real.exp (-(cf₂ : ℝ)) = Real.exp (-Mf) := by
      rw [← Real.exp_add, hcf1, hcf2]; congr 1; dsimp only [Mf, s_hi]; ring
    have hexps : Real.exp (-(cs₁ : ℝ)) * Real.exp (-(cs₂ : ℝ)) = Real.exp (-Ms) := by
      rw [← Real.exp_add, hcs1, hcs2]; congr 1; dsimp only [Ms, s_hi]; ring
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (hpwf_nn nf) (hpws_nn ns))
        (sub_nonneg.2 (pow_le_one₀ hr0 hr1))) (by positivity)]
    congr 1
    have hreal : pwf nf * pws ns * (1 - r ^ (nf + ns))
          + Real.exp (-(cf₁ : ℝ)) * Real.exp (-(cs₁ : ℝ))
              * ((Real.exp (-(cf₂ : ℝ)) * (cf₂ : ℝ) ^ nf / (nf.factorial : ℝ))
                * (Real.exp (-(cs₂ : ℝ)) * (cs₂ : ℝ) ^ ns / (ns.factorial : ℝ)))
        = (Real.exp (-Mf) * Mf ^ nf / (nf.factorial : ℝ))
            * (Real.exp (-Ms) * Ms ^ ns / (ns.factorial : ℝ)) := by
      have h1 : Real.exp (-(cf₁ : ℝ)) * Real.exp (-(cs₁ : ℝ))
            * ((Real.exp (-(cf₂ : ℝ)) * (cf₂ : ℝ) ^ nf / (nf.factorial : ℝ))
              * (Real.exp (-(cs₂ : ℝ)) * (cs₂ : ℝ) ^ ns / (ns.factorial : ℝ)))
          = (Real.exp (-(cf₁ : ℝ)) * Real.exp (-(cf₂ : ℝ)))
            * (Real.exp (-(cs₁ : ℝ)) * Real.exp (-(cs₂ : ℝ)))
            * ((cf₂ : ℝ) ^ nf / (nf.factorial : ℝ))
            * ((cs₂ : ℝ) ^ ns / (ns.factorial : ℝ)) := by ring
      rw [h1, hexpf, hexps, hcf2, hcs2, ← hMfr, ← hMsr, mul_pow, mul_pow, pow_add]
      dsimp only [pwf, pws, Mf, Ms]; ring
    exact hreal.symm
  have hP_eq : P {ω | 0 < Yf₁ ω + Ys₁ ω ∧ u < Zf ω + Zs ω}
      = ∑' nf : ℕ, ∑' ns : ℕ,
          ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns)))
            * (sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Set.Ioi u) := by
    have htot : (pauseLaw Cf (expMeasure μ_f) ∗ pauseLaw Cs (expMeasure μ_s)) (Set.Ioi u)
        = (∑' nf : ℕ, ∑' ns : ℕ,
            ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns)))
              * (sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Set.Ioi u))
          + ENNReal.ofReal (Real.exp (-(cf₁ : ℝ))) * ENNReal.ofReal (Real.exp (-(cs₁ : ℝ)))
              * (pauseLaw cf₂ (expMeasure μ_f) ∗ pauseLaw cs₂ (expMeasure μ_s)) (Set.Ioi u) := by
      rw [hconv_pause Cf Cs, hconv_pause cf₂ cs₂, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun nf => ?_
      rw [← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun ns => ?_
      rw [hdiff_pair nf ns, add_mul, mul_assoc, mul_assoc]
    rw [hsum_eq, hzero_eq] at hadd_eq
    have : IsProbabilityMeasure (pauseLaw cf₂ (expMeasure μ_f)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have : IsProbabilityMeasure (pauseLaw cs₂ (expMeasure μ_s)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ _⟩
    have hfin : ENNReal.ofReal (Real.exp (-(cf₁ : ℝ))) * ENNReal.ofReal (Real.exp (-(cs₁ : ℝ)))
        * (pauseLaw cf₂ (expMeasure μ_f) ∗ pauseLaw cs₂ (expMeasure μ_s)) (Set.Ioi u) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)
    exact (ENNReal.add_left_inj hfin).1 (by rw [hadd_eq, htot])
  -- Split double tsum into `(nf ≤ Nf, ns ≤ Ns)` head + `nf > Nf` tail + `ns > Ns` tail!
  have hsum1_f : ∑' nf : ℕ, ENNReal.ofReal (pwf nf) = 1 := by
    have h := hasSum_one_poissonMeasure Cf; simp only [hCf_val] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg hpwf_nn h.summable, h.tsum_eq, ENNReal.ofReal_one]
  have hsum1_s : ∑' ns : ℕ, ENNReal.ofReal (pws ns) = 1 := by
    have h := hasSum_one_poissonMeasure Cs; simp only [hCs_val] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg hpws_nn h.summable, h.tsum_eq, ENNReal.ofReal_one]
  have hSf_le : ∑ nf ∈ Finset.range (Nf + 1), pwf nf ≤ 1 := by
    have heq : ∑ nf ∈ Finset.range (Nf + 1), pwf nf
        = Real.exp (-Mf) * ∑ nf ∈ Finset.range (Nf + 1), Mf ^ nf / (nf.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun nf _ => by dsimp only [pwf]; ring
    rw [heq]
    calc Real.exp (-Mf) * ∑ nf ∈ Finset.range (Nf + 1), Mf ^ nf / (nf.factorial : ℝ)
        ≤ Real.exp (-Mf) * Real.exp Mf :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hlf hshi.le) _)
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hSs_le : ∑ ns ∈ Finset.range (Ns + 1), pws ns ≤ 1 := by
    have heq : ∑ ns ∈ Finset.range (Ns + 1), pws ns
        = Real.exp (-Ms) * ∑ ns ∈ Finset.range (Ns + 1), Ms ^ ns / (ns.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ns _ => by dsimp only [pws]; ring
    rw [heq]
    calc Real.exp (-Ms) * ∑ ns ∈ Finset.range (Ns + 1), Ms ^ ns / (ns.factorial : ℝ)
        ≤ Real.exp (-Ms) * Real.exp Ms :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hls hshi.le) _)
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have htail_f : ∑' i : ℕ, ENNReal.ofReal (pwf (i + (Nf + 1)))
      = ENNReal.ofReal (1 - ∑ nf ∈ Finset.range (Nf + 1), pwf nf) := by
    have hsp := (ennreal_tsum_split (fun n => ENNReal.ofReal (pwf n)) (Nf + 1)).symm.trans hsum1_f
    rw [← ENNReal.ofReal_sum_of_nonneg fun nf _ => hpwf_nn nf, add_comm] at hsp
    rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun nf _ => hpwf_nn nf), ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsp
  have htail_s : ∑' j : ℕ, ENNReal.ofReal (pws (j + (Ns + 1)))
      = ENNReal.ofReal (1 - ∑ ns ∈ Finset.range (Ns + 1), pws ns) := by
    have hsp := (ennreal_tsum_split (fun n => ENNReal.ofReal (pws n)) (Ns + 1)).symm.trans hsum1_s
    rw [← ENNReal.ofReal_sum_of_nonneg fun ns _ => hpws_nn ns, add_comm] at hsp
    rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun ns _ => hpws_nn ns), ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsp
  have hterm_le_pw : ∀ nf ns : ℕ,
      ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns)))
        * (sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Set.Ioi u)
      ≤ ENNReal.ofReal (pwf nf) * ENNReal.ofReal (pws ns) := fun nf ns => by
    have := isProb_sumLaw (F := expMeasure μ_f) nf
    have := isProb_sumLaw (F := expMeasure μ_s) ns
    calc _ ≤ ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns))) * 1 :=
            mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns))) := mul_one _
      _ ≤ ENNReal.ofReal (pwf nf * pws ns) :=
            ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (mul_nonneg (hpwf_nn nf) (hpws_nn ns))
              (by linarith [pow_nonneg hr0 (nf + ns)]))
      _ = ENNReal.ofReal (pwf nf) * ENNReal.ofReal (pws ns) := ENNReal.ofReal_mul (hpwf_nn nf)
  let Fterm : ℕ → ℕ → ℝ≥0∞ := fun nf ns =>
    ENNReal.ofReal (pwf nf * pws ns * (1 - r ^ (nf + ns)))
      * (sumLaw (expMeasure μ_f) nf ∗ sumLaw (expMeasure μ_s) ns) (Set.Ioi u)
  rw [hP_eq, ennreal_tsum_split (fun nf => ∑' ns, Fterm nf ns) (Nf + 1)]
  have htail_nf : ∑' i : ℕ, ∑' ns : ℕ, Fterm (i + (Nf + 1)) ns
      ≤ ENNReal.ofReal (1 - ∑ nf ∈ Finset.range (Nf + 1), pwf nf) := by
    calc ∑' i : ℕ, ∑' ns : ℕ, Fterm (i + (Nf + 1)) ns
        ≤ ∑' i : ℕ, ENNReal.ofReal (pwf (i + (Nf + 1))) :=
          tsum_le_tsum fun i => by
            calc ∑' ns : ℕ, Fterm (i + (Nf + 1)) ns
                ≤ ∑' ns : ℕ, ENNReal.ofReal (pwf (i + (Nf + 1))) * ENNReal.ofReal (pws ns) :=
                  tsum_le_tsum fun ns => hterm_le_pw (i + (Nf + 1)) ns
              _ = ENNReal.ofReal (pwf (i + (Nf + 1))) := by
                  rw [ENNReal.tsum_mul_left, hsum1_s, mul_one]
      _ = ENNReal.ofReal (1 - ∑ nf ∈ Finset.range (Nf + 1), pwf nf) := htail_f
  have hhead_split : ∑ nf ∈ Finset.range (Nf + 1), ∑' ns : ℕ, Fterm nf ns
      ≤ ENNReal.ofReal (∑ nf ∈ Finset.range (Nf + 1), ∑ ns ∈ Finset.range (Ns + 1),
          pwf nf * pws ns * (1 - r ^ (nf + ns)) * tl nf ns)
        + ENNReal.ofReal (1 - ∑ ns ∈ Finset.range (Ns + 1), pws ns) := by
    have hsp : ∀ nf ∈ Finset.range (Nf + 1),
        ∑' ns : ℕ, Fterm nf ns
          = (∑ ns ∈ Finset.range (Ns + 1), Fterm nf ns)
            + ∑' j : ℕ, Fterm nf (j + (Ns + 1)) := fun nf _ =>
      ennreal_tsum_split (Fterm nf) (Ns + 1)
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [ENNReal.ofReal_sum_of_nonneg (fun nf _ => Finset.sum_nonneg fun ns _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hpwf_nn nf) (hpws_nn ns))
          (sub_nonneg.2 (pow_le_one₀ hr0 hr1))) (htl_nn nf ns))]
      refine Finset.sum_le_sum fun nf _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun ns _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hpwf_nn nf) (hpws_nn ns))
          (sub_nonneg.2 (pow_le_one₀ hr0 hr1))) (htl_nn nf ns))]
      refine Finset.sum_le_sum fun ns _ => ?_
      dsimp only [Fterm]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hpwf_nn nf) (hpws_nn ns))
        (sub_nonneg.2 (pow_le_one₀ hr0 hr1)))]
      exact mul_le_mul_right (measure_sum_erlang_Ioi_le hμs hμlt hu nf ns) _
    · calc ∑ nf ∈ Finset.range (Nf + 1), ∑' j : ℕ, Fterm nf (j + (Ns + 1))
          ≤ ∑ nf ∈ Finset.range (Nf + 1), ∑' j : ℕ,
              ENNReal.ofReal (pwf nf) * ENNReal.ofReal (pws (j + (Ns + 1))) :=
            Finset.sum_le_sum fun nf _ => tsum_le_tsum fun j => hterm_le_pw nf (j + (Ns + 1))
        _ = (∑ nf ∈ Finset.range (Nf + 1), ENNReal.ofReal (pwf nf))
              * ∑' j : ℕ, ENNReal.ofReal (pws (j + (Ns + 1))) := by
            simp_rw [ENNReal.tsum_mul_left, ← Finset.sum_mul]
        _ ≤ 1 * ENNReal.ofReal (1 - ∑ ns ∈ Finset.range (Ns + 1), pws ns) := by
            rw [htail_s, ← ENNReal.ofReal_sum_of_nonneg fun nf _ => hpwf_nn nf]
            exact mul_le_mul_left (ENNReal.ofReal_le_one.2 hSf_le) _
        _ = ENNReal.ofReal (1 - ∑ ns ∈ Finset.range (Ns + 1), pws ns) := one_mul _
  have h1 := add_le_add hhead_split htail_nf
  have hnn_head : 0 ≤ ∑ nf ∈ Finset.range (Nf + 1), ∑ ns ∈ Finset.range (Ns + 1),
      pwf nf * pws ns * (1 - r ^ (nf + ns)) * tl nf ns :=
    Finset.sum_nonneg fun nf _ => Finset.sum_nonneg fun ns _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hpwf_nn nf) (hpws_nn ns))
        (sub_nonneg.2 (pow_le_one₀ hr0 hr1))) (htl_nn nf ns)
  refine h1.trans ?_
  rw [add_right_comm, ← ENNReal.ofReal_add hnn_head (sub_nonneg.2 hSf_le),
    ← ENNReal.ofReal_add (add_nonneg hnn_head (sub_nonneg.2 hSf_le)) (sub_nonneg.2 hSs_le)]

end CrossingZeroAndLastZero

/-! ## Section 2 — Ungated Lyapunov Contraction & Sequential Geometric MGF -/

section LyapunovAndGeom

/-- **3-line exact potential implication (`remAct_pos_imp_activeCellDur_eq`):**
for `p ≥ 1`, `Δ > 0`, `0 < actPot X Δ p u` implies `activeCellDur X Δ p u = Δ`
(so `P_n > 0` on an episode-clean tick is impossible!). -/
theorem remAct_pos_imp_activeCellDur_eq {X : Time → ℝ} {Δ : ℝ} {p : ℕ} {u : Time}
    (hp : 1 ≤ p) (hpot : 0 < actPot X Δ p u) :
    activeCellDur X Δ p u = Δ := by
  have hact : ∃ r < p, actCellPred X Δ (u - (r : ℝ) * Δ) := by
    by_cases hrem : 0 < remAct X Δ p u
    · obtain ⟨r, hr, hcase⟩ := (remAct_pos_iff X Δ p u).1 hrem
      exact ⟨r, hr, hcase.imp id And.right⟩
    · have hrem0 : remAct X Δ p u = 0 := Nat.eq_zero_of_not_pos hrem
      unfold actPot at hpot; rw [hrem0, Nat.cast_zero, zero_mul, add_zero] at hpot
      exact ⟨0, hp, Or.inl (by simpa using hpot)⟩
  unfold activeCellDur; rw [ite_eq_left hact]

/-- **Exact exponential MGF of padded compound-Poisson cell increments (`lintegral_pauseLaw_exp_padded_le`):**
for `c : ℝ≥0`, `0 < μ`, `0 ≤ α < μ`, `0 ≤ pad`:
`∫⁻ y, ofReal (exp (α * (if 0 < y then y + pad else 0))) ∂(pauseLaw c (expMeasure μ))`
`≤ ofReal (exp (-c) + exp (α * pad) * (exp (c * (μ / (μ - α) - 1)) - exp (-c)))`. -/
theorem lintegral_pauseLaw_exp_padded_le {c : ℝ≥0} {μ α pad : ℝ}
    (hμ : 0 < μ) (hα0 : 0 ≤ α) (hαlt : α < μ) (hpad : 0 ≤ pad) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (α * (if 0 < y then y + pad else 0)))
        ∂(pauseLaw c (expMeasure μ))
      ≤ ENNReal.ofReal (Real.exp (-(c : ℝ))
          + Real.exp (α * pad) * (Real.exp ((c : ℝ) * (μ / (μ - α) - 1)) - Real.exp (-(c : ℝ)))) := by
  have := isProbabilityMeasure_expMeasure hμ
  rcases hα0.eq_or_lt with rfl | hαpos
  · have : IsProbabilityMeasure (pauseLaw c (expMeasure μ)) :=
      ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c (expMeasure μ)⟩
    simp [div_self hμ.ne']
  have hsub : SubExpLaw (expMeasure μ) α (μ / (μ - α)) := expMeasure_subExp hμ hαpos hαlt
  have hIio : expMeasure μ (Set.Iio 0) = 0 := by
    have h1 : expMeasure μ (Set.Iic 0) = 0 := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
      change ∫⁻ y in Set.Iic 0, exponentialPDF μ y = 0
      rw [lintegral_exponentialPDF_eq_antiDeriv hμ 0]; simp
    exact measure_mono_null Set.Iio_subset_Iic_self h1
  let f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (α * (if 0 < y then y + pad else 0)))
  have hfm : Measurable f :=
    ((measurable_const.mul (Measurable.ite measurableSet_Ioi
      (measurable_id.add measurable_const) measurable_const)).exp).ennreal_ofReal
  unfold pauseLaw
  rw [lintegral_sum_measure]
  set r := μ / (μ - α)
  have hr_ge1 : 1 ≤ r := (one_le_div (sub_pos.2 hαlt)).2 (by linarith)
  have hterm : ∀ n : ℕ,
      ∫⁻ y, f y ∂(poissonMeasure c {n} • sumLaw (expMeasure μ) n)
        ≤ ENNReal.ofReal ((Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / (n.factorial : ℝ))
            * (if n = 0 then 1 else Real.exp (α * pad) * r ^ n)) := fun n => by
    rw [lintegral_smul_measure, smul_eq_mul, poissonMeasure_singleton]
    have hpw_nn : 0 ≤ Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / (n.factorial : ℝ) := by positivity
    rw [ENNReal.ofReal_mul hpw_nn]
    refine mul_le_mul_right ?_ _
    cases n with
    | zero =>
      simp only [sumLaw, ↓reduceIte, lintegral_dirac' _ hfm, f]
      simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hae_nn : ∀ᵐ y ∂(sumLaw (expMeasure μ) (m + 1)), 0 ≤ y := by
        rw [ae_iff]
        have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext y; simp
        rw [hset]; exact sumLaw_Iio_zero hIio (m + 1)
      have hpt : ∀ᵐ y ∂(sumLaw (expMeasure μ) (m + 1)),
          f y ≤ ENNReal.ofReal (Real.exp (α * pad)) * ENNReal.ofReal (Real.exp (α * y)) :=
        hae_nn.mono fun y hy0 => by
          dsimp only [f]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          split_ifs with hy
          · ring_nf; exact le_rfl
          · nlinarith [mul_nonneg hαpos.le hpad, mul_nonneg hαpos.le hy0]
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right (sumLaw_lintegral_exp_le hsub (m + 1)) _
  refine (tsum_le_tsum hterm).trans ?_
  have hsplit := ennreal_tsum_split (fun n => ENNReal.ofReal
      ((Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / (n.factorial : ℝ))
        * (if n = 0 then 1 else Real.exp (α * pad) * r ^ n))) 1
  rw [hsplit, Finset.sum_range_one]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte,
    Nat.succ_ne_zero]
  have htail : ∑' i : ℕ, ENNReal.ofReal ((Real.exp (-(c : ℝ)) * (c : ℝ) ^ (i + 1)
          / ((i + 1).factorial : ℝ)) * (Real.exp (α * pad) * r ^ (i + 1)))
      = ENNReal.ofReal (Real.exp (α * pad)
          * (Real.exp ((c : ℝ) * (r - 1)) - Real.exp (-(c : ℝ)))) := by
    have hcr_nn : 0 ≤ (c : ℝ) * r := mul_nonneg c.coe_nonneg (zero_le_one.trans hr_ge1)
    let g : ℕ → ℝ := fun n => Real.exp (-(c : ℝ)) * ((c : ℝ) * r) ^ n / (n.factorial : ℝ)
    have hg_nn : ∀ n, 0 ≤ g n := fun n => by dsimp only [g]; positivity
    have hg_sum : HasSum g (Real.exp ((c : ℝ) * (r - 1))) := by
      let cr : ℝ≥0 := ((c : ℝ) * r).toNNReal
      have hcr_val : (cr : ℝ) = (c : ℝ) * r := Real.coe_toNNReal _ hcr_nn
      have h1 := (hasSum_one_poissonMeasure cr).mul_left (Real.exp ((c : ℝ) * (r - 1)))
      have heq_f : (fun n : ℕ => Real.exp ((c : ℝ) * (r - 1))
            * (Real.exp (-(cr : ℝ)) * (cr : ℝ) ^ n / (n.factorial : ℝ))) = g := by
        funext n; dsimp only [g]; rw [hcr_val]
        have he : Real.exp ((c : ℝ) * (r - 1)) * Real.exp (-((c : ℝ) * r))
            = Real.exp (-(c : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp ((c : ℝ) * (r - 1))
              * (Real.exp (-((c : ℝ) * r)) * ((c : ℝ) * r) ^ n / (n.factorial : ℝ))
            = (Real.exp ((c : ℝ) * (r - 1)) * Real.exp (-((c : ℝ) * r)))
                * ((c : ℝ) * r) ^ n / (n.factorial : ℝ) := by ring
          _ = Real.exp (-(c : ℝ)) * ((c : ℝ) * r) ^ n / (n.factorial : ℝ) := by rw [he]
      rw [heq_f, mul_one] at h1
      exact h1
    have hrew : (fun i : ℕ => ENNReal.ofReal ((Real.exp (-(c : ℝ)) * (c : ℝ) ^ (i + 1)
          / ((i + 1).factorial : ℝ)) * (Real.exp (α * pad) * r ^ (i + 1))))
        = fun i : ℕ => ENNReal.ofReal (Real.exp (α * pad)) * ENNReal.ofReal (g (i + 1)) := by
      funext i
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; dsimp only [g]; rw [mul_pow]; ring
    rw [hrew, ENNReal.tsum_mul_left]
    have htsum_g : ∑' n : ℕ, ENNReal.ofReal (g n) = ENNReal.ofReal (Real.exp ((c : ℝ) * (r - 1))) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum.summable, hg_sum.tsum_eq]
    have hg_split := ennreal_tsum_split (fun n => ENNReal.ofReal (g n)) 1
    rw [Finset.sum_range_one] at hg_split
    have hg0 : g 0 = Real.exp (-(c : ℝ)) := by simp [g]
    rw [hg0] at hg_split
    have hgtail_eq : ∑' i : ℕ, ENNReal.ofReal (g (i + 1))
        = ENNReal.ofReal (Real.exp ((c : ℝ) * (r - 1)) - Real.exp (-(c : ℝ))) := by
      have hsum_eq : ENNReal.ofReal (Real.exp (-(c : ℝ))) + ∑' i : ℕ, ENNReal.ofReal (g (i + 1))
          = ENNReal.ofReal (Real.exp ((c : ℝ) * (r - 1))) := hg_split.symm.trans htsum_g
      rw [add_comm] at hsum_eq
      rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum_eq
    rw [hgtail_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [htail, ← ENNReal.ofReal_add (Real.exp_pos _).le]
  refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith [c.coe_nonneg]

/-- **Finite-horizon ungated Lyapunov contraction recursion (`lyapunov_exp_rec_le`):**
if `Φ 0 = 0` and `∀ n < N, Φ (n + 1) ≤ r * Φ n + A` (`0 ≤ r < 1`, `0 ≤ A`),
then `Φ N ≤ A / (1 - r)`! -/
theorem lyapunov_exp_rec_le {Φ : ℕ → ℝ} {r A : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A)
    (h0 : Φ 0 = 0) : ∀ {N : ℕ}, (∀ n < N, Φ (n + 1) ≤ r * Φ n + A) → Φ N ≤ A / (1 - r)
  | 0, _ => by rw [h0]; exact div_nonneg hA (sub_pos.2 hr1).le
  | N + 1, hstep => by
    have ih := lyapunov_exp_rec_le hr0 hr1 hA h0 (N := N)
      (fun n hn => hstep n (Nat.lt_succ_of_lt hn))
    have hN := hstep N (Nat.lt_succ_self N)
    have h1r : 0 < 1 - r := sub_pos.2 hr1
    have hmul : r * Φ N + A ≤ r * (A / (1 - r)) + A :=
      add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl
    have heq : r * (A / (1 - r)) + A = A / (1 - r) := by field_simp [h1r.ne']; ring
    linarith

/-- **Disjoint-partition ungated Lyapunov 1-step combination (`lyapunov_step_disjoint_le`):**
if `Ω = E₀ ⊔ E₁ ⊔ E₂`, `E[f₁ · 1_{E₀}] ≤ A₀ · P(E₀)`, `E[f₁ · 1_{E₁}] ≤ c · E[f₀ · 1_{E₁}] + A₀ · P(E₁)`,
and `E[f₁ · 1_{E₂}] ≤ r · E[f₀ · 1_{E₂}]`, then `E[f₁] ≤ max r c · E[f₀] + A₀`
(using `P(E₀) + P(E₁) ≤ 1`, ZERO extra cost to `A₀`!). -/
theorem lyapunov_step_disjoint_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₀ E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj01 : Disjoint E₀ E₁) (hdisj02 : Disjoint E₀ E₂) (hdisj12 : Disjoint E₁ E₂)
    (hcov : E₀ ∪ E₁ ∪ E₂ = Set.univ)
    {f₀ f₁ : Ω → ℝ≥0∞} {r c A₀ : ℝ}
    (h0 : ∫⁻ ω in E₀, f₁ ω ∂P ≤ ENNReal.ofReal A₀ * P E₀)
    (h1 : ∫⁻ ω in E₁, f₁ ω ∂P ≤ ENNReal.ofReal c * (∫⁻ ω in E₁, f₀ ω ∂P) + ENNReal.ofReal A₀ * P E₁)
    (h2 : ∫⁻ ω in E₂, f₁ ω ∂P ≤ ENNReal.ofReal r * (∫⁻ ω in E₂, f₀ ω ∂P)) :
    ∫⁻ ω, f₁ ω ∂P ≤ ENNReal.ofReal (max r c) * (∫⁻ ω, f₀ ω ∂P) + ENNReal.ofReal A₀ := by
  have hdisj01_2 : Disjoint (E₀ ∪ E₁) E₂ := Disjoint.union_left hdisj02 hdisj12
  have hsplit1 : ∫⁻ ω, f₁ ω ∂P
      = (∫⁻ ω in E₀, f₁ ω ∂P) + (∫⁻ ω in E₁, f₁ ω ∂P) + ∫⁻ ω in E₂, f₁ ω ∂P := by
    rw [← lintegral_union hE₁ hdisj01, ← lintegral_union hE₂ hdisj01_2, hcov, Measure.restrict_univ]
  have hsplit0 : (∫⁻ ω in E₁, f₀ ω ∂P) + (∫⁻ ω in E₂, f₀ ω ∂P) ≤ ∫⁻ ω, f₀ ω ∂P := by
    rw [← lintegral_union hE₂ hdisj12]
    exact setLIntegral_le_lintegral (E₁ ∪ E₂) f₀
  have hP01 : P E₀ + P E₁ ≤ 1 := by
    rw [← measure_union hdisj01 hE₁]; exact prob_le_one
  set rm := max r c
  have hrm_r : ENNReal.ofReal r ≤ ENNReal.ofReal rm := ENNReal.ofReal_le_ofReal (le_max_left r c)
  have hrm_c : ENNReal.ofReal c ≤ ENNReal.ofReal rm := ENNReal.ofReal_le_ofReal (le_max_right r c)
  calc ∫⁻ ω, f₁ ω ∂P
      = (∫⁻ ω in E₀, f₁ ω ∂P) + (∫⁻ ω in E₁, f₁ ω ∂P) + ∫⁻ ω in E₂, f₁ ω ∂P := hsplit1
    _ ≤ ENNReal.ofReal A₀ * P E₀
        + (ENNReal.ofReal c * (∫⁻ ω in E₁, f₀ ω ∂P) + ENNReal.ofReal A₀ * P E₁)
        + ENNReal.ofReal r * (∫⁻ ω in E₂, f₀ ω ∂P) :=
        add_le_add (add_le_add h0 h1) h2
    _ ≤ ENNReal.ofReal A₀ * P E₀
        + (ENNReal.ofReal rm * (∫⁻ ω in E₁, f₀ ω ∂P) + ENNReal.ofReal A₀ * P E₁)
        + ENNReal.ofReal rm * (∫⁻ ω in E₂, f₀ ω ∂P) :=
        add_le_add (add_le_add le_rfl (add_le_add (mul_le_mul_left hrm_c _) le_rfl))
          (mul_le_mul_left hrm_r _)
    _ = ENNReal.ofReal rm * ((∫⁻ ω in E₁, f₀ ω ∂P) + (∫⁻ ω in E₂, f₀ ω ∂P))
        + ENNReal.ofReal A₀ * (P E₀ + P E₁) := by ring
    _ ≤ ENNReal.ofReal rm * (∫⁻ ω, f₀ ω ∂P) + ENNReal.ofReal A₀ * 1 :=
        add_le_add (mul_le_mul_right hsplit0 _) (mul_le_mul_right hP01 _)
    _ = ENNReal.ofReal rm * (∫⁻ ω, f₀ ω ∂P) + ENNReal.ofReal A₀ := by rw [mul_one]

/-- **Sequential `ChosenMessage` Geometric MGF (`measure_geomChain_mgf_le`):**
for any measurable `C : Ω → ℕ` with `∀ ω, C ω ≤ N` and `∀ k ≤ N, P {ω | k ≤ C ω} ≤ ofReal (p ^ k)`,
and `0 ≤ p`, `0 ≤ θ`, `0 ≤ a` with `p * exp (θ * a) < 1`:
`∫⁻ ω, ofReal (exp (θ * a * C ω)) ∂P ≤ ofReal ((1 - p) / (1 - p * exp (θ * a)))`! -/
theorem measure_geomChain_mgf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → ℕ} (hCm : Measurable C) {N : ℕ} (hC_le : ∀ ω, C ω ≤ N)
    {p θ a : ℝ} (hp0 : 0 ≤ p) (hθ0 : 0 ≤ θ) (ha0 : 0 ≤ a)
    (hlt1 : p * Real.exp (θ * a) < 1)
    (hchain : ∀ k ≤ N, P {ω | k ≤ C ω} ≤ ENNReal.ofReal (p ^ k)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * a * (C ω : ℝ))) ∂P
      ≤ ENNReal.ofReal ((1 - p) / (1 - p * Real.exp (θ * a))) := by
  have hθa_nn : 0 ≤ θ * a := mul_nonneg hθ0 ha0
  let d : ℕ → ℝ := fun k => Real.exp (θ * a * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * a * (k : ℝ))
  have hd_nn : ∀ k, 0 ≤ d k := fun k => sub_nonneg.2 (Real.exp_le_exp.2 (by
    push_cast; nlinarith))
  have htel : ∀ ω, ENNReal.ofReal (Real.exp (θ * a * (C ω : ℝ)))
      = 1 + ∑ k ∈ Finset.range N,
          ({ω' : Ω | k + 1 ≤ C ω'}.indicator (fun _ => ENNReal.ofReal (d k))) ω := fun ω => by
    have hsum_real : Real.exp (θ * a * (C ω : ℝ))
        = 1 + ∑ k ∈ Finset.range N, if k + 1 ≤ C ω then d k else 0 := by
      have hfilt : (∑ k ∈ Finset.range N, if k + 1 ≤ C ω then d k else 0)
          = ∑ k ∈ Finset.range (C ω), d k := by
        rw [← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, h⟩ => by omega, fun h => ⟨lt_of_lt_of_le h (hC_le ω), h⟩⟩
      rw [hfilt]
      have hsub := Finset.sum_range_sub (fun k : ℕ => Real.exp (θ * a * (k : ℝ))) (C ω)
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at hsub
      dsimp only [d]; linarith
    rw [hsum_real, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => by
        split_ifs; exact hd_nn k; exact le_rfl), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs; exact hd_nn k; exact le_rfl)]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k + 1 ≤ C ω
    · simp only [Set.indicator, Set.mem_ofPred_eq, hk, ↓reduceIte]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hk, ↓reduceIte, ENNReal.ofReal_zero]
  simp_rw [htel]
  have hm_ind : ∀ k ∈ Finset.range N,
      Measurable ({ω' : Ω | k + 1 ≤ C ω'}.indicator (fun _ => ENNReal.ofReal (d k))) := fun k _ =>
    measurable_const.indicator (hCm (measurableSet_Ici (a := k + 1)))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_finset_sum_m _ _ _ hm_ind]
  have hstep : ∀ k ∈ Finset.range N,
      ∫⁻ ω, ({ω' : Ω | k + 1 ≤ C ω'}.indicator (fun _ => ENNReal.ofReal (d k))) ω ∂P
        ≤ ENNReal.ofReal (p ^ (k + 1) * d k) := fun k hk => by
    have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
    have hset : {ω' : Ω | k + 1 ≤ C ω'} = C ⁻¹' Set.Ici (k + 1) := rfl
    rw [hset, lintegral_indicator_const (hCm (measurableSet_Ici (a := k + 1))),
      ENNReal.ofReal_mul (pow_nonneg hp0 _), mul_comm (ENNReal.ofReal (d k))]
    exact mul_le_mul_left (hchain (k + 1) hkN) _
  refine (add_le_add le_rfl (Finset.sum_le_sum hstep)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hp0 _) (hd_nn k)),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hp0 _) (hd_nn k))]
  refine ENNReal.ofReal_le_ofReal ?_
  set q := p * Real.exp (θ * a)
  have hq0 : 0 ≤ q := mul_nonneg hp0 (Real.exp_pos _).le
  have h1q : 0 < 1 - q := sub_pos.2 hlt1
  have hsum_geom : ∑ k ∈ Finset.range N, p ^ (k + 1) * d k
      = p * (Real.exp (θ * a) - 1) * ∑ k ∈ Finset.range N, q ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [d, q]
    have he1 : Real.exp (θ * a * ((k + 1 : ℕ) : ℝ))
        = Real.exp (θ * a * (k : ℝ)) * Real.exp (θ * a) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have he2 : Real.exp (θ * a * (k : ℝ)) = Real.exp (θ * a) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [he1, he2, mul_pow]; ring
  have hgeom_le : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt hlt1)]
    have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
    have heq : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
      have hne : 1 - q ≠ 0 := h1q.ne'
      have hne' : q - 1 ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) h1q.le
  rw [hsum_geom]
  have hpe_nn : 0 ≤ p * (Real.exp (θ * a) - 1) :=
    mul_nonneg hp0 (sub_nonneg.2 (Real.one_le_exp hθa_nn))
  have hstep1 : 1 + p * (Real.exp (θ * a) - 1) * ∑ k ∈ Finset.range N, q ^ k
      ≤ 1 + p * (Real.exp (θ * a) - 1) * (1 / (1 - q)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom_le hpe_nn)
  have hident : 1 + p * (Real.exp (θ * a) - 1) * (1 / (1 - q))
      = (1 - p) / (1 - q) := by
    dsimp only [q] at h1q ⊢
    field_simp [h1q.ne']; ring
  linarith

/-- **Independent sum Chernoff tail bound (`measure_add_gt_mgf_le`):**
used for the truncation tail of `lastZero_dichotomy` (`e + s M < backlogM X (u₀ - s M) + (X u₀ - X (u₀ - s M))`). -/
theorem measure_add_gt_mgf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Y : Ω → ℝ} (hBm : Measurable B) (hYm : Measurable Y) (hind : IndepFun B Y P)
    {α u M_B M_Y : ℝ} (hα : 0 < α) (hMB : 0 ≤ M_B)
    (hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * B ω)) ∂P ≤ ENNReal.ofReal M_B)
    (hY : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * Y ω)) ∂P ≤ ENNReal.ofReal M_Y) :
    P {ω | u < B ω + Y ω} ≤ ENNReal.ofReal (Real.exp (-α * u) * M_B * M_Y) := by
  have hsub : {ω | u < B ω + Y ω}
      ⊆ {ω | ENNReal.ofReal (Real.exp (α * u))
          ≤ ENNReal.ofReal (Real.exp (α * (B ω + Y ω)))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      have hlt : u < B ω + Y ω := hω
      nlinarith))
  have hm_sum : Measurable (fun ω => ENNReal.ofReal (Real.exp (α * (B ω + Y ω)))) :=
    (((measurable_const (a := α)).mul (hBm.add hYm)).exp).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hm_sum.aemeasurable
    (ENNReal.ofReal (Real.exp (α * u)))
  have hfact : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (B ω + Y ω))) ∂P
      = (∫⁻ ω, ENNReal.ofReal (Real.exp (α * B ω)) ∂P)
        * (∫⁻ ω, ENNReal.ofReal (Real.exp (α * Y ω)) ∂P) := by
    have hrew : (fun ω => ENNReal.ofReal (Real.exp (α * (B ω + Y ω))))
        = fun ω => ENNReal.ofReal (Real.exp (α * B ω))
            * ENNReal.ofReal (Real.exp (α * Y ω)) := by
      funext ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [hrew]
    have h1 : IndepFun (fun ω => ENNReal.ofReal (Real.exp (α * B ω)))
        (fun ω => ENNReal.ofReal (Real.exp (α * Y ω))) P :=
      hind.comp (((measurable_const (a := α)).mul measurable_id).exp.ennreal_ofReal)
        (((measurable_const (a := α)).mul measurable_id).exp.ennreal_ofReal)
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((((measurable_const (a := α)).mul hBm).exp).ennreal_ofReal)
      ((((measurable_const (a := α)).mul hYm).exp).ennreal_ofReal) h1
  have hmul : ENNReal.ofReal (Real.exp (α * u)) * P {ω | u < B ω + Y ω}
      ≤ ENNReal.ofReal M_B * ENNReal.ofReal M_Y :=
    calc ENNReal.ofReal (Real.exp (α * u)) * P {ω | u < B ω + Y ω}
        ≤ ENNReal.ofReal (Real.exp (α * u))
            * P {ω | ENNReal.ofReal (Real.exp (α * u))
                ≤ ENNReal.ofReal (Real.exp (α * (B ω + Y ω)))} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (B ω + Y ω))) ∂P := hmarkov
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (α * B ω)) ∂P)
            * (∫⁻ ω, ENNReal.ofReal (Real.exp (α * Y ω)) ∂P) := hfact
      _ ≤ ENNReal.ofReal M_B * ENNReal.ofReal M_Y := mul_le_mul' hB hY
  have hinv : ENNReal.ofReal (Real.exp (-α * u)) * ENNReal.ofReal (Real.exp (α * u)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : -α * u + α * u = 0 := by ring
    rw [this, Real.exp_zero, ENNReal.ofReal_one]
  calc P {ω | u < B ω + Y ω}
      = ENNReal.ofReal (Real.exp (-α * u))
          * (ENNReal.ofReal (Real.exp (α * u)) * P {ω | u < B ω + Y ω}) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-α * u)) * (ENNReal.ofReal M_B * ENNReal.ofReal M_Y) :=
        mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp (-α * u) * M_B * M_Y) := by
        rw [← ENNReal.ofReal_mul hMB, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end LyapunovAndGeom

end Unisono.Solutions.Adaptive
