/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainBeta

/-!
# Active-Cell Grouped Multi-Episode Drain

Two self-contained probabilistic tools used by the Wi-Fi ARQ drain analysis:

1. **Zero-jump active-cell counting (`activeCellDur`,
   `card_shifted_spaced_active_le_activeCellDur`)**:
   defining `actCellPred X Δ u := 0 < backlogM X u ∨ 0 < X (u + Δ) - X u` removes the extra
   jump term from `card_spaced_active_le_flush` while supporting arbitrary shift `s_shift * δ`
   between the active time `t i` and the spaced grid point `u_pt i`, with exact telescoping against
   `paddedIncK X Δ (p + 1)`.
2. **Grouped-sum compound-Poisson MGF & free-`β` active-cell drain
   (`lintegral_exp_paddedIncK_sum_le`, `measure_freeBeta_grouped_activeCell_drain_le`)**:
   groups independent `EpisodeProcess`es `X a` via `grp : Fin m → Fin G` into summed processes
   `Xsum g = ∑_{grp a = g} X a`, keeping the exact same `∑ lam a * (C * M a - 1)` MGF exponent
   while collapsing deterministic boundary padding to one copy per group.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Active-Cell Duration, Potential Telescoping, and Shifted Counting -/

section ActiveCell

/-- Cell-activity predicate: either the backlog at `u` is positive or a jump occurs in `(u, u + Δ]`.
-/
def actCellPred (X : Time → ℝ) (Δ : ℝ) (u : Time) : Prop :=
  0 < backlogM X u ∨ 0 < X (u + Δ) - X u

open Classical in
/-- Active-cell duration with lookback `p : ℕ`: `0` when `p = 0`; otherwise `Δ` if `actCellPred`
holds at `u - r * Δ` for some `r < p`, else `0`. -/
def activeCellDur (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℝ :=
  if ∃ r < p, actCellPred X Δ (u - (r : ℝ) * Δ) then Δ else 0

open Classical in
/-- Remaining active-cell lookback at `u`: excludes the `r = 0` jump clause so that
`remAct X Δ p u ≤ p - 1` whenever `backlogM X u = 0`, matching `remFlush` boundary padding. -/
def remAct (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℕ :=
  ((Finset.range p).filter fun r : ℕ =>
    0 < backlogM X (u - (r : ℝ) * Δ)
      ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ))).sup (fun r => p - r)

/-- Active-cell potential: `backlogM X u + (remAct X Δ p u : ℝ) * Δ`. -/
def actPot (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℝ :=
  backlogM X u + (remAct X Δ p u : ℝ) * Δ

open Classical in
theorem remAct_le (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) :
    remAct X Δ p u ≤ p :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

open Classical in
theorem remAct_pos_iff (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) :
    0 < remAct X Δ p u ↔
      ∃ r < p, 0 < backlogM X (u - (r : ℝ) * Δ)
        ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ)) := by
  unfold remAct
  constructor
  · intro hpos
    by_contra hnone
    have hempty : ((Finset.range p).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)
          ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ))) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r hr hb => hnone ⟨r, Finset.mem_range.1 hr, hb⟩
    rw [hempty, Finset.sup_empty] at hpos; simp at hpos
  · rintro ⟨r, hr, hb⟩
    have hmem : r ∈ (Finset.range p).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)
          ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ)) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hb⟩
    have hle := Finset.le_sup (f := fun r => p - r) hmem
    omega

open Classical in
theorem remAct_eq_self_of_pos {X : Time → ℝ} {Δ : ℝ} {p : ℕ} {u : Time} (hp : 1 ≤ p)
    (hb : 0 < backlogM X u) : remAct X Δ p u = p := by
  refine le_antisymm (remAct_le X Δ p u) ?_
  have hmem : 0 ∈ (Finset.range p).filter fun r : ℕ =>
      0 < backlogM X (u - (r : ℝ) * Δ)
        ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ)) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Or.inl (by simpa using hb)⟩
  simpa [remAct] using Finset.le_sup (f := fun r => p - r) hmem

open Classical in
theorem remAct_le_pred_of_not_pos {X : Time → ℝ} {Δ : ℝ} {p : ℕ} {u : Time}
    (hb : ¬ 0 < backlogM X u) : remAct X Δ p u ≤ p - 1 := by
  unfold remAct
  refine Finset.sup_le fun r hr => ?_
  have hrp := (Finset.mem_filter.1 hr).2
  have hr0 : r ≠ 0 := fun h0 => by
    subst h0
    simp only [Nat.cast_zero, zero_mul, sub_zero, lt_irrefl, false_and, or_false] at hrp
    exact hb hrp
  omega

open Classical in
theorem remAct_step_of_zero {X : Time → ℝ} {Δ : ℝ} {p : ℕ} {u : Time}
    (hdx : ¬ 0 < X (u + Δ) - X u) (hb : ¬ 0 < backlogM X (u + Δ)) :
    remAct X Δ p (u + Δ) ≤ remAct X Δ p u - 1 := by
  unfold remAct
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨hrp, hbr⟩ := Finset.mem_filter.1 hr
  have hrp' := Finset.mem_range.1 hrp
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.cast_zero, zero_mul, sub_zero, lt_irrefl, false_and, or_false] at hbr
    exact absurd hbr hb
  · have harg : u + Δ - (r : ℝ) * Δ = u - ((r - 1 : ℕ) : ℝ) * Δ := by
      rw [Nat.cast_sub hrpos, Nat.cast_one]; ring
    rw [harg] at hbr
    have hmem : r - 1 ∈ (Finset.range p).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)
          ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ)) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      rcases hbr with hb1 | ⟨_, hdx1⟩
      · exact Or.inl hb1
      · rcases Nat.eq_zero_or_pos (r - 1) with hr1 | hr1
        · rw [hr1, Nat.cast_zero, zero_mul, sub_zero] at hdx1
          exact absurd hdx1 hdx
        · exact Or.inr ⟨hr1, hdx1⟩
    have hle := Finset.le_sup (f := fun r => p - r) hmem
    omega

open Classical in
/-- One-step telescoping for `activeCellDur` and `actPot` against `paddedIncK X Δ (p + 1)`. -/
theorem activeCellDur_step_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {Δ : ℝ} (hΔ : 0 < Δ) (p : ℕ) (u : Time) :
    activeCellDur X Δ p u + actPot X Δ p (u + Δ)
      ≤ actPot X Δ p u + paddedIncK X Δ (p + 1) u := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · unfold activeCellDur actPot paddedIncK remAct
    simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte, zero_add, Finset.range_zero,
      Finset.filter_empty, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero, zero_mul, add_zero]
    have hrec := backlogM_add_le hmono hright u hΔ.le
    have hb0 := backlogM_nonneg hright u
    have hmax : max 0 (backlogM X u - Δ) ≤ backlogM X u := max_le hb0 (by linarith)
    have hite : 0 ≤ if 0 < X (u + Δ) - X u then ((1 : ℕ) : ℝ) * Δ else 0 := by
      split_ifs <;> positivity
    linarith
  · have hb0 : 0 ≤ backlogM X u := backlogM_nonneg hright u
    have hb1 : 0 ≤ backlogM X (u + Δ) := backlogM_nonneg hright (u + Δ)
    have hdx_nn : 0 ≤ X (u + Δ) - X u := sub_nonneg.2 (hmono (by linarith))
    have hrec := backlogM_add_le hmono hright u hΔ.le
    unfold activeCellDur actPot paddedIncK
    by_cases hdx : 0 < X (u + Δ) - X u
    · rw [ite_eq_left hdx]
      have hact_le : (if ∃ r < p, actCellPred X Δ (u - (r : ℝ) * Δ) then Δ else 0) ≤ Δ := by
        split_ifs <;> linarith
      have hmax : max 0 (backlogM X u - Δ) ≤ backlogM X u := max_le hb0 (by linarith)
      have hra1 : (remAct X Δ p (u + Δ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast remAct_le X Δ p _
      have hra0 : 0 ≤ (remAct X Δ p u : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith
    · have hdx0 : X (u + Δ) - X u = 0 := le_antisymm (not_lt.1 hdx) hdx_nn
      have hiff : (∃ r < p, actCellPred X Δ (u - (r : ℝ) * Δ)) ↔ 0 < remAct X Δ p u := by
        rw [remAct_pos_iff]
        refine exists_congr fun r => and_congr_right fun _ => ?_
        unfold actCellPred
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp [hdx0]
        · simp [hrpos]
      rw [hdx0] at hrec ⊢
      simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add] at hrec ⊢
      by_cases hb1p : 0 < backlogM X (u + Δ)
      · have hbig : Δ < backlogM X u := by
          by_contra hle; push Not at hle
          have : max 0 (backlogM X u - Δ) = 0 := max_eq_left (by linarith)
          rw [this] at hrec; linarith
        have hb0p : 0 < backlogM X u := by linarith
        have hra0 : remAct X Δ p u = p := remAct_eq_self_of_pos hp hb0p
        have hra1 : remAct X Δ p (u + Δ) = p := remAct_eq_self_of_pos hp hb1p
        have hdec : backlogM X (u + Δ) ≤ backlogM X u - Δ := by
          rwa [max_eq_right (by linarith)] at hrec
        rw [ite_eq_left (hiff.2 (by omega)), hra0, hra1]
        linarith
      · have hb1z : backlogM X (u + Δ) = 0 := le_antisymm (not_lt.1 hb1p) hb1
        rw [hb1z, zero_add]
        have hstep := remAct_step_of_zero (X := X) (Δ := Δ) (p := p) (u := u) hdx hb1p
        by_cases hrem : 0 < remAct X Δ p u
        · rw [ite_eq_left (hiff.2 hrem)]
          have hcast : ((remAct X Δ p (u + Δ) : ℝ) + 1) ≤ (remAct X Δ p u : ℝ) := by
            have : remAct X Δ p (u + Δ) + 1 ≤ remAct X Δ p u := by omega
            exact_mod_cast this
          nlinarith
        · rw [ite_eq_right (fun h => hrem (hiff.1 h))]
          have hrz : remAct X Δ p (u + Δ) = 0 := by omega
          rw [hrz, Nat.cast_zero, zero_mul, zero_add]
          have : 0 ≤ (remAct X Δ p u : ℝ) * Δ := by positivity
          linarith

/-- Telescoping sum of `activeCellDur` retaining the endpoint potential `actPot`. -/
theorem activeCellDur_sum_add_pot_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ)
    (p M : ℕ) :
    (∑ j ∈ Finset.range M, activeCellDur X Δ p (t₀ + (j : ℝ) * Δ))
        + actPot X Δ p (t₀ + (M : ℝ) * Δ)
      ≤ actPot X Δ p t₀ + ∑ j ∈ Finset.range M, paddedIncK X Δ (p + 1) (t₀ + (j : ℝ) * Δ) := by
  let t : ℕ → Time := fun j => t₀ + (j : ℝ) * Δ
  have hstep : ∀ j, activeCellDur X Δ p (t j) + actPot X Δ p (t (j + 1))
      ≤ actPot X Δ p (t j) + paddedIncK X Δ (p + 1) (t j) := fun j => by
    have ht1 : t j + Δ = t (j + 1) := by dsimp only [t]; push_cast; ring
    rw [← ht1]; exact activeCellDur_step_le hmono hright hΔ p (t j)
  have hsum := Finset.sum_le_sum (s := Finset.range M) fun j _ => hstep j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have htel : ∑ j ∈ Finset.range M, actPot X Δ p (t (j + 1))
        - ∑ j ∈ Finset.range M, actPot X Δ p (t j)
      = actPot X Δ p (t M) - actPot X Δ p (t 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => actPot X Δ p (t j)) M]
  have ht0 : t 0 = t₀ := by simp [t]
  dsimp only [t] at hsum htel ht0
  rw [ht0] at htel
  linarith

/-- Telescoping sum of `activeCellDur` dropping the nonnegative endpoint potential. -/
theorem activeCellDur_sum_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ)
    (p M : ℕ) :
    ∑ j ∈ Finset.range M, activeCellDur X Δ p (t₀ + (j : ℝ) * Δ)
      ≤ actPot X Δ p t₀ + ∑ j ∈ Finset.range M, paddedIncK X Δ (p + 1) (t₀ + (j : ℝ) * Δ) := by
  have h := activeCellDur_sum_add_pot_le hmono hright t₀ hΔ p M
  have hnn : 0 ≤ actPot X Δ p (t₀ + (M : ℝ) * Δ) := by
    unfold actPot; exact add_nonneg (backlogM_nonneg hright _) (by positivity)
  linarith

/-- **Zero-jump shifted spaced active-point counting:** let `S : Finset ι` be points with active
times `t i` (`0 < backlogM X (t i)`) and spaced reference points `u_pt i ∈ [a, a + N * δ)`
(`|u_pt i - u_pt j| ≥ m_step * δ` for `i ≠ j`) satisfying `t i ≤ u_pt i ≤ t i + s_shift * δ`
(`t i` need NOT satisfy `a ≤ t i`). Then
`m_step * δ * S.card ≤ ∑ k < N + m_step - 1, activeCellDur X δ (s_shift + m_step) (a + k * δ)`. -/
theorem card_shifted_spaced_active_le_activeCellDur {ι : Type*} {X : Time → ℝ}
    (hmono : Monotone X) (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    {a δ : ℝ} (hδ : 0 < δ) {m_step s_shift N : ℕ} (hm : 1 ≤ m_step) {S : Finset ι}
    {t u_pt : ι → Time}
    (hmem : ∀ i ∈ S, a ≤ u_pt i ∧ u_pt i < a + (N : ℝ) * δ)
    (hshift : ∀ i ∈ S, t i ≤ u_pt i ∧ u_pt i ≤ t i + (s_shift : ℝ) * δ)
    (hact : ∀ i ∈ S, 0 < backlogM X (t i))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m_step : ℝ) * δ ≤ |u_pt i - u_pt j|) :
    (m_step : ℝ) * δ * (S.card : ℝ)
      ≤ ∑ k ∈ Finset.range (N + m_step - 1),
          activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) := by
  classical
  let idx_u : ι → ℕ := fun i => Nat.floor ((u_pt i - a) / δ)
  have hidx_bounds : ∀ i ∈ S,
      idx_u i < N ∧ a + (idx_u i : ℝ) * δ ≤ u_pt i
        ∧ u_pt i < a + ((idx_u i + 1 : ℕ) : ℝ) * δ := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := hmem i hi
    have hnn : 0 ≤ (u_pt i - a) / δ := div_nonneg (sub_nonneg.2 hlo) hδ.le
    have h1 := (le_div_iff₀ hδ).1 (Nat.floor_le hnn)
    have h2 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((u_pt i - a) / δ))
    have hlt_N : idx_u i < N := by
      have : (u_pt i - a) / δ < (N : ℝ) := (div_lt_iff₀ hδ).2 (by linarith)
      exact (Nat.floor_lt hnn).2 this
    exact ⟨hlt_N, by linarith, by push_cast; linarith⟩
  let blk : ι → Finset ℕ := fun i => Finset.Ico (idx_u i) (idx_u i + m_step)
  have hdisj : Set.PairwiseDisjoint (S : Set ι) blk := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hk1
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hk2
    obtain ⟨-, hui1, hui2⟩ := hidx_bounds i hi
    obtain ⟨-, huj1, huj2⟩ := hidx_bounds j hj
    have hsp := hsep i hi j hj hne
    have hdiff_lt : |u_pt i - u_pt j| < (m_step : ℝ) * δ := by
      rw [abs_lt]
      have h1 : (idx_u i : ℝ) + 1 ≤ (idx_u j : ℝ) + (m_step : ℝ) := by
        exact_mod_cast (by omega : idx_u i + 1 ≤ idx_u j + m_step)
      have h2 : (idx_u j : ℝ) + 1 ≤ (idx_u i : ℝ) + (m_step : ℝ) := by
        exact_mod_cast (by omega : idx_u j + 1 ≤ idx_u i + m_step)
      push_cast at hui2 huj2
      constructor <;> nlinarith
    linarith
  have hsub : S.biUnion blk ⊆ Finset.range (N + m_step - 1) := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk
    have hlt := (hidx_bounds i hi).1
    have hle := (Finset.mem_Ico.1 hki).2
    exact Finset.mem_range.2 (by omega)
  have hterm : ∀ i ∈ S,
      (m_step : ℝ) * δ
        ≤ ∑ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) := by
    intro i hi
    obtain ⟨-, hui1, hui2⟩ := hidx_bounds i hi
    obtain ⟨htu1, htu2⟩ := hshift i hi
    let z_t : ℤ := ⌊(t i - a) / δ⌋
    have hzt1 : a + (z_t : ℝ) * δ ≤ t i := by
      have := (le_div_iff₀ hδ).1 (Int.floor_le ((t i - a) / δ)); linarith
    have hzt2 : t i < a + ((z_t : ℝ) + 1) * δ := by
      have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((t i - a) / δ)); linarith
    have hpred_zt : actCellPred X δ (a + (z_t : ℝ) * δ) := by
      unfold actCellPred
      by_cases hdx : 0 < X (a + (z_t : ℝ) * δ + δ) - X (a + (z_t : ℝ) * δ)
      · exact Or.inr hdx
      · left
        have hrec := backlogM_add_le hmono hright (a + (z_t : ℝ) * δ) (sub_nonneg.2 hzt1)
        have heq : a + (z_t : ℝ) * δ + (t i - (a + (z_t : ℝ) * δ)) = t i := by ring
        rw [heq] at hrec
        have hXle : X (t i) ≤ X (a + (z_t : ℝ) * δ + δ) := hmono (by linarith)
        have hdx_le : X (a + (z_t : ℝ) * δ + δ) - X (a + (z_t : ℝ) * δ) ≤ 0 := not_lt.1 hdx
        have hbt := hact i hi
        by_contra hle0
        have hb0 : backlogM X (a + (z_t : ℝ) * δ) = 0 :=
          le_antisymm (not_lt.1 hle0) (backlogM_nonneg hright _)
        rw [hb0] at hrec
        have hm0 : max (0 : ℝ) (0 - (t i - (a + (z_t : ℝ) * δ))) = 0 :=
          max_eq_left (by linarith)
        linarith
    have hzt_le_iu : z_t ≤ (idx_u i : ℤ) := by
      have h1 : (z_t : ℝ) < (idx_u i : ℝ) + 1 := by push_cast at hui2; nlinarith
      have h2 : z_t < (idx_u i : ℤ) + 1 := by exact_mod_cast h1
      omega
    have hiu_le_zt : (idx_u i : ℤ) ≤ z_t + (s_shift : ℤ) := by
      have h1 : (idx_u i : ℝ) < (z_t : ℝ) + (s_shift : ℝ) + 1 := by nlinarith
      have h2 : (idx_u i : ℤ) < z_t + (s_shift : ℤ) + 1 := by exact_mod_cast h1
      omega
    have hall : ∀ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) = δ := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
      let r : ℕ := ((k : ℤ) - z_t).toNat
      have hr_cast : (r : ℤ) = (k : ℤ) - z_t := Int.toNat_of_nonneg (by omega)
      have hr_lt : r < s_shift + m_step := by omega
      unfold activeCellDur
      refine ite_eq_left ⟨r, hr_lt, ?_⟩
      have hpt : a + (k : ℝ) * δ - (r : ℝ) * δ = a + (z_t : ℝ) * δ := by
        have hrr : (r : ℝ) = (k : ℝ) - (z_t : ℝ) := by exact_mod_cast hr_cast
        rw [hrr]; ring
      rwa [hpt]
    have hsum_eq : ∑ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ)
        = (m_step : ℝ) * δ := by
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        nsmul_eq_mul]
    linarith
  have hnonneg : ∀ k ∈ Finset.range (N + m_step - 1),
      0 ≤ activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) := fun k _ => by
    unfold activeCellDur; split_ifs <;> linarith
  calc (m_step : ℝ) * δ * (S.card : ℝ)
      = ∑ _i ∈ S, ((m_step : ℝ) * δ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, ∑ k ∈ blk i, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ S.biUnion blk, activeCellDur X δ (s_shift + m_step) (a + (k : ℝ) * δ) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg k hk

end ActiveCell

/-! ## Section 2 — Grouped Compound-Poisson MGF & Free-`β` Active-Cell Drain -/

section GroupedDrain

/-- Elementary exponential inequality: for `1 ≤ C` and `0 ≤ A`,
`1 + C * (exp A - 1) ≤ exp (C * A)`. -/
private theorem one_add_mul_exp_sub_one_le {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
    1 + C * (Real.exp A - 1) ≤ Real.exp (C * A) := by
  let f : ℝ → ℝ := fun x => Real.exp (C * x) - (1 + C * (Real.exp x - 1))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ deriv f x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (C * t)) (Real.exp (C * x) * (C * 1)) x :=
      (Real.hasDerivAt_exp (C * x)).comp x ((hasDerivAt_id x).const_mul C)
    have h2 : HasDerivAt (fun t : ℝ => 1 + C * (Real.exp t - 1)) (C * Real.exp x) x := by
      have hsub : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp x) x := by
        simpa using (Real.hasDerivAt_exp x).sub_const 1
      simpa using (hsub.const_mul C).const_add 1
    have hd : HasDerivAt f (Real.exp (C * x) * (C * 1) - C * Real.exp x) x := h1.sub h2
    rw [hd.deriv]
    have hle : Real.exp x ≤ Real.exp (C * x) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  have hdiff : Differentiable ℝ f :=
    (Real.differentiable_exp.comp (differentiable_id.const_mul C)).sub
      (((Real.differentiable_exp.sub (differentiable_const 1)).const_mul C).const_add 1)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx => hderiv x (interior_subset hx)
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hA hA
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private theorem episode_inc_zero_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    (hEp : EpisodeProcess lam μ X P) {Δ : ℝ} (hΔ : 0 < Δ) (u : Time) :
    ENNReal.ofReal (Real.exp (-(lam * Δ))) ≤ P {ω | X ω (u + Δ) - X ω u = 0} := by
  have hlaw := hEp.law u (u + Δ) (by linarith)
  have hdiff : u + Δ - u = Δ := by ring
  let c : ℝ≥0 := ⟨lam * Δ, mul_nonneg hEp.rate_nonneg hΔ.le⟩
  have hcnt : (lam * (u + Δ - u)).toNNReal = c := by
    ext; rw [hdiff, Real.coe_toNNReal _ (mul_nonneg hEp.rate_nonneg hΔ.le)]; rfl
  rw [hcnt] at hlaw
  have hpre : {ω | X ω (u + Δ) - X ω u = 0} = (fun ω => X ω (u + Δ) - X ω u) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq]
  unfold GenerativeWorld.pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  refine (le_tsum (f := fun n : ℕ =>
    (poissonMeasure c {n} • GenerativeWorld.sumLaw μ n) {0}) 0).trans_eq' ?_
  simp only [smul_apply, smul_eq_mul, GenerativeWorld.sumLaw]
  rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0), poissonMeasure_singleton_eq]
  simp [c]; rfl

private theorem episode_inc_mgf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    (hEp : EpisodeProcess lam μ X P) {Δ θ Ma : ℝ} (hΔ : 0 < Δ)
    (hsub : SubExpLaw μ θ Ma) (u : Time) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X ω (u + Δ) - X ω u))) ∂P
      ≤ ENNReal.ofReal (Real.exp (lam * Δ * (Ma - 1))) := by
  have hlaw := hEp.law u (u + Δ) (by linarith)
  have hdiff : u + Δ - u = Δ := by ring
  have hcnt : (lam * (u + Δ - u)).toNNReal
      = ⟨lam * Δ, mul_nonneg hEp.rate_nonneg hΔ.le⟩ := by
    ext; rw [hdiff, Real.coe_toNNReal _ (mul_nonneg hEp.rate_nonneg hΔ.le)]; rfl
  rw [hcnt] at hlaw
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (θ * x))
  have hmg : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  change ∫⁻ ω, g (X ω (u + Δ) - X ω u) ∂P ≤ _
  rw [← lintegral_map' hmg.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  have hpad := pauseLaw_padded_lintegral_exp_le
    ⟨lam * Δ, mul_nonneg hEp.rate_nonneg hΔ.le⟩ hsub le_rfl
  refine (le_of_eq ?_).trans (hpad.trans_eq ?_)
  · refine lintegral_congr fun x => by simp [g]
  · simp only [mul_zero, Real.exp_zero, one_mul]; rfl

/-- **Exact grouped-sum padded-increment MGF (`lintegral_exp_paddedIncK_sum_le`):**
for a finset `A` of mutually independent `EpisodeProcess`es `X a`, the summed process
`Xsum ω t := ∑ a ∈ A, X a ω t` satisfies
`E[exp (θ * paddedIncK (Xsum ω) Δ p u)] ≤ exp (∑ a ∈ A, lam a * Δ * (exp (θ * p * Δ) * M a - 1))`,
preserving the exact individual MGF exponent while charging only one `p * Δ` pad per group. -/
theorem lintegral_exp_paddedIncK_sum_le {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ι → ℝ} {μ : ι → Measure ℝ}
    {X : ι → Ω → Time → ℝ} (A : Finset ι)
    (hEp : ∀ a ∈ A, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind : iIndepFun X P) (hmX : ∀ a, Measurable (X a))
    {Δ θ : ℝ} (hΔ : 0 < Δ) (hθ : 0 < θ) (p : ℕ) {M : ι → ℝ}
    (hsub : ∀ a ∈ A, SubExpLaw (μ a) θ (M a)) (u : Time) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * paddedIncK (fun t => ∑ a ∈ A, X a ω t) Δ p u)) ∂P
      ≤ ENNReal.ofReal (Real.exp (∑ a ∈ A,
          lam a * Δ * (Real.exp (θ * ((p : ℝ) * Δ)) * M a - 1))) := by
  let Z : ι → Ω → ℝ := fun a ω => X a ω (u + Δ) - X a ω u
  have hmZ : ∀ a, Measurable (Z a) := fun a =>
    ((measurable_pi_apply (u + Δ)).comp (hmX a)).sub ((measurable_pi_apply u).comp (hmX a))
  have hZ_nn : ∀ a ∈ A, ∀ ω, 0 ≤ Z a ω := fun a ha ω =>
    sub_nonneg.2 ((hEp a ha).monotone ω (by linarith))
  have hsum_eq : ∀ ω, (∑ a ∈ A, X a ω (u + Δ)) - (∑ a ∈ A, X a ω u) = ∑ a ∈ A, Z a ω := fun ω => by
    rw [← Finset.sum_sub_distrib]
  set C : ℝ := Real.exp (θ * ((p : ℝ) * Δ))
  have hC1 : 1 ≤ C := Real.one_le_exp (by positivity)
  have hC0 : 0 < C := Real.exp_pos _
  have hpt : ∀ ω,
      ENNReal.ofReal (Real.exp (θ * paddedIncK (fun t => ∑ a ∈ A, X a ω t) Δ p u))
        + ENNReal.ofReal (C - 1) * (∏ a ∈ A, if Z a ω = 0 then (1 : ℝ≥0∞) else 0)
      = ENNReal.ofReal C * ∏ a ∈ A, ENNReal.ofReal (Real.exp (θ * Z a ω)) := fun ω => by
    have hZsum_nn : 0 ≤ ∑ a ∈ A, Z a ω := Finset.sum_nonneg fun a ha => hZ_nn a ha ω
    have hprod_exp : ∏ a ∈ A, ENNReal.ofReal (Real.exp (θ * Z a ω))
        = ENNReal.ofReal (Real.exp (θ * ∑ a ∈ A, Z a ω)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
        Finset.mul_sum]
    rw [hprod_exp]
    unfold paddedIncK
    rw [hsum_eq ω]
    by_cases hpos : 0 < ∑ a ∈ A, Z a ω
    · rw [ite_eq_left hpos]
      have hne : ∃ a ∈ A, Z a ω ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ a ∈ A, Z a ω = 0 := Finset.sum_eq_zero hall
        linarith
      obtain ⟨a₀, ha₀, hza₀⟩ := hne
      have hprod0 : (∏ a ∈ A, if Z a ω = 0 then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero ha₀ (ite_eq_right hza₀)
      rw [hprod0, mul_zero, add_zero, ← ENNReal.ofReal_mul hC0.le, ← Real.exp_add]
      congr 2; ring
    · have hzero : ∑ a ∈ A, Z a ω = 0 := le_antisymm (not_lt.1 hpos) hZsum_nn
      have hall : ∀ a ∈ A, Z a ω = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun a ha => hZ_nn a ha ω).1 hzero
      have hprod1 : (∏ a ∈ A, if Z a ω = 0 then (1 : ℝ≥0∞) else 0) = 1 :=
        Finset.prod_eq_one fun a ha => ite_eq_left (hall a ha)
      rw [ite_eq_right hpos, hzero, hprod1, add_zero, mul_zero, Real.exp_zero, mul_one,
        ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1; ring
  have hm_lhs1 : Measurable fun ω =>
      ENNReal.ofReal (Real.exp (θ * paddedIncK (fun t => ∑ a ∈ A, X a ω t) Δ p u)) := by
    have hm_s : Measurable fun ω => ∑ a ∈ A, Z a ω := Finset.measurable_sum A fun a _ => hmZ a
    have hrew : (fun ω => ENNReal.ofReal (Real.exp
        (θ * paddedIncK (fun t => ∑ a ∈ A, X a ω t) Δ p u)))
        = fun ω => ENNReal.ofReal (Real.exp (θ * ((∑ a ∈ A, Z a ω)
          + if 0 < ∑ a ∈ A, Z a ω then (p : ℝ) * Δ else 0))) := by
      funext ω; unfold paddedIncK; rw [hsum_eq ω]
    rw [hrew]
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hm_s.add
        (Measurable.ite (measurableSet_lt measurable_const hm_s) measurable_const
          measurable_const))))
  have hm_ind_a : ∀ a, Measurable fun ω => if Z a ω = 0 then (1 : ℝ≥0∞) else 0 := fun a =>
    Measurable.ite ((hmZ a) (measurableSet_singleton 0)) measurable_const measurable_const
  have hm_exp_a : ∀ a, Measurable fun ω => ENNReal.ofReal (Real.exp (θ * Z a ω)) := fun a =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hmZ a)))
  have hlint_eq : (∫⁻ ω, ENNReal.ofReal (Real.exp
          (θ * paddedIncK (fun t => ∑ a ∈ A, X a ω t) Δ p u)) ∂P)
        + ENNReal.ofReal (C - 1)
          * ∫⁻ ω, (∏ a ∈ A, if Z a ω = 0 then (1 : ℝ≥0∞) else 0) ∂P
      = ENNReal.ofReal C
          * ∫⁻ ω, (∏ a ∈ A, ENNReal.ofReal (Real.exp (θ * Z a ω))) ∂P := by
    rw [← lintegral_const_mul _ (Finset.measurable_prod A fun a _ => hm_ind_a a),
      ← lintegral_add_left hm_lhs1,
      ← lintegral_const_mul _ (Finset.measurable_prod A fun a _ => hm_exp_a a)]
    exact lintegral_congr hpt
  have hind_ind : iIndepFun (fun (a : ι) ω => if Z a ω = 0 then (1 : ℝ≥0∞) else 0) P :=
    hind.comp (fun _ x => if x (u + Δ) - x u = 0 then (1 : ℝ≥0∞) else 0) fun _ =>
      Measurable.ite ((((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
        (measurableSet_singleton 0)) measurable_const measurable_const
  have hind_exp : iIndepFun (fun (a : ι) ω => ENNReal.ofReal (Real.exp (θ * Z a ω))) P :=
    hind.comp (fun _ x => ENNReal.ofReal (Real.exp (θ * (x (u + Δ) - x u)))) fun _ =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u))))
  set Λ : ℝ := ∑ a ∈ A, lam a * Δ
  set S_M : ℝ := ∑ a ∈ A, lam a * Δ * M a
  have hS_M_nn : 0 ≤ S_M := Finset.sum_nonneg fun a ha => by
    have h1 : 0 ≤ lam a := (hEp a ha).rate_nonneg
    have h2 : 0 ≤ M a := by linarith [(hsub a ha).one_le_M]
    positivity
  have hprod_zero_ge : ENNReal.ofReal (Real.exp (-Λ))
      ≤ ∫⁻ ω, (∏ a ∈ A, if Z a ω = 0 then (1 : ℝ≥0∞) else 0) ∂P := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun A _ hind_ind hm_ind_a]
    calc ENNReal.ofReal (Real.exp (-Λ))
        = ∏ a ∈ A, ENNReal.ofReal (Real.exp (-(lam a * Δ))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2; dsimp only [Λ]; rw [Finset.sum_neg_distrib]
      _ ≤ ∏ a ∈ A, ∫⁻ ω, (if Z a ω = 0 then (1 : ℝ≥0∞) else 0) ∂P := by
          refine Finset.prod_le_prod fun a ha => ?_
          have hrew : ∀ ω, (if Z a ω = 0 then (1 : ℝ≥0∞) else 0)
              = ({ω | Z a ω = 0}).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
            by_cases h : Z a ω = 0 <;> simp [h]
          simp_rw [hrew]
          have hmS : MeasurableSet {ω | Z a ω = 0} := (hmZ a) (measurableSet_singleton 0)
          rw [lintegral_indicator hmS, setLIntegral_one]
          exact episode_inc_zero_ge (hEp a ha) hΔ u
  have hprod_exp_le : ∫⁻ ω, (∏ a ∈ A, ENNReal.ofReal (Real.exp (θ * Z a ω))) ∂P
      ≤ ENNReal.ofReal (Real.exp (S_M - Λ)) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun A _ hind_exp hm_exp_a]
    calc ∏ a ∈ A, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Z a ω)) ∂P
        ≤ ∏ a ∈ A, ENNReal.ofReal (Real.exp (lam a * Δ * (M a - 1))) :=
          Finset.prod_le_prod fun a ha => episode_inc_mgf_le (hEp a ha) hΔ (hsub a ha) u
      _ = ENNReal.ofReal (Real.exp (S_M - Λ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2; dsimp only [S_M, Λ]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
  set I : ℝ≥0∞ :=
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * paddedIncK (fun t => ∑ a ∈ A, X a ω t) Δ p u)) ∂P
  have hcomb : I + ENNReal.ofReal ((C - 1) * Real.exp (-Λ))
      ≤ ENNReal.ofReal (C * Real.exp (S_M - Λ)) := by
    calc I + ENNReal.ofReal ((C - 1) * Real.exp (-Λ))
        = I + ENNReal.ofReal (C - 1) * ENNReal.ofReal (Real.exp (-Λ)) := by
          rw [ENNReal.ofReal_mul (by linarith)]
      _ ≤ I + ENNReal.ofReal (C - 1)
            * ∫⁻ ω, (∏ a ∈ A, if Z a ω = 0 then (1 : ℝ≥0∞) else 0) ∂P :=
          add_le_add le_rfl (mul_le_mul_right hprod_zero_ge _)
      _ = ENNReal.ofReal C
            * ∫⁻ ω, (∏ a ∈ A, ENNReal.ofReal (Real.exp (θ * Z a ω))) ∂P := hlint_eq
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (S_M - Λ)) :=
          mul_le_mul_right hprod_exp_le _
      _ = ENNReal.ofReal (C * Real.exp (S_M - Λ)) := by rw [← ENNReal.ofReal_mul hC0.le]
  have hreal_ineq : C * Real.exp (S_M - Λ) - (C - 1) * Real.exp (-Λ)
      ≤ Real.exp (C * S_M - Λ) := by
    have hfac : C * Real.exp (S_M - Λ) - (C - 1) * Real.exp (-Λ)
        = Real.exp (-Λ) * (1 + C * (Real.exp S_M - 1)) := by
      have h1 : Real.exp (S_M - Λ) = Real.exp (-Λ) * Real.exp S_M := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; ring
    have hfac2 : Real.exp (C * S_M - Λ) = Real.exp (-Λ) * Real.exp (C * S_M) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac, hfac2]
    exact mul_le_mul_of_nonneg_left (one_add_mul_exp_sub_one_le hC1 hS_M_nn) (Real.exp_pos _).le
  have hsum_exp : C * S_M - Λ = ∑ a ∈ A, lam a * Δ * (C * M a - 1) := by
    dsimp only [S_M, Λ]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hle_sum : I + ENNReal.ofReal ((C - 1) * Real.exp (-Λ))
      ≤ ENNReal.ofReal (Real.exp (C * S_M - Λ)) + ENNReal.ofReal ((C - 1) * Real.exp (-Λ)) := by
    refine hcomb.trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hI_le : I ≤ ENNReal.ofReal (Real.exp (C * S_M - Λ)) :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle_sum
  rwa [hsum_exp] at hI_le

open Classical in
private theorem iIndepFun_episode_grid_inc_act {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    (hEp : EpisodeProcess lam μ X P) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ) :
    iIndepFun (fun (z : ℤ) ω =>
      X ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X ω (t₀ + (z : ℝ) * Δ)) P := by
  let incAt : ℤ → Ω → ℝ := fun z ω =>
    X ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X ω (t₀ + (z : ℝ) * Δ)
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets => ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · let zMin : ℤ := S.min' hSne
    let zMax : ℤ := S.max' hSne
    let n : ℕ := (zMax - zMin + 1).toNat
    have hn : (n : ℤ) = zMax - zMin + 1 :=
      Int.toNat_of_nonneg (by have := Finset.min'_le S zMax (Finset.max'_mem S hSne); omega)
    let pts : Fin (n + 1) → Time := fun k => t₀ + ((zMin + (k.1 : ℤ) : ℤ) : ℝ) * Δ
    have hpts_mono : Monotone pts := fun i j hij => by
      dsimp only [pts]
      have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
      push_cast; nlinarith
    have hind_n := hEp.increments n pts hpts_mono
    let toIdx : S → Fin n := fun z =>
      ⟨(z.1 - zMin).toNat, by
        have hlo := Finset.min'_le S z.1 z.2
        have hhi := Finset.le_max' S z.1 z.2
        omega⟩
    have htoIdx_inj : Function.Injective toIdx := fun z₁ z₂ heq => by
      have h1 := congrArg Fin.val heq
      have hlo1 := Finset.min'_le S z₁.1 z₁.2
      have hlo2 := Finset.min'_le S z₂.1 z₂.2
      apply Subtype.ext; dsimp only [toIdx] at h1; omega
    have hmatch : ∀ (z : S) ω,
        incAt z.1 ω = X ω (pts (toIdx z).succ) - X ω (pts (toIdx z).castSucc) := by
      intro z ω; dsimp only [incAt, pts, toIdx]
      have hlo := Finset.min'_le S z.1 z.2
      have hsub : zMin + (((z.1 - zMin).toNat : ℕ) : ℤ) = z.1 := by omega
      have hsub1 : zMin + (((z.1 - zMin).toNat + 1 : ℕ) : ℤ) = z.1 + 1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, hsub, hsub1]
    let T : Finset (Fin n) := S.attach.image toIdx
    let sets' : Fin n → Set ℝ := fun k =>
      if h : ∃ z : S, toIdx z = k then sets h.choose.1 else Set.univ
    have hsets' : ∀ k ∈ T, MeasurableSet (sets' k) := fun k hk => by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hk
      have hex : ∃ z' : S, toIdx z' = toIdx z := ⟨z, rfl⟩
      dsimp only [sets']; rw [dite_eq_left hex]; exact hsets _ hex.choose.2
    have hsets'_eq : ∀ z : S, sets' (toIdx z) = sets z.1 := fun z => by
      have hex : ∃ z' : S, toIdx z' = toIdx z := ⟨z, rfl⟩
      dsimp only [sets']; rw [dite_eq_left hex, htoIdx_inj hex.choose_spec]
    have hpre_eq : (⋂ z ∈ S, incAt z ⁻¹' sets z)
        = ⋂ k ∈ T, (fun ω => X ω (pts k.succ) - X ω (pts k.castSucc)) ⁻¹' sets' k := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h k hk
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hk
        rw [hsets'_eq z, ← hmatch z ω]; exact h z.1 z.2
      · intro h z hz
        have hmem : toIdx ⟨z, hz⟩ ∈ T := Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩
        have hk := h (toIdx ⟨z, hz⟩) hmem
        rwa [hsets'_eq ⟨z, hz⟩, ← hmatch ⟨z, hz⟩ ω] at hk
    rw [hpre_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind_n) T hsets',
      Finset.prod_image (fun a _ b _ hab => htoIdx_inj hab)]
    rw [← Finset.prod_attach S fun z => P (incAt z ⁻¹' sets z)]
    refine Finset.prod_congr rfl fun z _ => ?_
    congr 1; ext ω; simp only [Set.mem_preimage, hsets'_eq z, hmatch z ω]

/-- **Free-`β` grouped active-cell multi-episode drain
(`measure_freeBeta_grouped_activeCell_drain_le`):**
groups `m` mutually independent `EpisodeProcess`es `X : Fin m → Ω → Time → ℝ` via
`grp : Fin m → Fin G` into summed processes `Xsum g ω t := ∑ a ∈ grp⁻¹(g), X a ω t`, charging
`activeCellDur (Xsum g ω) Δ (pad_b g)` backward and `activeCellDur (Xsum g ω) Δ (pad_f g)` forward.
Each group's `paddedIncK` uses `pad + 1`, with deterministic overhead `padOh` containing only ONE
copy of `(pad_b g - 1) * Δ` and `(pad_f g - 1) * Δ` per group `g : Fin G`. -/
theorem measure_freeBeta_grouped_activeCell_drain_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m G : ℕ}
    {lam : Fin m → ℝ} {μ : Fin m → Measure ℝ} {X : Fin m → Ω → Time → ℝ}
    (grp : Fin m → Fin G)
    (hEp : ∀ a, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind_proc : iIndepFun X P) (hmX : ∀ a, Measurable (X a))
    {w w_f : Fin G → ℝ} {β : ℝ} (hβ : 0 < β) (hw : ∀ g, β ≤ w g)
    (hwf0 : ∀ g, 0 ≤ w_f g) (hwf_le : ∀ g, w_f g ≤ w g)
    (pad_b pad_f : Fin G → ℕ) (hpad_b : ∀ g, 1 ≤ pad_b g) {s : ℝ} (hs : 0 < s)
    {M_b M_f : Fin m → ℝ}
    (hsub_b : ∀ a, SubExpLaw (μ a) (s * w (grp a)) (M_b a))
    (hsub_f : ∀ a, pad_f (grp a) ≠ 0 → 0 < w_f (grp a) →
      SubExpLaw (μ a) (s * w_f (grp a)) (M_f a))
    (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstab : ∑ a : Fin m,
        lam a * (Real.exp (s * w (grp a) * (((pad_b (grp a) + 1 : ℕ) : ℝ) * Δ)) * M_b a - 1)
          ≤ s * β)
    (M_fwd : ℕ) {R_extra : Ω → ℝ} (hmR : Measurable R_extra)
    (hind_R : IndepFun (fun ω a => X a ω) R_extra P)
    {M_extra : ℝ} (hM_extra : 0 ≤ M_extra)
    (hR_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P ≤ ENNReal.ofReal M_extra)
    (T : ℝ) :
    let Xsum : Fin G → Ω → Time → ℝ := fun g ω t =>
      ∑ a ∈ Finset.univ.filter (fun a => grp a = g), X a ω t
    let ψ_fwd : ℝ := ∑ a : Fin m,
      if pad_f (grp a) = 0 ∨ w_f (grp a) = 0 then 0
      else lam a * (Real.exp (s * w_f (grp a) * (((pad_f (grp a) + 1 : ℕ) : ℝ) * Δ)) * M_f a - 1)
    let padOh : ℝ := β * Δ + ∑ g : Fin G,
      (if pad_f g = 0 ∨ w_f g = 0 then 0 else w_f g * ((pad_f g - 1 : ℕ) : ℝ) * Δ)
        + ∑ g : Fin G, w g * ((pad_b g - 1 : ℕ) : ℝ) * Δ
    P {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ g : Fin G, w g * ∑ k ∈ Finset.range m_back,
                activeCellDur (Xsum g ω) Δ (pad_b g) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + (∑ g : Fin G, w_f g * ∑ j ∈ Finset.range M_fwd,
                activeCellDur (Xsum g ω) Δ (pad_f g) (t₀ + (j : ℝ) * Δ))
            + R_extra ω}
      ≤ ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ) - s * (T - padOh))) := by
  intro Xsum ψ_fwd padOh
  let A_g : Fin G → Finset (Fin m) := fun g => Finset.univ.filter fun a => grp a = g
  have hXsum_mono : ∀ g ω, Monotone (Xsum g ω) := fun g ω t₁ t₂ ht =>
    Finset.sum_le_sum fun a _ => (hEp a).monotone ω ht
  have hXsum_rc : ∀ g ω t, ContinuousWithinAt (Xsum g ω) (Set.Ici t) t := fun g ω t => by
    have hrec : ∀ B : Finset (Fin m),
        ContinuousWithinAt (fun u => ∑ a ∈ B, X a ω u) (Set.Ici t) t := by
      intro B; induction B using Finset.induction_on with
      | empty => simpa using continuousWithinAt_const
      | @insert a B ha ih =>
        have hadd := ((hEp a).rightContinuous ω t).add ih
        refine hadd.congr (fun u _ => Finset.sum_insert ha) (Finset.sum_insert ha)
    exact hrec (A_g g)
  have hmXsum : ∀ g, Measurable (Xsum g) := fun g =>
    measurable_pi_iff.2 fun t => Finset.measurable_sum (A_g g) fun a _ =>
      (measurable_pi_apply t).comp (hmX a)
  have hind_Xsum : iIndepFun Xsum P := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets => ?_
    induction S using Finset.induction_on with
    | empty => simp
    | @insert g S hg ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hg]
      have hdisj : Disjoint (A_g g : Set (Fin m)) (S.biUnion A_g : Set (Fin m)) := by
        rw [Set.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_coe, A_g, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at ha1 ha2
        obtain ⟨g', hg'S, hag'⟩ := ha2
        exact hg (ha1 ▸ hag' ▸ hg'S)
      have hsup := indep_iSup_of_disjoint (fun a => (hmX a).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).1 hind_proc) hdisj
      have hUle : MeasurableSpace.comap (Xsum g) inferInstance
          ≤ ⨆ a ∈ (A_g g : Set (Fin m)), MeasurableSpace.comap (X a) inferInstance := by
        let mU : MeasurableSpace Ω :=
          ⨆ a ∈ (A_g g : Set (Fin m)), MeasurableSpace.comap (X a) inferInstance
        refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mU _).2 fun t => ?_)
        let _ : MeasurableSpace Ω := mU
        exact Finset.measurable_sum (A_g g) fun a ha =>
          (measurable_pi_apply t).comp (Measurable.of_comap_le (le_iSup₂_of_le a ha le_rfl))
      have hVle : MeasurableSpace.comap (fun ω (g' : S) => Xsum g'.1 ω) inferInstance
          ≤ ⨆ a ∈ (S.biUnion A_g : Set (Fin m)), MeasurableSpace.comap (X a) inferInstance := by
        let mV : MeasurableSpace Ω :=
          ⨆ a ∈ (S.biUnion A_g : Set (Fin m)), MeasurableSpace.comap (X a) inferInstance
        refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mV _).2 fun g' =>
          (@measurable_pi_iff _ _ _ mV _).2 fun t => ?_)
        let _ : MeasurableSpace Ω := mV
        exact Finset.measurable_sum (A_g g'.1) fun a ha =>
          (measurable_pi_apply t).comp (Measurable.of_comap_le (le_iSup₂_of_le a
            (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g'.1, g'.2, ha⟩)) le_rfl))
      have hind_gS : IndepFun (Xsum g) (fun ω (g' : S) => Xsum g'.1 ω) P :=
        indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
      have hpreS : (⋂ g' ∈ S, Xsum g' ⁻¹' sets g')
          = (fun ω (g' : S) => Xsum g'.1 ω) ⁻¹' (Set.pi Set.univ fun g' : S => sets g'.1) := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
          forall_const, Subtype.forall]
      have hmS : MeasurableSet (Set.pi Set.univ fun g' : S => sets g'.1) :=
        MeasurableSet.univ_pi fun g' => hsets g'.1 (Finset.mem_insert_of_mem g'.2)
      rw [hpreS, indepFun_iff_measure_inter_preimage_eq_mul.1 hind_gS _ _
        (hsets g (Finset.mem_insert_self g S)) hmS, ← hpreS,
        ih fun g' hg' => hsets g' (Finset.mem_insert_of_mem hg')]
  let Y_back : ℕ → Ω → ℝ := fun k ω =>
    ∑ g : Fin G, w g * paddedIncK (Xsum g ω) Δ (pad_b g + 1) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
  let Y_fwd : ℕ → Ω → ℝ := fun j ω =>
    ∑ g : Fin G,
      if pad_f g = 0 ∨ w_f g = 0 then 0
      else w_f g * paddedIncK (Xsum g ω) Δ (pad_f g + 1) (t₀ + (j : ℝ) * Δ)
  have hm_padK : ∀ (g : Fin G) (p : ℕ) (u : Time),
      Measurable fun ω => paddedIncK (Xsum g ω) Δ p u := fun g p u => by
    have hm1 : Measurable fun ω => Xsum g ω (u + Δ) - Xsum g ω u :=
      ((measurable_pi_apply (u + Δ)).comp (hmXsum g)).sub ((measurable_pi_apply u).comp (hmXsum g))
    exact hm1.add (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
      measurable_const)
  have hmYb : ∀ k, Measurable (Y_back k) := fun k =>
    Finset.measurable_sum _ fun g _ => measurable_const.mul (hm_padK g (pad_b g + 1) _)
  have hmYf : ∀ j, Measurable (Y_fwd j) := fun j =>
    Finset.measurable_sum _ fun g _ => by
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (hm_padK g (pad_f g + 1) _)
  have hmgf_grp : ∀ (g : Fin G) (c : ℝ) (p : ℕ) (u : Time) {Ma : Fin m → ℝ},
      0 < c → (∀ a ∈ A_g g, SubExpLaw (μ a) (s * c) (Ma a)) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (c * paddedIncK (Xsum g ω) Δ p u))) ∂P
        ≤ ENNReal.ofReal (Real.exp (∑ a ∈ A_g g,
            lam a * Δ * (Real.exp (s * c * ((p : ℝ) * Δ)) * Ma a - 1))) := by
    intro g c p u Ma hc hsub
    have heq : (fun ω => ENNReal.ofReal (Real.exp (s * (c * paddedIncK (Xsum g ω) Δ p u))))
        = fun ω => ENNReal.ofReal (Real.exp ((s * c) * paddedIncK (Xsum g ω) Δ p u)) := by
      funext ω; congr 2; ring
    rw [heq]
    exact lintegral_exp_paddedIncK_sum_le (A_g g) (fun a _ => hEp a) hind_proc hmX hΔ
      (mul_pos hs hc) p hsub u
  have hsum_part : ∀ (f : Fin m → ℝ), ∑ g : Fin G, ∑ a ∈ A_g g, f a = ∑ a : Fin m, f a :=
    fun f => by
      simpa [A_g] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := grp) (fun _ _ => Finset.mem_univ _) f)
  have hmgf_back : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (s * (β * Δ))) := by
    intro k
    set u : Time := t₀ - ((k + 1 : ℕ) : ℝ) * Δ
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω))
        = ∏ g : Fin G, ENNReal.ofReal
            (Real.exp (s * (w g * paddedIncK (Xsum g ω) Δ (pad_b g + 1) u))) := by
      intro ω; dsimp only [Y_back]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod]
    have hind_u : iIndepFun (fun g ω =>
        ENNReal.ofReal (Real.exp (s * (w g * paddedIncK (Xsum g ω) Δ (pad_b g + 1) u)))) P :=
      hind_Xsum.comp
        (fun g x => ENNReal.ofReal (Real.exp (s * (w g * paddedIncK x Δ (pad_b g + 1) u))))
        fun g => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.mul
            (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
              (Measurable.ite (measurableSet_lt measurable_const
                ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
                measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u (fun g =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.mul (hm_padK g (pad_b g + 1) u)))))]
    calc ∏ g : Fin G, ∫⁻ ω, ENNReal.ofReal
            (Real.exp (s * (w g * paddedIncK (Xsum g ω) Δ (pad_b g + 1) u))) ∂P
        ≤ ∏ g : Fin G, ENNReal.ofReal (Real.exp (∑ a ∈ A_g g,
            lam a * Δ * (Real.exp (s * w g * (((pad_b g + 1 : ℕ) : ℝ) * Δ)) * M_b a - 1))) :=
          Finset.prod_le_prod fun g _ => hmgf_grp g (w g) (pad_b g + 1) u
            (lt_of_lt_of_le hβ (hw g)) fun a ha => by
              have hg : grp a = g := (Finset.mem_filter.1 ha).2
              simpa [hg] using hsub_b a
      _ = ENNReal.ofReal (Real.exp ((∑ a : Fin m, lam a *
            (Real.exp (s * w (grp a) * (((pad_b (grp a) + 1 : ℕ) : ℝ) * Δ))
              * M_b a - 1)) * Δ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2
          have hrew : ∑ g : Fin G, ∑ a ∈ A_g g,
                lam a * Δ * (Real.exp (s * w g * (((pad_b g + 1 : ℕ) : ℝ) * Δ)) * M_b a - 1)
              = ∑ g : Fin G, ∑ a ∈ A_g g,
                lam a * (Real.exp (s * w (grp a) * (((pad_b (grp a) + 1 : ℕ) : ℝ) * Δ))
                  * M_b a - 1) * Δ :=
            Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a ha => by
              have hg : grp a = g := (Finset.mem_filter.1 ha).2
              rw [hg]; ring
          rw [hrew, hsum_part, Finset.sum_mul]
      _ ≤ ENNReal.ofReal (Real.exp (s * (β * Δ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  have hmgf_fwd : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := by
    intro j
    set u : Time := t₀ + (j : ℝ) * Δ
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω))
        = ∏ g : Fin G, ENNReal.ofReal (Real.exp (s *
            (if pad_f g = 0 ∨ w_f g = 0 then 0
             else w_f g * paddedIncK (Xsum g ω) Δ (pad_f g + 1) u))) := by
      intro ω; dsimp only [Y_fwd]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod]
    have hind_u : iIndepFun (fun g ω => ENNReal.ofReal (Real.exp (s *
        (if pad_f g = 0 ∨ w_f g = 0 then 0
         else w_f g * paddedIncK (Xsum g ω) Δ (pad_f g + 1) u)))) P :=
      hind_Xsum.comp (fun g x => ENNReal.ofReal (Real.exp (s *
        (if pad_f g = 0 ∨ w_f g = 0 then 0
         else w_f g * paddedIncK x Δ (pad_f g + 1) u)))) fun g =>
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (by
            split_ifs
            · exact measurable_const
            · exact measurable_const.mul
                (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
                  (Measurable.ite (measurableSet_lt measurable_const
                    ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
                    measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u (fun g =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
        (by split_ifs; exacts [measurable_const,
          measurable_const.mul (hm_padK g (pad_f g + 1) u)]))))]
    calc ∏ g : Fin G, ∫⁻ ω, ENNReal.ofReal (Real.exp (s *
            (if pad_f g = 0 ∨ w_f g = 0 then 0
             else w_f g * paddedIncK (Xsum g ω) Δ (pad_f g + 1) u))) ∂P
        ≤ ∏ g : Fin G, ENNReal.ofReal (Real.exp (∑ a ∈ A_g g,
            if pad_f g = 0 ∨ w_f g = 0 then 0
            else lam a * Δ
              * (Real.exp (s * w_f g * (((pad_f g + 1 : ℕ) : ℝ) * Δ)) * M_f a - 1))) := by
          refine Finset.prod_le_prod fun g _ => ?_
          by_cases h0 : pad_f g = 0 ∨ w_f g = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            push Not at h0
            have hwf_pos : 0 < w_f g := lt_of_le_of_ne (hwf0 g) (Ne.symm h0.2)
            exact hmgf_grp g (w_f g) (pad_f g + 1) u hwf_pos fun a ha => by
              have hg : grp a = g := (Finset.mem_filter.1 ha).2
              simpa [hg] using hsub_f a (by rw [hg]; exact h0.1) (by rw [hg]; exact hwf_pos)
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2
          have hrew : ∑ g : Fin G, ∑ a ∈ A_g g,
                (if pad_f g = 0 ∨ w_f g = 0 then 0
                 else lam a * Δ
                   * (Real.exp (s * w_f g * (((pad_f g + 1 : ℕ) : ℝ) * Δ)) * M_f a - 1))
              = ∑ g : Fin G, ∑ a ∈ A_g g,
                (if pad_f (grp a) = 0 ∨ w_f (grp a) = 0 then 0
                 else lam a * (Real.exp (s * w_f (grp a)
                   * (((pad_f (grp a) + 1 : ℕ) : ℝ) * Δ)) * M_f a - 1)) * Δ :=
            Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a ha => by
              have hg : grp a = g := (Finset.mem_filter.1 ha).2
              rw [hg]; split_ifs <;> ring
          rw [hrew, hsum_part, ← Finset.sum_mul]
  let padK : ℕ → ℝ → ℝ := fun p dx => dx + if 0 < dx then (p : ℝ) * Δ else 0
  have hm_pK : ∀ p : ℕ, Measurable (padK p) := fun p =>
    measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  let incAt : Fin G → ℤ → Ω → ℝ := fun g z ω =>
    Xsum g ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - Xsum g ω (t₀ + (z : ℝ) * Δ)
  let termAt : Fin G → ℤ → Ω → ℝ := fun g z ω =>
    if z < 0 then w g * padK (pad_b g + 1) (incAt g z ω)
    else if pad_f g = 0 ∨ w_f g = 0 then 0 else w_f g * padK (pad_f g + 1) (incAt g z ω)
  let Z : ℤ → Ω → ℝ := fun z ω => ∑ g : Fin G, termAt g z ω
  have hm_inc_g : ∀ g z, Measurable (incAt g z) := fun g z =>
    ((measurable_pi_apply _).comp (hmXsum g)).sub ((measurable_pi_apply _).comp (hmXsum g))
  have hm_term : ∀ g z, Measurable (termAt g z) := fun g z => by
    dsimp only [termAt]; split_ifs
    · exact measurable_const.mul ((hm_pK _).comp (hm_inc_g g z))
    · exact measurable_const
    · exact measurable_const.mul ((hm_pK _).comp (hm_inc_g g z))
  have hmZ : ∀ z, Measurable (Z z) := fun z => Finset.measurable_sum _ fun g _ => hm_term g z
  have hind_inc_g : ∀ g : Fin G, iIndepFun (incAt g) P := by
    intro g
    have hsub : ∀ B : Finset (Fin m),
        iIndepFun (fun z ω => ∑ a ∈ B,
          (X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ))) P := by
      intro B
      induction B using Finset.induction_on with
      | empty =>
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets _
        by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i
        · have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
            Set.eq_univ_of_forall fun _ => Set.mem_iInter₂.2 fun i hi => hall i hi
          have h0 : ∀ i ∈ S, ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
            fun i hi => Set.eq_univ_of_forall fun _ => hall i hi
          simp only [Finset.sum_empty]
          rw [h1, measure_univ]
          exact (Finset.prod_eq_one fun i hi => by rw [h0 i hi, measure_univ]).symm
        · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
          have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ h => hnot (Set.mem_iInter₂.1 h i₀ hi₀)
          have h0 : ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i₀) = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ h => hnot h
          simp only [Finset.sum_empty]
          rw [h1, measure_empty]
          exact (Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])).symm
      | @insert a B ha ih =>
        let U : ℤ → Ω → ℝ := fun z ω =>
          X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ)
        let V : ℤ → Ω → ℝ := fun z ω =>
          ∑ b ∈ B, (X b ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X b ω (t₀ + (z : ℝ) * Δ))
        have hmU : ∀ z, Measurable (U z) := fun z =>
          ((measurable_pi_apply _).comp (hmX a)).sub ((measurable_pi_apply _).comp (hmX a))
        have hmV : ∀ z, Measurable (V z) := fun z => Finset.measurable_sum B fun b _ =>
          ((measurable_pi_apply _).comp (hmX b)).sub ((measurable_pi_apply _).comp (hmX b))
        have hUi : iIndepFun U P := iIndepFun_episode_grid_inc_act (hEp a) t₀ hΔ
        have hUV : IndepFun (fun ω z => U z ω) (fun ω z => V z ω) P := by
          have hdisj : Disjoint ({a} : Set (Fin m)) (B : Set (Fin m)) :=
            Set.disjoint_singleton_left.2 ha
          have hsup := indep_iSup_of_disjoint (fun b => (hmX b).comap_le)
            ((iIndepFun_iff_iIndep _ _ _).1 hind_proc) hdisj
          have hUle : MeasurableSpace.comap (fun ω z => U z ω) inferInstance
              ≤ ⨆ b ∈ ({a} : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance := by
            let mU : MeasurableSpace Ω :=
              ⨆ b ∈ ({a} : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance
            refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mU _).2 fun z => ?_)
            have hmXa : @Measurable Ω (Time → ℝ) mU _ (X a) :=
              Measurable.of_comap_le (le_iSup₂_of_le a rfl le_rfl)
            exact ((measurable_pi_apply _).comp hmXa).sub ((measurable_pi_apply _).comp hmXa)
          have hVle : MeasurableSpace.comap (fun ω z => V z ω) inferInstance
              ≤ ⨆ b ∈ (B : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance := by
            let mV : MeasurableSpace Ω :=
              ⨆ b ∈ (B : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance
            refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mV _).2 fun z => ?_)
            let _ : MeasurableSpace Ω := mV
            exact Finset.measurable_sum B fun b hb => by
              have hmXb : @Measurable Ω (Time → ℝ) mV _ (X b) :=
                Measurable.of_comap_le (le_iSup₂_of_le b hb le_rfl)
              exact ((measurable_pi_apply _).comp hmXb).sub ((measurable_pi_apply _).comp hmXb)
          exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
        have hprod := iIndepFun_prodMk (fun z => (hmU z).aemeasurable)
          (fun z => (hmV z).aemeasurable) hUi ih hUV
        have hadd := hprod.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
          (fun _ => measurable_fst.add measurable_snd)
        convert hadd using 1; funext z ω; exact Finset.sum_insert ha
    convert hsub (A_g g) using 1
    funext z ω; dsimp only [incAt, Xsum, A_g]; rw [Finset.sum_sub_distrib]
  have hindZ : iIndepFun Z P := by
    have hsub : ∀ B : Finset (Fin G), iIndepFun (fun z ω => ∑ g ∈ B, termAt g z ω) P := by
      intro B
      induction B using Finset.induction_on with
      | empty =>
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets _
        by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i
        · have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
            Set.eq_univ_of_forall fun _ => Set.mem_iInter₂.2 fun i hi => hall i hi
          have h0 : ∀ i ∈ S, ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
            fun i hi => Set.eq_univ_of_forall fun _ => hall i hi
          simp only [Finset.sum_empty]
          rw [h1, measure_univ]
          exact (Finset.prod_eq_one fun i hi => by rw [h0 i hi, measure_univ]).symm
        · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
          have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ h => hnot (Set.mem_iInter₂.1 h i₀ hi₀)
          have h0 : ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i₀) = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ h => hnot h
          simp only [Finset.sum_empty]
          rw [h1, measure_empty]
          exact (Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])).symm
      | @insert g B hg ih =>
        let U : ℤ → Ω → ℝ := termAt g
        let V : ℤ → Ω → ℝ := fun z ω => ∑ g' ∈ B, termAt g' z ω
        have hmU : ∀ z, Measurable (U z) := hm_term g
        have hmV : ∀ z, Measurable (V z) := fun z =>
          Finset.measurable_sum _ fun g' _ => hm_term g' z
        have hUi : iIndepFun U P := (hind_inc_g g).comp
          (fun z dx => if z < 0 then w g * padK (pad_b g + 1) dx
            else if pad_f g = 0 ∨ w_f g = 0 then 0 else w_f g * padK (pad_f g + 1) dx)
          fun z => by
            split_ifs
            · exact measurable_const.mul (hm_pK _)
            · exact measurable_const
            · exact measurable_const.mul (hm_pK _)
        have hUV : IndepFun (fun ω z => U z ω) (fun ω z => V z ω) P := by
          have hdisj : Disjoint ({g} : Set (Fin G)) (B : Set (Fin G)) :=
            Set.disjoint_singleton_left.2 hg
          have hsup := indep_iSup_of_disjoint (fun g' => (hmXsum g').comap_le)
            ((iIndepFun_iff_iIndep _ _ _).1 hind_Xsum) hdisj
          have hUle : MeasurableSpace.comap (fun ω z => U z ω) inferInstance
              ≤ ⨆ g' ∈ ({g} : Set (Fin G)), MeasurableSpace.comap (Xsum g') inferInstance := by
            let mU : MeasurableSpace Ω :=
              ⨆ g' ∈ ({g} : Set (Fin G)), MeasurableSpace.comap (Xsum g') inferInstance
            refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mU _).2 fun z => ?_)
            have hmXg : @Measurable Ω (Time → ℝ) mU _ (Xsum g) :=
              Measurable.of_comap_le (le_iSup₂_of_le g rfl le_rfl)
            have hmi : @Measurable Ω ℝ mU _ (incAt g z) :=
              ((measurable_pi_apply _).comp hmXg).sub ((measurable_pi_apply _).comp hmXg)
            dsimp only [U, termAt]; split_ifs
            · exact measurable_const.mul ((hm_pK _).comp hmi)
            · exact measurable_const
            · exact measurable_const.mul ((hm_pK _).comp hmi)
          have hVle : MeasurableSpace.comap (fun ω z => V z ω) inferInstance
              ≤ ⨆ g' ∈ (B : Set (Fin G)), MeasurableSpace.comap (Xsum g') inferInstance := by
            let mV : MeasurableSpace Ω :=
              ⨆ g' ∈ (B : Set (Fin G)), MeasurableSpace.comap (Xsum g') inferInstance
            refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mV _).2 fun z => ?_)
            let _ : MeasurableSpace Ω := mV
            exact Finset.measurable_sum B fun g' hg' => by
              have hmXg' : @Measurable Ω (Time → ℝ) mV _ (Xsum g') :=
                Measurable.of_comap_le (le_iSup₂_of_le g' hg' le_rfl)
              have hmi : @Measurable Ω ℝ mV _ (incAt g' z) :=
                ((measurable_pi_apply _).comp hmXg').sub ((measurable_pi_apply _).comp hmXg')
              dsimp only [termAt]; split_ifs
              · exact measurable_const.mul ((hm_pK _).comp hmi)
              · exact measurable_const
              · exact measurable_const.mul ((hm_pK _).comp hmi)
          exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
        have hprod := iIndepFun_prodMk (fun z => (hmU z).aemeasurable)
          (fun z => (hmV z).aemeasurable) hUi ih hUV
        have hadd := hprod.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
          (fun _ => measurable_fst.add measurable_snd)
        convert hadd using 1; funext z ω; exact Finset.sum_insert hg
    exact hsub Finset.univ
  have hYb_eq : ∀ k : ℕ, Y_back k = Z (-((k + 1 : ℕ) : ℤ)) := fun k => by
    funext ω; dsimp only [Y_back, Z, termAt, padK, incAt, paddedIncK]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hneg : -((k + 1 : ℕ) : ℤ) < 0 := by omega
    rw [ite_eq_left hneg]
    have h1 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ
        = t₀ + (((-((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * Δ := by push_cast; ring
    have h2 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ
        = t₀ + (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * Δ := by push_cast; ring
    rw [h1, h2]
  have hYf_eq : ∀ j : ℕ, Y_fwd j = Z (j : ℤ) := fun j => by
    funext ω; dsimp only [Y_fwd, Z, termAt, padK, incAt, paddedIncK]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hnn : ¬ ((j : ℤ) < 0) := by omega
    rw [ite_eq_right hnn]
    by_cases h0 : pad_f g = 0 ∨ w_f g = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h1 : t₀ + (j : ℝ) * Δ + Δ = t₀ + (((j : ℤ) + 1 : ℤ) : ℝ) * Δ := by push_cast; ring
      have h2 : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
      rw [h1, h2]
  have hind_Yb : iIndepFun Y_back P := by
    have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
      fun a b h => by dsimp only at h; omega
    have h1 := hindZ.precomp hinj; convert h1 using 1; funext k; exact hYb_eq k
  let Q : Ω → ℝ := fun ω => ⨆ n : ℕ, ∑ k ∈ Finset.range n, (Y_back k ω - β * Δ)
  let W_ep : Ω → ℝ := fun ω => ∑ j ∈ Finset.range M_fwd, Y_fwd j ω
  let W : Ω → ℝ := fun ω => W_ep ω + R_extra ω
  have hmQ : Measurable Q := Measurable.iSup fun n =>
    Finset.measurable_sum _ fun k _ => (hmYb k).sub measurable_const
  have hmW_ep : Measurable W_ep := Finset.measurable_sum _ fun j _ => hmYf j
  have hmW : Measurable W := hmW_ep.add hmR
  have hQ_Wep : IndepFun Q W_ep P := by
    have hdisj : Disjoint ({z : ℤ | z < 0} : Set ℤ) ({z : ℤ | 0 ≤ z} : Set ℤ) :=
      Set.disjoint_left.2 fun z (h1 : z < 0) (h2 : 0 ≤ z) => not_le.2 h1 h2
    have hsup := indep_iSup_of_disjoint (fun z => (hmZ z).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 hindZ) hdisj
    have hQ_le : MeasurableSpace.comap Q inferInstance
        ≤ ⨆ z ∈ ({z : ℤ | z < 0} : Set ℤ), MeasurableSpace.comap (Z z) inferInstance := by
      have hQ_eq : Q = fun ω => ⨆ r : ℕ,
          ∑ k ∈ Finset.range r, (Z (-((k + 1 : ℕ) : ℤ)) ω - β * Δ) := by
        funext ω; dsimp only [Q]; simp_rw [hYb_eq]
      rw [hQ_eq]
      refine measurable_iff_comap_le.1 (Measurable.iSup fun r => Finset.measurable_sum _ fun k _ =>
        (Measurable.of_comap_le (le_iSup₂_of_le (-((k + 1 : ℕ) : ℤ))
          (show (-((k + 1 : ℕ) : ℤ)) ∈ {z : ℤ | z < 0} by simp only [Set.mem_ofPred_eq]; omega)
          le_rfl)).sub measurable_const)
    have hW_le : MeasurableSpace.comap W_ep inferInstance
        ≤ ⨆ z ∈ ({z : ℤ | 0 ≤ z} : Set ℤ), MeasurableSpace.comap (Z z) inferInstance := by
      have hW_eq : W_ep = fun ω => ∑ j ∈ Finset.range M_fwd, Z (j : ℤ) ω := by
        funext ω; dsimp only [W_ep]; simp_rw [hYf_eq]
      rw [hW_eq]
      refine measurable_iff_comap_le.1 (Finset.measurable_sum _ fun j _ =>
        Measurable.of_comap_le (le_iSup₂_of_le (j : ℤ)
          (show (j : ℤ) ∈ {z : ℤ | 0 ≤ z} by simp only [Set.mem_ofPred_eq]; omega) le_rfl))
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hQ_le) hW_le
  have hQ_tail : ∀ x : ℝ, P {ω | x < Q ω} ≤ ENNReal.ofReal (Real.exp (-s * x)) := fun x => by
    by_cases hx0 : x ≤ 0
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    · push Not at hx0
      have hcovQ : {ω | x < Q ω}
          ⊆ {ω | ∃ r ≥ 1, x < ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)} := fun ω hω => by
        obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (show x < ⨆ r : ℕ,
          ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ) from hω)
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp only [Finset.range_zero, Finset.sum_empty] at hr; linarith
        · exact ⟨r, hrpos, hr⟩
      exact (measure_mono hcovQ).trans (measure_exists_partialSum_gt_le hind_Yb hmYb hs hmgf_back x)
  have hW_ep_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) := fun a b h => by dsimp only at h; omega
    have hind_Yf : iIndepFun (fun j ω => ENNReal.ofReal (Real.exp (s * Y_fwd j ω))) P := by
      have h1 := (hindZ.precomp hinj).comp (fun _ y => ENNReal.ofReal (Real.exp (s * y)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))
      convert h1 using 1; funext j ω
      exact congrArg (fun f => ENNReal.ofReal (Real.exp (s * f ω))) (hYf_eq j)
    have hprod_W : ∀ ω, ENNReal.ofReal (Real.exp (s * W_ep ω))
        = ∏ j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) := fun ω => by
      dsimp only [W_ep]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_W]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range M_fwd) _ hind_Yf
      (fun j => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmYf j))))]
    calc ∏ j ∈ Finset.range M_fwd, ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P
        ≤ ∏ _j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) :=
          Finset.prod_le_prod fun j _ => hmgf_fwd j
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
          rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_natCast_mul]; congr 2; ring
  have hm_pi_padK : ∀ (g : Fin G) (p : ℕ) (u : Time),
      Measurable fun x : Fin m → Time → ℝ =>
        paddedIncK (fun t => ∑ a ∈ A_g g, x a t) Δ p u := fun g p u => by
    have h1 : Measurable fun x : Fin m → Time → ℝ =>
        (∑ a ∈ A_g g, x a (u + Δ)) - (∑ a ∈ A_g g, x a u) :=
      (Finset.measurable_sum (A_g g) fun a _ =>
        (measurable_pi_apply (u + Δ)).comp (measurable_pi_apply a)).sub
      (Finset.measurable_sum (A_g g) fun a _ =>
        (measurable_pi_apply u).comp (measurable_pi_apply a))
    exact h1.add (Measurable.ite (measurableSet_lt measurable_const h1) measurable_const
      measurable_const)
  let φQ : (Fin m → Time → ℝ) → ℝ := fun x =>
    ⨆ n : ℕ, ∑ k ∈ Finset.range n,
      ((∑ g : Fin G, w g * paddedIncK (fun t => ∑ a ∈ A_g g, x a t) Δ (pad_b g + 1)
          (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) - β * Δ)
  let φW : (Fin m → Time → ℝ) → ℝ := fun x =>
    ∑ j ∈ Finset.range M_fwd, ∑ g : Fin G,
      if pad_f g = 0 ∨ w_f g = 0 then 0
      else w_f g * paddedIncK (fun t => ∑ a ∈ A_g g, x a t) Δ (pad_f g + 1) (t₀ + (j : ℝ) * Δ)
  have hmφQ : Measurable φQ := Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun g _ =>
      measurable_const.mul (hm_pi_padK g (pad_b g + 1) _)).sub measurable_const
  have hmφW : Measurable φW := Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun g _ => by
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (hm_pi_padK g (pad_f g + 1) _)
  have hind_Wep_R : IndepFun W_ep R_extra P := hind_R.comp hmφW measurable_id
  have hW_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂P
      ≤ ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
    have hmul : ∀ ω, ENNReal.ofReal (Real.exp (s * W ω))
        = ENNReal.ofReal (Real.exp (s * W_ep ω)) * ENNReal.ofReal (Real.exp (s * R_extra ω)) := by
      intro ω; dsimp only [W]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp_rw [hmul]
    have hm_e : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (s * z)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hsplit := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hm_e.comp hmW_ep) (hm_e.comp hmR) (hind_Wep_R.comp hm_e hm_e)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω))
            * ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P
        = (∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω)) ∂P)
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P := hsplit
      _ ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) * ENNReal.ofReal M_extra :=
          mul_le_mul' hW_ep_mgf hR_mgf
      _ = ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hind_QW : IndepFun Q W P := by
    have hQWep_R : IndepFun (fun ω => (Q ω, W_ep ω)) R_extra P :=
      hind_R.comp (hmφQ.prodMk hmφW) measurable_id
    have hQ_WepR : IndepFun Q (fun ω => (W_ep ω, R_extra ω)) P := by
      refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s1 u1 hs1 hu1 => ?_
      have _ : IsProbabilityMeasure (P.map Q) :=
        (Measure.isProbabilityMeasure_map_iff hmQ.aemeasurable).mpr inferInstance
      have _ : IsProbabilityMeasure (P.map W_ep) :=
        (Measure.isProbabilityMeasure_map_iff hmW_ep.aemeasurable).mpr inferInstance
      have _ : IsProbabilityMeasure (P.map R_extra) :=
        (Measure.isProbabilityMeasure_map_iff hmR.aemeasurable).mpr inferInstance
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hmQ.prodMk hmW_ep).aemeasurable
        hmR.aemeasurable).1 hQWep_R
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map hmQ.aemeasurable hmW_ep.aemeasurable).1
        hQ_Wep
      have h3 := (indepFun_iff_map_prod_eq_prod_map_map hmW_ep.aemeasurable hmR.aemeasurable).1
        hind_Wep_R
      let S3 : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ∈ s1 ∧ (p.1.2, p.2) ∈ u1}
      have hmS3 : MeasurableSet S3 :=
        (hs1.preimage (measurable_fst.comp measurable_fst)).inter
          (hu1.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre1 : Q ⁻¹' s1 ∩ (fun ω => (W_ep ω, R_extra ω)) ⁻¹' u1
          = (fun ω => ((Q ω, W_ep ω), R_extra ω)) ⁻¹' S3 := rfl
      rw [hpre1, ← Measure.map_apply ((hmQ.prodMk hmW_ep).prodMk hmR) hmS3, h1, h2,
        Measure.prod_apply hmS3]
      have hsec : ∀ p : ℝ × ℝ, P.map R_extra (Prod.mk p ⁻¹' S3)
          = s1.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * P.map R_extra (Prod.mk p.2 ⁻¹' u1) := by
        intro p
        by_cases hp : p.1 ∈ s1
        · rw [Set.indicator_of_mem hp, one_mul]; congr 1; ext r; simp [S3, hp]
        · rw [Set.indicator_of_notMem hp, zero_mul]
          have : Prod.mk p ⁻¹' S3 = ∅ := Set.eq_empty_of_forall_notMem fun r hr => hp hr.1
          rw [this, measure_empty]
      simp_rw [hsec]
      rw [lintegral_prod_mul (measurable_const.indicator hs1).aemeasurable
          (measurable_measure_prodMk_left hu1).aemeasurable,
        lintegral_indicator_const hs1, one_mul, ← Measure.prod_apply hu1, ← h3,
        Measure.map_apply hmQ hs1, Measure.map_apply (hmW_ep.prodMk hmR) hu1]
    exact hQ_WepR.comp measurable_id (measurable_fst.add measurable_snd)
  have hQ_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun r : ℕ =>
      ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)) := by
    have hnb : P {ω | ¬ BddAbove (Set.range fun r : ℕ =>
        ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ))} = 0 := by
      refine le_antisymm ?_ bot_le
      have hsub2 : {ω | ¬ BddAbove (Set.range fun r : ℕ =>
            ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ))}
          ⊆ ⋂ N : ℕ, {ω | ∃ r ≥ 1, ((N + 1 : ℕ) : ℝ)
              < ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)} := by
        intro ω hω; refine Set.mem_iInter.2 fun N => ?_
        have hnot : ¬ BddAbove (Set.range fun r : ℕ =>
            ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)) := hω
        rw [bddAbove_def] at hnot; push Not at hnot
        obtain ⟨_, ⟨r, rfl⟩, hgt⟩ := hnot ((N + 1 : ℕ) : ℝ)
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp only [Finset.range_zero, Finset.sum_empty] at hgt
          exact absurd hgt (not_lt.2 (by positivity))
        · exact ⟨r, hr, hgt⟩
      refine (measure_mono hsub2).trans (le_of_forall_pos_le_add fun ε hε => ?_)
      rw [zero_add]
      have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-s * ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => Real.exp (-s * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
              (tendsto_add_atTop_nat 1)).const_mul_atTop_of_neg (show -s < 0 by linarith))
        simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
      obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 htend ε hε
      exact (measure_mono (Set.iInter_subset _ N)).trans
        ((measure_exists_partialSum_gt_le hind_Yb hmYb hs hmgf_back _).trans (hN N le_rfl))
    exact ae_iff.2 hnb
  have hcov : {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ g : Fin G, w g * ∑ k ∈ Finset.range m_back,
                activeCellDur (Xsum g ω) Δ (pad_b g) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + (∑ g : Fin G, w_f g * ∑ j ∈ Finset.range M_fwd,
                activeCellDur (Xsum g ω) Δ (pad_f g) (t₀ + (j : ℝ) * Δ))
            + R_extra ω}
      ≤ᵐ[P] {ω | T - padOh < Q ω + W ω} := by
    filter_upwards [hQ_bdd] with ω hbdd ⟨m_back, hlt⟩
    have hsep_g : ∀ g : Fin G,
        w g * (∑ k ∈ Finset.range m_back,
            activeCellDur (Xsum g ω) Δ (pad_b g) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
          + w_f g * (∑ j ∈ Finset.range M_fwd,
            activeCellDur (Xsum g ω) Δ (pad_f g) (t₀ + (j : ℝ) * Δ))
        ≤ w g * backlogPot (Xsum g ω) Δ (t₀ - (m_back : ℝ) * Δ)
          + w g * (∑ k ∈ Finset.range m_back,
              paddedIncK (Xsum g ω) Δ (pad_b g + 1) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
          + (if pad_f g = 0 ∨ w_f g = 0 then 0 else w_f g * ∑ j ∈ Finset.range M_fwd,
              paddedIncK (Xsum g ω) Δ (pad_f g + 1) (t₀ + (j : ℝ) * Δ))
          + (if pad_f g = 0 ∨ w_f g = 0 then 0 else w_f g * ((pad_f g - 1 : ℕ) : ℝ) * Δ)
          + w g * ((pad_b g - 1 : ℕ) : ℝ) * Δ := fun g => by
      have hw0 : 0 ≤ w g := by linarith [hw g]
      have hback_eq : ∑ k ∈ Finset.range m_back,
            paddedIncK (Xsum g ω) Δ (pad_b g + 1) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
          = ∑ k ∈ Finset.range m_back,
              paddedIncK (Xsum g ω) Δ (pad_b g + 1) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := by
        rw [← Finset.sum_range_reflect
          (fun k => paddedIncK (Xsum g ω) Δ (pad_b g + 1) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) m_back]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        congr 1; have hsub : m_back - 1 - k + 1 = m_back - k := by omega
        rw [hsub, Nat.cast_sub hk'.le]; ring
      have hb_sum := activeCellDur_sum_add_pot_le (hXsum_mono g ω) (hXsum_rc g ω)
        (t₀ - (m_back : ℝ) * Δ) hΔ (pad_b g) m_back
      have ht0 : t₀ - (m_back : ℝ) * Δ + (m_back : ℝ) * Δ = t₀ := by ring
      rw [ht0, hback_eq] at hb_sum
      have hb_pot_le : actPot (Xsum g ω) Δ (pad_b g) (t₀ - (m_back : ℝ) * Δ)
          ≤ backlogPot (Xsum g ω) Δ (t₀ - (m_back : ℝ) * Δ)
            + ((pad_b g - 1 : ℕ) : ℝ) * Δ := by
        unfold actPot backlogPot
        by_cases hbm : 0 < backlogM (Xsum g ω) (t₀ - (m_back : ℝ) * Δ)
        · rw [ite_eq_left hbm]
          have hrc : (remAct (Xsum g ω) Δ (pad_b g) (t₀ - (m_back : ℝ) * Δ) : ℝ)
              ≤ (pad_b g : ℝ) := by exact_mod_cast remAct_le _ _ _ _
          have hp1 : ((pad_b g - 1 : ℕ) : ℝ) + 1 = (pad_b g : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (hpad_b g)
          nlinarith [mul_le_mul_of_nonneg_right hrc hΔ.le]
        · rw [ite_eq_right hbm, add_zero]
          have hrc : (remAct (Xsum g ω) Δ (pad_b g) (t₀ - (m_back : ℝ) * Δ) : ℝ)
              ≤ ((pad_b g - 1 : ℕ) : ℝ) := by
            exact_mod_cast remAct_le_pred_of_not_pos hbm
          linarith [mul_le_mul_of_nonneg_right hrc hΔ.le]
      have hwb_sum := mul_le_mul_of_nonneg_left hb_sum hw0
      have hbm0 : 0 ≤ backlogM (Xsum g ω) t₀ := backlogM_nonneg (hXsum_rc g ω) t₀
      have hap0 : 0 ≤ actPot (Xsum g ω) Δ (pad_b g) t₀ := by
        unfold actPot; exact add_nonneg hbm0 (by positivity)
      by_cases hpf0 : pad_f g = 0
      · have hfl0 : ∀ j, activeCellDur (Xsum g ω) Δ 0 (t₀ + (j : ℝ) * Δ) = 0 := fun j => by
          unfold activeCellDur; simp
        simp only [hpf0, true_or, ↓reduceIte, hfl0, Finset.sum_const_zero, mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left hb_pot_le hw0]
      · by_cases hwfz : w_f g = 0
        · simp only [hpf0, hwfz, or_true, ↓reduceIte, zero_mul, add_zero]
          nlinarith [mul_le_mul_of_nonneg_left hb_pot_le hw0]
        · simp only [hpf0, hwfz, or_self, ↓reduceIte]
          have hf_sum := activeCellDur_sum_le (hXsum_mono g ω) (hXsum_rc g ω)
            t₀ hΔ (pad_f g) M_fwd
          have hwf_sum := mul_le_mul_of_nonneg_left hf_sum (hwf0 g)
          have hcancel : w_f g * actPot (Xsum g ω) Δ (pad_f g) t₀
              ≤ w g * actPot (Xsum g ω) Δ (pad_b g) t₀ + w_f g * ((pad_f g - 1 : ℕ) : ℝ) * Δ := by
            by_cases hbm_t0 : 0 < backlogM (Xsum g ω) t₀
            · have hra_b : remAct (Xsum g ω) Δ (pad_b g) t₀ = pad_b g :=
                remAct_eq_self_of_pos (hpad_b g) hbm_t0
              have hra_f : (remAct (Xsum g ω) Δ (pad_f g) t₀ : ℝ) ≤ (pad_f g : ℝ) := by
                exact_mod_cast remAct_le _ _ _ _
              have hpf_ge1 : 1 ≤ pad_f g := Nat.pos_of_ne_zero hpf0
              have hpf_eq : ((pad_f g - 1 : ℕ) : ℝ) + 1 = (pad_f g : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hpf_ge1
              have hpb_ge1 : (1 : ℝ) ≤ (pad_b g : ℝ) := by exact_mod_cast hpad_b g
              have h1 : actPot (Xsum g ω) Δ (pad_f g) t₀
                  ≤ backlogM (Xsum g ω) t₀ + (pad_f g : ℝ) * Δ := by
                unfold actPot; linarith [mul_le_mul_of_nonneg_right hra_f hΔ.le]
              have h2 : actPot (Xsum g ω) Δ (pad_b g) t₀
                  = backlogM (Xsum g ω) t₀ + (pad_b g : ℝ) * Δ := by
                unfold actPot; rw [hra_b]
              have h3 := mul_le_mul_of_nonneg_left h1 (hwf0 g)
              have h4 : w_f g * backlogM (Xsum g ω) t₀ ≤ w g * backlogM (Xsum g ω) t₀ :=
                mul_le_mul_of_nonneg_right (hwf_le g) hbm0
              have h5 : w_f g * Δ ≤ w g * ((pad_b g : ℝ) * Δ) := by
                calc w_f g * Δ ≤ w g * Δ := mul_le_mul_of_nonneg_right (hwf_le g) hΔ.le
                  _ ≤ w g * ((pad_b g : ℝ) * Δ) :=
                      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΔ.le hpb_ge1) hw0
              rw [← hpf_eq] at h3; rw [h2]; linarith [h3, h4, h5]
            · have hbm_eq0 : backlogM (Xsum g ω) t₀ = 0 := le_antisymm (not_lt.1 hbm_t0) hbm0
              have hra_f : (remAct (Xsum g ω) Δ (pad_f g) t₀ : ℝ) ≤ ((pad_f g - 1 : ℕ) : ℝ) := by
                exact_mod_cast remAct_le_pred_of_not_pos hbm_t0
              have hap_f_le : actPot (Xsum g ω) Δ (pad_f g) t₀ ≤ ((pad_f g - 1 : ℕ) : ℝ) * Δ := by
                unfold actPot; rw [hbm_eq0, zero_add]
                exact mul_le_mul_of_nonneg_right hra_f hΔ.le
              have h1 := mul_le_mul_of_nonneg_left hap_f_le (hwf0 g)
              have h2 : 0 ≤ w g * actPot (Xsum g ω) Δ (pad_b g) t₀ := mul_nonneg hw0 hap0
              nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hb_pot_le hw0]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun g _ => hsep_g g
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hYb_eq' : ∑ g : Fin G, w g * ∑ k ∈ Finset.range m_back,
          paddedIncK (Xsum g ω) Δ (pad_b g + 1) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
        = ∑ k ∈ Finset.range m_back, Y_back k ω := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hYf_eq' : ∑ g : Fin G, (if pad_f g = 0 ∨ w_f g = 0 then 0
          else w_f g * ∑ j ∈ Finset.range M_fwd,
            paddedIncK (Xsum g ω) Δ (pad_f g + 1) (t₀ + (j : ℝ) * Δ))
        = W_ep ω := by
      dsimp only [W_ep, Y_fwd]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> [simp; rw [Finset.mul_sum]]
    rw [hYb_eq', hYf_eq'] at hsum
    have hpad_ge1 : ∀ (g : Fin G) (u : Time),
        paddedInc1 (Xsum g ω) Δ u ≤ paddedIncK (Xsum g ω) Δ (pad_b g + 1) u := fun g u => by
      unfold paddedInc1 paddedIncK
      split_ifs
      · have h1 : (1 : ℝ) ≤ ((pad_b g + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (pad_b g)
        nlinarith
      · exact le_rfl
    have hY_ge : ∀ k : ℕ,
        ∑ g : Fin G, (w g / β) * paddedInc1 (Xsum g ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) - 1 * Δ
          ≤ (Y_back k ω - β * Δ) / β := fun k => by
      have h1 : ∑ g : Fin G, (w g / β) * paddedInc1 (Xsum g ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
          ≤ Y_back k ω / β := by
        dsimp only [Y_back]; rw [Finset.sum_div]
        refine Finset.sum_le_sum fun g _ => ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpad_ge1 g _) (by linarith [hw g])) hβ.le
      rw [sub_div, mul_div_cancel_left₀ _ hβ.ne']; linarith
    have hβsum : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)
        = (∑ k ∈ Finset.range m_back, Y_back k ω) - β * ((m_back : ℝ) * Δ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    set lhs : ℝ := T
      - (∑ g : Fin G, if pad_f g = 0 ∨ w_f g = 0 then 0 else w_f g * ((pad_f g - 1 : ℕ) : ℝ) * Δ)
      - (∑ g : Fin G, w g * ((pad_b g - 1 : ℕ) : ℝ) * Δ) - W ω
    have hgt_raw : lhs
        < (∑ g : Fin G, w g * backlogPot (Xsum g ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by
      dsimp only [lhs, W]; linarith
    have hw_div : ∀ g : Fin G, 1 ≤ w g / β := fun g => (one_le_div hβ).2 (hw g)
    by_cases hpot_pos : 0 < ∑ g : Fin G, w g * backlogPot (Xsum g ω) Δ (t₀ - (m_back : ℝ) * Δ)
    · by_cases halready : lhs ≤ ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)
      · have hle : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) ≤ Q ω := le_ciSup hbdd m_back
        dsimp only [lhs, padOh] at halready ⊢; linarith [mul_pos hβ hΔ]
      · push Not at halready
        set t_s : Time := t₀ - (m_back : ℝ) * Δ
        have hgt_ts : (lhs - ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)) / β
            < (∑ g : Fin G, (w g / β) * backlogPot (Xsum g ω) Δ (t_s - (0 : ℕ) * Δ))
              + ∑ k ∈ Finset.range 0,
                  ((∑ g : Fin G, (w g / β) * paddedInc1 (Xsum g ω) Δ
                      (t_s - ((k + 1 : ℕ) : ℝ) * Δ)) - 1 * Δ) := by
          simp only [Nat.cast_zero, zero_mul, sub_zero, Finset.range_zero, Finset.sum_empty,
            add_zero]
          rw [div_lt_iff₀ hβ]
          have hpot_eq : (∑ g : Fin G, (w g / β) * backlogPot (Xsum g ω) Δ t_s) * β
              = ∑ g : Fin G, w g * backlogPot (Xsum g ω) Δ t_s := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by field_simp [hβ.ne']
          rw [hpot_eq]; exact sub_lt_iff_lt_add.2 hgt_raw
        obtain ⟨n', -, hn'_gt⟩ := weighted_backlogM_past_absorb (fun g => hXsum_mono g ω)
          (fun g => hXsum_rc g ω) hw_div t_s hΔ le_rfl 0 hgt_ts
        have htail_le : β * ∑ k ∈ Finset.range n',
              ((∑ g : Fin G, (w g / β) * paddedInc1 (Xsum g ω) Δ
                  (t_s - ((k + 1 : ℕ) : ℝ) * Δ)) - 1 * Δ)
            ≤ ∑ k ∈ Finset.Ico m_back (m_back + n'), (Y_back k ω - β * Δ) := by
          have hshift : ∑ k ∈ Finset.Ico m_back (m_back + n'), (Y_back k ω - β * Δ)
              = ∑ k ∈ Finset.range n', (Y_back (m_back + k) ω - β * Δ) := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          rw [hshift, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hpt_eq : t_s - ((k + 1 : ℕ) : ℝ) * Δ = t₀ - ((m_back + k + 1 : ℕ) : ℝ) * Δ := by
            dsimp only [t_s]; push_cast; ring
          rw [hpt_eq]
          have hmul := mul_le_mul_of_nonneg_left (hY_ge (m_back + k)) hβ.le
          rwa [mul_div_cancel₀ _ hβ.ne'] at hmul
        have hmul_gt := mul_lt_mul_of_pos_left hn'_gt hβ
        rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at hmul_gt
        have hjoin : ∑ k ∈ Finset.range (m_back + n'), (Y_back k ω - β * Δ)
            = (∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ))
              + ∑ k ∈ Finset.Ico m_back (m_back + n'), (Y_back k ω - β * Δ) :=
          (Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m_back n')).symm
        have hle_Q : ∑ k ∈ Finset.range (m_back + n'), (Y_back k ω - β * Δ) ≤ Q ω :=
          le_ciSup hbdd (m_back + n')
        dsimp only [lhs, padOh] at hmul_gt ⊢
        linarith
    · have hpot_le0 : ∑ g : Fin G, w g * backlogPot (Xsum g ω) Δ (t₀ - (m_back : ℝ) * Δ) ≤ 0 :=
        not_lt.1 hpot_pos
      have hle_Q : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) ≤ Q ω := le_ciSup hbdd m_back
      dsimp only [lhs, padOh] at hgt_raw ⊢
      have : 0 ≤ β * Δ := mul_nonneg hβ.le hΔ.le
      linarith
  refine (measure_mono_ae hcov).trans ?_
  refine (measure_lindley_add_after_gt_le hind_QW hmQ hmW (by positivity) hQ_tail hW_mgf
    (T - padOh)).trans_eq ?_
  congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end GroupedDrain

end Unisono.Solutions.Adaptive
