/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.NewGround

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-- Step `k` is a `GoodStep` when `k ≥ 1` and both `k - 1` and `k` break new ground. -/
def GoodStep (plays : ℕ → Option ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ NewGround plays (k - 1) ∧ NewGround plays k

open Classical in
/-- Cardinality of steps `k < K` that are not `GoodStep` is bounded linearly by
`missedBefore plays (K + 1)`. -/
theorem card_not_goodStep_le {plays : ℕ → Option ℝ} {s : ℝ} (hs : 0 < s)
    (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 → x + s ≤ y)
    (K : ℕ) :
    (((Finset.range K).filter fun k => ¬ GoodStep plays k).card : ℝ)
      ≤ 1 + 2 * (2 + 1 / s) * (missedBefore plays (K + 1) : ℝ) := by
  set badNG := (Finset.range K).filter fun k => ¬ NewGround plays k
  have hsub : ((Finset.range K).filter fun k => ¬ GoodStep plays k)
      ⊆ {0} ∪ badNG ∪ badNG.image (· + 1) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    by_cases hk0 : k = 0
    · exact Or.inl (Or.inl hk0)
    · by_cases hng : NewGround plays k
      · right
        have hklt : k < K := Finset.mem_range.mp hk.1
        have hprev : ¬ NewGround plays (k - 1) := fun hp => hk.2 ⟨Nat.pos_of_ne_zero hk0, hp, hng⟩
        refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev⟩, by omega⟩
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hk.1, hng⟩))
  have hcard_le : ((Finset.range K).filter fun k => ¬ GoodStep plays k).card
      ≤ 1 + 2 * badNG.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({0} ∪ badNG) (badNG.image (· + 1))
    have h3 := Finset.card_union_le {0} badNG
    have h4 := Finset.card_image_le (f := (· + 1)) (s := badNG)
    simp only [Finset.card_singleton] at h3
    omega
  -- Relate `badNG.card` to `K - newGroundCount plays 0 K`.
  have hng_card : ∀ n : ℕ, ((Finset.range n).filter fun k => NewGround plays k).card
      = newGroundCount plays 0 n := by
    intro n
    induction n with
    | zero => simp [newGroundCount]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hng : NewGround plays n
      · rw [ite_eq_left hng, Finset.card_insert_of_notMem (by simp), ih,
          newGroundCount_succ_of ⟨Nat.zero_le n, hng⟩]
      · rw [ite_eq_right hng, ih, newGroundCount_succ_of_not fun h => hng h.2]
  have hbad_eq : badNG.card + newGroundCount plays 0 K = K := by
    rw [← hng_card K]
    dsimp only [badNG]
    have := Finset.sum_filter_add_sum_filter_not (Finset.range K)
      (fun k => NewGround plays k) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at this
    omega
  have hadd := newGroundCount_add_replay (plays := plays) (a := 0) K (Nat.zero_le K)
  have hcont0 : continuousBefore plays 0 = 0 := rfl
  have hrep0 : replayBefore plays 0 = 0 := rfl
  rw [hcont0, hrep0, add_zero, add_zero] at hadd
  have hnc : (K : ℝ) ≤ (continuousBefore plays K : ℝ) + (missedBefore plays K : ℝ)
      + (missedBefore plays (K + 1) : ℝ) := by
    exact_mod_cast le_continuousBefore_add plays K
  have hmono : (missedBefore plays K : ℝ) ≤ (missedBefore plays (K + 1) : ℝ) := by
    exact_mod_cast missedBefore_mono plays (Nat.le_succ K)
  have hrep := replay_le_missed hpos hslow K
  have hdebt := getD_lastPlayed_le_maxPlayed plays (K + 1)
  have hreplay : (replayBefore plays K : ℝ) ≤ 1 / s * (missedBefore plays (K + 1) : ℝ) := by
    have h1 : s * (replayBefore plays K : ℝ) ≤ (missedBefore plays (K + 1) : ℝ) := by linarith
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]
    linarith
  have hbadR : (badNG.card : ℝ) ≤ (2 + 1 / s) * (missedBefore plays (K + 1) : ℝ) := by
    have he1 : (badNG.card : ℝ) + (newGroundCount plays 0 K : ℝ) = (K : ℝ) := by exact_mod_cast hbad_eq
    have he2 : (newGroundCount plays 0 K : ℝ) + (replayBefore plays K : ℝ)
        = (continuousBefore plays K : ℝ) := by exact_mod_cast hadd
    linarith
  have hcardR : (((Finset.range K).filter fun k => ¬ GoodStep plays k).card : ℝ)
      ≤ 1 + 2 * (badNG.card : ℝ) := by exact_mod_cast hcard_le
  linarith

end Unisono.Spec.Streaming
