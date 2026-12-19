/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.FrameArrival

/-!
# Separating missed samples and discontinuities during a stall

`Unisono.Spec.Stall.stall_le_of_le` bounds `M + s * (D + 1)` from below by
the excess duration `Δ` of a quiet stretch over the buffered room, where `M`
is the number of missed samples and `D` is the number of discontinuities.
Using that inequality alone forces taking the smaller weight `min wM (wD / s)`,
losing almost all of `wD` when a single glitch costs much more than one
missed sample (`wD ≫ wM`).

This file proves the complementary lower bound on discontinuities directly:

* `one_le_discontinuities_of_stall`: if playback was active immediately
  before a stretch whose minimum advance `s * (K + 1 - k₀)` strictly exceeds
  the remaining room `P - x₀`, then playback must break at least once in
  `[k₀ - 1, K)`, so `1 ≤ D`.
* `weighted_stall_ge_of_le`: combining both bounds gives, for ALL weights
  `wM, wD ≥ 0` and any active stretch with `Δ > 0`,
  `wD + min wM (wD / s) * max (Δ - 2 * s) 0 ≤ wM * M + wD * D`.
  When `wD ≥ s * wM` this captures both `wD` and `wM` at full strength.
* `Solution.weighted_stall_ge_of_quiet`: the corresponding bound for any
  quiet network stretch of a solution carrying frames on sender links.
-/

@[expose] public noncomputable section

namespace Unisono.Spec

open scoped NNReal

variable {plays : ℕ → Option ℝ}

/-- If playback was active at `k₀ - 1` with position `x₀`, every position
played in `[k₀, K]` is at most `P`, every continuous step advances by at
least `s`, and `P - x₀ < s * (K + 1 - k₀)`, then at least one discontinuity
occurs in `[k₀ - 1, K)`. -/
theorem one_le_discontinuities_of_stall {s : ℝ}
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + s ≤ y)
    {k₀ K : ℕ} (hk₀ : 1 ≤ k₀) (hK : k₀ ≤ K) {P x₀ : ℝ}
    (hprev : plays (k₀ - 1) = some x₀)
    (hP : ∀ k, k₀ ≤ k → k ≤ K → ∀ x, plays k = some x → x ≤ P)
    (hexcess : P - x₀ < s * ((K : ℝ) + 1 - k₀)) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.Ico (k₀ - 1) K, (discontinuityAt plays k : ℝ) := by
  by_contra hlt
  have hsum_zero : ∑ k ∈ Finset.Ico (k₀ - 1) K, discontinuityAt plays k = 0 := by
    have h1 : ((∑ k ∈ Finset.Ico (k₀ - 1) K, discontinuityAt plays k : ℕ) : ℝ) < 1 := by
      push_cast
      exact not_le.mp hlt
    exact Nat.lt_one_iff.mp (by exact_mod_cast h1)
  have hzero : ∀ k ∈ Finset.Ico (k₀ - 1) K, discontinuityAt plays k = 0 :=
    Finset.sum_eq_zero_iff.mp hsum_zero
  -- By induction, playback stays continuous from `k₀ - 1` through `K`.
  have hcont : ∀ j, k₀ - 1 ≤ j → j ≤ K →
      ∃ x, plays j = some x ∧ x₀ + s * ((j : ℝ) - ((k₀ - 1 : ℕ) : ℝ)) ≤ x := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      exact ⟨x₀, hprev, by simp⟩
    | succ j hj1 ih =>
      intro hjK
      obtain ⟨x, hx, hxb⟩ := ih (Nat.le_of_succ_le hjK)
      have hdisc0 : discontinuityAt plays j = 0 :=
        hzero j (Finset.mem_Ico.mpr ⟨hj1, hjK⟩)
      have hpc : PlaysContinuously plays j := by
        classical
        unfold discontinuityAt at hdisc0
        by_contra hnc
        have hsome : (plays j).isSome := by simp [hx]
        rw [ite_eq_left ⟨hsome, hnc⟩] at hdisc0
        exact Nat.one_ne_zero hdisc0
      obtain ⟨x', y, hx', hy, hxy, hyx⟩ := hpc
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      have hadv := hslow j x y hx hy hxy hyx
      refine ⟨y, hy, ?_⟩
      push_cast
      linarith
  obtain ⟨xK, hxK, hxKb⟩ := hcont K (by omega) le_rfl
  have hKP : xK ≤ P := hP K hK le_rfl xK hxK
  have hcast : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
    rw [Nat.cast_sub hk₀, Nat.cast_one]
  rw [hcast] at hxKb
  linarith

/-- **Combined missed-sample and discontinuity lower bound.** For any weights
`wM, wD ≥ 0` and minimum continuous advance `0 < s ≤ 1`:
1. Always, `min wM (wD / s) * max (Δ - s) 0 ≤ wM * M + wD * D_[k₀, K)`.
2. When playback was active at `k₀ - 1` (`1 ≤ k₀`) and `0 < Δ`,
   `wD + min wM (wD / s) * max (Δ - 2 * s) 0 ≤ wM * M + wD * D_[k₀ - 1, K)`. -/
theorem weighted_stall_ge_of_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + s ≤ y)
    {k₀ K : ℕ} (hK : k₀ ≤ K) {P : ℝ} (hx₀ : (lastPlayed plays k₀).getD 0 ≤ P)
    (hP : ∀ k, k₀ ≤ k → k ≤ K → ∀ x, plays k = some x → x ≤ P)
    (wM wD : ℝ≥0) :
    let Δ := s * ((K : ℝ) + 1 - k₀) - (P - (lastPlayed plays k₀).getD 0)
    let M := ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt plays k : ℝ)
    let D := ∑ k ∈ Finset.Ico k₀ K, (discontinuityAt plays k : ℝ)
    min (wM : ℝ) ((wD : ℝ) / s) * max (Δ - s) 0 ≤ (wM : ℝ) * M + (wD : ℝ) * D
    ∧ (1 ≤ k₀ → (plays (k₀ - 1)).isSome → 0 < Δ →
        (wD : ℝ) + min (wM : ℝ) ((wD : ℝ) / s) * max (Δ - 2 * s) 0
          ≤ (wM : ℝ) * M
            + (wD : ℝ) * ∑ k ∈ Finset.Ico (k₀ - 1) K, (discontinuityAt plays k : ℝ)) := by
  have hstall := stall_le_of_le hs0.le hs1 hpos hslow hK hx₀ hP
  set Δ := s * ((K : ℝ) + 1 - k₀) - (P - (lastPlayed plays k₀).getD 0)
  set M := ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt plays k : ℝ)
  set D := ∑ k ∈ Finset.Ico k₀ K, (discontinuityAt plays k : ℝ)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hwM : (0 : ℝ) ≤ wM := wM.coe_nonneg
  have hwD : (0 : ℝ) ≤ wD := wD.coe_nonneg
  have hmin0 : 0 ≤ min (wM : ℝ) ((wD : ℝ) / s) := le_min hwM (div_nonneg hwD hs0.le)
  have hminM : min (wM : ℝ) ((wD : ℝ) / s) ≤ wM := min_le_left _ _
  have hminD : min (wM : ℝ) ((wD : ℝ) / s) * s ≤ wD := by
    have h1 := min_le_right (wM : ℝ) ((wD : ℝ) / s)
    exact (mul_le_mul_of_nonneg_right h1 hs0.le).trans_eq (div_mul_cancel₀ _ hs0.ne')
  constructor
  · by_cases hΔ : 0 ≤ Δ - s
    · rw [max_eq_left hΔ]
      have hMD : Δ - s ≤ M + s * D := by linarith
      calc min (wM : ℝ) ((wD : ℝ) / s) * (Δ - s)
          ≤ min (wM : ℝ) ((wD : ℝ) / s) * (M + s * D) :=
            mul_le_mul_of_nonneg_left hMD hmin0
        _ = min (wM : ℝ) ((wD : ℝ) / s) * M + (min (wM : ℝ) ((wD : ℝ) / s) * s) * D := by ring
        _ ≤ (wM : ℝ) * M + (wD : ℝ) * D :=
            add_le_add (mul_le_mul_of_nonneg_right hminM hM0)
              (mul_le_mul_of_nonneg_right hminD hD0)
    · rw [max_eq_right (not_le.mp hΔ).le, mul_zero]
      positivity
  · intro hk₀ hsome hΔpos
    obtain ⟨x₀, hx₀_eq⟩ := Option.isSome_iff_exists.mp hsome
    have hlast : lastPlayed plays k₀ = some x₀ := by
      have hk : k₀ = (k₀ - 1) + 1 := by omega
      rw [hk, lastPlayed_succ_some hx₀_eq]
    have hget : (lastPlayed plays k₀).getD 0 = x₀ := by simp [hlast]
    set D' := ∑ k ∈ Finset.Ico (k₀ - 1) K, (discontinuityAt plays k : ℝ)
    have hD'ge1 : 1 ≤ D' :=
      one_le_discontinuities_of_stall hslow hk₀ hK hx₀_eq hP (by linarith [hget])
    have hDD' : D ≤ D' := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    have hD'ge : 0 ≤ D' - 1 := by linarith
    by_cases hΔ2 : 0 ≤ Δ - 2 * s
    · rw [max_eq_left hΔ2]
      have hMD' : Δ - 2 * s ≤ M + s * (D' - 1) := by nlinarith
      calc (wD : ℝ) + min (wM : ℝ) ((wD : ℝ) / s) * (Δ - 2 * s)
          ≤ (wD : ℝ) + min (wM : ℝ) ((wD : ℝ) / s) * (M + s * (D' - 1)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hMD' hmin0)
        _ = (wD : ℝ) + min (wM : ℝ) ((wD : ℝ) / s) * M
              + (min (wM : ℝ) ((wD : ℝ) / s) * s) * (D' - 1) := by ring
        _ ≤ (wD : ℝ) + (wM : ℝ) * M + (wD : ℝ) * (D' - 1) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hminM hM0))
              (mul_le_mul_of_nonneg_right hminD hD'ge)
        _ = (wM : ℝ) * M + (wD : ℝ) * D' := by ring
    · rw [max_eq_right (not_le.mp hΔ2).le, mul_zero, add_zero]
      have h1 : (wD : ℝ) ≤ (wD : ℝ) * D' := by nlinarith
      nlinarith

/-- **Combined missed-sample and discontinuity lower bound for a quiet
stretch of a solution carrying frames on sender links.** -/
theorem Solution.weighted_stall_ge_of_quiet {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender) {r : Fin R}
    (hr : w.host r ≠ w.sender) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hslow : ∀ k x y, σ.plays w lookahead r k = some x →
      σ.plays w lookahead r (k + 1) = some y → x < y → y < x + 2 → x + s ≤ y)
    {t₀ e : Time}
    (hquiet : ∀ u q a, t₀ ≤ u → w.network.deliver w.sender (w.host r) u q = some a → e ≤ a)
    {c β k₀ K : ℕ} (hK : k₀ ≤ K) (hKβ : K < (w.speaker r).first (β + 1))
    (hc : t₀ ≤ w.source.handed c) (hβ : (w.speaker r).asked β ≤ e)
    (wM wD : ℝ≥0) :
    let P := (w.source.first c : ℝ) - ((lookahead : ℕ) : ℝ)
    let room := max (P - (lastPlayed (σ.plays w lookahead r) k₀).getD 0) 0
    let Δ := s * ((K : ℝ) + 1 - k₀) - room
    let M := ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt (σ.plays w lookahead r) k : ℝ)
    let D := ∑ k ∈ Finset.Ico k₀ K, (discontinuityAt (σ.plays w lookahead r) k : ℝ)
    min (wM : ℝ) ((wD : ℝ) / s) * max (Δ - s) 0 ≤ (wM : ℝ) * M + (wD : ℝ) * D
    ∧ (1 ≤ k₀ → (σ.plays w lookahead r (k₀ - 1)).isSome → 0 < Δ →
        (wD : ℝ) + min (wM : ℝ) ((wD : ℝ) / s) * max (Δ - 2 * s) 0
          ≤ (wM : ℝ) * M
            + (wD : ℝ) * ∑ k ∈ Finset.Ico (k₀ - 1) K,
                (discontinuityAt (σ.plays w lookahead r) k : ℝ)) := by
  classical
  let E : H → Time → Time := fun h T => if h = w.host r then quietBound t₀ e T else T
  have hE : ∀ h u q a, w.network.deliver w.sender h u q = some a → ∀ T ≤ u, E h T ≤ a := by
    intro h u q a ha T hT
    have hafter : u < a := w.network.after _ _ _ _ _ ha
    by_cases hh : h = w.host r
    · simp only [E, hh, ite_true]
      subst hh
      unfold quietBound
      split_ifs with h1
      · linarith
      · exact max_le (by linarith) (hquiet u q a ((not_lt.mp h1).trans hT) ha)
    · simp only [E, hh, ite_false]
      linarith
  have hle : ∀ h T, T ≤ E h T := fun h T => by
    by_cases hh : h = w.host r
    · simp only [E, hh, ite_true]; exact le_quietBound t₀ e T
    · simp only [E, hh, ite_false]; exact le_rfl
  have hmono : ∀ h, Monotone (E h) := fun h => by
    by_cases hh : h = w.host r
    · simp only [E, hh, ite_true]; exact quietBound_mono t₀ e
    · simp only [E, hh, ite_false]; exact monotone_id
  have hcE : (w.speaker r).asked β ≤ E (w.host r) (w.source.handed c) := by
    simp only [E, ite_true]
    exact hβ.trans (le_quietBound_of_le hc)
  have hnn : ∀ k x, σ.plays w lookahead r k = some x → 0 ≤ x := fun k x hx =>
    (σ.earliest_lt_asked_of_plays w lookahead hE hle hframes hr hx).1
  have hle' : ∀ k, k ≤ K → ∀ x, σ.plays w lookahead r k = some x →
      x ≤ (w.source.first c : ℝ) - ((lookahead : ℕ) : ℝ) := fun k hk x hx =>
    σ.le_of_plays_before_earliest w lookahead hE hle hmono hframes hr hcE
      (lt_of_le_of_lt hk hKβ) hx
  set P := (w.source.first c : ℝ) - ((lookahead : ℕ) : ℝ)
  by_cases hP0 : 0 ≤ P
  · have hx₀ : (lastPlayed (σ.plays w lookahead r) k₀).getD 0 ≤ P := by
      cases hl : lastPlayed (σ.plays w lookahead r) k₀ with
      | none => simpa using hP0
      | some x =>
        obtain ⟨ht, hx⟩ := lastPlayed_some hl
        simp only [Option.getD_some]
        exact hle' _ (by omega) x hx
    have hmax : max (P - (lastPlayed (σ.plays w lookahead r) k₀).getD 0) 0
        = P - (lastPlayed (σ.plays w lookahead r) k₀).getD 0 := max_eq_left (by linarith)
    have hmain := weighted_stall_ge_of_le hs0 hs1 hnn hslow hK hx₀
      (fun k _ hkK x hx => hle' k hkK x hx) wM wD
    simpa only [hmax] using hmain
  · -- Nothing can be played up to `K`; every sample in `[k₀, K]` is missed, and `plays (k₀ - 1) = none`.
    have hnone : ∀ k, k ≤ K → σ.plays w lookahead r k = none := by
      intro k hk
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      exact hP0 ((hnn k x hx).trans (hle' k hk x hx))
    have hM : ∑ k ∈ Finset.Ico k₀ (K + 1), (missedAt (σ.plays w lookahead r) k : ℝ)
        = (K : ℝ) + 1 - k₀ := by
      have hone : ∀ k ∈ Finset.Ico k₀ (K + 1),
          (missedAt (σ.plays w lookahead r) k : ℝ) = 1 := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [missedAt_of_none (hnone k (Nat.lt_succ_iff.mp hk.2))]
        norm_num
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.le_succ_of_le hK)]
      push_cast
      ring
    constructor
    · rw [hM]
      have hmin0 : 0 ≤ min (wM : ℝ) ((wD : ℝ) / s) :=
        le_min wM.coe_nonneg (div_nonneg wD.coe_nonneg hs0.le)
      have hminM : min (wM : ℝ) ((wD : ℝ) / s) ≤ wM := min_le_left _ _
      have hD0 : (0 : ℝ) ≤ ∑ k ∈ Finset.Ico k₀ K,
          (discontinuityAt (σ.plays w lookahead r) k : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hn0 : 0 ≤ (K : ℝ) + 1 - k₀ := by
        have : (k₀ : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have hrm0 : 0 ≤ max (P - (lastPlayed (σ.plays w lookahead r) k₀).getD 0) 0 :=
        le_max_right _ _
      have hle1 : max (s * ((K : ℝ) + 1 - k₀)
            - max (P - (lastPlayed (σ.plays w lookahead r) k₀).getD 0) 0 - s) 0
          ≤ (K : ℝ) + 1 - k₀ := max_le (by nlinarith) hn0
      calc min (wM : ℝ) ((wD : ℝ) / s) * max (s * ((K : ℝ) + 1 - k₀)
              - max (P - (lastPlayed (σ.plays w lookahead r) k₀).getD 0) 0 - s) 0
          ≤ min (wM : ℝ) ((wD : ℝ) / s) * ((K : ℝ) + 1 - k₀) :=
            mul_le_mul_of_nonneg_left hle1 hmin0
        _ ≤ (wM : ℝ) * ((K : ℝ) + 1 - k₀) :=
            mul_le_mul_of_nonneg_right hminM hn0
        _ ≤ (wM : ℝ) * ((K : ℝ) + 1 - k₀)
              + (wD : ℝ) * ∑ k ∈ Finset.Ico k₀ K,
                  (discontinuityAt (σ.plays w lookahead r) k : ℝ) := by
            nlinarith [wD.coe_nonneg]
    · intro hk₀ hsome _
      have h1 : σ.plays w lookahead r (k₀ - 1) = none := hnone (k₀ - 1) (by omega)
      rw [h1] at hsome
      exact absurd hsome (by simp)

end Unisono.Spec
