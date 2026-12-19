/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RegulatorRecovery

/-!
# How far a playback with gaps is from its target positions

A speaker plays some output samples and mutes others. At a sample that follows a played one the
clamped regulator makes a step (`playStep`); at a sample that follows a muted one the playback
goes on from the larger of the position played last and the target, without a pace. This file
follows one quantity through all three kinds of samples: how far the playback is outside the
barrier of the regulator, relative to reference positions `X` that advance by about one per
sample.

* `gapCand`, `gapStep`: one output sample of such a playback, on the pair of the sample played
  last and the state of the regulator.
* `gapPotential`: at a played sample, by how much the least radius of a barrier that holds the
  state exceeds `ρ`; at a muted sample, by how much the position played last is ahead of the
  reference, beyond `ρ`.
* `gapPotential_step`: per sample the potential falls by `min (h Δ / 2) (u - δ)` while it is
  positive, up to three increments: what the reference positions advance by beyond `1 ± δ`, and
  the potential itself at a played sample whose target is farther than `E` from the reference or
  that is the first played sample.
* `GapRun`, `GapRun.card_outside_le`, `GapRun.abs_err_le`: for a whole playback, the samples at
  which the potential is at least that fall are counted by the increments, and a played sample is
  within `ρ` plus the potential of its reference position.

* `GapRun.abs_cand_sub_lt`: the candidate of a sample is near its reference position when the
  potential before it is small.
* `lindley`, `lindley_ge`, `lindley_card_le`: Lindley's recursion, for quantities that rise by
  increments and fall at a fixed rate.

What this file does not show: what the reference positions and the errors of the targets of a run
of the adaptive algorithm are.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-- **The candidate position and pace of an output sample** (`gapCand`). The state is the sample
played last with its position, if any, and the position and pace of the regulator. The candidate of
sample `k` is a step of the regulator if sample `k - 1` was played, and otherwise the largest of
zero, the target and one full step `1 + u` past the position played last, without a pace. Resuming
a full step further keeps the playback from stopping twice at the same missing frame. -/
def gapCand (gE g u : ℝ) (target : ℝ) (k : ℕ) (a : Option (ℕ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  match a.1 with
  | some (k', x) =>
      if k = k' + 1 then playStep gE g u target (x, a.2.2)
      else (max (x + 1 + u) (max 0 target), 0)
  | none => (max 0 target, 0)

/-- **One output sample of a playback with gaps** (`gapStep`). The sample is played at its
candidate `gapCand` if the guard accepts the position, and muted otherwise, which leaves the state
as it was. -/
def gapStep (gE g u : ℝ) (guard : ℝ → Bool) (target : ℝ) (k : ℕ)
    (a : Option (ℕ × ℝ) × (ℝ × ℝ)) : Option (ℕ × ℝ) × (ℝ × ℝ) :=
  if guard (gapCand gE g u target k a).1 then
    (some (k, (gapCand gE g u target k a).1), gapCand gE g u target k a)
  else a

/-- **How far the playback is outside the barrier after sample `k`** (`gapPotential`), against
reference positions `X`. If sample `k` was played: the least radius of a barrier that holds the
distance to the reference position of the next sample and the pace, less `ρ`. If it was muted: how
far the position played last, with the `2 u` that resuming a full step further can add, is ahead of
the reference position of the next sample, less `ρ`. -/
def gapPotential (h u δ Δ ρ : ℝ) (X : ℕ → ℝ) (k : ℕ) (a : Option (ℕ × ℝ) × (ℝ × ℝ)) : ℝ :=
  match a.1 with
  | none => 0
  | some (k', x) =>
      if k' = k then max 0 (barrierRad h δ Δ (X (k + 1) - a.2.1) a.2.2 - ρ)
      else max 0 (x - X (k + 1) + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ)

/-- What holds of the state after sample `k`: the sample played last is at most `k`, the regulator
is at its position, which is not negative, and the pace is within the speed bound. -/
def GapInv (u : ℝ) (k : ℕ) (a : Option (ℕ × ℝ) × (ℝ × ℝ)) : Prop :=
  ∀ k' x, a.1 = some (k', x) → k' ≤ k ∧ a.2.1 = x ∧ |a.2.2| ≤ u ∧ 0 ≤ x

section Reals

variable {g h u δ E Δ ρ : ℝ}

/-- The potential is not negative. -/
theorem gapPotential_nonneg (X : ℕ → ℝ) (k : ℕ) (a : Option (ℕ × ℝ) × (ℝ × ℝ)) :
    0 ≤ gapPotential h u δ Δ ρ X k a := by
  obtain ⟨last, pos, pace⟩ := a
  cases last with
  | none => simp [gapPotential]
  | some kx =>
    simp only [gapPotential]
    split_ifs <;> exact le_max_left _ _

/-- A sample is played, at the position `x`, exactly when its guard accepts its candidate `x`. -/
theorem gapStep_fst_eq_iff {guard : ℝ → Bool} {target : ℝ} {k : ℕ}
    {a : Option (ℕ × ℝ) × (ℝ × ℝ)} (hlt : ∀ k' x', a.1 = some (k', x') → k' < k) {x : ℝ} :
    (gapStep h g u guard target k a).1 = some (k, x)
      ↔ guard (gapCand h g u target k a).1 = true ∧ (gapCand h g u target k a).1 = x := by
  unfold gapStep
  split_ifs with hgd
  · simp [hgd]
  · exact ⟨fun hx => absurd (hlt k x hx) (lt_irrefl k), fun hx => absurd hx.1 hgd⟩

/-- A muted sample leaves the state as it was. -/
theorem gapStep_of_not {guard : ℝ → Bool} {target : ℝ} {k : ℕ}
    {a : Option (ℕ × ℝ) × (ℝ × ℝ)} (hgd : ¬ guard (gapCand h g u target k a).1 = true) :
    gapStep h g u guard target k a = a := by
  unfold gapStep
  rw [ite_eq_right hgd]

/-- The step keeps what holds of the state. -/
theorem GapInv.step (hu : 0 ≤ u) {guard : ℝ → Bool} (hG : ∀ x, guard x = true → 0 ≤ x)
    (target : ℝ) {k : ℕ} {a : Option (ℕ × ℝ) × (ℝ × ℝ)} (hinv : GapInv u k a) :
    GapInv u (k + 1) (gapStep h g u guard target (k + 1) a) := by
  obtain ⟨last, pos, pace⟩ := a
  intro k' x hx
  unfold gapStep gapCand at hx ⊢
  dsimp only at hx ⊢
  split_ifs at hx ⊢ with hgd
  · simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨le_rfl, rfl, ?_, hG _ hgd⟩
    cases last with
    | none => simpa using hu
    | some kx =>
      dsimp only
      split_ifs
      · exact abs_clampPace_le hu _
      · simpa using hu
  · obtain ⟨h1, h2, h3, h4⟩ := hinv k' x hx
    exact ⟨h1.trans (Nat.le_succ k), h2, h3, h4⟩

/-- The start keeps what holds of the state. -/
theorem GapInv.start (hu : 0 ≤ u) {guard : ℝ → Bool} (hG : ∀ x, guard x = true → 0 ≤ x)
    (target : ℝ) (s : ℝ × ℝ) : GapInv u 0 (gapStep h g u guard target 0 (none, s)) := by
  intro k' x hx
  unfold gapStep gapCand at hx ⊢
  dsimp only at hx ⊢
  split_ifs at hx ⊢ with hgd
  · simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨le_rfl, rfl, by simpa using hu, hG _ hgd⟩

/-- The reference positions advance by one, up to `δ` and the excess beyond it. -/
private theorem shift_bounds (X1 X2 δ : ℝ) :
    1 - δ - max 0 (|X2 - X1 - 1| - δ) ≤ X2 - X1
      ∧ X2 - X1 ≤ 1 + δ + max 0 (|X2 - X1 - 1| - δ) := by
  have h1 := le_max_right 0 (|X2 - X1 - 1| - δ)
  obtain ⟨h2, h3⟩ := abs_le.1 (le_refl |X2 - X1 - 1|)
  constructor <;> linarith

/-- A muted sample after a played one. -/
private theorem muted_after_accepted (hh : 0 < h) (hΔ : 0 < Δ)
    (hmild : min (h * Δ / 2) (u - δ) + 2 * u + δ ^ 2 / (2 * (h * Δ)) ≤ 1 - δ) (X1 X2 x p : ℝ) :
    max 0 (x - X2 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ)
      ≤ max 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
        + max 0 (|X2 - X1 - 1| - δ) := by
  obtain ⟨h1, -⟩ := shift_bounds X1 X2 δ
  have h2 := (abs_le.1 (abs_le_barrierRad (δ := δ) hh hΔ (X1 - x) p)).1
  have h3 := le_max_left 0 (|X2 - X1 - 1| - δ)
  have h4 := le_max_right 0 (barrierRad h δ Δ (X1 - x) p - ρ)
  have h5 := le_max_right 0
    (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
  have h6 := le_max_left 0
    (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
  exact max_le (by linarith) (by linarith)

/-- A muted sample after a muted one. -/
private theorem muted_after_muted (hh : 0 < h) (hu : 0 ≤ u) (hΔ : 0 < Δ)
    (hmild : min (h * Δ / 2) (u - δ) + 2 * u + δ ^ 2 / (2 * (h * Δ)) ≤ 1 - δ) (X1 X2 x : ℝ) :
    max 0 (x - X2 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ)
      ≤ max 0 (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
        + max 0 (|X2 - X1 - 1| - δ) := by
  obtain ⟨h1, -⟩ := shift_bounds X1 X2 δ
  have hq : 0 ≤ δ ^ 2 / (2 * (h * Δ)) := by positivity
  have h3 := le_max_left 0 (|X2 - X1 - 1| - δ)
  have h4 := le_max_right 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ)
  have h5 := le_max_right 0
    (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
  have h6 := le_max_left 0
    (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
  exact max_le (by linarith) (by linarith)

/-- A played sample after a played one, with a target within `E` of the reference. -/
private theorem accepted_after_accepted (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u)
    (hΔ : 0 < Δ) (hρ : barrierRadius g h u δ E Δ ≤ ρ) {X1 X2 x p target : ℝ} (hp : |p| ≤ u)
    (ht : |target - X1| ≤ E) :
    max 0 (barrierRad h δ Δ (X2 - (playStep h g u target (x, p)).1)
        (playStep h g u target (x, p)).2 - ρ)
      ≤ max 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
        + max 0 (|X2 - X1 - 1| - δ) := by
  obtain ⟨d, hd⟩ : ∃ d, d = X2 - X1 - 1 := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = max (-δ) (min δ d) := ⟨_, rfl⟩
  have hd₀' : |d₀| ≤ δ := by
    rw [hd₀]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hs : |d - d₀| ≤ max 0 (|d| - δ) := by
    rcases le_total d δ with h1 | h1
    · rcases le_total (-δ) d with h2 | h2
      · rw [hd₀, min_eq_right h1, max_eq_right h2, sub_self, abs_zero]
        exact le_max_left _ _
      · rw [hd₀, min_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        exact le_trans (by linarith) (le_max_right _ _)
    · rw [hd₀, min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      exact le_max_right _ _
  obtain ⟨cp, hcp⟩ : ∃ cp, cp = clampPace u (p + (h * ((X1 - x) + (target - X1)) - g * p)) :=
    ⟨_, rfl⟩
  have hps : playStep h g u target (x, p) = (x + 1 + cp, cp) := by
    rw [hcp]
    simp only [playStep, show target - x = (X1 - x) + (target - X1) by ring]
  rw [hps]
  dsimp only
  have e1 : X2 - (x + 1 + cp) = ((X1 - x) + d₀ - cp) + (d - d₀) := by rw [hd]; ring
  rw [e1, ← hd]
  have h1 := barrierRad_shift (h := h) (δ := δ) (Δ := Δ) ((X1 - x) + d₀ - cp) cp (d - d₀)
  have h2 := barrierRad_step_good (g := g) (E := E) (e := X1 - x) hg hh hδ hδu hΔ hp ht hd₀'
  rw [← hcp] at h2
  have h3 := le_max_left 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
  have h4 := le_max_right 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
  have h5 := le_max_right 0 (barrierRad h δ Δ (X1 - x) p - ρ)
  have h6 : max (barrierRadius g h u δ E Δ) (barrierRad h δ Δ (X1 - x) p - min (h * Δ / 2) (u - δ))
      ≤ ρ + max 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ)) :=
    max_le (by linarith) (by linarith)
  exact max_le (add_nonneg h3 (le_max_left _ _)) (by linarith)

/-- A played sample after a muted one, with a target within `E` of the reference. -/
private theorem accepted_after_muted (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hρr : E + 1 + δ + δ ^ 2 / (2 * (h * Δ)) ≤ ρ) {X1 X2 x target : ℝ}
    (hx : 0 ≤ x) (ht : |target - X1| ≤ E) :
    max 0 (barrierRad h δ Δ (X2 - max (x + 1 + u) (max 0 target)) 0 - ρ)
      ≤ max 0 (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
        + max 0 (|X2 - X1 - 1| - δ) := by
  rw [barrierRad_rest hδ]
  obtain ⟨hs1, hs2⟩ := shift_bounds X1 X2 δ
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hu : 0 ≤ u := hδ.trans hδu
  have hq : 0 ≤ δ ^ 2 / (2 * (h * Δ)) := by positivity
  have hfall : min (h * Δ / 2) (u - δ) ≤ u - δ := min_le_right _ _
  have hz1 : target ≤ max (x + 1 + u) (max 0 target) :=
    (le_max_right 0 target).trans (le_max_right _ _)
  have hz2 : max (x + 1 + u) (max 0 target) ≤ max (x + 1 + u) target :=
    max_le (le_max_left _ _)
      (max_le ((by linarith : (0 : ℝ) ≤ x + 1 + u).trans (le_max_left _ _)) (le_max_right _ _))
  have h3 := le_max_left 0
    (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
  have h4 := le_max_right 0
    (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
  have h5 := le_max_right 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ)
  have h7 := le_max_left 0 (|X2 - X1 - 1| - δ)
  refine max_le (add_nonneg h3 h7) ?_
  rcases le_total 0 (X2 - max (x + 1 + u) (max 0 target)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    linarith
  · rw [abs_of_nonpos hneg]
    rcases le_total target (x + 1 + u) with hc | hc
    · rw [max_eq_left hc] at hz2
      linarith
    · rw [max_eq_right hc] at hz2
      linarith

open Classical in
/-- **The potential falls by `min (h Δ / 2) (u - δ)` per sample, up to increments**
(`gapPotential_step`). The increments are what the reference positions advance by beyond `1 ± δ`,
and the potential itself at a played sample whose target is farther than `E` from the reference
position or before which no sample was played. -/
theorem gapPotential_step (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hρ : barrierRadius g h u δ E Δ ≤ ρ) (hρr : E + 1 + δ + δ ^ 2 / (2 * (h * Δ)) ≤ ρ)
    (hmild : min (h * Δ / 2) (u - δ) + 2 * u + δ ^ 2 / (2 * (h * Δ)) ≤ 1 - δ) (X : ℕ → ℝ)
    (guard : ℝ → Bool) (target : ℝ) (k : ℕ) {a : Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hinv : GapInv u k a) :
    gapPotential h u δ Δ ρ X (k + 1) (gapStep h g u guard target (k + 1) a)
      ≤ max 0 (gapPotential h u δ Δ ρ X k a - min (h * Δ / 2) (u - δ))
        + (max 0 (|X (k + 2) - X (k + 1) - 1| - δ)
          + if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
              ∧ (E < |target - X (k + 1)| ∨ a.1 = none)
            then gapPotential h u δ Δ ρ X (k + 1) (gapStep h g u guard target (k + 1) a) else 0) := by
  have hm1 := le_max_left 0 (gapPotential h u δ Δ ρ X k a - min (h * Δ / 2) (u - δ))
  have hm2 := le_max_left 0 (|X (k + 2) - X (k + 1) - 1| - δ)
  by_cases hch : (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
      ∧ (E < |target - X (k + 1)| ∨ a.1 = none)
  · rw [ite_eq_left hch]
    linarith
  rw [ite_eq_right hch, add_zero]
  obtain ⟨last, pos, pace⟩ := a
  cases last with
  | none =>
    by_cases hgd : guard (max 0 target) = true
    · exact absurd ⟨⟨max 0 target, by simp [gapStep, gapCand, hgd]⟩, Or.inr rfl⟩ hch
    · have hst : gapStep h g u guard target (k + 1) (none, pos, pace) = (none, pos, pace) := by
        simp [gapStep, gapCand, hgd]
      rw [hst]
      simp only [gapPotential]
      exact add_nonneg (le_max_left _ _) hm2
  | some kx =>
    obtain ⟨k', x⟩ := kx
    obtain ⟨hk', hpos, hpace, hx0⟩ := hinv k' x rfl
    dsimp only at hpos hpace
    subst hpos
    by_cases hkk : k' = k
    · subst hkk
      by_cases hgd : guard (playStep h g u target (pos, pace)).1 = true
      · have hst : gapStep h g u guard target (k' + 1) (some (k', pos), pos, pace)
            = (some (k' + 1, (playStep h g u target (pos, pace)).1),
              playStep h g u target (pos, pace)) := by
          simp [gapStep, gapCand, hgd]
        have hgood : |target - X (k' + 1)| ≤ E := by
          by_contra hbad
          exact hch ⟨⟨_, by rw [hst]⟩, Or.inl (not_le.1 hbad)⟩
        rw [hst]
        simp only [gapPotential, ↓reduceIte]
        exact accepted_after_accepted hg hh hδ hδu hΔ hρ hpace hgood
      · have hst : gapStep h g u guard target (k' + 1) (some (k', pos), pos, pace)
            = (some (k', pos), pos, pace) := by
          simp [gapStep, gapCand, hgd]
        rw [hst]
        simp only [gapPotential, ↓reduceIte, Nat.left_eq_add, one_ne_zero]
        exact muted_after_accepted hh hΔ hmild _ _ _ _
    · have hne : ¬ k = k' := fun h => hkk h.symm
      have hne' : k' ≠ k + 1 := by omega
      by_cases hgd : guard (max (pos + 1 + u) (max 0 target)) = true
      · have hst : gapStep h g u guard target (k + 1) (some (k', pos), pos, pace)
            = (some (k + 1, max (pos + 1 + u) (max 0 target)),
              (max (pos + 1 + u) (max 0 target), 0)) := by
          simp [gapStep, gapCand, hgd, hne]
        have hgood : |target - X (k + 1)| ≤ E := by
          by_contra hbad
          exact hch ⟨⟨_, by rw [hst]⟩, Or.inl (not_le.1 hbad)⟩
        rw [hst]
        simp only [gapPotential, ↓reduceIte, hkk]
        exact accepted_after_muted hh hδ hδu hΔ hρr hx0 hgood
      · have hst : gapStep h g u guard target (k + 1) (some (k', pos), pos, pace)
            = (some (k', pos), pos, pace) := by
          simp [gapStep, gapCand, hgd, hne]
        rw [hst]
        simp only [gapPotential, ↓reduceIte, hkk, hne']
        exact muted_after_muted hh (hδ.trans hδu) hΔ hmild _ _ _

end Reals

/-! ## A whole playback -/

/-- **A playback with gaps** (`GapRun`): the states `A k` after each output sample, from a start at
which no sample has been played, for the guards `G k` and the targets `tgt k` of the samples. A
guard accepts no negative position. -/
structure GapRun (h g u : ℝ) (G : ℕ → ℝ → Bool) (tgt : ℕ → ℝ)
    (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) : Prop where
  /-- The first sample. -/
  zero : ∃ s, A 0 = gapStep h g u (G 0) (tgt 0) 0 (none, s)
  /-- The other samples. -/
  succ : ∀ k, A (k + 1) = gapStep h g u (G (k + 1)) (tgt (k + 1)) (k + 1) (A k)
  /-- A guard accepts no negative position. -/
  nonneg : ∀ k x, G k x = true → 0 ≤ x

section Run

variable {g h u δ E Δ ρ : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
  {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}

/-- What holds of every state of a playback. -/
theorem GapRun.inv (hrun : GapRun h g u G tgt A) (hu : 0 ≤ u) (k : ℕ) : GapInv u k (A k) := by
  induction k with
  | zero =>
    obtain ⟨s, hs⟩ := hrun.zero
    rw [hs]
    exact GapInv.start hu (hrun.nonneg 0) _ s
  | succ k ih =>
    rw [hrun.succ k]
    exact ih.step hu (hrun.nonneg (k + 1)) _

open Classical in
/-- **What a sample adds to the potential** (`gapCharge`): what the reference positions advance by
beyond `1 ± δ` after it, and the potential itself if the sample is played and its target is farther
than `E` from its reference position or no sample was played before it. -/
def gapCharge (h u δ E Δ ρ : ℝ) (X tgt : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  max 0 (|X (k + 1) - X k - 1| - δ)
    + if (∃ x, (A k).1 = some (k, x)) ∧ (E < |tgt k - X k| ∨ (A (k - 1)).1 = none)
      then gapPotential h u δ Δ ρ X k (A k) else 0

/-- What a sample adds is not negative. -/
theorem gapCharge_nonneg (X tgt : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) :
    0 ≤ gapCharge h u δ E Δ ρ X tgt A k := by
  unfold gapCharge
  split_ifs
  · exact add_nonneg (le_max_left _ _) (gapPotential_nonneg X k (A k))
  · rw [add_zero]
    exact le_max_left _ _

open Classical in
/-- **The samples of a playback outside the barrier, counted** (`GapRun.card_outside_le`). Among
the first `N` samples, those after which the potential is at least `min (h Δ / 2) (u - δ)` number at
most the potential after the first sample plus what the later samples add, divided by that fall. -/
theorem GapRun.card_outside_le (hrun : GapRun h g u G tgt A) (hg : 0 ≤ g) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ) (hρ : barrierRadius g h u δ E Δ ≤ ρ)
    (hρr : E + 1 + δ + δ ^ 2 / (2 * (h * Δ)) ≤ ρ)
    (hmild : min (h * Δ / 2) (u - δ) + 2 * u + δ ^ 2 / (2 * (h * Δ)) ≤ 1 - δ) (X : ℕ → ℝ) (N : ℕ) :
    min (h * Δ / 2) (u - δ) * (((Finset.range N).filter fun k =>
        min (h * Δ / 2) (u - δ) ≤ gapPotential h u δ Δ ρ X k (A k)).card : ℝ)
      + gapPotential h u δ Δ ρ X N (A N)
      ≤ gapPotential h u δ Δ ρ X 0 (A 0)
        + ∑ k ∈ Finset.range N, gapCharge h u δ E Δ ρ X tgt A (k + 1) := by
  refine card_le_of_descent (fun k => gapPotential_nonneg X k (A k)) (fun k => ?_) N
  have hstep := gapPotential_step hg hh hδ hδu hΔ hρ hρr hmild X (G (k + 1)) (tgt (k + 1)) k
    (hrun.inv (hδ.trans hδu) k)
  rw [← hrun.succ k] at hstep
  exact hstep

/-- **A played sample is within `ρ` plus the potential of its reference position**
(`GapRun.abs_err_le`): the reference position of the next sample, which is about one further. -/
theorem GapRun.abs_err_le (hrun : GapRun h g u G tgt A) (hu : 0 ≤ u) (hh : 0 < h) (hΔ : 0 < Δ)
    (X : ℕ → ℝ) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    |X (k + 1) - x| ≤ ρ + gapPotential h u δ Δ ρ X k (A k) := by
  obtain ⟨-, hpos, -, -⟩ := hrun.inv hu k k x hk
  have h1 := abs_le_barrierRad (δ := δ) hh hΔ (X (k + 1) - (A k).2.1) (A k).2.2
  have h2 : gapPotential h u δ Δ ρ X k (A k)
      = max 0 (barrierRad h δ Δ (X (k + 1) - (A k).2.1) (A k).2.2 - ρ) := by
    unfold gapPotential
    rw [hk]
    simp
  rw [h2, ← hpos]
  linarith [le_max_right 0 (barrierRad h δ Δ (X (k + 1) - (A k).2.1) (A k).2.2 - ρ)]

/-- **The potential after a played sample is at most its distance to the reference position**
(`GapRun.potential_le_abs`), plus `(δ + u)² / (2 h Δ)`. -/
theorem GapRun.potential_le_abs (hrun : GapRun h g u G tgt A) (hu : 0 ≤ u) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (X : ℕ → ℝ) {k : ℕ} {x : ℝ}
    (hk : (A k).1 = some (k, x)) :
    gapPotential h u δ Δ ρ X k (A k) ≤ |X (k + 1) - x| + (δ + u) ^ 2 / (2 * (h * Δ)) := by
  obtain ⟨-, hpos, hpace, -⟩ := hrun.inv hu k k x hk
  obtain ⟨hp1, hp2⟩ := abs_le.1 hpace
  have h2 : gapPotential h u δ Δ ρ X k (A k)
      = max 0 (barrierRad h δ Δ (X (k + 1) - (A k).2.1) (A k).2.2 - ρ) := by
    unfold gapPotential
    rw [hk]
    simp
  have key : ∀ v, v ≤ δ + u → max 0 v ^ 2 / (2 * (h * Δ)) ≤ (δ + u) ^ 2 / (2 * (h * Δ)) :=
    fun v hv => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) hv) 2) (by positivity)
  have h0 : 0 ≤ (δ + u) ^ 2 / (2 * (h * Δ)) := by positivity
  have hb : barrierRad h δ Δ (X (k + 1) - (A k).2.1) (A k).2.2
      ≤ |X (k + 1) - (A k).2.1| + (δ + u) ^ 2 / (2 * (h * Δ)) :=
    max_le (by linarith [key (δ - (A k).2.2) (by linarith), le_abs_self (X (k + 1) - (A k).2.1)])
      (by linarith [key (δ + (A k).2.2) (by linarith), neg_le_abs (X (k + 1) - (A k).2.1)])
  rw [h2, ← hpos]
  exact max_le (add_nonneg (abs_nonneg _) h0) (by linarith)

/-- **The candidate of a sample is near its reference position when the potential before it is
small** (`GapRun.abs_cand_sub_lt`), its target is within `E` of the reference position, and the
reference position is at least `E`. -/
theorem GapRun.abs_cand_sub_lt (hrun : GapRun h g u G tgt A) (hu : 0 ≤ u) (hh : 0 < h)
    (hΔ : 0 < Δ) (X : ℕ → ℝ) {k : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hEρ : E ≤ ρ)
    (hΨ : gapPotential h u δ Δ ρ X k (A k) < c₀) (hgood : |tgt (k + 1) - X (k + 1)| ≤ E)
    (hE : E ≤ X (k + 1)) :
    |(gapCand h g u (tgt (k + 1)) (k + 1) (A k)).1 - X (k + 1)| < ρ + c₀ + 1 + u := by
  have hinv := hrun.inv hu k
  obtain ⟨ht1, ht2⟩ := abs_le.1 hgood
  generalize A k = a at hinv hΨ
  obtain ⟨last, pos, pace⟩ := a
  cases last with
  | none =>
    have hc : (gapCand h g u (tgt (k + 1)) (k + 1) (none, pos, pace)).1 = max 0 (tgt (k + 1)) := rfl
    rw [hc, max_eq_right (by linarith)]
    exact lt_of_le_of_lt hgood (by linarith)
  | some kx =>
    obtain ⟨k', x⟩ := kx
    obtain ⟨hk', hpos, hpace, hx0⟩ := hinv k' x rfl
    dsimp only at hpos hpace
    subst hpos
    have hq : 0 ≤ δ ^ 2 / (2 * (h * Δ)) := by positivity
    by_cases hkk : k' = k
    · subst hkk
      have hΨ' : max 0 (barrierRad h δ Δ (X (k' + 1) - pos) pace - ρ) < c₀ := by
        simpa [gapPotential] using hΨ
      have h1 := abs_le.1 (abs_le_barrierRad (δ := δ) hh hΔ (X (k' + 1) - pos) pace)
      have h2 := le_max_right 0 (barrierRad h δ Δ (X (k' + 1) - pos) pace - ρ)
      have hc : (gapCand h g u (tgt (k' + 1)) (k' + 1) (some (k', pos), pos, pace)).1
          = pos + 1 + clampPace u (pace + (h * (tgt (k' + 1) - pos) - g * pace)) := by
        simp [gapCand, playStep]
      obtain ⟨h3, h4⟩ := abs_le.1
        (abs_clampPace_le hu (pace + (h * (tgt (k' + 1) - pos) - g * pace)))
      rw [hc, abs_lt]
      constructor <;> linarith
    · have hne : ¬ k = k' := fun h => hkk h.symm
      have hΨ' : max 0 (pos - X (k + 1) + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) < c₀ := by
        simpa [gapPotential, hkk] using hΨ
      have h2 := le_max_right 0 (pos - X (k + 1) + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ)
      have hc : (gapCand h g u (tgt (k + 1)) (k + 1) (some (k', pos), pos, pace)).1
          = max (pos + 1 + u) (max 0 (tgt (k + 1))) := by
        simp [gapCand, hne]
      have hz1 : tgt (k + 1) ≤ max (pos + 1 + u) (max 0 (tgt (k + 1))) :=
        (le_max_right 0 _).trans (le_max_right _ _)
      have hz2 : max (pos + 1 + u) (max 0 (tgt (k + 1))) ≤ max (pos + 1 + u) (tgt (k + 1)) :=
        max_le (le_max_left _ _) (max_le ((by linarith : (0 : ℝ) ≤ pos + 1 + u).trans
          (le_max_left _ _)) (le_max_right _ _))
      rw [hc, abs_lt]
      refine ⟨by linarith, ?_⟩
      rcases le_total (tgt (k + 1)) (pos + 1 + u) with hle | hle
      · rw [max_eq_left hle] at hz2
        linarith
      · rw [max_eq_right hle] at hz2
        linarith

/-- **Two samples played one after the other** (`GapRun.succ_played`): the second is one step of
the regulator from the first. -/
theorem GapRun.succ_played (hrun : GapRun h g u G tgt A) {k : ℕ} {x y : ℝ}
    (h0 : (A k).1 = some (k, x)) (h1 : (A (k + 1)).1 = some (k + 1, y)) :
    (A (k + 1)).2 = playStep h g u (tgt (k + 1)) (x, (A k).2.2) := by
  rw [hrun.succ k] at h1 ⊢
  generalize A k = a at h0 h1
  obtain ⟨last, pos, pace⟩ := a
  dsimp only at h0
  subst h0
  unfold gapStep at h1 ⊢
  split_ifs at h1 ⊢ with hgd
  · simp [gapCand]
  · simp at h1

/-- **The candidate after a played sample is one step of the regulator further**
(`abs_gapCand_succ_sub_le`): within the speed bound of one position past the sample. -/
theorem abs_gapCand_succ_sub_le (hu : 0 ≤ u) (target : ℝ) {k : ℕ} {x : ℝ}
    {a : Option (ℕ × ℝ) × (ℝ × ℝ)} (h0 : a.1 = some (k, x)) :
    |(gapCand h g u target (k + 1) a).1 - x - 1| ≤ u := by
  obtain ⟨last, pos, pace⟩ := a
  dsimp only at h0
  subst h0
  have hc : (gapCand h g u target (k + 1) (some (k, x), pos, pace)).1
      = x + 1 + clampPace u (pace + (h * (target - x) - g * pace)) := by
    simp [gapCand, playStep]
  rw [hc, show x + 1 + clampPace u (pace + (h * (target - x) - g * pace)) - x - 1
    = clampPace u (pace + (h * (target - x) - g * pace)) by ring]
  exact abs_clampPace_le hu _

/-- **After a muted sample the playback resumes a full step further** (`GapRun.resume_ge`): if
sample `k` was played last at `x` and sample `k + 1` is not played, every later played sample is at
`x + 1 + u` or further. -/
theorem GapRun.resume_ge (hrun : GapRun h g u G tgt A) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {k : ℕ}
    {x : ℝ} (h1 : (A (k + 1)).1 = some (k, x)) {k' : ℕ} {y : ℝ} (hk' : k + 2 ≤ k')
    (hy : (A k').1 = some (k', y)) : x + 1 + u ≤ y := by
  have inv : ∀ i, k + 1 ≤ i → (A i).1 = some (k, x)
      ∨ ∃ k'' y', (A i).1 = some (k'', y') ∧ k + 2 ≤ k'' ∧ x + 1 + u ≤ y' := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact Or.inl h1
    | succ i hi ih =>
      rw [hrun.succ i]
      generalize A i = a at ih
      obtain ⟨last, pos, pace⟩ := a
      unfold gapStep
      split_ifs with hgd
      · right
        refine ⟨i + 1, _, rfl, by omega, ?_⟩
        rcases ih with ha | ⟨k'', y', ha, hk'', hy'⟩
        · dsimp only at ha
          subst ha
          have hne : ¬ i = k := by omega
          have hc : (gapCand h g u (tgt (i + 1)) (i + 1) (some (k, x), pos, pace)).1
              = max (x + 1 + u) (max 0 (tgt (i + 1))) := by
            simp [gapCand, hne]
          rw [hc]
          exact le_max_left _ _
        · dsimp only at ha
          subst ha
          by_cases he : i + 1 = k'' + 1
          · have hc : (gapCand h g u (tgt (i + 1)) (i + 1) (some (k'', y'), pos, pace)).1
                = y' + 1 + clampPace u (pace + (h * (tgt (i + 1) - y') - g * pace)) := by
              have he' : i = k'' := by omega
              simp [gapCand, he', playStep]
            rw [hc]
            have := (abs_le.1 (abs_clampPace_le hu0
              (pace + (h * (tgt (i + 1) - y') - g * pace)))).1
            linarith
          · have hc : (gapCand h g u (tgt (i + 1)) (i + 1) (some (k'', y'), pos, pace)).1
                = max (y' + 1 + u) (max 0 (tgt (i + 1))) := by
              have he' : ¬ i = k'' := by omega
              simp [gapCand, he']
            rw [hc]
            exact le_trans (by linarith) (le_max_left _ _)
      · exact ih
  rcases inv k' (by omega) with ha | ⟨k'', y', ha, hk'', hy'⟩
  · rw [ha] at hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    omega
  · rw [ha] at hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨-, rfl⟩ := hy
    exact hy'

/-- The step between two samples played one after the other is `1` plus the pace after the
second, which is within the speed bound. -/
theorem GapRun.step_sub_one (hrun : GapRun h g u G tgt A) (hu : 0 ≤ u) {k : ℕ} {x y : ℝ}
    (h0 : (A k).1 = some (k, x)) (h1 : (A (k + 1)).1 = some (k + 1, y)) :
    y - x - 1 = (A (k + 1)).2.2 ∧ |(A (k + 1)).2.2| ≤ u := by
  obtain ⟨-, hpos, hpace, -⟩ := hrun.inv hu (k + 1) (k + 1) y h1
  have hs := hrun.succ_played h0 h1
  have h2 : (A (k + 1)).2.1 = x + 1 + (A (k + 1)).2.2 := by
    rw [hs]
    rfl
  exact ⟨by linarith, hpace⟩

/-- **The pace changes little between played samples** (`GapRun.pace_change_le`): across three
samples played one after the other, the step changes by at most `h` times the distance of the
target of the third from the second, plus `g u`. -/
theorem GapRun.pace_change_le (hrun : GapRun h g u G tgt A) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hg : 0 ≤ g) {k : ℕ} {x y z : ℝ} (h0 : (A k).1 = some (k, x))
    (h1 : (A (k + 1)).1 = some (k + 1, y)) (h2 : (A (k + 2)).1 = some (k + 2, z)) :
    |(z - y) - (y - x)| ≤ h * |tgt (k + 2) - y| + g * u := by
  obtain ⟨e1, hq1⟩ := hrun.step_sub_one hu h0 h1
  obtain ⟨e2, -⟩ := hrun.step_sub_one hu h1 h2
  have hs := hrun.succ_played h1 h2
  have h3 : (A (k + 2)).2.2 = clampPace u ((A (k + 1)).2.2
      + (h * (tgt (k + 2) - y) - g * (A (k + 1)).2.2)) := by
    rw [show k + 2 = k + 1 + 1 from rfl, hs]
    rfl
  have h4 := abs_clampPace_sub_le u ((A (k + 1)).2.2
    + (h * (tgt (k + 2) - y) - g * (A (k + 1)).2.2)) (A (k + 1)).2.2
  rw [clampPace_of_abs_le hq1, ← h3] at h4
  have h5 : |(A (k + 1)).2.2 + (h * (tgt (k + 2) - y) - g * (A (k + 1)).2.2) - (A (k + 1)).2.2|
      ≤ h * |tgt (k + 2) - y| + g * u := by
    have e : (A (k + 1)).2.2 + (h * (tgt (k + 2) - y) - g * (A (k + 1)).2.2) - (A (k + 1)).2.2
        = h * (tgt (k + 2) - y) - g * (A (k + 1)).2.2 := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hh]
    · rw [abs_mul, abs_of_nonneg hg]
      exact mul_le_mul_of_nonneg_left hq1 hg
  have e3 : (z - y) - (y - x) = (A (k + 2)).2.2 - (A (k + 1)).2.2 := by linarith
  rw [e3]
  exact h4.trans h5

end Run

/-! ## Lindley's recursion -/

/-- **Lindley's recursion** (`lindley`): a quantity that starts at zero, falls by `c` per step while
it is positive, and rises by `J (k + 1)` at step `k`. -/
def lindley (c : ℝ) (J : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max 0 (lindley c J k - c) + J (k + 1)

/-- The quantity is not negative when its increments are not. -/
theorem lindley_nonneg {c : ℝ} {J : ℕ → ℝ} (hJ : ∀ k, 0 ≤ J k) (k : ℕ) : 0 ≤ lindley c J k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact add_nonneg (le_max_left _ _) (hJ (k + 1))

/-- The quantity is at least its last increment. -/
theorem le_lindley_succ (c : ℝ) (J : ℕ → ℝ) (k : ℕ) : J (k + 1) ≤ lindley c J (k + 1) := by
  have h := le_max_left 0 (lindley c J k - c)
  show J (k + 1) ≤ max 0 (lindley c J k - c) + J (k + 1)
  linarith

/-- **The increments between two steps are at most the fall between them and the quantity at the
later step** (`lindley_ge`). -/
theorem lindley_ge (c : ℝ) (J : ℕ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    lindley c J k₁ + ∑ j ∈ Finset.Ico k₁ k₂, J (j + 1) - c * ((k₂ - k₁ : ℕ) : ℝ)
      ≤ lindley c J k₂ := by
  induction k₂, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, show k + 1 - k₁ = (k - k₁) + 1 by omega]
    have h := le_max_right 0 (lindley c J k - c)
    have e : lindley c J (k + 1) = max 0 (lindley c J k - c) + J (k + 1) := rfl
    push_cast
    linarith

open Classical in
/-- The steps at which the quantity is at least `c`, counted (`card_le_of_descent`). -/
theorem lindley_card_le {c : ℝ} {J : ℕ → ℝ} (hJ : ∀ k, 0 ≤ J k) (N : ℕ) :
    c * (((Finset.range N).filter fun k => c ≤ lindley c J k).card : ℝ)
      ≤ ∑ k ∈ Finset.range N, J (k + 1) := by
  have h := card_le_of_descent (Φ := lindley c J) (I := J) (c := c) (lindley_nonneg hJ)
    (fun k => le_rfl) N
  have h0 : lindley c J 0 = 0 := rfl
  linarith [lindley_nonneg (c := c) hJ N]

end Unisono.Solutions.Adaptive
