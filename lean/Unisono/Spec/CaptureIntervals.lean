/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World

@[expose] public noncomputable section

namespace Unisono.Spec

variable {H : Type} {R : ℕ}

/-- The capture time of a position between frame `i` and frame `i + 1`. -/
theorem World.captured_of_mem (w : World H R) {i : ℕ} {z : ℝ} (h1 : (i : ℝ) ≤ z)
    (h2 : z ≤ i + 1) :
    w.captured z
      = w.source.capture i + (z - i) * (w.source.capture (i + 1) - w.source.capture i) := by
  rcases eq_or_lt_of_le h2 with heq | hlt
  · have hcast : z = ((i + 1 : ℕ) : ℝ) := by
      rw [heq]
      push_cast
      ring
    rw [hcast, w.captured_natCast]
    push_cast
    ring
  · unfold World.captured
    have hf : ⌊z⌋₊ = i := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) h1)]
      exact ⟨h1, hlt⟩
    rw [hf]

/-- **The capture time advances at least as fast as the frames around.** If
the time from one frame to the next is at least `p` for every frame from the
one of position `a` to the one of position `b`, the sound at `b` was
captured at least `p * (b - a)` after the sound at `a`. -/
theorem World.mul_le_captured_sub (w : World H R) {p a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : ∀ i, ⌊a⌋₊ ≤ i → i ≤ ⌊b⌋₊ → p ≤ w.source.capture (i + 1) - w.source.capture i) :
    p * (b - a) ≤ w.captured b - w.captured a := by
  have hb0 : 0 ≤ b := le_trans ha hab
  have hia := Nat.floor_le ha
  have hia' := Nat.lt_floor_add_one a
  have hib := Nat.floor_le hb0
  have hib' := Nat.lt_floor_add_one b
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  rcases Nat.eq_or_lt_of_le hfloor with heq | hlt
  · have hba : w.captured b = w.source.capture ⌊a⌋₊
        + (b - ⌊a⌋₊) * (w.source.capture (⌊a⌋₊ + 1) - w.source.capture ⌊a⌋₊) := by
      refine w.captured_of_mem ?_ ?_
      · rw [heq]
        exact hib
      · rw [heq]
        exact hib'.le
    rw [w.captured_of_mem hia hia'.le, hba]
    have h1 := hp ⌊a⌋₊ le_rfl hfloor
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)]
  · have hints : ∀ j, ⌊a⌋₊ + 1 ≤ j → j ≤ ⌊b⌋₊ →
        p * ((j : ℝ) - ((⌊a⌋₊ + 1 : ℕ) : ℝ))
          ≤ w.source.capture j - w.source.capture (⌊a⌋₊ + 1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro _
        simp
      | succ j hj ih =>
        intro hjb
        have h1 := ih (by omega)
        have h2 := hp j (by omega) (by omega)
        push_cast at h1 ⊢
        linarith
    have h1 := hints ⌊b⌋₊ hlt le_rfl
    have h2 := hp ⌊a⌋₊ le_rfl hfloor
    have h3 := hp ⌊b⌋₊ hfloor le_rfl
    rw [w.captured_of_mem hia hia'.le, w.captured_of_mem hib hib'.le]
    push_cast at h1
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (⌊a⌋₊ : ℝ) + 1 - a by linarith) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr hib) (sub_nonneg.mpr h3)]

end Unisono.Spec
