/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ClampedRegulator

/-!
# How long the clamped regulator is away from its target

The clamped regulator of `Unisono.Solutions.Adaptive.ClampedRegulator` stays inside a barrier
while the errors of its targets are at most `E`. This file counts the samples at which it is
outside the least barrier when some targets have larger errors: each such target costs a fixed
number of samples, and a position error at the start costs a number of samples proportional to
it.

* `card_le_of_descent`: a quantity that falls by `c` per step while it is positive, up to
  increments, is at least `c` at no more steps than its start and its increments allow.
* `barrierRad`, `inBarrier_iff`: the least radius of a barrier that holds a position error and a
  pace.
* `barrierRad_step_good`, `barrierRad_step_any`: a step with a target error of at most `E` lowers
  the least radius by `min (h Δ / 2) (u - δ)`, down to `barrierRadius`; a step with any target
  error raises it by at most `(u + δ) + (u + δ)² / (2 h Δ)`.
* `barrierRad_shift`, `barrierRad_rest`: the least radius after the position error changes, and
  at rest.
* `clamped_lqr_card_outside_le`: in a run of the clamped regulator, the samples outside the
  barrier of radius `barrierRadius + min (h Δ / 2) (u - δ)`, counted.

What this file does not show: what the errors of the targets of a run of the adaptive algorithm
are.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Counting the steps of a descent -/

/-- **The steps at which a falling quantity is large** (`card_le_of_descent`). Let `Φ ≥ 0` fall
by `c` per step while it is positive, up to an increment `I (k + 1)` at step `k`. Then `Φ k ≥ c`
at no more than `(Φ 0 + Σ I) / c` of the first `N` steps. -/
theorem card_le_of_descent {Φ I : ℕ → ℝ} {c : ℝ} (hΦ : ∀ k, 0 ≤ Φ k)
    (hstep : ∀ k, Φ (k + 1) ≤ max 0 (Φ k - c) + I (k + 1)) (N : ℕ) :
    c * (((Finset.range N).filter fun k => c ≤ Φ k).card : ℝ) + Φ N
      ≤ Φ 0 + ∑ k ∈ Finset.range N, I (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.sum_insert Finset.notMem_range_self]
    have h := hstep N
    by_cases hc : c ≤ Φ N
    · rw [ite_eq_left hc, Finset.card_insert_of_notMem (by simp)]
      rw [max_eq_right (sub_nonneg.2 hc)] at h
      push_cast
      linarith
    · rw [ite_eq_right hc]
      rw [max_eq_left (by linarith [not_le.1 hc])] at h
      linarith [hΦ N]

/-! ## The least radius of a barrier -/

section Radius

variable {g h u δ E Δ : ℝ}

/-- **The least radius of a barrier that holds the position error `e` and the pace `p`**. -/
def barrierRad (h δ Δ e p : ℝ) : ℝ :=
  max (e + max 0 (δ - p) ^ 2 / (2 * (h * Δ))) (-e + max 0 (δ + p) ^ 2 / (2 * (h * Δ)))

/-- A barrier holds a state exactly when its radius is at least the least radius. -/
theorem inBarrier_iff {B e p : ℝ} :
    InBarrier h u δ Δ B e p ↔ |p| ≤ u ∧ barrierRad h δ Δ e p ≤ B :=
  ⟨fun hb => ⟨hb.1, max_le hb.2.1 hb.2.2⟩,
    fun hb => ⟨hb.1, (le_max_left _ _).trans hb.2, (le_max_right _ _).trans hb.2⟩⟩

/-- The least radius is at least the position error. -/
theorem abs_le_barrierRad (hh : 0 < h) (hΔ : 0 < Δ) (e p : ℝ) : |e| ≤ barrierRad h δ Δ e p := by
  have h1 : 0 ≤ max 0 (δ - p) ^ 2 / (2 * (h * Δ)) := by positivity
  have h2 : 0 ≤ max 0 (δ + p) ^ 2 / (2 * (h * Δ)) := by positivity
  have h3 : e + max 0 (δ - p) ^ 2 / (2 * (h * Δ)) ≤ barrierRad h δ Δ e p := le_max_left _ _
  have h4 : -e + max 0 (δ + p) ^ 2 / (2 * (h * Δ)) ≤ barrierRad h δ Δ e p := le_max_right _ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A step with a small target error lowers the least radius** (`barrierRad_step_good`). -/
theorem barrierRad_step_good {e p ξ d : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u)
    (hΔ : 0 < Δ) (hp : |p| ≤ u) (hξ : |ξ| ≤ E) (hd : |d| ≤ δ) :
    barrierRad h δ Δ (e + d - clampPace u (p + (h * (e + ξ) - g * p)))
        (clampPace u (p + (h * (e + ξ) - g * p)))
      ≤ max (barrierRadius g h u δ E Δ) (barrierRad h δ Δ e p - min (h * Δ / 2) (u - δ)) :=
  (inBarrier_iff.1 ((inBarrier_iff.2 ⟨hp, le_rfl⟩ :
    InBarrier h u δ Δ (barrierRad h δ Δ e p) e p).step_decay hg hh hδ hδu hΔ hξ hd)).2

/-- **A step with any target error raises the least radius by a bounded amount**
(`barrierRad_step_any`). -/
theorem barrierRad_step_any {e d : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (p v : ℝ) (hd : |d| ≤ δ) :
    barrierRad h δ Δ (e + d - clampPace u v) (clampPace u v)
      ≤ barrierRad h δ Δ e p + ((u + δ) + (u + δ) ^ 2 / (2 * (h * Δ))) := by
  have hu : 0 ≤ u := hδ.trans hδu
  obtain ⟨hq1, hq2⟩ := abs_le.1 (abs_clampPace_le hu v)
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have key : ∀ w, w ≤ u + δ → max 0 w ^ 2 / (2 * (h * Δ)) ≤ (u + δ) ^ 2 / (2 * (h * Δ)) :=
    fun w hw => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) hw) 2) (by positivity)
  have he := abs_le.1 (abs_le_barrierRad (δ := δ) hh hΔ e p)
  show max ((e + d - clampPace u v) + max 0 (δ - clampPace u v) ^ 2 / (2 * (h * Δ)))
    (-(e + d - clampPace u v) + max 0 (δ + clampPace u v) ^ 2 / (2 * (h * Δ))) ≤ _
  refine max_le ?_ ?_
  · linarith [key (δ - clampPace u v) (by linarith)]
  · linarith [key (δ + clampPace u v) (by linarith)]

/-- The least radius after the position error changes by `s`. -/
theorem barrierRad_shift (e p s : ℝ) :
    barrierRad h δ Δ (e + s) p ≤ barrierRad h δ Δ e p + |s| := by
  have h3 : e + max 0 (δ - p) ^ 2 / (2 * (h * Δ)) ≤ barrierRad h δ Δ e p := le_max_left _ _
  have h4 : -e + max 0 (δ + p) ^ 2 / (2 * (h * Δ)) ≤ barrierRad h δ Δ e p := le_max_right _ _
  refine max_le ?_ ?_
  · linarith [le_abs_self s]
  · linarith [neg_le_abs s]

/-- The least radius at rest. -/
theorem barrierRad_rest (hδ : 0 ≤ δ) (e : ℝ) :
    barrierRad h δ Δ e 0 = |e| + δ ^ 2 / (2 * (h * Δ)) := by
  unfold barrierRad
  rw [sub_zero, add_zero, max_eq_right hδ, max_add_add_right, abs_eq_max_neg]

end Radius

/-! ## The samples of a run outside the least barrier -/

section Run

variable (c : Weights) (rate : ℝ) {u δ E Δ : ℝ} {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}

/-- One step of the clamped run, in position error and pace. -/
private theorem lqrRun_succ_err' (k : ℕ) :
    x (k + 1) - (lqrRun c rate u x ξ s₀ (k + 1)).1
        = (x k - (lqrRun c rate u x ξ s₀ k).1) + (x (k + 1) - x k - 1)
          - (lqrRun c rate u x ξ s₀ (k + 1)).2
      ∧ (lqrRun c rate u x ξ s₀ (k + 1)).2 = clampPace u ((lqrRun c rate u x ξ s₀ k).2
        + (optGainE c rate * ((x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k)
          - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)) := by
  have hstep : lqrRun c rate u x ξ s₀ (k + 1) = playStep (optGainE c rate) (optGain c rate) u
      (x k + ξ k) (lqrRun c rate u x ξ s₀ k) := rfl
  have e : x k + ξ k - (lqrRun c rate u x ξ s₀ k).1
      = (x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k := by ring
  rw [hstep]
  unfold playStep
  rw [e]
  exact ⟨by ring, rfl⟩

/-- The pace of a clamped run is within the speed bound after its first step, and at its start
if it starts so. -/
private theorem abs_lqrRun_pace_le (hu : 0 ≤ u) (h₀ : |s₀.2| ≤ u) (k : ℕ) :
    |(lqrRun c rate u x ξ s₀ k).2| ≤ u := by
  cases k with
  | zero => exact h₀
  | succ k =>
    rw [(lqrRun_succ_err' c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k).2]
    exact abs_clampPace_le hu _

open Classical in
/-- **The samples of a clamped run outside the least barrier, counted**
(`clamped_lqr_card_outside_le`). Let the targets drift by at most `δ ≤ u` per sample and let the
pace start within the speed bound. Write `c' = min (h Δ / 2) (u - δ)`. Among the first `N`
samples, those at which the least radius of the regulator is at least `barrierRadius + c'`
number, times `c'`, at most what the least radius at the start exceeds `barrierRadius` by, plus
`(u + δ) + (u + δ)² / (2 h Δ) + c'` for each sample whose target error exceeds `E`. -/
theorem clamped_lqr_card_outside_le (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (h₀ : |s₀.2| ≤ u) (N : ℕ) :
    min (optGainE c rate * Δ / 2) (u - δ)
        * (((Finset.range N).filter fun k =>
          barrierRadius (optGain c rate) (optGainE c rate) u δ E Δ
              + min (optGainE c rate * Δ / 2) (u - δ)
            ≤ barrierRad (optGainE c rate) δ Δ (x k - (lqrRun c rate u x ξ s₀ k).1)
              (lqrRun c rate u x ξ s₀ k).2).card : ℝ)
      ≤ max 0 (barrierRad (optGainE c rate) δ Δ (x 0 - s₀.1) s₀.2
          - barrierRadius (optGain c rate) (optGainE c rate) u δ E Δ)
        + ((u + δ) + (u + δ) ^ 2 / (2 * (optGainE c rate * Δ))
            + min (optGainE c rate * Δ / 2) (u - δ))
          * (((Finset.range N).filter fun k => E < |ξ k|).card : ℝ) := by
  have hg := (optGain_pos c rate).le
  have hh := optGainE_pos c rate
  have hu : 0 ≤ u := hδ.trans hδu
  set B₀ := barrierRadius (optGain c rate) (optGainE c rate) u δ E Δ with hB₀
  set c' := min (optGainE c rate * Δ / 2) (u - δ) with hc'
  set G := (u + δ) + (u + δ) ^ 2 / (2 * (optGainE c rate * Δ)) with hG
  have hc0 : 0 ≤ c' := le_min (by positivity) (sub_nonneg.2 hδu)
  have hG0 : 0 ≤ G := by positivity
  set rad : ℕ → ℝ := fun k => barrierRad (optGainE c rate) δ Δ
    (x k - (lqrRun c rate u x ξ s₀ k).1) (lqrRun c rate u x ξ s₀ k).2 with hrad
  set Φ : ℕ → ℝ := fun k => max 0 (rad k - B₀) with hΦ
  set I : ℕ → ℝ := fun k => if E < |ξ (k - 1)| then G + c' else 0 with hI
  have hstep : ∀ k, Φ (k + 1) ≤ max 0 (Φ k - c') + I (k + 1) := by
    intro k
    obtain ⟨h1, h2⟩ := lqrRun_succ_err' c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k
    have hp := abs_lqrRun_pace_le c rate (x := x) (ξ := ξ) hu h₀ k
    have hrk : rad (k + 1) = barrierRad (optGainE c rate) δ Δ
        ((x k - (lqrRun c rate u x ξ s₀ k).1) + (x (k + 1) - x k - 1)
          - clampPace u ((lqrRun c rate u x ξ s₀ k).2
            + (optGainE c rate * ((x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k)
              - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)))
        (clampPace u ((lqrRun c rate u x ξ s₀ k).2
            + (optGainE c rate * ((x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k)
              - optGain c rate * (lqrRun c rate u x ξ s₀ k).2))) := by
      simp only [hrad]
      rw [h1, h2]
    have hIk : I (k + 1) = if E < |ξ k| then G + c' else 0 := by
      simp only [hI, Nat.add_sub_cancel]
    rw [hIk]
    by_cases hξ : E < |ξ k|
    · rw [ite_eq_left hξ]
      have hany := barrierRad_step_any (h := optGainE c rate)
        (e := x k - (lqrRun c rate u x ξ s₀ k).1) hh hδ hδu hΔ (lqrRun c rate u x ξ s₀ k).2
        ((lqrRun c rate u x ξ s₀ k).2
          + (optGainE c rate * ((x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k)
            - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)) (hx k)
      rw [← hrk] at hany
      have h3 : rad (k + 1) ≤ rad k + G := hany
      simp only [hΦ]
      refine max_le (by linarith [le_max_left 0 (max 0 (rad k - B₀) - c')]) ?_
      have h4 := le_max_right 0 (max 0 (rad k - B₀) - c')
      have h5 := le_max_right 0 (rad k - B₀)
      linarith
    · rw [ite_eq_right hξ, add_zero]
      have hgood := barrierRad_step_good (g := optGain c rate) (h := optGainE c rate)
        (e := x k - (lqrRun c rate u x ξ s₀ k).1) hg hh hδ hδu hΔ hp (not_lt.1 hξ) (hx k)
      rw [← hrk] at hgood
      have h3 : rad (k + 1) ≤ max B₀ (rad k - c') := hgood
      simp only [hΦ]
      refine max_le (le_max_left _ _) ?_
      rcases le_total B₀ (rad k - c') with hle | hle
      · rw [max_eq_right hle] at h3
        refine le_max_of_le_right ?_
        linarith [le_max_right 0 (rad k - B₀)]
      · rw [max_eq_left hle] at h3
        exact le_max_of_le_left (by linarith)
  have hcount := card_le_of_descent (Φ := Φ) (I := I) (c := c') (fun k => le_max_left _ _)
    hstep N
  have hΦN : 0 ≤ Φ N := le_max_left _ _
  have hfilter : ((Finset.range N).filter fun k => B₀ + c' ≤ rad k)
      ⊆ (Finset.range N).filter fun k => c' ≤ Φ k := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    simp only [hΦ]
    exact le_max_of_le_right (by linarith [hk.2])
  have hcard : (((Finset.range N).filter fun k => B₀ + c' ≤ rad k).card : ℝ)
      ≤ (((Finset.range N).filter fun k => c' ≤ Φ k).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hfilter)
  have hsumI : ∑ k ∈ Finset.range N, I (k + 1)
      = (G + c') * (((Finset.range N).filter fun k => E < |ξ k|).card : ℝ) := by
    have : ∀ k ∈ Finset.range N, I (k + 1) = if E < |ξ k| then G + c' else 0 := fun k _ => by
      simp only [hI, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h1 := mul_le_mul_of_nonneg_left hcard hc0
  rw [hsumI] at hcount
  have hΦ0 : Φ 0 = max 0 (barrierRad (optGainE c rate) δ Δ (x 0 - s₀.1) s₀.2 - B₀) := rfl
  rw [hΦ0] at hcount
  linarith

end Run

end Unisono.Solutions.Adaptive
