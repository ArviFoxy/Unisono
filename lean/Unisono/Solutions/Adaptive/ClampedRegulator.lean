/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge
public import Unisono.Solutions.Regimes

/-!
# The playout regulator with its pace clamped

The regulator of `Unisono.Solutions.Optimal.LqrPlayout`, with gains `g` on the pace and `h` on the
position error, tracks target positions that drift by at most `δ` per sample and are observed with
errors of at most `E` samples, of any kind. Its pace is clamped to a speed bound `u ≥ δ`. It is
accurate and smooth although the clamp acts.

* **Section 1: the barrier.** While the position error `e` is at least `E + (g / h) u + Δ`, the pace
  `p` turns by at least `h Δ` per sample, so `e + max 0 (δ - p)² / (2 h Δ)` does not grow. Hence
  this is at most every bound `B ≥ barrierRadius` for ever, if it is at the start
  (`InBarrier.step`).
* **Section 2: the run.** The position error stays within `B` from the first sample on, and the pace
  changes by at most `h (B + E) + g u` per sample (`clamped_lqr_barrier_invariant`). The clamp is a
  projection, so the squares of the pace changes sum to at most `h² Σ ξ² + 2 h u (u + δ)` per
  sample, over `1 - g`, for target errors `ξ` (`clamped_lqr_sum_sq_le`).
* **Section 3: segments.** `adaptiveCodedSolutionOfTold_clampedSegment_bounds` gives the latency and
  the roughness of the samples of a played segment; `InBarrier.of_resume` its start after a gap.
* **Section 4: 48 kHz**, with the weights of the regimes and `u = 1 / 1000`: `B = E + 3.6`
  (`clampedRadius_48k_le`) and the roughness cost (`clamped_48k`, `clamped_48k_values`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

/-! ## Section 1: the barrier -/

section Barrier

/-- **The barrier of the clamped regulator** (`InBarrier`), for the position error `e` and the pace
`p`: the pace is within the speed bound `u`, and the error is within `B`, less what it still grows
by while the pace turns at `h Δ` per sample, `(δ - p)² / (2 h Δ)` while the pace is below the drift
`δ` of the target, and likewise on the other side. -/
def InBarrier (h u δ Δ B e p : ℝ) : Prop :=
  |p| ≤ u ∧ e + max 0 (δ - p) ^ 2 / (2 * (h * Δ)) ≤ B
    ∧ -e + max 0 (δ + p) ^ 2 / (2 * (h * Δ)) ≤ B

/-- **The least radius of a barrier** (`barrierRadius`), for target errors of at most `E`: from a
position error of `E + (g / h) u + Δ` on, the pace turns by at least `h Δ` per sample. -/
def barrierRadius (g h u δ E Δ : ℝ) : ℝ :=
  E + g / h * u + Δ + (u + δ) + (u + δ) ^ 2 / (2 * (h * Δ))

private theorem clampPace_neg {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    clampPace u (-v) = -clampPace u v := by
  simp only [clampPace, max_def, min_def]
  split_ifs <;> linarith

/-- The upper side of the barrier is kept by a step. -/
private theorem barrier_upper_step {g h u δ E Δ B e p ξ d : ℝ} (hg : 0 ≤ g) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ) (hB : barrierRadius g h u δ E Δ ≤ B) (hp : |p| ≤ u)
    (hξ : |ξ| ≤ E) (hd : d ≤ δ) (hV : e + max 0 (δ - p) ^ 2 / (2 * (h * Δ)) ≤ B) :
    (e + d - clampPace u (p + (h * (e + ξ) - g * p)))
      + max 0 (δ - clampPace u (p + (h * (e + ξ) - g * p))) ^ 2 / (2 * (h * Δ)) ≤ B := by
  have hu : 0 ≤ u := hδ.trans hδu
  have ha : 0 < h * Δ := mul_pos hh hΔ
  set raw := p + (h * (e + ξ) - g * p) with hraw
  set q := clampPace u raw with hq
  obtain ⟨hq1, -⟩ := abs_le.1 (abs_clampPace_le hu raw)
  obtain ⟨-, hp2⟩ := abs_le.1 hp
  rcases lt_or_ge e (E + g / h * u + Δ) with he | he
  · -- below the threshold, any pace is allowed
    have h1 : max 0 (δ - q) ≤ u + δ := max_le (by linarith) (by linarith)
    have h2 : max 0 (δ - q) ^ 2 / (2 * (h * Δ)) ≤ (u + δ) ^ 2 / (2 * (h * Δ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) h1 2) (by positivity)
    unfold barrierRadius at hB
    linarith
  · -- from the threshold on, the pace turns
    have hturn : p + h * Δ ≤ raw := by
      have h1 : h * (g / h * u + Δ) ≤ h * (e + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hξ).1]) hh.le
      have h2 : h * (g / h * u + Δ) = g * u + h * Δ := by field_simp
      have h3 : g * p ≤ g * u := mul_le_mul_of_nonneg_left hp2 hg
      linarith
    have hqlo : min u (p + h * Δ) ≤ q := by
      rw [hq]
      unfold clampPace
      exact (min_le_min_left u hturn).trans (le_max_right _ _)
    rcases le_or_gt (δ - q) 0 with hw | hw
    · rw [max_eq_left hw]
      have h1 : 0 ≤ max 0 (δ - p) ^ 2 / (2 * (h * Δ)) := by positivity
      rw [zero_pow two_ne_zero, zero_div]
      linarith
    · have hqp : p + h * Δ ≤ q := by
        rcases min_le_iff.1 hqlo with h1 | h1
        · linarith
        · exact h1
      rw [max_eq_right hw.le]
      rw [max_eq_right (by linarith : 0 ≤ δ - p)] at hV
      have hsq : (δ - q) ^ 2 + 2 * (h * Δ) * (δ - q) ≤ (δ - p) ^ 2 := by
        have h1 : (δ - q + h * Δ) ^ 2 ≤ (δ - p) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith [sq_nonneg (h * Δ)]
      have h1 : (δ - q) ^ 2 / (2 * (h * Δ)) + (δ - q) ≤ (δ - p) ^ 2 / (2 * (h * Δ)) := by
        rw [div_add' _ _ _ (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith

variable {g h u δ E Δ B : ℝ}

/-- **A step keeps the barrier** (`InBarrier.step`): for every target error `|ξ| ≤ E` and drift
`|d| ≤ δ`. -/
theorem InBarrier.step {e p ξ d : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u)
    (hΔ : 0 < Δ) (hB : barrierRadius g h u δ E Δ ≤ B) (hb : InBarrier h u δ Δ B e p)
    (hξ : |ξ| ≤ E) (hd : |d| ≤ δ) :
    InBarrier h u δ Δ B (e + d - clampPace u (p + (h * (e + ξ) - g * p)))
      (clampPace u (p + (h * (e + ξ) - g * p))) := by
  have hu : 0 ≤ u := hδ.trans hδu
  obtain ⟨hp, hup, hlo⟩ := hb
  refine ⟨abs_clampPace_le hu _, barrier_upper_step hg hh hδ hδu hΔ hB hp hξ
    ((le_abs_self d).trans hd) hup, ?_⟩
  have h1 := barrier_upper_step (e := -e) (p := -p) (ξ := -ξ) (d := -d) hg hh hδ hδu hΔ hB
    (by rwa [abs_neg]) (by rwa [abs_neg]) ((neg_le_abs d).trans hd) (by rwa [sub_neg_eq_add])
  have e1 : -p + (h * (-e + -ξ) - g * -p) = -(p + (h * (e + ξ) - g * p)) := by ring
  rw [e1, clampPace_neg hu, sub_neg_eq_add, sub_neg_eq_add] at h1
  refine le_of_eq_of_le ?_ h1
  ring

/-- The upper side of the barrier shrinks in a step, down to the least radius. -/
private theorem barrier_upper_decay {e p ξ d : ℝ} (hg : 0 ≤ g) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ) (hp : |p| ≤ u)
    (hξ : |ξ| ≤ E) (hd : d ≤ δ) (hV : e + max 0 (δ - p) ^ 2 / (2 * (h * Δ)) ≤ B) :
    (e + d - clampPace u (p + (h * (e + ξ) - g * p)))
      + max 0 (δ - clampPace u (p + (h * (e + ξ) - g * p))) ^ 2 / (2 * (h * Δ))
      ≤ max (barrierRadius g h u δ E Δ) (B - min (h * Δ / 2) (u - δ)) := by
  have hu : 0 ≤ u := hδ.trans hδu
  have ha : 0 < h * Δ := mul_pos hh hΔ
  set raw := p + (h * (e + ξ) - g * p) with hraw
  set q := clampPace u raw with hq
  obtain ⟨hq1, hq2⟩ := abs_le.1 (abs_clampPace_le hu raw)
  obtain ⟨-, hp2⟩ := abs_le.1 hp
  have hc1 : min (h * Δ / 2) (u - δ) ≤ h * Δ / 2 := min_le_left _ _
  have hc2 : min (h * Δ / 2) (u - δ) ≤ u - δ := min_le_right _ _
  rcases lt_or_ge e (E + g / h * u + Δ) with he | he
  · refine le_max_of_le_left ?_
    have h1 : max 0 (δ - q) ≤ u + δ := max_le (by linarith) (by linarith)
    have h2 : max 0 (δ - q) ^ 2 / (2 * (h * Δ)) ≤ (u + δ) ^ 2 / (2 * (h * Δ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) h1 2) (by positivity)
    unfold barrierRadius
    linarith
  · refine le_max_of_le_right ?_
    have hturn : p + h * Δ ≤ raw := by
      have h1 : h * (g / h * u + Δ) ≤ h * (e + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hξ).1]) hh.le
      have h2 : h * (g / h * u + Δ) = g * u + h * Δ := by field_simp
      have h3 : g * p ≤ g * u := mul_le_mul_of_nonneg_left hp2 hg
      linarith
    have hqlo : min u (p + h * Δ) ≤ q := by
      rw [hq]
      unfold clampPace
      exact (min_le_min_left u hturn).trans (le_max_right _ _)
    have hqp : q < u → p + h * Δ ≤ q := fun hlt => by
      rcases min_le_iff.1 hqlo with h1 | h1
      · linarith
      · exact h1
    rcases le_or_gt (δ - q) 0 with hw | hw
    · rw [max_eq_left hw, zero_pow two_ne_zero, zero_div, add_zero]
      have hT : 0 ≤ max 0 (δ - p) ^ 2 / (2 * (h * Δ)) := by positivity
      rcases le_or_gt u q with hqu | hqu
      · linarith
      · have hqp' := hqp hqu
        rcases le_or_gt (δ - p) 0 with ht | ht
        · linarith
        · rw [max_eq_right ht.le] at hV
          have key : h * Δ / 2 ≤ (q - δ) + (δ - p) ^ 2 / (2 * (h * Δ)) := by
            rw [← sub_nonneg]
            have e1 : (q - δ) + (δ - p) ^ 2 / (2 * (h * Δ)) - h * Δ / 2
                = ((δ - p) ^ 2 + 2 * (h * Δ) * (q - δ) - (h * Δ) ^ 2) / (2 * (h * Δ)) := by
              field_simp
              ring
            rw [e1]
            refine div_nonneg ?_ (by positivity)
            rcases le_or_gt (δ - p) (h * Δ) with hta | hta
            · nlinarith [sq_nonneg (δ - p - h * Δ),
                mul_nonneg ha.le (by linarith : 0 ≤ q - δ - (h * Δ - (δ - p)))]
            · nlinarith [mul_nonneg ha.le (by linarith : 0 ≤ q - δ),
                mul_pos (by linarith : 0 < δ - p - h * Δ) (by linarith : 0 < δ - p + h * Δ)]
          linarith
    · have hqp' := hqp (by linarith)
      rw [max_eq_right hw.le]
      rw [max_eq_right (by linarith : 0 ≤ δ - p)] at hV
      have hsq : (δ - q) ^ 2 + 2 * (h * Δ) * (δ - q) + (h * Δ) ^ 2 ≤ (δ - p) ^ 2 := by
        have h1 : (δ - q + h * Δ) ^ 2 ≤ (δ - p) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith
      have key : (δ - q) + (δ - q) ^ 2 / (2 * (h * Δ)) + h * Δ / 2
          ≤ (δ - p) ^ 2 / (2 * (h * Δ)) := by
        rw [← sub_nonneg]
        have e1 : (δ - p) ^ 2 / (2 * (h * Δ))
              - ((δ - q) + (δ - q) ^ 2 / (2 * (h * Δ)) + h * Δ / 2)
            = ((δ - p) ^ 2 - ((δ - q) ^ 2 + 2 * (h * Δ) * (δ - q) + (h * Δ) ^ 2))
              / (2 * (h * Δ)) := by
          field_simp
          ring
        rw [e1]
        exact div_nonneg (by linarith) (by positivity)
      linarith

/-- **A step shrinks the barrier** (`InBarrier.step_decay`): for every target error `|ξ| ≤ E` and
drift `|d| ≤ δ`, a barrier of radius `B` becomes one of radius `B - min (h Δ / 2) (u - δ)`, or of
the least radius `barrierRadius` if that is larger. So the regulator returns to the least barrier
from any position error, in a number of samples proportional to the error. -/
theorem InBarrier.step_decay {e p ξ d : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u)
    (hΔ : 0 < Δ) (hb : InBarrier h u δ Δ B e p) (hξ : |ξ| ≤ E) (hd : |d| ≤ δ) :
    InBarrier h u δ Δ (max (barrierRadius g h u δ E Δ) (B - min (h * Δ / 2) (u - δ)))
      (e + d - clampPace u (p + (h * (e + ξ) - g * p)))
      (clampPace u (p + (h * (e + ξ) - g * p))) := by
  have hu : 0 ≤ u := hδ.trans hδu
  obtain ⟨hp, hup, hlo⟩ := hb
  refine ⟨abs_clampPace_le hu _, barrier_upper_decay hg hh hδ hδu hΔ hp hξ
    ((le_abs_self d).trans hd) hup, ?_⟩
  have h1 := barrier_upper_decay (g := g) (E := E) (B := B) (e := -e) (p := -p) (ξ := -ξ)
    (d := -d) hg hh hδ hδu hΔ (by rwa [abs_neg]) (by rwa [abs_neg]) ((neg_le_abs d).trans hd)
    (by rw [sub_neg_eq_add]; exact hlo)
  have e1 : -p + (h * (-e + -ξ) - g * -p) = -(p + (h * (e + ξ) - g * p)) := by ring
  rw [e1, clampPace_neg hu, sub_neg_eq_add, sub_neg_eq_add] at h1
  refine le_of_eq_of_le ?_ h1
  ring

/-- Inside a barrier the position error is at most its radius. -/
theorem InBarrier.abs_err_le {e p : ℝ} (hh : 0 < h) (hΔ : 0 < Δ) (hb : InBarrier h u δ Δ B e p) :
    |e| ≤ B := by
  obtain ⟨-, hup, hlo⟩ := hb
  have h1 : 0 ≤ max 0 (δ - p) ^ 2 / (2 * (h * Δ)) := by positivity
  have h2 : 0 ≤ max 0 (δ + p) ^ 2 / (2 * (h * Δ)) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Every start is inside some barrier** (`InBarrier.of_abs_le`), whose radius exceeds the
position error by `(|p| + δ)² / (2 h Δ)`. -/
theorem InBarrier.of_abs_le {e p : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hΔ : 0 < Δ) (hp : |p| ≤ u)
    (he : |e| + (|p| + δ) ^ 2 / (2 * (h * Δ)) ≤ B) : InBarrier h u δ Δ B e p := by
  have key : ∀ w, w ≤ |p| + δ → max 0 w ^ 2 / (2 * (h * Δ)) ≤ (|p| + δ) ^ 2 / (2 * (h * Δ)) :=
    fun w hw => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) hw) 2) (by positivity)
  exact ⟨hp, by linarith [key (δ - p) (by linarith [neg_abs_le p]), le_abs_self e],
    by linarith [key (δ + p) (by linarith [le_abs_self p]), neg_le_abs e]⟩

/-- **A start at rest is inside the barrier** (`InBarrier.of_rest`), for position errors of at most
`E + (g / h) u + Δ + u² / (2 h Δ)`. -/
theorem InBarrier.of_rest {e₀ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hB : barrierRadius g h u δ E Δ ≤ B)
    (he₀ : |e₀| ≤ E + g / h * u + Δ + u ^ 2 / (2 * (h * Δ))) : InBarrier h u δ Δ B e₀ 0 := by
  refine InBarrier.of_abs_le hh hδ hΔ (by rw [abs_zero]; linarith) ?_
  have h1 : u ^ 2 / (2 * (h * Δ)) + δ ^ 2 / (2 * (h * Δ)) ≤ (u + δ) ^ 2 / (2 * (h * Δ)) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  unfold barrierRadius at hB
  rw [abs_zero, zero_add]
  linarith

end Barrier

/-! ## Section 2: the clamped run -/

section Run

/-- The pace moves by at most what the regulator asks for, in its direction. -/
private theorem sq_clampPace_sub_le {u p : ℝ} (hp : |p| ≤ u) (v : ℝ) :
    (clampPace u (p + v) - p) ^ 2 ≤ (clampPace u (p + v) - p) * v := by
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  simp only [clampPace, max_def, min_def]
  split_ifs <;> nlinarith

variable (c : Weights) (rate : ℝ) {u δ E Δ B : ℝ} {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}

/-- One step of the clamped run, in position error and pace. -/
private theorem lqrRun_succ_err (k : ℕ) :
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

/-- **The clamped regulator keeps its barrier** (`clamped_lqr_barrier_invariant`). Every barrier of
radius at least `barrierRadius` is kept: the position error stays within its radius `B` for ever,
from the first sample on, and the pace changes by at most `h (B + E) + g u` per sample. -/
theorem clamped_lqr_barrier_invariant (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hB : barrierRadius (optGain c rate) (optGainE c rate) u δ E Δ ≤ B)
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ E)
    (h₀ : InBarrier (optGainE c rate) u δ Δ B (x 0 - s₀.1) s₀.2) (k : ℕ) :
    InBarrier (optGainE c rate) u δ Δ B (x k - (lqrRun c rate u x ξ s₀ k).1)
        (lqrRun c rate u x ξ s₀ k).2
      ∧ |x k - (lqrRun c rate u x ξ s₀ k).1| ≤ B
      ∧ |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
        ≤ optGainE c rate * (B + E) + optGain c rate * u := by
  have hg := (optGain_pos c rate).le
  have hh := optGainE_pos c rate
  have hb : InBarrier (optGainE c rate) u δ Δ B (x k - (lqrRun c rate u x ξ s₀ k).1)
      (lqrRun c rate u x ξ s₀ k).2 := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      obtain ⟨h1, h2⟩ := lqrRun_succ_err c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k
      rw [h1, h2]
      exact ih.step hg hh hδ hδu hΔ hB (hξ k) (hx k)
  have he := hb.abs_err_le hh hΔ
  refine ⟨hb, he, ?_⟩
  set p := (lqrRun c rate u x ξ s₀ k).2 with hp
  set e := x k - (lqrRun c rate u x ξ s₀ k).1 with he'
  obtain ⟨-, h2⟩ := lqrRun_succ_err c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k
  have hlip : |clampPace u (p + (optGainE c rate * (e + ξ k) - optGain c rate * p)) - p|
      ≤ |optGainE c rate * (e + ξ k) - optGain c rate * p| := by
    have h3 := abs_clampPace_sub_le u (p + (optGainE c rate * (e + ξ k) - optGain c rate * p)) p
    rwa [clampPace_of_abs_le hb.1, add_sub_cancel_left] at h3
  rw [h2]
  refine hlip.trans ((abs_sub _ _).trans (add_le_add ?_ ?_))
  · rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add he (hξ k))) hh.le
  · rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left hb.1 hg

/-- **The clamped regulator returns to the least barrier** (`clamped_lqr_barrier_decay`). From
a barrier of any radius `B`, after `k` samples with target errors of at most `E` the regulator is
inside the barrier of radius `B - k min (h Δ / 2) (u - δ)`, or the least radius `barrierRadius` if
that is larger. -/
theorem clamped_lqr_barrier_decay (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ E)
    (h₀ : InBarrier (optGainE c rate) u δ Δ B (x 0 - s₀.1) s₀.2) (k : ℕ) :
    InBarrier (optGainE c rate) u δ Δ
      (max (barrierRadius (optGain c rate) (optGainE c rate) u δ E Δ)
        (B - k * min (optGainE c rate * Δ / 2) (u - δ)))
      (x k - (lqrRun c rate u x ξ s₀ k).1) (lqrRun c rate u x ξ s₀ k).2 := by
  have hg := (optGain_pos c rate).le
  have hh := optGainE_pos c rate
  have hmono : ∀ {B₁ B₂ e p : ℝ}, B₁ ≤ B₂ → InBarrier (optGainE c rate) u δ Δ B₁ e p →
      InBarrier (optGainE c rate) u δ Δ B₂ e p :=
    fun hB hb => ⟨hb.1, hb.2.1.trans hB, hb.2.2.trans hB⟩
  induction k with
  | zero =>
    refine hmono (le_max_of_le_right ?_) h₀
    simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := lqrRun_succ_err c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k
    rw [h1, h2]
    refine hmono ?_ (ih.step_decay hg hh hδ hδu hΔ (hξ k) (hx k))
    refine max_le (le_max_left _ _) ?_
    rcases le_total (barrierRadius (optGain c rate) (optGainE c rate) u δ E Δ)
        (B - k * min (optGainE c rate * Δ / 2) (u - δ)) with hle | hle
    · rw [max_eq_right hle]
      refine le_max_of_le_right (le_of_eq ?_)
      push_cast
      ring
    · rw [max_eq_left hle]
      by_cases hc : 0 ≤ min (optGainE c rate * Δ / 2) (u - δ)
      · exact le_max_of_le_left (by linarith)
      · have hδu' : 0 ≤ u - δ := sub_nonneg.2 hδu
        have hpos : 0 ≤ optGainE c rate * Δ / 2 := by positivity
        exact absurd (le_min hpos hδu') hc

/-- **The pace changes of the clamped regulator, squared and summed**
(`clamped_lqr_sum_sq_le`). Over `N` samples in which the position error stays within `B`, they are
at most what the target errors contribute, `h² Σ ξ²`, with `2 h u (u + δ)` per sample and
`4 h u B + g u²` once, divided by `1 - g`. The clamp is a projection, so it moves the pace in the
direction that the regulator asks for, and what it asks for sums up to boundary terms. -/
theorem clamped_lqr_sum_sq_le (hu : 0 ≤ u) (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ)
    (hs₀ : |s₀.2| ≤ u) (hB : ∀ k, |x k - (lqrRun c rate u x ξ s₀ k).1| ≤ B) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2) ^ 2
      ≤ (optGainE c rate ^ 2 * ∑ k ∈ Finset.range N, ξ k ^ 2
          + 2 * optGainE c rate * u * (u + δ) * N
          + (4 * optGainE c rate * u * B + optGain c rate * u ^ 2)) / (1 - optGain c rate) := by
  set g := optGain c rate with hg
  set h := optGainE c rate with hh
  have hg0 : 0 < g := optGain_pos c rate
  have hg1 : g < 1 := optGain_lt_one c rate
  have hh0 : 0 < h := optGainE_pos c rate
  set s := lqrRun c rate u x ξ s₀ with hs
  have hp : ∀ k, |(s k).2| ≤ u := fun k => by
    cases k with
    | zero => exact hs₀
    | succ k =>
      rw [(lqrRun_succ_err c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k).2]
      exact abs_clampPace_le hu _
  -- a potential that the squares are paid from
  set Φ : ℕ → ℝ := fun k => h * ((s k).2 * (x k - (s k).1)) - g / 2 * (s k).2 ^ 2 with hΦ
  have hstep : ∀ k, (1 - g) * ((s (k + 1)).2 - (s k).2) ^ 2
      ≤ h ^ 2 * ξ k ^ 2 + 2 * h * u * (u + δ) + 2 * (Φ (k + 1) - Φ k) := fun k => by
    obtain ⟨h1, h2⟩ := lqrRun_succ_err c rate (u := u) (x := x) (ξ := ξ) (s₀ := s₀) k
    have h3 := sq_clampPace_sub_le (hp k) (h * ((x k - (s k).1) + ξ k) - g * (s k).2)
    rw [← h2] at h3
    have h4 := (hp (k + 1))
    set p := (s k).2 with hp'
    set q := (s (k + 1)).2 with hq
    set e := x k - (s k).1 with he
    have e1 : Φ (k + 1) = h * (q * (e + (x (k + 1) - x k - 1) - q)) - g / 2 * q ^ 2 := by
      simp only [hΦ]
      rw [h1]
    have e2 : Φ k = h * (p * e) - g / 2 * p ^ 2 := rfl
    have h5 : q * q - q * (x (k + 1) - x k - 1) ≤ u * (u + δ) := by
      have h6 : |q * (q - (x (k + 1) - x k - 1))| ≤ u * (u + δ) := by
        rw [abs_mul]
        exact mul_le_mul h4 ((abs_sub _ _).trans (add_le_add h4 (hx k))) (abs_nonneg _) hu
      have := (le_abs_self _).trans h6
      linarith
    have h6 : h * (q * q - q * (x (k + 1) - x k - 1)) ≤ h * (u * (u + δ)) :=
      mul_le_mul_of_nonneg_left h5 hh0.le
    rw [e1, e2]
    nlinarith [sq_nonneg (q - p - h * ξ k)]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hstep k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_range_sub] at h1
  have hΦle : ∀ k, |h * ((s k).2 * (x k - (s k).1))| ≤ h * (u * B) := fun k => by
    rw [abs_mul, abs_of_pos hh0, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp k) (hB k) (abs_nonneg _) hu) hh0.le
  have hsq : (s 0).2 ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp 0) 2
  rw [le_div_iff₀ (by linarith)]
  have h2 := (abs_le.1 (hΦle N)).2
  have h3 := (abs_le.1 (hΦle 0)).1
  have h4 : 0 ≤ g / 2 * (s N).2 ^ 2 := by positivity
  have h5 : g / 2 * (s 0).2 ^ 2 ≤ g / 2 * u ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
  simp only [hΦ] at h1
  linarith

end Run

/-! ## Section 3: the segments that a speaker plays -/

section Segments

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- A sample period is within `(e^κ - 1) / rate` of `1 / rate`. -/
private theorem abs_period_le (m : Told H R) {D : ℝ}
    (h1 : Real.exp (-m.clockTolerance) / m.rate ≤ D) (h2 : D ≤ Real.exp m.clockTolerance / m.rate) :
    |D - 1 / m.rate| ≤ (Real.exp m.clockTolerance - 1) / m.rate := by
  have h3 : 1 - Real.exp m.clockTolerance ≤ Real.exp (-m.clockTolerance) - 1 := by
    linarith [Real.add_one_le_exp m.clockTolerance, Real.add_one_le_exp (-m.clockTolerance)]
  have h4 := div_le_div_of_nonneg_right h3 m.rate_pos.le
  rw [sub_div, sub_div] at h4
  rw [abs_le, sub_div]
  constructor <;> linarith

/-- Every true time is the capture time of some position of the source. -/
private theorem exists_captured (hw : Devices m f d w) (hd : d.Regular f)
    (hκ : Real.exp m.clockTolerance < 2) (t : Time) : ∃ x, w.captured x = t := by
  refine w.exists_captured_eq (ε := Real.exp m.clockTolerance - 1) (fun n => ?_)
    (by linarith [Real.one_le_exp m.clockTolerance_nonneg]) (by linarith) t
  rw [hw.rate_eq]
  obtain ⟨h1, h2⟩ := devices_capture_succ_bounds hw hd n
  exact abs_period_le m h1 h2

/-- The positions of a latency advance by about one per sample. -/
private theorem abs_captured_step_le (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {k : ℕ}
    {x x' z : ℝ} (hx : w.captured x = (w.speaker r).out k - z)
    (hx' : w.captured x' = (w.speaker r).out (k + 1) - z) :
    |x' - x - 1| ≤ Real.exp (2 * m.clockTolerance) - 1 := by
  obtain ⟨h1, h2⟩ := devices_out_succ_bounds hw hd r k
  have hrate := m.rate_pos
  have hp := Real.exp_pos (-m.clockTolerance)
  have hp' := Real.exp_pos m.clockTolerance
  have hdiff : w.captured x' - w.captured x
      = (w.speaker r).out (k + 1) - (w.speaker r).out k := by
    rw [hx, hx']
    ring
  have hle : x ≤ x' := by
    by_contra hlt
    have h3 := (devices_captured_sub_bounds hw hd (not_le.1 hlt).le).1
    have h4 := mul_nonneg (sub_nonneg.2 (not_le.1 hlt).le) (div_pos hp hrate).le
    linarith [div_pos hp hrate]
  obtain ⟨h3, h4⟩ := devices_captured_sub_bounds hw hd hle
  rw [hdiff] at h3 h4
  have hup : x' - x ≤ Real.exp (2 * m.clockTolerance) := by
    have h5 := h3.trans h2
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hrate] at h5
    rwa [show 2 * m.clockTolerance = m.clockTolerance - -m.clockTolerance by ring, Real.exp_sub,
      le_div_iff₀ hp]
  have hlo : Real.exp (-(2 * m.clockTolerance)) ≤ x' - x := by
    have h5 := h1.trans h4
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hrate] at h5
    rwa [show -(2 * m.clockTolerance) = -m.clockTolerance - m.clockTolerance by ring, Real.exp_sub,
      div_le_iff₀ hp']
  rw [abs_le]
  constructor <;> linarith [Real.add_one_le_exp (2 * m.clockTolerance),
    Real.add_one_le_exp (-(2 * m.clockTolerance))]

/-- The latency of a sample from its position error, which is relative to the next sample. -/
theorem latency_of_err (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {k : ℕ}
    {x pos z B : ℝ} (hx : w.captured x = (w.speaker r).out (k + 1) - z) (herr : |x - pos| ≤ B) :
    |((w.speaker r).out k - w.captured pos) - (z - 1 / m.rate)|
      ≤ (Real.exp m.clockTolerance * (B + 1) - 1) / m.rate := by
  set D := (w.speaker r).out (k + 1) - (w.speaker r).out k with hD
  have hL := sampleLatency_sub_target_le_of_pos_err hw hd (r := r) (k := k) (pos := pos)
    (L_tgt := z - D) (by rw [hx, hD]; ring) (B_pos := B) (by rw [abs_sub_comm]; exact herr)
  obtain ⟨h1, h2⟩ := devices_out_succ_bounds hw hd r k
  have e : ((w.speaker r).out k - w.captured pos) - (z - 1 / m.rate)
      = (((w.speaker r).out k - w.captured pos) - (z - D)) - (D - 1 / m.rate) := by ring
  rw [e]
  refine ((abs_sub _ _).trans (add_le_add hL (abs_period_le m h1 h2))).trans_eq ?_
  ring

variable [DecidableEq H]

/-- **A played segment of the clamped regulator** (`ClampedSegment`). Speaker `r` plays all samples
`k₀, …, k₀ + N + 1`. The target position that its host computes for each sample after the first is
within `E` of the position whose latency is `z`, and at `k₀` the regulator's position and pace are
inside the barrier relative to that of the next sample. -/
structure ClampedSegment (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (z E Δ B : ℝ) (k₀ N : ℕ) : Prop where
  /-- The requests of the samples, and the targets computed at them. -/
  steps : ∃ b_of n_of : ℕ → ℕ,
    (∀ i ≤ N + 1, k₀ + i ∈ (w.speaker r).block (b_of i)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).askedNext r
          = b_of i
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.due)
          = some (.asked r (b_of i)))
    ∧ (∀ i < N + 1, ∀ x, w.captured x = (w.speaker r).out (k₀ + i + 1) - z →
      |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) - x| ≤ E)
    ∧ ∀ x, w.captured x = (w.speaker r).out (k₀ + 1) - z →
      InBarrier (optGainE c m.rate) u (Real.exp (2 * m.clockTolerance) - 1) Δ B
        (x - (stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n_of 0) (b_of 0) k₀).1)
        (stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n_of 0) (b_of 0) k₀).2
  /-- Every sample is played. -/
  played : ∀ i ≤ N + 1,
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)).isSome

/-- A played segment is a run of the clamped regulator. -/
private theorem ClampedSegment.exists_run (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+}
    {c : Weights} {u adaptTime : ℝ} {r : Fin R} {z E Δ B : ℝ} {k₀ N : ℕ}
    (hκ : Real.exp m.clockTolerance < 2) (hE : 0 ≤ E)
    (hseg : ClampedSegment m w la c u adaptTime r z E Δ B k₀ N) :
    ∃ (x ξ : ℕ → ℝ) (s₀ : ℝ × ℝ), (∀ i, w.captured (x i) = (w.speaker r).out (k₀ + i + 1) - z)
      ∧ (∀ i, |x (i + 1) - x i - 1| ≤ Real.exp (2 * m.clockTolerance) - 1) ∧ (∀ i, |ξ i| ≤ E)
      ∧ InBarrier (optGainE c m.rate) u (Real.exp (2 * m.clockTolerance) - 1) Δ B (x 0 - s₀.1) s₀.2
      ∧ ∀ i ≤ N + 1, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)
        = some (lqrRun c m.rate u x ξ s₀ i).1 := by
  classical
  obtain ⟨b_of, n_of, hstep, htarget, hstart⟩ := hseg.steps
  choose x hx using fun i : ℕ => exists_captured hw hd hκ ((w.speaker r).out (k₀ + i + 1) - z)
  set ξ : ℕ → ℝ := fun i => if i < N + 1 then
    stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) - x i else 0 with hξ
  have hξ_le : ∀ i, |ξ i| ≤ E := fun i => by
    by_cases hi : i < N + 1
    · simp only [hξ, ite_eq_left hi]
      exact htarget i hi (x i) (hx i)
    · simp only [hξ, ite_eq_right hi, abs_zero]
      exact hE
  have htgt : ∀ i < N + 1, stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
      w la r (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξ i := fun i hi => by
    simp only [hξ, ite_eq_left hi]
    ring
  exact ⟨x, ξ, _, hx, fun i => abs_captured_step_le hw hd (hx i) (hx (i + 1)), hξ_le,
    hstart (x 0) (hx 0), fun i hi => (adaptiveCodedSolutionOfTold_matches_lqrRun m la c u adaptTime
      w r k₀ (N + 1) b_of n_of x ξ _ hstep hseg.played rfl htgt i hi).2⟩

omit [DecidableEq H] in
/-- **A sample that a speaker resumes at is inside the barrier** (`InBarrier.of_resume`), when it is
played without a pace, within `E` of its position with latency `z`, and the lead of one sample is
small enough. -/
theorem InBarrier.of_resume (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {k : ℕ}
    {h g u E Δ B z pos : ℝ} (hκ : Real.exp m.clockTolerance < 2) (hh : 0 < h) (hΔ : 0 < Δ)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u)
    (hB : barrierRadius g h u (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ B)
    (hlead : Real.exp (2 * m.clockTolerance) ≤ g / h * u + Δ + u ^ 2 / (2 * (h * Δ)))
    (hpos : ∀ x, w.captured x = (w.speaker r).out k - z → |pos - x| ≤ E) {x : ℝ}
    (hx : w.captured x = (w.speaker r).out (k + 1) - z) :
    InBarrier h u (Real.exp (2 * m.clockTolerance) - 1) Δ B (x - pos) 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_captured hw hd hκ ((w.speaker r).out k - z)
  have h1 := abs_captured_step_le hw hd hx₀ hx
  have h2 := hpos x₀ hx₀
  have hδ : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 := (abs_nonneg _).trans h1
  refine InBarrier.of_rest hh hδ hδu hΔ hB ?_
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  obtain ⟨h5, h6⟩ := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The mean square pace change of the clamped regulator** (`clampedMeanSq`), for target errors of
at most `E`, by `clamped_lqr_sum_sq_le`. -/
def clampedMeanSq (g h u δ E : ℝ) : ℝ := (h ^ 2 * E ^ 2 + 2 * h * u * (u + δ)) / (1 - g)

private theorem clampedMeanSq_nonneg {g h u δ : ℝ} (E : ℝ) (hg : g < 1) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hδ : 0 ≤ δ) : 0 ≤ clampedMeanSq g h u δ E :=
  div_nonneg (by positivity) (by linarith)

/-- What the two ends of a segment add to the squares of its pace changes. -/
def clampedEdgeSq (g h u B : ℝ) : ℝ := (4 * h * u * B + g * u ^ 2) / (1 - g)

omit [DecidableEq H] in
/-- The roughness of a sample from the pace change after it. -/
private theorem roughnessCost_le_of_run (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) {r : Fin R} {k : ℕ} {c : Weights} {u : ℝ} {x ξ : ℕ → ℝ}
    {s₀ : ℝ × ℝ} {i : ℕ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h0 : plays r k = some (lqrRun c m.rate u x ξ s₀ i).1)
    (h1 : plays r (k + 1) = some (lqrRun c m.rate u x ξ s₀ (i + 1)).1)
    (h2 : plays r (k + 2) = some (lqrRun c m.rate u x ξ s₀ (i + 2)).1) {Δp : ℝ}
    (hΔ : |(lqrRun c m.rate u x ξ s₀ (i + 2)).2 - (lqrRun c m.rate u x ξ s₀ (i + 1)).2| ≤ Δp) :
    w.roughnessCost plays r k ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δp) := by
  have hstep : ∀ j, (lqrRun c m.rate u x ξ s₀ (j + 1)).1 - (lqrRun c m.rate u x ξ s₀ j).1
      = 1 + (lqrRun c m.rate u x ξ s₀ (j + 1)).2 := fun j => by
    simp only [lqrRun, playRun, playStep]
    ring
  have hst : ∀ j, |(lqrRun c m.rate u x ξ s₀ (j + 1)).1 - (lqrRun c m.rate u x ξ s₀ j).1 - 1| ≤ u :=
    fun j => by
      rw [hstep j, add_sub_cancel_left]
      exact abs_clampPace_le hu0 _
  refine roughnessCost_le_of_pace_change hw hd plays r k hu1 h0 h1 h2 (hst i) (hst (i + 1)) ?_
  rw [hstep (i + 1), hstep i]
  refine le_of_eq_of_le ?_ hΔ
  congr 1
  ring

omit [DecidableEq H] in
/-- The roughness of a run from its squared pace changes. -/
private theorem sum_roughnessCost_le_of_run (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) {r : Fin R} {k₀ N : ℕ} {c : Weights} {u δ E B : ℝ}
    {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hplay : ∀ i ≤ N + 1, plays r (k₀ + i) = some (lqrRun c m.rate u x ξ s₀ i).1)
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ E) (hs₀ : |s₀.2| ≤ u)
    (hB : ∀ k, |x k - (lqrRun c m.rate u x ξ s₀ k).1| ≤ B) :
    ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
      ≤ ENNReal.ofReal ((N + 1) * sampleRoughnessOfPaceChange m u
          (Real.sqrt (clampedMeanSq (optGain c m.rate) (optGainE c m.rate) u δ E))
        + 2 * m.rate * Real.exp (5 * m.clockTolerance)
          * clampedEdgeSq (optGain c m.rate) (optGainE c m.rate) u B) := by
  set s := lqrRun c m.rate u x ξ s₀ with hs
  set M := clampedMeanSq (optGain c m.rate) (optGainE c m.rate) u δ E with hM
  have hrate := m.rate_pos
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hx 0)
  have hM0 : 0 ≤ M := clampedMeanSq_nonneg E (optGain_lt_one c m.rate) (optGainE_pos c m.rate).le
    hu0 hδ
  set A := 2 * m.rate * Real.exp (5 * m.clockTolerance) with hA
  have hA0 : 0 ≤ A := by positivity
  set D := 2 * m.rate * Real.exp m.clockTolerance * clockSpeedDriftErr m u ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hrough : ∀ v, sampleRoughnessOfPaceChange m u v = A * v ^ 2 + D := fun v => rfl
  set v : ℕ → ℝ := fun i => (s (i + 1)).2 - (s i).2 with hv
  have hone : ∀ i ∈ Finset.range N, w.roughnessCost plays r (k₀ + i)
      ≤ ENNReal.ofReal (A * v (i + 1) ^ 2 + D) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have h1 := roughnessCost_le_of_run hw hd plays (k := k₀ + i) hu0 hu1 (hplay i (by omega))
      (by simpa [Nat.add_assoc] using hplay (i + 1) (by omega))
      (by simpa [Nat.add_assoc] using hplay (i + 2) (by omega)) (le_refl |v (i + 1)|)
    rwa [hrough, sq_abs] at h1
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hξ2 := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (fun k => ξ k ^ 2) (E ^ 2)
    fun k _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hξ k) 2
  rw [Finset.card_range, nsmul_eq_mul] at hξ2
  have h1 : ∑ k ∈ Finset.range (N + 1), v k ^ 2
      ≤ (N + 1 : ℕ) * M + clampedEdgeSq (optGain c m.rate) (optGainE c m.rate) u B := by
    refine (clamped_lqr_sum_sq_le c m.rate hu0 hx hs₀ hB (N + 1)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hξ2 (sq_nonneg (optGainE c m.rate))
    rw [hM]
    unfold clampedMeanSq clampedEdgeSq
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [optGain_lt_one c m.rate])
  have h2 : ∑ i ∈ Finset.range N, v (i + 1) ^ 2 ≤ ∑ i ∈ Finset.range (N + 1), v i ^ 2 := by
    rw [Finset.sum_range_succ']
    linarith [sq_nonneg (v 0)]
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hA0
  rw [hrough, Real.sq_sqrt hM0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast at h3
  linarith

/-- **The clamped regulator on a played segment**
(`adaptiveCodedSolutionOfTold_clampedSegment_bounds`). For target errors of at most `E`, whatever
part of them is fast, every sample of the segment, from its first one,
* plays within `(e^κ (B + 1) - 1) / rate` of the latency `z - 1 / rate`, so within
  `(e^κ / rate) (B + 1)` of `z`, with `κ = m.clockTolerance`, and
* has the roughness of pace changes of at most `h (B + E) + g u`; and
* all samples together have that of pace changes with mean square `clampedMeanSq`, and
  `clampedEdgeSq` once. -/
theorem adaptiveCodedSolutionOfTold_clampedSegment_bounds (hw : Devices m f d w) (hd : d.Regular f)
    {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {z E Δ B : ℝ} {k₀ N : ℕ} (hu1 : u < 1)
    (hE : 0 ≤ E) (hΔ : 0 < Δ) (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u)
    (hB : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ B)
    (hseg : ClampedSegment m w la c u adaptTime r z E Δ B k₀ N) :
    (∀ i ≤ N + 1, ∀ pos,
        (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i) = some pos →
        |((w.speaker r).out (k₀ + i) - w.captured pos) - (z - 1 / m.rate)|
            ≤ (Real.exp m.clockTolerance * (B + 1) - 1) / m.rate
          ∧ |((w.speaker r).out (k₀ + i) - w.captured pos) - z|
            ≤ Real.exp m.clockTolerance / m.rate * (B + 1))
      ∧ (∀ k ∈ Finset.Ico k₀ (k₀ + N),
        w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
          ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u
            (optGainE c m.rate * (B + E) + optGain c m.rate * u)))
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N),
        w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
        ≤ ENNReal.ofReal ((N + 1) * sampleRoughnessOfPaceChange m u (Real.sqrt (clampedMeanSq
            (optGain c m.rate) (optGainE c m.rate) u (Real.exp (2 * m.clockTolerance) - 1) E))
          + 2 * m.rate * Real.exp (5 * m.clockTolerance)
            * clampedEdgeSq (optGain c m.rate) (optGainE c m.rate) u B) := by
  have hδ : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by linarith [m.clockTolerance_nonneg])]
  have hu0 : 0 ≤ u := hδ.trans hδu
  have hκ : Real.exp m.clockTolerance < 2 := by
    have h1 := Real.exp_le_exp.2 (show m.clockTolerance ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])
    linarith
  obtain ⟨x, ξ, s₀, hx, hxstep, hξ, hstart, hplay⟩ := hseg.exists_run hw hd hκ hE
  have hinv := clamped_lqr_barrier_invariant c m.rate hδ hδu hΔ hB hxstep hξ hstart
  have hrate := m.rate_pos
  refine ⟨fun i hi pos hpos => ?_, fun k hk => ?_, ?_⟩
  · rw [hplay i hi] at hpos
    have hpos' := Option.some.inj hpos
    have h1 := latency_of_err hw hd (r := r) (k := k₀ + i) (hx i) (hinv i).2.1
    rw [hpos'] at h1
    refine ⟨h1, (abs_sub_le _ (z - 1 / m.rate) _).trans ((add_le_add h1 (le_refl _)).trans_eq ?_)⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    ring
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨i, rfl⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
    exact roughnessCost_le_of_run hw hd _ hu0 hu1 (hplay i (by omega))
      (by simpa [Nat.add_assoc] using hplay (i + 1) (by omega))
      (by simpa [Nat.add_assoc] using hplay (i + 2) (by omega)) (hinv (i + 1)).2.2
  · exact sum_roughnessCost_le_of_run hw hd _ hu0 hu1 hplay hxstep hξ hstart.1
      fun k => (hinv k).2.1

end Segments

/-! ## Section 4: the numbers at 48 kHz -/

section Numbers

private theorem lt_of_weight_lt {a b : ℝ} (hb : 0 < b) (ha : a < 1)
    (h : Unisono.Model.Regulation.weight a < Unisono.Model.Regulation.weight b) : a < b := by
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · exact lt_asymm h (Unisono.Model.Regulation.weight_strictMono hb hlt ha)
  · exact h.ne (by rw [heq])

private theorem exp_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg h0]))).2
  linarith

/-- The drift of the targets at the clock tolerance of the regimes. -/
private theorem drift_mem : 0 ≤ Real.exp (2 * (1 / 20000)) - 1
    ∧ Real.exp (2 * (1 / 20000)) - 1 ≤ 10001 / 100000000 := by
  have h1 := Real.one_le_exp (show (0 : ℝ) ≤ 2 * (1 / 20000) by norm_num)
  have h2 := exp_le (show (0 : ℝ) ≤ 2 * (1 / 20000) by norm_num) (by norm_num)
  constructor <;> linarith

variable {c : Weights} (hc : c = Regimes.lowLatencyWeights ∨ c = Regimes.lipSyncWeights)
include hc

/-- The gains of the regulator at 48 kHz for the weights of both profiles. -/
private theorem gains_mem : (1170 / 1000000 < optGain c 48000 ∧ optGain c 48000 < 1171 / 1000000)
    ∧ 684 / 1000000000 < optGainE c 48000 ∧ optGainE c 48000 < 687 / 1000000000 := by
  have hpos : 0 < (c.roughness : ℝ) ∧ 0 < timingWeight c := by
    rcases hc with rfl | rfl <;>
      constructor <;> norm_num [timingWeight, Regimes.lowLatencyWeights, Regimes.lipSyncWeights]
  have hw := weight_optGain hpos.1 hpos.2 (show (0 : ℝ) < 48000 by norm_num)
  have hg : 1170 / 1000000 < optGain c 48000 ∧ optGain c 48000 < 1171 / 1000000 := by
    constructor
    · refine lt_of_weight_lt (optGain_pos c 48000) (by norm_num) ?_
      rw [hw]
      rcases hc with rfl | rfl <;> norm_num [Unisono.Model.Regulation.weight, timingWeight,
        Regimes.lowLatencyWeights, Regimes.lipSyncWeights]
    · refine lt_of_weight_lt (by norm_num) (optGain_lt_one c 48000) ?_
      rw [hw]
      rcases hc with rfl | rfl <;> norm_num [Unisono.Model.Regulation.weight, timingWeight,
        Regimes.lowLatencyWeights, Regimes.lipSyncWeights]
  refine ⟨hg, ?_⟩
  have h3 : 0 < 2 - optGain c 48000 := by linarith
  unfold optGainE Unisono.Model.Regulation.gainE
  constructor
  · rw [lt_div_iff₀ h3]
    nlinarith
  · rw [div_lt_iff₀ h3]
    nlinarith

/-- **The radius of the barrier at 48 kHz** (`clampedRadius_48k_le`), with a speed bound of
`1 / 1000`: target errors of at most `E` samples give position errors of at most `E + 18 / 5`, for
every `E`. The second part is the condition of `InBarrier.of_resume`. -/
theorem clampedRadius_48k_le (E : ℝ) :
    barrierRadius (optGain c 48000) (optGainE c 48000) (1 / 1000)
        (Real.exp (2 * (1 / 20000)) - 1) E (19 / 20) ≤ E + 18 / 5
      ∧ Real.exp (2 * (1 / 20000)) ≤ optGain c 48000 / optGainE c 48000 * (1 / 1000) + 19 / 20
        + (1 / 1000) ^ 2 / (2 * (optGainE c 48000 * (19 / 20))) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := gains_mem hc
  obtain ⟨h5, h6⟩ := drift_mem
  have e : optGainE c 48000 = optGain c 48000 ^ 2 / (2 - optGain c 48000) := rfl
  set g := optGain c 48000
  set h := optGainE c 48000
  set δ := Real.exp (2 * (1 / 20000)) - 1 with hδ
  have hh : 0 < h := by linarith
  have hq1 : g / h ≤ 17085 / 10 := by
    rw [div_le_iff₀ hh, e, mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have hq2 : 1000 ≤ g / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hsq : (1 / 1000 + δ) ^ 2 / (2 * (h * (19 / 20))) ≤ 932 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsq' : 0 ≤ (1 / 1000 : ℝ) ^ 2 / (2 * (h * (19 / 20))) := by positivity
  unfold barrierRadius
  constructor <;> linarith

variable {H : Type} {R : ℕ} {m : Told H R} (hrate : m.rate = 48000)
  (hκ : m.clockTolerance = 1 / 20000) (hdrift : m.driftBound ≤ 1 / 10000000)
include hrate hκ hdrift

omit hc in
/-- The roughness cost per second, with weight `100`, of pace changes of mean square `v²`. -/
private theorem roughness_le (v : ℝ) : 100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000) v
    ≤ 460920000000 * v ^ 2 + 1 / 1000000 := by
  obtain ⟨-, h6⟩ := drift_mem
  have hE5 : Real.exp (5 * m.clockTolerance) ≤ 100026 / 100000 := by
    rw [hκ]
    exact (exp_le (by norm_num) (by norm_num)).trans (by norm_num)
  have hE1 : Real.exp m.clockTolerance ≤ 10001 / 10000 := by
    rw [hκ]
    exact (exp_le (by norm_num) (by norm_num)).trans (by norm_num)
  have hE2 : Real.exp (2 * m.clockTolerance) ≤ 10002 / 10000 := by
    rw [hκ]
    linarith
  have hstep0 : 0 ≤ clockPeriodLogStep m := div_nonneg (mul_nonneg (mul_nonneg zero_le_two
    m.driftBound_nonneg) (Real.exp_pos _).le) m.rate_pos.le
  have hstep : clockPeriodLogStep m ≤ 5 / 1000000000000 := by
    unfold clockPeriodLogStep
    rw [hrate, div_le_iff₀ (by norm_num)]
    have := mul_le_mul hdrift hE1 (Real.exp_pos _).le (by norm_num)
    linarith
  have hdr : clockSpeedDriftErr m (1 / 1000) ≤ 1 / 10000000000 := by
    have h1 := exp_le (show 0 ≤ 5 * clockPeriodLogStep m by linarith) (by linarith)
    have h2 : Real.exp (5 * clockPeriodLogStep m) - 1 ≤ 3 / 100000000000 := by nlinarith
    have h3 := Real.one_le_exp (show 0 ≤ 5 * clockPeriodLogStep m by linarith)
    have h4 := mul_le_mul hE2 h2 (by linarith) (by norm_num)
    unfold clockSpeedDriftErr
    nlinarith
  have hdr0 : 0 ≤ clockSpeedDriftErr m (1 / 1000) := by
    have h3 := Real.one_le_exp (show 0 ≤ 5 * clockPeriodLogStep m by linarith)
    unfold clockSpeedDriftErr
    have : 0 ≤ Real.exp (5 * clockPeriodLogStep m) - 1 := by linarith
    positivity
  have hdr2 : clockSpeedDriftErr m (1 / 1000) ^ 2 ≤ (1 / 10000000000) ^ 2 :=
    pow_le_pow_left₀ hdr0 hdr 2
  unfold sampleRoughnessOfPaceChange
  rw [hrate]
  have h7 := mul_le_mul_of_nonneg_right hE5 (sq_nonneg v)
  have h8 := mul_le_mul hE1 hdr2 (sq_nonneg _) (by norm_num)
  nlinarith

include hc

/-- **The clamped regulator at 48 kHz** (`clamped_48k`), with the weights of either profile, a clock
tolerance of `1 / 20000` and a speed bound of `1 / 1000`, for target errors of at most `E` samples.
The roughness of a sample costs at most `0.461 (1.374 E + 3.645)²` per second, and on average over a
long segment at most `0.218 E² + 0.7`; the latency is within `(E + 3.6) / 48000` of `z - 1 / rate`,
up to a ten-thousandth. -/
theorem clamped_48k {E : ℝ} (hE : 0 ≤ E) :
    100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000)
        (optGainE c 48000 * ((E + 18 / 5) + E) + optGain c 48000 * (1 / 1000))
        ≤ 461 / 1000 * (1374 / 1000 * E + 3645 / 1000) ^ 2 + 1 / 1000000
      ∧ 100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000) (Real.sqrt (clampedMeanSq
          (optGain c 48000) (optGainE c 48000) (1 / 1000) (Real.exp (2 * (1 / 20000)) - 1) E))
        ≤ 218 / 1000 * E ^ 2 + 7 / 10
      ∧ (Real.exp m.clockTolerance * ((E + 18 / 5) + 1) - 1) / m.rate
        ≤ (E + 18 / 5 + (E + 23 / 5) / 10000) / 48000 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := gains_mem hc
  obtain ⟨h5, h6⟩ := drift_mem
  have hrough := roughness_le hrate hκ hdrift
  set g := optGain c 48000
  set h := optGainE c 48000
  set δ := Real.exp (2 * (1 / 20000)) - 1
  have hh : 0 ≤ h := by linarith
  refine ⟨(hrough _).trans ?_, (hrough _).trans ?_, ?_⟩
  · have h7 : h * ((E + 18 / 5) + E) + g * (1 / 1000)
        ≤ (1374 / 1000 * E + 3645 / 1000) / 1000000 := by nlinarith
    have h8 := pow_le_pow_left₀ (by positivity) h7 2
    nlinarith [sq_nonneg (1374 / 1000 * E + 3645 / 1000)]
  · have hM : clampedMeanSq g h (1 / 1000) δ E
        ≤ 472530 / 1000000000000000000 * E ^ 2 + 15132 / 10000000000000000 := by
      have h7 : h ^ 2 ≤ (687 / 1000000000) ^ 2 := pow_le_pow_left₀ hh h4.le 2
      have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg E)
      have h9 : h * (1 / 1000 + δ) ≤ 687 / 1000000000 * (1 / 1000 + 10001 / 100000000) :=
        mul_le_mul h4.le (by linarith) (by linarith) (by norm_num)
      unfold clampedMeanSq
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg E]
    rw [Real.sq_sqrt (clampedMeanSq_nonneg E (by linarith) hh (by norm_num) h5)]
    nlinarith [sq_nonneg E]
  · rw [hrate, hκ]
    have h7 := exp_le (show (0 : ℝ) ≤ 1 / 20000 by norm_num) (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    nlinarith

/-- **The values for target errors of 10 and of 50 samples** (`clamped_48k_values`): the roughness
cost per second of every sample and on average, and the latency error, 284 µs and 1117 µs. -/
theorem clamped_48k_values :
    (100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000) (optGainE c 48000
          * ((10 + 18 / 5) + 10) + optGain c 48000 * (1 / 1000)) ≤ 140
      ∧ 100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000) (Real.sqrt (clampedMeanSq
          (optGain c 48000) (optGainE c 48000) (1 / 1000) (Real.exp (2 * (1 / 20000)) - 1) 10)) ≤ 23
      ∧ (Real.exp m.clockTolerance * ((10 + 18 / 5) + 1) - 1) / m.rate ≤ 284 / 1000000)
    ∧ 100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000) (optGainE c 48000
          * ((50 + 18 / 5) + 50) + optGain c 48000 * (1 / 1000)) ≤ 2414
      ∧ 100 * 48000 * sampleRoughnessOfPaceChange m (1 / 1000) (Real.sqrt (clampedMeanSq
          (optGain c 48000) (optGainE c 48000) (1 / 1000) (Real.exp (2 * (1 / 20000)) - 1) 50))
        ≤ 546
      ∧ (Real.exp m.clockTolerance * ((50 + 18 / 5) + 1) - 1) / m.rate ≤ 1117 / 1000000 := by
  obtain ⟨h1, h2, h3⟩ := clamped_48k hc hrate hκ hdrift (show (0 : ℝ) ≤ 10 by norm_num)
  obtain ⟨h4, h5, h6⟩ := clamped_48k hc hrate hκ hdrift (show (0 : ℝ) ≤ 50 by norm_num)
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  exact ⟨⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩,
    h4.trans (by norm_num), h5.trans (by norm_num), h6.trans (by norm_num)⟩

end Numbers

end Unisono.Solutions.Adaptive
