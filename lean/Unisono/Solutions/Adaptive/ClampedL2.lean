/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.PlaybackPotential

/-!
# Global L² Error, LQR Roughness, and Tightened Potential Bounds for Clamped Playout

Three playout-regulator bounds that hold globally without unclamped-band assumptions:

* **Section 1 — Global and sharp L² Lyapunov bounds (`clampedL2Lyap`, `clampedL2Lyap_step`,
  `unclampedL2Lyap_step`, `clampedL2LyapSharp`, `clampedL2Lyap_step_sharp`):**
  For the clamped LQR step `q = clampPace u ((1 - g) p + h (e + ξ))`, `e' = e + d - q` with
  `h = g² / (2 - g)`, `0 < g ≤ 1 / 16`, `0 ≤ δ ≤ u / 8`, the nonnegative cubic-quadratic potential
  `V(e, p) = |e|³ / (3 u) + 4 ((g / (2 h)) e² - (1 / h) e p + (1 / (g h)) p²)` satisfies
  `V(e', q) - V(e, p) ≤ -(4 / 5) e² + (11 / 5) ξ² + clampedL2Const g h u δ` globally on all of
  `ℝ × [-u, u] × ℝ × [-δ, δ]`, yielding a pure quadratic L² gain `11 / 4 = 2.75` with zero `|ξ|³`
  term and zero `outsideCount` barrier blowup. On unclamped steps (`q = (1 - g) p + h (e + ξ)`),
  the exact LQR quadratic `4 * l2Quad g h e p` descends by
  `-e² - ((q - p) / h)² + (5 / 2) ξ² + 32 (d / g)²` with zero `u` dependence and zero floor at
  `ξ = 0, d = 0` (`unclampedL2Lyap_step`). Combining this with the thresholded cubic potential
  `clampedL2LyapSharp(e, p) = (4 / 5) (max 0 (|e| - 24 u))³ / (3 u) + 4 l2Quad g h e p` yields
  `clampedL2Lyap_step_sharp`, gating the `O((u² + δ²) / g²)` constant strictly by the clamped
  indicator `u < |(1 - g) p + h (e + ξ)|` and retaining `-((q - p) / h)²` roughness descent on
  every unclamped step.
* **Section 2 — GapRun L² error and LQR pace-change bounds (`GapRun.sum_sq_err_le`,
  `GapRun.sum_sq_paceChange_le`, `GapRun.sum_sq_err_le_sharp`,
  `GapRun.sum_sq_paceChange_le_sharp`):**
  Telescopes `clampedL2Lyap`, `clampedL2LyapSharp`, and the projection potential
  `h p e - (g / 2) p²` across played samples, stops, resumes, and reference-drift jumps of any
  `GapRun`. The sharp variants charge the clamping constant only on actually clamped steps and
  have zero floor when `ξ = 0`, `δ = 0`, and no step clamps.
* **Section 3 — Tightened `gapPotential` step (`gapPotential_step_tight`,
  `GapRun.card_outside_le_tight`):**
  Replaces the coarse `gapPotential (k + 1)` (`potentialAtAge`) charge on played-after-played
  far-target steps with the constant step-growth bound `(u + δ) + (u + δ)² / (2 h Δ) + fall` from
  `barrierRad_step_any`, and on muted-after-played resumes with `max 0 (|target - X| - E)`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1: Global L² Lyapunov bound for the clamped LQR regulator -/

section ClampedL2Step

/-- **Cubic-quadratic L² Lyapunov function** (`clampedL2Lyap`) for the clamped LQR regulator:
`|e|³ / (3 u) + 4 ((g / (2 h)) e² - (1 / h) e p + (1 / (g h)) p²)`. -/
def clampedL2Lyap (g h u e p : ℝ) : ℝ :=
  |e| ^ 3 / (3 * u) + 4 * (g / (2 * h) * e ^ 2 - 1 / h * (e * p) + 1 / (g * h) * p ^ 2)

/-- The exact LQR quadratic Lyapunov form, without the outer factor `4`:
`(g / (2 h)) e² - (1 / h) e p + (1 / (g h)) p²`. -/
def l2Quad (g h e p : ℝ) : ℝ :=
  g / (2 * h) * e ^ 2 - 1 / h * (e * p) + 1 / (g * h) * p ^ 2

/-- `l2Quad` is everywhere nonnegative for positive `g, h`. -/
theorem l2Quad_nonneg {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (e p : ℝ) :
    0 ≤ l2Quad g h e p := by
  unfold l2Quad
  have hq : g / (2 * h) * e ^ 2 - 1 / h * (e * p) + 1 / (g * h) * p ^ 2
      = g / (2 * h) * (e - p / g) ^ 2 + 1 / (2 * g * h) * p ^ 2 := by
    field_simp [hg.ne', hh.ne']
    ring
  rw [hq]
  positivity

/-- `l2Quad` at rest (`p = 0`). -/
theorem l2Quad_rest (g h e : ℝ) :
    l2Quad g h e 0 = g / (2 * h) * e ^ 2 := by
  unfold l2Quad
  ring

/-- `l2Quad` is symmetric in `(e, p)`. -/
theorem l2Quad_neg (g h e p : ℝ) :
    l2Quad g h (-e) (-p) = l2Quad g h e p := by
  unfold l2Quad
  ring

/-- Linear-in-`|e|` drift coefficient absorbed into the spare `- (3 / 40) e²` decay. -/
def clampedL2Lin (g h u δ : ℝ) : ℝ :=
  (u + δ) ^ 2 / u + 4 * (2 - g) * u + 4 * (g / h) * δ

/-- Constant remainder `C₀` per step in `clampedL2Lyap_step`. -/
def clampedL2Const (g h u δ : ℝ) : ℝ :=
  clampedL2Lin g h u δ ^ 2 / (3 / 10)
    + (u + δ) ^ 3 / (3 * u)
    + 4 * ((2 + g) / (2 * h) * u ^ 2 + (1 + g) / h * (u * δ) + g / (2 * h) * δ ^ 2)

/-- `clampedL2Lyap` is everywhere nonnegative for positive `g, h, u`. -/
theorem clampedL2Lyap_nonneg {g h u : ℝ} (hg : 0 < g) (hh : 0 < h) (hu : 0 < u) (e p : ℝ) :
    0 ≤ clampedL2Lyap g h u e p := by
  unfold clampedL2Lyap
  have hq : g / (2 * h) * e ^ 2 - 1 / h * (e * p) + 1 / (g * h) * p ^ 2
      = g / (2 * h) * (e - p / g) ^ 2 + 1 / (2 * g * h) * p ^ 2 := by
    field_simp [hg.ne', hh.ne']
    ring
  rw [hq]
  have h1 : 0 ≤ |e| ^ 3 / (3 * u) := by positivity
  have h2 : 0 ≤ g / (2 * h) * (e - p / g) ^ 2 + 1 / (2 * g * h) * p ^ 2 := by positivity
  linarith

/-- `clampedL2Lyap` at rest (`p = 0`). -/
theorem clampedL2Lyap_rest (g h u e : ℝ) :
    clampedL2Lyap g h u e 0 = |e| ^ 3 / (3 * u) + 2 * (g / h) * e ^ 2 := by
  unfold clampedL2Lyap
  ring

/-- `clampedL2Lyap` at rest grows monotonically with `|e|`. -/
theorem clampedL2Lyap_rest_mono {g h u a b : ℝ} (hg : 0 < g) (hh : 0 < h) (hu : 0 < u)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    clampedL2Lyap g h u a 0 ≤ clampedL2Lyap g h u b 0 := by
  rw [clampedL2Lyap_rest, clampedL2Lyap_rest, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
  have h1 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  have h3 : 0 ≤ 2 * (g / h) := by positivity
  have h4 : 0 < 3 * u := by positivity
  nlinarith [div_le_div_of_nonneg_right h1 h4.le, mul_le_mul_of_nonneg_left h2 h3]

/-- `clampedL2Lyap` is symmetric in `(e, p)`. -/
theorem clampedL2Lyap_neg (g h u e p : ℝ) :
    clampedL2Lyap g h u (-e) (-p) = clampedL2Lyap g h u e p := by
  unfold clampedL2Lyap
  rw [abs_neg]
  ring

/-- `clampedL2Const` is nonnegative. -/
theorem clampedL2Const_nonneg {g h u δ : ℝ} (hg : 0 < g) (hh : 0 < h) (hu : 0 < u) (hδ : 0 ≤ δ) :
    0 ≤ clampedL2Const g h u δ := by
  unfold clampedL2Const
  positivity

/-- Elementary cubic increment bound: `|e + D|³ - |e|³ ≤ 3 e |e| D + 3 |e| D² + |D|³`. -/
private theorem abs_add_cube_sub_le (e D : ℝ) :
    |e + D| ^ 3 - |e| ^ 3 ≤ 3 * e * |e| * D + 3 * |e| * D ^ 2 + |D| ^ 3 := by
  have hnonneg : ∀ a b : ℝ, 0 ≤ a →
      |a + b| ^ 3 - a ^ 3 ≤ 3 * a ^ 2 * b + 3 * a * b ^ 2 + |b| ^ 3 := by
    intro a b ha
    rcases le_total 0 (a + b) with hab | hab
    · rw [abs_of_nonneg hab]
      have h1 : b ^ 3 ≤ |b| ^ 3 := by
        rcases le_total 0 b with hb | hb
        · rw [abs_of_nonneg hb]
        · rw [abs_of_nonpos hb]
          nlinarith [sq_nonneg b]
      nlinarith
    · rw [abs_of_nonpos hab]
      have hb : b ≤ 0 := by linarith
      rw [abs_of_nonpos hb]
      nlinarith [sq_nonneg (a + 3 / 2 * b), sq_nonneg b]
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    have h := hnonneg e D he
    nlinarith
  · have h := hnonneg (-e) (-D) (by linarith)
    rw [show -e + -D = -(e + D) by ring, abs_neg, abs_neg] at h
    rw [abs_of_nonpos he]
    nlinarith

/-- Exact algebraic expansion of `l2Quad g h (e + d - q) q - l2Quad g h e p` in terms of
`dp = q - (1 - g) p`. -/
private theorem l2Quad_step_eq {g h : ℝ} (hg : g ≠ 0) (hh : h ≠ 0) (e p q d : ℝ) :
    let dp := q - (1 - g) * p
    l2Quad g h (e + d - q) q - l2Quad g h e p
      = -((1 + g) / h) * (e * dp)
        + g ^ 2 / h * (e * p)
        + 1 / (g * h) * (dp ^ 2 + 2 * (1 - g) * p * dp - g * (2 - g) * p ^ 2)
        + (2 + g) / (2 * h) * q ^ 2
        + g / h * (e * d) - (1 + g) / h * (q * d) + g / (2 * h) * d ^ 2 := by
  intro dp
  have hq : q = (1 - g) * p + dp := by dsimp only [dp]; ring
  unfold l2Quad
  rw [hq]
  field_simp [hg, hh]
  ring

/-- Completion of the square in `p`: using `g (2 - g) + (1 - g)² = 1` and `h (2 - g) = g²`,
the `(p, dp)` quadratic term is bounded by `dp² / ((2 - g)² h²)`. -/
private theorem l2Quad_p_term_le {g h : ℝ} (hg0 : 0 < g) (hg2 : g < 2) (hh : 0 < h)
    (hrel : h * (2 - g) = g ^ 2) (p dp : ℝ) :
    1 / (g * h) * (dp ^ 2 + 2 * (1 - g) * p * dp - g * (2 - g) * p ^ 2)
      ≤ dp ^ 2 / ((2 - g) ^ 2 * h ^ 2) := by
  have h2g : 0 < 2 - g := by linarith
  have hden : 0 < g ^ 2 * (2 - g) * h := by positivity
  have hid : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2)
      - 1 / (g * h) * (dp ^ 2 + 2 * (1 - g) * p * dp - g * (2 - g) * p ^ 2)
      = (g * (2 - g) * p - (1 - g) * dp) ^ 2 / (g ^ 2 * (2 - g) * h) := by
    have heq : (2 - g) ^ 2 * h ^ 2 = g ^ 2 * (2 - g) * h := by
      calc (2 - g) ^ 2 * h ^ 2 = (h * (2 - g)) * ((2 - g) * h) := by ring
        _ = g ^ 2 * ((2 - g) * h) := by rw [hrel]
        _ = g ^ 2 * (2 - g) * h := by ring
    rw [heq]
    field_simp [hg0.ne', h2g.ne', hh.ne']
    ring
  have hnn : 0 ≤ (g * (2 - g) * p - (1 - g) * dp) ^ 2 / (g ^ 2 * (2 - g) * h) := by positivity
  linarith

/-- For `q = clampPace u ((1 - g) p + h z)` with `|p| ≤ u` and `0 < g < 1`, the increment
`dp = q - (1 - g) p` stays between `0` and `h z`. -/
private theorem dp_bounds_of_clamp {g h u p z : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hh : 0 < h)
    (hu : 0 < u) (hp : |p| ≤ u) :
    let q := clampPace u ((1 - g) * p + h * z)
    let dp := q - (1 - g) * p
    |dp| ≤ h * |z| ∧ 0 ≤ dp * (h * z) ∧ dp ^ 2 ≤ dp * (h * z) := by
  intro q dp
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have h1g : 0 < 1 - g := by linarith
  have hin1 : -u ≤ (1 - g) * p := by nlinarith
  have hin2 : (1 - g) * p ≤ u := by nlinarith
  have hq : q = max (-u) (min u ((1 - g) * p + h * z)) := rfl
  have hdp_eq : dp = max (-u) (min u ((1 - g) * p + h * z)) - (1 - g) * p := rfl
  have hmid : (0 ≤ dp ∧ dp ≤ h * z) ∨ (h * z ≤ dp ∧ dp ≤ 0) := by
    rcases le_total 0 z with hz | hz
    · left
      have hhz : 0 ≤ h * z := mul_nonneg hh.le hz
      have hmin : (1 - g) * p ≤ min u ((1 - g) * p + h * z) :=
        le_min hin2 (by linarith)
      have hmax : min u ((1 - g) * p + h * z) ≤ max (-u) (min u ((1 - g) * p + h * z)) :=
        le_max_right _ _
      have hmax_le : max (-u) (min u ((1 - g) * p + h * z)) ≤ (1 - g) * p + h * z :=
        max_le (by linarith) (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · right
      have hhz : h * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hz
      have hmin_le : min u ((1 - g) * p + h * z) ≤ (1 - g) * p :=
        (min_le_right _ _).trans (by linarith)
      have hmax_le : max (-u) (min u ((1 - g) * p + h * z)) ≤ (1 - g) * p :=
        max_le hin1 hmin_le
      have hmax_ge : (1 - g) * p + h * z ≤ max (-u) (min u ((1 - g) * p + h * z)) :=
        (le_min (by linarith) le_rfl).trans (le_max_right _ _)
      exact ⟨by linarith, by linarith⟩
  rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hhz : 0 ≤ h * z := h1.trans h2
    have habs : |h * z| = h * z := abs_of_nonneg hhz
    rw [abs_of_nonneg h1]
    refine ⟨?_, mul_nonneg h1 hhz, by nlinarith⟩
    rw [abs_of_nonneg (by nlinarith : 0 ≤ z)]
    exact h2
  · have hhz : h * z ≤ 0 := h1.trans h2
    rw [abs_of_nonpos h2]
    refine ⟨?_, mul_nonneg_of_nonpos_of_nonpos h2 hhz, by nlinarith⟩
    rw [abs_of_nonpos (by nlinarith : z ≤ 0)]
    linarith

/-- Unclamped / opposite-sign quadratic core: when `-(1 + g) / h * (e * dp) ≤ -(1 + g) e (e + ξ)`,
the main quadratic terms leave at least `-(3 / 40) e²` spare. -/
private theorem l2_quad_caseA {g : ℝ} (hg0 : 0 < g) (hg16 : g ≤ 1 / 16) (e ξ : ℝ) :
    (9 / 8) * e ^ 2 + 4 * (-(1 + g) * (e * (e + ξ)) + (e + ξ) ^ 2 / (2 - g) ^ 2)
      + (4 / 5) * e ^ 2 - (11 / 5) * ξ ^ 2 ≤ -(3 / 40) * e ^ 2 := by
  have h2g : (31 / 16 : ℝ) ≤ 2 - g := by linarith only [hg16]
  have hsq : (961 / 256 : ℝ) ≤ (2 - g) ^ 2 := by nlinarith only [h2g]
  have hinv : ((2 - g) ^ 2)⁻¹ ≤ 256 / 961 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [hsq]
  have h1 : (e + ξ) ^ 2 / (2 - g) ^ 2 ≤ (256 / 961) * (e + ξ) ^ 2 := by
    rw [div_eq_mul_inv]
    calc (e + ξ) ^ 2 * ((2 - g) ^ 2)⁻¹ ≤ (e + ξ) ^ 2 * (256 / 961) :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ = (256 / 961) * (e + ξ) ^ 2 := mul_comm _ _
  have h3 : -(4 * g) * (e * (e + ξ)) ≤ g * ξ ^ 2 := by
    nlinarith only [hg0, sq_nonneg (2 * e + ξ)]
  have hgξ : g * ξ ^ 2 ≤ (1 / 16) * ξ ^ 2 := mul_le_mul_of_nonneg_right hg16 (sq_nonneg ξ)
  nlinarith only [h1, h3, hgξ, sq_nonneg (e + ξ), sq_nonneg ξ]

/-- Same-sign clamped quadratic core: when `e ≥ 0`, `q = u`, `0 ≤ dp ≤ h (e + ξ)`, the main terms
leave at least `-(3 / 40) e²` spare. -/
private theorem l2_quad_caseB {g h : ℝ} (hg0 : 0 < g) (hg16 : g ≤ 1 / 16) (hh : 0 < h)
    {e ξ dp : ℝ} (he : 0 ≤ e) (hdp0 : 0 ≤ dp) (hdp1 : dp ≤ h * (e + ξ)) :
    -(7 / 8) * e ^ 2 + 4 * (-((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2))
      + (4 / 5) * e ^ 2 - (11 / 5) * ξ ^ 2 ≤ -(3 / 40) * e ^ 2 := by
  have h2g : (7 / 4 : ℝ) ≤ 2 - g := by linarith only [hg16]
  have hsq : (49 / 16 : ℝ) ≤ (2 - g) ^ 2 := by nlinarith only [h2g]
  have hinv : 1 / (2 - g) ^ 2 ≤ 16 / 49 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsq]
  have hdph : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2) ≤ (16 / 49) * ((e + ξ) * (dp / h)) := by
    have h1 : dp ^ 2 / h ^ 2 ≤ (e + ξ) * (dp / h) := by
      rw [div_le_iff₀ (by positivity)]
      have : (e + ξ) * (dp / h) * h ^ 2 = dp * (h * (e + ξ)) := by field_simp [hh.ne']
      rw [this, sq]
      exact mul_le_mul_of_nonneg_left hdp1 hdp0
    have h2 : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2) = (1 / (2 - g) ^ 2) * (dp ^ 2 / h ^ 2) := by
      field_simp [hh.ne', (show 2 - g ≠ 0 by linarith only [hg16])]
    rw [h2]
    have h3 : 0 ≤ dp ^ 2 / h ^ 2 := by positivity
    nlinarith only [h1, mul_le_mul_of_nonneg_right hinv h3]
  have hmid : -((1 + g) / h) * (e * dp) + (16 / 49) * ((e + ξ) * (dp / h))
      ≤ (16 / 49) * ξ ^ 2 := by
    have hrw : -((1 + g) / h) * (e * dp) + (16 / 49) * ((e + ξ) * (dp / h))
        = (dp / h) * (-(1 + g) * e + (16 / 49) * (e + ξ)) := by
      field_simp [hh.ne']
    rw [hrw]
    have hdp_h0 : 0 ≤ dp / h := div_nonneg hdp0 hh.le
    have hdp_h1 : dp / h ≤ e + ξ := (div_le_iff₀ hh).2 (by linarith only [hdp1])
    rcases le_total (-(1 + g) * e + (16 / 49) * (e + ξ)) 0 with hneg | hpos
    · have hnp : (dp / h) * (-(1 + g) * e + (16 / 49) * (e + ξ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdp_h0 hneg
      nlinarith only [hnp, sq_nonneg ξ]
    · have hmul := mul_le_mul_of_nonneg_right hdp_h1 hpos
      have heξ : 0 ≤ e + ξ := hdp_h0.trans hdp_h1
      nlinarith only [hmul, sq_nonneg e, mul_nonneg he heξ,
        mul_nonneg hg0.le (mul_nonneg he heξ)]
  nlinarith only [hdph, hmid, sq_nonneg ξ]

/-- **Global one-step L² Lyapunov bound for the clamped LQR regulator** (`clampedL2Lyap_step`).
For `0 < g ≤ 1 / 16`, `h (2 - g) = g²`, `0 < u`, `0 ≤ δ ≤ u / 8`, any `|p| ≤ u`, `|d| ≤ δ`, and
**arbitrary** `(e, ξ) ∈ ℝ²`, the clamped step `q = clampPace u ((1 - g) p + h (e + ξ))`,
`e' = e + d - q` satisfies
`V(e', q) - V(e, p) ≤ -(4 / 5) e² + (11 / 5) ξ² + clampedL2Const g h u δ`. -/
theorem clampedL2Lyap_step {g h u δ e p ξ d : ℝ} (hg0 : 0 < g) (hg16 : g ≤ 1 / 16) (hh : 0 < h)
    (hrel : h * (2 - g) = g ^ 2) (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδu : 8 * δ ≤ u)
    (hp : |p| ≤ u) (hd : |d| ≤ δ) :
    let q := clampPace u ((1 - g) * p + h * (e + ξ))
    clampedL2Lyap g h u (e + d - q) q - clampedL2Lyap g h u e p
      ≤ -(4 / 5) * e ^ 2 + (11 / 5) * ξ ^ 2 + clampedL2Const g h u δ := by
  intro q
  have _ := hδ0
  set dp := q - (1 - g) * p with hdp_def
  have hg1 : g < 1 := by linarith
  have hg2 : g < 2 := by linarith
  have hq : |q| ≤ u := abs_clampPace_le hu.le _
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have hDq : |d - q| ≤ u + δ := by
    have := abs_sub d q; linarith
  have hDsq : (d - q) ^ 2 ≤ (u + δ) ^ 2 := by
    rw [← sq_abs (d - q)]; exact pow_le_pow_left₀ (abs_nonneg _) hDq 2
  have hDcube : |d - q| ^ 3 ≤ (u + δ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hDq 3
  -- Step 1: cubic bound
  have hcub : (|e + d - q| ^ 3 - |e| ^ 3) / (3 * u)
      ≤ 1 / u * (e * |e| * (d - q)) + (u + δ) ^ 2 / u * |e| + (u + δ) ^ 3 / (3 * u) := by
    have h1 := abs_add_cube_sub_le e (d - q)
    rw [show e + (d - q) = e + d - q by ring] at h1
    have h2 : (|e + d - q| ^ 3 - |e| ^ 3) / (3 * u)
        ≤ (3 * e * |e| * (d - q) + 3 * |e| * (d - q) ^ 2 + |d - q| ^ 3) / (3 * u) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (3 * |e| * (d - q) ^ 2) / (3 * u) ≤ (u + δ) ^ 2 / u * |e| := by
      have : (3 * |e| * (d - q) ^ 2) / (3 * u) = |e| * ((d - q) ^ 2 / u) := by
        field_simp [hu.ne']
      rw [this]
      nlinarith [abs_nonneg e, div_le_div_of_nonneg_right hDsq hu.le]
    have h4 : |d - q| ^ 3 / (3 * u) ≤ (u + δ) ^ 3 / (3 * u) :=
      div_le_div_of_nonneg_right hDcube (by positivity)
    have h5 : (3 * e * |e| * (d - q)) / (3 * u) = 1 / u * (e * |e| * (d - q)) := by
      field_simp [hu.ne']
    rw [add_div, add_div, h5] at h2
    linarith
  -- Step 2: quadratic identity + p-term completion + linear/const bounds
  have hquad_eq := l2Quad_step_eq hg0.ne' hh.ne' e p q d
  have hp_term := l2Quad_p_term_le hg0 hg2 hh hrel p dp
  have hgh : g ^ 2 / h = 2 - g := by
    rw [div_eq_iff hh.ne']; linarith
  have hep : g ^ 2 / h * (e * p) ≤ (2 - g) * u * |e| := by
    rw [hgh]
    have : e * p ≤ |e| * u := by
      calc e * p ≤ |e * p| := le_abs_self _
        _ = |e| * |p| := abs_mul e p
        _ ≤ |e| * u := mul_le_mul_of_nonneg_left hp (abs_nonneg e)
    nlinarith
  have hed : g / h * (e * d) ≤ g / h * δ * |e| := by
    have : e * d ≤ |e| * δ := by
      calc e * d ≤ |e * d| := le_abs_self _
        _ = |e| * |d| := abs_mul e d
        _ ≤ |e| * δ := mul_le_mul_of_nonneg_left hd (abs_nonneg e)
    have hgh0 : 0 ≤ g / h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hgh0]
  have hqsq : q ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hdsq : d ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hd 2
  have hqd : -(q * d) ≤ u * δ := by
    calc -(q * d) ≤ |q * d| := neg_le_abs _
      _ = |q| * |d| := abs_mul q d
      _ ≤ u * δ := mul_le_mul hq hd (abs_nonneg d) hu.le
  have hquad_le : l2Quad g h (e + d - q) q - l2Quad g h e p
      ≤ -((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2)
        + ((2 - g) * u + g / h * δ) * |e|
        + ((2 + g) / (2 * h) * u ^ 2 + (1 + g) / h * (u * δ) + g / (2 * h) * δ ^ 2) := by
    have h1 : (2 + g) / (2 * h) * q ^ 2 ≤ (2 + g) / (2 * h) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hqsq (by positivity)
    have h2 : -((1 + g) / h * (q * d)) ≤ (1 + g) / h * (u * δ) := by
      have : -((1 + g) / h * (q * d)) = (1 + g) / h * (-(q * d)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hqd (by positivity)
    have h3 : g / (2 * h) * d ^ 2 ≤ g / (2 * h) * δ ^ 2 :=
      mul_le_mul_of_nonneg_left hdsq (by positivity)
    dsimp only at hquad_eq
    rw [hquad_eq]
    linarith
  -- Step 3: absorb `clampedL2Lin * |e|` into `-(3 / 40) e²`
  have hlin : clampedL2Lin g h u δ * |e|
      ≤ (3 / 40) * e ^ 2 + clampedL2Lin g h u δ ^ 2 / (3 / 10) := by
    have hsq0 : 0 ≤ (3 / 40) * (|e| - clampedL2Lin g h u δ / (3 / 20)) ^ 2 := by positivity
    nlinarith only [hsq0, sq_abs e]
  -- Step 4: main quadratic core, splitting on whether clamp acts in the same sign as `e`
  obtain ⟨hdp_abs, -, -⟩ := dp_bounds_of_clamp hg0 hg1 hh hu hp (z := e + ξ)
  have hdp_sq : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2) ≤ (e + ξ) ^ 2 / (2 - g) ^ 2 := by
    have h1 : dp ^ 2 ≤ h ^ 2 * (e + ξ) ^ 2 := by
      have h1a : dp ^ 2 ≤ (h * |e + ξ|) ^ 2 := by
        rw [← sq_abs dp]
        exact pow_le_pow_left₀ (abs_nonneg dp) hdp_abs 2
      rw [mul_pow, sq_abs] at h1a
      exact h1a
    have h2 : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2)
        ≤ (h ^ 2 * (e + ξ) ^ 2) / ((2 - g) ^ 2 * h ^ 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (h ^ 2 * (e + ξ) ^ 2) / ((2 - g) ^ 2 * h ^ 2) = (e + ξ) ^ 2 / (2 - g) ^ 2 := by
      field_simp [hh.ne', (show 2 - g ≠ 0 by linarith only [hg2])]
    linarith only [h2, h3]
  have hcore : 1 / u * (e * |e| * (d - q))
      + 4 * (-((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2))
      + (4 / 5) * e ^ 2 - (11 / 5) * ξ ^ 2 ≤ -(3 / 40) * e ^ 2 := by
    have hd_e : 1 / u * (e * |e| * d) ≤ (1 / 8) * e ^ 2 := by
      have h1 : e * |e| * d ≤ e ^ 2 * δ := by
        calc e * |e| * d ≤ |e * |e| * d| := le_abs_self _
          _ = |e| * |e| * |d| := by rw [abs_mul, abs_mul, abs_abs]
          _ = e ^ 2 * |d| := by rw [← sq, sq_abs]
          _ ≤ e ^ 2 * δ := mul_le_mul_of_nonneg_left hd (sq_nonneg e)
      have h2 : 1 / u * (e * |e| * d) ≤ (δ / u) * e ^ 2 := by
        have : (δ / u) * e ^ 2 = 1 / u * (e ^ 2 * δ) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : δ / u ≤ 1 / 8 := by rw [div_le_iff₀ hu]; linarith only [hδu]
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg e))
    have hq_e : 1 / u * (e * |e| * (-q)) ≤ e ^ 2 := by
      have h1 : e * |e| * (-q) ≤ e ^ 2 * u := by
        calc e * |e| * (-q) ≤ |e * |e| * (-q)| := le_abs_self _
          _ = |e| * |e| * |q| := by rw [abs_mul, abs_mul, abs_abs, abs_neg]
          _ = e ^ 2 * |q| := by rw [← sq, sq_abs]
          _ ≤ e ^ 2 * u := mul_le_mul_of_nonneg_left hq (sq_nonneg e)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / u by positivity)
      have h3 : 1 / u * (e ^ 2 * u) = e ^ 2 := by field_simp [hu.ne']
      linarith only [h2, h3]
    have hA_of : dp * e ≥ h * (e + ξ) * e →
        1 / u * (e * |e| * (d - q))
          + 4 * (-((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2))
          + (4 / 5) * e ^ 2 - (11 / 5) * ξ ^ 2 ≤ -(3 / 40) * e ^ 2 := fun hde => by
      have h1 : -((1 + g) / h) * (e * dp) ≤ -(1 + g) * (e * (e + ξ)) := by
        have hmul := mul_le_mul_of_nonneg_left hde (show 0 ≤ (1 + g) / h by positivity)
        have hl : (1 + g) / h * (h * (e + ξ) * e) = (1 + g) * (e * (e + ξ)) := by
          field_simp [hh.ne']
        have hr : (1 + g) / h * (dp * e) = (1 + g) / h * (e * dp) := by ring
        linarith only [hmul, hl, hr]
      have h2 := l2_quad_caseA hg0 hg16 e ξ
      have h3 : 1 / u * (e * |e| * (d - q)) = 1 / u * (e * |e| * d) + 1 / u * (e * |e| * (-q)) := by
        ring
      linarith only [hd_e, hq_e, hdp_sq, h1, h2, h3]
    set raw := (1 - g) * p + h * (e + ξ) with hraw
    rcases lt_or_ge raw (-u) with hlo | hge_lo
    · -- Lower clamped: q = -u
      have hqeq : q = -u := by
        show max (-u) (min u raw) = -u
        exact max_eq_left ((min_le_right u raw).trans hlo.le)
      have hdp_ge : h * (e + ξ) ≤ dp := by
        rw [hdp_def, hqeq]; linarith only [hlo, hraw]
      rcases le_total 0 e with he | he
      · exact hA_of (mul_le_mul_of_nonneg_right hdp_ge he)
      · -- e ≤ 0, q = -u: symmetric to Case B with (-e, -ξ, -dp)
        have hqeq' : 1 / u * (e * |e| * (-q)) = -e ^ 2 := by
          rw [hqeq, neg_neg, abs_of_nonpos he]; field_simp [hu.ne']
        have hdp_le0 : dp ≤ 0 := by
          rw [hdp_def, hqeq]
          have hmul : (1 - g) * (-u) ≤ (1 - g) * p :=
            mul_le_mul_of_nonneg_left hp1 (by linarith only [hg1])
          nlinarith only [hmul, hg0, hu]
        have hB := l2_quad_caseB hg0 hg16 hh (e := -e) (ξ := -ξ) (dp := -dp)
          (by linarith only [he]) (by linarith only [hdp_le0]) (by linarith only [hdp_ge])
        have hrw : 1 / u * (e * |e| * (d - q))
            = 1 / u * (e * |e| * d) + 1 / u * (e * |e| * (-q)) := by ring
        rw [hrw, hqeq']
        have heq1 : (-e) ^ 2 = e ^ 2 := neg_sq e
        have heq2 : (-ξ) ^ 2 = ξ ^ 2 := neg_sq ξ
        have heq3 : (-e) * (-dp) = e * dp := by ring
        have heq4 : (-dp) ^ 2 = dp ^ 2 := neg_sq dp
        rw [heq1, heq2, heq3, heq4] at hB
        linarith only [hd_e, hB]
    · rcases le_or_gt raw u with hmid | hhi
      · -- Unclamped: q = raw, dp = h (e + ξ)
        have hqeq : q = raw := by
          show max (-u) (min u raw) = raw
          rw [min_eq_right hmid, max_eq_right hge_lo]
        have hdpeq : dp = h * (e + ξ) := by rw [hdp_def, hqeq, hraw]; ring
        exact hA_of (by rw [hdpeq])
      · -- Upper clamped: q = u
        have hqeq : q = u := by
          show max (-u) (min u raw) = u
          rw [min_eq_left hhi.le, max_eq_right (by linarith only [hu])]
        have hdp_le : dp ≤ h * (e + ξ) := by rw [hdp_def, hqeq]; linarith only [hhi, hraw]
        rcases le_total 0 e with he | he
        · -- e ≥ 0, q = u: Case B directly
          have hqeq' : 1 / u * (e * |e| * (-q)) = -e ^ 2 := by
            rw [hqeq, abs_of_nonneg he]; field_simp [hu.ne']
          have hdp_ge0 : 0 ≤ dp := by
            rw [hdp_def, hqeq]
            have hmul : (1 - g) * p ≤ (1 - g) * u :=
              mul_le_mul_of_nonneg_left hp2 (by linarith only [hg1])
            nlinarith only [hmul, hg0, hu]
          have hB := l2_quad_caseB hg0 hg16 hh he hdp_ge0 hdp_le
          have hrw : 1 / u * (e * |e| * (d - q))
              = 1 / u * (e * |e| * d) + 1 / u * (e * |e| * (-q)) := by ring
          rw [hrw, hqeq']
          linarith only [hd_e, hB]
        · exact hA_of (mul_le_mul_of_nonpos_right hdp_le he)
  -- Step 5: combine cubic, quadratic, linear absorption, and core
  have hVdiff : clampedL2Lyap g h u (e + d - q) q - clampedL2Lyap g h u e p
      = (|e + d - q| ^ 3 - |e| ^ 3) / (3 * u)
        + 4 * (l2Quad g h (e + d - q) q - l2Quad g h e p) := by
    unfold clampedL2Lyap l2Quad; ring
  rw [hVdiff]
  unfold clampedL2Const clampedL2Lin at hlin ⊢
  linarith only [hcub, hquad_le, hlin, hcore]

/-- Elementary Cauchy-Schwarz bound: `c (x y) ≤ a x² + b y²` whenever `0 < a` and `c² ≤ 4 a b`. -/
private theorem mul_le_quad_of_sq {c a b x y : ℝ} (ha : 0 < a) (hcab : c ^ 2 ≤ 4 * a * b) :
    c * (x * y) ≤ a * x ^ 2 + b * y ^ 2 := by
  have h1 : 0 ≤ (2 * a * x - c * y) ^ 2 + (4 * a * b - c ^ 2) * y ^ 2 := by
    have hs := sq_nonneg (2 * a * x - c * y)
    have ht := mul_nonneg (sub_nonneg.2 hcab) (sq_nonneg y)
    linarith
  nlinarith only [ha, h1]

/-- Exact algebraic expansion of `(2 - g) * (4 * (l2Quad(e + d - q, q) - l2Quad(e, p)))` on an
unclamped LQR step `q = (1 - g) p + h (e + ξ)` with `h (2 - g) = g²`, written in terms of the
normalized pace change `r = (q - p) / h` and normalized drift `D = d / g`. -/
private theorem l2Quad_unclamped_eq {g h : ℝ} (hg : g ≠ 0) (hg2 : 2 - g ≠ 0)
    (hrel : h * (2 - g) = g ^ 2) (e p ξ d : ℝ) :
    let q := (1 - g) * p + h * (e + ξ)
    let r := (q - p) / h
    let D := d / g
    (2 - g) * (4 * (l2Quad g h (e + d - q) q - l2Quad g h e p))
      = (-4 + 6 * g) * e ^ 2
        + (-4 * g + 8 * g ^ 2) * (e * r)
        + (8 * g) * (e * ξ)
        + (8 - 20 * g + 8 * g ^ 2) * (e * D)
        + (-4 - 2 * g + 2 * g ^ 3) * r ^ 2
        + (4 * g + 4 * g ^ 2) * (r * ξ)
        + (8 - 4 * g - 8 * g ^ 2 + 4 * g ^ 3) * (r * D)
        + (4 + 2 * g) * ξ ^ 2
        + (-8 - 4 * g + 4 * g ^ 2) * (ξ * D)
        + (8 * g - 8 * g ^ 2 + 2 * g ^ 3) * D ^ 2 := by
  intro q r D
  have hh_eq : h = g ^ 2 / (2 - g) := eq_div_iff hg2 |>.2 hrel
  have hh0 : h ≠ 0 := by rw [hh_eq]; exact div_ne_zero (pow_ne_zero 2 hg) hg2
  dsimp only [q, r, D]
  unfold l2Quad
  rw [hh_eq]
  field_simp [hg, hg2]
  ring

/-- Shared quadratic certificate for an unclamped LQR step: proves
`4 * (l2Quad(e + d - q, q) - l2Quad(e, p)) ≤ -a_e e² - ((q - p) / h)² + (5 / 2) ξ² + C_D (d / g)²`
given six AM-GM splitting weights absorbing the cross terms. -/
private theorem l2Quad_unclamped_of_amgm {g h e p ξ d a_e C_D
    c_ex_e c_ex_x c_eD_e c_eD_D c_xD_x c_xD_D : ℝ}
    (hg0 : 0 < g) (hg16 : g ≤ 1 / 16) (hrel : h * (2 - g) = g ^ 2)
    (h_ex_pos : 0 < c_ex_e) (h_ex_sq : (1 / 4 : ℝ) ≤ 4 * c_ex_e * c_ex_x)
    (h_eD_pos : 0 < c_eD_e) (h_eD_sq : (64 : ℝ) ≤ 4 * c_eD_e * c_eD_D)
    (h_xD_pos : 0 < c_xD_x) (h_xD_sq : (1089 / 16 : ℝ) ≤ 4 * c_xD_x * c_xD_D)
    (he_bud : 1 / 16 + c_ex_e + c_eD_e ≤ 4 - 2 * a_e - (6 - a_e) / 16)
    (hx_bud : c_ex_x + 1 / 12 + c_xD_x ≤ 23 / 32)
    (hD_bud : c_eD_D + 11 + c_xD_D ≤ 2 * C_D - (C_D + 8) / 16)
    (ha_e : a_e ≤ 6) (hCD : 0 ≤ C_D) :
    let q := (1 - g) * p + h * (e + ξ)
    4 * (l2Quad g h (e + d - q) q - l2Quad g h e p)
      ≤ -a_e * e ^ 2 - ((q - p) / h) ^ 2 + (5 / 2) * ξ ^ 2 + C_D * (d / g) ^ 2 := by
  intro q
  set r := (q - p) / h
  set D := d / g
  have h2g : 0 < 2 - g := by linarith only [hg16]
  have heq := l2Quad_unclamped_eq hg0.ne' h2g.ne' hrel e p ξ d
  dsimp only at heq
  -- Bound the six cross terms by `mul_le_quad_of_sq`
  have h_er : (-4 * g + 8 * g ^ 2) * (e * r) ≤ (1 / 16) * e ^ 2 + (1 / 4) * r ^ 2 := by
    have h1 : -(1 / 4 : ℝ) ≤ -4 * g + 8 * g ^ 2 := by nlinarith only [hg0, hg16]
    have h2 : -4 * g + 8 * g ^ 2 ≤ 0 := by nlinarith only [hg0, hg16]
    exact mul_le_quad_of_sq (by norm_num) (by nlinarith only [h1, h2])
  have h_ex : (8 * g) * (e * ξ) ≤ c_ex_e * e ^ 2 + c_ex_x * ξ ^ 2 :=
    mul_le_quad_of_sq h_ex_pos (by nlinarith only [hg0, hg16, h_ex_sq])
  have h_rx : (4 * g + 4 * g ^ 2) * (r * ξ) ≤ (1 / 4) * r ^ 2 + (1 / 12) * ξ ^ 2 := by
    have h1 : 0 ≤ 4 * g + 4 * g ^ 2 := by nlinarith only [hg0, hg16]
    have h2 : 4 * g + 4 * g ^ 2 ≤ 17 / 64 := by nlinarith only [hg0, hg16]
    exact mul_le_quad_of_sq (by norm_num) (by nlinarith only [h1, h2])
  have h_eD : (8 - 20 * g + 8 * g ^ 2) * (e * D) ≤ c_eD_e * e ^ 2 + c_eD_D * D ^ 2 := by
    have h1 : 0 ≤ 8 - 20 * g + 8 * g ^ 2 := by nlinarith only [hg0, hg16]
    have h2 : 8 - 20 * g + 8 * g ^ 2 ≤ 8 := by nlinarith only [hg0, hg16]
    exact mul_le_quad_of_sq h_eD_pos (by nlinarith only [h1, h2, h_eD_sq])
  have h_rD : (8 - 4 * g - 8 * g ^ 2 + 4 * g ^ 3) * (r * D) ≤ (3 / 2) * r ^ 2 + 11 * D ^ 2 := by
    have h1 : 0 ≤ 8 - 4 * g - 8 * g ^ 2 + 4 * g ^ 3 := by nlinarith only [hg0, hg16, sq_nonneg g]
    have h2 : 8 - 4 * g - 8 * g ^ 2 + 4 * g ^ 3 ≤ 8 := by nlinarith only [hg0, hg16, sq_nonneg g]
    exact mul_le_quad_of_sq (by norm_num) (by nlinarith only [h1, h2])
  have h_xD : (-8 - 4 * g + 4 * g ^ 2) * (ξ * D) ≤ c_xD_x * ξ ^ 2 + c_xD_D * D ^ 2 := by
    have h1 : -(33 / 4 : ℝ) ≤ -8 - 4 * g + 4 * g ^ 2 := by nlinarith only [hg0, hg16]
    have h2 : -8 - 4 * g + 4 * g ^ 2 ≤ 0 := by nlinarith only [hg0, hg16]
    exact mul_le_quad_of_sq h_xD_pos (by nlinarith only [h1, h2, h_xD_sq])
  -- Bound the four diagonal terms after scaling by `(2 - g)`
  have h_de : ((-4 + 6 * g) + (2 - g) * a_e + (1 / 16 + c_ex_e + c_eD_e)) * e ^ 2 ≤ 0 := by
    have hc : (-4 + 6 * g) + (2 - g) * a_e + (1 / 16 + c_ex_e + c_eD_e) ≤ 0 := by
      nlinarith only [hg0, hg16, he_bud, ha_e]
    exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg e)
  have h_dr : ((-4 - 2 * g + 2 * g ^ 3) + (2 - g) + (1 / 4 + 1 / 4 + 3 / 2)) * r ^ 2 ≤ 0 := by
    have hc : (-4 - 2 * g + 2 * g ^ 3) + (2 - g) + (1 / 4 + 1 / 4 + 3 / 2) ≤ 0 := by
      nlinarith only [hg0, hg16, sq_nonneg g]
    exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg r)
  have h_dx : ((4 + 2 * g) - (2 - g) * (5 / 2) + (c_ex_x + 1 / 12 + c_xD_x)) * ξ ^ 2 ≤ 0 := by
    have hc : (4 + 2 * g) - (2 - g) * (5 / 2) + (c_ex_x + 1 / 12 + c_xD_x) ≤ 0 := by
      nlinarith only [hg0, hg16, hx_bud]
    exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg ξ)
  have h_dD : ((8 * g - 8 * g ^ 2 + 2 * g ^ 3) - (2 - g) * C_D
      + (c_eD_D + 11 + c_xD_D)) * D ^ 2 ≤ 0 := by
    have hg3 : 2 * g ^ 3 ≤ 8 * g ^ 2 := by nlinarith only [hg0, hg16, sq_nonneg g]
    have hc : (8 * g - 8 * g ^ 2 + 2 * g ^ 3) - (2 - g) * C_D
        + (c_eD_D + 11 + c_xD_D) ≤ 0 := by
      nlinarith only [hg0, hg16, hg3, hD_bud, hCD]
    exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg D)
  have hscaled : (2 - g) * (4 * (l2Quad g h (e + d - q) q - l2Quad g h e p))
      ≤ (2 - g) * (-a_e * e ^ 2 - r ^ 2 + (5 / 2) * ξ ^ 2 + C_D * D ^ 2) := by
    rw [heq]
    nlinarith only [h_er, h_ex, h_rx, h_eD, h_rD, h_xD, h_de, h_dr, h_dx, h_dD]
  exact le_of_mul_le_mul_left hscaled h2g

/-- **Tight unclamped LQR quadratic step** (`unclampedL2Lyap_step`).
For the unclamped LQR update `q = (1 - g) p + h (e + ξ)`, `e' = e + d - q` with
`0 < g ≤ 1 / 16` and `h (2 - g) = g²`, the exact quadratic Lyapunov function `4 * l2Quad g h`
descends by `-e² - ((q - p) / h)² + (5 / 2) ξ² + 32 (d / g)²`. Crucially, the pace clamp `u`
does not appear at all, and at `ξ = 0, d = 0` the right-hand side is `-e² - ((q - p) / h)² ≤ 0`. -/
theorem unclampedL2Lyap_step {g h e p ξ d : ℝ} (hg0 : 0 < g) (hg16 : g ≤ 1 / 16)
    (hh : 0 < h) (hrel : h * (2 - g) = g ^ 2) :
    let q := (1 - g) * p + h * (e + ξ)
    4 * (l2Quad g h (e + d - q) q - l2Quad g h e p)
      ≤ -e ^ 2 - ((q - p) / h) ^ 2 + (5 / 2) * ξ ^ 2 + 32 * (d / g) ^ 2 := by
  have _ := hh
  have h := l2Quad_unclamped_of_amgm (e := e) (p := p) (ξ := ξ) (d := d)
    (a_e := 1) (C_D := 32)
    (c_ex_e := 1 / 2) (c_ex_x := 1 / 8)
    (c_eD_e := 9 / 8) (c_eD_D := 15)
    (c_xD_x := 1 / 2) (c_xD_D := 35)
    hg0 hg16 hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith only [h]

/-- **Thresholded cubic-quadratic L² Lyapunov function** (`clampedL2LyapSharp`) for the clamped
LQR regulator: `(4 / 5) * (max 0 (|e| - 24 u))³ / (3 u) + 4 * l2Quad g h e p`.
Matches `4 * l2Quad g h e p` identically for `|e| ≤ 24 u` and dominates `|e|³` at large errors
so that unclamped steps carry zero `u² / g²` constant charge regardless of `|e|`. -/
def clampedL2LyapSharp (g h u e p : ℝ) : ℝ :=
  (4 / 5) * (max 0 (|e| - 24 * u)) ^ 3 / (3 * u) + 4 * l2Quad g h e p

/-- Per-clamped-step constant `C_clamp` in `clampedL2Lyap_step_sharp`, charged only when
`u < |(1 - g) p + h (e + ξ)|`. -/
def clampedL2ConstSharp (g h u δ : ℝ) : ℝ :=
  5 * clampedL2Lin g h u δ ^ 2
    + (4 / 5) * (u + δ) ^ 3 / (3 * u)
    + (26208 / 5) * u ^ 2
    + 4 * ((2 + g) / (2 * h) * u ^ 2 + (1 + g) / h * (u * δ) + g / (2 * h) * δ ^ 2)

/-- `clampedL2LyapSharp` is everywhere nonnegative for positive `g, h, u`. -/
theorem clampedL2LyapSharp_nonneg {g h u : ℝ} (hg : 0 < g) (hh : 0 < h) (hu : 0 < u) (e p : ℝ) :
    0 ≤ clampedL2LyapSharp g h u e p := by
  unfold clampedL2LyapSharp
  have h1 : 0 ≤ (4 / 5) * (max 0 (|e| - 24 * u)) ^ 3 / (3 * u) := by
    have hm : 0 ≤ max (0 : ℝ) (|e| - 24 * u) := le_max_left _ _
    positivity
  have h2 := l2Quad_nonneg hg hh e p
  linarith

/-- `clampedL2LyapSharp` is pointwise bounded above by `clampedL2Lyap`. -/
theorem clampedL2LyapSharp_le_clampedL2Lyap {g h u : ℝ} (hu : 0 < u) (e p : ℝ) :
    clampedL2LyapSharp g h u e p ≤ clampedL2Lyap g h u e p := by
  unfold clampedL2LyapSharp clampedL2Lyap l2Quad
  have hm0 : 0 ≤ max (0 : ℝ) (|e| - 24 * u) := le_max_left _ _
  have hme : max (0 : ℝ) (|e| - 24 * u) ≤ |e| := max_le (abs_nonneg e) (by linarith)
  have hpow : (max (0 : ℝ) (|e| - 24 * u)) ^ 3 ≤ |e| ^ 3 := pow_le_pow_left₀ hm0 hme 3
  have hdiv : (max (0 : ℝ) (|e| - 24 * u)) ^ 3 / (3 * u) ≤ |e| ^ 3 / (3 * u) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hnn : 0 ≤ (max (0 : ℝ) (|e| - 24 * u)) ^ 3 / (3 * u) := by positivity
  have hrw : (4 / 5) * (max (0 : ℝ) (|e| - 24 * u)) ^ 3 / (3 * u)
      = (4 / 5) * ((max (0 : ℝ) (|e| - 24 * u)) ^ 3 / (3 * u)) := by ring
  rw [hrw]
  linarith

/-- `clampedL2LyapSharp` at rest (`p = 0`). -/
theorem clampedL2LyapSharp_rest (g h u e : ℝ) :
    clampedL2LyapSharp g h u e 0
      = (4 / 5) * (max 0 (|e| - 24 * u)) ^ 3 / (3 * u) + 2 * (g / h) * e ^ 2 := by
  unfold clampedL2LyapSharp l2Quad
  ring

/-- `clampedL2LyapSharp` at rest grows monotonically with `|e|`. -/
theorem clampedL2LyapSharp_rest_mono {g h u a b : ℝ} (hg : 0 < g) (hh : 0 < h) (hu : 0 < u)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    clampedL2LyapSharp g h u a 0 ≤ clampedL2LyapSharp g h u b 0 := by
  rw [clampedL2LyapSharp_rest, clampedL2LyapSharp_rest, abs_of_nonneg ha,
    abs_of_nonneg (ha.trans hab)]
  have hm0 : 0 ≤ max (0 : ℝ) (a - 24 * u) := le_max_left _ _
  have hmab : max (0 : ℝ) (a - 24 * u) ≤ max (0 : ℝ) (b - 24 * u) :=
    max_le_max le_rfl (by linarith)
  have h1 : (max (0 : ℝ) (a - 24 * u)) ^ 3 ≤ (max (0 : ℝ) (b - 24 * u)) ^ 3 :=
    pow_le_pow_left₀ hm0 hmab 3
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  have h3 : 0 ≤ 2 * (g / h) := by positivity
  have h4 : 0 < 3 * u := by positivity
  have h1' : (4 / 5) * (max (0 : ℝ) (a - 24 * u)) ^ 3 / (3 * u)
      ≤ (4 / 5) * (max (0 : ℝ) (b - 24 * u)) ^ 3 / (3 * u) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) h4.le
  nlinarith [h1', mul_le_mul_of_nonneg_left h2 h3]

/-- `clampedL2LyapSharp` is symmetric in `(e, p)`. -/
theorem clampedL2LyapSharp_neg (g h u e p : ℝ) :
    clampedL2LyapSharp g h u (-e) (-p) = clampedL2LyapSharp g h u e p := by
  unfold clampedL2LyapSharp
  rw [abs_neg, l2Quad_neg]

/-- `clampedL2ConstSharp` is nonnegative. -/
theorem clampedL2ConstSharp_nonneg {g h u δ : ℝ} (hg : 0 < g) (hh : 0 < h) (hu : 0 < u)
    (hδ : 0 ≤ δ) : 0 ≤ clampedL2ConstSharp g h u δ := by
  unfold clampedL2ConstSharp
  positivity

/-- Thresholded cubic increment bound: for `R ≥ 0` and `s x = max 0 (|x| - R)`,
`s(e + D)³ - s(e)³ ≤ 3 * sgn_s2(e) * D + 3 * s(e) * D² + |D|³`. -/
private theorem thresh_cube_sub_le {R : ℝ} (hR : 0 ≤ R) (e D : ℝ) :
    let s := fun x : ℝ => max 0 (|x| - R)
    s (e + D) ^ 3 - s e ^ 3
      ≤ 3 * (if 0 ≤ e then s e ^ 2 else -(s e ^ 2)) * D + 3 * s e * D ^ 2 + |D| ^ 3 := by
  intro s
  have hnonneg : ∀ a b : ℝ, 0 ≤ a →
      s (a + b) ^ 3 - s a ^ 3 ≤ 3 * s a ^ 2 * b + 3 * s a * b ^ 2 + |b| ^ 3 := by
    intro a b ha
    rcases le_or_gt a R with haR | haR
    · have hsa : s a = 0 := max_eq_left (by rw [abs_of_nonneg ha]; linarith)
      rw [hsa]
      have hsb0 : 0 ≤ s (a + b) := le_max_left _ _
      have hsb : s (a + b) ≤ |b| := by
        refine max_le (abs_nonneg b) ?_
        have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
        rw [abs_of_nonneg ha] at htri
        linarith
      have hpow : s (a + b) ^ 3 ≤ |b| ^ 3 := pow_le_pow_left₀ hsb0 hsb 3
      nlinarith
    · have hsa : s a = a - R := by
        dsimp only [s]; rw [abs_of_nonneg ha]; exact max_eq_right (by linarith)
      set t := a - R with ht_def
      have ht0 : 0 < t := by linarith
      rw [hsa]
      rcases le_or_gt R (a + b) with hhi | hlo
      · have hsb : s (a + b) = t + b := by
          have : 0 ≤ a + b := by linarith
          dsimp only [s]
          rw [abs_of_nonneg this, max_eq_right (by linarith)]
          linarith
        rw [hsb]
        have hb3 : b ^ 3 ≤ |b| ^ 3 := by
          rcases le_total 0 b with hb | hb
          · rw [abs_of_nonneg hb]
          · rw [abs_of_nonpos hb]; nlinarith [sq_nonneg b]
        nlinarith
      · rcases le_or_gt (-R) (a + b) with hmid | hneg
        · have hsb : s (a + b) = 0 := by
            dsimp only [s]
            refine max_eq_left ?_
            have : |a + b| ≤ R := abs_le.2 ⟨hmid, hlo.le⟩
            linarith
          have hb : b < 0 := by linarith
          rw [hsb, abs_of_nonpos hb.le]
          nlinarith [sq_nonneg (t + (3 / 2) * b), sq_nonneg b, ht0]
        · have hsb0 : 0 ≤ s (a + b) := le_max_left _ _
          have hb : b < 0 := by linarith
          have hsb : s (a + b) ≤ -b - t := by
            dsimp only [s]
            rw [abs_of_nonpos (by linarith : a + b ≤ 0)]
            exact max_le (by linarith) (by linarith)
          have hpow : s (a + b) ^ 3 ≤ (-b - t) ^ 3 := pow_le_pow_left₀ hsb0 hsb 3
          rw [abs_of_nonpos hb.le]
          have hbt : t ≤ -b := by linarith
          nlinarith [hpow, sq_nonneg t, sq_nonneg b, mul_nonneg ht0.le (sub_nonneg.2 hbt)]
  rcases le_total 0 e with he | he
  · rw [ite_eq_left he]
    exact hnonneg e D he
  · rcases eq_or_lt_of_le he with rfl | hlt
    · rw [ite_eq_left le_rfl]
      exact hnonneg 0 D le_rfl
    · rw [ite_eq_right (not_le.2 hlt)]
      have h := hnonneg (-e) (-D) (by linarith)
      have hs1 : s (-e + -D) = s (e + D) := by
        dsimp only [s]; rw [show -e + -D = -(e + D) by ring, abs_neg]
      have hs2 : s (-e) = s e := by dsimp only [s]; rw [abs_neg]
      rw [hs1, hs2, abs_neg] at h
      linarith

/-- On any step with `|q| ≤ u`, `|d| ≤ δ ≤ u / 8`, the thresholded cubic increment with
threshold `R = 24 u` is bounded purely quadratically by `(19 / 20) e²` — with zero constant floor
and zero `u` remainder. -/
private theorem thresh_cube_unclamped_le {u δ e q d : ℝ} (hu : 0 < u) (hδ0 : 0 ≤ δ)
    (hδu : 8 * δ ≤ u) (hq : |q| ≤ u) (hd : |d| ≤ δ) :
    (4 / 5) * (max 0 (|e + d - q| - 24 * u) ^ 3 - max 0 (|e| - 24 * u) ^ 3) / (3 * u)
      ≤ (19 / 20) * e ^ 2 := by
  have _ := hδ0
  have hDq : |d - q| ≤ (9 / 8) * u := by
    have := abs_sub d q; linarith
  have hDsq : (d - q) ^ 2 ≤ (81 / 64) * u ^ 2 := by
    rw [← sq_abs (d - q)]
    have hpow := pow_le_pow_left₀ (abs_nonneg (d - q)) hDq 2
    nlinarith only [hpow]
  have hDcube : |d - q| ^ 3 ≤ (729 / 512) * u ^ 3 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (d - q)) hDq 3
    nlinarith only [hpow]
  rcases le_or_gt |e| (24 * u) with he_le | he_gt
  · have hse : max (0 : ℝ) (|e| - 24 * u) = 0 := max_eq_left (by linarith)
    rw [hse]
    rcases le_or_gt |e + d - q| (24 * u) with he'_le | he'_gt
    · have hse' : max (0 : ℝ) (|e + d - q| - 24 * u) = 0 := max_eq_left (by linarith)
      rw [hse']
      have h0 : (4 / 5) * ((0 : ℝ) ^ 3 - 0 ^ 3) / (3 * u) = 0 := by ring
      rw [h0]
      positivity
    · have htri : |e + d - q| ≤ |e| + |d - q| := by
        simpa only [add_sub_assoc] using abs_add_le e (d - q)
      have hdiff : |e + d - q| - 24 * u ≤ (9 / 8) * u := by linarith only [htri, he_le, hDq]
      have hse'_eq : max (0 : ℝ) (|e + d - q| - 24 * u) = |e + d - q| - 24 * u :=
        max_eq_right (by linarith)
      have hpow : (|e + d - q| - 24 * u) ^ 3 ≤ (729 / 512) * u ^ 3 := by
        have h := pow_le_pow_left₀ (by linarith) hdiff 3
        nlinarith only [h]
      have he_lb : (183 / 8) * u ≤ |e| := by linarith only [htri, he'_gt, hDq]
      have he_sq : (183 / 8) ^ 2 * u ^ 2 ≤ e ^ 2 := by
        rw [← sq_abs e]
        have h := pow_le_pow_left₀ (by positivity) he_lb 2
        nlinarith only [h]
      rw [hse'_eq]
      have hdiv : (4 / 5) * ((|e + d - q| - 24 * u) ^ 3 - 0 ^ 3) / (3 * u)
          ≤ (243 / 640) * u ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hpow, hu]
      nlinarith only [hdiv, he_sq, sq_nonneg u]
  · have hcub := thresh_cube_sub_le (show 0 ≤ 24 * u by positivity) e (d - q)
    rw [show e + (d - q) = e + d - q by ring] at hcub
    set s := max (0 : ℝ) (|e| - 24 * u)
    set sgn := if 0 ≤ e then s ^ 2 else -(s ^ 2)
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hs_le : s ≤ |e| := max_le (abs_nonneg e) (by linarith)
    have hs_sq : s ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ hs_nn hs_le 2
    have hsgn_abs : |sgn| = s ^ 2 := by
      dsimp only [sgn]
      split_ifs
      · exact abs_of_nonneg (sq_nonneg s)
      · rw [abs_neg, abs_of_nonneg (sq_nonneg s)]
    have ht1 : sgn * (d - q) ≤ (9 / 8) * u * e ^ 2 := by
      have h1 : sgn * (d - q) ≤ |sgn * (d - q)| := le_abs_self _
      rw [abs_mul, hsgn_abs] at h1
      have h2 := mul_le_mul hs_sq hDq (abs_nonneg _) (sq_nonneg e)
      nlinarith only [h1, h2]
    have ht2 : s * (d - q) ^ 2 ≤ (27 / 512) * u * e ^ 2 := by
      have h1 : s * (d - q) ^ 2 ≤ |e| * ((81 / 64) * u ^ 2) :=
        mul_le_mul hs_le hDsq (sq_nonneg _) (abs_nonneg e)
      have h2 : u * |e| ≤ (1 / 24) * e ^ 2 := by
        rw [← sq_abs e]; nlinarith only [he_gt, abs_nonneg e]
      nlinarith only [h1, h2, hu]
    have ht3 : |d - q| ^ 3 ≤ (81 / 32768) * u * e ^ 2 := by
      have h1 : u ^ 2 ≤ (1 / 576) * e ^ 2 := by
        rw [← sq_abs e]
        have h := pow_le_pow_left₀ (by positivity) he_gt.le 2
        nlinarith only [h]
      nlinarith only [hDcube, h1, hu]
    have hnum : (4 / 5) * (max 0 (|e + d - q| - 24 * u) ^ 3 - s ^ 3)
        ≤ (19 / 20) * e ^ 2 * (3 * u) := by
      nlinarith only [hcub, ht1, ht2, ht3, hu, sq_nonneg e]
    exact (div_le_iff₀ (by positivity)).2 hnum

/-- Lower bound comparing the thresholded square `(max 0 (|e| - R))²` against `e²`:
`-(7 / 10) * (max 0 (|e| - R))² ≤ -(13 / 20) * e² + (91 / 10) * R²`. -/
private theorem thresh_sq_ge (R e : ℝ) :
    -(7 / 10) * (max 0 (|e| - R)) ^ 2 ≤ -(13 / 20) * e ^ 2 + (91 / 10) * R ^ 2 := by
  rcases le_or_gt |e| R with hle | hgt
  · have hm : max (0 : ℝ) (|e| - R) = 0 := max_eq_left (by linarith)
    rw [hm]
    have hsq : e ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg e) hle 2
    nlinarith only [hsq, sq_nonneg R]
  · have hm : max (0 : ℝ) (|e| - R) = |e| - R := max_eq_right (by linarith)
    rw [hm]
    have h0 : 0 ≤ (1 / 14 : ℝ) * (|e| - 14 * R) ^ 2 := by positivity
    nlinarith only [h0, sq_abs e]

/-- **Indicator-gated sharp global L² + roughness Lyapunov step** (`clampedL2Lyap_step_sharp`).
For `0 < g ≤ 1 / 16`, `h (2 - g) = g²`, `0 < u`, `0 ≤ δ ≤ u / 8`, any `|p| ≤ u`, `|d| ≤ δ`, and
arbitrary `(e, ξ) ∈ ℝ²`, let `raw = (1 - g) p + h (e + ξ)` and `q = clampPace u raw`. Then:
* On every **unclamped** step (`|raw| ≤ u`), the potential descends by
  `-(3 / 5) e² - ((q - p) / h)² + (5 / 2) ξ² + 64 (d / g)²` with **zero `u² / g²` charge** and
  **zero floor at `ξ = 0, d = 0`** — regardless of how large `|e|` is.
* On **clamped** steps (`u < |raw|`), the potential descends by
  `-(3 / 5) e² + (5 / 2) ξ² + 64 (d / g)² + clampedL2ConstSharp g h u δ`. -/
theorem clampedL2Lyap_step_sharp {g h u δ e p ξ d : ℝ} (hg0 : 0 < g) (hg16 : g ≤ 1 / 16)
    (hh : 0 < h) (hrel : h * (2 - g) = g ^ 2) (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδu : 8 * δ ≤ u)
    (hp : |p| ≤ u) (hd : |d| ≤ δ) :
    let raw := (1 - g) * p + h * (e + ξ)
    let q := clampPace u raw
    clampedL2LyapSharp g h u (e + d - q) q - clampedL2LyapSharp g h u e p
      ≤ -(3 / 5) * e ^ 2
        - (if |raw| ≤ u then ((q - p) / h) ^ 2 else 0)
        + (5 / 2) * ξ ^ 2
        + 64 * (d / g) ^ 2
        + (if u < |raw| then clampedL2ConstSharp g h u δ else 0) := by
  intro raw q
  have hVdiff : clampedL2LyapSharp g h u (e + d - q) q - clampedL2LyapSharp g h u e p
      = (4 / 5) * (max 0 (|e + d - q| - 24 * u) ^ 3 - max 0 (|e| - 24 * u) ^ 3) / (3 * u)
        + 4 * (l2Quad g h (e + d - q) q - l2Quad g h e p) := by
    unfold clampedL2LyapSharp; ring
  rw [hVdiff]
  rcases le_or_gt |raw| u with hraw_le | hraw_gt
  · -- Unclamped branch: exact quadratic descent + pure-quadratic thresholded cubic bound
    rw [ite_eq_left hraw_le, ite_eq_right (not_lt.2 hraw_le), add_zero]
    obtain ⟨hraw1, hraw2⟩ := abs_le.1 hraw_le
    have hq_eq : q = raw := by
      show max (-u) (min u raw) = raw
      rw [min_eq_right hraw2, max_eq_right hraw1]
    have hq_abs : |q| ≤ u := by rw [hq_eq]; exact hraw_le
    have hcub := thresh_cube_unclamped_le hu hδ0 hδu hq_abs hd (e := e)
    have hquad := l2Quad_unclamped_of_amgm (e := e) (p := p) (ξ := ξ) (d := d)
      (a_e := 31 / 20) (C_D := 64)
      (c_ex_e := 1 / 4) (c_ex_x := 1 / 4)
      (c_eD_e := 3 / 10) (c_eD_D := 54)
      (c_xD_x := 3 / 8) (c_xD_D := 46)
      hg0 hg16 hrel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hq_eq] at hcub ⊢
    dsimp only [raw] at hcub hquad ⊢
    linarith only [hcub, hquad]
  · -- Clamped branch: thresholded cubic + global quadratic bound
    rw [ite_eq_right (not_le.2 hraw_gt), sub_zero, ite_eq_left hraw_gt]
    set dp := q - (1 - g) * p with hdp_def
    set s := max (0 : ℝ) (|e| - 24 * u)
    set sgn := if 0 ≤ e then s ^ 2 else -(s ^ 2)
    have hg1 : g < 1 := by linarith only [hg16]
    have hg2 : g < 2 := by linarith only [hg16]
    have hq : |q| ≤ u := abs_clampPace_le hu.le _
    obtain ⟨hp1, hp2⟩ := abs_le.1 hp
    have hDq : |d - q| ≤ u + δ := by have := abs_sub d q; linarith
    have hDsq : (d - q) ^ 2 ≤ (u + δ) ^ 2 := by
      rw [← sq_abs (d - q)]; exact pow_le_pow_left₀ (abs_nonneg _) hDq 2
    have hDcube : |d - q| ^ 3 ≤ (u + δ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hDq 3
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hs_le : s ≤ |e| := max_le (abs_nonneg e) (by linarith)
    have hs_sq : s ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ hs_nn hs_le 2
    -- Step 1: thresholded cubic increment
    have hcub : (4 / 5) * (max 0 (|e + d - q| - 24 * u) ^ 3 - s ^ 3) / (3 * u)
        ≤ (4 / 5) * (1 / u) * (sgn * (d - q))
          + (u + δ) ^ 2 / u * |e| + (4 / 5) * (u + δ) ^ 3 / (3 * u) := by
      have h1 := thresh_cube_sub_le (show 0 ≤ 24 * u by positivity) e (d - q)
      rw [show e + (d - q) = e + d - q by ring] at h1
      have h2 : (4 / 5) * (max 0 (|e + d - q| - 24 * u) ^ 3 - s ^ 3) / (3 * u)
          ≤ (4 / 5) * (3 * sgn * (d - q) + 3 * s * (d - q) ^ 2 + |d - q| ^ 3) / (3 * u) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
      have h3 : (4 / 5) * (3 * s * (d - q) ^ 2) / (3 * u) ≤ (u + δ) ^ 2 / u * |e| := by
        have hrw : (4 / 5) * (3 * s * (d - q) ^ 2) / (3 * u)
            = (4 / 5) * (s * ((d - q) ^ 2 / u)) := by field_simp [hu.ne']
        rw [hrw]
        have hmul := mul_le_mul hs_le (div_le_div_of_nonneg_right hDsq hu.le) (by positivity)
          (abs_nonneg e)
        have hnn : 0 ≤ |e| * ((u + δ) ^ 2 / u) := by positivity
        linarith only [hmul, hnn]
      have h4 : (4 / 5) * |d - q| ^ 3 / (3 * u) ≤ (4 / 5) * (u + δ) ^ 3 / (3 * u) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDcube (by norm_num)) (by positivity)
      have h5 : (4 / 5) * (3 * sgn * (d - q)) / (3 * u)
          = (4 / 5) * (1 / u) * (sgn * (d - q)) := by field_simp [hu.ne']
      have hsplit : (4 / 5) * (3 * sgn * (d - q) + 3 * s * (d - q) ^ 2 + |d - q| ^ 3) / (3 * u)
          = (4 / 5) * (3 * sgn * (d - q)) / (3 * u)
            + (4 / 5) * (3 * s * (d - q) ^ 2) / (3 * u)
            + (4 / 5) * |d - q| ^ 3 / (3 * u) := by ring
      rw [hsplit, h5] at h2
      linarith only [h2, h3, h4]
    -- Step 2: quadratic identity + completion of square in p
    have hquad_eq := l2Quad_step_eq hg0.ne' hh.ne' e p q d
    have hp_term := l2Quad_p_term_le hg0 hg2 hh hrel p dp
    have hgh : g ^ 2 / h = 2 - g := by rw [div_eq_iff hh.ne']; linarith
    have hep : g ^ 2 / h * (e * p) ≤ (2 - g) * u * |e| := by
      rw [hgh]
      have : e * p ≤ |e| * u :=
        (le_abs_self _).trans ((abs_mul e p).le.trans (mul_le_mul_of_nonneg_left hp (abs_nonneg e)))
      nlinarith only [this, hg2]
    have hed : g / h * (e * d) ≤ g / h * δ * |e| := by
      have : e * d ≤ |e| * δ :=
        (le_abs_self _).trans ((abs_mul e d).le.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg e)))
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ g / h by positivity)]
    have hqsq : q ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
    have hdsq : d ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hd 2
    have hqd : -(q * d) ≤ u * δ :=
      (neg_le_abs _).trans ((abs_mul q d).le.trans (mul_le_mul hq hd (abs_nonneg d) hu.le))
    have hquad_le : l2Quad g h (e + d - q) q - l2Quad g h e p
        ≤ -((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2)
          + ((2 - g) * u + g / h * δ) * |e|
          + ((2 + g) / (2 * h) * u ^ 2 + (1 + g) / h * (u * δ) + g / (2 * h) * δ ^ 2) := by
      have h1 : (2 + g) / (2 * h) * q ^ 2 ≤ (2 + g) / (2 * h) * u ^ 2 :=
        mul_le_mul_of_nonneg_left hqsq (by positivity)
      have h2 : -((1 + g) / h * (q * d)) ≤ (1 + g) / h * (u * δ) := by
        have : -((1 + g) / h * (q * d)) = (1 + g) / h * (-(q * d)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hqd (by positivity)
      have h3 : g / (2 * h) * d ^ 2 ≤ g / (2 * h) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hdsq (by positivity)
      dsimp only at hquad_eq
      rw [hquad_eq]
      linarith
    -- Step 3: absorb `clampedL2Lin * |e|` into `-(1 / 20) e²`
    have hlin : clampedL2Lin g h u δ * |e|
        ≤ (1 / 20) * e ^ 2 + 5 * clampedL2Lin g h u δ ^ 2 := by
      have hsq0 : 0 ≤ (1 / 20 : ℝ) * (|e| - 10 * clampedL2Lin g h u δ) ^ 2 := by positivity
      nlinarith only [hsq0, sq_abs e]
    -- Step 4: main quadratic core on the two clamped signs
    obtain ⟨hdp_abs, -, -⟩ := dp_bounds_of_clamp hg0 hg1 hh hu hp (z := e + ξ)
    have hdp_sq : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2) ≤ (e + ξ) ^ 2 / (2 - g) ^ 2 := by
      have h1 : dp ^ 2 ≤ h ^ 2 * (e + ξ) ^ 2 := by
        have h1a : dp ^ 2 ≤ (h * |e + ξ|) ^ 2 := by
          rw [← sq_abs dp]; exact pow_le_pow_left₀ (abs_nonneg dp) hdp_abs 2
        rw [mul_pow, sq_abs] at h1a
        exact h1a
      have h2 : dp ^ 2 / ((2 - g) ^ 2 * h ^ 2)
          ≤ (h ^ 2 * (e + ξ) ^ 2) / ((2 - g) ^ 2 * h ^ 2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : (h ^ 2 * (e + ξ) ^ 2) / ((2 - g) ^ 2 * h ^ 2) = (e + ξ) ^ 2 / (2 - g) ^ 2 := by
        field_simp [hh.ne', (show 2 - g ≠ 0 by linarith only [hg2])]
      linarith only [h2, h3]
    have hsgn_abs : |sgn| = s ^ 2 := by
      dsimp only [sgn]
      split_ifs
      · exact abs_of_nonneg (sq_nonneg s)
      · rw [abs_neg, abs_of_nonneg (sq_nonneg s)]
    have hA_of : dp * e ≥ h * (e + ξ) * e →
        (4 / 5) * (1 / u) * (sgn * (d - q))
          + 4 * (-((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2))
          + (3 / 5) * e ^ 2 - (5 / 2) * ξ ^ 2
          ≤ -(1 / 20) * e ^ 2 + (26208 / 5) * u ^ 2 := fun hde => by
      have hdq_u : |d - q| ≤ (9 / 8) * u := by linarith only [hDq, hδu]
      have hcub_e : (4 / 5) * (1 / u) * (sgn * (d - q)) ≤ (9 / 8) * e ^ 2 := by
        have h1 : sgn * (d - q) ≤ (9 / 8) * u * e ^ 2 := by
          have ha : sgn * (d - q) ≤ |sgn * (d - q)| := le_abs_self _
          rw [abs_mul, hsgn_abs] at ha
          have hb := mul_le_mul hs_sq hdq_u (abs_nonneg _) (sq_nonneg e)
          nlinarith only [ha, hb]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 / 5) * (1 / u) by positivity)
        have h3 : (4 / 5) * (1 / u) * ((9 / 8) * u * e ^ 2) = (9 / 10) * e ^ 2 := by
          field_simp [hu.ne']; ring
        nlinarith only [h2, h3, sq_nonneg e]
      have h1 : -((1 + g) / h) * (e * dp) ≤ -(1 + g) * (e * (e + ξ)) := by
        have hmul := mul_le_mul_of_nonneg_left hde (show 0 ≤ (1 + g) / h by positivity)
        have hl : (1 + g) / h * (h * (e + ξ) * e) = (1 + g) * (e * (e + ξ)) := by
          field_simp [hh.ne']
        have hr : (1 + g) / h * (dp * e) = (1 + g) / h * (e * dp) := by ring
        linarith only [hmul, hl, hr]
      have h2 := l2_quad_caseA hg0 hg16 e ξ
      nlinarith only [hcub_e, hdp_sq, h1, h2, sq_nonneg e, sq_nonneg ξ, sq_nonneg u]
    have hcore : (4 / 5) * (1 / u) * (sgn * (d - q))
        + 4 * (-((1 + g) / h) * (e * dp) + dp ^ 2 / ((2 - g) ^ 2 * h ^ 2))
        + (3 / 5) * e ^ 2 - (5 / 2) * ξ ^ 2
        ≤ -(1 / 20) * e ^ 2 + (26208 / 5) * u ^ 2 := by
      have hRsq := thresh_sq_ge (24 * u) e
      have hRnum : (91 / 10 : ℝ) * (24 * u) ^ 2 = (26208 / 5) * u ^ 2 := by ring
      rw [hRnum] at hRsq
      rcases lt_or_ge raw (-u) with hlo | hge_lo
      · -- Lower clamped: q = -u
        have hqeq : q = -u := by
          show max (-u) (min u raw) = -u
          exact max_eq_left ((min_le_right u raw).trans hlo.le)
        have hdp_ge : h * (e + ξ) ≤ dp := by rw [hdp_def, hqeq]; linarith only [hlo]
        rcases le_total 0 e with he | he
        · exact hA_of (mul_le_mul_of_nonneg_right hdp_ge he)
        · have hdu : (7 / 8) * u ≤ d - q := by
            rw [hqeq]; have := (abs_le.1 hd).1; linarith only [this, hδu]
          have hsgn_d : (4 / 5) * (1 / u) * (sgn * (d - q)) ≤ -(7 / 10) * s ^ 2 := by
            rcases eq_or_lt_of_le he with rfl | hlt
            · have hs0 : s = 0 := max_eq_left (by rw [abs_zero]; linarith only [hu])
              have hsgn0 : sgn = 0 := by dsimp only [sgn]; rw [ite_eq_left le_rfl, hs0]; ring
              rw [hs0, hsgn0]; norm_num
            · have hsgn_eq : sgn = -(s ^ 2) := ite_eq_right (not_le.2 hlt)
              rw [hsgn_eq]
              have h1 : -(s ^ 2) * (d - q) ≤ -(s ^ 2) * ((7 / 8) * u) := by
                nlinarith only [hdu, sq_nonneg s]
              have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 / 5) * (1 / u) by positivity)
              have h3 : (4 / 5) * (1 / u) * (-(s ^ 2) * ((7 / 8) * u)) = -(7 / 10) * s ^ 2 := by
                field_simp [hu.ne']; ring
              linarith only [h2, h3]
          have hdp_le0 : dp ≤ 0 := by
            rw [hdp_def, hqeq]
            have hmul := mul_le_mul_of_nonneg_left hp1 (by linarith only [hg1] : 0 ≤ 1 - g)
            nlinarith only [hmul, hg0, hu]
          have hB := l2_quad_caseB hg0 hg16 hh (e := -e) (ξ := -ξ) (dp := -dp)
            (by linarith only [he]) (by linarith only [hdp_le0]) (by linarith only [hdp_ge])
          have heq1 : (-e) ^ 2 = e ^ 2 := neg_sq e
          have heq2 : (-ξ) ^ 2 = ξ ^ 2 := neg_sq ξ
          have heq3 : (-e) * (-dp) = e * dp := by ring
          have heq4 : (-dp) ^ 2 = dp ^ 2 := neg_sq dp
          rw [heq1, heq2, heq3, heq4] at hB
          nlinarith only [hsgn_d, hRsq, hB, sq_nonneg ξ]
      · -- Upper clamped: q = u (since u < |raw| and -u ≤ raw)
        have hhi : u < raw := by
          rcases lt_or_ge raw 0 with hneg | hpos
          · rw [abs_of_neg hneg] at hraw_gt; linarith only [hraw_gt, hge_lo]
          · rw [abs_of_nonneg hpos] at hraw_gt; exact hraw_gt
        have hqeq : q = u := by
          show max (-u) (min u raw) = u
          rw [min_eq_left hhi.le, max_eq_right (by linarith only [hu])]
        have hdp_le : dp ≤ h * (e + ξ) := by rw [hdp_def, hqeq]; linarith only [hhi]
        rcases le_total 0 e with he | he
        · have hdu : d - q ≤ -(7 / 8) * u := by
            rw [hqeq]; have := (abs_le.1 hd).2; linarith only [this, hδu]
          have hsgn_d : (4 / 5) * (1 / u) * (sgn * (d - q)) ≤ -(7 / 10) * s ^ 2 := by
            have hsgn_eq : sgn = s ^ 2 := ite_eq_left he
            rw [hsgn_eq]
            have h1 : s ^ 2 * (d - q) ≤ s ^ 2 * (-(7 / 8) * u) :=
              mul_le_mul_of_nonneg_left hdu (sq_nonneg s)
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 / 5) * (1 / u) by positivity)
            have h3 : (4 / 5) * (1 / u) * (s ^ 2 * (-(7 / 8) * u)) = -(7 / 10) * s ^ 2 := by
              field_simp [hu.ne']; ring
            linarith only [h2, h3]
          have hdp_ge0 : 0 ≤ dp := by
            rw [hdp_def, hqeq]
            have hmul := mul_le_mul_of_nonneg_left hp2 (by linarith only [hg1] : 0 ≤ 1 - g)
            nlinarith only [hmul, hg0, hu]
          have hB := l2_quad_caseB hg0 hg16 hh he hdp_ge0 hdp_le
          nlinarith only [hsgn_d, hRsq, hB, sq_nonneg ξ]
        · exact hA_of (mul_le_mul_of_nonpos_right hdp_le he)
    have hD_nn : 0 ≤ 64 * (d / g) ^ 2 := by positivity
    unfold clampedL2ConstSharp clampedL2Lin at hlin ⊢
    linarith only [hcub, hquad_le, hlin, hcore, hD_nn]

end ClampedL2Step

/-! ## Section 2: L² position error and LQR pace-change sums on a `GapRun` -/

section GapRunL2

variable {g h u δ : ℝ} {guard : ℕ → ℝ → Bool} {target : ℕ → ℝ}
  {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}

open Classical in
/-- The L² Lyapunov potential of a `GapRun` after sample `k`, zero when sample `k` is muted. -/
def gapL2Lyap (g h u : ℝ) (X : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  if (A k).1 = some (k, (A k).2.1) then clampedL2Lyap g h u (X (k + 1) - (A k).2.1) (A k).2.2
  else 0

private theorem gapRun_resume_pace_zero {g h u : ℝ} {guard : ℕ → ℝ → Bool} {target : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u guard target A) (hu : 0 ≤ u) {k : ℕ}
    (hk : (A k).1 ≠ some (k, (A k).2.1)) (hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)) :
    (A (k + 1)).2.2 = 0 := by
  have hinv := hr.inv hu k
  have hA := hr.succ k
  rcases hAk : A k with ⟨last, pos, pace⟩
  rw [hA, hAk] at hk1 ⊢
  rw [hAk] at hk hinv
  unfold gapStep gapCand at hk1 ⊢
  cases last with
  | none =>
    simp only at hk1 ⊢
    by_cases hgd : guard (k + 1) (max 0 (target (k + 1))) = true
    · simp [hgd]
    · simp [hgd] at hk1
  | some kx =>
    obtain ⟨k', x'⟩ := kx
    have hneq : k + 1 ≠ k' + 1 := by
      intro hEq
      have hk' : k' = k := by omega
      subst hk'
      have hpos := (hinv k' x' rfl).2.1
      dsimp only at hpos
      subst hpos
      exact hk rfl
    simp only [hneq, ↓reduceIte] at hk1 ⊢
    by_cases hgd : guard (k + 1) (max (x' + 1 + u) (max 0 (target (k + 1)))) = true
    · simp [hgd]
    · simp [hgd] at hk1
      have := (hinv k' x' rfl).1
      omega

open Classical in
/-- **Global L² error sum of a `GapRun`** (`GapRun.sum_sq_err_le`). Over the first `N` samples of
any `GapRun`, `4 / 5` times the sum of squared position errors `(X (k + 1) - x)²` at played
samples is at most: `gapL2Lyap` at `0`, `11 / 5` times the sum of squared target errors at played
samples followed by a played sample with drift `≤ δ`, `clampedL2Const` per sample, `gapL2Lyap`
at each resume (with pace `0`), `(4 / 5) e²` at each stop, and `gapL2Lyap (k + 1) + (4 / 5) e²`
at each step whose reference `X` jumps beyond `1 ± δ`. -/
theorem GapRun.sum_sq_err_le (hr : GapRun h g u guard target A) (hg0 : 0 < g) (hg16 : g ≤ 1 / 16)
    (hh : 0 < h) (hrel : h * (2 - g) = g ^ 2) (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδu : 8 * δ ≤ u)
    (X : ℕ → ℝ) (N : ℕ) :
    (4 / 5) * ∑ k ∈ Finset.range N,
        (if (A k).1 = some (k, (A k).2.1) then (X (k + 1) - (A k).2.1) ^ 2 else 0)
      ≤ gapL2Lyap g h u X A 0
        + (11 / 5) * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + clampedL2Const g h u δ * (N : ℝ)
        + ∑ k ∈ Finset.range N,
            (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              then clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + (4 / 5) * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
              then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ δ < |X (k + 2) - X (k + 1) - 1|
              then clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
                + (4 / 5) * (X (k + 1) - (A k).2.1) ^ 2
              else 0) := by
  have hC0 := clampedL2Const_nonneg hg0 hh hu hδ0
  set V := gapL2Lyap g h u X A with hV
  have hVnn : ∀ k, 0 ≤ V k := fun k => by
    unfold V gapL2Lyap
    split_ifs
    · exact clampedL2Lyap_nonneg hg0 hh hu _ _
    · exact le_rfl
  have hstep : ∀ k,
      (4 / 5) * (if (A k).1 = some (k, (A k).2.1) then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + (V (k + 1) - V k)
      ≤ (11 / 5) * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + clampedL2Const g h u δ
        + (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
          then clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + (4 / 5) * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
          then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ δ < |X (k + 2) - X (k + 1) - 1|
          then clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
            + (4 / 5) * (X (k + 1) - (A k).2.1) ^ 2
          else 0) := by
    intro k
    have hinv := hr.inv hu.le k
    by_cases hk : (A k).1 = some (k, (A k).2.1)
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · by_cases hdr : |X (k + 2) - X (k + 1) - 1| ≤ δ
        · -- Played -> Played with drift ≤ δ
          have hhp : |(A k).2.2| ≤ u := (hinv k (A k).2.1 hk).2.2.1
          have hst : A (k + 1) = (some (k + 1, (playStep h g u (target (k + 1)) (A k).2).1),
              playStep h g u (target (k + 1)) (A k).2) := by
            have hA := hr.succ k
            rw [hA] at hk1 ⊢
            unfold gapStep gapCand at hk1 ⊢
            rw [hk] at hk1 ⊢
            simp only [↓reduceIte] at hk1 ⊢
            split_ifs at hk1 ⊢ with hgd
            · rfl
            · exfalso
              have := (hinv k (A k).2.1 hk).1
              rw [hk] at hk1
              simp at hk1
          have hpos1 : (A (k + 1)).2.1 = (playStep h g u (target (k + 1)) (A k).2).1 := by
            rw [hst]
          have hpace1 : (A (k + 1)).2.2 = (playStep h g u (target (k + 1)) (A k).2).2 := by
            rw [hst]
          have hqeq : (A (k + 1)).2.2 = clampPace u ((1 - g) * (A k).2.2
              + h * ((X (k + 1) - (A k).2.1) + (target (k + 1) - X (k + 1)))) := by
            rw [hpace1]
            unfold playStep
            dsimp only
            congr 1
            ring
          have heeq : X (k + 2) - (A (k + 1)).2.1
              = (X (k + 1) - (A k).2.1) + (X (k + 2) - X (k + 1) - 1) - (A (k + 1)).2.2 := by
            rw [hpos1, hpace1]
            unfold playStep
            ring
          have hlyap := clampedL2Lyap_step hg0 hg16 hh hrel hu hδ0 hδu hhp hdr
            (e := X (k + 1) - (A k).2.1) (ξ := target (k + 1) - X (k + 1))
          have hVk : V k = clampedL2Lyap g h u (X (k + 1) - (A k).2.1) (A k).2.2 := by
            simp only [V, gapL2Lyap, hk, ↓reduceIte]
          have hVk1 : V (k + 1) = clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1)
              (A (k + 1)).2.2 := by
            simp only [V, gapL2Lyap, hk1, ↓reduceIte]
          rw [hVk, hVk1, heeq, hqeq]
          simp only [hk, hk1, hdr, ne_eq, not_true_eq_false, false_and, and_false, not_lt.2 hdr,
            and_self, ↓reduceIte, add_zero, mul_zero]
          linarith only [hlyap]
        · -- Played -> Played with drift > δ
          have hgt : δ < |X (k + 2) - X (k + 1) - 1| := not_le.1 hdr
          have hVk1 : V (k + 1) = clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1)
              (A (k + 1)).2.2 := by
            simp only [V, gapL2Lyap, hk1, ↓reduceIte]
          simp only [hk, hk1, hdr, hgt, ne_eq, not_true_eq_false, false_and, and_false, and_self,
            ↓reduceIte, mul_zero, zero_add, add_zero]
          rw [hVk1]
          linarith only [hVnn k, hC0]
      · -- Played -> Muted (stop)
        have hVk1 : V (k + 1) = 0 := by simp only [V, gapL2Lyap, hk1, ↓reduceIte]
        simp only [hk, hk1, ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true,
          and_self, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hVk1]
        linarith only [hVnn k, hC0]
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · -- Muted -> Played (resume: pace is 0)
        have hp0 : (A (k + 1)).2.2 = 0 := gapRun_resume_pace_zero hr hu.le hk hk1
        have hVk : V k = 0 := by simp only [V, gapL2Lyap, hk, ↓reduceIte]
        have hVk1 : V (k + 1) = clampedL2Lyap g h u (X (k + 2) - (A (k + 1)).2.1) 0 := by
          simp only [V, gapL2Lyap, hk1, ↓reduceIte, hp0]
        simp only [hk, hk1, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte, mul_zero,
          zero_add, add_zero]
        rw [hVk, hVk1]
        linarith only [hC0]
      · -- Muted -> Muted
        have hVk : V k = 0 := by simp only [V, gapL2Lyap, hk, ↓reduceIte]
        have hVk1 : V (k + 1) = 0 := by simp only [V, gapL2Lyap, hk1, ↓reduceIte]
        simp only [hk, hk1, false_and, and_false, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hVk, hVk1]
        linarith only [hC0]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hstep k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub V N] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_comm (N : ℝ) (clampedL2Const g h u δ)] at hsum
  linarith [hVnn N]

open Classical in
/-- The projection pace potential `h (p e) - (g / 2) p²` of a `GapRun`, zero when muted. -/
def gapPacePot (g h : ℝ) (X : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  if (A k).1 = some (k, (A k).2.1)
  then h * ((A k).2.2 * (X (k + 1) - (A k).2.1)) - g / 2 * (A k).2.2 ^ 2
  else 0

open Classical in
/-- The pace changes `(q - p)²` across consecutive played samples of a `GapRun` with drift `≤ δ`
sum to at most `h² Σ ξ² + 2 h u (u + δ) N` plus boundary terms at stops and reference jumps,
divided by `1 - g` (`GapRun.sum_sq_paceChange_le`). At every resume the pace is `0`, so resumes
contribute zero boundary potential. -/
theorem GapRun.sum_sq_paceChange_le (hr : GapRun h g u guard target A) (hg0 : 0 < g) (hg1 : g < 1)
    (hh : 0 < h) (hu : 0 ≤ u) (hδ0 : 0 ≤ δ) (X : ℕ → ℝ) (N : ℕ) :
    (1 - g) * ∑ k ∈ Finset.range N,
        (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then ((A (k + 1)).2.2 - (A k).2.2) ^ 2 else 0)
      ≤ h ^ 2 * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 2 * h * u * (u + δ) * (N : ℝ)
        + 2 * (gapPacePot g h X A N - gapPacePot g h X A 0)
        + 2 * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
              then h * u * |X (k + 1) - (A k).2.1| + g / 2 * u ^ 2 else 0)
        + 2 * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ δ < |X (k + 2) - X (k + 1) - 1|
              then h * u * (|X (k + 1) - (A k).2.1| + |X (k + 2) - (A (k + 1)).2.1|)
                + g * u ^ 2 else 0) := by
  set Φ := gapPacePot g h X A with hΦ
  have hΦ_abs : ∀ k, (A k).1 = some (k, (A k).2.1) →
      |Φ k| ≤ h * u * |X (k + 1) - (A k).2.1| + g / 2 * u ^ 2 := fun k hk => by
    have hinv := hr.inv hu k
    have hp : |(A k).2.2| ≤ u := (hinv k (A k).2.1 hk).2.2.1
    have hpsq : (A k).2.2 ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs (A k).2.2]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    have h1 : |h * ((A k).2.2 * (X (k + 1) - (A k).2.1))| ≤ h * u * |X (k + 1) - (A k).2.1| := by
      rw [abs_mul, abs_mul, abs_of_pos hh]
      have := mul_le_mul_of_nonneg_right hp (abs_nonneg (X (k + 1) - (A k).2.1))
      nlinarith
    have h2 : |g / 2 * (A k).2.2 ^ 2| ≤ g / 2 * u ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hpsq (by positivity)
    simp only [Φ, gapPacePot, hk, ↓reduceIte]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hstep : ∀ k,
      (1 - g) * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then ((A (k + 1)).2.2 - (A k).2.2) ^ 2 else 0)
        - 2 * (Φ (k + 1) - Φ k)
      ≤ h ^ 2 * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 2 * h * u * (u + δ)
        + 2 * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
          then h * u * |X (k + 1) - (A k).2.1| + g / 2 * u ^ 2 else 0)
        + 2 * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ δ < |X (k + 2) - X (k + 1) - 1|
          then h * u * (|X (k + 1) - (A k).2.1| + |X (k + 2) - (A (k + 1)).2.1|)
            + g * u ^ 2 else 0) := by
    intro k
    have hinv := hr.inv hu k
    have hinv1 := hr.inv hu (k + 1)
    by_cases hk : (A k).1 = some (k, (A k).2.1)
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · by_cases hdr : |X (k + 2) - X (k + 1) - 1| ≤ δ
        · -- Played -> Played with drift ≤ δ (projection inequality)
          have hp : |(A k).2.2| ≤ u := (hinv k (A k).2.1 hk).2.2.1
          have hq : |(A (k + 1)).2.2| ≤ u := (hinv1 (k + 1) (A (k + 1)).2.1 hk1).2.2.1
          have hst : A (k + 1) = (some (k + 1, (playStep h g u (target (k + 1)) (A k).2).1),
              playStep h g u (target (k + 1)) (A k).2) := by
            have hA := hr.succ k
            rw [hA] at hk1 ⊢
            unfold gapStep gapCand at hk1 ⊢
            rw [hk] at hk1 ⊢
            simp only [↓reduceIte] at hk1 ⊢
            split_ifs at hk1 ⊢
            · rfl
            · exfalso
              rw [hk] at hk1
              simp at hk1
          have hpos1 : (A (k + 1)).2.1 = (playStep h g u (target (k + 1)) (A k).2).1 := by
            rw [hst]
          have hpace1 : (A (k + 1)).2.2 = (playStep h g u (target (k + 1)) (A k).2).2 := by
            rw [hst]
          set p := (A k).2.2 with hp_def
          set q := (A (k + 1)).2.2 with hq_def
          set e := X (k + 1) - (A k).2.1 with he_def
          set ξ := target (k + 1) - X (k + 1) with hξ_def
          set d := X (k + 2) - X (k + 1) - 1 with hd_def
          have hqeq : q = clampPace u (p + (h * (e + ξ) - g * p)) := by
            rw [hpace1]
            unfold playStep
            dsimp only [p, e, ξ]
            congr 1
            ring
          have heeq : X (k + 2) - (A (k + 1)).2.1 = e + d - q := by
            rw [hpos1, hpace1]
            unfold playStep
            ring
          have hproj : (q - p) ^ 2 ≤ (q - p) * (h * (e + ξ) - g * p) := by
            obtain ⟨hp1, hp2⟩ := abs_le.1 hp
            rw [hqeq]
            simp only [clampPace, max_def, min_def]
            split_ifs <;> nlinarith
          have hqd : q * q - q * d ≤ u * (u + δ) := by
            have h1 : |q * (q - d)| ≤ u * (u + δ) := by
              rw [abs_mul]
              exact mul_le_mul hq ((abs_sub q d).trans (add_le_add hq hdr)) (abs_nonneg _) hu
            linarith only [(le_abs_self (q * (q - d))).trans h1]
          have hhqd : h * (q * q - q * d) ≤ h * (u * (u + δ)) :=
            mul_le_mul_of_nonneg_left hqd hh.le
          have hΦk : Φ k = h * (p * e) - g / 2 * p ^ 2 := by
            simp only [Φ, gapPacePot, hk, ↓reduceIte]; rfl
          have hΦk1 : Φ (k + 1) = h * (q * (e + d - q)) - g / 2 * q ^ 2 := by
            simp only [Φ, gapPacePot, hk1, ↓reduceIte, heeq]; rfl
          simp only [hk, hk1, hdr, ne_eq, not_true_eq_false, and_false, not_lt.2 hdr, and_self,
            ↓reduceIte, mul_zero, add_zero]
          rw [hΦk, hΦk1]
          nlinarith only [hproj, hhqd, sq_nonneg (q - p - h * ξ)]
        · -- Played -> Played with drift > δ
          have hgt : δ < |X (k + 2) - X (k + 1) - 1| := not_le.1 hdr
          have h1 := (abs_le.1 (hΦ_abs k hk)).2
          have h2 := (abs_le.1 (hΦ_abs (k + 1) hk1)).1
          simp only [hk, hk1, hdr, hgt, ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte,
            mul_zero, zero_add, add_zero]
          have hnn : 0 ≤ 2 * h * u * (u + δ) := by positivity
          linarith only [h1, h2, hnn]
      · -- Played -> Muted (stop)
        have hΦk1 : Φ (k + 1) = 0 := by simp only [Φ, gapPacePot, hk1, ↓reduceIte]
        have h1 := (abs_le.1 (hΦ_abs k hk)).2
        simp only [hk, hk1, ne_eq, not_false_eq_true, and_false, false_and, and_self, ↓reduceIte,
          mul_zero, zero_add, add_zero]
        rw [hΦk1]
        have hnn : 0 ≤ 2 * h * u * (u + δ) := by positivity
        linarith only [h1, hnn]
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · -- Muted -> Played (resume: pace is 0, so Φ (k + 1) = 0!)
        have hp0 : (A (k + 1)).2.2 = 0 := gapRun_resume_pace_zero hr hu hk hk1
        have hΦk : Φ k = 0 := by simp only [Φ, gapPacePot, hk, ↓reduceIte]
        have hΦk1 : Φ (k + 1) = 0 := by simp only [Φ, gapPacePot, hk1, ↓reduceIte, hp0]; ring
        simp only [hk, hk1, false_and, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hΦk, hΦk1]
        have hnn : 0 ≤ 2 * h * u * (u + δ) := by positivity
        linarith only [hnn]
      · -- Muted -> Muted
        have hΦk : Φ k = 0 := by simp only [Φ, gapPacePot, hk, ↓reduceIte]
        have hΦk1 : Φ (k + 1) = 0 := by simp only [Φ, gapPacePot, hk1, ↓reduceIte]
        simp only [hk, hk1, false_and, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hΦk, hΦk1]
        have hnn : 0 ≤ 2 * h * u * (u + δ) := by positivity
        linarith only [hnn]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hstep k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub Φ N] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_comm (N : ℝ) (2 * h * u * (u + δ))] at hsum
  simp only [← Finset.mul_sum] at hsum
  linarith only [hsum]

open Classical in
/-- The sharp thresholded L² Lyapunov potential of a `GapRun` after sample `k`, zero when muted. -/
def gapL2LyapSharp (g h u : ℝ) (X : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  if (A k).1 = some (k, (A k).2.1)
  then clampedL2LyapSharp g h u (X (k + 1) - (A k).2.1) (A k).2.2
  else 0

private theorem gapRun_played_succ {g h u : ℝ} {guard : ℕ → ℝ → Bool} {target : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u guard target A) {k : ℕ}
    (hk : (A k).1 = some (k, (A k).2.1)) (hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)) :
    (A (k + 1)).2.1 = (playStep h g u (target (k + 1)) (A k).2).1
      ∧ (A (k + 1)).2.2 = (playStep h g u (target (k + 1)) (A k).2).2 := by
  have hst : A (k + 1) = (some (k + 1, (playStep h g u (target (k + 1)) (A k).2).1),
      playStep h g u (target (k + 1)) (A k).2) := by
    have hA := hr.succ k
    rw [hA] at hk1 ⊢
    unfold gapStep gapCand at hk1 ⊢
    rw [hk] at hk1 ⊢
    simp only [↓reduceIte] at hk1 ⊢
    split_ifs at hk1 ⊢
    · rfl
    · exfalso
      rw [hk] at hk1
      simp at hk1
  exact ⟨by rw [hst], by rw [hst]⟩

open Classical in
/-- **Sharp indicator-gated L² error sum of a `GapRun`** (`GapRun.sum_sq_err_le_sharp`).
Replaces the per-sample `clampedL2Const * N` blowup in `GapRun.sum_sq_err_le` with
`64 * (δ / g)² * N` plus `clampedL2ConstSharp * clampedCount`, charging the `O((u² + δ²) / g²)`
clamping constant **only** on samples where the pace clamp actually saturates
(`u < |(1 - g) p + h (target - x)|`). On unclamped runs with `ξ = 0` and `δ = 0`, the per-sample
floor is identically zero. -/
theorem GapRun.sum_sq_err_le_sharp (hr : GapRun h g u guard target A) (hg0 : 0 < g)
    (hg16 : g ≤ 1 / 16) (hh : 0 < h) (hrel : h * (2 - g) = g ^ 2) (hu : 0 < u) (hδ0 : 0 ≤ δ)
    (hδu : 8 * δ ≤ u) (X : ℕ → ℝ) (N : ℕ) :
    (3 / 5) * ∑ k ∈ Finset.range N,
        (if (A k).1 = some (k, (A k).2.1) then (X (k + 1) - (A k).2.1) ^ 2 else 0)
      ≤ gapL2LyapSharp g h u X A 0
        + (5 / 2) * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 64 * (δ / g) ^ 2 * (N : ℝ)
        + clampedL2ConstSharp g h u δ
          * (((Finset.range N).filter fun k =>
              (A k).1 = some (k, (A k).2.1)
                ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
                ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|).card : ℝ)
        + ∑ k ∈ Finset.range N,
            (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + (3 / 5) * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
              then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ δ < |X (k + 2) - X (k + 1) - 1|
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
                + (3 / 5) * (X (k + 1) - (A k).2.1) ^ 2
              else 0) := by
  have hD0 : 0 ≤ 64 * (δ / g) ^ 2 := by positivity
  set V := gapL2LyapSharp g h u X A with hV
  have hVnn : ∀ k, 0 ≤ V k := fun k => by
    unfold V gapL2LyapSharp
    split_ifs
    · exact clampedL2LyapSharp_nonneg hg0 hh hu _ _
    · exact le_rfl
  have hstep : ∀ k,
      (3 / 5) * (if (A k).1 = some (k, (A k).2.1) then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + (V (k + 1) - V k)
      ≤ (5 / 2) * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 64 * (δ / g) ^ 2
        + (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
            ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|
          then clampedL2ConstSharp g h u δ else 0)
        + (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
          then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + (3 / 5) * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
          then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ δ < |X (k + 2) - X (k + 1) - 1|
          then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
            + (3 / 5) * (X (k + 1) - (A k).2.1) ^ 2
          else 0) := by
    intro k
    have hinv := hr.inv hu.le k
    by_cases hk : (A k).1 = some (k, (A k).2.1)
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · by_cases hdr : |X (k + 2) - X (k + 1) - 1| ≤ δ
        · have hhp : |(A k).2.2| ≤ u := (hinv k (A k).2.1 hk).2.2.1
          obtain ⟨hpos1, hpace1⟩ := gapRun_played_succ hr hk hk1
          have hraw_eq : (1 - g) * (A k).2.2 + h * ((X (k + 1) - (A k).2.1)
                + (target (k + 1) - X (k + 1)))
              = (1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1) := by ring
          have hqeq : (A (k + 1)).2.2 = clampPace u ((1 - g) * (A k).2.2
              + h * ((X (k + 1) - (A k).2.1) + (target (k + 1) - X (k + 1)))) := by
            rw [hpace1]; unfold playStep; dsimp only; congr 1; ring
          have heeq : X (k + 2) - (A (k + 1)).2.1
              = (X (k + 1) - (A k).2.1) + (X (k + 2) - X (k + 1) - 1) - (A (k + 1)).2.2 := by
            rw [hpos1, hpace1]; unfold playStep; ring
          have hlyap := clampedL2Lyap_step_sharp hg0 hg16 hh hrel hu hδ0 hδu hhp hdr
            (e := X (k + 1) - (A k).2.1) (ξ := target (k + 1) - X (k + 1))
          dsimp only at hlyap
          have hrough_nn : 0 ≤ if |(1 - g) * (A k).2.2 + h * ((X (k + 1) - (A k).2.1)
                + (target (k + 1) - X (k + 1)))| ≤ u
              then ((clampPace u ((1 - g) * (A k).2.2 + h * ((X (k + 1) - (A k).2.1)
                + (target (k + 1) - X (k + 1)))) - (A k).2.2) / h) ^ 2 else 0 := by
            split_ifs; exact sq_nonneg _; exact le_rfl
          have hd_sq : ((X (k + 2) - X (k + 1) - 1) / g) ^ 2 ≤ (δ / g) ^ 2 := by
            rw [div_pow, div_pow, ← sq_abs (X (k + 2) - X (k + 1) - 1)]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdr 2) (sq_nonneg g)
          have hVk : V k = clampedL2LyapSharp g h u (X (k + 1) - (A k).2.1) (A k).2.2 := by
            simp only [V, gapL2LyapSharp, hk, ↓reduceIte]
          have hVk1 : V (k + 1) = clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1)
              (A (k + 1)).2.2 := by
            simp only [V, gapL2LyapSharp, hk1, ↓reduceIte]
          rw [hVk, hVk1, heeq, hqeq]
          rw [hraw_eq] at hlyap hrough_nn ⊢
          simp only [hk, hk1, hdr, ne_eq, not_true_eq_false, false_and, and_false, not_lt.2 hdr,
            and_self, true_and, ↓reduceIte, add_zero, mul_zero]
          linarith only [hlyap, hrough_nn, hd_sq]
        · have hgt : δ < |X (k + 2) - X (k + 1) - 1| := not_le.1 hdr
          have hVk1 : V (k + 1) = clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1)
              (A (k + 1)).2.2 := by
            simp only [V, gapL2LyapSharp, hk1, ↓reduceIte]
          simp only [hk, hk1, hdr, hgt, ne_eq, not_true_eq_false, false_and, and_false, and_self,
            ↓reduceIte, mul_zero, zero_add, add_zero]
          rw [hVk1]
          linarith only [hVnn k, hD0]
      · have hVk1 : V (k + 1) = 0 := by simp only [V, gapL2LyapSharp, hk1, ↓reduceIte]
        simp only [hk, hk1, ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true,
          and_self, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hVk1]
        linarith only [hVnn k, hD0]
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · have hp0 : (A (k + 1)).2.2 = 0 := gapRun_resume_pace_zero hr hu.le hk hk1
        have hVk : V k = 0 := by simp only [V, gapL2LyapSharp, hk, ↓reduceIte]
        have hVk1 : V (k + 1) = clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 := by
          simp only [V, gapL2LyapSharp, hk1, ↓reduceIte, hp0]
        simp only [hk, hk1, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte, mul_zero,
          zero_add, add_zero]
        rw [hVk, hVk1]
        linarith only [hD0]
      · have hVk : V k = 0 := by simp only [V, gapL2LyapSharp, hk, ↓reduceIte]
        have hVk1 : V (k + 1) = 0 := by simp only [V, gapL2LyapSharp, hk1, ↓reduceIte]
        simp only [hk, hk1, false_and, and_false, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hVk, hVk1]
        linarith only [hD0]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hstep k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub V N] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hcl : ∑ k ∈ Finset.range N,
        (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
            ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|
          then clampedL2ConstSharp g h u δ else 0)
      = clampedL2ConstSharp g h u δ
        * (((Finset.range N).filter fun k =>
            (A k).1 = some (k, (A k).2.1)
              ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcl] at hsum
  linarith [hVnn N]

open Classical in
/-- **Sharp indicator-gated LQR pace-change sum of a `GapRun`**
(`GapRun.sum_sq_paceChange_le_sharp`).
Replaces the per-sample `2 h u (u + δ) N` floor in `GapRun.sum_sq_paceChange_le` with
`(5 / 2) h² Σ ξ² + 64 (h / g)² δ² N` plus `(4 u² + h² * clampedL2ConstSharp) * clampedCount`
and initial/resume/jump boundary terms scaled by `h²`. On unclamped runs with `ξ = 0` and `δ = 0`,
the per-sample floor is identically zero, and stops contribute zero. -/
theorem GapRun.sum_sq_paceChange_le_sharp (hr : GapRun h g u guard target A) (hg0 : 0 < g)
    (hg16 : g ≤ 1 / 16) (hh : 0 < h) (hrel : h * (2 - g) = g ^ 2) (hu : 0 < u) (hδ0 : 0 ≤ δ)
    (hδu : 8 * δ ≤ u) (X : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then ((A (k + 1)).2.2 - (A k).2.2) ^ 2 else 0)
      ≤ h ^ 2 * gapL2LyapSharp g h u X A 0
        + (5 / 2) * h ^ 2 * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 64 * (h / g) ^ 2 * δ ^ 2 * (N : ℝ)
        + (4 * u ^ 2 + h ^ 2 * clampedL2ConstSharp g h u δ)
          * (((Finset.range N).filter fun k =>
              (A k).1 = some (k, (A k).2.1)
                ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
                ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|).card : ℝ)
        + h ^ 2 * ∑ k ∈ Finset.range N,
            (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + h ^ 2 * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ δ < |X (k + 2) - X (k + 1) - 1|
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
              else 0) := by
  have hD0 : 0 ≤ 64 * (h / g) ^ 2 * δ ^ 2 := by positivity
  set V := fun k => h ^ 2 * gapL2LyapSharp g h u X A k with hV
  have hVnn : ∀ k, 0 ≤ V k := fun k => by
    dsimp only [V]
    unfold gapL2LyapSharp
    split_ifs
    · exact mul_nonneg (sq_nonneg h) (clampedL2LyapSharp_nonneg hg0 hh hu _ _)
    · rw [mul_zero]
  have hstep : ∀ k,
      (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then ((A (k + 1)).2.2 - (A k).2.2) ^ 2 else 0)
        + (V (k + 1) - V k)
      ≤ (5 / 2) * h ^ 2 * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
          then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 64 * (h / g) ^ 2 * δ ^ 2
        + (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
            ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|
          then 4 * u ^ 2 + h ^ 2 * clampedL2ConstSharp g h u δ else 0)
        + h ^ 2 * (if (A k).1 ≠ some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
          then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + h ^ 2 * (if (A k).1 = some (k, (A k).2.1)
            ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ δ < |X (k + 2) - X (k + 1) - 1|
          then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
          else 0) := by
    intro k
    have hinv := hr.inv hu.le k
    have hinv1 := hr.inv hu.le (k + 1)
    by_cases hk : (A k).1 = some (k, (A k).2.1)
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · by_cases hdr : |X (k + 2) - X (k + 1) - 1| ≤ δ
        · have hhp : |(A k).2.2| ≤ u := (hinv k (A k).2.1 hk).2.2.1
          have hhq : |(A (k + 1)).2.2| ≤ u := (hinv1 (k + 1) (A (k + 1)).2.1 hk1).2.2.1
          obtain ⟨hpos1, hpace1⟩ := gapRun_played_succ hr hk hk1
          set raw := (1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1) with hraw_def
          have hraw_eq : (1 - g) * (A k).2.2 + h * ((X (k + 1) - (A k).2.1)
                + (target (k + 1) - X (k + 1))) = raw := by rw [hraw_def]; ring
          have hqeq : (A (k + 1)).2.2 = clampPace u raw := by
            rw [hpace1, hraw_def]; unfold playStep; dsimp only; congr 1; ring
          have heeq : X (k + 2) - (A (k + 1)).2.1
              = (X (k + 1) - (A k).2.1) + (X (k + 2) - X (k + 1) - 1) - (A (k + 1)).2.2 := by
            rw [hpos1, hpace1]; unfold playStep; ring
          have hlyap := clampedL2Lyap_step_sharp hg0 hg16 hh hrel hu hδ0 hδu hhp hdr
            (e := X (k + 1) - (A k).2.1) (ξ := target (k + 1) - X (k + 1))
          dsimp only at hlyap
          rw [hraw_eq, ← hqeq] at hlyap
          have hscaled := mul_le_mul_of_nonneg_left hlyap (sq_nonneg h)
          have hVk : V k = h ^ 2 * clampedL2LyapSharp g h u (X (k + 1) - (A k).2.1) (A k).2.2 := by
            simp only [V, gapL2LyapSharp, hk, ↓reduceIte]
          have hVk1 : V (k + 1) = h ^ 2 * clampedL2LyapSharp g h u
              (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2 := by
            simp only [V, gapL2LyapSharp, hk1, ↓reduceIte]
          have hd_sq : h ^ 2 * (64 * ((X (k + 2) - X (k + 1) - 1) / g) ^ 2)
              ≤ 64 * (h / g) ^ 2 * δ ^ 2 := by
            have hrw : h ^ 2 * (64 * ((X (k + 2) - X (k + 1) - 1) / g) ^ 2)
                = 64 * (h / g) ^ 2 * (X (k + 2) - X (k + 1) - 1) ^ 2 := by ring
            rw [hrw, ← sq_abs (X (k + 2) - X (k + 1) - 1)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdr 2) (by positivity)
          have he_nn : 0 ≤ h ^ 2 * ((3 / 5) * (X (k + 1) - (A k).2.1) ^ 2) := by positivity
          rw [hVk, hVk1, heeq]
          simp only [hk, hk1, hdr, ne_eq, not_true_eq_false, false_and, and_false, not_lt.2 hdr,
            and_self, true_and, ↓reduceIte, add_zero, mul_zero]
          rcases le_or_gt |raw| u with hle | hgt
          · rw [ite_eq_left hle, ite_eq_right (not_lt.2 hle)] at hscaled
            rw [ite_eq_right (not_lt.2 hle)]
            have hdiv : h ^ 2 * (((A (k + 1)).2.2 - (A k).2.2) / h) ^ 2
                = ((A (k + 1)).2.2 - (A k).2.2) ^ 2 := by field_simp [hh.ne']
            nlinarith only [hscaled, hdiv, hd_sq, he_nn]
          · rw [ite_eq_right (not_le.2 hgt), ite_eq_left hgt] at hscaled
            rw [ite_eq_left hgt]
            have hdiff_abs : |(A (k + 1)).2.2 - (A k).2.2| ≤ 2 * u := by
              have := abs_sub (A (k + 1)).2.2 (A k).2.2; linarith
            have hdiff_sq : ((A (k + 1)).2.2 - (A k).2.2) ^ 2 ≤ 4 * u ^ 2 := by
              rw [← sq_abs ((A (k + 1)).2.2 - (A k).2.2)]
              have := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
              nlinarith only [this]
            nlinarith only [hscaled, hdiff_sq, hd_sq, he_nn]
        · have hgt : δ < |X (k + 2) - X (k + 1) - 1| := not_le.1 hdr
          have hVk1 : V (k + 1) = h ^ 2 * clampedL2LyapSharp g h u
              (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2 := by
            simp only [V, gapL2LyapSharp, hk1, ↓reduceIte]
          simp only [hk, hk1, hdr, hgt, ne_eq, not_true_eq_false, false_and, and_false, and_self,
            ↓reduceIte, mul_zero, zero_add, add_zero]
          rw [hVk1]
          linarith only [hVnn k, hD0]
      · have hVk1 : V (k + 1) = 0 := by simp only [V, gapL2LyapSharp, hk1, ↓reduceIte, mul_zero]
        simp only [hk, hk1, ne_eq, not_true_eq_false, false_and, and_false, and_self,
          ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hVk1]
        linarith only [hVnn k, hD0]
    · by_cases hk1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      · have hp0 : (A (k + 1)).2.2 = 0 := gapRun_resume_pace_zero hr hu.le hk hk1
        have hVk : V k = 0 := by simp only [V, gapL2LyapSharp, hk, ↓reduceIte, mul_zero]
        have hVk1 : V (k + 1) = h ^ 2 * clampedL2LyapSharp g h u
            (X (k + 2) - (A (k + 1)).2.1) 0 := by
          simp only [V, gapL2LyapSharp, hk1, ↓reduceIte, hp0]
        simp only [hk, hk1, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte, mul_zero,
          zero_add, add_zero]
        rw [hVk, hVk1]
        linarith only [hD0]
      · have hVk : V k = 0 := by simp only [V, gapL2LyapSharp, hk, ↓reduceIte, mul_zero]
        have hVk1 : V (k + 1) = 0 := by simp only [V, gapL2LyapSharp, hk1, ↓reduceIte, mul_zero]
        simp only [hk, hk1, false_and, and_false, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [hVk, hVk1]
        linarith only [hD0]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hstep k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub V N] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hcl : ∑ k ∈ Finset.range N,
        (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
            ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
            ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|
          then 4 * u ^ 2 + h ^ 2 * clampedL2ConstSharp g h u δ else 0)
      = (4 * u ^ 2 + h ^ 2 * clampedL2ConstSharp g h u δ)
        * (((Finset.range N).filter fun k =>
            (A k).1 = some (k, (A k).2.1)
              ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcl] at hsum
  dsimp only [V] at hsum
  linarith [hVnn N]

end GapRunL2

/-! ## Section 3: Tightened `gapPotential` step using `barrierRad_step_any` -/

section TightPotential

variable {g h u δ E Δ ρ : ℝ}

/-- Played sample after a played one, with an **arbitrary** target error: `gapPotential` rises by
at most `(u + δ) + (u + δ)² / (2 h Δ) + min (h Δ / 2) (u - δ)` plus the reference drift excess,
instead of jumping to `potentialAtAge`. -/
private theorem accepted_after_accepted_any (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    {X1 X2 x p target : ℝ} (hp : |p| ≤ u) :
    max 0 (barrierRad h δ Δ (X2 - (playStep h g u target (x, p)).1)
        (playStep h g u target (x, p)).2 - ρ)
      ≤ max 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
        + max 0 (|X2 - X1 - 1| - δ)
        + ((u + δ) + (u + δ) ^ 2 / (2 * (h * Δ)) + min (h * Δ / 2) (u - δ)) := by
  set d := X2 - X1 - 1 with hd
  set d₀ := max (-δ) (min δ d) with hd₀
  have hd₀' : |d₀| ≤ δ := by
    rw [hd₀]; exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hs : |d - d₀| ≤ max 0 (|d| - δ) := by
    rcases le_total d δ with h1 | h1
    · rcases le_total (-δ) d with h2 | h2
      · rw [hd₀, min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact le_max_left _ _
      · rw [hd₀, min_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        exact le_trans (by linarith) (le_max_right _ _)
    · rw [hd₀, min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      exact le_max_right _ _
  set v := p + (h * (target - x) - g * p) with hv
  have hps : playStep h g u target (x, p) = (x + 1 + clampPace u v, clampPace u v) := rfl
  rw [hps]
  dsimp only
  have e1 : X2 - (x + 1 + clampPace u v) = ((X1 - x) + d₀ - clampPace u v) + (d - d₀) := by
    rw [hd]; ring
  rw [e1]
  have h1 := barrierRad_shift (h := h) (δ := δ) (Δ := Δ)
    ((X1 - x) + d₀ - clampPace u v) (clampPace u v) (d - d₀)
  have h2 := barrierRad_step_any (e := X1 - x) hh hδ hδu hΔ p v hd₀'
  have hG0 : 0 ≤ (u + δ) + (u + δ) ^ 2 / (2 * (h * Δ)) + min (h * Δ / 2) (u - δ) := by
    have : 0 ≤ u := hδ.trans hδu
    have : 0 ≤ min (h * Δ / 2) (u - δ) := le_min (by positivity) (sub_nonneg.2 hδu)
    positivity
  have h3 := le_max_left 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
  have h4 := le_max_right 0 (max 0 (barrierRad h δ Δ (X1 - x) p - ρ) - min (h * Δ / 2) (u - δ))
  have h5 := le_max_right 0 (barrierRad h δ Δ (X1 - x) p - ρ)
  have h6 := le_max_left 0 (|d| - δ)
  have _ := hp
  exact max_le (by linarith) (by linarith)

/-- Played sample after a muted one (resume), with an **arbitrary** target error: `gapPotential`
rises by at most `max 0 (|target - X1| - E)` plus the reference drift excess. -/
private theorem accepted_after_muted_any (hδ : 0 ≤ δ) (hδu : δ ≤ u)
    (hρr : E + 1 + δ + δ ^ 2 / (2 * (h * Δ)) ≤ ρ) {X1 X2 x target : ℝ} (hx : 0 ≤ x) :
    max 0 (barrierRad h δ Δ (X2 - max (x + 1 + u) (max 0 target)) 0 - ρ)
      ≤ max 0 (max 0 (x - X1 + δ ^ 2 / (2 * (h * Δ)) + 2 * u - ρ) - min (h * Δ / 2) (u - δ))
        + max 0 (|X2 - X1 - 1| - δ) + max 0 (|target - X1| - E) := by
  rw [barrierRad_rest hδ]
  have hs1 : 1 - δ - max 0 (|X2 - X1 - 1| - δ) ≤ X2 - X1 := by
    have := (abs_le.1 (le_refl |X2 - X1 - 1|)).1; linarith [le_max_right 0 (|X2 - X1 - 1| - δ)]
  have hs2 : X2 - X1 ≤ 1 + δ + max 0 (|X2 - X1 - 1| - δ) := by
    have := (abs_le.1 (le_refl |X2 - X1 - 1|)).2; linarith [le_max_right 0 (|X2 - X1 - 1| - δ)]
  have ht1 : -(E + max 0 (|target - X1| - E)) ≤ target - X1 := by
    have := (abs_le.1 (le_refl |target - X1|)).1; linarith [le_max_right 0 (|target - X1| - E)]
  have ht2 : target - X1 ≤ E + max 0 (|target - X1| - E) := by
    have := (abs_le.1 (le_refl |target - X1|)).2; linarith [le_max_right 0 (|target - X1| - E)]
  have hu : 0 ≤ u := hδ.trans hδu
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
  have h8 := le_max_left 0 (|target - X1| - E)
  refine max_le (by linarith) ?_
  rcases le_total 0 (X2 - max (x + 1 + u) (max 0 target)) with hpos | hneg
  · rw [abs_of_nonneg hpos]; linarith
  · rw [abs_of_nonpos hneg]
    rcases le_total target (x + 1 + u) with hc | hc
    · rw [max_eq_left hc] at hz2; linarith
    · rw [max_eq_right hc] at hz2; linarith

/-- Constant step-growth charge on a played-after-played far-target step (`farStepCharge`):
`(u + δ) + (u + δ)² / (2 h Δ) + min (h Δ / 2) (u - δ)`. -/
def farStepCharge (h u δ Δ : ℝ) : ℝ :=
  (u + δ) + (u + δ) ^ 2 / (2 * (h * Δ)) + min (h * Δ / 2) (u - δ)

open Classical in
/-- **Tightened one-step potential bound** (`gapPotential_step_tight`): replaces the coarse
`gapPotential (k + 1)` charge on played-after-played far-target steps with `farStepCharge`,
and on resumes with `max 0 (|target - X (k + 1)| - E)`. Only the very first played sample
(`a.1 = none`) charges `gapPotential (k + 1)`. -/
theorem gapPotential_step_tight (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hρ : barrierRadius g h u δ E Δ ≤ ρ) (hρr : E + 1 + δ + δ ^ 2 / (2 * (h * Δ)) ≤ ρ)
    (hmild : min (h * Δ / 2) (u - δ) + 2 * u + δ ^ 2 / (2 * (h * Δ)) ≤ 1 - δ) (X : ℕ → ℝ)
    (guard : ℝ → Bool) (target : ℝ) (k : ℕ) {a : Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hinv : GapInv u k a) :
    gapPotential h u δ Δ ρ X (k + 1) (gapStep h g u guard target (k + 1) a)
      ≤ max 0 (gapPotential h u δ Δ ρ X k a - min (h * Δ / 2) (u - δ))
        + (max 0 (|X (k + 2) - X (k + 1) - 1| - δ)
          + (if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
              ∧ a.1 = none
            then gapPotential h u δ Δ ρ X (k + 1) (gapStep h g u guard target (k + 1) a) else 0)
          + (if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
              ∧ (∃ x', a.1 = some (k, x')) ∧ E < |target - X (k + 1)|
            then farStepCharge h u δ Δ else 0)
          + (if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
              ∧ (∃ k' x', a.1 = some (k', x') ∧ k' ≠ k) ∧ E < |target - X (k + 1)|
            then max 0 (|target - X (k + 1)| - E) else 0)) := by
  have hu : 0 ≤ u := hδ.trans hδu
  have hF0 : 0 ≤ farStepCharge h u δ Δ := by
    unfold farStepCharge
    have : 0 ≤ min (h * Δ / 2) (u - δ) := le_min (by positivity) (sub_nonneg.2 hδu)
    positivity
  have h1st := le_max_left 0 (gapPotential h u δ Δ ρ X k a - min (h * Δ / 2) (u - δ))
  have h2nd := le_max_left 0 (|X (k + 2) - X (k + 1) - 1| - δ)
  have h3_nn : 0 ≤ if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
      ∧ a.1 = none
    then gapPotential h u δ Δ ρ X (k + 1) (gapStep h g u guard target (k + 1) a) else 0 := by
    split_ifs; exact gapPotential_nonneg X _ _; exact le_rfl
  have h4_nn : 0 ≤ if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
      ∧ (∃ x', a.1 = some (k, x')) ∧ E < |target - X (k + 1)|
    then farStepCharge h u δ Δ else 0 := by split_ifs; exact hF0; exact le_rfl
  have h5_nn : 0 ≤ if (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
      ∧ (∃ k' x', a.1 = some (k', x') ∧ k' ≠ k) ∧ E < |target - X (k + 1)|
    then max 0 (|target - X (k + 1)| - E) else 0 := by
    split_ifs; exact le_max_left _ _; exact le_rfl
  by_cases hnone : (∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x)) ∧ a.1 = none
  · rw [ite_eq_left hnone]; linarith
  by_cases hgood : ¬ ((∃ x, (gapStep h g u guard target (k + 1) a).1 = some (k + 1, x))
      ∧ (E < |target - X (k + 1)| ∨ a.1 = none))
  · have hbase := gapPotential_step hg hh hδ hδu hΔ hρ hρr hmild X guard target k hinv
    rw [ite_eq_right hgood, add_zero] at hbase
    linarith
  push Not at hgood
  obtain ⟨⟨x, hx⟩, hfar | ha_none⟩ := hgood
  · obtain ⟨last, pos, pace⟩ := a
    cases last with
    | none => exact absurd ⟨⟨x, hx⟩, rfl⟩ hnone
    | some kx =>
      obtain ⟨k', x'⟩ := kx
      obtain ⟨hk', hpos, hpace, hx0⟩ := hinv k' x' rfl
      dsimp only at hpos hpace
      subst hpos
      by_cases hkk : k' = k
      · subst hkk
        have hcond : (∃ x, (gapStep h g u guard target (k' + 1)
              (some (k', pos), pos, pace)).1 = some (k' + 1, x))
            ∧ (∃ x', (some (k', pos), pos, pace).1 = some (k', x'))
            ∧ E < |target - X (k' + 1)| := ⟨⟨x, hx⟩, ⟨pos, rfl⟩, hfar⟩
        rw [ite_eq_left hcond]
        have hgd : guard (playStep h g u target (pos, pace)).1 = true := by
          unfold gapStep gapCand at hx
          simp only [↓reduceIte] at hx
          split_ifs at hx with h
          · exact h
          · simp at hx
        have hst : gapStep h g u guard target (k' + 1) (some (k', pos), pos, pace)
            = (some (k' + 1, (playStep h g u target (pos, pace)).1),
              playStep h g u target (pos, pace)) := by
          simp [gapStep, gapCand, hgd]
        rw [hst] at h3_nn h5_nn ⊢
        simp only [gapPotential, ↓reduceIte] at h3_nn ⊢
        have hany := accepted_after_accepted_any (g := g) (ρ := ρ) hh hδ hδu hΔ
          (X1 := X (k' + 1)) (X2 := X (k' + 2)) (x := pos) (target := target) hpace
        unfold farStepCharge
        linarith only [hany, h3_nn, h5_nn]
      · have hcond : (∃ x, (gapStep h g u guard target (k + 1)
              (some (k', pos), pos, pace)).1 = some (k + 1, x))
            ∧ (∃ k'' x', (some (k', pos), pos, pace).1 = some (k'', x') ∧ k'' ≠ k)
            ∧ E < |target - X (k + 1)| := ⟨⟨x, hx⟩, ⟨k', pos, rfl, hkk⟩, hfar⟩
        rw [ite_eq_left hcond]
        have hne : k + 1 ≠ k' + 1 := by omega
        have hgd : guard (max (pos + 1 + u) (max 0 target)) = true := by
          unfold gapStep gapCand at hx
          simp only [hne, ↓reduceIte] at hx
          split_ifs at hx with h
          · exact h
          · simp only [Option.some.injEq, Prod.mk.injEq] at hx
            omega
        have hst : gapStep h g u guard target (k + 1) (some (k', pos), pos, pace)
            = (some (k + 1, max (pos + 1 + u) (max 0 target)),
              (max (pos + 1 + u) (max 0 target), 0)) := by
          simp [gapStep, gapCand, hgd, Ne.symm hkk]
        rw [hst] at h3_nn h4_nn ⊢
        simp only [gapPotential, ↓reduceIte, hkk] at h3_nn ⊢
        have hany := accepted_after_muted_any hδ hδu hρr (X1 := X (k + 1)) (X2 := X (k + 2))
          (target := target) hx0
        rw [show k + 1 + 1 = k + 2 by omega] at h3_nn ⊢
        linarith only [hany, h3_nn, h4_nn]
  · exact absurd ⟨⟨x, hx⟩, ha_none⟩ hnone

open Classical in
/-- **Tightened `GapRun` outside-barrier count** (`GapRun.card_outside_le_tight`): replaces the
`potentialAtAge` charge on every far target with `farStepCharge` on played-after-played far
targets, `max 0 (|target - X| - E)` on far resumes, and at most ONE first-played-sample charge
`gapPotential (k + 1)` across the entire run. -/
theorem GapRun.card_outside_le_tight {guard : ℕ → ℝ → Bool} {target : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u guard target A)
    (hg : 0 ≤ g) (hh : 0 < h) (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (hρ : barrierRadius g h u δ E Δ ≤ ρ) (hρr : E + 1 + δ + δ ^ 2 / (2 * (h * Δ)) ≤ ρ)
    (hmild : min (h * Δ / 2) (u - δ) + 2 * u + δ ^ 2 / (2 * (h * Δ)) ≤ 1 - δ)
    (X : ℕ → ℝ) (N : ℕ) :
    min (h * Δ / 2) (u - δ)
        * (((Finset.range N).filter fun k =>
          min (h * Δ / 2) (u - δ) ≤ gapPotential h u δ Δ ρ X k (A k)).card : ℝ)
      + gapPotential h u δ Δ ρ X N (A N)
      ≤ gapPotential h u δ Δ ρ X 0 (A 0)
        + ∑ k ∈ Finset.range N, max 0 (|X (k + 2) - X (k + 1) - 1| - δ)
        + ∑ k ∈ Finset.range N,
            (if (∃ x, (A (k + 1)).1 = some (k + 1, x)) ∧ (A k).1 = none
              then gapPotential h u δ Δ ρ X (k + 1) (A (k + 1)) else 0)
        + farStepCharge h u δ Δ
          * (((Finset.range N).filter fun k => E < |target (k + 1) - X (k + 1)|).card : ℝ)
        + ∑ k ∈ Finset.range N,
            (if (∃ x, (A (k + 1)).1 = some (k + 1, x))
                ∧ (∃ k' x', (A k).1 = some (k', x') ∧ k' ≠ k)
                ∧ E < |target (k + 1) - X (k + 1)|
              then max 0 (|target (k + 1) - X (k + 1)| - E) else 0) := by
  have hu : 0 ≤ u := hδ.trans hδu
  have hF0 : 0 ≤ farStepCharge h u δ Δ := by
    unfold farStepCharge
    have : 0 ≤ min (h * Δ / 2) (u - δ) := le_min (by positivity) (sub_nonneg.2 hδu)
    positivity
  have hdesc := card_le_of_descent
    (Φ := fun k => gapPotential h u δ Δ ρ X k (A k))
    (c := min (h * Δ / 2) (u - δ))
    (I := fun k =>
      max 0 (|X (k + 1) - X k - 1| - δ)
        + (if (∃ x, (A k).1 = some (k, x)) ∧ (A (k - 1)).1 = none
            then gapPotential h u δ Δ ρ X k (A k) else 0)
        + (if (∃ x, (A k).1 = some (k, x)) ∧ (∃ x', (A (k - 1)).1 = some (k - 1, x'))
              ∧ E < |target k - X k|
            then farStepCharge h u δ Δ else 0)
        + (if (∃ x, (A k).1 = some (k, x)) ∧ (∃ k' x', (A (k - 1)).1 = some (k', x') ∧ k' ≠ k - 1)
              ∧ E < |target k - X k|
            then max 0 (|target k - X k| - E) else 0))
    (fun k => gapPotential_nonneg X k (A k))
    (fun k => by
      have hst := gapPotential_step_tight hg hh hδ hδu hΔ hρ hρr hmild X (guard (k + 1))
        (target (k + 1)) k (hr.inv hu k)
      rw [← hr.succ k] at hst
      simpa only [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by omega] using hst) N
  refine hdesc.trans ?_
  simp only [Nat.add_sub_cancel, Finset.sum_add_distrib]
  have hfar : ∑ k ∈ Finset.range N,
        (if (∃ x, (A (k + 1)).1 = some (k + 1, x)) ∧ (∃ x', (A k).1 = some (k, x'))
            ∧ E < |target (k + 1) - X (k + 1)|
          then farStepCharge h u δ Δ else 0)
      ≤ farStepCharge h u δ Δ
        * (((Finset.range N).filter fun k => E < |target (k + 1) - X (k + 1)|).card : ℝ) := by
    calc ∑ k ∈ Finset.range N,
          (if (∃ x, (A (k + 1)).1 = some (k + 1, x)) ∧ (∃ x', (A k).1 = some (k, x'))
              ∧ E < |target (k + 1) - X (k + 1)|
            then farStepCharge h u δ Δ else 0)
        ≤ ∑ k ∈ Finset.range N,
          (if E < |target (k + 1) - X (k + 1)| then farStepCharge h u δ Δ else 0) :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> linarith
      _ = farStepCharge h u δ Δ
          * (((Finset.range N).filter fun k => E < |target (k + 1) - X (k + 1)|).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

end TightPotential

end Unisono.Solutions.Adaptive
