/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmDeviceCalm
public import Unisono.Solutions.Regimes

/-!
# When the pace of the playout regulator is not clamped

The regulator of `Unisono.Solutions.Optimal.LqrPlayout` with gain `g = optGain c rate` computes a
pace and clamps it to a speed bound `u`. Its accuracy is that of the regulator without the clamp, as
long as the computed pace is within `u`. Here `δ` bounds the drift of the target positions per
sample, and `η` their errors. The regulator with the clamp is in
`Unisono.Solutions.Adaptive.ClampedRegulator`.

* A start within the Lyapunov radius `R₀` is never clamped when
  `√(2 / g) max R₀ (tightLyapRadius g δ η) ≤ u` (`lqrRun_rawPace_le_of_radius`).
* A start at rest with a position error of at most `e₀` is never clamped when
  `restPace g · e₀ + √(2 / g) tightLyapRadius g δ η ≤ u` (`lqrRun_rawPace_le_of_rest`). The
  regulator's response to a position error oscillates with a decaying envelope, so it is much slower
  than the Lyapunov radius of the start says: `restPace g` is about `0.37 g`, against `g`.
* **At 48 kHz, with the weights of the regimes** (`Regimes.lowLatencyWeights` and
  `Regimes.lipSyncWeights`), `g` is between `1.170 · 10⁻³` and `1.171 · 10⁻³` (`lqrGains_48k_mem`).
  For a clock tolerance of `1 / 20000` and a speed bound of `1 / 1000`, the first condition holds
  for target errors up to `12 / 25` of a sample, 10 µs, and `R₀ = 24 · 10⁻⁶` (`radius_48k`), and
  fails from `49 / 100` of a sample on (`radius_48k_lt_of_err`) and for a start that is off by one
  sample (`radius_48k_lt_of_start`). The second condition holds for a start that is off by
  `1 + δ + η` samples and target errors up to `17 / 100` of a sample (`rest_48k`).

* **A segment that a speaker plays** (`TrackedSegment`), with targets within `ξ` of positions whose
  latencies `y` change slowly and a pace that is not clamped, plays within `trackLatErr` of
  `y - 1 / rate` after a warm-up (`TrackedSegment.latency_le`), with the roughness of the regulator
  without the clamp.

A start that is off by one sample is what the algorithm has after a gap: it plays the target of the
sample, and the target that it passes to the regulator is that of the next sample, one sample on.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Solutions.Optimal.V2

section Regulator

variable {c : Weights} {rate u δ η : ℝ} {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}

/-- **A start within a Lyapunov radius is not clamped** (`lqrRun_rawPace_le_of_radius`): the pace
that the regulator computes for every sample is within the speed bound. -/
theorem lqrRun_rawPace_le_of_radius {R₀ : ℝ} (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ)
    (hξ : ∀ k, |ξ k| ≤ η)
    (hs₀ : Real.sqrt (Unisono.Model.Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2)) ≤ R₀)
    (hRu : Real.sqrt (2 / optGain c rate) * max R₀ (tightLyapRadius (optGain c rate) δ η) ≤ u)
    (k : ℕ) :
    |(lqrRun c rate u x ξ s₀ k).2 + (optGainE c rate * (x k + ξ k - (lqrRun c rate u x ξ s₀ k).1)
      - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)| ≤ u := by
  have hg0 := optGain_pos c rate
  have hg1 := optGain_lt_one c rate
  have hle : Real.sqrt (Unisono.Model.Regulation.value (optGain c rate)
      (x k - (lqrRun c rate u x ξ s₀ k).1, (lqrRun c rate u x ξ s₀ k).2))
      ≤ max R₀ (tightLyapRadius (optGain c rate) δ η) := by
    refine ((lqrRun_unclamped_warmup_contraction c rate hx hξ hs₀ hRu).1 k).trans ?_
    have h1 : (1 - optGain c rate / 2) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1
      (le_max_left 0 (R₀ - tightLyapRadius (optGain c rate) δ η))
    rcases le_total R₀ (tightLyapRadius (optGain c rate) δ η) with h3 | h3
    · rw [max_eq_left (by linarith : R₀ - tightLyapRadius (optGain c rate) δ η ≤ 0)] at h2 ⊢
      rw [max_eq_right h3]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ R₀ - tightLyapRadius (optGain c rate) δ η)] at h2 ⊢
      rw [max_eq_left h3]
      linarith
  have h := (unclamped_lyap_step hg0 hg1 (hx k) (hξ k) (le_max_right R₀ _) hRu hle).1
  have e : x k + ξ k - (lqrRun c rate u x ξ s₀ k).1
      = (x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k := by ring
  rw [e]
  exact h

/-- The response of the regulator with gain `g` to a position error `e₀` at rest. -/
private def restRun (g e₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (e₀, 0)
  | k + 1 => ((restRun g e₀ k).1 - ((restRun g e₀ k).2
      + (Unisono.Model.Regulation.gainE g * (restRun g e₀ k).1 - g * (restRun g e₀ k).2)),
    (restRun g e₀ k).2 + (Unisono.Model.Regulation.gainE g * (restRun g e₀ k).1
      - g * (restRun g e₀ k).2))

/-- **The largest pace per unit of position error at rest** (`restPace`), for the gain `g`. -/
def restPace (g : ℝ) : ℝ := 2 * g / (2 - g) * Real.exp (g / 2 - 1)

/-- The pace of the response to a position error at rest. -/
private theorem abs_restRun_le {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (e₀ : ℝ) (n : ℕ) :
    |(restRun g e₀ n).2| ≤ restPace g * |e₀| := by
  set h := Unisono.Model.Regulation.gainE g with hh
  have h2g : 0 < 2 - g := by linarith
  have hh0 : 0 ≤ h := by
    rw [hh]
    unfold Unisono.Model.Regulation.gainE
    positivity
  set E : ℕ → ℝ := fun k => (restRun g e₀ k).1 with hE
  set a : ℕ → ℝ := fun k => (restRun g e₀ k).2 with ha
  have ha1 : ∀ k, a (k + 1) = a k + (h * E k - g * a k) := fun k => rfl
  have hE1 : ∀ k, E (k + 1) = E k - a (k + 1) := fun k => rfl
  -- the pace has a recurrence with constant coefficients
  set T := 2 - g - h with hT
  have hrec : ∀ k, a (k + 2) = T * a (k + 1) - (1 - g) * a k := fun k => by
    have h1 := ha1 (k + 1)
    have h2 := ha1 k
    have h3 := hE1 k
    rw [show k + 2 = k + 1 + 1 from rfl, h1, h3, hT]
    linear_combination -h2
  -- a quadratic form that the recurrence contracts
  have hQ : ∀ k, a (k + 1) ^ 2 - T * a (k + 1) * a k + (1 - g) * a k ^ 2
      = (1 - g) ^ k * (h * e₀) ^ 2 := by
    intro k
    induction k with
    | zero =>
      have h1 := ha1 0
      have h2 : a 0 = 0 := rfl
      have h3 : E 0 = e₀ := rfl
      rw [h1, h2, h3]
      ring
    | succ k ih =>
      have e : (1 - g) ^ (k + 1) * (h * e₀) ^ 2 = (1 - g) * ((1 - g) ^ k * (h * e₀) ^ 2) := by
        rw [pow_succ]
        ring
      rw [e, ← ih, show k + 1 + 1 = k + 2 from rfl, hrec k]
      ring
  have hT4 : T * (2 - g) = 4 * (1 - g) := by
    rw [hT, hh]
    unfold Unisono.Model.Regulation.gainE
    field_simp
    ring
  have hT0 : 0 ≤ T := by
    by_contra hneg
    nlinarith
  set ρ := Real.sqrt (1 - g) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 - g := Real.sq_sqrt (by linarith)
  have hρ1 : ρ ≤ 1 - g / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hTρ : T / 2 ≤ ρ := by
    have h1 : T * (2 - g) = 4 * ρ ^ 2 := by rw [hT4, hρ2]
    have h2 : 2 * ρ ≤ 2 - g := by linarith
    by_contra hlt
    have h3 : 2 * ρ < T := by linarith [not_le.1 hlt]
    nlinarith
  have hstep : ∀ k, |a (k + 1)| ≤ ρ * |a k| + ρ ^ k * (h * |e₀|) := fun k => by
    have h1 : (a (k + 1) - T / 2 * a k) ^ 2 ≤ (ρ ^ k * (h * |e₀|)) ^ 2 := by
      have h2 : (ρ ^ k * (h * |e₀|)) ^ 2 = (1 - g) ^ k * (h * e₀) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hρ2, mul_pow, mul_pow, sq_abs]
      rw [h2, ← hQ k]
      have h3 : T ^ 2 ≤ 4 * (1 - g) := by
        have h4 : T ^ 2 = (2 * (T / 2)) ^ 2 := by ring
        have h5 := pow_le_pow_left₀ (by linarith : 0 ≤ T / 2) hTρ 2
        rw [hρ2] at h5
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (a k))]
    have h2 : |a (k + 1) - T / 2 * a k| ≤ ρ ^ k * (h * |e₀|) := by
      have h3 := sq_le_sq.1 h1
      rwa [abs_of_nonneg (by positivity : 0 ≤ ρ ^ k * (h * |e₀|))] at h3
    have h3 : |T / 2 * a k| ≤ ρ * |a k| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ T / 2)]
      exact mul_le_mul_of_nonneg_right hTρ (abs_nonneg _)
    have h4 : |a (k + 1)| ≤ |a (k + 1) - T / 2 * a k| + |T / 2 * a k| := by
      have := abs_add_le (a (k + 1) - T / 2 * a k) (T / 2 * a k)
      rwa [sub_add_cancel] at this
    linarith
  have hlin : ∀ k, |a k| ≤ k * ρ ^ (k - 1) * (h * |e₀|) := by
    intro k
    induction k with
    | zero =>
      have h2 : a 0 = 0 := rfl
      rw [h2, abs_zero, Nat.cast_zero, zero_mul, zero_mul]
    | succ k ih =>
      refine (hstep k).trans ?_
      have h1 := mul_le_mul_of_nonneg_left ih hρ0
      have h2 : ρ * ((k : ℝ) * ρ ^ (k - 1) * (h * |e₀|)) = (k : ℝ) * ρ ^ k * (h * |e₀|) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have h3 : ρ ^ k = ρ * ρ ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          rw [h3]
          ring
      rw [Nat.add_sub_cancel]
      push_cast
      rw [h2] at h1
      linarith
  -- the envelope
  have henv : (n : ℝ) * ρ ^ (n - 1) ≤ 2 / g * Real.exp (g / 2 - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_mul]
      positivity
    have h1 : ρ ≤ Real.exp (-(g / 2)) := by
      have h2 := Real.add_one_le_exp (-(g / 2))
      linarith
    have h2 : ρ ^ (n - 1) ≤ Real.exp (-(g / 2) * ((n : ℝ) - 1)) := by
      have h3 := pow_le_pow_left₀ hρ0 h1 (n - 1)
      rw [← Real.exp_natCast_mul, Nat.cast_sub hn, Nat.cast_one] at h3
      refine h3.trans_eq ?_
      congr 1
      ring
    have h3 : (n : ℝ) ≤ 2 / g * Real.exp (g / 2 * n - 1) := by
      have h4 := Real.add_one_le_exp (g / 2 * n - 1)
      rw [div_mul_eq_mul_div, le_div_iff₀ hg0]
      linarith
    calc (n : ℝ) * ρ ^ (n - 1)
        ≤ 2 / g * Real.exp (g / 2 * n - 1) * Real.exp (-(g / 2) * ((n : ℝ) - 1)) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 2 / g * Real.exp (g / 2 - 1) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  refine (hlin n).trans ((mul_le_mul_of_nonneg_right henv
    (mul_nonneg hh0 (abs_nonneg e₀))).trans_eq ?_)
  rw [hh]
  unfold restPace Unisono.Model.Regulation.gainE
  field_simp

/-- The response of the regulator at rest to drifts and target errors. -/
private def forcedRun (g : ℝ) (x ξ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 => ((forcedRun g x ξ k).1 + (x (k + 1) - x k - 1) - ((forcedRun g x ξ k).2
      + (Unisono.Model.Regulation.gainE g * ((forcedRun g x ξ k).1 + ξ k)
        - g * (forcedRun g x ξ k).2)),
    (forcedRun g x ξ k).2 + (Unisono.Model.Regulation.gainE g * ((forcedRun g x ξ k).1 + ξ k)
      - g * (forcedRun g x ξ k).2))

/-- The pace of the response to drifts and target errors. -/
private theorem abs_forcedRun_le {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ η) (k : ℕ) :
    |(forcedRun g x ξ (k + 1)).2| ≤ Real.sqrt (2 / g) * tightLyapRadius g δ η := by
  have hV : ∀ k, Real.sqrt (Unisono.Model.Regulation.value g
      ((forcedRun g x ξ k).1, (forcedRun g x ξ k).2)) ≤ tightLyapRadius g δ η := by
    intro k
    induction k with
    | zero =>
      have e : Unisono.Model.Regulation.value g
          ((forcedRun g x ξ 0).1, (forcedRun g x ξ 0).2) = 0 := by
        simp [forcedRun, Unisono.Model.Regulation.value]
      rw [e, Real.sqrt_zero]
      exact tightLyapRadius_nonneg hg0 hg1 hδ hη
    | succ k ih => exact (unclamped_lyap_step hg0 hg1 (hx k) (hξ k) le_rfl le_rfl ih).2.2.1
  exact (unclamped_lyap_step hg0 hg1 (hx k) (hξ k) le_rfl le_rfl (hV k)).1

/-- **A start at rest is not clamped** (`lqrRun_rawPace_le_of_rest`): the pace that the regulator
computes for every sample is within the speed bound, when it starts with no pace and a position
error of at most `e₀`. -/
theorem lqrRun_rawPace_le_of_rest {e₀ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ η) (hv₀ : s₀.2 = 0)
    (he₀ : |x 0 - s₀.1| ≤ e₀)
    (hu : restPace (optGain c rate) * e₀
      + Real.sqrt (2 / optGain c rate) * tightLyapRadius (optGain c rate) δ η ≤ u) (k : ℕ) :
    |(lqrRun c rate u x ξ s₀ k).2 + (optGainE c rate * (x k + ξ k - (lqrRun c rate u x ξ s₀ k).1)
      - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)| ≤ u := by
  set g := optGain c rate with hg
  have hg0 : 0 < g := optGain_pos c rate
  have hg1 : g < 1 := optGain_lt_one c rate
  set s := lqrRun c rate u x ξ s₀ with hs
  set a := restRun g (x 0 - s₀.1) with ha
  set b := forcedRun g x ξ with hb
  -- the computed pace, when the run is the sum of the two responses
  have hraw : ∀ k, x k - (s k).1 = (a k).1 + (b k).1 → (s k).2 = (a k).2 + (b k).2 →
      (s k).2 + (optGainE c rate * (x k + ξ k - (s k).1) - g * (s k).2)
        = (a (k + 1)).2 + (b (k + 1)).2 := fun k h1 h2 => by
    have e1 : (a (k + 1)).2 = (a k).2
        + (Unisono.Model.Regulation.gainE g * (a k).1 - g * (a k).2) := rfl
    have e2 : (b (k + 1)).2 = (b k).2
        + (Unisono.Model.Regulation.gainE g * ((b k).1 + ξ k) - g * (b k).2) := rfl
    have e3 : x k + ξ k - (s k).1 = (a k).1 + (b k).1 + ξ k := by linarith
    rw [e1, e2, e3, h2]
    unfold optGainE
    rw [← hg]
    ring
  have hle : ∀ k, |(a (k + 1)).2 + (b (k + 1)).2| ≤ u := fun k => by
    have hr0 : 0 ≤ restPace g := by
      unfold restPace
      have : 0 < 2 - g := by linarith
      positivity
    have h1 := (abs_restRun_le hg0 hg1 (x 0 - s₀.1) (k + 1)).trans
      (mul_le_mul_of_nonneg_left he₀ hr0)
    have h2 := abs_forcedRun_le hg0 hg1 hδ hη hx hξ k
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans hu)
  have key : ∀ k, x k - (s k).1 = (a k).1 + (b k).1 ∧ (s k).2 = (a k).2 + (b k).2 := by
    intro k
    induction k with
    | zero =>
      have e1 : s 0 = s₀ := rfl
      have e2 : a 0 = (x 0 - s₀.1, 0) := rfl
      have e3 : b 0 = (0, 0) := rfl
      rw [e1, e2, e3, hv₀]
      exact ⟨by ring, by ring⟩
    | succ k ih =>
      have h1 := hraw k ih.1 ih.2
      have hcl : clampPace u ((s k).2 + (optGainE c rate * (x k + ξ k - (s k).1) - g * (s k).2))
          = (s k).2 + (optGainE c rate * (x k + ξ k - (s k).1) - g * (s k).2) :=
        clampPace_of_abs_le (by rw [h1]; exact hle k)
      have hstep : s (k + 1) = playStep (optGainE c rate) g u (x k + ξ k) (s k) := rfl
      have e1 : (a (k + 1)).1 = (a k).1 - (a (k + 1)).2 := rfl
      have e2 : (b (k + 1)).1 = (b k).1 + (x (k + 1) - x k - 1) - (b (k + 1)).2 := rfl
      rw [hstep]
      unfold playStep
      rw [hcl, h1, e1, e2]
      exact ⟨by linarith [ih.1], rfl⟩
  rw [hraw k (key k).1 (key k).2]
  exact hle k

end Regulator

section RegimeGain

/-- A bracket of the regulator's gain, from one of its weight. -/
private theorem optGain_mem_of_weight {c : Weights} {rate g₁ g₂ : ℝ} (hr : 0 < (c.roughness : ℝ))
    (ht : 0 < timingWeight c) (hrate : 0 < rate) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) (hg₂ : g₂ < 1)
    (hlo : Unisono.Model.Regulation.weight g₁ < timingWeight c / ((c.roughness : ℝ) * rate ^ 4))
    (hhi : timingWeight c / ((c.roughness : ℝ) * rate ^ 4) < Unisono.Model.Regulation.weight g₂) :
    g₁ < optGain c rate ∧ optGain c rate < g₂ := by
  have hw := weight_optGain hr ht hrate
  have h0 := optGain_pos c rate
  have h1 := optGain_lt_one c rate
  constructor
  · by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · linarith [Unisono.Model.Regulation.weight_strictMono h0 hlt (by linarith : g₁ < 1)]
    · rw [heq] at hw
      linarith
  · by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · linarith [Unisono.Model.Regulation.weight_strictMono (by linarith : 0 < g₂) hlt h1]
    · rw [← heq] at hw
      linarith

variable {c : Weights} (hc : c = Regimes.lowLatencyWeights ∨ c = Regimes.lipSyncWeights)
include hc

/-- **The gains of the regulator at 48 kHz** (`lqrGains_48k_mem`), for the weights of both profiles:
`g` is between `1.170 · 10⁻³` and `1.171 · 10⁻³`, and the gain of the position error between
`6.84 · 10⁻⁷` and `6.87 · 10⁻⁷`. -/
theorem lqrGains_48k_mem :
    (1170 / 1000000 < optGain c 48000 ∧ optGain c 48000 < 1171 / 1000000)
      ∧ 684 / 1000000000 < optGainE c 48000 ∧ optGainE c 48000 < 687 / 1000000000 := by
  have hg : 1170 / 1000000 < optGain c 48000 ∧ optGain c 48000 < 1171 / 1000000 := by
    rcases hc with rfl | rfl <;>
    exact optGain_mem_of_weight
      (by norm_num [Regimes.lowLatencyWeights, Regimes.lipSyncWeights])
      (by norm_num [timingWeight, Regimes.lowLatencyWeights, Regimes.lipSyncWeights])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Unisono.Model.Regulation.weight, timingWeight, Regimes.lowLatencyWeights,
        Regimes.lipSyncWeights])
      (by norm_num [Unisono.Model.Regulation.weight, timingWeight, Regimes.lowLatencyWeights,
        Regimes.lipSyncWeights])
  refine ⟨hg, ?_⟩
  obtain ⟨h1, h2⟩ := hg
  have h3 : 0 < 2 - optGain c 48000 := by linarith
  unfold optGainE Unisono.Model.Regulation.gainE
  constructor
  · rw [lt_div_iff₀ h3]
    nlinarith
  · rw [div_lt_iff₀ h3]
    nlinarith

/-- **The pace of the unclamped regulator at 48 kHz** (`paceBand_48k_mem`): its bound
`√(2 / g) · tightLyapRadius` is between `2 δ + 1.655 · 10⁻³ ξ` and `2.003 δ + 1.659 · 10⁻³ ξ`, for
target positions that drift by at most `δ` per sample, with errors of at most `ξ` samples. -/
theorem paceBand_48k_mem {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) :
    2 * δ + 1655 / 1000000 * ξ
        ≤ Real.sqrt (2 / optGain c 48000) * tightLyapRadius (optGain c 48000) δ ξ
      ∧ Real.sqrt (2 / optGain c 48000) * tightLyapRadius (optGain c 48000) δ ξ
        ≤ 2003 / 1000 * δ + 1659 / 1000000 * ξ := by
  obtain ⟨⟨h1, h2⟩, -⟩ := lqrGains_48k_mem hc
  set g := optGain c 48000 with hg
  rw [← tightPaceBand_eq (by linarith) (by linarith)]
  have hp : 0 < (2 - g) * (1 - g) := mul_pos (by linarith) (by linarith)
  -- the coefficient of the drift
  have hA1 : 1 ≤ Real.sqrt (2 / ((2 - g) * (1 - g))) :=
    Real.le_sqrt_of_sq_le (by rw [one_pow, le_div_iff₀ hp]; nlinarith)
  have hA2 : Real.sqrt (2 / ((2 - g) * (1 - g))) ≤ 10015 / 10000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ hp]; nlinarith⟩
  -- the coefficient of the target errors
  have hs : 9994 / 10000 ≤ Real.sqrt (1 - g) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs1 : Real.sqrt (1 - g) ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have ht1 : 141421 / 100000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have ht2 : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hden : 0 < (2 - g) * Real.sqrt (1 - g) := mul_pos (by linarith) (by linarith)
  have hB1 : 1655 / 1000000 ≤ 2 * Real.sqrt 2 * g / ((2 - g) * Real.sqrt (1 - g)) := by
    rw [le_div_iff₀ hden]
    have h3 : (2 - g) * Real.sqrt (1 - g) ≤ 2 - g := by nlinarith
    have h4 : 141421 / 100000 * (1170 / 1000000) ≤ Real.sqrt 2 * g :=
      mul_le_mul ht1 h1.le (by norm_num) (Real.sqrt_nonneg 2)
    linarith
  have hB2 : 2 * Real.sqrt 2 * g / ((2 - g) * Real.sqrt (1 - g)) ≤ 1659 / 1000000 := by
    rw [div_le_iff₀ hden]
    have h3 : (2 - 1171 / 1000000) * (9994 / 10000) ≤ (2 - g) * Real.sqrt (1 - g) :=
      mul_le_mul (by linarith) hs (by norm_num) (by linarith)
    have h4 : Real.sqrt 2 * g ≤ 141422 / 100000 * (1171 / 1000000) :=
      mul_le_mul ht2 h2.le (by linarith) (by norm_num)
    linarith
  unfold tightPaceBand
  constructor
  · have h5 := mul_le_mul_of_nonneg_right hA1 hδ
    have h6 := mul_le_mul_of_nonneg_right hB1 hξ
    linarith
  · have h5 := mul_le_mul_of_nonneg_right hA2 hδ
    have h6 := mul_le_mul_of_nonneg_right hB2 hξ
    linarith

omit hc in
/-- **The drift of the targets at the clock tolerance of the regimes** (`drift_48k_le`), for tracked
latencies that change by at most `σ` per sample (`targetDrift`). -/
theorem drift_48k_le {σ : ℝ} (hσ : 0 ≤ σ) :
    1 / 10000 ≤ Real.exp (2 * (1 / 20000)) - 1 + 48000 * Real.exp (1 / 20000) * σ
      ∧ Real.exp (2 * (1 / 20000)) - 1 + 48000 * Real.exp (1 / 20000) * σ
        ≤ 10001 / 100000000 + 48010 * σ := by
  have h1 := Real.add_one_le_exp (2 * (1 / 20000) : ℝ)
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := (2 * (1 / 20000) : ℝ))
    (by norm_num [abs_le]))).2
  norm_num at h1 h2 ⊢
  have h3 : Real.exp (1 / 20000) ≤ Real.exp (1 / 10000) := Real.exp_le_exp.2 (by norm_num)
  have h4 : 0 ≤ 48000 * Real.exp (1 / 20000) * σ := by positivity
  have h5 : Real.exp (1 / 20000) * σ ≤ (1 + 10001 / 100000000) * σ :=
    mul_le_mul_of_nonneg_right (by linarith) hσ
  constructor <;> linarith

/-- **A start within a Lyapunov radius is not clamped at 48 kHz** (`radius_48k`), as
`lqrRun_rawPace_le_of_radius` asks: for a speed bound of `1 / 1000`. With `δ` from `drift_48k_le`
for `σ = 0` the condition on the errors allows `η = 12 / 25` of a sample. -/
theorem radius_48k {δ η R₀ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hR₀ : R₀ ≤ 24 / 1000000)
    (h : 2003 / 1000 * δ + 1659 / 1000000 * η ≤ 1 / 1000) :
    Real.sqrt (2 / optGain c 48000) * max R₀ (tightLyapRadius (optGain c 48000) δ η)
      ≤ 1 / 1000 := by
  obtain ⟨⟨h1, -⟩, -⟩ := lqrGains_48k_mem hc
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  refine max_le ?_ ((paceBand_48k_mem hc hδ hη).2.trans h)
  have h2 : Real.sqrt (2 / optGain c 48000) ≤ 4135 / 100 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 := mul_le_mul_of_nonneg_left hR₀ (Real.sqrt_nonneg (2 / optGain c 48000))
  linarith

/-- **Larger target errors clamp the regulator** (`radius_48k_lt_of_err`): the condition of
`radius_48k` fails when the targets drift as at the clock tolerance of the regimes and their errors
are `49 / 100` of a sample or more. -/
theorem radius_48k_lt_of_err {δ η R₀ : ℝ} (hδ : 1 / 10000 ≤ δ) (hη : 49 / 100 ≤ η) :
    1 / 1000
      < Real.sqrt (2 / optGain c 48000) * max R₀ (tightLyapRadius (optGain c 48000) δ η) := by
  have h1 := (paceBand_48k_mem hc (by linarith : 0 ≤ δ) (by linarith : 0 ≤ η)).1
  have h2 := mul_le_mul_of_nonneg_left (le_max_right R₀ (tightLyapRadius (optGain c 48000) δ η))
    (Real.sqrt_nonneg (2 / optGain c 48000))
  linarith

/-- **The Lyapunov radius of a start one sample off is too large** (`radius_48k_lt_of_start`): the
condition of `radius_48k` fails for every radius `R₀` of a regulator that starts at rest with a
position error of one sample. Such a start needs `rest_48k`. -/
theorem radius_48k_lt_of_start {R₀ : ℝ}
    (hR₀ : Real.sqrt (Unisono.Model.Regulation.value (optGain c 48000) (1, 0)) ≤ R₀) :
    1 / 1000 < Real.sqrt (2 / optGain c 48000) * R₀ := by
  obtain ⟨⟨h1, h2⟩, -⟩ := lqrGains_48k_mem hc
  set g := optGain c 48000 with hg
  have hp : 0 < (2 - g) * (1 - g) := mul_pos (by linarith) (by linarith)
  have hg0 : 0 < g := by linarith
  have e : Unisono.Model.Regulation.value g (1, 0) = g ^ 3 / ((2 - g) * (1 - g)) := by
    simp only [Unisono.Model.Regulation.value]
    ring
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hR₀ (Real.sqrt_nonneg _))
  rw [e, ← Real.sqrt_mul (by positivity)]
  refine Real.lt_sqrt_of_sq_lt ?_
  have e2 : 2 / g * (g ^ 3 / ((2 - g) * (1 - g))) = 2 * g ^ 2 / ((2 - g) * (1 - g)) := by
    field_simp
  rw [e2, lt_div_iff₀ hp]
  nlinarith

/-- **The regulator is not clamped after a start at rest at 48 kHz** (`rest_48k`), as
`lqrRun_rawPace_le_of_rest` asks: for a speed bound of `1 / 1000`, and a start with a position error
of at most `1 + δ + η`. With `δ` from `drift_48k_le` for `σ = 0` the condition on the errors allows
`η = 17 / 100` of a sample. The Lyapunov radius of the start is at most `2.84 · 10⁻⁵ (1 + δ + η)`.
-/
theorem rest_48k {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (h : 2004 / 1000 * δ + 2091 / 1000000 * η ≤ 568 / 1000000) :
    restPace (optGain c 48000) * (1 + δ + η)
        + Real.sqrt (2 / optGain c 48000) * tightLyapRadius (optGain c 48000) δ η ≤ 1 / 1000
      ∧ ∀ e : ℝ, |e| ≤ 1 + δ + η →
        Real.sqrt (Unisono.Model.Regulation.value (optGain c 48000) (e, 0))
          ≤ 284 / 10000000 * (1 + δ + η) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := lqrGains_48k_mem hc
  have hband := (paceBand_48k_mem hc hδ hη).2
  set g := optGain c 48000 with hg
  have hg0 : 0 < g := by linarith
  have hp : 0 < (2 - g) * (1 - g) := mul_pos (by linarith) (by linarith)
  have hpace : restPace g ≤ 432 / 1000000 := by
    have h3 : 2 * g / (2 - g) ≤ 11718 / 10000000 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : Real.exp (g / 2 - 1) ≤ 36812 / 100000 := by
      have h5 : Real.exp (g / 2) ≤ 10006 / 10000 := by
        have h6 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := g / 2)
          (by rw [abs_of_pos (by linarith)]; linarith))).2
        nlinarith
      have h7 : Real.exp (-1) ≤ 36788 / 100000 := by
        have h8 := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        norm_num at h8 ⊢
        linarith
      rw [sub_eq_add_neg, Real.exp_add]
      calc Real.exp (g / 2) * Real.exp (-1) ≤ 10006 / 10000 * (36788 / 100000) :=
            mul_le_mul h5 h7 (Real.exp_pos _).le (by norm_num)
        _ ≤ 36812 / 100000 := by norm_num
    unfold restPace
    calc 2 * g / (2 - g) * Real.exp (g / 2 - 1) ≤ 11718 / 10000000 * (36812 / 100000) :=
          mul_le_mul h3 h4 (Real.exp_pos _).le (by norm_num)
      _ ≤ 432 / 1000000 := by norm_num
  have he0 : 0 ≤ 1 + δ + η := by linarith
  refine ⟨?_, fun e he => ?_⟩
  · have h3 := mul_le_mul_of_nonneg_right hpace he0
    linarith
  · have e1 : Unisono.Model.Regulation.value g (e, 0) = g ^ 3 / ((2 - g) * (1 - g)) * e ^ 2 := by
      simp only [Unisono.Model.Regulation.value]
      ring
    have h3 : g ^ 3 / ((2 - g) * (1 - g)) ≤ (284 / 10000000) ^ 2 := by
      rw [div_le_iff₀ hp]
      have h4 : g ^ 3 ≤ (1171 / 1000000) ^ 3 := pow_le_pow_left₀ hg0.le h2.le 3
      have h5 : (1996 / 1000 : ℝ) ≤ (2 - g) * (1 - g) := by nlinarith
      nlinarith
    have h4 : e ^ 2 ≤ (1 + δ + η) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg e) he 2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [e1, mul_pow]
    exact mul_le_mul h3 h4 (sq_nonneg e) (by norm_num)

/-- **The regulator is not clamped at the numbers of the regimes** (`regime_unclamped_48k`): 48 kHz,
a clock tolerance of `1 / 20000`, a speed bound of `1 / 1000`, and constant tracked latencies. The
conditions of `lqrRun_rawPace_le_of_radius` and `lqrRun_rawPace_le_of_rest` hold for target errors
of at most `12 / 25` and `17 / 100` of a sample. -/
theorem regime_unclamped_48k :
    Real.sqrt (2 / optGain c 48000) * max (24 / 1000000)
        (tightLyapRadius (optGain c 48000) (Real.exp (2 * (1 / 20000)) - 1) (12 / 25)) ≤ 1 / 1000
      ∧ restPace (optGain c 48000) * (1 + (Real.exp (2 * (1 / 20000)) - 1) + 17 / 100)
        + Real.sqrt (2 / optGain c 48000)
          * tightLyapRadius (optGain c 48000) (Real.exp (2 * (1 / 20000)) - 1) (17 / 100)
        ≤ 1 / 1000 := by
  obtain ⟨h1, h2⟩ := drift_48k_le (σ := 0) le_rfl
  rw [mul_zero, add_zero] at h1 h2
  rw [mul_zero, add_zero] at h2
  exact ⟨radius_48k hc (by linarith) (by norm_num) le_rfl (by linarith),
    (rest_48k hc (by linarith) (by norm_num) (by linarith)).1⟩

end RegimeGain

section TrackedSegments

open Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- The pace that the regulator computes for the target `tgt` from position and pace `s`, before it
is clamped to the speed bound. -/
def rawPace (c : Weights) (rate tgt : ℝ) (s : ℝ × ℝ) : ℝ :=
  s.2 + (optGainE c rate * (tgt - s.1) - optGain c rate * s.2)

/-- **A played segment that tracks latencies** (`TrackedSegment`). Speaker `r` plays all samples
`k₀, …, k₀ + N + 1`. The target position that its host computes for sample `k` after the first is
within `ξ` of the position whose latency is `y k`. The latencies change by at most `σ` per sample:
what changes slowly in the errors of the targets belongs to `y`, and only the rest to `ξ`. At `k₀`
the regulator's position and pace have the Lyapunov function at most `R₀²` relative to that of the
next sample, and the pace is never clamped. -/
structure TrackedSegment (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (y : ℕ → ℝ) (σ ξ R₀ : ℝ) (k₀ N : ℕ) : Prop where
  /-- The requests of the samples, and the targets and paces computed at them. -/
  steps : ∃ b_of n_of : ℕ → ℕ,
    (∀ i ≤ N + 1, k₀ + i ∈ (w.speaker r).block (b_of i)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).askedNext r
          = b_of i
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.due)
          = some (.asked r (b_of i)))
    ∧ (∀ i < N + 1, ∀ x,
      w.captured x = (w.speaker r).out (k₀ + i + 1) - y (k₀ + i + 1) →
      |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) - x| ≤ ξ)
    ∧ (∀ x, w.captured x = (w.speaker r).out (k₀ + 1) - y (k₀ + 1) →
      Real.sqrt (Unisono.Model.Regulation.value (optGain c m.rate)
        (x - (stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
            (n_of 0) (b_of 0) k₀).1,
          (stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
            (n_of 0) (b_of 0) k₀).2)) ≤ R₀)
    ∧ ∀ i < N + 1, |rawPace c m.rate
      (stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1))
      (stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of i) (b_of i) (k₀ + i))| ≤ u
  /-- Every sample is played. -/
  played : ∀ i ≤ N + 1,
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)).isSome
  /-- The latencies change slowly. -/
  slope : ∀ k, |y (k + 1) - y k| ≤ σ

/-- The drift of the target position per sample, for latencies that change by at most `σ` per
sample: `e^(2 κ) - 1 + rate e^κ σ` with `κ = m.clockTolerance`. -/
def targetDrift (m : Told H R) (σ : ℝ) : ℝ :=
  Real.exp (2 * m.clockTolerance) - 1 + m.rate * Real.exp m.clockTolerance * σ

/-- The position error of the regulator after its warm-up, with target errors of at most `ξ`. -/
def trackErr (m : Told H R) (c : Weights) (σ ξ ε_warm : ℝ) : ℝ :=
  Real.sqrt (optGain c m.rate / Unisono.Model.Regulation.weight (optGain c m.rate))
    * (tightLyapRadius (optGain c m.rate) (targetDrift m σ) ξ + ε_warm)

/-- The latency error of a sample whose position error is at most `e`. The regulator's position at a
sample tracks the target of the next one, so that the sample is played one sample period before its
latency; `trackLatErr` is the error around that latency minus `1 / rate`. -/
def trackLatErr (m : Told H R) (e : ℝ) : ℝ :=
  (Real.exp m.clockTolerance * (e + 1) - 1) / m.rate

omit [DecidableEq H] in
/-- Latency errors are not negative. -/
theorem trackLatErr_nonneg (m : Told H R) {e : ℝ} (he : 0 ≤ e) : 0 ≤ trackLatErr m e := by
  have h1 : 1 ≤ Real.exp m.clockTolerance := Real.one_le_exp m.clockTolerance_nonneg
  exact div_nonneg (by nlinarith) m.rate_pos.le

omit [DecidableEq H] in
/-- **Positions whose latencies change slowly advance by about one per sample**
(`abs_captured_step_le_of_drift`). -/
theorem abs_captured_step_le_of_drift (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {k : ℕ}
    {x x' l l' σ : ℝ} (hσ : |l' - l| ≤ σ) (hx : w.captured x = (w.speaker r).out k - l)
    (hx' : w.captured x' = (w.speaker r).out (k + 1) - l') : |x' - x - 1| ≤ targetDrift m σ := by
  obtain ⟨h1, h2⟩ := devices_out_succ_bounds hw hd r k
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  set E := Real.exp m.clockTolerance with hE
  set E' := Real.exp (-m.clockTolerance) with hE'
  have hEE : E' * E = 1 := by
    rw [hE, hE', ← Real.exp_add]
    simp
  have hE1 : 1 ≤ E := Real.one_le_exp m.clockTolerance_nonneg
  have hE0 : 0 < E' := Real.exp_pos _
  have hEle : E' ≤ E := Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
  have hE2 : Real.exp (2 * m.clockTolerance) = E * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  have hrate := m.rate_pos
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hσ
  have hrE : 0 ≤ m.rate * E := mul_nonneg hrate.le (by linarith)
  have hrE' : 0 ≤ m.rate * E' := mul_nonneg hrate.le hE0.le
  have hs : 0 ≤ m.rate * E * σ := mul_nonneg hrE hσ0
  have hEE1 : 1 ≤ E * E := by
    have := mul_le_mul hE1 hE1 zero_le_one (by linarith)
    linarith
  have hsum : 2 - E * E ≤ E' * E' := by
    have h := sq_nonneg (E' - E)
    have e : (E' - E) ^ 2 = E' * E' - 2 * (E' * E) + E * E := by ring
    rw [e, hEE] at h
    linarith
  -- the capture times differ by about a sample period
  have hdiff : w.captured x' - w.captured x
      = ((w.speaker r).out (k + 1) - (w.speaker r).out k) - (l' - l) := by
    rw [hx, hx']
    ring
  have hup : w.captured x' - w.captured x ≤ E / m.rate + σ := by linarith
  have hlo : E' / m.rate - σ ≤ w.captured x' - w.captured x := by linarith
  have e1 : m.rate * E * (E' / m.rate) = 1 := by
    rw [mul_div_assoc', mul_assoc, mul_comm E E', hEE, mul_one, div_self hrate.ne']
  have e2 : m.rate * E * (E / m.rate) = E * E := by field_simp
  have e3 : m.rate * E' * (E / m.rate) = 1 := by
    rw [mul_div_assoc', mul_assoc, hEE, mul_one, div_self hrate.ne']
  have e4 : m.rate * E' * (E' / m.rate) = E' * E' := by field_simp
  unfold targetDrift
  rw [hE2, abs_le]
  rcases le_total x x' with hle | hle
  · obtain ⟨h3, h4⟩ := devices_captured_sub_bounds hw hd hle
    have h5 := mul_le_mul_of_nonneg_left (h3.trans hup) hrE
    have h6 := mul_le_mul_of_nonneg_left (hlo.trans h4) hrE'
    rw [mul_left_comm, e1, mul_one, mul_add, e2] at h5
    rw [mul_left_comm (m.rate * E'), e3, mul_one, mul_sub, e4] at h6
    have h7 : m.rate * E' * σ ≤ m.rate * E * σ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEle hrate.le) hσ0
    constructor <;> linarith
  · have h3 := (devices_captured_sub_bounds hw hd hle).1
    have h5 : (x - x') * (E' / m.rate) ≤ σ - E' / m.rate := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hrE
    rw [mul_left_comm, e1, mul_one, mul_sub, e1] at h6
    constructor <;> linarith

omit [DecidableEq H] in
/-- A regulator whose pace is not clamped does not depend on the speed bound. -/
private theorem lqrRun_eq_of_rawPace_le (c : Weights) (rate : ℝ) {u u' : ℝ} (huu : u ≤ u')
    {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ} {n : ℕ}
    (h : ∀ i < n, |rawPace c rate (x i + ξ i) (lqrRun c rate u x ξ s₀ i)| ≤ u) :
    ∀ i ≤ n, lqrRun c rate u x ξ s₀ i = lqrRun c rate u' x ξ s₀ i := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    have e : ∀ v : ℝ, u ≤ v → lqrRun c rate v x ξ s₀ i = lqrRun c rate u x ξ s₀ i →
        lqrRun c rate v x ξ s₀ (i + 1) = ((lqrRun c rate u x ξ s₀ i).1 + 1
          + rawPace c rate (x i + ξ i) (lqrRun c rate u x ξ s₀ i),
          rawPace c rate (x i + ξ i) (lqrRun c rate u x ξ s₀ i)) := fun v hv hs => by
      have hstep : lqrRun c rate v x ξ s₀ (i + 1)
          = playStep (optGainE c rate) (optGain c rate) v (x i + ξ i)
            (lqrRun c rate v x ξ s₀ i) := rfl
      have hcl : clampPace v (rawPace c rate (x i + ξ i) (lqrRun c rate u x ξ s₀ i))
          = rawPace c rate (x i + ξ i) (lqrRun c rate u x ξ s₀ i) :=
        clampPace_of_abs_le (h2.trans hv)
      rw [hstep, hs]
      unfold playStep
      unfold rawPace at hcl ⊢
      rw [hcl]
    rw [e u le_rfl rfl, e u' huu h1.symm]

/-- **The regulator in a tracked segment** (`lqrSegment_unclamped_le`): its position error and the
roughness of its samples, for a start with any Lyapunov radius `R₀`, as long as the pace is not
clamped. -/
private theorem lqrSegment_unclamped_le (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+}
    {c : Weights} {u adaptTime δ η R₀ ε_warm : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {r : Fin R}
    {k₀ K_warm N : ℕ} {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ} (hx : ∀ i, |x (i + 1) - x i - 1| ≤ δ)
    (hξ : ∀ i, |ξ i| ≤ η)
    (hs₀ : Real.sqrt (Unisono.Model.Regulation.value (optGain c m.rate) (x 0 - s₀.1, s₀.2)) ≤ R₀)
    (hwarm : (1 - optGain c m.rate / 2) ^ K_warm
      * max 0 (R₀ - tightLyapRadius (optGain c m.rate) δ η) ≤ ε_warm)
    (hplay : ∀ i ≤ N + 1, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)
      = some (lqrRun c m.rate u x ξ s₀ i).1)
    (hraw : ∀ i < N + 1, |rawPace c m.rate (x i + ξ i) (lqrRun c m.rate u x ξ s₀ i)| ≤ u) :
    (∀ i, K_warm ≤ i → i ≤ N + 1 → |x i - (lqrRun c m.rate u x ξ s₀ i).1|
        ≤ Real.sqrt (optGain c m.rate / Unisono.Model.Regulation.weight (optGain c m.rate))
          * (tightLyapRadius (optGain c m.rate) δ η + ε_warm))
      ∧ ∀ k ∈ Finset.Ico (k₀ + K_warm) (k₀ + N),
        w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
          ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u
            (tightRoughBound (optGain c m.rate) δ η + Real.sqrt (optGain c m.rate) * ε_warm)) := by
  set g := optGain c m.rate with hg
  have hg0 : 0 < g := optGain_pos c m.rate
  have hg1 : g < 1 := optGain_lt_one c m.rate
  set s := lqrRun c m.rate u x ξ s₀ with hs
  -- the same run with a speed bound that the Lyapunov radius respects
  set u' := max u (Real.sqrt (2 / g) * max R₀ (tightLyapRadius g δ η)) with hu'
  have hrun : ∀ i ≤ N + 1, s i = lqrRun c m.rate u' x ξ s₀ i :=
    lqrRun_eq_of_rawPace_le c m.rate (le_max_left _ _) hraw
  obtain ⟨hlyap, -, hrough⟩ := lqrRun_unclamped_warmup_contraction c m.rate hx hξ hs₀
    (le_max_right u _)
  have hpow : ∀ i, K_warm ≤ i → (1 - g / 2) ^ i * max 0 (R₀ - tightLyapRadius g δ η) ≤ ε_warm :=
    fun i hi => (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by linarith) (by linarith) hi)
      (le_max_left 0 _)).trans hwarm
  have hstep : ∀ i, (s (i + 1)).1 - (s i).1 = 1 + (s (i + 1)).2 := fun i => by
    simp only [hs, lqrRun, playRun, playStep]
    ring
  constructor
  · intro i hiK hiN
    have hV := (hlyap i).trans (add_le_add le_rfl (hpow i hiK))
    rw [← hrun i hiN] at hV
    have hdist := Unisono.Model.Regulation.distance_le_value hg0 hg1 (x i - (s i).1, (s i).2)
    have hwp := Unisono.Model.Regulation.weight_pos hg0 hg1
    have hsq : (x i - (s i).1) ^ 2 ≤ g / Unisono.Model.Regulation.weight g
        * Unisono.Model.Regulation.value g (x i - (s i).1, (s i).2) := by
      have h1 := (le_div_iff₀' (div_pos hwp hg0)).2 hdist
      refine h1.trans_eq ?_
      field_simp
    refine (Real.abs_le_sqrt hsq).trans ?_
    rw [Real.sqrt_mul (div_nonneg hg0.le hwp.le)]
    exact mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg _)
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨i, rfl⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
    have hst : ∀ i, |(s (i + 1)).1 - (s i).1 - 1| ≤ u := fun i => by
      rw [hstep i, add_sub_cancel_left]
      exact abs_clampPace_le hu0 _
    have hΔ : |((s (i + 2)).1 - (s (i + 1)).1) - ((s (i + 1)).1 - (s i).1)|
        ≤ tightRoughBound g δ η + Real.sqrt g * ε_warm := by
      have h3 := hrough (i + 1)
      rw [← hrun (i + 1) (by omega), ← hrun (i + 1 + 1) (by omega)] at h3
      have h4 := mul_le_mul_of_nonneg_left (hpow (i + 1) (by omega)) (Real.sqrt_nonneg g)
      have e : ((s (i + 2)).1 - (s (i + 1)).1) - ((s (i + 1)).1 - (s i).1)
          = (s (i + 1 + 1)).2 - (s (i + 1)).2 := by
        rw [hstep (i + 1), hstep i]
        ring
      rw [e]
      rw [← mul_assoc] at h4
      exact h3.trans (add_le_add le_rfl h4)
    exact roughnessCost_le_of_pace_change hw hd _ r (k₀ + i) hu1 (hplay i (by omega))
      (by simpa [Nat.add_assoc] using hplay (i + 1) (by omega))
      (by simpa [Nat.add_assoc] using hplay (i + 2) (by omega)) (hst i) (hst (i + 1)) hΔ

/-- **A tracked segment plays at its latencies** (`TrackedSegment.latency_le`): after `K_warm`
samples of warm-up, every played sample `k` of the segment has latency within `trackLatErr` of
`y (k + 1) - 1 / rate`, one sample period before the latency of the next sample, and the samples
have the roughness of an unclamped regulator. -/
theorem TrackedSegment.latency_le (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {r : Fin R} {y : ℕ → ℝ} {σ ξ R₀ ε_warm : ℝ} {k₀ K_warm N : ℕ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) (hξ : 0 ≤ ξ) (hwarm : (1 - optGain c m.rate / 2) ^ K_warm
      * max 0 (R₀ - tightLyapRadius (optGain c m.rate) (targetDrift m σ) ξ) ≤ ε_warm)
    (hseg : TrackedSegment m w la c u adaptTime r y σ ξ R₀ k₀ N) :
    (∀ i, K_warm ≤ i → i ≤ N + 1 → ∀ x,
        (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i) = some x →
        |((w.speaker r).out (k₀ + i) - w.captured x) - (y (k₀ + i + 1) - 1 / m.rate)|
          ≤ trackLatErr m (trackErr m c σ ξ ε_warm))
      ∧ ∀ k ∈ Finset.Ico (k₀ + K_warm) (k₀ + N),
          w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
            ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u
              (tightRoughBound (optGain c m.rate) (targetDrift m σ) ξ
                + Real.sqrt (optGain c m.rate) * ε_warm)) := by
  classical
  obtain ⟨b_of, n_of, hstep, htarget, hstart, hraw⟩ := hseg.steps
  -- the true target positions
  choose x hx using fun i : ℕ =>
    exists_captured_eq hw hd ((w.speaker r).out (k₀ + i + 1) - y (k₀ + i + 1))
  have hxstep : ∀ i, |x (i + 1) - x i - 1| ≤ targetDrift m σ := fun i =>
    abs_captured_step_le_of_drift hw hd (hseg.slope (k₀ + i + 1)) (hx i) (hx (i + 1))
  -- the target errors
  set ξs : ℕ → ℝ := fun i => if i < N + 1 then
    stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) - x i else 0 with hξs
  have hξs_le : ∀ i, |ξs i| ≤ ξ := fun i => by
    by_cases hi : i < N + 1
    · simp only [hξs, ite_eq_left hi]
      exact htarget i hi (x i) (hx i)
    · simp only [hξs, ite_eq_right hi, abs_zero]
      exact hξ
  have htgt : ∀ i < N + 1, stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
      w la r (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξs i := fun i hi => by
    simp only [hξs, ite_eq_left hi]
    ring
  have hmatch := adaptiveCodedSolutionOfTold_matches_lqrRun m la c u adaptTime w r k₀ (N + 1)
    b_of n_of x ξs _ hstep hseg.played rfl htgt
  obtain ⟨htrack, hrough⟩ := lqrSegment_unclamped_le hw hd hu0 hu1 hxstep hξs_le
    (hstart (x 0) (hx 0)) hwarm (fun i hi => (hmatch i hi).2) fun i hi => by
      have h1 := hraw i hi
      rwa [htgt i hi, (hmatch i hi.le).1] at h1
  refine ⟨fun i hi1 hi2 z hz => ?_, hrough⟩
  have hplay := (hmatch i hi2).2
  rw [hz] at hplay
  have hz' := Option.some.inj hplay
  have herr : |z - x i| ≤ trackErr m c σ ξ ε_warm := by
    rw [hz', abs_sub_comm]
    exact htrack i hi1 hi2
  set D := (w.speaker r).out (k₀ + i + 1) - (w.speaker r).out (k₀ + i) with hD
  have hL := sampleLatency_sub_target_le_of_pos_err hw hd (r := r) (k := k₀ + i) (pos := z)
    (L_tgt := y (k₀ + i + 1) - D) (by rw [hx i, hD]; ring) herr
  -- the period between the two samples
  have hDr : |D - 1 / m.rate| ≤ (Real.exp m.clockTolerance - 1) / m.rate := by
    obtain ⟨h1, h2⟩ := devices_out_succ_bounds hw hd r (k₀ + i)
    have h3 : 2 - Real.exp m.clockTolerance ≤ Real.exp (-m.clockTolerance) := by
      have h4 : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [sq_nonneg (Real.exp m.clockTolerance - 1), Real.exp_pos (-m.clockTolerance),
        Real.exp_pos m.clockTolerance, Real.one_le_exp m.clockTolerance_nonneg]
    have h4 := div_le_div_of_nonneg_right h3 m.rate_pos.le
    rw [sub_div] at h4
    rw [abs_le, sub_div]
    constructor
    · have e : (2 : ℝ) / m.rate = 1 / m.rate + 1 / m.rate := by ring
      linarith
    · linarith
  have e : ((w.speaker r).out (k₀ + i) - w.captured z) - (y (k₀ + i + 1) - 1 / m.rate)
      = (((w.speaker r).out (k₀ + i) - w.captured z) - (y (k₀ + i + 1) - D))
        - (D - 1 / m.rate) := by
    ring
  rw [e]
  refine ((abs_sub _ _).trans (add_le_add hL hDr)).trans_eq ?_
  unfold trackLatErr
  ring

end TrackedSegments

end Unisono.Solutions.Adaptive
