/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Unisono.Model.Regulation

/-!
# Playout of one speaker by the best linear law, within the speed bound

A speaker plays one output sample at a time. Before output sample `k` it
holds the position `pos` that it plays there, in frames of the source, and
the offset `off` of its last step from one frame. A target position `y` for
the sample is given (the schedule, as the speaker estimates it). The
playout step (`playStep`) moves the position by `1 + off'`, where

    off' = clamp_u (off + gE · (y - pos) - g · off),

the law of `Unisono.Model.Regulation` for the distance `E = y - pos` behind
the target and the pace `off`, with the new offset held within `u` either
way. So every step is within the speed bound `Solution.WithinStep u`
(`abs_step_sub_one_le`), whatever the target does.

The gains are not set by hand. The weight of a speaker's squared timing
error, `c.sync + c.tracking`, against the weight `c.roughness` of the
squared change of its speed, and the number of output samples per second
`rate`, give the dimensionless parameter `regParam c rate`, whose fourth
power is the weight of `Regulation`'s per-step cost (`weight_optGain`), and
`optGain = Regulation.gainFor (regParam c rate)` is the gain of the unique
best law for that weight (`Regulation.gain_unique`). One step of the
regulator's cost is, in the units of `Spec.World.cost`, `c.roughness · rate`
times `Regulation.cost` (`sampleCost_eq`).

* `lqr_step_bellman_optimal`: the change of pace that `lqrPlayStep` makes
  when the bound does not bind (`lqrPlayStep_eq_law`) is the unique
  minimiser of the cost of the step plus the value of the state after it.
* `lqr_playout_optimal`: when the target advances one frame per sample, is
  observed exactly, and the value of the starting state is at most
  `optGain · u² / 2`, the bound never binds, the playout's cost over all
  samples is the value, and no sequence of changes of pace, within the bound
  or not, costs less in the regulator's problem.
* `lqr_roughness_and_tracking_bound`: when the target's steps differ from one
  frame by at most `δ ≤ u` and the target is observed with errors of at most
  `η`, the distance behind the target and the change of speed stay within
  explicit bounds at every sample, and their mean squares over the first
  `n` samples within explicit bounds that approach `trackBound²` and
  `roughBound²` at rate `1 / n`.

The weight `c.sync + c.tracking` charges each speaker's own squared timing
error against its target. Over a group of speakers that follow one target,
the variance of their timing errors (the synchronization cost) is at most
the mean of their squares, so this cost bounds the synchronization and
tracking costs from above, and its tracking part is the tracking cost when
the target is at the target latency.

What this file does not show: the optimality statements are about the
regulator's problem of `Unisono.Model.Regulation` for one speaker against a
given target, and the bounds are about that target; they are not bounds on
`Solution.cost` in a named model of the specification, and when the speed
bound binds the limited law is not shown to be the best limited law.
-/

/-! ## The computable step -/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

section Step

variable {α : Type*} [Field α] [LinearOrder α]

/-- The offset `v` held within `u` either way. -/
def clampPace (u v : α) : α := max (-u) (min u v)

/-- One output sample of playout with gains `gE` on the distance and `g` on
the pace, speed bound `u`, and target position `y`: from the position `s.1`
and step offset `s.2` to the next position and the offset of the step to
it. -/
def playStep (gE g u y : α) (s : α × α) : α × α :=
  (s.1 + 1 + clampPace u (s.2 + (gE * (y - s.1) - g * s.2)),
    clampPace u (s.2 + (gE * (y - s.1) - g * s.2)))

/-- The playout from `s₀` when the target position at output sample `k` is
`x k` and the speaker observes it as `x k + ξ k`. -/
def playRun (gE g u : α) (x ξ : ℕ → α) (s₀ : α × α) : ℕ → α × α
  | 0 => s₀
  | k + 1 => playStep gE g u (x k + ξ k) (playRun gE g u x ξ s₀ k)

variable [IsStrictOrderedRing α]

/-- The held offset is within `u` either way. -/
theorem abs_clampPace_le {u : α} (hu : 0 ≤ u) (v : α) : |clampPace u v| ≤ u := by
  unfold clampPace
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- An offset within `u` is not changed by holding it there. -/
theorem clampPace_of_abs_le {u v : α} (h : |v| ≤ u) : clampPace u v = v := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold clampPace
  rw [min_eq_right h2, max_eq_right h1]

/-- Holding within `u` does not move two offsets apart. -/
theorem abs_clampPace_sub_le (u a b : α) : |clampPace u a - clampPace u b| ≤ |a - b| := by
  unfold clampPace
  calc |max (-u) (min u a) - max (-u) (min u b)|
      ≤ max |-u - -u| |min u a - min u b| := abs_max_sub_max_le_max _ _ _ _
    _ = |min u a - min u b| := by simp
    _ ≤ max |u - u| |a - b| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

/-- **Every step is within the speed bound.** The position advances by
between `1 - u` and `1 + u` frames per output sample, so a playout by
`playStep` keeps `Solution.WithinStep u`. -/
theorem abs_step_sub_one_le {gE g u y : α} (hu : 0 ≤ u) (s : α × α) :
    |(playStep gE g u y s).1 - s.1 - 1| ≤ u := by
  have h := abs_clampPace_le hu (s.2 + (gE * (y - s.1) - g * s.2))
  simp only [playStep]
  convert h using 2
  ring

/- A target ten frames ahead asks for a pace far above a speed bound of one
percent; the step is held at the bound. The kernel evaluates the step on
rationals. -/
example : playStep (1 / 2 : ℚ) (1 / 2) (1 / 100) 10 (0, 0) = (1 + 1 / 100, 1 / 100) := by
  decide +kernel

end Step

end Unisono.Solutions.Optimal.V2

end

/-! ## The gains for the weights -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Model

/-- The weight of a speaker's squared timing error: synchronization and
tracking together. -/
def timingWeight (c : Weights) : ℝ := (c.sync : ℝ) + (c.tracking : ℝ)

/-- The dimensionless parameter of the regulator for weights `c` and `rate`
output samples per second: the fourth root of the timing weight over the
roughness weight, divided by `rate`. Its fourth power is the weight of the
squared distance in `Regulation.cost` (`regParam_pow_four`). When the
roughness weight or the timing weight is zero, or `rate` is not positive,
that weight is zero or not defined, and no gain strictly between 0 and 1 has
it, since `Regulation.weight` is positive and finite there; the parameter is
then the fixed value `1`. Every gain strictly between 0 and 1 makes the law
multiply the value by `1 - g` per sample (`Regulation.value_step`). -/
def regParam (c : Weights) (rate : ℝ) : ℝ :=
  if 0 < (c.roughness : ℝ) ∧ 0 < timingWeight c ∧ 0 < rate then
    Real.sqrt (Real.sqrt (timingWeight c / c.roughness)) / rate
  else if 0 < (c.roughness : ℝ) ∧ 0 < rate then
    Real.sqrt (if 0 < (c.latency : ℝ)
      then min 1 ((c.latency : ℝ) / ((c.roughness : ℝ) * rate * rate))
      else 1 / (rate * rate))
  else 1

/-- The parameter is positive, so it gives a gain strictly between 0 and 1. -/
theorem regParam_pos (c : Weights) (rate : ℝ) : 0 < regParam c rate := by
  unfold regParam
  split_ifs with h h2 h3
  · obtain ⟨hr, ht, hrate⟩ := h
    have hq : 0 < timingWeight c / c.roughness := div_pos ht hr
    exact div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq)) hrate
  · refine Real.sqrt_pos.mpr (lt_min one_pos ?_)
    exact div_pos h3 (mul_pos (mul_pos h2.1 h2.2) h2.2)
  · exact Real.sqrt_pos.mpr (div_pos one_pos (mul_pos h2.2 h2.2))
  · exact one_pos

/-- The fourth power of the parameter is the timing weight over the roughness
weight times `rate⁴`. -/
theorem regParam_pow_four {c : Weights} {rate : ℝ} (hr : 0 < (c.roughness : ℝ))
    (ht : 0 < timingWeight c) (hrate : 0 < rate) :
    regParam c rate ^ 4 = timingWeight c / ((c.roughness : ℝ) * rate ^ 4) := by
  have hq : 0 ≤ timingWeight c / c.roughness := (div_pos ht hr).le
  have h4 : Real.sqrt (Real.sqrt (timingWeight c / c.roughness)) ^ 4
      = timingWeight c / c.roughness := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hq]
  have hcond : 0 < (c.roughness : ℝ) ∧ 0 < timingWeight c ∧ 0 < rate := ⟨hr, ht, hrate⟩
  simp only [regParam, hcond, and_self, ite_true]
  rw [div_pow, h4]
  field_simp

/-- The gain on the pace of the best law for the weights. -/
def optGain (c : Weights) (rate : ℝ) : ℝ := Regulation.gainFor (regParam c rate)

/-- The gain on the distance of the best law for the weights. -/
def optGainE (c : Weights) (rate : ℝ) : ℝ := Regulation.gainE (optGain c rate)

/-- The gain on the pace is positive. -/
theorem optGain_pos (c : Weights) (rate : ℝ) : 0 < optGain c rate :=
  Regulation.gainFor_pos (regParam_pos c rate)

/-- The gain on the pace is less than one. -/
theorem optGain_lt_one (c : Weights) (rate : ℝ) : optGain c rate < 1 :=
  Regulation.gainFor_lt_one (regParam_pos c rate)

/-- The gain on the distance is positive. -/
theorem optGainE_pos (c : Weights) (rate : ℝ) : 0 < optGainE c rate := by
  have h0 := optGain_pos c rate
  have h1 := optGain_lt_one c rate
  unfold optGainE Regulation.gainE
  exact div_pos (pow_pos h0 2) (by linarith)

/-- **The gain is the best for the weights.** The law with gain `optGain` is
the best for the per-step weight `timingWeight c / (c.roughness · rate⁴)`
of the squared distance, the one that `sampleCost` gives. -/
theorem weight_optGain {c : Weights} {rate : ℝ} (hr : 0 < (c.roughness : ℝ))
    (ht : 0 < timingWeight c) (hrate : 0 < rate) :
    Regulation.weight (optGain c rate) = timingWeight c / ((c.roughness : ℝ) * rate ^ 4) := by
  rw [optGain, Regulation.weight_gainFor (regParam_pos c rate), regParam_pow_four hr ht hrate]

/-- The cost that one output sample adds, in the units of `Spec.World.cost`,
for a speaker `E` frames behind its target that changes its step offset by
`w`, with both devices at `rate` samples per second: the timing weight times
the squared timing error in seconds, `E / rate`, for the `1 / rate` seconds
of the sample, plus the roughness weight times the squared change of speed
over the `1 / rate` seconds between the steps, as `Spec.World.roughnessCost`
charges it. -/
def sampleCost (c : Weights) (rate E w : ℝ) : ℝ :=
  timingWeight c * (E / rate) ^ 2 / rate + (c.roughness : ℝ) * w ^ 2 * rate

/-- **The regulator's cost is the cost of the specification, scaled.** One
step of `Regulation.cost` for the gain `optGain` is the cost of a sample
divided by `c.roughness · rate`. -/
theorem sampleCost_eq {c : Weights} {rate : ℝ} (hr : 0 < (c.roughness : ℝ))
    (ht : 0 < timingWeight c) (hrate : 0 < rate) (x : ℝ × ℝ) (w : ℝ) :
    sampleCost c rate x.1 w = (c.roughness : ℝ) * rate * Regulation.cost (optGain c rate) x w := by
  rw [Regulation.cost, weight_optGain hr ht hrate, sampleCost]
  field_simp

/-- **The playout step for the weights**: `playStep` with the gains of the
best law. -/
def lqrPlayStep (c : Weights) (rate u y : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  playStep (optGainE c rate) (optGain c rate) u y s

/-- Against a target that advances one frame per sample, the playout step
is `Regulation.stepLimited` on the distance behind the target and the pace:
the state `(y - pos, off)` goes to `(y + 1 - pos', off')`. -/
theorem lqrPlayStep_stepLimited (c : Weights) (rate u y : ℝ) (s : ℝ × ℝ) :
    (y + 1 - (lqrPlayStep c rate u y s).1, (lqrPlayStep c rate u y s).2)
      = Regulation.stepLimited (optGain c rate) u (y - s.1, s.2) := by
  simp only [lqrPlayStep, playStep, Regulation.stepLimited, Regulation.law, clampPace, optGainE]
  refine Prod.ext ?_ rfl
  ring

/-- When the speed bound does not bind, the playout step changes the pace by
exactly the law. -/
theorem lqrPlayStep_eq_law (c : Weights) (rate u y : ℝ) (s : ℝ × ℝ)
    (h : |s.2 + Regulation.law (optGain c rate) (y - s.1, s.2)| ≤ u) :
    (lqrPlayStep c rate u y s).2 - s.2 = Regulation.law (optGain c rate) (y - s.1, s.2) := by
  have h' : |s.2 + (optGainE c rate * (y - s.1) - optGain c rate * s.2)| ≤ u := by
    simpa [Regulation.law, optGainE] using h
  simp only [lqrPlayStep, playStep, clampPace_of_abs_le h']
  simp only [Regulation.law, optGainE]
  ring

/-- **Bellman's equation for the regulator's cost.** For the gain `optGain`,
the cost of a step plus the value of the state after it is the value of the
state before it for the law, at least that for every other change of pace
`w`, and equal to it only for the law. With `lqrPlayStep_eq_law`, the
change of pace that `lqrPlayStep` makes when the speed bound does not bind is
the unique minimiser. -/
theorem lqr_step_bellman_optimal (c : Weights) (rate : ℝ) (x : ℝ × ℝ) (w : ℝ) :
    Regulation.cost (optGain c rate) x (Regulation.law (optGain c rate) x)
        + Regulation.value (optGain c rate)
          (Regulation.next x (Regulation.law (optGain c rate) x) 0)
      = Regulation.value (optGain c rate) x ∧
    Regulation.value (optGain c rate) x
      ≤ Regulation.cost (optGain c rate) x w
        + Regulation.value (optGain c rate) (Regulation.next x w 0) ∧
    (Regulation.cost (optGain c rate) x w
        + Regulation.value (optGain c rate) (Regulation.next x w 0)
      = Regulation.value (optGain c rate) x ↔ w = Regulation.law (optGain c rate) x) := by
  have hg0 := optGain_pos c rate
  have hg1 := optGain_lt_one c rate
  have h1 : 0 < 1 - optGain c rate := by linarith
  have hlaw := Regulation.cost_add_value hg0 hg1 x (Regulation.law (optGain c rate) x)
  have hw := Regulation.cost_add_value hg0 hg1 x w
  refine ⟨by simpa using hlaw, ?_, ?_⟩
  · rw [hw]
    have : 0 ≤ (w - Regulation.law (optGain c rate) x) ^ 2 / (1 - optGain c rate) := by
      positivity
    linarith
  · rw [hw]
    constructor
    · intro h
      have h2 : (w - Regulation.law (optGain c rate) x) ^ 2 / (1 - optGain c rate) = 0 := by
        linarith
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
      · exact absurd h2 h1.ne'
    · intro h
      rw [h, sub_self]
      simp

/-! ## The cost of the whole playout -/

/-- The playout with the gains of the best law, from `s₀`, against the
target `x` observed with errors `ξ`. -/
def lqrRun (c : Weights) (rate u : ℝ) (x ξ : ℕ → ℝ) (s₀ : ℝ × ℝ) : ℕ → ℝ × ℝ :=
  playRun (optGainE c rate) (optGain c rate) u x ξ s₀

/-- The value bounds the pace: `v² ≤ 2 value / g`. -/
theorem pace_sq_le_value {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x : ℝ × ℝ) :
    x.2 ^ 2 ≤ 2 * Regulation.value g x / g := by
  have h2 : 0 < 2 - g := by linarith
  have h1 : 0 < 1 - g := by linarith
  rw [Regulation.value_eq_squares hg0 hg1, le_div_iff₀ hg0]
  set γ := g / (2 - g) with hγ
  set a := x.2 - γ * x.1 with ha
  have hsplit : x.2 ^ 2 ≤ 2 * a ^ 2 + 2 * γ ^ 2 * x.1 ^ 2 := by
    have : x.2 = a + γ * x.1 := by rw [ha]; ring
    rw [this]
    nlinarith [sq_nonneg (a - γ * x.1)]
  have hγg : γ ^ 2 * g ≤ Regulation.weight g / g := by
    have e1 : γ ^ 2 * g = g ^ 3 / (2 - g) ^ 2 := by
      rw [hγ]
      field_simp
    have e2 : Regulation.weight g / g = g ^ 3 / ((2 - g) ^ 2 * (1 - g)) := by
      unfold Regulation.weight
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [sq_nonneg (2 - g)])
  have hx1 : 0 ≤ x.1 ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hγg hx1]

/-- When the value of the starting state is at most `g u² / 2`, the pace
limit never binds: the limited law moves the state as the law does. -/
theorem stepLimited_iterate_eq_step {g u : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {x : ℝ × ℝ}
    (hx : 2 * Regulation.value g x ≤ g * u ^ 2) (hu : 0 ≤ u) (k : ℕ) :
    (Regulation.stepLimited g u)^[k] x = (Regulation.step g)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set y := (Regulation.step g)^[k] x with hy
    have hval : Regulation.value g (Regulation.step g y) ≤ Regulation.value g x := by
      rw [hy, ← Function.iterate_succ_apply' (Regulation.step g) k x,
        Regulation.value_iterate hg0 hg1]
      have hv := Regulation.value_nonneg hg0 hg1 x
      have h1 : (1 - g) ^ k.succ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hv
      linarith
    have hpace := pace_sq_le_value hg0 hg1 (Regulation.step g y)
    have hstep2 : (Regulation.step g y).2 = y.2 + Regulation.law g y := by
      simp [Regulation.step, Regulation.next]
    have hsq : (y.2 + Regulation.law g y) ^ 2 ≤ u ^ 2 := by
      rw [← hstep2]
      calc (Regulation.step g y).2 ^ 2 ≤ 2 * Regulation.value g (Regulation.step g y) / g := hpace
        _ ≤ 2 * Regulation.value g x / g := by gcongr
        _ ≤ u ^ 2 := by rw [div_le_iff₀ hg0]; linarith
    obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hsq hu
    simp only [Regulation.stepLimited, Regulation.step, Regulation.next, min_eq_right h2,
      max_eq_right h1, Prod.fst_zero, Prod.snd_zero, add_zero]
    refine Prod.ext ?_ rfl
    ring

/-- Against a target observed exactly that advances one frame per sample,
the distance behind it and the pace of the playout follow
`Regulation.stepLimited`. -/
theorem lqrRun_stepLimited (c : Weights) (rate u : ℝ) {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + 1) (s₀ : ℝ × ℝ) (k : ℕ) :
    (x k - (lqrRun c rate u x 0 s₀ k).1, (lqrRun c rate u x 0 s₀ k).2)
      = (Regulation.stepLimited (optGain c rate) u)^[k] (x 0 - s₀.1, s₀.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, hx k]
    have h := lqrPlayStep_stepLimited c rate u (x k) (lqrRun c rate u x 0 s₀ k)
    simp only [lqrRun, playRun, Pi.zero_apply, add_zero] at h ⊢
    exact h

/-- **No sequence of changes of pace costs less.** Against a target observed
exactly that
advances one frame per sample, when the value of the starting state
`e₀ = (x 0 - s₀.1, s₀.2)` is at most `optGain · u² / 2`, the speed bound
never binds: the playout's distance behind the target and pace are those of
the law (`Regulation.run` with `Regulation.lawful`), its changes of pace are
the law's, its cost over all samples is the value of `e₀`, and no sequence
`w` of changes of pace, within the speed bound or not, whose costs add up,
costs less. By `sampleCost_eq`, each of these costs is `sampleCost` divided by
`c.roughness · rate` when the weights and `rate` are positive. -/
theorem lqr_playout_optimal (c : Weights) (rate u : ℝ) (hu : 0 ≤ u) {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + 1) (s₀ : ℝ × ℝ)
    (hval : 2 * Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2) ≤ optGain c rate * u ^ 2) :
    (∀ k, (x k - (lqrRun c rate u x 0 s₀ k).1, (lqrRun c rate u x 0 s₀ k).2)
      = Regulation.run (x 0 - s₀.1, s₀.2)
          (Regulation.lawful (optGain c rate) (x 0 - s₀.1, s₀.2)) k) ∧
    (∀ k, (lqrRun c rate u x 0 s₀ (k + 1)).2 - (lqrRun c rate u x 0 s₀ k).2
      = Regulation.lawful (optGain c rate) (x 0 - s₀.1, s₀.2) k) ∧
    HasSum (fun k => Regulation.cost (optGain c rate)
        (x k - (lqrRun c rate u x 0 s₀ k).1, (lqrRun c rate u x 0 s₀ k).2)
        ((lqrRun c rate u x 0 s₀ (k + 1)).2 - (lqrRun c rate u x 0 s₀ k).2))
      (Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2)) ∧
    ∀ w : ℕ → ℝ,
      Summable (fun k => Regulation.cost (optGain c rate)
        (Regulation.run (x 0 - s₀.1, s₀.2) w k) (w k)) →
      Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2)
        ≤ ∑' k, Regulation.cost (optGain c rate) (Regulation.run (x 0 - s₀.1, s₀.2) w k) (w k) := by
  have hg0 := optGain_pos c rate
  have hg1 := optGain_lt_one c rate
  set g := optGain c rate with hg
  set e₀ : ℝ × ℝ := (x 0 - s₀.1, s₀.2) with he₀
  have hstate : ∀ k, (x k - (lqrRun c rate u x 0 s₀ k).1, (lqrRun c rate u x 0 s₀ k).2)
      = Regulation.run e₀ (Regulation.lawful g e₀) k := by
    intro k
    rw [lqrRun_stepLimited c rate u hx s₀ k, stepLimited_iterate_eq_step hg0 hg1 hval hu,
      Regulation.run_lawful]
  have hpace : ∀ k, (lqrRun c rate u x 0 s₀ (k + 1)).2 - (lqrRun c rate u x 0 s₀ k).2
      = Regulation.lawful g e₀ k := by
    intro k
    have h1 := congrArg Prod.snd (hstate (k + 1))
    have h0 := congrArg Prod.snd (hstate k)
    simp only at h1 h0
    rw [h1, h0]
    change (Regulation.next (Regulation.run e₀ (Regulation.lawful g e₀) k)
      (Regulation.lawful g e₀ k) 0).2 - _ = _
    simp only [Regulation.next, Prod.snd_zero, add_zero]
    ring
  refine ⟨hstate, hpace, ?_, fun w hw => Regulation.total_cost_ge hg0 hg1 e₀ w hw⟩
  have hfun : (fun k => Regulation.cost g
        (x k - (lqrRun c rate u x 0 s₀ k).1, (lqrRun c rate u x 0 s₀ k).2)
        ((lqrRun c rate u x 0 s₀ (k + 1)).2 - (lqrRun c rate u x 0 s₀ k).2))
      = fun k => Regulation.cost g (Regulation.run e₀ (Regulation.lawful g e₀) k)
          (Regulation.lawful g e₀ k) := by
    funext k
    rw [hstate k, hpace k]
  rw [hfun]
  exact Regulation.total_cost_law hg0 hg1 e₀

/-! ## Bounds under a moving and noisy target -/

/-- The bound on the distance behind the target that a playout with gains
`g` on the pace and `gE` on the distance keeps, for speed bound `u`, steps
of the target within `δ` of one frame and errors of observation within `η`:
`(2 - g) u / gE` is the distance at which the law asks for the full speed
bound. -/
def trackBound (g gE u δ η : ℝ) : ℝ := (2 - g) * u / gE + η + δ + u

/-- The bound on the change of speed at a sample where the distance behind
the target is at most `B`. -/
def roughBound (g gE u η B : ℝ) : ℝ := gE * (B + η) + g * u

/-- **One step of the distance behind a moving, noisy target.** With the
pace within `u`, a step `1 + d` of the target with `|d| ≤ δ ≤ u` and an
error of observation `|ξ| ≤ η`, the distance after the step is at most the
larger of `trackBound` and the distance before it less `u - δ`. -/
theorem abs_track_step_le {gE g u δ η E v d ξ : ℝ} (hgE : 0 < gE) (hg1 : g ≤ 1) (hu : 0 ≤ u)
    (hv : |v| ≤ u) (hd : |d| ≤ δ) (hξ : |ξ| ≤ η) :
    |E + d - clampPace u (v + (gE * (E + ξ) - g * v))|
      ≤ max (trackBound g gE u δ η) (|E| - (u - δ)) := by
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  obtain ⟨hξ1, hξ2⟩ := abs_le.mp hξ
  set θ := (2 - g) * u / gE with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg (mul_nonneg (by linarith) hu) hgE.le
  have hgθ : gE * θ = (2 - g) * u := by
    rw [hθ]
    field_simp
  set M := trackBound g gE u δ η with hM
  have hMθ : M = θ + η + δ + u := rfl
  have hmax1 : M ≤ max M (|E| - (u - δ)) := le_max_left _ _
  have hmax2 : |E| - (u - δ) ≤ max M (|E| - (u - δ)) := le_max_right _ _
  have hE1 := le_abs_self E
  have hE2 := neg_abs_le E
  have hgv : -((1 - g) * u) ≤ (1 - g) * v ∧ (1 - g) * v ≤ (1 - g) * u :=
    ⟨by nlinarith, by nlinarith⟩
  set a := v + (gE * (E + ξ) - g * v) with ha
  have ha' : a = (1 - g) * v + gE * (E + ξ) := by rw [ha]; ring
  rcases le_or_gt θ (E + ξ) with h1 | h1
  · -- far behind: the pace is held at the upper bound
    have hga : gE * θ ≤ gE * (E + ξ) := mul_le_mul_of_nonneg_left h1 hgE.le
    have hua : u ≤ a := by rw [ha']; linarith [hgv.1]
    have hc : clampPace u a = u := by
      unfold clampPace
      rw [min_eq_left hua, max_eq_right (by linarith)]
    rw [hc, abs_le]
    constructor <;> linarith
  · rcases le_or_gt (E + ξ) (-θ) with h2 | h2
    · -- far ahead: the pace is held at the lower bound
      have hga : gE * (E + ξ) ≤ gE * (-θ) := mul_le_mul_of_nonneg_left h2 hgE.le
      have hua : a ≤ -u := by rw [ha']; nlinarith [hgv.2]
      have hc : clampPace u a = -u := by
        unfold clampPace
        rw [min_eq_right (by linarith), max_eq_left hua]
      rw [hc, abs_le]
      constructor <;> linarith
    · -- near: the step moves the distance by at most `δ + u`
      have hcl := abs_clampPace_le hu a
      obtain ⟨hc1, hc2⟩ := abs_le.mp hcl
      rw [abs_le]
      constructor <;> linarith

/-- One step of the change of speed is at most what the law asks for. -/
theorem abs_pace_step_le {gE g u η E v ξ : ℝ} (hgE : 0 ≤ gE) (hg0 : 0 ≤ g) (hv : |v| ≤ u)
    (hξ : |ξ| ≤ η) :
    |clampPace u (v + (gE * (E + ξ) - g * v)) - v| ≤ roughBound g gE u η |E| := by
  have hcv : clampPace u v = v := clampPace_of_abs_le hv
  calc |clampPace u (v + (gE * (E + ξ) - g * v)) - v|
      = |clampPace u (v + (gE * (E + ξ) - g * v)) - clampPace u v| := by rw [hcv]
    _ ≤ |v + (gE * (E + ξ) - g * v) - v| := abs_clampPace_sub_le _ _ _
    _ = |gE * (E + ξ) - g * v| := by ring_nf
    _ ≤ |gE * (E + ξ)| + |g * v| := abs_sub _ _
    _ = gE * |E + ξ| + g * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg hgE, abs_of_nonneg hg0]
    _ ≤ gE * (|E| + η) + g * u := by
        have := (abs_add_le E ξ).trans (add_le_add_right hξ _)
        gcongr
    _ = roughBound g gE u η |E| := rfl

/-- The pace of the playout stays within the speed bound. -/
theorem abs_lqrRun_pace_le (c : Weights) (rate : ℝ) {u : ℝ} (hu : 0 ≤ u) (x ξ : ℕ → ℝ)
    {s₀ : ℝ × ℝ} (hs₀ : |s₀.2| ≤ u) (k : ℕ) : |(lqrRun c rate u x ξ s₀ k).2| ≤ u := by
  cases k with
  | zero => exact hs₀
  | succ k => exact abs_clampPace_le hu _

/-- The distance behind the target after a step of the playout. -/
theorem lqrRun_err_succ (c : Weights) (rate u : ℝ) (x ξ : ℕ → ℝ) (s₀ : ℝ × ℝ) (k : ℕ) :
    x (k + 1) - (lqrRun c rate u x ξ s₀ (k + 1)).1
      = (x k - (lqrRun c rate u x ξ s₀ k).1) + (x (k + 1) - x k - 1)
        - clampPace u ((lqrRun c rate u x ξ s₀ k).2
          + (optGainE c rate * ((x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k)
            - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)) := by
  simp only [lqrRun, playRun, playStep]
  ring_nf

/-- The pace after a step of the playout. -/
theorem lqrRun_pace_succ (c : Weights) (rate u : ℝ) (x ξ : ℕ → ℝ) (s₀ : ℝ × ℝ) (k : ℕ) :
    (lqrRun c rate u x ξ s₀ (k + 1)).2
      = clampPace u ((lqrRun c rate u x ξ s₀ k).2
          + (optGainE c rate * ((x k - (lqrRun c rate u x ξ s₀ k).1) + ξ k)
            - optGain c rate * (lqrRun c rate u x ξ s₀ k).2)) := by
  simp only [lqrRun, playRun, playStep]
  ring_nf

/-- The number of samples after which a distance `e` behind the target, which
falls by `u - δ` a sample while it exceeds `M`, is within `M`. -/
def samplesToBound (e M u δ : ℝ) : ℕ := ⌈(e - M) / (u - δ)⌉₊

/-- A sequence within `B` everywhere and within `A ≤ B` from sample `N₀` on
has a sum of squares over the first `n` samples of at most
`n A² + N₀ B²`. -/
theorem sum_range_sq_le {f : ℕ → ℝ} {A B : ℝ} {N₀ : ℕ}
    (hlate : ∀ k, N₀ ≤ k → |f k| ≤ A) (hall : ∀ k, |f k| ≤ B) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k ^ 2 ≤ n * A ^ 2 + N₀ * B ^ 2 := by
  have hpt : ∀ k, f k ^ 2 ≤ A ^ 2 + (if k < N₀ then B ^ 2 else 0) := by
    intro k
    split_ifs with h
    · have : f k ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hall k) 2
      nlinarith [sq_nonneg A]
    · have : f k ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlate k (not_lt.mp h)) 2
      linarith
  have hite : ∑ k ∈ Finset.range n, (if k < N₀ then B ^ 2 else 0) ≤ N₀ * B ^ 2 := by
    rw [← Finset.sum_filter]
    calc ∑ k ∈ (Finset.range n).filter (· < N₀), B ^ 2 ≤ ∑ _k ∈ Finset.range N₀, B ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg B
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          exact hk.2
      _ = N₀ * B ^ 2 := by simp
  calc ∑ k ∈ Finset.range n, f k ^ 2
      ≤ ∑ k ∈ Finset.range n, (A ^ 2 + (if k < N₀ then B ^ 2 else 0)) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = n * A ^ 2 + ∑ k ∈ Finset.range n, (if k < N₀ then B ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ n * A ^ 2 + N₀ * B ^ 2 := by linarith

/-- **Roughness and tracking stay controlled.** Let the target's steps differ
from one frame by at most `δ ≤ u` (`|x (k + 1) - x k - 1| ≤ δ`), let the
speaker observe the target with errors of at most `η` (`|ξ k| ≤ η`), and let
the playout start with its pace within `u`. Write `g = optGain c rate`,
`gE = optGainE c rate`, `M = trackBound g gE u δ η`, `E k` for the distance
behind the target at sample `k` and `B = max M |E 0|`. Then at every sample

* the step is within the speed bound `u`;
* the distance behind the target is at most `M`, or the starting distance
  less `u - δ` per sample, whichever is larger: it falls by at least `u - δ`
  a sample until it is within `M`, and stays within `M` after;
* the change of speed is at most `roughBound g gE u η |E k|`, which is
  `gE (|E k| + η) + g u`;

and when `δ < u`, over the first `n` samples, with
`N₀ = samplesToBound |E 0| M u δ`, the mean squared distance is at most
`M² + N₀ B² / n` and the mean squared change of speed at most
`roughBound g gE u η M² + N₀ roughBound g gE u η B² / n`. -/
theorem lqr_roughness_and_tracking_bound (c : Weights) (rate : ℝ) {u δ η : ℝ} (hu : 0 ≤ u)
    (hδu : δ ≤ u) {x ξ : ℕ → ℝ} (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ)
    (hξ : ∀ k, |ξ k| ≤ η) {s₀ : ℝ × ℝ} (hs₀ : |s₀.2| ≤ u) :
    (∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).1 - (lqrRun c rate u x ξ s₀ k).1 - 1| ≤ u) ∧
    (∀ k, |x k - (lqrRun c rate u x ξ s₀ k).1|
      ≤ max (trackBound (optGain c rate) (optGainE c rate) u δ η)
        (|x 0 - s₀.1| - k * (u - δ))) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
      ≤ roughBound (optGain c rate) (optGainE c rate) u η |x k - (lqrRun c rate u x ξ s₀ k).1|) ∧
    (δ < u → ∀ n : ℕ, 0 < n →
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (x k - (lqrRun c rate u x ξ s₀ k).1) ^ 2
          ≤ trackBound (optGain c rate) (optGainE c rate) u δ η ^ 2
            + samplesToBound |x 0 - s₀.1| (trackBound (optGain c rate) (optGainE c rate) u δ η)
                u δ
              * max (trackBound (optGain c rate) (optGainE c rate) u δ η) |x 0 - s₀.1| ^ 2 / n ∧
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ((lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2) ^ 2
        ≤ roughBound (optGain c rate) (optGainE c rate) u η
              (trackBound (optGain c rate) (optGainE c rate) u δ η) ^ 2
          + samplesToBound |x 0 - s₀.1| (trackBound (optGain c rate) (optGainE c rate) u δ η)
                u δ
              * roughBound (optGain c rate) (optGainE c rate) u η
                  (max (trackBound (optGain c rate) (optGainE c rate) u δ η) |x 0 - s₀.1|) ^ 2
              / n) := by
  set g := optGain c rate with hg
  set gE := optGainE c rate with hgE
  have hg0 : 0 < g := optGain_pos c rate
  have hg1 : g < 1 := optGain_lt_one c rate
  have hgE0 : 0 < gE := optGainE_pos c rate
  set M := trackBound g gE u δ η with hM
  set E : ℕ → ℝ := fun k => x k - (lqrRun c rate u x ξ s₀ k).1 with hE
  set e0 := |x 0 - s₀.1| with he0
  have hv := abs_lqrRun_pace_le c rate hu x ξ hs₀
  -- the distance behind the target, sample by sample
  have hstepE : ∀ k, |E (k + 1)| ≤ max M (|E k| - (u - δ)) := by
    intro k
    simp only [hE]
    rw [lqrRun_err_succ]
    exact abs_track_step_le hgE0 hg1.le hu (hv k) (hx k) (hξ k)
  have hEk : ∀ k : ℕ, |E k| ≤ max M (e0 - k * (u - δ)) := by
    intro k
    induction k with
    | zero =>
      simp only [hE, he0, CharP.cast_eq_zero, zero_mul, sub_zero]
      exact le_max_right _ _
    | succ k ih =>
      refine (hstepE k).trans (max_le (le_max_left _ _) ?_)
      have hw : 0 ≤ u - δ := by linarith
      push_cast
      rcases le_max_iff.mp ih with h | h
      · have : |E k| - (u - δ) ≤ M := by linarith
        exact this.trans (le_max_left _ _)
      · have : |E k| - (u - δ) ≤ e0 - (k + 1) * (u - δ) := by linarith
        exact this.trans (le_max_right _ _)
  have hrough : ∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
      ≤ roughBound g gE u η |E k| := by
    intro k
    rw [lqrRun_pace_succ]
    exact abs_pace_step_le hgE0.le hg0.le (hv k) (hξ k)
  refine ⟨fun k => abs_step_sub_one_le hu _, hEk, hrough, fun hδu' n hn => ?_⟩
  -- after `samplesToBound` samples the distance is within `M`
  set N₀ := samplesToBound e0 M u δ with hN₀
  have hw : 0 < u - δ := by linarith
  have hlate : ∀ k, N₀ ≤ k → |E k| ≤ M := by
    intro k hk
    have h1 : (e0 - M) / (u - δ) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have h2 : e0 - M ≤ k * (u - δ) := by rwa [div_le_iff₀ hw] at h1
    have h3 : e0 - k * (u - δ) ≤ M := by linarith
    exact (hEk k).trans (max_le (le_refl _) h3)
  have hall : ∀ k, |E k| ≤ max M e0 := by
    intro k
    refine (hEk k).trans (max_le_max (le_refl _) ?_)
    have : (0 : ℝ) ≤ k * (u - δ) := mul_nonneg (Nat.cast_nonneg k) hw.le
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrb_mono : ∀ a b : ℝ, a ≤ b → roughBound g gE u η a ≤ roughBound g gE u η b := by
    intro a b hab
    simp only [roughBound]
    nlinarith
  constructor
  · have hsum := sum_range_sq_le hlate hall n
    rw [inv_mul_le_iff₀ hn']
    have : (n : ℝ) * (M ^ 2 + N₀ * max M e0 ^ 2 / n) = n * M ^ 2 + N₀ * max M e0 ^ 2 := by
      field_simp
    rw [this]
    exact hsum
  · have hlate' : ∀ k, N₀ ≤ k →
        |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
          ≤ roughBound g gE u η M := fun k hk =>
      (hrough k).trans (hrb_mono _ _ (hlate k hk))
    have hall' : ∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
        ≤ roughBound g gE u η (max M e0) := fun k =>
      (hrough k).trans (hrb_mono _ _ (hall k))
    have hsum := sum_range_sq_le hlate' hall' n
    rw [inv_mul_le_iff₀ hn']
    have : (n : ℝ) * (roughBound g gE u η M ^ 2
          + N₀ * roughBound g gE u η (max M e0) ^ 2 / n)
        = n * roughBound g gE u η M ^ 2 + N₀ * roughBound g gE u η (max M e0) ^ 2 := by
      field_simp
    rw [this]
    exact hsum

/-! ## Tight unclamped LQR contraction and roughness bounds -/

section TightUnclamped

/-- Cauchy-Schwarz inequality for the Lyapunov bilinear form `Regulation.pairing`. -/
private theorem regulation_pairing_sq_le {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x y : ℝ × ℝ) :
    Regulation.pairing g x y ^ 2 ≤ Regulation.value g x * Regulation.value g y := by
  have hvx := Regulation.value_nonneg hg0 hg1 x
  rcases hvx.eq_or_lt with hx0 | hxpos
  · have h1 := Regulation.distance_le_value hg0 hg1 x
    have h2 := pace_sq_le_value hg0 hg1 x
    have hw := Regulation.weight_pos hg0 hg1
    have hwg : 0 < Regulation.weight g / g := div_pos hw hg0
    have hx1 : x.1 = 0 := by
      rw [← hx0] at h1
      have hsq0 : x.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg x.1]) (sq_nonneg x.1)
      exact sq_eq_zero_iff.mp hsq0
    have hx2 : x.2 = 0 := by
      rw [← hx0, mul_zero, zero_div] at h2
      have hsq0 : x.2 ^ 2 = 0 := le_antisymm h2 (sq_nonneg x.2)
      exact sq_eq_zero_iff.mp hsq0
    simp [Regulation.pairing, hx1, hx2, ← hx0]
  · set t := -Regulation.pairing g x y / Regulation.value g x
    have hnn := Regulation.value_nonneg hg0 hg1 (t * x.1 + y.1, t * x.2 + y.2)
    have hexp : Regulation.value g (t * x.1 + y.1, t * x.2 + y.2)
        = t ^ 2 * Regulation.value g x + 2 * t * Regulation.pairing g x y
          + Regulation.value g y := by
      simp only [Regulation.value, Regulation.pairing]
      ring
    have hsimp : t ^ 2 * Regulation.value g x + 2 * t * Regulation.pairing g x y
        + Regulation.value g y
        = Regulation.value g y - Regulation.pairing g x y ^ 2 / Regulation.value g x := by
      simp only [t]
      field_simp [hxpos.ne']
      ring
    rw [hexp, hsimp] at hnn
    have hdiv : Regulation.pairing g x y ^ 2 / Regulation.value g x ≤ Regulation.value g y := by
      linarith
    rwa [div_le_iff₀ hxpos, mul_comm] at hdiv

/-- Triangle inequality for the Lyapunov norm `√(Regulation.value g)`. -/
private theorem sqrt_value_add_le {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x y : ℝ × ℝ) :
    Real.sqrt (Regulation.value g (x.1 + y.1, x.2 + y.2))
      ≤ Real.sqrt (Regulation.value g x) + Real.sqrt (Regulation.value g y) := by
  have hvx := Regulation.value_nonneg hg0 hg1 x
  have hvy := Regulation.value_nonneg hg0 hg1 y
  have hcs := regulation_pairing_sq_le hg0 hg1 x y
  have hpair : Regulation.pairing g x y
      ≤ Real.sqrt (Regulation.value g x) * Real.sqrt (Regulation.value g y) := by
    rw [← Real.sqrt_mul hvx]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Regulation.value_add, add_sq, Real.sq_sqrt hvx, Real.sq_sqrt hvy]
  linarith

/-- Exact Lyapunov value of a pure position-drift perturbation `(d, 0)`. -/
private theorem value_unit_err (g d : ℝ) :
    Regulation.value g (d, 0) = g ^ 3 / ((2 - g) * (1 - g)) * d ^ 2 := by
  simp only [Regulation.value]
  ring

/-- Exact Lyapunov value of an observation-noise perturbation `(-ξ, ξ)`. -/
private theorem value_unit_noise {g : ℝ} (hg1 : g < 1) (ξ : ℝ) :
    Regulation.value g (-ξ, ξ) = g / (1 - g) * ξ ^ 2 := by
  have h1 : 1 - g ≠ 0 := by linarith
  have h2 : 2 - g ≠ 0 := by linarith
  simp only [Regulation.value, Regulation.gainE]
  field_simp
  ring

/-- Diagonal upper bound on `Regulation.value g (E, v)`. -/
private theorem value_le_two_diag {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (E v : ℝ) :
    Regulation.value g (E, v) ≤ 2 * (g ^ 3 / ((2 - g) * (1 - g)) * E ^ 2 + g * v ^ 2) := by
  have hneg := Regulation.value_nonneg hg0 hg1 (E, -v)
  have hsum : Regulation.value g (E, v) + Regulation.value g (E, -v)
      = 2 * (g ^ 3 / ((2 - g) * (1 - g)) * E ^ 2 + g * v ^ 2) := by
    simp only [Regulation.value]
    ring
  linarith

/-- Linear upper bound `√(1 - g) ≤ 1 - g / 2` for `0 < g < 1`. -/
private theorem sqrt_one_sub_le {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    Real.sqrt (1 - g) ≤ 1 - g / 2 :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Bound on `|Regulation.law g x|` from `Regulation.cost_law`: `|law g x| ≤ √g · √(value g x)`. -/
private theorem abs_law_le_sqrt_mul {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x : ℝ × ℝ) :
    |Regulation.law g x| ≤ Real.sqrt g * Real.sqrt (Regulation.value g x) := by
  have hcost := Regulation.cost_law hg0 hg1 x
  have hw := Regulation.weight_pos hg0 hg1
  have hsq : Regulation.law g x ^ 2 ≤ g * Regulation.value g x := by
    unfold Regulation.cost at hcost
    nlinarith [sq_nonneg x.1]
  rw [← Real.sqrt_mul hg0.le]
  exact Real.abs_le_sqrt hsq

/-- Bound on `|x.2|` from `pace_sq_le_value`: `|x.2| ≤ √(2 / g) · √(value g x)`. -/
private theorem abs_pace_le_sqrt_mul {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x : ℝ × ℝ) :
    |x.2| ≤ Real.sqrt (2 / g) * Real.sqrt (Regulation.value g x) := by
  have hp := pace_sq_le_value hg0 hg1 x
  rw [← Real.sqrt_mul (by positivity)]
  have hmul : x.2 ^ 2 ≤ 2 / g * Regulation.value g x := by
    calc x.2 ^ 2 ≤ 2 * Regulation.value g x / g := hp
      _ = 2 / g * Regulation.value g x := by ring
  exact Real.abs_le_sqrt hmul

/-- Bound on `|x.1|` from `Regulation.distance_le_value`:
`|x.1| ≤ √(g / weight g) · √(value g x)`. -/
private theorem abs_err_le_sqrt_mul {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x : ℝ × ℝ) :
    |x.1| ≤ Real.sqrt (g / Regulation.weight g) * Real.sqrt (Regulation.value g x) := by
  have hd := Regulation.distance_le_value hg0 hg1 x
  have hw := Regulation.weight_pos hg0 hg1
  rw [← Real.sqrt_mul (by positivity)]
  have hmul : x.1 ^ 2 ≤ g / Regulation.weight g * Regulation.value g x := by
    have hwg : 0 < Regulation.weight g / g := div_pos hw hg0
    have h1 := (le_div_iff₀' hwg).mpr hd
    calc x.1 ^ 2 ≤ Regulation.value g x / (Regulation.weight g / g) := h1
      _ = g / Regulation.weight g * Regulation.value g x := by field_simp
  exact Real.abs_le_sqrt hmul

/-- **Steady-state invariant Lyapunov radius** (`tightLyapRadius`): the ellipsoid
`{x | √(Regulation.value g x) ≤ tightLyapRadius g δ η}` is invariant under unclamped LQR steps
driven by target step-drift `|d| ≤ δ` and observation noise `|ξ| ≤ η`. -/
def tightLyapRadius (g δ η : ℝ) : ℝ :=
  2 * (Real.sqrt (g / ((2 - g) * (1 - g))) * δ
    + Regulation.gainE g / Real.sqrt (g * (1 - g)) * η)

/-- **Unclamped steady-state pace band** (`tightPaceBand`): maximum offset `|off_k|` inside the
invariant Lyapunov ellipsoid, scaling as `O(δ + g η)` with no dependence on `u`. When
`tightPaceBand g δ η ≤ u`, pace clamping never triggers. -/
def tightPaceBand (g δ η : ℝ) : ℝ :=
  2 * Real.sqrt (2 / ((2 - g) * (1 - g))) * δ
    + 2 * Real.sqrt 2 * g / ((2 - g) * Real.sqrt (1 - g)) * η

/-- **Unclamped steady-state tracking-error band** (`tightErrBand`): maximum tracking error
`|x k - pos k|` inside the invariant Lyapunov ellipsoid, equal to
`2 √(2 - g) / g · δ + 2 η`. -/
def tightErrBand (g δ η : ℝ) : ℝ :=
  2 * Real.sqrt (2 - g) / g * δ + 2 * η

/-- **True unclamped steady-state pace-change bound** (`tightRoughBound`): maximum `|off_{k+1} -
off_k|` inside the invariant Lyapunov ellipsoid, scaling as `O(g δ + gE η)` with zero `2 u`
saturation term. -/
def tightRoughBound (g δ η : ℝ) : ℝ :=
  2 * g / Real.sqrt ((2 - g) * (1 - g)) * δ
    + (2 / Real.sqrt (1 - g) + 1) * Regulation.gainE g * η

/-- `tightLyapRadius` is nonnegative for `0 < g < 1`, `0 ≤ δ`, `0 ≤ η`. -/
theorem tightLyapRadius_nonneg {g δ η : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) : 0 ≤ tightLyapRadius g δ η := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 2 - g := by linarith
  unfold tightLyapRadius Regulation.gainE
  positivity

/-- `tightPaceBand` equals `√(2 / g) · tightLyapRadius` for `0 < g < 1`. -/
theorem tightPaceBand_eq {g δ η : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    tightPaceBand g δ η = Real.sqrt (2 / g) * tightLyapRadius g δ η := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 2 - g := by linarith
  have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
  have hs1 : Real.sqrt (1 - g) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have h2g : 2 - g ≠ 0 := h2.ne'
  unfold tightPaceBand tightLyapRadius Regulation.gainE
  have hterm1 : Real.sqrt (2 / g) * Real.sqrt (g / ((2 - g) * (1 - g)))
      = Real.sqrt (2 / ((2 - g) * (1 - g))) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hg0.ne']
  have hterm2 : Real.sqrt (2 / g) * (g ^ 2 / (2 - g) / Real.sqrt (g * (1 - g)))
      = Real.sqrt 2 * g / ((2 - g) * Real.sqrt (1 - g)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul hg0.le]
    have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg0.le
    field_simp [hsg, hs1, h2g]
    nlinarith [hsq]
  calc 2 * Real.sqrt (2 / ((2 - g) * (1 - g))) * δ
        + 2 * Real.sqrt 2 * g / ((2 - g) * Real.sqrt (1 - g)) * η
      = 2 * (Real.sqrt (2 / g) * Real.sqrt (g / ((2 - g) * (1 - g))) * δ
          + Real.sqrt (2 / g) * (g ^ 2 / (2 - g) / Real.sqrt (g * (1 - g))) * η) := by
        rw [hterm1, hterm2]
        ring
    _ = _ := by ring

/-- `tightErrBand` equals `√(g / weight g) · tightLyapRadius` for `0 < g < 1`. -/
theorem tightErrBand_eq {g δ η : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    tightErrBand g δ η = Real.sqrt (g / Regulation.weight g) * tightLyapRadius g δ η := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 2 - g := by linarith
  have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
  have hs1 : Real.sqrt (1 - g) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hgw : Real.sqrt (g / Regulation.weight g)
      = (2 - g) * Real.sqrt (1 - g) / (g * Real.sqrt g) := by
    unfold Regulation.weight
    have hrew : g / (g ^ 4 / ((2 - g) ^ 2 * (1 - g))) = ((2 - g) ^ 2 * (1 - g)) / g ^ 3 := by
      field_simp [hg0.ne', h1.ne', h2.ne']
    rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2.le,
      show g ^ 3 = g ^ 2 * g by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg0.le]
  have hterm1 : (2 - g) * Real.sqrt (1 - g) / (g * Real.sqrt g)
      * Real.sqrt (g / ((2 - g) * (1 - g))) = Real.sqrt (2 - g) / g := by
    rw [Real.sqrt_div hg0.le, Real.sqrt_mul h2.le]
    have hsq : Real.sqrt (2 - g) * Real.sqrt (2 - g) = 2 - g := Real.mul_self_sqrt h2.le
    have hs2 : Real.sqrt (2 - g) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    field_simp [hg0.ne', hsg, hs1, hs2]
    nlinarith [hsq]
  have hterm2 : (2 - g) * Real.sqrt (1 - g) / (g * Real.sqrt g)
      * (g ^ 2 / (2 - g) / Real.sqrt (g * (1 - g))) = 1 := by
    rw [Real.sqrt_mul hg0.le]
    have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg0.le
    field_simp [hg0.ne', hsg, hs1, h2.ne']
    nlinarith [hsq]
  unfold tightErrBand tightLyapRadius Regulation.gainE
  rw [hgw]
  calc 2 * Real.sqrt (2 - g) / g * δ + 2 * η
      = 2 * ((2 - g) * Real.sqrt (1 - g) / (g * Real.sqrt g)
            * Real.sqrt (g / ((2 - g) * (1 - g))) * δ
          + (2 - g) * Real.sqrt (1 - g) / (g * Real.sqrt g)
            * (g ^ 2 / (2 - g) / Real.sqrt (g * (1 - g))) * η) := by
        rw [hterm1, hterm2]
        ring
    _ = _ := by ring

/-- `tightRoughBound` equals `√g · tightLyapRadius + gainE g · η` for `0 < g < 1`. -/
theorem tightRoughBound_eq {g δ η : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    tightRoughBound g δ η = Real.sqrt g * tightLyapRadius g δ η + Regulation.gainE g * η := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 2 - g := by linarith
  have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
  have hs1 : Real.sqrt (1 - g) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs12 : Real.sqrt ((2 - g) * (1 - g)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h2 h1)).ne'
  have hterm1 : Real.sqrt g * Real.sqrt (g / ((2 - g) * (1 - g)))
      = g / Real.sqrt ((2 - g) * (1 - g)) := by
    rw [Real.sqrt_div hg0.le]
    field_simp [hs12]
    exact Real.sq_sqrt hg0.le
  have hterm2 : Real.sqrt g * (Regulation.gainE g / Real.sqrt (g * (1 - g)))
      = Regulation.gainE g / Real.sqrt (1 - g) := by
    rw [Real.sqrt_mul hg0.le]
    field_simp [hsg, hs1]
  unfold tightRoughBound tightLyapRadius
  calc 2 * g / Real.sqrt ((2 - g) * (1 - g)) * δ
        + (2 / Real.sqrt (1 - g) + 1) * Regulation.gainE g * η
      = 2 * (Real.sqrt g * Real.sqrt (g / ((2 - g) * (1 - g))) * δ
          + Real.sqrt g * (Regulation.gainE g / Real.sqrt (g * (1 - g))) * η)
        + Regulation.gainE g * η := by
        rw [hterm1, hterm2]
        ring
    _ = _ := by ring

/-- **One-step unclamped Lyapunov contraction** (`unclamped_lyap_step`): inside any ellipsoid
`{x | √(value g x) ≤ R}` containing `tightLyapRadius g δ η` whose pace projection fits within `u`
(`√(2 / g) · R ≤ u`), the raw LQR pace update stays inside `[-u, u]` (clamping never triggers),
the Lyapunov norm contracts at rate `1 - g / 2` toward `tightLyapRadius g δ η`, and the pace
change is at most `√g · √(value g (E, v)) + gainE g · η`. -/
theorem unclamped_lyap_step {g u δ η R E v d ξ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hd : |d| ≤ δ) (hξ : |ξ| ≤ η) (hR : tightLyapRadius g δ η ≤ R)
    (hRu : Real.sqrt (2 / g) * R ≤ u) (hx : Real.sqrt (Regulation.value g (E, v)) ≤ R) :
    let v' := v + (Regulation.gainE g * (E + ξ) - g * v)
    |v'| ≤ u
      ∧ Real.sqrt (Regulation.value g (E + d - v', v'))
          ≤ (1 - g / 2) * Real.sqrt (Regulation.value g (E, v))
            + (g / 2) * tightLyapRadius g δ η
      ∧ Real.sqrt (Regulation.value g (E + d - v', v')) ≤ R
      ∧ |v' - v| ≤ Real.sqrt g * Real.sqrt (Regulation.value g (E, v))
          + Regulation.gainE g * η := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 2 - g := by linarith
  have hgE0 : 0 ≤ Regulation.gainE g := by unfold Regulation.gainE; positivity
  set v' := v + (Regulation.gainE g * (E + ξ) - g * v) with hv'
  set sx := Regulation.step g (E, v) with hsx
  have hsplit : (E + d - v', v')
      = ((sx.1 + d) + (-(Regulation.gainE g * ξ)),
         (sx.2 + 0) + (Regulation.gainE g * ξ)) := by
    simp only [hsx, Regulation.step, Regulation.next, Regulation.law, Prod.fst_zero, Prod.snd_zero,
      hv']
    refine Prod.ext ?_ ?_ <;> ring
  have hstep_norm : Real.sqrt (Regulation.value g sx)
      ≤ (1 - g / 2) * Real.sqrt (Regulation.value g (E, v)) := by
    rw [hsx, Regulation.value_step hg0 hg1, Real.sqrt_mul h1.le]
    exact mul_le_mul_of_nonneg_right (sqrt_one_sub_le hg0 hg1) (Real.sqrt_nonneg _)
  have hnorm_d : Real.sqrt (Regulation.value g (d, 0))
      ≤ Real.sqrt (g ^ 3 / ((2 - g) * (1 - g))) * δ := by
    rw [value_unit_err, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)
  have hnorm_ξ : Real.sqrt (Regulation.value g (-(Regulation.gainE g * ξ), Regulation.gainE g * ξ))
      ≤ Real.sqrt (g / (1 - g)) * (Regulation.gainE g * η) := by
    rw [value_unit_noise hg1, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg hgE0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ hgE0) (Real.sqrt_nonneg _)
  have hpert : Real.sqrt (g ^ 3 / ((2 - g) * (1 - g))) * δ
        + Real.sqrt (g / (1 - g)) * (Regulation.gainE g * η)
      = (g / 2) * tightLyapRadius g δ η := by
    unfold tightLyapRadius
    have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
    have hs1 : Real.sqrt (1 - g) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have ht1 : Real.sqrt (g ^ 3 / ((2 - g) * (1 - g)))
        = g * Real.sqrt (g / ((2 - g) * (1 - g))) := by
      rw [show g ^ 3 / ((2 - g) * (1 - g)) = g ^ 2 * (g / ((2 - g) * (1 - g))) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg0.le]
    have ht2 : Real.sqrt (g / (1 - g)) = g / Real.sqrt (g * (1 - g)) := by
      rw [Real.sqrt_div hg0.le, Real.sqrt_mul hg0.le]
      field_simp [hsg, hs1]
      exact Real.sq_sqrt hg0.le
    rw [ht1, ht2]
    ring
  have htri1 := sqrt_value_add_le hg0 hg1 (sx.1 + d, sx.2 + 0)
    (-(Regulation.gainE g * ξ), Regulation.gainE g * ξ)
  have htri2 := sqrt_value_add_le hg0 hg1 sx (d, 0)
  have hcontr : Real.sqrt (Regulation.value g (E + d - v', v'))
      ≤ (1 - g / 2) * Real.sqrt (Regulation.value g (E, v)) + (g / 2) * tightLyapRadius g δ η := by
    rw [hsplit]
    linarith
  have hinv : Real.sqrt (Regulation.value g (E + d - v', v')) ≤ R := by
    have h1g : 0 ≤ 1 - g / 2 := by linarith
    nlinarith
  have hv'_le : |v'| ≤ u :=
    (abs_pace_le_sqrt_mul hg0 hg1 (E + d - v', v')).trans
      ((mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)).trans hRu)
  have hpace_diff : |v' - v| ≤ Real.sqrt g * Real.sqrt (Regulation.value g (E, v))
      + Regulation.gainE g * η := by
    have heq : v' - v = Regulation.law g (E, v) + Regulation.gainE g * ξ := by
      simp only [hv', Regulation.law]
      ring
    rw [heq]
    calc |Regulation.law g (E, v) + Regulation.gainE g * ξ|
        ≤ |Regulation.law g (E, v)| + |Regulation.gainE g * ξ| := abs_add_le _ _
      _ = |Regulation.law g (E, v)| + Regulation.gainE g * |ξ| := by
          rw [abs_mul, abs_of_nonneg hgE0]
      _ ≤ Real.sqrt g * Real.sqrt (Regulation.value g (E, v)) + Regulation.gainE g * η :=
          add_le_add (abs_law_le_sqrt_mul hg0 hg1 (E, v)) (mul_le_mul_of_nonneg_left hξ hgE0)
  exact ⟨hv'_le, hcontr, hinv, hpace_diff⟩

/-- **Unclamped geometric warm-up contraction** (`unclamped_warmup_contraction`): starting from
any state `s₀` inside an unclamped Lyapunov ellipsoid of radius `R₀` (meaning
`√(2 / g) · max R₀ (tightLyapRadius g δ η) ≤ u`), pace clamping never triggers at any step `k`,
the Lyapunov norm contracts geometrically at rate `1 - g / 2` toward `tightLyapRadius g δ η`, and
every pace change satisfies `|off_{k+1} - off_k| ≤ tightRoughBound g δ η + √g (1 - g/2)^k (R₀ -
tightLyapRadius g δ η)⁺`. -/
theorem unclamped_warmup_contraction {g u δ η R₀ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    {x ξ : ℕ → ℝ} (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ η)
    {s₀ : ℝ × ℝ} (hs₀ : Real.sqrt (Regulation.value g (x 0 - s₀.1, s₀.2)) ≤ R₀)
    (hRu : Real.sqrt (2 / g) * max R₀ (tightLyapRadius g δ η) ≤ u) :
    let s := playRun (Regulation.gainE g) g u x ξ s₀
    (∀ k, Real.sqrt (Regulation.value g (x k - (s k).1, (s k).2))
      ≤ tightLyapRadius g δ η + (1 - g / 2) ^ k * max 0 (R₀ - tightLyapRadius g δ η)) ∧
    (∀ k, |(s k).2| ≤ u) ∧
    (∀ k, |(s (k + 1)).2 - (s k).2|
      ≤ tightRoughBound g δ η
        + Real.sqrt g * (1 - g / 2) ^ k * max 0 (R₀ - tightLyapRadius g δ η)) := by
  set s := playRun (Regulation.gainE g) g u x ξ s₀ with hs
  set R_V := tightLyapRadius g δ η with hRV
  set R := max R₀ R_V with hR
  set C := max 0 (R₀ - R_V) with hC
  have h1g0 : 0 ≤ 1 - g / 2 := by linarith
  have h1g1 : 1 - g / 2 ≤ 1 := by linarith
  have hC0 : 0 ≤ C := le_max_left _ _
  have hR_eq : R_V + C = R := by
    simp only [hR, hC]
    rcases le_total R₀ R_V with hle | hle
    · rw [max_eq_right hle, max_eq_left (by linarith), add_zero]
    · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
  have hgeom : ∀ k, Real.sqrt (Regulation.value g (x k - (s k).1, (s k).2))
      ≤ R_V + (1 - g / 2) ^ k * C := by
    intro k
    induction k with
    | zero =>
      simp only [hs, playRun, pow_zero, one_mul]
      have hle : R₀ ≤ R_V + C := by rw [hR_eq]; exact le_max_left _ _
      exact hs₀.trans hle
    | succ k ih =>
      have hk_R : Real.sqrt (Regulation.value g (x k - (s k).1, (s k).2)) ≤ R := by
        have hpow : (1 - g / 2) ^ k ≤ 1 := pow_le_one₀ h1g0 h1g1
        have : R_V + (1 - g / 2) ^ k * C ≤ R_V + C := by nlinarith
        exact ih.trans (this.trans_eq hR_eq)
      obtain ⟨hv', hcontr, -, -⟩ := unclamped_lyap_step hg0 hg1 (hx k) (hξ k)
        (le_max_right R₀ R_V) hRu hk_R
      have hcl : clampPace u ((s k).2 + (Regulation.gainE g * (x k + ξ k - (s k).1)
          - g * (s k).2))
          = (s k).2 + (Regulation.gainE g * ((x k - (s k).1) + ξ k) - g * (s k).2) := by
        have heq : (s k).2 + (Regulation.gainE g * (x k + ξ k - (s k).1) - g * (s k).2)
            = (s k).2 + (Regulation.gainE g * ((x k - (s k).1) + ξ k) - g * (s k).2) := by ring
        rw [heq]
        exact clampPace_of_abs_le hv'
      have hst : (x (k + 1) - (s (k + 1)).1, (s (k + 1)).2)
          = ((x k - (s k).1) + (x (k + 1) - x k - 1)
              - ((s k).2 + (Regulation.gainE g * ((x k - (s k).1) + ξ k) - g * (s k).2)),
            (s k).2 + (Regulation.gainE g * ((x k - (s k).1) + ξ k) - g * (s k).2)) := by
        have hstep : s (k + 1) = playStep (Regulation.gainE g) g u (x k + ξ k) (s k) := rfl
        rw [hstep]
        simp only [playStep, hcl]
        refine Prod.ext ?_ rfl
        ring
      rw [hst]
      calc Real.sqrt (Regulation.value g _)
          ≤ (1 - g / 2) * Real.sqrt (Regulation.value g (x k - (s k).1, (s k).2))
              + (g / 2) * R_V := hcontr
        _ ≤ (1 - g / 2) * (R_V + (1 - g / 2) ^ k * C) + (g / 2) * R_V := by nlinarith
        _ = R_V + (1 - g / 2) ^ (k + 1) * C := by rw [pow_succ']; ring
  have hk_le_R : ∀ k, Real.sqrt (Regulation.value g (x k - (s k).1, (s k).2)) ≤ R := fun k => by
    have hpow : (1 - g / 2) ^ k ≤ 1 := pow_le_one₀ h1g0 h1g1
    exact (hgeom k).trans (by rw [← hR_eq]; nlinarith)
  refine ⟨hgeom, fun k => (abs_pace_le_sqrt_mul hg0 hg1 (x k - (s k).1, (s k).2)).trans
    ((mul_le_mul_of_nonneg_left (hk_le_R k) (Real.sqrt_nonneg _)).trans hRu), fun k => ?_⟩
  obtain ⟨hv', -, -, hdiff⟩ := unclamped_lyap_step hg0 hg1 (hx k) (hξ k)
    (le_max_right R₀ R_V) hRu (hk_le_R k)
  have hcl : (s (k + 1)).2
      = (s k).2 + (Regulation.gainE g * ((x k - (s k).1) + ξ k) - g * (s k).2) := by
    simp only [hs, playRun, playStep]
    have heq : (s k).2 + (Regulation.gainE g * (x k + ξ k - (s k).1) - g * (s k).2)
        = (s k).2 + (Regulation.gainE g * ((x k - (s k).1) + ξ k) - g * (s k).2) := by ring
    rw [heq]
    exact clampPace_of_abs_le hv'
  rw [hcl, tightRoughBound_eq hg0 hg1]
  have h1 := hdiff
  have h2 := mul_le_mul_of_nonneg_left (hgeom k) (Real.sqrt_nonneg g)
  linarith

/-- **Unclamped steady-state invariant band and tight roughness bound**
(`unclamped_invariant_and_tightRoughBound`): whenever `tightPaceBand g δ η ≤ u` and the starting
state lies inside the steady-state Lyapunov ellipsoid `√(value g (x 0 - s₀.1, s₀.2)) ≤
tightLyapRadius g δ η`, the playout stays strictly inside the invariant band at every sample `k`:
tracking error `|x k - pos k| ≤ tightErrBand g δ η`, pace `|off k| ≤ tightPaceBand g δ η ≤ u`
(clamping never fires), and pace change `|off (k + 1) - off k| ≤ tightRoughBound g δ η` with no
`2 u` term. -/
theorem unclamped_invariant_and_tightRoughBound {g u δ η : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hu : tightPaceBand g δ η ≤ u) {x ξ : ℕ → ℝ}
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ η) {s₀ : ℝ × ℝ}
    (hs₀ : Real.sqrt (Regulation.value g (x 0 - s₀.1, s₀.2)) ≤ tightLyapRadius g δ η) :
    let s := playRun (Regulation.gainE g) g u x ξ s₀
    (∀ k, Real.sqrt (Regulation.value g (x k - (s k).1, (s k).2)) ≤ tightLyapRadius g δ η) ∧
    (∀ k, |x k - (s k).1| ≤ tightErrBand g δ η) ∧
    (∀ k, |(s k).2| ≤ tightPaceBand g δ η) ∧
    (∀ k, |(s (k + 1)).2 - (s k).2| ≤ tightRoughBound g δ η) := by
  have hRu : Real.sqrt (2 / g) * max (tightLyapRadius g δ η) (tightLyapRadius g δ η) ≤ u := by
    rw [max_self, ← tightPaceBand_eq hg0 hg1]
    exact hu
  obtain ⟨hgeom, -, hrough⟩ := unclamped_warmup_contraction hg0 hg1 hx hξ hs₀ hRu
  have hzero : max (0 : ℝ) (tightLyapRadius g δ η - tightLyapRadius g δ η) = 0 := by simp
  have hlyap : ∀ k, Real.sqrt (Regulation.value g
      (x k - (playRun (Regulation.gainE g) g u x ξ s₀ k).1,
        (playRun (Regulation.gainE g) g u x ξ s₀ k).2)) ≤ tightLyapRadius g δ η := fun k => by
    simpa [hzero] using hgeom k
  refine ⟨hlyap, fun k => ?_, fun k => ?_, fun k => by simpa [hzero] using hrough k⟩
  · rw [tightErrBand_eq hg0 hg1]
    exact (abs_err_le_sqrt_mul hg0 hg1
      (x k - (playRun (Regulation.gainE g) g u x ξ s₀ k).1,
        (playRun (Regulation.gainE g) g u x ξ s₀ k).2)).trans
      (mul_le_mul_of_nonneg_left (hlyap k) (Real.sqrt_nonneg _))
  · rw [tightPaceBand_eq hg0 hg1]
    exact (abs_pace_le_sqrt_mul hg0 hg1
      (x k - (playRun (Regulation.gainE g) g u x ξ s₀ k).1,
        (playRun (Regulation.gainE g) g u x ξ s₀ k).2)).trans
      (mul_le_mul_of_nonneg_left (hlyap k) (Real.sqrt_nonneg _))

/-- **`lqrRun` steady-state invariant band and tight roughness bound**
(`lqrRun_unclamped_invariant_and_tightRoughBound`): specializes
`unclamped_invariant_and_tightRoughBound` to `lqrRun c rate u x ξ s₀` with `g = optGain c rate`. -/
theorem lqrRun_unclamped_invariant_and_tightRoughBound (c : Weights) (rate : ℝ) {u δ η : ℝ}
    (hu : tightPaceBand (optGain c rate) δ η ≤ u) {x ξ : ℕ → ℝ}
    (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ η) {s₀ : ℝ × ℝ}
    (hs₀ : Real.sqrt (Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2))
      ≤ tightLyapRadius (optGain c rate) δ η) :
    (∀ k, |x k - (lqrRun c rate u x ξ s₀ k).1| ≤ tightErrBand (optGain c rate) δ η) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ k).2| ≤ tightPaceBand (optGain c rate) δ η) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
      ≤ tightRoughBound (optGain c rate) δ η) := by
  have h := unclamped_invariant_and_tightRoughBound (optGain_pos c rate) (optGain_lt_one c rate)
    hu hx hξ hs₀
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Coordinate-box entry into the unclamped invariant band** (`lqrRun_unclamped_of_box`):
initial tracking error `|x 0 - s₀.1| ≤ B_e0` and pace `|s₀.2| ≤ B_v0` satisfying the diagonal
bound `2 (g³ / ((2 - g)(1 - g)) B_e0² + g B_v0²) ≤ tightLyapRadius g δ η ^ 2` enter the steady-
state invariant band directly without evaluating cross terms of `Regulation.value`. -/
theorem lqrRun_unclamped_of_box (c : Weights) (rate : ℝ) {u δ η B_e0 B_v0 : ℝ}
    (hu : tightPaceBand (optGain c rate) δ η ≤ u)
    {x ξ : ℕ → ℝ} (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ) (hξ : ∀ k, |ξ k| ≤ η) {s₀ : ℝ × ℝ}
    (hE0 : |x 0 - s₀.1| ≤ B_e0) (hv0 : |s₀.2| ≤ B_v0)
    (hbox : 2 * (optGain c rate ^ 3 / ((2 - optGain c rate) * (1 - optGain c rate)) * B_e0 ^ 2
        + optGain c rate * B_v0 ^ 2)
      ≤ tightLyapRadius (optGain c rate) δ η ^ 2) :
    (∀ k, |x k - (lqrRun c rate u x ξ s₀ k).1| ≤ tightErrBand (optGain c rate) δ η) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ k).2| ≤ tightPaceBand (optGain c rate) δ η) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
      ≤ tightRoughBound (optGain c rate) δ η) := by
  have hg0 := optGain_pos c rate
  have hg1 := optGain_lt_one c rate
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hx 0)
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ 0)
  have h1 : 0 < 1 - optGain c rate := by linarith
  have h2 : 0 < 2 - optGain c rate := by linarith
  have hE2 : (x 0 - s₀.1) ^ 2 ≤ B_e0 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hE0 2
  have hv2 : s₀.2 ^ 2 ≤ B_v0 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv0 2
  have hval : Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2)
      ≤ tightLyapRadius (optGain c rate) δ η ^ 2 := by
    refine (value_le_two_diag hg0 hg1 _ _).trans (le_trans ?_ hbox)
    have hcoeff : 0 ≤ optGain c rate ^ 3 / ((2 - optGain c rate) * (1 - optGain c rate)) := by
      positivity
    nlinarith
  have hs₀ : Real.sqrt (Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2))
      ≤ tightLyapRadius (optGain c rate) δ η :=
    Real.sqrt_le_iff.mpr ⟨tightLyapRadius_nonneg hg0 hg1 hδ hη, hval⟩
  exact lqrRun_unclamped_invariant_and_tightRoughBound c rate hu hx hξ hs₀

/-- **`lqrRun` unclamped geometric warm-up contraction** (`lqrRun_unclamped_warmup_contraction`):
specializes `unclamped_warmup_contraction` to `lqrRun c rate u x ξ s₀`. -/
theorem lqrRun_unclamped_warmup_contraction (c : Weights) (rate : ℝ) {u δ η R₀ : ℝ}
    {x ξ : ℕ → ℝ} (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ)
    (hξ : ∀ k, |ξ k| ≤ η) {s₀ : ℝ × ℝ}
    (hs₀ : Real.sqrt (Regulation.value (optGain c rate) (x 0 - s₀.1, s₀.2)) ≤ R₀)
    (hRu : Real.sqrt (2 / optGain c rate) * max R₀ (tightLyapRadius (optGain c rate) δ η) ≤ u) :
    (∀ k, Real.sqrt (Regulation.value (optGain c rate)
        (x k - (lqrRun c rate u x ξ s₀ k).1, (lqrRun c rate u x ξ s₀ k).2))
      ≤ tightLyapRadius (optGain c rate) δ η
        + (1 - optGain c rate / 2) ^ k * max 0 (R₀ - tightLyapRadius (optGain c rate) δ η)) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ k).2| ≤ u) ∧
    (∀ k, |(lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2|
      ≤ tightRoughBound (optGain c rate) δ η
        + Real.sqrt (optGain c rate) * (1 - optGain c rate / 2) ^ k
          * max 0 (R₀ - tightLyapRadius (optGain c rate) δ η)) :=
  unclamped_warmup_contraction (optGain_pos c rate) (optGain_lt_one c rate) hx hξ hs₀ hRu

/-- **Explicit 48 kHz rational verification of the unclamped invariant band and tight roughness
bound** (`tightRoughBound_48k_cert`): for every `g ∈ (1316 / 10⁶, 1317 / 10⁶)` (matching both
`lowLatencyWeights` and `lipSyncWeights` at `48 kHz`), with `u = 1 / 1000`, `δ = 1 / 4000`, and
`η = 1 / 1000`:
* `gainE g ∈ (86 / 10⁸, 87 / 10⁸)`;
* `tightPaceBand g (1 / 4000) (1 / 1000) ≤ 51 / 100000 < 1 / 1000 = u` (strictly unclamped with
  nearly `2×` margin);
* `tightErrBand g (1 / 4000) (1 / 1000) ≤ 3 / 5` (`0.6` samples);
* `tightRoughBound g (1 / 4000) (1 / 1000) ≤ 1 / 2000000` (hence `≤ 1 / 100000`), and
* `2 * 48000 ^ 2 * tightRoughBound g (1 / 4000) (1 / 1000) ^ 2 * 100 ≤ 1 / 8` (hence `≤ 1`). -/
theorem tightRoughBound_48k_cert {g : ℝ} (hg_lo : 1316 / 1000000 < g)
    (hg_hi : g < 1317 / 1000000) :
    (86 / 100000000 < Regulation.gainE g ∧ Regulation.gainE g < 87 / 100000000) ∧
    tightPaceBand g (1 / 4000) (1 / 1000) ≤ 51 / 100000 ∧
    tightPaceBand g (1 / 4000) (1 / 1000) < 1 / 1000 ∧
    tightErrBand g (1 / 4000) (1 / 1000) ≤ 3 / 5 ∧
    tightRoughBound g (1 / 4000) (1 / 1000) ≤ 1 / 2000000 ∧
    2 * (48000 : ℝ) ^ 2 * tightRoughBound g (1 / 4000) (1 / 1000) ^ 2 * 100 ≤ 1 / 8 := by
  have hg0 : 0 < g := by linarith
  have h1g : 0 < 1 - g := by linarith
  have h2g : 0 < 2 - g := by linarith
  have hgE : 86 / 100000000 < Regulation.gainE g ∧ Regulation.gainE g < 87 / 100000000 := by
    unfold Regulation.gainE
    constructor
    · rw [lt_div_iff₀ h2g]; nlinarith
    · rw [div_lt_iff₀ h2g]; nlinarith
  have hprod_lo : (199 / 100 : ℝ) < (2 - g) * (1 - g) := by nlinarith
  have hs1g_lo : (9 / 10 : ℝ) ≤ Real.sqrt (1 - g) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs12_lo : (7 / 5 : ℝ) ≤ Real.sqrt ((2 - g) * (1 - g)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs2_hi : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs2g_hi : Real.sqrt (2 - g) ≤ 142 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsratio_hi : Real.sqrt (2 / ((2 - g) * (1 - g))) ≤ 101 / 100 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hpace : tightPaceBand g (1 / 4000) (1 / 1000) ≤ 51 / 100000 := by
    unfold tightPaceBand
    have hterm1 : 2 * Real.sqrt (2 / ((2 - g) * (1 - g))) * (1 / 4000) ≤ 101 / 200000 := by
      linarith
    have hden : (9 / 10 : ℝ) ≤ (2 - g) * Real.sqrt (1 - g) := by nlinarith
    have hnum : 2 * Real.sqrt 2 * g ≤ 2 * (3 / 2) * (1317 / 1000000) := by nlinarith
    have hterm2 : 2 * Real.sqrt 2 * g / ((2 - g) * Real.sqrt (1 - g)) * (1 / 1000)
        ≤ 2 * (3 / 2) * (1317 / 1000000) / (9 / 10) * (1 / 1000) := by
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num) hden
      linarith
    linarith
  have herr : tightErrBand g (1 / 4000) (1 / 1000) ≤ 3 / 5 := by
    unfold tightErrBand
    have hdiv : 2 * Real.sqrt (2 - g) / g ≤ 2 * (142 / 100) / (1316 / 1000000) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hg_lo.le
    linarith
  have hrough : tightRoughBound g (1 / 4000) (1 / 1000) ≤ 1 / 2000000 := by
    unfold tightRoughBound
    have hterm1 : 2 * g / Real.sqrt ((2 - g) * (1 - g)) * (1 / 4000)
        ≤ 2 * (1317 / 1000000) / (7 / 5) * (1 / 4000) := by
      have hdiv := div_le_div₀ (by positivity) (by linarith : 2 * g ≤ 2 * (1317 / 1000000))
        (by norm_num) hs12_lo
      linarith
    have hinv : 2 / Real.sqrt (1 - g) ≤ 2 / (9 / 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs1g_lo
    have hterm2 : (2 / Real.sqrt (1 - g) + 1) * Regulation.gainE g * (1 / 1000)
        ≤ (2 / (9 / 10) + 1) * (87 / 100000000) * (1 / 1000) := by
      have hgE0 : 0 ≤ Regulation.gainE g := by linarith [hgE.1]
      have hpos : 0 ≤ 2 / Real.sqrt (1 - g) + 1 := by positivity
      have hmul : (2 / Real.sqrt (1 - g) + 1) * Regulation.gainE g
          ≤ (2 / (9 / 10) + 1) * (87 / 100000000) :=
        mul_le_mul (by linarith) hgE.2.le hgE0 (by norm_num)
      linarith
    linarith
  have hrough0 : 0 ≤ tightRoughBound g (1 / 4000) (1 / 1000) := by
    unfold tightRoughBound
    have hgE0 : 0 ≤ Regulation.gainE g := by linarith [hgE.1]
    positivity
  have hcost : 2 * (48000 : ℝ) ^ 2 * tightRoughBound g (1 / 4000) (1 / 1000) ^ 2 * 100 ≤ 1 / 8 := by
    have hsq : tightRoughBound g (1 / 4000) (1 / 1000) ^ 2 ≤ (1 / 2000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hrough0 hrough 2
    nlinarith
  exact ⟨hgE, hpace, by linarith, herr, hrough, hcost⟩

end TightUnclamped

end Unisono.Solutions.Optimal.V2

end
