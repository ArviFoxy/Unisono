/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Frequency-tracking clock estimation, reference broadcasts and the graph BLUE

Three estimators of host clock offsets. Each is computable: a finite sequence of field
operations, generic over the field, so it runs on exact rationals. Each has a proved accuracy.
The clocks are the `Unisono.Spec.Clock`s of the world; `RateBounds C ρ κ L` says that the rate `ρ`
of clock `C` (its derivative, in clock seconds per second of true time) stays within `κ` of one
and changes by at most `L` per second, and `RateBounds.of_logRate` derives it from bounds on the
logarithm of the rate.

## Two-window frequency-tracking estimator

On a link from host `i` to host `j`, a probe exchange gives four stamps (`ExchangeStamps`), an
offset sample of `C_j - C_i` and a time tag on `i`'s clock. The estimator keeps the exchange of
least measured round-trip time of an older and of a newer window (`minRttSelect`,
`TwoWindowClockEst.ofWindows`), estimates the rate of `C_j` against `C_i` from the slope between
the two samples (`twoWindowRateEst`), and carries the newer sample to the current reading of `i`'s
clock (`twoWindowOffsetEst`). The target is `C_j(t) - C_i(t) - asymOffset bF bB`: the asymmetry of
the least delays `bF` (from `i` to `j`) and `bB` (back) cannot be observed on the link.

* `ProbeExchange.exists_offset_decomp`: one offset sample equals the clock offset at a true time
  inside the exchange plus half the difference of the one-way delays, up to
  `κ |fwd - bwd| / 2 + L δ² / (2 (1 - κ))` for an exchange of span `δ`.
* `abs_extrapolation_le`: carrying the offset forward linearly in `i`'s clock costs a term of
  second order in the time spans, `2 L (t - τ₂) (t - τ₁) (1 + 2κ) / (1 - κ)`.
* `twoWindowOffsetEst_error_le`: with clean exchanges (one-way delays at most `ε` above the least
  delays) in windows of length `W`, the error is at most
  `3 ε + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²`; a constant rate error costs nothing.
* `TwoWindowClockEst.offsetAt_error_le`: the same with least round-trip selection inside each
  window, given one clean exchange per window:
  `6 ε + 3 κ |bF - bB| + 12 κ δ + 3 L δ² + (21/5) L W²`.
* `measure_no_clean_probe_in_window_le`: for independent probe rounds of any laws, each clean
  with probability at least `p`, a window of `N` rounds holds no clean round with probability at
  most `(1 - p) ^ N`, which is at most `exp (-(N p))` and tends to zero as `N` grows.

## Reference broadcasts

* `rbs_cancels_shared_tx`: the difference of the arrival stamps of one broadcast at two hosts
  does not depend on the shared transmit delay of the sender; only the last-hop delays remain.
* `unicast_includes_tx`, `rbs_variance_lt_unicast`: a unicast stamp difference contains the whole
  transmit delay, and its variance exceeds the broadcast's by the transmit delays' variances.
* `combinedVariance_lt_of_lt`, `variance_weighted_mean_eq`: combined with an independent peer
  exchange by inverse-variance weighting, the broadcast estimate still beats the unicast one.

## The graph BLUE

Edges `e` of a measurement graph measure `θ (tgt e) - θ (src e)` with independent errors of
variances `1 / w e`; the offset of a reference host `r` is fixed at zero. The best linear unbiased
estimator (BLUE) solves the normal equations of the weighted least-squares fit, a grounded
Laplacian system.

* `graphBlueShift`: `n` Jacobi sweeps from zero; `graphBlueShift_dist_le` bounds the largest error
  over the hosts by `‖J 0‖ ρⁿ / (1 - ρ)` when every host has edges to `r` carrying at least
  `1 - ρ` of its weighted degree (`exists_contraction_rate`); `existsUnique_grounded` gives the
  exact solution.
* `graphBlue_variance_le`, `graphBlue_variance_le_of_indep`: Gauss–Markov on the graph; every
  linear unbiased estimator of `∑ v, c v * θ v` has at least the variance of the BLUE, which is
  `∑ v, c v * ψ v` for the solution `ψ` of `L ψ = c` (`linVariance_blueCoeff`);
  `graphBlue_integral_eq` shows the BLUE is unbiased.
* `triangleBlue_var_eq`, `triangleBlue_var_le`, `triangleBlue_lt_star`: on three hosts the BLUE
  of the speaker offset `θ₂ - θ₁` has variance `(w₀₁ + w₀₂) / (w₀₁ w₀₂ + w₀₁ w₁₂ + w₀₂ w₁₂)`,
  strictly below the star estimator's `1 / w₀₁ + 1 / w₀₂` whenever `w₁₂ > 0`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec

/-! ## Clock rates -/

/-- Bounds on a host clock. The reading `C.read` has derivative `ρ`, the clock's rate in clock
seconds per second of true time; the rate stays within `κ` of one; and it changes by at most `L`
per second of true time. -/
structure RateBounds (C : Clock) (ρ : ℝ → ℝ) (κ L : ℝ) : Prop where
  /-- The rate is the derivative of the reading. -/
  hasDerivAt : ∀ x, HasDerivAt C.read (ρ x) x
  /-- The rate stays within `κ` of one. -/
  abs_rate_sub_one_le : ∀ x, |ρ x - 1| ≤ κ
  /-- The rate changes by at most `L` per second of true time. -/
  abs_rate_sub_le : ∀ x y, |ρ x - ρ y| ≤ L * |x - y|

namespace RateBounds

variable {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ}

/-- The bound `κ` on the rate's distance from one is nonnegative. -/
theorem kappa_nonneg (h : RateBounds C ρ κ L) : 0 ≤ κ :=
  (abs_nonneg _).trans (h.abs_rate_sub_one_le 0)

/-- The bound `L` on the rate's change is nonnegative. -/
theorem drift_nonneg (h : RateBounds C ρ κ L) : 0 ≤ L := by
  have h1 := h.abs_rate_sub_le 1 0
  norm_num at h1
  exact (abs_nonneg _).trans h1

/-- Over any interval the clock advances by the elapsed true time, up to `κ` times it. -/
theorem abs_read_sub_sub_le (h : RateBounds C ρ κ L) (x y : ℝ) :
    |C.read x - C.read y - (x - y)| ≤ κ * |x - y| := by
  have hd : ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun z => C.read z - z) (ρ z - 1) Set.univ z :=
    fun z _ => ((h.hasDerivAt z).sub (hasDerivAt_id' z)).hasDerivWithinAt
  have hb : ∀ z ∈ (Set.univ : Set ℝ), ‖ρ z - 1‖ ≤ κ := fun z _ => by
    rw [Real.norm_eq_abs]; exact h.abs_rate_sub_one_le z
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc |C.read x - C.read y - (x - y)| = |(C.read x - x) - (C.read y - y)| := by
        congr 1; ring
    _ ≤ κ * |x - y| := key

/-- Second-order expansion: over an interval the clock advances by its rate at the start times
the elapsed true time, up to `L` times the square of the elapsed time. -/
theorem abs_read_sub_sub_mul_le (h : RateBounds C ρ κ L) (x y : ℝ) :
    |C.read x - C.read y - ρ y * (x - y)| ≤ L * (x - y) ^ 2 := by
  have hd : ∀ z ∈ Set.uIcc y x,
      HasDerivWithinAt (fun z => C.read z - ρ y * z) (ρ z - ρ y) (Set.uIcc y x) z := by
    intro z _
    have h1 : HasDerivAt (fun z => C.read z - ρ y * z) (ρ z - ρ y * 1) z :=
      (h.hasDerivAt z).sub ((hasDerivAt_id' z).const_mul (ρ y))
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  have hb : ∀ z ∈ Set.uIcc y x, ‖ρ z - ρ y‖ ≤ L * |x - y| := by
    intro z hz
    rw [Real.norm_eq_abs]
    calc |ρ z - ρ y| ≤ L * |z - y| := h.abs_rate_sub_le z y
      _ ≤ L * |x - y| :=
        mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hz) h.drift_nonneg
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc y x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc |C.read x - C.read y - ρ y * (x - y)|
      = |(C.read x - ρ y * x) - (C.read y - ρ y * y)| := by congr 1; ring
    _ ≤ L * |x - y| * |x - y| := key
    _ = L * (x - y) ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

/-- The readings at `m + d` and `m - d` average to the reading at `m`, up to `L d²`. -/
theorem abs_read_add_read_sub_two_mul_le (h : RateBounds C ρ κ L) (m d : ℝ) :
    |C.read (m + d) + C.read (m - d) - 2 * C.read m| ≤ 2 * L * d ^ 2 := by
  have h1 := h.abs_read_sub_sub_mul_le (m + d) m
  have h2 := h.abs_read_sub_sub_mul_le (m - d) m
  have e1 : m + d - m = d := by ring
  have e2 : m - d - m = -d := by ring
  rw [e1] at h1
  rw [e2, neg_sq] at h2
  calc |C.read (m + d) + C.read (m - d) - 2 * C.read m|
      = |(C.read (m + d) - C.read m - ρ m * d) + (C.read (m - d) - C.read m - ρ m * -d)| := by
        congr 1; ring
    _ ≤ L * d ^ 2 + L * d ^ 2 := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * L * d ^ 2 := by ring

/-- **Log-rate bounds give rate bounds.** If the clock's rate is `exp (ℓ x)`, with the log-rate
`ℓ` staying in `[-κ', κ']` and changing by at most `L'` per second, then the rate stays within
`exp κ' - 1` of one and changes by at most `exp κ' * L'` per second. -/
theorem of_logRate {ℓ : ℝ → ℝ} {κ' L' : ℝ}
    (hd : ∀ x, HasDerivAt C.read (Real.exp (ℓ x)) x) (hb : ∀ x, |ℓ x| ≤ κ')
    (hl : ∀ x y, |ℓ x - ℓ y| ≤ L' * |x - y|) :
    RateBounds C (fun x => Real.exp (ℓ x)) (Real.exp κ' - 1) (Real.exp κ' * L') where
  hasDerivAt := hd
  abs_rate_sub_one_le x := by
    have h := abs_le.1 (hb x)
    have h1 : Real.exp (-κ') ≤ Real.exp (ℓ x) := Real.exp_le_exp.2 h.1
    have h2 : Real.exp (ℓ x) ≤ Real.exp κ' := Real.exp_le_exp.2 h.2
    have h3 := Real.add_one_le_exp κ'
    have h4 := Real.add_one_le_exp (-κ')
    rw [abs_le]
    constructor <;> linarith
  abs_rate_sub_le x y := by
    have hκ' : 0 ≤ κ' := (abs_nonneg _).trans (hb 0)
    have hdexp : ∀ z ∈ Set.Icc (-κ') κ',
        HasDerivWithinAt Real.exp (Real.exp z) (Set.Icc (-κ') κ') z :=
      fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt
    have hbexp : ∀ z ∈ Set.Icc (-κ') κ', ‖Real.exp z‖ ≤ Real.exp κ' := by
      intro z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      exact Real.exp_le_exp.2 hz.2
    have hx := abs_le.1 (hb x)
    have hy := abs_le.1 (hb y)
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdexp hbexp
      (convex_Icc (-κ') κ') (⟨hy.1, hy.2⟩ : ℓ y ∈ Set.Icc (-κ') κ') ⟨hx.1, hx.2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    calc |Real.exp (ℓ x) - Real.exp (ℓ y)| ≤ Real.exp κ' * |ℓ x - ℓ y| := key
      _ ≤ Real.exp κ' * (L' * |x - y|) :=
        mul_le_mul_of_nonneg_left (hl x y) (Real.exp_pos κ').le
      _ = Real.exp κ' * L' * |x - y| := by ring

end RateBounds

/-! ## Probe exchanges -/

/-- The four stamps of a probe exchange between hosts `i` and `j`: host `i` stamps and sends a
probe (`s₁`, on `i`'s clock), the kernel of `j` stamps its arrival (`a₁`, on `j`'s clock), host
`j` stamps and sends a reply (`s₂`, on `j`'s clock), and the kernel of `i` stamps the reply's
arrival (`a₂`, on `i`'s clock). -/
structure ExchangeStamps (K : Type*) where
  /-- The send stamp of the probe, on `i`'s clock. -/
  s₁ : K
  /-- The arrival stamp of the probe, on `j`'s clock. -/
  a₁ : K
  /-- The send stamp of the reply, on `j`'s clock. -/
  s₂ : K
  /-- The arrival stamp of the reply, on `i`'s clock. -/
  a₂ : K

namespace ExchangeStamps

variable {K : Type*} [Field K]

/-- The offset sample of an exchange, the midpoint estimate of `C_j - C_i`:
`((a₁ - s₁) + (s₂ - a₂)) / 2`. -/
def offset (x : ExchangeStamps K) : K := ((x.a₁ - x.s₁) + (x.s₂ - x.a₂)) / 2

/-- The time tag of an exchange: the midpoint of `i`'s two stamps, on `i`'s clock. -/
def tag (x : ExchangeStamps K) : K := (x.s₁ + x.a₂) / 2

/-- The measured round-trip time of an exchange: the time `i` waited for the reply minus the
time `j` held the probe, `(a₂ - s₁) - (s₂ - a₁)`. -/
def rtt (x : ExchangeStamps K) : K := (x.a₂ - x.s₁) - (x.s₂ - x.a₁)

end ExchangeStamps

/-- A probe exchange in true time: host `i` sends the probe at `sendI`, the probe takes `fwd` to
reach `j`, host `j` sends the reply at `sendJ`, and the reply takes `bwd` to reach `i`. -/
structure ProbeExchange where
  /-- When host `i` stamps and sends the probe. -/
  sendI : ℝ
  /-- The one-way delay of the probe, from `i` to `j`. -/
  fwd : ℝ
  /-- When host `j` stamps and sends the reply. -/
  sendJ : ℝ
  /-- The one-way delay of the reply, from `j` to `i`. -/
  bwd : ℝ

namespace ProbeExchange

/-- The stamps that the clocks `Ci` of host `i` and `Cj` of host `j` give to an exchange. -/
def stamps (Ci Cj : Clock) (x : ProbeExchange) : ExchangeStamps ℝ :=
  ⟨Ci.read x.sendI, Cj.read (x.sendI + x.fwd), Cj.read x.sendJ, Ci.read (x.sendJ + x.bwd)⟩

/-- An exchange is well formed with span `δ` when its delays are nonnegative, `j` replies after
the probe reaches it, and the exchange lasts at most `δ` of true time. -/
structure WellFormed (x : ProbeExchange) (δ : ℝ) : Prop where
  /-- The probe's delay is nonnegative. -/
  fwd_nonneg : 0 ≤ x.fwd
  /-- The reply's delay is nonnegative. -/
  bwd_nonneg : 0 ≤ x.bwd
  /-- Host `j` replies after the probe reaches it. -/
  reply_after : x.sendI + x.fwd ≤ x.sendJ
  /-- The exchange lasts at most `δ`. -/
  span_le : x.sendJ + x.bwd - x.sendI ≤ δ

/-- An exchange is clean when each one-way delay exceeds the least delay of its direction (`bF`
from `i` to `j`, `bB` from `j` to `i`) by at most `ε`. -/
structure Clean (x : ProbeExchange) (bF bB ε : ℝ) : Prop where
  /-- The probe takes at least the least forward delay. -/
  fwd_ge : bF ≤ x.fwd
  /-- The probe's excess delay is at most `ε`. -/
  fwd_le : x.fwd ≤ bF + ε
  /-- The reply takes at least the least backward delay. -/
  bwd_ge : bB ≤ x.bwd
  /-- The reply's excess delay is at most `ε`. -/
  bwd_le : x.bwd ≤ bB + ε

/-- In a clean exchange the two excess delays differ by at most `ε`. -/
theorem Clean.abs_sub_sub_le {x : ProbeExchange} {bF bB ε : ℝ} (h : x.Clean bF bB ε) :
    |(x.fwd - x.bwd) - (bF - bB)| ≤ ε := by
  rw [abs_le]
  constructor <;> linarith [h.fwd_ge, h.fwd_le, h.bwd_ge, h.bwd_le]

/-- **The offset sample of one exchange.** For clocks whose rates stay within `κ < 1` of one and
change by at most `L` per second, there is a true time `τ` within the exchange at which `i`'s clock
reads the exchange's tag, and the offset sample equals `C_j(τ) - C_i(τ)` plus half the difference
of the one-way delays, up to `κ |fwd - bwd| / 2 + L δ² / (2 (1 - κ))`. -/
theorem exists_offset_decomp {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L δ : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {x : ProbeExchange} (hx : x.WellFormed δ) :
    ∃ τ ∈ Set.Icc x.sendI (x.sendJ + x.bwd), Ci.read τ = (x.stamps Ci Cj).tag ∧
      |(x.stamps Ci Cj).offset - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2|
        ≤ κ * |x.fwd - x.bwd| / 2 + L * δ ^ 2 / (2 * (1 - κ)) := by
  obtain ⟨t₁, d₁, t₂, d₂⟩ := x
  obtain ⟨hf, hb, hr, hs⟩ := hx
  simp only at hf hb hr hs
  simp only [stamps, ExchangeStamps.tag, ExchangeStamps.offset]
  have hle : t₁ ≤ t₂ + d₂ := by linarith
  have htag : (Ci.read t₁ + Ci.read (t₂ + d₂)) / 2 ∈ Set.Icc (Ci.read t₁) (Ci.read (t₂ + d₂)) := by
    have hmono : Ci.read t₁ ≤ Ci.read (t₂ + d₂) := Ci.strictMono.monotone hle
    constructor <;> linarith
  obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc hle Ci.continuous.continuousOn htag
  refine ⟨τ, hτ, hτeq, ?_⟩
  have hL := hi.drift_nonneg
  have hκ0 := hi.kappa_nonneg
  -- The average of `j`'s two stamps against `j`'s reading at their midpoint.
  have hqj := hj.abs_read_add_read_sub_two_mul_le ((t₁ + d₁ + t₂) / 2) ((t₂ - t₁ - d₁) / 2)
  rw [show (t₁ + d₁ + t₂) / 2 + (t₂ - t₁ - d₁) / 2 = t₂ by ring,
    show (t₁ + d₁ + t₂) / 2 - (t₂ - t₁ - d₁) / 2 = t₁ + d₁ by ring] at hqj
  -- The average of `i`'s two stamps against `i`'s reading at their midpoint.
  have hqi := hi.abs_read_add_read_sub_two_mul_le ((t₁ + t₂ + d₂) / 2) ((t₂ + d₂ - t₁) / 2)
  rw [show (t₁ + t₂ + d₂) / 2 + (t₂ + d₂ - t₁) / 2 = t₂ + d₂ by ring,
    show (t₁ + t₂ + d₂) / 2 - (t₂ + d₂ - t₁) / 2 = t₁ by ring] at hqi
  -- `τ` lies near the midpoint of `i`'s stamps.
  have hτi := hi.abs_read_sub_sub_le τ ((t₁ + t₂ + d₂) / 2)
  set u := |(t₁ + t₂ + d₂) / 2 - τ| with hu_def
  have hu : (1 - κ) * u ≤ L * ((t₂ + d₂ - t₁) / 2) ^ 2 := by
    have h1 : |Ci.read τ - Ci.read ((t₁ + t₂ + d₂) / 2)| ≤ L * ((t₂ + d₂ - t₁) / 2) ^ 2 := by
      rw [hτeq]
      calc |(Ci.read t₁ + Ci.read (t₂ + d₂)) / 2 - Ci.read ((t₁ + t₂ + d₂) / 2)|
          = |Ci.read (t₂ + d₂) + Ci.read t₁ - 2 * Ci.read ((t₁ + t₂ + d₂) / 2)| / 2 := by
            rw [← abs_two, ← abs_div, abs_two]
            congr 1; ring
        _ ≤ 2 * L * ((t₂ + d₂ - t₁) / 2) ^ 2 / 2 := by gcongr
        _ = L * ((t₂ + d₂ - t₁) / 2) ^ 2 := by ring
    have h2 : u ≤ |Ci.read τ - Ci.read ((t₁ + t₂ + d₂) / 2)| + κ * u := by
      have e : u = |τ - (t₁ + t₂ + d₂) / 2| := by rw [hu_def, abs_sub_comm]
      rw [e]
      calc |τ - (t₁ + t₂ + d₂) / 2|
          = |(Ci.read τ - Ci.read ((t₁ + t₂ + d₂) / 2))
              - (Ci.read τ - Ci.read ((t₁ + t₂ + d₂) / 2) - (τ - (t₁ + t₂ + d₂) / 2))| := by
            congr 1; ring
        _ ≤ |Ci.read τ - Ci.read ((t₁ + t₂ + d₂) / 2)|
              + |Ci.read τ - Ci.read ((t₁ + t₂ + d₂) / 2) - (τ - (t₁ + t₂ + d₂) / 2)| :=
            abs_sub _ _
        _ ≤ _ := by gcongr
    nlinarith
  -- `j`'s reading at the midpoint of its stamps against its reading at `τ`.
  have hτj := hj.abs_read_sub_sub_le ((t₁ + d₁ + t₂) / 2) τ
  have hmid : |(t₁ + d₁ + t₂) / 2 - τ| ≤ |d₁ - d₂| / 2 + u := by
    calc |(t₁ + d₁ + t₂) / 2 - τ| = |(d₁ - d₂) / 2 + ((t₁ + t₂ + d₂) / 2 - τ)| := by
          congr 1; ring
      _ ≤ |(d₁ - d₂) / 2| + u := abs_add_le _ _
      _ = |d₁ - d₂| / 2 + u := by rw [abs_div, abs_two]
  have hsplit : ((Cj.read (t₁ + d₁) - Ci.read t₁) + (Cj.read t₂ - Ci.read (t₂ + d₂))) / 2
        - (Cj.read τ - Ci.read τ) - (d₁ - d₂) / 2
      = (Cj.read t₂ + Cj.read (t₁ + d₁) - 2 * Cj.read ((t₁ + d₁ + t₂) / 2)) / 2
        + (Cj.read ((t₁ + d₁ + t₂) / 2) - Cj.read τ - ((t₁ + d₁ + t₂) / 2 - τ))
        + ((t₁ + t₂ + d₂) / 2 - τ) := by
    rw [hτeq]; ring
  have hbound : |((Cj.read (t₁ + d₁) - Ci.read t₁) + (Cj.read t₂ - Ci.read (t₂ + d₂))) / 2
        - (Cj.read τ - Ci.read τ) - (d₁ - d₂) / 2|
      ≤ L * ((t₂ - t₁ - d₁) / 2) ^ 2 + κ * (|d₁ - d₂| / 2 + u) + u := by
    rw [hsplit]
    have e1 : |(Cj.read t₂ + Cj.read (t₁ + d₁) - 2 * Cj.read ((t₁ + d₁ + t₂) / 2)) / 2|
        ≤ L * ((t₂ - t₁ - d₁) / 2) ^ 2 := by
      rw [abs_div, abs_two]
      linarith
    calc _ ≤ |(Cj.read t₂ + Cj.read (t₁ + d₁) - 2 * Cj.read ((t₁ + d₁ + t₂) / 2)) / 2|
            + |Cj.read ((t₁ + d₁ + t₂) / 2) - Cj.read τ - ((t₁ + d₁ + t₂) / 2 - τ)|
            + |(t₁ + t₂ + d₂) / 2 - τ| := abs_add_three _ _ _
      _ ≤ L * ((t₂ - t₁ - d₁) / 2) ^ 2 + κ * (|d₁ - d₂| / 2 + u) + u := by
        gcongr
        exact hτj.trans (mul_le_mul_of_nonneg_left hmid hκ0)
  refine hbound.trans ?_
  -- Both half-widths are at most `δ / 2`.
  have hh : ((t₂ - t₁ - d₁) / 2) ^ 2 ≤ δ ^ 2 / 4 := by
    have h0 : 0 ≤ (t₂ - t₁ - d₁) / 2 := by linarith
    have h1 : (t₂ - t₁ - d₁) / 2 ≤ δ / 2 := by linarith
    nlinarith
  have hh' : ((t₂ + d₂ - t₁) / 2) ^ 2 ≤ δ ^ 2 / 4 := by
    have h0 : 0 ≤ (t₂ + d₂ - t₁) / 2 := by linarith
    have h1 : (t₂ + d₂ - t₁) / 2 ≤ δ / 2 := by linarith
    nlinarith
  have h1κ : 0 < 1 - κ := by linarith
  have hu0 : 0 ≤ u := abs_nonneg _
  have key : (1 - κ) * (L * ((t₂ - t₁ - d₁) / 2) ^ 2 + (1 + κ) * u) ≤ L * δ ^ 2 / 2 := by
    have a1 : (1 - κ) * (L * ((t₂ - t₁ - d₁) / 2) ^ 2) ≤ (1 - κ) * (L * (δ ^ 2 / 4)) := by
      gcongr
    have a2 : (1 + κ) * ((1 - κ) * u) ≤ (1 + κ) * (L * (δ ^ 2 / 4)) := by
      have : (1 - κ) * u ≤ L * (δ ^ 2 / 4) := hu.trans (by gcongr)
      gcongr
    nlinarith
  have key' : L * ((t₂ - t₁ - d₁) / 2) ^ 2 + (1 + κ) * u ≤ L * δ ^ 2 / (2 * (1 - κ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

end ProbeExchange

/-! ## The two-window frequency-tracking estimator -/

section TwoWindow

variable {K : Type*} [Field K]

/-- The frequency estimate of the two-window estimator: the slope of the offset samples of the
older and the newer window against their tags. It estimates the rate of `C_j` relative to `C_i`,
minus one. -/
def twoWindowRateEst (old new : ExchangeStamps K) : K :=
  (new.offset - old.offset) / (new.tag - old.tag)

/-- The two-window frequency-tracking estimate of `C_j - C_i` at the reading `now` of `i`'s clock:
the newer window's offset sample, carried to `now` with the slope between the two windows. -/
def twoWindowOffsetEst (old new : ExchangeStamps K) (now : K) : K :=
  new.offset + twoWindowRateEst old new * (now - new.tag)

/-- The state of the two-window estimator for one link: the exchange kept from the older window
and the exchange kept from the newer window. -/
structure TwoWindowClockEst (K : Type*) where
  /-- The exchange kept from the older window. -/
  old : ExchangeStamps K
  /-- The exchange kept from the newer window. -/
  new : ExchangeStamps K

/-- The estimate of `C_j - C_i` of a two-window state at the reading `now` of `i`'s clock. -/
def TwoWindowClockEst.offsetAt (e : TwoWindowClockEst K) (now : K) : K :=
  twoWindowOffsetEst e.old e.new now

/-- The frequency estimate of a two-window state. -/
def TwoWindowClockEst.rate (e : TwoWindowClockEst K) : K :=
  twoWindowRateEst e.old e.new

/-- The exchange of least measured round-trip time in a window, or `none` for an empty window. -/
def minRttSelect [LinearOrder K] (window : List (ExchangeStamps K)) :
    Option (ExchangeStamps K) :=
  window.argmin ExchangeStamps.rtt

/-- The two-window state built from the exchanges of least round-trip time of an older and a
newer window, or `none` when either window is empty. -/
def TwoWindowClockEst.ofWindows [LinearOrder K] (oldWindow newWindow : List (ExchangeStamps K)) :
    Option (TwoWindowClockEst K) :=
  match minRttSelect oldWindow, minRttSelect newWindow with
  | some o, some n => some ⟨o, n⟩
  | _, _ => none

/-- The exchange that `minRttSelect` keeps lies in the window and has the least measured
round-trip time of the window. -/
theorem minRttSelect_spec [LinearOrder K] {window : List (ExchangeStamps K)}
    {c : ExchangeStamps K} (hc : c ∈ minRttSelect window) :
    c ∈ window ∧ ∀ k ∈ window, c.rtt ≤ k.rtt :=
  ⟨List.argmin_mem hc, fun _ hk => not_lt.1 (List.not_lt_of_mem_argmin hk hc)⟩

end TwoWindow

/-- The asymmetry of the least delays of a link, as an offset: half the excess of the least delay
`bB` from `j` to `i` over the least delay `bF` from `i` to `j`. No exchange of messages over the
link can observe it. -/
noncomputable def asymOffset (bF bB : ℝ) : ℝ := (bB - bF) / 2

/-- **Affine extrapolation of the clock offset.** Take true times `τ₁ < τ₂ ≤ t`, and let
`D = C_j - C_i`. Extrapolating `D` from `τ₁` and `τ₂` to `t` linearly in the readings of `i`'s
clock misses `D(t)` by at most `2 L (t - τ₂) (t - τ₁) (1 + 2κ) / (1 - κ)`: the error is of second
order in the time spans and has no term in `κ` times a time span. -/
theorem abs_extrapolation_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {τ₁ τ₂ t : ℝ} (h12 : τ₁ < τ₂) (h2t : τ₂ ≤ t) :
    |(Cj.read τ₂ - Ci.read τ₂) - (Cj.read t - Ci.read t)
        + (Ci.read t - Ci.read τ₂) / (Ci.read τ₂ - Ci.read τ₁)
          * ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁))|
      ≤ 2 * L * (t - τ₂) * (t - τ₁) * (1 + 2 * κ) / (1 - κ) := by
  have hL := hi.drift_nonneg
  have hκ0 := hi.kappa_nonneg
  have h1κ : 0 < 1 - κ := by linarith
  have ha0 : 0 ≤ t - τ₂ := by linarith
  have hb0 : 0 < τ₂ - τ₁ := by linarith
  -- Second-order expansions at `τ₂`.
  have hp₁ := hi.abs_read_sub_sub_mul_le t τ₂
  have hq₁ := hj.abs_read_sub_sub_mul_le t τ₂
  have hp₂ := hi.abs_read_sub_sub_mul_le τ₁ τ₂
  have hq₂ := hj.abs_read_sub_sub_mul_le τ₁ τ₂
  rw [show (τ₁ - τ₂) ^ 2 = (τ₂ - τ₁) ^ 2 by ring] at hp₂ hq₂
  -- First-order bounds on the spans of `i`'s clock.
  have hP := hi.abs_read_sub_sub_le t τ₂
  have hQ := hi.abs_read_sub_sub_le τ₂ τ₁
  rw [abs_of_nonneg ha0] at hP
  rw [abs_of_pos hb0] at hQ
  have hPlo : (1 - κ) * (t - τ₂) ≤ Ci.read t - Ci.read τ₂ := by
    have := (abs_le.1 hP).1; nlinarith
  have hPhi : Ci.read t - Ci.read τ₂ ≤ (1 + κ) * (t - τ₂) := by
    have := (abs_le.1 hP).2; nlinarith
  have hQlo : (1 - κ) * (τ₂ - τ₁) ≤ Ci.read τ₂ - Ci.read τ₁ := by
    have := (abs_le.1 hQ).1; nlinarith
  have hQhi : Ci.read τ₂ - Ci.read τ₁ ≤ (1 + κ) * (τ₂ - τ₁) := by
    have := (abs_le.1 hQ).2; nlinarith
  have hP0 : 0 ≤ Ci.read t - Ci.read τ₂ := le_trans (by positivity) hPlo
  have hQpos : 0 < Ci.read τ₂ - Ci.read τ₁ := lt_of_lt_of_le (by positivity) hQlo
  -- The rate difference is at most `2κ`.
  have hD' : |ρj τ₂ - ρi τ₂| ≤ 2 * κ := by
    calc |ρj τ₂ - ρi τ₂| = |(ρj τ₂ - 1) - (ρi τ₂ - 1)| := by congr 1; ring
      _ ≤ |ρj τ₂ - 1| + |ρi τ₂ - 1| := abs_sub _ _
      _ ≤ κ + κ := add_le_add (hj.abs_rate_sub_one_le τ₂) (hi.abs_rate_sub_one_le τ₂)
      _ = 2 * κ := by ring
  -- Name the remainders.
  set P := Ci.read t - Ci.read τ₂ with hP_def
  set Q := Ci.read τ₂ - Ci.read τ₁ with hQ_def
  set p₁ := Ci.read t - Ci.read τ₂ - ρi τ₂ * (t - τ₂) with hp₁_def
  set q₁ := Cj.read t - Cj.read τ₂ - ρj τ₂ * (t - τ₂) with hq₁_def
  set p₂ := Ci.read τ₁ - Ci.read τ₂ - ρi τ₂ * (τ₁ - τ₂) with hp₂_def
  set q₂ := Cj.read τ₁ - Cj.read τ₂ - ρj τ₂ * (τ₁ - τ₂) with hq₂_def
  set E := (Cj.read τ₂ - Ci.read τ₂) - (Cj.read t - Ci.read t)
      + P / Q * ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁)) with hE_def
  have hQE : Q * E = (ρj τ₂ - ρi τ₂) * (p₁ * (τ₂ - τ₁) + p₂ * (t - τ₂))
      - Q * (q₁ - p₁) - P * (q₂ - p₂) := by
    have hQne : Q ≠ 0 := hQpos.ne'
    rw [hE_def, mul_add, ← mul_assoc, mul_div_cancel₀ _ hQne]
    rw [hP_def, hQ_def, hp₁_def, hq₁_def, hp₂_def, hq₂_def]
    ring
  have hbound : |Q * E| ≤ 2 * L * (t - τ₂) * (τ₂ - τ₁) * ((t - τ₂) + (τ₂ - τ₁)) * (1 + 2 * κ) := by
    rw [hQE]
    have e1 : |(ρj τ₂ - ρi τ₂) * (p₁ * (τ₂ - τ₁) + p₂ * (t - τ₂))|
        ≤ 2 * κ * (L * (t - τ₂) ^ 2 * (τ₂ - τ₁) + L * (τ₂ - τ₁) ^ 2 * (t - τ₂)) := by
      rw [abs_mul]
      gcongr
      calc |p₁ * (τ₂ - τ₁) + p₂ * (t - τ₂)| ≤ |p₁ * (τ₂ - τ₁)| + |p₂ * (t - τ₂)| :=
            abs_add_le _ _
        _ = |p₁| * (τ₂ - τ₁) + |p₂| * (t - τ₂) := by
            rw [abs_mul, abs_mul, abs_of_pos hb0, abs_of_nonneg ha0]
        _ ≤ L * (t - τ₂) ^ 2 * (τ₂ - τ₁) + L * (τ₂ - τ₁) ^ 2 * (t - τ₂) := by gcongr
    have e2 : |Q * (q₁ - p₁)| ≤ (1 + κ) * (τ₂ - τ₁) * (2 * L * (t - τ₂) ^ 2) := by
      rw [abs_mul, abs_of_pos hQpos]
      have : |q₁ - p₁| ≤ 2 * L * (t - τ₂) ^ 2 := by
        calc |q₁ - p₁| ≤ |q₁| + |p₁| := abs_sub _ _
          _ ≤ L * (t - τ₂) ^ 2 + L * (t - τ₂) ^ 2 := add_le_add hq₁ hp₁
          _ = 2 * L * (t - τ₂) ^ 2 := by ring
      gcongr
    have e3 : |P * (q₂ - p₂)| ≤ (1 + κ) * (t - τ₂) * (2 * L * (τ₂ - τ₁) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hP0]
      have : |q₂ - p₂| ≤ 2 * L * (τ₂ - τ₁) ^ 2 := by
        calc |q₂ - p₂| ≤ |q₂| + |p₂| := abs_sub _ _
          _ ≤ L * (τ₂ - τ₁) ^ 2 + L * (τ₂ - τ₁) ^ 2 := add_le_add hq₂ hp₂
          _ = 2 * L * (τ₂ - τ₁) ^ 2 := by ring
      gcongr
    calc _ ≤ |(ρj τ₂ - ρi τ₂) * (p₁ * (τ₂ - τ₁) + p₂ * (t - τ₂))| + |Q * (q₁ - p₁)|
          + |P * (q₂ - p₂)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ 2 * κ * (L * (t - τ₂) ^ 2 * (τ₂ - τ₁) + L * (τ₂ - τ₁) ^ 2 * (t - τ₂))
          + (1 + κ) * (τ₂ - τ₁) * (2 * L * (t - τ₂) ^ 2)
          + (1 + κ) * (t - τ₂) * (2 * L * (τ₂ - τ₁) ^ 2) := by gcongr
      _ = _ := by ring
  rw [abs_mul, abs_of_pos hQpos] at hbound
  have hEQ : |E| * ((1 - κ) * (τ₂ - τ₁)) ≤ |E| * Q :=
    mul_le_mul_of_nonneg_left hQlo (abs_nonneg _)
  rw [le_div_iff₀ h1κ]
  have key : |E| * (1 - κ) * (τ₂ - τ₁)
      ≤ 2 * L * (t - τ₂) * (t - τ₁) * (1 + 2 * κ) * (τ₂ - τ₁) := by
    have : (t - τ₂) + (τ₂ - τ₁) = t - τ₁ := by ring
    rw [this] at hbound
    nlinarith
  exact le_of_mul_le_mul_right key hb0

/-- **Accuracy of the two-window estimator, general form.** Two well-formed exchanges of span at
most `δ`, the first ending before the second starts and the second ending by the true time `t`,
whose excess delays differ by at most `ε`. With `λ` the ratio of `(1 + κ)` times the time from the
second exchange's start to `t` to `(1 - κ)` times the gap between the exchanges, the estimate of
`C_j(t) - C_i(t) - asymOffset bF bB` at `i`'s reading of `t` errs by at most
`(1 + 2λ) (ε/2 + κ (|bF - bB| + ε)/2 + L δ²/(2(1-κ)))` plus the second-order extrapolation term of
`abs_extrapolation_le`. -/
theorem twoWindowOffsetEst_error_le_general {Ci Cj : Clock} {ρi ρj : ℝ → ℝ}
    {κ L δ ε bF bB t : ℝ} (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {x₁ x₂ : ProbeExchange} (hx₁ : x₁.WellFormed δ) (hx₂ : x₂.WellFormed δ)
    (he₁ : |(x₁.fwd - x₁.bwd) - (bF - bB)| ≤ ε) (he₂ : |(x₂.fwd - x₂.bwd) - (bF - bB)| ≤ ε)
    (hsep : x₁.sendJ + x₁.bwd < x₂.sendI) (hend : x₂.sendJ + x₂.bwd ≤ t) :
    |twoWindowOffsetEst (x₁.stamps Ci Cj) (x₂.stamps Ci Cj) (Ci.read t)
        - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ (1 + 2 * ((1 + κ) * (t - x₂.sendI) / ((1 - κ) * (x₂.sendI - (x₁.sendJ + x₁.bwd)))))
          * (ε / 2 + κ * (|bF - bB| + ε) / 2 + L * δ ^ 2 / (2 * (1 - κ)))
        + 2 * L * (t - x₂.sendI) * (t - x₁.sendI) * (1 + 2 * κ) / (1 - κ) := by
  have hL := hi.drift_nonneg
  have hκ0 := hi.kappa_nonneg
  have h1κ : 0 < 1 - κ := by linarith
  obtain ⟨τ₁, hτ₁, hC₁, hη₁⟩ := ProbeExchange.exists_offset_decomp hi hj hκ hx₁
  obtain ⟨τ₂, hτ₂, hC₂, hη₂⟩ := ProbeExchange.exists_offset_decomp hi hj hκ hx₂
  have h12 : τ₁ < τ₂ := by linarith [hτ₁.2, hτ₂.1]
  have h2t : τ₂ ≤ t := by linarith [hτ₂.2]
  set o₁ := (x₁.stamps Ci Cj).offset
  set o₂ := (x₂.stamps Ci Cj).offset
  set η := ε / 2 + κ * (|bF - bB| + ε) / 2 + L * δ ^ 2 / (2 * (1 - κ)) with hη_def
  -- The per-exchange errors against `D(τ) - asymOffset`.
  have hbnd : ∀ x : ProbeExchange, |(x.fwd - x.bwd) - (bF - bB)| ≤ ε → ∀ o τ : ℝ,
      |o - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2|
        ≤ κ * |x.fwd - x.bwd| / 2 + L * δ ^ 2 / (2 * (1 - κ)) →
      |o - (Cj.read τ - Ci.read τ - asymOffset bF bB)| ≤ η := by
    intro x he o τ hτ
    have hd : |x.fwd - x.bwd| ≤ |bF - bB| + ε := by
      calc |x.fwd - x.bwd| = |((x.fwd - x.bwd) - (bF - bB)) + (bF - bB)| := by congr 1; ring
        _ ≤ |(x.fwd - x.bwd) - (bF - bB)| + |bF - bB| := abs_add_le _ _
        _ ≤ |bF - bB| + ε := by linarith
    calc |o - (Cj.read τ - Ci.read τ - asymOffset bF bB)|
        = |(o - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2)
            + ((x.fwd - x.bwd) - (bF - bB)) / 2| := by
          unfold asymOffset; congr 1; ring
      _ ≤ |o - (Cj.read τ - Ci.read τ) - (x.fwd - x.bwd) / 2|
            + |((x.fwd - x.bwd) - (bF - bB)) / 2| := abs_add_le _ _
      _ ≤ κ * |x.fwd - x.bwd| / 2 + L * δ ^ 2 / (2 * (1 - κ)) + ε / 2 := by
          rw [abs_div, abs_two]; gcongr
      _ ≤ κ * (|bF - bB| + ε) / 2 + L * δ ^ 2 / (2 * (1 - κ)) + ε / 2 := by gcongr
      _ = η := by rw [hη_def]; ring
  have hη₁' := hbnd x₁ he₁ o₁ τ₁ hη₁
  have hη₂' := hbnd x₂ he₂ o₂ τ₂ hη₂
  -- The ratio of the clock spans.
  set lam := (Ci.read t - Ci.read τ₂) / (Ci.read τ₂ - Ci.read τ₁) with hlam_def
  have hP := hi.abs_read_sub_sub_le t τ₂
  have hQ := hi.abs_read_sub_sub_le τ₂ τ₁
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - τ₂)] at hP
  rw [abs_of_pos (by linarith : (0 : ℝ) < τ₂ - τ₁)] at hQ
  have hPhi : Ci.read t - Ci.read τ₂ ≤ (1 + κ) * (t - x₂.sendI) := by
    have := (abs_le.1 hP).2
    have : (1 + κ) * (t - τ₂) ≤ (1 + κ) * (t - x₂.sendI) := by gcongr; linarith [hτ₂.1]
    nlinarith
  have hP0 : 0 ≤ Ci.read t - Ci.read τ₂ := by
    have := (abs_le.1 hP).1
    nlinarith
  have hgap : 0 < x₂.sendI - (x₁.sendJ + x₁.bwd) := by linarith
  have hQlo : (1 - κ) * (x₂.sendI - (x₁.sendJ + x₁.bwd)) ≤ Ci.read τ₂ - Ci.read τ₁ := by
    have := (abs_le.1 hQ).1
    have hg : x₂.sendI - (x₁.sendJ + x₁.bwd) ≤ τ₂ - τ₁ := by linarith [hτ₁.2, hτ₂.1]
    have : (1 - κ) * (x₂.sendI - (x₁.sendJ + x₁.bwd)) ≤ (1 - κ) * (τ₂ - τ₁) :=
      mul_le_mul_of_nonneg_left hg h1κ.le
    nlinarith
  have hlam0 : 0 ≤ lam := div_nonneg hP0 (le_trans (by positivity) hQlo)
  have hlam : lam ≤ (1 + κ) * (t - x₂.sendI) / ((1 - κ) * (x₂.sendI - (x₁.sendJ + x₁.bwd))) :=
    div_le_div₀ (by nlinarith) hPhi (by positivity) hQlo
  -- The second-order term.
  have hext := abs_extrapolation_le hi hj hκ h12 h2t
  have hext' : 2 * L * (t - τ₂) * (t - τ₁) * (1 + 2 * κ) / (1 - κ)
      ≤ 2 * L * (t - x₂.sendI) * (t - x₁.sendI) * (1 + 2 * κ) / (1 - κ) := by
    have a1 : t - τ₂ ≤ t - x₂.sendI := by linarith [hτ₂.1]
    have a2 : t - τ₁ ≤ t - x₁.sendI := by linarith [hτ₁.1]
    have a0 : 0 ≤ t - τ₂ := by linarith
    have a0' : 0 ≤ t - τ₁ := by linarith
    have a3 : 0 ≤ t - x₂.sendI := by linarith
    gcongr
  -- Assemble.
  have hdecomp : twoWindowOffsetEst (x₁.stamps Ci Cj) (x₂.stamps Ci Cj) (Ci.read t)
        - (Cj.read t - Ci.read t - asymOffset bF bB)
      = ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read t - Ci.read t)
          + (Ci.read t - Ci.read τ₂) / (Ci.read τ₂ - Ci.read τ₁)
            * ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁)))
        + (1 + lam) * (o₂ - (Cj.read τ₂ - Ci.read τ₂ - asymOffset bF bB))
        - lam * (o₁ - (Cj.read τ₁ - Ci.read τ₁ - asymOffset bF bB)) := by
    simp only [twoWindowOffsetEst, twoWindowRateEst]
    rw [← hC₁, ← hC₂, hlam_def]
    ring
  rw [hdecomp]
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη₁'
  calc _ ≤ |(Cj.read τ₂ - Ci.read τ₂) - (Cj.read t - Ci.read t)
          + (Ci.read t - Ci.read τ₂) / (Ci.read τ₂ - Ci.read τ₁)
            * ((Cj.read τ₂ - Ci.read τ₂) - (Cj.read τ₁ - Ci.read τ₁))|
        + |(1 + lam) * (o₂ - (Cj.read τ₂ - Ci.read τ₂ - asymOffset bF bB))|
        + |lam * (o₁ - (Cj.read τ₁ - Ci.read τ₁ - asymOffset bF bB))| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 2 * L * (t - τ₂) * (t - τ₁) * (1 + 2 * κ) / (1 - κ) + (1 + lam) * η + lam * η := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam),
          abs_of_nonneg hlam0]
        gcongr
    _ = (1 + 2 * lam) * η + 2 * L * (t - τ₂) * (t - τ₁) * (1 + 2 * κ) / (1 - κ) := by ring
    _ ≤ _ := by gcongr

/-- **Accuracy of the two-window estimator, window form.** Take two exchanges whose excess
delays differ by at most `ε` (`|(fwd - bwd) - (bF - bB)| ≤ ε`), each lasting at most `δ`: the
first starts no earlier than `t - 2W` and ends at least `W / 2` before the second starts; the
second starts no earlier than `t - W` and ends by `t`. If both clocks' rates stay within
`κ ≤ 1/100` of one and change by at most `L` per second, the estimate at `i`'s reading of `t` is
within `3 ε + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²` of `C_j(t) - C_i(t) - asymOffset bF bB`. -/
theorem twoWindowOffsetEst_error_le_of_gap {Ci Cj : Clock} {ρi ρj : ℝ → ℝ}
    {κ L δ ε bF bB W t : ℝ} (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ ≤ 1 / 100) {x₁ x₂ : ProbeExchange} (hx₁ : x₁.WellFormed δ) (hx₂ : x₂.WellFormed δ)
    (he₁ : |(x₁.fwd - x₁.bwd) - (bF - bB)| ≤ ε) (he₂ : |(x₂.fwd - x₂.bwd) - (bF - bB)| ≤ ε)
    (hW : 0 < W)
    (h₁ : t - 2 * W ≤ x₁.sendI) (hsep : x₁.sendJ + x₁.bwd + W / 2 ≤ x₂.sendI)
    (h₂ : t - W ≤ x₂.sendI) (hend : x₂.sendJ + x₂.bwd ≤ t) :
    |twoWindowOffsetEst (x₁.stamps Ci Cj) (x₂.stamps Ci Cj) (Ci.read t)
        - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ 3 * ε + 3 * κ * |bF - bB| + 3 * L * δ ^ 2 + 21 / 5 * L * W ^ 2 := by
  have hL := hi.drift_nonneg
  have hκ0 := hi.kappa_nonneg
  have hκ1 : κ < 1 := by linarith
  have h1κ : 0 < 1 - κ := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans he₁
  have hgen := twoWindowOffsetEst_error_le_general hi hj hκ1 hx₁ hx₂ he₁ he₂
    (by linarith) hend
  refine hgen.trans ?_
  set a := t - x₂.sendI with ha_def
  set A := t - x₁.sendI with hA_def
  set g := x₂.sendI - (x₁.sendJ + x₁.bwd) with hg_def
  have hw₁ := hx₁.reply_after
  have hw₁f := hx₁.fwd_nonneg
  have hw₁b := hx₁.bwd_nonneg
  have hw₂ := hx₂.reply_after
  have hw₂f := hx₂.fwd_nonneg
  have hw₂b := hx₂.bwd_nonneg
  have ha0 : 0 ≤ a := by linarith
  have haW : a ≤ W := by linarith
  have hAW : A ≤ 2 * W := by linarith
  have hgW : W / 2 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  -- The ratio `λ` is at most `202/99`.
  have hlam : (1 + κ) * a / ((1 - κ) * g) ≤ 202 / 99 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 + κ) * a ≤ (1 + κ) * (2 * g) := by gcongr; linarith
    nlinarith
  have hlam0 : 0 ≤ (1 + κ) * a / ((1 - κ) * g) := by positivity
  -- The per-exchange error is at most `(101/200) ε + κ |bF - bB| / 2 + (50/99) L δ²`.
  have hinv : L * δ ^ 2 / (2 * (1 - κ)) ≤ 50 / 99 * (L * δ ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ L * δ ^ 2 := by positivity
    nlinarith
  have hη : ε / 2 + κ * (|bF - bB| + ε) / 2 + L * δ ^ 2 / (2 * (1 - κ))
      ≤ 101 / 200 * ε + 1 / 2 * (κ * |bF - bB|) + 50 / 99 * (L * δ ^ 2) := by
    have : κ * ε ≤ 1 / 100 * ε := by gcongr
    nlinarith
  have hη0 : 0 ≤ ε / 2 + κ * (|bF - bB| + ε) / 2 + L * δ ^ 2 / (2 * (1 - κ)) := by positivity
  have hfirst : (1 + 2 * ((1 + κ) * a / ((1 - κ) * g)))
        * (ε / 2 + κ * (|bF - bB| + ε) / 2 + L * δ ^ 2 / (2 * (1 - κ)))
      ≤ 3 * ε + 3 * κ * |bF - bB| + 3 * L * δ ^ 2 := by
    calc _ ≤ (1 + 2 * (202 / 99)) * (101 / 200 * ε + 1 / 2 * (κ * |bF - bB|)
          + 50 / 99 * (L * δ ^ 2)) := by gcongr
      _ ≤ 3 * ε + 3 * κ * |bF - bB| + 3 * L * δ ^ 2 := by
        have : 0 ≤ κ * |bF - bB| := by positivity
        have : 0 ≤ L * δ ^ 2 := by positivity
        nlinarith
  -- The second-order term is at most `(21/5) L W²`.
  have hsecond : 2 * L * a * A * (1 + 2 * κ) / (1 - κ) ≤ 21 / 5 * L * W ^ 2 := by
    rw [div_le_iff₀ h1κ]
    have hA0 : 0 ≤ A := by linarith
    have h1 : a * A ≤ W * (2 * W) := mul_le_mul haW hAW hA0 hW.le
    have h2 : 2 * L * (a * A) ≤ 2 * L * (W * (2 * W)) := by gcongr
    have h3 : (1 + 2 * κ) ≤ 102 / 99 * (1 - κ) := by linarith
    have h4 : 0 ≤ 2 * L * (a * A) := by positivity
    calc 2 * L * a * A * (1 + 2 * κ) = 2 * L * (a * A) * (1 + 2 * κ) := by ring
      _ ≤ 2 * L * (W * (2 * W)) * (102 / 99 * (1 - κ)) := by gcongr
      _ = 408 / 99 * L * W ^ 2 * (1 - κ) := by ring
      _ ≤ 21 / 5 * L * W ^ 2 * (1 - κ) := by
        have : 0 ≤ L * W ^ 2 * (1 - κ) := by positivity
        nlinarith
  linarith

/-- **Accuracy of the two-window estimator** (`twoWindowOffsetEst_error_le`). Take two clean
exchanges (each one-way delay at most `ε` above the least delay of its direction), each lasting at
most `δ`: the first starts no earlier than `t - 2W` and ends at least `W / 2` before the second
starts; the second starts no earlier than `t - W` and ends by `t`. If both clocks' rates stay
within `κ ≤ 1/100` of one and change by at most `L` per second, the estimate at `i`'s reading of
`t` is within `3 ε + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²` of `C_j(t) - C_i(t) - asymOffset bF bB`.
The bound has no term in `κ W`: a constant rate error is tracked, not paid for. With
`L = 4 × 10⁻⁹ s⁻¹` and `W = 20 s` the last term is `6.72 µs`. -/
theorem twoWindowOffsetEst_error_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ}
    {κ L δ ε bF bB W t : ℝ} (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ ≤ 1 / 100) {x₁ x₂ : ProbeExchange} (hx₁ : x₁.WellFormed δ) (hx₂ : x₂.WellFormed δ)
    (hc₁ : x₁.Clean bF bB ε) (hc₂ : x₂.Clean bF bB ε) (hW : 0 < W)
    (h₁ : t - 2 * W ≤ x₁.sendI) (hsep : x₁.sendJ + x₁.bwd + W / 2 ≤ x₂.sendI)
    (h₂ : t - W ≤ x₂.sendI) (hend : x₂.sendJ + x₂.bwd ≤ t) :
    |twoWindowOffsetEst (x₁.stamps Ci Cj) (x₂.stamps Ci Cj) (Ci.read t)
        - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ 3 * ε + 3 * κ * |bF - bB| + 3 * L * δ ^ 2 + 21 / 5 * L * W ^ 2 :=
  twoWindowOffsetEst_error_le_of_gap hi hj hκ hx₁ hx₂ hc₁.abs_sub_sub_le hc₂.abs_sub_sub_le hW
    h₁ hsep h₂ hend

/-! ## Least round-trip selection -/

namespace ProbeExchange

/-- The measured round-trip time of a well-formed exchange of span at most `δ` is the sum of its
one-way delays, up to `2 κ δ`. -/
theorem abs_rtt_sub_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L δ : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) {x : ProbeExchange}
    (hx : x.WellFormed δ) :
    |(x.stamps Ci Cj).rtt - (x.fwd + x.bwd)| ≤ 2 * κ * δ := by
  obtain ⟨t₁, d₁, t₂, d₂⟩ := x
  obtain ⟨hf, hb, hr, hs⟩ := hx
  simp only at hf hb hr hs
  simp only [stamps, ExchangeStamps.rtt]
  have hκ0 := hi.kappa_nonneg
  have h1 := hi.abs_read_sub_sub_le (t₂ + d₂) t₁
  have h2 := hj.abs_read_sub_sub_le t₂ (t₁ + d₁)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t₂ + d₂ - t₁)] at h1
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t₂ - (t₁ + d₁))] at h2
  calc |Ci.read (t₂ + d₂) - Ci.read t₁ - (Cj.read t₂ - Cj.read (t₁ + d₁)) - (d₁ + d₂)|
      = |(Ci.read (t₂ + d₂) - Ci.read t₁ - (t₂ + d₂ - t₁))
          - (Cj.read t₂ - Cj.read (t₁ + d₁) - (t₂ - (t₁ + d₁)))| := by congr 1; ring
    _ ≤ κ * (t₂ + d₂ - t₁) + κ * (t₂ - (t₁ + d₁)) := (abs_sub _ _).trans (add_le_add h1 h2)
    _ ≤ κ * δ + κ * δ :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hκ0)
        (mul_le_mul_of_nonneg_left (by linarith) hκ0)
    _ = 2 * κ * δ := by ring

/-- **Least round-trip selection keeps a nearly clean exchange.** Let exchange `k` of a window be
clean and let exchange `c` of the window, whose one-way delays are at least the least delays of
their directions, have a measured round-trip time no larger than `k`'s. Then the excess delays of
`c` sum to at most `2 ε + 4 κ δ`. -/
theorem excess_add_le_of_rtt_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L δ ε bF bB : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) {c k : ProbeExchange}
    (hc : c.WellFormed δ) (hk : k.WellFormed δ) (hkc : k.Clean bF bB ε)
    (hsel : (c.stamps Ci Cj).rtt ≤ (k.stamps Ci Cj).rtt) :
    (c.fwd - bF) + (c.bwd - bB) ≤ 2 * ε + 4 * κ * δ := by
  have h1 := abs_rtt_sub_le hi hj hc
  have h2 := abs_rtt_sub_le hi hj hk
  have := (abs_le.1 h1).1
  have := (abs_le.1 h2).2
  linarith [hkc.fwd_le, hkc.bwd_le]

/-- The two excess delays of the exchange that least round-trip selection keeps differ by at most
`2 ε + 4 κ δ`, when its one-way delays are at least the least delays of their directions. -/
theorem abs_sub_sub_le_of_rtt_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L δ ε bF bB : ℝ}
    (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) {c k : ProbeExchange}
    (hc : c.WellFormed δ) (hk : k.WellFormed δ) (hkc : k.Clean bF bB ε)
    (hcF : bF ≤ c.fwd) (hcB : bB ≤ c.bwd)
    (hsel : (c.stamps Ci Cj).rtt ≤ (k.stamps Ci Cj).rtt) :
    |(c.fwd - c.bwd) - (bF - bB)| ≤ 2 * ε + 4 * κ * δ := by
  have := excess_add_le_of_rtt_le hi hj hc hk hkc hsel
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end ProbeExchange

/-- **The two-window clock estimator with least round-trip selection.** Let the older window
`w₁` and the newer window `w₂` hold well-formed exchanges of span at most `δ` whose one-way delays
are at least the least delays `bF`, `bB` of their directions, and let each window hold a clean
exchange. Let every exchange of `w₁` start no earlier than `t - 2W` and end at least `W / 2`
before every exchange of `w₂` starts, and let every exchange of `w₂` start no earlier than `t - W`
and end by `t`. If both clocks' rates stay within `κ ≤ 1/100` of one and change by at most `L` per
second, the state that `TwoWindowClockEst.ofWindows` builds from the stamps estimates
`C_j(t) - C_i(t) - asymOffset bF bB` at `i`'s reading of `t` within
`6 ε + 3 κ |bF - bB| + 12 κ δ + 3 L δ² + (21/5) L W²`. -/
theorem TwoWindowClockEst.offsetAt_error_le {Ci Cj : Clock} {ρi ρj : ℝ → ℝ}
    {κ L δ ε bF bB W t : ℝ} (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ ≤ 1 / 100) {w₁ w₂ : List ProbeExchange}
    (hwf : ∀ x ∈ w₁ ++ w₂, x.WellFormed δ) (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd)
    (hclean₁ : ∃ k ∈ w₁, k.Clean bF bB ε) (hclean₂ : ∃ k ∈ w₂, k.Clean bF bB ε) (hW : 0 < W)
    (h₁ : ∀ x ∈ w₁, t - 2 * W ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendJ + x.bwd + W / 2 ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - W ≤ y.sendI ∧ y.sendJ + y.bwd ≤ t) {e : TwoWindowClockEst ℝ}
    (he : TwoWindowClockEst.ofWindows (w₁.map (·.stamps Ci Cj)) (w₂.map (·.stamps Ci Cj))
      = some e) :
    |e.offsetAt (Ci.read t) - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ 6 * ε + 3 * κ * |bF - bB| + 12 * κ * δ + 3 * L * δ ^ 2 + 21 / 5 * L * W ^ 2 := by
  -- Unpack the selected exchanges.
  unfold TwoWindowClockEst.ofWindows at he
  rcases ho : minRttSelect (w₁.map (·.stamps Ci Cj)) with _ | o
  · rw [ho] at he; exact absurd he (by simp)
  rcases hn : minRttSelect (w₂.map (·.stamps Ci Cj)) with _ | n
  · rw [ho, hn] at he; exact absurd he (by simp)
  rw [ho, hn] at he
  have he' : e = ⟨o, n⟩ := (Option.some.inj he).symm
  subst he'
  obtain ⟨ho_mem, ho_min⟩ := minRttSelect_spec (Option.mem_def.2 ho)
  obtain ⟨hn_mem, hn_min⟩ := minRttSelect_spec (Option.mem_def.2 hn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho_mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn_mem
  obtain ⟨k₁, hk₁, hk₁c⟩ := hclean₁
  obtain ⟨k₂, hk₂, hk₂c⟩ := hclean₂
  have hxw := hwf x (List.mem_append_left _ hx)
  have hyw := hwf y (List.mem_append_right _ hy)
  have hk₁w := hwf k₁ (List.mem_append_left _ hk₁)
  have hk₂w := hwf k₂ (List.mem_append_right _ hk₂)
  have hxl := hleast x (List.mem_append_left _ hx)
  have hyl := hleast y (List.mem_append_right _ hy)
  have hgx := ProbeExchange.abs_sub_sub_le_of_rtt_le hi hj hxw hk₁w hk₁c hxl.1 hxl.2
    (ho_min _ (List.mem_map_of_mem hk₁))
  have hgy := ProbeExchange.abs_sub_sub_le_of_rtt_le hi hj hyw hk₂w hk₂c hyl.1 hyl.2
    (hn_min _ (List.mem_map_of_mem hk₂))
  have hmain := twoWindowOffsetEst_error_le_of_gap hi hj hκ hxw hyw hgx hgy hW (h₁ x hx)
    (hsep x hx y hy) (h₂ y hy).1 (h₂ y hy).2
  simp only [TwoWindowClockEst.offsetAt]
  refine hmain.trans (le_of_eq ?_)
  ring

/-! ## Probability that a window holds no clean probe -/

open MeasureTheory ProbabilityTheory

/-- **No clean probe in a window** (`measure_no_clean_probe_in_window_le`). The window holds `N`
probe rounds whose outcomes `Y k` (the jitter of the round's messages and whether a pause, an
outage or a drop spoiled it) are independent, with any laws at all. If each round is clean
(`Y k ∈ S`) with probability at least `p`, the window holds no clean round with probability at
most `(1 - p) ^ N`. The law of the jitter enters only through `p`. -/
theorem measure_no_clean_probe_in_window_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Y : Fin N → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ k, Measurable (Y k)) {S : Set β} (hS : MeasurableSet S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : ∀ k, ENNReal.ofReal p ≤ P (Y k ⁻¹' S)) :
    P {ω | ∀ k, Y k ω ∉ S} ≤ ENNReal.ofReal ((1 - p) ^ N) := by
  have hset : {ω | ∀ k, Y k ω ∉ S} = ⋂ k ∈ (Finset.univ : Finset (Fin N)), Y k ⁻¹' Sᶜ := by
    ext ω; simp
  rw [hset, hY.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Sᶜ)
    (fun _ _ => hS.compl)]
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin N)), P (Y k ⁻¹' Sᶜ) ≤ ENNReal.ofReal (1 - p) := by
    intro k _
    rw [Set.preimage_compl, prob_compl_eq_one_sub (hYm k hS), ENNReal.ofReal_sub _ hp0,
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hp k) 1
  calc ∏ k ∈ (Finset.univ : Finset (Fin N)), P (Y k ⁻¹' Sᶜ)
      ≤ ∏ _k ∈ (Finset.univ : Finset (Fin N)), ENNReal.ofReal (1 - p) := Finset.prod_le_prod hk
    _ = ENNReal.ofReal ((1 - p) ^ N) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by linarith)]

/-- The bound of `measure_no_clean_probe_in_window_le` in exponential form:
`(1 - p) ^ N ≤ exp (-(N p))`. -/
theorem one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    (1 - p) ^ N ≤ Real.exp (-(N * p)) := by
  calc (1 - p) ^ N ≤ Real.exp (-p) ^ N :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) N
    _ = Real.exp (-(N * p)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring

/-- **No clean probe, exponential form.** Under the hypotheses of
`measure_no_clean_probe_in_window_le`, the window holds no clean round with probability at most
`exp (-(N p))`. -/
theorem measure_no_clean_probe_in_window_le_exp {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Y : Fin N → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ k, Measurable (Y k)) {S : Set β} (hS : MeasurableSet S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : ∀ k, ENNReal.ofReal p ≤ P (Y k ⁻¹' S)) :
    P {ω | ∀ k, Y k ω ∉ S} ≤ ENNReal.ofReal (Real.exp (-(N * p))) :=
  (measure_no_clean_probe_in_window_le hY hYm hS hp0 hp1 hp).trans
    (ENNReal.ofReal_le_ofReal (one_sub_pow_le_exp hp1 N))

/-- The bound `(1 - p) ^ N` tends to zero as the number `N` of probe rounds in the window grows,
for any fixed probability `p > 0` of a clean round: no disturbance has to vanish. -/
theorem tendsto_one_sub_pow_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Filter.Tendsto (fun N : ℕ => (1 - p) ^ N) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-! ## Reference broadcasts -/

/-- The reference-broadcast estimate of `C_{j₁} - C_{j₂}`: the difference of the kernel arrival
stamps that one broadcast of a third host gets at `j₁` and at `j₂`. -/
def rbsDiffEst {K : Type*} [Ring K] (stamp₁ stamp₂ : K) : K := stamp₁ - stamp₂

/-- **A reference broadcast cancels the shared transmit delay** (`rbs_cancels_shared_tx`). Host
`i` sends one broadcast at true time `s`; it leaves `i` after the shared delay
`txBase + txJitter` and then takes `d₁` to reach `j₁` and `d₂` to reach `j₂` (for example
`dₖ = splitₖ * Rₖ + ownₖ`). The difference of the two arrival stamps equals the clock difference
`C_{j₁} - C_{j₂}` at the moment the broadcast leaves `i`, plus `d₁ - d₂`, up to `κ (|d₁| + |d₂|)`.
The shared delay does not enter the bound, whatever its size and law. -/
theorem rbs_cancels_shared_tx {C₁ C₂ : Clock} {ρ₁ ρ₂ : ℝ → ℝ} {κ L : ℝ}
    (h₁ : RateBounds C₁ ρ₁ κ L) (h₂ : RateBounds C₂ ρ₂ κ L) (s txBase txJitter d₁ d₂ : ℝ) :
    |rbsDiffEst (C₁.read (s + (txBase + txJitter) + d₁)) (C₂.read (s + (txBase + txJitter) + d₂))
        - (C₁.read (s + (txBase + txJitter)) - C₂.read (s + (txBase + txJitter)))
        - (d₁ - d₂)|
      ≤ κ * (|d₁| + |d₂|) := by
  set T := s + (txBase + txJitter)
  have e₁ := h₁.abs_read_sub_sub_le (T + d₁) T
  have e₂ := h₂.abs_read_sub_sub_le (T + d₂) T
  rw [show T + d₁ - T = d₁ by ring] at e₁
  rw [show T + d₂ - T = d₂ by ring] at e₂
  calc |rbsDiffEst (C₁.read (T + d₁)) (C₂.read (T + d₂)) - (C₁.read T - C₂.read T) - (d₁ - d₂)|
      = |(C₁.read (T + d₁) - C₁.read T - d₁) - (C₂.read (T + d₂) - C₂.read T - d₂)| := by
        unfold rbsDiffEst; congr 1; ring
    _ ≤ κ * |d₁| + κ * |d₂| := (abs_sub _ _).trans (add_le_add e₁ e₂)
    _ = κ * (|d₁| + |d₂|) := by ring

/-- A unicast message from `i` to `j₁`, stamped by `i` when sent at `s`, leaves `i` after the
transmit delay `x` and reaches `j₁` after a further `d₁`. The difference of its two stamps is the
clock difference `C_{j₁} - C_i` at departure plus the whole delay `x + d₁`, up to
`κ (|x| + |d₁|)`: the transmit delay does not cancel. -/
theorem unicast_includes_tx {Ci C₁ : Clock} {ρi ρ₁ : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρi κ L) (h₁ : RateBounds C₁ ρ₁ κ L) (s x d₁ : ℝ) :
    |(C₁.read (s + x + d₁) - Ci.read s) - (C₁.read (s + x) - Ci.read (s + x)) - (x + d₁)|
      ≤ κ * (|x| + |d₁|) := by
  have e₁ := h₁.abs_read_sub_sub_le (s + x + d₁) (s + x)
  have e₂ := hi.abs_read_sub_sub_le (s + x) s
  rw [show s + x + d₁ - (s + x) = d₁ by ring] at e₁
  rw [show s + x - s = x by ring] at e₂
  calc |(C₁.read (s + x + d₁) - Ci.read s) - (C₁.read (s + x) - Ci.read (s + x)) - (x + d₁)|
      = |(C₁.read (s + x + d₁) - C₁.read (s + x) - d₁) + (Ci.read (s + x) - Ci.read s - x)| := by
        congr 1; ring
    _ ≤ κ * |d₁| + κ * |x| := (abs_add_le _ _).trans (add_le_add e₁ e₂)
    _ = κ * (|x| + |d₁|) := by ring

/-- The error of the unicast difference estimate: two separate transmissions with transmit delays
`X₁`, `X₂` and the last-hop difference `D`. If `X₁` and `X₂` are independent and `D` is
independent of the pair, its variance is `Var X₁ + Var X₂ + Var D`. -/
theorem variance_unicast_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ D : Ω → ℝ} (h₁ : MemLp X₁ 2 P) (h₂ : MemLp X₂ 2 P)
    (hD : MemLp D 2 P) (h12 : IndepFun X₁ X₂ P) (hXD : IndepFun (fun ω => (X₁ ω, X₂ ω)) D P) :
    variance (fun ω => X₁ ω - X₂ ω + D ω) P = variance X₁ P + variance X₂ P + variance D P := by
  have hsub : MemLp (fun ω => X₁ ω - X₂ ω) 2 P := h₁.sub h₂
  have hind : IndepFun (fun ω => X₁ ω - X₂ ω) D P :=
    hXD.comp (φ := fun q : ℝ × ℝ => q.1 - q.2) (ψ := id) (by fun_prop) measurable_id
  rw [IndepFun.variance_fun_add hsub hD hind]
  have hv : variance (fun ω => X₁ ω - X₂ ω) P = variance X₁ P + variance X₂ P := by
    have := variance_sub h₁ h₂
    simp only [Pi.sub_def] at this
    rw [this, h12.covariance_eq_zero h₁ h₂]
    ring
  rw [hv]

/-- **Reference broadcasts beat unicast** (`rbs_variance_lt_unicast`). The error of the
reference-broadcast estimate is the last-hop difference `D` alone; the unicast estimate adds the
difference of two independent transmit delays. Whenever the transmit delays have positive
variance, the reference-broadcast error has strictly smaller variance. -/
theorem rbs_variance_lt_unicast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ D : Ω → ℝ} (h₁ : MemLp X₁ 2 P) (h₂ : MemLp X₂ 2 P)
    (hD : MemLp D 2 P) (h12 : IndepFun X₁ X₂ P) (hXD : IndepFun (fun ω => (X₁ ω, X₂ ω)) D P)
    (hpos : 0 < variance X₁ P + variance X₂ P) :
    variance D P < variance (fun ω => X₁ ω - X₂ ω + D ω) P := by
  rw [variance_unicast_eq h₁ h₂ hD h12 hXD]
  linarith

/-- The variance `u v / (u + v)` of the inverse-variance weighted mean of two independent unbiased
estimates with variances `u` and `v`. -/
noncomputable def combinedVariance (u v : ℝ) : ℝ := u * v / (u + v)

/-- The weighted mean `(v A + u B) / (u + v)` of independent estimates `A`, `B` with variances
`u`, `v` (`u + v > 0`) has variance `combinedVariance u v`. -/
theorem variance_weighted_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hAB : IndepFun A B P) {u v : ℝ} (hu : variance A P = u) (hv : variance B P = v)
    (huv : 0 < u + v) :
    variance (fun ω => (v * A ω + u * B ω) / (u + v)) P = combinedVariance u v := by
  have hA' : MemLp (fun ω => v / (u + v) * A ω) 2 P := hA.const_mul _
  have hB' : MemLp (fun ω => u / (u + v) * B ω) 2 P := hB.const_mul _
  have hind : IndepFun (fun ω => v / (u + v) * A ω) (fun ω => u / (u + v) * B ω) P :=
    hAB.comp (φ := fun a => v / (u + v) * a) (ψ := fun b => u / (u + v) * b)
      (by fun_prop) (by fun_prop)
  have hfun : (fun ω => (v * A ω + u * B ω) / (u + v))
      = fun ω => v / (u + v) * A ω + u / (u + v) * B ω := by
    funext ω; field_simp
  rw [hfun, IndepFun.variance_fun_add hA' hB' hind, variance_const_mul, variance_const_mul, hu,
    hv, combinedVariance]
  field_simp
  ring

/-- **Reference broadcasts combined with a peer exchange beat unicast combined with the same peer
exchange.** If the reference-broadcast estimate has variance `vR`, the unicast estimate has the
larger variance `vU`, and a peer exchange gives an independent estimate with variance `vP > 0`,
then the inverse-variance weighted mean with the reference broadcast has strictly smaller
variance than with unicast. -/
theorem combinedVariance_lt_of_lt {vR vU vP : ℝ} (hR : 0 ≤ vR) (hRU : vR < vU) (hP : 0 < vP) :
    combinedVariance vR vP < combinedVariance vU vP := by
  unfold combinedVariance
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hP hP]

/-! ## The graph BLUE of the host offsets -/

section GraphBlue

variable {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]

section Defs

variable {K : Type*}

/-- The weighted Laplacian `L = Bᵀ W B` of a measurement graph, applied to `θ`, at host `v`. Edge
`e` measures `θ (tgt e) - θ (src e)` with weight `w e`. -/
def lapApply [CommRing K] (src tgt : E → H) (w : E → K) (θ : H → K) (v : H) : K :=
  ∑ e, (if tgt e = v then w e * (θ (tgt e) - θ (src e)) else 0)
    - ∑ e, (if src e = v then w e * (θ (tgt e) - θ (src e)) else 0)

/-- The right-hand side `Bᵀ W y` of the normal equations of the weighted least-squares fit to the
edge measurements `y`, at host `v`. -/
def lapRhs [CommRing K] (src tgt : E → H) (w y : E → K) (v : H) : K :=
  ∑ e, (if tgt e = v then w e * y e else 0) - ∑ e, (if src e = v then w e * y e else 0)

/-- The weighted degree of host `v`: the total weight of the edges at `v`. -/
def wdeg [CommRing K] (src tgt : E → H) (w : E → K) (v : H) : K :=
  ∑ e, (if tgt e = v then w e else 0) + ∑ e, (if src e = v then w e else 0)

/-- The total weight of the edges between host `v` and the reference host `r`. -/
def refWeight [CommRing K] (src tgt : E → H) (w : E → K) (r v : H) : K :=
  ∑ e, (if tgt e = v ∧ src e = r then w e else 0)
    + ∑ e, (if src e = v ∧ tgt e = r then w e else 0)

/-- `θ` with its value at the reference host `r` set to zero. -/
def pinRef [Zero K] (r : H) (θ : H → K) (u : H) : K := if u = r then 0 else θ u

/-- One Jacobi sweep for the grounded system `(L θ) v = b v` for `v ≠ r`, `θ r = 0`: each host
other than `r` takes the weighted mean of what its edges predict for it. -/
def jacobiStep [Field K] (src tgt : E → H) (w : E → K) (r : H) (b θ : H → K) (v : H) : K :=
  if v = r then 0 else
    (b v + ∑ e, (if tgt e = v then w e * pinRef r θ (src e) else 0)
      + ∑ e, (if src e = v then w e * pinRef r θ (tgt e) else 0)) / wdeg src tgt w v

/-- **The graph BLUE of the host offsets, computed** (`graphBlueShift`): `n` Jacobi sweeps from
zero for the normal equations of the weighted least-squares fit to the edge measurements `y`, with
the offset of the reference host `r` fixed at zero. Each sweep costs `O(|E|)` per host. -/
def graphBlueShift [Field K] (src tgt : E → H) (w y : E → K) (r : H) (n : ℕ) : H → K :=
  (jacobiStep src tgt w r (lapRhs src tgt w y))^[n] 0

/-- The coefficients `w e * (ψ (tgt e) - ψ (src e))` of the best linear unbiased estimator of
`∑ v, c v * θ v`, where `ψ` solves the grounded system `L ψ = c`. -/
def blueCoeff [CommRing K] (src tgt : E → H) (w : E → K) (ψ : H → K) (e : E) : K :=
  w e * (ψ (tgt e) - ψ (src e))

/-- The weight `4 (2 k + 1) / R²` of an edge whose offset error is `(σ - 1/2) R`, with `R` the
round-trip time and the split `σ` distributed as Beta`(k, k)`: the inverse of the error's
variance `R² / (4 (2 k + 1))`. -/
def splitWeight [Field K] (k R : K) : K := 4 * (2 * k + 1) / R ^ 2

end Defs

variable (src tgt : E → H) (w : E → ℝ) (r : H)

/-- Summation by parts on a graph: pairing `φ` with the divergence of the edge values `X` gives the
sum over edges of `X` times the difference of `φ` across the edge. -/
theorem sum_mul_incidence (φ : H → ℝ) (X : E → ℝ) :
    ∑ v, φ v * (∑ e, (if tgt e = v then X e else 0) - ∑ e, (if src e = v then X e else 0))
      = ∑ e, X e * (φ (tgt e) - φ (src e)) := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun v e => φ v * if tgt e = v then X e else 0),
    Finset.sum_comm (f := fun v e => φ v * if src e = v then X e else 0)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The Laplacian quadratic form: `∑ v, φ v (L θ) v = ∑ e, w e (θ_t - θ_s) (φ_t - φ_s)`. -/
theorem sum_mul_lapApply (φ θ : H → ℝ) :
    ∑ v, φ v * lapApply src tgt w θ v
      = ∑ e, w e * (θ (tgt e) - θ (src e)) * (φ (tgt e) - φ (src e)) := by
  unfold lapApply
  exact sum_mul_incidence src tgt φ _

/-- The Laplacian is symmetric: `∑ v, φ v (L θ) v = ∑ v, θ v (L φ) v`. -/
theorem sum_mul_lapApply_comm (φ θ : H → ℝ) :
    ∑ v, φ v * lapApply src tgt w θ v = ∑ v, θ v * lapApply src tgt w φ v := by
  rw [sum_mul_lapApply, sum_mul_lapApply]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Pairing `φ` with the right-hand side of the normal equations. -/
theorem sum_mul_lapRhs (φ : H → ℝ) (y : E → ℝ) :
    ∑ v, φ v * lapRhs src tgt w y v = ∑ e, w e * y e * (φ (tgt e) - φ (src e)) := by
  unfold lapRhs
  exact sum_mul_incidence src tgt φ _

omit [Fintype H] in
/-- The Laplacian at `v` is the weighted degree times `θ v` minus the weighted sum of the values
at the other ends of the edges at `v`. -/
theorem lapApply_eq (θ : H → ℝ) (v : H) :
    lapApply src tgt w θ v = wdeg src tgt w v * θ v
      - (∑ e, (if tgt e = v then w e * θ (src e) else 0)
        + ∑ e, (if src e = v then w e * θ (tgt e) else 0)) := by
  have hA : ∀ e, (if tgt e = v then w e * (θ (tgt e) - θ (src e)) else 0)
      = (if tgt e = v then w e else 0) * θ v - (if tgt e = v then w e * θ (src e) else 0) := by
    intro e
    split_ifs with h
    · rw [h]; ring
    · ring
  have hB : ∀ e, (if src e = v then w e * (θ (tgt e) - θ (src e)) else 0)
      = (if src e = v then w e * θ (tgt e) else 0) - (if src e = v then w e else 0) * θ v := by
    intro e
    split_ifs with h
    · rw [h]; ring
    · ring
  unfold lapApply wdeg
  rw [Finset.sum_congr rfl fun e _ => hA e, Finset.sum_congr rfl fun e _ => hB e]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Two vectors that agree away from the reference host have the same pairing with any `θ`
vanishing at the reference host. -/
theorem sum_mul_congr_of_ref {θ f g : H → ℝ} (hθr : θ r = 0) (h : ∀ v, v ≠ r → f v = g v) :
    ∑ v, θ v * f v = ∑ v, θ v * g v :=
  Finset.sum_congr rfl fun v _ => by
    by_cases hv : v = r
    · rw [hv, hθr, zero_mul, zero_mul]
    · rw [h v hv]

omit [Fintype H] in
/-- The fixed points of the Jacobi sweep are the solutions of the grounded system. -/
theorem jacobiStep_eq_self_iff (hdeg : ∀ v, v ≠ r → wdeg src tgt w v ≠ 0) (b θ : H → ℝ) :
    jacobiStep src tgt w r b θ = θ ↔ θ r = 0 ∧ ∀ v, v ≠ r → lapApply src tgt w θ v = b v := by
  constructor
  · intro h
    have hr : θ r = 0 := by
      rw [← congrFun h r]; simp [jacobiStep]
    have hpin : pinRef r θ = θ := funext fun u => by
      unfold pinRef
      split_ifs with hu
      · rw [hu, hr]
      · rfl
    refine ⟨hr, fun v hv => ?_⟩
    have hv' := congrFun h v
    simp only [jacobiStep, hv, ite_false, hpin] at hv'
    rw [div_eq_iff (hdeg v hv)] at hv'
    rw [lapApply_eq]
    linarith
  · rintro ⟨hr, hv⟩
    have hpin : pinRef r θ = θ := funext fun u => by
      unfold pinRef
      split_ifs with hu
      · rw [hu, hr]
      · rfl
    funext v
    by_cases h : v = r
    · simp [jacobiStep, h, hr]
    · simp only [jacobiStep, h, ite_false, hpin]
      rw [div_eq_iff (hdeg v h)]
      have := hv v h
      rw [lapApply_eq] at this
      linarith

omit [Fintype H] in
/-- **The Jacobi sweep contracts.** With nonnegative weights, if every host `v ≠ r` has positive
weighted degree and the weight of its edges to the reference host is at least `1 - ρ` of it, one
sweep shrinks the largest difference between two vectors by the factor `ρ`. -/
theorem abs_jacobiStep_sub_le (hw : ∀ e, 0 ≤ w e) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (b θ θ' : H → ℝ) {m : ℝ} (hm : ∀ u, |θ u - θ' u| ≤ m) (v : H) :
    |jacobiStep src tgt w r b θ v - jacobiStep src tgt w r b θ' v| ≤ ρ * m := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm v)
  by_cases hv : v = r
  · simp only [jacobiStep, hv, ite_true, sub_self, abs_zero]
    positivity
  have hd := hdeg v hv
  simp only [jacobiStep, hv, ite_false]
  rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have hin : ∀ e, |(if tgt e = v then w e * pinRef r θ (src e) else 0)
      - (if tgt e = v then w e * pinRef r θ' (src e) else 0)|
      ≤ m * ((if tgt e = v then w e else 0) - (if tgt e = v ∧ src e = r then w e else 0)) := by
    intro e
    by_cases ht : tgt e = v
    · by_cases hs : src e = r
      · simp [ht, hs, pinRef]
      · simp only [ht, hs, pinRef, ite_true, ite_false, and_false, sub_zero]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw e), mul_comm m]
        exact mul_le_mul_of_nonneg_left (hm _) (hw e)
    · simp [ht]
  have hout : ∀ e, |(if src e = v then w e * pinRef r θ (tgt e) else 0)
      - (if src e = v then w e * pinRef r θ' (tgt e) else 0)|
      ≤ m * ((if src e = v then w e else 0) - (if src e = v ∧ tgt e = r then w e else 0)) := by
    intro e
    by_cases hs : src e = v
    · by_cases ht : tgt e = r
      · simp [ht, hs, pinRef]
      · simp only [ht, hs, pinRef, ite_true, ite_false, and_false, sub_zero]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw e), mul_comm m]
        exact mul_le_mul_of_nonneg_left (hm _) (hw e)
    · simp [hs]
  have hsum₁ : |∑ e, (if tgt e = v then w e * pinRef r θ (src e) else 0)
        - ∑ e, (if tgt e = v then w e * pinRef r θ' (src e) else 0)|
      ≤ m * (∑ e, (if tgt e = v then w e else 0)
        - ∑ e, (if tgt e = v ∧ src e = r then w e else 0)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hin e)
  have hsum₂ : |∑ e, (if src e = v then w e * pinRef r θ (tgt e) else 0)
        - ∑ e, (if src e = v then w e * pinRef r θ' (tgt e) else 0)|
      ≤ m * (∑ e, (if src e = v then w e else 0)
        - ∑ e, (if src e = v ∧ tgt e = r then w e else 0)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hout e)
  have hρv := hρ v hv
  unfold wdeg refWeight at hρv
  calc |b v + ∑ e, (if tgt e = v then w e * pinRef r θ (src e) else 0)
          + ∑ e, (if src e = v then w e * pinRef r θ (tgt e) else 0)
        - (b v + ∑ e, (if tgt e = v then w e * pinRef r θ' (src e) else 0)
          + ∑ e, (if src e = v then w e * pinRef r θ' (tgt e) else 0))|
      = |(∑ e, (if tgt e = v then w e * pinRef r θ (src e) else 0)
            - ∑ e, (if tgt e = v then w e * pinRef r θ' (src e) else 0))
          + (∑ e, (if src e = v then w e * pinRef r θ (tgt e) else 0)
            - ∑ e, (if src e = v then w e * pinRef r θ' (tgt e) else 0))| := by
        congr 1; ring
    _ ≤ |∑ e, (if tgt e = v then w e * pinRef r θ (src e) else 0)
            - ∑ e, (if tgt e = v then w e * pinRef r θ' (src e) else 0)|
          + |∑ e, (if src e = v then w e * pinRef r θ (tgt e) else 0)
            - ∑ e, (if src e = v then w e * pinRef r θ' (tgt e) else 0)| := abs_add_le _ _
    _ ≤ m * (∑ e, (if tgt e = v then w e else 0)
            - ∑ e, (if tgt e = v ∧ src e = r then w e else 0))
          + m * (∑ e, (if src e = v then w e else 0)
            - ∑ e, (if src e = v ∧ tgt e = r then w e else 0)) := add_le_add hsum₁ hsum₂
    _ ≤ ρ * m * wdeg src tgt w v := by
        unfold wdeg
        nlinarith [mul_le_mul_of_nonneg_left hρv hm0]

/-- The Jacobi sweep is a contraction of `H → ℝ` with the supremum distance, with constant `ρ`. -/
theorem jacobiStep_contracting (hw : ∀ e, 0 ≤ w e) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (b : H → ℝ) : ContractingWith (Real.toNNReal ρ) (jacobiStep src tgt w r b) := by
  refine ⟨Real.toNNReal_lt_one.2 hρ1, LipschitzWith.of_dist_le_mul fun θ θ' => ?_⟩
  rw [Real.coe_toNNReal ρ hρ0, dist_pi_le_iff (mul_nonneg hρ0 dist_nonneg)]
  intro v
  rw [Real.dist_eq]
  exact abs_jacobiStep_sub_le src tgt w r hw hρ0 hdeg hρ b θ θ'
    (fun u => by rw [← Real.dist_eq]; exact dist_le_pi_dist θ θ' u) v

/-- If every host other than the reference host has an edge of positive weight to it, some
`ρ < 1` satisfies the contraction hypothesis of `jacobiStep_contracting`. -/
theorem exists_contraction_rate (hw : ∀ e, 0 ≤ w e)
    (href : ∀ v, v ≠ r → 0 < refWeight src tgt w r v) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ (∀ v, v ≠ r → 0 < wdeg src tgt w v) ∧
      ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v := by
  have hle : ∀ v, refWeight src tgt w r v ≤ wdeg src tgt w v := by
    intro v
    have h1 : ∀ e, (if tgt e = v ∧ src e = r then w e else 0) ≤ (if tgt e = v then w e else 0) := by
      intro e
      by_cases ht : tgt e = v <;> by_cases hs : src e = r <;> simp [ht, hs, hw e]
    have h2 : ∀ e, (if src e = v ∧ tgt e = r then w e else 0) ≤ (if src e = v then w e else 0) := by
      intro e
      by_cases hs : src e = v <;> by_cases ht : tgt e = r <;> simp [ht, hs, hw e]
    exact add_le_add (Finset.sum_le_sum fun e _ => h1 e) (Finset.sum_le_sum fun e _ => h2 e)
  have hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v := fun v hv => (href v hv).trans_le (hle v)
  -- The largest ratio `1 - refWeight / wdeg` over the hosts other than `r`.
  let f : H → ℝ := fun v => if v = r then 0 else 1 - refWeight src tgt w r v / wdeg src tgt w v
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ f ⟨r, Finset.mem_univ r⟩
  refine ⟨f v₀, ?_, ?_, hdeg, fun v hv => ?_⟩
  · have := hv₀ r (Finset.mem_univ r)
    simpa [f] using this
  · simp only [f]
    split_ifs with h
    · exact zero_lt_one
    · have := div_pos (href v₀ h) (hdeg v₀ h)
      linarith
  · have h1 : f v ≤ f v₀ := hv₀ v (Finset.mem_univ v)
    simp only [f, hv, ite_false] at h1
    have hd := hdeg v hv
    have h2 : wdeg src tgt w v - refWeight src tgt w r v
        = (1 - refWeight src tgt w r v / wdeg src tgt w v) * wdeg src tgt w v := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 hd.le

/-- **The grounded system has exactly one solution** under the contraction hypothesis. -/
theorem existsUnique_grounded (hw : ∀ e, 0 ≤ w e) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (b : H → ℝ) :
    ∃! θ : H → ℝ, θ r = 0 ∧ ∀ v, v ≠ r → lapApply src tgt w θ v = b v := by
  have hc := jacobiStep_contracting src tgt w r hw hρ0 hρ1 hdeg hρ b
  have hne : ∀ v, v ≠ r → wdeg src tgt w v ≠ 0 := fun v hv => (hdeg v hv).ne'
  refine ⟨ContractingWith.fixedPoint _ hc,
    (jacobiStep_eq_self_iff src tgt w r hne b _).1 (hc.fixedPoint_isFixedPt), fun θ hθ => ?_⟩
  exact hc.fixedPoint_unique ((jacobiStep_eq_self_iff src tgt w r hne b θ).2 hθ)

/-- **`graphBlueShift` converges geometrically to the exact weighted least-squares solution**
(`graphBlueShift_dist_le`). Under the contraction hypothesis, after `n` sweeps the largest error
over the hosts is at most `‖J 0‖ ρⁿ / (1 - ρ)`, where `J 0` is the first sweep from zero. -/
theorem graphBlueShift_dist_le (hw : ∀ e, 0 ≤ w e) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (y : E → ℝ) {θ : H → ℝ} (hθr : θ r = 0)
    (hθ : ∀ v, v ≠ r → lapApply src tgt w θ v = lapRhs src tgt w y v) (n : ℕ) :
    dist (graphBlueShift src tgt w y r n) θ
      ≤ dist (0 : H → ℝ) (jacobiStep src tgt w r (lapRhs src tgt w y) 0) * ρ ^ n / (1 - ρ) := by
  have hc := jacobiStep_contracting src tgt w r hw hρ0 hρ1 hdeg hρ (lapRhs src tgt w y)
  have hne : ∀ v, v ≠ r → wdeg src tgt w v ≠ 0 := fun v hv => (hdeg v hv).ne'
  have hfix : θ = ContractingWith.fixedPoint _ hc :=
    hc.fixedPoint_unique ((jacobiStep_eq_self_iff src tgt w r hne _ θ).2 ⟨hθr, hθ⟩)
  rw [hfix]
  have := hc.apriori_dist_iterate_fixedPoint_le 0 n
  rwa [Real.coe_toNNReal ρ hρ0] at this

/-- A linear estimator `∑ e, a e * y e` of `∑ v, c v * θ v` is unbiased when its mean equals the
estimand for every offset vector `θ` with `θ r = 0`, the measurement errors having mean zero. -/
def LinUnbiased (c : H → ℝ) (a : E → ℝ) : Prop :=
  ∀ θ : H → ℝ, θ r = 0 → ∑ e, a e * (θ (tgt e) - θ (src e)) = ∑ v, c v * θ v

/-- The variance `∑ e, a e ^ 2 / w e` of `∑ e, a e * y e` when the measurement errors are
uncorrelated with variances `1 / w e`. -/
noncomputable def linVariance (a : E → ℝ) : ℝ := ∑ e, a e ^ 2 / w e

/-- The estimator with coefficients `blueCoeff ψ` is unbiased for `∑ v, c v * θ v` when `ψ`
solves `(L ψ) v = c v` at every host `v` other than the reference host. -/
theorem blueCoeff_unbiased {c ψ : H → ℝ} (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v) :
    LinUnbiased src tgt r c (blueCoeff src tgt w ψ) := by
  intro θ hθr
  have h1 := sum_mul_lapApply src tgt w θ ψ
  have h2 := sum_mul_congr_of_ref r hθr hψ
  unfold blueCoeff
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The variance of the BLUE is `∑ v, c v * ψ v`, the grounded inverse Laplacian's quadratic form
at `c`. -/
theorem linVariance_blueCoeff (hw : ∀ e, 0 < w e) {c ψ : H → ℝ} (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v) :
    linVariance w (blueCoeff src tgt w ψ) = ∑ v, c v * ψ v := by
  have h1 := sum_mul_lapApply src tgt w ψ ψ
  have h2 := sum_mul_congr_of_ref r hψr hψ
  unfold linVariance blueCoeff
  have : ∀ e, (w e * (ψ (tgt e) - ψ (src e))) ^ 2 / w e
      = w e * (ψ (tgt e) - ψ (src e)) * (ψ (tgt e) - ψ (src e)) := by
    intro e
    have := (hw e).ne'
    field_simp
  rw [Finset.sum_congr rfl fun e _ => this e, ← h1, h2]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **Gauss–Markov on a measurement graph** (`graphBlue_variance_le`). For positive weights and a
solution `ψ` of the grounded system `L ψ = c`, the estimator with coefficients `blueCoeff ψ` has
the least variance among all linear unbiased estimators of `∑ v, c v * θ v`. -/
theorem graphBlue_variance_le (hw : ∀ e, 0 < w e) {c ψ : H → ℝ} (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v) {a : E → ℝ}
    (ha : LinUnbiased src tgt r c a) :
    linVariance w (blueCoeff src tgt w ψ) ≤ linVariance w a := by
  have hb := blueCoeff_unbiased src tgt w r hψ
  have horth : ∑ e, (a e - blueCoeff src tgt w ψ e) * (ψ (tgt e) - ψ (src e)) = 0 := by
    have h1 := ha ψ hψr
    have h2 := hb ψ hψr
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hsplit : ∀ e, a e ^ 2 / w e = (blueCoeff src tgt w ψ e) ^ 2 / w e
      + (a e - blueCoeff src tgt w ψ e) ^ 2 / w e
      + 2 * ((a e - blueCoeff src tgt w ψ e) * (ψ (tgt e) - ψ (src e))) := by
    intro e
    have := (hw e).ne'
    unfold blueCoeff
    field_simp
    ring
  have hkey : linVariance w a = linVariance w (blueCoeff src tgt w ψ)
      + ∑ e, (a e - blueCoeff src tgt w ψ e) ^ 2 / w e := by
    unfold linVariance
    rw [Finset.sum_congr rfl fun e _ => hsplit e, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  have hnn : 0 ≤ ∑ e, (a e - blueCoeff src tgt w ψ e) ^ 2 / w e :=
    Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hw e).le
  linarith

/-- **The weighted least-squares solution is the BLUE.** If `θhat` solves the normal equations for
the measurements `y` (`θhat r = 0`) and `ψ` solves `L ψ = c`, then `∑ v, c v * θhat v` is the
estimator with coefficients `blueCoeff ψ`. -/
theorem graphBlue_estimate_eq {c ψ : H → ℝ} (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v) (y : E → ℝ) {θhat : H → ℝ}
    (hθr : θhat r = 0) (hθ : ∀ v, v ≠ r → lapApply src tgt w θhat v = lapRhs src tgt w y v) :
    ∑ v, c v * θhat v = ∑ e, blueCoeff src tgt w ψ e * y e := by
  have h1 : ∑ v, c v * θhat v = ∑ v, θhat v * lapApply src tgt w ψ v := by
    rw [sum_mul_congr_of_ref r hθr hψ]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h1, sum_mul_lapApply_comm, sum_mul_congr_of_ref r hψr hθ, sum_mul_lapRhs]
  unfold blueCoeff
  exact Finset.sum_congr rfl fun e _ => by ring

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For pairwise independent measurement errors with variances `1 / w e`, the variance of the
linear estimator `∑ e, a e * (μ e + err e)` is `linVariance w a`. -/
theorem variance_linEst_eq {err : E → Ω → ℝ} (hm : ∀ e, MemLp (err e) 2 P)
    (hind : Pairwise fun e f => IndepFun (err e) (err f) P)
    (hvar : ∀ e, variance (err e) P = 1 / w e) (μ a : E → ℝ) :
    variance (fun ω => ∑ e, a e * (μ e + err e ω)) P = linVariance w a := by
  have hfun : (fun ω => ∑ e, a e * (μ e + err e ω))
      = fun ω => (∑ e, a e * μ e) + (∑ e, fun ω => a e * err e ω) ω := by
    funext ω
    simp only [Finset.sum_apply, mul_add, Finset.sum_add_distrib]
  have hmeas : AEStronglyMeasurable (∑ e, fun ω => a e * err e ω) P :=
    Finset.aestronglyMeasurable_sum _ fun e _ => ((hm e).const_mul (a e)).aestronglyMeasurable
  rw [hfun, variance_const_add hmeas]
  rw [IndepFun.variance_sum (fun e _ => (hm e).const_mul (a e))
    (fun e _ f _ hef => (hind hef).comp (measurable_const_mul (a e)) (measurable_const_mul (a f)))]
  unfold linVariance
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [variance_const_mul, hvar]
  ring

/-- **The graph BLUE has the least variance of all linear unbiased estimators**
(`graphBlue_variance_le_of_indep`). The measurements are `y e = θ (tgt e) - θ (src e) + err e`
with pairwise independent errors of variances `1 / w e`; `θhat ω` solves the normal equations for
the measurements drawn at `ω`; `ψ` solves `L ψ = c`. Every linear unbiased estimator of
`∑ v, c v * θ v` has at least the variance of `∑ v, c v * θhat v`. -/
theorem graphBlue_variance_le_of_indep (hw : ∀ e, 0 < w e) {err : E → Ω → ℝ}
    (hm : ∀ e, MemLp (err e) 2 P) (hind : Pairwise fun e f => IndepFun (err e) (err f) P)
    (hvar : ∀ e, variance (err e) P = 1 / w e) {θ c ψ : H → ℝ} (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v) {θhat : Ω → H → ℝ}
    (hθr : ∀ ω, θhat ω r = 0)
    (hθ : ∀ ω v, v ≠ r → lapApply src tgt w (θhat ω) v
      = lapRhs src tgt w (fun e => θ (tgt e) - θ (src e) + err e ω) v)
    {a : E → ℝ} (ha : LinUnbiased src tgt r c a) :
    variance (fun ω => ∑ v, c v * θhat ω v) P
      ≤ variance (fun ω => ∑ e, a e * (θ (tgt e) - θ (src e) + err e ω)) P := by
  have hfun : (fun ω => ∑ v, c v * θhat ω v)
      = fun ω => ∑ e, blueCoeff src tgt w ψ e * (θ (tgt e) - θ (src e) + err e ω) :=
    funext fun ω => graphBlue_estimate_eq src tgt w r hψr hψ _ (hθr ω) (hθ ω)
  rw [hfun, variance_linEst_eq w hm hind hvar (fun e => θ (tgt e) - θ (src e)),
    variance_linEst_eq w hm hind hvar (fun e => θ (tgt e) - θ (src e))]
  exact graphBlue_variance_le src tgt w r hw hψr hψ ha

/-- **The graph BLUE is unbiased.** With integrable errors of mean zero, the mean of
`∑ v, c v * θhat v` is `∑ v, c v * θ v` for every offset vector with `θ r = 0`. -/
theorem graphBlue_integral_eq {err : E → Ω → ℝ} (hint : ∀ e, Integrable (err e) P)
    (hmean : ∀ e, ∫ ω, err e ω ∂P = 0) {θ c ψ : H → ℝ} (hθ0 : θ r = 0) (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply src tgt w ψ v = c v) {θhat : Ω → H → ℝ}
    (hθr : ∀ ω, θhat ω r = 0)
    (hθ : ∀ ω v, v ≠ r → lapApply src tgt w (θhat ω) v
      = lapRhs src tgt w (fun e => θ (tgt e) - θ (src e) + err e ω) v) :
    ∫ ω, ∑ v, c v * θhat ω v ∂P = ∑ v, c v * θ v := by
  have hfun : (fun ω => ∑ v, c v * θhat ω v)
      = fun ω => ∑ e, blueCoeff src tgt w ψ e * (θ (tgt e) - θ (src e) + err e ω) :=
    funext fun ω => graphBlue_estimate_eq src tgt w r hψr hψ _ (hθr ω) (hθ ω)
  have hint' : ∀ e ∈ (Finset.univ : Finset E), Integrable
      (fun ω => blueCoeff src tgt w ψ e * (θ (tgt e) - θ (src e) + err e ω)) P :=
    fun e _ => ((integrable_const (θ (tgt e) - θ (src e))).add (hint e)).const_mul _
  rw [hfun, integral_finsetSum _ hint']
  have : ∀ e, ∫ ω, blueCoeff src tgt w ψ e * (θ (tgt e) - θ (src e) + err e ω) ∂P
      = blueCoeff src tgt w ψ e * (θ (tgt e) - θ (src e)) := by
    intro e
    rw [integral_const_mul, integral_add (integrable_const _) (hint e), integral_const, hmean e]
    simp
  rw [Finset.sum_congr rfl fun e _ => this e]
  exact blueCoeff_unbiased src tgt w r hψ θ hθ0

end Random

end GraphBlue

/-! ## Three hosts: the triangle against the star -/

section Triangle

/-- The tails of the three edges of the triangle on host `0` (the reference host) and hosts `1`,
`2`: the edges are `0 → 1`, `0 → 2` and `1 → 2`. -/
def triSrc : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The heads of the three edges of the triangle. -/
def triTgt : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The weights `w₀₁`, `w₀₂`, `w₁₂` of the three edges of the triangle. -/
def triWeights {K : Type*} (w₀₁ w₀₂ w₁₂ : K) : Fin 3 → K := ![w₀₁, w₀₂, w₁₂]

/-- The estimand `θ₂ - θ₁`, the offset between the hosts `1` and `2`. -/
def triDiff {K : Type*} [Ring K] : Fin 3 → K := ![0, -1, 1]

/-- The sum `w₀₁ w₀₂ + w₀₁ w₁₂ + w₀₂ w₁₂` of the products of the triangle's weights in pairs. -/
def triS {K : Type*} [CommRing K] (w₀₁ w₀₂ w₁₂ : K) : K := w₀₁ * w₀₂ + w₀₁ * w₁₂ + w₀₂ * w₁₂

/-- The solution `(0, -w₀₂ / S, w₀₁ / S)` of the grounded system `L ψ = triDiff`, with `S` the sum
`triS` of the products of the weights in pairs. -/
def triPotential {K : Type*} [Field K] (w₀₁ w₀₂ w₁₂ : K) : Fin 3 → K :=
  ![0, -w₀₂ / triS w₀₁ w₀₂ w₁₂, w₀₁ / triS w₀₁ w₀₂ w₁₂]

/-- The star estimator `y₀₂ - y₀₁` of `θ₂ - θ₁`, which uses only the edges at the reference
host. -/
def starCoeff {K : Type*} [Ring K] : Fin 3 → K := ![-1, 1, 0]

variable {w₀₁ w₀₂ w₁₂ : ℝ}

/-- `triS` is positive when the two edges at the reference host have positive weight. -/
theorem triS_pos (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) (h12 : 0 ≤ w₁₂) :
    0 < triS w₀₁ w₀₂ w₁₂ := by
  unfold triS
  positivity

/-- `triPotential` solves the grounded system `L ψ = triDiff` of the triangle. -/
theorem lapApply_triPotential (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) (h12 : 0 ≤ w₁₂) :
    ∀ v, v ≠ 0 → lapApply triSrc triTgt (triWeights w₀₁ w₀₂ w₁₂) (triPotential w₀₁ w₀₂ w₁₂) v
      = triDiff v := by
  have hS := (triS_pos h01 h02 h12).ne'
  intro v hv
  fin_cases v
  · exact absurd rfl hv
  · simp [lapApply, triSrc, triTgt, triWeights, triPotential, triDiff, Fin.sum_univ_three]
    field_simp
    unfold triS
    ring
  · simp [lapApply, triSrc, triTgt, triWeights, triPotential, triDiff, Fin.sum_univ_three]
    field_simp
    unfold triS
    ring

/-- **The BLUE variance of the speaker offset on three hosts** (`triangleBlue_var_eq`). With
positive weights `w₀₁`, `w₀₂`, `w₁₂` (for example `splitWeight k R` for each pair's own Beta
shape `k` and round-trip time `R`), the BLUE of `θ₂ - θ₁` has variance
`(w₀₁ + w₀₂) / (w₀₁ w₀₂ + w₀₁ w₁₂ + w₀₂ w₁₂)`. -/
theorem triangleBlue_var_eq (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) (h12 : 0 < w₁₂) :
    linVariance (triWeights w₀₁ w₀₂ w₁₂)
        (blueCoeff triSrc triTgt (triWeights w₀₁ w₀₂ w₁₂) (triPotential w₀₁ w₀₂ w₁₂))
      = (w₀₁ + w₀₂) / (w₀₁ * w₀₂ + w₀₁ * w₁₂ + w₀₂ * w₁₂) := by
  have hw : ∀ e, 0 < triWeights w₀₁ w₀₂ w₁₂ e := by
    intro e; fin_cases e <;> simp [triWeights, h01, h02, h12]
  rw [linVariance_blueCoeff triSrc triTgt _ 0 hw (by simp [triPotential])
    (lapApply_triPotential h01 h02 h12.le)]
  have hS := (triS_pos h01 h02 h12.le).ne'
  simp [Fin.sum_univ_three, triDiff, triPotential]
  unfold triS at hS ⊢
  field_simp
  ring

/-- **No linear unbiased estimator of the speaker offset beats the triangle formula.** Every
linear unbiased estimator of `θ₂ - θ₁` from the three edges has variance at least
`(w₀₁ + w₀₂) / (w₀₁ w₀₂ + w₀₁ w₁₂ + w₀₂ w₁₂)`. -/
theorem triangleBlue_var_le (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) (h12 : 0 < w₁₂)
    {a : Fin 3 → ℝ} (ha : LinUnbiased triSrc triTgt 0 triDiff a) :
    (w₀₁ + w₀₂) / (w₀₁ * w₀₂ + w₀₁ * w₁₂ + w₀₂ * w₁₂) ≤ linVariance (triWeights w₀₁ w₀₂ w₁₂) a := by
  have hw : ∀ e, 0 < triWeights w₀₁ w₀₂ w₁₂ e := by
    intro e; fin_cases e <;> simp [triWeights, h01, h02, h12]
  rw [← triangleBlue_var_eq h01 h02 h12]
  exact graphBlue_variance_le triSrc triTgt _ 0 hw (by simp [triPotential])
    (lapApply_triPotential h01 h02 h12.le) ha

/-- The star estimator `y₀₂ - y₀₁` is unbiased for `θ₂ - θ₁`. -/
theorem starCoeff_unbiased : LinUnbiased triSrc triTgt 0 triDiff (starCoeff : Fin 3 → ℝ) := by
  intro θ hθ
  simp [Fin.sum_univ_three, starCoeff, triSrc, triTgt, triDiff, hθ]

/-- The star estimator has variance `1 / w₀₁ + 1 / w₀₂`. -/
theorem linVariance_starCoeff :
    linVariance (triWeights w₀₁ w₀₂ w₁₂) (starCoeff : Fin 3 → ℝ) = 1 / w₀₁ + 1 / w₀₂ := by
  simp [linVariance, Fin.sum_univ_three, starCoeff, triWeights]

/-- **The triangle BLUE strictly beats the star** (`triangleBlue_lt_star`). Whenever the edge
between the two speakers' hosts has positive weight, the BLUE variance of `θ₂ - θ₁` is strictly
below the variance `1 / w₀₁ + 1 / w₀₂` of the star estimator. With `w₁₂ = 0` the two are equal. -/
theorem triangleBlue_lt_star (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) (h12 : 0 < w₁₂) :
    (w₀₁ + w₀₂) / (w₀₁ * w₀₂ + w₀₁ * w₁₂ + w₀₂ * w₁₂) < 1 / w₀₁ + 1 / w₀₂ := by
  rw [div_add_div _ _ h01.ne' h02.ne', div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos (add_pos h01 h02) (add_pos h01 h02)) h12]

/-- With no edge between the speakers' hosts (`w₁₂ = 0`) the triangle formula is the star's
variance `1 / w₀₁ + 1 / w₀₂`. -/
theorem triangleBlue_var_eq_star_of_zero (h01 : 0 < w₀₁) (h02 : 0 < w₀₂) :
    (w₀₁ + w₀₂) / (w₀₁ * w₀₂ + w₀₁ * 0 + w₀₂ * 0) = 1 / w₀₁ + 1 / w₀₂ := by
  field_simp
  ring

/-- `splitWeight k R` is positive for a nonnegative shape `k` and a nonzero round-trip time `R`. -/
theorem splitWeight_pos {k R : ℝ} (hk : 0 ≤ k) (hR : R ≠ 0) : 0 < splitWeight k R := by
  unfold splitWeight
  positivity

end Triangle

end Unisono.Solutions.Optimal.V2
