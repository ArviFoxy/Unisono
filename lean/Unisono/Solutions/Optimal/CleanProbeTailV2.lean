/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Solutions.Optimal.ErgodicUpperV2
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Unisono.Solutions.StarLowerBound
public import Unisono.Spec.Models.StreamingWorld

/-!
# Non-asymptotic tails: Jacobi sweeps, empty backlogs and empirical buffer levels

This file proves bounds that hold for a finite number of iterations, probes or samples, for every
weights `c : Weights`, every finite host set and every number `R > 0` of speakers.

## The BLUE against the star estimate, and the Jacobi sweeps

* `blueAsymRisk_le_starAsymRisk`: the exact BLUE of the gauge shift on the complete host graph
  has at most the Bayes risk `starAsymRisk` of the model that observes only the edges at the
  sender.
* `jacobiAsymRisk`: the risk of the computable estimate `jacobiShift` after `n` Jacobi sweeps
  from zero. `jacobiAsymRisk_le_young` bounds it, for every `ε > 0`, by `1 + ε` times the BLUE
  risk plus `(1 + 1 / ε) (c.sync + c.tracking) A²`, where `A` bounds the distance of the sweeps
  from the BLUE; `dist_jacobiShift_blueShift_le` gives `A = edgeMeasBound m f ρⁿ / (1 - ρ)` for a
  rate `ρ` in `(0, 1)`. `jacobiAsymRisk_le_blue_add` takes `ε = ρⁿ`: the excess over the BLUE
  risk is at most `jacobiConst m f c ρ * ρⁿ`. The bound is of order `ρⁿ` rather than `ρ²ⁿ`
  because the cost of the BLUE's error plus the sweep residual has a cross term linear in the
  residual, and the `n`-sweep estimate is biased, so that term need not vanish.
  `jacobiAsymRisk_eventually_le_vanTrees` combines this with the Van Trees bound: after enough
  sweeps the risk is within `ε` of `vanTreesFactor m` times the Bayes risk.

## Backlogs at probe times

The backlog of a nondecreasing paused time `X` (`GenerativeWorld.backlog`) obeys the Lindley
step `backlog (t + Δ) ≤ max (backlog t - Δ) 0 + (X (t + Δ) - X t)` (`backlog_add_le`).
Telescoping it (`sum_min_le_of_lindley`) bounds the number of probe times `t₀ + k Δ` with a
backlog of at least `Δ`: `Δ` times their number is at most the backlog at `t₀` plus the growth
of `X` over the window (`busy_slots_le_of_backlog_add_inc`). For a compound-Poisson episode
process this has an exponential tail (`measure_busy_slots_gt_le`, and its instances for the
pauses of hosts and links and the outages of links of the streaming prior). A slot that begins
with a backlog of at most `Δ` and in which no episode begins ends with an empty backlog
(`backlog_eq_zero_of_quiet`).

`measure_no_success_le` is the probabilistic core: for independent trials whose eligibility the
earlier trials decide, the probability that no eligible trial succeeds while at least `n` are
eligible is at most `q ^ n`, for a failure probability `q`. With the Lindley recursion it gives
`measure_no_zero_backlog_le`: the probability that the backlog of a compound-Poisson episode
process is positive at each of `N` probe times decays exponentially in `N`.

## The coupled buffer search on empirical delay curves

`coupledGridOpt_empirical_excess_le`: run on the empirical delay tails of windows of `N`
independent delays, the coupled grid search `coupledGridOpt` chooses levels whose true objective
is within `gridDiscErr + 2 W η` of that of all levels in the range of the grid, except with
probability at most `2 R (K + 1) exp (-2 N η²)`. The deterministic step is
`coupledObj_le_of_close`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {H : Type} {R : ℕ}

/-! ## The BLUE against the star-only Bayes estimate -/

section Star

variable [Fintype H] [DecidableEq H]

/-- **The BLUE beats the star-only Bayes estimate** (`blueAsymRisk_le_starAsymRisk`): the
expected asymmetry cost of the exact BLUE on the complete host graph is at most the Bayes risk
of the model that observes only the edges at the sender. -/
theorem blueAsymRisk_le_starAsymRisk (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    blueAsymRisk m f c ≤ Unisono.Solutions.Baseline.starAsymRisk m f c := by
  rw [Unisono.Solutions.Baseline.starAsymRisk_eq_ofReal,
    Unisono.Solutions.Baseline.starAsymRiskAt_eq_const]
  exact blueAsymRisk_le_starRisk m f c hR

end Star

/-! ## The risk of `n` Jacobi sweeps -/

/-- **One sweep from zero moves no host further than the largest measurement**
(`dist_zero_jacobiStep_le`): if every edge measurement is at most `Y` in size, the first Jacobi
sweep from zero is at most `Y` in size at every host. -/
theorem dist_zero_jacobiStep_le {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (r : V)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v) (y : E → ℝ) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ e, |y e| ≤ Y) :
    dist (0 : V → ℝ) (jacobiStep src tgt w r (lapRhs src tgt w y) 0) ≤ Y := by
  refine (dist_pi_le_iff hY0).2 fun v => ?_
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  unfold jacobiStep
  split_ifs with hv
  · rw [abs_zero]
    exact hY0
  · have hpin : ∀ u, pinRef r (0 : V → ℝ) u = 0 := fun u => by
      unfold pinRef
      split_ifs <;> rfl
    simp only [hpin, mul_zero, ite_self, Finset.sum_const_zero, add_zero]
    have hd := hdeg v hv
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have hterm : ∀ (p : Prop) [Decidable p] (e : E),
        |(if p then w e * y e else 0)| ≤ (if p then w e else 0) * Y := fun p _ e => by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hw e)]
        exact mul_le_mul_of_nonneg_left (hY e) (hw e)
      · simp
    unfold lapRhs wdeg
    calc |∑ e, (if tgt e = v then w e * y e else 0) - ∑ e, (if src e = v then w e * y e else 0)|
        ≤ |∑ e, (if tgt e = v then w e * y e else 0)|
          + |∑ e, (if src e = v then w e * y e else 0)| := abs_sub _ _
      _ ≤ ∑ e, |(if tgt e = v then w e * y e else 0)|
          + ∑ e, |(if src e = v then w e * y e else 0)| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ e, (if tgt e = v then w e else 0) * Y + ∑ e, (if src e = v then w e else 0) * Y :=
          add_le_add (Finset.sum_le_sum fun e _ => hterm _ e)
            (Finset.sum_le_sum fun e _ => hterm _ e)
      _ = Y * (∑ e, (if tgt e = v then w e else 0) + ∑ e, (if src e = v then w e else 0)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring

section Jacobi

variable [Fintype H] [DecidableEq H]

/-- The estimate of the gauge shift after `n` Jacobi sweeps from zero (`graphBlueShift` of the
edge measurements), computable in `O(n |E|)` operations. -/
noncomputable def jacobiShift (m : Told H R) (f : Member m) (n : ℕ) (s : Edge H → ℝ) : H → ℝ :=
  graphBlueShift edgeSrc edgeTgt (edgeWeight m f) (edgeMeas f s) m.sender n

/-- The single-frame risk of `n` Jacobi sweeps at split vector `s`: the posterior mean of
`shiftCost` of the speakers' true shifts minus the estimate. -/
noncomputable def jacobiAsymRiskAt (m : Told H R) (f : Member m) (c : Weights) (n : ℕ)
    (s : Edge H → ℝ) : ℝ :=
  ∫ δ, Spec.shiftCost c (fun r => extendDelta m δ (m.host r) - jacobiShift m f n s (m.host r))
    ∂(fiberMeasure m f s)

/-- **The expected asymmetry risk of `n` Jacobi sweeps** (`jacobiAsymRisk`), the counterpart of
`blueAsymRisk` for the computable estimate. -/
noncomputable def jacobiAsymRisk (m : Told H R) (f : Member m) (c : Weights) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (jacobiAsymRiskAt m f c n s) ∂(splitPrior m)

/-- Half the sum of the round-trip times of the edges: every edge measurement of splits in
`[0, 1]` is at most this in size (`abs_edgeMeas_le`). -/
noncomputable def edgeMeasBound (m : Told H R) (f : Member m) : ℝ :=
  (∑ z : Edge H, f.roundTrip (edgeSrc z) (edgeTgt z)) / 2

/-- The bound on the edge measurements is not negative. -/
theorem edgeMeasBound_nonneg (m : Told H R) (f : Member m) : 0 ≤ edgeMeasBound m f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => (f.roundTrip_pos _ _).le) (by norm_num)

/-- Every edge measurement of splits in `[0, 1]` is at most `edgeMeasBound` in size. -/
theorem abs_edgeMeas_le (m : Told H R) (f : Member m) {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Icc (0 : ℝ) 1) (z : Edge H) : |edgeMeas f s z| ≤ edgeMeasBound m f := by
  have hR := f.roundTrip_pos (edgeSrc z) (edgeTgt z)
  have h1 : |edgeMeas f s z| ≤ f.roundTrip (edgeSrc z) (edgeTgt z) / 2 := by
    rw [edgeMeas, abs_mul, abs_of_pos hR]
    have : |1 / 2 - s z| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [(hs z).1, (hs z).2]
    nlinarith [abs_nonneg (1 / 2 - s z)]
  have h2 : f.roundTrip (edgeSrc z) (edgeTgt z) ≤ ∑ z', f.roundTrip (edgeSrc z') (edgeTgt z') :=
    Finset.single_le_sum (fun z' _ => (f.roundTrip_pos _ _).le) (Finset.mem_univ z)
  unfold edgeMeasBound
  linarith

/-- **Uniform geometric convergence of the Jacobi sweeps** (`dist_jacobiShift_blueShift_le`).
There is a rate `ρ` in `(0, 1)` such that for all splits in `[0, 1]` and all `n`, after `n` sweeps
every host is within `edgeMeasBound m f * ρ ^ n / (1 - ρ)` of the exact BLUE. -/
theorem dist_jacobiShift_blueShift_le (m : Told H R) (f : Member m) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Icc (0 : ℝ) 1) → ∀ n : ℕ,
      dist (jacobiShift m f n s) (blueShift m f s) ≤ edgeMeasBound m f * ρ ^ n / (1 - ρ) := by
  obtain ⟨ρ, -, hρ1, hdeg, hρ⟩ := streaming_contraction m f
  have hρ'1 : max ρ (1 / 2) < 1 := max_lt hρ1 (by norm_num)
  have hρ'0 : 0 < max ρ (1 / 2) := lt_max_of_lt_right (by norm_num)
  refine ⟨max ρ (1 / 2), hρ'0, hρ'1, fun s hs n => ?_⟩
  have hρ' : ∀ v, v ≠ m.sender → wdeg edgeSrc edgeTgt (edgeWeight m f) v
      - refWeight edgeSrc edgeTgt (edgeWeight m f) m.sender v
      ≤ max ρ (1 / 2) * wdeg edgeSrc edgeTgt (edgeWeight m f) v := fun v hv =>
    (hρ v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hdeg v hv).le)
  have hw : ∀ z, 0 ≤ edgeWeight m f z := fun z => (edgeWeight_pos m f z).le
  have hmain := graphBlueShift_dist_le edgeSrc edgeTgt (edgeWeight m f) m.sender hw
    hρ'0.le hρ'1 hdeg hρ' (edgeMeas f s) (blueShift_sender m f s)
    (fun v hv => blueShift_normal m f s hv) n
  have hJ := dist_zero_jacobiStep_le edgeSrc edgeTgt (edgeWeight m f) hw m.sender hdeg
    (edgeMeas f s) (edgeMeasBound_nonneg m f) (abs_edgeMeas_le m f hs)
  unfold jacobiShift
  refine hmain.trans (div_le_div_of_nonneg_right ?_ (sub_pos.2 hρ'1).le)
  exact mul_le_mul_of_nonneg_right hJ (pow_nonneg hρ'0.le n)

end Jacobi

/-- The cost of a shift as a sum over the speakers of `sync / R` times the squared deviation
from the mean plus `tracking / R` times the squared shift. -/
theorem shiftCost_eq_sum_speakers (c : Weights) (x : Fin R → ℝ) :
    Spec.shiftCost c x = ∑ r, ((c.sync : ℝ) / R * (x r - Spec.meanFin x) ^ 2
      + (c.tracking : ℝ) / R * x r ^ 2) := by
  unfold Spec.shiftCost Spec.varFin
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Young's inequality for the cost of a shift** (`shiftCost_add_le`): for every `ε > 0`, the
cost of `η + a` is at most `1 + ε` times the cost of `η` plus `1 + 1 / ε` times the cost of
`a`. -/
theorem shiftCost_add_le (c : Weights) (η a : Fin R → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Spec.shiftCost c (fun r => η r + a r)
      ≤ (1 + ε) * Spec.shiftCost c η + (1 + 1 / ε) * Spec.shiftCost c a := by
  have hsq : ∀ u v : ℝ, (u + v) ^ 2 ≤ (1 + ε) * u ^ 2 + (1 + 1 / ε) * v ^ 2 := fun u v => by
    have h : (1 + ε) * u ^ 2 + (1 + 1 / ε) * v ^ 2 - (u + v) ^ 2 = (ε * u - v) ^ 2 / ε := by
      field_simp
      ring
    have : 0 ≤ (ε * u - v) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    linarith
  have hmean : Spec.meanFin (fun r => η r + a r)
      = Spec.meanFin η + Spec.meanFin a := by
    unfold Spec.meanFin
    rw [Finset.sum_add_distrib, add_div]
  rw [shiftCost_eq_sum_speakers, shiftCost_eq_sum_speakers, shiftCost_eq_sum_speakers, hmean,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hs : (0 : ℝ) ≤ (c.sync : ℝ) / R := by positivity
  have ht : (0 : ℝ) ≤ (c.tracking : ℝ) / R := by positivity
  have h1 := mul_le_mul_of_nonneg_left
    (hsq (η r - Spec.meanFin η) (a r - Spec.meanFin a)) hs
  have h2 := mul_le_mul_of_nonneg_left (hsq (η r) (a r)) ht
  have e1 : η r + a r - (Spec.meanFin η + Spec.meanFin a)
      = (η r - Spec.meanFin η) + (a r - Spec.meanFin a) := by ring
  rw [e1]
  linarith

/-- The cost of a shift whose entries are at most `A` in size is at most
`(c.sync + c.tracking) * A ^ 2`. -/
theorem shiftCost_le_of_abs_le (c : Weights) (hR : 0 < R) {x : Fin R → ℝ} {A : ℝ}
    (hx : ∀ r, |x r| ≤ A) : Spec.shiftCost c x ≤ ((c.sync : ℝ) + c.tracking) * A ^ 2 := by
  rw [shiftCost_eq_sums c hR]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : ∑ r, x r ^ 2 ≤ R * A ^ 2 := by
    calc ∑ r, x r ^ 2 ≤ ∑ _r : Fin R, A ^ 2 := Finset.sum_le_sum fun r _ =>
          sq_le_sq' (abs_le.1 (hx r)).1 (abs_le.1 (hx r)).2
      _ = R * A ^ 2 := by simp
  have h2 : 0 ≤ (c.sync : ℝ) * (∑ r, x r) ^ 2 / R ^ 2 := by positivity
  have hst : (0 : ℝ) ≤ (c.sync : ℝ) + c.tracking := by positivity
  calc ((c.sync : ℝ) + c.tracking) * (∑ r, x r ^ 2) / R - (c.sync : ℝ) * (∑ r, x r) ^ 2 / R ^ 2
      ≤ ((c.sync : ℝ) + c.tracking) * (∑ r, x r ^ 2) / R := by linarith
    _ ≤ ((c.sync : ℝ) + c.tracking) * (R * A ^ 2) / R := by gcongr
    _ = ((c.sync : ℝ) + c.tracking) * A ^ 2 := by field_simp

section JacobiRisk

variable [Fintype H] [DecidableEq H]

/-- **The risk of the Jacobi sweeps at one split vector** (`jacobiAsymRiskAt_le`): if after `n`
sweeps every host is within `A` of the BLUE, then for every `ε > 0` the risk at `s` is at most
`1 + ε` times the BLUE's risk at `s` plus `(1 + 1 / ε) (c.sync + c.tracking) A ^ 2`. -/
theorem jacobiAsymRiskAt_le {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) (n : ℕ) {ε : ℝ} (hε : 0 < ε) {A : ℝ}
    (hA : dist (jacobiShift m f n s) (blueShift m f s) ≤ A) :
    jacobiAsymRiskAt m f c n s
      ≤ (1 + ε) * blueAsymRiskAt m f c s
        + (1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have hint1 := integrable_shiftCost_extendDelta_sub hs hpos hfin c hR (jacobiShift m f n s)
  have hint2 := integrable_shiftCost_extendDelta_sub hs hpos hfin c hR (blueShift m f s)
  have hgap : Spec.shiftCost c
      (fun r => blueShift m f s (m.host r) - jacobiShift m f n s (m.host r))
      ≤ ((c.sync : ℝ) + c.tracking) * A ^ 2 := by
    refine shiftCost_le_of_abs_le c hR fun r => ?_
    have := dist_le_pi_dist (jacobiShift m f n s) (blueShift m f s) (m.host r)
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.trans hA
  have hε' : (0 : ℝ) ≤ 1 + 1 / ε := by positivity
  unfold jacobiAsymRiskAt blueAsymRiskAt
  calc ∫ δ, Spec.shiftCost c (fun r => extendDelta m δ (m.host r) - jacobiShift m f n s (m.host r))
        ∂(fiberMeasure m f s)
      ≤ ∫ δ, ((1 + ε)
          * Spec.shiftCost c (fun r => extendDelta m δ (m.host r) - blueShift m f s (m.host r))
          + (1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2)) ∂(fiberMeasure m f s) := by
        refine integral_mono hint1 ((hint2.const_mul _).add (integrable_const _)) fun δ => ?_
        have h := shiftCost_add_le c
          (fun r => extendDelta m δ (m.host r) - blueShift m f s (m.host r))
          (fun r => blueShift m f s (m.host r) - jacobiShift m f n s (m.host r)) hε
        have e : (fun r => (extendDelta m δ (m.host r) - blueShift m f s (m.host r))
            + (blueShift m f s (m.host r) - jacobiShift m f n s (m.host r)))
            = fun r => extendDelta m δ (m.host r) - jacobiShift m f n s (m.host r) := by
          funext r
          ring
        rw [e] at h
        exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hgap hε') _)
    _ = (1 + ε) * ∫ δ, Spec.shiftCost c
          (fun r => extendDelta m δ (m.host r) - blueShift m f s (m.host r)) ∂(fiberMeasure m f s)
        + (1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2) := by
        rw [integral_add (hint2.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]

/-- **Young's bound on the risk of `n` Jacobi sweeps** (`jacobiAsymRisk_le_young`): if after `n`
sweeps every host is within `A` of the BLUE for all splits in `[0, 1]`, then for every `ε > 0`
the risk is at most `1 + ε` times the BLUE risk plus `(1 + 1 / ε) (c.sync + c.tracking) A ^ 2`. -/
theorem jacobiAsymRisk_le_young (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R)
    (n : ℕ) {A : ℝ} (hA : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Icc (0 : ℝ) 1) →
      dist (jacobiShift m f n s) (blueShift m f s) ≤ A) {ε : ℝ} (hε : 0 < ε) :
    jacobiAsymRisk m f c n ≤ ENNReal.ofReal (1 + ε) * blueAsymRisk m f c
      + ENNReal.ofReal ((1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2)) := by
  have hQ0 : 0 ≤ (1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2) := by
    have : (0 : ℝ) ≤ 1 + 1 / ε := by positivity
    positivity
  have hae : ∀ᵐ s ∂(splitPrior m), ENNReal.ofReal (jacobiAsymRiskAt m f c n s)
      ≤ ENNReal.ofReal (1 + ε) * ENNReal.ofReal (blueAsymRiskAt m f c s)
        + ENNReal.ofReal ((1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2)) := by
    filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hpos, hfin⟩
    have hs' : ∀ z, s z ∈ Set.Icc (0 : ℝ) 1 := fun z => Set.Ioo_subset_Icc_self (hs z)
    have hb : 0 ≤ blueAsymRiskAt m f c s := integral_nonneg fun δ => Spec.shiftCost_nonneg c _
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) hb) hQ0]
    exact ENNReal.ofReal_le_ofReal (jacobiAsymRiskAt_le hs hpos hfin c hR n hε (hA s hs'))
  unfold jacobiAsymRisk blueAsymRisk
  calc ∫⁻ s, ENNReal.ofReal (jacobiAsymRiskAt m f c n s) ∂(splitPrior m)
      ≤ ∫⁻ s, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (blueAsymRiskAt m f c s)
        + ENNReal.ofReal ((1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2)))
          ∂(splitPrior m) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (1 + ε) * ∫⁻ s, ENNReal.ofReal (blueAsymRiskAt m f c s) ∂(splitPrior m)
        + ENNReal.ofReal ((1 + 1 / ε) * (((c.sync : ℝ) + c.tracking) * A ^ 2)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]

/-- The BLUE risk is finite. -/
theorem blueAsymRisk_ne_top (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    blueAsymRisk m f c ≠ ⊤ := by
  rw [blueAsymRisk_eq_blueVar m f c hR]
  exact ENNReal.ofReal_ne_top

/-- The constant of the Jacobi excess risk for rate `ρ`: the BLUE risk plus twice
`(c.sync + c.tracking) (edgeMeasBound m f / (1 - ρ)) ^ 2`. -/
noncomputable def jacobiConst (m : Told H R) (f : Member m) (c : Weights) (ρ : ℝ) : ℝ :=
  (blueAsymRisk m f c).toReal
    + 2 * (((c.sync : ℝ) + c.tracking) * (edgeMeasBound m f / (1 - ρ)) ^ 2)

/-- **The risk of `n` Jacobi sweeps is within `O(ρⁿ)` of the BLUE risk**
(`jacobiAsymRisk_le_blue_add`). There is a rate `ρ` in `(0, 1)` such that for every `n`, the
risk of `n` sweeps is at most the BLUE risk plus `jacobiConst m f c ρ * ρ ^ n`. The bound is of
order `ρⁿ` rather than `ρ²ⁿ` because the cost of the BLUE's error plus the sweep residual has a
cross term linear in the residual, which need not vanish for the biased `n`-sweep estimate. -/
theorem jacobiAsymRisk_le_blue_add (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      jacobiAsymRisk m f c n
        ≤ blueAsymRisk m f c + ENNReal.ofReal (jacobiConst m f c ρ * ρ ^ n) := by
  obtain ⟨ρ, hρ0, hρ1, hdist⟩ := dist_jacobiShift_blueShift_le m f
  refine ⟨ρ, hρ0, hρ1, fun n => ?_⟩
  set x : ℝ := ρ ^ n with hx_def
  have hx0 : 0 < x := pow_pos hρ0 n
  have hx1 : x ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  set V := (blueAsymRisk m f c).toReal with hV_def
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hBV : blueAsymRisk m f c = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (blueAsymRisk_ne_top m f c hR)).symm
  set K := ((c.sync : ℝ) + c.tracking) * (edgeMeasBound m f / (1 - ρ)) ^ 2 with hK_def
  have hK0 : 0 ≤ K := by positivity
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
  have hyoung := jacobiAsymRisk_le_young m f c hR n (A := edgeMeasBound m f * x / (1 - ρ))
    (fun s hs => hdist s hs n) hx0
  have hQ : (1 + 1 / x) * (((c.sync : ℝ) + c.tracking) * (edgeMeasBound m f * x / (1 - ρ)) ^ 2)
      = K * x * (x + 1) := by
    rw [hK_def]
    field_simp
  rw [hQ, hBV, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) hV0) (by positivity)] at hyoung
  refine hyoung.trans ?_
  have hJ : jacobiConst m f c ρ = V + 2 * K := by rw [jacobiConst, hV_def, hK_def]
  rw [hJ, hBV, ← ENNReal.ofReal_add hV0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_nonneg hK0 hx0.le, mul_le_mul_of_nonneg_left hx1 (mul_nonneg hK0 hx0.le)]

/-- **Enough Jacobi sweeps reach the BLUE risk** (`jacobiAsymRisk_eventually_le`): for every
`ε > 0`, from some number of sweeps on the risk is at most the BLUE risk plus `ε`. -/
theorem jacobiAsymRisk_eventually_le (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, jacobiAsymRisk m f c n ≤ blueAsymRisk m f c + ENNReal.ofReal ε := by
  obtain ⟨ρ, hρ0, hρ1, hbound⟩ := jacobiAsymRisk_le_blue_add m f c hR
  have hC0 : 0 ≤ jacobiConst m f c ρ := by
    unfold jacobiConst
    have : 0 ≤ (1 - ρ) := (sub_pos.2 hρ1).le
    positivity
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (by linarith : 0 < jacobiConst m f c ρ + 1)) hρ1
  refine ⟨n₀, fun n hn => (hbound n).trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)⟩
  have hpow : ρ ^ n ≤ ρ ^ n₀ := pow_le_pow_of_le_one hρ0.le hρ1.le hn
  have h2 : jacobiConst m f c ρ * ρ ^ n ≤ jacobiConst m f c ρ * (ε / (jacobiConst m f c ρ + 1)) :=
    mul_le_mul_of_nonneg_left (hpow.trans hn₀.le) hC0
  have h3 : jacobiConst m f c ρ * (ε / (jacobiConst m f c ρ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Enough Jacobi sweeps are within the Van Trees factor of the Bayes risk**
(`jacobiAsymRisk_eventually_le_vanTrees`): when every edge shape exceeds two, for every `ε > 0`,
from some number of sweeps on the risk is at most `vanTreesFactor m` times the Bayes risk plus
`ε`. -/
theorem jacobiAsymRisk_eventually_le_vanTrees (m : Told H R) (f : Member m) (c : Weights)
    (hR : 0 < R) (hk : ∀ z : Edge H, 2 < m.edgeShape z) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, jacobiAsymRisk m f c n
      ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c + ENNReal.ofReal ε := by
  obtain ⟨n₀, hn₀⟩ := jacobiAsymRisk_eventually_le m f c hR hε
  exact ⟨n₀, fun n hn => (hn₀ n hn).trans
    (add_le_add_left (blueAsymRisk_le_vanTrees_mul_bayesAsymRisk m f c hR hk) _)⟩

end JacobiRisk

/-! ## The Lindley recursion of a backlog -/

/-- **The Lindley step of a backlog** (`backlog_add_le`): for a nondecreasing paused time `X` and
`Δ ≥ 0`, the backlog at `t + Δ` is at most the backlog at `t` less `Δ`, floored at zero, plus
what `X` grows by from `t` to `t + Δ`. -/
theorem backlog_add_le {X : ℝ → ℝ} (hX : Monotone X) (t : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    GenerativeWorld.backlog X (t + Δ)
      ≤ max (GenerativeWorld.backlog X t - Δ) 0 + (X (t + Δ) - X t) := by
  have hJ : 0 ≤ X (t + Δ) - X t := sub_nonneg.2 (hX (by linarith))
  unfold GenerativeWorld.backlog
  set S := {x | ∃ s ≤ t + Δ, x = X (t + Δ) - X s - (t + Δ - s)} with hS
  set T := {x | ∃ s ≤ t, x = X t - X s - (t - s)} with hT
  have hSne : S.Nonempty := ⟨0, t + Δ, le_rfl, by ring⟩
  by_cases hbdd : BddAbove S
  · have hTbdd : BddAbove T := by
      obtain ⟨B, hB⟩ := hbdd
      refine ⟨B - (X (t + Δ) - X t) + Δ, ?_⟩
      rintro x ⟨s, hs, rfl⟩
      have := hB ⟨s, by linarith, rfl⟩
      linarith
    refine csSup_le hSne ?_
    rintro x ⟨s, hs, rfl⟩
    have h2 : sSup T - Δ ≤ max (sSup T - Δ) 0 := le_max_left _ _
    have h3 : 0 ≤ max (sSup T - Δ) 0 := le_max_right _ _
    by_cases hst : s ≤ t
    · have h1 : X t - X s - (t - s) ≤ sSup T := le_csSup hTbdd ⟨s, hst, rfl⟩
      linarith
    · rw [not_le] at hst
      have h1 : X t ≤ X s := hX hst.le
      linarith
  · rw [Real.sSup_of_not_bddAbove hbdd]
    exact add_nonneg (le_max_right _ _) hJ

/-- **Telescoping the Lindley recursion** (`sum_min_le_of_lindley`): if `b ≥ 0` and
`b (k + 1) ≤ max (b k - Δ) 0 + J k` for every `k`, then the sum over the first `N` steps of
`min Δ (b k)` is at most `b 0` plus the sum of the `J k`. -/
theorem sum_min_le_of_lindley {b J : ℕ → ℝ} {Δ : ℝ} (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, b (k + 1) ≤ max (b k - Δ) 0 + J k) (N : ℕ) :
    ∑ k ∈ Finset.range N, min Δ (b k) ≤ b 0 + ∑ k ∈ Finset.range N, J k := by
  have hk : ∀ k, min Δ (b k) ≤ b k - b (k + 1) + J k := fun k => by
    have := hstep k
    rcases le_total Δ (b k) with h | h
    · rw [min_eq_left h]
      rw [max_eq_left (by linarith)] at this
      linarith
    · rw [min_eq_right h]
      rw [max_eq_right (by linarith)] at this
      linarith
  calc ∑ k ∈ Finset.range N, min Δ (b k)
      ≤ ∑ k ∈ Finset.range N, (b k - b (k + 1) + J k) := Finset.sum_le_sum fun k _ => hk k
    _ = b 0 - b N + ∑ k ∈ Finset.range N, J k := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ b 0 + ∑ k ∈ Finset.range N, J k := by linarith [hb N]

/-- **Busy steps of a Lindley recursion** (`card_busy_mul_le_of_lindley`): under the hypotheses
of `sum_min_le_of_lindley` and `Δ ≥ 0`, `Δ` times the number of the first `N` steps with
`b k ≥ Δ` is at most `b 0` plus the sum of the `J k`. -/
theorem card_busy_mul_le_of_lindley {b J : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, b (k + 1) ≤ max (b k - Δ) 0 + J k) (N : ℕ) :
    (((Finset.range N).filter fun k => Δ ≤ b k).card : ℝ) * Δ
      ≤ b 0 + ∑ k ∈ Finset.range N, J k := by
  refine le_trans ?_ (sum_min_le_of_lindley hb hstep N)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with h
  · rw [Nat.cast_one, one_mul, min_eq_left h]
  · exact le_min hΔ (hb k)

/-- **The busy probe times of a backlog** (`busy_slots_le_of_backlog_add_inc`): for a
nondecreasing paused time `X` and probe times `t₀ + k Δ` with `Δ ≥ 0`, `Δ` times the number of
the first `N` probe times at which the backlog is at least `Δ` is at most the backlog at `t₀`
plus what `X` grows by from `t₀` to `t₀ + N Δ`. -/
theorem busy_slots_le_of_backlog_add_inc {X : ℝ → ℝ} (hX : Monotone X) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (N : ℕ) :
    (((Finset.range N).filter fun k : ℕ =>
        Δ ≤ GenerativeWorld.backlog X (t₀ + k * Δ)).card : ℝ) * Δ
      ≤ GenerativeWorld.backlog X t₀ + (X (t₀ + N * Δ) - X t₀) := by
  have hstep : ∀ k : ℕ, GenerativeWorld.backlog X (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)
      ≤ max (GenerativeWorld.backlog X (t₀ + (k : ℝ) * Δ) - Δ) 0
        + (X (t₀ + ((k + 1 : ℕ) : ℝ) * Δ) - X (t₀ + (k : ℝ) * Δ)) := fun k => by
    have h := backlog_add_le hX (t₀ + (k : ℝ) * Δ) hΔ
    have e : t₀ + (k : ℝ) * Δ + Δ = t₀ + ((k + 1 : ℕ) : ℝ) * Δ := by
      push_cast
      ring
    rwa [e] at h
  have h := card_busy_mul_le_of_lindley
    (b := fun k : ℕ => GenerativeWorld.backlog X (t₀ + (k : ℝ) * Δ))
    (J := fun k : ℕ => X (t₀ + ((k + 1 : ℕ) : ℝ) * Δ) - X (t₀ + (k : ℝ) * Δ))
    hΔ (fun k => backlog_nonneg X _) hstep N
  rw [Finset.sum_range_sub (fun k : ℕ => X (t₀ + (k : ℝ) * Δ))] at h
  simpa using h

/-- **A quiet slot clears a small backlog** (`backlog_eq_zero_of_quiet`): if the backlog at `t`
is at most `Δ ≥ 0` and the paused time does not grow from `t` to `t + Δ`, the backlog at `t + Δ`
is zero. -/
theorem backlog_eq_zero_of_quiet {X : ℝ → ℝ} (hX : Monotone X) {t Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hb : GenerativeWorld.backlog X t ≤ Δ) (hq : X (t + Δ) = X t) :
    GenerativeWorld.backlog X (t + Δ) = 0 := by
  have h := backlog_add_le hX t hΔ
  rw [hq, sub_self, add_zero, max_eq_right (by linarith)] at h
  exact le_antisymm h (backlog_nonneg X _)

/-- On a nondecreasing right-continuous path the measurable backlog `backlogM` is the backlog
`GenerativeWorld.backlog` of the model. -/
theorem backlogM_eq_backlog {X : ℝ → ℝ} (hX : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : ℝ) :
    backlogM X t = GenerativeWorld.backlog X t := by
  by_cases hb : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · have hlub : GenerativeWorld.IsBacklog X t (GenerativeWorld.backlog X t) :=
      isLUB_csSup ⟨0, t, le_rfl, by ring⟩ hb
    exact backlogM_eq hX hright hlub
  · have h0 : GenerativeWorld.backlog X t = 0 := Real.sSup_of_not_bddAbove hb
    rw [h0, backlogM_eq_iSup hright]
    refine Real.iSup_of_not_bddAbove fun ⟨B, hB⟩ => hb ⟨B + 1, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + 1 by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.2 hs).trans hq1.le
    have hqB : X t - X (t - (q : ℝ)) - (q : ℝ) ≤ B := hB ⟨⟨q, hq0⟩, rfl⟩
    have hmono : X (t - (q : ℝ)) ≤ X s := hX (by linarith)
    linarith

/-- **The busy probe times of an episode process have an exponential tail**
(`measure_busy_slots_gt_le`): for a compound-Poisson episode process with sub-exponential lengths
`(θ, M)` and `rate (M - 1) ≤ θ`, `Δ` times the number of the first `N` probe times `t₀ + k Δ` at
which the backlog is at least `Δ` exceeds `B` with probability at most
`exp (rate N Δ (M - 1) - θ B)`. -/
theorem measure_busy_slots_gt_le {Ω : Type*} [MeasurableSpace Ω] {rate θ M : ℝ} {μ : Measure ℝ}
    {X : Ω → ℝ → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hstab : rate * (M - 1) ≤ θ) (t₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (N : ℕ) (B : ℝ) :
    P {ω | B < (((Finset.range N).filter fun k : ℕ =>
        Δ ≤ GenerativeWorld.backlog (X ω) (t₀ + k * Δ)).card : ℝ) * Δ}
      ≤ ENNReal.ofReal (Real.exp (rate * (N * Δ) * (M - 1) - θ * B)) := by
  refine (measure_mono fun ω hω => ?_).trans
    (measure_backlog_add_inc_gt_le_of_subExp hX hμ hstab t₀ (by positivity : (0 : ℝ) ≤ N * Δ) B)
  have h1 := busy_slots_le_of_backlog_add_inc (hX.monotone ω) t₀ hΔ N
  rw [← backlogM_eq_backlog (hX.monotone ω) (hX.rightContinuous ω)] at h1
  have hω' : B < (((Finset.range N).filter fun k : ℕ =>
      Δ ≤ GenerativeWorld.backlog (X ω) (t₀ + k * Δ)).card : ℝ) * Δ := hω
  show B < backlogM (X ω) t₀ + (X ω (t₀ + N * Δ) - X ω t₀)
  linarith

/-! ## Trials whose eligibility the past decides -/

section Trials

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]

/-- The σ-algebra of the first `k` values `Y 0, …, Y (k - 1)` of a family of random
variables. -/
abbrev pastSigma (Y : ℕ → Ω → β) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j < k, MeasurableSpace.comap (Y j) inferInstance

/-- The past of measurable random variables is a sub-σ-algebra. -/
theorem pastSigma_le {Y : ℕ → Ω → β} (hY : ∀ k, Measurable (Y k)) (k : ℕ) :
    pastSigma Y k ≤ mΩ :=
  iSup₂_le fun j _ => (hY j).comap_le

/-- The past grows with time. -/
theorem pastSigma_mono (Y : ℕ → Ω → β) {k l : ℕ} (hkl : k ≤ l) :
    pastSigma Y k ≤ pastSigma Y l :=
  iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j < l) => MeasurableSpace.comap (Y j)
    (inferInstance : MeasurableSpace β)) j (lt_of_lt_of_le hj hkl)

/-- Every earlier value is measurable with respect to the past. -/
theorem comap_le_pastSigma (Y : ℕ → Ω → β) {j k : ℕ} (hjk : j < k) :
    MeasurableSpace.comap (Y j) inferInstance ≤ pastSigma Y k :=
  le_iSup₂ (f := fun j (_ : j < k) => MeasurableSpace.comap (Y j)
    (inferInstance : MeasurableSpace β)) j hjk

/-- For independent values, the past is independent of the present value. -/
theorem indep_pastSigma {P : Measure Ω} {Y : ℕ → Ω → β} (hY : ∀ k, Measurable (Y k))
    (hind : iIndepFun Y P) (k : ℕ) :
    Indep (pastSigma Y k) (MeasurableSpace.comap (Y k) inferInstance) P := by
  have h := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap (Y j)
      (inferInstance : MeasurableSpace β)) (fun j => (hY j).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) (S := {j | j < k}) (T := {k})
    (Set.disjoint_singleton_right.2 (lt_irrefl k))
  rw [iSup_singleton] at h
  exact h

/-- The weight of a sample after the first `k` trials: zero once an eligible trial has succeeded,
and otherwise `q⁻¹` raised to the number of eligible trials so far (`trialWeight_eq`). -/
noncomputable def trialWeight (Y : ℕ → Ω → β) (good : Set β) (q : ℝ≥0∞) (elig : ℕ → Set Ω) :
    ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun ω => trialWeight Y good q elig k ω
      * ((elig k)ᶜ.indicator 1 ω + (elig k ∩ Y k ⁻¹' goodᶜ).indicator (fun _ => q⁻¹) ω)

/-- The weight after `k` trials is measurable with respect to the past. -/
theorem measurable_trialWeight {Y : ℕ → Ω → β} {good : Set β} (hgood : MeasurableSet good)
    (q : ℝ≥0∞) {elig : ℕ → Set Ω} (helig : ∀ k, MeasurableSet[pastSigma Y k] (elig k))
    (k : ℕ) : Measurable[pastSigma Y k] (trialWeight Y good q elig k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : MeasurableSet[pastSigma Y (k + 1)] (elig k) :=
      pastSigma_mono Y (Nat.le_succ k) _ (helig k)
    have h2 : MeasurableSet[pastSigma Y (k + 1)] (Y k ⁻¹' goodᶜ) :=
      comap_le_pastSigma Y (Nat.lt_succ_self k) _ ⟨goodᶜ, hgood.compl, rfl⟩
    have ih' : Measurable[pastSigma Y (k + 1)] (trialWeight Y good q elig k) :=
      ih.mono (pastSigma_mono Y (Nat.le_succ k)) le_rfl
    exact ih'.mul ((measurable_const.indicator h1.compl).add
      (measurable_const.indicator (h1.inter h2)))

omit [MeasurableSpace β] in
/-- The weight of a sample in which no eligible trial has succeeded. -/
theorem trialWeight_eq {Y : ℕ → Ω → β} {good : Set β} {q : ℝ≥0∞} {elig : ℕ → Set Ω} (k : ℕ)
    {ω : Ω} (hω : ∀ j < k, ω ∈ elig j → Y j ω ∉ good) :
    trialWeight Y good q elig k ω
      = q⁻¹ ^ (∑ j ∈ Finset.range k, (elig j).indicator (fun _ => (1 : ℕ)) ω) := by
  induction k with
  | zero => simp [trialWeight]
  | succ k ih =>
    have hω' : ∀ j < k, ω ∈ elig j → Y j ω ∉ good := fun j hj => hω j (Nat.lt_succ_of_lt hj)
    show trialWeight Y good q elig k ω
        * ((elig k)ᶜ.indicator 1 ω + (elig k ∩ Y k ⁻¹' goodᶜ).indicator (fun _ => q⁻¹) ω) = _
    rw [ih hω', Finset.sum_range_succ]
    by_cases h1 : ω ∈ elig k
    · have h2 : Y k ω ∉ good := hω k (Nat.lt_succ_self k) h1
      have h3 : ω ∈ elig k ∩ Y k ⁻¹' goodᶜ := ⟨h1, h2⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h1), Set.indicator_of_mem h3,
        Set.indicator_of_mem h1, zero_add, pow_succ]
    · have h3 : ω ∉ elig k ∩ Y k ⁻¹' goodᶜ := fun h => h1 h.1
      rw [Set.indicator_of_mem (Set.mem_compl h1), Set.indicator_of_notMem h3,
        Set.indicator_of_notMem h1, add_zero, add_zero, Pi.one_apply, mul_one]

/-- One more trial does not raise the mean weight. -/
theorem lintegral_trialWeight_succ_le {P : Measure Ω} {Y : ℕ → Ω → β}
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P) {good : Set β}
    (hgood : MeasurableSet good) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq1 : q ≤ 1)
    (hq : ∀ k, P (Y k ⁻¹' goodᶜ) ≤ q) {elig : ℕ → Set Ω}
    (helig : ∀ k, MeasurableSet[pastSigma Y k] (elig k)) (k : ℕ) :
    ∫⁻ ω, trialWeight Y good q elig (k + 1) ω ∂P ≤ ∫⁻ ω, trialWeight Y good q elig k ω ∂P := by
  have hqtop : q ≠ ⊤ := (hq1.trans_lt ENNReal.one_lt_top).ne
  set V := trialWeight Y good q elig k with hV_def
  have hVm : Measurable[pastSigma Y k] V := measurable_trialWeight hgood q helig k
  have hV : Measurable V := hVm.mono (pastSigma_le hY k) le_rfl
  have hE : MeasurableSet (elig k) := pastSigma_le hY k _ (helig k)
  have hGm : MeasurableSet[MeasurableSpace.comap (Y k) inferInstance] (Y k ⁻¹' goodᶜ) :=
    ⟨goodᶜ, hgood.compl, rfl⟩
  have hG : MeasurableSet (Y k ⁻¹' goodᶜ) := hY k hgood.compl
  have hsplit : ∀ ω, trialWeight Y good q elig (k + 1) ω
      = (elig k)ᶜ.indicator V ω
        + (elig k).indicator (fun ω => V ω * q⁻¹) ω
          * (Y k ⁻¹' goodᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    show V ω * ((elig k)ᶜ.indicator 1 ω + (elig k ∩ Y k ⁻¹' goodᶜ).indicator (fun _ => q⁻¹) ω)
      = _
    by_cases h1 : ω ∈ elig k
    · by_cases h2 : Y k ω ∈ good
      · simp [Set.indicator, h1, h2]
      · simp [Set.indicator, h1, h2]
    · simp [Set.indicator, h1]
  rw [lintegral_congr hsplit, lintegral_add_left (hV.indicator hE.compl),
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (pastSigma_le hY k) (hY k).comap_le (indep_pastSigma hY hind k)
      ((hVm.mul_const _).indicator (helig k)) (measurable_const.indicator hGm),
    lintegral_indicator_const hG, one_mul]
  calc ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P
        + (∫⁻ ω, (elig k).indicator (fun ω => V ω * q⁻¹) ω ∂P) * P (Y k ⁻¹' goodᶜ)
      ≤ ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P
        + (∫⁻ ω, (elig k).indicator (fun ω => V ω * q⁻¹) ω ∂P) * q := by
        gcongr
        exact hq k
    _ = ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P + ∫⁻ ω, (elig k).indicator V ω ∂P := by
        rw [lintegral_indicator hE, lintegral_indicator hE,
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hq0), mul_assoc,
          ENNReal.inv_mul_cancel hq0 hqtop, mul_one]
    _ = ∫⁻ ω, V ω ∂P := by
        rw [← lintegral_add_left (hV.indicator hE.compl)]
        exact lintegral_congr fun ω => Set.indicator_compl_add_self_apply _ _ _

/-- **Trials whose eligibility the past decides** (`measure_no_success_le`). Let `Y 0, Y 1, …`
be independent, let trial `k` succeed when `Y k ∈ good`, which fails to happen with probability
at most `q ≤ 1`, and let the eligibility `elig k` of trial `k` be decided by
`Y 0, …, Y (k - 1)`. Then the probability that no eligible trial among the first `N` succeeds
while at least `n` of them are eligible is at most `q ^ n`. -/
theorem measure_no_success_le {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → β}
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P) {good : Set β}
    (hgood : MeasurableSet good) {q : ℝ≥0∞} (hq1 : q ≤ 1) (hq : ∀ k, P (Y k ⁻¹' goodᶜ) ≤ q)
    {elig : ℕ → Set Ω} (helig : ∀ k, MeasurableSet[pastSigma Y k] (elig k)) (N n : ℕ) :
    P {ω | (∀ k < N, ω ∈ elig k → Y k ω ∉ good)
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω} ≤ q ^ n := by
  by_cases hq0 : q = 0
  · subst hq0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      exact prob_le_one
    · rw [zero_pow hn.ne', nonpos_iff_eq_zero]
      refine measure_mono_null (t := ⋃ k, Y k ⁻¹' goodᶜ) (fun ω hω => ?_)
        (measure_iUnion_null fun k => le_antisymm (hq k) zero_le)
      obtain ⟨h1, h2⟩ := hω
      have hpos : 0 < ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω :=
        lt_of_lt_of_le hn h2
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hel : ω ∈ elig k := by
        by_contra hne
        exact hk' (Set.indicator_of_notMem hne _)
      exact Set.mem_iUnion.2 ⟨k, h1 k (Finset.mem_range.1 hk) hel⟩
  have hqtop : q ≠ ⊤ := (hq1.trans_lt ENNReal.one_lt_top).ne
  have hint : ∀ k, ∫⁻ ω, trialWeight Y good q elig k ω ∂P ≤ 1 := by
    intro k
    induction k with
    | zero => simp [trialWeight]
    | succ k ih =>
      exact (lintegral_trialWeight_succ_le hY hind hgood hq0 hq1 hq helig k).trans ih
  have hVm : Measurable (trialWeight Y good q elig N) :=
    (measurable_trialWeight hgood q helig N).mono (pastSigma_le hY N) le_rfl
  have hsub : {ω | (∀ k < N, ω ∈ elig k → Y k ω ∉ good)
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ⊆ {ω | 1 ≤ q ^ n * trialWeight Y good q elig N ω} := by
    rintro ω ⟨h1, h2⟩
    show 1 ≤ q ^ n * trialWeight Y good q elig N ω
    rw [trialWeight_eq N h1]
    calc (1 : ℝ≥0∞) = q ^ n * q⁻¹ ^ n := by
          rw [← mul_pow, ENNReal.mul_inv_cancel hq0 hqtop, one_pow]
      _ ≤ q ^ n * q⁻¹ ^ (∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω) := by
          gcongr
          · exact ENNReal.one_le_inv.2 hq1
  calc P {ω | (∀ k < N, ω ∈ elig k → Y k ω ∉ good)
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ≤ P {ω | 1 ≤ q ^ n * trialWeight Y good q elig N ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, q ^ n * trialWeight Y good q elig N ω ∂P) / 1 :=
        meas_ge_le_lintegral_div (hVm.const_mul _).aemeasurable one_ne_zero ENNReal.one_ne_top
    _ = q ^ n * ∫⁻ ω, trialWeight Y good q elig N ω ∂P := by
        rw [div_one, lintegral_const_mul _ hVm]
    _ ≤ q ^ n * 1 := by gcongr; exact hint N
    _ = q ^ n := mul_one _

end Trials

/-! ## A probe time with an empty backlog -/

/-- The Lindley recursion from `β` with step `Δ` and increments `J`: `β`, then
`max (b - Δ) 0 + max (J k) 0`. -/
noncomputable def lindleyFrom (β Δ : ℝ) (J : ℕ → ℝ) : ℕ → ℝ
  | 0 => β
  | k + 1 => max (lindleyFrom β Δ J k - Δ) 0 + max (J k) 0

/-- The Lindley recursion from `β ≥ 0` is not negative. -/
theorem lindleyFrom_nonneg {β : ℝ} (hβ : 0 ≤ β) (Δ : ℝ) (J : ℕ → ℝ) :
    ∀ k, 0 ≤ lindleyFrom β Δ J k
  | 0 => hβ
  | _ + 1 => add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- The Lindley recursion of the first `k` values of a family is measurable with respect to their
past. -/
theorem measurable_lindleyFrom {Ω : Type*} {Y : ℕ → Ω → ℝ} (β Δ : ℝ) (k : ℕ) :
    Measurable[pastSigma Y k] fun ω => lindleyFrom β Δ (fun j => Y j ω) k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hY : Measurable[pastSigma Y (k + 1)] (Y k) :=
      measurable_iff_comap_le.2 (comap_le_pastSigma Y (Nat.lt_succ_self k))
    have ih' : Measurable[pastSigma Y (k + 1)] fun ω => lindleyFrom β Δ (fun j => Y j ω) k :=
      ih.mono (pastSigma_mono Y (Nat.le_succ k)) le_rfl
    show Measurable[pastSigma Y (k + 1)] fun ω =>
      max (lindleyFrom β Δ (fun j => Y j ω) k - Δ) 0 + max (Y k ω) 0
    exact ((ih'.sub_const Δ).max measurable_const).add (hY.max measurable_const)

/-- A compound-Poisson increment over a window of length `Δ ≥ 0` is zero with probability at
least `exp (-rate Δ)`: no episode begins in the window. -/
theorem le_measure_inc_eq_zero {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ}
    {X : Ω → ℝ → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate μ X P) (t : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    ENNReal.ofReal (Real.exp (-(rate * Δ))) ≤ (P.map fun ω => X ω (t + Δ) - X ω t) {0} := by
  have hlaw := hX.law t (t + Δ) (by linarith)
  rw [hlaw.map_eq]
  have e : rate * (t + Δ - t) = rate * Δ := by ring
  rw [e, GenerativeWorld.pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
  refine le_trans ?_ (le_tsum _ 0)
  have hsum0 : GenerativeWorld.sumLaw μ 0 = Measure.dirac 0 := rfl
  rw [smul_apply, hsum0, poissonMeasure_singleton,
    Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hΔ)]
  simp

/-- **Some probe time finds the backlog empty, except with exponentially small probability**
(`measure_no_zero_backlog_le`). Let `X` be a compound-Poisson episode process with sub-exponential
lengths `(θ, M)` and `rate (M - 1) ≤ θ`, and probe at `t₀ + (k + 1) Δ` for `k < N`, `Δ > 0`.
For `β ≥ 0`, `S` and `n` with `n Δ + β + S ≤ N Δ`, the probability that the backlog is positive at
every probe time is at most `exp (-θ β) + exp (rate N Δ (M - 1) - θ S) + (1 - exp (-rate Δ)) ^ n`.
The first term bounds the backlog at `t₀` by `β`, the second the growth of `X` over the window by
`S`; then at least `n` slots begin with a backlog below `Δ`, and each of them, independently of
the past, has no new episode with probability at least `exp (-rate Δ)` and ends empty. -/
theorem measure_no_zero_backlog_le {Ω : Type*} [MeasurableSpace Ω] {rate θ M : ℝ}
    {μ : Measure ℝ} {X : Ω → ℝ → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ) (t₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (N n : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (rate * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(rate * Δ))) ^ n := by
  have _ := hX.prob
  set t : ℕ → ℝ := fun k => t₀ + (k : ℝ) * Δ with ht
  have htmono : Monotone t := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [ht]
    nlinarith
  have htsucc : ∀ k, t k + Δ = t (k + 1) := fun k => by
    simp only [ht]
    push_cast
    ring
  -- the increments over the probe slots and measurable versions of them
  set J : ℕ → Ω → ℝ := fun k ω => X ω (t (k + 1)) - X ω (t k) with hJ_def
  have hJind : iIndepFun J P := hX.increments.nat htmono
  have hJae : ∀ k, AEMeasurable (J k) P := fun k =>
    (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  set J' : ℕ → Ω → ℝ := fun k => (hJae k).mk (J k) with hJ'_def
  have hJ'm : ∀ k, Measurable (J' k) := fun k => (hJae k).measurable_mk
  have hJJ' : ∀ k, J k =ᵐ[P] J' k := fun k => (hJae k).ae_eq_mk
  have hJ'ind : iIndepFun J' P := hJind.congr hJJ'
  -- the recursion that dominates the backlog, and the slots it lets clear
  set B : ℕ → Ω → ℝ := fun k ω => lindleyFrom β Δ (fun j => J' j ω) k with hB_def
  set elig : ℕ → Set Ω := fun k => {ω | B k ω ≤ Δ} with helig_def
  have helig : ∀ k, MeasurableSet[pastSigma J' k] (elig k) := fun k =>
    measurableSet_le (measurable_lindleyFrom β Δ k) measurable_const
  -- a slot without a new episode
  set q : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(rate * Δ))) with hq_def
  have hq1 : q ≤ 1 := by
    rw [hq_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(rate * Δ))])
  have hqk : ∀ k, P (J' k ⁻¹' ({0} : Set ℝ)ᶜ) ≤ q := by
    intro k
    have hm : MeasurableSet (J' k ⁻¹' ({0} : Set ℝ)) := hJ'm k (measurableSet_singleton 0)
    rw [Set.preimage_compl, prob_compl_eq_one_sub hm]
    have h0 : ENNReal.ofReal (Real.exp (-(rate * Δ))) ≤ P (J' k ⁻¹' {0}) := by
      have h := le_measure_inc_eq_zero hX (t k) hΔ.le
      rw [htsucc k] at h
      rwa [Measure.map_congr (hJJ' k), Measure.map_apply (hJ'm k) (measurableSet_singleton 0)]
        at h
    rw [hq_def, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h0 1
  have htrials := measure_no_success_le hJ'm hJ'ind (measurableSet_singleton (0 : ℝ)) hq1 hqk
    helig N n
  -- the events that the bound pays for
  set E₁ := {ω | β < backlogM (X ω) t₀} with hE₁
  set E₂ := {ω | S < X ω (t₀ + N * Δ) - X ω t₀} with hE₂
  set E₃ := ⋃ k, {ω | J k ω ≠ J' k ω} with hE₃
  set E₄ := {ω | (∀ k < N, ω ∈ elig k → J' k ω ∉ ({0} : Set ℝ))
      ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω} with hE₄
  have hE₃null : P E₃ = 0 := measure_iUnion_null fun k => ae_iff.1 (hJJ' k)
  have hcover : {ω | ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ⊆ ((E₁ ∪ E₂) ∪ E₃) ∪ E₄ := by
    intro ω hω
    have hω' : ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t (k + 1)) := hω
    by_contra hnot
    have h1 : ω ∉ E₁ := fun h => hnot (Or.inl (Or.inl (Or.inl h)))
    have h2 : ω ∉ E₂ := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have h3 : ω ∉ E₃ := fun h => hnot (Or.inl (Or.inr h))
    apply hnot
    right
    have hβ' : GenerativeWorld.backlog (X ω) t₀ ≤ β := by
      have h : ¬ β < backlogM (X ω) t₀ := h1
      rw [backlogM_eq_backlog (hX.monotone ω) (hX.rightContinuous ω)] at h
      exact not_lt.1 h
    have hS' : X ω (t₀ + N * Δ) - X ω t₀ ≤ S := not_lt.1 h2
    have hJJ : ∀ k, J k ω = J' k ω := fun k => by
      by_contra hne
      exact h3 (Set.mem_iUnion.2 ⟨k, hne⟩)
    have hJnn : ∀ k, 0 ≤ J k ω := fun k =>
      sub_nonneg.2 (hX.monotone ω (htmono (Nat.le_succ k)))
    have hmaxJ : ∀ k, max (J' k ω) 0 = J k ω := fun k => by
      rw [← hJJ k, max_eq_left (hJnn k)]
    have hdom : ∀ k, GenerativeWorld.backlog (X ω) (t k) ≤ B k ω := by
      intro k
      induction k with
      | zero =>
        have e : t 0 = t₀ := by simp [ht]
        rw [e]
        exact hβ'
      | succ k ih =>
        have hL := backlog_add_le (hX.monotone ω) (t k) hΔ.le
        rw [htsucc k] at hL
        show GenerativeWorld.backlog (X ω) (t (k + 1)) ≤ max (B k ω - Δ) 0 + max (J' k ω) 0
        rw [hmaxJ k]
        exact hL.trans (add_le_add_left (max_le_max (sub_le_sub_right ih Δ) le_rfl) _)
    refine ⟨fun k hk hel hJ0 => ?_, ?_⟩
    · have hJ0' : J' k ω = 0 := hJ0
      have hel' : B k ω ≤ Δ := hel
      have hBk1 : B (k + 1) ω = 0 := by
        show max (B k ω - Δ) 0 + max (J' k ω) 0 = 0
        rw [hJ0', max_self, add_zero, max_eq_right (by linarith)]
      have := hdom (k + 1)
      rw [hBk1] at this
      exact absurd (hω' k hk) (not_lt.2 this)
    · have hbusy := card_busy_mul_le_of_lindley (b := fun k => B k ω)
        (J := fun k => max (J' k ω) 0) hΔ.le (fun k => lindleyFrom_nonneg hβ Δ _ k)
        (fun k => le_rfl) N
      have hsumJ : ∑ k ∈ Finset.range N, max (J' k ω) 0 = X ω (t₀ + N * Δ) - X ω t₀ := by
        simp_rw [hmaxJ]
        rw [Finset.sum_range_sub (fun k => X ω (t k))]
        simp [ht]
      have hB0 : B 0 ω = β := rfl
      simp only [hB0, hsumJ] at hbusy
      have hpt : ∀ k, (elig k).indicator (fun _ => (1 : ℕ)) ω
          + (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω = 1 := fun k =>
        Set.indicator_self_add_compl_apply _ _ _
      have hsum1 : ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω
          + ∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω = N := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hpt k]
        simp
      have hnotle : ∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω
          ≤ ((Finset.range N).filter fun k => Δ ≤ B k ω).card := by
        rw [Finset.card_filter]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases h : ω ∈ elig k
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
          exact Nat.zero_le _
        · have hΔB : Δ ≤ B k ω := le_of_lt (not_le.1 h)
          rw [Set.indicator_of_mem (Set.mem_compl h), ite_eq_left hΔB]
      have hcast : ((∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
          * Δ ≤ β + S := by
        have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnotle) hΔ.le
        linarith
      have hsum1' : ((∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
          + ((∑ k ∈ Finset.range N, (elig k)ᶜ.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ)
          = N := by exact_mod_cast hsum1
      have hfin : (n : ℝ) * Δ
          ≤ ((∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ) * Δ := by
        nlinarith
      exact_mod_cast le_of_mul_le_mul_right hfin hΔ
  calc P {ω | ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ P (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) := measure_mono hcover
    _ ≤ P E₁ + P E₂ + P E₃ + P E₄ := by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (rate * (N * Δ) * (M - 1) - θ * S)) + 0 + q ^ n := by
        gcongr
        · exact measure_backlogM_gt_le_of_subExp hX hμ hstab t₀ hβ
        · exact measure_inc_gt_le_of_subExp hX hμ t₀ (by positivity) S
        · exact hE₃null.le
    _ = _ := by rw [add_zero]

/-! ## The backlogs of the streaming model -/

section StreamingBacklogs

variable {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
  {D : Ω → Draw H R}

/-- **The busy probe times of a host's pauses** (`streaming_hostPause_busy_slots_gt_le`): in the
streaming prior, `Δ` times the number of the first `N` probe times `t₀ + k Δ` at which the
backlog of the pauses of host `h` is at least `Δ` exceeds `B` with probability at most
`exp (rate N Δ (M - 1) - θ B)`, for the pause rate `rate` of `h`. -/
theorem streaming_hostPause_busy_slots_gt_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (h : H) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (N : ℕ) (B : ℝ) :
    P {ω | B < (((Finset.range N).filter fun k : ℕ =>
        Δ ≤ GenerativeWorld.backlog ((D ω).hostPaused h) (t₀ + k * Δ)).card : ℝ) * Δ}
      ≤ ENNReal.ofReal (Real.exp (f.hostPauseRate h * (N * Δ) * (M - 1) - θ * B)) :=
  measure_busy_slots_gt_le (streaming_hostPaused_episode hD h) (hsub.host h) (hst.host h) t₀ hΔ
    N B

/-- **The busy probe times of a link's pauses** (`streaming_linkPause_busy_slots_gt_le`). -/
theorem streaming_linkPause_busy_slots_gt_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (N : ℕ) (B : ℝ) :
    P {ω | B < (((Finset.range N).filter fun k : ℕ =>
        Δ ≤ GenerativeWorld.backlog ((D ω).linkPaused i j) (t₀ + k * Δ)).card : ℝ) * Δ}
      ≤ ENNReal.ofReal (Real.exp (f.linkPauseRate i j * (N * Δ) * (M - 1) - θ * B)) :=
  measure_busy_slots_gt_le (streaming_linkPaused_episode hD i j) (hsub.link i j) (hst.link i j)
    t₀ hΔ N B

/-- **The busy probe times of a link's outages** (`streaming_outage_busy_slots_gt_le`). -/
theorem streaming_outage_busy_slots_gt_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (N : ℕ) (B : ℝ) :
    P {ω | B < (((Finset.range N).filter fun k : ℕ =>
        Δ ≤ GenerativeWorld.backlog ((D ω).outage i j) (t₀ + k * Δ)).card : ℝ) * Δ}
      ≤ ENNReal.ofReal (Real.exp (f.outageRate i j * (N * Δ) * (M - 1) - θ * B)) :=
  measure_busy_slots_gt_le (streaming_outage_episode hD i j) (hsub.outage i j)
    (hst.outage i j) t₀ hΔ N B

/-- **Some probe time finds a host's pauses over** (`streaming_hostPause_no_zero_backlog_le`):
`measure_no_zero_backlog_le` for the pauses of host `h` in the streaming prior. -/
theorem streaming_hostPause_no_zero_backlog_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (h : H) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (N n : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | ∀ k < N,
        0 < GenerativeWorld.backlog ((D ω).hostPaused h) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (f.hostPauseRate h * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(f.hostPauseRate h * Δ))) ^ n :=
  measure_no_zero_backlog_le (streaming_hostPaused_episode hD h) (hsub.host h) (hst.host h) t₀
    hΔ N n hβ hnN

/-- **Some probe time finds a link's pauses over** (`streaming_linkPause_no_zero_backlog_le`). -/
theorem streaming_linkPause_no_zero_backlog_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (N n : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | ∀ k < N,
        0 < GenerativeWorld.backlog ((D ω).linkPaused i j) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (f.linkPauseRate i j * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(f.linkPauseRate i j * Δ))) ^ n :=
  measure_no_zero_backlog_le (streaming_linkPaused_episode hD i j) (hsub.link i j)
    (hst.link i j) t₀ hΔ N n hβ hnN

/-- **Some probe time finds a link's outages over** (`streaming_outage_no_zero_backlog_le`). -/
theorem streaming_outage_no_zero_backlog_le (hD : Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (N n : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | ∀ k < N,
        0 < GenerativeWorld.backlog ((D ω).outage i j) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (f.outageRate i j * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(f.outageRate i j * Δ))) ^ n :=
  measure_no_zero_backlog_le (streaming_outage_episode hD i j) (hsub.outage i j)
    (hst.outage i j) t₀ hΔ N n hβ hnN

end StreamingBacklogs

/-! ## The coupled buffer search on empirical delay curves -/

section EmpiricalBuffer

/-- The index of the lowest grid point at or above `x`, or the top index when there is none. -/
noncomputable def upIdx {K : ℕ} (G : Fin (K + 1) → ℝ) (x : ℝ) : Fin (K + 1) :=
  if h : (Finset.univ.filter fun j => x ≤ G j).Nonempty then
    (Finset.univ.filter fun j => x ≤ G j).min' h
  else Fin.last K

/-- A level at most the top of the grid is at most the grid point `upIdx G x`. -/
theorem le_G_upIdx {K : ℕ} {G : Fin (K + 1) → ℝ} {x : ℝ} (hx : x ≤ G (Fin.last K)) :
    x ≤ G (upIdx G x) := by
  have hne : (Finset.univ.filter fun j => x ≤ G j).Nonempty :=
    ⟨Fin.last K, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  unfold upIdx
  rw [dite_eq_left hne]
  exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2

/-- `upIdx G x` is at most every index whose grid point is at least `x`. -/
theorem upIdx_le {K : ℕ} {G : Fin (K + 1) → ℝ} {x : ℝ} {j : Fin (K + 1)} (hj : x ≤ G j) :
    upIdx G x ≤ j := by
  have hmem : j ∈ Finset.univ.filter fun j => x ≤ G j :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  unfold upIdx
  rw [dite_eq_left ⟨j, hmem⟩]
  exact Finset.min'_le _ _ hmem

/-- On a monotone grid, rounding a grid point up gives the same grid point. -/
theorem G_upIdx_G {K : ℕ} {G : Fin (K + 1) → ℝ} (hG : Monotone G) (j : Fin (K + 1)) :
    G (upIdx G (G j)) = G j :=
  le_antisymm (hG (upIdx_le le_rfl)) (le_G_upIdx (hG (Fin.le_last j)))

/-- On a monotone grid, rounding up is monotone below the top of the grid. -/
theorem G_upIdx_mono {K : ℕ} {G : Fin (K + 1) → ℝ} (hG : Monotone G) {x y : ℝ} (hxy : x ≤ y)
    (hy : y ≤ G (Fin.last K)) : G (upIdx G x) ≤ G (upIdx G y) :=
  hG (upIdx_le (hxy.trans (le_G_upIdx hy)))

/-- The objective changes by at most `η` when the level costs at the chosen levels rise by at
most `η`. -/
theorem coupledObj_le_add_of_le {R : ℕ} (c : Weights) (L_tgt : ℝ) {D₁ D₂ : Fin R → ℝ → ℝ}
    (L : Fin R → ℝ) {η : ℝ} (hη : 0 ≤ η) (h : ∀ r, D₁ r (L r) ≤ D₂ r (L r) + η) :
    coupledObj R c L_tgt D₁ L ≤ coupledObj R c L_tgt D₂ L + η := by
  unfold coupledObj
  have hsum : ∑ r, (levelPenalty c L_tgt (L r) + D₁ r (L r))
      ≤ ∑ r, (levelPenalty c L_tgt (L r) + D₂ r (L r)) + R * η := by
    calc ∑ r, (levelPenalty c L_tgt (L r) + D₁ r (L r))
        ≤ ∑ r, (levelPenalty c L_tgt (L r) + D₂ r (L r) + η) :=
          Finset.sum_le_sum fun r _ => by linarith [h r]
      _ = ∑ r, (levelPenalty c L_tgt (L r) + D₂ r (L r)) + R * η := by
          rw [Finset.sum_add_distrib]
          simp
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    linarith
  · have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hR'.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hR'.ne', one_mul] at this
    linarith

/-- **The coupled grid search on a close level-cost curve** (`coupledObj_le_of_close`). Let the
search use level costs `Dh`, nonincreasing, that are within `η ≥ 0` of the true level costs `D`
at every grid point, with `D` nonincreasing on the range of the grid. Then the true objective of
the levels it chooses is within `gridDiscErr + 2 η` of the true objective of every levels `L` in
the range of the grid. -/
theorem coupledObj_le_of_close {R K : ℕ} (c : Weights) (L_tgt : ℝ) {G : Fin (K + 1) → ℝ}
    (hG : Monotone G) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ)
    {D Dh : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc (G 0) (G (Fin.last K))))
    (hDh : ∀ r, Antitone (Dh r)) {η : ℝ} (hη : 0 ≤ η)
    (hclose : ∀ r j, |Dh r (G j) - D r (G j)| ≤ η) (L : Fin R → ℝ)
    (hL : ∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) :
    coupledObj R c L_tgt D (coupledGridOpt c L_tgt G Dh)
      ≤ coupledObj R c L_tgt D L + gridDiscErr c L_tgt (G (Fin.last K)) Δ + 2 * η := by
  set Dt : Fin R → ℝ → ℝ := fun r x => Dh r (G (upIdx G x)) with hDt_def
  have hcost : gridCost c L_tgt G Dt = gridCost c L_tgt G Dh := by
    funext r m j
    simp only [gridCost, hDt_def, G_upIdx_G hG]
  have hopt : coupledGridOpt c L_tgt G Dt = coupledGridOpt c L_tgt G Dh := by
    unfold coupledGridOpt coupledGridIdx
    rw [hcost]
  have hG0 : ∀ j, G 0 ≤ G j := fun j => hG (Fin.zero_le j)
  have hGT : ∀ j, G j ≤ G (Fin.last K) := fun j => hG (Fin.le_last j)
  have hDt_anti : ∀ r, AntitoneOn (Dt r) (Set.Icc (G 0) (G (Fin.last K))) := by
    intro r x _ y hy hxy
    exact hDh r (G_upIdx_mono hG hxy hy.2)
  have hDt_le : ∀ r x, x ∈ Set.Icc (G 0) (G (Fin.last K)) → Dt r x ≤ D r x + η := by
    intro r x hx
    have hu := le_G_upIdx hx.2
    have h1 : Dh r (G (upIdx G x)) ≤ D r (G (upIdx G x)) + η := by
      have := (abs_le.1 (hclose r (upIdx G x))).2
      linarith
    have h2 : D r (G (upIdx G x)) ≤ D r x :=
      hD r hx ⟨hG0 _, hGT _⟩ hu
    show Dh r (G (upIdx G x)) ≤ D r x + η
    linarith
  have hgrid : ∀ r, D r (coupledGridOpt c L_tgt G Dt r)
      ≤ Dt r (coupledGridOpt c L_tgt G Dt r) + η := by
    intro r
    show D r (G (coupledGridIdx c L_tgt G Dt r))
      ≤ Dh r (G (upIdx G (G (coupledGridIdx c L_tgt G Dt r)))) + η
    rw [G_upIdx_G hG]
    have := (abs_le.1 (hclose r (coupledGridIdx c L_tgt G Dt r))).1
    linarith
  rw [← hopt]
  calc coupledObj R c L_tgt D (coupledGridOpt c L_tgt G Dt)
      ≤ coupledObj R c L_tgt Dt (coupledGridOpt c L_tgt G Dt) + η :=
        coupledObj_le_add_of_le c L_tgt _ hη hgrid
    _ ≤ coupledObj R c L_tgt Dt L + gridDiscErr c L_tgt (G (Fin.last K)) Δ + η := by
        have := coupledObj_coupledGridOpt_le c L_tgt hG hΔ hstep hDt_anti L hL
        linarith
    _ ≤ coupledObj R c L_tgt D L + η + gridDiscErr c L_tgt (G (Fin.last K)) Δ + η := by
        have := coupledObj_le_add_of_le c L_tgt (D₁ := Dt) (D₂ := D) L hη
          fun r => hDt_le r (L r) ⟨(hL r).1, (hL r).2⟩
        linarith
    _ = coupledObj R c L_tgt D L + gridDiscErr c L_tgt (G (Fin.last K)) Δ + 2 * η := by ring

/-- The empirical cost of speaker `r` at level `x`: `W` times the fraction of the window of
delays `obs r` that lie above `x`. -/
noncomputable def empiricalMissCost {R N : ℕ} (W : ℝ) (obs : Fin R → Fin N → ℝ) (r : Fin R)
    (x : ℝ) : ℝ :=
  W * ((∑ i, if x < obs r i then (1 : ℝ) else 0) / N)

/-- The expected cost of speaker `r` at level `x`: `W` times the mean over the window of the
probability that a delay lies above `x`. -/
noncomputable def missCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {R N : ℕ} (W : ℝ)
    (X : Fin R → Fin N → Ω → ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  W * ((N : ℝ)⁻¹ * ∑ i, P.real {ω | x < X r i ω})

/-- At a grid point, the empirical cost is `W` times the tail curve of the window. -/
theorem empiricalMissCost_grid {R N K : ℕ} (W : ℝ) (obs : Fin R → Fin N → ℝ)
    (G : Fin (K + 1) → ℝ) (r : Fin R) (j : Fin (K + 1)) :
    empiricalMissCost W obs r (G j)
      = W * histTailCurve (HistDelayCurve.ofWindow G (obs r)) j := by
  simp [empiricalMissCost, histTailCurve, HistDelayCurve.ofWindow, tailCount]

/-- The empirical cost does not rise with the level. -/
theorem empiricalMissCost_antitone {R N : ℕ} {W : ℝ} (hW : 0 ≤ W) (obs : Fin R → Fin N → ℝ)
    (r : Fin R) : Antitone (empiricalMissCost W obs r) := by
  intro x y hxy
  unfold empiricalMissCost
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg N)) hW
  by_cases h : y < obs r i
  · rw [ite_eq_left h, ite_eq_left (lt_of_le_of_lt hxy h)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- The expected cost does not rise with the level. -/
theorem missCost_antitone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {R N : ℕ} {W : ℝ} (hW : 0 ≤ W) (X : Fin R → Fin N → Ω → ℝ) (r : Fin R) :
    Antitone (missCost P W X r) := by
  intro x y hxy
  unfold missCost
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => measureReal_mono fun ω hω => ?_) (by positivity)) hW
  exact lt_of_le_of_lt hxy hω

/-- **The coupled buffer search on empirical delay curves** (`coupledGridOpt_empirical_excess_le`).
Let each of the `R` speakers have a window of `N > 0` independent delays `X r i`, and let the
grid `G` be monotone with steps at most `Δ`. The search `coupledGridOpt` over the grid, run on
the empirical costs `empiricalMissCost W` of the windows, chooses levels whose true objective,
with the expected costs `missCost P W X`, exceeds that of some levels in the range of the grid by
more than `gridDiscErr + 2 W η` with probability at most `2 R (K + 1) exp (-2 N η²)`. -/
theorem coupledGridOpt_empirical_excess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R K N : ℕ} (hN : 0 < N) (c : Weights) (L_tgt : ℝ)
    {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ) (X : Fin R → Fin N → Ω → ℝ)
    (hX : ∀ r i, Measurable (X r i)) (hind : ∀ r, iIndepFun (X r) P) {W η : ℝ} (hW : 0 ≤ W)
    (hη : 0 ≤ η) :
    P.real {ω | ∃ L : Fin R → ℝ, (∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) ∧
        coupledObj R c L_tgt (missCost P W X) L + gridDiscErr c L_tgt (G (Fin.last K)) Δ
          + 2 * (W * η)
        < coupledObj R c L_tgt (missCost P W X)
            (coupledGridOpt c L_tgt G (empiricalMissCost W fun r i => X r i ω))}
      ≤ 2 * R * (K + 1) * Real.exp (-2 * N * η ^ 2) := by
  set Bad : Fin R → Set Ω := fun r => {ω | ∃ j, η ≤ |histTailCurve
    (HistDelayCurve.ofWindow G fun i => X r i ω) j - meanTail P G (X r) j|} with hBad
  have hsub : {ω | ∃ L : Fin R → ℝ, (∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) ∧
        coupledObj R c L_tgt (missCost P W X) L + gridDiscErr c L_tgt (G (Fin.last K)) Δ
          + 2 * (W * η)
        < coupledObj R c L_tgt (missCost P W X)
            (coupledGridOpt c L_tgt G (empiricalMissCost W fun r i => X r i ω))}
      ⊆ ⋃ r, Bad r := by
    rintro ω ⟨L, hL, hlt⟩
    by_contra hnot
    have hclose : ∀ r j, |empiricalMissCost W (fun r i => X r i ω) r (G j)
        - missCost P W X r (G j)| ≤ W * η := by
      intro r j
      have hr : ω ∉ Bad r := fun h => hnot (Set.mem_iUnion.2 ⟨r, h⟩)
      have hrj : |histTailCurve (HistDelayCurve.ofWindow G fun i => X r i ω) j
          - meanTail P G (X r) j| < η := by
        by_contra hge
        exact hr ⟨j, not_lt.1 hge⟩
      rw [empiricalMissCost_grid, missCost, ← mul_sub, abs_mul, abs_of_nonneg hW]
      exact mul_le_mul_of_nonneg_left hrj.le hW
    have := coupledObj_le_of_close c L_tgt hG hΔ hstep
      (fun r => (missCost_antitone P hW X r).antitoneOn _)
      (fun r => empiricalMissCost_antitone hW (fun r i => X r i ω) r) (mul_nonneg hW hη)
      hclose L hL
    linarith
  calc P.real {ω | ∃ L : Fin R → ℝ, (∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) ∧
        coupledObj R c L_tgt (missCost P W X) L + gridDiscErr c L_tgt (G (Fin.last K)) Δ
          + 2 * (W * η)
        < coupledObj R c L_tgt (missCost P W X)
            (coupledGridOpt c L_tgt G (empiricalMissCost W fun r i => X r i ω))}
      ≤ P.real (⋃ r, Bad r) := measureReal_mono hsub
    _ ≤ ∑ r, P.real (Bad r) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _r : Fin R, 2 * (K + 1) * Real.exp (-2 * N * η ^ 2) :=
        Finset.sum_le_sum fun r _ =>
          histTailCurve_concentration_indep hN G (X r) (hX r) (hind r) hη
    _ = 2 * R * (K + 1) * Real.exp (-2 * N * η ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end EmpiricalBuffer

end Unisono.Solutions.Optimal.V2
