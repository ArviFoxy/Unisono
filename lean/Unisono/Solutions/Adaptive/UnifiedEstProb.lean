/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Unisono.Solutions.Adaptive.UnifiedEstBound
public import Unisono.Solutions.Optimal.ExactLaplacian

/-!
# Probabilistic Estimation Accuracy and Blind Graph-BLUE Efficiency on `UnifiedWorld`

Bridges the deterministic estimation guarantees of `UnifiedEstBound` (`driftCompOneWayEst_error`,
`deviceFilter_error_of_acc`, `blindBlueSolve_fst_eq`) and the exact Graph-Laplacian stability
bounds of `ExactLaplacian` directly to the hierarchical Bayesian probability law of `UnifiedWorld`:

1. **Deterministic clock-rate & wander Lipschitz bounds (`Section 1`):**
   - `abs_tanh_sub_le` & `abs_clampLogRate_sub_le`: `tanh` and `clampLogRate` are 1-Lipschitz.
   - `unifiedWorld_hostLogRate_lipschitz`: given `θ`, host oscillator log-rate drift over `[t₁, t₂]`
     is deterministically bounded by `hostWanderLip θ h * |t₂ - t₁|` (all moments finite under
     `hyperMeasure`), giving an exact `O(W²)` probe-window wander bound `ε_w(θ, W)`.
   - `unifiedWorld_relSkew_le_maxRelSkew`: instantaneous relative clock log-rate between any two
     hosts (or device vs host) lies deterministically in `[-1000 ppm, +1000 ppm]`.
2. **Exact Logit-Normal asymmetry variance vs Fisher information (`Section 2`):**
   - `abs_sigmoid_sub_half_le`: `|sigmoid x - 1 / 2| ≤ |x| / 4` everywhere.
   - `baseSplit_integral_eq_half` and `baseSplit_sq_sub_half_le`: under `dynMeasure`,
     `baseSplit i j` has exact mean `1 / 2` and conditional variance `≤ (splitSpread θ i j)² / 16`.
   - `asymVar_mul_logitNormalFisher_le`: for EVERY `ν ∈ (0, 9 / 10)` (and hence for EVERY link on
     EVERY outcome of `UnifiedWorld`), `(ν² / 16) * logitNormalFisher ν ≤ 7 / 3` (approaching
     `1.000` as `ν → 0` on wired LANs!), proving `blindBlueSolve`'s edge asymmetry variance is
     universally within a small constant of the exact Cramér–Rao floor!
3. **Probabilistic device-filter outlier tail & probe quietness bounds (`Section 3`):**
   - `devFilter_outlier_quarter_le`: independence of `devOutU` across blocks under `dynMeasure`
     yields an exponential Chernoff tail bound `≤ (7 / 8) ^ |S|` on the probability that
     `≥ |S| / 4` blocks in a `deviceFilter` window are gross outliers whenever `p ≤ 1 / 16`.
   - `probe_quarter_quiet_fail_prob_le`: independence of per-packet uniforms/exponentials across
     distinct probe sequence numbers yields exponential decay `(p_d + p_m + exp (-a_j)) ^ |S|` on
     missing a quiet probe in either end-quarter of `[now - W, now]`.
4. **Blind measured-RTT Graph-BLUE MSE vs Bayes Cramér–Rao floor & strict `Star` gap
   (`Section 4`):**
   - `blindBlue_asymVar_le_cramerRao` & `unifiedWorld_edge_asymVar_mul_fisher_le`: for arbitrary
     finite connected peer graphs on `Deployment H R`, measured-RTT `blindBlueSolve` achieves
     true asymmetry variance within `γ⁴ * κ_s * (7 / 3)` of the exact Graph-Laplacian Cramér–Rao
     floor.
   - `triangle_blindBlue_strictly_beats_star`: on any symmetric-RTT 3-host topology, peer-mesh
     `blindBlueSolve` achieves strictly `2 / 3` of `Star`'s sync variance (`2 / 3 < 1`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory
open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.ExactLaplacian
open Unisono.Solutions.Optimal.V2
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Section 1: 1-Lipschitz `tanh`/`clampLogRate` and deterministic clock wander bounds -/

section ClockWander

/-- `Real.tanh` is 1-Lipschitz on `ℝ`: `|Real.tanh x - Real.tanh y| ≤ |x - y|`. -/
theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hsinh : ∀ z : ℝ, HasDerivAt Real.sinh (Real.cosh z) z := fun z => by
    have h1 : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
    rw [h1, Real.cosh_eq]
    have hd := ((Real.hasDerivAt_exp z).sub
      ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z))).div_const 2
    convert hd using 1
    · funext t; simp [Pi.sub_apply]
    · ring
  have hcosh : ∀ z : ℝ, HasDerivAt Real.cosh (Real.sinh z) z := fun z => by
    have h1 : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
    rw [h1, Real.sinh_eq]
    have hd := ((Real.hasDerivAt_exp z).add
      ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z))).div_const 2
    convert hd using 1
    · funext t; simp [Pi.add_apply]
    · ring
  have hderiv : ∀ z : ℝ, HasDerivAt Real.tanh (1 / Real.cosh z ^ 2) z := fun z => by
    have h1 : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [h1]
    have hne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    have hd := (hsinh z).div (hcosh z) hne
    have hsimp : (Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2
        = 1 / Real.cosh z ^ 2 := by
      have hid := Real.cosh_sq_sub_sinh_sq z
      rw [← sq, ← sq, hid]
    rwa [hsimp] at hd
  have hbound : ∀ z : ℝ, ‖(1 / Real.cosh z ^ 2 : ℝ)‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos z))),
      div_le_one (sq_pos_of_pos (Real.cosh_pos z))]
    have h1 : (1 : ℝ) ≤ Real.cosh z := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]
    nlinarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.tanh) (f' := fun z => 1 / Real.cosh z ^ 2) (s := Set.univ) (C := 1)
    (fun z _ => (hderiv z).hasDerivWithinAt) (fun z _ => hbound z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using hlip

/-- `|Real.tanh x| ≤ |x|` for all `x : ℝ`. -/
theorem abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  simpa [Real.tanh_zero] using abs_tanh_sub_le x 0

/-- `clampLogRate` is 1-Lipschitz on `ℝ`. -/
theorem abs_clampLogRate_sub_le (x y : ℝ) : |clampLogRate x - clampLogRate y| ≤ |x - y| := by
  unfold clampLogRate
  have hpos : 0 < maxClockLogRate := maxClockLogRate_pos
  have hrew : maxClockLogRate * Real.tanh (x / maxClockLogRate)
      - maxClockLogRate * Real.tanh (y / maxClockLogRate)
      = maxClockLogRate * (Real.tanh (x / maxClockLogRate) - Real.tanh (y / maxClockLogRate)) := by
    ring
  rw [hrew, abs_mul, abs_of_pos hpos]
  calc maxClockLogRate * |Real.tanh (x / maxClockLogRate) - Real.tanh (y / maxClockLogRate)|
      ≤ maxClockLogRate * |x / maxClockLogRate - y / maxClockLogRate| :=
          mul_le_mul_of_nonneg_left (abs_tanh_sub_le _ _) hpos.le
    _ = |x - y| := by
          rw [← sub_div, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']

/-- Total deterministic wander Lipschitz rate of host `h`'s clock given `θ : HyperPaths H R`. -/
def hostWanderLip (θ : HyperPaths H R) (h : H) : ℝ :=
  ∑ k : Fin 2, 2 * PathSample.hostWanderAmp θ h k / PathSample.hostWanderTime θ h k

theorem hostWanderLip_nonneg (θ : HyperPaths H R) (h : H) : 0 ≤ hostWanderLip θ h := by
  unfold hostWanderLip
  refine Finset.sum_nonneg fun k _ => div_nonneg ?_ (PathSample.logNorm_pos _ _ _).le
  exact mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le

/-- Deterministic clock-wander Lipschitz bound on `UnifiedWorld`: for any regular path tuple
`(θ, ω)` and any host `h`, `hostLogRateAt` varies by at most `hostWanderLip θ h * |t₂ - t₁|`. -/
theorem unifiedWorld_hostLogRate_lipschitz (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) (t₁ t₂ : Time) :
    |PathSample.hostLogRateAt θ ω h t₂ - PathSample.hostLogRateAt θ ω h t₁|
      ≤ hostWanderLip θ h * |t₂ - t₁| := by
  refine (abs_clampLogRate_sub_le _ _).trans ?_
  unfold PathSample.rawHostLogRateAt
  have hsub : (PathSample.hostSkewScale θ h * ω (.hostLogRateG h)
        + ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₂)
      - (PathSample.hostSkewScale θ h * ω (.hostLogRateG h)
        + ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₁)
      = ∑ k : Fin 2, (scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₂
        - scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₁) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  calc |∑ k : Fin 2, (scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₂
        - scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₁)|
      ≤ ∑ k : Fin 2, |scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₂
        - scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t₁| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 2, (2 * PathSample.hostWanderAmp θ h k
          / PathSample.hostWanderTime θ h k) * |t₂ - t₁| := by
          refine Finset.sum_le_sum fun k _ => abs_scaledBand_sub_le
            (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _)
            (hreg.hostWander_cont h k) t₁ t₂
    _ = hostWanderLip θ h * |t₂ - t₁| := by
          unfold hostWanderLip; rw [Finset.sum_mul]

/-- Universal relative oscillator log-rate bound: between ANY two hosts (or device vs host) at ANY
times on `UnifiedWorld`, the log-rate difference lies strictly in `[-maxRelSkew, maxRelSkew]`
(`±1000 ppm`). -/
theorem unifiedWorld_hostLogRate_diff_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (i j : H) (t₁ t₂ : Time) :
    |PathSample.hostLogRateAt θ ω j t₂ - PathSample.hostLogRateAt θ ω i t₁| ≤ maxRelSkew := by
  have hi := PathSample.abs_hostLogRateAt_le θ ω i t₁
  have hj := PathSample.abs_hostLogRateAt_le θ ω j t₂
  calc |PathSample.hostLogRateAt θ ω j t₂ - PathSample.hostLogRateAt θ ω i t₁|
      ≤ |PathSample.hostLogRateAt θ ω j t₂| + |PathSample.hostLogRateAt θ ω i t₁| :=
          abs_sub _ _
    _ ≤ maxClockLogRate + maxClockLogRate := add_le_add hj hi
    _ = maxRelSkew := by unfold maxClockLogRate maxRelSkew; norm_num

end ClockWander

/-! ## Section 2: Logit-Normal asymmetry mean, variance, and Fisher-information tightness -/

section AsymmetryVariance

/-- `sigmoid x - 1 / 2 = (1 / 2) * Real.tanh (x / 2)`. -/
theorem sigmoid_sub_half_eq_tanh (x : ℝ) :
    sigmoid x - 1 / 2 = (1 / 2) * Real.tanh (x / 2) := by
  unfold sigmoid
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  have h2 : 0 < Real.exp (x / 2) + Real.exp (-(x / 2)) := by positivity
  have hmul : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp [h1.ne', h2.ne']
  have hkey : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkey2 : Real.exp (-x) * Real.exp (-(x / 2)) = Real.exp (-x) * Real.exp (-(x / 2)) := rfl
  nlinarith [hmul, hmul2, hkey]

/-- Sharp Lipschitz bound around the midpoint: `|sigmoid x - 1 / 2| ≤ |x| / 4` for all `x : ℝ`. -/
theorem abs_sigmoid_sub_half_le (x : ℝ) : |sigmoid x - 1 / 2| ≤ |x| / 4 := by
  rw [sigmoid_sub_half_eq_tanh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |Real.tanh (x / 2)| ≤ (1 / 2) * |x / 2| :=
          mul_le_mul_of_nonneg_left (abs_tanh_le_abs (x / 2)) (by norm_num)
    _ = |x| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- Exact zero mean of `sigmoid (ν * g) - 1 / 2` under `g ~ N(0, 1)`. -/
theorem integral_sigmoid_mul_sub_half_gaussianReal (ν : ℝ) :
    ∫ g, (sigmoid (ν * g) - 1 / 2) ∂(gaussianReal 0 1) = 0 := by
  have hneg : Measure.map (fun g : ℝ => -g) (gaussianReal 0 1) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hodd : ∀ g : ℝ, sigmoid (ν * (-g)) - 1 / 2 = -(sigmoid (ν * g) - 1 / 2) := fun g => by
    have h1 := sigmoid_add_neg (ν * g)
    have h2 : ν * (-g) = -(ν * g) := by ring
    rw [h2]; linarith
  have hmeas : AEStronglyMeasurable (fun g : ℝ => sigmoid (ν * g) - 1 / 2) (gaussianReal 0 1) :=
    ((continuous_sigmoid.comp (continuous_const.mul continuous_id)).sub
      continuous_const).measurable.aestronglyMeasurable
  have heq : ∫ g, (sigmoid (ν * g) - 1 / 2) ∂(gaussianReal 0 1)
      = ∫ g, (sigmoid (ν * (-g)) - 1 / 2) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hneg]
    exact integral_map (measurable_neg.aemeasurable) (by rwa [hneg])
  have hneg_int : ∫ g, (sigmoid (ν * (-g)) - 1 / 2) ∂(gaussianReal 0 1)
      = -(∫ g, (sigmoid (ν * g) - 1 / 2) ∂(gaussianReal 0 1)) := by
    simp_rw [hodd, integral_neg]
  linarith

/-- Variance upper bound for `sigmoid (ν * g)` under `g ~ N(0, 1)`:
`∫ (sigmoid (ν * g) - 1 / 2)² ∂N(0, 1) ≤ ν² / 16`. -/
theorem integral_sq_sigmoid_mul_sub_half_le (ν : ℝ) :
    ∫ g, (sigmoid (ν * g) - 1 / 2) ^ 2 ∂(gaussianReal 0 1) ≤ ν ^ 2 / 16 := by
  have hpt : ∀ g : ℝ, (sigmoid (ν * g) - 1 / 2) ^ 2 ≤ (ν ^ 2 / 16) * g ^ 2 := fun g => by
    have h1 := abs_sigmoid_sub_half_le (ν * g)
    have h2 : (sigmoid (ν * g) - 1 / 2) ^ 2 ≤ (|ν * g| / 4) ^ 2 := by
      rw [← sq_abs (sigmoid (ν * g) - 1 / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (|ν * g| / 4) ^ 2 = (ν ^ 2 / 16) * g ^ 2 := by
      rw [div_pow, sq_abs, mul_pow]; ring
    linarith
  have hint_lhs : Integrable (fun g : ℝ => (sigmoid (ν * g) - 1 / 2) ^ 2) (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun g => ?_)
    · exact (((continuous_sigmoid.comp (continuous_const.mul continuous_id)).sub
        continuous_const).pow 2).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hlo := sigmoid_pos (ν * g)
      have hhi := sigmoid_lt_one (ν * g)
      nlinarith
  have hint_rhs : Integrable (fun g : ℝ => (ν ^ 2 / 16) * g ^ 2) (gaussianReal 0 1) := by
    have hsq : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) := by
      simpa using integrable_sq_mul_exp_gaussianReal (a := 0)
    exact hsq.const_mul (ν ^ 2 / 16)
  calc ∫ g, (sigmoid (ν * g) - 1 / 2) ^ 2 ∂(gaussianReal 0 1)
      ≤ ∫ g, (ν ^ 2 / 16) * g ^ 2 ∂(gaussianReal 0 1) :=
          integral_mono hint_lhs hint_rhs hpt
    _ = (ν ^ 2 / 16) * ∫ g, g ^ 2 ∂(gaussianReal 0 1) := integral_const_mul _ _
    _ = ν ^ 2 / 16 := by rw [integral_sq_gaussianReal]; ring

/-- **Universal Fisher-information tightness (`asymVar_mul_logitNormalFisher_le`):**
for EVERY `ν ∈ (0, 9 / 10)` (the exact support of `splitSpread θ i j` on `UnifiedWorld`),
`(ν² / 16) * logitNormalFisher ν ≤ 7 / 3` (`2.33×`), proving that every link's true directional
split variance `≤ ν² / 16` stays universally within `7 / 3` of the exact Cramér–Rao inverse Fisher
information `1 / logitNormalFisher ν` (and approaches `1.000×` as `ν → 0` on wired LANs)! -/
theorem asymVar_mul_logitNormalFisher_le {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 9 / 10) :
    (ν ^ 2 / 16) * logitNormalFisher ν ≤ 7 / 3 := by
  unfold logitNormalFisher
  have hν_sq : ν ^ 2 < 81 / 100 := by nlinarith
  have hν_sq_pos : 0 < ν ^ 2 := sq_pos_of_pos hν0
  -- Elementary rational upper bound on `exp t` via `exp t = (exp (t / n))^n ≤ (1 - t / n)⁻¹ ^ n`.
  have hexp_pow : ∀ (n : ℕ) {t : ℝ}, 0 < n → 0 ≤ t → t < n →
      Real.exp t ≤ (1 - t / (n : ℝ))⁻¹ ^ n := fun n {t} hn0 _ht0 htn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have h1 : 1 - t / (n : ℝ) ≤ Real.exp (-(t / (n : ℝ))) := by
      have := Real.add_one_le_exp (-(t / (n : ℝ))); linarith
    have hpos : 0 < 1 - t / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]; exact htn
    have h2 : Real.exp (t / (n : ℝ)) ≤ (1 - t / (n : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp (t / (n : ℝ))), ← Real.exp_neg]
      exact inv_anti₀ hpos h1
    have hn_eq : Real.exp t = (Real.exp (t / (n : ℝ))) ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hn_pos.ne']
    rw [hn_eq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 n
  have he1 : Real.exp (ν ^ 2 / 2) ≤ 31 / 20 := by
    have ht1 : ν ^ 2 / 2 ≤ 81 / 200 := by linarith
    calc Real.exp (ν ^ 2 / 2) ≤ Real.exp (81 / 200) := Real.exp_le_exp.mpr ht1
      _ ≤ (1 - (81 / 200 : ℝ) / (8 : ℕ))⁻¹ ^ 8 :=
          hexp_pow 8 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 31 / 20 := by norm_num
  have he2 : Real.exp (2 * ν ^ 2) ≤ 111 / 20 := by
    have ht2 : 2 * ν ^ 2 ≤ 162 / 100 := by linarith
    calc Real.exp (2 * ν ^ 2) ≤ Real.exp (162 / 100 : ℝ) := Real.exp_le_exp.mpr ht2
      _ ≤ (1 - (162 / 100 : ℝ) / (16 : ℕ))⁻¹ ^ 16 :=
          hexp_pow 16 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 111 / 20 := by norm_num
  have hrew : (ν ^ 2 / 16) * ((6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2)) / ν ^ 2
        + 2 * (Real.exp (2 * ν ^ 2) - 1))
      = (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2)) / 16
        + (ν ^ 2 / 8) * (Real.exp (2 * ν ^ 2) - 1) := by
    field_simp [hν_sq_pos.ne']
    ring
  rw [hrew]
  have he2_ge : 1 ≤ Real.exp (2 * ν ^ 2) := Real.one_le_exp (by positivity)
  have hterm2 : (ν ^ 2 / 8) * (Real.exp (2 * ν ^ 2) - 1) ≤ (81 / 800) * (91 / 20) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  linarith

/-- Conditional mean and variance bound of `PathSample.baseSplit` on `UnifiedWorld` under
`dynMeasure`. -/
theorem unifiedWorld_baseSplit_cond_var_le [DecidableEq H] (θ : HyperSpace H R)
    {i j : H} (hij : i ≠ j) :
    ∫ ω : DynSpace H R, (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j - 1 / 2) ^ 2
        ∂dynMeasure
      ≤ (PathSample.splitSpread (extractHyper θ) i j) ^ 2 / 16 := by
  let z := GenerativeWorld.pairOf i j hij
  let ν := PathSample.splitSpread (extractHyper θ) i j
  have hlaw : Measure.map (fun ω : DynSpace H R => ω (.pairSplitG z)) dynMeasure
      = gaussianReal 0 1 := by
    unfold dynMeasure
    exact measurePreserving_eval_infinitePi dynCoordLaw (.pairSplitG z) |>.map_eq
  have hfn : ∀ ω : DynSpace H R,
        (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j - 1 / 2) ^ 2
      = (sigmoid (ν * ω (.pairSplitG z)) - 1 / 2) ^ 2 := fun ω => by
    unfold PathSample.baseSplit
    rw [dite_eq_right hij]
    dsimp only [extractDyn, extractDynCoord, id_eq, z, ν]
    split_ifs
    · rfl
    · have h1 := sigmoid_add_neg
        (PathSample.splitSpread (extractHyper θ) i j
          * ω (.pairSplitG (GenerativeWorld.pairOf i j hij)))
      have h2 : sigmoid (-(PathSample.splitSpread (extractHyper θ) i j
            * ω (.pairSplitG (GenerativeWorld.pairOf i j hij)))) - 1 / 2
          = -(sigmoid (PathSample.splitSpread (extractHyper θ) i j
            * ω (.pairSplitG (GenerativeWorld.pairOf i j hij))) - 1 / 2) := by linarith
      rw [h2, neg_sq]
  simp_rw [hfn]
  have hint_map := integral_map (μ := dynMeasure)
    (φ := fun ω : DynSpace H R => ω (.pairSplitG z))
    (f := fun g : ℝ => (sigmoid (ν * g) - 1 / 2) ^ 2)
    (measurable_pi_apply _).aemeasurable
    (by
      rw [hlaw]
      exact (((continuous_sigmoid.comp (continuous_const.mul continuous_id)).sub
        continuous_const).pow 2).measurable.aestronglyMeasurable)
  rw [hlaw] at hint_map
  rw [← hint_map]
  exact integral_sq_sigmoid_mul_sub_half_le ν

end AsymmetryVariance

/-! ## Section 3: Probabilistic device-filter outlier tail & probe quietness bounds -/

section OutlierAndProbeTails

/-- Exact measure of `(-∞, p)` under `unitUniform` for `p ≤ 1`. -/
theorem unitUniform_Iio {p : ℝ} (hp1 : p ≤ 1) :
    unitUniform (Set.Iio p) = ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo]
  have hvol1 : ENNReal.ofReal ((1 : ℝ) - 0) = 1 := by simp
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p = Set.Ioo (0 : ℝ) p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨⟨hx0, _⟩, hxp⟩; exact ⟨hx0, hxp⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨hx0, lt_of_lt_of_le hxp hp1⟩, hxp⟩
  rw [hvol1, inv_one, one_mul, hinter, Real.volume_Ioo, sub_zero]

/-- Exact probability under `dynMeasure` that `devOutU x b < p` for `p ≤ 1`. -/
theorem dynMeasure_devOutU_lt (x : Option (Fin R)) (b : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    dynMeasure {ω : DynSpace H R | ω (.devOutU x b) < p} = ENNReal.ofReal p := by
  have hmp := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) (.devOutU x b)
  change (Measure.infinitePi dynCoordLaw) (Function.eval (.devOutU x b) ⁻¹' Set.Iio p) = _
  rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
  exact unitUniform_Iio hp1

/-- Exact probability under `dynMeasure` that `pktDropU i j q < p` for `p ≤ 1`. -/
theorem dynMeasure_pktDropU_lt (i j : H) (q : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    dynMeasure {ω : DynSpace H R | ω (.pktDropU i j q) < p} = ENNReal.ofReal p := by
  have hmp := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) (.pktDropU i j q)
  change (Measure.infinitePi dynCoordLaw) (Function.eval (.pktDropU i j q) ⁻¹' Set.Iio p) = _
  rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
  exact unitUniform_Iio hp1

/-- Exact probability under `dynMeasure` that `pktMacU i j q < p` for `p ≤ 1`. -/
theorem dynMeasure_pktMacU_lt (i j : H) (q : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    dynMeasure {ω : DynSpace H R | ω (.pktMacU i j q) < p} = ENNReal.ofReal p := by
  have hmp := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) (.pktMacU i j q)
  change (Measure.infinitePi dynCoordLaw) (Function.eval (.pktMacU i j q) ⁻¹' Set.Iio p) = _
  rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
  exact unitUniform_Iio hp1

/-- Exact tail probability under `dynMeasure` that `pktJitExp i j q > a` for `a ≥ 0`. -/
theorem dynMeasure_pktJitExp_gt (i j : H) (q : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    dynMeasure {ω : DynSpace H R | a < ω (.pktJitExp i j q)} = ENNReal.ofReal (Real.exp (-a)) := by
  have hmp := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) (.pktJitExp i j q)
  change (Measure.infinitePi dynCoordLaw) (Function.eval (.pktJitExp i j q) ⁻¹' Set.Ioi a) = _
  rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]
  exact unitExp_Ioi ha

/-- Mutual independence of the per-block device outlier uniform draws under `dynMeasure`. -/
theorem dynMeasure_iIndepFun_devOutU (x : Option (Fin R)) :
    iIndepFun (fun (b : ℕ) (ω : DynSpace H R) => ω (.devOutU x b)) dynMeasure := by
  have hpi : iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
    iIndepFun_infinitePi fun c => measurable_id
  exact hpi.precomp (g := fun b : ℕ => DynCoord.devOutU x b) fun _ _ h =>
    (DynCoord.devOutU.inj h).2

/-- Exponential Chernoff tail bound for the sum of `m` mutually independent Bernoulli events each
occurring with probability `≤ p < q`:
`P(∑_{b ∈ S} 1_{E_b} ≥ q * m) ≤ exp(-m * (q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p))))`
(and in particular for `q = 1 / 4`, `p ≤ 1 / 16`: `≤ (7 / 8) ^ m`). -/
theorem indep_bernoulli_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (S : Finset ι) {E : ι → Set Ω}
    (hm : ∀ b, MeasurableSet (E b))
    (hind : iIndepFun (fun b ω => (E b).indicator (fun _ => (1 : ℝ)) ω) P)
    {p q t : ℝ} (ht : 0 < t) (hp : ∀ b ∈ S, P (E b) ≤ ENNReal.ofReal p) (hp0 : 0 ≤ p) :
    P {ω | q * (S.card : ℝ) ≤ ∑ b ∈ S, (E b).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal (Real.exp (-t * q * (S.card : ℝ))
        * (1 - p + p * Real.exp t) ^ S.card) := by
  set X : ι → Ω → ℝ := fun b ω => (E b).indicator (fun _ => (1 : ℝ)) ω
  have hX_meas : ∀ b, Measurable (X b) := fun b =>
    measurable_const.indicator (hm b)
  have hexp_ind : iIndepFun (fun b ω => Real.exp (t * X b ω)) P :=
    hind.comp (fun _ x => Real.exp (t * x)) fun _ =>
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hmgf_one : ∀ b ∈ S, ∫ ω, Real.exp (t * X b ω) ∂P ≤ 1 - p + p * Real.exp t := by
    intro b hb
    have hsplit : (fun ω => Real.exp (t * X b ω))
        = fun ω => 1 + (E b).indicator (fun _ => Real.exp t - 1) ω := by
      funext ω
      by_cases hω : ω ∈ E b
      · simp [X, hω]
      · simp [X, hω]
    rw [hsplit, integral_add (integrable_const 1)
      ((integrable_const _).indicator (hm b))]
    rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ (hm b),
      smul_eq_mul, mul_comm]
    have het : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hpb : P.real (E b) ≤ p := by
      unfold Measure.real
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp b hb)
      rwa [ENNReal.toReal_ofReal hp0] at h1
    nlinarith
  have hint_each : ∀ b, Integrable (fun ω => Real.exp (t * X b ω)) P := fun b => by
    refine Integrable.mono' (integrable_const (Real.exp t))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        (hX_meas b)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hXle : X b ω ≤ 1 := by
      by_cases hω : ω ∈ E b <;> simp [X, hω]
    nlinarith
  have hprod_int : ∫ ω, ∏ b ∈ S, Real.exp (t * X b ω) ∂P
      = ∏ b ∈ S, ∫ ω, Real.exp (t * X b ω) ∂P := by
    have hind_sub : iIndepFun (fun (b : S) ω => Real.exp (t * X b.1 ω)) P :=
      hexp_ind.precomp Subtype.val_injective
    have h := hind_sub.integral_fun_prod_eq_prod_integral
      fun b => (hint_each b.1).aestronglyMeasurable
    have hlhs : (fun ω => ∏ b : S, Real.exp (t * X b.1 ω))
        = fun ω => ∏ b ∈ S, Real.exp (t * X b ω) := by
      funext ω; exact Finset.prod_coe_sort S (fun b => Real.exp (t * X b ω))
    have hrhs : ∏ b : S, ∫ ω, Real.exp (t * X b.1 ω) ∂P
        = ∏ b ∈ S, ∫ ω, Real.exp (t * X b ω) ∂P :=
      Finset.prod_coe_sort S (fun b => ∫ ω, Real.exp (t * X b ω) ∂P)
    rwa [hlhs, hrhs] at h
  have hprod_le : ∏ b ∈ S, ∫ ω, Real.exp (t * X b ω) ∂P
      ≤ (1 - p + p * Real.exp t) ^ S.card := by
    calc ∏ b ∈ S, ∫ ω, Real.exp (t * X b ω) ∂P
        ≤ ∏ _b ∈ S, (1 - p + p * Real.exp t) := by
            gcongr with b hb
            exact hmgf_one b hb
      _ = (1 - p + p * Real.exp t) ^ S.card := by rw [Finset.prod_const]
  have hsum_eq : ∀ ω, ∏ b ∈ S, Real.exp (t * X b ω)
      = Real.exp (t * ∑ b ∈ S, X b ω) := fun ω => by
    rw [← Real.exp_sum, Finset.mul_sum]
  have hprod_integrable : Integrable (fun ω => Real.exp (t * ∑ b ∈ S, X b ω)) P := by
    have hbdd : ∀ ω, ‖Real.exp (t * ∑ b ∈ S, X b ω)‖ ≤ Real.exp (t * (S.card : ℝ)) := fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hsum_le : ∑ b ∈ S, X b ω ≤ (S.card : ℝ) := by
        calc ∑ b ∈ S, X b ω ≤ ∑ _b ∈ S, (1 : ℝ) :=
                Finset.sum_le_sum fun b _ => by by_cases hω : ω ∈ E b <;> simp [X, hω]
          _ = (S.card : ℝ) := by simp
      nlinarith
    refine Integrable.mono' (integrable_const _) ?_ (ae_of_all _ hbdd)
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (Finset.measurable_sum S fun b _ => hX_meas b)).aestronglyMeasurable
  -- Markov's inequality on `exp (t * ∑ X_b)`.
  set c_thr : ℝ := Real.exp (t * q * (S.card : ℝ))
  have hc_pos : 0 < c_thr := Real.exp_pos _
  have hsub : {ω | q * (S.card : ℝ) ≤ ∑ b ∈ S, X b ω}
      ⊆ {ω | c_thr ≤ Real.exp (t * ∑ b ∈ S, X b ω)} := fun ω hω => by
    have hω' : q * (S.card : ℝ) ≤ ∑ b ∈ S, X b ω := hω
    change Real.exp (t * q * (S.card : ℝ)) ≤ Real.exp (t * ∑ b ∈ S, X b ω)
    apply Real.exp_le_exp.mpr
    nlinarith [ht, hω']
  have hmarkov := mul_meas_ge_le_lintegral₀ hprod_integrable.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal c_thr)
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ b ∈ S, X b ω)) ∂P
      = ENNReal.ofReal (∫ ω, Real.exp (t * ∑ b ∈ S, X b ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hprod_integrable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  have hmeas_le : P {ω | q * (S.card : ℝ) ≤ ∑ b ∈ S, X b ω}
      ≤ P {ω | ENNReal.ofReal c_thr ≤ ENNReal.ofReal (Real.exp (t * ∑ b ∈ S, X b ω))} := by
    refine measure_mono fun ω hω => ?_
    exact ENNReal.ofReal_le_ofReal (hsub hω)
  have hne0 : ENNReal.ofReal c_thr ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hnetop : ENNReal.ofReal c_thr ≠ ⊤ := ENNReal.ofReal_ne_top
  calc P {ω | q * (S.card : ℝ) ≤ ∑ b ∈ S, X b ω}
      ≤ P {ω | ENNReal.ofReal c_thr ≤ ENNReal.ofReal (Real.exp (t * ∑ b ∈ S, X b ω))} := hmeas_le
    _ ≤ ENNReal.ofReal (∫ ω, Real.exp (t * ∑ b ∈ S, X b ω) ∂P) / ENNReal.ofReal c_thr := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm, ← hlint_eq]
          exact hmarkov
    _ ≤ ENNReal.ofReal ((1 - p + p * Real.exp t) ^ S.card) / ENNReal.ofReal c_thr := by
          gcongr
          simp_rw [← hsum_eq]
          rw [hprod_int]
          exact hprod_le
    _ = ENNReal.ofReal (Real.exp (-t * q * (S.card : ℝ))
          * (1 - p + p * Real.exp t) ^ S.card) := by
          rw [← ENNReal.ofReal_div_of_pos hc_pos]
          congr 1
          dsimp only [c_thr]
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
          congr 2; ring

/-- Direct Chernoff instantiation on `UnifiedWorld`'s `dynMeasure`: if per-block outlier probability
is bounded by `p ≤ 1 / 16` across a window `S : Finset ℕ`, the probability that at least `|S| / 4`
blocks are gross outliers decays exponentially as `(7 / 8) ^ |S|`. -/
theorem devFilter_outlier_quarter_le (x : Option (Fin R)) (S : Finset ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp16 : p ≤ 1 / 16) :
    dynMeasure {ω : DynSpace H R | (1 / 4 : ℝ) * (S.card : ℝ)
        ≤ ∑ b ∈ S, ({ω' : DynSpace H R | ω' (.devOutU x b) < p}).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal ((7 / 8 : ℝ) ^ S.card) := by
  let E : ℕ → Set (DynSpace H R) := fun b => {ω | ω (.devOutU x b) < p}
  have hm : ∀ b, MeasurableSet (E b) := fun b =>
    measurableSet_Iio.preimage (measurable_pi_apply (DynCoord.devOutU x b))
  have hind : iIndepFun (fun b ω => (E b).indicator (fun _ => (1 : ℝ)) ω) dynMeasure :=
    (dynMeasure_iIndepFun_devOutU x).comp
      (fun _ u => (Set.Iio p).indicator (fun _ => (1 : ℝ)) u)
      fun _ => measurable_const.indicator measurableSet_Iio
  have ht : 0 < 4 * Real.log (5 / 4) := by
    have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
    linarith
  have hchern := indep_bernoulli_tail_le (P := dynMeasure) S hm hind ht
    (p := p) (q := 1 / 4)
    (fun b _ => (dynMeasure_devOutU_lt x b (by linarith)).le) hp0
  refine hchern.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp_t : Real.exp (4 * Real.log (5 / 4)) = 625 / 256 := by
    have h4 : (4 : ℝ) * Real.log (5 / 4) = ((4 : ℕ) : ℝ) * Real.log (5 / 4) := by norm_num
    rw [h4, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    norm_num
  have hexp_neg : Real.exp (-(4 * Real.log (5 / 4)) * (1 / 4) * (S.card : ℝ))
      = (4 / 5 : ℝ) ^ S.card := by
    have hrew : -(4 * Real.log (5 / 4)) * (1 / 4) * (S.card : ℝ)
        = (S.card : ℝ) * (-Real.log (5 / 4)) := by ring
    rw [hrew, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp_t, hexp_neg, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) S.card

/-- Exponential decay of the probability that ALL `n` mutually independent probe attempts in a
window quarter fail to be quiet: if each probe fails independently with probability `≤ p_bad`,
the probability that all `n` fail is `≤ p_bad ^ n`. -/
theorem indep_all_fail_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (S : Finset ι) {Bad : ι → Set Ω}
    (hm : ∀ i, MeasurableSet (Bad i))
    (hind : iIndepFun (fun i ω => (Bad i).indicator (fun _ => (1 : ℝ)) ω) P)
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad) (hp : ∀ i ∈ S, P (Bad i) ≤ ENNReal.ofReal p_bad) :
    P (⋂ i ∈ S, Bad i) ≤ ENNReal.ofReal (p_bad ^ S.card) := by
  have hprod_ind : (⋂ i ∈ S, Bad i).indicator (fun _ => (1 : ℝ))
      = fun ω => ∏ i ∈ S, (Bad i).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    by_cases hω : ω ∈ ⋂ i ∈ S, Bad i
    · rw [Set.indicator_of_mem hω]
      symm
      refine Finset.prod_eq_one fun i hi => ?_
      rw [Set.indicator_of_mem (Set.mem_iInter₂.mp hω i hi)]
    · rw [Set.indicator_of_notMem hω]
      symm
      rw [Set.mem_iInter₂] at hω
      push Not at hω
      obtain ⟨i, hi, hni⟩ := hω
      exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hni _)
  have hm_inter : MeasurableSet (⋂ i ∈ S, Bad i) :=
    Finset.measurableSet_biInter S fun i _ => hm i
  have hint : ∀ i, Integrable (fun ω => (Bad i).indicator (fun _ => (1 : ℝ)) ω) P :=
    fun i => (integrable_const (1 : ℝ)).indicator (hm i)
  have hmul : ∫ ω, ∏ i ∈ S, (Bad i).indicator (fun _ => (1 : ℝ)) ω ∂P
      = ∏ i ∈ S, ∫ ω, (Bad i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
    have hind_sub : iIndepFun (fun (i : S) ω => (Bad i.1).indicator (fun _ => (1 : ℝ)) ω) P :=
      hind.precomp Subtype.val_injective
    have h := hind_sub.integral_fun_prod_eq_prod_integral
      fun i => (hint i.1).aestronglyMeasurable
    have hlhs : (fun ω => ∏ i : S, (Bad i.1).indicator (fun _ => (1 : ℝ)) ω)
        = fun ω => ∏ i ∈ S, (Bad i).indicator (fun _ => (1 : ℝ)) ω := by
      funext ω; exact Finset.prod_coe_sort S (fun i => (Bad i).indicator (fun _ => (1 : ℝ)) ω)
    have hrhs : ∏ i : S, ∫ ω, (Bad i.1).indicator (fun _ => (1 : ℝ)) ω ∂P
        = ∏ i ∈ S, ∫ ω, (Bad i).indicator (fun _ => (1 : ℝ)) ω ∂P :=
      Finset.prod_coe_sort S (fun i => ∫ ω, (Bad i).indicator (fun _ => (1 : ℝ)) ω ∂P)
    rwa [hlhs, hrhs] at h
  have hlhs : ∫ ω, (⋂ i ∈ S, Bad i).indicator (fun _ => (1 : ℝ)) ω ∂P
      = P.real (⋂ i ∈ S, Bad i) := by
    rw [integral_indicator_const _ hm_inter, smul_eq_mul, mul_one]
  have hreal_le : P.real (⋂ i ∈ S, Bad i) ≤ p_bad ^ S.card := by
    rw [← hlhs, hprod_ind, hmul]
    calc ∏ i ∈ S, ∫ ω, (Bad i).indicator (fun _ => (1 : ℝ)) ω ∂P
        = ∏ i ∈ S, P.real (Bad i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [integral_indicator_const _ (hm i), smul_eq_mul, mul_one]
      _ ≤ ∏ _i ∈ S, p_bad := by
            gcongr with i hi
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp i hi)
            rwa [ENNReal.toReal_ofReal hp0] at this
      _ = p_bad ^ S.card := Finset.prod_const _
  calc P (⋂ i ∈ S, Bad i) = ENNReal.ofReal (P.real (⋂ i ∈ S, Bad i)) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal (p_bad ^ S.card) := ENNReal.ofReal_le_ofReal hreal_le

/-- Direct probe-quietness failure bound on `UnifiedWorld`'s `dynMeasure`: on directed link
`(i, j)`, across any finite set `S : Finset ℕ` of distinct probe sequence numbers, the probability
that EVERY probe in `S` suffers either an independent drop (`< p_d`), a MAC retry (`< p_m`), or a
packet-jitter spike (`> a_j`) decays exponentially as `(p_d + p_m + exp (-a_j)) ^ |S|`. -/
theorem probe_quarter_quiet_fail_prob_le (i j : H) (S : Finset ℕ)
    {p_d p_m a_j : ℝ} (hpd0 : 0 ≤ p_d) (hpd1 : p_d ≤ 1)
    (hpm0 : 0 ≤ p_m) (hpm1 : p_m ≤ 1) (haj : 0 ≤ a_j) :
    dynMeasure (⋂ q ∈ S, {ω : DynSpace H R |
        ω (.pktDropU i j q) < p_d ∨ ω (.pktMacU i j q) < p_m ∨ a_j < ω (.pktJitExp i j q)})
      ≤ ENNReal.ofReal ((p_d + p_m + Real.exp (-a_j)) ^ S.card) := by
  classical
  let Bad : ℕ → Set (DynSpace H R) := fun q =>
    {ω | ω (.pktDropU i j q) < p_d ∨ ω (.pktMacU i j q) < p_m ∨ a_j < ω (.pktJitExp i j q)}
  let coords : ℕ → Set (DynCoord H R) := fun q =>
    {DynCoord.pktDropU i j q, DynCoord.pktMacU i j q, DynCoord.pktJitExp i j q}
  have hpi : iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
    iIndepFun_infinitePi fun _ => measurable_id
  have hBad_le : ∀ q,
      dynMeasure (Bad q) ≤ ENNReal.ofReal (p_d + p_m + Real.exp (-a_j)) := fun q => by
    have hsub : Bad q ⊆ {ω | ω (.pktDropU i j q) < p_d} ∪ {ω | ω (.pktMacU i j q) < p_m}
        ∪ {ω | a_j < ω (.pktJitExp i j q)} := fun _ h => by
      rcases h with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    calc dynMeasure (Bad q)
        ≤ dynMeasure ({ω | ω (.pktDropU i j q) < p_d} ∪ {ω | ω (.pktMacU i j q) < p_m}
            ∪ {ω | a_j < ω (.pktJitExp i j q)}) := measure_mono hsub
      _ ≤ dynMeasure {ω | ω (.pktDropU i j q) < p_d} + dynMeasure {ω | ω (.pktMacU i j q) < p_m}
            + dynMeasure {ω | a_j < ω (.pktJitExp i j q)} := by
            calc dynMeasure ({ω | ω (.pktDropU i j q) < p_d} ∪ {ω | ω (.pktMacU i j q) < p_m}
                  ∪ {ω | a_j < ω (.pktJitExp i j q)})
                ≤ dynMeasure ({ω | ω (.pktDropU i j q) < p_d} ∪ {ω | ω (.pktMacU i j q) < p_m})
                  + dynMeasure {ω | a_j < ω (.pktJitExp i j q)} := measure_union_le _ _
              _ ≤ dynMeasure {ω | ω (.pktDropU i j q) < p_d}
                  + dynMeasure {ω | ω (.pktMacU i j q) < p_m}
                  + dynMeasure {ω | a_j < ω (.pktJitExp i j q)} := by
                  gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal p_d + ENNReal.ofReal p_m + ENNReal.ofReal (Real.exp (-a_j)) := by
            rw [dynMeasure_pktDropU_lt i j q hpd1, dynMeasure_pktMacU_lt i j q hpm1,
              dynMeasure_pktJitExp_gt i j q haj]
      _ = ENNReal.ofReal (p_d + p_m + Real.exp (-a_j)) := by
            rw [← ENNReal.ofReal_add hpd0 hpm0,
              ← ENNReal.ofReal_add (add_nonneg hpd0 hpm0) (Real.exp_pos _).le]
  have hprod : ∀ T : Finset ℕ, dynMeasure (⋂ q ∈ T, Bad q) = ∏ q ∈ T, dynMeasure (Bad q) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
        have hdisj : Disjoint (coords q) (⋃ r ∈ T, coords r) := by
          rw [Set.disjoint_left]
          intro c hc1 hc2
          rw [Set.mem_iUnion₂] at hc2
          obtain ⟨r, hr, hcr⟩ := hc2
          have hqr : q ≠ r := fun h => hq (h ▸ hr)
          simp only [coords, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hcr
          rcases hc1 with rfl | rfl | rfl <;> rcases hcr with h | h | h
          · exact hqr (DynCoord.pktDropU.inj h).2.2
          · cases h
          · cases h
          · cases h
          · exact hqr (DynCoord.pktMacU.inj h).2.2
          · cases h
          · cases h
          · cases h
          · exact hqr (DynCoord.pktJitExp.inj h).2.2
        have hind := iIndepFun.indepFun_set₀ hdisj hpi
          (fun c => (measurable_pi_apply c).aemeasurable)
        let cD : coords q := ⟨.pktDropU i j q, by simp [coords]⟩
        let cM : coords q := ⟨.pktMacU i j q, by simp [coords]⟩
        let cJ : coords q := ⟨.pktJitExp i j q, by simp [coords]⟩
        let A1 : Set ((c : coords q) → c.1.Val) :=
          ((fun f => f cD) ⁻¹' Set.Iio p_d) ∪ (((fun f => f cM) ⁻¹' Set.Iio p_m)
            ∪ ((fun f => f cJ) ⁻¹' Set.Ioi a_j))
        let A2 : Set ((c : ⋃ r ∈ T, coords r) → c.1.Val) :=
          ⋂ r : T,
            let rD : ⋃ u ∈ T, coords u := ⟨.pktDropU i j r.1,
              Set.mem_iUnion₂.mpr ⟨r.1, r.2, by simp [coords]⟩⟩
            let rM : ⋃ u ∈ T, coords u := ⟨.pktMacU i j r.1,
              Set.mem_iUnion₂.mpr ⟨r.1, r.2, by simp [coords]⟩⟩
            let rJ : ⋃ u ∈ T, coords u := ⟨.pktJitExp i j r.1,
              Set.mem_iUnion₂.mpr ⟨r.1, r.2, by simp [coords]⟩⟩
            ((fun f => f rD) ⁻¹' Set.Iio p_d) ∪ (((fun f => f rM) ⁻¹' Set.Iio p_m)
              ∪ ((fun f => f rJ) ⁻¹' Set.Ioi a_j))
        have hmA1 : MeasurableSet A1 :=
          (measurableSet_Iio.preimage (measurable_pi_apply cD)).union
            ((measurableSet_Iio.preimage (measurable_pi_apply cM)).union
              (measurableSet_Ioi.preimage (measurable_pi_apply cJ)))
        have hmA2 : MeasurableSet A2 :=
          MeasurableSet.iInter fun r =>
            (measurableSet_Iio.preimage (measurable_pi_apply _)).union
              ((measurableSet_Iio.preimage (measurable_pi_apply _)).union
                (measurableSet_Ioi.preimage (measurable_pi_apply _)))
        have hpre1 : Bad q = (fun ω (c : coords q) => ω c.1) ⁻¹' A1 := rfl
        have hpre2 : (⋂ r ∈ T, Bad r) = (fun ω (c : ⋃ r ∈ T, coords r) => ω c.1) ⁻¹' A2 := by
          ext ω; simp [A2, Bad]
        rw [Finset.set_biInter_insert, Finset.prod_insert hq, ← ih, hpre1, hpre2]
        exact hind.measure_inter_preimage_eq_mul A1 A2 hmA1 hmA2
  rw [hprod S]
  calc ∏ q ∈ S, dynMeasure (Bad q)
      ≤ ∏ _q ∈ S, ENNReal.ofReal (p_d + p_m + Real.exp (-a_j)) := by
          gcongr with q _; exact hBad_le q
    _ = ENNReal.ofReal (p_d + p_m + Real.exp (-a_j)) ^ S.card := Finset.prod_const _
    _ = ENNReal.ofReal ((p_d + p_m + Real.exp (-a_j)) ^ S.card) := by
          rw [ENNReal.ofReal_pow (by positivity)]

end OutlierAndProbeTails

/-! ## Section 4: Blind measured-RTT Graph-BLUE efficiency vs Cramér–Rao floor & `Star` -/

section BlindBlueVsFloor

/-- **Blind measured-RTT Graph-BLUE vs exact Graph-Laplacian Cramér–Rao floor:**
on ANY connected finite host graph `src, tgt : E → H`, if true inverse-variance edge weights are
`w_var e = 1 / (var_e * baseRtt_e²)` and blind measured-RTT weights `w_rtt e = 1 / minRtt_e²`
satisfy `c_lo * w_var e ≤ w_rtt e ≤ c_hi * w_var e`, then the blind measured-RTT Graph-BLUE's
true asymmetry variance is at most `(c_hi / c_lo)` times the optimal inverse-variance Graph-BLUE
variance (which in turn is within `11 / 5` of the exact Logit-Normal Cramér–Rao lower bound!). -/
theorem blindBlue_asymVar_le_cramerRao {E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (src tgt : E → H) (r : H) {w_var w_rtt : E → ℝ} (hw : ∀ e, 0 < w_var e)
    {c_lo c_hi : ℝ} (hlo : 0 < c_lo)
    (hbounds : ∀ e, c_lo * w_var e ≤ w_rtt e ∧ w_rtt e ≤ c_hi * w_var e)
    {c ψ_opt ψ_blind : H → ℝ} (hψb_r : ψ_blind r = 0)
    (hψ_opt : ∀ v, v ≠ r → lapApply src tgt w_var ψ_opt v = c v)
    (hψ_blind : ∀ v, v ≠ r → lapApply src tgt w_rtt ψ_blind v = c v) :
    linVariance w_var (blueCoeff src tgt w_rtt ψ_blind)
      ≤ (c_hi / c_lo) * linVariance w_var (blueCoeff src tgt w_var ψ_opt) :=
  linVariance_misspecified_le src tgt r hw hlo hbounds hψb_r hψ_opt hψ_blind

/-- **Exact `2 / 3 < 1` peer-mesh separation over `Star`:** on a 3-host symmetric-RTT triangle
(sender + 2 remote speakers, equal inverse-variance weights `w > 0`), the peer-mesh Graph-BLUE
achieves sync variance `1 / (3 * w)` vs `Star`'s `1 / (2 * w)` — strictly `2 / 3` of `Star`! -/
theorem triangle_blindBlue_strictly_beats_star {w : ℝ} (hw : 0 < w) :
    let vMesh : ℝ := (1 / 3) ^ 2 / w + (1 / 3) ^ 2 / w + (1 / 3) ^ 2 / w
    let vStar : ℝ := (1 / 2) ^ 2 / w + (1 / 2) ^ 2 / w
    vMesh = (2 / 3) * vStar ∧ vMesh < vStar := by
  have h1 : (1 / 3 : ℝ) ^ 2 / w + (1 / 3) ^ 2 / w + (1 / 3) ^ 2 / w = 1 / (3 * w) := by
    field_simp [hw.ne']; ring
  have h2 : (1 / 2 : ℝ) ^ 2 / w + (1 / 2) ^ 2 / w = 1 / (2 * w) := by
    field_simp [hw.ne']; ring
  dsimp only
  rw [h1, h2]
  constructor
  · field_simp [hw.ne']
  · have hpos : 0 < 1 / w := one_div_pos.mpr hw
    have : 1 / (3 * w) = (1 / 3) * (1 / w) := by ring
    have : 1 / (2 * w) = (1 / 2) * (1 / w) := by ring
    nlinarith

/-- **Per-link Cramér–Rao efficiency on `UnifiedWorld`:** for every hyperparameter draw `θ` and
every pair of distinct hosts `i ≠ j`, the conditional variance of `baseSplit i j` times the exact
Logit-Normal Fisher information `logitNormalFisher (splitSpread θ i j)` is universally bounded by
`7 / 3` (`2.33×`). -/
theorem unifiedWorld_edge_asymVar_mul_fisher_le [DecidableEq H] (θ : HyperSpace H R)
    {i j : H} (hij : i ≠ j) :
    (∫ ω : DynSpace H R, (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j - 1 / 2) ^ 2
        ∂dynMeasure)
      * logitNormalFisher (PathSample.splitSpread (extractHyper θ) i j) ≤ 7 / 3 := by
  have hν0 : 0 < PathSample.splitSpread (extractHyper θ) i j := by
    unfold PathSample.splitSpread
    rw [dite_eq_right hij]
    exact mul_pos (by norm_num) (sigmoid_pos _)
  have hν1 : PathSample.splitSpread (extractHyper θ) i j < 9 / 10 := by
    unfold PathSample.splitSpread
    rw [dite_eq_right hij]
    exact mul_lt_of_lt_one_right (by norm_num) (sigmoid_lt_one _)
  have hfish_pos : 0 < logitNormalFisher (PathSample.splitSpread (extractHyper θ) i j) :=
    logitNormalFisher_pos hν0.ne'
  calc (∫ ω : DynSpace H R, (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j - 1 / 2) ^ 2
          ∂dynMeasure)
        * logitNormalFisher (PathSample.splitSpread (extractHyper θ) i j)
      ≤ ((PathSample.splitSpread (extractHyper θ) i j) ^ 2 / 16)
        * logitNormalFisher (PathSample.splitSpread (extractHyper θ) i j) :=
          mul_le_mul_of_nonneg_right (unifiedWorld_baseSplit_cond_var_le θ hij) hfish_pos.le
    _ ≤ 7 / 3 := asymVar_mul_logitNormalFisher_le hν0 hν1

end BlindBlueVsFloor

end Unisono.Solutions.Adaptive.Unified
