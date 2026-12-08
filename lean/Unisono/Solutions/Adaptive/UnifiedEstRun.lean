/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedRunState
public import Unisono.Solutions.Adaptive.UnifiedEstProb

/-!
# End-to-End `UnifiedWorld` Estimation-to-Playout Closure (`UnifiedEstRun`)

Connects the physical continuous-time stochastic processes of `UnifiedWorld` directly into the
deterministic blind estimator guarantees of `UnifiedEstBound` and the playout error bridge of
`UnifiedRunState` / `UnifiedPlayoutBound`:

1. **Relative oscillator linearization (`Section 1`):**
   - `abs_exp_sub_one_sub_le`: elementary `0 ≤ exp x - 1 - x ≤ 2 * x²` for `|x| ≤ 1 / 2`.
   - `clockAdvance_rel_linearization`: for ANY two continuous `±κ`-bounded log-rate processes with
     Lipschitz wander rates `L₁, L₂`, linearizing `clockAdvance r₂` against `clockAdvance r₁` around
     `t₀` with slope `δ = r₂ t₀ - r₁ t₀` has error at most
     `exp κ * (2 * (2 * κ)² * |t - t₀| + (L₁ + L₂) * (t - t₀)²)`.
   - `devWanderLip` & `unifiedWorld_devLogRate_lipschitz`: deterministic wander Lipschitz bound for
     every audio device oscillator (capture and speakers) on `UnifiedWorld`.
2. **Physical `UnifiedWorld` edge-probe closure (`Section 2`):**
   - `trueMinOneWay` & `trueMinRtt`: exact physical one-way propagation + NIC minimum delay and
     exact `ω`-independent round-trip minimum `baseRtt i j + (hostNicScale i + hostNicScale j) / 2`.
   - `unifiedWorld_reaches_ge_min` & `unifiedWorld_observed_ge_min`: universal lower bounds for
     every packet on `UnifiedWorld`.
   - `unifiedWorld_driftCompOneWayEst_error`: discharges all hypotheses of
     `UnifiedEstBound.driftCompOneWayEst_error` directly from `UnifiedWorld` ping/pong exchanges,
     bounding relative clock slope, offset (up to irreducible propagation + NIC asymmetry), and
     measured RTT error.
3. **Physical `UnifiedWorld` device-filter closure (`Section 3`):**
   - `unifiedWorld_devReadAt_error`: turns `deviceFilter_error_of_acc` bounds on `origin` and
     `devSlope` directly into the physical sample/frame timestamp prediction error
     `|e.readAt rate D idx - hostReading h t_idx|` for both capture and speaker devices.
4. **Live target-latency drift & combined playout error (`Section 4`):**
   - `targetDriftLip` & `unifiedWorld_targetLatency_drift_le`: within any target regime,
     `|targetLatencyAt θ t₂ - targetLatencyAt θ t₁|` is bounded by
     `targetDriftLip θ (targetRegime θ t₁) * |t₂ - t₁|`.
   - `unifiedWorld_playout_latency_err_of_est`: feeds clock, speaker device, capture device, and
     target drift bounds directly into `UnifiedRunState.unifiedAskedTarget_latency_err_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.StreamingWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.ExactLaplacian
open Unisono.Solutions.Optimal.V2

variable {H : Type} {R : ℕ}

/-! ## Section 1: Relative oscillator linearization & audio-device wander Lipschitz bound -/

section OscillatorLinearization

/-- Elementary quadratic remainder bound on `Real.exp`: for `|x| ≤ 1 / 2`,
`0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ 2 * x ^ 2`. -/
theorem exp_sub_one_sub_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ 2 * x ^ 2 := by
  have hlo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : (1 / 2 : ℝ) ≤ 1 - x := by linarith [(abs_le.mp hx).2]
  have hmul : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  refine ⟨by linarith, ?_⟩
  have h1 : (Real.exp x - 1 - x) * (1 - x) ≤ x ^ 2 := by nlinarith
  nlinarith [sq_nonneg x]

/-- Absolute-value corollary: `|Real.exp x - 1 - x| ≤ 2 * x ^ 2` for `|x| ≤ 1 / 2`. -/
theorem abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1 - x| ≤ 2 * x ^ 2 := by
  obtain ⟨h0, h2⟩ := exp_sub_one_sub_bounds hx
  rwa [abs_of_nonneg h0]

/-- **Universal relative oscillator linearization lemma (`clockAdvance_rel_linearization`):**
for any two continuous log-rate functions `r₁, r₂ : Time → ℝ` bounded in `[-κ, κ]` (`0 ≤ κ ≤ 1/4`)
and Lipschitz around `t₀` with rates `L₁, L₂ ≥ 0`, setting `δ := r₂ t₀ - r₁ t₀` gives
`|(clockAdvance r₂ t - clockAdvance r₂ t₀) - (1 + δ) * (clockAdvance r₁ t - clockAdvance r₁ t₀)|`
`≤ Real.exp κ * (2 * (2 * κ) ^ 2 * |t - t₀| + (L₁ + L₂) * (t - t₀) ^ 2)`. -/
theorem clockAdvance_rel_linearization {r₁ r₂ : Time → ℝ} {κ L₁ L₂ : ℝ} {t₀ : Time}
    (hκ4 : κ ≤ 1 / 4) (hL1 : 0 ≤ L₁) (hL2 : 0 ≤ L₂)
    (hc1 : Continuous r₁) (hc2 : Continuous r₂)
    (hb1 : ∀ u, |r₁ u| ≤ κ) (hb2 : ∀ u, |r₂ u| ≤ κ)
    (hl1 : ∀ u, |r₁ u - r₁ t₀| ≤ L₁ * |u - t₀|) (hl2 : ∀ u, |r₂ u - r₂ t₀| ≤ L₂ * |u - t₀|)
    (t : Time) :
    let δ := r₂ t₀ - r₁ t₀
    |(clockAdvance r₂ t - clockAdvance r₂ t₀)
        - (1 + δ) * (clockAdvance r₁ t - clockAdvance r₁ t₀)|
      ≤ Real.exp κ * (2 * (2 * κ) ^ 2 * |t - t₀| + (L₁ + L₂) * (t - t₀) ^ 2) := by
  intro δ
  have hint1 : ∀ a b, IntervalIntegrable (fun u => Real.exp (r₁ u)) volume a b := fun a b =>
    (Real.continuous_exp.comp hc1).intervalIntegrable a b
  have hint2 : ∀ a b, IntervalIntegrable (fun u => Real.exp (r₂ u)) volume a b := fun a b =>
    (Real.continuous_exp.comp hc2).intervalIntegrable a b
  have hsub1 : clockAdvance r₁ t - clockAdvance r₁ t₀ = ∫ u in t₀..t, Real.exp (r₁ u) := by
    unfold clockAdvance
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint1 0 t₀) (hint1 t₀ t)]
  have hsub2 : clockAdvance r₂ t - clockAdvance r₂ t₀ = ∫ u in t₀..t, Real.exp (r₂ u) := by
    unfold clockAdvance
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint2 0 t₀) (hint2 t₀ t)]
  rw [hsub1, hsub2, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint2 t₀ t) ((hint1 t₀ t).const_mul (1 + δ))]
  set C : ℝ := Real.exp κ * (2 * (2 * κ) ^ 2 + (L₁ + L₂) * |t - t₀|)
  have hpt : ∀ u ∈ Set.uIoc t₀ t,
      ‖Real.exp (r₂ u) - (1 + δ) * Real.exp (r₁ u)‖ ≤ C := by
    intro u hu
    rw [Real.norm_eq_abs]
    have hfac : Real.exp (r₂ u) - (1 + δ) * Real.exp (r₁ u)
        = Real.exp (r₁ u) * ((Real.exp (r₂ u - r₁ u) - 1 - (r₂ u - r₁ u))
            + ((r₂ u - r₂ t₀) - (r₁ u - r₁ t₀))) := by
      have hex : Real.exp (r₁ u) * Real.exp (r₂ u - r₁ u) = Real.exp (r₂ u) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [δ]
      linear_combination -hex
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff_le : |r₂ u - r₁ u| ≤ 2 * κ := by
      calc |r₂ u - r₁ u| ≤ |r₂ u| + |r₁ u| := abs_sub _ _
        _ ≤ κ + κ := add_le_add (hb2 u) (hb1 u)
        _ = 2 * κ := by ring
    have hexp_err : |Real.exp (r₂ u - r₁ u) - 1 - (r₂ u - r₁ u)| ≤ 2 * (2 * κ) ^ 2 := by
      have h1 := abs_exp_sub_one_sub_le (x := r₂ u - r₁ u) (hdiff_le.trans (by linarith))
      have h2 : (r₂ u - r₁ u) ^ 2 ≤ (2 * κ) ^ 2 := by
        rw [← sq_abs (r₂ u - r₁ u)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      linarith
    have hu_dist : |u - t₀| ≤ |t - t₀| := by
      rcases Set.mem_uIoc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hlip_err : |(r₂ u - r₂ t₀) - (r₁ u - r₁ t₀)| ≤ (L₁ + L₂) * |t - t₀| := by
      calc |(r₂ u - r₂ t₀) - (r₁ u - r₁ t₀)|
          ≤ |r₂ u - r₂ t₀| + |r₁ u - r₁ t₀| := abs_sub _ _
        _ ≤ L₂ * |u - t₀| + L₁ * |u - t₀| := add_le_add (hl2 u) (hl1 u)
        _ = (L₁ + L₂) * |u - t₀| := by ring
        _ ≤ (L₁ + L₂) * |t - t₀| := mul_le_mul_of_nonneg_left hu_dist (by linarith)
    have hbracket : |(Real.exp (r₂ u - r₁ u) - 1 - (r₂ u - r₁ u))
          + ((r₂ u - r₂ t₀) - (r₁ u - r₁ t₀))|
        ≤ 2 * (2 * κ) ^ 2 + (L₁ + L₂) * |t - t₀| :=
      (abs_add_le _ _).trans (add_le_add hexp_err hlip_err)
    have hr1_exp : Real.exp (r₁ u) ≤ Real.exp κ := Real.exp_le_exp.mpr (abs_le.mp (hb1 u)).2
    exact mul_le_mul hr1_exp hbracket (abs_nonneg _) (Real.exp_pos κ).le
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hint_bd
  have hrew : C * |t - t₀|
      = Real.exp κ * (2 * (2 * κ) ^ 2 * |t - t₀| + (L₁ + L₂) * (t - t₀) ^ 2) := by
    dsimp only [C]
    have hsq : |t - t₀| * |t - t₀| = (t - t₀) ^ 2 := by rw [← sq, sq_abs]
    linear_combination Real.exp κ * (L₁ + L₂) * hsq
  linarith

/-- Own-oscillator wander Lipschitz rate of audio device `x` given `θ`. -/
def ownDevWanderLip (θ : HyperPaths H R) (x : Option (Fin R)) : ℝ :=
  ∑ k : Fin 2, 2 * PathSample.devWanderAmp θ x k / PathSample.devWanderTime θ x k

theorem ownDevWanderLip_nonneg (θ : HyperPaths H R) (x : Option (Fin R)) :
    0 ≤ ownDevWanderLip θ x := by
  unfold ownDevWanderLip
  refine Finset.sum_nonneg fun k _ => div_nonneg ?_ (PathSample.logNorm_pos _ _ _).le
  exact mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le

/-- Total deterministic wander Lipschitz rate of audio device `x` on `UnifiedWorld` (combining
its host-coupled component and its own oscillator wander). -/
def devWanderLip (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R)) : ℝ :=
  hostWanderLip θ (PathSample.devHost dep x) + ownDevWanderLip θ x

theorem devWanderLip_nonneg (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R)) :
    0 ≤ devWanderLip θ dep x :=
  add_nonneg (hostWanderLip_nonneg θ _) (ownDevWanderLip_nonneg θ x)

/-- Deterministic oscillator-wander Lipschitz bound for audio device `x` on `UnifiedWorld`. -/
theorem unifiedWorld_devLogRate_lipschitz (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (t₁ t₂ : Time) :
    |PathSample.devLogRateAt θ ω dep x t₂ - PathSample.devLogRateAt θ ω dep x t₁|
      ≤ devWanderLip θ dep x * |t₂ - t₁| := by
  refine (abs_clampLogRate_sub_le _ _).trans ?_
  set α := sigmoid (θ (.devHostCouplingG x))
  have hα0 : 0 < α := sigmoid_pos _
  have hα1 : α < 1 := sigmoid_lt_one _
  have hrawH : |PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
        - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁|
      ≤ hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁| := by
    unfold PathSample.rawHostLogRateAt
    have hsub : (PathSample.hostSkewScale θ (PathSample.devHost dep x)
            * ω (.hostLogRateG (PathSample.devHost dep x))
          + ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₂)
        - (PathSample.hostSkewScale θ (PathSample.devHost dep x)
            * ω (.hostLogRateG (PathSample.devHost dep x))
          + ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₁)
        = ∑ k : Fin 2, (scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₂
          - scaledBand (PathSample.hostWanderAmp θ (PathSample.devHost dep x) k)
            (PathSample.hostWanderTime θ (PathSample.devHost dep x) k)
            (ω (.hostWanderGP (PathSample.devHost dep x) k)) t₁) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ k : Fin 2, _| ≤ ∑ k : Fin 2, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 2, (2 * PathSample.hostWanderAmp θ (PathSample.devHost dep x) k
            / PathSample.hostWanderTime θ (PathSample.devHost dep x) k) * |t₂ - t₁| := by
            refine Finset.sum_le_sum fun k _ => abs_scaledBand_sub_le
              (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _)
              (hreg.hostWander_cont _ k) t₁ t₂
      _ = hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁| := by
            unfold hostWanderLip; rw [Finset.sum_mul]
  have hrawD : |PathSample.ownDevLogRateAt θ ω x t₂ - PathSample.ownDevLogRateAt θ ω x t₁|
      ≤ ownDevWanderLip θ x * |t₂ - t₁| := by
    unfold PathSample.ownDevLogRateAt
    have hsub : (PathSample.devSkewScale θ x * ω (.devLogRateG x)
          + ∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₂)
        - (PathSample.devSkewScale θ x * ω (.devLogRateG x)
          + ∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₁)
        = ∑ k : Fin 2, (scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₂
          - scaledBand (PathSample.devWanderAmp θ x k)
            (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t₁) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ k : Fin 2, _| ≤ ∑ k : Fin 2, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 2, (2 * PathSample.devWanderAmp θ x k
            / PathSample.devWanderTime θ x k) * |t₂ - t₁| := by
            refine Finset.sum_le_sum fun k _ => abs_scaledBand_sub_le
              (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _)
              (hreg.devWander_cont x k) t₁ t₂
      _ = ownDevWanderLip θ x * |t₂ - t₁| := by
            unfold ownDevWanderLip; rw [Finset.sum_mul]
  have hcomb : (α * PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
        + (1 - α) * PathSample.ownDevLogRateAt θ ω x t₂)
      - (α * PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁
        + (1 - α) * PathSample.ownDevLogRateAt θ ω x t₁)
      = α * (PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁)
        + (1 - α) * (PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁) := by ring
  rw [hcomb]
  calc |α * (PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁)
        + (1 - α) * (PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁)|
      ≤ |α * (PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁)|
        + |(1 - α) * (PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁)| := abs_add_le _ _
    _ = α * |PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
          - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁|
        + (1 - α) * |PathSample.ownDevLogRateAt θ ω x t₂
          - PathSample.ownDevLogRateAt θ ω x t₁| := by
          rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (sub_pos.mpr hα1)]
    _ ≤ 1 * (hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁|)
        + 1 * (ownDevWanderLip θ x * |t₂ - t₁|) := by
          have h1 : α * |PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₂
                - PathSample.rawHostLogRateAt θ ω (PathSample.devHost dep x) t₁|
              ≤ 1 * (hostWanderLip θ (PathSample.devHost dep x) * |t₂ - t₁|) :=
            mul_le_mul hα1.le hrawH (abs_nonneg _) zero_le_one
          have h2 : (1 - α) * |PathSample.ownDevLogRateAt θ ω x t₂
                - PathSample.ownDevLogRateAt θ ω x t₁|
              ≤ 1 * (ownDevWanderLip θ x * |t₂ - t₁|) :=
            mul_le_mul (by linarith) hrawD (abs_nonneg _) zero_le_one
          linarith
    _ = devWanderLip θ dep x * |t₂ - t₁| := by unfold devWanderLip; ring

/-- Universal relative oscillator skew bound between any audio device and its host:
`|hostLogRateAt h t - devLogRateAt x t| ≤ maxRelSkew` (`±1000 ppm`). -/
theorem unifiedWorld_host_devLogRate_diff_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (x : Option (Fin R)) (t : Time) :
    |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t
        - PathSample.devLogRateAt θ ω dep x t|
      ≤ maxRelSkew := by
  have h1 := PathSample.abs_hostLogRateAt_le θ ω (PathSample.devHost dep x) t
  have h2 := PathSample.abs_devLogRateAt_le θ ω dep x t
  calc |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t
        - PathSample.devLogRateAt θ ω dep x t|
      ≤ |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t|
        + |PathSample.devLogRateAt θ ω dep x t| := abs_sub _ _
    _ ≤ maxClockLogRate + maxClockLogRate := add_le_add h1 h2
    _ = maxRelSkew := by unfold maxClockLogRate maxRelSkew; norm_num

end OscillatorLinearization

/-! ## Section 2: Physical `UnifiedWorld` edge-probe closure (`driftCompOneWayEst`) -/

section EdgeProbeClosure

/-- Irreducible physical one-way minimum delay from host `i` to host `j`:
`baseSplit i j * baseRtt i j + txNicBase i + rxNicBase j`. -/
def trueMinOneWay [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : ℝ :=
  PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
    + PathSample.txNicBase θ ω i + PathSample.rxNicBase θ ω j

theorem trueMinOneWay_pos [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    0 < trueMinOneWay θ ω i j := by
  unfold trueMinOneWay
  have h1 := mul_pos (PathSample.baseSplit_pos θ ω i j) (PathSample.baseRtt_pos θ i j)
  have h2 := PathSample.txNicBase_pos θ ω i
  have h3 := PathSample.rxNicBase_pos θ ω j
  linarith

/-- Irreducible physical minimum round-trip time between distinct hosts `i ≠ j`:
`baseRtt i j + (hostNicScale i + hostNicScale j) / 2` — completely independent of `ω`! -/
def trueMinRtt [DecidableEq H] (θ : HyperPaths H R) (i j : H) : ℝ :=
  PathSample.baseRtt θ i j + (1 / 2) * (PathSample.hostNicScale θ i + PathSample.hostNicScale θ j)

theorem trueMinRtt_pos [DecidableEq H] (θ : HyperPaths H R) (i j : H) :
    0 < trueMinRtt θ i j := by
  unfold trueMinRtt
  have h1 := PathSample.baseRtt_pos θ i j
  have h2 := PathSample.logNorm_pos (Real.log (1 / 20000) + (1 / 2) * PathSample.xiNet θ i)
    (2 / 5) (θ (.hostNicScaleG i))
  have h3 := PathSample.logNorm_pos (Real.log (1 / 20000) + (1 / 2) * PathSample.xiNet θ j)
    (2 / 5) (θ (.hostNicScaleG j))
  change 0 < PathSample.baseRtt θ i j + (1 / 2) * (PathSample.hostNicScale θ i
    + PathSample.hostNicScale θ j)
  unfold PathSample.hostNicScale
  linarith

/-- Exact identity: `trueMinOneWay i j + trueMinOneWay j i = trueMinRtt i j` for `i ≠ j`
(proving the physical minimum RTT is completely deterministic given `θ`, independent of `ω`!). -/
theorem trueMinOneWay_add_symm [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    {i j : H} (hij : i ≠ j) :
    trueMinOneWay θ ω i j + trueMinOneWay θ ω j i = trueMinRtt θ i j := by
  unfold trueMinOneWay trueMinRtt
  have hsplit : PathSample.baseSplit θ ω i j + PathSample.baseSplit θ ω j i = 1 :=
    PathSample.baseSplit_symm_add θ ω i j
  have hrtt : PathSample.baseRtt θ j i = PathSample.baseRtt θ i j := by
    unfold PathSample.baseRtt
    have hz : GenerativeWorld.pairOf j i hij.symm = GenerativeWorld.pairOf i j hij :=
      Subtype.ext Sym2.eq_swap
    rw [dite_eq_right hij.symm, dite_eq_right hij, hz]
    have hxi : PathSample.xiPairNet θ j i = PathSample.xiPairNet θ i j := by
      unfold PathSample.xiPairNet; exact max_comm _ _
    rw [hxi]
  have hnic : ∀ h : H, PathSample.txNicBase θ ω h + PathSample.rxNicBase θ ω h
      = (1 / 2) * PathSample.hostNicScale θ h := fun h => by
    unfold PathSample.txNicBase PathSample.rxNicBase
    have hs := sigmoid_add_neg ((1 / 2) * ω (.hostNicSplitG h))
    have hneg : -(1 / 2) * ω (.hostNicSplitG h) = -((1 / 2) * ω (.hostNicSplitG h)) := by ring
    rw [hneg]
    linear_combination (1 / 2) * PathSample.hostNicScale θ h * hs
  rw [hrtt]
  linear_combination PathSample.baseRtt θ i j * hsplit + hnic i + hnic j

/-- Every packet on `UnifiedWorld` arrives at `j`'s kernel (`reaches`) no earlier than
`s + trueMinOneWay θ ω i j`. -/
theorem unifiedWorld_reaches_ge_min [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s + trueMinOneWay θ ω i j ≤ PathSample.reaches θ ω dep i j s q := by
  set lv := PathSample.leaves θ ω i s
  set rel := PathSample.released θ ω i j s
  set ct := PathSample.channelTime θ ω dep i s
  set sb := GenerativeWorld.backlog (PathSample.mediumStorm θ ω i) lv
  set chb := GenerativeWorld.backlog (PathSample.channelStorm θ ω) ct
  have h1 : 0 ≤ GenerativeWorld.backlog (PathSample.hostPaused θ ω i) s := backlog_nonneg _ _
  have h2 : 0 ≤ GenerativeWorld.backlog (PathSample.linkPaused θ ω i j) lv := backlog_nonneg _ _
  have h3 : 0 ≤ PathSample.stormCouplingAt θ i lv * sb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h4 : 0 ≤ PathSample.channelCouplingAt θ i j rel ct * chb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h5 : 0 ≤ PathSample.txJitter θ ω i lv := PathSample.txJitter_nonneg θ ω i lv
  have h7 : 0 ≤ PathSample.dynBaseDelay θ ω i j rel ct :=
    PathSample.dynBaseDelay_nonneg θ ω i j rel ct
  have hmac : 0 ≤ PathSample.macRetryDelay θ ω i j rel ct sb chb q :=
    PathSample.macRetryDelay_nonneg θ ω i j rel ct sb chb q
  have hsc1 : 0 ≤ if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : 0 ≤ (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
        + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
      * PathSample.ownJitter θ ω i j rel :=
    mul_nonneg (by linarith) (PathSample.ownJitter_nonneg θ ω i j rel)
  have h9 : 0 ≤ PathSample.pktJitter θ ω i j rel q := PathSample.pktJitter_nonneg θ ω i j rel q
  have h10 : 0 ≤ PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s q) :=
    PathSample.rxJitter_nonneg θ ω j _
  have hre : PathSample.reaches θ ω dep i j s q
      = s + GenerativeWorld.backlog (PathSample.hostPaused θ ω i) s
        + GenerativeWorld.backlog (PathSample.linkPaused θ ω i j) lv
        + PathSample.txNicBase θ ω i
        + PathSample.stormCouplingAt θ i lv * sb
        + PathSample.channelCouplingAt θ i j rel ct * chb
        + PathSample.txJitter θ ω i lv
        + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.dynBaseDelay θ ω i j rel ct
        + PathSample.macRetryDelay θ ω i j rel ct sb chb q
        + (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
          + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
          * PathSample.ownJitter θ ω i j rel
        + PathSample.pktJitter θ ω i j rel q
        + PathSample.rxNicBase θ ω j
        + PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s q) := by
    unfold PathSample.reaches PathSample.arrivesAtRx; rfl
  unfold trueMinOneWay
  linarith

/-- Every delivered packet on `UnifiedWorld` is observed no earlier than `s + trueMinOneWay i j`. -/
theorem unifiedWorld_observed_ge_min [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s + trueMinOneWay θ ω i j ≤ PathSample.observed θ ω dep i j s q :=
  (unifiedWorld_reaches_ge_min θ ω dep i j s q).trans
    (PathSample.reaches_le_observed θ ω dep i j s q)

/-- Physical ping/pong probe exchange between host `i` (initiator) and host `j` (responder) on
`UnifiedWorld`: `sendTime = c_i(t₁)`, `replyRecvTime = c_j(t₂)`, `replySendTime = c_j(t₃)`,
`recvTime = c_i(t₄)` with `t₂ ≥ t₁ + trueMinOneWay i j` and `t₄ ≥ t₃ + trueMinOneWay j i`. -/
structure PhysicalProbe [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (i j : H) (x : EdgeObs ℝ) : Type where
  t₁ : Time
  t₂ : Time
  t₃ : Time
  t₄ : Time
  hsend : x.sendTime = PathSample.hostReading θ ω i t₁
  hrepRecv : x.replyRecvTime = PathSample.hostReading θ ω j t₂
  hrepSend : x.replySendTime = PathSample.hostReading θ ω j t₃
  hrecv : x.recvTime = PathSample.hostReading θ ω i t₄
  hfwd_ge : t₁ + trueMinOneWay θ ω i j ≤ t₂
  hbwd_ge : t₃ + trueMinOneWay θ ω j i ≤ t₄

/-- Combined clock-wander + linearization error ceiling for probes on link `(i, j)` over a
host-clock window of width `W ≥ 0`. -/
def probeWanderErr [DecidableEq H] (θ : HyperPaths H R) (i j : H) (W : ℝ) : ℝ :=
  let dW := Real.exp maxClockLogRate * W
  Real.exp maxClockLogRate
    * (2 * maxRelSkew ^ 2 * dW + (hostWanderLip θ i + hostWanderLip θ j) * dW ^ 2)
    + (Real.exp maxClockLogRate - 1) * trueMinRtt θ i j

theorem probeWanderErr_nonneg [DecidableEq H] (θ : HyperPaths H R) (i j : H) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ probeWanderErr θ i j W := by
  unfold probeWanderErr
  have h1 : 0 ≤ hostWanderLip θ i + hostWanderLip θ j :=
    add_nonneg (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j)
  have h2 : 0 ≤ Real.exp maxClockLogRate - 1 := by
    linarith [Real.add_one_le_exp maxClockLogRate, maxClockLogRate_pos]
  have h3 := trueMinRtt_pos θ i j
  positivity

/-- Lower-bound verification for any physical probe exchange on `UnifiedWorld` within
`[now - W, now]`: discharges `driftCompOneWayEst_error`'s `hlower` directly from
`clockAdvance_rel_linearization` and `unifiedWorld_reaches_ge_min`! -/
theorem physicalProbe_lower_bounds [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) {i j : H} (hij : i ≠ j) {t₀ W : ℝ}
    {x : EdgeObs ℝ} (hp : PhysicalProbe θ ω i j x)
    (hwin1 : |x.sendTime - PathSample.hostReading θ ω i t₀| ≤ W)
    (hwin4 : |x.recvTime - PathSample.hostReading θ ω i t₀| ≤ W) :
    let now := PathSample.hostReading θ ω i t₀
    let off₀ := PathSample.hostReading θ ω j t₀ - now
    let δ := PathSample.hostLogRateAt θ ω j t₀ - PathSample.hostLogRateAt θ ω i t₀
    let ε_w := probeWanderErr θ i j W
    off₀ + δ * (x.sendTime - now) + trueMinOneWay θ ω i j - ε_w ≤ x.replyRecvTime - x.sendTime
      ∧ -off₀ - δ * (x.recvTime - now) + trueMinOneWay θ ω j i - ε_w
          ≤ x.recvTime - x.replySendTime := by
  intro now off₀ δ ε_w
  set κ := maxClockLogRate
  have hκ4 : κ ≤ 1 / 4 := by unfold κ maxClockLogRate; norm_num
  have hci := PathSample.continuous_hostLogRateAt θ ω hreg i
  have hcj := PathSample.continuous_hostLogRateAt θ ω hreg j
  have hbi := PathSample.abs_hostLogRateAt_le θ ω i
  have hbj := PathSample.abs_hostLogRateAt_le θ ω j
  have hexp_sym : 1 - Real.exp (-κ) ≤ Real.exp κ - 1 := by
    have hm : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp κ - 1), Real.exp_pos (-κ)]
  have hdt_of_read : ∀ t : Time, |PathSample.hostReading θ ω i t - now| ≤ W →
      |t - t₀| ≤ Real.exp κ * W := fun t ht => by
    have hdiff_eq : PathSample.hostReading θ ω i t - now
        = clockAdvance (PathSample.hostLogRateAt θ ω i) t
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀ := by
      dsimp only [now]; unfold PathSample.hostReading; ring
    rw [hdiff_eq] at ht
    have hlo : Real.exp (-κ) * |t - t₀|
        ≤ |clockAdvance (PathSample.hostLogRateAt θ ω i) t
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀| := by
      rcases le_total t₀ t with hle | hle
      · have h1 := (clockAdvance_sub_bounds hci hbi hle).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
      · have h1 := (clockAdvance_sub_bounds hci hbi hle).1
        rw [abs_sub_comm t t₀, abs_sub_comm (clockAdvance _ t) (clockAdvance _ t₀),
          abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
    have hmul : Real.exp (-κ) * |t - t₀| ≤ W := hlo.trans ht
    have hinv : Real.exp κ * (Real.exp (-κ) * |t - t₀|) = |t - t₀| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc |t - t₀| = Real.exp κ * (Real.exp (-κ) * |t - t₀|) := hinv.symm
      _ ≤ Real.exp κ * W := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
  have hlin : ∀ t : Time, |t - t₀| ≤ Real.exp κ * W →
      |(PathSample.hostReading θ ω j t - PathSample.hostReading θ ω i t)
          - (off₀ + δ * (PathSample.hostReading θ ω i t - now))|
        ≤ Real.exp κ * (2 * maxRelSkew ^ 2 * (Real.exp κ * W)
            + (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2) := fun t ht => by
    have hrew : (PathSample.hostReading θ ω j t - PathSample.hostReading θ ω i t)
          - (off₀ + δ * (PathSample.hostReading θ ω i t - now))
        = (clockAdvance (PathSample.hostLogRateAt θ ω j) t
            - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
          - (1 + δ) * (clockAdvance (PathSample.hostLogRateAt θ ω i) t
            - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀) := by
      dsimp only [off₀, now]; unfold PathSample.hostReading; ring
    rw [hrew]
    have h1 := clockAdvance_rel_linearization hκ4
      (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j) hci hcj hbi hbj
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg i t₀ u)
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg j t₀ u) t
    have h2k : 2 * κ = maxRelSkew := by unfold κ maxClockLogRate maxRelSkew; norm_num
    rw [h2k] at h1
    have hsq : (t - t₀) ^ 2 ≤ (Real.exp κ * W) ^ 2 := by
      rw [← sq_abs (t - t₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hLip : 0 ≤ hostWanderLip θ i + hostWanderLip θ j :=
      add_nonneg (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have ha : 2 * maxRelSkew ^ 2 * |t - t₀| ≤ 2 * maxRelSkew ^ 2 * (Real.exp κ * W) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have hb : (hostWanderLip θ i + hostWanderLip θ j) * (t - t₀) ^ 2
        ≤ (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hLip
    linarith
  have hd_sum : trueMinOneWay θ ω i j + trueMinOneWay θ ω j i = trueMinRtt θ i j :=
    trueMinOneWay_add_symm θ ω hij
  have hdf_le : trueMinOneWay θ ω i j ≤ trueMinRtt θ i j := by
    linarith [trueMinOneWay_pos θ ω j i]
  have hdb_le : trueMinOneWay θ ω j i ≤ trueMinRtt θ i j := by
    linarith [trueMinOneWay_pos θ ω i j]
  constructor
  · -- Forward leg: `x.replyRecvTime - x.sendTime = (c_j(t₁) - c_i(t₁)) + (c_j(t₂) - c_j(t₁))`.
    rw [hp.hsend, hp.hrepRecv]
    have ht1 : |hp.t₁ - t₀| ≤ Real.exp κ * W := hdt_of_read hp.t₁ (by rwa [← hp.hsend])
    have hlin1 := (abs_le.mp (hlin hp.t₁ ht1)).1
    have hmono : Real.exp (-κ) * trueMinOneWay θ ω i j
        ≤ PathSample.hostReading θ ω j hp.t₂ - PathSample.hostReading θ ω j hp.t₁ := by
      have hle : hp.t₁ ≤ hp.t₂ := by linarith [hp.hfwd_ge, trueMinOneWay_pos θ ω i j]
      have hca := (clockAdvance_sub_bounds hcj hbj hle).1
      have hdiff : PathSample.hostReading θ ω j hp.t₂ - PathSample.hostReading θ ω j hp.t₁
          = clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₂
            - clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₁ := by
        unfold PathSample.hostReading; ring
      rw [hdiff]
      have h2 : Real.exp (-κ) * trueMinOneWay θ ω i j ≤ Real.exp (-κ) * (hp.t₂ - hp.t₁) :=
        mul_le_mul_of_nonneg_left (by linarith [hp.hfwd_ge]) (Real.exp_pos _).le
      linarith
    have hslack : (1 - Real.exp (-κ)) * trueMinOneWay θ ω i j
        ≤ (Real.exp κ - 1) * trueMinRtt θ i j :=
      mul_le_mul hexp_sym hdf_le (trueMinOneWay_pos θ ω i j).le
        (by linarith [Real.add_one_le_exp κ, maxClockLogRate_pos])
    dsimp only [ε_w, probeWanderErr]
    linarith
  · -- Backward leg: `x.recvTime - x.replySendTime = (c_i(t₄) - c_j(t₄)) + (c_j(t₄) - c_j(t₃))`.
    rw [hp.hrecv, hp.hrepSend]
    have ht4 : |hp.t₄ - t₀| ≤ Real.exp κ * W := hdt_of_read hp.t₄ (by rwa [← hp.hrecv])
    have hlin4 := (abs_le.mp (hlin hp.t₄ ht4)).2
    have hmono : Real.exp (-κ) * trueMinOneWay θ ω j i
        ≤ PathSample.hostReading θ ω j hp.t₄ - PathSample.hostReading θ ω j hp.t₃ := by
      have hle : hp.t₃ ≤ hp.t₄ := by linarith [hp.hbwd_ge, trueMinOneWay_pos θ ω j i]
      have hca := (clockAdvance_sub_bounds hcj hbj hle).1
      have hdiff : PathSample.hostReading θ ω j hp.t₄ - PathSample.hostReading θ ω j hp.t₃
          = clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₄
            - clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₃ := by
        unfold PathSample.hostReading; ring
      rw [hdiff]
      have h2 : Real.exp (-κ) * trueMinOneWay θ ω j i ≤ Real.exp (-κ) * (hp.t₄ - hp.t₃) :=
        mul_le_mul_of_nonneg_left (by linarith [hp.hbwd_ge]) (Real.exp_pos _).le
      linarith
    have hslack : (1 - Real.exp (-κ)) * trueMinOneWay θ ω j i
        ≤ (Real.exp κ - 1) * trueMinRtt θ i j :=
      mul_le_mul hexp_sym hdb_le (trueMinOneWay_pos θ ω j i).le
        (by linarith [Real.add_one_le_exp κ, maxClockLogRate_pos])
    dsimp only [ε_w, probeWanderErr]
    linarith

/-- Upper-bound verification for a quiet physical forward or backward leg on `UnifiedWorld`:
if `t₂ - t₁ ≤ trueMinOneWay i j + j_fwd` (respectively `t₄ - t₃ ≤ trueMinOneWay j i + j_bwd`),
then the probe satisfies the exact quietness hypothesis of `driftCompOneWayEst_error` with
`ε_j = Real.exp maxClockLogRate * j + probeWanderErr θ i j W`! -/
theorem physicalProbe_quiet_fwd [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) {i j : H} (hij : i ≠ j) {t₀ W j_fwd : ℝ}
    {x : EdgeObs ℝ} (hp : PhysicalProbe θ ω i j x)
    (hwin1 : |x.sendTime - PathSample.hostReading θ ω i t₀| ≤ W)
    (hq : hp.t₂ - hp.t₁ ≤ trueMinOneWay θ ω i j + j_fwd) :
    let now := PathSample.hostReading θ ω i t₀
    let off₀ := PathSample.hostReading θ ω j t₀ - now
    let δ := PathSample.hostLogRateAt θ ω j t₀ - PathSample.hostLogRateAt θ ω i t₀
    x.replyRecvTime - x.sendTime
      ≤ off₀ + δ * (x.sendTime - now) + trueMinOneWay θ ω i j
        + (Real.exp maxClockLogRate * j_fwd + probeWanderErr θ i j W) := by
  intro now off₀ δ
  set κ := maxClockLogRate
  have hκ4 : κ ≤ 1 / 4 := by unfold κ maxClockLogRate; norm_num
  have hci := PathSample.continuous_hostLogRateAt θ ω hreg i
  have hcj := PathSample.continuous_hostLogRateAt θ ω hreg j
  have hbi := PathSample.abs_hostLogRateAt_le θ ω i
  have hbj := PathSample.abs_hostLogRateAt_le θ ω j
  have ht1 : |hp.t₁ - t₀| ≤ Real.exp κ * W := by
    have ht : |clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₁
        - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀| ≤ W := by
      have heq : x.sendTime - now = clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₁
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀ := by
        rw [hp.hsend]; dsimp only [now]; unfold PathSample.hostReading; ring
      rwa [← heq]
    have hlo : Real.exp (-κ) * |hp.t₁ - t₀|
        ≤ |clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₁
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀| := by
      rcases le_total t₀ hp.t₁ with hle | hle
      · have h1 := (clockAdvance_sub_bounds hci hbi hle).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
      · have h1 := (clockAdvance_sub_bounds hci hbi hle).1
        rw [abs_sub_comm hp.t₁ t₀, abs_sub_comm (clockAdvance _ hp.t₁) (clockAdvance _ t₀),
          abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
    have hinv : Real.exp κ * (Real.exp (-κ) * |hp.t₁ - t₀|) = |hp.t₁ - t₀| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc |hp.t₁ - t₀| = Real.exp κ * (Real.exp (-κ) * |hp.t₁ - t₀|) := hinv.symm
      _ ≤ Real.exp κ * W := mul_le_mul_of_nonneg_left (hlo.trans ht) (Real.exp_pos _).le
  have hlin1 : PathSample.hostReading θ ω j hp.t₁ - PathSample.hostReading θ ω i hp.t₁
      ≤ off₀ + δ * (PathSample.hostReading θ ω i hp.t₁ - now)
        + Real.exp κ * (2 * maxRelSkew ^ 2 * (Real.exp κ * W)
            + (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2) := by
    have hrew : (PathSample.hostReading θ ω j hp.t₁ - PathSample.hostReading θ ω i hp.t₁)
          - (off₀ + δ * (PathSample.hostReading θ ω i hp.t₁ - now))
        = (clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₁
            - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
          - (1 + δ) * (clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₁
            - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀) := by
      dsimp only [off₀, now]; unfold PathSample.hostReading; ring
    have h1 := clockAdvance_rel_linearization hκ4
      (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j) hci hcj hbi hbj
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg i t₀ u)
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg j t₀ u) hp.t₁
    have h2k : 2 * κ = maxRelSkew := by unfold κ maxClockLogRate maxRelSkew; norm_num
    rw [h2k] at h1
    have hsq : (hp.t₁ - t₀) ^ 2 ≤ (Real.exp κ * W) ^ 2 := by
      rw [← sq_abs (hp.t₁ - t₀)]; exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
    have hLip : 0 ≤ hostWanderLip θ i + hostWanderLip θ j :=
      add_nonneg (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j)
    have hbd : |(clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₁
          - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
        - (1 + δ) * (clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₁
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀)|
        ≤ Real.exp κ * (2 * maxRelSkew ^ 2 * (Real.exp κ * W)
            + (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have ha : 2 * maxRelSkew ^ 2 * |hp.t₁ - t₀| ≤ 2 * maxRelSkew ^ 2 * (Real.exp κ * W) :=
        mul_le_mul_of_nonneg_left ht1 (by positivity)
      have hb : (hostWanderLip θ i + hostWanderLip θ j) * (hp.t₁ - t₀) ^ 2
          ≤ (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hLip
      linarith
    linarith [(abs_le.mp hbd).2, hrew]
  have hhi : PathSample.hostReading θ ω j hp.t₂ - PathSample.hostReading θ ω j hp.t₁
      ≤ Real.exp κ * (trueMinOneWay θ ω i j + j_fwd) := by
    have hle : hp.t₁ ≤ hp.t₂ := by linarith [hp.hfwd_ge, trueMinOneWay_pos θ ω i j]
    have hca := (clockAdvance_sub_bounds hcj hbj hle).2
    have hdiff : PathSample.hostReading θ ω j hp.t₂ - PathSample.hostReading θ ω j hp.t₁
        = clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₂
          - clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₁ := by
      unfold PathSample.hostReading; ring
    rw [hdiff]
    exact hca.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
  have hdf_le : trueMinOneWay θ ω i j ≤ trueMinRtt θ i j := by
    have := trueMinOneWay_add_symm θ ω hij
    linarith [trueMinOneWay_pos θ ω j i]
  have hslack : (Real.exp κ - 1) * trueMinOneWay θ ω i j ≤ (Real.exp κ - 1) * trueMinRtt θ i j :=
    mul_le_mul_of_nonneg_left hdf_le (by linarith [Real.add_one_le_exp κ, maxClockLogRate_pos])
  rw [hp.hsend, hp.hrepRecv]
  unfold probeWanderErr
  linarith

/-- Symmetric quietness bound for the backward leg `j → i` on `UnifiedWorld`. -/
theorem physicalProbe_quiet_bwd [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) {i j : H} (hij : i ≠ j) {t₀ W j_bwd : ℝ}
    {x : EdgeObs ℝ} (hp : PhysicalProbe θ ω i j x)
    (hwin4 : |x.recvTime - PathSample.hostReading θ ω i t₀| ≤ W)
    (hq : hp.t₄ - hp.t₃ ≤ trueMinOneWay θ ω j i + j_bwd) :
    let now := PathSample.hostReading θ ω i t₀
    let off₀ := PathSample.hostReading θ ω j t₀ - now
    let δ := PathSample.hostLogRateAt θ ω j t₀ - PathSample.hostLogRateAt θ ω i t₀
    x.recvTime - x.replySendTime
      ≤ -off₀ - δ * (x.recvTime - now) + trueMinOneWay θ ω j i
        + (Real.exp maxClockLogRate * j_bwd + probeWanderErr θ i j W) := by
  intro now off₀ δ
  set κ := maxClockLogRate
  have hκ4 : κ ≤ 1 / 4 := by unfold κ maxClockLogRate; norm_num
  have hci := PathSample.continuous_hostLogRateAt θ ω hreg i
  have hcj := PathSample.continuous_hostLogRateAt θ ω hreg j
  have hbi := PathSample.abs_hostLogRateAt_le θ ω i
  have hbj := PathSample.abs_hostLogRateAt_le θ ω j
  have ht4 : |hp.t₄ - t₀| ≤ Real.exp κ * W := by
    have ht : |clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₄
        - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀| ≤ W := by
      have heq : x.recvTime - now = clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₄
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀ := by
        rw [hp.hrecv]; dsimp only [now]; unfold PathSample.hostReading; ring
      rwa [← heq]
    have hlo : Real.exp (-κ) * |hp.t₄ - t₀|
        ≤ |clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₄
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀| := by
      rcases le_total t₀ hp.t₄ with hle | hle
      · have h1 := (clockAdvance_sub_bounds hci hbi hle).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
      · have h1 := (clockAdvance_sub_bounds hci hbi hle).1
        rw [abs_sub_comm hp.t₄ t₀, abs_sub_comm (clockAdvance _ hp.t₄) (clockAdvance _ t₀),
          abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
    have hinv : Real.exp κ * (Real.exp (-κ) * |hp.t₄ - t₀|) = |hp.t₄ - t₀| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc |hp.t₄ - t₀| = Real.exp κ * (Real.exp (-κ) * |hp.t₄ - t₀|) := hinv.symm
      _ ≤ Real.exp κ * W := mul_le_mul_of_nonneg_left (hlo.trans ht) (Real.exp_pos _).le
  have hlin4 : PathSample.hostReading θ ω i hp.t₄ - PathSample.hostReading θ ω j hp.t₄
      ≤ -off₀ - δ * (PathSample.hostReading θ ω i hp.t₄ - now)
        + Real.exp κ * (2 * maxRelSkew ^ 2 * (Real.exp κ * W)
            + (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2) := by
    have hrew : (PathSample.hostReading θ ω j hp.t₄ - PathSample.hostReading θ ω i hp.t₄)
          - (off₀ + δ * (PathSample.hostReading θ ω i hp.t₄ - now))
        = (clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₄
            - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
          - (1 + δ) * (clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₄
            - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀) := by
      dsimp only [off₀, now]; unfold PathSample.hostReading; ring
    have h1 := clockAdvance_rel_linearization hκ4
      (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j) hci hcj hbi hbj
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg i t₀ u)
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg j t₀ u) hp.t₄
    have h2k : 2 * κ = maxRelSkew := by unfold κ maxClockLogRate maxRelSkew; norm_num
    rw [h2k] at h1
    have hsq : (hp.t₄ - t₀) ^ 2 ≤ (Real.exp κ * W) ^ 2 := by
      rw [← sq_abs (hp.t₄ - t₀)]; exact pow_le_pow_left₀ (abs_nonneg _) ht4 2
    have hLip : 0 ≤ hostWanderLip θ i + hostWanderLip θ j :=
      add_nonneg (hostWanderLip_nonneg θ i) (hostWanderLip_nonneg θ j)
    have hbd : |(clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₄
          - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
        - (1 + δ) * (clockAdvance (PathSample.hostLogRateAt θ ω i) hp.t₄
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀)|
        ≤ Real.exp κ * (2 * maxRelSkew ^ 2 * (Real.exp κ * W)
            + (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have ha : 2 * maxRelSkew ^ 2 * |hp.t₄ - t₀| ≤ 2 * maxRelSkew ^ 2 * (Real.exp κ * W) :=
        mul_le_mul_of_nonneg_left ht4 (by positivity)
      have hb : (hostWanderLip θ i + hostWanderLip θ j) * (hp.t₄ - t₀) ^ 2
          ≤ (hostWanderLip θ i + hostWanderLip θ j) * (Real.exp κ * W) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hLip
      linarith
    linarith [(abs_le.mp hbd).1, hrew]
  have hhi : PathSample.hostReading θ ω j hp.t₄ - PathSample.hostReading θ ω j hp.t₃
      ≤ Real.exp κ * (trueMinOneWay θ ω j i + j_bwd) := by
    have hle : hp.t₃ ≤ hp.t₄ := by linarith [hp.hbwd_ge, trueMinOneWay_pos θ ω j i]
    have hca := (clockAdvance_sub_bounds hcj hbj hle).2
    have hdiff : PathSample.hostReading θ ω j hp.t₄ - PathSample.hostReading θ ω j hp.t₃
        = clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₄
          - clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₃ := by
      unfold PathSample.hostReading; ring
    rw [hdiff]
    exact hca.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
  have hdb_le : trueMinOneWay θ ω j i ≤ trueMinRtt θ i j := by
    have := trueMinOneWay_add_symm θ ω hij
    linarith [trueMinOneWay_pos θ ω i j]
  have hslack : (Real.exp κ - 1) * trueMinOneWay θ ω j i ≤ (Real.exp κ - 1) * trueMinRtt θ i j :=
    mul_le_mul_of_nonneg_left hdb_le (by linarith [Real.add_one_le_exp κ, maxClockLogRate_pos])
  rw [hp.hrecv, hp.hrepSend]
  unfold probeWanderErr
  linarith

/-- **Physical `UnifiedWorld` edge-estimator closure (`unifiedWorld_driftCompOneWayEst_error`):**
for any recent window of physical probes on distinct hosts `i ≠ j` containing quiet probes
(excess delay `≤ j_q`) in the first and last quarters of `[now - W, now]`,
`driftCompOneWayEst` recovers:
1. relative clock slope `|e.slope - δ| ≤ 1/20000 + 4 * (exp κ * j_q + 2 * ε_w) / W`,
2. unbiased offset (up to irreducible propagation + NIC asymmetry `(d_f0 - d_b0)/2`) within
   `W / 20000 + 5 * (exp κ * j_q + 2 * ε_w)`,
3. non-collapsing positive RTT within `W / 40000 + 2 * (exp κ * j_q + 2 * ε_w)` of the
   `ω`-independent physical minimum `trueMinRtt θ i j`! -/
theorem unifiedWorld_driftCompOneWayEst_error [DecidableEq H]
    (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) {i j : H} (hij : i ≠ j)
    {maxReplyLag rttFloor t₀ tCut W j_q : ℝ} {xs : List (EdgeObs ℝ)}
    (hW : W = PathSample.hostReading θ ω i t₀ - tCut) (hWpos : 0 < W) (hjq : 0 ≤ j_q)
    (hrecent_len : 2 ≤ ((validExchanges maxReplyLag xs).filter
      fun x => decide (tCut ≤ x.sendTime)).length)
    (hrecent_time : ∀ x ∈ (validExchanges maxReplyLag xs).filter
      fun x => decide (tCut ≤ x.sendTime),
      tCut ≤ x.sendTime ∧ x.sendTime ≤ PathSample.hostReading θ ω i t₀
        ∧ tCut ≤ x.recvTime ∧ x.recvTime ≤ PathSample.hostReading θ ω i t₀)
    (hphys : ∀ x ∈ (validExchanges maxReplyLag xs).filter
      fun x => decide (tCut ≤ x.sendTime), Nonempty (PhysicalProbe θ ω i j x))
    (hquietFL : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      ∃ hp : PhysicalProbe θ ω i j x,
        x.sendTime ≤ PathSample.hostReading θ ω i t₀ - 3 * W / 4
          ∧ hp.t₂ - hp.t₁ ≤ trueMinOneWay θ ω i j + j_q)
    (hquietFR : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      ∃ hp : PhysicalProbe θ ω i j x,
        PathSample.hostReading θ ω i t₀ - W / 4 ≤ x.sendTime
          ∧ hp.t₂ - hp.t₁ ≤ trueMinOneWay θ ω i j + j_q)
    (hquietBL : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      ∃ hp : PhysicalProbe θ ω i j x,
        x.recvTime ≤ PathSample.hostReading θ ω i t₀ - 3 * W / 4
          ∧ hp.t₄ - hp.t₃ ≤ trueMinOneWay θ ω j i + j_q)
    (hquietBR : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      ∃ hp : PhysicalProbe θ ω i j x,
        PathSample.hostReading θ ω i t₀ - W / 4 ≤ x.recvTime
          ∧ hp.t₄ - hp.t₃ ≤ trueMinOneWay θ ω j i + j_q) :
    let now := PathSample.hostReading θ ω i t₀
    let off₀ := PathSample.hostReading θ ω j t₀ - now
    let δ := PathSample.hostLogRateAt θ ω j t₀ - PathSample.hostLogRateAt θ ω i t₀
    let ε_w := probeWanderErr θ i j W
    let ε_tot := Real.exp maxClockLogRate * j_q + 2 * ε_w
    ∃ e, driftCompOneWayEst maxReplyLag rttFloor now tCut xs = some e
      ∧ e.refTime = now
      ∧ |e.slope - δ| ≤ 1 / 12000 + 6 * ε_tot / W
      ∧ |e.off - (off₀ + (trueMinOneWay θ ω i j - trueMinOneWay θ ω j i) / 2)|
          ≤ W / 12000 + 7 * ε_tot
      ∧ (rttFloor ≤ trueMinRtt θ i j - W / 20000 - 3 * ε_tot →
          |e.minRtt - trueMinRtt θ i j| ≤ W / 20000 + 3 * ε_tot) := by
  intro now off₀ δ ε_w ε_tot
  have hδ : |δ| ≤ 1 / 1000 := by
    have h := unifiedWorld_hostLogRate_diff_le θ ω i j t₀ t₀
    unfold maxRelSkew at h; exact h
  have hεw0 : 0 ≤ ε_w := probeWanderErr_nonneg θ i j hWpos.le
  have hεj0 : 0 ≤ Real.exp maxClockLogRate * j_q + ε_w := by positivity
  have hwin : ∀ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      |x.sendTime - now| ≤ W ∧ |x.recvTime - now| ≤ W := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hrecent_time x hx
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hlow : ∀ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      off₀ + δ * (x.sendTime - now) + trueMinOneWay θ ω i j - ε_w ≤ x.replyRecvTime - x.sendTime
      ∧ -off₀ - δ * (x.recvTime - now) + trueMinOneWay θ ω j i - ε_w
          ≤ x.recvTime - x.replySendTime := fun x hx => by
    obtain ⟨hp⟩ := hphys x hx
    exact physicalProbe_lower_bounds θ ω hreg hij hp (hwin x hx).1 (hwin x hx).2
  have hres := driftCompOneWayEst_error (maxReplyLag := maxReplyLag) (rttFloor := rttFloor)
    (now := now) (tCut := tCut) (W := W) (off₀ := off₀) (δ := δ)
    (d_f0 := trueMinOneWay θ ω i j) (d_b0 := trueMinOneWay θ ω j i)
    (ε_j := Real.exp maxClockLogRate * j_q + ε_w) (ε_w := ε_w)
    hW hWpos hδ hεj0 hεw0 hrecent_len hrecent_time hlow
    (by
      obtain ⟨x, hx, hp, ht, hq⟩ := hquietFL
      exact ⟨x, hx, ht, physicalProbe_quiet_fwd θ ω hreg hij hp (hwin x hx).1 hq⟩)
    (by
      obtain ⟨x, hx, hp, ht, hq⟩ := hquietFR
      exact ⟨x, hx, ht, physicalProbe_quiet_fwd θ ω hreg hij hp (hwin x hx).1 hq⟩)
    (by
      obtain ⟨x, hx, hp, ht, hq⟩ := hquietBL
      exact ⟨x, hx, ht, physicalProbe_quiet_bwd θ ω hreg hij hp (hwin x hx).2 hq⟩)
    (by
      obtain ⟨x, hx, hp, ht, hq⟩ := hquietBR
      exact ⟨x, hx, ht, physicalProbe_quiet_bwd θ ω hreg hij hp (hwin x hx).2 hq⟩)
  obtain ⟨e, heq, href, hslope, hoff, hrtt⟩ := hres
  have hsum : trueMinOneWay θ ω i j + trueMinOneWay θ ω j i = trueMinRtt θ i j :=
    trueMinOneWay_add_symm θ ω hij
  have heps : Real.exp maxClockLogRate * j_q + ε_w + ε_w = ε_tot := by dsimp only [ε_tot]; ring
  rw [heps] at hslope hoff hrtt
  rw [hsum] at hrtt
  exact ⟨e, heq, href, hslope, hoff, hrtt⟩

end EdgeProbeClosure

/-! ## Section 3: Physical `UnifiedWorld` audio-device filter `readAt` closure -/

section DeviceFilterClosure

/-- Device oscillator linearization error over a nominal time span `Δnom ≥ 0` between block `bRef`
and sample/frame `idx` on `UnifiedWorld`. -/
def devLinErr (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R)) (Δnom : ℝ) : ℝ :=
  let dT := Real.exp maxClockLogRate * Δnom
  Real.exp maxClockLogRate
    * (2 * maxRelSkew ^ 2 * dT
      + (devWanderLip θ dep x + hostWanderLip θ (PathSample.devHost dep x)) * dT ^ 2)

theorem devLinErr_nonneg (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R))
    {Δnom : ℝ} (hΔ : 0 ≤ Δnom) : 0 ≤ devLinErr θ dep x Δnom := by
  unfold devLinErr
  have h1 := devWanderLip_nonneg θ dep x
  have h2 := hostWanderLip_nonneg θ (PathSample.devHost dep x)
  positivity

/-- **Universal `DevEst.readAt` physical timestamp error bound (`unifiedWorld_devReadAt_error`):**
given ANY `DevEst ℝ` anchored at `bRef` for device `x` (either capture `none` starting at `0`
or playback `some (dep.device r)` starting at `devStartTime (dep.device r)`), with
origin error `|e.origin - (c_h(t_ref) - bRef * D)| ≤ ε_orig` and slope error
`|e.devSlope - (r_h(t_ref) - r_x(t_ref))| ≤ ε_slope`, its prediction `e.readAt dep.rate D idx`
matches the true host-clock reading `c_h(t_idx)` of sample/frame `idx` within
`ε_orig + ε_slope * |idx / rate - bRef * D| + devLinErr θ dep x |idx / rate - bRef * D|`! -/
theorem unifiedWorld_devReadAt_error (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (tStart : Time)
    (e : DevEst ℝ) (idx : ℕ) {ε_orig ε_slope : ℝ}
    (horig : let D := (dep.devBlockSize x : ℝ) / dep.rate
      let t_ref := PathSample.devTimeOf θ ω dep x tStart ((e.refBlock : ℝ) * D)
      |e.origin - (PathSample.hostReading θ ω (PathSample.devHost dep x) t_ref
          - (e.refBlock : ℝ) * D)| ≤ ε_orig)
    (hslope : let D := (dep.devBlockSize x : ℝ) / dep.rate
      let t_ref := PathSample.devTimeOf θ ω dep x tStart ((e.refBlock : ℝ) * D)
      |e.devSlope - (PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t_ref
          - PathSample.devLogRateAt θ ω dep x t_ref)| ≤ ε_slope) :
    let D := (dep.devBlockSize x : ℝ) / dep.rate
    let t_idx := PathSample.devTimeOf θ ω dep x tStart ((idx : ℝ) / dep.rate)
    let Δnom := |(idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D|
    |e.readAt dep.rate D idx - PathSample.hostReading θ ω (PathSample.devHost dep x) t_idx|
      ≤ ε_orig + ε_slope * Δnom + devLinErr θ dep x Δnom := by
  intro D t_idx Δnom
  set h := PathSample.devHost dep x
  set t_ref := PathSample.devTimeOf θ ω dep x tStart ((e.refBlock : ℝ) * D)
  set δ := PathSample.hostLogRateAt θ ω h t_ref - PathSample.devLogRateAt θ ω dep x t_ref
  set κ := maxClockLogRate
  have hκ4 : κ ≤ 1 / 4 := by unfold κ maxClockLogRate; norm_num
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hch := PathSample.continuous_hostLogRateAt θ ω hreg h
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep x
  have hbh := PathSample.abs_hostLogRateAt_le θ ω h
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep x)) :=
    clockAdvance_surjective hcd
      (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  have hdev_diff : clockAdvance (PathSample.devLogRateAt θ ω dep x) t_idx
        - clockAdvance (PathSample.devLogRateAt θ ω dep x) t_ref
      = (idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D := by
    dsimp only [t_idx, t_ref]
    unfold PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
    ring
  have hdt : |t_idx - t_ref| ≤ Real.exp κ * Δnom := by
    have hlo : Real.exp (-κ) * |t_idx - t_ref|
        ≤ |clockAdvance (PathSample.devLogRateAt θ ω dep x) t_idx
          - clockAdvance (PathSample.devLogRateAt θ ω dep x) t_ref| := by
      rcases le_total t_ref t_idx with hle | hle
      · have h1 := (clockAdvance_sub_bounds hcd hbd hle).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
      · have h1 := (clockAdvance_sub_bounds hcd hbd hle).1
        rw [abs_sub_comm t_idx t_ref, abs_sub_comm (clockAdvance _ t_idx) (clockAdvance _ t_ref),
          abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h1)]
        exact h1
    rw [hdev_diff] at hlo
    have hinv : Real.exp κ * (Real.exp (-κ) * |t_idx - t_ref|) = |t_idx - t_ref| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc |t_idx - t_ref| = Real.exp κ * (Real.exp (-κ) * |t_idx - t_ref|) := hinv.symm
      _ ≤ Real.exp κ * Δnom := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
  have hlin : |(PathSample.hostReading θ ω h t_idx - PathSample.hostReading θ ω h t_ref)
        - (1 + δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
      ≤ devLinErr θ dep x Δnom := by
    have hrew : PathSample.hostReading θ ω h t_idx - PathSample.hostReading θ ω h t_ref
        = clockAdvance (PathSample.hostLogRateAt θ ω h) t_idx
          - clockAdvance (PathSample.hostLogRateAt θ ω h) t_ref := by
      unfold PathSample.hostReading; ring
    rw [hrew, ← hdev_diff]
    have h1 := clockAdvance_rel_linearization hκ4
      (devWanderLip_nonneg θ dep x) (hostWanderLip_nonneg θ h) hcd hch hbd hbh
      (fun u => unifiedWorld_devLogRate_lipschitz θ ω hreg dep x t_ref u)
      (fun u => unifiedWorld_hostLogRate_lipschitz θ ω hreg h t_ref u) t_idx
    have h2k : 2 * κ = maxRelSkew := by unfold κ maxClockLogRate maxRelSkew; norm_num
    rw [h2k] at h1
    have hsq : (t_idx - t_ref) ^ 2 ≤ (Real.exp κ * Δnom) ^ 2 := by
      rw [← sq_abs (t_idx - t_ref)]; exact pow_le_pow_left₀ (abs_nonneg _) hdt 2
    have hLip : 0 ≤ devWanderLip θ dep x + hostWanderLip θ h :=
      add_nonneg (devWanderLip_nonneg θ dep x) (hostWanderLip_nonneg θ h)
    unfold devLinErr
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have ha : 2 * maxRelSkew ^ 2 * |t_idx - t_ref|
        ≤ 2 * maxRelSkew ^ 2 * (Real.exp κ * Δnom) :=
      mul_le_mul_of_nonneg_left hdt (by positivity)
    have hb : (devWanderLip θ dep x + hostWanderLip θ h) * (t_idx - t_ref) ^ 2
        ≤ (devWanderLip θ dep x + hostWanderLip θ h) * (Real.exp κ * Δnom) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hLip
    linarith
  have htele : e.readAt dep.rate D idx - PathSample.hostReading θ ω h t_idx
      = (e.origin - (PathSample.hostReading θ ω h t_ref - (e.refBlock : ℝ) * D))
        + (e.devSlope - δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D)
        - ((PathSample.hostReading θ ω h t_idx - PathSample.hostReading θ ω h t_ref)
            - (1 + δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D)) := by
    unfold DevEst.readAt; ring
  rw [htele]
  have h1 := abs_sub
    ((e.origin - (PathSample.hostReading θ ω h t_ref - (e.refBlock : ℝ) * D))
      + (e.devSlope - δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
    ((PathSample.hostReading θ ω h t_idx - PathSample.hostReading θ ω h t_ref)
      - (1 + δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
  have h2 := abs_add_le
    (e.origin - (PathSample.hostReading θ ω h t_ref - (e.refBlock : ℝ) * D))
    ((e.devSlope - δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
  have h3 : |(e.devSlope - δ) * ((idx : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
      ≤ ε_slope * Δnom := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
  linarith

end DeviceFilterClosure

/-! ## Section 4: Live target-latency drift & combined playout error closure -/

section TargetDriftAndPlayout

/-- Within-regime Lipschitz constant of `PathSample.targetLatencyAt θ` in regime `m : ℤ`:
`2 * base_m / τ_target` (every moment finite under `hyperMeasure`). -/
def targetDriftLip (θ : HyperPaths H R) (m : ℤ) : ℝ :=
  2 * PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (θ (.targetRegimeParam 0 m))
    / PathSample.logNorm (Real.log 180) (3 / 5) (θ .targetModTimeG)

theorem targetDriftLip_pos (θ : HyperPaths H R) (m : ℤ) : 0 < targetDriftLip θ m := by
  unfold targetDriftLip
  exact div_pos (mul_pos two_pos (PathSample.logNorm_pos _ _ _)) (PathSample.logNorm_pos _ _ _)

/-- **Within-regime smooth target-latency drift bound (`unifiedWorld_targetLatency_drift_le`):**
whenever `targetRegime θ t₁ = targetRegime θ t₂`, the live target latency moves by at most
`targetDriftLip θ (targetRegime θ t₁) * |t₂ - t₁|`. -/
theorem unifiedWorld_targetLatency_drift_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) {t₁ t₂ : Time}
    (hsame : PathSample.targetRegime θ t₁ = PathSample.targetRegime θ t₂) :
    |PathSample.targetLatencyAt θ t₂ - PathSample.targetLatencyAt θ t₁|
      ≤ targetDriftLip θ (PathSample.targetRegime θ t₁) * |t₂ - t₁| := by
  unfold PathSample.targetLatencyAt
  rw [← hsame]
  set m := PathSample.targetRegime θ t₁
  set base := PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (θ (.targetRegimeParam 0 m))
  set amp := (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m))
  set τ := PathSample.logNorm (Real.log 180) (3 / 5) (θ .targetModTimeG)
  have hbase_pos : 0 < base := PathSample.logNorm_pos _ _ _
  have hτ_pos : 0 < τ := PathSample.logNorm_pos _ _ _
  have hamp_pos : 0 < amp := mul_pos (by norm_num) (sigmoid_pos _)
  have hamp_lt : amp < 1 / 2 := by
    dsimp only [amp]; linarith [sigmoid_lt_one (θ (.targetRegimeParam 1 m))]
  have hgp_le : ∀ t, |PathSample.targetGP θ t| ≤ 1 := fun t => by
    unfold PathSample.targetGP
    exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
  have hgp_lip : |PathSample.targetGP θ t₂ - PathSample.targetGP θ t₁| ≤ (2 / τ) * |t₂ - t₁| := by
    unfold PathSample.targetGP
    have h := abs_scaledBand_sub_le zero_le_one hτ_pos hreg.targetMod_cont t₁ t₂
    simpa [τ] using h
  have harg_le : ∀ t, amp * PathSample.targetGP θ t ≤ 1 / 2 := fun t => by
    have h1 := (abs_le.mp (hgp_le t)).2
    nlinarith
  -- MVT for `Real.exp` on `(-∞, 1/2]`: `|exp a - exp b| ≤ exp (1/2) * |a - b| ≤ 2 * |a - b|`.
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : 1 - (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ 1 := by
      calc Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ)
          ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hexp_lip : ∀ a b : ℝ, a ≤ 1 / 2 → b ≤ 1 / 2 →
      |Real.exp a - Real.exp b| ≤ 2 * |a - b| := fun a b ha hb => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (s := Set.Iic (1 / 2 : ℝ)) (C := 2)
      (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
        exact (Real.exp_le_exp.mpr hz).trans hexp_half)
      (convex_Iic (1 / 2 : ℝ)) hb ha
    simpa only [Real.norm_eq_abs] using h
  have hrew : base * Real.exp (amp * PathSample.targetGP θ t₂)
        - base * Real.exp (amp * PathSample.targetGP θ t₁)
      = base * (Real.exp (amp * PathSample.targetGP θ t₂)
        - Real.exp (amp * PathSample.targetGP θ t₁)) := by ring
  rw [hrew, abs_mul, abs_of_pos hbase_pos]
  calc base * |Real.exp (amp * PathSample.targetGP θ t₂)
          - Real.exp (amp * PathSample.targetGP θ t₁)|
      ≤ base * (2 * |amp * PathSample.targetGP θ t₂ - amp * PathSample.targetGP θ t₁|) :=
          mul_le_mul_of_nonneg_left (hexp_lip _ _ (harg_le t₂) (harg_le t₁)) hbase_pos.le
    _ = base * (2 * amp * |PathSample.targetGP θ t₂ - PathSample.targetGP θ t₁|) := by
          rw [← mul_sub, abs_mul, abs_of_pos hamp_pos]; ring
    _ ≤ base * (1 * ((2 / τ) * |t₂ - t₁|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hbase_pos.le
          exact mul_le_mul (by linarith) hgp_lip (abs_nonneg _) zero_le_one
    _ = targetDriftLip θ m * |t₂ - t₁| := by unfold targetDriftLip; dsimp only [base, τ]; ring

/-- **Combined end-to-end playout target-latency error from blind estimators on `UnifiedWorld`:**
plugs the capture device filter `e_cap`, speaker device filter `e_spk`, blind Graph-BLUE clock
offset `off`, and within-regime target latency drift directly into
`UnifiedRunState.unifiedAskedTarget_latency_err_le`! -/
theorem unifiedWorld_playout_latency_err_of_est [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) (bRefCap bRefSpk k : ℕ)
    (eCap eSpk : DevEst ℝ) (off exc : ℝ)
    (hbCap : eCap.refBlock = bRefCap) (hbSpk : eSpk.refBlock = bRefSpk)
    {ε_origCap ε_slopeCap ε_origSpk ε_slopeSpk ε_clk : ℝ}
    (horigCap :
      let θ := extractHyper p.1
      let ω := extractDyn p.2
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let t_ref := PathSample.devTimeOf θ ω dep none 0 ((bRefCap : ℝ) * D)
      |eCap.origin - (PathSample.hostReading θ ω dep.sender t_ref - (bRefCap : ℝ) * D)|
        ≤ ε_origCap)
    (hslopeCap :
      let θ := extractHyper p.1
      let ω := extractDyn p.2
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let t_ref := PathSample.devTimeOf θ ω dep none 0 ((bRefCap : ℝ) * D)
      |eCap.devSlope - (PathSample.hostLogRateAt θ ω dep.sender t_ref
          - PathSample.devLogRateAt θ ω dep none t_ref)| ≤ ε_slopeCap)
    (horigSpk :
      let θ := extractHyper p.1
      let ω := extractDyn p.2
      let x := some (dep.device r)
      let D := (dep.devBlockSize x : ℝ) / dep.rate
      let t_ref := PathSample.devTimeOf θ ω dep x (PathSample.devStartTime ω (dep.device r))
        ((bRefSpk : ℝ) * D)
      |eSpk.origin - (PathSample.hostReading θ ω (dep.host r) t_ref - (bRefSpk : ℝ) * D)|
        ≤ ε_origSpk)
    (hslopeSpk :
      let θ := extractHyper p.1
      let ω := extractDyn p.2
      let x := some (dep.device r)
      let D := (dep.devBlockSize x : ℝ) / dep.rate
      let t_ref := PathSample.devTimeOf θ ω dep x (PathSample.devStartTime ω (dep.device r))
        ((bRefSpk : ℝ) * D)
      |eSpk.devSlope - (PathSample.hostLogRateAt θ ω (dep.host r) t_ref
          - PathSample.devLogRateAt θ ω dep x t_ref)| ≤ ε_slopeSpk)
    (hclk :
      let w := unifiedWorld dep p
      let t_out := (w.speaker r).out k
      |off - ((w.clock (dep.host r)).read t_out - (w.clock dep.sender).read t_out)| ≤ ε_clk)
    (ref : ℕ) (n_tgt : ℕ)
    (hsameReg :
      let θ := extractHyper p.1
      let ω := extractDyn p.2
      PathSample.targetRegime θ (PathSample.captureAt θ ω dep ref)
        = PathSample.targetRegime θ (PathSample.captureAt θ ω dep n_tgt))
    (hz_nn :
      let θ := extractHyper p.1
      let ω := extractDyn p.2
      let Dc := (dep.devBlockSize none : ℝ) / dep.rate
      let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let outRead := eSpk.readAt dep.rate Ds k
      let refRead := eCap.readAt dep.rate Dc ref
      let tgtLat := PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
      0 ≤ (ref : ℝ) + (outRead - off - refRead - (tgtLat + exc)) * dep.rate) :
    let θ := extractHyper p.1
    let ω := extractDyn p.2
    let w := unifiedWorld dep p
    let Dc := (dep.devBlockSize none : ℝ) / dep.rate
    let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let outRead := eSpk.readAt dep.rate Ds k
    let refRead := eCap.readAt dep.rate Dc ref
    let tgtLat := PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
    let z := (ref : ℝ) + (outRead - off - refRead - (tgtLat + exc)) * dep.rate
    let t_out := (w.speaker r).out k
    let t_ref := w.source.capture ref
    let t_tgt := w.source.capture n_tgt
    let Δc := |(ref : ℝ) / dep.rate - (bRefCap : ℝ) * Dc|
    let Δs := |(k : ℝ) / dep.rate - (bRefSpk : ℝ) * Ds|
    |(t_out - w.captured z) - (w.target n_tgt + exc)|
      ≤ (ε_origSpk + ε_slopeSpk * Δs + devLinErr θ dep (some (dep.device r)) Δs)
        + ε_clk
        + (ε_origCap + ε_slopeCap * Δc + devLinErr θ dep none Δc)
        + targetDriftLip θ (PathSample.targetRegime θ t_ref) * |t_tgt - t_ref|
        + (Real.exp maxClockLogRate - 1) * |t_out - t_ref|
        + (Real.exp maxClockLogRate - 1) * |z - (ref : ℝ)| / dep.rate := by
  intro θ ω w Dc Ds outRead refRead tgtLat z t_out t_ref t_tgt Δc Δs
  have hreg := extractRegular p.1 p.2
  have hdh_c : PathSample.devHost dep none = dep.sender := rfl
  have hdh_s : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hcap_err : |refRead - (w.clock dep.sender).read t_ref|
      ≤ ε_origCap + ε_slopeCap * Δc + devLinErr θ dep none Δc := by
    have h := unifiedWorld_devReadAt_error θ ω hreg dep none 0 eCap ref
      (by simpa [hbCap, hdh_c, θ, ω] using horigCap)
      (by simpa [hbCap, hdh_c, θ, ω] using hslopeCap)
    simpa [hbCap, hdh_c, θ, ω, refRead, Dc, Δc, t_ref, w, unifiedWorld, Sample.buildWorld,
      PathSample.buildWorld, PathSample.captureAt] using h
  have hspk_err : |outRead - (w.clock (dep.host r)).read t_out|
      ≤ ε_origSpk + ε_slopeSpk * Δs + devLinErr θ dep (some (dep.device r)) Δs := by
    have h := unifiedWorld_devReadAt_error θ ω hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) eSpk k
      (by simpa [hbSpk, hdh_s, θ, ω] using horigSpk)
      (by simpa [hbSpk, hdh_s, θ, ω] using hslopeSpk)
    simpa [hbSpk, hdh_s, θ, ω, outRead, Ds, Δs, t_out, w, unifiedWorld, Sample.buildWorld,
      PathSample.buildWorld, PathSample.outAt] using h
  have htgt_err : |tgtLat - w.target n_tgt|
      ≤ targetDriftLip θ (PathSample.targetRegime θ t_ref) * |t_tgt - t_ref| := by
    have h := unifiedWorld_targetLatency_drift_le θ ω hreg hsameReg
    rw [abs_sub_comm] at h
    simpa [tgtLat, t_ref, t_tgt, w, unifiedWorld, Sample.buildWorld, PathSample.buildWorld] using h
  exact unifiedAskedTarget_latency_err_le dep p (dep.host r) ref t_out refRead outRead off
    tgtLat (w.target n_tgt) exc hz_nn hspk_err hclk hcap_err htgt_err

end TargetDriftAndPlayout

end Unisono.Solutions.Adaptive.Unified
