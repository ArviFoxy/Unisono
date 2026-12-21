-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Mathlib.Probability.Independence.Process.Basic
public import Unisono.Spec.Models.UnifiedWorld
public import Unisono.Spec.Processes.BacklogShift
public import Unisono.Spec.Processes.EpisodeCounts
public import Unisono.Spec.Processes.GaussianShift
public import Unisono.Spec.Processes.MeasurableDelay
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# Exact host-time gauge symmetry and peer-graph Bayes asymmetry lower bound on `UnifiedWorld`

For any finite deployment `dep : Deployment H R` and any host timeline shift `Δ : H → ℝ` fixing
the sender (`Δ dep.sender = 0`), this module establishes:

1. **Exact gauge shift (`gaugeShift`) on `HyperPaths H R × DynPaths H R`:** shifts all
   host/link/device switching, regime-parameter, modulating-GP, clock-wander, redraw-clock,
   and Cox-episode coordinates; shifts pair propagation splits `baseSplit i j` by
   `+(Δ j - Δ i) / baseRtt θ i j`, host clock offsets by `+offsetShift θ ω h (Δ h) / σ_off`,
   and playback-device startup times by `+Δ (dep.host d)`.
2. **Exact world identity and coded solution invariance:** `buildWorld_gaugeShift_eq_shiftHosts`
   and `coded_plays_gaugeShift_eq` for EVERY `CodedSolution H R Msg` (no `CarriesFramesOn`
   restriction: star, peer-to-peer, or arbitrary multi-hop relaying).
3. **Measure-preserving shift + exact Radon–Nikodym change of variables:** shifting all
   non-`(pairSplitG, hostOffsetG, devStartG)` coordinates preserves `unifiedMeasure.map extract`
   (both unconditionally and conditionally given static hyperparameters), while the three
   finite-dimensional Gaussian families obey the exact Logit-Normal + Gaussian Radon–Nikodym
   change-of-variables law.
4. **Graph-Laplacian peer-mesh Bayes asymmetry lower bound on `UnifiedWorld`:** using the exact
   1D Logit-Normal Hellinger–Fisher inequality (`(1/2) ∫ (d/ds √f_ν)^2 ds ≤ 36 / ν^2`, with no
   cutoff decay) together with Le Cam / Cauchy–Schwarz coupling bounds, proves strictly positive
   per-sample and long-run (`leastExpectedCost`) Graph-Laplacian asymmetry lower bounds for
   arbitrary finite `dep : Deployment H R`, both conditionally given static hyperparameters and
   integrated over `unifiedMeasure`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport
open Unisono.Spec.Processes (Cells cellsLaw pausedPath pausedPath_zero pausedPath_monotone pausedPath_rightContinuous backlog handledAt le_handledAt Orientation refOrientation pairOf refOrientation_pairOf valueAfter valueAfter_eq measurable_valueAfter map_shift_of_isGaussianProcess map_shift_of_hasIncrementLaws)
open Unisono.Spec.Streaming (smoothBand smoothBand_shift continuous_tanh fifoMax le_fifoMax fifoMax_add_const backlog_nonneg backlog_shift_sub clockAdvance_sub_bounds clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Logit/sigmoid calculus and symmetric pair/Cox rate helpers -/

/-- Logit inverse of `sigmoid`, mapping `(0, 1)` onto `ℝ`. -/
def logit (s : ℝ) : ℝ := Real.log (s / (1 - s))

theorem sigmoid_logit {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : sigmoid (logit s) = s := by
  unfold sigmoid logit
  have h1s : 0 < 1 - s := sub_pos.mpr h1
  have hpos : 0 < s / (1 - s) := div_pos h0 h1s
  rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  have hne : 1 + (1 - s) / s ≠ 0 := by positivity
  field_simp [h0.ne', h1s.ne', hne]
  ring

theorem logit_sigmoid (x : ℝ) : logit (sigmoid x) = x := by
  unfold logit
  have h1 : 1 - sigmoid x = sigmoid (-x) := by linarith [sigmoid_add_neg x]
  rw [h1]
  unfold sigmoid
  have he : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have he2 : Real.exp (- -x) = (Real.exp (-x))⁻¹ := by rw [neg_neg, Real.exp_neg, inv_inv]
  rw [he2]
  have hrat : (1 + Real.exp (-x))⁻¹ / (1 + (Real.exp (-x))⁻¹)⁻¹ = Real.exp x := by
    rw [div_inv_eq_mul, Real.exp_neg]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hne1 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
    field_simp [hpos.ne', hne1]
    ring
  rw [hrat, Real.log_exp]

theorem logit_symm (s : ℝ) : logit (1 - s) = -logit s := by
  unfold logit
  rw [show 1 - (1 - s) = s by ring, ← Real.log_inv, inv_div]

theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa [zero_add] using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
  have hne : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
  have hinv := h1.inv hne
  have heq : - -Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 = sigmoid x * (1 - sigmoid x) := by
    unfold sigmoid
    have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    field_simp [hne]
    ring
  rw [heq] at hinv
  exact hinv

theorem hasDerivAt_logit {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt logit (1 / (s * (1 - s))) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr h1
  have hdiv : HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - s) ^ 2) s := by
    have hnum : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id s
    have hden : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hq := hnum.div hden h1s.ne'
    have hsim : (1 * (1 - s) - s * -1) / (1 - s) ^ 2 = 1 / (1 - s) ^ 2 := by ring
    rwa [hsim] at hq
  have hlog := hdiv.log (div_pos h0 h1s).ne'
  have hsim : 1 / (1 - s) ^ 2 / (s / (1 - s)) = 1 / (s * (1 - s)) := by
    field_simp [h0.ne', h1s.ne']
  rw [hsim] at hlog
  exact hlog

theorem sigmoid_strictMono : StrictMono sigmoid := by
  intro a b hab
  unfold sigmoid
  exact inv_strictAnti₀ (by linarith [Real.exp_pos (-b)])
    (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])

theorem measurable_logit : Measurable logit :=
  Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

theorem baseRtt_symm [DecidableEq H] (θ : HyperPaths H R) (i j : H) :
    PathSample.baseRtt θ j i = PathSample.baseRtt θ i j := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    rw [dite_eq_right h, dite_eq_right hji]
    dsimp only
    have hz : pairOf j i hji = pairOf i j h := Subtype.ext Sym2.eq_swap
    rw [hz]
    simp only [PathSample.xiPairNet, max_comm]

theorem splitSpread_symm [DecidableEq H] (θ : HyperPaths H R) (i j : H) :
    PathSample.splitSpread θ j i = PathSample.splitSpread θ i j := by
  unfold PathSample.splitSpread
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    rw [dite_eq_right h, dite_eq_right hji]
    dsimp only
    have hz : pairOf j i hji = pairOf i j h := Subtype.ext Sym2.eq_swap
    rw [hz]
    simp only [PathSample.xiPairNet, max_comm]

theorem scaledBand_shift (ν τ : ℝ) (Z : Time → ℝ) (c t : Time) :
    scaledBand ν τ (fun v => Z (v + c / τ)) t = scaledBand ν τ Z (t + c) := by
  unfold scaledBand
  have hfun : (fun u => Z (u / τ + c / τ)) = fun u => (fun x => Z (x / τ)) (u + c) := by
    funext u; rw [← add_div]
  rw [hfun]
  exact smoothBand_shift ν τ (fun x => Z (x / τ)) c t

/-! ### Named Cox intensity functions (definitionally matching `UnifiedWorld`) -/

def hostPauseRate (θ : HyperPaths H R) (h : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.hostPauseWeight θ h m
  let μ := w * PathSample.hostPauseMean₁ θ h m + (1 - w) * PathSample.hostPauseMean₂ θ h m
  (if ph = 0 then w else 1 - w) * PathSample.hostBlockLoad θ h m t 0 / μ

def hostStormRate (θ : HyperPaths H R) (h : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.hostStormWeight θ h m
  let μ := w * PathSample.hostStormMean₁ θ h m + (1 - w) * PathSample.hostStormMean₂ θ h m
  (if ph = 0 then w else 1 - w) * PathSample.hostBlockLoad θ h m t 1 / μ

def linkPauseRate (θ : HyperPaths H R) (i j : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.linkPauseWeight θ i j m
  let μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
  (if ph = 0 then w else 1 - w) * PathSample.linkBlockLoad θ i j m t 0 / μ

def outRateG (θ : HyperPaths H R) (i j : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.outageWeight θ i j m
  let μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
  (if ph = 0 then w else 1 - w) * PathSample.linkBlockLoad θ i j m t 1 / μ

def stormLossLoad (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) : ℝ :=
  (1 / 2) * sigmoid ((-11 / 2 + 2 * PathSample.xiPairNet θ i j
      + (2 / 5) * θ (.linkRegimeParam i j 10 m))
    + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 11 m)) * Real.tanh (PathSample.linkGP θ i j 2 t))

def stormLossMean₁ (θ : HyperPaths H R) (i j : H) (m : ℤ) : ℝ :=
  PathSample.logNorm (Real.log (25 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 12 m))

def stormLossMean₂ (θ : HyperPaths H R) (i j : H) (m : ℤ) : ℝ :=
  PathSample.logNorm (Real.log (60 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 13 m))

def stormLossWeight (θ : HyperPaths H R) (i j : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 + (1 / 2) * θ (.linkRegimeParam i j 14 m))

def stormLossRate (θ : HyperPaths H R) (i j : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := stormLossWeight θ i j m
  let μ := w * stormLossMean₁ θ i j m + (1 - w) * stormLossMean₂ θ i j m
  (if ph = 0 then w else 1 - w) * stormLossLoad θ i j m t / μ

def macHolRate (θ : HyperPaths H R) (i j : H) (m : ℤ) (_ : Time) : ℝ :=
  PathSample.macHolLoad θ i j m / (2 * PathSample.macHolMean θ i j m)

def devBiasRate (dep : Deployment H R) (θ : HyperPaths H R) (x : Option (Fin R)) (m : ℤ)
    (_ : Time) : ℝ :=
  PathSample.devBiasLoad θ dep x m / (2 * PathSample.devBiasMean θ x m)

private theorem continuous_softmaxLoad_fin2 {a : Fin 2 → Time → ℝ}
    (h0 : Continuous (a 0)) (h1 : Continuous (a 1)) (k : Fin 2) :
    Continuous fun t => softmaxLoad (fun j => a j t) k := by
  unfold softmaxLoad
  have hden : Continuous fun t => 1 + ∑ j : Fin 2, Real.exp (a j t) := by
    simp_rw [Fin.sum_univ_two]
    exact continuous_const.add ((Real.continuous_exp.comp h0).add (Real.continuous_exp.comp h1))
  have hnum : Continuous fun t => Real.exp (a k t) := by
    fin_cases k
    · exact Real.continuous_exp.comp h0
    · exact Real.continuous_exp.comp h1
  exact hnum.div hden fun t => (softmaxLoad_denom_pos (fun j => a j t)).ne'

theorem continuous_hostBlockLoad {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (h : H) (m : ℤ) (k : Fin 2) : Continuous (fun t => PathSample.hostBlockLoad θ h m t k) := by
  unfold PathSample.hostBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 (a := fun j t =>
    if j = 0 then
      (-7 + (3 / 2) * PathSample.xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP θ h 0 t)
    else
      (-65 / 10 + 2 * PathSample.xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP θ h 1 t))
    ?_ ?_ k)
  · simp only [↓reduceIte]
    exact continuous_const.add (continuous_const.mul
      (continuous_tanh.comp ((hreg.hostMod_cont h 0).comp (continuous_id.div_const _))))
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact continuous_const.add (continuous_const.mul
      (continuous_tanh.comp ((hreg.hostMod_cont h 1).comp (continuous_id.div_const _))))

theorem continuous_linkBlockLoad {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous (fun t => PathSample.linkBlockLoad θ i j m t k) := by
  unfold PathSample.linkBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 (a := fun l t =>
    if l = 0 then
      (-6 + (7 / 5) * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m))
          * Real.tanh (PathSample.linkGP θ i j 0 t)
    else
      (-7 + 2 * PathSample.xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m))
          * Real.tanh (PathSample.linkGP θ i j 1 t))
    ?_ ?_ k)
  · simp only [↓reduceIte]
    exact continuous_const.add (continuous_const.mul
      (continuous_tanh.comp ((hreg.linkMod_cont i j 0).comp (continuous_id.div_const _))))
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact continuous_const.add (continuous_const.mul
      (continuous_tanh.comp ((hreg.linkMod_cont i j 1).comp (continuous_id.div_const _))))

theorem continuous_stormLossLoad {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (i j : H) (m : ℤ) : Continuous (stormLossLoad θ i j m) := by
  unfold stormLossLoad
  exact continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
    (continuous_const.mul (continuous_tanh.comp
      ((hreg.linkMod_cont i j 2).comp (continuous_id.div_const _))))))

private theorem mixMean_pos {w d₁ d₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) : 0 < w * d₁ + (1 - w) * d₂ := by
  have h1 : 0 < w * d₁ := mul_pos hw0 hd₁
  have h2 : 0 < (1 - w) * d₂ := mul_pos (sub_pos.mpr hw1) hd₂
  linarith

theorem hostPauseRate_props {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (h : H) (ph : Fin 2) (m : ℤ) :
    Continuous (hostPauseRate θ h ph m) ∧ (∀ u, 0 ≤ hostPauseRate θ h ph m u)
      ∧ ∃ M, ∀ u, hostPauseRate θ h ph m u ≤ M := by
  set w := PathSample.hostPauseWeight θ h m
  set μ := w * PathSample.hostPauseMean₁ θ h m + (1 - w) * PathSample.hostPauseMean₂ θ h m
  have hw0 : 0 < w := sigmoid_pos _
  have hw1 : w < 1 := sigmoid_lt_one _
  have hμ : 0 < μ :=
    mixMean_pos hw0 hw1 (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  have hcoef0 : 0 ≤ if ph = 0 then w else 1 - w := by split_ifs <;> linarith
  have hcoef1 : (if ph = 0 then w else 1 - w) ≤ 1 := by split_ifs <;> linarith
  refine ⟨(continuous_const.mul (continuous_hostBlockLoad hreg h m 0)).div_const μ, fun u => ?_,
    1 / μ, fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hcoef0 (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le)) hμ.le
  · refine div_le_div_of_nonneg_right ?_ hμ.le
    have hl : PathSample.hostBlockLoad θ h m u 0 ≤ 1 := by
      unfold PathSample.hostBlockLoad; prior_values; linarith [softmaxLoad_lt_one (i := (0 : Fin 2))
        (fun j => if j = 0 then
          (-7 + 3 / 2 * PathSample.xiOs θ h + 2 / 5 * θ (.hostRegimeParam h 0 m))
            + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP θ h 0 u)
        else
          (-65 / 10 + 2 * PathSample.xiNet θ h + 2 / 5 * θ (.hostRegimeParam h 2 m))
            + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP θ h 1 u))]
    have hl0 : 0 ≤ PathSample.hostBlockLoad θ h m u 0 :=
      mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le
    nlinarith

theorem hostStormRate_props {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (h : H) (ph : Fin 2) (m : ℤ) :
    Continuous (hostStormRate θ h ph m) ∧ (∀ u, 0 ≤ hostStormRate θ h ph m u)
      ∧ ∃ M, ∀ u, hostStormRate θ h ph m u ≤ M := by
  set w := PathSample.hostStormWeight θ h m
  set μ := w * PathSample.hostStormMean₁ θ h m + (1 - w) * PathSample.hostStormMean₂ θ h m
  have hw0 : 0 < w := sigmoid_pos _
  have hw1 : w < 1 := sigmoid_lt_one _
  have hμ : 0 < μ :=
    mixMean_pos hw0 hw1 (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  have hcoef0 : 0 ≤ if ph = 0 then w else 1 - w := by split_ifs <;> linarith
  have hcoef1 : (if ph = 0 then w else 1 - w) ≤ 1 := by split_ifs <;> linarith
  refine ⟨(continuous_const.mul (continuous_hostBlockLoad hreg h m 1)).div_const μ, fun u => ?_,
    1 / μ, fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hcoef0 (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le)) hμ.le
  · refine div_le_div_of_nonneg_right ?_ hμ.le
    have hl : PathSample.hostBlockLoad θ h m u 1 ≤ 1 := by
      unfold PathSample.hostBlockLoad; prior_values; linarith [softmaxLoad_lt_one (i := (1 : Fin 2))
        (fun j => if j = 0 then
          (-7 + 3 / 2 * PathSample.xiOs θ h + 2 / 5 * θ (.hostRegimeParam h 0 m))
            + sigmoid (1 / 2 * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP θ h 0 u)
        else
          (-65 / 10 + 2 * PathSample.xiNet θ h + 2 / 5 * θ (.hostRegimeParam h 2 m))
            + sigmoid (1 / 2 * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP θ h 1 u))]
    have hl0 : 0 ≤ PathSample.hostBlockLoad θ h m u 1 :=
      mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le
    nlinarith

theorem linkPauseRate_props {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (i j : H) (ph : Fin 2) (m : ℤ) :
    Continuous (linkPauseRate θ i j ph m) ∧ (∀ u, 0 ≤ linkPauseRate θ i j ph m u)
      ∧ ∃ M, ∀ u, linkPauseRate θ i j ph m u ≤ M := by
  set w := PathSample.linkPauseWeight θ i j m
  set μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
  have hw0 : 0 < w := sigmoid_pos _
  have hw1 : w < 1 := sigmoid_lt_one _
  have hμ : 0 < μ :=
    mixMean_pos hw0 hw1 (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  have hcoef0 : 0 ≤ if ph = 0 then w else 1 - w := by split_ifs <;> linarith
  have hcoef1 : (if ph = 0 then w else 1 - w) ≤ 1 := by split_ifs <;> linarith
  refine ⟨(continuous_const.mul (continuous_linkBlockLoad hreg i j m 0)).div_const μ, fun u => ?_,
    1 / μ, fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hcoef0 (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le)) hμ.le
  · refine div_le_div_of_nonneg_right ?_ hμ.le
    have hl : PathSample.linkBlockLoad θ i j m u 0 ≤ 1 := by
      unfold PathSample.linkBlockLoad; prior_values; linarith [softmaxLoad_lt_one (i := (0 : Fin 2))
        (fun l => if l = 0 then
          (-6 + 7 / 5 * PathSample.xiPairNet θ i j + 2 / 5 * θ (.linkRegimeParam i j 0 m))
            + sigmoid (1 / 2 * θ (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP θ i j 0 u)
        else
          (-7 + 2 * PathSample.xiPairNet θ i j + 2 / 5 * θ (.linkRegimeParam i j 2 m))
            + sigmoid (1 / 2 * θ (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP θ i j 1 u))]
    have hl0 : 0 ≤ PathSample.linkBlockLoad θ i j m u 0 :=
      mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le
    nlinarith

theorem outageRate_props {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (i j : H) (ph : Fin 2) (m : ℤ) :
    Continuous (outRateG θ i j ph m) ∧ (∀ u, 0 ≤ outRateG θ i j ph m u)
      ∧ ∃ M, ∀ u, outRateG θ i j ph m u ≤ M := by
  set w := PathSample.outageWeight θ i j m
  set μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
  have hw0 : 0 < w := sigmoid_pos _
  have hw1 : w < 1 := sigmoid_lt_one _
  have hμ : 0 < μ :=
    mixMean_pos hw0 hw1 (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  have hcoef0 : 0 ≤ if ph = 0 then w else 1 - w := by split_ifs <;> linarith
  have hcoef1 : (if ph = 0 then w else 1 - w) ≤ 1 := by split_ifs <;> linarith
  refine ⟨(continuous_const.mul (continuous_linkBlockLoad hreg i j m 1)).div_const μ, fun u => ?_,
    1 / μ, fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hcoef0 (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le)) hμ.le
  · refine div_le_div_of_nonneg_right ?_ hμ.le
    have hl : PathSample.linkBlockLoad θ i j m u 1 ≤ 1 := by
      unfold PathSample.linkBlockLoad; prior_values; linarith [softmaxLoad_lt_one (i := (1 : Fin 2))
        (fun l => if l = 0 then
          (-6 + 7 / 5 * PathSample.xiPairNet θ i j + 2 / 5 * θ (.linkRegimeParam i j 0 m))
            + sigmoid (1 / 2 * θ (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP θ i j 0 u)
        else
          (-7 + 2 * PathSample.xiPairNet θ i j + 2 / 5 * θ (.linkRegimeParam i j 2 m))
            + sigmoid (1 / 2 * θ (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP θ i j 1 u))]
    have hl0 : 0 ≤ PathSample.linkBlockLoad θ i j m u 1 :=
      mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (softmaxLoad_pos _ _).le
    nlinarith

theorem stormLossRate_props {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (i j : H) (ph : Fin 2) (m : ℤ) :
    Continuous (stormLossRate θ i j ph m) ∧ (∀ u, 0 ≤ stormLossRate θ i j ph m u)
      ∧ ∃ M, ∀ u, stormLossRate θ i j ph m u ≤ M := by
  set w := stormLossWeight θ i j m
  set μ := w * stormLossMean₁ θ i j m + (1 - w) * stormLossMean₂ θ i j m
  have hw0 : 0 < w := sigmoid_pos _
  have hw1 : w < 1 := sigmoid_lt_one _
  have hμ : 0 < μ :=
    mixMean_pos hw0 hw1 (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
  have hcoef0 : 0 ≤ if ph = 0 then w else 1 - w := by split_ifs <;> linarith
  have hcoef1 : (if ph = 0 then w else 1 - w) ≤ 1 := by split_ifs <;> linarith
  refine ⟨(continuous_const.mul (continuous_stormLossLoad hreg i j m)).div_const μ, fun u => ?_,
    1 / μ, fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hcoef0 (mul_nonneg (by norm_num) (sigmoid_pos _).le)) hμ.le
  · refine div_le_div_of_nonneg_right ?_ hμ.le
    have hl : stormLossLoad θ i j m u ≤ 1 := by
      unfold stormLossLoad; linarith [sigmoid_lt_one ((-11 / 2 + 2 * PathSample.xiPairNet θ i j
        + 2 / 5 * θ (.linkRegimeParam i j 10 m))
        + sigmoid (1 / 2 * θ (.linkRegimeParam i j 11 m))
          * Real.tanh (PathSample.linkGP θ i j 2 u))]
    have hl0 : 0 ≤ stormLossLoad θ i j m u := mul_nonneg (by norm_num) (sigmoid_pos _).le
    nlinarith

/-! ## Section 2: Exact gauge shift on `HyperPaths H R × DynPaths H R` -/

/-- Exact clock-offset shift induced on host `h` by a host timeline shift `Δh`,
depending only on host `h`'s oscillator log-rate (never on `ω (.hostOffsetG h)`). -/
def offsetShift (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (Δh : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(-Δh), Real.exp (PathSample.hostLogRateAt θ ω h u)

theorem offsetShift_zero (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) :
    offsetShift θ ω h 0 = 0 := by
  simp [offsetShift]

/-- Deterministic universal bound on `|offsetShift θ ω h Δh|` (independent of
`ω (.hostOffsetG h)`). -/
theorem offsetShift_abs_le (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (Δh : ℝ) :
    |offsetShift θ ω h Δh| ≤ Real.exp maxClockLogRate * |Δh| := by
  unfold offsetShift
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) (-Δh),
      ‖Real.exp (PathSample.hostLogRateAt θ ω h u)‖ ≤ Real.exp maxClockLogRate := by
    intro u _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (PathSample.abs_hostLogRateAt_le θ ω h u))
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => Real.exp (PathSample.hostLogRateAt θ ω h u)) hbound
  rw [Real.norm_eq_abs, sub_zero, abs_neg] at h1
  exact h1

/-- Integer regime-index shift of host `h` under timeline shift `Δ h`. -/
def hostSwIdx (θ : HyperPaths H R) (Δ : H → ℝ) (h : H) : ℤ :=
  ⌊θ (.swHostCells h) (-(PathSample.hostSwRate θ h * Δ h))⌋

/-- Integer regime-index shift of directed link `(i, j)` under timeline shift `Δ i`. -/
def linkSwIdx (θ : HyperPaths H R) (Δ : H → ℝ) (i j : H) : ℤ :=
  ⌊θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i))⌋

/-- Exact time and regime-index shift of `HyperPaths H R` under per-host shift `Δ`. -/
def shiftHyperPaths (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) : HyperPaths H R
  | .swHostCells h => fun v =>
      let a := -(PathSample.hostSwRate θ h * Δ h)
      θ (.swHostCells h) (v + a) - θ (.swHostCells h) a
  | .swLinkCells i j => fun v =>
      let a := -(PathSample.linkSwRate θ i j * Δ i)
      θ (.swLinkCells i j) (v + a) - θ (.swLinkCells i j) a
  | .hostRegimeParam h idx m => θ (.hostRegimeParam h idx (m + hostSwIdx θ Δ h))
  | .devRegimeParam x idx m =>
      θ (.devRegimeParam x idx (m + hostSwIdx θ Δ (PathSample.devHost dep x)))
  | .linkRegimeParam i j idx m => θ (.linkRegimeParam i j idx (m + linkSwIdx θ Δ i j))
  | .devBiasParam x idx m =>
      θ (.devBiasParam x idx (m + hostSwIdx θ Δ (PathSample.devHost dep x)))
  | .linkMacHolParam i j idx m => θ (.linkMacHolParam i j idx (m + linkSwIdx θ Δ i j))
  | .linkBeaconAmpParam i j m => θ (.linkBeaconAmpParam i j (m + linkSwIdx θ Δ i j))
  | .hostModGP h idx => fun v =>
      let τ := PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx))
      θ (.hostModGP h idx) (v + -(Δ h / τ))
  | .linkModGP i j idx => fun v =>
      let τ := PathSample.logNorm (Real.log 120) (3 / 5) (θ (.linkModTimeG i j idx))
      θ (.linkModGP i j idx) (v + -(Δ i / τ))
  | .devModGP x idx => fun v =>
      let τ := PathSample.logNorm (Real.log 120) (3 / 5) (θ (.devModTimeG x idx))
      θ (.devModGP x idx) (v + -(Δ (PathSample.devHost dep x) / τ))
  | c => θ c

/-- Exact time and index shift of all non-`(pairSplitG, hostOffsetG, devStartG)` coordinates of
`DynPaths H R` under per-host shift `Δ` (leaving `pairSplitG`, `hostOffsetG`, `devStartG` alone). -/
def shiftDynPaths (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) (ω : DynPaths H R) :
    DynPaths H R
  | .hostWanderGP h k => fun v =>
      ω (.hostWanderGP h k) (v + -(Δ h / PathSample.hostWanderTime θ h k))
  | .devWanderGP x k => fun v =>
      ω (.devWanderGP x k) (v + -(Δ (PathSample.devHost dep x) / PathSample.devWanderTime θ x k))
  | .devReportGP x => fun v =>
      let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x))
      ω (.devReportGP x) (v + -(Δ (PathSample.devHost dep x) / repTime))
  | .devQuantU x b =>
      let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
      Int.fract (ω (.devQuantU x b) - Δ (PathSample.devHost dep x) / qStep)
  | .txJitCount h => fun v =>
      let a := cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.txJitRate θ h) (-Δ h)
      ω (.txJitCount h) (v + a) - ω (.txJitCount h) a
  | .txJitExp h n =>
      let a := cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.txJitRate θ h) (-Δ h)
      ω (.txJitExp h (n + ⌊ω (.txJitCount h) a⌋))
  | .rxJitCount h => fun v =>
      let a := cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.rxJitRate θ h) (-Δ h)
      ω (.rxJitCount h) (v + a) - ω (.rxJitCount h) a
  | .rxJitExp h n =>
      let a := cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.rxJitRate θ h) (-Δ h)
      ω (.rxJitExp h (n + ⌊ω (.rxJitCount h) a⌋))
  | .ownJitCount i j => fun v =>
      let a := cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.ownJitRate θ i j) (-Δ i)
      ω (.ownJitCount i j) (v + a) - ω (.ownJitCount i j) a
  | .ownJitExp i j n =>
      let a := cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.ownJitRate θ i j) (-Δ i)
      ω (.ownJitExp i j (n + ⌊ω (.ownJitCount i j) a⌋))
  | .routeJumpCount i j => fun v =>
      let a := cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.routeJumpRate θ i j) (-Δ i)
      ω (.routeJumpCount i j) (v + a) - ω (.routeJumpCount i j) a
  | .routeJumpExp i j n =>
      let a := cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.routeJumpRate θ i j) (-Δ i)
      ω (.routeJumpExp i j (n + ⌊ω (.routeJumpCount i j) a⌋))
  | .hostPauseCells h ph m => fun v =>
      let k := hostSwIdx θ Δ h
      let a := regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (hostPauseRate θ h ph) (m + k) (-Δ h)
      ω (.hostPauseCells h ph (m + k)) (v + a) - ω (.hostPauseCells h ph (m + k)) a
  | .hostStormCells h ph m => fun v =>
      let k := hostSwIdx θ Δ h
      let a := regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (hostStormRate θ h ph) (m + k) (-Δ h)
      ω (.hostStormCells h ph (m + k)) (v + a) - ω (.hostStormCells h ph (m + k)) a
  | .linkPauseCells i j ph m => fun v =>
      let k := linkSwIdx θ Δ i j
      let a := regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (linkPauseRate θ i j ph) (m + k) (-Δ i)
      ω (.linkPauseCells i j ph (m + k)) (v + a) - ω (.linkPauseCells i j ph (m + k)) a
  | .outageCells i j ph m => fun v =>
      let k := linkSwIdx θ Δ i j
      let a := regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outRateG θ i j ph) (m + k) (-Δ i)
      ω (.outageCells i j ph (m + k)) (v + a) - ω (.outageCells i j ph (m + k)) a
  | .stormLossCells i j ph m => fun v =>
      let k := linkSwIdx θ Δ i j
      let a := regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (stormLossRate θ i j ph) (m + k) (-Δ i)
      ω (.stormLossCells i j ph (m + k)) (v + a) - ω (.stormLossCells i j ph (m + k)) a
  | .devBiasCells x ph m => fun v =>
      let h := PathSample.devHost dep x
      let k := hostSwIdx θ Δ h
      let a := regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (devBiasRate dep θ x) (m + k) (-Δ h)
      ω (.devBiasCells x ph (m + k)) (v + a) - ω (.devBiasCells x ph (m + k)) a
  | .macHolCells i j ph m => fun v =>
      let k := linkSwIdx θ Δ i j
      let a := regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (macHolRate θ i j) (m + k) (-Δ i)
      ω (.macHolCells i j ph (m + k)) (v + a) - ω (.macHolCells i j ph (m + k)) a
  | .linkBeaconPhaseU i j =>
      Int.fract (ω (.linkBeaconPhaseU i j) - Δ i / PathSample.beaconPeriod θ i j)
  | c => ω c

/-- Exact gauge shift on `DynPaths H R` combining `shiftDynPaths` with the split, offset, and
device-start transformations. -/
def gaugeShiftDyn [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (θ : HyperPaths H R) (ω : DynPaths H R) : DynPaths H R
  | .pairSplitG z =>
      let i := (refOrientation H z).1.1
      let j := (refOrientation H z).1.2
      let s' := PathSample.baseSplit θ ω i j + (Δ j - Δ i) / PathSample.baseRtt θ i j
      if s' ∈ Set.Ioo (0 : ℝ) 1 then logit s' / PathSample.splitSpread θ i j
      else ω (.pairSplitG z)
  | .hostOffsetG h =>
      ω (.hostOffsetG h) + offsetShift θ ω h (Δ h) / PathSample.hostOffsetScale θ h
  | .devStartG d => ω (.devStartG d) + 4 * Δ (dep.host d)
  | c => shiftDynPaths dep Δ θ ω c

/-- Exact host-time gauge shift on `HyperPaths H R × DynPaths H R`: shifts all time/regime
coordinates via `shiftHyperPaths` and `shiftDynPaths`, shifts `pairSplitG` so
`baseSplit' i j = baseSplit i j + (Δ j - Δ i) / baseRtt θ i j`, shifts `hostOffsetG h` by
`+offsetShift θ ω h (Δ h) / hostOffsetScale θ h`, and shifts `devStartG d` by
`+4 * Δ (dep.host d)`. -/
def gaugeShift [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (p : HyperPaths H R × DynPaths H R) : HyperPaths H R × DynPaths H R :=
  (shiftHyperPaths dep Δ p.1, gaugeShiftDyn dep Δ p.1 p.2)

/-! ## Section 3: Exact world-level identity and coded solution invariance -/

/-- All shifted directional link splits stay strictly inside `(0, 1)`. -/
def GaugeSplitFeasible [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (Δ : H → ℝ) : Prop :=
  ∀ i j : H, PathSample.baseSplit θ ω i j + (Δ j - Δ i) / PathSample.baseRtt θ i j
    ∈ Set.Ioo (0 : ℝ) 1

theorem gaugeSplitFeasible_iff_edges [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (Δ : H → ℝ) :
    GaugeSplitFeasible θ ω Δ ↔
      ∀ z : HostPair H,
        let i := (refOrientation H z).1.1
        let j := (refOrientation H z).1.2
        PathSample.baseSplit θ ω i j + (Δ j - Δ i) / PathSample.baseRtt θ i j
          ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h z; exact h _ _
  · intro hz i j
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, zero_div, add_zero]
      exact ⟨PathSample.baseSplit_pos θ ω i i, PathSample.baseSplit_lt_one θ ω i i⟩
    · have h1 := hz (pairOf i j hij)
      dsimp only at h1
      rcases refOrientation_pairOf i j hij with hp | hp
      · rw [hp] at h1; exact h1
      · rw [hp] at h1
        dsimp only at h1
        have hswap := PathSample.baseSplit_symm_add θ ω i j
        have hsym := baseRtt_symm θ i j
        rw [hsym] at h1
        have heq : PathSample.baseSplit θ ω i j + (Δ j - Δ i) / PathSample.baseRtt θ i j
            = 1 - (PathSample.baseSplit θ ω j i + (Δ i - Δ j) / PathSample.baseRtt θ i j) := by
          linarith [show (Δ j - Δ i) / PathSample.baseRtt θ i j
            = -((Δ i - Δ j) / PathSample.baseRtt θ i j) by ring]
        rw [heq]
        exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

/-- Integer jump-count predicate at `-Δ` for all six Poisson switch/redraw counters (holds a.s.
for every fixed `Δ`). -/
structure GaugeIntCounts (θ : HyperPaths H R) (ω : DynPaths H R) (Δ : H → ℝ) : Prop where
  swHost_int : ∀ h, ∃ k : ℤ, θ (.swHostCells h) (-(PathSample.hostSwRate θ h * Δ h)) = (k : ℝ)
  swLink_int : ∀ i j,
    ∃ k : ℤ, θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) = (k : ℝ)
  txJit_int : ∀ h, ∃ k : ℤ,
    ω (.txJitCount h) (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
      (PathSample.txJitRate θ h) (-Δ h)) = (k : ℝ)
  rxJit_int : ∀ h, ∃ k : ℤ,
    ω (.rxJitCount h) (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
      (PathSample.rxJitRate θ h) (-Δ h)) = (k : ℝ)
  ownJit_int : ∀ i j, ∃ k : ℤ,
    ω (.ownJitCount i j) (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      (PathSample.ownJitRate θ i j) (-Δ i)) = (k : ℝ)
  routeJmp_int : ∀ i j, ∃ k : ℤ,
    ω (.routeJumpCount i j) (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      (PathSample.routeJumpRate θ i j) (-Δ i)) = (k : ℝ)

/-- `gaugeShift` deterministically preserves `PathsRegular` for every shift `Δ`. -/
theorem PathsRegular.gaugeShift [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (Δ : H → ℝ) :
    PathsRegular (Unisono.Spec.UnifiedWorld.gaugeShift dep Δ (θ, ω)).1
      (Unisono.Spec.UnifiedWorld.gaugeShift dep Δ (θ, ω)).2 where
  hostMod_cont h idx := (hreg.hostMod_cont h idx).comp (continuous_id.add continuous_const)
  linkMod_cont i j idx := (hreg.linkMod_cont i j idx).comp (continuous_id.add continuous_const)
  pairMod_cont z := hreg.pairMod_cont z
  devMod_cont x idx := (hreg.devMod_cont x idx).comp (continuous_id.add continuous_const)
  chMod_cont := hreg.chMod_cont
  hostWander_cont h k := (hreg.hostWander_cont h k).comp (continuous_id.add continuous_const)
  devWander_cont x k := (hreg.devWander_cont x k).comp (continuous_id.add continuous_const)
  devReport_cont x := (hreg.devReport_cont x).comp (continuous_id.add continuous_const)
  swHost_zero h := by simp [Unisono.Spec.UnifiedWorld.gaugeShift, shiftHyperPaths]
  swHost_mono h _ _ hab := sub_le_sub_right (hreg.swHost_mono h (by linarith)) _
  swLink_zero i j := by simp [Unisono.Spec.UnifiedWorld.gaugeShift, shiftHyperPaths]
  swLink_mono i j _ _ hab := sub_le_sub_right (hreg.swLink_mono i j (by linarith)) _
  swCh_zero := hreg.swCh_zero
  swCh_mono := hreg.swCh_mono
  swTarget_zero := hreg.swTarget_zero
  swTarget_mono := hreg.swTarget_mono
  txJit_zero h := by simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  txJit_mono h _ _ hab := sub_le_sub_right (hreg.txJit_mono h (by linarith)) _
  rxJit_zero h := by simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  rxJit_mono h _ _ hab := sub_le_sub_right (hreg.rxJit_mono h (by linarith)) _
  ownJit_zero i j := by simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  ownJit_mono i j _ _ hab := sub_le_sub_right (hreg.ownJit_mono i j (by linarith)) _
  routeJmp_zero i j := by simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  routeJmp_mono i j _ _ hab := sub_le_sub_right (hreg.routeJmp_mono i j (by linarith)) _
  hostPause_zero h ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  hostPause_mono h ph m _ _ hab := sub_le_sub_right (hreg.hostPause_mono h ph _ (by linarith)) _
  hostStorm_zero h ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  hostStorm_mono h ph m _ _ hab := sub_le_sub_right (hreg.hostStorm_mono h ph _ (by linarith)) _
  linkPause_zero i j ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  linkPause_mono i j ph m _ _ hab :=
    sub_le_sub_right (hreg.linkPause_mono i j ph _ (by linarith)) _
  outage_zero i j ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  outage_mono i j ph m _ _ hab := sub_le_sub_right (hreg.outage_mono i j ph _ (by linarith)) _
  stormLoss_zero i j ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  stormLoss_mono i j ph m _ _ hab :=
    sub_le_sub_right (hreg.stormLoss_mono i j ph _ (by linarith)) _
  chStorm_zero ph m := hreg.chStorm_zero ph m
  chStorm_mono ph m := hreg.chStorm_mono ph m
  devBias_zero x ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  devBias_mono x ph m _ _ hab :=
    sub_le_sub_right (hreg.devBias_mono x ph _ (by linarith)) _
  macHol_zero i j ph m := by
    simp [Unisono.Spec.UnifiedWorld.gaugeShift, gaugeShiftDyn, shiftDynPaths]
  macHol_mono i j ph m _ _ hab :=
    sub_le_sub_right (hreg.macHol_mono i j ph _ (by linarith)) _

section WorldShift

variable [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
  (θ : HyperPaths H R) (ω : DynPaths H R)

private theorem hostGP_gaugeShift (h : H) (idx : Fin 4) (t : Time) :
    PathSample.hostGP (gaugeShift dep Δ (θ, ω)).1 h idx t
      = PathSample.hostGP θ h idx (t - Δ h) := by
  have ht : (gaugeShift dep Δ (θ, ω)).1 (.hostModTimeG h idx) = θ (.hostModTimeG h idx) := rfl
  unfold PathSample.hostGP
  rw [ht]
  exact congrArg (θ (.hostModGP h idx)) (by prior_values; ring)

private theorem linkGP_gaugeShift (i j : H) (idx : Fin 7) (t : Time) :
    PathSample.linkGP (gaugeShift dep Δ (θ, ω)).1 i j idx t
      = PathSample.linkGP θ i j idx (t - Δ i) := by
  have ht : (gaugeShift dep Δ (θ, ω)).1 (.linkModTimeG i j idx) = θ (.linkModTimeG i j idx) := rfl
  unfold PathSample.linkGP
  rw [ht]
  exact congrArg (θ (.linkModGP i j idx)) (by prior_values; ring)

private theorem devGP_gaugeShift (x : Option (Fin R)) (idx : Fin 3) (t : Time) :
    PathSample.devGP (gaugeShift dep Δ (θ, ω)).1 x idx t
      = PathSample.devGP θ x idx (t - Δ (PathSample.devHost dep x)) := by
  have ht : (gaugeShift dep Δ (θ, ω)).1 (.devModTimeG x idx) = θ (.devModTimeG x idx) := rfl
  unfold PathSample.devGP
  rw [ht]
  exact congrArg (θ (.devModGP x idx)) (by prior_values; ring)

private theorem hostRegime_gaugeShift (hint : GaugeIntCounts θ ω Δ) (h : H) (t : Time) :
    PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h t
      = PathSample.hostRegime θ h (t - Δ h) - hostSwIdx θ Δ h := by
  obtain ⟨k, hk⟩ := hint.swHost_int h
  have hk' : hostSwIdx θ Δ h = k := by unfold hostSwIdx; rw [hk, Int.floor_intCast]
  rw [hk']
  exact regimeIdx_shift hk t

private theorem linkRegime_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j t
      = PathSample.linkRegime θ i j (t - Δ i) - linkSwIdx θ Δ i j := by
  obtain ⟨k, hk⟩ := hint.swLink_int i j
  have hk' : linkSwIdx θ Δ i j = k := by unfold linkSwIdx; rw [hk, Int.floor_intCast]
  rw [hk']
  exact regimeIdx_shift hk t

private theorem baseSplit_gaugeShift (hsplit : GaugeSplitFeasible θ ω Δ) (i j : H) :
    PathSample.baseSplit (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j
      = PathSample.baseSplit θ ω i j + (Δ j - Δ i) / PathSample.baseRtt θ i j := by
  by_cases hij : i = j
  · subst hij; simp [PathSample.baseSplit]
  · set z := pairOf i j hij
    have hz_mem : ∀ u v : H, PathSample.baseSplit θ ω u v
        + (Δ v - Δ u) / PathSample.baseRtt θ u v ∈ Set.Ioo (0 : ℝ) 1 := hsplit
    have hor := refOrientation_pairOf i j hij
    rcases hor with hp | hp
    · conv_lhs => unfold PathSample.baseSplit
      rw [dite_eq_right hij]; dsimp only [z] at hp ⊢
      rw [ite_eq_left hp]
      have hsp_eq : PathSample.splitSpread (gaugeShift dep Δ (θ, ω)).1 i j
          = PathSample.splitSpread θ i j := rfl
      rw [hsp_eq]
      change sigmoid (PathSample.splitSpread θ i j *
        (if PathSample.baseSplit θ ω (refOrientation H z).1.1 (refOrientation H z).1.2
              + (Δ (refOrientation H z).1.2 - Δ (refOrientation H z).1.1)
                / PathSample.baseRtt θ (refOrientation H z).1.1 (refOrientation H z).1.2
              ∈ Set.Ioo (0 : ℝ) 1
         then logit (PathSample.baseSplit θ ω (refOrientation H z).1.1 (refOrientation H z).1.2
              + (Δ (refOrientation H z).1.2 - Δ (refOrientation H z).1.1)
                / PathSample.baseRtt θ (refOrientation H z).1.1 (refOrientation H z).1.2)
            / PathSample.splitSpread θ (refOrientation H z).1.1 (refOrientation H z).1.2
         else ω (.pairSplitG z))) = _
      rw [hp]; dsimp only
      have hmem := hz_mem i j
      rw [ite_eq_left hmem, mul_div_cancel₀ _ (PathSample.splitSpread_pos θ i j).ne',
        sigmoid_logit hmem.1 hmem.2]
    · have hji : j ≠ i := Ne.symm hij
      have hrev : PathSample.baseSplit (gaugeShift dep Δ (θ, ω)).1
            (gaugeShift dep Δ (θ, ω)).2 j i
          = PathSample.baseSplit θ ω j i + (Δ i - Δ j) / PathSample.baseRtt θ j i := by
        conv_lhs => unfold PathSample.baseSplit
        rw [dite_eq_right hji]; dsimp only
        have hz' : pairOf j i hji = z := Subtype.ext Sym2.eq_swap
        rw [hz', ite_eq_left hp]
        change sigmoid (PathSample.splitSpread θ j i *
          (if PathSample.baseSplit θ ω (refOrientation H z).1.1 (refOrientation H z).1.2
                + (Δ (refOrientation H z).1.2 - Δ (refOrientation H z).1.1)
                  / PathSample.baseRtt θ (refOrientation H z).1.1 (refOrientation H z).1.2
                ∈ Set.Ioo (0 : ℝ) 1
           then logit (PathSample.baseSplit θ ω (refOrientation H z).1.1 (refOrientation H z).1.2
                + (Δ (refOrientation H z).1.2 - Δ (refOrientation H z).1.1)
                  / PathSample.baseRtt θ (refOrientation H z).1.1 (refOrientation H z).1.2)
              / PathSample.splitSpread θ (refOrientation H z).1.1 (refOrientation H z).1.2
           else ω (.pairSplitG z))) = _
        rw [hp]; dsimp only
        have hmem := hz_mem j i
        rw [ite_eq_left hmem, mul_div_cancel₀ _ (PathSample.splitSpread_pos θ j i).ne',
          sigmoid_logit hmem.1 hmem.2]
      have hsum1 := PathSample.baseSplit_symm_add (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 i j
      have hsum2 := PathSample.baseSplit_symm_add θ ω i j
      have hsym := baseRtt_symm θ i j
      rw [hrev, hsym] at hsum1
      have hneg : (Δ j - Δ i) / PathSample.baseRtt θ i j
          = -((Δ i - Δ j) / PathSample.baseRtt θ i j) := by ring
      linarith

private theorem rawHostLogRateAt_gaugeShift (h : H) (t : Time) :
    PathSample.rawHostLogRateAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h t
      = PathSample.rawHostLogRateAt θ ω h (t - Δ h) := by
  unfold PathSample.rawHostLogRateAt
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := scaledBand_shift (PathSample.hostWanderAmp θ h k) (PathSample.hostWanderTime θ h k)
    (ω (.hostWanderGP h k)) (-Δ h) t
  rw [neg_div, show t + -Δ h = t - Δ h by ring] at h1
  exact h1

private theorem ownDevLogRateAt_gaugeShift (x : Option (Fin R)) (t : Time) :
    PathSample.ownDevLogRateAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 x t
      = PathSample.ownDevLogRateAt θ ω x (t - Δ (PathSample.devHost dep x)) := by
  unfold PathSample.ownDevLogRateAt
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := scaledBand_shift (PathSample.devWanderAmp θ x k) (PathSample.devWanderTime θ x k)
    (ω (.devWanderGP x k)) (-Δ (PathSample.devHost dep x)) t
  rw [neg_div, show t + -Δ (PathSample.devHost dep x) = t - Δ (PathSample.devHost dep x) by ring]
    at h1
  exact h1

private theorem hostLogRateAt_gaugeShift (h : H) (t : Time) :
    PathSample.hostLogRateAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h t
      = PathSample.hostLogRateAt θ ω h (t - Δ h) :=
  congrArg clampLogRate (rawHostLogRateAt_gaugeShift dep Δ θ ω h t)

private theorem devLogRateAt_gaugeShift (x : Option (Fin R)) (t : Time) :
    PathSample.devLogRateAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x t
      = PathSample.devLogRateAt θ ω dep x (t - Δ (PathSample.devHost dep x)) := by
  unfold PathSample.devLogRateAt
  rw [rawHostLogRateAt_gaugeShift, ownDevLogRateAt_gaugeShift]
  rfl

private theorem hostReading_gaugeShift (hreg : PathsRegular θ ω) (h : H) (t : Time) :
    PathSample.hostReading (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h t
      = PathSample.hostReading θ ω h (t - Δ h) := by
  unfold PathSample.hostReading clockAdvance
  have hcomp : (fun u => Real.exp (PathSample.hostLogRateAt (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 h u))
      = fun u => Real.exp (PathSample.hostLogRateAt θ ω h (u - Δ h)) :=
    funext fun u => congrArg Real.exp (hostLogRateAt_gaugeShift dep Δ θ ω h u)
  rw [hcomp]
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun u => Real.exp (PathSample.hostLogRateAt θ ω h u)) (a := (0 : ℝ)) (b := t) (d := Δ h)
  rw [zero_sub] at hsub
  rw [hsub]
  have hcont : Continuous fun u => Real.exp (PathSample.hostLogRateAt θ ω h u) :=
    Real.continuous_exp.comp (PathSample.continuous_hostLogRateAt θ ω hreg h)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := -Δ h) (c := t - Δ h)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsc : PathSample.hostOffsetScale (gaugeShift dep Δ (θ, ω)).1 h
      = PathSample.hostOffsetScale θ h := rfl
  have hsc_pos : 0 < PathSample.hostOffsetScale θ h := PathSample.logNorm_pos _ _ _
  have hoff : (gaugeShift dep Δ (θ, ω)).2 (.hostOffsetG h)
      = ω (.hostOffsetG h) + offsetShift θ ω h (Δ h) / PathSample.hostOffsetScale θ h := rfl
  rw [hsc, hoff, mul_add, mul_div_cancel₀ _ hsc_pos.ne']
  unfold offsetShift
  linarith

private theorem devTimeOf_gaugeShift (hreg : PathsRegular θ ω) (x : Option (Fin R))
    (t₀ a : ℝ) :
    PathSample.devTimeOf (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x
        (t₀ + Δ (PathSample.devHost dep x)) a
      = PathSample.devTimeOf θ ω dep x t₀ a + Δ (PathSample.devHost dep x) := by
  set p' := gaugeShift dep Δ (θ, ω)
  set h := PathSample.devHost dep x
  set g := PathSample.devLogRateAt θ ω dep x
  set g' := PathSample.devLogRateAt p'.1 p'.2 dep x
  have hreg' : PathsRegular p'.1 p'.2 := hreg.gaugeShift dep Δ
  have hcg : Continuous g := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hcg' : Continuous g' := PathSample.continuous_devLogRateAt p'.1 p'.2 hreg' dep x
  have hsurj : Function.Surjective (clockAdvance g) :=
    clockAdvance_surjective hcg
      (clockAdvance_tendsto_atTop_of_bdd hcg (PathSample.abs_devLogRateAt_le θ ω dep x))
      (clockAdvance_tendsto_atBot_of_bdd hcg (PathSample.abs_devLogRateAt_le θ ω dep x))
  have hsurj' : Function.Surjective (clockAdvance g') :=
    clockAdvance_surjective hcg'
      (clockAdvance_tendsto_atTop_of_bdd hcg' (PathSample.abs_devLogRateAt_le p'.1 p'.2 dep x))
      (clockAdvance_tendsto_atBot_of_bdd hcg' (PathSample.abs_devLogRateAt_le p'.1 p'.2 dep x))
  have hinj' : Function.Injective (clockAdvance g') := (clockAdvance_strictMono hcg').injective
  refine hinj' ?_
  unfold PathSample.devTimeOf
  rw [clockAdvance_clockAdvanceTime hsurj']
  set t := clockAdvanceTime g (clockAdvance g t₀ + a)
  have ht : clockAdvance g t = clockAdvance g t₀ + a := clockAdvance_clockAdvanceTime hsurj _
  have hdiff : clockAdvance g' (t + Δ h) - clockAdvance g' (t₀ + Δ h)
      = clockAdvance g t - clockAdvance g t₀ := by
    unfold clockAdvance
    have hcomp : ∀ u, Real.exp (g' u) = Real.exp (g (u - Δ h)) :=
      fun u => congrArg Real.exp (devLogRateAt_gaugeShift dep Δ θ ω x u)
    have hce : Continuous fun u => Real.exp (g u) := Real.continuous_exp.comp hcg
    have hce' : Continuous fun u => Real.exp (g' u) := Real.continuous_exp.comp hcg'
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := t₀ + Δ h) (c := t + Δ h)
      (hce'.intervalIntegrable _ _) (hce'.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := t₀) (c := t)
      (hce.intervalIntegrable _ _) (hce.intervalIntegrable _ _)
    have hsub := intervalIntegral.integral_comp_sub_right (f := fun u => Real.exp (g u))
      (a := t₀ + Δ h) (b := t + Δ h) (d := Δ h)
    simp only [add_sub_cancel_right] at hsub
    have hmid : ∫ x in t₀ + Δ h..t + Δ h, Real.exp (g' x)
        = ∫ x in t₀..t, Real.exp (g x) := by
      simp_rw [hcomp]; exact hsub
    linarith
  linarith

private theorem captureAt_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0) (n : ℕ) :
    PathSample.captureAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep n
      = PathSample.captureAt θ ω dep n := by
  have h1 := devTimeOf_gaugeShift dep Δ θ ω hreg none 0 ((n : ℝ) / dep.rate)
  have hdh : PathSample.devHost dep none = dep.sender := rfl
  rw [hdh, hΔs, add_zero, add_zero] at h1
  exact h1

private theorem outAt_gaugeShift (hreg : PathsRegular θ ω) (r : Fin R) (k : ℕ) :
    PathSample.outAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep r k
      = PathSample.outAt θ ω dep r k + Δ (dep.host r) := by
  have h1 := devTimeOf_gaugeShift dep Δ θ ω hreg (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) ((k : ℝ) / dep.rate)
  have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  rw [hdh] at h1
  have hst : PathSample.devStartTime (gaugeShift dep Δ (θ, ω)).2 (dep.device r)
      = PathSample.devStartTime ω (dep.device r) + Δ (dep.host r) := by
    unfold PathSample.devStartTime
    change (1 / 4 : ℝ) * (ω (.devStartG (dep.device r)) + 4 * Δ (dep.host (dep.device r))) = _
    rw [dep.device_host r]
    prior_values
    ring
  unfold PathSample.outAt
  rw [hst]
  exact h1

private theorem requestAt_gaugeShift (hreg : PathsRegular θ ω) (r : Fin R) (b : ℕ) :
    PathSample.requestAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep r b
      = PathSample.requestAt θ ω dep r b + Δ (dep.host r) := by
  have h1 := devTimeOf_gaugeShift dep Δ θ ω hreg (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r))
    (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
  have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  rw [hdh] at h1
  have hst : PathSample.devStartTime (gaugeShift dep Δ (θ, ω)).2 (dep.device r)
      = PathSample.devStartTime ω (dep.device r) + Δ (dep.host r) := by
    unfold PathSample.devStartTime
    change (1 / 4 : ℝ) * (ω (.devStartG (dep.device r)) + 4 * Δ (dep.host (dep.device r))) = _
    rw [dep.device_host r]
    prior_values
    ring
  unfold PathSample.requestAt
  rw [hst]
  exact h1

private theorem hostBlockLoad_gaugeShift (h : H) (m : ℤ) (u : Time) (k : Fin 2) :
    PathSample.hostBlockLoad (gaugeShift dep Δ (θ, ω)).1 h m u k
      = PathSample.hostBlockLoad θ h (m + hostSwIdx θ Δ h) (u - Δ h) k := by
  unfold PathSample.hostBlockLoad
  have hgp0 := hostGP_gaugeShift dep Δ θ ω h 0 u
  have hgp1 := hostGP_gaugeShift dep Δ θ ω h 1 u
  rw [hgp0, hgp1]
  rfl

private theorem linkBlockLoad_gaugeShift (i j : H) (m : ℤ) (u : Time) (k : Fin 2) :
    PathSample.linkBlockLoad (gaugeShift dep Δ (θ, ω)).1 i j m u k
      = PathSample.linkBlockLoad θ i j (m + linkSwIdx θ Δ i j) (u - Δ i) k := by
  unfold PathSample.linkBlockLoad
  have hgp0 := linkGP_gaugeShift dep Δ θ ω i j 0 u
  have hgp1 := linkGP_gaugeShift dep Δ θ ω i j 1 u
  rw [hgp0, hgp1]
  rfl

private theorem stormLossLoad_gaugeShift (i j : H) (m : ℤ) (u : Time) :
    stormLossLoad (gaugeShift dep Δ (θ, ω)).1 i j m u
      = stormLossLoad θ i j (m + linkSwIdx θ Δ i j) (u - Δ i) := by
  unfold stormLossLoad
  rw [linkGP_gaugeShift dep Δ θ ω i j 2 u]
  rfl

private theorem hostPaused_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (h : H) (t : Time) :
    PathSample.hostPaused (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h t
      = PathSample.hostPaused θ ω h (t - Δ h) - PathSample.hostPaused θ ω h (-Δ h) := by
  obtain ⟨k₀, hk₀⟩ := hint.swHost_int h
  have hk' : hostSwIdx θ Δ h = k₀ := by unfold hostSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := hostPauseRate θ h 0) (rate₂ := hostPauseRate θ h 1)
    (mean₁ := PathSample.hostPauseMean₁ θ h) (mean₂ := PathSample.hostPauseMean₂ θ h)
    (M₁ := fun m => (hostPauseRate_props hreg h 0 m).2.2.choose)
    (M₂ := fun m => (hostPauseRate_props hreg h 1 m).2.2.choose)
    (fun m => (hostPauseRate_props hreg h 0 m).1)
    (fun m => (hostPauseRate_props hreg h 1 m).1)
    (fun m => (hostPauseRate_props hreg h 0 m).2.1)
    (fun m => (hostPauseRate_props hreg h 1 m).2.1)
    (fun m => (hostPauseRate_props hreg h 0 m).2.2.choose_spec)
    (fun m => (hostPauseRate_props hreg h 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.hostPause_zero h 0 m) (fun m => hreg.hostPause_zero h 1 m)
    (fun m => hreg.hostPause_mono h 0 m) (fun m => hreg.hostPause_mono h 1 m) t
  dsimp only at h1
  have hm1 : PathSample.hostPauseMean₁ (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.hostPauseMean₁ θ h (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hm2 : PathSample.hostPauseMean₂ (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.hostPauseMean₂ θ h (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hw : PathSample.hostPauseWeight (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.hostPauseWeight θ h (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hr1 : hostPauseRate (gaugeShift dep Δ (θ, ω)).1 h 0
      = fun m u => hostPauseRate θ h 0 (m + k₀) (u - Δ h) := by
    funext m u; unfold hostPauseRate
    rw [hw, hm1, hm2, hostBlockLoad_gaugeShift dep Δ θ ω h m u 0, hk']
  have hr2 : hostPauseRate (gaugeShift dep Δ (θ, ω)).1 h 1
      = fun m u => hostPauseRate θ h 1 (m + k₀) (u - Δ h) := by
    funext m u; unfold hostPauseRate
    rw [hw, hm1, hm2, hostBlockLoad_gaugeShift dep Δ θ ω h m u 0, hk']
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.hostPauseCells h 0 m))
      = fun m v => ω (.hostPauseCells h 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostPauseRate θ h 0) (m + k₀) (-Δ h))
        - ω (.hostPauseCells h 0 (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostPauseRate θ h 0) (m + k₀) (-Δ h)) := by
    funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.hostPauseCells h 1 m))
      = fun m v => ω (.hostPauseCells h 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostPauseRate θ h 1) (m + k₀) (-Δ h))
        - ω (.hostPauseCells h 1 (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostPauseRate θ h 1) (m + k₀) (-Δ h)) := by
    funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.hostSwRate θ h)
    (hostPauseRate (gaugeShift dep Δ (θ, ω)).1 h 0)
    (hostPauseRate (gaugeShift dep Δ (θ, ω)).1 h 1)
    (PathSample.hostPauseMean₁ (gaugeShift dep Δ (θ, ω)).1 h)
    (PathSample.hostPauseMean₂ (gaugeShift dep Δ (θ, ω)).1 h) _ _ t = _
  rw [hr1, hr2, hm1, hm2, hp1, hp2]
  exact h1

private theorem mediumStorm_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (h : H) (t : Time) :
    PathSample.mediumStorm (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h t
      = PathSample.mediumStorm θ ω h (t - Δ h) - PathSample.mediumStorm θ ω h (-Δ h) := by
  obtain ⟨k₀, hk₀⟩ := hint.swHost_int h
  have hk' : hostSwIdx θ Δ h = k₀ := by unfold hostSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := hostStormRate θ h 0) (rate₂ := hostStormRate θ h 1)
    (mean₁ := PathSample.hostStormMean₁ θ h) (mean₂ := PathSample.hostStormMean₂ θ h)
    (M₁ := fun m => (hostStormRate_props hreg h 0 m).2.2.choose)
    (M₂ := fun m => (hostStormRate_props hreg h 1 m).2.2.choose)
    (fun m => (hostStormRate_props hreg h 0 m).1)
    (fun m => (hostStormRate_props hreg h 1 m).1)
    (fun m => (hostStormRate_props hreg h 0 m).2.1)
    (fun m => (hostStormRate_props hreg h 1 m).2.1)
    (fun m => (hostStormRate_props hreg h 0 m).2.2.choose_spec)
    (fun m => (hostStormRate_props hreg h 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.hostStorm_zero h 0 m) (fun m => hreg.hostStorm_zero h 1 m)
    (fun m => hreg.hostStorm_mono h 0 m) (fun m => hreg.hostStorm_mono h 1 m) t
  dsimp only at h1
  have hm1 : PathSample.hostStormMean₁ (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.hostStormMean₁ θ h (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hm2 : PathSample.hostStormMean₂ (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.hostStormMean₂ θ h (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hw : PathSample.hostStormWeight (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.hostStormWeight θ h (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hr1 : hostStormRate (gaugeShift dep Δ (θ, ω)).1 h 0
      = fun m u => hostStormRate θ h 0 (m + k₀) (u - Δ h) := by
    funext m u; unfold hostStormRate
    rw [hw, hm1, hm2, hostBlockLoad_gaugeShift dep Δ θ ω h m u 1, hk']
  have hr2 : hostStormRate (gaugeShift dep Δ (θ, ω)).1 h 1
      = fun m u => hostStormRate θ h 1 (m + k₀) (u - Δ h) := by
    funext m u; unfold hostStormRate
    rw [hw, hm1, hm2, hostBlockLoad_gaugeShift dep Δ θ ω h m u 1, hk']
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.hostStormCells h 0 m))
      = fun m v => ω (.hostStormCells h 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostStormRate θ h 0) (m + k₀) (-Δ h))
        - ω (.hostStormCells h 0 (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostStormRate θ h 0) (m + k₀) (-Δ h)) := by
    funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.hostStormCells h 1 m))
      = fun m v => ω (.hostStormCells h 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostStormRate θ h 1) (m + k₀) (-Δ h))
        - ω (.hostStormCells h 1 (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostStormRate θ h 1) (m + k₀) (-Δ h)) := by
    funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.hostSwRate θ h)
    (hostStormRate (gaugeShift dep Δ (θ, ω)).1 h 0)
    (hostStormRate (gaugeShift dep Δ (θ, ω)).1 h 1)
    (PathSample.hostStormMean₁ (gaugeShift dep Δ (θ, ω)).1 h)
    (PathSample.hostStormMean₂ (gaugeShift dep Δ (θ, ω)).1 h) _ _ t = _
  rw [hr1, hr2, hm1, hm2, hp1, hp2]
  exact h1

private theorem linkPaused_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (t : Time) :
    PathSample.linkPaused (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j t
      = PathSample.linkPaused θ ω i j (t - Δ i) - PathSample.linkPaused θ ω i j (-Δ i) := by
  obtain ⟨k₀, hk₀⟩ := hint.swLink_int i j
  have hk' : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := linkPauseRate θ i j 0) (rate₂ := linkPauseRate θ i j 1)
    (mean₁ := PathSample.linkPauseMean₁ θ i j) (mean₂ := PathSample.linkPauseMean₂ θ i j)
    (M₁ := fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose)
    (fun m => (linkPauseRate_props hreg i j 0 m).1)
    (fun m => (linkPauseRate_props hreg i j 1 m).1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m)
    (fun m => hreg.linkPause_mono i j 0 m) (fun m => hreg.linkPause_mono i j 1 m) t
  dsimp only at h1
  have hm1 : PathSample.linkPauseMean₁ (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.linkPauseMean₁ θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hm2 : PathSample.linkPauseMean₂ (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.linkPauseMean₂ θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hw : PathSample.linkPauseWeight (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.linkPauseWeight θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hr1 : linkPauseRate (gaugeShift dep Δ (θ, ω)).1 i j 0
      = fun m u => linkPauseRate θ i j 0 (m + k₀) (u - Δ i) := by
    funext m u; unfold linkPauseRate
    rw [hw, hm1, hm2, linkBlockLoad_gaugeShift dep Δ θ ω i j m u 0, hk']
  have hr2 : linkPauseRate (gaugeShift dep Δ (θ, ω)).1 i j 1
      = fun m u => linkPauseRate θ i j 1 (m + k₀) (u - Δ i) := by
    funext m u; unfold linkPauseRate
    rw [hw, hm1, hm2, linkBlockLoad_gaugeShift dep Δ θ ω i j m u 0, hk']
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.linkPauseCells i j 0 m))
      = fun m v => ω (.linkPauseCells i j 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j 0) (m + k₀) (-Δ i))
        - ω (.linkPauseCells i j 0 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j 0) (m + k₀) (-Δ i)) := by
    funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.linkPauseCells i j 1 m))
      = fun m v => ω (.linkPauseCells i j 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j 1) (m + k₀) (-Δ i))
        - ω (.linkPauseCells i j 1 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j 1) (m + k₀) (-Δ i)) := by
    funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.linkSwRate θ i j)
    (linkPauseRate (gaugeShift dep Δ (θ, ω)).1 i j 0)
    (linkPauseRate (gaugeShift dep Δ (θ, ω)).1 i j 1)
    (PathSample.linkPauseMean₁ (gaugeShift dep Δ (θ, ω)).1 i j)
    (PathSample.linkPauseMean₂ (gaugeShift dep Δ (θ, ω)).1 i j) _ _ t = _
  rw [hr1, hr2, hm1, hm2, hp1, hp2]
  exact h1

private theorem outage_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (t : Time) :
    PathSample.outage (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j t
      = PathSample.outage θ ω i j (t - Δ i) - PathSample.outage θ ω i j (-Δ i) := by
  obtain ⟨k₀, hk₀⟩ := hint.swLink_int i j
  have hk' : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := outRateG θ i j 0) (rate₂ := outRateG θ i j 1)
    (mean₁ := PathSample.outageMean₁ θ i j) (mean₂ := PathSample.outageMean₂ θ i j)
    (M₁ := fun m => (outageRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (outageRate_props hreg i j 1 m).2.2.choose)
    (fun m => (outageRate_props hreg i j 0 m).1)
    (fun m => (outageRate_props hreg i j 1 m).1)
    (fun m => (outageRate_props hreg i j 0 m).2.1)
    (fun m => (outageRate_props hreg i j 1 m).2.1)
    (fun m => (outageRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (outageRate_props hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m)
    (fun m => hreg.outage_mono i j 0 m) (fun m => hreg.outage_mono i j 1 m) t
  dsimp only at h1
  have hm1 : PathSample.outageMean₁ (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.outageMean₁ θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hm2 : PathSample.outageMean₂ (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.outageMean₂ θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hw : PathSample.outageWeight (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.outageWeight θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hr1 : outRateG (gaugeShift dep Δ (θ, ω)).1 i j 0
      = fun m u => outRateG θ i j 0 (m + k₀) (u - Δ i) := by
    funext m u; unfold outRateG
    rw [hw, hm1, hm2, linkBlockLoad_gaugeShift dep Δ θ ω i j m u 1, hk']
  have hr2 : outRateG (gaugeShift dep Δ (θ, ω)).1 i j 1
      = fun m u => outRateG θ i j 1 (m + k₀) (u - Δ i) := by
    funext m u; unfold outRateG
    rw [hw, hm1, hm2, linkBlockLoad_gaugeShift dep Δ θ ω i j m u 1, hk']
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.outageCells i j 0 m))
      = fun m v => ω (.outageCells i j 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j 0) (m + k₀) (-Δ i))
        - ω (.outageCells i j 0 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j 0) (m + k₀) (-Δ i)) := by
    funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.outageCells i j 1 m))
      = fun m v => ω (.outageCells i j 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j 1) (m + k₀) (-Δ i))
        - ω (.outageCells i j 1 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j 1) (m + k₀) (-Δ i)) := by
    funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.linkSwRate θ i j)
    (outRateG (gaugeShift dep Δ (θ, ω)).1 i j 0)
    (outRateG (gaugeShift dep Δ (θ, ω)).1 i j 1)
    (PathSample.outageMean₁ (gaugeShift dep Δ (θ, ω)).1 i j)
    (PathSample.outageMean₂ (gaugeShift dep Δ (θ, ω)).1 i j) _ _ t = _
  rw [hr1, hr2, hm1, hm2, hp1, hp2]
  exact h1

private theorem stormLoss_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (t : Time) :
    PathSample.stormLoss (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j t
      = PathSample.stormLoss θ ω i j (t - Δ i) - PathSample.stormLoss θ ω i j (-Δ i) := by
  obtain ⟨k₀, hk₀⟩ := hint.swLink_int i j
  have hk' : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := stormLossRate θ i j 0) (rate₂ := stormLossRate θ i j 1)
    (mean₁ := stormLossMean₁ θ i j) (mean₂ := stormLossMean₂ θ i j)
    (M₁ := fun m => (stormLossRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (stormLossRate_props hreg i j 1 m).2.2.choose)
    (fun m => (stormLossRate_props hreg i j 0 m).1)
    (fun m => (stormLossRate_props hreg i j 1 m).1)
    (fun m => (stormLossRate_props hreg i j 0 m).2.1)
    (fun m => (stormLossRate_props hreg i j 1 m).2.1)
    (fun m => (stormLossRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (stormLossRate_props hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.stormLoss_zero i j 0 m) (fun m => hreg.stormLoss_zero i j 1 m)
    (fun m => hreg.stormLoss_mono i j 0 m) (fun m => hreg.stormLoss_mono i j 1 m) t
  dsimp only at h1
  have hm1 : stormLossMean₁ (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => stormLossMean₁ θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hm2 : stormLossMean₂ (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => stormLossMean₂ θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hw : stormLossWeight (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => stormLossWeight θ i j (m + k₀) := by
    funext m; rw [← hk']; rfl
  have hr1 : stormLossRate (gaugeShift dep Δ (θ, ω)).1 i j 0
      = fun m u => stormLossRate θ i j 0 (m + k₀) (u - Δ i) := by
    funext m u; unfold stormLossRate
    rw [hw, hm1, hm2, stormLossLoad_gaugeShift dep Δ θ ω i j m u, hk']
  have hr2 : stormLossRate (gaugeShift dep Δ (θ, ω)).1 i j 1
      = fun m u => stormLossRate θ i j 1 (m + k₀) (u - Δ i) := by
    funext m u; unfold stormLossRate
    rw [hw, hm1, hm2, stormLossLoad_gaugeShift dep Δ θ ω i j m u, hk']
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.stormLossCells i j 0 m))
      = fun m v => ω (.stormLossCells i j 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (stormLossRate θ i j 0) (m + k₀) (-Δ i))
        - ω (.stormLossCells i j 0 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (stormLossRate θ i j 0) (m + k₀) (-Δ i)) := by
    funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.stormLossCells i j 1 m))
      = fun m v => ω (.stormLossCells i j 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (stormLossRate θ i j 1) (m + k₀) (-Δ i))
        - ω (.stormLossCells i j 1 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (stormLossRate θ i j 1) (m + k₀) (-Δ i)) := by
    funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.linkSwRate θ i j)
    (stormLossRate (gaugeShift dep Δ (θ, ω)).1 i j 0)
    (stormLossRate (gaugeShift dep Δ (θ, ω)).1 i j 1)
    (stormLossMean₁ (gaugeShift dep Δ (θ, ω)).1 i j)
    (stormLossMean₂ (gaugeShift dep Δ (θ, ω)).1 i j) _ _ t = _
  rw [hr1, hr2, hm1, hm2, hp1, hp2]
  exact h1

private theorem macHolPaused_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (t : Time) :
    PathSample.macHolPaused (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j t
      = PathSample.macHolPaused θ ω i j (t - Δ i) - PathSample.macHolPaused θ ω i j (-Δ i) := by
  obtain ⟨k₀, hk₀⟩ := hint.swLink_int i j
  have hk' : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := macHolRate θ i j) (rate₂ := macHolRate θ i j)
    (mean₁ := PathSample.macHolMean θ i j) (mean₂ := PathSample.macHolMean θ i j)
    (M₁ := fun m => macHolRate θ i j m 0) (M₂ := fun m => macHolRate θ i j m 0)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun m _ => div_nonneg (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
      (mul_pos (by norm_num) (PathSample.logNorm_pos _ _ _)).le)
    (fun m _ => div_nonneg (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
      (mul_pos (by norm_num) (PathSample.logNorm_pos _ _ _)).le)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.macHol_zero i j 0 m) (fun m => hreg.macHol_zero i j 1 m)
    (fun m => hreg.macHol_mono i j 0 m) (fun m => hreg.macHol_mono i j 1 m) t
  dsimp only at h1
  have hm : PathSample.macHolMean (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.macHolMean θ i j (m + k₀) := by funext m; rw [← hk']; rfl
  have hr : macHolRate (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m u => macHolRate θ i j (m + k₀) (u - Δ i) := by funext m u; rw [← hk']; rfl
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.macHolCells i j 0 m))
      = fun m v => ω (.macHolCells i j 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (macHolRate θ i j) (m + k₀) (-Δ i))
        - ω (.macHolCells i j 0 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (macHolRate θ i j) (m + k₀) (-Δ i)) := by funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.macHolCells i j 1 m))
      = fun m v => ω (.macHolCells i j 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (macHolRate θ i j) (m + k₀) (-Δ i))
        - ω (.macHolCells i j 1 (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (macHolRate θ i j) (m + k₀) (-Δ i)) := by funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.linkSwRate θ i j)
    (macHolRate (gaugeShift dep Δ (θ, ω)).1 i j) (macHolRate (gaugeShift dep Δ (θ, ω)).1 i j)
    (PathSample.macHolMean (gaugeShift dep Δ (θ, ω)).1 i j)
    (PathSample.macHolMean (gaugeShift dep Δ (θ, ω)).1 i j) _ _ t = _
  rw [hr, hm, hp1, hp2]
  exact h1

private theorem backlog_macHolPaused_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    backlog (PathSample.macHolPaused (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 i j) (t + Δ i)
      = backlog (PathSample.macHolPaused θ ω i j) t := by
  have hfun : PathSample.macHolPaused (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j
      = fun u => PathSample.macHolPaused θ ω i j (u + -Δ i)
        - PathSample.macHolPaused θ ω i j (-Δ i) := by
    funext u
    rw [macHolPaused_gaugeShift dep Δ θ ω hreg hint i j u, show u + -Δ i = u - Δ i by ring]
  rw [hfun]
  exact backlog_shift_sub (PathSample.macHolPaused θ ω i j) (Δ i) t

private theorem beaconWait_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    PathSample.beaconWait (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j (t + Δ i)
      = PathSample.beaconWait θ ω i j t := by
  unfold PathSample.beaconWait
  dsimp only
  have hper : PathSample.beaconPeriod (gaugeShift dep Δ (θ, ω)).1 i j
      = PathSample.beaconPeriod θ i j := rfl
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j t := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (t + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hamp : PathSample.beaconAmp (gaugeShift dep Δ (θ, ω)).1 i j
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i))
      = PathSample.beaconAmp θ i j (PathSample.linkRegime θ i j t) := by
    unfold PathSample.beaconAmp
    have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j
        = PathSample.xiPairNet θ i j := rfl
    rw [hxi]
    change (9 / 10 : ℝ) * sigmoid (-12 + 4 * PathSample.xiPairNet θ i j
      + (2 / 5) * θ (.linkBeaconAmpParam i j
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j)))
      = _
    rw [hm]
    rfl
  have hph : Int.fract ((t + Δ i) / PathSample.beaconPeriod θ i j
        + (gaugeShift dep Δ (θ, ω)).2 (.linkBeaconPhaseU i j))
      = Int.fract (t / PathSample.beaconPeriod θ i j + ω (.linkBeaconPhaseU i j)) := by
    set T := PathSample.beaconPeriod θ i j
    change Int.fract ((t + Δ i) / T + Int.fract (ω (.linkBeaconPhaseU i j) - Δ i / T))
      = Int.fract (t / T + ω (.linkBeaconPhaseU i j))
    have hrew : (t + Δ i) / T + Int.fract (ω (.linkBeaconPhaseU i j) - Δ i / T)
        = (t / T + ω (.linkBeaconPhaseU i j))
          + ((-⌊ω (.linkBeaconPhaseU i j) - Δ i / T⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]; ring
    rw [hrew, Int.fract_add_intCast]
  rw [hper, hamp, hph]

private theorem devBiasEp_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (x : Option (Fin R)) (t : Time) :
    PathSample.devBiasEp (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x t
      = PathSample.devBiasEp θ ω dep x (t - Δ (PathSample.devHost dep x))
        - PathSample.devBiasEp θ ω dep x (-Δ (PathSample.devHost dep x)) := by
  set h := PathSample.devHost dep x
  obtain ⟨k₀, hk₀⟩ := hint.swHost_int h
  have hk' : hostSwIdx θ Δ h = k₀ := by unfold hostSwIdx; rw [hk₀, Int.floor_intCast]
  have h1 := switchedCox_shift (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le hk₀
    (rate₁ := devBiasRate dep θ x) (rate₂ := devBiasRate dep θ x)
    (mean₁ := PathSample.devBiasMean θ x) (mean₂ := PathSample.devBiasMean θ x)
    (M₁ := fun m => devBiasRate dep θ x m 0) (M₂ := fun m => devBiasRate dep θ x m 0)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun m _ => div_nonneg (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
      (mul_pos (by norm_num) (PathSample.logNorm_pos _ _ _)).le)
    (fun m _ => div_nonneg (mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
      (mul_pos (by norm_num) (PathSample.logNorm_pos _ _ _)).le)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.devBias_zero x 0 m) (fun m => hreg.devBias_zero x 1 m)
    (fun m => hreg.devBias_mono x 0 m) (fun m => hreg.devBias_mono x 1 m) t
  dsimp only at h1
  have hm : PathSample.devBiasMean (gaugeShift dep Δ (θ, ω)).1 x
      = fun m => PathSample.devBiasMean θ x (m + k₀) := by funext m; rw [← hk']; rfl
  have hr : devBiasRate dep (gaugeShift dep Δ (θ, ω)).1 x
      = fun m u => devBiasRate dep θ x (m + k₀) (u - Δ h) := by funext m u; rw [← hk']; rfl
  have hp1 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.devBiasCells x 0 m))
      = fun m v => ω (.devBiasCells x 0 (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (devBiasRate dep θ x) (m + k₀) (-Δ h))
        - ω (.devBiasCells x 0 (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (devBiasRate dep θ x) (m + k₀) (-Δ h)) := by funext m v; rw [← hk']; rfl
  have hp2 : (fun m => (gaugeShift dep Δ (θ, ω)).2 (.devBiasCells x 1 m))
      = fun m v => ω (.devBiasCells x 1 (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (devBiasRate dep θ x) (m + k₀) (-Δ h))
        - ω (.devBiasCells x 1 (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (devBiasRate dep θ x) (m + k₀) (-Δ h)) := by funext m v; rw [← hk']; rfl
  change switchedCox _ (PathSample.hostSwRate θ h)
    (devBiasRate dep (gaugeShift dep Δ (θ, ω)).1 x) (devBiasRate dep (gaugeShift dep Δ (θ, ω)).1 x)
    (PathSample.devBiasMean (gaugeShift dep Δ (θ, ω)).1 x)
    (PathSample.devBiasMean (gaugeShift dep Δ (θ, ω)).1 x) _ _ t = _
  rw [hr, hm, hp1, hp2]
  exact h1

private theorem devBiasStep_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (x : Option (Fin R)) (t : Time) :
    PathSample.devBiasStep (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x
        (t + Δ (PathSample.devHost dep x))
      = PathSample.devBiasStep θ ω dep x t := by
  set h := PathSample.devHost dep x
  have hbl : backlog (PathSample.devBiasEp (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 dep x) (t + Δ h)
      = backlog (PathSample.devBiasEp θ ω dep x) t := by
    have hfun : PathSample.devBiasEp (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x
        = fun u => PathSample.devBiasEp θ ω dep x (u + -Δ h)
          - PathSample.devBiasEp θ ω dep x (-Δ h) := by
      funext u
      rw [devBiasEp_gaugeShift dep Δ θ ω hreg hint x u, show u + -Δ h = u - Δ h by ring]
    rw [hfun]
    exact backlog_shift_sub (PathSample.devBiasEp θ ω dep x) (Δ h) t
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h
      = PathSample.hostRegime θ h t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint h (t + Δ h), add_sub_cancel_right, sub_add_cancel]
  unfold PathSample.devBiasStep
  dsimp only
  rw [hbl]
  change (if 0 < backlog (PathSample.devBiasEp θ ω dep x) t then
      (if 0 ≤ θ (.devBiasParam x 3
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h))
        then (1 : ℝ) else -1)
      * PathSample.logNorm (Real.log (1 / 20)) (1 / 2) (θ (.devBiasParam x 2
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
    else 0) = _
  rw [hm]
  rfl

private theorem backlog_hostPaused_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (h : H) (t : Time) :
    backlog (PathSample.hostPaused (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 h) (t + Δ h)
      = backlog (PathSample.hostPaused θ ω h) t := by
  have hfun : PathSample.hostPaused (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h
      = fun u => PathSample.hostPaused θ ω h (u + -Δ h) - PathSample.hostPaused θ ω h (-Δ h) := by
    funext u; rw [hostPaused_gaugeShift dep Δ θ ω hreg hint h u, show u + -Δ h = u - Δ h by ring]
  rw [hfun]
  exact backlog_shift_sub (PathSample.hostPaused θ ω h) (Δ h) t

private theorem backlog_mediumStorm_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (h : H) (t : Time) :
    backlog (PathSample.mediumStorm (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 h) (t + Δ h)
      = backlog (PathSample.mediumStorm θ ω h) t := by
  have hfun : PathSample.mediumStorm (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h
      = fun u => PathSample.mediumStorm θ ω h (u + -Δ h)
        - PathSample.mediumStorm θ ω h (-Δ h) := by
    funext u; rw [mediumStorm_gaugeShift dep Δ θ ω hreg hint h u, show u + -Δ h = u - Δ h by ring]
  rw [hfun]
  exact backlog_shift_sub (PathSample.mediumStorm θ ω h) (Δ h) t

private theorem backlog_linkPaused_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    backlog (PathSample.linkPaused (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 i j) (t + Δ i)
      = backlog (PathSample.linkPaused θ ω i j) t := by
  have hfun : PathSample.linkPaused (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j
      = fun u => PathSample.linkPaused θ ω i j (u + -Δ i)
        - PathSample.linkPaused θ ω i j (-Δ i) := by
    funext u; rw [linkPaused_gaugeShift dep Δ θ ω hreg hint i j u, show u + -Δ i = u - Δ i by ring]
  rw [hfun]
  exact backlog_shift_sub (PathSample.linkPaused θ ω i j) (Δ i) t

private theorem backlog_outage_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    backlog (PathSample.outage (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 i j) (t + Δ i)
      = backlog (PathSample.outage θ ω i j) t := by
  have hfun : PathSample.outage (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j
      = fun u => PathSample.outage θ ω i j (u + -Δ i) - PathSample.outage θ ω i j (-Δ i) := by
    funext u; rw [outage_gaugeShift dep Δ θ ω hreg hint i j u, show u + -Δ i = u - Δ i by ring]
  rw [hfun]
  exact backlog_shift_sub (PathSample.outage θ ω i j) (Δ i) t

private theorem backlog_stormLoss_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    backlog (PathSample.stormLoss (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 i j) (t + Δ i)
      = backlog (PathSample.stormLoss θ ω i j) t := by
  have hfun : PathSample.stormLoss (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j
      = fun u => PathSample.stormLoss θ ω i j (u + -Δ i)
        - PathSample.stormLoss θ ω i j (-Δ i) := by
    funext u; rw [stormLoss_gaugeShift dep Δ θ ω hreg hint i j u, show u + -Δ i = u - Δ i by ring]
  rw [hfun]
  exact backlog_shift_sub (PathSample.stormLoss θ ω i j) (Δ i) t

private theorem txJitter_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (h : H) (t : Time) :
    PathSample.txJitter (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h (t + Δ h)
      = PathSample.txJitter θ ω h t := by
  obtain ⟨k₀, hk₀⟩ := hint.swHost_int h
  obtain ⟨k₁, hk₁⟩ := hint.txJit_int h
  have hk0' : hostSwIdx θ Δ h = k₀ := by unfold hostSwIdx; rw [hk₀, Int.floor_intCast]
  unfold PathSample.txJitter
  dsimp only
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h
      = PathSample.hostRegime θ h t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint h (t + Δ h), add_sub_cancel_right, sub_add_cancel]
  have hrate : PathSample.txJitRate (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.txJitRate θ h (m + k₀) := by
    funext m; rw [← hk0']; rfl
  have hclk := cumIntensity_shift (hreg.swHost_mono h) (PathSample.logNorm_pos _ _ _).le hk₀
    (PathSample.txJitRate θ h) (t + Δ h)
  rw [add_sub_cancel_right] at hclk
  have hclk' : cumIntensity ((gaugeShift dep Δ (θ, ω)).1 (.swHostCells h))
        (PathSample.hostSwRate (gaugeShift dep Δ (θ, ω)).1 h)
        (PathSample.txJitRate (gaugeShift dep Δ (θ, ω)).1 h) (t + Δ h)
      = cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.txJitRate θ h) t
        - cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.txJitRate θ h) (-Δ h) := by
    rw [hrate]; exact hclk
  have hgp := hostGP_gaugeShift dep Δ θ ω h 2 (t + Δ h)
  rw [add_sub_cancel_right] at hgp
  rw [hgp, hclk']
  have hidx : ⌊(gaugeShift dep Δ (θ, ω)).2 (.txJitCount h)
        (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (PathSample.txJitRate θ h) t
          - cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (PathSample.txJitRate θ h) (-Δ h))⌋
      + ⌊ω (.txJitCount h) (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.txJitRate θ h) (-Δ h))⌋
      = ⌊ω (.txJitCount h) (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.txJitRate θ h) t)⌋ := by
    change ⌊ω (.txJitCount h) (_ + _) - ω (.txJitCount h) _⌋ + _ = _
    rw [sub_add_cancel, hk₁, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]
  have hxi : PathSample.xiNet (gaugeShift dep Δ (θ, ω)).1 h = PathSample.xiNet θ h := rfl
  have h11 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.hostRegimeParam h 11 m)
      = θ (.hostRegimeParam h 11 (m + hostSwIdx θ Δ h)) := fun _ => rfl
  have h12 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.hostRegimeParam h 12 m)
      = θ (.hostRegimeParam h 12 (m + hostSwIdx θ Δ h)) := fun _ => rfl
  have hexp : ∀ n, (gaugeShift dep Δ (θ, ω)).2 (.txJitExp h n)
      = ω (.txJitExp h (n + ⌊ω (.txJitCount h) (cumIntensity (θ (.swHostCells h))
          (PathSample.hostSwRate θ h) (PathSample.txJitRate θ h) (-Δ h))⌋)) := fun _ => rfl
  rw [hxi, h11, h12, hexp, hm, hidx]

private theorem rxJitter_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (h : H) (t : Time) :
    PathSample.rxJitter (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 h (t + Δ h)
      = PathSample.rxJitter θ ω h t := by
  obtain ⟨k₀, hk₀⟩ := hint.swHost_int h
  obtain ⟨k₁, hk₁⟩ := hint.rxJit_int h
  have hk0' : hostSwIdx θ Δ h = k₀ := by unfold hostSwIdx; rw [hk₀, Int.floor_intCast]
  unfold PathSample.rxJitter
  dsimp only
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h
      = PathSample.hostRegime θ h t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint h (t + Δ h), add_sub_cancel_right, sub_add_cancel]
  have hrate : PathSample.rxJitRate (gaugeShift dep Δ (θ, ω)).1 h
      = fun m => PathSample.rxJitRate θ h (m + k₀) := by
    funext m; rw [← hk0']; rfl
  have hclk := cumIntensity_shift (hreg.swHost_mono h) (PathSample.logNorm_pos _ _ _).le hk₀
    (PathSample.rxJitRate θ h) (t + Δ h)
  rw [add_sub_cancel_right] at hclk
  have hclk' : cumIntensity ((gaugeShift dep Δ (θ, ω)).1 (.swHostCells h))
        (PathSample.hostSwRate (gaugeShift dep Δ (θ, ω)).1 h)
        (PathSample.rxJitRate (gaugeShift dep Δ (θ, ω)).1 h) (t + Δ h)
      = cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.rxJitRate θ h) t
        - cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.rxJitRate θ h) (-Δ h) := by
    rw [hrate]; exact hclk
  have hgp := hostGP_gaugeShift dep Δ θ ω h 3 (t + Δ h)
  rw [add_sub_cancel_right] at hgp
  rw [hgp, hclk']
  have hidx : ⌊(gaugeShift dep Δ (θ, ω)).2 (.rxJitCount h)
        (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (PathSample.rxJitRate θ h) t
          - cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (PathSample.rxJitRate θ h) (-Δ h))⌋
      + ⌊ω (.rxJitCount h) (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.rxJitRate θ h) (-Δ h))⌋
      = ⌊ω (.rxJitCount h) (cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.rxJitRate θ h) t)⌋ := by
    change ⌊ω (.rxJitCount h) (_ + _) - ω (.rxJitCount h) _⌋ + _ = _
    rw [sub_add_cancel, hk₁, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]
  have hxi : PathSample.xiNet (gaugeShift dep Δ (θ, ω)).1 h = PathSample.xiNet θ h := rfl
  have h14 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.hostRegimeParam h 14 m)
      = θ (.hostRegimeParam h 14 (m + hostSwIdx θ Δ h)) := fun _ => rfl
  have h15 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.hostRegimeParam h 15 m)
      = θ (.hostRegimeParam h 15 (m + hostSwIdx θ Δ h)) := fun _ => rfl
  have hexp : ∀ n, (gaugeShift dep Δ (θ, ω)).2 (.rxJitExp h n)
      = ω (.rxJitExp h (n + ⌊ω (.rxJitCount h) (cumIntensity (θ (.swHostCells h))
          (PathSample.hostSwRate θ h) (PathSample.rxJitRate θ h) (-Δ h))⌋)) := fun _ => rfl
  rw [hxi, h14, h15, hexp, hm, hidx]

private theorem ownJitter_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (t : Time) :
    PathSample.ownJitter (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j (t + Δ i)
      = PathSample.ownJitter θ ω i j t := by
  obtain ⟨k₀, hk₀⟩ := hint.swLink_int i j
  obtain ⟨k₁, hk₁⟩ := hint.ownJit_int i j
  have hk0' : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀, Int.floor_intCast]
  unfold PathSample.ownJitter
  dsimp only
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j t := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (t + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hrate : PathSample.ownJitRate (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.ownJitRate θ i j (m + k₀) := by
    funext m; rw [← hk0']; rfl
  have hclk := cumIntensity_shift (hreg.swLink_mono i j) (PathSample.logNorm_pos _ _ _).le hk₀
    (PathSample.ownJitRate θ i j) (t + Δ i)
  rw [add_sub_cancel_right] at hclk
  have hclk' : cumIntensity ((gaugeShift dep Δ (θ, ω)).1 (.swLinkCells i j))
        (PathSample.linkSwRate (gaugeShift dep Δ (θ, ω)).1 i j)
        (PathSample.ownJitRate (gaugeShift dep Δ (θ, ω)).1 i j) (t + Δ i)
      = cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.ownJitRate θ i j) t
        - cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.ownJitRate θ i j) (-Δ i) := by
    rw [hrate]; exact hclk
  have hgp := linkGP_gaugeShift dep Δ θ ω i j 4 (t + Δ i)
  rw [add_sub_cancel_right] at hgp
  rw [hgp, hclk']
  have hidx : ⌊(gaugeShift dep Δ (θ, ω)).2 (.ownJitCount i j)
        (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (PathSample.ownJitRate θ i j) t
          - cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (PathSample.ownJitRate θ i j) (-Δ i))⌋
      + ⌊ω (.ownJitCount i j) (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.ownJitRate θ i j) (-Δ i))⌋
      = ⌊ω (.ownJitCount i j) (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.ownJitRate θ i j) t)⌋ := by
    change ⌊ω (.ownJitCount i j) (_ + _) - ω (.ownJitCount i j) _⌋ + _ = _
    rw [sub_add_cancel, hk₁, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  have h20 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.linkRegimeParam i j 20 m)
      = θ (.linkRegimeParam i j 20 (m + linkSwIdx θ Δ i j)) := fun _ => rfl
  have h21 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.linkRegimeParam i j 21 m)
      = θ (.linkRegimeParam i j 21 (m + linkSwIdx θ Δ i j)) := fun _ => rfl
  have hexp : ∀ n, (gaugeShift dep Δ (θ, ω)).2 (.ownJitExp i j n)
      = ω (.ownJitExp i j (n + ⌊ω (.ownJitCount i j) (cumIntensity (θ (.swLinkCells i j))
          (PathSample.linkSwRate θ i j) (PathSample.ownJitRate θ i j) (-Δ i))⌋)) := fun _ => rfl
  rw [hxi, h20, h21, hexp, hm, hidx]

private theorem dynBaseDelay_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (rel ct : Time) :
    PathSample.dynBaseDelay (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        i j (rel + Δ i) ct
      = PathSample.dynBaseDelay θ ω i j rel ct := by
  obtain ⟨k₀, hk₀⟩ := hint.swLink_int i j
  obtain ⟨k₁, hk₁⟩ := hint.routeJmp_int i j
  have hk0' : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀, Int.floor_intCast]
  unfold PathSample.dynBaseDelay
  dsimp only
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j rel := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (rel + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hrate : PathSample.routeJumpRate (gaugeShift dep Δ (θ, ω)).1 i j
      = fun m => PathSample.routeJumpRate θ i j (m + k₀) := by
    funext m; rw [← hk0']; rfl
  have hclk := cumIntensity_shift (hreg.swLink_mono i j) (PathSample.logNorm_pos _ _ _).le hk₀
    (PathSample.routeJumpRate θ i j) (rel + Δ i)
  rw [add_sub_cancel_right] at hclk
  have hclk' : cumIntensity ((gaugeShift dep Δ (θ, ω)).1 (.swLinkCells i j))
        (PathSample.linkSwRate (gaugeShift dep Δ (θ, ω)).1 i j)
        (PathSample.routeJumpRate (gaugeShift dep Δ (θ, ω)).1 i j) (rel + Δ i)
      = cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.routeJumpRate θ i j) rel
        - cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.routeJumpRate θ i j) (-Δ i) := by
    rw [hrate]; exact hclk
  have hgp := linkGP_gaugeShift dep Δ θ ω i j 3 (rel + Δ i)
  rw [add_sub_cancel_right] at hgp
  rw [hgp, hclk']
  have hidx : ⌊(gaugeShift dep Δ (θ, ω)).2 (.routeJumpCount i j)
        (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (PathSample.routeJumpRate θ i j) rel
          - cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (PathSample.routeJumpRate θ i j) (-Δ i))⌋
      + ⌊ω (.routeJumpCount i j) (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.routeJumpRate θ i j) (-Δ i))⌋
      = ⌊ω (.routeJumpCount i j) (cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.routeJumpRate θ i j) rel)⌋ := by
    change ⌊ω (.routeJumpCount i j) (_ + _) - ω (.routeJumpCount i j) _⌋ + _ = _
    rw [sub_add_cancel, hk₁, Int.floor_sub_intCast, Int.floor_intCast, sub_add_cancel]
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  have hxip : PathSample.xiPair (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPair θ i j := rfl
  have hpgp : PathSample.pairGP (gaugeShift dep Δ (θ, ω)).1 i j ct = PathSample.pairGP θ i j ct :=
    rfl
  have h15 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.linkRegimeParam i j 15 m)
      = θ (.linkRegimeParam i j 15 (m + linkSwIdx θ Δ i j)) := fun _ => rfl
  have h16 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.linkRegimeParam i j 16 m)
      = θ (.linkRegimeParam i j 16 (m + linkSwIdx θ Δ i j)) := fun _ => rfl
  have h18 : ∀ m, (gaugeShift dep Δ (θ, ω)).1 (.linkRegimeParam i j 18 m)
      = θ (.linkRegimeParam i j 18 (m + linkSwIdx θ Δ i j)) := fun _ => rfl
  have hexp : ∀ n, (gaugeShift dep Δ (θ, ω)).2 (.routeJumpExp i j n)
      = ω (.routeJumpExp i j (n + ⌊ω (.routeJumpCount i j) (cumIntensity (θ (.swLinkCells i j))
          (PathSample.linkSwRate θ i j) (PathSample.routeJumpRate θ i j) (-Δ i))⌋)) := fun _ => rfl
  rw [hxi, hxip, hpgp, h15, h16, h18, hexp, hm, hidx]

private theorem pktJitter_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) (q : ℕ) :
    PathSample.pktJitter (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j (t + Δ i) q
      = PathSample.pktJitter θ ω i j t q := by
  unfold PathSample.pktJitter
  dsimp only
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j t := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (t + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hgp := linkGP_gaugeShift dep Δ θ ω i j 5 (t + Δ i)
  rw [add_sub_cancel_right] at hgp
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  rw [hgp, hxi]
  change PathSample.logNorm _ _ (θ (.linkRegimeParam i j 22
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j)))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * θ (.linkRegimeParam i j 23
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j)))
        * Real.tanh (PathSample.linkGP θ i j 5 t))
      * max 0 (ω (.pktJitExp i j q)) = _
  rw [hm]
  rfl

private theorem macFailProb_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H)
    (rel ct sb chb : Time) :
    PathSample.macFailProb (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) ct sb chb
      = PathSample.macFailProb θ i j rel ct sb chb := by
  unfold PathSample.macFailProb
  dsimp only
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j rel := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (rel + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hgp := linkGP_gaugeShift dep Δ θ ω i j 6 (rel + Δ i)
  rw [add_sub_cancel_right] at hgp
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  have hch : PathSample.chGP (gaugeShift dep Δ (θ, ω)).1 ct = PathSample.chGP θ ct := rfl
  rw [hgp, hxi, hch]
  change (3 / 5) * sigmoid ((-16 / 5 + 2 * PathSample.xiPairNet θ i j
      + (1 / 2) * θ (.linkRegimeParam i j 28
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j)))
      + (1 / 2) * Real.tanh (PathSample.linkGP θ i j 6 rel)
      + (1 / 3) * Real.tanh (PathSample.chGP θ ct) + _) = _
  rw [hm]
  simp +instances only [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, one_mul]

private theorem macRetryDelay_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H)
    (rel ct sb chb : Time) (q : ℕ) :
    PathSample.macRetryDelay (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        i j (rel + Δ i) ct sb chb q
      = PathSample.macRetryDelay θ ω i j rel ct sb chb q := by
  unfold PathSample.macRetryDelay PathSample.macRetrySlot
  rw [macFailProb_gaugeShift dep Δ θ ω hint]
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j rel := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (rel + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  rw [hxi]
  change macRetryBackoff _ (ω (.pktMacU i j q))
      * PathSample.logNorm _ _ (θ (.linkRegimeParam i j 29
          (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j)))
      * max 0 (ω (.pktMacExp i j q)) = _
  rw [hm]

private theorem stormCouplingAt_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i : H) (t : Time) :
    PathSample.stormCouplingAt (gaugeShift dep Δ (θ, ω)).1 i (t + Δ i)
      = PathSample.stormCouplingAt θ i t := by
  unfold PathSample.stormCouplingAt
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 i (t + Δ i) + hostSwIdx θ Δ i
      = PathSample.hostRegime θ i t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint i (t + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hgp := hostGP_gaugeShift dep Δ θ ω i 1 (t + Δ i)
  rw [add_sub_cancel_right] at hgp
  have hxi : PathSample.xiNet (gaugeShift dep Δ (θ, ω)).1 i = PathSample.xiNet θ i := rfl
  rw [hgp, hxi]
  change sigmoid (-5 / 2 + 5 / 2 * PathSample.xiNet θ i + 2 / 5 * θ (.hostRegimeParam i 16
      (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 i (t + Δ i) + hostSwIdx θ Δ i)))
    * Real.exp (1 / 5 * Real.tanh (PathSample.hostGP θ i 1 t)) = _
  rw [hm]
  rfl

private theorem stormJitterFactorAt_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i : H) (t : Time) :
    PathSample.stormJitterFactorAt (gaugeShift dep Δ (θ, ω)).1 i (t + Δ i)
      = PathSample.stormJitterFactorAt θ i t := by
  unfold PathSample.stormJitterFactorAt
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 i (t + Δ i) + hostSwIdx θ Δ i
      = PathSample.hostRegime θ i t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint i (t + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hgp := hostGP_gaugeShift dep Δ θ ω i 1 (t + Δ i)
  rw [add_sub_cancel_right] at hgp
  have hxi : PathSample.xiNet (gaugeShift dep Δ (θ, ω)).1 i = PathSample.xiNet θ i := rfl
  rw [hgp, hxi]
  change PathSample.logNorm _ _ (θ (.hostRegimeParam i 17
      (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 i (t + Δ i) + hostSwIdx θ Δ i)))
    * Real.exp (1 / 5 * Real.tanh (PathSample.hostGP θ i 1 t)) = _
  rw [hm]
  rfl

private theorem channelCouplingAt_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H)
    (rel ct : Time) :
    PathSample.channelCouplingAt (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) ct
      = PathSample.channelCouplingAt θ i j rel ct := by
  unfold PathSample.channelCouplingAt
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j rel := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (rel + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  have hch : PathSample.chGP (gaugeShift dep Δ (θ, ω)).1 ct = PathSample.chGP θ ct := rfl
  rw [hxi, hch]
  change sigmoid (-5 / 2 + 5 / 2 * PathSample.xiPairNet θ i j
      + 2 / 5 * θ (.linkRegimeParam i j 24
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j)))
    * Real.exp (1 / 5 * Real.tanh (PathSample.chGP θ ct)) = _
  rw [hm]
  rfl

private theorem channelJitterFactorAt_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H)
    (rel ct : Time) :
    PathSample.channelJitterFactorAt (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) ct
      = PathSample.channelJitterFactorAt θ i j rel ct := by
  unfold PathSample.channelJitterFactorAt
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j rel := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (rel + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  have hch : PathSample.chGP (gaugeShift dep Δ (θ, ω)).1 ct = PathSample.chGP θ ct := rfl
  rw [hxi, hch]
  change PathSample.logNorm _ _ (θ (.linkRegimeParam i j 25
      (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (rel + Δ i) + linkSwIdx θ Δ i j)))
    * Real.exp (1 / 5 * Real.tanh (PathSample.chGP θ ct)) = _
  rw [hm]
  rfl

private theorem dropProbAt_gaugeShift (hint : GaugeIntCounts θ ω Δ) (i j : H) (t : Time) :
    PathSample.dropProbAt (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i)
      = PathSample.dropProbAt θ i j t := by
  unfold PathSample.dropProbAt
  have hm : PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j
      = PathSample.linkRegime θ i j t := by
    rw [linkRegime_gaugeShift dep Δ θ ω hint i j (t + Δ i), add_sub_cancel_right, sub_add_cancel]
  have hgp := linkGP_gaugeShift dep Δ θ ω i j 6 (t + Δ i)
  rw [add_sub_cancel_right] at hgp
  have hxi : PathSample.xiPairNet (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.xiPairNet θ i j :=
    rfl
  rw [hgp, hxi]
  change sigmoid ((-25 / 2 + 3 * PathSample.xiPairNet θ i j
      + 4 / 5 * θ (.linkRegimeParam i j 26
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j)))
      + sigmoid (1 / 2 * θ (.linkRegimeParam i j 27
        (PathSample.linkRegime (gaugeShift dep Δ (θ, ω)).1 i j (t + Δ i) + linkSwIdx θ Δ i j)))
        * Real.tanh (PathSample.linkGP θ i j 6 t)) = _
  rw [hm]
  rfl

private theorem leaves_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i : H) (s : Time) :
    PathSample.leaves (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i s
      = PathSample.leaves θ ω i (s - Δ i) + Δ i := by
  unfold PathSample.leaves
  have h1 := backlog_hostPaused_gaugeShift dep Δ θ ω hreg hint i (s - Δ i)
  rw [sub_add_cancel] at h1
  rw [h1]; ring

private theorem released_gaugeShift (hreg : PathsRegular θ ω) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (s : Time) :
    PathSample.released (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i j s
      = PathSample.released θ ω i j (s - Δ i) + Δ i := by
  unfold PathSample.released
  rw [leaves_gaugeShift dep Δ θ ω hreg hint i s,
    backlog_linkPaused_gaugeShift dep Δ θ ω hreg hint i j]
  ring

private theorem channelTime_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ) (i : H) (s : Time) :
    PathSample.channelTime (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep i s
      = PathSample.channelTime θ ω dep i (s - Δ i) := by
  unfold PathSample.channelTime
  rw [leaves_gaugeShift dep Δ θ ω hreg hint i s,
    baseSplit_gaugeShift dep Δ θ ω hsplit i dep.sender, hΔs]
  have hrt : PathSample.baseRtt (gaugeShift dep Δ (θ, ω)).1 i dep.sender
      = PathSample.baseRtt θ i dep.sender := rfl
  rw [hrt]
  have hpos := (PathSample.baseRtt_pos θ i dep.sender).ne'
  field_simp [hpos]
  ring

private theorem lost_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (s : Time) (q : ℕ) :
    PathSample.lost (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep i j s q
      ↔ PathSample.lost θ ω dep i j (s - Δ i) q := by
  unfold PathSample.lost
  dsimp only
  rw [leaves_gaugeShift dep Δ θ ω hreg hint i s,
    released_gaugeShift dep Δ θ ω hreg hint i j s,
    channelTime_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i s,
    backlog_mediumStorm_gaugeShift dep Δ θ ω hreg hint i,
    backlog_outage_gaugeShift dep Δ θ ω hreg hint i j,
    backlog_stormLoss_gaugeShift dep Δ θ ω hreg hint i j,
    macFailProb_gaugeShift dep Δ θ ω hint,
    dropProbAt_gaugeShift dep Δ θ ω hint]
  rfl

private theorem arrivesAtRx_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (s : Time) (q : ℕ) :
    PathSample.arrivesAtRx (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep i j s q
      = PathSample.arrivesAtRx θ ω dep i j (s - Δ i) q + Δ j := by
  unfold PathSample.arrivesAtRx
  dsimp only
  rw [leaves_gaugeShift dep Δ θ ω hreg hint i s,
    released_gaugeShift dep Δ θ ω hreg hint i j s,
    backlog_macHolPaused_gaugeShift dep Δ θ ω hreg hint i j,
    show PathSample.released θ ω i j (s - Δ i) + Δ i
        + backlog (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j (s - Δ i))
      = (PathSample.released θ ω i j (s - Δ i)
        + backlog (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j (s - Δ i)))
        + Δ i by ring,
    beaconWait_gaugeShift dep Δ θ ω hint i j,
    channelTime_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i s,
    backlog_mediumStorm_gaugeShift dep Δ θ ω hreg hint i,
    stormCouplingAt_gaugeShift dep Δ θ ω hint,
    stormJitterFactorAt_gaugeShift dep Δ θ ω hint,
    channelCouplingAt_gaugeShift dep Δ θ ω hint,
    channelJitterFactorAt_gaugeShift dep Δ θ ω hint,
    txJitter_gaugeShift dep Δ θ ω hreg hint,
    baseSplit_gaugeShift dep Δ θ ω hsplit i j,
    dynBaseDelay_gaugeShift dep Δ θ ω hreg hint,
    macRetryDelay_gaugeShift dep Δ θ ω hint,
    ownJitter_gaugeShift dep Δ θ ω hreg hint,
    pktJitter_gaugeShift dep Δ θ ω hint]
  have hrt : PathSample.baseRtt (gaugeShift dep Δ (θ, ω)).1 i j = PathSample.baseRtt θ i j := rfl
  have htx : PathSample.txNicBase (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 i
      = PathSample.txNicBase θ ω i := rfl
  have hch : PathSample.channelStorm (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
      = PathSample.channelStorm θ ω := rfl
  rw [hrt, htx, hch]
  have hpos := (PathSample.baseRtt_pos θ i j).ne'
  field_simp [hpos]
  ring

private theorem reaches_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (s : Time) (q : ℕ) :
    PathSample.reaches (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep i j s q
      = PathSample.reaches θ ω dep i j (s - Δ i) q + Δ j := by
  unfold PathSample.reaches
  rw [arrivesAtRx_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q,
    rxJitter_gaugeShift dep Δ θ ω hreg hint j]
  have hrx : PathSample.rxNicBase (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 j
      = PathSample.rxNicBase θ ω j := rfl
  rw [hrx]; ring

private theorem observed_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (s : Time) (q : ℕ) :
    PathSample.observed (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep i j s q
      = PathSample.observed θ ω dep i j (s - Δ i) q + Δ j := by
  unfold PathSample.observed
  rw [reaches_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q,
    backlog_hostPaused_gaugeShift dep Δ θ ω hreg hint j]
  ring

private theorem delivery_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (i j : H) (s : Time) (q : ℕ) :
    PathSample.delivery (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep i j s q
      = (PathSample.delivery θ ω dep i j (s - Δ i) q).map (· + Δ j) := by
  unfold PathSample.delivery
  by_cases hL : PathSample.lost θ ω dep i j (s - Δ i) q
  · have hL' : PathSample.lost (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        dep i j s q := (lost_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q).mpr hL
    simp [hL, hL']
  · have hL' : ¬ PathSample.lost (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        dep i j s q := mt (lost_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q).mp hL
    simp [hL, hL', observed_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q]

private theorem devCbJitter_gaugeShift (hint : GaugeIntCounts θ ω Δ) (x : Option (Fin R))
    (b : ℕ) (t : Time) :
    PathSample.devCbJitter (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x b
        (t + Δ (PathSample.devHost dep x))
      = PathSample.devCbJitter θ ω dep x b t := by
  unfold PathSample.devCbJitter
  dsimp only
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 (PathSample.devHost dep x)
        (t + Δ (PathSample.devHost dep x)) + hostSwIdx θ Δ (PathSample.devHost dep x)
      = PathSample.hostRegime θ (PathSample.devHost dep x) t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint (PathSample.devHost dep x)
      (t + Δ (PathSample.devHost dep x)), add_sub_cancel_right, sub_add_cancel]
  have hgp := devGP_gaugeShift dep Δ θ ω x 0 (t + Δ (PathSample.devHost dep x))
  rw [add_sub_cancel_right] at hgp
  have hxi : PathSample.xiOs (gaugeShift dep Δ (θ, ω)).1 (PathSample.devHost dep x)
      = PathSample.xiOs θ (PathSample.devHost dep x) := rfl
  rw [hgp, hxi]
  change PathSample.logNorm _ _ (θ (.devRegimeParam x 0
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 (PathSample.devHost dep x)
          (t + Δ (PathSample.devHost dep x)) + hostSwIdx θ Δ (PathSample.devHost dep x))))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * θ (.devRegimeParam x 1
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 (PathSample.devHost dep x)
          (t + Δ (PathSample.devHost dep x)) + hostSwIdx θ Δ (PathSample.devHost dep x))))
        * Real.tanh (PathSample.devGP θ x 0 t))
      * max 0 (ω (.devCbExp x b)) = _
  rw [hm]
  rfl

private theorem devTotalReportErr_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (x : Option (Fin R)) (b : ℕ) (t q : Time) :
    PathSample.devTotalReportErr (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep x b
        (t + Δ (PathSample.devHost dep x)) (q + Δ (PathSample.devHost dep x))
      = PathSample.devTotalReportErr θ ω dep x b t q := by
  set h := PathSample.devHost dep x
  unfold PathSample.devTotalReportErr
  dsimp only
  have hm : PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h
      = PathSample.hostRegime θ h t := by
    rw [hostRegime_gaugeShift dep Δ θ ω hint h (t + Δ h), add_sub_cancel_right, sub_add_cancel]
  have hgp1 := devGP_gaugeShift dep Δ θ ω x 1 (t + Δ h)
  have hgp2 := devGP_gaugeShift dep Δ θ ω x 2 (t + Δ h)
  rw [add_sub_cancel_right] at hgp1 hgp2
  have hrt : (gaugeShift dep Δ (θ, ω)).1 (.devReportTimeG x) = θ (.devReportTimeG x) := rfl
  have hqs : (gaugeShift dep Δ (θ, ω)).1 (.devQuantStepG x) = θ (.devQuantStepG x) := rfl
  have hxi : PathSample.xiOs (gaugeShift dep Δ (θ, ω)).1 h = PathSample.xiOs θ h := rfl
  have hrep : (gaugeShift dep Δ (θ, ω)).2 (.devReportGP x)
        ((t + Δ h) / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x)))
      = ω (.devReportGP x)
        (t / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x))) :=
    congrArg (ω (.devReportGP x)) (by ring)
  have hquant : Int.fract ((t + Δ h) / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
          (θ (.devQuantStepG x))
        + (gaugeShift dep Δ (θ, ω)).2 (.devQuantU x 0))
      = Int.fract (t / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
        + ω (.devQuantU x 0)) := by
    set qS := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
    change Int.fract ((t + Δ h) / qS + Int.fract (ω (.devQuantU x 0) - Δ h / qS))
      = Int.fract (t / qS + ω (.devQuantU x 0))
    have hrew : (t + Δ h) / qS + Int.fract (ω (.devQuantU x 0) - Δ h / qS)
        = (t / qS + ω (.devQuantU x 0)) + ((-⌊ω (.devQuantU x 0) - Δ h / qS⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]; ring
    rw [hrew, Int.fract_add_intCast]
  have hbl := backlog_hostPaused_gaugeShift dep Δ θ ω hreg hint h q
  have hdb := devBiasStep_gaugeShift dep Δ θ ω hreg hint x t
  rw [hgp1, hgp2, hrt, hqs, hxi, hbl, hdb]
  change PathSample.logNorm _ _ (θ (.devRegimeParam x 2
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
      * Real.exp (sigmoid (-1 / 2 + 1 / 2 * θ (.devRegimeParam x 3
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
        * Real.tanh (PathSample.devGP θ x 1 t))
      * (gaugeShift dep Δ (θ, ω)).2 (.devReportGP x)
          ((t + Δ h) / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x)))
    + PathSample.logNorm _ _ (θ (.devQuantStepG x))
        * (Int.fract ((t + Δ h) / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            (θ (.devQuantStepG x)) + (gaugeShift dep Δ (θ, ω)).2 (.devQuantU x 0)) - 1 / 2)
    + (if ω (.devOutU x b) < (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs θ h
        + (3 / 10) * θ (.devRegimeParam x 4
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
        + 1 / 2 * Real.tanh (PathSample.devGP θ x 2 t))
      then PathSample.logNorm _ _ (θ (.devRegimeParam x 5
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
        * ω (.devOutJumpG x b)
      else 0)
    + PathSample.logNorm (Real.log (1 / 200) + 3 / 5 * PathSample.xiOs θ h) (2 / 5)
        (θ (.devRegimeParam x 6
          (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
      * Real.tanh (θ (.devRegimeParam x 7
        (PathSample.hostRegime (gaugeShift dep Δ (θ, ω)).1 h (t + Δ h) + hostSwIdx θ Δ h)))
      * backlog (PathSample.hostPaused θ ω h) q
    + PathSample.devBiasStep θ ω dep x t = _
  rw [hm, hrep, hquant]
  rfl

private theorem capturePrePause_gaugeShift (hreg : PathsRegular θ ω) (hΔs : Δ dep.sender = 0)
    (hint : GaugeIntCounts θ ω Δ) (b : ℕ) :
    PathSample.capturePrePause (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep b
      = PathSample.capturePrePause θ ω dep b := by
  unfold PathSample.capturePrePause
  congr 1; funext b'
  dsimp only
  rw [captureAt_gaugeShift dep Δ θ ω hreg hΔs]
  have h1 := devCbJitter_gaugeShift dep Δ θ ω hint none b'
    (PathSample.captureAt θ ω dep ((b' + 1) * dep.devBlockSize none - 1))
  have hdh : PathSample.devHost dep none = dep.sender := rfl
  rw [hdh, hΔs, add_zero] at h1
  rw [h1]

private theorem speakerPrePause_gaugeShift (hreg : PathsRegular θ ω)
    (hint : GaugeIntCounts θ ω Δ) (r : Fin R) (b : ℕ) :
    PathSample.speakerPrePause (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep r b
      = PathSample.speakerPrePause θ ω dep r b + Δ (dep.host r) := by
  unfold PathSample.speakerPrePause
  have hfun : (fun b' =>
      let req := PathSample.requestAt (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 dep r b'
      req + PathSample.devCbJitter (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 dep (some (dep.device r)) b' req)
      = fun b' => (PathSample.requestAt θ ω dep r b'
        + PathSample.devCbJitter θ ω dep (some (dep.device r)) b'
          (PathSample.requestAt θ ω dep r b')) + Δ (dep.host r) := by
    funext b'
    dsimp only
    rw [requestAt_gaugeShift dep Δ θ ω hreg r b']
    have h1 := devCbJitter_gaugeShift dep Δ θ ω hint (some (dep.device r)) b'
      (PathSample.requestAt θ ω dep r b')
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    rw [hdh] at h1
    rw [h1]; ring
  rw [hfun, fifoMax_add_const]

/-- Strict causal flight-time preservation (`s + Δ i < reach i j s q + Δ j`) whenever shifted
splits stay positive. -/
theorem hnet_of_unifiedGaugeShift (hreg : PathsRegular θ ω)
    (hsplit : GaugeSplitFeasible θ ω Δ) :
    ∀ i j s q a, (PathSample.buildWorld θ ω hreg dep).network.deliver i j s q = some a →
      s + Δ i < (PathSample.buildWorld θ ω hreg dep).network.reach i j s q + Δ j := by
  intro i j s q a _
  show s + Δ i < PathSample.reaches θ ω dep i j s q + Δ j
  set lv := PathSample.leaves θ ω i s
  set rel := PathSample.released θ ω i j s
  set ct := PathSample.channelTime θ ω dep i s
  set sb := backlog (PathSample.mediumStorm θ ω i) lv
  set chb := backlog (PathSample.channelStorm θ ω) ct
  have h1 : 0 ≤ backlog (PathSample.hostPaused θ ω i) s := backlog_nonneg _ _
  have h2 : 0 ≤ backlog (PathSample.linkPaused θ ω i j) lv := backlog_nonneg _ _
  have htxb : 0 < PathSample.txNicBase θ ω i := PathSample.txNicBase_pos θ ω i
  have hrxb : 0 < PathSample.rxNicBase θ ω j := PathSample.rxNicBase_pos θ ω j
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
  have hrt : 0 < PathSample.baseRtt θ i j := PathSample.baseRtt_pos θ i j
  have hsp : 0 < PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j + (Δ j - Δ i) := by
    have hmul := mul_pos (hsplit i j).1 hrt
    have heq : (PathSample.baseSplit θ ω i j + (Δ j - Δ i) / PathSample.baseRtt θ i j)
          * PathSample.baseRtt θ i j
        = PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j + (Δ j - Δ i) := by
      field_simp [hrt.ne']
    linarith
  have hhol : 0 ≤ backlog (PathSample.macHolPaused θ ω i j) rel := backlog_nonneg _ _
  have hbc : 0 ≤ PathSample.beaconWait θ ω i j
      (rel + backlog (PathSample.macHolPaused θ ω i j) rel) :=
    PathSample.beaconWait_nonneg θ ω i j _
  have hre : PathSample.reaches θ ω dep i j s q
      = s + backlog (PathSample.hostPaused θ ω i) s + backlog (PathSample.linkPaused θ ω i j) lv
        + backlog (PathSample.macHolPaused θ ω i j) rel
        + PathSample.beaconWait θ ω i j (rel + backlog (PathSample.macHolPaused θ ω i j) rel)
        + PathSample.txNicBase θ ω i + PathSample.stormCouplingAt θ i lv * sb
        + PathSample.channelCouplingAt θ i j rel ct * chb
        + PathSample.txJitter θ ω i lv + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.dynBaseDelay θ ω i j rel ct
        + PathSample.macRetryDelay θ ω i j rel ct sb chb q
        + (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
          + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
          * PathSample.ownJitter θ ω i j rel
        + PathSample.pktJitter θ ω i j rel q + PathSample.rxNicBase θ ω j
        + PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s q) := rfl
  rw [hre]
  linarith

omit [DecidableEq H] in
private theorem world_ext {w₁ w₂ : World H R}
    (hrate : w₁.rate = w₂.rate) (hsender : w₁.sender = w₂.sender) (hhost : w₁.host = w₂.host)
    (hclock : ∀ h t, (w₁.clock h).read t = (w₂.clock h).read t)
    (hcap : w₁.source.capture = w₂.source.capture) (hfirst : w₁.source.first = w₂.source.first)
    (hhanded : w₁.source.handed = w₂.source.handed)
    (hrep : w₁.source.reported = w₂.source.reported)
    (hkept : w₁.source.kept = w₂.source.kept)
    (hout : ∀ r, (w₁.speaker r).out = (w₂.speaker r).out)
    (hsfirst : ∀ r, (w₁.speaker r).first = (w₂.speaker r).first)
    (hasked : ∀ r, (w₁.speaker r).asked = (w₂.speaker r).asked)
    (hsrep : ∀ r, (w₁.speaker r).reported = (w₂.speaker r).reported)
    (hdel : w₁.network.deliver = w₂.network.deliver)
    (hreach : w₁.network.reach = w₂.network.reach)
    (htgt : w₁.target = w₂.target) : w₁ = w₂ := by
  cases w₁ with
  | mk r1 rp1 s1 h1 hs1 c1 src1 spk1 net1 tgt1 =>
    cases w₂ with
    | mk r2 rp2 s2 h2 hs2 c2 src2 spk2 net2 tgt2 =>
      dsimp only at *
      subst hrate; subst hsender; subst hhost; subst htgt
      have hc : c1 = c2 := by
        funext h
        cases h1c : c1 h; cases h2c : c2 h
        have hEq : ∀ t, (c1 h).read t = (c2 h).read t := hclock h
        rw [h1c, h2c] at hEq
        congr; funext t; exact hEq t
      have hsrc : src1 = src2 := by
        cases src1; cases src2; dsimp only at hcap hfirst hhanded hrep hkept
        subst hcap; subst hfirst; subst hhanded; subst hrep; subst hkept; rfl
      have hspk : spk1 = spk2 := by
        funext r
        cases h1s : spk1 r; cases h2s : spk2 r
        have ho := hout r; have hf := hsfirst r; have ha := hasked r; have hr := hsrep r
        rw [h1s, h2s] at ho hf ha hr
        dsimp only at ho hf ha hr
        subst ho; subst hf; subst ha; subst hr; rfl
      have hnet : net1 = net2 := by
        cases net1; cases net2; dsimp only at hdel hreach
        subst hdel; subst hreach; rfl
      subst hc; subst hsrc; subst hspk; subst hnet; rfl

/-- **Exact world-level gauge identity on `UnifiedWorld`:** for every regular path tuple `(θ, ω)`
whose shifted splits stay in `(0, 1)` and whose Poisson counters at `-Δ` are integers, the world
built from `gaugeShift dep Δ (θ, ω)` is literally `(buildWorld θ ω hreg dep).shiftHosts Δ hnet`. -/
theorem buildWorld_gaugeShift_eq_shiftHosts {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (Δ : H → ℝ) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ) :
    PathSample.buildWorld (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        (hreg.gaugeShift dep Δ) dep
      = (PathSample.buildWorld θ ω hreg dep).shiftHosts Δ
          (hnet_of_unifiedGaugeShift dep Δ θ ω hreg hsplit) := by
  refine world_ext rfl rfl rfl (fun h t => hostReading_gaugeShift dep Δ θ ω hreg h t)
    (funext fun n => captureAt_gaugeShift dep Δ θ ω hreg hΔs n) rfl ?_ ?_ ?_
    (fun r => funext fun k => outAt_gaugeShift dep Δ θ ω hreg r k) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
  · funext b
    show handledAt _ (PathSample.capturePrePause _ _ dep b)
      = handledAt _ (PathSample.capturePrePause θ ω dep b)
    unfold handledAt
    rw [capturePrePause_gaugeShift dep Δ θ ω hreg hΔs hint b]
    have hbl := backlog_hostPaused_gaugeShift dep Δ θ ω hreg hint dep.sender
      (PathSample.capturePrePause θ ω dep b)
    rw [hΔs, add_zero] at hbl
    rw [hbl]
  · funext b
    show PathSample.hostReading (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        dep.sender (PathSample.captureAt _ _ dep (b * dep.devBlockSize none))
      + PathSample.devTotalReportErr (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        dep none b (PathSample.captureAt _ _ dep (b * dep.devBlockSize none))
        (PathSample.capturePrePause _ _ dep b) = _
    rw [captureAt_gaugeShift dep Δ θ ω hreg hΔs,
      capturePrePause_gaugeShift dep Δ θ ω hreg hΔs hint b,
      hostReading_gaugeShift dep Δ θ ω hreg dep.sender, hΔs, sub_zero]
    have hre := devTotalReportErr_gaugeShift dep Δ θ ω hreg hint none b
      (PathSample.captureAt θ ω dep (b * dep.devBlockSize none))
      (PathSample.capturePrePause θ ω dep b)
    have hdh : PathSample.devHost dep none = dep.sender := rfl
    rw [hdh, hΔs, add_zero, add_zero] at hre
    rw [hre]; rfl
  · funext b
    change decide (handledAt (PathSample.hostPaused (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 dep.sender)
        (PathSample.capturePrePause (gaugeShift dep Δ (θ, ω)).1
          (gaugeShift dep Δ (θ, ω)).2 dep b)
      < PathSample.captureAt (gaugeShift dep Δ (θ, ω)).1
          (gaugeShift dep Δ (θ, ω)).2 dep ((b + dep.captureBuffer) * dep.devBlockSize none)) = _
    congr 1
    unfold handledAt
    rw [capturePrePause_gaugeShift dep Δ θ ω hreg hΔs hint b,
      captureAt_gaugeShift dep Δ θ ω hreg hΔs]
    have hbl := backlog_hostPaused_gaugeShift dep Δ θ ω hreg hint dep.sender
      (PathSample.capturePrePause θ ω dep b)
    rw [hΔs, add_zero] at hbl
    rw [hbl]
  · intro r; funext b
    show handledAt (PathSample.hostPaused (gaugeShift dep Δ (θ, ω)).1
        (gaugeShift dep Δ (θ, ω)).2 (dep.host r))
        (PathSample.speakerPrePause (gaugeShift dep Δ (θ, ω)).1
          (gaugeShift dep Δ (θ, ω)).2 dep r b)
      = handledAt (PathSample.hostPaused θ ω (dep.host r))
          (PathSample.speakerPrePause θ ω dep r b) + Δ (dep.host r)
    unfold handledAt
    rw [speakerPrePause_gaugeShift dep Δ θ ω hreg hint r b,
      backlog_hostPaused_gaugeShift dep Δ θ ω hreg hint (dep.host r)]
    ring
  · intro r; funext b
    show PathSample.hostReading (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        (dep.host r) (PathSample.outAt _ _ dep r (b * dep.devBlockSize (some (dep.device r))))
      + PathSample.devTotalReportErr (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        dep (some (dep.device r)) b
        (PathSample.outAt _ _ dep r (b * dep.devBlockSize (some (dep.device r))))
        (PathSample.speakerPrePause _ _ dep r b) = _
    rw [outAt_gaugeShift dep Δ θ ω hreg r,
      speakerPrePause_gaugeShift dep Δ θ ω hreg hint r b,
      hostReading_gaugeShift dep Δ θ ω hreg (dep.host r), add_sub_cancel_right]
    have hre := devTotalReportErr_gaugeShift dep Δ θ ω hreg hint (some (dep.device r)) b
      (PathSample.outAt θ ω dep r (b * dep.devBlockSize (some (dep.device r))))
      (PathSample.speakerPrePause θ ω dep r b)
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    rw [hdh] at hre
    rw [hre]; rfl
  · funext i j s q; exact delivery_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q
  · funext i j s q; exact reaches_gaugeShift dep Δ θ ω hreg hΔs hsplit hint i j s q
  · funext n
    show PathSample.targetLatencyAt (gaugeShift dep Δ (θ, ω)).1
      (PathSample.captureAt (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2 dep n) = _
    rw [captureAt_gaugeShift dep Δ θ ω hreg hΔs n]
    rfl

/-- **Exact coded solution gauge invariance on `UnifiedWorld`:** for EVERY `CodedSolution H R Msg`
(NO `CarriesFramesOn` restriction — star, peer-to-peer, or arbitrary multi-hop relaying!),
`τ.plays` is literally identical in `(θ, ω)` and `gaugeShift dep Δ (θ, ω)` whenever both runs
are non-Zeno. -/
theorem coded_plays_gaugeShift_eq {Msg : Type} (τ : CodedSolution H R Msg)
    {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (lookahead : ℕ+) (Δ : H → ℝ) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (hprog₁ : ∀ T : Time, ∃ n, T < τ.eventTime (PathSample.buildWorld θ ω hreg dep) lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < τ.eventTime
      (PathSample.buildWorld (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        (hreg.gaugeShift dep Δ) dep) lookahead n) :
    τ.plays (PathSample.buildWorld (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
        (hreg.gaugeShift dep Δ) dep) lookahead
      = τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead := by
  have heq := buildWorld_gaugeShift_eq_shiftHosts hreg dep Δ hΔs hsplit hint
  rw [heq] at hprog₂ ⊢
  exact τ.plays_shiftHosts (PathSample.buildWorld θ ω hreg dep) lookahead Δ hΔs
    (hnet_of_unifiedGaugeShift dep Δ θ ω hreg hsplit) hprog₁ hprog₂

end WorldShift

/-! ## Section 4: Measure-preserving time/index shift and a.s. integer counts -/

section MeasurePreservingShift

/-! ### Path space, product path measure, and static/dynamic hyperparameter split -/

/-- Path-valued joint sample space `HyperPaths H R × DynPaths H R`. -/
abbrev PathSpace (H : Type) (R : ℕ) := HyperPaths H R × DynPaths H R

/-- Extract continuous/right-continuous paths from a raw `UnifiedSpace H R` outcome. -/
def extractPaths (p : UnifiedSpace H R) : PathSpace H R := (extractHyper p.1, extractDyn p.2)

/-- Coordinatewise path law on `HyperCoord H R`. -/
def hyperPathLaw (c : HyperCoord H R) : Measure c.PathVal :=
  (hyperCoordLaw c).map (extractHyperCoord c)

/-- Coordinatewise path law on `DynCoord H R`. -/
def dynPathLaw (c : DynCoord H R) : Measure c.PathVal :=
  (dynCoordLaw c).map (extractDynCoord c)

private theorem measurable_pausedPath_pi : Measurable (pausedPath : Cells → Time → ℝ) :=
  measurable_pi_iff.mpr fun t => Processes.measurable_pausedPath t

private theorem measurable_extractHyperCoord (c : HyperCoord H R) :
    Measurable (extractHyperCoord (H := H) (R := R) c) := by
  cases c with
  | swHostCells _ | swLinkCells _ _ | swChannelCells | swTargetCells =>
      exact measurable_pausedPath_pi
  | hostModGP _ _ | linkModGP _ _ _ | pairModGP _ | devModGP _ _ | chModGP =>
      exact measurable_stationaryPath 1 1
  | _ => exact measurable_id

private theorem measurable_extractDynCoord (c : DynCoord H R) :
    Measurable (extractDynCoord (H := H) (R := R) c) := by
  cases c with
  | hostWanderGP _ _ | devWanderGP _ _ | devReportGP _ =>
      exact measurable_stationaryPath 1 1
  | txJitCount _ | rxJitCount _ | ownJitCount _ _ | routeJumpCount _ _
  | hostPauseCells _ _ _ | hostStormCells _ _ _ | linkPauseCells _ _ _ _
  | outageCells _ _ _ _ | stormLossCells _ _ _ _ | chStormCells _ _
  | devBiasCells _ _ _ | macHolCells _ _ _ _ =>
      exact measurable_pausedPath_pi
  | _ => exact measurable_id

theorem measurable_extractHyper' : Measurable (extractHyper (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c => (measurable_extractHyperCoord c).comp (measurable_pi_apply c)

theorem measurable_extractDyn' : Measurable (extractDyn (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c => (measurable_extractDynCoord c).comp (measurable_pi_apply c)

theorem measurable_extractPaths : Measurable (extractPaths (H := H) (R := R)) :=
  (measurable_extractHyper'.comp measurable_fst).prodMk (measurable_extractDyn'.comp measurable_snd)

instance isProbabilityMeasure_hyperPathLaw (c : HyperCoord H R) :
    IsProbabilityMeasure (hyperPathLaw c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_extractHyperCoord c).aemeasurable).mpr
    inferInstance

instance isProbabilityMeasure_dynPathLaw (c : DynCoord H R) :
    IsProbabilityMeasure (dynPathLaw c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_extractDynCoord c).aemeasurable).mpr
    inferInstance

/-- Product probability law on `HyperPaths H R`. -/
def hyperPathMeasure : Measure (HyperPaths H R) := Measure.infinitePi hyperPathLaw

/-- Product probability law on `DynPaths H R`. -/
def dynPathMeasure : Measure (DynPaths H R) := Measure.infinitePi dynPathLaw

/-- Product probability law on `PathSpace H R`. -/
def pathMeasure : Measure (PathSpace H R) := hyperPathMeasure.prod dynPathMeasure

instance isProbabilityMeasure_hyperPathMeasure :
    IsProbabilityMeasure (hyperPathMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi hyperPathLaw))

instance isProbabilityMeasure_dynPathMeasure :
    IsProbabilityMeasure (dynPathMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi dynPathLaw))

instance isProbabilityMeasure_pathMeasure :
    IsProbabilityMeasure (pathMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (hyperPathMeasure.prod dynPathMeasure))

theorem map_extractHyper_eq :
    (hyperMeasure (H := H) (R := R)).map extractHyper = hyperPathMeasure :=
  Measure.infinitePi_map_pi _ measurable_extractHyperCoord

theorem map_extractDyn_eq :
    (dynMeasure (H := H) (R := R)).map extractDyn = dynPathMeasure :=
  Measure.infinitePi_map_pi _ measurable_extractDynCoord

theorem map_extractPaths_eq :
    (unifiedMeasure (H := H) (R := R)).map extractPaths = pathMeasure := by
  change (hyperMeasure.prod dynMeasure).map (Prod.map extractHyper extractDyn) = _
  rw [← Measure.map_prod_map _ _ measurable_extractHyper' measurable_extractDyn',
    map_extractHyper_eq, map_extractDyn_eq]
  rfl

/-! ### Generic `Measure.infinitePi` splitting, bijection, and triangular lemmas -/

/-- Split a dependent product along a Boolean predicate `P`. -/
def splitPi {ι : Type*} {α : ι → Type*} (P : ι → Bool) (f : (i : ι) → α i) :
    ((i : {i // P i = true}) → α i.1) × ((i : {i // P i = false}) → α i.1) :=
  (fun i => f i.1, fun i => f i.1)

/-- Merge two complementary dependent-product fibers back into `(i : ι) → α i`. -/
def mergePi {ι : Type*} {α : ι → Type*} (P : ι → Bool)
    (q : ((i : {i // P i = true}) → α i.1) × ((i : {i // P i = false}) → α i.1)) (i : ι) : α i :=
  if h : P i = true then q.1 ⟨i, h⟩ else q.2 ⟨i, Bool.eq_false_iff.mpr h⟩

private theorem measurable_splitPi {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ι → Bool) : Measurable (splitPi (α := α) P) :=
  (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)

private theorem measurable_mergePi {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ι → Bool) : Measurable (mergePi (α := α) P) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : P i = true
  · simp only [mergePi, h, dite_true]
    exact (measurable_pi_apply (⟨i, h⟩ : {i // P i = true})).comp measurable_fst
  · simp only [mergePi, h]
    exact (measurable_pi_apply (⟨i, Bool.eq_false_iff.mpr h⟩ : {i // P i = false})).comp
      measurable_snd

private theorem mergePi_splitPi {ι : Type*} {α : ι → Type*} (P : ι → Bool) (f : (i : ι) → α i) :
    mergePi P (splitPi P f) = f := by
  funext i; unfold mergePi splitPi; split_ifs <;> rfl

private theorem map_restrict_infinitePi {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (S : Set ι) :
    (Measure.infinitePi μ).map (fun f (i : S) => f i.1)
      = Measure.infinitePi fun i : S => μ i.1 := by
  have hm : Measurable fun (f : (i : ι) → α i) (i : S) => f i.1 :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  classical
  let t' : (i : ι) → Set (α i) := fun i =>
    if h : i ∈ S then t ⟨i, h⟩ else Set.univ
  have hpre : (fun f (i : S) => f i.1) ⁻¹' Set.pi (↑s) t
      = Set.pi (↑(s.map ⟨Subtype.val, Subtype.val_injective⟩)) t' := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro hf i ⟨j, hj, rfl⟩
      simpa [t', j.2] using hf j hj
    · intro hf j hj
      have := hf j.1 ⟨j, hj, rfl⟩
      simpa [t', j.2] using this
  rw [hpre, Measure.infinitePi_pi _ fun i hi => by
    rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
    simpa [t', j.2] using ht j]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [t', j.2]

private theorem infinitePi_split_mp {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (P : ι → Bool) :
    MeasurePreserving (splitPi (α := α) P) (Measure.infinitePi μ)
      ((Measure.infinitePi fun i : {i // P i = true} => μ i.1).prod
        (Measure.infinitePi fun i : {i // P i = false} => μ i.1)) := by
  refine ⟨measurable_splitPi P, ?_⟩
  let S₁ : Set ι := {i | P i = true}
  let S₂ : Set ι := {i | P i = false}
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun i (h1 : P i = true) (h2 : P i = false) => by
      rw [h1] at h2; exact Bool.false_ne_true h2.symm
  have hind_all := iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hind : IndepFun (fun (f : (i : ι) → α i) (i : S₁) => f i.1)
      (fun (f : (i : ι) → α i) (i : S₂) => f i.1) (Measure.infinitePi μ) :=
    iIndepFun.indepFun_set₀ hdisj hind_all fun i => (measurable_pi_apply i).aemeasurable
  have hm1 : AEMeasurable (fun (f : (i : ι) → α i) (i : S₁) => f i.1) (Measure.infinitePi μ) :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).aemeasurable
  have hm2 : AEMeasurable (fun (f : (i : ι) → α i) (i : S₂) => f i.1) (Measure.infinitePi μ) :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).aemeasurable
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hm1 hm2).mp hind
  rw [map_restrict_infinitePi μ S₁, map_restrict_infinitePi μ S₂] at hprod
  exact hprod

private theorem infinitePi_merge_mp {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (P : ι → Bool) :
    MeasurePreserving (mergePi (α := α) P)
      ((Measure.infinitePi fun i : {i // P i = true} => μ i.1).prod
        (Measure.infinitePi fun i : {i // P i = false} => μ i.1))
      (Measure.infinitePi μ) := by
  refine ⟨measurable_mergePi P, ?_⟩
  rw [← (infinitePi_split_mp μ P).map_eq,
    Measure.map_map (measurable_mergePi P) (measurable_splitPi P)]
  have hid : mergePi (α := α) P ∘ splitPi P = id := funext (mergePi_splitPi P)
  rw [hid, Measure.map_id]

private theorem infinitePi_map_bijective {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {T : ((i : ι) → α i) → ((i : ι) → α i)} (hTm : Measurable T)
    (e : ι ≃ ι) (f : (j : ι) → α j → α (e j))
    (hT : ∀ x j, T x (e j) = f j (x j))
    (hf : ∀ j, MeasurePreserving (f j) (μ j) (μ (e j))) :
    MeasurePreserving T (Measure.infinitePi μ) (Measure.infinitePi μ) := by
  refine ⟨hTm, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hTm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : T ⁻¹' Set.pi (↑s) t
      = Set.pi (↑(s.map e.symm.toEmbedding)) (fun j => f j ⁻¹' t (e j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro hx j ⟨i, hi, rfl⟩
      rw [← hT x (e.symm i), e.apply_symm_apply]
      exact hx i hi
    · intro hx i hi
      have h1 := hx (e.symm i) ⟨i, hi, rfl⟩
      rw [← hT x (e.symm i), e.apply_symm_apply] at h1
      exact h1
  rw [hpre, Measure.infinitePi_pi _ fun j hj => by
    rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
    exact (hf (e.symm i)).measurable (ht (e (e.symm i)))]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [Equiv.toEmbedding_apply]
  rw [(hf (e.symm i)).measure_preimage (ht (e (e.symm i))).nullMeasurableSet, e.apply_symm_apply]

private theorem infinitePi_triangular_mp {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P : ι → Bool)
    {T : ((i : ι) → α i) → ((i : ι) → α i)} (hTm : Measurable T)
    (hfix : ∀ x i, P i = false → T x i = x i)
    (hslice : ∀ y : (i : {i // P i = false}) → α i.1,
      MeasurePreserving
        (fun (x : (i : {i // P i = true}) → α i.1) (i : {i // P i = true}) =>
          T (mergePi P (x, y)) i.1)
        (Measure.infinitePi fun i : {i // P i = true} => μ i.1)
        (Measure.infinitePi fun i : {i // P i = true} => μ i.1)) :
    MeasurePreserving T (Measure.infinitePi μ) (Measure.infinitePi μ) := by
  refine ⟨hTm, ?_⟩
  let μ₁ := Measure.infinitePi fun i : {i // P i = true} => μ i.1
  let μ₂ := Measure.infinitePi fun i : {i // P i = false} => μ i.1
  let Φ : ((i : {i // P i = true}) → α i.1) × ((i : {i // P i = false}) → α i.1)
      → ((i : {i // P i = true}) → α i.1) × ((i : {i // P i = false}) → α i.1) :=
    fun q => (fun i => T (mergePi P q) i.1, q.2)
  have hΦm : Measurable Φ :=
    (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i.1).comp (hTm.comp (measurable_mergePi P))).prodMk measurable_snd
  have hΦ_mp : (μ₁.prod μ₂).map Φ = μ₁.prod μ₂ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hΦm hA, Measure.prod_apply_symm (hΦm hA), Measure.prod_apply_symm hA]
    refine lintegral_congr fun y => ?_
    have hsec : MeasurableSet ((fun x : (i : {i // P i = true}) → α i.1 => (x, y)) ⁻¹' A) :=
      measurable_prodMk_right hA
    have hpre : (fun x : (i : {i // P i = true}) → α i.1 => (x, y)) ⁻¹' (Φ ⁻¹' A)
        = (fun (x : (i : {i // P i = true}) → α i.1) (i : {i // P i = true}) =>
            T (mergePi P (x, y)) i.1) ⁻¹'
          ((fun x : (i : {i // P i = true}) → α i.1 => (x, y)) ⁻¹' A) := rfl
    rw [hpre, (hslice y).measure_preimage hsec.nullMeasurableSet]
  have hcomm : T ∘ mergePi P = mergePi P ∘ Φ := by
    funext q i
    simp only [Function.comp_apply, Φ, mergePi]
    by_cases h : P i = true
    · simp [h]
    · have hf : P i = false := Bool.eq_false_iff.mpr h
      simp [h, hfix _ i hf, mergePi]
  rw [← (infinitePi_merge_mp μ P).map_eq,
    Measure.map_map hTm (measurable_mergePi P), hcomm,
    ← Measure.map_map (measurable_mergePi P) hΦm, hΦ_mp]

/-! ### Shift invariance of stationary GP and compound-Poisson path laws -/

private theorem measurable_valueAfter_shift (ℓ : ℝ) :
    Measurable fun (f : Time → ℝ) (u : Time) => valueAfter f (u + ℓ) :=
  measurable_pi_iff.mpr fun _ =>
    measurable_valueAfter.comp (measurable_id.prodMk measurable_const)

private theorem measurable_valueAfter_shift_sub (ℓ : ℝ) :
    Measurable fun (f : Time → ℝ) (u : Time) => valueAfter f (u + ℓ) - valueAfter f ℓ :=
  measurable_pi_iff.mpr fun _ =>
    (measurable_valueAfter.comp (measurable_id.prodMk measurable_const)).sub
      (measurable_valueAfter.comp (measurable_id.prodMk measurable_const))

private theorem stationaryPathLaw_mp_shift (ℓ : ℝ) :
    MeasurePreserving (fun (f : Time → ℝ) (u : Time) => valueAfter f (u + ℓ))
      ((stationaryLaw 1 1).map (stationaryPath 1 1))
      ((stationaryLaw 1 1).map (stationaryPath 1 1)) := by
  refine ⟨measurable_valueAfter_shift ℓ, ?_⟩
  rw [Measure.map_map (measurable_valueAfter_shift ℓ) (measurable_stationaryPath 1 1)]
  have hfun : (fun f u => valueAfter f (u + ℓ)) ∘ stationaryPath 1 1
      = fun y u => stationaryPath 1 1 y (u + ℓ) := by
    funext y u
    exact valueAfter_eq (continuous_stationaryPath 1 1 y).continuousAt.continuousWithinAt
  rw [hfun]
  exact map_shift_of_isGaussianProcess (isGaussianProcess_stationaryPath 1 zero_lt_one)
    (continuous_stationaryPath 1 1) (integral_stationaryPath 1 zero_lt_one)
    (c := fun x => 1 ^ 2 * Real.exp (-|x| / 1)) (covariance_stationaryPath 1 zero_lt_one) ℓ

private theorem dirac_one_Iic_zero : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem]
  simp

private theorem unitExp_Iic_zero' : unitExp (Set.Iic (0 : ℝ)) = 0 := by
  unfold unitExp expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  have h0 : ∫⁻ x in Set.Iio (0 : ℝ), gammaPDF 1 1 x = ∫⁻ _ in Set.Iio (0 : ℝ), 0 :=
    setLIntegral_congr_fun measurableSet_Iio fun x hx => by
      have hlt : ¬ (0 : ℝ) ≤ x := not_le.mpr hx
      simp [gammaPDF, gammaPDFReal, hlt]
  rw [h0, lintegral_zero]

private theorem pausedPathLaw_mp_shift_sub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Iic 0) = 0) (ℓ : ℝ) :
    MeasurePreserving (fun (f : Time → ℝ) (u : Time) => valueAfter f (u + ℓ) - valueAfter f ℓ)
      ((cellsLaw 1 ν).map pausedPath)
      ((cellsLaw 1 ν).map pausedPath) := by
  refine ⟨measurable_valueAfter_shift_sub ℓ, ?_⟩
  rw [Measure.map_map (measurable_valueAfter_shift_sub ℓ) measurable_pausedPath_pi]
  have hfun : (fun f u => valueAfter f (u + ℓ) - valueAfter f ℓ) ∘ pausedPath
      = fun ω u => pausedPath ω (u + ℓ) - pausedPath ω ℓ := by
    funext ω u
    dsimp only [Function.comp_apply]
    rw [valueAfter_eq (pausedPath_rightContinuous ω (u + ℓ)),
      valueAfter_eq (pausedPath_rightContinuous ω ℓ)]
  rw [hfun]
  have hinc : HasIncrementLaws
      (fun s t => Processes.pauseLaw (Real.toNNReal ((1 : ℝ≥0) * (t - s))) ν)
      (fun t (ω : Cells) => pausedPath ω t) (cellsLaw 1 ν) :=
    ⟨pausedPath_zero, Processes.hasIndepIncrements_pausedPath 1 ν hν,
      fun s t hst => Processes.hasLaw_pausedPath_sub 1 ν hν hst⟩
  refine map_shift_of_hasIncrementLaws hinc pausedPath_rightContinuous ℓ fun s t => ?_
  congr 3; ring

/-! ### Jointly measurable `shiftHyperPathsM`, `shiftDynPathsM`, and `shiftPathsM` -/

private theorem measurable_intervalIntegral_prod {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable fun x => ∫ u in a..b, f x u := by
  rcases le_total a b with hab | hba
  · have hEq : (fun x => ∫ u in a..b, f x u) = fun x => ∫ u in Set.Ioc a b, f x u :=
      funext fun x => intervalIntegral.integral_of_le hab
    rw [hEq]
    exact (hf.stronglyMeasurable.integral_prod_right).measurable
  · have hEq : (fun x => ∫ u in a..b, f x u) = fun x => -(∫ u in Set.Ioc b a, f x u) :=
      funext fun x => intervalIntegral.integral_of_ge hba
    rw [hEq]
    exact (hf.stronglyMeasurable.integral_prod_right).measurable.neg

/-- Right-continuous version of `regimeIdx`, jointly measurable in `(sw, lamSw, t)`. -/
def regimeIdxM (sw : Time → ℝ) (lamSw t : ℝ) : ℤ := ⌊valueAfter sw (lamSw * t)⌋

/-- Right-continuous version of `hostSwIdx`, measurable in `θ`. -/
def hostSwIdxM (θ : HyperPaths H R) (Δ : H → ℝ) (h : H) : ℤ :=
  ⌊valueAfter (θ (.swHostCells h)) (-(PathSample.hostSwRate θ h * Δ h))⌋

/-- Right-continuous version of `linkSwIdx`, measurable in `θ`. -/
def linkSwIdxM (θ : HyperPaths H R) (Δ : H → ℝ) (i j : H) : ℤ :=
  ⌊valueAfter (θ (.swLinkCells i j)) (-(PathSample.linkSwRate θ i j * Δ i))⌋

/-- Right-continuous version of `cumIntensity`, measurable in all arguments. -/
def cumIntensityM (sw : Time → ℝ) (lamSw : ℝ) (rate : ℤ → ℝ) (t : Time) : ℝ :=
  ∫ u in (0 : ℝ)..t, rate (regimeIdxM sw lamSw u)

/-- Right-continuous version of `regimeCumIntensity`, measurable in all arguments. -/
def regimeCumIntensityM (sw : Time → ℝ) (lamSw : ℝ) (rate : ℤ → Time → ℝ) (m : ℤ) (t : Time) :
    ℝ :=
  ∫ u in (0 : ℝ)..t, if regimeIdxM sw lamSw u = m then rate m u else 0

def hostGPM (θ : HyperPaths H R) (h : H) (idx : Fin 4) (t : Time) : ℝ :=
  valueAfter (θ (.hostModGP h idx))
    (t / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)))

def linkGPM (θ : HyperPaths H R) (i j : H) (idx : Fin 7) (t : Time) : ℝ :=
  valueAfter (θ (.linkModGP i j idx))
    (t / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.linkModTimeG i j idx)))

def hostBlockLoadM (θ : HyperPaths H R) (h : H) (m : ℤ) (t : Time) (k : Fin 2) : ℝ :=
  let a : Fin 2 → ℝ := fun j =>
    if j = 0 then
      (-7 + (3 / 2) * PathSample.xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (hostGPM θ h 0 t)
    else
      (-65 / 10 + 2 * PathSample.xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (hostGPM θ h 1 t)
  (1 / 4) * softmaxLoad a k

def hostPauseRateM (θ : HyperPaths H R) (h : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.hostPauseWeight θ h m
  let μ := w * PathSample.hostPauseMean₁ θ h m + (1 - w) * PathSample.hostPauseMean₂ θ h m
  (if ph = 0 then w else 1 - w) * hostBlockLoadM θ h m t 0 / μ

def hostStormRateM (θ : HyperPaths H R) (h : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.hostStormWeight θ h m
  let μ := w * PathSample.hostStormMean₁ θ h m + (1 - w) * PathSample.hostStormMean₂ θ h m
  (if ph = 0 then w else 1 - w) * hostBlockLoadM θ h m t 1 / μ

def linkBlockLoadM (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) (k : Fin 2) : ℝ :=
  let wn := PathSample.xiPairNet θ i j
  let a : Fin 2 → ℝ := fun l =>
    if l = 0 then
      (-6 + (7 / 5) * wn + (2 / 5) * θ (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m)) * Real.tanh (linkGPM θ i j 0 t)
    else
      (-7 + 2 * wn + (2 / 5) * θ (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m)) * Real.tanh (linkGPM θ i j 1 t)
  (1 / 4) * softmaxLoad a k

def linkPauseRateM (θ : HyperPaths H R) (i j : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.linkPauseWeight θ i j m
  let μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
  (if ph = 0 then w else 1 - w) * linkBlockLoadM θ i j m t 0 / μ

def outageRateM (θ : HyperPaths H R) (i j : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := PathSample.outageWeight θ i j m
  let μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
  (if ph = 0 then w else 1 - w) * linkBlockLoadM θ i j m t 1 / μ

def stormLossLoadM (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) : ℝ :=
  (1 / 2) * sigmoid ((-11 / 2 + 2 * PathSample.xiPairNet θ i j
      + (2 / 5) * θ (.linkRegimeParam i j 10 m))
    + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 11 m)) * Real.tanh (linkGPM θ i j 2 t))

def stormLossRateM (θ : HyperPaths H R) (i j : H) (ph : Fin 2) (m : ℤ) (t : Time) : ℝ :=
  let w := stormLossWeight θ i j m
  let μ := w * stormLossMean₁ θ i j m + (1 - w) * stormLossMean₂ θ i j m
  (if ph = 0 then w else 1 - w) * stormLossLoadM θ i j m t / μ

private theorem measurable_comp_prod {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable fun p : β × γ => F p.1 p.2)
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => F (f a) (g a) :=
  hF.comp (hf.prodMk hg)

private theorem measurable_valueAfter_of {α : Type*} [MeasurableSpace α]
    {X : α → Time → ℝ} {t : α → ℝ}
    (hX : @Measurable α (Time → ℝ) _ MeasurableSpace.pi X) (ht : Measurable t) :
    Measurable fun a => valueAfter (X a) (t a) :=
  measurable_valueAfter.comp (hX.prodMk ht)

private theorem meas_swHost (h : H) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi (fun θ => θ (.swHostCells h)) :=
  measurable_pi_apply (HyperCoord.swHostCells h)

private theorem meas_swLink (i j : H) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.swLinkCells i j)) :=
  measurable_pi_apply (HyperCoord.swLinkCells i j)

private theorem meas_hostModGP (h : H) (idx : Fin 4) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.hostModGP h idx)) :=
  measurable_pi_apply (HyperCoord.hostModGP h idx)

private theorem meas_linkModGP (i j : H) (idx : Fin 7) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.linkModGP i j idx)) :=
  measurable_pi_apply (HyperCoord.linkModGP i j idx)

private theorem meas_devModGP (x : Option (Fin R)) (idx : Fin 3) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.devModGP x idx)) :=
  measurable_pi_apply (HyperCoord.devModGP x idx)

private theorem meas_hostWanderGP (h : H) (k : Fin 2) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.hostWanderGP h k)) :=
  measurable_pi_apply (DynCoord.hostWanderGP h k)

private theorem meas_devWanderGP (x : Option (Fin R)) (k : Fin 2) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.devWanderGP x k)) :=
  measurable_pi_apply (DynCoord.devWanderGP x k)

private theorem meas_devReportGP (x : Option (Fin R)) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi (fun ω => ω (.devReportGP x)) :=
  measurable_pi_apply (DynCoord.devReportGP x)

private theorem meas_txJitCount (h : H) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi (fun ω => ω (.txJitCount h)) :=
  measurable_pi_apply (DynCoord.txJitCount h)

private theorem meas_rxJitCount (h : H) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi (fun ω => ω (.rxJitCount h)) :=
  measurable_pi_apply (DynCoord.rxJitCount h)

private theorem meas_ownJitCount (i j : H) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.ownJitCount i j)) :=
  measurable_pi_apply (DynCoord.ownJitCount i j)

private theorem meas_routeJumpCount (i j : H) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.routeJumpCount i j)) :=
  measurable_pi_apply (DynCoord.routeJumpCount i j)

private theorem meas_hostPauseCells (h : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.hostPauseCells h ph m)) :=
  measurable_pi_apply (DynCoord.hostPauseCells h ph m)

private theorem meas_hostStormCells (h : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.hostStormCells h ph m)) :=
  measurable_pi_apply (DynCoord.hostStormCells h ph m)

private theorem meas_linkPauseCells (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.linkPauseCells i j ph m)) :=
  measurable_pi_apply (DynCoord.linkPauseCells i j ph m)

private theorem meas_outageCells (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.outageCells i j ph m)) :=
  measurable_pi_apply (DynCoord.outageCells i j ph m)

private theorem meas_stormLossCells (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.stormLossCells i j ph m)) :=
  measurable_pi_apply (DynCoord.stormLossCells i j ph m)

private theorem meas_devBiasCells (x : Option (Fin R)) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.devBiasCells x ph m)) :=
  measurable_pi_apply (DynCoord.devBiasCells x ph m)

private theorem meas_macHolCells (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.macHolCells i j ph m)) :=
  measurable_pi_apply (DynCoord.macHolCells i j ph m)

private theorem measurable_logNorm (μ σ : ℝ) : Measurable (PathSample.logNorm μ σ) := by
  unfold PathSample.logNorm; fun_prop

private theorem measurable_hostSwRate (h : H) :
    Measurable fun θ : HyperPaths H R => PathSample.hostSwRate θ h :=
  (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.swHostRateG h))

private theorem measurable_linkSwRate (i j : H) :
    Measurable fun θ : HyperPaths H R => PathSample.linkSwRate θ i j :=
  (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.swLinkRateG i j))

private theorem measurable_hostSwIdxM (Δ : H → ℝ) (h : H) :
    Measurable fun θ : HyperPaths H R => hostSwIdxM θ Δ h :=
  Int.measurable_floor.comp <| measurable_valueAfter_of (meas_swHost h)
    (((measurable_hostSwRate h).mul measurable_const).neg)

private theorem measurable_linkSwIdxM (Δ : H → ℝ) (i j : H) :
    Measurable fun θ : HyperPaths H R => linkSwIdxM θ Δ i j :=
  Int.measurable_floor.comp <| measurable_valueAfter_of (meas_swLink i j)
    (((measurable_linkSwRate i j).mul measurable_const).neg)

private theorem measurable_xiNet (h : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiNet θ h := by
  unfold PathSample.xiNet
  exact (measurable_const.mul (measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R)))).add
    (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet h)))

private theorem measurable_xiOs (h : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiOs θ h :=
  measurable_pi_apply (HyperCoord.xiHostOs h)

private theorem measurable_xiPairNet (i j : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiPairNet θ i j := by
  unfold PathSample.xiPairNet
  exact (measurable_xiNet i).max (measurable_xiNet j)

private theorem measurable_hostGPM (h : H) (idx : Fin 4) :
    Measurable fun p : HyperPaths H R × ℝ => hostGPM p.1 h idx p.2 := by
  unfold hostGPM
  have hgp := (meas_hostModGP (R := R) h idx).comp (measurable_fst : Measurable fun p :
    HyperPaths H R × ℝ => p.1)
  have hτ : Measurable fun p : HyperPaths H R × ℝ =>
      PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.hostModTimeG h idx)) :=
    (measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.hostModTimeG h idx)).comp measurable_fst)
  exact measurable_valueAfter_of hgp (measurable_snd.div hτ)

private theorem measurable_linkGPM (i j : H) (idx : Fin 7) :
    Measurable fun p : HyperPaths H R × ℝ => linkGPM p.1 i j idx p.2 := by
  unfold linkGPM
  have hgp := (meas_linkModGP (R := R) i j idx).comp (measurable_fst : Measurable fun p :
    HyperPaths H R × ℝ => p.1)
  have hτ : Measurable fun p : HyperPaths H R × ℝ =>
      PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.linkModTimeG i j idx)) :=
    (measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.linkModTimeG i j idx)).comp measurable_fst)
  exact measurable_valueAfter_of hgp (measurable_snd.div hτ)

private theorem measurable_softmaxLoad {α : Type*} [MeasurableSpace α] {a : α → Fin 2 → ℝ}
    (ha : ∀ j, Measurable fun x => a x j) (k : Fin 2) :
    Measurable fun x => softmaxLoad (a x) k := by
  unfold softmaxLoad
  have hnum : Measurable fun x => Real.exp (a x k) := Real.continuous_exp.measurable.comp (ha k)
  have hden : Measurable fun x => 1 + ∑ j : Fin 2, Real.exp (a x j) :=
    measurable_const.add (Finset.measurable_sum _ fun j _ =>
      Real.continuous_exp.measurable.comp (ha j))
  exact hnum.div hden

private theorem measurable_hostBlockLoadM (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : HyperPaths H R × ℝ => hostBlockLoadM p.1 h m p.2 k := by
  unfold hostBlockLoadM
  refine measurable_const.mul (measurable_softmaxLoad (fun j => ?_) k)
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiOs p.1 h :=
      (measurable_xiOs h).comp measurable_fst
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.hostRegimeParam h 0 m) :=
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m)).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 1 m)) :=
      measurable_sigmoid.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 1 m)).comp measurable_fst))
    have hd := continuous_tanh.measurable.comp (measurable_hostGPM (R := R) h 0)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)
  · simp only [hj, ↓reduceIte]
    have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiNet p.1 h :=
      (measurable_xiNet h).comp measurable_fst
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.hostRegimeParam h 2 m) :=
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 2 m)).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 3 m)) :=
      measurable_sigmoid.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 3 m)).comp measurable_fst))
    have hd := continuous_tanh.measurable.comp (measurable_hostGPM (R := R) h 1)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)

private theorem measurable_linkBlockLoadM (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : HyperPaths H R × ℝ => linkBlockLoadM p.1 i j m p.2 k := by
  unfold linkBlockLoadM
  refine measurable_const.mul (measurable_softmaxLoad (fun l => ?_) k)
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
      (measurable_xiPairNet i j).comp measurable_fst
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 0 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 0 m)).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 1 m)) :=
      measurable_sigmoid.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 1 m)).comp measurable_fst))
    have hd := continuous_tanh.measurable.comp (measurable_linkGPM (R := R) i j 0)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)
  · simp only [hl, ↓reduceIte]
    have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
      (measurable_xiPairNet i j).comp measurable_fst
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 2 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 2 m)).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 3 m)) :=
      measurable_sigmoid.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 3 m)).comp measurable_fst))
    have hd := continuous_tanh.measurable.comp (measurable_linkGPM (R := R) i j 1)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)

private theorem measurable_twoPhaseRate {α : Type*} [MeasurableSpace α]
    {w m1 m2 bl : α → ℝ} (hw : Measurable w) (hm1 : Measurable m1) (hm2 : Measurable m2)
    (hbl : Measurable bl) (ph : Fin 2) :
    Measurable fun x =>
      (if ph = 0 then w x else 1 - w x) * bl x / (w x * m1 x + (1 - w x) * m2 x) := by
  have hnum : Measurable fun x => (if ph = 0 then w x else 1 - w x) * bl x := by
    by_cases h : ph = 0
    · simp only [h, ↓reduceIte]; exact hw.mul hbl
    · simp only [h, ↓reduceIte]; exact (measurable_const.sub hw).mul hbl
  have hden : Measurable fun x => w x * m1 x + (1 - w x) * m2 x :=
    (hw.mul hm1).add ((measurable_const.sub hw).mul hm2)
  exact hnum.div hden

private theorem measurable_hostPauseRateM (h : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => hostPauseRateM p.1 h ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiOs p.1 h :=
    (measurable_xiOs h).comp measurable_fst
  refine measurable_twoPhaseRate ?_ ?_ ?_ (measurable_hostBlockLoadM h m 0) ph
  · exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.hostRegimeParam h 6 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m)).comp measurable_fst)))

private theorem measurable_hostStormRateM (h : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => hostStormRateM p.1 h ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiNet p.1 h :=
    (measurable_xiNet h).comp measurable_fst
  refine measurable_twoPhaseRate ?_ ?_ ?_ (measurable_hostBlockLoadM h m 1) ph
  · exact measurable_sigmoid.comp
      ((measurable_const.sub (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 9 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 7 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 8 m)).comp measurable_fst)))

private theorem measurable_linkPauseRateM (i j : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => linkPauseRateM p.1 i j ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet i j).comp measurable_fst
  refine measurable_twoPhaseRate ?_ ?_ ?_ (measurable_linkBlockLoadM i j m 0) ph
  · exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 6 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 4 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 5 m)).comp measurable_fst)))

private theorem measurable_outageRateM (i j : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => outageRateM p.1 i j ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet i j).comp measurable_fst
  refine measurable_twoPhaseRate ?_ ?_ ?_ (measurable_linkBlockLoadM i j m 1) ph
  · exact measurable_sigmoid.comp
      ((measurable_const.sub (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 9 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 7 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 8 m)).comp measurable_fst)))

private theorem measurable_stormLossRateM (i j : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => stormLossRateM p.1 i j ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet i j).comp measurable_fst
  have hbl : Measurable fun p : HyperPaths H R × ℝ => stormLossLoadM p.1 i j m p.2 := by
    unfold stormLossLoadM
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 10 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 10 m)).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 11 m)) :=
      measurable_sigmoid.comp (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 11 m)).comp measurable_fst))
    have hd := continuous_tanh.measurable.comp (measurable_linkGPM (R := R) i j 2)
    exact measurable_const.mul (measurable_sigmoid.comp
      (((measurable_const.add (measurable_const.mul ha)).add
        (measurable_const.mul hb)).add (hc.mul hd)))
  refine measurable_twoPhaseRate ?_ ?_ ?_ hbl ph
  · exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 14 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 12 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 13 m)).comp measurable_fst)))

private theorem measurable_macHolRate (i j : H) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => macHolRate p.1 i j m p.2 := by
  unfold macHolRate PathSample.macHolLoad PathSample.macHolMean
  have hload : Measurable fun p : HyperPaths H R × ℝ =>
      (1 / 4 : ℝ) * sigmoid (-12 + 3 * PathSample.xiPairNet p.1 i j
        + (2 / 5) * p.1 (.linkMacHolParam i j 0 m)) :=
    measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).comp
        measurable_fst))).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkMacHolParam i j 0 m)).comp measurable_fst))))
  have hmean : Measurable fun p : HyperPaths H R × ℝ =>
      2 * PathSample.logNorm (Real.log (5 / 1000)) (3 / 5) (p.1 (.linkMacHolParam i j 1 m)) :=
    measurable_const.mul ((measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.linkMacHolParam i j 1 m)).comp measurable_fst))
  exact hload.div hmean

private theorem measurable_devBiasRate (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => devBiasRate dep p.1 x m p.2 := by
  unfold devBiasRate PathSample.devBiasLoad PathSample.devBiasMean
  have hload : Measurable fun p : HyperPaths H R × ℝ =>
      (1 / 4 : ℝ) * sigmoid (-11 + (3 / 2) * PathSample.xiOs p.1 (PathSample.devHost dep x)
        + (2 / 5) * p.1 (.devBiasParam x 0 m)) :=
    measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiHostOs (PathSample.devHost dep x))).comp
          measurable_fst))).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.devBiasParam x 0 m)).comp measurable_fst))))
  have hmean : Measurable fun p : HyperPaths H R × ℝ =>
      2 * PathSample.logNorm (Real.log 2) (1 / 2) (p.1 (.devBiasParam x 1 m)) :=
    measurable_const.mul ((measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.devBiasParam x 1 m)).comp measurable_fst))
  exact hload.div hmean

private theorem measurable_cumIntensityM_host {rate : HyperPaths H R → ℤ → ℝ}
    (hr : ∀ m, Measurable fun θ => rate θ m) (h : H) (t : Time) :
    Measurable fun θ : HyperPaths H R =>
      cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) (rate θ) t := by
  unfold cumIntensityM
  refine measurable_intervalIntegral_prod ?_ 0 t
  have hsw := (meas_swHost (R := R) h).comp (measurable_fst : Measurable fun p :
    HyperPaths H R × ℝ => p.1)
  have hreg : Measurable fun p : HyperPaths H R × ℝ =>
      regimeIdxM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h) p.2 :=
    Int.measurable_floor.comp <| measurable_valueAfter_of hsw
      (((measurable_hostSwRate h).comp measurable_fst).mul measurable_snd)
  have heval : Measurable fun q : HyperPaths H R × ℤ => rate q.1 q.2 :=
    measurable_from_prod_countable_left fun m => hr m
  exact measurable_comp_prod heval measurable_fst hreg

private theorem measurable_cumIntensityM_link {rate : HyperPaths H R → ℤ → ℝ}
    (hr : ∀ m, Measurable fun θ => rate θ m) (i j : H) (t : Time) :
    Measurable fun θ : HyperPaths H R =>
      cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) (rate θ) t := by
  unfold cumIntensityM
  refine measurable_intervalIntegral_prod ?_ 0 t
  have hsw := (meas_swLink (R := R) i j).comp (measurable_fst : Measurable fun p :
    HyperPaths H R × ℝ => p.1)
  have hreg : Measurable fun p : HyperPaths H R × ℝ =>
      regimeIdxM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j) p.2 :=
    Int.measurable_floor.comp <| measurable_valueAfter_of hsw
      (((measurable_linkSwRate i j).comp measurable_fst).mul measurable_snd)
  have heval : Measurable fun q : HyperPaths H R × ℤ => rate q.1 q.2 :=
    measurable_from_prod_countable_left fun m => hr m
  exact measurable_comp_prod heval measurable_fst hreg

private theorem measurable_regimeCumIntensityM_host {rate : HyperPaths H R → ℤ → Time → ℝ}
    (hr : ∀ m, Measurable fun p : HyperPaths H R × ℝ => rate p.1 m p.2) (h : H) (m : ℤ) (t : Time) :
    Measurable fun θ : HyperPaths H R =>
      regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) (rate θ) m t := by
  unfold regimeCumIntensityM
  refine measurable_intervalIntegral_prod ?_ 0 t
  have hsw := (meas_swHost (R := R) h).comp (measurable_fst : Measurable fun p :
    HyperPaths H R × ℝ => p.1)
  have hreg : Measurable fun p : HyperPaths H R × ℝ =>
      regimeIdxM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h) p.2 :=
    Int.measurable_floor.comp <| measurable_valueAfter_of hsw
      (((measurable_hostSwRate h).comp measurable_fst).mul measurable_snd)
  exact Measurable.ite (hreg (measurableSet_singleton m)) (hr m) measurable_const

private theorem measurable_regimeCumIntensityM_link {rate : HyperPaths H R → ℤ → Time → ℝ}
    (hr : ∀ m, Measurable fun p : HyperPaths H R × ℝ => rate p.1 m p.2)
    (i j : H) (m : ℤ) (t : Time) :
    Measurable fun θ : HyperPaths H R =>
      regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) (rate θ) m t := by
  unfold regimeCumIntensityM
  refine measurable_intervalIntegral_prod ?_ 0 t
  have hsw := (meas_swLink (R := R) i j).comp (measurable_fst : Measurable fun p :
    HyperPaths H R × ℝ => p.1)
  have hreg : Measurable fun p : HyperPaths H R × ℝ =>
      regimeIdxM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j) p.2 :=
    Int.measurable_floor.comp <| measurable_valueAfter_of hsw
      (((measurable_linkSwRate i j).comp measurable_fst).mul measurable_snd)
  exact Measurable.ite (hreg (measurableSet_singleton m)) (hr m) measurable_const

/-- Indicator of dynamic (switching / regime-parameter / modulating-GP) coordinates in
`HyperCoord H R`; its complement consists precisely of the static scalar hyperparameters. -/
def isDynHyper : HyperCoord H R → Bool
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconAmpParam _ _ _
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _
  | .chModGP => true
  | _ => false

/-- Indicator of host/device/link regime-parameter coordinates within `HyperCoord H R`. -/
def isShiftedRegimeParam : HyperCoord H R → Bool
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconAmpParam _ _ _ => true
  | _ => false

/-- Indicator of the 4 jitter/route-jump exponential sequences within `DynCoord H R`. -/
def isDynJitExp : DynCoord H R → Bool
  | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _ | .routeJumpExp _ _ _ => true
  | _ => false

/-- Static scalar hyperparameter coordinate subtype (`Val = PathVal = ℝ`). -/
abbrev StaticHyperCoord (H : Type) (R : ℕ) := {c : HyperCoord H R // isDynHyper c = false}

/-- Dynamic (switching / regime / GP) hyperparameter coordinate subtype. -/
abbrev DynHyperCoord (H : Type) (R : ℕ) := {c : HyperCoord H R // isDynHyper c = true}

/-- Static scalar hyperparameter space (identical in raw and path representations). -/
abbrev StaticHyperPaths (H : Type) (R : ℕ) := (c : StaticHyperCoord H R) → c.1.PathVal

/-- Dynamic (switching / regime / GP) path space. -/
abbrev DynHyperPaths (H : Type) (R : ℕ) := (c : DynHyperCoord H R) → c.1.PathVal

/-- Static scalar raw space. -/
abbrev StaticHyperSpace (H : Type) (R : ℕ) := (c : StaticHyperCoord H R) → c.1.Val

/-- Dynamic (switching / regime / GP) raw space. -/
abbrev DynHyperSpace (H : Type) (R : ℕ) := (c : DynHyperCoord H R) → c.1.Val

/-- Probability measure on static scalar hyperparameters (`PathVal`). -/
def staticHyperPathMeasure : Measure (StaticHyperPaths H R) :=
  Measure.infinitePi fun c : StaticHyperCoord H R => hyperPathLaw c.1

/-- Probability measure on dynamic hyperparameter paths (`PathVal`). -/
def dynHyperPathMeasure : Measure (DynHyperPaths H R) :=
  Measure.infinitePi fun c : DynHyperCoord H R => hyperPathLaw c.1

/-- Probability measure on static scalar hyperparameters (`Val`). -/
def staticHyperMeasure : Measure (StaticHyperSpace H R) :=
  Measure.infinitePi fun c : StaticHyperCoord H R => hyperCoordLaw c.1

/-- Probability measure on dynamic raw hyperparameter coordinates (`Val`). -/
def dynHyperMeasure : Measure (DynHyperSpace H R) :=
  Measure.infinitePi fun c : DynHyperCoord H R => hyperCoordLaw c.1

/-- Conditional probability measure on dynamic hyper-paths and dynamic physical paths given fixed
static hyperparameters. -/
def condPathMeasure : Measure (DynHyperPaths H R × DynPaths H R) :=
  dynHyperPathMeasure.prod dynPathMeasure

/-- Conditional probability measure on raw dynamic hyper-coordinates and raw dynamic physical
processes given fixed static hyperparameters. -/
def condMeasure : Measure (DynHyperSpace H R × DynSpace H R) :=
  dynHyperMeasure.prod dynMeasure

instance isProbabilityMeasure_staticHyperPathMeasure :
    IsProbabilityMeasure (staticHyperPathMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance isProbabilityMeasure_dynHyperPathMeasure :
    IsProbabilityMeasure (dynHyperPathMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance isProbabilityMeasure_staticHyperMeasure :
    IsProbabilityMeasure (staticHyperMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance isProbabilityMeasure_dynHyperMeasure :
    IsProbabilityMeasure (dynHyperMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance isProbabilityMeasure_condPathMeasure :
    IsProbabilityMeasure (condPathMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (dynHyperPathMeasure.prod dynPathMeasure))

instance isProbabilityMeasure_condMeasure :
    IsProbabilityMeasure (condMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (dynHyperMeasure.prod dynMeasure))

/-- Assemble a `HyperPaths` from dynamic hyper-paths `θ_d` and static hyperparameters `θ_s`. -/
def assembleHyper (θ_s : StaticHyperPaths H R) (θ_d : DynHyperPaths H R) : HyperPaths H R :=
  mergePi isDynHyper (θ_d, θ_s)

/-- Assemble a full `PathSpace` from static hyperparameters `θ_s` and conditional dynamic paths. -/
def assemblePaths (θ_s : StaticHyperPaths H R) (q : DynHyperPaths H R × DynPaths H R) :
    PathSpace H R :=
  (assembleHyper θ_s q.1, q.2)

/-- Assemble a raw `UnifiedSpace` from static hyperparameters `θ_s` and conditional raw draws. -/
def assembleRaw (θ_s : StaticHyperSpace H R) (q : DynHyperSpace H R × DynSpace H R) :
    UnifiedSpace H R :=
  (mergePi isDynHyper (q.1, θ_s), q.2)

/-- Extract static scalar hyperparameters from raw `StaticHyperSpace` (`id` on every coord). -/
def extractStaticHyper (θ_s : StaticHyperSpace H R) : StaticHyperPaths H R :=
  fun c => extractHyperCoord c.1 (θ_s c)

/-- Extract dynamic hyper-paths from raw `DynHyperSpace`. -/
def extractDynHyper (θ_d : DynHyperSpace H R) : DynHyperPaths H R :=
  fun c => extractHyperCoord c.1 (θ_d c)

/-- Extract conditional paths from raw `DynHyperSpace × DynSpace`. -/
def extractCond (q : DynHyperSpace H R × DynSpace H R) : DynHyperPaths H R × DynPaths H R :=
  (extractDynHyper q.1, extractDyn q.2)

theorem extractPaths_assembleRaw (θ_s : StaticHyperSpace H R)
    (q : DynHyperSpace H R × DynSpace H R) :
    extractPaths (assembleRaw θ_s q) = assemblePaths (extractStaticHyper θ_s) (extractCond q) := by
  refine Prod.ext ?_ rfl
  funext c
  simp only [extractPaths, assembleRaw, assemblePaths, assembleHyper, extractHyper,
    extractStaticHyper, extractDynHyper, extractCond, mergePi]
  split_ifs <;> rfl

theorem measurable_assembleHyper :
    Measurable fun p : StaticHyperPaths H R × DynHyperPaths H R => assembleHyper p.1 p.2 :=
  (measurable_mergePi isDynHyper).comp (measurable_snd.prodMk measurable_fst)

theorem measurable_assemblePaths :
    Measurable fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
      assemblePaths p.1 p.2 :=
  (measurable_assembleHyper.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

theorem measurable_assembleRaw :
    Measurable fun p : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
      assembleRaw p.1 p.2 :=
  ((measurable_mergePi isDynHyper).comp
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
    (measurable_snd.comp measurable_snd)

theorem measurable_extractCond : Measurable (extractCond (H := H) (R := R)) :=
  (measurable_pi_iff.mpr fun c : DynHyperCoord H R =>
    (measurable_extractHyperCoord c.1).comp (measurable_pi_apply c)).comp measurable_fst
    |>.prodMk (measurable_extractDyn'.comp measurable_snd)

theorem measurable_extractStaticHyper : Measurable (extractStaticHyper (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c => (measurable_extractHyperCoord c.1).comp (measurable_pi_apply c)

theorem map_extractStaticHyper_eq :
    (staticHyperMeasure (H := H) (R := R)).map extractStaticHyper = staticHyperPathMeasure :=
  Measure.infinitePi_map_pi _ fun c => measurable_extractHyperCoord c.1

theorem map_extractCond_eq :
    (condMeasure (H := H) (R := R)).map extractCond = condPathMeasure := by
  change (dynHyperMeasure.prod dynMeasure).map (Prod.map extractDynHyper extractDyn) = _
  have hm1 : Measurable (extractDynHyper (H := H) (R := R)) :=
    measurable_pi_iff.mpr fun c => (measurable_extractHyperCoord c.1).comp (measurable_pi_apply c)
  have h1 : (dynHyperMeasure (H := H) (R := R)).map extractDynHyper = dynHyperPathMeasure :=
    Measure.infinitePi_map_pi _ fun c => measurable_extractHyperCoord c.1
  rw [← Measure.map_prod_map _ _ hm1 measurable_extractDyn', h1, map_extractDyn_eq]
  rfl

private theorem map_reassoc_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    (μ.prod (ν.prod ρ)).map (fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2))
      = (ν.prod μ).prod ρ := by
  have hem : Measurable fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2) :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hem (MeasurableSet.prod hs ht),
    Measure.prod_apply (hem (MeasurableSet.prod hs ht))]
  have hinner' : ∀ a : α, (ν.prod ρ) ((fun q : β × γ => ((q.1, a), q.2)) ⁻¹' (s ×ˢ t))
      = (∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) (b, a) ∂ν) * ρ t := by
    intro a
    have hset : ((fun q : β × γ => ((q.1, a), q.2)) ⁻¹' (s ×ˢ t))
        = ((fun b : β => (b, a)) ⁻¹' s) ×ˢ t := by
      ext ⟨b, c⟩; simp
    rw [hset, Measure.prod_prod]
    congr 1
    rw [← lintegral_indicator_one (measurable_prodMk_right hs)]
    refine lintegral_congr fun b => ?_
    by_cases h : (b, a) ∈ s <;> simp [h]
  simp_rw [show ∀ a, Prod.mk a ⁻¹' ((fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2)) ⁻¹' (s ×ˢ t))
      = (fun q : β × γ => ((q.1, a), q.2)) ⁻¹' (s ×ˢ t) from fun _ => rfl, hinner']
  have hmind : Measurable fun p : α × β => s.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, p.1) :=
    (measurable_const.indicator hs).comp measurable_swap
  rw [lintegral_mul_const _ hmind.lintegral_prod_right']
  congr 1
  rw [lintegral_lintegral_swap hmind.aemeasurable]
  rw [Measure.prod_apply hs]
  refine lintegral_congr fun b => ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
  refine lintegral_congr fun a => ?_
  by_cases h : (b, a) ∈ s <;> simp [h]

theorem map_assemblePaths_eq :
    (staticHyperPathMeasure.prod condPathMeasure).map
      (fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
        assemblePaths p.1 p.2)
      = pathMeasure := by
  unfold pathMeasure condPathMeasure hyperPathMeasure staticHyperPathMeasure dynHyperPathMeasure
  have hm := infinitePi_merge_mp (hyperPathLaw (H := H) (R := R)) isDynHyper
  let e : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R)
      → (DynHyperPaths H R × StaticHyperPaths H R) × DynPaths H R :=
    fun p => ((p.2.1, p.1), p.2.2)
  have hem : Measurable e :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomp : (fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
        assemblePaths p.1 p.2)
      = Prod.map (mergePi isDynHyper) id ∘ e := rfl
  rw [hcomp, ← Measure.map_map ((measurable_mergePi isDynHyper).prodMap measurable_id) hem,
    map_reassoc_swap, ← Measure.map_prod_map _ _ (measurable_mergePi isDynHyper) measurable_id,
    hm.map_eq, Measure.map_id]

theorem map_assembleRaw_eq :
    (staticHyperMeasure.prod condMeasure).map
      (fun p : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw p.1 p.2)
      = unifiedMeasure := by
  unfold unifiedMeasure condMeasure hyperMeasure staticHyperMeasure dynHyperMeasure
  have hm := infinitePi_merge_mp (hyperCoordLaw (H := H) (R := R)) isDynHyper
  let e : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R)
      → (DynHyperSpace H R × StaticHyperSpace H R) × DynSpace H R :=
    fun p => ((p.2.1, p.1), p.2.2)
  have hem : Measurable e :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomp : (fun p : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw p.1 p.2)
      = Prod.map (mergePi isDynHyper) id ∘ e := rfl
  rw [hcomp, ← Measure.map_map ((measurable_mergePi isDynHyper).prodMap measurable_id) hem,
    map_reassoc_swap, ← Measure.map_prod_map _ _ (measurable_mergePi isDynHyper) measurable_id,
    hm.map_eq, Measure.map_id]

/-! ### Measurable shifts `shiftHyperPathsM`, `shiftDynPathsM`, `shiftPathsM` -/

/-- Step H1: measurable re-indexing of host/device/link regime parameters. -/
def shiftHyperStep1 (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) : HyperPaths H R
  | .hostRegimeParam h idx m => θ (.hostRegimeParam h idx (m + hostSwIdxM θ Δ h))
  | .devRegimeParam x idx m =>
      θ (.devRegimeParam x idx (m + hostSwIdxM θ Δ (PathSample.devHost dep x)))
  | .linkRegimeParam i j idx m => θ (.linkRegimeParam i j idx (m + linkSwIdxM θ Δ i j))
  | .devBiasParam x idx m =>
      θ (.devBiasParam x idx (m + hostSwIdxM θ Δ (PathSample.devHost dep x)))
  | .linkMacHolParam i j idx m => θ (.linkMacHolParam i j idx (m + linkSwIdxM θ Δ i j))
  | .linkBeaconAmpParam i j m => θ (.linkBeaconAmpParam i j (m + linkSwIdxM θ Δ i j))
  | c => θ c

/-- Step H2: measurable time-shifting of switch counts and modulating GPs (using `valueAfter`). -/
def shiftHyperStep2 (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) : HyperPaths H R
  | .swHostCells h => fun u =>
      valueAfter (θ (.swHostCells h)) (u - PathSample.hostSwRate θ h * Δ h)
        - valueAfter (θ (.swHostCells h)) (-(PathSample.hostSwRate θ h * Δ h))
  | .swLinkCells i j => fun u =>
      valueAfter (θ (.swLinkCells i j)) (u - PathSample.linkSwRate θ i j * Δ i)
        - valueAfter (θ (.swLinkCells i j)) (-(PathSample.linkSwRate θ i j * Δ i))
  | .hostModGP h idx => fun u =>
      valueAfter (θ (.hostModGP h idx))
        (u - Δ h / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)))
  | .linkModGP i j idx => fun u =>
      valueAfter (θ (.linkModGP i j idx))
        (u - Δ i / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.linkModTimeG i j idx)))
  | .devModGP x idx => fun u =>
      valueAfter (θ (.devModGP x idx))
        (u - Δ (PathSample.devHost dep x)
          / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.devModTimeG x idx)))
  | c => θ c

/-- Jointly measurable version of `shiftHyperPaths`, equal to `shiftHyperPaths` on all
right-continuous paths. -/
def shiftHyperPathsM (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) : HyperPaths H R :=
  shiftHyperStep2 dep Δ (shiftHyperStep1 dep Δ θ)

/-- Step D1: measurable re-indexing of the 4 jitter/route-jump exponential sequences. -/
def shiftDynStep1 (Δ : H → ℝ) (θ : HyperPaths H R) (ω : DynPaths H R) : DynPaths H R
  | .txJitExp h n =>
      let c := cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.txJitRate θ h) (-Δ h)
      ω (.txJitExp h (n + ⌊valueAfter (ω (.txJitCount h)) c⌋))
  | .rxJitExp h n =>
      let c := cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.rxJitRate θ h) (-Δ h)
      ω (.rxJitExp h (n + ⌊valueAfter (ω (.rxJitCount h)) c⌋))
  | .ownJitExp i j n =>
      let c := cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.ownJitRate θ i j) (-Δ i)
      ω (.ownJitExp i j (n + ⌊valueAfter (ω (.ownJitCount i j)) c⌋))
  | .routeJumpExp i j n =>
      let c := cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.routeJumpRate θ i j) (-Δ i)
      ω (.routeJumpExp i j (n + ⌊valueAfter (ω (.routeJumpCount i j)) c⌋))
  | c => ω c

/-- Step D2: measurable time/index shifting of wander GPs, redraw counts, and Cox cell families
(leaving `pairSplitG`, `hostOffsetG`, `devStartG`, and all other coordinates untouched). -/
def shiftDynStep2 (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) (ω : DynPaths H R) :
    DynPaths H R
  | .hostWanderGP h k => fun u =>
      valueAfter (ω (.hostWanderGP h k)) (u - Δ h / PathSample.hostWanderTime θ h k)
  | .devWanderGP x k => fun u =>
      valueAfter (ω (.devWanderGP x k))
        (u - Δ (PathSample.devHost dep x) / PathSample.devWanderTime θ x k)
  | .devReportGP x => fun u =>
      valueAfter (ω (.devReportGP x))
        (u - Δ (PathSample.devHost dep x)
          / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x)))
  | .devQuantU x b =>
      Int.fract (ω (.devQuantU x b) - Δ (PathSample.devHost dep x)
        / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x)))
  | .txJitCount h => fun v =>
      let c := cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.txJitRate θ h) (-Δ h)
      valueAfter (ω (.txJitCount h)) (v + c) - valueAfter (ω (.txJitCount h)) c
  | .rxJitCount h => fun v =>
      let c := cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.rxJitRate θ h) (-Δ h)
      valueAfter (ω (.rxJitCount h)) (v + c) - valueAfter (ω (.rxJitCount h)) c
  | .ownJitCount i j => fun v =>
      let c := cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.ownJitRate θ i j) (-Δ i)
      valueAfter (ω (.ownJitCount i j)) (v + c) - valueAfter (ω (.ownJitCount i j)) c
  | .routeJumpCount i j => fun v =>
      let c := cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.routeJumpRate θ i j) (-Δ i)
      valueAfter (ω (.routeJumpCount i j)) (v + c) - valueAfter (ω (.routeJumpCount i j)) c
  | .hostPauseCells h ph m => fun v =>
      let m' := m + hostSwIdxM θ Δ h
      let c := regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (hostPauseRateM θ h ph) m' (-Δ h)
      valueAfter (ω (.hostPauseCells h ph m')) (v + c)
        - valueAfter (ω (.hostPauseCells h ph m')) c
  | .hostStormCells h ph m => fun v =>
      let m' := m + hostSwIdxM θ Δ h
      let c := regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (hostStormRateM θ h ph) m' (-Δ h)
      valueAfter (ω (.hostStormCells h ph m')) (v + c)
        - valueAfter (ω (.hostStormCells h ph m')) c
  | .linkPauseCells i j ph m => fun v =>
      let m' := m + linkSwIdxM θ Δ i j
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (linkPauseRateM θ i j ph) m' (-Δ i)
      valueAfter (ω (.linkPauseCells i j ph m')) (v + c)
        - valueAfter (ω (.linkPauseCells i j ph m')) c
  | .outageCells i j ph m => fun v =>
      let m' := m + linkSwIdxM θ Δ i j
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outageRateM θ i j ph) m' (-Δ i)
      valueAfter (ω (.outageCells i j ph m')) (v + c)
        - valueAfter (ω (.outageCells i j ph m')) c
  | .stormLossCells i j ph m => fun v =>
      let m' := m + linkSwIdxM θ Δ i j
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (stormLossRateM θ i j ph) m' (-Δ i)
      valueAfter (ω (.stormLossCells i j ph m')) (v + c)
        - valueAfter (ω (.stormLossCells i j ph m')) c
  | .devBiasCells x ph m => fun v =>
      let h := PathSample.devHost dep x
      let m' := m + hostSwIdxM θ Δ h
      let c := regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (devBiasRate dep θ x) m' (-Δ h)
      valueAfter (ω (.devBiasCells x ph m')) (v + c)
        - valueAfter (ω (.devBiasCells x ph m')) c
  | .macHolCells i j ph m => fun v =>
      let m' := m + linkSwIdxM θ Δ i j
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (macHolRate θ i j) m' (-Δ i)
      valueAfter (ω (.macHolCells i j ph m')) (v + c)
        - valueAfter (ω (.macHolCells i j ph m')) c
  | .linkBeaconPhaseU i j =>
      Int.fract (ω (.linkBeaconPhaseU i j) - Δ i / PathSample.beaconPeriod θ i j)
  | c => ω c

/-- Jointly measurable version of `shiftDynPaths`, equal to `shiftDynPaths` on all
right-continuous paths. -/
def shiftDynPathsM (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) (ω : DynPaths H R) :
    DynPaths H R :=
  shiftDynStep2 dep Δ θ (shiftDynStep1 Δ θ ω)

/-- Jointly measurable time/index shift of all non-`(pairSplitG, hostOffsetG, devStartG)`
coordinates on `PathSpace H R`. -/
def shiftPathsM (dep : Deployment H R) (Δ : H → ℝ) (p : PathSpace H R) : PathSpace H R :=
  (shiftHyperPathsM dep Δ p.1, shiftDynPathsM dep Δ p.1 p.2)

/-- Conditional version of `shiftPathsM` on `DynHyperPaths × DynPaths` for fixed static
hyperparameters `θ_s`. -/
def shiftCondPathsM (dep : Deployment H R) (Δ : H → ℝ) (θ_s : StaticHyperPaths H R)
    (q : DynHyperPaths H R × DynPaths H R) : DynHyperPaths H R × DynPaths H R :=
  (fun c => shiftHyperPathsM dep Δ (assembleHyper θ_s q.1) c.1,
    shiftDynPathsM dep Δ (assembleHyper θ_s q.1) q.2)

private theorem shiftHyperPathsM_static (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R)
    (c : HyperCoord H R) (hc : isDynHyper c = false) :
    shiftHyperPathsM dep Δ θ c = θ c := by
  cases c <;> simp [isDynHyper] at hc <;> rfl

theorem assemblePaths_shiftCondPathsM (dep : Deployment H R) (Δ : H → ℝ)
    (θ_s : StaticHyperPaths H R) (q : DynHyperPaths H R × DynPaths H R) :
    assemblePaths θ_s (shiftCondPathsM dep Δ θ_s q)
      = shiftPathsM dep Δ (assemblePaths θ_s q) := by
  refine Prod.ext ?_ rfl
  funext c
  simp only [assemblePaths, assembleHyper, shiftCondPathsM, shiftPathsM, mergePi]
  by_cases h : isDynHyper c = true
  · simp [h]
  · have hf : isDynHyper c = false := Bool.eq_false_iff.mpr h
    simp only [h]
    rw [shiftHyperPathsM_static dep Δ _ c hf]
    simp [mergePi, h]

/-! ### Agreement of measurable shifts with `shiftHyperPaths` / `shiftDynPaths` -/

/-- Right-continuity of every path-valued coordinate in `(θ, ω)`. -/
structure PathsRightCont (θ : HyperPaths H R) (ω : DynPaths H R) : Prop where
  swHost_rc : ∀ h t, ContinuousWithinAt (θ (.swHostCells h)) (Set.Ici t) t
  swLink_rc : ∀ i j t, ContinuousWithinAt (θ (.swLinkCells i j)) (Set.Ici t) t
  hostMod_rc : ∀ h idx t, ContinuousWithinAt (θ (.hostModGP h idx)) (Set.Ici t) t
  linkMod_rc : ∀ i j idx t, ContinuousWithinAt (θ (.linkModGP i j idx)) (Set.Ici t) t
  devMod_rc : ∀ x idx t, ContinuousWithinAt (θ (.devModGP x idx)) (Set.Ici t) t
  hostWander_rc : ∀ h k t, ContinuousWithinAt (ω (.hostWanderGP h k)) (Set.Ici t) t
  devWander_rc : ∀ x k t, ContinuousWithinAt (ω (.devWanderGP x k)) (Set.Ici t) t
  devReport_rc : ∀ x t, ContinuousWithinAt (ω (.devReportGP x)) (Set.Ici t) t
  txJit_rc : ∀ h t, ContinuousWithinAt (ω (.txJitCount h)) (Set.Ici t) t
  rxJit_rc : ∀ h t, ContinuousWithinAt (ω (.rxJitCount h)) (Set.Ici t) t
  ownJit_rc : ∀ i j t, ContinuousWithinAt (ω (.ownJitCount i j)) (Set.Ici t) t
  routeJmp_rc : ∀ i j t, ContinuousWithinAt (ω (.routeJumpCount i j)) (Set.Ici t) t
  hostPause_rc : ∀ h ph m t, ContinuousWithinAt (ω (.hostPauseCells h ph m)) (Set.Ici t) t
  hostStorm_rc : ∀ h ph m t, ContinuousWithinAt (ω (.hostStormCells h ph m)) (Set.Ici t) t
  linkPause_rc : ∀ i j ph m t, ContinuousWithinAt (ω (.linkPauseCells i j ph m)) (Set.Ici t) t
  outage_rc : ∀ i j ph m t, ContinuousWithinAt (ω (.outageCells i j ph m)) (Set.Ici t) t
  stormLoss_rc : ∀ i j ph m t, ContinuousWithinAt (ω (.stormLossCells i j ph m)) (Set.Ici t) t
  devBias_rc : ∀ x ph m t, ContinuousWithinAt (ω (.devBiasCells x ph m)) (Set.Ici t) t
  macHol_rc : ∀ i j ph m t, ContinuousWithinAt (ω (.macHolCells i j ph m)) (Set.Ici t) t

theorem extractRightCont (θ : HyperSpace H R) (ω : DynSpace H R) :
    PathsRightCont (extractHyper θ) (extractDyn ω) where
  swHost_rc h t := pausedPath_rightContinuous (θ (.swHostCells h)) t
  swLink_rc i j t := pausedPath_rightContinuous (θ (.swLinkCells i j)) t
  hostMod_rc h idx _ :=
    (continuous_stationaryPath 1 1 (θ (.hostModGP h idx))).continuousAt.continuousWithinAt
  linkMod_rc i j idx _ :=
    (continuous_stationaryPath 1 1 (θ (.linkModGP i j idx))).continuousAt.continuousWithinAt
  devMod_rc x idx _ :=
    (continuous_stationaryPath 1 1 (θ (.devModGP x idx))).continuousAt.continuousWithinAt
  hostWander_rc h k _ :=
    (continuous_stationaryPath 1 1 (ω (.hostWanderGP h k))).continuousAt.continuousWithinAt
  devWander_rc x k _ :=
    (continuous_stationaryPath 1 1 (ω (.devWanderGP x k))).continuousAt.continuousWithinAt
  devReport_rc x _ :=
    (continuous_stationaryPath 1 1 (ω (.devReportGP x))).continuousAt.continuousWithinAt
  txJit_rc h t := pausedPath_rightContinuous (ω (.txJitCount h)) t
  rxJit_rc h t := pausedPath_rightContinuous (ω (.rxJitCount h)) t
  ownJit_rc i j t := pausedPath_rightContinuous (ω (.ownJitCount i j)) t
  routeJmp_rc i j t := pausedPath_rightContinuous (ω (.routeJumpCount i j)) t
  hostPause_rc h ph m t := pausedPath_rightContinuous (ω (.hostPauseCells h ph m)) t
  hostStorm_rc h ph m t := pausedPath_rightContinuous (ω (.hostStormCells h ph m)) t
  linkPause_rc i j ph m t := pausedPath_rightContinuous (ω (.linkPauseCells i j ph m)) t
  outage_rc i j ph m t := pausedPath_rightContinuous (ω (.outageCells i j ph m)) t
  stormLoss_rc i j ph m t := pausedPath_rightContinuous (ω (.stormLossCells i j ph m)) t
  devBias_rc x ph m t := pausedPath_rightContinuous (ω (.devBiasCells x ph m)) t
  macHol_rc i j ph m t := pausedPath_rightContinuous (ω (.macHolCells i j ph m)) t

theorem shiftPathsM_eq_shiftPaths {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (dep : Deployment H R) (Δ : H → ℝ) :
    shiftPathsM dep Δ (θ, ω) = (shiftHyperPaths dep Δ θ, shiftDynPaths dep Δ θ ω) := by
  have hsh : ∀ h, hostSwIdxM θ Δ h = hostSwIdx θ Δ h := fun h => by
    unfold hostSwIdxM hostSwIdx; rw [valueAfter_eq (hrc.swHost_rc h _)]
  have hsl : ∀ i j, linkSwIdxM θ Δ i j = linkSwIdx θ Δ i j := fun i j => by
    unfold linkSwIdxM linkSwIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hrh : ∀ h u, regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) u
      = regimeIdx (θ (.swHostCells h)) (PathSample.hostSwRate θ h) u := fun h u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swHost_rc h _)]
  have hrl : ∀ i j u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun i j u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hgph : ∀ h idx u, hostGPM θ h idx u = PathSample.hostGP θ h idx u := fun h idx u =>
    valueAfter_eq (hrc.hostMod_rc h idx _)
  have hgpl : ∀ i j idx u, linkGPM θ i j idx u = PathSample.linkGP θ i j idx u := fun i j idx u =>
    valueAfter_eq (hrc.linkMod_rc i j idx _)
  have hhp : ∀ h ph, hostPauseRateM θ h ph = hostPauseRate θ h ph := fun h ph => by
    funext m u; unfold hostPauseRateM hostPauseRate hostBlockLoadM PathSample.hostBlockLoad
    simp only [hgph]
    prior_values
  have hhs : ∀ h ph, hostStormRateM θ h ph = hostStormRate θ h ph := fun h ph => by
    funext m u; unfold hostStormRateM hostStormRate hostBlockLoadM PathSample.hostBlockLoad
    simp only [hgph]
    prior_values
  have hlp : ∀ i j ph, linkPauseRateM θ i j ph = linkPauseRate θ i j ph := fun i j ph => by
    funext m u; unfold linkPauseRateM linkPauseRate linkBlockLoadM PathSample.linkBlockLoad
    simp only [hgpl]
    prior_values
  have hou : ∀ i j ph, outageRateM θ i j ph = outRateG θ i j ph := fun i j ph => by
    funext m u; unfold outageRateM outRateG linkBlockLoadM PathSample.linkBlockLoad
    simp only [hgpl]
    prior_values
  have hslr : ∀ i j ph, stormLossRateM θ i j ph = stormLossRate θ i j ph := fun i j ph => by
    funext m u; unfold stormLossRateM stormLossRate stormLossLoadM stormLossLoad
    simp only [hgpl]
  have hcih : ∀ h rate t, cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) rate t
      = cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h) rate t := fun h rate t => by
    unfold cumIntensityM cumIntensity; simp only [hrh]
  have hcil : ∀ i j rate t, cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      rate t = cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) rate t :=
    fun i j rate t => by unfold cumIntensityM cumIntensity; simp only [hrl]
  have hrcih : ∀ h rate m t, regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
      rate m t = regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h) rate m t :=
    fun h rate m t => by unfold regimeCumIntensityM regimeCumIntensity; simp only [hrh]
  have hrcil : ∀ i j rate m t, regimeCumIntensityM (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) rate m t
      = regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) rate m t :=
    fun i j rate m t => by unfold regimeCumIntensityM regimeCumIntensity; simp only [hrl]
  refine Prod.ext ?_ ?_
  · funext c
    cases c with
    | swHostCells h =>
      funext u
      show valueAfter (θ (.swHostCells h)) _ - valueAfter (θ (.swHostCells h)) _ = _
      rw [valueAfter_eq (hrc.swHost_rc h _), valueAfter_eq (hrc.swHost_rc h _)]
      simp [shiftHyperPaths, sub_eq_add_neg]; rfl
    | swLinkCells i j =>
      funext u
      show valueAfter (θ (.swLinkCells i j)) _ - valueAfter (θ (.swLinkCells i j)) _ = _
      rw [valueAfter_eq (hrc.swLink_rc i j _), valueAfter_eq (hrc.swLink_rc i j _)]
      simp [shiftHyperPaths, sub_eq_add_neg]; rfl
    | hostRegimeParam h idx m =>
      show θ (.hostRegimeParam h idx (m + hostSwIdxM θ Δ h)) = _
      rw [hsh]; rfl
    | devRegimeParam x idx m =>
      show θ (.devRegimeParam x idx (m + hostSwIdxM θ Δ (PathSample.devHost dep x))) = _
      rw [hsh]; rfl
    | linkRegimeParam i j idx m =>
      show θ (.linkRegimeParam i j idx (m + linkSwIdxM θ Δ i j)) = _
      rw [hsl]; rfl
    | devBiasParam x idx m =>
      show θ (.devBiasParam x idx (m + hostSwIdxM θ Δ (PathSample.devHost dep x))) = _
      rw [hsh]; rfl
    | linkMacHolParam i j idx m =>
      show θ (.linkMacHolParam i j idx (m + linkSwIdxM θ Δ i j)) = _
      rw [hsl]; rfl
    | linkBeaconAmpParam i j m =>
      show θ (.linkBeaconAmpParam i j (m + linkSwIdxM θ Δ i j)) = _
      rw [hsl]; rfl
    | hostModGP h idx =>
      funext u
      show valueAfter (θ (.hostModGP h idx)) _ = _
      rw [valueAfter_eq (hrc.hostMod_rc h idx _)]
      simp [shiftHyperPaths, sub_eq_add_neg]; rfl
    | linkModGP i j idx =>
      funext u
      show valueAfter (θ (.linkModGP i j idx)) _ = _
      rw [valueAfter_eq (hrc.linkMod_rc i j idx _)]
      simp [shiftHyperPaths, sub_eq_add_neg]; rfl
    | devModGP x idx =>
      funext u
      show valueAfter (θ (.devModGP x idx)) _ = _
      rw [valueAfter_eq (hrc.devMod_rc x idx _)]
      simp [shiftHyperPaths, sub_eq_add_neg]; rfl
    | _ => rfl
  · funext c
    cases c with
    | hostWanderGP h k =>
      funext u
      show valueAfter (ω (.hostWanderGP h k)) _ = _
      rw [valueAfter_eq (hrc.hostWander_rc h k _)]
      simp [shiftDynPaths, PathSample.hostWanderTime, sub_eq_add_neg]
    | devWanderGP x k =>
      funext u
      show valueAfter (ω (.devWanderGP x k)) _ = _
      rw [valueAfter_eq (hrc.devWander_rc x k _)]
      simp [shiftDynPaths, PathSample.devWanderTime, sub_eq_add_neg]
    | devReportGP x =>
      funext u
      show valueAfter (ω (.devReportGP x)) _ = _
      rw [valueAfter_eq (hrc.devReport_rc x _)]
      simp [shiftDynPaths, sub_eq_add_neg]
    | txJitCount h =>
      funext v
      show valueAfter (ω (.txJitCount h)) _ - valueAfter (ω (.txJitCount h)) _ = _
      rw [valueAfter_eq (hrc.txJit_rc h _), valueAfter_eq (hrc.txJit_rc h _), hcih]; rfl
    | txJitExp h n =>
      show ω (.txJitExp h (n + ⌊valueAfter (ω (.txJitCount h)) _⌋)) = _
      rw [valueAfter_eq (hrc.txJit_rc h _), hcih]; rfl
    | rxJitCount h =>
      funext v
      show valueAfter (ω (.rxJitCount h)) _ - valueAfter (ω (.rxJitCount h)) _ = _
      rw [valueAfter_eq (hrc.rxJit_rc h _), valueAfter_eq (hrc.rxJit_rc h _), hcih]; rfl
    | rxJitExp h n =>
      show ω (.rxJitExp h (n + ⌊valueAfter (ω (.rxJitCount h)) _⌋)) = _
      rw [valueAfter_eq (hrc.rxJit_rc h _), hcih]; rfl
    | ownJitCount i j =>
      funext v
      show valueAfter (ω (.ownJitCount i j)) _ - valueAfter (ω (.ownJitCount i j)) _ = _
      rw [valueAfter_eq (hrc.ownJit_rc i j _), valueAfter_eq (hrc.ownJit_rc i j _), hcil]; rfl
    | ownJitExp i j n =>
      show ω (.ownJitExp i j (n + ⌊valueAfter (ω (.ownJitCount i j)) _⌋)) = _
      rw [valueAfter_eq (hrc.ownJit_rc i j _), hcil]; rfl
    | routeJumpCount i j =>
      funext v
      show valueAfter (ω (.routeJumpCount i j)) _ - valueAfter (ω (.routeJumpCount i j)) _ = _
      rw [valueAfter_eq (hrc.routeJmp_rc i j _), valueAfter_eq (hrc.routeJmp_rc i j _), hcil]; rfl
    | routeJumpExp i j n =>
      show ω (.routeJumpExp i j (n + ⌊valueAfter (ω (.routeJumpCount i j)) _⌋)) = _
      rw [valueAfter_eq (hrc.routeJmp_rc i j _), hcil]; rfl
    | hostPauseCells h ph m =>
      funext v
      show valueAfter (ω (.hostPauseCells h ph (m + hostSwIdxM θ Δ h))) _
        - valueAfter (ω (.hostPauseCells h ph (m + hostSwIdxM θ Δ h))) _ = _
      rw [valueAfter_eq (hrc.hostPause_rc h ph _ _), valueAfter_eq (hrc.hostPause_rc h ph _ _),
        hsh, hhp, hrcih]; rfl
    | hostStormCells h ph m =>
      funext v
      show valueAfter (ω (.hostStormCells h ph (m + hostSwIdxM θ Δ h))) _
        - valueAfter (ω (.hostStormCells h ph (m + hostSwIdxM θ Δ h))) _ = _
      rw [valueAfter_eq (hrc.hostStorm_rc h ph _ _), valueAfter_eq (hrc.hostStorm_rc h ph _ _),
        hsh, hhs, hrcih]; rfl
    | linkPauseCells i j ph m =>
      funext v
      show valueAfter (ω (.linkPauseCells i j ph (m + linkSwIdxM θ Δ i j))) _
        - valueAfter (ω (.linkPauseCells i j ph (m + linkSwIdxM θ Δ i j))) _ = _
      rw [valueAfter_eq (hrc.linkPause_rc i j ph _ _), valueAfter_eq (hrc.linkPause_rc i j ph _ _),
        hsl, hlp, hrcil]; rfl
    | outageCells i j ph m =>
      funext v
      show valueAfter (ω (.outageCells i j ph (m + linkSwIdxM θ Δ i j))) _
        - valueAfter (ω (.outageCells i j ph (m + linkSwIdxM θ Δ i j))) _ = _
      rw [valueAfter_eq (hrc.outage_rc i j ph _ _), valueAfter_eq (hrc.outage_rc i j ph _ _),
        hsl, hou, hrcil]; rfl
    | stormLossCells i j ph m =>
      funext v
      show valueAfter (ω (.stormLossCells i j ph (m + linkSwIdxM θ Δ i j))) _
        - valueAfter (ω (.stormLossCells i j ph (m + linkSwIdxM θ Δ i j))) _ = _
      rw [valueAfter_eq (hrc.stormLoss_rc i j ph _ _), valueAfter_eq (hrc.stormLoss_rc i j ph _ _),
        hsl, hslr, hrcil]; rfl
    | devBiasCells x ph m =>
      funext v
      show valueAfter (ω (.devBiasCells x ph (m + hostSwIdxM θ Δ (PathSample.devHost dep x)))) _
        - valueAfter (ω (.devBiasCells x ph (m + hostSwIdxM θ Δ (PathSample.devHost dep x)))) _ = _
      rw [valueAfter_eq (hrc.devBias_rc x ph _ _), valueAfter_eq (hrc.devBias_rc x ph _ _),
        hsh, hrcih]; rfl
    | macHolCells i j ph m =>
      funext v
      show valueAfter (ω (.macHolCells i j ph (m + linkSwIdxM θ Δ i j))) _
        - valueAfter (ω (.macHolCells i j ph (m + linkSwIdxM θ Δ i j))) _ = _
      rw [valueAfter_eq (hrc.macHol_rc i j ph _ _), valueAfter_eq (hrc.macHol_rc i j ph _ _),
        hsl, hrcil]; rfl
    | _ => rfl

/-! ### Measurability of `shiftHyperPathsM`, `shiftDynPathsM`, and `shiftPathsM` -/

theorem measurable_shiftHyperStep1 (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (shiftHyperStep1 dep Δ) := by
  refine measurable_pi_iff.mpr fun c => ?_
  cases c with
  | hostRegimeParam h idx m =>
    have heval : Measurable fun p : HyperPaths H R × ℤ => p.1 (.hostRegimeParam h idx (m + p.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (HyperCoord.hostRegimeParam h idx (m + k))
    exact heval.comp (measurable_id.prodMk (measurable_hostSwIdxM Δ h))
  | devRegimeParam x idx m =>
    have heval : Measurable fun p : HyperPaths H R × ℤ => p.1 (.devRegimeParam x idx (m + p.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (HyperCoord.devRegimeParam x idx (m + k))
    exact heval.comp (measurable_id.prodMk (measurable_hostSwIdxM Δ (PathSample.devHost dep x)))
  | linkRegimeParam i j idx m =>
    have heval : Measurable fun p : HyperPaths H R × ℤ =>
        p.1 (.linkRegimeParam i j idx (m + p.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (HyperCoord.linkRegimeParam i j idx (m + k))
    exact heval.comp (measurable_id.prodMk (measurable_linkSwIdxM Δ i j))
  | devBiasParam x idx m =>
    have heval : Measurable fun p : HyperPaths H R × ℤ => p.1 (.devBiasParam x idx (m + p.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (HyperCoord.devBiasParam x idx (m + k))
    exact heval.comp (measurable_id.prodMk (measurable_hostSwIdxM Δ (PathSample.devHost dep x)))
  | linkMacHolParam i j idx m =>
    have heval : Measurable fun p : HyperPaths H R × ℤ =>
        p.1 (.linkMacHolParam i j idx (m + p.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (HyperCoord.linkMacHolParam i j idx (m + k))
    exact heval.comp (measurable_id.prodMk (measurable_linkSwIdxM Δ i j))
  | linkBeaconAmpParam i j m =>
    have heval : Measurable fun p : HyperPaths H R × ℤ =>
        p.1 (.linkBeaconAmpParam i j (m + p.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (HyperCoord.linkBeaconAmpParam i j (m + k))
    exact heval.comp (measurable_id.prodMk (measurable_linkSwIdxM Δ i j))
  | _ => exact measurable_pi_apply _

theorem measurable_shiftHyperStep2 (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (shiftHyperStep2 dep Δ) := by
  refine measurable_pi_iff.mpr fun c => ?_
  cases c with
  | swHostCells h =>
    dsimp only [shiftHyperStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hr : Measurable fun θ : HyperPaths H R => PathSample.hostSwRate θ h * Δ h :=
      (measurable_hostSwRate h).mul measurable_const
    exact (measurable_valueAfter_of (meas_swHost h) (measurable_const.sub hr)).sub
      (measurable_valueAfter_of (meas_swHost h) hr.neg)
  | swLinkCells i j =>
    dsimp only [shiftHyperStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hr : Measurable fun θ : HyperPaths H R => PathSample.linkSwRate θ i j * Δ i :=
      (measurable_linkSwRate i j).mul measurable_const
    exact (measurable_valueAfter_of (meas_swLink i j) (measurable_const.sub hr)).sub
      (measurable_valueAfter_of (meas_swLink i j) hr.neg)
  | hostModGP h idx =>
    dsimp only [shiftHyperStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hτ : Measurable fun θ : HyperPaths H R =>
        PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)) :=
      (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.hostModTimeG h idx))
    exact measurable_valueAfter_of (meas_hostModGP h idx)
      (measurable_const.sub (measurable_const.div hτ))
  | linkModGP i j idx =>
    dsimp only [shiftHyperStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hτ : Measurable fun θ : HyperPaths H R =>
        PathSample.logNorm (Real.log 120) (3 / 5) (θ (.linkModTimeG i j idx)) :=
      (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.linkModTimeG i j idx))
    exact measurable_valueAfter_of (meas_linkModGP i j idx)
      (measurable_const.sub (measurable_const.div hτ))
  | devModGP x idx =>
    dsimp only [shiftHyperStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hτ : Measurable fun θ : HyperPaths H R =>
        PathSample.logNorm (Real.log 120) (3 / 5) (θ (.devModTimeG x idx)) :=
      (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.devModTimeG x idx))
    exact measurable_valueAfter_of (meas_devModGP x idx)
      (measurable_const.sub (measurable_const.div hτ))
  | _ => exact measurable_pi_apply _

theorem measurable_shiftHyperPathsM (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (shiftHyperPathsM dep Δ) :=
  (measurable_shiftHyperStep2 dep Δ).comp (measurable_shiftHyperStep1 dep Δ)

private theorem measurable_txJitRate (h : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.txJitRate θ h m := by
  unfold PathSample.txJitRate PathSample.logNorm
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiNet h))).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 10 m))))

private theorem measurable_rxJitRate (h : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.rxJitRate θ h m := by
  unfold PathSample.rxJitRate PathSample.logNorm
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiNet h))).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 13 m))))

private theorem measurable_ownJitRate (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.ownJitRate θ i j m := by
  unfold PathSample.ownJitRate PathSample.logNorm
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet i j))).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.linkRegimeParam i j 19 m))))

private theorem measurable_routeJumpRate (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.routeJumpRate θ i j m :=
  (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.linkRegimeParam i j 17 m))

theorem measurable_shiftDynStep1 (Δ : H → ℝ) :
    Measurable fun p : PathSpace H R => shiftDynStep1 Δ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun c => ?_
  cases c with
  | txJitExp h n =>
    dsimp only [shiftDynStep1]
    have hc : Measurable fun p : PathSpace H R =>
        cumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
          (PathSample.txJitRate p.1 h) (-Δ h) :=
      (measurable_cumIntensityM_host (measurable_txJitRate h) h (-Δ h)).comp measurable_fst
    have hcnt := (meas_txJitCount (R := R) h).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    have hk : Measurable fun p : PathSpace H R =>
        ⌊valueAfter (p.2 (.txJitCount h))
          (cumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
            (PathSample.txJitRate p.1 h) (-Δ h))⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_of hcnt hc)
    have heval : Measurable fun q : DynPaths H R × ℤ => q.1 (.txJitExp h (n + q.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (DynCoord.txJitExp h (n + k))
    exact measurable_comp_prod (F := fun ω k => ω (.txJitExp h (n + k))) heval measurable_snd hk
  | rxJitExp h n =>
    dsimp only [shiftDynStep1]
    have hc : Measurable fun p : PathSpace H R =>
        cumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
          (PathSample.rxJitRate p.1 h) (-Δ h) :=
      (measurable_cumIntensityM_host (measurable_rxJitRate h) h (-Δ h)).comp measurable_fst
    have hcnt := (meas_rxJitCount (R := R) h).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    have hk : Measurable fun p : PathSpace H R =>
        ⌊valueAfter (p.2 (.rxJitCount h))
          (cumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
            (PathSample.rxJitRate p.1 h) (-Δ h))⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_of hcnt hc)
    have heval : Measurable fun q : DynPaths H R × ℤ => q.1 (.rxJitExp h (n + q.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (DynCoord.rxJitExp h (n + k))
    exact measurable_comp_prod (F := fun ω k => ω (.rxJitExp h (n + k))) heval measurable_snd hk
  | ownJitExp i j n =>
    dsimp only [shiftDynStep1]
    have hc : Measurable fun p : PathSpace H R =>
        cumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
          (PathSample.ownJitRate p.1 i j) (-Δ i) :=
      (measurable_cumIntensityM_link (measurable_ownJitRate i j) i j (-Δ i)).comp measurable_fst
    have hcnt := (meas_ownJitCount (R := R) i j).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    have hk : Measurable fun p : PathSpace H R =>
        ⌊valueAfter (p.2 (.ownJitCount i j))
          (cumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
            (PathSample.ownJitRate p.1 i j) (-Δ i))⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_of hcnt hc)
    have heval : Measurable fun q : DynPaths H R × ℤ => q.1 (.ownJitExp i j (n + q.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (DynCoord.ownJitExp i j (n + k))
    exact measurable_comp_prod (F := fun ω k => ω (.ownJitExp i j (n + k))) heval measurable_snd hk
  | routeJumpExp i j n =>
    dsimp only [shiftDynStep1]
    have hc : Measurable fun p : PathSpace H R =>
        cumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
          (PathSample.routeJumpRate p.1 i j) (-Δ i) :=
      (measurable_cumIntensityM_link (measurable_routeJumpRate i j) i j (-Δ i)).comp measurable_fst
    have hcnt := (meas_routeJumpCount (R := R) i j).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    have hk : Measurable fun p : PathSpace H R =>
        ⌊valueAfter (p.2 (.routeJumpCount i j))
          (cumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
            (PathSample.routeJumpRate p.1 i j) (-Δ i))⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_of hcnt hc)
    have heval : Measurable fun q : DynPaths H R × ℤ => q.1 (.routeJumpExp i j (n + q.2)) :=
      measurable_from_prod_countable_left fun k =>
        measurable_pi_apply (DynCoord.routeJumpExp i j (n + k))
    exact measurable_comp_prod (F := fun ω k => ω (.routeJumpExp i j (n + k))) heval
      measurable_snd hk
  | _ => exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_shiftDynStep2 (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable fun p : PathSpace H R => shiftDynStep2 dep Δ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun c => ?_
  cases c with
  | hostWanderGP h k =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hτ : Measurable fun p : PathSpace H R => PathSample.hostWanderTime p.1 h k :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.hostWanderTimeG h k)).comp measurable_fst)
    have hw := (meas_hostWanderGP (R := R) h k).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hw (measurable_const.sub (measurable_const.div hτ))
  | devWanderGP x k =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hτ : Measurable fun p : PathSpace H R => PathSample.devWanderTime p.1 x k :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.devWanderTimeG x k)).comp measurable_fst)
    have hw := (meas_devWanderGP (R := R) x k).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hw (measurable_const.sub (measurable_const.div hτ))
  | devReportGP x =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hτ : Measurable fun p : PathSpace H R =>
        PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)) :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.devReportTimeG x)).comp measurable_fst)
    have hw := (meas_devReportGP (R := R) x).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hw (measurable_const.sub (measurable_const.div hτ))
  | devQuantU x b =>
    dsimp only [shiftDynStep2]
    have hq : Measurable fun p : PathSpace H R =>
        PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x)) :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.devQuantStepG x)).comp measurable_fst)
    have hu : Measurable fun p : PathSpace H R => (p.2 (.devQuantU x b) : ℝ) :=
      (measurable_pi_apply (DynCoord.devQuantU x b)).comp measurable_snd
    exact measurable_fract.comp (hu.sub (measurable_const.div hq))
  | txJitCount h =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hc := (measurable_cumIntensityM_host (measurable_txJitRate (R := R) h) h (-Δ h)).comp
      (measurable_fst : Measurable fun p : PathSpace H R => p.1)
    have hw := (meas_txJitCount (R := R) h).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
      (measurable_valueAfter_of hw hc)
  | rxJitCount h =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hc := (measurable_cumIntensityM_host (measurable_rxJitRate (R := R) h) h (-Δ h)).comp
      (measurable_fst : Measurable fun p : PathSpace H R => p.1)
    have hw := (meas_rxJitCount (R := R) h).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
      (measurable_valueAfter_of hw hc)
  | ownJitCount i j =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hc := (measurable_cumIntensityM_link (measurable_ownJitRate (R := R) i j) i j (-Δ i)).comp
      (measurable_fst : Measurable fun p : PathSpace H R => p.1)
    have hw := (meas_ownJitCount (R := R) i j).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
      (measurable_valueAfter_of hw hc)
  | routeJumpCount i j =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun _ => ?_
    have hc := (measurable_cumIntensityM_link (measurable_routeJumpRate (R := R) i j) i j
      (-Δ i)).comp (measurable_fst : Measurable fun p : PathSpace H R => p.1)
    have hw := (meas_routeJumpCount (R := R) i j).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
      (measurable_valueAfter_of hw hc)
  | hostPauseCells h ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
        (hostPauseRateM p.1 h ph) m' (-Δ h)
      valueAfter (p.2 (.hostPauseCells h ph m')) (v + c)
        - valueAfter (p.2 (.hostPauseCells h ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_host (rate := fun θ => hostPauseRateM θ h ph)
          (measurable_hostPauseRateM (R := R) h ph) h (m + k) (-Δ h)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_hostPauseCells (R := R) h ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_hostSwIdxM Δ h).comp measurable_fst)
  | hostStormCells h ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
        (hostStormRateM p.1 h ph) m' (-Δ h)
      valueAfter (p.2 (.hostStormCells h ph m')) (v + c)
        - valueAfter (p.2 (.hostStormCells h ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_host (rate := fun θ => hostStormRateM θ h ph)
          (measurable_hostStormRateM (R := R) h ph) h (m + k) (-Δ h)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_hostStormCells (R := R) h ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_hostSwIdxM Δ h).comp measurable_fst)
  | linkPauseCells i j ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
        (linkPauseRateM p.1 i j ph) m' (-Δ i)
      valueAfter (p.2 (.linkPauseCells i j ph m')) (v + c)
        - valueAfter (p.2 (.linkPauseCells i j ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_link (rate := fun θ => linkPauseRateM θ i j ph)
          (measurable_linkPauseRateM (R := R) i j ph) i j (m + k) (-Δ i)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_linkPauseCells (R := R) i j ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_linkSwIdxM Δ i j).comp measurable_fst)
  | outageCells i j ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
        (outageRateM p.1 i j ph) m' (-Δ i)
      valueAfter (p.2 (.outageCells i j ph m')) (v + c)
        - valueAfter (p.2 (.outageCells i j ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_link (rate := fun θ => outageRateM θ i j ph)
          (measurable_outageRateM (R := R) i j ph) i j (m + k) (-Δ i)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_outageCells (R := R) i j ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_linkSwIdxM Δ i j).comp measurable_fst)
  | stormLossCells i j ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
        (stormLossRateM p.1 i j ph) m' (-Δ i)
      valueAfter (p.2 (.stormLossCells i j ph m')) (v + c)
        - valueAfter (p.2 (.stormLossCells i j ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_link (rate := fun θ => stormLossRateM θ i j ph)
          (measurable_stormLossRateM (R := R) i j ph) i j (m + k) (-Δ i)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_stormLossCells (R := R) i j ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_linkSwIdxM Δ i j).comp measurable_fst)
  | devBiasCells x ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    set h := PathSample.devHost dep x
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swHostCells h)) (PathSample.hostSwRate p.1 h)
        (devBiasRate dep p.1 x) m' (-Δ h)
      valueAfter (p.2 (.devBiasCells x ph m')) (v + c)
        - valueAfter (p.2 (.devBiasCells x ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_host (rate := fun θ => devBiasRate dep θ x)
          (measurable_devBiasRate dep x) h (m + k) (-Δ h)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_devBiasCells (R := R) x ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_hostSwIdxM Δ h).comp measurable_fst)
  | macHolCells i j ph m =>
    dsimp only [shiftDynStep2]
    refine measurable_pi_iff.mpr fun v => ?_
    let F : PathSpace H R → ℤ → ℝ := fun p k =>
      let m' := m + k
      let c := regimeCumIntensityM (p.1 (.swLinkCells i j)) (PathSample.linkSwRate p.1 i j)
        (macHolRate p.1 i j) m' (-Δ i)
      valueAfter (p.2 (.macHolCells i j ph m')) (v + c)
        - valueAfter (p.2 (.macHolCells i j ph m')) c
    have heval : Measurable fun q : PathSpace H R × ℤ => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => by
        have hc := (measurable_regimeCumIntensityM_link (rate := fun θ => macHolRate θ i j)
          (measurable_macHolRate (R := R) i j) i j (m + k) (-Δ i)).comp
          (measurable_fst : Measurable fun p : PathSpace H R => p.1)
        have hw := (meas_macHolCells (R := R) i j ph (m + k)).comp
          (measurable_snd : Measurable fun p : PathSpace H R => p.2)
        exact (measurable_valueAfter_of hw (measurable_const.add hc)).sub
          (measurable_valueAfter_of hw hc)
    exact measurable_comp_prod (F := F) heval measurable_id
      ((measurable_linkSwIdxM Δ i j).comp measurable_fst)
  | linkBeaconPhaseU i j =>
    dsimp only [shiftDynStep2]
    have hper : Measurable fun p : PathSpace H R => PathSample.beaconPeriod p.1 i j :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.linkBeaconPerG i j)).comp measurable_fst)
    have hu : Measurable fun p : PathSpace H R => (p.2 (.linkBeaconPhaseU i j) : ℝ) :=
      (measurable_pi_apply (DynCoord.linkBeaconPhaseU i j)).comp measurable_snd
    exact measurable_fract.comp (hu.sub (measurable_const.div hper))
  | _ => exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_shiftDynPathsM (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable fun p : PathSpace H R => shiftDynPathsM dep Δ p.1 p.2 :=
  measurable_comp_prod (measurable_shiftDynStep2 dep Δ) measurable_fst
    (measurable_shiftDynStep1 Δ)

theorem measurable_shiftPathsM (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (shiftPathsM dep Δ) :=
  ((measurable_shiftHyperPathsM dep Δ).comp measurable_fst).prodMk
    (measurable_shiftDynPathsM dep Δ)

theorem measurable_shiftCondPathsM (dep : Deployment H R) (Δ : H → ℝ)
    (θ_s : StaticHyperPaths H R) :
    Measurable (shiftCondPathsM dep Δ θ_s) := by
  have hass : Measurable fun q : DynHyperPaths H R × DynPaths H R => assembleHyper θ_s q.1 :=
    measurable_comp_prod measurable_assembleHyper measurable_const measurable_fst
  exact (measurable_pi_iff.mpr fun c =>
    (measurable_pi_apply c.1).comp ((measurable_shiftHyperPathsM dep Δ).comp hass)).prodMk
    (measurable_comp_prod (measurable_shiftDynPathsM dep Δ) hass measurable_snd)

/-! ### Exact measure-preservation of `shiftHyperPathsM`, `shiftDynPathsM`, and `shiftPathsM` -/

private theorem mp_shiftDynHyperStep1 (dep : Deployment H R) (Δ : H → ℝ)
    (θ_s : StaticHyperPaths H R) :
    MeasurePreserving
      (fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
        shiftHyperStep1 dep Δ (assembleHyper θ_s θ_d) c.1)
      dynHyperPathMeasure dynHyperPathMeasure := by
  have hTm : Measurable fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
      shiftHyperStep1 dep Δ (assembleHyper θ_s θ_d) c.1 :=
    measurable_pi_iff.mpr fun c => (measurable_pi_apply c.1).comp
      ((measurable_shiftHyperStep1 dep Δ).comp
        (measurable_assembleHyper.comp (measurable_const.prodMk measurable_id)))
  refine infinitePi_triangular_mp _ (fun c : DynHyperCoord H R => isShiftedRegimeParam c.1) hTm
    (fun θ_d c hc => ?_) (fun y => ?_)
  · rcases c with ⟨c, hdyn⟩
    cases c <;> simp [isShiftedRegimeParam] at hc <;> simp [shiftHyperStep1, assembleHyper,
      mergePi, hdyn]
  · let P := fun c : DynHyperCoord H R => isShiftedRegimeParam c.1
    let θ_y (x : (i : {i : DynHyperCoord H R // P i = true}) → i.1.1.PathVal) : HyperPaths H R :=
      assembleHyper θ_s (mergePi P (x, y))
    have hswH : ∀ x h, hostSwIdxM (θ_y x) Δ h
        = ⌊valueAfter (y ⟨⟨.swHostCells h, rfl⟩, rfl⟩)
          (-(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swHostRateG h, rfl⟩) * Δ h))⌋ := by
      intro x h; rfl
    have hswL : ∀ x i j, linkSwIdxM (θ_y x) Δ i j
        = ⌊valueAfter (y ⟨⟨.swLinkCells i j, rfl⟩, rfl⟩)
          (-(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩) * Δ i))⌋ := by
      intro x i j; rfl
    let kh (h : H) : ℤ :=
      ⌊valueAfter (y ⟨⟨.swHostCells h, rfl⟩, rfl⟩)
        (-(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swHostRateG h, rfl⟩) * Δ h))⌋
    let kl (i j : H) : ℤ :=
      ⌊valueAfter (y ⟨⟨.swLinkCells i j, rfl⟩, rfl⟩)
        (-(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩) * Δ i))⌋
    let S := {i : DynHyperCoord H R // P i = true}
    let fwdC : HyperCoord H R → HyperCoord H R
      | .hostRegimeParam h idx m => .hostRegimeParam h idx (m - kh h)
      | .devRegimeParam x idx m => .devRegimeParam x idx (m - kh (PathSample.devHost dep x))
      | .linkRegimeParam i j idx m => .linkRegimeParam i j idx (m - kl i j)
      | .devBiasParam x idx m => .devBiasParam x idx (m - kh (PathSample.devHost dep x))
      | .linkMacHolParam i j idx m => .linkMacHolParam i j idx (m - kl i j)
      | .linkBeaconAmpParam i j m => .linkBeaconAmpParam i j (m - kl i j)
      | c => c
    let invC : HyperCoord H R → HyperCoord H R
      | .hostRegimeParam h idx m => .hostRegimeParam h idx (m + kh h)
      | .devRegimeParam x idx m => .devRegimeParam x idx (m + kh (PathSample.devHost dep x))
      | .linkRegimeParam i j idx m => .linkRegimeParam i j idx (m + kl i j)
      | .devBiasParam x idx m => .devBiasParam x idx (m + kh (PathSample.devHost dep x))
      | .linkMacHolParam i j idx m => .linkMacHolParam i j idx (m + kl i j)
      | .linkBeaconAmpParam i j m => .linkBeaconAmpParam i j (m + kl i j)
      | c => c
    let fwd : S → S := fun ⟨⟨c, hd⟩, hp⟩ =>
      ⟨⟨fwdC c, by cases c <;> exact hd⟩,
        by cases c <;> exact hp⟩
    let inv : S → S := fun ⟨⟨c, hd⟩, hp⟩ =>
      ⟨⟨invC c, by cases c <;> exact hd⟩,
        by cases c <;> exact hp⟩
    let e : S ≃ S :=
      { toFun := fwd
        invFun := inv
        left_inv := fun ⟨⟨c, hd⟩, hp⟩ => Subtype.ext <| Subtype.ext <| by
          cases c <;> simp [fwd, inv, fwdC, invC, sub_add_cancel]
        right_inv := fun ⟨⟨c, hd⟩, hp⟩ => Subtype.ext <| Subtype.ext <| by
          cases c <;> simp [fwd, inv, fwdC, invC, add_sub_cancel_right] }
    have hfm : Measurable fun (x : (i : S) → i.1.1.PathVal) (i : S) =>
        shiftHyperStep1 dep Δ (θ_y x) i.1.1 :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.1).comp
        (hTm.comp ((measurable_mergePi P).comp (measurable_id.prodMk measurable_const)))
    have hval : ∀ j : S, j.1.1.PathVal = (e j).1.1.PathVal := fun ⟨⟨c, _⟩, _⟩ => by
      cases c <;> rfl
    let f : (j : S) → j.1.1.PathVal → (e j).1.1.PathVal := fun j v => (hval j) ▸ v
    refine infinitePi_map_bijective _ hfm e f (fun x j => ?_) (fun j => ?_)
    · rcases j with ⟨⟨c, hd⟩, hp⟩
      cases c with
      | hostRegimeParam h idx m =>
        change θ_y x (.hostRegimeParam h idx (m - kh h + hostSwIdxM (θ_y x) Δ h))
          = x ⟨⟨.hostRegimeParam h idx m, hd⟩, hp⟩
        rw [hswH, sub_add_cancel]; rfl
      | devRegimeParam d idx m =>
        change θ_y x (.devRegimeParam d idx
            (m - kh (PathSample.devHost dep d) + hostSwIdxM (θ_y x) Δ (PathSample.devHost dep d)))
          = x ⟨⟨.devRegimeParam d idx m, hd⟩, hp⟩
        rw [hswH, sub_add_cancel]; rfl
      | linkRegimeParam i j idx m =>
        change θ_y x (.linkRegimeParam i j idx (m - kl i j + linkSwIdxM (θ_y x) Δ i j))
          = x ⟨⟨.linkRegimeParam i j idx m, hd⟩, hp⟩
        rw [hswL, sub_add_cancel]; rfl
      | devBiasParam d idx m =>
        change θ_y x (.devBiasParam d idx
            (m - kh (PathSample.devHost dep d) + hostSwIdxM (θ_y x) Δ (PathSample.devHost dep d)))
          = x ⟨⟨.devBiasParam d idx m, hd⟩, hp⟩
        rw [hswH, sub_add_cancel]; rfl
      | linkMacHolParam i j idx m =>
        change θ_y x (.linkMacHolParam i j idx (m - kl i j + linkSwIdxM (θ_y x) Δ i j))
          = x ⟨⟨.linkMacHolParam i j idx m, hd⟩, hp⟩
        rw [hswL, sub_add_cancel]; rfl
      | linkBeaconAmpParam i j m =>
        change θ_y x (.linkBeaconAmpParam i j (m - kl i j + linkSwIdxM (θ_y x) Δ i j))
          = x ⟨⟨.linkBeaconAmpParam i j m, hd⟩, hp⟩
        rw [hswL, sub_add_cancel]; rfl
      | _ => simp [isShiftedRegimeParam] at hp
    · rcases j with ⟨⟨c, hd⟩, hp⟩
      cases c <;> simp [isShiftedRegimeParam] at hp
      all_goals exact MeasurePreserving.id _

private theorem mp_shiftDynHyperStep2 (dep : Deployment H R) (Δ : H → ℝ)
    (θ_s : StaticHyperPaths H R) :
    MeasurePreserving
      (fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
        shiftHyperStep2 dep Δ (assembleHyper θ_s θ_d) c.1)
      dynHyperPathMeasure dynHyperPathMeasure := by
  have hTm : Measurable fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
      shiftHyperStep2 dep Δ (assembleHyper θ_s θ_d) c.1 :=
    measurable_pi_iff.mpr fun c => (measurable_pi_apply c.1).comp
      ((measurable_shiftHyperStep2 dep Δ).comp
        (measurable_assembleHyper.comp (measurable_const.prodMk measurable_id)))
  let f : (j : DynHyperCoord H R) → j.1.PathVal → j.1.PathVal
    | ⟨.swHostCells h, _⟩ => fun g u =>
        let ℓ := -(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swHostRateG h, rfl⟩) * Δ h)
        valueAfter g (u + ℓ) - valueAfter g ℓ
    | ⟨.swLinkCells i j, _⟩ => fun g u =>
        let ℓ := -(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩) * Δ i)
        valueAfter g (u + ℓ) - valueAfter g ℓ
    | ⟨.hostModGP h idx, _⟩ => fun g u =>
        let ℓ := -(Δ h / PathSample.logNorm (Real.log 120) (3 / 5)
          (θ_s ⟨.hostModTimeG h idx, rfl⟩))
        valueAfter g (u + ℓ)
    | ⟨.linkModGP i j idx, _⟩ => fun g u =>
        let ℓ := -(Δ i / PathSample.logNorm (Real.log 120) (3 / 5)
          (θ_s ⟨.linkModTimeG i j idx, rfl⟩))
        valueAfter g (u + ℓ)
    | ⟨.devModGP x idx, _⟩ => fun g u =>
        let ℓ := -(Δ (PathSample.devHost dep x) / PathSample.logNorm (Real.log 120) (3 / 5)
          (θ_s ⟨.devModTimeG x idx, rfl⟩))
        valueAfter g (u + ℓ)
    | ⟨_, _⟩ => id
  refine infinitePi_map_bijective _ hTm (Equiv.refl _) f (fun x j => ?_) (fun j => ?_)
  · rcases j with ⟨c, hd⟩
    dsimp only [Equiv.refl_apply]
    cases c with
    | swHostCells h => funext u; simp +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, f, shiftHyperStep2, assembleHyper, mergePi, isDynHyper,
        PathSample.hostSwRate, sub_eq_add_neg]
    | swLinkCells i j => funext u; simp +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, f, shiftHyperStep2, assembleHyper, mergePi, isDynHyper,
        PathSample.linkSwRate, sub_eq_add_neg]
    | hostModGP h idx => funext u; simp [f, shiftHyperStep2, assembleHyper, mergePi, isDynHyper,
        sub_eq_add_neg]
    | linkModGP i j idx => funext u; simp [f, shiftHyperStep2, assembleHyper, mergePi, isDynHyper,
        sub_eq_add_neg]
    | devModGP x idx => funext u; simp [f, shiftHyperStep2, assembleHyper, mergePi, isDynHyper,
        sub_eq_add_neg]
    | _ => simp [f, shiftHyperStep2, assembleHyper, mergePi, hd]
  · rcases j with ⟨c, hd⟩
    cases c with
    | swHostCells h => exact pausedPathLaw_mp_shift_sub dirac_one_Iic_zero _
    | swLinkCells i j => exact pausedPathLaw_mp_shift_sub dirac_one_Iic_zero _
    | hostModGP h idx => exact stationaryPathLaw_mp_shift _
    | linkModGP i j idx => exact stationaryPathLaw_mp_shift _
    | devModGP x idx => exact stationaryPathLaw_mp_shift _
    | _ => exact MeasurePreserving.id _

private theorem mp_shiftDynHyperM (dep : Deployment H R) (Δ : H → ℝ)
    (θ_s : StaticHyperPaths H R) :
    MeasurePreserving
      (fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
        shiftHyperPathsM dep Δ (assembleHyper θ_s θ_d) c.1)
      dynHyperPathMeasure dynHyperPathMeasure := by
  have hcomp : (fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
        shiftHyperPathsM dep Δ (assembleHyper θ_s θ_d) c.1)
      = (fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
          shiftHyperStep2 dep Δ (assembleHyper θ_s θ_d) c.1)
        ∘ (fun (θ_d : DynHyperPaths H R) (c : DynHyperCoord H R) =>
          shiftHyperStep1 dep Δ (assembleHyper θ_s θ_d) c.1) := by
    funext θ_d c
    have hass : assembleHyper θ_s (fun d => shiftHyperStep1 dep Δ (assembleHyper θ_s θ_d) d.1)
        = shiftHyperStep1 dep Δ (assembleHyper θ_s θ_d) := by
      funext d
      simp only [assembleHyper, mergePi]
      by_cases h : isDynHyper d = true
      · simp [h]
      · have hf : isDynHyper d = false := Bool.eq_false_iff.mpr h
        cases d <;> simp [isDynHyper] at hf <;> simp [shiftHyperStep1, mergePi, h]
    simp only [Function.comp_apply, shiftHyperPathsM, hass]
  rw [hcomp]
  exact (mp_shiftDynHyperStep2 dep Δ θ_s).comp (mp_shiftDynHyperStep1 dep Δ θ_s)

theorem mp_shiftHyperPathsM (dep : Deployment H R) (Δ : H → ℝ) :
    MeasurePreserving (shiftHyperPathsM dep Δ) hyperPathMeasure hyperPathMeasure :=
  infinitePi_triangular_mp _ isDynHyper (measurable_shiftHyperPathsM dep Δ)
    (fun θ c hc => shiftHyperPathsM_static dep Δ θ c hc)
    (fun θ_s => mp_shiftDynHyperM dep Δ θ_s)

private theorem mp_shiftDynStep1 (Δ : H → ℝ) (θ : HyperPaths H R) :
    MeasurePreserving (shiftDynStep1 Δ θ) dynPathMeasure dynPathMeasure := by
  have hTm : Measurable (shiftDynStep1 Δ θ) :=
    measurable_comp_prod (measurable_shiftDynStep1 Δ) measurable_const measurable_id
  refine infinitePi_triangular_mp _ isDynJitExp hTm (fun ω c hc => ?_) (fun y => ?_)
  · cases c <;> simp [isDynJitExp] at hc <;> rfl
  · let S := {c : DynCoord H R // isDynJitExp c = true}
    let ktx (h : H) : ℤ :=
      ⌊valueAfter (y ⟨.txJitCount h, rfl⟩)
        (cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.txJitRate θ h) (-Δ h))⌋
    let krx (h : H) : ℤ :=
      ⌊valueAfter (y ⟨.rxJitCount h, rfl⟩)
        (cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (PathSample.rxJitRate θ h) (-Δ h))⌋
    let kown (i j : H) : ℤ :=
      ⌊valueAfter (y ⟨.ownJitCount i j, rfl⟩)
        (cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.ownJitRate θ i j) (-Δ i))⌋
    let krt (i j : H) : ℤ :=
      ⌊valueAfter (y ⟨.routeJumpCount i j, rfl⟩)
        (cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (PathSample.routeJumpRate θ i j) (-Δ i))⌋
    let fwdC : DynCoord H R → DynCoord H R
      | .txJitExp h n => .txJitExp h (n - ktx h)
      | .rxJitExp h n => .rxJitExp h (n - krx h)
      | .ownJitExp i j n => .ownJitExp i j (n - kown i j)
      | .routeJumpExp i j n => .routeJumpExp i j (n - krt i j)
      | c => c
    let invC : DynCoord H R → DynCoord H R
      | .txJitExp h n => .txJitExp h (n + ktx h)
      | .rxJitExp h n => .rxJitExp h (n + krx h)
      | .ownJitExp i j n => .ownJitExp i j (n + kown i j)
      | .routeJumpExp i j n => .routeJumpExp i j (n + krt i j)
      | c => c
    let fwd : S → S := fun ⟨c, hp⟩ =>
      ⟨fwdC c, by cases c <;> exact hp⟩
    let inv : S → S := fun ⟨c, hp⟩ =>
      ⟨invC c, by cases c <;> exact hp⟩
    let e : S ≃ S :=
      { toFun := fwd
        invFun := inv
        left_inv := fun ⟨c, _⟩ => Subtype.ext <| by
          cases c <;> simp [fwd, inv, fwdC, invC, sub_add_cancel]
        right_inv := fun ⟨c, _⟩ => Subtype.ext <| by
          cases c <;> simp [fwd, inv, fwdC, invC, add_sub_cancel_right] }
    have hfm : Measurable fun (x : (i : S) → i.1.PathVal) (i : S) =>
        shiftDynStep1 Δ θ (mergePi isDynJitExp (x, y)) i.1 :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.1).comp
        (hTm.comp ((measurable_mergePi isDynJitExp).comp (measurable_id.prodMk measurable_const)))
    have hval : ∀ j : S, j.1.PathVal = (e j).1.PathVal := fun ⟨c, _⟩ => by cases c <;> rfl
    let f : (j : S) → j.1.PathVal → (e j).1.PathVal := fun j v => (hval j) ▸ v
    refine infinitePi_map_bijective _ hfm e f (fun x j => ?_) (fun j => ?_)
    · rcases j with ⟨c, hp⟩
      cases c with
      | txJitExp h n =>
        change mergePi isDynJitExp (x, y) (.txJitExp h (n - ktx h + ktx h)) = x ⟨.txJitExp h n, hp⟩
        rw [sub_add_cancel]; rfl
      | rxJitExp h n =>
        change mergePi isDynJitExp (x, y) (.rxJitExp h (n - krx h + krx h)) = x ⟨.rxJitExp h n, hp⟩
        rw [sub_add_cancel]; rfl
      | ownJitExp i j n =>
        change mergePi isDynJitExp (x, y) (.ownJitExp i j (n - kown i j + kown i j))
          = x ⟨.ownJitExp i j n, hp⟩
        rw [sub_add_cancel]; rfl
      | routeJumpExp i j n =>
        change mergePi isDynJitExp (x, y) (.routeJumpExp i j (n - krt i j + krt i j))
          = x ⟨.routeJumpExp i j n, hp⟩
        rw [sub_add_cancel]; rfl
      | _ => simp [isDynJitExp] at hp
    · rcases j with ⟨c, hp⟩
      cases c <;> simp [isDynJitExp] at hp
      all_goals exact MeasurePreserving.id _

private theorem unitUniform_mp_fract_sub (c : ℝ) :
    MeasurePreserving (fun u : ℝ => Int.fract (u - c)) unitUniform unitUniform := by
  have hm : Measurable (fun u : ℝ => Int.fract (u - c)) :=
    measurable_fract.comp (measurable_id.sub measurable_const)
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS]
  have hvol : ∀ T : Set ℝ, unitUniform T = volume (Set.Ico (0 : ℝ) 1 ∩ T) := fun T => by
    unfold unitUniform
    rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul]
    have hdiff : Set.Ico (0 : ℝ) 1 ∩ T = (Set.Ioo (0 : ℝ) 1 ∩ T) ∪ ({0} ∩ T) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo, Set.mem_union,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, hx⟩
        rcases eq_or_lt_of_le h0 with rfl | h0'
        · exact Or.inr ⟨rfl, hx⟩
        · exact Or.inl ⟨⟨h0', h1⟩, hx⟩
      · rintro (⟨⟨h0, h1⟩, hx⟩ | ⟨rfl, hx⟩)
        · exact ⟨⟨h0.le, h1⟩, hx⟩
        · exact ⟨⟨le_rfl, zero_lt_one⟩, hx⟩
    have h0 : volume ({(0 : ℝ)} ∩ T) = 0 :=
      measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [hdiff]
    exact le_antisymm (measure_mono Set.subset_union_left)
      ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  rw [hvol, hvol]
  set a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfc : ∀ u : ℝ, Int.fract (u - c) = Int.fract (u - a) := fun u => by
    have h1 : u - c = (u - a) + ((-⌊c⌋ : ℤ) : ℝ) := by
      rw [Int.cast_neg]; change u - c = (u - Int.fract c) + -(⌊c⌋ : ℝ); rw [Int.fract]; ring
    rw [h1, Int.fract_add_intCast]
  have hsplitL : Set.Ico (0 : ℝ) 1 ∩ (fun u => Int.fract (u - c)) ⁻¹' S
      = ((fun u => u - a) ⁻¹' (Set.Ico 0 (1 - a) ∩ S))
        ∪ ((fun u => u + (1 - a)) ⁻¹' (Set.Ico (1 - a) 1 ∩ S)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, Set.mem_union, hfc u]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, huS⟩
      by_cases hle : a ≤ u
      · left
        have hf : Int.fract (u - a) = u - a :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf] at huS
        exact ⟨⟨by linarith, by linarith⟩, huS⟩
      · right
        push Not at hle
        have hadd : u - a = (u + (1 - a)) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        have hf : Int.fract (u - a) = u + (1 - a) := by
          rw [hadd, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf] at huS
        exact ⟨⟨by linarith, by linarith⟩, huS⟩
    · rintro (⟨⟨h1, h2⟩, hS'⟩ | ⟨⟨h1, h2⟩, hS'⟩)
      · have hf : Int.fract (u - a) = u - a :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf]; exact ⟨⟨by linarith, by linarith⟩, hS'⟩
      · have hadd : u - a = (u + (1 - a)) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        have hf : Int.fract (u - a) = u + (1 - a) := by
          rw [hadd, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf]; exact ⟨⟨by linarith, by linarith⟩, hS'⟩
  have hdisjL : Disjoint ((fun u => u - a) ⁻¹' (Set.Ico 0 (1 - a) ∩ S))
      ((fun u => u + (1 - a)) ⁻¹' (Set.Ico (1 - a) 1 ∩ S)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => by
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at hu1 hu2; linarith
  have hsplitR : Set.Ico (0 : ℝ) 1 ∩ S
      = (Set.Ico 0 (1 - a) ∩ S) ∪ (Set.Ico (1 - a) 1 ∩ S) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hxS⟩
      by_cases hlt : x < 1 - a
      · exact Or.inl ⟨⟨hx0, hlt⟩, hxS⟩
      · push Not at hlt; exact Or.inr ⟨⟨hlt, hx1⟩, hxS⟩
    · rintro (⟨⟨hx0, hx1⟩, hxS⟩ | ⟨⟨hx0, hx1⟩, hxS⟩) <;> exact ⟨⟨by linarith, by linarith⟩, hxS⟩
  have hdisjR : Disjoint (Set.Ico (0 : ℝ) (1 - a) ∩ S) (Set.Ico (1 - a) 1 ∩ S) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Set.mem_inter_iff, Set.mem_Ico] at hx1 hx2; linarith
  rw [hsplitL, hsplitR,
    measure_union hdisjL ((measurableSet_Ico.inter hS).preimage (measurable_id.add_const _)),
    measure_union hdisjR (measurableSet_Ico.inter hS)]
  have h1 : volume ((fun u => u - a) ⁻¹' (Set.Ico 0 (1 - a) ∩ S))
      = volume (Set.Ico 0 (1 - a) ∩ S) := by
    simpa only [sub_eq_add_neg] using
      MeasureTheory.measure_preimage_add_right volume (-a) (Set.Ico 0 (1 - a) ∩ S)
  have h2 : volume ((fun u => u + (1 - a)) ⁻¹' (Set.Ico (1 - a) 1 ∩ S))
      = volume (Set.Ico (1 - a) 1 ∩ S) :=
    MeasureTheory.measure_preimage_add_right volume (1 - a) (Set.Ico (1 - a) 1 ∩ S)
  rw [h1, h2]

private def dynStep2Fwd (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) :
    DynCoord H R → DynCoord H R
  | .hostPauseCells h ph m => .hostPauseCells h ph (m - hostSwIdxM θ Δ h)
  | .hostStormCells h ph m => .hostStormCells h ph (m - hostSwIdxM θ Δ h)
  | .linkPauseCells i j ph m => .linkPauseCells i j ph (m - linkSwIdxM θ Δ i j)
  | .outageCells i j ph m => .outageCells i j ph (m - linkSwIdxM θ Δ i j)
  | .stormLossCells i j ph m => .stormLossCells i j ph (m - linkSwIdxM θ Δ i j)
  | .devBiasCells x ph m => .devBiasCells x ph (m - hostSwIdxM θ Δ (PathSample.devHost dep x))
  | .macHolCells i j ph m => .macHolCells i j ph (m - linkSwIdxM θ Δ i j)
  | c => c

private def dynStep2Inv (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) :
    DynCoord H R → DynCoord H R
  | .hostPauseCells h ph m => .hostPauseCells h ph (m + hostSwIdxM θ Δ h)
  | .hostStormCells h ph m => .hostStormCells h ph (m + hostSwIdxM θ Δ h)
  | .linkPauseCells i j ph m => .linkPauseCells i j ph (m + linkSwIdxM θ Δ i j)
  | .outageCells i j ph m => .outageCells i j ph (m + linkSwIdxM θ Δ i j)
  | .stormLossCells i j ph m => .stormLossCells i j ph (m + linkSwIdxM θ Δ i j)
  | .devBiasCells x ph m => .devBiasCells x ph (m + hostSwIdxM θ Δ (PathSample.devHost dep x))
  | .macHolCells i j ph m => .macHolCells i j ph (m + linkSwIdxM θ Δ i j)
  | c => c

private def dynStep2Equiv (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) :
    DynCoord H R ≃ DynCoord H R where
  toFun := dynStep2Fwd dep Δ θ
  invFun := dynStep2Inv dep Δ θ
  left_inv c := by cases c <;> simp [dynStep2Fwd, dynStep2Inv, sub_add_cancel]
  right_inv c := by cases c <;> simp [dynStep2Fwd, dynStep2Inv, add_sub_cancel_right]

private def dynStep2CoordMap (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) :
    (j : DynCoord H R) → j.PathVal → (dynStep2Equiv dep Δ θ j).PathVal
  | .hostWanderGP h k => fun g u =>
      valueAfter g (u + -(Δ h / PathSample.hostWanderTime θ h k))
  | .devWanderGP x k => fun g u =>
      valueAfter g (u + -(Δ (PathSample.devHost dep x) / PathSample.devWanderTime θ x k))
  | .devReportGP x => fun g u =>
      valueAfter g (u + -(Δ (PathSample.devHost dep x)
        / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x))))
  | .devQuantU x _ => fun (u : ℝ) =>
      (Int.fract (u - Δ (PathSample.devHost dep x)
        / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))) : ℝ)
  | .txJitCount h => fun g v =>
      let c := cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.txJitRate θ h) (-Δ h)
      valueAfter g (v + c) - valueAfter g c
  | .rxJitCount h => fun g v =>
      let c := cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (PathSample.rxJitRate θ h) (-Δ h)
      valueAfter g (v + c) - valueAfter g c
  | .ownJitCount i j => fun g v =>
      let c := cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.ownJitRate θ i j) (-Δ i)
      valueAfter g (v + c) - valueAfter g c
  | .routeJumpCount i j => fun g v =>
      let c := cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (PathSample.routeJumpRate θ i j) (-Δ i)
      valueAfter g (v + c) - valueAfter g c
  | .hostPauseCells h ph m => fun g v =>
      let c := regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (hostPauseRateM θ h ph) m (-Δ h)
      valueAfter g (v + c) - valueAfter g c
  | .hostStormCells h ph m => fun g v =>
      let c := regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (hostStormRateM θ h ph) m (-Δ h)
      valueAfter g (v + c) - valueAfter g c
  | .linkPauseCells i j ph m => fun g v =>
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (linkPauseRateM θ i j ph) m (-Δ i)
      valueAfter g (v + c) - valueAfter g c
  | .outageCells i j ph m => fun g v =>
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outageRateM θ i j ph) m (-Δ i)
      valueAfter g (v + c) - valueAfter g c
  | .stormLossCells i j ph m => fun g v =>
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (stormLossRateM θ i j ph) m (-Δ i)
      valueAfter g (v + c) - valueAfter g c
  | .devBiasCells x _ m => fun g v =>
      let h := PathSample.devHost dep x
      let c := regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
        (devBiasRate dep θ x) m (-Δ h)
      valueAfter g (v + c) - valueAfter g c
  | .macHolCells i j _ m => fun g v =>
      let c := regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (macHolRate θ i j) m (-Δ i)
      valueAfter g (v + c) - valueAfter g c
  | .linkBeaconPhaseU i j => fun (u : ℝ) =>
      (Int.fract (u - Δ i / PathSample.beaconPeriod θ i j) : ℝ)
  | .pairSplitG _ | .hostNicSplitG _ | .devStartG _ | .hostOffsetG _ | .hostLogRateG _
  | .devLogRateG _ | .devCbExp _ _ | .devOutU _ _ | .devOutJumpG _ _
  | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _ | .pktJitExp _ _ _
  | .routeJumpExp _ _ _ | .pktMacU _ _ _ | .pktMacExp _ _ _ | .pktDropU _ _ _
  | .chStormCells _ _ => id

private theorem shiftDynStep2_eq_coordMap (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R)
    (x : DynPaths H R) (j : DynCoord H R) :
    shiftDynStep2 dep Δ θ x (dynStep2Equiv dep Δ θ j) = dynStep2CoordMap dep Δ θ j (x j) := by
  cases j with
  | hostWanderGP h k =>
    funext u
    change valueAfter (x (.hostWanderGP h k)) (u - Δ h / PathSample.hostWanderTime θ h k) = _
    rw [sub_eq_add_neg]; rfl
  | devWanderGP d k =>
    funext u
    change valueAfter (x (.devWanderGP d k))
      (u - Δ (PathSample.devHost dep d) / PathSample.devWanderTime θ d k) = _
    rw [sub_eq_add_neg]; rfl
  | devReportGP d =>
    funext u
    change valueAfter (x (.devReportGP d))
      (u - Δ (PathSample.devHost dep d)
        / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG d))) = _
    rw [sub_eq_add_neg]; rfl
  | txJitCount _ | rxJitCount _ | ownJitCount _ _ | routeJumpCount _ _
  | devQuantU _ _ | linkBeaconPhaseU _ _ => rfl
  | hostPauseCells h ph m =>
    funext v
    change valueAfter (x (.hostPauseCells h ph (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h)))
        (v + regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostPauseRateM θ h ph) (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h) (-Δ h))
      - valueAfter (x (.hostPauseCells h ph (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h)))
        (regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostPauseRateM θ h ph) (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h) (-Δ h)) = _
    rw [sub_add_cancel]; rfl
  | hostStormCells h ph m =>
    funext v
    change valueAfter (x (.hostStormCells h ph (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h)))
        (v + regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostStormRateM θ h ph) (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h) (-Δ h))
      - valueAfter (x (.hostStormCells h ph (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h)))
        (regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostStormRateM θ h ph) (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h) (-Δ h)) = _
    rw [sub_add_cancel]; rfl
  | linkPauseCells i j ph m =>
    funext v
    change valueAfter (x (.linkPauseCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (v + regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (linkPauseRateM θ i j ph) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i))
      - valueAfter (x (.linkPauseCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (linkPauseRateM θ i j ph) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i)) = _
    rw [sub_add_cancel]; rfl
  | outageCells i j ph m =>
    funext v
    change valueAfter (x (.outageCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (v + regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outageRateM θ i j ph) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i))
      - valueAfter (x (.outageCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outageRateM θ i j ph) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i)) = _
    rw [sub_add_cancel]; rfl
  | stormLossCells i j ph m =>
    funext v
    change valueAfter (x (.stormLossCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (v + regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (stormLossRateM θ i j ph) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i))
      - valueAfter (x (.stormLossCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (stormLossRateM θ i j ph) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i)) = _
    rw [sub_add_cancel]; rfl
  | devBiasCells d ph m =>
    funext v
    set h := PathSample.devHost dep d
    change valueAfter (x (.devBiasCells d ph (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h)))
        (v + regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (devBiasRate dep θ d) (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h) (-Δ h))
      - valueAfter (x (.devBiasCells d ph (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h)))
        (regimeCumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (devBiasRate dep θ d) (m - hostSwIdxM θ Δ h + hostSwIdxM θ Δ h) (-Δ h)) = _
    rw [sub_add_cancel]; rfl
  | macHolCells i j ph m =>
    funext v
    change valueAfter (x (.macHolCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (v + regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (macHolRate θ i j) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i))
      - valueAfter (x (.macHolCells i j ph (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j)))
        (regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (macHolRate θ i j) (m - linkSwIdxM θ Δ i j + linkSwIdxM θ Δ i j) (-Δ i)) = _
    rw [sub_add_cancel]; rfl
  | pairSplitG _ | hostNicSplitG _ | devStartG _ | hostOffsetG _ | hostLogRateG _
  | devLogRateG _ | devCbExp _ _ | devOutU _ _ | devOutJumpG _ _
  | txJitExp _ _ | rxJitExp _ _ | ownJitExp _ _ _ | pktJitExp _ _ _
  | routeJumpExp _ _ _ | pktMacU _ _ _ | pktMacExp _ _ _ | pktDropU _ _ _
  | chStormCells _ _ => rfl

private theorem dynStep2CoordMap_mp (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R)
    (j : DynCoord H R) :
    MeasurePreserving (dynStep2CoordMap dep Δ θ j) (dynPathLaw j)
      (dynPathLaw (dynStep2Equiv dep Δ θ j)) := by
  cases j with
  | hostWanderGP _ _ | devWanderGP _ _ | devReportGP _ => exact stationaryPathLaw_mp_shift _
  | devQuantU _ _ | linkBeaconPhaseU _ _ =>
    change MeasurePreserving _ (Measure.map id unitUniform) (Measure.map id unitUniform)
    rw [Measure.map_id]
    exact unitUniform_mp_fract_sub _
  | txJitCount _ | rxJitCount _ | ownJitCount _ _ | routeJumpCount _ _ =>
    exact pausedPathLaw_mp_shift_sub dirac_one_Iic_zero _
  | hostPauseCells _ _ _ | hostStormCells _ _ _
  | linkPauseCells _ _ _ _ | outageCells _ _ _ _ | stormLossCells _ _ _ _
  | devBiasCells _ _ _ | macHolCells _ _ _ _ =>
    exact pausedPathLaw_mp_shift_sub unitExp_Iic_zero' _
  | pairSplitG _ | hostNicSplitG _ | devStartG _ | hostOffsetG _ | hostLogRateG _
  | devLogRateG _ | devCbExp _ _ | devOutU _ _ | devOutJumpG _ _
  | txJitExp _ _ | rxJitExp _ _ | ownJitExp _ _ _ | pktJitExp _ _ _
  | routeJumpExp _ _ _ | pktMacU _ _ _ | pktMacExp _ _ _ | pktDropU _ _ _
  | chStormCells _ _ => exact MeasurePreserving.id _

private theorem mp_shiftDynStep2 (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) :
    MeasurePreserving (shiftDynStep2 dep Δ θ) dynPathMeasure dynPathMeasure := by
  have hTm : Measurable (shiftDynStep2 dep Δ θ) :=
    measurable_comp_prod (measurable_shiftDynStep2 dep Δ) measurable_const measurable_id
  exact infinitePi_map_bijective _ hTm (dynStep2Equiv dep Δ θ) (dynStep2CoordMap dep Δ θ)
    (shiftDynStep2_eq_coordMap dep Δ θ) (dynStep2CoordMap_mp dep Δ θ)

theorem mp_shiftDynPathsM (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R) :
    MeasurePreserving (shiftDynPathsM dep Δ θ) dynPathMeasure dynPathMeasure :=
  (mp_shiftDynStep2 dep Δ θ).comp (mp_shiftDynStep1 Δ θ)

/-- **Conditional measure-preservation of `shiftCondPathsM` given ANY static hyperparameter draw
`θ_s`:** shifting all non-`(pairSplitG, hostOffsetG, devStartG)` coordinates by `Δ` preserves
`condPathMeasure`. -/
theorem mp_shiftCondPathsM (dep : Deployment H R) (Δ : H → ℝ) (θ_s : StaticHyperPaths H R) :
    MeasurePreserving (shiftCondPathsM dep Δ θ_s) condPathMeasure condPathMeasure := by
  let T₁ : DynHyperPaths H R × DynPaths H R → DynHyperPaths H R × DynPaths H R :=
    fun q => (q.1, shiftDynPathsM dep Δ (assembleHyper θ_s q.1) q.2)
  let T₂ : DynHyperPaths H R × DynPaths H R → DynHyperPaths H R × DynPaths H R :=
    fun q => (fun c => shiftHyperPathsM dep Δ (assembleHyper θ_s q.1) c.1, q.2)
  have hT₁m : Measurable T₁ :=
    measurable_fst.prodMk (measurable_comp_prod (measurable_shiftDynPathsM dep Δ)
      (measurable_comp_prod measurable_assembleHyper measurable_const measurable_fst)
      measurable_snd)
  have hT₁ : MeasurePreserving T₁ condPathMeasure condPathMeasure := by
    refine ⟨hT₁m, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hT₁m hA, condPathMeasure, Measure.prod_apply (hT₁m hA),
      Measure.prod_apply hA]
    refine lintegral_congr fun θ_d => ?_
    have hsec : MeasurableSet ((fun ω => (θ_d, ω)) ⁻¹' A) := measurable_prodMk_left hA
    have hpre : (fun ω => (θ_d, ω)) ⁻¹' (T₁ ⁻¹' A)
        = shiftDynPathsM dep Δ (assembleHyper θ_s θ_d) ⁻¹' ((fun ω => (θ_d, ω)) ⁻¹' A) := rfl
    rw [hpre, (mp_shiftDynPathsM dep Δ (assembleHyper θ_s θ_d)).measure_preimage
      hsec.nullMeasurableSet]
  have hT₂ : MeasurePreserving T₂ condPathMeasure condPathMeasure :=
    (mp_shiftDynHyperM dep Δ θ_s).prod (MeasurePreserving.id dynPathMeasure)
  exact hT₂.comp hT₁

/-- **Exact measure-preservation of `shiftPathsM` on `pathMeasure`:**
shifting all non-`(pairSplitG, hostOffsetG, devStartG)` coordinates by `Δ` preserves the exact
pushforward law `pathMeasure = unifiedMeasure.map extractPaths` of `UnifiedWorld`. -/
theorem mp_shiftPathsM (dep : Deployment H R) (Δ : H → ℝ) :
    MeasurePreserving (shiftPathsM dep Δ) pathMeasure pathMeasure := by
  let T₁ : PathSpace H R → PathSpace H R := fun p => (p.1, shiftDynPathsM dep Δ p.1 p.2)
  let T₂ : PathSpace H R → PathSpace H R := fun p => (shiftHyperPathsM dep Δ p.1, p.2)
  have hT₁m : Measurable T₁ := measurable_fst.prodMk (measurable_shiftDynPathsM dep Δ)
  have hT₁ : MeasurePreserving T₁ pathMeasure pathMeasure := by
    refine ⟨hT₁m, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hT₁m hA, pathMeasure, Measure.prod_apply (hT₁m hA), Measure.prod_apply hA]
    refine lintegral_congr fun θ => ?_
    have hsec : MeasurableSet ((fun ω => (θ, ω)) ⁻¹' A) := measurable_prodMk_left hA
    have hpre : (fun ω => (θ, ω)) ⁻¹' (T₁ ⁻¹' A)
        = shiftDynPathsM dep Δ θ ⁻¹' ((fun ω => (θ, ω)) ⁻¹' A) := rfl
    rw [hpre, (mp_shiftDynPathsM dep Δ θ).measure_preimage hsec.nullMeasurableSet]
  have hT₂ : MeasurePreserving T₂ pathMeasure pathMeasure :=
    (mp_shiftHyperPathsM dep Δ).prod (MeasurePreserving.id dynPathMeasure)
  exact hT₂.comp hT₁

/-! ### Almost sure integer Poisson jump counts at `-Δ` -/

/-- Measurable (`valueAfter`) version of `GaugeIntCounts`, agreeing identically with
`GaugeIntCounts` on all right-continuous paths. -/
structure GaugeIntCountsM (θ : HyperPaths H R) (ω : DynPaths H R) (Δ : H → ℝ) : Prop where
  swHost_int : ∀ h, ∃ k : ℤ,
    valueAfter (θ (.swHostCells h)) (-(PathSample.hostSwRate θ h * Δ h)) = (k : ℝ)
  swLink_int : ∀ i j, ∃ k : ℤ,
    valueAfter (θ (.swLinkCells i j)) (-(PathSample.linkSwRate θ i j * Δ i)) = (k : ℝ)
  txJit_int : ∀ h, ∃ k : ℤ,
    valueAfter (ω (.txJitCount h)) (cumIntensityM (θ (.swHostCells h))
      (PathSample.hostSwRate θ h) (PathSample.txJitRate θ h) (-Δ h)) = (k : ℝ)
  rxJit_int : ∀ h, ∃ k : ℤ,
    valueAfter (ω (.rxJitCount h)) (cumIntensityM (θ (.swHostCells h))
      (PathSample.hostSwRate θ h) (PathSample.rxJitRate θ h) (-Δ h)) = (k : ℝ)
  ownJit_int : ∀ i j, ∃ k : ℤ,
    valueAfter (ω (.ownJitCount i j)) (cumIntensityM (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (PathSample.ownJitRate θ i j) (-Δ i)) = (k : ℝ)
  routeJmp_int : ∀ i j, ∃ k : ℤ,
    valueAfter (ω (.routeJumpCount i j)) (cumIntensityM (θ (.swLinkCells i j))
      (PathSample.linkSwRate θ i j) (PathSample.routeJumpRate θ i j) (-Δ i)) = (k : ℝ)

theorem gaugeIntCounts_of_M {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) {Δ : H → ℝ} (hM : GaugeIntCountsM θ ω Δ) :
    GaugeIntCounts θ ω Δ := by
  have hrh : ∀ h u, regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) u
      = regimeIdx (θ (.swHostCells h)) (PathSample.hostSwRate θ h) u := fun h u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swHost_rc h _)]
  have hrl : ∀ i j u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun i j u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hcih : ∀ h rate t, cumIntensityM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) rate t
      = cumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h) rate t := fun h rate t => by
    unfold cumIntensityM cumIntensity; simp only [hrh]
  have hcil : ∀ i j rate t, cumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      rate t = cumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) rate t :=
    fun i j rate t => by unfold cumIntensityM cumIntensity; simp only [hrl]
  refine ⟨fun h => ?_, fun i j => ?_, fun h => ?_, fun h => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [valueAfter_eq (hrc.swHost_rc h _)] using hM.swHost_int h
  · simpa [valueAfter_eq (hrc.swLink_rc i j _)] using hM.swLink_int i j
  · simpa [valueAfter_eq (hrc.txJit_rc h _), hcih] using hM.txJit_int h
  · simpa [valueAfter_eq (hrc.rxJit_rc h _), hcih] using hM.rxJit_int h
  · simpa [valueAfter_eq (hrc.ownJit_rc i j _), hcil] using hM.ownJit_int i j
  · simpa [valueAfter_eq (hrc.routeJmp_rc i j _), hcil] using hM.routeJmp_int i j

private theorem ae_int_valueAfter_pausedPath_dirac_one (t : Time) :
    ∀ᵐ f ∂((cellsLaw 1 (Measure.dirac (1 : ℝ))).map pausedPath),
      ∃ k : ℤ, valueAfter f t = (k : ℝ) := by
  have hep : Streaming.IsEpisodePath 1 (Measure.dirac 1)
      (fun u (ω : Cells) => pausedPath ω u) (cellsLaw 1 (Measure.dirac 1)) :=
    { zero := pausedPath_zero
      monotone := pausedPath_monotone
      rightContinuous := pausedPath_rightContinuous
      increments := Processes.hasIndepIncrements_pausedPath 1 _ dirac_one_Iic_zero
      law := fun s t hst => by
        have h := Processes.hasLaw_pausedPath_sub 1 _ dirac_one_Iic_zero hst
        simpa using h }
  have hae := hep.ae_int_at_dirac_one t
  have hS : MeasurableSet {f : Time → ℝ | ∃ k : ℤ, valueAfter f t = (k : ℝ)} := by
    have hset : {f : Time → ℝ | ∃ k : ℤ, valueAfter f t = (k : ℝ)}
        = (fun f : Time → ℝ => valueAfter f t) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
      ext f; simp [eq_comm]
    rw [hset]
    exact (Set.countable_range _).measurableSet.preimage
      (measurable_valueAfter.comp (measurable_id.prodMk measurable_const))
  rw [ae_iff] at hae ⊢
  change (Measure.map pausedPath (cellsLaw 1 (Measure.dirac 1)))
    {f : Time → ℝ | ∃ k : ℤ, valueAfter f t = (k : ℝ)}ᶜ = 0
  rw [Measure.map_apply measurable_pausedPath_pi hS.compl]
  have hpre : pausedPath ⁻¹' {f : Time → ℝ | ∃ k : ℤ, valueAfter f t = (k : ℝ)}ᶜ
      = {ω : Cells | ¬∃ k : ℤ, pausedPath ω t = (k : ℝ)} := by
    ext ω; simp [valueAfter_eq (pausedPath_rightContinuous ω t)]
  rw [hpre]
  exact hae

private theorem measurableSet_isInt {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : MeasurableSet {x | ∃ k : ℤ, f x = (k : ℝ)} := by
  have hset : {x | ∃ k : ℤ, f x = (k : ℝ)} = f ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [eq_comm]
  rw [hset]
  exact (Set.countable_range _).measurableSet.preimage hf

private theorem measurableSet_gaugeIntCountsM [Countable H] (Δ : H → ℝ) :
    MeasurableSet {p : PathSpace H R | GaugeIntCountsM p.1 p.2 Δ} := by
  have hset : {p : PathSpace H R | GaugeIntCountsM p.1 p.2 Δ}
      = (⋂ h : H, {p : PathSpace H R | ∃ k : ℤ,
            valueAfter (p.1 (.swHostCells h)) (-(PathSample.hostSwRate p.1 h * Δ h)) = (k : ℝ)})
        ∩ (⋂ i : H, ⋂ j : H, {p : PathSpace H R | ∃ k : ℤ,
            valueAfter (p.1 (.swLinkCells i j))
              (-(PathSample.linkSwRate p.1 i j * Δ i)) = (k : ℝ)})
        ∩ (⋂ h : H, {p : PathSpace H R | ∃ k : ℤ,
            valueAfter (p.2 (.txJitCount h)) (cumIntensityM (p.1 (.swHostCells h))
              (PathSample.hostSwRate p.1 h) (PathSample.txJitRate p.1 h) (-Δ h)) = (k : ℝ)})
        ∩ (⋂ h : H, {p : PathSpace H R | ∃ k : ℤ,
            valueAfter (p.2 (.rxJitCount h)) (cumIntensityM (p.1 (.swHostCells h))
              (PathSample.hostSwRate p.1 h) (PathSample.rxJitRate p.1 h) (-Δ h)) = (k : ℝ)})
        ∩ (⋂ i : H, ⋂ j : H, {p : PathSpace H R | ∃ k : ℤ,
            valueAfter (p.2 (.ownJitCount i j)) (cumIntensityM (p.1 (.swLinkCells i j))
              (PathSample.linkSwRate p.1 i j) (PathSample.ownJitRate p.1 i j) (-Δ i)) = (k : ℝ)})
        ∩ (⋂ i : H, ⋂ j : H, {p : PathSpace H R | ∃ k : ℤ,
            valueAfter (p.2 (.routeJumpCount i j)) (cumIntensityM (p.1 (.swLinkCells i j))
              (PathSample.linkSwRate p.1 i j)
              (PathSample.routeJumpRate p.1 i j) (-Δ i)) = (k : ℝ)}) := by
    ext ⟨θ, ω⟩
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨⟨h.swHost_int, h.swLink_int⟩, h.txJit_int⟩, h.rxJit_int⟩, h.ownJit_int⟩,
        h.routeJmp_int⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  rw [hset]
  refine (((((MeasurableSet.iInter fun h => measurableSet_isInt ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_isInt ?_)).inter
    (MeasurableSet.iInter fun h => measurableSet_isInt ?_)).inter
    (MeasurableSet.iInter fun h => measurableSet_isInt ?_)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_isInt ?_)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_isInt ?_)
  · have hsw := (meas_swHost (R := R) h).comp
      (measurable_fst : Measurable fun p : PathSpace H R => p.1)
    exact measurable_valueAfter_of hsw
      ((((measurable_hostSwRate h).mul measurable_const).neg).comp measurable_fst)
  · have hsw := (meas_swLink (R := R) i j).comp
      (measurable_fst : Measurable fun p : PathSpace H R => p.1)
    exact measurable_valueAfter_of hsw
      ((((measurable_linkSwRate i j).mul measurable_const).neg).comp measurable_fst)
  · have hcnt := (meas_txJitCount (R := R) h).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hcnt
      ((measurable_cumIntensityM_host (measurable_txJitRate h) h (-Δ h)).comp measurable_fst)
  · have hcnt := (meas_rxJitCount (R := R) h).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hcnt
      ((measurable_cumIntensityM_host (measurable_rxJitRate h) h (-Δ h)).comp measurable_fst)
  · have hcnt := (meas_ownJitCount (R := R) i j).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hcnt
      ((measurable_cumIntensityM_link (measurable_ownJitRate i j) i j (-Δ i)).comp measurable_fst)
  · have hcnt := (meas_routeJumpCount (R := R) i j).comp
      (measurable_snd : Measurable fun p : PathSpace H R => p.2)
    exact measurable_valueAfter_of hcnt
      ((measurable_cumIntensityM_link (measurable_routeJumpRate i j) i j (-Δ i)).comp
        measurable_fst)

/-- For EVERY fixed static hyperparameter draw `θ_s`, `GaugeIntCountsM` holds almost surely under
`condPathMeasure`. -/
theorem ae_gaugeIntCountsM_condPath [Countable H] (Δ : H → ℝ) (θ_s : StaticHyperPaths H R) :
    ∀ᵐ q ∂condPathMeasure, GaugeIntCountsM (assembleHyper θ_s q.1) q.2 Δ := by
  have hm : MeasurableSet {q : DynHyperPaths H R × DynPaths H R |
      GaugeIntCountsM (assembleHyper θ_s q.1) q.2 Δ} :=
    (measurableSet_gaugeIntCountsM Δ).preimage
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  rw [condPathMeasure, Measure.ae_prod_iff_ae_ae hm]
  have hswH : ∀ᵐ θ_d ∂dynHyperPathMeasure, ∀ h : H,
      ∃ k : ℤ, valueAfter ((assembleHyper θ_s θ_d) (.swHostCells h))
        (-(PathSample.hostSwRate (assembleHyper θ_s θ_d) h * Δ h)) = (k : ℝ) := by
    rw [ae_all_iff]; intro h
    have hmp := measurePreserving_eval_infinitePi
      (fun c : DynHyperCoord H R => hyperPathLaw c.1) ⟨.swHostCells h, rfl⟩
    have hae := hmp.quasiMeasurePreserving.ae (ae_int_valueAfter_pausedPath_dirac_one
      (-(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swHostRateG h, rfl⟩) * Δ h)))
    filter_upwards [hae] with θ_d hθ
    exact hθ
  have hswL : ∀ᵐ θ_d ∂dynHyperPathMeasure, ∀ i j : H,
      ∃ k : ℤ, valueAfter ((assembleHyper θ_s θ_d) (.swLinkCells i j))
        (-(PathSample.linkSwRate (assembleHyper θ_s θ_d) i j * Δ i)) = (k : ℝ) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    have hmp := measurePreserving_eval_infinitePi
      (fun c : DynHyperCoord H R => hyperPathLaw c.1) ⟨.swLinkCells i j, rfl⟩
    have hae := hmp.quasiMeasurePreserving.ae (ae_int_valueAfter_pausedPath_dirac_one
      (-(PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩) * Δ i)))
    filter_upwards [hae] with θ_d hθ
    exact hθ
  filter_upwards [hswH, hswL] with θ_d h1 h2
  have htx : ∀ᵐ (ω : DynPaths H R) ∂dynPathMeasure, ∀ h : H,
      ∃ k : ℤ, valueAfter (ω (.txJitCount h))
        (cumIntensityM ((assembleHyper θ_s θ_d) (.swHostCells h))
          (PathSample.hostSwRate (assembleHyper θ_s θ_d) h)
          (PathSample.txJitRate (assembleHyper θ_s θ_d) h) (-Δ h)) = (k : ℝ) := by
    rw [ae_all_iff]; intro h
    exact (measurePreserving_eval_infinitePi dynPathLaw (.txJitCount h)).quasiMeasurePreserving.ae
      (ae_int_valueAfter_pausedPath_dirac_one _)
  have hrx : ∀ᵐ (ω : DynPaths H R) ∂dynPathMeasure, ∀ h : H,
      ∃ k : ℤ, valueAfter (ω (.rxJitCount h))
        (cumIntensityM ((assembleHyper θ_s θ_d) (.swHostCells h))
          (PathSample.hostSwRate (assembleHyper θ_s θ_d) h)
          (PathSample.rxJitRate (assembleHyper θ_s θ_d) h) (-Δ h)) = (k : ℝ) := by
    rw [ae_all_iff]; intro h
    exact (measurePreserving_eval_infinitePi dynPathLaw (.rxJitCount h)).quasiMeasurePreserving.ae
      (ae_int_valueAfter_pausedPath_dirac_one _)
  have hown : ∀ᵐ (ω : DynPaths H R) ∂dynPathMeasure, ∀ i j : H,
      ∃ k : ℤ, valueAfter (ω (.ownJitCount i j))
        (cumIntensityM ((assembleHyper θ_s θ_d) (.swLinkCells i j))
          (PathSample.linkSwRate (assembleHyper θ_s θ_d) i j)
          (PathSample.ownJitRate (assembleHyper θ_s θ_d) i j) (-Δ i)) = (k : ℝ) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact (measurePreserving_eval_infinitePi dynPathLaw
      (.ownJitCount i j)).quasiMeasurePreserving.ae (ae_int_valueAfter_pausedPath_dirac_one _)
  have hrt : ∀ᵐ (ω : DynPaths H R) ∂dynPathMeasure, ∀ i j : H,
      ∃ k : ℤ, valueAfter (ω (.routeJumpCount i j))
        (cumIntensityM ((assembleHyper θ_s θ_d) (.swLinkCells i j))
          (PathSample.linkSwRate (assembleHyper θ_s θ_d) i j)
          (PathSample.routeJumpRate (assembleHyper θ_s θ_d) i j) (-Δ i)) = (k : ℝ) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact (measurePreserving_eval_infinitePi dynPathLaw
      (.routeJumpCount i j)).quasiMeasurePreserving.ae (ae_int_valueAfter_pausedPath_dirac_one _)
  filter_upwards [htx, hrx, hown, hrt] with ω h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- For EVERY static hyperparameter draw `θ_s`, `GaugeIntCounts` holds almost surely under
`condMeasure`. -/
theorem ae_gaugeIntCounts_cond [Countable H] (Δ : H → ℝ) (θ_s : StaticHyperSpace H R) :
    ∀ᵐ q ∂condMeasure,
      GaugeIntCounts (extractHyper (assembleRaw θ_s q).1) (extractDyn (assembleRaw θ_s q).2) Δ := by
  have hae := ae_gaugeIntCountsM_condPath Δ (extractStaticHyper θ_s)
  have hmp : MeasurePreserving (extractCond (H := H) (R := R)) condMeasure condPathMeasure :=
    ⟨measurable_extractCond, map_extractCond_eq⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with q hM
  have heq := extractPaths_assembleRaw θ_s q
  have h1 : extractHyper (assembleRaw θ_s q).1
      = assembleHyper (extractStaticHyper θ_s) (extractCond q).1 :=
    congrArg Prod.fst heq
  have h2 : extractDyn (assembleRaw θ_s q).2 = (extractCond q).2 := congrArg Prod.snd heq
  rw [h1, h2]
  exact gaugeIntCounts_of_M (h1 ▸ h2 ▸ extractRightCont _ _) hM

/-- `GaugeIntCounts` holds almost surely under `unifiedMeasure`. -/
theorem ae_gaugeIntCounts_unified [Countable H] (Δ : H → ℝ) :
    ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
      GaugeIntCounts (extractHyper p.1) (extractDyn p.2) Δ := by
  have hmp : MeasurePreserving (extractPaths (H := H) (R := R)) unifiedMeasure pathMeasure :=
    ⟨measurable_extractPaths, map_extractPaths_eq⟩
  have hae_path : ∀ᵐ r : PathSpace H R ∂pathMeasure, GaugeIntCountsM r.1 r.2 Δ := by
    have hmp2 : MeasurePreserving
        (fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
          assemblePaths p.1 p.2)
        (staticHyperPathMeasure.prod condPathMeasure) pathMeasure :=
      ⟨measurable_assemblePaths, map_assemblePaths_eq⟩
    rw [← hmp2.map_eq, ae_map_iff measurable_assemblePaths.aemeasurable
      (measurableSet_gaugeIntCountsM Δ)]
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_gaugeIntCountsM Δ).preimage
      measurable_assemblePaths)).mpr ?_
    exact Filter.Eventually.of_forall fun θ_s => ae_gaugeIntCountsM_condPath Δ θ_s
  filter_upwards [hmp.quasiMeasurePreserving.ae hae_path] with p hM
  exact gaugeIntCounts_of_M (extractRightCont p.1 p.2) hM

end MeasurePreservingShift

/-! ## Section 5: Exact Radon–Nikodym change of variables on the finite gauge coordinates -/

section RadonNikodym

/-! ### 1D Logit-Normal density and exact shift change of variables -/

/-- Exact Logit-Normal density `f_ν(s)` of `s = sigmoid (ν * g)` for `g ~ N(0, 1)` and `ν > 0`. -/
def gaugeLogitNormalPDF (ν s : ℝ) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 (logit s / ν) / (ν * s * (1 - s)) else 0

theorem gaugeLogitNormalPDF_nonneg {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    0 ≤ gaugeLogitNormalPDF ν s := by
  unfold gaugeLogitNormalPDF
  split_ifs with hs
  · exact div_nonneg (gaussianPDFReal_nonneg 0 1 _)
      (mul_nonneg (mul_nonneg hν.le hs.1.le) (sub_nonneg.mpr hs.2.le))
  · exact le_rfl

theorem gaugeLogitNormalPDF_pos {ν s : ℝ} (hν : 0 < ν) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaugeLogitNormalPDF ν s := by
  unfold gaugeLogitNormalPDF
  rw [ite_eq_left hs]
  have hg : 0 < gaussianPDFReal 0 1 (logit s / ν) := by
    unfold gaussianPDFReal; positivity
  exact div_pos hg (mul_pos (mul_pos hν hs.1) (sub_pos.mpr hs.2))

theorem gaugeLogitNormalPDF_eq_zero {ν s : ℝ} (hs : s ∉ Set.Ioo (0 : ℝ) 1) :
    gaugeLogitNormalPDF ν s = 0 := by
  unfold gaugeLogitNormalPDF; exact ite_eq_right hs

theorem measurable_gaugeLogitNormalPDF (ν : ℝ) : Measurable (gaugeLogitNormalPDF ν) := by
  unfold gaugeLogitNormalPDF
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  exact ((measurable_gaussianPDFReal 0 1).comp (measurable_logit.div_const ν)).div
    ((measurable_const.mul measurable_id).mul (measurable_const.sub measurable_id))

theorem hasDerivAt_sigmoid_mul (ν g : ℝ) :
    HasDerivAt (fun x => sigmoid (ν * x)) (ν * sigmoid (ν * g) * (1 - sigmoid (ν * g))) g := by
  have h1 : HasDerivAt (fun x => ν * x) ν g := by
    simpa using (hasDerivAt_id g).const_mul ν
  have h2 := (hasDerivAt_sigmoid (ν * g)).comp g h1
  refine h2.congr_deriv ?_
  ring

/-- Exact pushforward law of `g ↦ sigmoid (ν * g)` under `gaussianReal 0 1`: Lebesgue measure
weighted by `gaugeLogitNormalPDF ν`. -/
theorem map_sigmoid_gauss_gauge {ν : ℝ} (hν : 0 < ν) :
    (gaussianReal 0 1).map (fun g => sigmoid (ν * g))
      = volume.withDensity (fun s => ENNReal.ofReal (gaugeLogitNormalPDF ν s)) := by
  let f : ℝ → ℝ := fun g => sigmoid (ν * g)
  have hf_cont : Continuous f := continuous_sigmoid.comp (continuous_const.mul continuous_id)
  have hf_strictMono : StrictMono f := fun a b hab =>
    sigmoid_strictMono (mul_lt_mul_of_pos_left hab hν)
  have hf_range : Set.range f = Set.Ioo (0 : ℝ) 1 := by
    ext s
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨sigmoid_pos _, sigmoid_lt_one _⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨logit s / ν, ?_⟩
      change sigmoid (ν * (logit s / ν)) = s
      rw [mul_div_cancel₀ _ hν.ne', sigmoid_logit hs0 hs1]
  ext A hA
  rw [Measure.map_apply hf_cont.measurable hA, withDensity_apply _ hA,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hf_cont.measurable hA)]
  have hsplit : ∫⁻ s in A, ENNReal.ofReal (gaugeLogitNormalPDF ν s)
      = ∫⁻ s in A ∩ Set.Ioo 0 1, ENNReal.ofReal (gaugeLogitNormalPDF ν s) := by
    have hEq : A.indicator (fun s => ENNReal.ofReal (gaugeLogitNormalPDF ν s))
        = (A ∩ Set.Ioo 0 1).indicator (fun s => ENNReal.ofReal (gaugeLogitNormalPDF ν s)) := by
      funext s
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · by_cases hAs : s ∈ A <;> simp [hAs, hs]
      · simp [gaugeLogitNormalPDF_eq_zero hs, hs]
    rw [← lintegral_indicator hA, ← lintegral_indicator (hA.inter measurableSet_Ioo), hEq]
  have himg : f '' (f ⁻¹' A) = A ∩ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.image_preimage_eq_inter_range, hf_range]
  rw [hsplit, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul (hf_cont.measurable hA)
      (fun g _ => (hasDerivAt_sigmoid_mul ν g).hasDerivWithinAt)
      hf_strictMono.injective.injOn]
  refine setLIntegral_congr_fun (hf_cont.measurable hA) fun g _ => ?_
  have hfg : f g ∈ Set.Ioo (0 : ℝ) 1 := ⟨sigmoid_pos _, sigmoid_lt_one _⟩
  have hf'_pos : 0 < ν * f g * (1 - f g) := mul_pos (mul_pos hν hfg.1) (sub_pos.mpr hfg.2)
  rw [abs_of_pos hf'_pos, gaussianPDF_def, ← ENNReal.ofReal_mul hf'_pos.le]
  dsimp only
  congr 1
  unfold gaugeLogitNormalPDF
  rw [ite_eq_left hfg, show logit (f g) / ν = g by
    change logit (sigmoid (ν * g)) / ν = g
    rw [logit_sigmoid, mul_div_cancel_left₀ g hν.ne']]
  change gaussianPDFReal 0 1 g
    = (ν * f g * (1 - f g)) * (gaussianPDFReal 0 1 g / (ν * f g * (1 - f g)))
  rw [mul_div_cancel₀ _ hf'_pos.ne']

/-- 1D Logit-Normal split shift on the underlying standard Normal coordinate `g`. -/
def splitShift1D (ν a g : ℝ) : ℝ :=
  if sigmoid (ν * g) + a ∈ Set.Ioo (0 : ℝ) 1 then logit (sigmoid (ν * g) + a) / ν else g

theorem measurable_splitShift1D (ν a : ℝ) : Measurable (splitShift1D ν a) := by
  unfold splitShift1D
  have hs : Measurable fun g : ℝ => sigmoid (ν * g) + a :=
    (continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)).add measurable_const
  exact Measurable.ite (measurableSet_Ioo.preimage hs)
    ((measurable_logit.comp hs).div_const ν) measurable_id

/-- Exact 1D Logit-Normal Radon–Nikodym factor `f_ν(s + a) / f_ν(s)` at `s = sigmoid (ν * g)`
(zero outside `s + a ∈ (0, 1)`). -/
def splitRN1D (ν a g : ℝ) : ℝ≥0∞ :=
  let s := sigmoid (ν * g)
  if s + a ∈ Set.Ioo (0 : ℝ) 1 then
    ENNReal.ofReal (gaugeLogitNormalPDF ν (s + a) / gaugeLogitNormalPDF ν s)
  else 0

theorem measurable_splitRN1D (ν a : ℝ) : Measurable (splitRN1D ν a) := by
  unfold splitRN1D
  have hs : Measurable fun g : ℝ => sigmoid (ν * g) :=
    continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)
  have hsa : Measurable fun g : ℝ => sigmoid (ν * g) + a := hs.add measurable_const
  refine Measurable.ite (measurableSet_Ioo.preimage hsa) ?_ measurable_const
  exact (((measurable_gaugeLogitNormalPDF ν).comp hsa).div
    ((measurable_gaugeLogitNormalPDF ν).comp hs)).ennreal_ofReal

theorem splitRN1D_lt_top (ν a g : ℝ) : splitRN1D ν a g < ⊤ := by
  unfold splitRN1D; dsimp only; split_ifs <;> simp

/-- **Exact 1D Logit-Normal shift change-of-variables (pushforward form):** shifting
`s = sigmoid (ν * g)` by `+a` pulls back to weighting by `splitRN1D ν (-a) g`. -/
theorem lintegral_splitShift1D_indicator {ν : ℝ} (hν : 0 < ν) (a : ℝ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g, {x : ℝ | sigmoid (ν * x) + a ∈ Set.Ioo (0 : ℝ) 1}.indicator
        (fun x => φ (splitShift1D ν a x)) g ∂gaussianReal 0 1
      = ∫⁻ g, splitRN1D ν (-a) g * φ g ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ := fun g => sigmoid (ν * g)
  have hf_m : Measurable f :=
    continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)
  let ψ₁ : ℝ → ℝ≥0∞ := fun s =>
    if s + a ∈ Set.Ioo (0 : ℝ) 1 then φ (logit (s + a) / ν) else 0
  have hψ₁_m : Measurable ψ₁ := Measurable.ite
    (measurableSet_Ioo.preimage (measurable_id.add measurable_const))
    (hφ.comp ((measurable_logit.comp (measurable_id.add measurable_const)).div_const ν))
    measurable_const
  have hL : ∫⁻ g, {x : ℝ | sigmoid (ν * x) + a ∈ Set.Ioo (0 : ℝ) 1}.indicator
        (fun x => φ (splitShift1D ν a x)) g ∂gaussianReal 0 1
      = ∫⁻ s, ENNReal.ofReal (gaugeLogitNormalPDF ν s) * ψ₁ s ∂volume := by
    have hcongr : (fun g => {x : ℝ | sigmoid (ν * x) + a ∈ Set.Ioo (0 : ℝ) 1}.indicator
          (fun x => φ (splitShift1D ν a x)) g) = fun g => ψ₁ (f g) := by
      funext g
      by_cases h : sigmoid (ν * g) + a ∈ Set.Ioo (0 : ℝ) 1
      · have hmem : g ∈ {x : ℝ | sigmoid (ν * x) + a ∈ Set.Ioo (0 : ℝ) 1} := h
        rw [Set.indicator_of_mem hmem]
        dsimp only [splitShift1D, ψ₁, f]
        rw [ite_eq_left h, ite_eq_left h]
      · have hnot : g ∉ {x : ℝ | sigmoid (ν * x) + a ∈ Set.Ioo (0 : ℝ) 1} := h
        rw [Set.indicator_of_notMem hnot]
        dsimp only [ψ₁, f]
        rw [ite_eq_right h]
    rw [hcongr, ← lintegral_map hψ₁_m hf_m, map_sigmoid_gauss_gauge hν,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_gaugeLogitNormalPDF ν).ennreal_ofReal hψ₁_m]
    rfl
  let ψ₂ : ℝ → ℝ≥0∞ := fun u =>
    if u - a ∈ Set.Ioo (0 : ℝ) 1 then
      ENNReal.ofReal (gaugeLogitNormalPDF ν (u - a) / gaugeLogitNormalPDF ν u) * φ (logit u / ν)
    else 0
  have hψ₂_m : Measurable ψ₂ := Measurable.ite
    (measurableSet_Ioo.preimage (measurable_id.sub measurable_const))
    ((((measurable_gaugeLogitNormalPDF ν).comp (measurable_id.sub measurable_const)).div
      (measurable_gaugeLogitNormalPDF ν)).ennreal_ofReal.mul
        (hφ.comp (measurable_logit.div_const ν)))
    measurable_const
  have hR : ∫⁻ g, splitRN1D ν (-a) g * φ g ∂gaussianReal 0 1
      = ∫⁻ u, ENNReal.ofReal (gaugeLogitNormalPDF ν u) * ψ₂ u ∂volume := by
    have hcongr : (fun g => splitRN1D ν (-a) g * φ g) = fun g => ψ₂ (f g) := by
      funext g
      have hlg : logit (f g) / ν = g := by
        change logit (sigmoid (ν * g)) / ν = g
        rw [logit_sigmoid, mul_div_cancel_left₀ g hν.ne']
      simp only [splitRN1D, ψ₂, f, hlg, sub_eq_add_neg]
      split_ifs <;> simp
    rw [hcongr, ← lintegral_map hψ₂_m hf_m, map_sigmoid_gauss_gauge hν,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_gaugeLogitNormalPDF ν).ennreal_ofReal hψ₂_m]
    rfl
  rw [hL, hR]
  have htr := MeasureTheory.lintegral_add_right_eq_self
    (μ := volume) (fun u => ENNReal.ofReal (gaugeLogitNormalPDF ν u) * ψ₂ u) a
  rw [← htr]
  refine lintegral_congr fun s => ?_
  dsimp only [ψ₁, ψ₂]
  rw [add_sub_cancel_right]
  by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
  · by_cases hsa : s + a ∈ Set.Ioo (0 : ℝ) 1
    · rw [ite_eq_left hsa, ite_eq_left hs]
      have hpos : 0 < gaugeLogitNormalPDF ν (s + a) := gaugeLogitNormalPDF_pos hν hsa
      have hnn : 0 ≤ gaugeLogitNormalPDF ν s / gaugeLogitNormalPDF ν (s + a) :=
        div_nonneg (gaugeLogitNormalPDF_nonneg hν s) hpos.le
      rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
    · rw [ite_eq_right hsa, mul_zero, gaugeLogitNormalPDF_eq_zero hsa, ENNReal.ofReal_zero,
        zero_mul]
  · rw [ite_eq_right hs, mul_zero, gaugeLogitNormalPDF_eq_zero hs, ENNReal.ofReal_zero, zero_mul]

/-! ### 1D Gaussian translation change of variables -/

/-- Exact 1D standard-Normal translation Radon–Nikodym weight `exp (-b * g - b ^ 2 / 2)`. -/
def gaussRN1D (b g : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-b * g - b ^ 2 / 2))

theorem measurable_gaussRN1D (b : ℝ) : Measurable (gaussRN1D b) := by
  unfold gaussRN1D
  exact (Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_id).sub measurable_const)).ennreal_ofReal

theorem gaussRN1D_lt_top (b g : ℝ) : gaussRN1D b g < ⊤ := ENNReal.ofReal_lt_top

/-- **Exact 1D Gaussian translation change-of-variables (pushforward form):** shifting `g` by `+b`
under `N(0, 1)` pulls back to weighting by `gaussRN1D (-b) g = exp (b * g - b ^ 2 / 2)`. -/
theorem lintegral_gaussianReal_add (b : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g, φ (g + b) ∂gaussianReal 0 1
      = ∫⁻ g, gaussRN1D (-b) g * φ g ∂gaussianReal 0 1 := by
  have hφ_add : Measurable fun g : ℝ => φ (g + b) :=
    hφ.comp (measurable_id.add measurable_const)
  have hφ_mul : Measurable fun g : ℝ => gaussRN1D (-b) g * φ g :=
    (measurable_gaussRN1D (-b)).mul hφ
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hφ_add,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hφ_mul]
  change ∫⁻ g, gaussianPDF 0 1 g * φ (g + b) ∂volume
    = ∫⁻ g, gaussianPDF 0 1 g * (gaussRN1D (-b) g * φ g) ∂volume
  have htr := MeasureTheory.lintegral_add_right_eq_self
    (μ := volume) (fun u => gaussianPDF 0 1 u * (gaussRN1D (-b) u * φ u)) b
  rw [← htr]
  refine lintegral_congr fun g => ?_
  rw [← mul_assoc]
  congr 1
  unfold gaussRN1D
  rw [gaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, neg_neg]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### General finite-product coordinatewise change of variables on `Measure.infinitePi` -/

private theorem lintegral_infinitePi_singleton {ι : Type*} [DecidableEq ι] (a : ι)
    (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {F : ({i : ι // decide (i = a) = true} → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.infinitePi (fun j : {i : ι // decide (i = a) = true} => μ j.1)
      = ∫⁻ v, F (fun _ => v) ∂(μ a) := by
  let S := {i : ι // decide (i = a) = true}
  let aS : S := ⟨a, by simp⟩
  have huniq : ∀ j : S, j = aS := fun ⟨i, hi⟩ => Subtype.ext (of_decide_eq_true hi)
  have hmp : MeasurePreserving (fun f : S → ℝ => f aS)
      (Measure.infinitePi (fun j : S => μ j.1)) (μ a) :=
    measurePreserving_eval_infinitePi (fun j : S => μ j.1) aS
  have hm_const : Measurable (fun v : ℝ => F (fun _ : S => v)) :=
    hF.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  rw [← hmp.map_eq, lintegral_map hm_const (measurable_pi_apply aS)]
  exact lintegral_congr fun f => congrArg F (funext fun j => by rw [huniq j])

/-- **Coordinatewise Radon–Nikodym change of variables over any finite set of coordinates** in an
independent product measure `Measure.infinitePi μ`. -/
private theorem lintegral_infinitePi_finset_coordwise {ι : Type*} [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (T : ι → ℝ → ℝ) (hT : ∀ i, Measurable (T i))
    (w : ι → ℝ → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    (h1d : ∀ i (φ : ℝ → ℝ≥0∞), Measurable φ →
      ∫⁻ x, (A i).indicator (fun v => φ (T i v)) x ∂(μ i) = ∫⁻ x, w i x * φ x ∂(μ i))
    (s : Finset ι) :
    ∀ {Φ : (ι → ℝ) → ℝ≥0∞}, Measurable Φ →
      ∫⁻ x, ((s : Set ι).pi A).indicator
          (fun x => Φ (fun i => if i ∈ s then T i (x i) else x i)) x ∂Measure.infinitePi μ
        = ∫⁻ x, (∏ i ∈ s, w i (x i)) * Φ x ∂Measure.infinitePi μ := by
  induction s using Finset.induction_on with
  | empty =>
    intro Φ _
    simp
  | insert a s ha ih =>
    intro Φ hΦ
    let P : ι → Bool := fun i => decide (i = a)
    let Sa := {i : ι // P i = true}
    let Sr := {i : ι // P i = false}
    have hsplit := infinitePi_split_mp μ P
    have hmerge := infinitePi_merge_mp μ P
    let Ts : (ι → ℝ) → (ι → ℝ) := fun x i => if i ∈ s then T i (x i) else x i
    have hTs_m : Measurable Ts := measurable_pi_iff.mpr fun i => by
      by_cases hi : i ∈ s
      · simp only [Ts, hi, ↓reduceIte]; exact (hT i).comp (measurable_pi_apply i)
      · simp only [Ts, hi, ↓reduceIte]; exact measurable_pi_apply i
    have hAs_m : MeasurableSet ((s : Set ι).pi A) :=
      MeasurableSet.pi s.countable_toSet fun i _ => hA i
    let Φ₁ : (ι → ℝ) → ℝ≥0∞ := fun x =>
      ((s : Set ι).pi A).indicator (fun z => Φ (Ts z)) x
    have hΦ₁_m : Measurable Φ₁ := (hΦ.comp hTs_m).indicator hAs_m
    have hstep1 : ∫⁻ x, ((↑(insert a s) : Set ι).pi A).indicator
          (fun x => Φ (fun i => if i ∈ insert a s then T i (x i) else x i)) x
            ∂Measure.infinitePi μ
        = ∫⁻ x, w a (x a) * Φ₁ x ∂Measure.infinitePi μ := by
      let G₁ : (Sa → ℝ) × (Sr → ℝ) → ℝ≥0∞ := fun p =>
        (A a).indicator (fun v => Φ₁ (mergePi P (fun _ => T a v, p.2))) (p.1 ⟨a, by simp [P]⟩)
      have hG₁_m : Measurable G₁ := by
        have hcomp : Measurable fun p : (Sa → ℝ) × (Sr → ℝ) =>
            Φ₁ (mergePi P (fun _ => T a (p.1 ⟨a, by simp [P]⟩), p.2)) :=
          hΦ₁_m.comp ((measurable_mergePi P).comp
            ((measurable_pi_iff.mpr fun _ =>
              (hT a).comp ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd))
        exact hcomp.indicator ((hA a).preimage ((measurable_pi_apply _).comp measurable_fst))
      have hL_eq : (fun x : ι → ℝ => ((↑(insert a s) : Set ι).pi A).indicator
            (fun x => Φ (fun i => if i ∈ insert a s then T i (x i) else x i)) x)
          = fun x => G₁ (splitPi P x) := by
        funext x
        have hmem_iff : x ∈ (↑(insert a s) : Set ι).pi A ↔ x a ∈ A a ∧ x ∈ (s : Set ι).pi A := by
          simp [Set.mem_pi]
        have hmerge_val : ∀ v : ℝ, mergePi P (fun _ : Sa => v, fun i : Sr => x i.1)
            = fun i => if i = a then v else x i := fun v => by
          funext i
          by_cases hia : i = a
          · subst hia; simp [mergePi, P]
          · have hP : P i = false := by simp [P, hia]
            simp [mergePi, hP, hia]
        by_cases hxa : x a ∈ A a
        · simp only [G₁, splitPi, Set.indicator_of_mem hxa]
          rw [hmerge_val]
          have hpi_iff : (fun i => if i = a then T a (x a) else x i) ∈ (s : Set ι).pi A
              ↔ x ∈ (s : Set ι).pi A := by
            simp only [Set.mem_pi, Finset.mem_coe]
            refine forall₂_congr fun i hi => ?_
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [hne]
          by_cases hxs : x ∈ (s : Set ι).pi A
          · have h1 : x ∈ (↑(insert a s) : Set ι).pi A := hmem_iff.mpr ⟨hxa, hxs⟩
            have h2 : (fun i => if i = a then T a (x a) else x i) ∈ (s : Set ι).pi A :=
              hpi_iff.mpr hxs
            rw [Set.indicator_of_mem h1]
            dsimp only [Φ₁]
            rw [Set.indicator_of_mem h2]
            congr 1; funext i
            by_cases hia : i = a
            · subst hia; simp [Ts, ha]
            · simp [Ts, hia]
          · have h1 : x ∉ (↑(insert a s) : Set ι).pi A := fun h => hxs (hmem_iff.mp h).2
            have h2 : (fun i => if i = a then T a (x a) else x i) ∉ (s : Set ι).pi A :=
              fun h => hxs (hpi_iff.mp h)
            rw [Set.indicator_of_notMem h1]
            dsimp only [Φ₁]
            rw [Set.indicator_of_notMem h2]
        · have h1 : x ∉ (↑(insert a s) : Set ι).pi A := fun h => hxa (hmem_iff.mp h).1
          rw [Set.indicator_of_notMem h1]
          simp [G₁, splitPi, Set.indicator_of_notMem hxa]
      rw [hL_eq, ← lintegral_map hG₁_m (measurable_splitPi P), hsplit.map_eq,
        lintegral_prod_symm G₁ hG₁_m.aemeasurable]
      have hinner : ∀ y : Sr → ℝ,
          ∫⁻ u, G₁ (u, y) ∂Measure.infinitePi (fun j : Sa => μ j.1)
            = ∫⁻ u, w a (u ⟨a, by simp [P]⟩) * Φ₁ (mergePi P (u, y))
                ∂Measure.infinitePi (fun j : Sa => μ j.1) := fun y => by
        have hG₁y : Measurable fun u : Sa → ℝ => G₁ (u, y) :=
          hG₁_m.comp (measurable_id.prodMk measurable_const)
        have hR_m : Measurable fun u : Sa → ℝ =>
            w a (u ⟨a, by simp [P]⟩) * Φ₁ (mergePi P (u, y)) :=
          ((hw a).comp (measurable_pi_apply _)).mul
            (hΦ₁_m.comp ((measurable_mergePi P).comp (measurable_id.prodMk measurable_const)))
        rw [lintegral_infinitePi_singleton a μ hG₁y, lintegral_infinitePi_singleton a μ hR_m]
        have hφy : Measurable fun v : ℝ => Φ₁ (mergePi P (fun _ => v, y)) :=
          hΦ₁_m.comp ((measurable_mergePi P).comp
            ((measurable_pi_iff.mpr fun _ => measurable_id).prodMk measurable_const))
        exact h1d a (fun v => Φ₁ (mergePi P (fun _ => v, y))) hφy
      have hG₂_m : Measurable fun p : (Sa → ℝ) × (Sr → ℝ) =>
          w a (p.1 ⟨a, by simp [P]⟩) * Φ₁ (mergePi P p) :=
        ((hw a).comp ((measurable_pi_apply _).comp measurable_fst)).mul
          (hΦ₁_m.comp (measurable_mergePi P))
      have hcongr_y : (∫⁻ y, ∫⁻ u, G₁ (u, y) ∂Measure.infinitePi (fun j : Sa => μ j.1)
            ∂Measure.infinitePi (fun j : Sr => μ j.1))
          = ∫⁻ y, ∫⁻ u, w a (u ⟨a, by simp [P]⟩) * Φ₁ (mergePi P (u, y))
              ∂Measure.infinitePi (fun j : Sa => μ j.1)
              ∂Measure.infinitePi (fun j : Sr => μ j.1) :=
        lintegral_congr hinner
      rw [hcongr_y, ← lintegral_prod_symm _ hG₂_m.aemeasurable, ← hmerge.map_eq]
      have hm_rhs : Measurable fun x : ι → ℝ => w a (x a) * Φ₁ x :=
        ((hw a).comp (measurable_pi_apply a)).mul hΦ₁_m
      rw [lintegral_map hm_rhs (measurable_mergePi P)]
      refine lintegral_congr fun p => ?_
      have hma : mergePi (α := fun _ : ι => ℝ) P p a = p.1 ⟨a, by simp [P]⟩ := by simp [mergePi, P]
      rw [hma]
    rw [hstep1]
    have hpull : (fun x : ι → ℝ => w a (x a) * Φ₁ x)
        = ((s : Set ι).pi A).indicator (fun x => (fun z => w a (z a) * Φ z) (Ts x)) := by
      funext x
      by_cases hxs : x ∈ (s : Set ι).pi A
      · simp only [Φ₁, Set.indicator_of_mem hxs, Ts, ha, ↓reduceIte]
      · simp only [Φ₁, Set.indicator_of_notMem hxs, mul_zero]
    rw [hpull]
    have hΦ' : Measurable fun z : ι → ℝ => w a (z a) * Φ z :=
      ((hw a).comp (measurable_pi_apply a)).mul hΦ
    rw [ih hΦ']
    refine lintegral_congr fun x => ?_
    rw [Finset.prod_insert ha, mul_assoc, mul_left_comm (w a (x a))]

/-! ### Measurable `offsetShiftM`, `offsetShiftBackM`, `shiftGaugeFinM`, `gaugeShiftM` -/

/-- Measurable version of `scaledBand` on arbitrary path coordinates via `valueAfter` and a
constant-bounds `[0, 1]` integral. -/
def scaledBandM (ν τ : ℝ) (Z : Time → ℝ) (t : Time) : ℝ :=
  ν * ∫ s in (0 : ℝ)..1, Real.tanh (valueAfter Z (t / τ - s))

theorem scaledBandM_eq {ν τ : ℝ} (hτ : 0 < τ) {Z : Time → ℝ} (hZ : Continuous Z) (t : Time) :
    scaledBandM ν τ Z t = scaledBand ν τ Z t := by
  unfold scaledBandM scaledBand smoothBand
  have hpt : (fun s : ℝ => Real.tanh (valueAfter Z (t / τ - s)))
      = fun s : ℝ => Real.tanh (Z ((t - τ * s) / τ)) := by
    funext s
    rw [valueAfter_eq (hZ.continuousAt.continuousWithinAt)]
    congr 2
    field_simp [hτ.ne']
  rw [hpt]
  have h1 := intervalIntegral.integral_comp_sub_left
    (f := fun u => Real.tanh (Z (u / τ))) (a := (0 : ℝ)) (b := τ) t
  have h2 := intervalIntegral.integral_comp_mul_left
    (f := fun u => Real.tanh (Z ((t - u) / τ))) (a := (0 : ℝ)) (b := 1) hτ.ne'
  simp only [mul_zero, mul_one, sub_zero] at h1 h2
  rw [h2, h1, smul_eq_mul, ← mul_assoc, div_eq_mul_inv]

/-- Measurable version of `PathSample.rawHostLogRateAt`. -/
def rawHostLogRateAtM (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (t : Time) : ℝ :=
  PathSample.hostSkewScale θ h * ω (.hostLogRateG h)
    + ∑ k : Fin 2, scaledBandM (PathSample.hostWanderAmp θ h k) (PathSample.hostWanderTime θ h k)
        (ω (.hostWanderGP h k)) t

/-- Measurable version of `PathSample.hostLogRateAt`, everywhere bounded in `±maxClockLogRate`. -/
def hostLogRateAtM (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (t : Time) : ℝ :=
  clampLogRate (rawHostLogRateAtM θ ω h t)

theorem abs_hostLogRateAtM_le (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (t : Time) :
    |hostLogRateAtM θ ω h t| ≤ maxClockLogRate :=
  abs_clampLogRate_le _

theorem hostLogRateAtM_eq {θ : HyperPaths H R} {ω : DynPaths H R} {h : H}
    (hw : ∀ k : Fin 2, Continuous (ω (.hostWanderGP h k))) (t : Time) :
    hostLogRateAtM θ ω h t = PathSample.hostLogRateAt θ ω h t := by
  unfold hostLogRateAtM PathSample.hostLogRateAt rawHostLogRateAtM PathSample.rawHostLogRateAt
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  exact scaledBandM_eq (PathSample.logNorm_pos _ _ _) (hw k) t

/-- Measurable version of `offsetShift`: `∫_0^{-Δh} exp(hostLogRateAtM θ ω h u) du`. -/
def offsetShiftM (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (Δh : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(-Δh), Real.exp (hostLogRateAtM θ ω h u)

/-- Backward-referenced measurable offset shift `-offsetShiftM θ ω h (-Δh)` used in
`shiftGaugeFinDynM` so that `shiftGaugeFinM ∘ shiftPathsM = gaugeShift` identically on regular
right-continuous paths. -/
def offsetShiftBackM (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (Δh : ℝ) : ℝ :=
  -offsetShiftM θ ω h (-Δh)

theorem offsetShiftM_abs_le (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (Δh : ℝ) :
    |offsetShiftM θ ω h Δh| ≤ Real.exp maxClockLogRate * |Δh| := by
  unfold offsetShiftM
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) (-Δh),
      ‖Real.exp (hostLogRateAtM θ ω h u)‖ ≤ Real.exp maxClockLogRate := fun u _ => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_hostLogRateAtM_le θ ω h u))
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rwa [Real.norm_eq_abs, sub_zero, abs_neg] at h1

theorem offsetShiftBackM_abs_le (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) (Δh : ℝ) :
    |offsetShiftBackM θ ω h Δh| ≤ Real.exp maxClockLogRate * |Δh| := by
  unfold offsetShiftBackM
  rw [abs_neg]
  simpa [abs_neg] using offsetShiftM_abs_le θ ω h (-Δh)

theorem offsetShiftM_eq {θ : HyperPaths H R} {ω : DynPaths H R} {h : H}
    (hw : ∀ k : Fin 2, Continuous (ω (.hostWanderGP h k))) (Δh : ℝ) :
    offsetShiftM θ ω h Δh = offsetShift θ ω h Δh := by
  unfold offsetShiftM offsetShift
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [hostLogRateAtM_eq hw u]

theorem offsetShiftBackM_shiftPaths {dep : Deployment H R} {Δ : H → ℝ}
    {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω) (h : H) :
    offsetShiftBackM (shiftHyperPaths dep Δ θ) (shiftDynPaths dep Δ θ ω) h (Δ h)
      = offsetShift θ ω h (Δ h) := by
  have hw_sh : ∀ k : Fin 2, Continuous (shiftDynPaths dep Δ θ ω (.hostWanderGP h k)) := fun k => by
    dsimp only [shiftDynPaths]
    exact (hreg.hostWander_cont h k).comp (continuous_id.add continuous_const)
  unfold offsetShiftBackM
  rw [offsetShiftM_eq hw_sh (-Δ h)]
  unfold offsetShift
  have hrate : ∀ u : Time,
      PathSample.hostLogRateAt (shiftHyperPaths dep Δ θ) (shiftDynPaths dep Δ θ ω) h u
        = PathSample.hostLogRateAt θ ω h (u - Δ h) := fun u => by
    have hskew : PathSample.hostSkewScale (shiftHyperPaths dep Δ θ) h
        = PathSample.hostSkewScale θ h := rfl
    have hlr : shiftDynPaths dep Δ θ ω (.hostLogRateG h) = ω (.hostLogRateG h) := rfl
    have hsum : (∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp (shiftHyperPaths dep Δ θ) h k)
          (PathSample.hostWanderTime (shiftHyperPaths dep Δ θ) h k)
          (shiftDynPaths dep Δ θ ω (.hostWanderGP h k)) u)
        = ∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) (u - Δ h) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hamp : PathSample.hostWanderAmp (shiftHyperPaths dep Δ θ) h k
          = PathSample.hostWanderAmp θ h k := rfl
      have htm : PathSample.hostWanderTime (shiftHyperPaths dep Δ θ) h k
          = PathSample.hostWanderTime θ h k := rfl
      have hgp : shiftDynPaths dep Δ θ ω (.hostWanderGP h k)
          = fun v => ω (.hostWanderGP h k) (v + -(Δ h / PathSample.hostWanderTime θ h k)) := rfl
      rw [hamp, htm, hgp]
      simpa [sub_eq_add_neg, neg_div] using scaledBand_shift (PathSample.hostWanderAmp θ h k)
        (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) (-Δ h) u
    unfold PathSample.hostLogRateAt PathSample.rawHostLogRateAt
    rw [hskew, hlr, hsum]
  simp_rw [hrate, neg_neg]
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun u => Real.exp (PathSample.hostLogRateAt θ ω h u)) (a := (0 : ℝ)) (b := Δ h) (d := Δ h)
  rw [zero_sub, sub_self] at hsub
  rw [hsub, intervalIntegral.integral_symm, neg_neg]

/-- Edge spread `ν_z = splitSpread θ i j` for the canonically oriented pair `z : HostPair H`. -/
def edgeSpread [DecidableEq H] (θ : HyperPaths H R) (z : HostPair H) : ℝ :=
  PathSample.splitSpread θ (refOrientation H z).1.1 (refOrientation H z).1.2

/-- Edge base RTT `baseRtt θ i j` for the canonically oriented pair `z : HostPair H`. -/
def edgeRtt [DecidableEq H] (θ : HyperPaths H R) (z : HostPair H) : ℝ :=
  PathSample.baseRtt θ (refOrientation H z).1.1 (refOrientation H z).1.2

/-- Directed split shift `(Δ j - Δ i) / edgeRtt θ z` on edge `z : HostPair H`. -/
def edgeShift [DecidableEq H] (θ : HyperPaths H R) (Δ : H → ℝ) (z : HostPair H) : ℝ :=
  (Δ (refOrientation H z).1.2 - Δ (refOrientation H z).1.1) / edgeRtt θ z

theorem edgeSpread_pos [DecidableEq H] (θ : HyperPaths H R) (z : HostPair H) :
    0 < edgeSpread θ z := PathSample.splitSpread_pos θ _ _

theorem edgeSpread_lt_one [DecidableEq H] (θ : HyperPaths H R) (z : HostPair H) :
    edgeSpread θ z < 1 := PathSample.splitSpread_lt_one θ _ _

theorem edgeRtt_pos [DecidableEq H] (θ : HyperPaths H R) (z : HostPair H) :
    0 < edgeRtt θ z := PathSample.baseRtt_pos θ _ _

theorem edgeShift_neg [DecidableEq H] (θ : HyperPaths H R) (Δ : H → ℝ) (z : HostPair H) :
    edgeShift θ (-Δ) z = -edgeShift θ Δ z := by
  unfold edgeShift; simp only [Pi.neg_apply]; ring

theorem baseSplit_refOrientation [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (z : HostPair H) :
    PathSample.baseSplit θ ω (refOrientation H z).1.1 (refOrientation H z).1.2
      = sigmoid (edgeSpread θ z * ω (.pairSplitG z)) := by
  have hne : (refOrientation H z).1.1 ≠ (refOrientation H z).1.2 := fun heq =>
    z.2 (by rw [← (refOrientation H z).2, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hpair : pairOf (refOrientation H z).1.1 (refOrientation H z).1.2 hne = z :=
    Subtype.ext (refOrientation H z).2
  unfold PathSample.baseSplit edgeSpread
  rw [dite_eq_right hne]
  dsimp only
  rw [hpair]
  have hor : (refOrientation H z).1 = ((refOrientation H z).1.1, (refOrientation H z).1.2) :=
    Prod.eta _
  rw [ite_eq_left hor]

theorem edgeSpread_static [DecidableEq H] (θ_s : StaticHyperPaths H R)
    (θ_d₁ θ_d₂ : DynHyperPaths H R) (z : HostPair H) :
    edgeSpread (assembleHyper θ_s θ_d₁) z = edgeSpread (assembleHyper θ_s θ_d₂) z := by
  unfold edgeSpread PathSample.splitSpread
  split_ifs
  · rfl
  · rfl

theorem edgeRtt_static [DecidableEq H] (θ_s : StaticHyperPaths H R)
    (θ_d₁ θ_d₂ : DynHyperPaths H R) (z : HostPair H) :
    edgeRtt (assembleHyper θ_s θ_d₁) z = edgeRtt (assembleHyper θ_s θ_d₂) z := by
  unfold edgeRtt PathSample.baseRtt
  split_ifs
  · rfl
  · rfl

theorem edgeShift_static [DecidableEq H] (θ_s : StaticHyperPaths H R)
    (θ_d₁ θ_d₂ : DynHyperPaths H R) (Δ : H → ℝ) (z : HostPair H) :
    edgeShift (assembleHyper θ_s θ_d₁) Δ z = edgeShift (assembleHyper θ_s θ_d₂) Δ z := by
  unfold edgeShift; rw [edgeRtt_static θ_s θ_d₁ θ_d₂ z]

theorem hostOffsetScale_static (θ_s : StaticHyperPaths H R)
    (θ_d₁ θ_d₂ : DynHyperPaths H R) (h : H) :
    PathSample.hostOffsetScale (assembleHyper θ_s θ_d₁) h
      = PathSample.hostOffsetScale (assembleHyper θ_s θ_d₂) h := rfl

theorem edgeSpread_shiftHyperPathsM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (θ : HyperPaths H R) (z : HostPair H) :
    edgeSpread (shiftHyperPathsM dep Δ θ) z = edgeSpread θ z := by
  unfold edgeSpread PathSample.splitSpread
  split_ifs <;> rfl

theorem edgeRtt_shiftHyperPathsM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (θ : HyperPaths H R) (z : HostPair H) :
    edgeRtt (shiftHyperPathsM dep Δ θ) z = edgeRtt θ z := by
  unfold edgeRtt PathSample.baseRtt
  split_ifs <;> rfl

theorem edgeShift_shiftHyperPathsM [DecidableEq H] (dep : Deployment H R) (Δ Δ' : H → ℝ)
    (θ : HyperPaths H R) (z : HostPair H) :
    edgeShift (shiftHyperPathsM dep Δ θ) Δ' z = edgeShift θ Δ' z := by
  unfold edgeShift; rw [edgeRtt_shiftHyperPathsM]

/-- Selector for the finite family `(pairSplitG, hostOffsetG, devStartG)` of gauge-shifted
standard-Normal coordinates in `DynCoord H R`. -/
def isGaugeFinCoord : DynCoord H R → Bool
  | .pairSplitG _ | .hostOffsetG _ | .devStartG _ => true
  | _ => false

/-- Finite-dimensional gauge shift acting ONLY on `(pairSplitG, hostOffsetG, devStartG)`. -/
def shiftGaugeFinDynM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (θ : HyperPaths H R) (ω : DynPaths H R) : DynPaths H R
  | .pairSplitG z => splitShift1D (edgeSpread θ z) (edgeShift θ Δ z) (ω (.pairSplitG z))
  | .hostOffsetG h =>
      ω (.hostOffsetG h) + offsetShiftBackM θ ω h (Δ h) / PathSample.hostOffsetScale θ h
  | .devStartG d => ω (.devStartG d) + 4 * Δ (dep.host d)
  | c => ω c

/-- `shiftGaugeFinDynM` lifted to `PathSpace H R` (fixing `θ`). -/
def shiftGaugeFinM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (p : PathSpace H R) : PathSpace H R :=
  (p.1, shiftGaugeFinDynM dep Δ p.1 p.2)

/-- **Jointly measurable full host-time gauge shift on `PathSpace H R`**, factored cleanly as
`shiftGaugeFinM dep Δ ∘ shiftPathsM dep Δ`. -/
def gaugeShiftM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (p : PathSpace H R) : PathSpace H R :=
  shiftGaugeFinM dep Δ (shiftPathsM dep Δ p)

/-- Measurable edge-split feasibility event on `PathSpace H R`. -/
def GaugeSplitFeasibleM [DecidableEq H] (p : PathSpace H R) (Δ : H → ℝ) : Prop :=
  ∀ z : HostPair H,
    sigmoid (edgeSpread p.1 z * p.2 (.pairSplitG z)) + edgeShift p.1 Δ z ∈ Set.Ioo (0 : ℝ) 1

theorem gaugeSplitFeasibleM_iff [DecidableEq H] (p : PathSpace H R) (Δ : H → ℝ) :
    GaugeSplitFeasibleM p Δ ↔ GaugeSplitFeasible p.1 p.2 Δ := by
  rw [gaugeSplitFeasible_iff_edges]
  refine forall_congr' fun z => ?_
  dsimp only
  rw [baseSplit_refOrientation p.1 p.2 z]
  rfl

theorem gaugeSplitFeasibleM_shiftPathsM [DecidableEq H] (dep : Deployment H R) (Δ Δ' : H → ℝ)
    (p : PathSpace H R) :
    GaugeSplitFeasibleM (shiftPathsM dep Δ p) Δ' ↔ GaugeSplitFeasibleM p Δ' := by
  refine forall_congr' fun z => ?_
  have hs : (shiftPathsM dep Δ p).2 (.pairSplitG z) = p.2 (.pairSplitG z) := rfl
  rw [hs]
  change sigmoid (edgeSpread (shiftHyperPathsM dep Δ p.1) z * p.2 (.pairSplitG z))
      + edgeShift (shiftHyperPathsM dep Δ p.1) Δ' z ∈ Set.Ioo (0 : ℝ) 1 ↔ _
  rw [edgeSpread_shiftHyperPathsM, edgeShift_shiftHyperPathsM]

/-- Exact agreement of `gaugeShiftM` with `gaugeShift` on every regular right-continuous path
tuple (hence on `extractPaths r` for every `r : UnifiedSpace H R`). -/
theorem gaugeShiftM_eq_gaugeShift [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    {p : PathSpace H R} (hreg : PathsRegular p.1 p.2) (hrc : PathsRightCont p.1 p.2) :
    gaugeShiftM dep Δ p = gaugeShift dep Δ p := by
  have hsh := shiftPathsM_eq_shiftPaths hrc dep Δ
  unfold gaugeShiftM shiftGaugeFinM gaugeShift
  rw [hsh]
  refine Prod.ext rfl (funext fun c => ?_)
  cases c with
  | pairSplitG z =>
    dsimp only [shiftGaugeFinDynM, gaugeShiftDyn, splitShift1D]
    have hsp : edgeSpread (shiftHyperPaths dep Δ p.1) z = edgeSpread p.1 z := by
      unfold edgeSpread PathSample.splitSpread; split_ifs <;> rfl
    have hshf : edgeShift (shiftHyperPaths dep Δ p.1) Δ z = edgeShift p.1 Δ z := by
      unfold edgeShift edgeRtt PathSample.baseRtt; split_ifs <;> rfl
    have hg : shiftDynPaths dep Δ p.1 p.2 (.pairSplitG z) = p.2 (.pairSplitG z) := rfl
    rw [hsp, hshf, hg, baseSplit_refOrientation p.1 p.2 z]
    rfl
  | hostOffsetG h =>
    dsimp only [shiftGaugeFinDynM, gaugeShiftDyn]
    have hg : shiftDynPaths dep Δ p.1 p.2 (.hostOffsetG h) = p.2 (.hostOffsetG h) := rfl
    have hsc : PathSample.hostOffsetScale (shiftHyperPaths dep Δ p.1) h
        = PathSample.hostOffsetScale p.1 h := rfl
    rw [hg, hsc, offsetShiftBackM_shiftPaths hreg h]
  | devStartG d => rfl
  | _ => rfl

/-- Exact Radon–Nikodym weight evaluated at `p : PathSpace H R` for the gauge shift `Δ`: product
of the exact Logit-Normal split densities and Gaussian shift factors on `(pairSplitG, hostOffsetG,
devStartG)`. -/
def gaugeRNAt [Fintype H] [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (p : PathSpace H R) : ℝ≥0∞ :=
  (∏ z : HostPair H, splitRN1D (edgeSpread p.1 z) (edgeShift p.1 Δ z) (p.2 (.pairSplitG z)))
    * (∏ h : H, gaussRN1D (offsetShiftM p.1 p.2 h (Δ h) / PathSample.hostOffsetScale p.1 h)
        (p.2 (.hostOffsetG h)))
    * (∏ d : Fin R, gaussRN1D (4 * Δ (dep.host d)) (p.2 (.devStartG d)))

theorem gaugeRNAt_lt_top [Fintype H] [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (p : PathSpace H R) : gaugeRNAt dep Δ p < ⊤ := by
  unfold gaugeRNAt
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) ?_
  · exact ENNReal.prod_lt_top fun z _ => splitRN1D_lt_top _ _ _
  · exact ENNReal.prod_lt_top fun h _ => gaussRN1D_lt_top _ _
  · exact ENNReal.prod_lt_top fun d _ => gaussRN1D_lt_top _ _

/-! ### Measurability of `offsetShiftM`, `shiftGaugeFinM`, `gaugeShiftM`, and `gaugeRNAt` -/

private theorem measurable_edgeSpread [DecidableEq H] (z : HostPair H) :
    Measurable fun θ : HyperPaths H R => edgeSpread θ z := by
  unfold edgeSpread PathSample.splitSpread
  split_ifs with h
  · exact measurable_const
  · refine measurable_const.mul (measurable_sigmoid.comp ?_)
    let i := (refOrientation H z).1.1
    let j := (refOrientation H z).1.2
    have hdrv : Measurable fun θ : HyperPaths H R =>
        PathSample.xiPairNet θ i j + (2 / 5) * θ (.xiPairRoute (pairOf i j h)) :=
      (measurable_xiPairNet i j).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.xiPairRoute (pairOf i j h))))
    exact (measurable_const.add (measurable_const.mul hdrv)).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.pairSplitSpreadG (pairOf i j h))))

private theorem measurable_edgeRtt [DecidableEq H] (z : HostPair H) :
    Measurable fun θ : HyperPaths H R => edgeRtt θ z := by
  unfold edgeRtt PathSample.baseRtt
  split_ifs with h
  · exact measurable_const
  · refine Real.continuous_exp.measurable.comp ?_
    let i := (refOrientation H z).1.1
    let j := (refOrientation H z).1.2
    have hdrv : Measurable fun θ : HyperPaths H R =>
        PathSample.xiPairNet θ i j + (7 / 20) * θ (.xiPairRoute (pairOf i j h)) :=
      (measurable_xiPairNet i j).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.xiPairRoute (pairOf i j h))))
    exact ((measurable_const.add (measurable_const.mul hdrv)).add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.pairBaseRttG (pairOf i j h)))))

private theorem measurable_edgeShift [DecidableEq H] (Δ : H → ℝ) (z : HostPair H) :
    Measurable fun θ : HyperPaths H R => edgeShift θ Δ z :=
  measurable_const.div (measurable_edgeRtt z)

private theorem measurable_hostOffsetScale (h : H) :
    Measurable fun θ : HyperPaths H R => PathSample.hostOffsetScale θ h :=
  (measurable_logNorm _ _).comp (measurable_pi_apply (HyperCoord.hostOffsetScaleG h))

private theorem measurable_hostLogRateAtM (h : H) :
    Measurable fun q : PathSpace H R × ℝ => hostLogRateAtM q.1.1 q.1.2 h q.2 := by
  unfold hostLogRateAtM rawHostLogRateAtM
  refine continuous_clampLogRate.measurable.comp ?_
  have hbase : Measurable fun q : PathSpace H R × ℝ =>
      PathSample.hostSkewScale q.1.1 h * q.1.2 (.hostLogRateG h) :=
    (((measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.hostSkewScaleG h)).comp
          (measurable_fst.comp measurable_fst))).mul
      ((measurable_pi_apply (DynCoord.hostLogRateG h)).comp
        (measurable_snd.comp measurable_fst)))
  have hband : ∀ k : Fin 2, Measurable fun q : PathSpace H R × ℝ =>
      scaledBandM (PathSample.hostWanderAmp q.1.1 h k) (PathSample.hostWanderTime q.1.1 h k)
        (q.1.2 (.hostWanderGP h k)) q.2 := fun k => by
    unfold scaledBandM
    have hν : Measurable fun q : PathSpace H R × ℝ => PathSample.hostWanderAmp q.1.1 h k :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.hostWanderAmpG h k)).comp
          (measurable_fst.comp measurable_fst))
    refine hν.mul (measurable_intervalIntegral_prod ?_ 0 1)
    have hW := (meas_hostWanderGP (R := R) h k).comp
      (measurable_snd.comp (measurable_fst.comp
        (measurable_fst : Measurable fun r : (PathSpace H R × ℝ) × ℝ => r.1)))
    have hτ : Measurable fun r : (PathSpace H R × ℝ) × ℝ =>
        PathSample.hostWanderTime r.1.1.1 h k :=
      (measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.hostWanderTimeG h k)).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    have harg : Measurable fun r : (PathSpace H R × ℝ) × ℝ =>
        r.1.2 / PathSample.hostWanderTime r.1.1.1 h k - r.2 :=
      ((measurable_snd.comp measurable_fst).div hτ).sub measurable_snd
    exact continuous_tanh.measurable.comp (measurable_valueAfter_of hW harg)
  refine hbase.add ?_
  simp_rw [Fin.sum_univ_two]
  exact (hband 0).add (hband 1)

theorem measurable_offsetShiftM (h : H) (Δh : ℝ) :
    Measurable fun p : PathSpace H R => offsetShiftM p.1 p.2 h Δh := by
  have hm : Measurable (Function.uncurry fun (p : PathSpace H R) (u : ℝ) =>
      Real.exp (hostLogRateAtM p.1 p.2 h u)) :=
    Real.continuous_exp.measurable.comp (measurable_hostLogRateAtM h)
  exact measurable_intervalIntegral_prod hm 0 (-Δh)

theorem measurable_offsetShiftBackM (h : H) (Δh : ℝ) :
    Measurable fun p : PathSpace H R => offsetShiftBackM p.1 p.2 h Δh :=
  (measurable_offsetShiftM h (-Δh)).neg

theorem measurable_shiftGaugeFinDynM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable fun p : PathSpace H R => shiftGaugeFinDynM dep Δ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun c => ?_
  cases c with
  | pairSplitG z =>
    dsimp only [shiftGaugeFinDynM, splitShift1D]
    have hν : Measurable fun p : PathSpace H R => edgeSpread p.1 z :=
      (measurable_edgeSpread z).comp measurable_fst
    have ha : Measurable fun p : PathSpace H R => edgeShift p.1 Δ z :=
      (measurable_edgeShift Δ z).comp measurable_fst
    have hg : Measurable fun p : PathSpace H R => p.2 (.pairSplitG z) :=
      (measurable_pi_apply (DynCoord.pairSplitG z)).comp measurable_snd
    have hs : Measurable fun p : PathSpace H R => sigmoid (edgeSpread p.1 z * p.2 (.pairSplitG z))
        + edgeShift p.1 Δ z :=
      (continuous_sigmoid.measurable.comp (hν.mul hg)).add ha
    exact Measurable.ite (measurableSet_Ioo.preimage hs) ((measurable_logit.comp hs).div hν) hg
  | hostOffsetG h =>
    dsimp only [shiftGaugeFinDynM]
    exact ((measurable_pi_apply (DynCoord.hostOffsetG h)).comp measurable_snd).add
      ((measurable_offsetShiftBackM h (Δ h)).div
        ((measurable_hostOffsetScale h).comp measurable_fst))
  | devStartG d =>
    dsimp only [shiftGaugeFinDynM]
    exact ((measurable_pi_apply (DynCoord.devStartG d)).comp measurable_snd).add measurable_const
  | _ => exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_shiftGaugeFinM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (shiftGaugeFinM dep Δ) :=
  measurable_fst.prodMk (measurable_shiftGaugeFinDynM dep Δ)

theorem measurable_gaugeShiftM [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (gaugeShiftM dep Δ) :=
  (measurable_shiftGaugeFinM dep Δ).comp (measurable_shiftPathsM dep Δ)

theorem measurableSet_gaugeSplitFeasibleM [Countable H] [DecidableEq H] (Δ : H → ℝ) :
    MeasurableSet {p : PathSpace H R | GaugeSplitFeasibleM p Δ} := by
  have hset : {p : PathSpace H R | GaugeSplitFeasibleM p Δ}
      = ⋂ z : HostPair H, {p : PathSpace H R |
          sigmoid (edgeSpread p.1 z * p.2 (.pairSplitG z)) + edgeShift p.1 Δ z
            ∈ Set.Ioo (0 : ℝ) 1} := by
    ext p; simp [GaugeSplitFeasibleM]
  rw [hset]
  refine MeasurableSet.iInter fun z => ?_
  have hs : Measurable fun p : PathSpace H R =>
      sigmoid (edgeSpread p.1 z * p.2 (.pairSplitG z)) + edgeShift p.1 Δ z :=
    (continuous_sigmoid.measurable.comp
      (((measurable_edgeSpread z).comp measurable_fst).mul
        ((measurable_pi_apply (DynCoord.pairSplitG z)).comp measurable_snd))).add
      ((measurable_edgeShift Δ z).comp measurable_fst)
  exact measurableSet_Ioo.preimage hs

theorem measurable_gaugeRNAt [Fintype H] [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ) :
    Measurable (gaugeRNAt dep Δ) := by
  unfold gaugeRNAt
  refine (Finset.measurable_prod _ fun z _ => ?_).mul
    (Finset.measurable_prod _ fun h _ => ?_) |>.mul
    (Finset.measurable_prod _ fun d _ => ?_)
  · unfold splitRN1D
    have hν : Measurable fun p : PathSpace H R => edgeSpread p.1 z :=
      (measurable_edgeSpread z).comp measurable_fst
    have ha : Measurable fun p : PathSpace H R => edgeShift p.1 Δ z :=
      (measurable_edgeShift Δ z).comp measurable_fst
    have hs : Measurable fun p : PathSpace H R =>
        sigmoid (edgeSpread p.1 z * p.2 (.pairSplitG z)) :=
      continuous_sigmoid.measurable.comp
        (hν.mul ((measurable_pi_apply (DynCoord.pairSplitG z)).comp measurable_snd))
    have hsa := hs.add ha
    have hpdf : Measurable fun q : ℝ × ℝ => gaugeLogitNormalPDF q.1 q.2 := by
      unfold gaugeLogitNormalPDF
      refine Measurable.ite (measurableSet_Ioo.preimage measurable_snd) ?_ measurable_const
      exact ((measurable_gaussianPDFReal 0 1).comp
        ((measurable_logit.comp measurable_snd).div measurable_fst)).div
        ((measurable_fst.mul measurable_snd).mul (measurable_const.sub measurable_snd))
    exact Measurable.ite (measurableSet_Ioo.preimage hsa)
      (((measurable_comp_prod hpdf hν hsa).div
        (measurable_comp_prod hpdf hν hs)).ennreal_ofReal) measurable_const
  · unfold gaussRN1D
    have hb : Measurable fun p : PathSpace H R =>
        offsetShiftM p.1 p.2 h (Δ h) / PathSample.hostOffsetScale p.1 h :=
      (measurable_offsetShiftM h (Δ h)).div ((measurable_hostOffsetScale h).comp measurable_fst)
    have hg : Measurable fun p : PathSpace H R => p.2 (.hostOffsetG h) :=
      (measurable_pi_apply (DynCoord.hostOffsetG h)).comp measurable_snd
    exact (Real.continuous_exp.measurable.comp
      ((hb.neg.mul hg).sub ((hb.pow_const 2).div_const 2))).ennreal_ofReal
  · exact (measurable_gaussRN1D (4 * Δ (dep.host d))).comp
      ((measurable_pi_apply (DynCoord.devStartG d)).comp measurable_snd)

/-! ### Exact Radon–Nikodym change of variables on `dynPathMeasure` and `pathMeasure` -/

private abbrev GaugeFinIdx (H : Type) (R : ℕ) := HostPair H ⊕ H ⊕ Fin R

private def gaugeFinToCoord :
    GaugeFinIdx H R → {c : DynCoord H R // isGaugeFinCoord c = true}
  | .inl z => ⟨.pairSplitG z, rfl⟩
  | .inr (.inl h) => ⟨.hostOffsetG h, rfl⟩
  | .inr (.inr d) => ⟨.devStartG d, rfl⟩

private def coordToGaugeFin :
    {c : DynCoord H R // isGaugeFinCoord c = true} → GaugeFinIdx H R
  | ⟨.pairSplitG z, _⟩ => .inl z
  | ⟨.hostOffsetG h, _⟩ => .inr (.inl h)
  | ⟨.devStartG d, _⟩ => .inr (.inr d)

private def gaugeFinEquiv :
    {c : DynCoord H R // isGaugeFinCoord c = true} ≃ GaugeFinIdx H R where
  toFun := coordToGaugeFin
  invFun := gaugeFinToCoord
  left_inv := fun ⟨c, hc⟩ => by cases c <;> simp [isGaugeFinCoord] at hc <;> rfl
  right_inv := fun idx => by rcases idx with z | h | d <;> rfl

private theorem offsetShiftM_mergePi_indep (θ : HyperPaths H R)
    (y : (c : {c : DynCoord H R // isGaugeFinCoord c = false}) → c.1.PathVal)
    (x₁ x₂ : (c : {c : DynCoord H R // isGaugeFinCoord c = true}) → c.1.PathVal)
    (h : H) (Δh : ℝ) :
    offsetShiftM θ (mergePi isGaugeFinCoord (x₁, y)) h Δh
      = offsetShiftM θ (mergePi isGaugeFinCoord (x₂, y)) h Δh := by
  unfold offsetShiftM hostLogRateAtM rawHostLogRateAtM
  rfl

private theorem offsetShiftBackM_mergePi_indep (θ : HyperPaths H R)
    (y : (c : {c : DynCoord H R // isGaugeFinCoord c = false}) → c.1.PathVal)
    (x₁ x₂ : (c : {c : DynCoord H R // isGaugeFinCoord c = true}) → c.1.PathVal)
    (h : H) (Δh : ℝ) :
    offsetShiftBackM θ (mergePi isGaugeFinCoord (x₁, y)) h Δh
      = offsetShiftBackM θ (mergePi isGaugeFinCoord (x₂, y)) h Δh :=
  congrArg Neg.neg (offsetShiftM_mergePi_indep θ y x₁ x₂ h (-Δh))

/-- **Exact finite-dimensional Radon–Nikodym change of variables for `shiftGaugeFinDynM`** under
`dynPathMeasure`, for EVERY fixed `θ : HyperPaths H R`. -/
theorem lintegral_shiftGaugeFinDynM [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (Δ : H → ℝ) (θ : HyperPaths H R)
    {Φ : DynPaths H R → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, {ω : DynPaths H R | GaugeSplitFeasibleM (θ, ω) Δ}.indicator
        (fun ω => Φ (shiftGaugeFinDynM dep Δ θ ω)) ω ∂dynPathMeasure
      = ∫⁻ ω, gaugeRNAt dep (-Δ) (θ, ω) * Φ ω ∂dynPathMeasure := by
  let S := {c : DynCoord H R // isGaugeFinCoord c = true}
  let Rest := {c : DynCoord H R // isGaugeFinCoord c = false}
  have hsplit := infinitePi_split_mp (dynPathLaw (H := H) (R := R)) isGaugeFinCoord
  have hmerge := infinitePi_merge_mp (dynPathLaw (H := H) (R := R)) isGaugeFinCoord
  let μFin := Measure.infinitePi (fun c : S => dynPathLaw c.1)
  let μRest := Measure.infinitePi (fun c : Rest => dynPathLaw c.1)
  let μIdx : Measure (GaugeFinIdx H R → ℝ) :=
    Measure.infinitePi (fun _ : GaugeFinIdx H R => gaussianReal 0 1)
  let unpack : ((c : S) → c.1.PathVal) → (GaugeFinIdx H R → ℝ) := fun x idx =>
    match idx with
    | .inl z => x ⟨.pairSplitG z, rfl⟩
    | .inr (.inl h) => x ⟨.hostOffsetG h, rfl⟩
    | .inr (.inr d) => x ⟨.devStartG d, rfl⟩
  let pack : (GaugeFinIdx H R → ℝ) → ((c : S) → c.1.PathVal) := fun v c =>
    match c with
    | ⟨.pairSplitG z, _⟩ => v (.inl z)
    | ⟨.hostOffsetG h, _⟩ => v (.inr (.inl h))
    | ⟨.devStartG d, _⟩ => v (.inr (.inr d))
  have hunpack_m : Measurable unpack := measurable_pi_iff.mpr fun idx => by
    rcases idx with z | h | d
    · exact measurable_pi_apply (⟨.pairSplitG z, rfl⟩ : S)
    · exact measurable_pi_apply (⟨.hostOffsetG h, rfl⟩ : S)
    · exact measurable_pi_apply (⟨.devStartG d, rfl⟩ : S)
  have hpack_m : Measurable pack := measurable_pi_iff.mpr fun ⟨c, hc⟩ => by
    cases c <;> simp [isGaugeFinCoord] at hc
    · exact measurable_pi_apply (Sum.inl _ : GaugeFinIdx H R)
    · exact measurable_pi_apply (Sum.inr (Sum.inr _) : GaugeFinIdx H R)
    · exact measurable_pi_apply (Sum.inr (Sum.inl _) : GaugeFinIdx H R)
  have hmp_pack : MeasurePreserving pack μIdx μFin := by
    refine ⟨hpack_m, ?_⟩
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hmeas_pi : MeasurableSet (Set.pi (s : Set S) t) :=
      MeasurableSet.pi s.countable_toSet fun c _ => ht c
    rw [Measure.map_apply hpack_m hmeas_pi]
    let s' : Finset (GaugeFinIdx H R) := s.map gaugeFinEquiv.toEmbedding
    let t' : (idx : GaugeFinIdx H R) → Set ℝ := fun idx =>
      match idx with
      | .inl z => t ⟨.pairSplitG z, rfl⟩
      | .inr (.inl h) => t ⟨.hostOffsetG h, rfl⟩
      | .inr (.inr d) => t ⟨.devStartG d, rfl⟩
    have ht' : ∀ idx, MeasurableSet (t' idx) := fun idx => by
      rcases idx with z | h | d
      · exact ht ⟨.pairSplitG z, rfl⟩
      · exact ht ⟨.hostOffsetG h, rfl⟩
      · exact ht ⟨.devStartG d, rfl⟩
    have hpre : pack ⁻¹' Set.pi (s : Set S) t = Set.pi (s' : Set (GaugeFinIdx H R)) t' := by
      ext v
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro hv idx ⟨⟨c, hc⟩, hcs, rfl⟩
        cases c <;> simp [isGaugeFinCoord] at hc
        · exact hv ⟨.pairSplitG _, rfl⟩ hcs
        · exact hv ⟨.devStartG _, rfl⟩ hcs
        · exact hv ⟨.hostOffsetG _, rfl⟩ hcs
      · intro hv ⟨c, hc⟩ hcs
        cases c <;> simp [isGaugeFinCoord] at hc
        · exact hv (.inl _) ⟨⟨.pairSplitG _, rfl⟩, hcs, rfl⟩
        · exact hv (.inr (.inr _)) ⟨⟨.devStartG _, rfl⟩, hcs, rfl⟩
        · exact hv (.inr (.inl _)) ⟨⟨.hostOffsetG _, rfl⟩, hcs, rfl⟩
    rw [hpre, Measure.infinitePi_pi _ fun idx _ => ht' idx, Finset.prod_map]
    refine Finset.prod_congr rfl fun ⟨c, hc⟩ _ => ?_
    cases c <;> simp [isGaugeFinCoord] at hc
    all_goals
      simp only [gaugeFinEquiv, Equiv.toEmbedding_apply, Equiv.coe_fn_mk, coordToGaugeFin, t',
        dynPathLaw, dynCoordLaw, extractDynCoord, Measure.map_id]
  have hfeas_m : MeasurableSet {ω : DynPaths H R | GaugeSplitFeasibleM (θ, ω) Δ} :=
    (measurableSet_gaugeSplitFeasibleM Δ).preimage (measurable_const.prodMk measurable_id)
  have hsh_m : Measurable (shiftGaugeFinDynM dep Δ θ) :=
    measurable_comp_prod (measurable_shiftGaugeFinDynM dep Δ) measurable_const measurable_id
  have hL_m : Measurable fun ω : DynPaths H R =>
      {ω : DynPaths H R | GaugeSplitFeasibleM (θ, ω) Δ}.indicator
        (fun ω => Φ (shiftGaugeFinDynM dep Δ θ ω)) ω :=
    (hΦ.comp hsh_m).indicator hfeas_m
  have hRN_m : Measurable fun ω : DynPaths H R => gaugeRNAt dep (-Δ) (θ, ω) :=
    (measurable_gaugeRNAt dep (-Δ)).comp (measurable_const.prodMk measurable_id)
  have hR_m : Measurable fun ω : DynPaths H R => gaugeRNAt dep (-Δ) (θ, ω) * Φ ω := hRN_m.mul hΦ
  have hL_p : Measurable fun p : ((c : S) → c.1.PathVal) × ((c : Rest) → c.1.PathVal) =>
      {ω : DynPaths H R | GaugeSplitFeasibleM (θ, ω) Δ}.indicator
        (fun ω => Φ (shiftGaugeFinDynM dep Δ θ ω)) (mergePi isGaugeFinCoord p) :=
    hL_m.comp (measurable_mergePi isGaugeFinCoord)
  have hR_p : Measurable fun p : ((c : S) → c.1.PathVal) × ((c : Rest) → c.1.PathVal) =>
      gaugeRNAt dep (-Δ) (θ, mergePi isGaugeFinCoord p) * Φ (mergePi isGaugeFinCoord p) :=
    hR_m.comp (measurable_mergePi isGaugeFinCoord)
  unfold dynPathMeasure
  rw [← hmerge.map_eq, lintegral_map hL_m (measurable_mergePi isGaugeFinCoord),
    lintegral_map hR_m (measurable_mergePi isGaugeFinCoord),
    lintegral_prod_symm _ hL_p.aemeasurable, lintegral_prod_symm _ hR_p.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hLy_m : Measurable fun x : (c : S) → c.1.PathVal =>
      {ω : DynPaths H R | GaugeSplitFeasibleM (θ, ω) Δ}.indicator
        (fun ω => Φ (shiftGaugeFinDynM dep Δ θ ω)) (mergePi isGaugeFinCoord (x, y)) :=
    hL_m.comp ((measurable_mergePi isGaugeFinCoord).comp (measurable_id.prodMk measurable_const))
  have hRy_m : Measurable fun x : (c : S) → c.1.PathVal =>
      gaugeRNAt dep (-Δ) (θ, mergePi isGaugeFinCoord (x, y))
        * Φ (mergePi isGaugeFinCoord (x, y)) :=
    hR_m.comp ((measurable_mergePi isGaugeFinCoord).comp (measurable_id.prodMk measurable_const))
  have hmp_map : μIdx.map pack = Measure.infinitePi (fun c : S => dynPathLaw c.1) := hmp_pack.map_eq
  rw [← hmp_map, lintegral_map hLy_m hpack_m, lintegral_map hRy_m hpack_m]
  let ω₀ : DynPaths H R := mergePi isGaugeFinCoord (pack 0, y)
  let bH : H → ℝ := fun h => offsetShiftBackM θ ω₀ h (Δ h) / PathSample.hostOffsetScale θ h
  let A : GaugeFinIdx H R → Set ℝ
    | .inl z => {g : ℝ | sigmoid (edgeSpread θ z * g) + edgeShift θ Δ z ∈ Set.Ioo (0 : ℝ) 1}
    | .inr (.inl _) => Set.univ
    | .inr (.inr _) => Set.univ
  let T : GaugeFinIdx H R → ℝ → ℝ
    | .inl z => splitShift1D (edgeSpread θ z) (edgeShift θ Δ z)
    | .inr (.inl h) => fun g => g + bH h
    | .inr (.inr d) => fun g => g + 4 * Δ (dep.host d)
  let w : GaugeFinIdx H R → ℝ → ℝ≥0∞
    | .inl z => splitRN1D (edgeSpread θ z) (-edgeShift θ Δ z)
    | .inr (.inl h) => gaussRN1D (-bH h)
    | .inr (.inr d) => gaussRN1D (-(4 * Δ (dep.host d)))
  have hA_m : ∀ idx, MeasurableSet (A idx) := fun idx => by
    rcases idx with z | h | d
    · exact measurableSet_Ioo.preimage
        ((continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)).add
          measurable_const)
    · exact MeasurableSet.univ
    · exact MeasurableSet.univ
  have hT_m : ∀ idx, Measurable (T idx) := fun idx => by
    rcases idx with z | h | d
    · exact measurable_splitShift1D _ _
    · exact measurable_id.add measurable_const
    · exact measurable_id.add measurable_const
  have hw_m : ∀ idx, Measurable (w idx) := fun idx => by
    rcases idx with z | h | d
    · exact measurable_splitRN1D _ _
    · exact measurable_gaussRN1D _
    · exact measurable_gaussRN1D _
  have h1d : ∀ idx (φ : ℝ → ℝ≥0∞), Measurable φ →
      ∫⁻ g, (A idx).indicator (fun r => φ (T idx r)) g ∂gaussianReal 0 1
        = ∫⁻ g, w idx g * φ g ∂gaussianReal 0 1 := fun idx φ hφ => by
    rcases idx with z | h | d
    · exact lintegral_splitShift1D_indicator (edgeSpread_pos θ z) (edgeShift θ Δ z) hφ
    · simpa [A, T, w] using lintegral_gaussianReal_add (bH h) hφ
    · simpa [A, T, w] using lintegral_gaussianReal_add (4 * Δ (dep.host d)) hφ
  let Φy : (GaugeFinIdx H R → ℝ) → ℝ≥0∞ := fun v => Φ (mergePi isGaugeFinCoord (pack v, y))
  have hΦy_m : Measurable Φy :=
    hΦ.comp ((measurable_mergePi isGaugeFinCoord).comp (hpack_m.prodMk measurable_const))
  have hmain := lintegral_infinitePi_finset_coordwise
    (fun _ : GaugeFinIdx H R => gaussianReal 0 1) A hA_m T hT_m w hw_m h1d Finset.univ hΦy_m
  refine (lintegral_congr fun v => ?_).trans (hmain.trans (lintegral_congr fun v => ?_))
  · have hmem : mergePi isGaugeFinCoord (pack v, y)
          ∈ {ω : DynPaths H R | GaugeSplitFeasibleM (θ, ω) Δ}
        ↔ v ∈ (↑(Finset.univ : Finset (GaugeFinIdx H R)) : Set (GaugeFinIdx H R)).pi A := by
      simp only [Set.mem_ofPred_eq, GaugeSplitFeasibleM, Finset.coe_univ, Set.mem_univ_pi]
      constructor
      · intro hv idx
        rcases idx with z | h | d
        · exact hv z
        · trivial
        · trivial
      · intro hv z
        exact hv (.inl z)
    have hshift : shiftGaugeFinDynM dep Δ θ (mergePi isGaugeFinCoord (pack v, y))
        = mergePi isGaugeFinCoord (pack (fun idx => if idx ∈ Finset.univ then T idx (v idx)
            else v idx), y) := by
      funext c
      cases c with
      | pairSplitG z => simp [shiftGaugeFinDynM, mergePi, isGaugeFinCoord, pack, T]
      | hostOffsetG h =>
        unfold shiftGaugeFinDynM
        rw [offsetShiftBackM_mergePi_indep θ y (pack v) (pack 0) h (Δ h)]
        simp [mergePi, isGaugeFinCoord, pack, T, bH, ω₀]
      | devStartG d => simp [shiftGaugeFinDynM, mergePi, isGaugeFinCoord, pack, T]
      | _ => rfl
    by_cases hv : v ∈ (↑(Finset.univ : Finset (GaugeFinIdx H R)) : Set (GaugeFinIdx H R)).pi A
    · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv]
      dsimp only [Φy]; rw [hshift]
    · rw [Set.indicator_of_notMem (fun h => hv (hmem.mp h)), Set.indicator_of_notMem hv]
  · dsimp only [Φy]
    congr 1
    unfold gaugeRNAt
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun z _ => ?_
        dsimp only [w]; rw [edgeShift_neg]; rfl
      · refine Finset.prod_congr rfl fun h _ => ?_
        dsimp only [w, bH]
        have hb : -bH h = offsetShiftM θ (mergePi isGaugeFinCoord (pack v, y)) h ((-Δ) h)
            / PathSample.hostOffsetScale θ h := by
          dsimp only [bH, offsetShiftBackM]
          rw [neg_div, neg_neg, Pi.neg_apply,
            offsetShiftM_mergePi_indep θ y (pack 0) (pack v) h (-Δ h)]
        rw [hb]; rfl
    · refine Finset.prod_congr rfl fun d _ => ?_
      dsimp only [w]
      rw [show -(4 * Δ (dep.host d)) = 4 * (-Δ) (dep.host d) by simp [mul_neg]]; rfl

/-- **Exact conditional Radon–Nikodym change-of-variables for full `gaugeShiftM`** given ANY
static hyperparameter draw `θ_s : StaticHyperPaths H R` under `condPathMeasure`. -/
theorem lintegral_gaugeShiftM_condPath [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (Δ : H → ℝ) (θ_s : StaticHyperPaths H R)
    {Ψ : PathSpace H R → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ q, {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
        (fun p => Ψ (gaugeShiftM dep Δ p)) (assemblePaths θ_s q) ∂condPathMeasure
      = ∫⁻ q, gaugeRNAt dep (-Δ) (assemblePaths θ_s q) * Ψ (assemblePaths θ_s q)
          ∂condPathMeasure := by
  have hmp := mp_shiftCondPathsM dep Δ θ_s
  let G : PathSpace H R → ℝ≥0∞ :=
    {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
      (fun p => Ψ (shiftGaugeFinM dep Δ p))
  have hG_m : Measurable G :=
    (hΨ.comp (measurable_shiftGaugeFinM dep Δ)).indicator (measurableSet_gaugeSplitFeasibleM Δ)
  have hrew : (fun q : DynHyperPaths H R × DynPaths H R =>
        {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
          (fun p => Ψ (gaugeShiftM dep Δ p)) (assemblePaths θ_s q))
      = fun q => G (assemblePaths θ_s (shiftCondPathsM dep Δ θ_s q)) := by
    funext q
    rw [assemblePaths_shiftCondPathsM dep Δ θ_s q]
    dsimp only [G, gaugeShiftM]
    by_cases hf : GaugeSplitFeasibleM (assemblePaths θ_s q) Δ
    · rw [Set.indicator_of_mem hf,
        Set.indicator_of_mem ((gaugeSplitFeasibleM_shiftPathsM dep Δ Δ _).mpr hf)]
    · rw [Set.indicator_of_notMem hf,
        Set.indicator_of_notMem (fun h => hf ((gaugeSplitFeasibleM_shiftPathsM dep Δ Δ _).mp h))]
  have hG_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R => G (assemblePaths θ_s q) :=
    hG_m.comp (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  have hR_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
      gaugeRNAt dep (-Δ) (assemblePaths θ_s q) * Ψ (assemblePaths θ_s q) :=
    ((measurable_gaugeRNAt dep (-Δ)).mul hΨ).comp
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  rw [hrew, ← lintegral_map hG_cond (measurable_shiftCondPathsM dep Δ θ_s), hmp.map_eq,
    condPathMeasure, lintegral_prod _ hG_cond.aemeasurable,
    lintegral_prod _ hR_cond.aemeasurable]
  refine lintegral_congr fun θ_d => ?_
  have hΨ_sec : Measurable fun ω : DynPaths H R => Ψ (assembleHyper θ_s θ_d, ω) :=
    hΨ.comp (measurable_const.prodMk measurable_id)
  exact lintegral_shiftGaugeFinDynM dep Δ (assembleHyper θ_s θ_d) hΨ_sec

/-- **Exact unconditional Radon–Nikodym change-of-variables for full `gaugeShiftM`** under
`pathMeasure = unifiedMeasure.map extractPaths`. -/
theorem lintegral_gaugeShiftM_path [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (Δ : H → ℝ)
    {Ψ : PathSpace H R → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ p, {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
        (fun p => Ψ (gaugeShiftM dep Δ p)) p ∂pathMeasure
      = ∫⁻ p, gaugeRNAt dep (-Δ) p * Ψ p ∂pathMeasure := by
  have hL_m : Measurable fun p : PathSpace H R =>
      {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
        (fun p => Ψ (gaugeShiftM dep Δ p)) p :=
    (hΨ.comp (measurable_gaugeShiftM dep Δ)).indicator (measurableSet_gaugeSplitFeasibleM Δ)
  have hR_m : Measurable fun p : PathSpace H R => gaugeRNAt dep (-Δ) p * Ψ p :=
    (measurable_gaugeRNAt dep (-Δ)).mul hΨ
  have hL_a : Measurable fun a : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
      {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
        (fun p => Ψ (gaugeShiftM dep Δ p)) (assemblePaths a.1 a.2) :=
    hL_m.comp measurable_assemblePaths
  have hR_a : Measurable fun a : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
      gaugeRNAt dep (-Δ) (assemblePaths a.1 a.2) * Ψ (assemblePaths a.1 a.2) :=
    hR_m.comp measurable_assemblePaths
  rw [← map_assemblePaths_eq, lintegral_map hL_m measurable_assemblePaths,
    lintegral_map hR_m measurable_assemblePaths,
    lintegral_prod _ hL_a.aemeasurable, lintegral_prod _ hR_a.aemeasurable]
  exact lintegral_congr fun θ_s => lintegral_gaugeShiftM_condPath dep Δ θ_s hΨ

end RadonNikodym

/-! ## Section 6: Graph-Laplacian peer-mesh Bayes asymmetry lower bounds on `UnifiedWorld` -/

section GraphLaplacianLower

private theorem ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_right h c⁻¹
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul, one_mul] at h1

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem real_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod s hf0 hf1

/-! ### Part 6.1: Exact 1D Logit-Normal Hellinger–Fisher bound and 1D Gaussian affinity -/

/-- Unit 1D cutoff factor (`1`, retained for API compatibility after replacing the trapezoid
cutoff by the exact global Logit-Normal Hellinger–Fisher bound). -/
def splitCutoffMean1D (_ν : ℝ) : ℝ := 1

theorem one_third_le_splitCutoffMean1D {ν : ℝ} (_hν0 : 0 < ν) (_hν1 : ν < 1) :
    1 / 3 ≤ splitCutoffMean1D ν := by
  unfold splitCutoffMean1D; norm_num

theorem splitCutoffMean1D_le_one (ν : ℝ) : splitCutoffMean1D ν ≤ 1 := le_rfl

theorem splitCutoffMean1D_pos {ν : ℝ} (_hν0 : 0 < ν) (_hν1 : ν < 1) :
    0 < splitCutoffMean1D ν := by
  unfold splitCutoffMean1D; norm_num

/-- Exact 1D standard-Gaussian MGF in `ℝ≥0∞`: `E[exp (a * g)] = exp (a^2 / 2)`. -/
private theorem lintegral_exp_mul_gaussianReal (a : ℝ) :
    ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (a * g)) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  have hrew : ∀ g : ℝ, ENNReal.ofReal (Real.exp (a * g))
      = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * gaussRN1D (-a) g := fun g => by
    unfold gaussRN1D
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp_rw [hrew]
  rw [lintegral_const_mul _ (measurable_gaussRN1D (-a))]
  have h1 := lintegral_gaussianReal_add a (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h1
  rw [← h1, mul_one]

/-- Exact shifted second moment of `N(0, 1)` in `ℝ≥0∞`: `E[(g + a)^2] = 1 + a^2`. -/
private theorem lintegral_sq_add_gaussianReal (a : ℝ) :
    ∫⁻ g : ℝ, ENNReal.ofReal ((g + a) ^ 2) ∂gaussianReal 0 1
      = ENNReal.ofReal (1 + a ^ 2) := by
  have hmem2 : MemLp (fun g : ℝ => g) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hint1 : Integrable (fun g : ℝ => g) (gaussianReal 0 1) := hmem2.integrable (by norm_num)
  have hint2 : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) := hmem2.integrable_sq
  have hint_all : Integrable (fun g : ℝ => (g + a) ^ 2) (gaussianReal 0 1) := by
    have hrew : (fun g : ℝ => (g + a) ^ 2) = fun g => (g ^ 2 + (2 * a) * g) + a ^ 2 :=
      funext fun g => by ring
    rw [hrew]
    exact (hint2.add (hint1.const_mul _)).add (integrable_const _)
  have hmean : ∫ g : ℝ, g ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hsq : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hint_eq : ∫ g : ℝ, (g + a) ^ 2 ∂gaussianReal 0 1 = 1 + a ^ 2 := by
    have hrew : (fun g : ℝ => (g + a) ^ 2) = fun g => (g ^ 2 + (2 * a) * g) + a ^ 2 :=
      funext fun g => by ring
    have hint12 : Integrable (fun g : ℝ => g ^ 2 + (2 * a) * g) (gaussianReal 0 1) :=
      hint2.add (hint1.const_mul (2 * a))
    rw [hrew, integral_add hint12 (integrable_const (a ^ 2)),
      integral_add hint2 (hint1.const_mul (2 * a)), integral_const_mul, integral_const]
    simp [hsq, hmean]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_all (Eventually.of_forall fun _ => sq_nonneg _),
    hint_eq]

/-- Exact 1D Gaussian tilted second moment in `ℝ≥0∞`:
`E[g^2 * exp (a * g)] = (1 + a^2) * exp (a^2 / 2)`. -/
private theorem lintegral_sq_mul_exp_gaussianReal (a : ℝ) :
    ∫⁻ g : ℝ, ENNReal.ofReal (g ^ 2 * Real.exp (a * g)) ∂gaussianReal 0 1
      = ENNReal.ofReal ((1 + a ^ 2) * Real.exp (a ^ 2 / 2)) := by
  have hrew : ∀ g : ℝ, ENNReal.ofReal (g ^ 2 * Real.exp (a * g))
      = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * (gaussRN1D (-a) g * ENNReal.ofReal (g ^ 2)) :=
    fun g => by
      unfold gaussRN1D
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← mul_assoc, ← Real.exp_add]
      congr 1
      rw [show a ^ 2 / 2 + (-(-a) * g - (-a) ^ 2 / 2) = a * g by ring, mul_comm]
  simp_rw [hrew]
  have hm_prod : Measurable fun g : ℝ => gaussRN1D (-a) g * ENNReal.ofReal (g ^ 2) :=
    (measurable_gaussRN1D (-a)).mul ((measurable_id.pow_const 2).ennreal_ofReal)
  have hm_sq : Measurable fun g : ℝ => ENNReal.ofReal (g ^ 2) :=
    (measurable_id.pow_const 2).ennreal_ofReal
  rw [lintegral_const_mul _ hm_prod, ← lintegral_gaussianReal_add a hm_sq,
    lintegral_sq_add_gaussianReal a, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

private theorem exp_half_lt_165 : Real.exp (1 / 2) < 165 / 100 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 : Real.exp 1 < (165 / 100 : ℝ) ^ 2 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢; linarith
  nlinarith [Real.exp_pos (1 / 2)]

private theorem exp_two_lt_74 : Real.exp 2 < 74 / 10 := by
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have hpos := Real.exp_pos 1
  nlinarith

/-- Exact 1D Gaussian Hellinger affinity: `E[√(gaussRN1D b g)] = exp (-b^2 / 8)`. -/
theorem lintegral_sqrt_gaussRN1D (b : ℝ) :
    ∫⁻ g : ℝ, ENNReal.ofReal (Real.sqrt (Real.exp (-b * g - b ^ 2 / 2))) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.exp (-b ^ 2 / 8)) := by
  have hrew : ∀ g : ℝ, ENNReal.ofReal (Real.sqrt (Real.exp (-b * g - b ^ 2 / 2)))
      = ENNReal.ofReal (Real.exp (-b ^ 2 / 8)) * gaussRN1D (b / 2) g := fun g => by
    unfold gaussRN1D
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_half]
    congr 2; ring
  simp_rw [hrew]
  rw [lintegral_const_mul _ (measurable_gaussRN1D (b / 2))]
  have h1 := lintegral_gaussianReal_add (-(b / 2)) (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [neg_neg, mul_one, lintegral_const, measure_univ] at h1
  rw [← h1, mul_one]

/-- Derivative of `s ↦ √(gaugeLogitNormalPDF ν s)` on `(0, 1)`. -/
private def sqrtLogitNormalDeriv (ν s : ℝ) : ℝ :=
  (-(logit s) / (2 * ν ^ 2 * s * (1 - s)) - (1 - 2 * s) / (2 * s * (1 - s)))
    * Real.sqrt (gaugeLogitNormalPDF ν s)

/-- Zero-extended derivative of `s ↦ √(gaugeLogitNormalPDF ν s)` on `ℝ`. -/
private def sqrtLogitNormalDerivZero (ν s : ℝ) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 then sqrtLogitNormalDeriv ν s else 0

private theorem hasDerivAt_sqrt_gaugeLogitNormalPDF {ν s : ℝ} (hν : 0 < ν)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => Real.sqrt (gaugeLogitNormalPDF ν u)) (sqrtLogitNormalDeriv ν s) s := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hprod : 0 < s * (1 - s) := mul_pos hs0 hs1
  have hC : 0 < Real.sqrt (2 * Real.pi) * ν := mul_pos (Real.sqrt_pos.mpr (by positivity)) hν
  let c : ℝ := (Real.sqrt (Real.sqrt (2 * Real.pi) * ν))⁻¹
  let g : ℝ → ℝ := fun u => c * (Real.exp (-(logit u / ν) ^ 2 / 4) * (Real.sqrt (u * (1 - u)))⁻¹)
  have heq : (fun u => Real.sqrt (gaugeLogitNormalPDF ν u)) =ᶠ[𝓝 s] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    unfold gaugeLogitNormalPDF
    rw [ite_eq_left hu]
    dsimp only [g, c, gaussianPDFReal]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hrew : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(logit u / ν) ^ 2 / 2)
          / (ν * u * (1 - u))
        = (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (Real.exp (-(logit u / ν) ^ 2 / 2)
          * (u * (1 - u))⁻¹) := by
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hν.ne', hu0.ne', hu1.ne', hsqrt_ne]
    rw [hrew, Real.sqrt_mul (inv_nonneg.mpr hC.le), Real.sqrt_inv,
      Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_inv, ← Real.exp_half]
    congr 2
    rw [show (-(logit u / ν) ^ 2 / 2) / 2 = -(logit u / ν) ^ 2 / 4 by ring]
  have hlogit : HasDerivAt (fun u => logit u / ν) (1 / (ν * s * (1 - s))) s := by
    have h1 := (hasDerivAt_logit hs0 hs.2).div_const ν
    refine h1.congr_deriv ?_; field_simp [hν.ne', hs0.ne', hs1.ne']
  have hexp_arg : HasDerivAt (fun u => -(logit u / ν) ^ 2 / 4)
      (-(logit s) / (2 * ν ^ 2 * s * (1 - s))) s := by
    have hsq := (hlogit.pow 2).neg.div_const 4
    refine hsq.congr_deriv ?_
    rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hne : (2 : ℝ) * ν ^ 2 * s * (1 - s) ≠ 0 := by positivity
    have hA : (logit s / ν) * ν = logit s := div_mul_cancel₀ _ hν.ne'
    have hB : (1 / (ν * s * (1 - s))) * (ν * s * (1 - s)) = 1 :=
      one_div_mul_cancel (by positivity)
    refine (eq_div_iff hne).mpr ?_
    calc (-(2 * (logit s / ν) * (1 / (ν * s * (1 - s)))) / 4) * (2 * ν ^ 2 * s * (1 - s))
        = -(((logit s / ν) * ν) * ((1 / (ν * s * (1 - s))) * (ν * s * (1 - s)))) := by
            rw [sq]; ring
      _ = -logit s := by rw [hA, hB, mul_one]
  have hexp : HasDerivAt (fun u => Real.exp (-(logit u / ν) ^ 2 / 4))
      ((-(logit s) / (2 * ν ^ 2 * s * (1 - s))) * Real.exp (-(logit s / ν) ^ 2 / 4)) s := by
    simpa [mul_comm] using hexp_arg.exp
  have hpoly : HasDerivAt (fun u => u * (1 - u)) (1 - 2 * s) s := by
    have h1 := (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub (1 : ℝ))
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  have hsqp : HasDerivAt (fun u => Real.sqrt (u * (1 - u)))
      ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s)))) s := by
    have hsq_deriv : HasDerivAt (fun y : ℝ => y ^ 2) (2 * Real.sqrt (s * (1 - s)))
        (Real.sqrt (s * (1 - s))) := by
      simpa using (hasDerivAt_pow 2 (Real.sqrt (s * (1 - s))))
    have hrt : HasDerivAt Real.sqrt (2 * Real.sqrt (s * (1 - s)))⁻¹ (s * (1 - s)) :=
      hsq_deriv.of_local_left_inverse Real.continuous_sqrt.continuousAt
        (by positivity : 2 * Real.sqrt (s * (1 - s)) ≠ 0)
        (by filter_upwards [eventually_gt_nhds hprod] with y hy; exact Real.sq_sqrt hy.le)
    refine (hrt.comp s hpoly).congr_deriv ?_; ring
  have hinv : HasDerivAt (fun u => (Real.sqrt (u * (1 - u)))⁻¹)
      ((-(1 - 2 * s) / (2 * s * (1 - s))) * (Real.sqrt (s * (1 - s)))⁻¹) s := by
    have h1 := hsqp.inv (Real.sqrt_pos.mpr hprod).ne'
    refine h1.congr_deriv ?_
    have hsq_eq : Real.sqrt (s * (1 - s)) ^ 2 = s * (1 - s) := Real.sq_sqrt hprod.le
    have hne : Real.sqrt (s * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
    rw [hsq_eq]
    field_simp [hne, hprod.ne']
  have hg := (hexp.mul hinv).const_mul c
  have hval : g s = Real.sqrt (gaugeLogitNormalPDF ν s) := (heq.self_of_nhds).symm
  refine (hg.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold sqrtLogitNormalDeriv
  rw [← hval]
  dsimp only [g]
  ring

private theorem gaugeLogitNormalPDF_tail_le {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let C := (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (8 * Real.exp 2)
    (s ≤ 1 / 2 → gaugeLogitNormalPDF ν s ≤ C * s)
      ∧ (1 / 2 ≤ s → gaugeLogitNormalPDF ν s ≤ C * (1 - s)) := by
  intro C
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hprod : 0 < s * (1 - s) := mul_pos hs0 hs1
  let x : ℝ := logit s
  have hexp_x : Real.exp x = s / (1 - s) := Real.exp_log (div_pos hs0 hs1)
  have hexp_nx : Real.exp (-x) = (1 - s) / s := by
    rw [Real.exp_neg, hexp_x, inv_div]
  have hrecip : 1 / (s * (1 - s)) = 2 + Real.exp x + Real.exp (-x) := by
    rw [hexp_x, hexp_nx]
    field_simp [hs0.ne', hs1.ne']; ring
  have hrecip_le : 1 / (s * (1 - s)) ≤ 4 * Real.exp |x| := by
    rw [hrecip]
    have h1 : (1 : ℝ) ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have h2 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h3 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith
  have hexp_bd : Real.exp (-(x / ν) ^ 2 / 2) ≤ Real.exp (2 - 2 * |x|) := by
    refine Real.exp_le_exp.mpr ?_
    have hν2_pos : 0 < ν ^ 2 := pow_pos hν0 2
    have hν2_le : ν ^ 2 ≤ 1 := by nlinarith
    have hx_le : |x| ^ 2 ≤ (x / ν) ^ 2 := by
      rw [sq_abs, div_pow, le_div_iff₀ hν2_pos]
      nlinarith [sq_nonneg x]
    have hquad : 2 * |x| - 2 ≤ |x| ^ 2 / 2 := by nlinarith [sq_nonneg (|x| - 2)]
    linarith
  have hcore : Real.exp (-(x / ν) ^ 2 / 2) / (s * (1 - s))
      ≤ 4 * Real.exp 2 * Real.exp (-|x|) := by
    calc Real.exp (-(x / ν) ^ 2 / 2) / (s * (1 - s))
        = Real.exp (-(x / ν) ^ 2 / 2) * (1 / (s * (1 - s))) := by ring
      _ ≤ Real.exp (2 - 2 * |x|) * (4 * Real.exp |x|) :=
            mul_le_mul hexp_bd hrecip_le (by positivity) (Real.exp_pos _).le
      _ = 4 * Real.exp 2 * Real.exp (-|x|) := by
            have hsum : Real.exp (2 - 2 * |x|) * Real.exp |x|
                = Real.exp 2 * Real.exp (-|x|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linarith
  have hpdf_eq : gaugeLogitNormalPDF ν s
      = (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (Real.exp (-(x / ν) ^ 2 / 2) / (s * (1 - s))) := by
    unfold gaugeLogitNormalPDF
    rw [ite_eq_left hs]
    dsimp only [gaussianPDFReal, x]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hν0.ne', hs0.ne', hs1.ne', hsqrt_ne]
  have hpre_pos : 0 ≤ (Real.sqrt (2 * Real.pi) * ν)⁻¹ := by positivity
  constructor
  · intro hle
    have hdiv_le : s / (1 - s) ≤ 1 := (div_le_one hs1).mpr (by linarith)
    have hx_np : x ≤ 0 := Real.log_nonpos (div_pos hs0 hs1).le hdiv_le
    have habs : Real.exp (-|x|) ≤ 2 * s := by
      rw [abs_of_nonpos hx_np, neg_neg, hexp_x, div_le_iff₀ hs1]
      nlinarith
    rw [hpdf_eq]
    calc (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (Real.exp (-(x / ν) ^ 2 / 2) / (s * (1 - s)))
        ≤ (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (4 * Real.exp 2 * (2 * s)) :=
          mul_le_mul_of_nonneg_left
            (hcore.trans (mul_le_mul_of_nonneg_left habs (by positivity))) hpre_pos
      _ = C * s := by dsimp only [C]; ring
  · intro hge
    have hdiv_ge : 1 ≤ s / (1 - s) := (one_le_div hs1).mpr (by linarith)
    have hx_nn : 0 ≤ x := Real.log_nonneg hdiv_ge
    have habs : Real.exp (-|x|) ≤ 2 * (1 - s) := by
      rw [abs_of_nonneg hx_nn, hexp_nx, div_le_iff₀ hs0]
      nlinarith
    rw [hpdf_eq]
    calc (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (Real.exp (-(x / ν) ^ 2 / 2) / (s * (1 - s)))
        ≤ (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (4 * Real.exp 2 * (2 * (1 - s))) :=
          mul_le_mul_of_nonneg_left
            (hcore.trans (mul_le_mul_of_nonneg_left habs (by positivity))) hpre_pos
      _ = C * (1 - s) := by dsimp only [C]; ring

/-- For `0 < ν < 1`, `s ↦ √(gaugeLogitNormalPDF ν s)` is continuous on all of `ℝ`
(vanishing smoothly at `s = 0` and `s = 1`). -/
private theorem continuous_sqrt_gaugeLogitNormalPDF {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Continuous (fun s => Real.sqrt (gaugeLogitNormalPDF ν s)) := by
  have hpdf_cont : Continuous (gaugeLogitNormalPDF ν) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    let C : ℝ := (Real.sqrt (2 * Real.pi) * ν)⁻¹ * (8 * Real.exp 2)
    have hC0 : 0 ≤ C := by positivity
    rcases lt_trichotomy s₀ 0 with hlt0 | rfl | hgt0
    · have heq : gaugeLogitNormalPDF ν =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt0] with s hs
        exact gaugeLogitNormalPDF_eq_zero (fun h => lt_asymm hs h.1)
      exact continuousAt_const.congr heq.symm
    · have hval0 : gaugeLogitNormalPDF ν 0 = 0 :=
        gaugeLogitNormalPDF_eq_zero (fun h => lt_irrefl 0 h.1)
      rw [ContinuousAt, hval0]
      refine squeeze_zero' (g := fun s : ℝ => C * |s|)
        (Eventually.of_forall fun s => gaugeLogitNormalPDF_nonneg hν0 s) ?_ ?_
      · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
        by_cases hs0 : 0 < s
        · have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, by linarith [Set.mem_Iio.mp hs]⟩
          have h1 := (gaugeLogitNormalPDF_tail_le hν0 hν1 hmem).1 (Set.mem_Iio.mp hs).le
          rw [abs_of_pos hs0]; exact h1
        · rw [gaugeLogitNormalPDF_eq_zero (fun h => hs0 h.1)]
          exact mul_nonneg hC0 (abs_nonneg s)
      · have h0 : Tendsto (fun s : ℝ => C * |s|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
          (continuous_const.mul continuous_abs).continuousAt.tendsto
        simpa using h0
    · rcases lt_trichotomy s₀ 1 with hlt1 | rfl | hgt1
      · have hsq_c : ContinuousAt (fun s => Real.sqrt (gaugeLogitNormalPDF ν s)) s₀ :=
          (hasDerivAt_sqrt_gaugeLogitNormalPDF hν0 ⟨hgt0, hlt1⟩).continuousAt
        have heq : gaugeLogitNormalPDF ν = fun s => (Real.sqrt (gaugeLogitNormalPDF ν s)) ^ 2 :=
          funext fun s => (Real.sq_sqrt (gaugeLogitNormalPDF_nonneg hν0 s)).symm
        rw [heq]
        exact hsq_c.pow 2
      · have hval1 : gaugeLogitNormalPDF ν 1 = 0 :=
          gaugeLogitNormalPDF_eq_zero (fun h => lt_irrefl 1 h.2)
        rw [ContinuousAt, hval1]
        refine squeeze_zero' (g := fun s : ℝ => C * |1 - s|)
          (Eventually.of_forall fun s => gaugeLogitNormalPDF_nonneg hν0 s) ?_ ?_
        · filter_upwards [isOpen_Ioi.mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
          by_cases hs1 : s < 1
          · have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [Set.mem_Ioi.mp hs], hs1⟩
            have h1 := (gaugeLogitNormalPDF_tail_le hν0 hν1 hmem).2 (Set.mem_Ioi.mp hs).le
            rwa [← abs_of_pos (sub_pos.mpr hs1)] at h1
          · rw [gaugeLogitNormalPDF_eq_zero (fun h => hs1 h.2)]
            exact mul_nonneg hC0 (abs_nonneg (1 - s))
        · have h1 : Tendsto (fun s : ℝ => C * |1 - s|) (𝓝 1) (𝓝 (C * |(1 : ℝ) - 1|)) :=
            (continuous_const.mul (continuous_abs.comp
              (continuous_const.sub continuous_id))).continuousAt.tendsto
          simpa using h1
      · have heq : gaugeLogitNormalPDF ν =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt1] with s hs
          exact gaugeLogitNormalPDF_eq_zero (fun h => lt_asymm hs h.2)
        exact continuousAt_const.congr heq.symm
  exact Real.continuous_sqrt.comp hpdf_cont

private theorem continuousOn_sqrtLogitNormalDeriv {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (sqrtLogitNormalDeriv ν) (Set.Ioo (0 : ℝ) 1) := by
  have hlogit_c : ContinuousOn logit (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    exact (hasDerivAt_logit hs.1 hs.2).continuousAt.continuousWithinAt
  have hsqrt_c : ContinuousOn (fun s => Real.sqrt (gaugeLogitNormalPDF ν s))
      (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    exact (hasDerivAt_sqrt_gaugeLogitNormalPDF hν hs).continuousAt.continuousWithinAt
  unfold sqrtLogitNormalDeriv
  refine ContinuousOn.mul ?_ hsqrt_c
  refine ContinuousOn.sub ?_ ?_
  · refine (hlogit_c.neg).div ?_ fun s hs => by
      have hpos : 0 < 2 * ν ^ 2 * s * (1 - s) :=
        mul_pos (mul_pos (by positivity) hs.1) (sub_pos.mpr hs.2)
      exact hpos.ne'
    exact ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
  · refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div ?_ fun s hs => by
      have : 0 < 2 * s * (1 - s) := mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)
      exact this.ne'
    exact ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))

private theorem sq_intervalIntegral_le {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc 0 a)) :
    (∫ t in (0 : ℝ)..a, g t) ^ 2 ≤ a * ∫ t in (0 : ℝ)..a, (g t) ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · set m := (∫ t in (0 : ℝ)..a, g t) / a
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, (g t - m) ^ 2 :=
      intervalIntegral.integral_nonneg ha fun t _ => sq_nonneg _
    have hgi : IntervalIntegrable g volume 0 a := hg.intervalIntegrable
    have hg2i : IntervalIntegrable (fun t => g t ^ 2) volume 0 a := (hg.pow 2).intervalIntegrable
    have hexp : ∫ t in (0 : ℝ)..a, (g t - m) ^ 2
        = (∫ t in (0 : ℝ)..a, g t ^ 2) - 2 * m * (∫ t in (0 : ℝ)..a, g t) + m ^ 2 * a := by
      have hsub : (fun t => (g t - m) ^ 2) = fun t => (g t ^ 2 - (2 * m) * g t) + m ^ 2 := by
        funext t; ring
      rw [hsub, intervalIntegral.integral_add (hg2i.sub (hgi.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hg2i (hgi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [hexp] at h1
    have hma : m * a = ∫ t in (0 : ℝ)..a, g t := div_mul_cancel₀ _ ha_pos.ne'
    have hmul : 0 ≤ a * ((∫ t in (0 : ℝ)..a, g t ^ 2)
        - 2 * m * (∫ t in (0 : ℝ)..a, g t) + m ^ 2 * a) := mul_nonneg ha h1
    nlinarith [hma, sq_nonneg (m * a)]

/-- **Tight 1D Logit-Normal Fisher integral bound:** for all `0 < ν < 1`,
`∫ (d/du √f_ν(u))^2 du ≤ 72 / ν^2` (so `(1/2) * ∫ (d/du √f_ν(u))^2 du ≤ 36 / ν^2`). -/
private theorem lintegral_sq_sqrtLogitNormalDerivZero_le {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∫⁻ u, ENNReal.ofReal ((sqrtLogitNormalDerivZero ν u) ^ 2) ∂volume
      ≤ ENNReal.ofReal (72 / ν ^ 2) := by
  let ψ : ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((1 / 2) * ((logit u / ν) ^ 2 / ν ^ 2 + 1) * (1 / (u * (1 - u))) ^ 2)
  have hψ_m : Measurable ψ :=
    ((measurable_const.mul (((measurable_logit.div_const ν).pow_const 2).div_const (ν ^ 2)
      |>.add measurable_const)).mul
      ((measurable_const.div (measurable_id.mul (measurable_const.sub measurable_id))).pow_const
        2)).ennreal_ofReal
  have hpt : ∀ u : ℝ, ENNReal.ofReal ((sqrtLogitNormalDerivZero ν u) ^ 2)
      ≤ ENNReal.ofReal (gaugeLogitNormalPDF ν u) * ψ u := fun u => by
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · unfold sqrtLogitNormalDerivZero
      rw [ite_eq_left hu]
      dsimp only [ψ]
      rw [← ENNReal.ofReal_mul (gaugeLogitNormalPDF_nonneg hν0 u)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold sqrtLogitNormalDeriv
      rw [mul_pow, Real.sq_sqrt (gaugeLogitNormalPDF_nonneg hν0 u), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (gaugeLogitNormalPDF_nonneg hν0 u)
      have hprod : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
      have h12u2 : (1 - 2 * u) ^ 2 ≤ 1 := by
        have h12u : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
        rw [← sq_abs]; nlinarith [abs_nonneg (1 - 2 * u)]
      have hsq_sum : (-(logit u) / (2 * ν ^ 2 * u * (1 - u)) - (1 - 2 * u) / (2 * u * (1 - u))) ^ 2
          ≤ 2 * (logit u / (2 * ν ^ 2 * u * (1 - u))) ^ 2
            + 2 * ((1 - 2 * u) / (2 * u * (1 - u))) ^ 2 := by
        have h1 : (-(logit u) / (2 * ν ^ 2 * u * (1 - u)) - (1 - 2 * u) / (2 * u * (1 - u))) ^ 2
            = (logit u / (2 * ν ^ 2 * u * (1 - u)) + (1 - 2 * u) / (2 * u * (1 - u))) ^ 2 := by
          ring
        rw [h1]
        nlinarith [sq_nonneg (logit u / (2 * ν ^ 2 * u * (1 - u))
          - (1 - 2 * u) / (2 * u * (1 - u)))]
      have hA : 2 * (logit u / (2 * ν ^ 2 * u * (1 - u))) ^ 2
          = (1 / 2) * ((logit u / ν) ^ 2 / ν ^ 2) * (1 / (u * (1 - u))) ^ 2 := by
        field_simp [hν0.ne', hprod.ne']
      have hB : 2 * ((1 - 2 * u) / (2 * u * (1 - u))) ^ 2
          = (1 / 2) * (1 - 2 * u) ^ 2 * (1 / (u * (1 - u))) ^ 2 := by
        field_simp [hprod.ne']
      have hB_le : (1 / 2) * (1 - 2 * u) ^ 2 * (1 / (u * (1 - u))) ^ 2
          ≤ (1 / 2) * 1 * (1 / (u * (1 - u))) ^ 2 := by
        nlinarith [sq_nonneg (1 / (u * (1 - u)))]
      linarith
    · unfold sqrtLogitNormalDerivZero
      rw [ite_eq_right hu, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hsig_m : Measurable fun g : ℝ => sigmoid (ν * g) :=
    continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)
  have hpush : ∫⁻ u, ENNReal.ofReal (gaugeLogitNormalPDF ν u) * ψ u ∂volume
      = ∫⁻ g, ψ (sigmoid (ν * g)) ∂gaussianReal 0 1 := by
    have hwd := lintegral_withDensity_eq_lintegral_mul volume
      (measurable_gaugeLogitNormalPDF ν).ennreal_ofReal hψ_m
    change ∫⁻ u, (ENNReal.ofReal ∘ gaugeLogitNormalPDF ν) u * ψ u ∂volume = _
    rw [show (∫⁻ u, (ENNReal.ofReal ∘ gaugeLogitNormalPDF ν) u * ψ u ∂volume)
        = ∫⁻ u, ψ u ∂volume.withDensity (fun s => ENNReal.ofReal (gaugeLogitNormalPDF ν s)) from
      hwd.symm, ← map_sigmoid_gauss_gauge hν0, lintegral_map hψ_m hsig_m]
  -- Expand `(1 / (sigmoid (ν * g) * (1 - sigmoid (ν * g))))^2` in exponentials of `ν * g`.
  have hsig_recip : ∀ x : ℝ, (1 / (sigmoid x * (1 - sigmoid x))) ^ 2
      = 6 + 4 * Real.exp x + 4 * Real.exp (-x) + Real.exp (2 * x) + Real.exp (-2 * x) := fun x => by
    have hden : 0 < 1 + Real.exp (-x) := by positivity
    have h1 : 1 / (sigmoid x * (1 - sigmoid x)) = 2 + Real.exp x + Real.exp (-x) := by
      unfold sigmoid
      have hexp : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have hsub : 1 - (1 + Real.exp (-x))⁻¹ = Real.exp (-x) / (1 + Real.exp (-x)) := by
        field_simp [hden.ne']; ring
      rw [hsub]
      have hne : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
      field_simp [hden.ne', hne]
      nlinarith [hexp]
    rw [h1]
    have hprod1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hsq1 : Real.exp x ^ 2 = Real.exp (2 * x) := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hsq2 : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    nlinarith [hprod1, hsq1, hsq2]
  -- Evaluate the exact Gaussian integral of `ψ (sigmoid (ν * g))`.
  let G1 : ℝ → ℝ := fun g =>
    6 * (g ^ 2 * Real.exp (0 * g))
      + 4 * (g ^ 2 * Real.exp (ν * g)) + 4 * (g ^ 2 * Real.exp ((-ν) * g))
      + g ^ 2 * Real.exp ((2 * ν) * g) + g ^ 2 * Real.exp ((-2 * ν) * g)
  let G0 : ℝ → ℝ := fun g =>
    6 * Real.exp (0 * g)
      + 4 * Real.exp (ν * g) + 4 * Real.exp ((-ν) * g)
      + Real.exp ((2 * ν) * g) + Real.exp ((-2 * ν) * g)
  have hG1_nn : ∀ g : ℝ, 0 ≤ G1 g := fun g => by dsimp only [G1]; positivity
  have hG0_nn : ∀ g : ℝ, 0 ≤ G0 g := fun g => by dsimp only [G0]; positivity
  have hψ_eq : ∀ g : ℝ, ψ (sigmoid (ν * g))
      = ENNReal.ofReal (1 / (2 * ν ^ 2)) * ENNReal.ofReal (G1 g)
        + ENNReal.ofReal (1 / 2) * ENNReal.ofReal (G0 g) := fun g => by
    dsimp only [ψ]
    rw [logit_sigmoid, mul_div_cancel_left₀ g hν0.ne', hsig_recip (ν * g),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hG1_nn g))
        (mul_nonneg (by norm_num) (hG0_nn g))]
    congr 1
    dsimp only [G1, G0]
    have h0 : Real.exp (0 * g) = 1 := by simp
    have h1 : -(ν * g) = (-ν) * g := by ring
    have h2 : 2 * (ν * g) = (2 * ν) * g := by ring
    have h3 : -2 * (ν * g) = (-2 * ν) * g := by ring
    rw [h0, h1, h2, h3]
    field_simp [hν0.ne']
  have hG1_int : ∫⁻ g, ENNReal.ofReal (G1 g) ∂gaussianReal 0 1
      = ENNReal.ofReal (6 + 8 * (1 + ν ^ 2) * Real.exp (ν ^ 2 / 2)
          + 2 * (1 + 4 * ν ^ 2) * Real.exp (2 * ν ^ 2)) := by
    have hsplit : (fun g : ℝ => ENNReal.ofReal (G1 g))
        = fun g =>
            ENNReal.ofReal 6 * ENNReal.ofReal (g ^ 2 * Real.exp (0 * g))
              + ENNReal.ofReal 4 * ENNReal.ofReal (g ^ 2 * Real.exp (ν * g))
              + ENNReal.ofReal 4 * ENNReal.ofReal (g ^ 2 * Real.exp ((-ν) * g))
              + ENNReal.ofReal (g ^ 2 * Real.exp ((2 * ν) * g))
              + ENNReal.ofReal (g ^ 2 * Real.exp ((-2 * ν) * g)) := by
      funext g; dsimp only [G1]
      repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hsplit]
    repeat rw [lintegral_add_left (by fun_prop)]
    repeat rw [lintegral_const_mul _ (by fun_prop)]
    rw [lintegral_sq_mul_exp_gaussianReal 0, lintegral_sq_mul_exp_gaussianReal ν,
      lintegral_sq_mul_exp_gaussianReal (-ν), lintegral_sq_mul_exp_gaussianReal (2 * ν),
      lintegral_sq_mul_exp_gaussianReal (-2 * ν)]
    repeat rw [← ENNReal.ofReal_mul (by norm_num)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have h0 : Real.exp ((0 : ℝ) ^ 2 / 2) = 1 := by simp
    have h1 : (-ν) ^ 2 / 2 = ν ^ 2 / 2 := by ring
    have h2 : (2 * ν) ^ 2 / 2 = 2 * ν ^ 2 := by ring
    have h3 : (-2 * ν) ^ 2 / 2 = 2 * ν ^ 2 := by ring
    rw [h0, h1, h2, h3]; ring
  have hG0_int : ∫⁻ g, ENNReal.ofReal (G0 g) ∂gaussianReal 0 1
      = ENNReal.ofReal (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2)) := by
    have hsplit : (fun g : ℝ => ENNReal.ofReal (G0 g))
        = fun g =>
            ENNReal.ofReal 6 * ENNReal.ofReal (Real.exp (0 * g))
              + ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp (ν * g))
              + ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp ((-ν) * g))
              + ENNReal.ofReal (Real.exp ((2 * ν) * g))
              + ENNReal.ofReal (Real.exp ((-2 * ν) * g)) := by
      funext g; dsimp only [G0]
      repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      repeat rw [ENNReal.ofReal_mul (by norm_num)]
    rw [hsplit]
    repeat rw [lintegral_add_left (by fun_prop)]
    repeat rw [lintegral_const_mul _ (by fun_prop)]
    rw [lintegral_exp_mul_gaussianReal 0, lintegral_exp_mul_gaussianReal ν,
      lintegral_exp_mul_gaussianReal (-ν), lintegral_exp_mul_gaussianReal (2 * ν),
      lintegral_exp_mul_gaussianReal (-2 * ν)]
    repeat rw [← ENNReal.ofReal_mul (by norm_num)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have h0 : Real.exp ((0 : ℝ) ^ 2 / 2) = 1 := by simp
    have h1 : (-ν) ^ 2 / 2 = ν ^ 2 / 2 := by ring
    have h2 : (2 * ν) ^ 2 / 2 = 2 * ν ^ 2 := by ring
    have h3 : (-2 * ν) ^ 2 / 2 = 2 * ν ^ 2 := by ring
    rw [h0, h1, h2, h3]; ring
  calc ∫⁻ u, ENNReal.ofReal ((sqrtLogitNormalDerivZero ν u) ^ 2) ∂volume
      ≤ ∫⁻ u, ENNReal.ofReal (gaugeLogitNormalPDF ν u) * ψ u ∂volume := lintegral_mono hpt
    _ = ∫⁻ g, ψ (sigmoid (ν * g)) ∂gaussianReal 0 1 := hpush
    _ = ∫⁻ g, (ENNReal.ofReal (1 / (2 * ν ^ 2)) * ENNReal.ofReal (G1 g)
          + ENNReal.ofReal (1 / 2) * ENNReal.ofReal (G0 g)) ∂gaussianReal 0 1 :=
        lintegral_congr hψ_eq
    _ = ENNReal.ofReal (1 / (2 * ν ^ 2)) * (∫⁻ g, ENNReal.ofReal (G1 g) ∂gaussianReal 0 1)
          + ENNReal.ofReal (1 / 2) * (∫⁻ g, ENNReal.ofReal (G0 g) ∂gaussianReal 0 1) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal ((1 / (2 * ν ^ 2))
            * (6 + 8 * (1 + ν ^ 2) * Real.exp (ν ^ 2 / 2)
              + 2 * (1 + 4 * ν ^ 2) * Real.exp (2 * ν ^ 2))
          + (1 / 2) * (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2))) := by
        rw [hG1_int, hG0_int, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (72 / ν ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hν2_pos : 0 < ν ^ 2 := pow_pos hν0 2
        have hν2_le : ν ^ 2 ≤ 1 := by nlinarith
        have he1 : Real.exp (ν ^ 2 / 2) ≤ 165 / 100 :=
          (Real.exp_le_exp.mpr (by linarith)).trans exp_half_lt_165.le
        have he2 : Real.exp (2 * ν ^ 2) ≤ 74 / 10 :=
          (Real.exp_le_exp.mpr (by linarith)).trans exp_two_lt_74.le
        have hB1 : 6 + 8 * (1 + ν ^ 2) * Real.exp (ν ^ 2 / 2)
              + 2 * (1 + 4 * ν ^ 2) * Real.exp (2 * ν ^ 2) ≤ 107 := by
          have h1 : 8 * (1 + ν ^ 2) * Real.exp (ν ^ 2 / 2) ≤ 8 * 2 * (165 / 100) := by
            nlinarith [Real.exp_pos (ν ^ 2 / 2)]
          have h2 : 2 * (1 + 4 * ν ^ 2) * Real.exp (2 * ν ^ 2) ≤ 2 * 5 * (74 / 10) := by
            nlinarith [Real.exp_pos (2 * ν ^ 2)]
          linarith
        have hB0 : 6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2) ≤ 35 := by
          linarith
        have hinv : (1 : ℝ) ≤ 1 / ν ^ 2 := by rw [le_div_iff₀ hν2_pos]; linarith
        have hterm1 : (1 / (2 * ν ^ 2)) * (6 + 8 * (1 + ν ^ 2) * Real.exp (ν ^ 2 / 2)
              + 2 * (1 + 4 * ν ^ 2) * Real.exp (2 * ν ^ 2)) ≤ (107 / 2) / ν ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hB1 (by positivity : 0 ≤ 1 / (2 * ν ^ 2))
          linarith [show (1 / (2 * ν ^ 2)) * 107 = (107 / 2) / ν ^ 2 by ring]
        have hterm0 : (1 / 2) * (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2))
            ≤ (35 / 2) / ν ^ 2 := by
          have h1 : (1 / 2) * (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2))
              ≤ 35 / 2 := by linarith
          have h2 : (35 / 2 : ℝ) ≤ (35 / 2) * (1 / ν ^ 2) := by nlinarith
          linarith [show (35 / 2 : ℝ) * (1 / ν ^ 2) = (35 / 2) / ν ^ 2 by ring]
        have hsum : (107 / 2) / ν ^ 2 + (35 / 2) / ν ^ 2 = 71 / ν ^ 2 := by ring
        have h71 : 71 / ν ^ 2 ≤ 72 / ν ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) hν2_pos.le
        linarith

/-- **Global 1D Logit-Normal Hellinger bound (no cutoff, all `a : ℝ`):** for `0 < ν < 1` and
ALL `a : ℝ`, `∫ (√f_ν(s) - √f_ν(s - a))^2 ds ≤ (72 / ν^2) * a^2`. -/
private theorem lintegral_sq_sqrtPDF_sub_le {ν a : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∫⁻ s, ENNReal.ofReal ((Real.sqrt (gaugeLogitNormalPDF ν s)
        - Real.sqrt (gaugeLogitNormalPDF ν (s - a))) ^ 2) ∂volume
      ≤ ENNReal.ofReal ((72 / ν ^ 2) * a ^ 2) := by
  let h : ℝ → ℝ := fun s => Real.sqrt (gaugeLogitNormalPDF ν s)
  let h' : ℝ → ℝ := sqrtLogitNormalDerivZero ν
  have hcont : Continuous h := continuous_sqrt_gaugeLogitNormalPDF hν0 hν1
  have hm_h' : Measurable h' := by
    unfold h' sqrtLogitNormalDerivZero sqrtLogitNormalDeriv
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact ((((measurable_logit.neg).div ((measurable_const.mul measurable_id).mul
      (measurable_const.sub measurable_id))).sub
      ((measurable_const.sub (measurable_const.mul measurable_id)).div
        ((measurable_const.mul measurable_id).mul (measurable_const.sub measurable_id)))).mul
      ((measurable_gaugeLogitNormalPDF ν).sqrt))
  -- Reduce to `0 ≤ a` by translating `s ↦ s + a` when `a < 0`.
  suffices hnn : ∀ b : ℝ, 0 ≤ b →
      ∫⁻ s, ENNReal.ofReal ((h s - h (s - b)) ^ 2) ∂volume
        ≤ ENNReal.ofReal ((72 / ν ^ 2) * b ^ 2) by
    rcases le_total 0 a with ha0 | ha0
    · exact hnn a ha0
    · have hb0 : 0 ≤ -a := neg_nonneg.mpr ha0
      have htr := MeasureTheory.lintegral_add_right_eq_self
        (μ := volume) (fun s => ENNReal.ofReal ((h s - h (s - a)) ^ 2)) a
      have hrew : (fun s : ℝ => ENNReal.ofReal ((h (s + a) - h (s + a - a)) ^ 2))
          = fun s : ℝ => ENNReal.ofReal ((h s - h (s - (-a))) ^ 2) := by
        funext s
        rw [add_sub_cancel_right, sub_neg_eq_add, show (h (s + a) - h s) ^ 2 = (h s - h (s + a)) ^ 2
          by ring]
      rw [← htr, hrew]
      simpa [neg_sq] using hnn (-a) hb0
  intro b hb0
  rcases hb0.eq_or_lt with rfl | hb_pos
  · simp
  -- Pointwise bound via interior FTC + Cauchy–Schwarz + letting `ε → 0⁺`.
  have hpt_s : ∀ s : ℝ, ENNReal.ofReal ((h s - h (s - b)) ^ 2)
      ≤ ENNReal.ofReal b * ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal ((h' (s - t)) ^ 2) ∂volume :=
    fun s => by
      have hchg : ∫⁻ u in Set.Ioo (s - b) s, ENNReal.ofReal ((h' u) ^ 2) ∂volume
          = ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal ((h' (s - t)) ^ 2) ∂volume := by
        have hm2 : Measurable fun u : ℝ => ENNReal.ofReal ((h' u) ^ 2) :=
          (hm_h'.pow_const 2).ennreal_ofReal
        have hsub_m : Measurable fun t : ℝ => s - t := measurable_const.sub measurable_id
        calc ∫⁻ u in Set.Ioo (s - b) s, ENNReal.ofReal ((h' u) ^ 2) ∂volume
            = ∫⁻ u, (Set.Ioo (s - b) s).indicator (fun u => ENNReal.ofReal ((h' u) ^ 2)) u
                ∂volume := (lintegral_indicator measurableSet_Ioo _).symm
          _ = ∫⁻ u, (Set.Ioo (s - b) s).indicator (fun u => ENNReal.ofReal ((h' u) ^ 2)) u
                ∂volume.map (fun t : ℝ => s - t) := by
                rw [(Measure.measurePreserving_sub_left (volume : Measure ℝ) s).map_eq]
          _ = ∫⁻ t, (Set.Ioo (s - b) s).indicator (fun u => ENNReal.ofReal ((h' u) ^ 2)) (s - t)
                ∂volume := lintegral_map (hm2.indicator measurableSet_Ioo) hsub_m
          _ = ∫⁻ t, (Set.Ioo (0 : ℝ) b).indicator (fun t => ENNReal.ofReal ((h' (s - t)) ^ 2)) t
                ∂volume := by
                refine lintegral_congr fun t => ?_
                have hiff : s - t ∈ Set.Ioo (s - b) s ↔ t ∈ Set.Ioo (0 : ℝ) b := by
                  simp only [Set.mem_Ioo]
                  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
                by_cases ht : t ∈ Set.Ioo (0 : ℝ) b
                · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
                · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
          _ = ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal ((h' (s - t)) ^ 2) ∂volume :=
                lintegral_indicator measurableSet_Ioo _
      rw [← hchg]
      set p : ℝ := max 0 (s - b)
      set q : ℝ := min 1 s
      rcases le_or_gt q p with hqp | hqp
      · have hzero : h s = 0 ∧ h (s - b) = 0 := by
          have hcases : (1 : ℝ) ≤ s - b ∨ s ≤ 0 := by
            rcases le_total 1 s with h1s | h1s <;> rcases le_total 0 (s - b) with h0sb | h0sb
            · simp only [q, p, min_eq_left h1s, max_eq_right h0sb] at hqp; exact Or.inl hqp
            · simp only [q, p, min_eq_left h1s, max_eq_left h0sb] at hqp; linarith
            · simp only [q, p, min_eq_right h1s, max_eq_right h0sb] at hqp; linarith
            · simp only [q, p, min_eq_right h1s, max_eq_left h0sb] at hqp; exact Or.inr hqp
          rcases hcases with h1 | h0
          · exact ⟨by
                dsimp only [h]
                rw [gaugeLogitNormalPDF_eq_zero (fun hx => by linarith [hx.2]), Real.sqrt_zero],
              by
                dsimp only [h]
                rw [gaugeLogitNormalPDF_eq_zero (fun hx => by linarith [hx.2]), Real.sqrt_zero]⟩
          · exact ⟨by
                dsimp only [h]
                rw [gaugeLogitNormalPDF_eq_zero (fun hx => by linarith [hx.1]), Real.sqrt_zero],
              by
                dsimp only [h]
                rw [gaugeLogitNormalPDF_eq_zero (fun hx => by linarith [hx.1]), Real.sqrt_zero]⟩
        rw [hzero.1, hzero.2, sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        exact zero_le
      · have hhs : h s = h q := by
          rcases le_total s 1 with hs1 | hs1
          · rw [show q = s from min_eq_right hs1]
          · rw [show q = 1 from min_eq_left hs1]
            dsimp only [h]
            rw [gaugeLogitNormalPDF_eq_zero (fun hx => by linarith [hx.2]),
              gaugeLogitNormalPDF_eq_zero (fun hx => lt_irrefl 1 hx.2)]
        have hhsb : h (s - b) = h p := by
          rcases le_total 0 (s - b) with hsb0 | hsb0
          · rw [show p = s - b from max_eq_right hsb0]
          · rw [show p = 0 from max_eq_left hsb0]
            dsimp only [h]
            rw [gaugeLogitNormalPDF_eq_zero (fun hx => by linarith [hx.1]),
              gaugeLogitNormalPDF_eq_zero (fun hx => lt_irrefl 0 hx.1)]
        have hp0 : 0 ≤ p := le_max_left _ _
        have hpsb : s - b ≤ p := le_max_right _ _
        have hq1 : q ≤ 1 := min_le_left _ _
        have hqs : q ≤ s := min_le_right _ _
        have hstep_n : ∀ n : ℕ,
            let ε := (q - p) / ((n : ℝ) + 3)
            ENNReal.ofReal ((h (q - ε) - h (p + ε)) ^ 2)
              ≤ ENNReal.ofReal b * ∫⁻ u in Set.Ioo (s - b) s,
                  ENNReal.ofReal ((h' u) ^ 2) ∂volume := fun n => by
          intro ε
          have hε_pos : 0 < ε := div_pos (sub_pos.mpr hqp) (by positivity)
          have h2ε : 2 * ε < q - p := by
            dsimp only [ε]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            have hqp_pos : 0 < q - p := sub_pos.mpr hqp
            nlinarith
          let a' : ℝ := p + ε
          let b' : ℝ := q - ε
          let L : ℝ := b' - a'
          have hL_pos : 0 < L := by dsimp only [L, a', b']; linarith
          have hL_le : L ≤ b := by dsimp only [L, a', b']; linarith
          have hsub_ioo : ∀ u ∈ Set.uIcc a' b', u ∈ Set.Ioo (0 : ℝ) 1 := fun u hu => by
            rw [Set.uIcc_of_le (by linarith : a' ≤ b')] at hu
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hderiv_c : ContinuousOn (sqrtLogitNormalDeriv ν) (Set.uIcc a' b') :=
            (continuousOn_sqrtLogitNormalDeriv hν0).mono hsub_ioo
          have hftc1 : ∫ u in a'..b', sqrtLogitNormalDeriv ν u = h b' - h a' :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u hu => hasDerivAt_sqrt_gaugeLogitNormalPDF hν0 (hsub_ioo u hu))
              hderiv_c.intervalIntegrable
          have hchg_L : ∫ t in (0 : ℝ)..L, sqrtLogitNormalDeriv ν (a' + t)
              = ∫ u in a'..b', sqrtLogitNormalDeriv ν u := by
            have hab' : a' + L = b' := by dsimp only [L]; ring
            have h1 := intervalIntegral.integral_comp_add_left
              (f := sqrtLogitNormalDeriv ν) (a := (0 : ℝ)) (b := L) a'
            rw [add_zero, hab'] at h1
            exact h1
          have hg_c : ContinuousOn (fun t => sqrtLogitNormalDeriv ν (a' + t)) (Set.uIcc 0 L) :=
            (continuousOn_sqrtLogitNormalDeriv hν0).comp
              (continuousOn_const.add continuousOn_id) fun t ht => by
                rw [Set.uIcc_of_le hL_pos.le] at ht
                exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hcs : (h b' - h a') ^ 2
              ≤ L * ∫ u in a'..b', (sqrtLogitNormalDeriv ν u) ^ 2 := by
            rw [← hftc1, ← hchg_L]
            have hcs1 := sq_intervalIntegral_le hL_pos.le hg_c
            have hchg2 := intervalIntegral.integral_comp_add_left
              (f := fun u => (sqrtLogitNormalDeriv ν u) ^ 2) (a := (0 : ℝ)) (b := L) a'
            have hab' : a' + L = b' := by dsimp only [L]; ring
            rw [add_zero, hab'] at hchg2
            exact hcs1.trans_eq (congrArg (L * ·) hchg2)
          have hab_le : a' ≤ b' := by linarith
          have hio_eq : ∫ u in a'..b', (sqrtLogitNormalDeriv ν u) ^ 2
              = ∫ u in Set.Ioc a' b', (sqrtLogitNormalDeriv ν u) ^ 2 :=
            intervalIntegral.integral_of_le hab_le
          have hint_ab : IntegrableOn (fun u => (sqrtLogitNormalDeriv ν u) ^ 2)
              (Set.Ioc a' b') volume := by
            have hcc := (hderiv_c.pow 2)
            rw [Set.uIcc_of_le hab_le] at hcc
            exact hcc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hsub_s : Set.Ioc a' b' ⊆ Set.Ioo (s - b) s := fun u hu =>
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
          calc ENNReal.ofReal ((h b' - h a') ^ 2)
              ≤ ENNReal.ofReal (L * ∫ u in a'..b', (sqrtLogitNormalDeriv ν u) ^ 2) :=
                ENNReal.ofReal_le_ofReal hcs
            _ = ENNReal.ofReal L * ∫⁻ u in Set.Ioc a' b',
                  ENNReal.ofReal ((sqrtLogitNormalDeriv ν u) ^ 2) ∂volume := by
                rw [hio_eq, ENNReal.ofReal_mul hL_pos.le,
                  ofReal_integral_eq_lintegral_ofReal hint_ab
                    (Eventually.of_forall fun _ => sq_nonneg _)]
            _ = ENNReal.ofReal L * ∫⁻ u in Set.Ioc a' b',
                  ENNReal.ofReal ((h' u) ^ 2) ∂volume := by
                congr 1
                refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
                have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
                dsimp only [h', sqrtLogitNormalDerivZero]
                rw [ite_eq_left hu_ioo]
            _ ≤ ENNReal.ofReal b * ∫⁻ u in Set.Ioo (s - b) s,
                  ENNReal.ofReal ((h' u) ^ 2) ∂volume :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hL_le) (lintegral_mono_set hsub_s)
        have hε_tend : Tendsto (fun n : ℕ => (q - p) / ((n : ℝ) + 3)) atTop (𝓝 0) := by
          have hden : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (q - p)
        have hq_tend : Tendsto (fun n : ℕ => q - (q - p) / ((n : ℝ) + 3)) atTop (𝓝 q) := by
          simpa using tendsto_const_nhds.sub hε_tend
        have hp_tend : Tendsto (fun n : ℕ => p + (q - p) / ((n : ℝ) + 3)) atTop (𝓝 p) := by
          simpa using tendsto_const_nhds.add hε_tend
        have hlhs_tend : Tendsto (fun n : ℕ => ENNReal.ofReal
              ((h (q - (q - p) / ((n : ℝ) + 3)) - h (p + (q - p) / ((n : ℝ) + 3))) ^ 2))
            atTop (𝓝 (ENNReal.ofReal ((h q - h p) ^ 2))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((hcont.continuousAt.tendsto.comp hq_tend).sub
              (hcont.continuousAt.tendsto.comp hp_tend)).pow 2)
        rw [hhs, hhsb]
        exact le_of_tendsto hlhs_tend (Eventually.of_forall hstep_n)
  -- Integrate over `s ∈ ℝ`, swap via Tonelli, and apply `lintegral_sq_sqrtLogitNormalDerivZero_le`.
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (Set.Ioo (0 : ℝ) b).indicator (fun t => ENNReal.ofReal ((h' (p.1 - t)) ^ 2)) p.2
  have hF_m : Measurable F := by
    have hm1 : Measurable fun p : ℝ × ℝ =>
        if p.2 ∈ Set.Ioo (0 : ℝ) b then ENNReal.ofReal ((h' (p.1 - p.2)) ^ 2) else 0 :=
      Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
        ((hm_h'.comp (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal
        measurable_const
    have heq : F = fun p : ℝ × ℝ =>
        if p.2 ∈ Set.Ioo (0 : ℝ) b then ENNReal.ofReal ((h' (p.1 - p.2)) ^ 2) else 0 := by
      funext p; dsimp only [F]
      by_cases ht : p.2 ∈ Set.Ioo (0 : ℝ) b <;> simp [ht]
    rw [heq]; exact hm1
  have hF_inner : ∀ s : ℝ, ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal ((h' (s - t)) ^ 2) ∂volume
      = ∫⁻ t, F (s, t) ∂volume := fun s => (lintegral_indicator measurableSet_Ioo _).symm
  have hfish := lintegral_sq_sqrtLogitNormalDerivZero_le hν0 hν1
  calc ∫⁻ s, ENNReal.ofReal ((h s - h (s - b)) ^ 2) ∂volume
      ≤ ∫⁻ s, ENNReal.ofReal b * ∫⁻ t, F (s, t) ∂volume ∂volume := by
        refine lintegral_mono fun s => ?_
        rw [← hF_inner s]; exact hpt_s s
    _ = ENNReal.ofReal b * ∫⁻ s, (∫⁻ t, F (s, t) ∂volume) ∂volume :=
        lintegral_const_mul _ hF_m.lintegral_prod_right'
    _ = ENNReal.ofReal b * ∫⁻ t, (∫⁻ s, F (s, t) ∂volume) ∂volume := by
        rw [lintegral_lintegral_swap hF_m.aemeasurable]
    _ ≤ ENNReal.ofReal b * ∫⁻ t, (Set.Ioo (0 : ℝ) b).indicator
          (fun _ => ENNReal.ofReal (72 / ν ^ 2)) t ∂volume := by
        refine mul_le_mul_right (lintegral_mono fun t => ?_) _
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) b
        · rw [Set.indicator_of_mem ht]
          have hrew : (fun s : ℝ => F (s, t)) = fun s => ENNReal.ofReal ((h' (s - t)) ^ 2) :=
            funext fun s => by dsimp only [F]; rw [Set.indicator_of_mem ht]
          rw [hrew]
          have htr := MeasureTheory.lintegral_add_right_eq_self
            (μ := volume) (fun u => ENNReal.ofReal ((h' u) ^ 2)) (-t)
          simpa [sub_eq_add_neg] using htr.le.trans hfish
        · rw [Set.indicator_of_notMem ht]
          have hzero : ∀ s, F (s, t) = 0 := fun s => by
            dsimp only [F]; rw [Set.indicator_of_notMem ht]
          simp [hzero]
    _ = ENNReal.ofReal b * (ENNReal.ofReal (72 / ν ^ 2) * ENNReal.ofReal b) := by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero]
    _ = ENNReal.ofReal ((72 / ν ^ 2) * b ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb_pos.le]
        congr 1; ring

/-- Real-valued version of `splitRN1D` for Hellinger affinity computations. -/
def splitRN1DReal (ν a g : ℝ) : ℝ :=
  let s := sigmoid (ν * g)
  if s + a ∈ Set.Ioo (0 : ℝ) 1 then gaugeLogitNormalPDF ν (s + a) / gaugeLogitNormalPDF ν s else 0

theorem splitRN1DReal_nonneg {ν : ℝ} (hν : 0 < ν) (a g : ℝ) : 0 ≤ splitRN1DReal ν a g := by
  unfold splitRN1DReal; dsimp only
  split_ifs
  · exact div_nonneg (gaugeLogitNormalPDF_nonneg hν _) (gaugeLogitNormalPDF_nonneg hν _)
  · exact le_rfl

theorem ofReal_splitRN1DReal (ν a g : ℝ) :
    ENNReal.ofReal (splitRN1DReal ν a g) = splitRN1D ν a g := by
  unfold splitRN1DReal splitRN1D; dsimp only
  split_ifs <;> simp

/-- **Exact 1D Logit-Normal Hellinger affinity lower bound (no cutoff, all `a : ℝ`):**
for `0 < ν < 1` and ALL `a : ℝ`,
`max 0 (1 - (36 / ν^2) * a^2) ≤ E[√(splitRN1DReal ν (-a) g)]`. -/
theorem split1D_affinity_ge {ν a : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ENNReal.ofReal (max 0 (1 - (36 / ν ^ 2) * a ^ 2))
      ≤ ∫⁻ g, ENNReal.ofReal (Real.sqrt (splitRN1DReal ν (-a) g)) ∂gaussianReal 0 1 := by
  let h : ℝ → ℝ := fun s => Real.sqrt (gaugeLogitNormalPDF ν s)
  have hm_h : Measurable h := (measurable_gaugeLogitNormalPDF ν).sqrt
  have hpdf_int : ∫⁻ s, ENNReal.ofReal (gaugeLogitNormalPDF ν s) ∂volume = 1 := by
    have hsig_m : Measurable fun g : ℝ => sigmoid (ν * g) :=
      continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)
    have h1 := congrArg (fun μ : Measure ℝ => μ Set.univ) (map_sigmoid_gauss_gauge hν0)
    rw [Measure.map_apply hsig_m MeasurableSet.univ,
      Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
    exact h1.symm
  have hmean_eq : ∫⁻ s, ENNReal.ofReal ((h s) ^ 2) ∂volume = 1 := by
    have hrew : (fun s : ℝ => ENNReal.ofReal ((h s) ^ 2))
        = fun s => ENNReal.ofReal (gaugeLogitNormalPDF ν s) := by
      funext s; dsimp only [h]; rw [Real.sq_sqrt (gaugeLogitNormalPDF_nonneg hν0 s)]
    rw [hrew, hpdf_int]
  have hmean_shift : ∫⁻ s, ENNReal.ofReal ((h (s - a)) ^ 2) ∂volume = 1 := by
    have htr := MeasureTheory.lintegral_add_right_eq_self
      (μ := volume) (fun s => ENNReal.ofReal ((h s) ^ 2)) (-a)
    simpa [sub_eq_add_neg] using htr.trans hmean_eq
  have haff_eq : ∫⁻ g, ENNReal.ofReal (Real.sqrt (splitRN1DReal ν (-a) g)) ∂gaussianReal 0 1
      = ∫⁻ s, ENNReal.ofReal (h s * h (s - a)) ∂volume := by
    let ψ : ℝ → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.sqrt (if s - a ∈ Set.Ioo (0 : ℝ) 1 then
        gaugeLogitNormalPDF ν (s - a) / gaugeLogitNormalPDF ν s else 0))
    have hψ_m : Measurable ψ :=
      (Measurable.sqrt (Measurable.ite
        (measurableSet_Ioo.preimage (measurable_id.sub measurable_const))
        (((measurable_gaugeLogitNormalPDF ν).comp (measurable_id.sub measurable_const)).div
          (measurable_gaugeLogitNormalPDF ν))
        measurable_const)).ennreal_ofReal
    have hcongr : (fun g : ℝ => ENNReal.ofReal (Real.sqrt (splitRN1DReal ν (-a) g)))
        = fun g => ψ (sigmoid (ν * g)) := by
      funext g; simp only [ψ, splitRN1DReal, sub_eq_add_neg]
    have hsig_m : Measurable fun g : ℝ => sigmoid (ν * g) :=
      continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)
    rw [hcongr, ← lintegral_map hψ_m hsig_m,
      map_sigmoid_gauss_gauge hν0,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_gaugeLogitNormalPDF ν).ennreal_ofReal hψ_m]
    refine lintegral_congr fun s => ?_
    dsimp only [Pi.mul_apply, ψ, h]
    rw [← ENNReal.ofReal_mul (gaugeLogitNormalPDF_nonneg hν0 s)]
    congr 1
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hsa : s - a ∈ Set.Ioo (0 : ℝ) 1
      · rw [ite_eq_left hsa]
        have hfpos : 0 < gaugeLogitNormalPDF ν s := gaugeLogitNormalPDF_pos hν0 hs
        have hsqrt : Real.sqrt (gaugeLogitNormalPDF ν (s - a) / gaugeLogitNormalPDF ν s)
            = Real.sqrt (gaugeLogitNormalPDF ν (s - a)) / Real.sqrt (gaugeLogitNormalPDF ν s) :=
          Real.sqrt_div (gaugeLogitNormalPDF_nonneg hν0 _) _
        rw [hsqrt]
        have hsq : gaugeLogitNormalPDF ν s = Real.sqrt (gaugeLogitNormalPDF ν s) ^ 2 :=
          (Real.sq_sqrt hfpos.le).symm
        have hne : Real.sqrt (gaugeLogitNormalPDF ν s) ≠ 0 := (Real.sqrt_pos.mpr hfpos).ne'
        calc gaugeLogitNormalPDF ν s
                * (Real.sqrt (gaugeLogitNormalPDF ν (s - a)) / Real.sqrt (gaugeLogitNormalPDF ν s))
            = Real.sqrt (gaugeLogitNormalPDF ν s) ^ 2
                * (Real.sqrt (gaugeLogitNormalPDF ν (s - a))
                  / Real.sqrt (gaugeLogitNormalPDF ν s)) := by rw [← hsq]
          _ = Real.sqrt (gaugeLogitNormalPDF ν s) * Real.sqrt (gaugeLogitNormalPDF ν (s - a)) := by
              field_simp [hne]
      · rw [ite_eq_right hsa, Real.sqrt_zero, mul_zero,
          gaugeLogitNormalPDF_eq_zero hsa, Real.sqrt_zero, mul_zero]
    · rw [gaugeLogitNormalPDF_eq_zero hs, zero_mul, Real.sqrt_zero, zero_mul]
  rw [haff_eq]
  have hid : ∀ s : ℝ, (h s) ^ 2 + (h (s - a)) ^ 2 = 2 * (h s * h (s - a)) + (h s - h (s - a)) ^ 2 :=
    fun s => by ring
  have hsum_eq : ENNReal.ofReal 2
      = ENNReal.ofReal 2 * (∫⁻ s, ENNReal.ofReal (h s * h (s - a)) ∂volume)
        + ∫⁻ s, ENNReal.ofReal ((h s - h (s - a)) ^ 2) ∂volume := by
    have hL : ENNReal.ofReal 2
        = (∫⁻ s, ENNReal.ofReal ((h s) ^ 2) ∂volume)
          + ∫⁻ s, ENNReal.ofReal ((h (s - a)) ^ 2) ∂volume := by
      rw [hmean_eq, hmean_shift, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
      norm_num
    have hm_prod : Measurable fun s : ℝ => ENNReal.ofReal (h s * h (s - a)) :=
      (hm_h.mul (hm_h.comp (measurable_id.sub measurable_const))).ennreal_ofReal
    have hm_2prod : Measurable fun s : ℝ => ENNReal.ofReal 2 * ENNReal.ofReal (h s * h (s - a)) :=
      measurable_const.mul hm_prod
    conv_lhs => rw [hL]
    rw [← lintegral_add_left (hm_h.pow_const 2).ennreal_ofReal,
      ← lintegral_const_mul _ hm_prod, ← lintegral_add_left hm_2prod]
    refine lintegral_congr fun s => ?_
    have hnn1 : 0 ≤ h s * h (s - a) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg _), hid s]
  have hdiff := lintegral_sq_sqrtPDF_sub_le (a := a) hν0 hν1
  rcases le_total (1 - (36 / ν ^ 2) * a ^ 2) 0 with hneg | hpos
  · rw [max_eq_left hneg, ENNReal.ofReal_zero]; exact zero_le
  · rw [max_eq_right hpos]
    have hineq : ENNReal.ofReal (2 * (1 - (36 / ν ^ 2) * a ^ 2))
          + ENNReal.ofReal ((72 / ν ^ 2) * a ^ 2)
        ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (by linarith [show 2 * (1 - 36 / ν ^ 2 * a ^ 2) + 72 / ν ^ 2 * a ^ 2 = 2 by ring])
    have hmul2 : ENNReal.ofReal 2 * ENNReal.ofReal (1 - (36 / ν ^ 2) * a ^ 2)
        ≤ ENNReal.ofReal 2 * ∫⁻ s, ENNReal.ofReal (h s * h (s - a)) ∂volume := by
      have hfin : ∫⁻ s, ENNReal.ofReal ((h s - h (s - a)) ^ 2) ∂volume ≠ ⊤ :=
        (hdiff.trans_lt ENNReal.ofReal_lt_top).ne
      have h1 : ENNReal.ofReal 2 * ENNReal.ofReal (1 - (36 / ν ^ 2) * a ^ 2)
            + ∫⁻ s, ENNReal.ofReal ((h s - h (s - a)) ^ 2) ∂volume
          ≤ ENNReal.ofReal 2 * ∫⁻ s, ENNReal.ofReal (h s * h (s - a)) ∂volume
            + ∫⁻ s, ENNReal.ofReal ((h s - h (s - a)) ^ 2) ∂volume := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← hsum_eq]
        exact (add_le_add le_rfl hdiff).trans hineq
      exact (ENNReal.add_le_add_iff_right hfin).mp h1
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top hmul2

/-! ### Part 6.2: Graph-Laplacian information, tensorized affinity, and Le Cam / HCR bounds -/

/-- Unit product cutoff factor (`1`, retained for API compatibility after removing the trapezoid
cutoff from the 1D Logit-Normal Hellinger–Fisher bound). -/
def splitCutoffMean [Fintype H] [DecidableEq H] (_θ : HyperPaths H R) : ℝ := 1

theorem splitCutoffMean_ge [Fintype H] [DecidableEq H] (θ : HyperPaths H R) :
    (1 / 3 : ℝ) ^ Fintype.card (HostPair H) ≤ splitCutoffMean θ := by
  unfold splitCutoffMean
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem splitCutoffMean_pos [Fintype H] [DecidableEq H] (θ : HyperPaths H R) :
    0 < splitCutoffMean θ := by
  unfold splitCutoffMean; norm_num

theorem splitCutoffMean_le_one [Fintype H] [DecidableEq H] (θ : HyperPaths H R) :
    splitCutoffMean θ ≤ 1 := le_rfl

theorem splitCutoffMean_static [Fintype H] [DecidableEq H] (_θ_s : StaticHyperPaths H R)
    (_θ_d₁ _θ_d₂ : DynHyperPaths H R) :
    splitCutoffMean (assembleHyper _θ_s _θ_d₁) = splitCutoffMean (assembleHyper _θ_s _θ_d₂) := rfl

/-- **Graph-Laplacian peer-mesh gauge information functional `I_θ(u) ≥ 0`** for deployment
`dep : Deployment H R` and host-shift vector `u : H → ℝ` (depends ONLY on static hyperparameters
`θ_s`, invariant across all dynamic switching/GP/disturbance realizations):
* Pair-split Graph-Laplacian term: `∑_{z={i,j}} (36 / (ν_z^2 * baseRtt_z^2)) * (u j - u i)^2`
* Host clock-offset prior term: `∑_h (exp(2 * maxClockLogRate) / (8 * σ_{off,h}^2)) * (u h)^2`
* Device startup-stagger prior term: `∑_d 2 * (u (dep.host d))^2`. -/
def gaugeLaplacianInfo [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (u : H → ℝ) : ℝ :=
  (∑ z : HostPair H, (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2)
    + (∑ h : H, (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
        * (u h) ^ 2)
    + (∑ d : Fin R, (2 : ℝ) * (u (dep.host d)) ^ 2)

theorem gaugeLaplacianInfo_nonneg [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (u : H → ℝ) : 0 ≤ gaugeLaplacianInfo dep θ u := by
  unfold gaugeLaplacianInfo
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun z _ => by positivity
  · exact Finset.sum_nonneg fun h _ => by positivity
  · exact Finset.sum_nonneg fun d _ => by positivity

theorem gaugeLaplacianInfo_smul [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (ε : ℝ) (u : H → ℝ) :
    gaugeLaplacianInfo dep θ (fun h => ε * u h) = ε ^ 2 * gaugeLaplacianInfo dep θ u := by
  unfold gaugeLaplacianInfo
  have h1 : ∀ z : HostPair H, edgeShift θ (fun h => ε * u h) z = ε * edgeShift θ u z := fun z => by
    unfold edgeShift; ring
  simp_rw [h1, mul_pow, ← mul_assoc]
  have hS1 : ∑ z : HostPair H, 36 / edgeSpread θ z ^ 2 * ε ^ 2 * edgeShift θ u z ^ 2
      = ε ^ 2 * ∑ z : HostPair H, 36 / edgeSpread θ z ^ 2 * edgeShift θ u z ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
  have hS2 : ∑ h : H, Real.exp (2 * maxClockLogRate) / (8 * PathSample.hostOffsetScale θ h ^ 2)
        * ε ^ 2 * u h ^ 2
      = ε ^ 2 * ∑ h : H, Real.exp (2 * maxClockLogRate)
        / (8 * PathSample.hostOffsetScale θ h ^ 2) * u h ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
  have hS3 : ∑ d : Fin R, (2 : ℝ) * ε ^ 2 * u (dep.host d) ^ 2
      = ε ^ 2 * ∑ d : Fin R, (2 : ℝ) * u (dep.host d) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [hS1, hS2, hS3]; ring

theorem gaugeLaplacianInfo_pos_of_ne_zero [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) {u : H → ℝ} {h₀ : H} (hu : u h₀ ≠ 0) :
    0 < gaugeLaplacianInfo dep θ u := by
  unfold gaugeLaplacianInfo
  have h1 : 0 ≤ ∑ z : HostPair H, (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ u z) ^ 2 :=
    Finset.sum_nonneg fun z _ => by positivity
  have h3 : 0 ≤ ∑ d : Fin R, (2 : ℝ) * (u (dep.host d)) ^ 2 :=
    Finset.sum_nonneg fun d _ => by positivity
  have hterm : 0 < (Real.exp (2 * maxClockLogRate)
      / (8 * (PathSample.hostOffsetScale θ h₀) ^ 2)) * (u h₀) ^ 2 := by
    have hsc : 0 < PathSample.hostOffsetScale θ h₀ := PathSample.logNorm_pos _ _ _
    have hu2 : 0 < (u h₀) ^ 2 := sq_pos_of_ne_zero hu
    positivity
  have h2 : (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h₀) ^ 2))
        * (u h₀) ^ 2
      ≤ ∑ h : H, (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
          * (u h) ^ 2 :=
    Finset.single_le_sum (f := fun h => (Real.exp (2 * maxClockLogRate)
      / (8 * (PathSample.hostOffsetScale θ h) ^ 2)) * (u h) ^ 2)
      (fun h _ => by positivity) (Finset.mem_univ h₀)
  linarith

theorem gaugeLaplacianInfo_pos_of_shiftCost_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) {c : Weights} {u : H → ℝ}
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < gaugeLaplacianInfo dep θ u := by
  by_contra hle
  have hu0 : ∀ r : Fin R, u (dep.host r) = 0 := fun r => by
    by_contra hne
    exact hle (gaugeLaplacianInfo_pos_of_ne_zero dep θ hne)
  have hsc0 : shiftCost c (fun r => u (dep.host r)) = 0 := by
    simp [shiftCost, varFin, meanFin, hu0]
  linarith

theorem gaugeLaplacianInfo_static [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ_s : StaticHyperPaths H R) (θ_d₁ θ_d₂ : DynHyperPaths H R) (u : H → ℝ) :
    gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₁) u
      = gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₂) u := by
  unfold gaugeLaplacianInfo
  have h1 : (∑ z : HostPair H, (36 / (edgeSpread (assembleHyper θ_s θ_d₁) z) ^ 2)
        * (edgeShift (assembleHyper θ_s θ_d₁) u z) ^ 2)
      = ∑ z : HostPair H, (36 / (edgeSpread (assembleHyper θ_s θ_d₂) z) ^ 2)
        * (edgeShift (assembleHyper θ_s θ_d₂) u z) ^ 2 :=
    Finset.sum_congr rfl fun z _ => by
      rw [edgeSpread_static θ_s θ_d₁ θ_d₂ z, edgeShift_static θ_s θ_d₁ θ_d₂ u z]
  have h2 : (∑ h : H, (Real.exp (2 * maxClockLogRate)
        / (8 * (PathSample.hostOffsetScale (assembleHyper θ_s θ_d₁) h) ^ 2)) * (u h) ^ 2)
      = ∑ h : H, (Real.exp (2 * maxClockLogRate)
        / (8 * (PathSample.hostOffsetScale (assembleHyper θ_s θ_d₂) h) ^ 2)) * (u h) ^ 2 :=
    Finset.sum_congr rfl fun h _ => by rw [hostOffsetScale_static θ_s θ_d₁ θ_d₂ h]
  rw [h1, h2]

theorem edgeShift_abs_le_of_info [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (Δ : H → ℝ)
    (hI : gaugeLaplacianInfo dep θ Δ ≤ 1 / 8) (z : HostPair H) :
    |edgeShift θ Δ z| ≤ 1 / 16 := by
  have hterm : (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ Δ z) ^ 2
      ≤ gaugeLaplacianInfo dep θ Δ := by
    unfold gaugeLaplacianInfo
    have h2 : 0 ≤ ∑ h : H, (Real.exp (2 * maxClockLogRate)
        / (8 * (PathSample.hostOffsetScale θ h) ^ 2)) * (Δ h) ^ 2 :=
      Finset.sum_nonneg fun h _ => by positivity
    have h3 : 0 ≤ ∑ d : Fin R, (2 : ℝ) * (Δ (dep.host d)) ^ 2 :=
      Finset.sum_nonneg fun d _ => by positivity
    have h1 : (36 / (edgeSpread θ z) ^ 2) * (edgeShift θ Δ z) ^ 2
        ≤ ∑ z' : HostPair H, (36 / (edgeSpread θ z') ^ 2) * (edgeShift θ Δ z') ^ 2 :=
      Finset.single_le_sum (f := fun z' => (36 / (edgeSpread θ z') ^ 2) * (edgeShift θ Δ z') ^ 2)
        (fun z' _ => by positivity) (Finset.mem_univ z)
    linarith
  have hν2 : (edgeSpread θ z) ^ 2 ≤ 1 := by
    nlinarith [edgeSpread_pos θ z, edgeSpread_lt_one θ z]
  have h36 : 36 * (edgeShift θ Δ z) ^ 2 ≤ (36 / (edgeSpread θ z) ^ 2)
      * (edgeShift θ Δ z) ^ 2 := by
    have hge : (36 : ℝ) ≤ 36 / (edgeSpread θ z) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (edgeSpread_pos θ z) 2)]; nlinarith
    exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
  have hsq : (edgeShift θ Δ z) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (edgeShift θ Δ z)]

/-- Elementary product tensorization inequality: `1 - ∏_{i ∈ s} r_i ≤ ∑_{i ∈ s} (1 - r_i)` for
`r_i ∈ [0, 1]`. -/
private theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {r : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ r i) (h1 : ∀ i ∈ s, r i ≤ 1) :
    1 - ∏ i ∈ s, r i ≤ ∑ i ∈ s, (1 - r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ r a := h0 a (Finset.mem_insert_self a s)
    have ha1 : r a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ i ∈ s, r i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hprod1 : ∏ i ∈ s, r i ≤ 1 :=
      real_prod_le_one s (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Product factorization of `lintegral` over `Measure.infinitePi` for a finite set of independent
coordinates. -/
private theorem lintegral_infinitePi_finset_prod {ι : Type*} [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (s : Finset ι) :
    ∫⁻ x, (∏ i ∈ s, f i (x i)) ∂Measure.infinitePi μ
      = ∏ i ∈ s, ∫⁻ v, f i v ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let P : ι → Bool := fun i => decide (i = a)
    let Sa := {i : ι // P i = true}
    let Sr := {i : ι // P i = false}
    have hmerge := infinitePi_merge_mp μ P
    have hm : Measurable fun x : ι → ℝ => ∏ i ∈ insert a s, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hmp : Measurable fun p : (Sa → ℝ) × (Sr → ℝ) =>
        ∏ i ∈ insert a s, f i (mergePi (α := fun _ : ι => ℝ) P p i) :=
      hm.comp (measurable_mergePi P)
    rw [← hmerge.map_eq, lintegral_map hm (measurable_mergePi P),
      lintegral_prod_symm _ hmp.aemeasurable]
    have hinner : ∀ y : Sr → ℝ,
        ∫⁻ u, (∏ i ∈ insert a s, f i (mergePi (α := fun _ : ι => ℝ) P (u, y) i))
            ∂Measure.infinitePi (fun j : Sa => μ j.1)
          = (∫⁻ v, f a v ∂(μ a))
            * ∏ i ∈ s.attach, f i.1 (y ⟨i.1, by
                have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
                simp [P, hne]⟩) := by
      intro y
      have hsec : Measurable fun u : Sa → ℝ =>
          ∏ i ∈ insert a s, f i (mergePi (α := fun _ : ι => ℝ) P (u, y) i) :=
        hmp.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_infinitePi_singleton a μ hsec]
      have hrew : (fun v : ℝ => ∏ i ∈ insert a s,
            f i (mergePi (α := fun _ : ι => ℝ) P (fun _ => v, y) i))
          = fun v => f a v * ∏ i ∈ s.attach, f i.1 (y ⟨i.1, by
              have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
              simp [P, hne]⟩) := by
        funext v
        rw [Finset.prod_insert ha]
        congr 1
        · simp [mergePi, P]
        · rw [← Finset.prod_attach s]
          refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          have hPf : P i = false := by simp [P, hne]
          simp [mergePi, hPf]
      rw [hrew, lintegral_mul_const _ (hf a)]
    have hcongr_y : (∫⁻ y, ∫⁻ u, (∏ i ∈ insert a s,
            f i (mergePi (α := fun _ : ι => ℝ) P (u, y) i))
            ∂Measure.infinitePi (fun j : Sa => μ j.1)
          ∂Measure.infinitePi (fun j : Sr => μ j.1))
        = ∫⁻ y, (∫⁻ v, f a v ∂(μ a))
            * (∏ i ∈ s.attach, f i.1 (y ⟨i.1, by
                have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
                simp [P, hne]⟩))
          ∂Measure.infinitePi (fun j : Sr => μ j.1) :=
      lintegral_congr hinner
    rw [hcongr_y, lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
      (hf i.1).comp (measurable_pi_apply _))]
    rw [Finset.prod_insert ha]
    congr 1
    rw [← ih, ← hmerge.map_eq]
    have hms : Measurable fun x : ι → ℝ => ∏ i ∈ s, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hmsp : Measurable fun p : (Sa → ℝ) × (Sr → ℝ) =>
        ∏ i ∈ s, f i (mergePi (α := fun _ : ι => ℝ) P p i) :=
      hms.comp (measurable_mergePi P)
    rw [lintegral_map hms (measurable_mergePi P), lintegral_prod_symm _ hmsp.aemeasurable]
    refine lintegral_congr fun y => ?_
    have hconst : ∀ u : Sa → ℝ,
        (∏ i ∈ s, f i (mergePi (α := fun _ : ι => ℝ) P (u, y) i))
          = ∏ i ∈ s.attach, f i.1 (y ⟨i.1, by
              have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
              simp [P, hne]⟩) := fun u => by
      rw [← Finset.prod_attach s]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have hPf : P i = false := by simp [P, hne]
      simp [mergePi, hPf]
    simp_rw [hconst]
    rw [lintegral_const, measure_univ, mul_one]

/-- **Exact Le Cam overlap inequality for sub-probability densities:** if `A, B ≥ 0` satisfy
`∫ A = 1`, `∫ B ≤ 1`, and `∫ √(A * B) ≥ H` with `0 ≤ H ≤ 1`, then
`1 - √(1 - H^2) ≤ ∫ min A B`. -/
private theorem lintegral_min_ge_of_affinity_subprob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x)
    {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    (hIntA : ∫⁻ x, ENNReal.ofReal (A x) ∂μ = 1)
    (hIntB : ∫⁻ x, ENNReal.ofReal (B x) ∂μ ≤ 1)
    (hAff : ENNReal.ofReal H ≤ ∫⁻ x, ENNReal.ofReal (Real.sqrt (A x * B x)) ∂μ) :
    ENNReal.ofReal (1 - Real.sqrt (1 - H ^ 2))
      ≤ ∫⁻ x, min (ENNReal.ofReal (A x)) (ENNReal.ofReal (B x)) ∂μ := by
  set mB_enn : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (B x) ∂μ
  set H_enn : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.sqrt (A x * B x)) ∂μ
  have hmB_ne_top : mB_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hIntB
  set mB : ℝ := mB_enn.toReal
  have hmB_0 : 0 ≤ mB := ENNReal.toReal_nonneg
  have hmB_1 : mB ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hIntB
    simpa [mB] using this
  have hmB_ofReal : ENNReal.ofReal mB = mB_enn := ENNReal.ofReal_toReal hmB_ne_top
  -- AM-GM: `2 * √(A * B) ≤ A + B`, hence `2 * H_enn ≤ 1 + mB_enn ≤ 2`.
  have h2H_le : ENNReal.ofReal 2 * H_enn ≤ 1 + mB_enn := by
    have hm_sq : Measurable fun x : α => ENNReal.ofReal (Real.sqrt (A x * B x)) :=
      (hAm.mul hBm).sqrt.ennreal_ofReal
    dsimp only [H_enn, mB_enn]
    rw [← lintegral_const_mul _ hm_sq, ← hIntA, ← lintegral_add_left hAm.ennreal_ofReal]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (hA0 x) (hB0 x)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_mul (hA0 x)]
    have ha := Real.sq_sqrt (hA0 x)
    have hb := Real.sq_sqrt (hB0 x)
    nlinarith [sq_nonneg (Real.sqrt (A x) - Real.sqrt (B x))]
  have hH_le_one : H_enn ≤ 1 := by
    have h1 : ENNReal.ofReal 2 * H_enn ≤ ENNReal.ofReal 2 * 1 := by
      refine h2H_le.trans ?_
      calc (1 : ℝ≥0∞) + mB_enn ≤ 1 + 1 := add_le_add le_rfl hIntB
        _ = ENNReal.ofReal 2 * 1 := by
            rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
            norm_num
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top h1
  have hH_ne_top : H_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hH_le_one
  set H_act : ℝ := H_enn.toReal
  have hHact_ofReal : ENNReal.ofReal H_act = H_enn := ENNReal.ofReal_toReal hH_ne_top
  have hH_le_act : H ≤ H_act := by
    have := ENNReal.toReal_mono hH_ne_top hAff
    rwa [ENNReal.toReal_ofReal hH0] at this
  set s : ℝ := 1 + mB
  have hs_le2 : s ≤ 2 := by linarith
  have h2Hact_le_s : 2 * H_act ≤ s := by
    have hsum_ne_top : (1 : ℝ≥0∞) + mB_enn ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hmB_ne_top⟩
    have h1 := ENNReal.toReal_mono hsum_ne_top h2H_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add ENNReal.one_ne_top hmB_ne_top, ENNReal.toReal_one] at h1
    exact h1
  set u : ℝ := s - 2 * H_act
  set v : ℝ := s + 2 * H_act
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith [ENNReal.toReal_nonneg (a := H_enn)]
  have hs_ofReal : ENNReal.ofReal s = 1 + mB_enn := by
    dsimp only [s]
    rw [ENNReal.ofReal_add zero_le_one hmB_0, ENNReal.ofReal_one, hmB_ofReal]
  -- Exact squared Hellinger integrals: `∫ (√A - √B)^2 = u` and `∫ (√A + √B)^2 = v`.
  have hDiff_eq : ∫⁻ x, ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2) ∂μ
      = ENNReal.ofReal u := by
    have hpt : ∀ x, ENNReal.ofReal (A x) + ENNReal.ofReal (B x)
        = ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (A x * B x))
          + ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2) := fun x => by
      rw [← ENNReal.ofReal_add (hA0 x) (hB0 x), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      congr 1; rw [Real.sqrt_mul (hA0 x)]
      have ha := Real.sq_sqrt (hA0 x)
      have hb := Real.sq_sqrt (hB0 x)
      nlinarith
    have hsum : ENNReal.ofReal s
        = ENNReal.ofReal (2 * H_act)
          + ∫⁻ x, ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2) ∂μ := by
      calc ENNReal.ofReal s
          = (∫⁻ x, ENNReal.ofReal (A x) ∂μ) + ∫⁻ x, ENNReal.ofReal (B x) ∂μ := by
              rw [hs_ofReal, hIntA]
        _ = ∫⁻ x, (ENNReal.ofReal (A x) + ENNReal.ofReal (B x)) ∂μ :=
              (lintegral_add_left hAm.ennreal_ofReal _).symm
        _ = ∫⁻ x, (ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (A x * B x))
              + ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2)) ∂μ :=
              lintegral_congr hpt
        _ = ENNReal.ofReal (2 * H_act)
              + ∫⁻ x, ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2) ∂μ := by
              rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
              change ENNReal.ofReal 2 * H_enn + _ = _
              rw [← hHact_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    have hEq : ENNReal.ofReal (2 * H_act)
          + ∫⁻ x, ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2) ∂μ
        = ENNReal.ofReal (2 * H_act) + ENNReal.ofReal u := by
      rw [← hsum, ← ENNReal.ofReal_add (by linarith) hu0]
      congr 1; dsimp only [u]; ring
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hEq
  have hSumSq_eq : ∫⁻ x, ENNReal.ofReal ((Real.sqrt (A x) + Real.sqrt (B x)) ^ 2) ∂μ
      = ENNReal.ofReal v := by
    have hpt : ∀ x, ENNReal.ofReal ((Real.sqrt (A x) + Real.sqrt (B x)) ^ 2)
        = (ENNReal.ofReal (A x) + ENNReal.ofReal (B x))
          + ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (A x * B x)) := fun x => by
      rw [← ENNReal.ofReal_add (hA0 x) (hB0 x), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (add_nonneg (hA0 x) (hB0 x)) (by positivity)]
      congr 1; rw [Real.sqrt_mul (hA0 x)]
      have ha := Real.sq_sqrt (hA0 x)
      have hb := Real.sq_sqrt (hB0 x)
      nlinarith
    have hm_ab : Measurable fun x : α => ENNReal.ofReal (A x) + ENNReal.ofReal (B x) :=
      hAm.ennreal_ofReal.add hBm.ennreal_ofReal
    calc ∫⁻ x, ENNReal.ofReal ((Real.sqrt (A x) + Real.sqrt (B x)) ^ 2) ∂μ
        = ∫⁻ x, ((ENNReal.ofReal (A x) + ENNReal.ofReal (B x))
            + ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (A x * B x))) ∂μ := lintegral_congr hpt
      _ = ((∫⁻ x, ENNReal.ofReal (A x) ∂μ) + ∫⁻ x, ENNReal.ofReal (B x) ∂μ)
            + ENNReal.ofReal 2 * H_enn := by
            rw [lintegral_add_left hm_ab, lintegral_add_left hAm.ennreal_ofReal,
              lintegral_const_mul _ (by fun_prop)]
      _ = ENNReal.ofReal s + ENNReal.ofReal (2 * H_act) := by
            rw [hIntA, ← hs_ofReal, ← hHact_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal v := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  -- Cauchy–Schwarz via weighted AM-GM: `∫ |A - B| ≤ √(u * v) ≤ √(s^2 - 4 * H^2)`.
  have hAbs_le : ∫⁻ x, ENNReal.ofReal |A x - B x| ∂μ
      ≤ ENNReal.ofReal (Real.sqrt (s ^ 2 - 4 * H ^ 2)) := by
    have huv_le : Real.sqrt (u * v) ≤ Real.sqrt (s ^ 2 - 4 * H ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hprod : u * v = s ^ 2 - 4 * H_act ^ 2 := by dsimp only [u, v]; ring
      rw [hprod]
      nlinarith [hH0, hH_le_act]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal huv_le)
    rcases hu0.eq_or_lt with hu_eq | hu_pos
    · rw [← hu_eq, zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero]
      rw [← hu_eq, ENNReal.ofReal_zero] at hDiff_eq
      have hsq_ae :=
        (lintegral_eq_zero_iff ((hAm.sqrt.sub hBm.sqrt).pow_const 2).ennreal_ofReal).mp hDiff_eq
      refine (lintegral_mono_ae ?_).trans_eq lintegral_zero
      filter_upwards [hsq_ae] with x hx
      have h0' : (Real.sqrt (A x) - Real.sqrt (B x)) ^ 2 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _)
      have hsq_eq : Real.sqrt (A x) = Real.sqrt (B x) := sub_eq_zero.mp (sq_eq_zero_iff.mp h0')
      have hAB : A x = B x := by
        rw [← Real.sq_sqrt (hA0 x), ← Real.sq_sqrt (hB0 x), hsq_eq]
      simp [hAB]
    · have hv_pos : 0 < v := by linarith
      set t : ℝ := Real.sqrt (v / u)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hv_pos hu_pos)
      have hpt_am : ∀ x, |A x - B x|
          ≤ (t / 2) * (Real.sqrt (A x) - Real.sqrt (B x)) ^ 2
            + (1 / (2 * t)) * (Real.sqrt (A x) + Real.sqrt (B x)) ^ 2 := fun x => by
        have hfac : |A x - B x| = |Real.sqrt (A x) - Real.sqrt (B x)|
            * (Real.sqrt (A x) + Real.sqrt (B x)) := by
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (A x)) (Real.sqrt_nonneg (B x))),
            ← abs_mul]
          congr 1
          have ha := Real.sq_sqrt (hA0 x)
          have hb := Real.sq_sqrt (hB0 x)
          nlinarith
        rw [hfac]
        have hsq := sq_nonneg (Real.sqrt t * |Real.sqrt (A x) - Real.sqrt (B x)|
          - (Real.sqrt t)⁻¹ * (Real.sqrt (A x) + Real.sqrt (B x)))
        have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
        have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        have hinv2 : ((Real.sqrt t)⁻¹) ^ 2 = 1 / t := by rw [inv_pow, hst, one_div]
        have hcross : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst_ne
        have h2 : 0 ≤ t * |Real.sqrt (A x) - Real.sqrt (B x)| ^ 2
            - 2 * (|Real.sqrt (A x) - Real.sqrt (B x)| * (Real.sqrt (A x) + Real.sqrt (B x)))
            + (1 / t) * (Real.sqrt (A x) + Real.sqrt (B x)) ^ 2 := by
          have hex : (Real.sqrt t * |Real.sqrt (A x) - Real.sqrt (B x)|
              - (Real.sqrt t)⁻¹ * (Real.sqrt (A x) + Real.sqrt (B x))) ^ 2
              = Real.sqrt t ^ 2 * |Real.sqrt (A x) - Real.sqrt (B x)| ^ 2
                - 2 * (Real.sqrt t * (Real.sqrt t)⁻¹)
                  * (|Real.sqrt (A x) - Real.sqrt (B x)| * (Real.sqrt (A x) + Real.sqrt (B x)))
                + ((Real.sqrt t)⁻¹) ^ 2 * (Real.sqrt (A x) + Real.sqrt (B x)) ^ 2 := by ring
          rw [hex, hst, hcross, hinv2, mul_one] at hsq
          exact hsq
        rw [sq_abs] at h2
        have hdiv : (1 / (2 * t)) * (Real.sqrt (A x) + Real.sqrt (B x)) ^ 2
            = (1 / 2) * ((1 / t) * (Real.sqrt (A x) + Real.sqrt (B x)) ^ 2) := by ring
        linarith
      calc ∫⁻ x, ENNReal.ofReal |A x - B x| ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal (t / 2)
                * ENNReal.ofReal ((Real.sqrt (A x) - Real.sqrt (B x)) ^ 2)
              + ENNReal.ofReal (1 / (2 * t))
                * ENNReal.ofReal ((Real.sqrt (A x) + Real.sqrt (B x)) ^ 2)) ∂μ := by
            refine lintegral_mono fun x => ?_
            refine (ENNReal.ofReal_le_ofReal (hpt_am x)).trans ?_
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (t / 2) * ENNReal.ofReal u
              + ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal v := by
            rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
              lintegral_const_mul _ (by fun_prop), hDiff_eq, hSumSq_eq]
        _ = ENNReal.ofReal (Real.sqrt (u * v)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            have ht2 : t ^ 2 = v / u := Real.sq_sqrt (div_nonneg hv_pos.le hu_pos.le)
            have h1 : t * u = Real.sqrt (u * v) := by
              have hsq_eq : (t * u) ^ 2 = u * v := by rw [mul_pow, ht2]; field_simp [hu_pos.ne']
              rw [← hsq_eq, Real.sqrt_sq (mul_nonneg ht_pos.le hu_pos.le)]
            have h2 : v / t = Real.sqrt (u * v) := by
              rw [div_eq_iff ht_pos.ne', ← h1]
              have : t * (t * u) = t ^ 2 * u := by ring
              rw [mul_comm, this, ht2]; field_simp [hu_pos.ne']
            have h3 : t / 2 * u + 1 / (2 * t) * v = (t * u + v / t) / 2 := by ring
            linarith
  -- Monotonicity of `s ↦ s - √(s^2 - 4 H^2)` on `[2 H, 2]`: minimum at `s = 2`!
  have hmono : 2 * (1 - Real.sqrt (1 - H ^ 2)) + Real.sqrt (s ^ 2 - 4 * H ^ 2) ≤ s := by
    set a := Real.sqrt (s ^ 2 - 4 * H ^ 2)
    set b := Real.sqrt (4 - 4 * H ^ 2)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hs_ge2H : 2 * H ≤ s := by linarith
    have ha2 : a ^ 2 = s ^ 2 - 4 * H ^ 2 := Real.sq_sqrt (by nlinarith)
    have hb2 : b ^ 2 = 4 - 4 * H ^ 2 := Real.sq_sqrt (by nlinarith)
    have ha_le : a ≤ s := by nlinarith [ha0, ha2, hH0]
    have hb_le : b ≤ 2 := by nlinarith [hb0, hb2, hH0]
    have h2b : 2 * Real.sqrt (1 - H ^ 2) = b := by
      have hsq : (2 * Real.sqrt (1 - H ^ 2)) ^ 2 = 4 - 4 * H ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), hsq]
    have hba : 2 - s ≤ b - a := by
      rcases (add_nonneg hb0 ha0).eq_or_lt with h0 | hpos
      · have hb_eq : b = 0 := by linarith
        have ha_eq : a = 0 := by linarith
        have hH_eq : H = 1 := by nlinarith [hb2, hb_eq, hH0]
        linarith
      · have hprod : (2 - s) * (b + a) ≤ (b - a) * (b + a) := by nlinarith [ha2, hb2]
        nlinarith
    linarith
  -- Combine `2 * min A B + |A - B| = A + B`.
  have hmin_id : ∀ x, ENNReal.ofReal 2 * min (ENNReal.ofReal (A x)) (ENNReal.ofReal (B x))
        + ENNReal.ofReal |A x - B x|
      = ENNReal.ofReal (A x) + ENNReal.ofReal (B x) := fun x => by
    rcases le_total (A x) (B x) with hle | hle
    · rw [min_eq_left (ENNReal.ofReal_le_ofReal hle), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hA0 x)) (abs_nonneg _),
        ← ENNReal.ofReal_add (hA0 x) (hB0 x), abs_of_nonpos (sub_nonpos.mpr hle)]
      congr 1; ring
    · rw [min_eq_right (ENNReal.ofReal_le_ofReal hle), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hB0 x)) (abs_nonneg _),
        ← ENNReal.ofReal_add (hA0 x) (hB0 x), abs_of_nonneg (sub_nonneg.mpr hle)]
      congr 1; ring
  have hsum2 : ENNReal.ofReal 2 * (∫⁻ x, min (ENNReal.ofReal (A x)) (ENNReal.ofReal (B x)) ∂μ)
        + ∫⁻ x, ENNReal.ofReal |A x - B x| ∂μ
      = ENNReal.ofReal s := by
    rw [← lintegral_const_mul _ (hAm.ennreal_ofReal.min hBm.ennreal_ofReal),
      ← lintegral_add_left (by fun_prop), lintegral_congr hmin_id,
      lintegral_add_left hAm.ennreal_ofReal, hIntA, hs_ofReal]
  have h1sub_nn : 0 ≤ 1 - Real.sqrt (1 - H ^ 2) := by
    have : Real.sqrt (1 - H ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - H ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    linarith
  have hfin : ∫⁻ x, ENNReal.ofReal |A x - B x| ∂μ ≠ ⊤ :=
    (hAbs_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hmul2 : ENNReal.ofReal 2 * ENNReal.ofReal (1 - Real.sqrt (1 - H ^ 2))
        + ∫⁻ x, ENNReal.ofReal |A x - B x| ∂μ
      ≤ ENNReal.ofReal 2 * (∫⁻ x, min (ENNReal.ofReal (A x)) (ENNReal.ofReal (B x)) ∂μ)
        + ∫⁻ x, ENNReal.ofReal |A x - B x| ∂μ := by
    rw [hsum2]
    refine (add_le_add le_rfl hAbs_le).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmono
  have hmul2' := (ENNReal.add_le_add_iff_right hfin).mp hmul2
  exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    ENNReal.ofReal_ne_top hmul2'

/-- **Exact Graph-Laplacian total-variation overlap lower bound** for `gaugeRNAt dep (-Δ)` under
`dynPathMeasure` for ANY fixed `θ : HyperPaths H R` and shift `Δ` with
`gaugeLaplacianInfo dep θ Δ ≤ 1 / 8`:
`splitCutoffMean θ * (1 - √(2 * gaugeLaplacianInfo dep θ Δ)) ≤ ∫⁻ min (gaugeRNAt dep (-Δ)) 1`. -/
theorem lintegral_min_gaugeRNAt_one_ge_dyn [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (θ : HyperPaths H R) (Δ : H → ℝ)
    (hI : gaugeLaplacianInfo dep θ Δ ≤ 1 / 8) :
    ENNReal.ofReal (splitCutoffMean θ * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep θ Δ)))
      ≤ ∫⁻ ω, min (gaugeRNAt dep (-Δ) (θ, ω)) 1 ∂dynPathMeasure := by
  let S := {c : DynCoord H R // isGaugeFinCoord c = true}
  let Rest := {c : DynCoord H R // isGaugeFinCoord c = false}
  have hmerge := infinitePi_merge_mp (dynPathLaw (H := H) (R := R)) isGaugeFinCoord
  let μIdx : Measure (GaugeFinIdx H R → ℝ) :=
    Measure.infinitePi (fun _ : GaugeFinIdx H R => gaussianReal 0 1)
  let pack : (GaugeFinIdx H R → ℝ) → ((c : S) → c.1.PathVal) := fun v c =>
    match c with
    | ⟨.pairSplitG z, _⟩ => v (.inl z)
    | ⟨.hostOffsetG h, _⟩ => v (.inr (.inl h))
    | ⟨.devStartG d, _⟩ => v (.inr (.inr d))
  have hpack_m : Measurable pack := measurable_pi_iff.mpr fun ⟨c, hc⟩ => by
    cases c <;> simp [isGaugeFinCoord] at hc
    · exact measurable_pi_apply (Sum.inl _ : GaugeFinIdx H R)
    · exact measurable_pi_apply (Sum.inr (Sum.inr _) : GaugeFinIdx H R)
    · exact measurable_pi_apply (Sum.inr (Sum.inl _) : GaugeFinIdx H R)
  have hmp_pack : MeasurePreserving pack μIdx (Measure.infinitePi fun c : S => dynPathLaw c.1) := by
    refine ⟨hpack_m, Measure.eq_infinitePi _ fun s t ht => ?_⟩
    have hmeas_pi : MeasurableSet (Set.pi (s : Set S) t) :=
      MeasurableSet.pi s.countable_toSet fun c _ => ht c
    rw [Measure.map_apply hpack_m hmeas_pi]
    let s' : Finset (GaugeFinIdx H R) := s.map gaugeFinEquiv.toEmbedding
    let t' : (idx : GaugeFinIdx H R) → Set ℝ := fun idx =>
      match idx with
      | .inl z => t ⟨.pairSplitG z, rfl⟩
      | .inr (.inl h) => t ⟨.hostOffsetG h, rfl⟩
      | .inr (.inr d) => t ⟨.devStartG d, rfl⟩
    have ht' : ∀ idx, MeasurableSet (t' idx) := fun idx => by
      rcases idx with z | h | d
      · exact ht ⟨.pairSplitG z, rfl⟩
      · exact ht ⟨.hostOffsetG h, rfl⟩
      · exact ht ⟨.devStartG d, rfl⟩
    have hpre : pack ⁻¹' Set.pi (s : Set S) t = Set.pi (s' : Set (GaugeFinIdx H R)) t' := by
      ext v
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro hv idx ⟨⟨c, hc⟩, hcs, rfl⟩
        cases c <;> simp [isGaugeFinCoord] at hc
        · exact hv ⟨.pairSplitG _, rfl⟩ hcs
        · exact hv ⟨.devStartG _, rfl⟩ hcs
        · exact hv ⟨.hostOffsetG _, rfl⟩ hcs
      · intro hv ⟨c, hc⟩ hcs
        cases c <;> simp [isGaugeFinCoord] at hc
        · exact hv (.inl _) ⟨⟨.pairSplitG _, rfl⟩, hcs, rfl⟩
        · exact hv (.inr (.inr _)) ⟨⟨.devStartG _, rfl⟩, hcs, rfl⟩
        · exact hv (.inr (.inl _)) ⟨⟨.hostOffsetG _, rfl⟩, hcs, rfl⟩
    rw [hpre, Measure.infinitePi_pi _ fun idx _ => ht' idx, Finset.prod_map]
    refine Finset.prod_congr rfl fun ⟨c, hc⟩ _ => ?_
    cases c <;> simp [isGaugeFinCoord] at hc
    all_goals
      simp only [gaugeFinEquiv, Equiv.toEmbedding_apply, Equiv.coe_fn_mk, coordToGaugeFin, t',
        dynPathLaw, dynCoordLaw, extractDynCoord, Measure.map_id]
  have hmin_m : Measurable fun ω : DynPaths H R => min (gaugeRNAt dep (-Δ) (θ, ω)) 1 :=
    ((measurable_gaugeRNAt dep (-Δ)).comp (measurable_const.prodMk measurable_id)).min
      measurable_const
  have hmin_p : Measurable fun p : ((c : S) → c.1.PathVal) × ((c : Rest) → c.1.PathVal) =>
      min (gaugeRNAt dep (-Δ) (θ, mergePi isGaugeFinCoord p)) 1 :=
    hmin_m.comp (measurable_mergePi isGaugeFinCoord)
  unfold dynPathMeasure
  rw [← hmerge.map_eq, lintegral_map hmin_m (measurable_mergePi isGaugeFinCoord),
    lintegral_prod_symm _ hmin_p.aemeasurable]
  have hconst_le : ENNReal.ofReal (splitCutoffMean θ
        * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep θ Δ)))
      = ∫⁻ _ : (c : Rest) → c.1.PathVal,
          ENNReal.ofReal (splitCutoffMean θ * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep θ Δ)))
            ∂Measure.infinitePi (fun c : Rest => dynPathLaw c.1) := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hconst_le]
  refine lintegral_mono fun y => ?_
  have hmin_y : Measurable fun x : (c : S) → c.1.PathVal =>
      min (gaugeRNAt dep (-Δ) (θ, mergePi isGaugeFinCoord (x, y))) 1 :=
    hmin_m.comp ((measurable_mergePi isGaugeFinCoord).comp (measurable_id.prodMk measurable_const))
  have hmp_map : μIdx.map pack = Measure.infinitePi (fun c : S => dynPathLaw c.1) := hmp_pack.map_eq
  rw [← hmp_map, lintegral_map hmin_y hpack_m]
  let ω₀ : DynPaths H R := mergePi isGaugeFinCoord (pack 0, y)
  let bH : H → ℝ := fun h => offsetShiftM θ ω₀ h (-Δ h) / PathSample.hostOffsetScale θ h
  let aZ : HostPair H → ℝ := fun z => edgeShift θ Δ z
  have hbH_bd : ∀ h : H, bH h ^ 2
      ≤ (Real.exp (2 * maxClockLogRate) / (PathSample.hostOffsetScale θ h) ^ 2) * (Δ h) ^ 2 := by
    intro h
    have hsc : 0 < PathSample.hostOffsetScale θ h := PathSample.logNorm_pos _ _ _
    have h1 := offsetShiftM_abs_le θ ω₀ h (-Δ h)
    rw [abs_neg] at h1
    have h2 : |bH h| ≤ (Real.exp maxClockLogRate / PathSample.hostOffsetScale θ h) * |Δ h| := by
      dsimp only [bH]
      rw [abs_div, abs_of_pos hsc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hsc.le
    have hsq : bH h ^ 2 ≤ ((Real.exp maxClockLogRate / PathSample.hostOffsetScale θ h)
        * |Δ h|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, sq_abs, ← Real.exp_natCast_mul]
    push_cast; ring
  -- Define `A ≡ 1` and `B'` (exact RN weight on `v`, with no cutoff).
  let A : (GaugeFinIdx H R → ℝ) → ℝ := fun _ => 1
  let B' : (GaugeFinIdx H R → ℝ) → ℝ := fun v =>
    (∏ z : HostPair H, splitRN1DReal (edgeSpread θ z) (-aZ z) (v (.inl z)))
      * (∏ h : H, Real.exp (-(bH h) * v (.inr (.inl h)) - (bH h) ^ 2 / 2))
      * (∏ d : Fin R, Real.exp (-(4 * (-Δ) (dep.host d)) * v (.inr (.inr d))
          - (4 * (-Δ) (dep.host d)) ^ 2 / 2))
  have hAm : Measurable A := measurable_const
  have hBm : Measurable B' := by
    refine ((Finset.measurable_prod _ fun z _ => ?_).mul
      (Finset.measurable_prod _ fun h _ => ?_)).mul
      (Finset.measurable_prod _ fun d _ => ?_)
    · have hs : Measurable fun v : GaugeFinIdx H R → ℝ =>
          sigmoid (edgeSpread θ z * v (.inl z)) :=
        continuous_sigmoid.measurable.comp
          (measurable_const.mul (measurable_pi_apply (Sum.inl z : GaugeFinIdx H R)))
      unfold splitRN1DReal
      exact Measurable.ite (measurableSet_Ioo.preimage (hs.add measurable_const))
        (((measurable_gaugeLogitNormalPDF _).comp (hs.add measurable_const)).div
          ((measurable_gaugeLogitNormalPDF _).comp hs))
        measurable_const
    · exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul
          (measurable_pi_apply (Sum.inr (Sum.inl h) : GaugeFinIdx H R))).sub measurable_const)
    · exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul
          (measurable_pi_apply (Sum.inr (Sum.inr d) : GaugeFinIdx H R))).sub measurable_const)
  have hA0 : ∀ v, 0 ≤ A v := fun _ => zero_le_one
  have hB0 : ∀ v, 0 ≤ B' v := fun v =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun z _ =>
      splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  -- Exact identification: `min (ofReal (A v)) (ofReal (B' v)) = min (gaugeRNAt dep (-Δ)) 1`.
  have hdom : ∀ v : GaugeFinIdx H R → ℝ,
      min (ENNReal.ofReal (A v)) (ENNReal.ofReal (B' v))
        ≤ min (gaugeRNAt dep (-Δ) (θ, mergePi isGaugeFinCoord (pack v, y))) 1 := fun v => by
    have hBrn : ENNReal.ofReal (B' v)
        = gaugeRNAt dep (-Δ) (θ, mergePi isGaugeFinCoord (pack v, y)) := by
      dsimp only [B']
      rw [ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun z _ =>
            splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun z _ =>
          splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _),
        ENNReal.ofReal_prod_of_nonneg (fun z _ => splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      unfold gaugeRNAt
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · refine Finset.prod_congr rfl fun z _ => ?_
        rw [ofReal_splitRN1DReal, edgeShift_neg]; rfl
      · refine Finset.prod_congr rfl fun h _ => ?_
        have hb : bH h = offsetShiftM θ (mergePi isGaugeFinCoord (pack v, y)) h ((-Δ) h)
            / PathSample.hostOffsetScale θ h := by
          dsimp only [bH]; rw [Pi.neg_apply,
            offsetShiftM_mergePi_indep θ y (pack 0) (pack v) h (-Δ h)]
        rw [hb]; rfl
      · exact Finset.prod_congr rfl fun d _ => rfl
    dsimp only [A]
    rw [ENNReal.ofReal_one, hBrn, min_comm]
  -- Exact expectations: `∫⁻ A = 1` and `∫⁻ B' ≤ 1`.
  have hIntA : ∫⁻ v, ENNReal.ofReal (A v) ∂μIdx = 1 := by
    simp [A]
  have hIntB : ∫⁻ v, ENNReal.ofReal (B' v) ∂μIdx ≤ 1 := by
    let fB : GaugeFinIdx H R → ℝ → ℝ≥0∞
      | .inl z => splitRN1D (edgeSpread θ z) (-aZ z)
      | .inr (.inl h) => gaussRN1D (bH h)
      | .inr (.inr d) => gaussRN1D (4 * (-Δ) (dep.host d))
    have hfB_m : ∀ idx, Measurable (fB idx) := fun idx => by
      rcases idx with z | h | d
      · exact measurable_splitRN1D _ _
      · exact measurable_gaussRN1D _
      · exact measurable_gaussRN1D _
    have hprod_eq : (fun v : GaugeFinIdx H R → ℝ => ENNReal.ofReal (B' v))
        = fun v => ∏ idx : GaugeFinIdx H R, fB idx (v idx) := by
      funext v
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
      dsimp only [B', fB]
      rw [ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun z _ =>
            splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun z _ =>
          splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _),
        ENNReal.ofReal_prod_of_nonneg (fun z _ => splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      congr 1; congr 1
      exact Finset.prod_congr rfl fun z _ => ofReal_splitRN1DReal _ _ _
    rw [hprod_eq, lintegral_infinitePi_finset_prod _ fB hfB_m Finset.univ,
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hG1 : ∀ b : ℝ, ∫⁻ g, gaussRN1D b g ∂gaussianReal 0 1 = 1 := fun b => by
      have h := lintegral_gaussianReal_add (-b) (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
      simpa using h.symm
    have hH1 : (∏ h : H, ∫⁻ g, fB (.inr (.inl h)) g ∂gaussianReal 0 1) = 1 :=
      Finset.prod_eq_one fun h _ => hG1 (bH h)
    have hD1 : (∏ d : Fin R, ∫⁻ g, fB (.inr (.inr d)) g ∂gaussianReal 0 1) = 1 :=
      Finset.prod_eq_one fun d _ => hG1 (4 * (-Δ) (dep.host d))
    rw [hH1, hD1, mul_one, mul_one]
    have hZ_le : ∀ z : HostPair H, ∫⁻ g, fB (.inl z) g ∂gaussianReal 0 1 ≤ 1 := fun z => by
      dsimp only [fB]
      have hchg := lintegral_splitShift1D_indicator (edgeSpread_pos θ z) (aZ z)
        (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
      simp only [mul_one] at hchg
      rw [← hchg]
      calc ∫⁻ g, {x : ℝ | sigmoid (edgeSpread θ z * x) + aZ z ∈ Set.Ioo (0 : ℝ) 1}.indicator
              (fun _ => (1 : ℝ≥0∞)) g ∂gaussianReal 0 1
          ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂gaussianReal 0 1 :=
            lintegral_mono fun g => Set.indicator_le_self _ _ g
        _ = 1 := by simp
    exact Finset.prod_le_one (fun z _ => hZ_le z)
  -- Tensorized Hellinger affinity lower bound: `∫⁻ √(A * B') ≥ 1 - I`.
  have hAff : ENNReal.ofReal (1 - gaugeLaplacianInfo dep θ Δ)
      ≤ ∫⁻ v, ENNReal.ofReal (Real.sqrt (A v * B' v)) ∂μIdx := by
    let fS : GaugeFinIdx H R → ℝ → ℝ≥0∞
      | .inl z => fun g => ENNReal.ofReal (Real.sqrt (splitRN1DReal (edgeSpread θ z) (-aZ z) g))
      | .inr (.inl h) => fun g => ENNReal.ofReal (Real.sqrt (Real.exp
          (-(bH h) * g - (bH h) ^ 2 / 2)))
      | .inr (.inr d) => fun g => ENNReal.ofReal (Real.sqrt (Real.exp
          (-(4 * (-Δ) (dep.host d)) * g - (4 * (-Δ) (dep.host d)) ^ 2 / 2)))
    have hfS_m : ∀ idx, Measurable (fS idx) := fun idx => by
      rcases idx with z | h | d
      · have hs : Measurable fun g : ℝ => sigmoid (edgeSpread θ z * g) :=
          continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)
        have hrn : Measurable fun g : ℝ => splitRN1DReal (edgeSpread θ z) (-aZ z) g := by
          unfold splitRN1DReal
          exact Measurable.ite (measurableSet_Ioo.preimage (hs.add measurable_const))
            (((measurable_gaugeLogitNormalPDF _).comp (hs.add measurable_const)).div
              ((measurable_gaugeLogitNormalPDF _).comp hs))
            measurable_const
        exact hrn.sqrt.ennreal_ofReal
      · exact ((Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).sub measurable_const)).sqrt).ennreal_ofReal
      · exact ((Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).sub measurable_const)).sqrt).ennreal_ofReal
    have hprod_sqrt : (fun v : GaugeFinIdx H R → ℝ => ENNReal.ofReal (Real.sqrt (A v * B' v)))
        = fun v => ∏ idx : GaugeFinIdx H R, fS idx (v idx) := by
      funext v
      dsimp only [A, B']
      rw [one_mul,
        Real.sqrt_mul (mul_nonneg (Finset.prod_nonneg fun z _ =>
            splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)),
        Real.sqrt_mul (Finset.prod_nonneg fun z _ =>
          splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _),
        Real.sqrt_prod _ (fun z _ => splitRN1DReal_nonneg (edgeSpread_pos θ z) _ _),
        Real.sqrt_prod _ (fun _ _ => (Real.exp_pos _).le),
        Real.sqrt_prod _ (fun _ _ => (Real.exp_pos _).le),
        ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.sqrt_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.sqrt_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.sqrt_nonneg _),
        Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
    rw [hprod_sqrt, lintegral_infinitePi_finset_prod _ fS hfS_m Finset.univ,
      Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
    let r : GaugeFinIdx H R → ℝ
      | .inl z => max 0 (1 - (36 / (edgeSpread θ z) ^ 2) * (aZ z) ^ 2)
      | .inr (.inl h) => Real.exp (-(bH h) ^ 2 / 8)
      | .inr (.inr d) => Real.exp (-(4 * (-Δ) (dep.host d)) ^ 2 / 8)
    have hr0 : ∀ idx, 0 ≤ r idx := fun idx => by
      rcases idx with z | h | d
      · exact le_max_left _ _
      · exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
    have hr1 : ∀ idx, r idx ≤ 1 := fun idx => by
      rcases idx with z | h | d
      · refine max_le zero_le_one ?_
        have hnn : 0 ≤ (36 / (edgeSpread θ z) ^ 2) * (aZ z) ^ 2 := by positivity
        linarith
      · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (bH h)])
      · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (4 * (-Δ) (dep.host d))])
    have hfac_z : ∀ z : HostPair H,
        ENNReal.ofReal (r (.inl z))
          ≤ ∫⁻ g, fS (.inl z) g ∂gaussianReal 0 1 := fun z =>
      split1D_affinity_ge (edgeSpread_pos θ z) (edgeSpread_lt_one θ z)
    have hfac_h : ∀ h : H, ENNReal.ofReal (r (.inr (.inl h)))
        = ∫⁻ g, fS (.inr (.inl h)) g ∂gaussianReal 0 1 := fun h =>
      (lintegral_sqrt_gaussRN1D (bH h)).symm
    have hfac_d : ∀ d : Fin R, ENNReal.ofReal (r (.inr (.inr d)))
        = ∫⁻ g, fS (.inr (.inr d)) g ∂gaussianReal 0 1 := fun d =>
      (lintegral_sqrt_gaussRN1D (4 * (-Δ) (dep.host d))).symm
    have hprod_le : ENNReal.ofReal (∏ idx : GaugeFinIdx H R, r idx)
        ≤ (∏ z : HostPair H, ∫⁻ g, fS (.inl z) g ∂gaussianReal 0 1)
          * (∏ h : H, ∫⁻ g, fS (.inr (.inl h)) g ∂gaussianReal 0 1)
          * (∏ d : Fin R, ∫⁻ g, fS (.inr (.inr d)) g ∂gaussianReal 0 1) := by
      have hre : ∏ idx : GaugeFinIdx H R, r idx
          = (∏ z : HostPair H, r (.inl z))
            * (∏ h : H, r (.inr (.inl h))) * (∏ d : Fin R, r (.inr (.inr d))) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]; ring
      rw [hre, ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun z _ => hr0 (.inl z))
          (Finset.prod_nonneg fun h _ => hr0 (.inr (.inl h)))),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun z _ => hr0 (.inl z)),
        ENNReal.ofReal_prod_of_nonneg (fun z _ => hr0 (.inl z)),
        ENNReal.ofReal_prod_of_nonneg (fun h _ => hr0 (.inr (.inl h))),
        ENNReal.ofReal_prod_of_nonneg (fun d _ => hr0 (.inr (.inr d)))]
      refine mul_le_mul' (mul_le_mul' ?_ ?_) ?_
      · exact Finset.prod_le_prod fun z _ => hfac_z z
      · exact le_of_eq (Finset.prod_congr rfl fun h _ => hfac_h h)
      · exact le_of_eq (Finset.prod_congr rfl fun d _ => hfac_d d)
    refine le_trans ?_ hprod_le
    refine ENNReal.ofReal_le_ofReal ?_
    have htens := one_sub_prod_le_sum (Finset.univ : Finset (GaugeFinIdx H R))
      (fun idx _ => hr0 idx) (fun idx _ => hr1 idx)
    have hsum_le : ∑ idx : GaugeFinIdx H R, (1 - r idx) ≤ gaugeLaplacianInfo dep θ Δ := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
      unfold gaugeLaplacianInfo
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine Finset.sum_le_sum fun z _ => ?_
        have hterm : (36 / (edgeSpread θ z) ^ 2) * (aZ z) ^ 2 ≤ gaugeLaplacianInfo dep θ Δ := by
          unfold gaugeLaplacianInfo
          have h2 : 0 ≤ ∑ h : H, (Real.exp (2 * maxClockLogRate)
              / (8 * (PathSample.hostOffsetScale θ h) ^ 2)) * (Δ h) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h3 : 0 ≤ ∑ d : Fin R, (2 : ℝ) * (Δ (dep.host d)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h1 : (36 / (edgeSpread θ z) ^ 2) * (aZ z) ^ 2
              ≤ ∑ z' : HostPair H, (36 / (edgeSpread θ z') ^ 2) * (aZ z') ^ 2 :=
            Finset.single_le_sum (f := fun z' => (36 / (edgeSpread θ z') ^ 2) * (aZ z') ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ z)
          linarith
        dsimp only [r]; rw [max_eq_right (by linarith)]; linarith
      · refine Finset.sum_le_sum fun h _ => ?_
        dsimp only [r]
        have hexp := Real.add_one_le_exp (-(bH h) ^ 2 / 8)
        have hbh := hbH_bd h
        have hdiv : (bH h) ^ 2 / 8
            ≤ (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
              * (Δ h) ^ 2 := by
          have : (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
                * (Δ h) ^ 2
              = ((Real.exp (2 * maxClockLogRate) / (PathSample.hostOffsetScale θ h) ^ 2)
                * (Δ h) ^ 2) / 8 := by ring
          linarith
        linarith
      · refine Finset.sum_le_sum fun d _ => ?_
        dsimp only [r]
        have hexp := Real.add_one_le_exp (-(4 * (-Δ) (dep.host d)) ^ 2 / 8)
        have hsq : (4 * (-Δ) (dep.host d)) ^ 2 / 8 = (2 : ℝ) * (Δ (dep.host d)) ^ 2 := by
          simp only [Pi.neg_apply]; ring
        linarith
    linarith
  have hI0 : 0 ≤ gaugeLaplacianInfo dep θ Δ := gaugeLaplacianInfo_nonneg dep θ Δ
  have hlecam := lintegral_min_ge_of_affinity_subprob hAm hBm hA0 hB0
    (by linarith) (by linarith) hIntA hIntB hAff
  have hlb : splitCutoffMean θ * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep θ Δ))
      ≤ 1 - Real.sqrt (1 - (1 - gaugeLaplacianInfo dep θ Δ) ^ 2) := by
    unfold splitCutoffMean; rw [one_mul]
    have hsq : 1 - (1 - gaugeLaplacianInfo dep θ Δ) ^ 2 ≤ 2 * gaugeLaplacianInfo dep θ Δ := by
      nlinarith [sq_nonneg (gaugeLaplacianInfo dep θ Δ)]
    have hrt := Real.sqrt_le_sqrt hsq
    linarith
  exact ((ENNReal.ofReal_le_ofReal hlb).trans hlecam).trans (lintegral_mono hdom)

/-- **Master two-world gauge coupling weight on `PathSpace H R`:**
`w(p) = 1_{Feas(p, Δ)} * min 1 (gaugeRNAt dep (-Δ) (gaugeShiftM dep Δ p))⁻¹ ∈ [0, 1]`. -/
def gaugeCouplingWeight [Fintype H] [DecidableEq H] (dep : Deployment H R) (Δ : H → ℝ)
    (p : PathSpace H R) : ℝ≥0∞ :=
  {q : PathSpace H R | GaugeSplitFeasibleM q Δ}.indicator
    (fun q => min 1 (gaugeRNAt dep (-Δ) (gaugeShiftM dep Δ q))⁻¹) p

theorem measurable_gaugeCouplingWeight [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (Δ : H → ℝ) : Measurable (gaugeCouplingWeight dep Δ) :=
  (measurable_const.min (((measurable_gaugeRNAt dep (-Δ)).comp
    (measurable_gaugeShiftM dep Δ)).inv)).indicator (measurableSet_gaugeSplitFeasibleM Δ)

theorem gaugeCouplingWeight_le_one [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (Δ : H → ℝ) (p : PathSpace H R) : gaugeCouplingWeight dep Δ p ≤ 1 := by
  unfold gaugeCouplingWeight
  by_cases h : GaugeSplitFeasibleM p Δ
  · rw [Set.indicator_of_mem h]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem h]; exact zero_le

private theorem mul_min_one_inv_eq_min {r : ℝ≥0∞} (hr : r < ⊤) :
    r * min 1 r⁻¹ = min r 1 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases le_total r 1 with hle | hle
    · have hinv : 1 ≤ r⁻¹ := ENNReal.one_le_inv.mpr hle
      rw [min_eq_left hinv, mul_one, min_eq_left hle]
    · have hinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hle
      rw [min_eq_right hinv, ENNReal.mul_inv_cancel hr0 hr.ne, min_eq_right hle]

/-- **Master conditional two-world coupling inequality** on `condPathMeasure` for ANY static
hyperparameter draw `θ_s`, ANY shift `Δ`, and ANY measurable `F : PathSpace H R → ℝ≥0∞`:
`∫⁻ w * (F p + F (gaugeShiftM dep Δ p)) ≤ 2 * ∫⁻ F p`. -/
theorem lintegral_gaugeCoupling_add_le_condPath [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (Δ : H → ℝ) (θ_s : StaticHyperPaths H R)
    {F : PathSpace H R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_s q)
        * (F (assemblePaths θ_s q) + F (gaugeShiftM dep Δ (assemblePaths θ_s q)))
        ∂condPathMeasure
      ≤ 2 * ∫⁻ q, F (assemblePaths θ_s q) ∂condPathMeasure := by
  have hass : Measurable fun q : DynHyperPaths H R × DynPaths H R => assemblePaths θ_s q :=
    measurable_assemblePaths.comp (measurable_const.prodMk measurable_id)
  have h1 : ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_s q) * F (assemblePaths θ_s q)
        ∂condPathMeasure
      ≤ ∫⁻ q, F (assemblePaths θ_s q) ∂condPathMeasure :=
    lintegral_mono fun q => (mul_le_mul_left (gaugeCouplingWeight_le_one dep Δ _) _).trans_eq
      (one_mul _)
  have h2 : ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_s q)
          * F (gaugeShiftM dep Δ (assemblePaths θ_s q)) ∂condPathMeasure
      ≤ ∫⁻ q, F (assemblePaths θ_s q) ∂condPathMeasure := by
    let Ψ : PathSpace H R → ℝ≥0∞ := fun p => min 1 (gaugeRNAt dep (-Δ) p)⁻¹ * F p
    have hΨ_m : Measurable Ψ :=
      (measurable_const.min (measurable_gaugeRNAt dep (-Δ)).inv).mul hF
    have hrew : (fun q => gaugeCouplingWeight dep Δ (assemblePaths θ_s q)
          * F (gaugeShiftM dep Δ (assemblePaths θ_s q)))
        = fun q => {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
            (fun p => Ψ (gaugeShiftM dep Δ p)) (assemblePaths θ_s q) := by
      funext q
      unfold gaugeCouplingWeight
      by_cases hf : GaugeSplitFeasibleM (assemblePaths θ_s q) Δ
      · rw [Set.indicator_of_mem hf, Set.indicator_of_mem hf]
      · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hf, zero_mul]
    rw [hrew, lintegral_gaugeShiftM_condPath dep Δ θ_s hΨ_m]
    refine lintegral_mono fun q => ?_
    dsimp only [Ψ]
    rw [← mul_assoc, mul_min_one_inv_eq_min (gaugeRNAt_lt_top dep (-Δ) _)]
    exact (mul_le_mul_left (min_le_right _ _) _).trans_eq (one_mul _)
  have hsplit : (fun q => gaugeCouplingWeight dep Δ (assemblePaths θ_s q)
        * (F (assemblePaths θ_s q) + F (gaugeShiftM dep Δ (assemblePaths θ_s q))))
      = fun q => gaugeCouplingWeight dep Δ (assemblePaths θ_s q) * F (assemblePaths θ_s q)
        + gaugeCouplingWeight dep Δ (assemblePaths θ_s q)
          * F (gaugeShiftM dep Δ (assemblePaths θ_s q)) := funext fun _ => mul_add _ _ _
  have hm1 : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
      gaugeCouplingWeight dep Δ (assemblePaths θ_s q) * F (assemblePaths θ_s q) :=
    ((measurable_gaugeCouplingWeight dep Δ).comp hass).mul (hF.comp hass)
  rw [hsplit, lintegral_add_left hm1, two_mul]
  exact add_le_add h1 h2

/-- **Total mass lower bound for `gaugeCouplingWeight`** under `condPathMeasure`:
when `gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₀) Δ ≤ 1 / 8`,
`∫⁻ gaugeCouplingWeight ≥ splitCutoffMean * (1 - √(2 * gaugeLaplacianInfo))`. -/
theorem lintegral_gaugeCouplingWeight_ge_condPath [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (Δ : H → ℝ) (θ_s : StaticHyperPaths H R)
    (θ_d₀ : DynHyperPaths H R)
    (hI : gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₀) Δ ≤ 1 / 8) :
    ENNReal.ofReal (splitCutoffMean (assembleHyper θ_s θ_d₀)
        * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₀) Δ)))
      ≤ ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_s q) ∂condPathMeasure := by
  let Ψ : PathSpace H R → ℝ≥0∞ := fun p => min 1 (gaugeRNAt dep (-Δ) p)⁻¹
  have hΨ_m : Measurable Ψ := measurable_const.min (measurable_gaugeRNAt dep (-Δ)).inv
  have hrew : (fun q => gaugeCouplingWeight dep Δ (assemblePaths θ_s q))
      = fun q => {p : PathSpace H R | GaugeSplitFeasibleM p Δ}.indicator
          (fun p => Ψ (gaugeShiftM dep Δ p)) (assemblePaths θ_s q) := rfl
  rw [hrew, lintegral_gaugeShiftM_condPath dep Δ θ_s hΨ_m]
  have hpt : (fun q => gaugeRNAt dep (-Δ) (assemblePaths θ_s q) * Ψ (assemblePaths θ_s q))
      = fun q => min (gaugeRNAt dep (-Δ) (assemblePaths θ_s q)) 1 :=
    funext fun q => mul_min_one_inv_eq_min (gaugeRNAt_lt_top dep (-Δ) _)
  rw [hpt]
  have hm : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
      min (gaugeRNAt dep (-Δ) (assemblePaths θ_s q)) 1 :=
    ((measurable_gaugeRNAt dep (-Δ)).comp
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))).min measurable_const
  rw [condPathMeasure, lintegral_prod _ hm.aemeasurable]
  have hconst : ENNReal.ofReal (splitCutoffMean (assembleHyper θ_s θ_d₀)
        * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₀) Δ)))
      = ∫⁻ _ : DynHyperPaths H R, ENNReal.ofReal (splitCutoffMean (assembleHyper θ_s θ_d₀)
          * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep (assembleHyper θ_s θ_d₀) Δ)))
          ∂dynHyperPathMeasure := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hconst]
  refine lintegral_mono fun θ_d => ?_
  have hI' : gaugeLaplacianInfo dep (assembleHyper θ_s θ_d) Δ ≤ 1 / 8 := by
    rwa [gaugeLaplacianInfo_static dep θ_s θ_d θ_d₀ Δ]
  have h1 := lintegral_min_gaugeRNAt_one_ge_dyn dep (assembleHyper θ_s θ_d) Δ hI'
  rwa [splitCutoffMean_static θ_s θ_d θ_d₀, gaugeLaplacianInfo_static dep θ_s θ_d θ_d₀ Δ] at h1

/-! ### Part 6.3: Per-sample Graph-Laplacian Bayes asymmetry lower bounds -/

/-- Default dynamic hyperparameter filler used to evaluate static hyperparameter functions from
`θ_s : StaticHyperPaths H R`. -/
def defaultDynHyperPaths : DynHyperPaths H R := fun ⟨c, _⟩ =>
  match c with
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _
  | .chModGP => fun _ => 0
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _ | .hostNicScaleG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _
  | .devQuantStepG _ | .devReportTimeG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconPerG _ _
  | .linkBeaconAmpParam _ _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG => 0

/-- Embed `θ_s : StaticHyperPaths H R` into `HyperPaths H R` using `defaultDynHyperPaths`. -/
def staticToHyper (θ_s : StaticHyperPaths H R) : HyperPaths H R :=
  assembleHyper θ_s defaultDynHyperPaths

/-- **Per-sample Graph-Laplacian Bayes asymmetry floor** at static hyperparameters `θ` for weights
`c` and host-shift direction `u : H → ℝ`:
`splitCutoffMean θ * shiftCost c (u ∘ dep.host) / (64 * gaugeLaplacianInfo dep θ u)`. -/
def gaugeAsymSampleFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ) : ℝ :=
  if gaugeLaplacianInfo dep θ u = 0 then 0
  else splitCutoffMean θ * shiftCost c (fun r => u (dep.host r))
    / (64 * gaugeLaplacianInfo dep θ u)

theorem gaugeAsymSampleFloor_nonneg [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ) :
    0 ≤ gaugeAsymSampleFloor dep θ c u := by
  unfold gaugeAsymSampleFloor
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (splitCutoffMean_pos θ).le (shiftCost_nonneg c _))
      (mul_nonneg (by norm_num) (gaugeLaplacianInfo_nonneg dep θ u))

theorem gaugeAsymSampleFloor_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ)
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < gaugeAsymSampleFloor dep θ c u := by
  have hI := gaugeLaplacianInfo_pos_of_shiftCost_pos dep θ hpos
  unfold gaugeAsymSampleFloor
  rw [ite_eq_right hI.ne']
  exact div_pos (mul_pos (splitCutoffMean_pos θ) hpos) (by positivity)

theorem gaugeAsymSampleFloor_static [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ_s : StaticHyperPaths H R) (θ_d₁ θ_d₂ : DynHyperPaths H R) (c : Weights) (u : H → ℝ) :
    gaugeAsymSampleFloor dep (assembleHyper θ_s θ_d₁) c u
      = gaugeAsymSampleFloor dep (assembleHyper θ_s θ_d₂) c u := by
  unfold gaugeAsymSampleFloor
  rw [splitCutoffMean_static θ_s θ_d₁ θ_d₂, gaugeLaplacianInfo_static dep θ_s θ_d₁ θ_d₂ u]

theorem measurable_splitCutoffMean [Fintype H] [DecidableEq H] :
    Measurable fun _θ : HyperPaths H R => splitCutoffMean (H := H) (R := R) _θ :=
  measurable_const

theorem measurable_gaugeLaplacianInfo [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (u : H → ℝ) : Measurable fun θ : HyperPaths H R => gaugeLaplacianInfo dep θ u := by
  unfold gaugeLaplacianInfo
  refine ((Finset.measurable_sum _ fun z _ => ?_).add
    (Finset.measurable_sum _ fun h _ => ?_)).add measurable_const
  · exact (measurable_const.div ((measurable_edgeSpread z).pow_const 2)).mul
      ((measurable_edgeShift u z).pow_const 2)
  · exact (measurable_const.div
      (measurable_const.mul ((measurable_hostOffsetScale h).pow_const 2))).mul measurable_const

theorem measurable_gaugeAsymSampleFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : H → ℝ) :
    Measurable fun θ : HyperPaths H R => gaugeAsymSampleFloor dep θ c u := by
  unfold gaugeAsymSampleFloor
  refine Measurable.ite ((measurableSet_singleton 0).preimage
      (measurable_gaugeLaplacianInfo dep u)) measurable_const ?_
  exact ((measurable_splitCutoffMean.mul measurable_const).div
    (measurable_const.mul (measurable_gaugeLaplacianInfo dep u)))

theorem shiftCost_smul (c : Weights) (a : ℝ) (x : Fin R → ℝ) :
    shiftCost c (fun r => a * x r) = a ^ 2 * shiftCost c x := by
  unfold shiftCost varFin meanFin
  have hmean : (∑ r : Fin R, a * x r) / (R : ℝ) = a * ((∑ r : Fin R, x r) / (R : ℝ)) := by
    rw [← Finset.mul_sum, mul_div_assoc]
  have h1 : ∑ r : Fin R, (a * x r - (∑ r' : Fin R, a * x r') / (R : ℝ)) ^ 2
      = a ^ 2 * ∑ r : Fin R, (x r - (∑ r' : Fin R, x r') / (R : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hmean]; ring
  have h2 : ∑ r : Fin R, (a * x r) ^ 2 = a ^ 2 * ∑ r : Fin R, (x r) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2]; ring

/-- **Conditional per-sample Graph-Laplacian Bayes asymmetry lower bound on `UnifiedWorld`:**
for ANY finite deployment `dep : Deployment H R` (`0 < R`), ANY static hyperparameter draw
`θ_s : StaticHyperSpace H R`, ANY host-shift direction `u : H → ℝ`, and ANY measurable
gauge-covariant latency/target functionals `(ℓ, t)` on `PathSpace H R` (i.e.
`ℓ (gaugeShift dep Δ p) r = ℓ p r + Δ (dep.host r)` and `t (gaugeShift dep Δ p) = t p` whenever
`GaugeSplitFeasible` and `GaugeIntCounts`), the conditional expected per-frame cost under
`condMeasure` is at least `gaugeAsymSampleFloor dep (staticToHyper (extractStaticHyper θ_s)) c u`.
-/
theorem cond_perSample_gaugeAsym_lower [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (hR : 0 < R) (c : Weights) (u : H → ℝ)
    (θ_s : StaticHyperSpace H R)
    (ℓ : PathSpace H R → Fin R → ℝ) (t : PathSpace H R → ℝ)
    (hℓm : ∀ r, Measurable fun p => ℓ p r) (htm : Measurable t)
    (hcov : ∀ (Δ : H → ℝ) (p : PathSpace H R),
      PathsRegular p.1 p.2 → PathsRightCont p.1 p.2 →
      GaugeSplitFeasible p.1 p.2 Δ → GaugeIntCounts p.1 p.2 Δ →
      (∀ r, ℓ (gaugeShift dep Δ p) r = ℓ p r + Δ (dep.host r))
        ∧ t (gaugeShift dep Δ p) = t p) :
    ENNReal.ofReal (gaugeAsymSampleFloor dep (staticToHyper (extractStaticHyper θ_s)) c u)
      ≤ ∫⁻ q, ENNReal.ofReal (frameCost c (ℓ (extractPaths (assembleRaw θ_s q)))
          (t (extractPaths (assembleRaw θ_s q)))) ∂condMeasure := by
  let θ_sp : StaticHyperPaths H R := extractStaticHyper θ_s
  let θ₀ : HyperPaths H R := staticToHyper θ_sp
  by_cases hI0 : gaugeLaplacianInfo dep θ₀ u = 0
  · simp [gaugeAsymSampleFloor, θ₀, θ_sp, hI0]
  have hIpos : 0 < gaugeLaplacianInfo dep θ₀ u :=
    lt_of_le_of_ne (gaugeLaplacianInfo_nonneg dep θ₀ u) (Ne.symm hI0)
  let ε : ℝ := 1 / (2 * Real.sqrt (2 * gaugeLaplacianInfo dep θ₀ u))
  have hεpos : 0 < ε := by positivity
  let Δ : H → ℝ := fun h => ε * u h
  have hε2 : ε ^ 2 = 1 / (8 * gaugeLaplacianInfo dep θ₀ u) := by
    dsimp only [ε]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hIΔ : gaugeLaplacianInfo dep θ₀ Δ = 1 / 8 := by
    dsimp only [Δ]
    rw [gaugeLaplacianInfo_smul, hε2]
    field_simp [hIpos.ne']
  let F : PathSpace H R → ℝ≥0∞ := fun p => ENNReal.ofReal (frameCost c (ℓ p) (t p))
  have hFm : Measurable F := by
    unfold F frameCost varFin meanFin
    have hmean : Measurable fun p : PathSpace H R => (∑ r : Fin R, ℓ p r) / (R : ℝ) :=
      (Finset.measurable_sum _ fun r _ => hℓm r).div_const _
    have hvar : Measurable fun p : PathSpace H R =>
        (∑ r : Fin R, (ℓ p r - (∑ r' : Fin R, ℓ p r') / (R : ℝ)) ^ 2) / (R : ℝ) :=
      (Finset.measurable_sum _ fun r _ => ((hℓm r).sub hmean).pow_const 2).div_const _
    exact ((measurable_const.mul hvar).add
      (measurable_const.mul ((hmean.sub htm).pow_const 2))).ennreal_ofReal
  have hmp_cond : MeasurePreserving (extractCond (H := H) (R := R)) condMeasure condPathMeasure :=
    ⟨measurable_extractCond, map_extractCond_eq⟩
  have hF_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R => F (assemblePaths θ_sp q) :=
    hFm.comp (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  have hW_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
      gaugeCouplingWeight dep Δ (assemblePaths θ_sp q)
        * (F (assemblePaths θ_sp q) + F (gaugeShiftM dep Δ (assemblePaths θ_sp q))) :=
    ((measurable_gaugeCouplingWeight dep Δ).comp
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))).mul
        (hF_cond.add (hFm.comp ((measurable_gaugeShiftM dep Δ).comp
          (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id)))))
  have hpull_F : ∫⁻ q, F (assemblePaths θ_sp q) ∂condPathMeasure
      = ∫⁻ q, F (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
    rw [← hmp_cond.map_eq, lintegral_map hF_cond measurable_extractCond]
    refine lintegral_congr fun q => ?_
    rw [extractPaths_assembleRaw θ_s q]
  have hpull_W : ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_sp q)
          * (F (assemblePaths θ_sp q) + F (gaugeShiftM dep Δ (assemblePaths θ_sp q)))
        ∂condPathMeasure
      = ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
          * (F (extractPaths (assembleRaw θ_s q))
            + F (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q)))) ∂condMeasure := by
    rw [← hmp_cond.map_eq, lintegral_map hW_cond measurable_extractCond]
    refine lintegral_congr fun q => ?_
    rw [extractPaths_assembleRaw θ_s q]
  have hstep1 : ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
          * (F (extractPaths (assembleRaw θ_s q))
            + F (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q)))) ∂condMeasure
      ≤ 2 * ∫⁻ q, F (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
    rw [← hpull_W, ← hpull_F]
    exact lintegral_gaugeCoupling_add_le_condPath dep Δ θ_sp hFm
  -- Pathwise lower bound `F p + F (G_Δ p) ≥ 2 * shiftCost c (Δ / 2)` on `Feas ∧ IntCounts`.
  let B : ℝ := shiftCost c (fun r => u (dep.host r)) / (16 * gaugeLaplacianInfo dep θ₀ u)
  have hB0 : 0 ≤ B := div_nonneg (shiftCost_nonneg c _) (by positivity)
  have hae_int := ae_gaugeIntCounts_cond Δ θ_s
  have hstep2 : (∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure)
        * ENNReal.ofReal B
      ≤ ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
          * (F (extractPaths (assembleRaw θ_s q))
            + F (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q)))) ∂condMeasure := by
    have hwm_raw : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) :=
      (measurable_gaugeCouplingWeight dep Δ).comp
        (measurable_extractPaths.comp (measurable_assembleRaw.comp
          (measurable_const.prodMk measurable_id)))
    rw [← lintegral_mul_const _ hwm_raw]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_int] with q hint
    set p : PathSpace H R := extractPaths (assembleRaw θ_s q)
    by_cases hfeas : GaugeSplitFeasibleM p Δ
    · have hreg : PathsRegular p.1 p.2 := extractRegular _ _
      have hrc : PathsRightCont p.1 p.2 := extractRightCont _ _
      have hfeas' : GaugeSplitFeasible p.1 p.2 Δ := (gaugeSplitFeasibleM_iff p Δ).mp hfeas
      have hsh : gaugeShiftM dep Δ p = gaugeShift dep Δ p :=
        gaugeShiftM_eq_gaugeShift dep Δ hreg hrc
      obtain ⟨hℓs, hts⟩ := hcov Δ p hreg hrc hfeas' hint
      have h2sc := two_mul_shiftCost_le c hR
        (fun r => ℓ p r + Δ (dep.host r) / 2) (fun r => Δ (dep.host r) / 2) (t p)
      have hadd : (fun r => ℓ p r + Δ (dep.host r) / 2 + Δ (dep.host r) / 2)
          = ℓ (gaugeShift dep Δ p) := funext fun r => by rw [hℓs r]; ring
      have hsub : (fun r => ℓ p r + Δ (dep.host r) / 2 - Δ (dep.host r) / 2)
          = ℓ p := funext fun r => by ring
      rw [hadd, hsub] at h2sc
      have hsc_scale : 2 * shiftCost c (fun r => Δ (dep.host r) / 2) = B := by
        have hhalf : (fun r : Fin R => Δ (dep.host r) / 2) = fun r => (ε / 2) * u (dep.host r) :=
          funext fun r => by dsimp only [Δ]; ring
        have hε4 : 2 * (ε / 2) ^ 2 = 1 / (16 * gaugeLaplacianInfo dep θ₀ u) := by
          rw [div_pow, hε2]; field_simp [hIpos.ne']; ring
        rw [hhalf, shiftCost_smul, ← mul_assoc, hε4]
        dsimp only [B]; ring
      have hFsum : ENNReal.ofReal B ≤ F p + F (gaugeShiftM dep Δ p) := by
        dsimp only [F]
        rw [hsh, hts, ← ENNReal.ofReal_add (frameCost_nonneg c _ _) (frameCost_nonneg c _ _)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact mul_le_mul_right hFsum _
    · have hw0 : gaugeCouplingWeight dep Δ p = 0 := Set.indicator_of_notMem hfeas _
      rw [hw0, zero_mul, zero_mul]
  have hw_pull : ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure
      = ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_sp q) ∂condPathMeasure := by
    have hwm_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
        gaugeCouplingWeight dep Δ (assemblePaths θ_sp q) :=
      (measurable_gaugeCouplingWeight dep Δ).comp
        (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
    rw [← hmp_cond.map_eq, lintegral_map hwm_cond measurable_extractCond]
    refine lintegral_congr fun q => ?_
    rw [extractPaths_assembleRaw θ_s q]
  have hw_lb : ENNReal.ofReal (splitCutoffMean θ₀ / 2)
      ≤ ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
    rw [hw_pull]
    have h1 := lintegral_gaugeCouplingWeight_ge_condPath dep Δ θ_sp defaultDynHyperPaths
      (le_of_eq hIΔ)
    have hsqrt : Real.sqrt (2 * gaugeLaplacianInfo dep θ₀ Δ) = 1 / 2 := by
      rw [hIΔ, show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine (le_of_eq ?_).trans h1
    change ENNReal.ofReal (splitCutoffMean θ₀ / 2)
      = ENNReal.ofReal (splitCutoffMean θ₀ * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep θ₀ Δ)))
    rw [hsqrt]; congr 1; ring
  have h2le : ENNReal.ofReal 2 * ENNReal.ofReal (gaugeAsymSampleFloor dep θ₀ c u)
      ≤ 2 * ∫⁻ q, F (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
    have heq2 : ENNReal.ofReal 2 * ENNReal.ofReal (gaugeAsymSampleFloor dep θ₀ c u)
        = ENNReal.ofReal (splitCutoffMean θ₀ / 2) * ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (div_nonneg (splitCutoffMean_pos θ₀).le (by norm_num))]
      congr 1
      unfold gaugeAsymSampleFloor B
      rw [ite_eq_right hI0]
      ring
    rw [heq2]
    exact (mul_le_mul_left hw_lb _).trans (hstep2.trans hstep1)
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq] at h2le
  exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    ENNReal.ofReal_ne_top h2le

/-- **Integrated per-sample Graph-Laplacian Bayes asymmetry lower bound on `UnifiedWorld`:**
integrating `cond_perSample_gaugeAsym_lower` over `staticHyperMeasure` yields an explicit
Graph-Laplacian lower bound under `unifiedMeasure` — strictly positive whenever
`0 < shiftCost c (u ∘ dep.host)`. -/
theorem unified_perSample_gaugeAsym_lower [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (hR : 0 < R) (c : Weights) (u : H → ℝ)
    (ℓ : PathSpace H R → Fin R → ℝ) (t : PathSpace H R → ℝ)
    (hℓm : ∀ r, Measurable fun p => ℓ p r) (htm : Measurable t)
    (hcov : ∀ (Δ : H → ℝ) (p : PathSpace H R),
      PathsRegular p.1 p.2 → PathsRightCont p.1 p.2 →
      GaugeSplitFeasible p.1 p.2 Δ → GaugeIntCounts p.1 p.2 Δ →
      (∀ r, ℓ (gaugeShift dep Δ p) r = ℓ p r + Δ (dep.host r))
        ∧ t (gaugeShift dep Δ p) = t p) :
    ∫⁻ θ_s, ENNReal.ofReal (gaugeAsymSampleFloor dep (staticToHyper (extractStaticHyper θ_s)) c u)
        ∂staticHyperMeasure
      ≤ ∫⁻ p, ENNReal.ofReal (frameCost c (ℓ (extractPaths p)) (t (extractPaths p)))
          ∂unifiedMeasure := by
  let F : PathSpace H R → ℝ≥0∞ := fun p => ENNReal.ofReal (frameCost c (ℓ p) (t p))
  have hFm : Measurable F := by
    unfold F frameCost varFin meanFin
    have hmean : Measurable fun p : PathSpace H R => (∑ r : Fin R, ℓ p r) / (R : ℝ) :=
      (Finset.measurable_sum _ fun r _ => hℓm r).div_const _
    have hvar : Measurable fun p : PathSpace H R =>
        (∑ r : Fin R, (ℓ p r - (∑ r' : Fin R, ℓ p r') / (R : ℝ)) ^ 2) / (R : ℝ) :=
      (Finset.measurable_sum _ fun r _ => ((hℓm r).sub hmean).pow_const 2).div_const _
    exact ((measurable_const.mul hvar).add
      (measurable_const.mul ((hmean.sub htm).pow_const 2))).ennreal_ofReal
  have hF_raw : Measurable fun p : UnifiedSpace H R => F (extractPaths p) :=
    hFm.comp measurable_extractPaths
  have hF_ass : Measurable fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
      F (extractPaths (assembleRaw a.1 a.2)) := hF_raw.comp measurable_assembleRaw
  rw [← map_assembleRaw_eq, lintegral_map hF_raw measurable_assembleRaw,
    lintegral_prod _ hF_ass.aemeasurable]
  exact lintegral_mono fun θ_s => cond_perSample_gaugeAsym_lower dep hR c u θ_s ℓ t hℓm htm hcov

theorem unified_perSample_gaugeAsym_floor_pos [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (c : Weights) (u : H → ℝ)
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < ∫⁻ θ_s, ENNReal.ofReal
      (gaugeAsymSampleFloor dep (staticToHyper (extractStaticHyper θ_s)) c u)
        ∂staticHyperMeasure := by
  have hm : Measurable fun θ_s : StaticHyperSpace H R =>
      ENNReal.ofReal (gaugeAsymSampleFloor dep (staticToHyper (extractStaticHyper θ_s)) c u) :=
    ((measurable_gaugeAsymSampleFloor dep c u).comp
      ((measurable_assembleHyper.comp (measurable_id.prodMk measurable_const)).comp
        measurable_extractStaticHyper)).ennreal_ofReal
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have hae := (lintegral_eq_zero_iff hm).mp h0
  have hne : ∀ᵐ θ_s : StaticHyperSpace H R ∂staticHyperMeasure, False :=
    hae.mono fun θ_s hθ => (ENNReal.ofReal_pos.mpr
      (gaugeAsymSampleFloor_pos dep _ c u hpos)).ne' hθ
  have huniv : staticHyperMeasure (Set.univ : Set (StaticHyperSpace H R)) = 0 := by
    rw [ae_iff] at hne
    simp at hne
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-! ### Part 6.4: Long-run (`leastExpectedCost`) Graph-Laplacian Bayes asymmetry lower bounds -/

private theorem devTimeOf_zero {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (t₀ : Time) :
    PathSample.devTimeOf θ ω dep x t₀ 0 = t₀ := by
  unfold PathSample.devTimeOf
  rw [add_zero]
  exact clockAdvanceTime_clockAdvance (PathSample.continuous_devLogRateAt θ ω hreg dep x) t₀

private theorem devTimeOf_sub_bounds {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (t₀ : Time)
    {a b : ℝ} (hab : a ≤ b) :
    Real.exp (-maxClockLogRate) * (b - a)
        ≤ PathSample.devTimeOf θ ω dep x t₀ b - PathSample.devTimeOf θ ω dep x t₀ a
      ∧ PathSample.devTimeOf θ ω dep x t₀ b - PathSample.devTimeOf θ ω dep x t₀ a
        ≤ Real.exp maxClockLogRate * (b - a) := by
  set g := PathSample.devLogRateAt θ ω dep x
  have hg : Continuous g := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hb : ∀ t, |g t| ≤ maxClockLogRate := PathSample.abs_devLogRateAt_le θ ω dep x
  have hsurj : Function.Surjective (clockAdvance g) :=
    clockAdvance_surjective hg (clockAdvance_tendsto_atTop_of_bdd hg hb)
      (clockAdvance_tendsto_atBot_of_bdd hg hb)
  set t₁ := PathSample.devTimeOf θ ω dep x t₀ a
  set t₂ := PathSample.devTimeOf θ ω dep x t₀ b
  have ht12 : t₁ ≤ t₂ :=
    (clockAdvanceTime_strictMono hg hsurj).monotone (add_le_add le_rfl hab)
  have hdiff : clockAdvance g t₂ - clockAdvance g t₁ = b - a := by
    dsimp only [t₁, t₂, PathSample.devTimeOf]
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
    ring
  obtain ⟨hlo, hhi⟩ := clockAdvance_sub_bounds hg hb ht12
  rw [hdiff] at hlo hhi
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-maxClockLogRate)).le
    have hinv : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [show Real.exp (-maxClockLogRate) * (Real.exp maxClockLogRate * (t₂ - t₁)) = t₂ - t₁
      by rw [← mul_assoc, hinv, one_mul]]
  · have h1 := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
    have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show Real.exp maxClockLogRate * (Real.exp (-maxClockLogRate) * (t₂ - t₁)) = t₂ - t₁
      by rw [← mul_assoc, hinv, one_mul]]

private theorem captureAt_bounds {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (n : ℕ) :
    (n : ℝ) / (dep.rate * Real.exp maxClockLogRate) ≤ PathSample.captureAt θ ω dep n
      ∧ PathSample.captureAt θ ω dep n
        ≤ (n : ℝ) / (dep.rate * Real.exp (-maxClockLogRate)) := by
  have h0 := devTimeOf_zero hreg dep none 0
  obtain ⟨hlo, hhi⟩ := devTimeOf_sub_bounds hreg dep none 0
    (div_nonneg (Nat.cast_nonneg n) dep.rate_pos.le)
  rw [h0, sub_zero, sub_zero] at hlo hhi
  have h1 : Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate)
      = (n : ℝ) / (dep.rate * Real.exp maxClockLogRate) := by
    rw [Real.exp_neg]; field_simp [dep.rate_pos.ne', (Real.exp_pos maxClockLogRate).ne']
  have h2 : Real.exp maxClockLogRate * ((n : ℝ) / dep.rate)
      = (n : ℝ) / (dep.rate * Real.exp (-maxClockLogRate)) := by
    rw [Real.exp_neg]; field_simp [dep.rate_pos.ne', (Real.exp_pos maxClockLogRate).ne']
  unfold PathSample.captureAt
  exact ⟨by linarith, by linarith⟩

private theorem captureAt_step_ge {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (n : ℕ) :
    1 / (dep.rate * Real.exp maxClockLogRate)
      ≤ PathSample.captureAt θ ω dep (n + 1) - PathSample.captureAt θ ω dep n := by
  have hab : (n : ℝ) / dep.rate ≤ ((n + 1 : ℕ) : ℝ) / dep.rate := by
    refine div_le_div_of_nonneg_right ?_ dep.rate_pos.le
    exact_mod_cast Nat.le_succ n
  have hlo := (devTimeOf_sub_bounds hreg dep none 0 hab).1
  have hsub : ((n + 1 : ℕ) : ℝ) / dep.rate - (n : ℝ) / dep.rate = 1 / dep.rate := by
    push_cast; field_simp [dep.rate_pos.ne']; ring
  rw [hsub] at hlo
  have h1 : Real.exp (-maxClockLogRate) * (1 / dep.rate)
      = 1 / (dep.rate * Real.exp maxClockLogRate) := by
    rw [Real.exp_neg]; field_simp [dep.rate_pos.ne', (Real.exp_pos maxClockLogRate).ne']
  unfold PathSample.captureAt
  linarith

private theorem outAt_bounds {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R) (k : ℕ) :
    PathSample.devStartTime ω (dep.device r)
        + (k : ℝ) / (dep.rate * Real.exp maxClockLogRate)
        ≤ PathSample.outAt θ ω dep r k
      ∧ PathSample.outAt θ ω dep r k
        ≤ PathSample.devStartTime ω (dep.device r)
          + (k : ℝ) / (dep.rate * Real.exp (-maxClockLogRate)) := by
  have h0 := devTimeOf_zero hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r))
  obtain ⟨hlo, hhi⟩ := devTimeOf_sub_bounds hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r))
    (div_nonneg (Nat.cast_nonneg k) dep.rate_pos.le)
  rw [h0, sub_zero] at hlo hhi
  have h1 : Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate)
      = (k : ℝ) / (dep.rate * Real.exp maxClockLogRate) := by
    rw [Real.exp_neg]; field_simp [dep.rate_pos.ne', (Real.exp_pos maxClockLogRate).ne']
  have h2 : Real.exp maxClockLogRate * ((k : ℝ) / dep.rate)
      = (k : ℝ) / (dep.rate * Real.exp (-maxClockLogRate)) := by
    rw [Real.exp_neg]; field_simp [dep.rate_pos.ne', (Real.exp_pos maxClockLogRate).ne']
  unfold PathSample.outAt
  exact ⟨by linarith, by linarith⟩

private theorem captureAt_unbounded {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (T : Time) :
    ∃ n : ℕ, T ≤ PathSample.captureAt θ ω dep n := by
  have hρ : 0 < dep.rate * Real.exp maxClockLogRate :=
    mul_pos dep.rate_pos (Real.exp_pos _)
  obtain ⟨n, hn⟩ := exists_nat_ge (T * (dep.rate * Real.exp maxClockLogRate))
  refine ⟨n, ?_⟩
  have h1 : T ≤ (n : ℝ) / (dep.rate * Real.exp maxClockLogRate) := (le_div_iff₀ hρ).mpr hn
  exact h1.trans (captureAt_bounds hreg dep n).1

private theorem outAt_unbounded {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R) (T : Time) :
    ∃ k : ℕ, T ≤ PathSample.outAt θ ω dep r k := by
  have hρ : 0 < dep.rate * Real.exp maxClockLogRate :=
    mul_pos dep.rate_pos (Real.exp_pos _)
  obtain ⟨k, hk⟩ := exists_nat_ge
    ((T - PathSample.devStartTime ω (dep.device r)) * (dep.rate * Real.exp maxClockLogRate))
  refine ⟨k, ?_⟩
  have h1 : T - PathSample.devStartTime ω (dep.device r)
      ≤ (k : ℝ) / (dep.rate * Real.exp maxClockLogRate) := (le_div_iff₀ hρ).mpr hk
  linarith [(outAt_bounds hreg dep r k).1]

private theorem asked_unbounded [DecidableEq H] {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R) (T : Time) :
    ∃ b : ℕ, T < ((PathSample.buildWorld θ ω hreg dep).speaker r).asked b := by
  have hblk : (0 : ℝ) < (dep.devBlockSize (some (dep.device r)) : ℝ) := by
    exact_mod_cast dep.devBlockSize_pos (some (dep.device r))
  have hstep : 0 < (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate :=
    div_pos hblk dep.rate_pos
  have hexp : 0 < Real.exp (-maxClockLogRate) := Real.exp_pos _
  let M : ℝ := max (dep.speakerLead r)
    ((T - PathSample.devStartTime ω (dep.device r) + 1) / Real.exp (-maxClockLogRate)
      + dep.speakerLead r)
  obtain ⟨b, hb⟩ := exists_nat_ge (M / ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
  refine ⟨b, ?_⟩
  have hbM : M ≤ ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate := by
    have h1 : M ≤ (b : ℝ) * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) :=
      (div_le_iff₀ hstep).mp hb
    rw [Nat.cast_mul, mul_div_assoc]
    exact h1
  set a : ℝ := ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate
    - dep.speakerLead r
  have ha0 : 0 ≤ a := by
    have h1 : dep.speakerLead r ≤ M := le_max_left _ _
    dsimp only [a]; linarith
  have hreq : T < PathSample.requestAt θ ω dep r b := by
    have h0 := devTimeOf_zero hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r))
    have hlo := (devTimeOf_sub_bounds hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) ha0).1
    rw [h0, sub_zero] at hlo
    have h2 : (T - PathSample.devStartTime ω (dep.device r) + 1) / Real.exp (-maxClockLogRate)
        ≤ a := by
      have h3 : (T - PathSample.devStartTime ω (dep.device r) + 1) / Real.exp (-maxClockLogRate)
          + dep.speakerLead r ≤ M := le_max_right _ _
      dsimp only [a]; linarith
    have h3 : T - PathSample.devStartTime ω (dep.device r) + 1
        ≤ Real.exp (-maxClockLogRate) * a := by
      have h4 := (div_le_iff₀ hexp).mp h2
      linarith
    change T < PathSample.devTimeOf θ ω dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) a
    linarith
  have hpre : PathSample.requestAt θ ω dep r b ≤ PathSample.speakerPrePause θ ω dep r b := by
    unfold PathSample.speakerPrePause
    exact (le_add_of_nonneg_right
      (PathSample.devCbJitter_nonneg θ ω dep (some (dep.device r)) b
        (PathSample.requestAt θ ω dep r b))).trans
      (le_fifoMax (fun b' =>
        let req := PathSample.requestAt θ ω dep r b'
        req + PathSample.devCbJitter θ ω dep (some (dep.device r)) b' req) b)
  have hhand : PathSample.speakerPrePause θ ω dep r b
      ≤ ((PathSample.buildWorld θ ω hreg dep).speaker r).asked b :=
    le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
  linarith

theorem speakerShiftCost_smul (c : Weights) (a : ℝ) (x : Fin R → ℝ) (r : Fin R) :
    speakerShiftCost c (fun r' => a * x r') r = a ^ 2 * speakerShiftCost c x r := by
  unfold speakerShiftCost
  have h1 : ∑ r' : Fin R, (a * x r - a * x r') ^ 2
      = a ^ 2 * ∑ r' : Fin R, (x r - x r') ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r' _ => by ring
  rw [h1]; ring

theorem shiftCost_le_avg_speakerShiftCost (c : Weights) (hR : 0 < R) (x : Fin R → ℝ) :
    shiftCost c x ≤ (∑ r : Fin R, speakerShiftCost c x r) / (R : ℝ) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hpair : ∑ r : Fin R, ∑ r' : Fin R, (x r - x r') ^ 2
      = 2 * (R : ℝ) ^ 2 * varFin x := by
    set μ := meanFin x
    have hzero : ∑ r : Fin R, (x r - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [μ, meanFin]
      field_simp [hRpos.ne']; ring
    have hexp : ∑ r : Fin R, ∑ r' : Fin R, (x r - x r') ^ 2
        = ∑ r : Fin R, ∑ r' : Fin R,
            ((x r - μ) ^ 2 + (x r' - μ) ^ 2 - 2 * (x r - μ) * (x r' - μ)) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
    rw [hexp]
    have hsplit : ∀ r : Fin R,
        ∑ r' : Fin R, ((x r - μ) ^ 2 + (x r' - μ) ^ 2 - 2 * (x r - μ) * (x r' - μ))
          = (R : ℝ) * (x r - μ) ^ 2 + ∑ r' : Fin R, (x r' - μ) ^ 2 := fun r => by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [μ]
    unfold varFin
    field_simp [hRpos.ne']; ring
  have hsum : (∑ r : Fin R, speakerShiftCost c x r) / (R : ℝ)
      = (c.tracking : ℝ) * ((∑ r : Fin R, x r ^ 2) / (R : ℝ))
        + 2 * (c.sync : ℝ) * varFin x := by
    unfold speakerShiftCost
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hpair]
    field_simp [hRpos.ne']
  rw [hsum]
  unfold shiftCost
  have hvar0 : 0 ≤ varFin x :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hRpos.le
  have hcs0 : 0 ≤ (c.sync : ℝ) := c.sync.coe_nonneg
  nlinarith

private theorem min_add_ge_of_le_add {M a b d : ℝ≥0∞} (hdM : d ≤ M) (hd : d ≤ a + b) :
    d ≤ min M a + min M b := by
  rcases le_total M a with ha | ha
  · rw [min_eq_left ha]; exact hdM.trans le_self_add
  · rcases le_total M b with hb | hb
    · rw [min_eq_left hb]; exact hdM.trans le_add_self
    · rw [min_eq_right ha, min_eq_right hb]; exact hd

private theorem const_mul_liminf_le (c : ℝ≥0∞) (v : ℕ → ℝ≥0∞) :
    c * liminf v atTop ≤ liminf (fun n => c * v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun n => le_iInf fun k => le_iInf fun hk => ?_
  exact mul_le_mul_right (iInf₂_le k hk) c

private theorem liminf_two_mul_le (u : ℕ → ℝ≥0∞) :
    liminf (fun n => 2 * u n) atTop ≤ 2 * liminf u atTop := by
  have h1 := const_mul_liminf_le (2 : ℝ≥0∞)⁻¹ (fun n => 2 * u n)
  have hrew : (fun n => (2 : ℝ≥0∞)⁻¹ * (2 * u n)) = u := funext fun n => by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [hrew] at h1
  have h2 := mul_le_mul_right h1 (2 : ℝ≥0∞)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at h2

private theorem accruedFrames_mono_time (w : World H R) (f : ℕ → ℝ≥0∞) {T₁ T₂ : Time}
    (hT : T₁ ≤ T₂) : w.accruedFrames f T₁ ≤ w.accruedFrames f T₂ := by
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hT) h2
  · exact zero_le
  · exact le_rfl

private theorem liminf_accrued_ge_of_eventually_none_rates (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) (hR : 0 < R) {ρ_lo : ℝ} (hρ : 0 < ρ_lo)
    (o : Fin R → ℝ)
    (hout_ub : ∀ r k, (w.speaker r).out k ≤ o r + (k : ℝ) / ρ_lo)
    (hout_unb : ∀ r (T : Time), ∃ k, T ≤ (w.speaker r).out k)
    (hnone : ∀ r, ∃ K₀, ∀ k, K₀ ≤ k → plays r k = none) :
    ENNReal.ofReal ((c.missed : ℝ) * ρ_lo)
      ≤ liminf (fun n : ℕ =>
          min (ENNReal.ofReal ((c.missed : ℝ) * ρ_lo))
            (w.accruedCost plays c ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1))) atTop := by
  classical
  choose K₀ hK₀ using hnone
  have hRne : (R : ℝ≥0∞) ≠ 0 := by positivity
  let C : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    (fun r : Fin R => ρ_lo * |o r| + (K₀ r : ℝ) + 1)
  have hC0 : 0 ≤ C := by
    have h0 : 0 ≤ ρ_lo * |o ⟨0, hR⟩| + (K₀ ⟨0, hR⟩ : ℝ) + 1 := by positivity
    exact h0.trans (Finset.le_sup' (f := fun r : Fin R => ρ_lo * |o r| + (K₀ r : ℝ) + 1)
      (Finset.mem_univ ⟨0, hR⟩))
  have hlower : ∀ n : ℕ,
      ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo - C / ((n : ℝ) + 1)))
        ≤ min (ENNReal.ofReal ((c.missed : ℝ) * ρ_lo))
            (w.accruedCost plays c ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1)) := by
    intro n
    set T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by positivity
    refine le_min ?_ ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      have hCT : 0 ≤ C / T := div_nonneg hC0 hT.le
      nlinarith [c.missed.coe_nonneg]
    · have hmiss_le : (c.missed : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          ≤ w.accruedCost plays c T := by
        unfold World.accruedCost
        exact le_add_right le_add_self
      refine le_trans ?_ (ENNReal.div_le_div_right hmiss_le _)
      rw [w.accruedOutputs_eq_sum _ (fun r => hout_unb r T)]
      have hspeaker : ∀ r : Fin R,
          ENNReal.ofReal (ρ_lo * T - C)
            ≤ ∑ k ∈ Finset.range (Nat.find (hout_unb r T)), (missedAt (plays r) k : ℝ≥0∞) := by
        intro r
        set K := Nat.find (hout_unb r T)
        have hTK : T ≤ o r + (K : ℝ) / ρ_lo :=
          (Nat.find_spec (hout_unb r T)).trans (hout_ub r K)
        have hKge : ρ_lo * (T - o r) ≤ (K : ℝ) := by
          have : T - o r ≤ (K : ℝ) / ρ_lo := by linarith
          rwa [le_div_iff₀ hρ, mul_comm] at this
        have hCr : ρ_lo * |o r| + (K₀ r : ℝ) + 1 ≤ C :=
          Finset.le_sup' (f := fun r : Fin R => ρ_lo * |o r| + (K₀ r : ℝ) + 1) (Finset.mem_univ r)
        have hor : ρ_lo * o r ≤ ρ_lo * |o r| := mul_le_mul_of_nonneg_left (le_abs_self _) hρ.le
        have hKsub : ρ_lo * T - C ≤ ((K - K₀ r : ℕ) : ℝ) := by
          by_cases hle : K₀ r ≤ K
          · rw [Nat.cast_sub hle]; linarith
          · have hKlt : (K : ℝ) < (K₀ r : ℝ) := by exact_mod_cast not_le.mp hle
            have h0 : (0 : ℝ) ≤ ((K - K₀ r : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
        calc ENNReal.ofReal (ρ_lo * T - C)
            ≤ ENNReal.ofReal ((K - K₀ r : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hKsub
          _ = ((K - K₀ r : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
          _ = ∑ k ∈ Finset.Ico (K₀ r) K, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          _ = ∑ k ∈ Finset.Ico (K₀ r) K, (missedAt (plays r) k : ℝ≥0∞) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [missedAt_of_none (hK₀ r k (Finset.mem_Ico.mp hk).1), Nat.cast_one]
          _ ≤ ∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ≥0∞) :=
              Finset.sum_le_sum_of_subset fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hsum : (R : ℝ≥0∞) * ENNReal.ofReal (ρ_lo * T - C)
          ≤ ∑ r : Fin R, ∑ k ∈ Finset.range (Nat.find (hout_unb r T)),
              (missedAt (plays r) k : ℝ≥0∞) := by
        calc (R : ℝ≥0∞) * ENNReal.ofReal (ρ_lo * T - C)
            = ∑ _ : Fin R, ENNReal.ofReal (ρ_lo * T - C) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun r _ => hspeaker r
      have havg : ENNReal.ofReal (ρ_lo * T - C)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑ k ∈ Finset.range (Nat.find (hout_unb r T)),
              (missedAt (plays r) k : ℝ≥0∞) := by
        calc ENNReal.ofReal (ρ_lo * T - C)
            = (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal (ρ_lo * T - C)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hRne (by simp), one_mul]
          _ ≤ _ := mul_le_mul_right hsum _
      have hmul : ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo * T - C))
          ≤ (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∑ k ∈ Finset.range (Nat.find (hout_unb r T)), (missedAt (plays r) k : ℝ≥0∞)) := by
        rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact mul_le_mul_right havg _
      have hdiv : ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo - C / T))
          = ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo * T - C)) / ENNReal.ofReal T := by
        rw [← ENNReal.ofReal_div_of_pos hT]; congr 1; field_simp [hT.ne']
      rw [hdiv]
      exact ENNReal.div_le_div_right hmul _
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo - C / ((n : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal ((c.missed : ℝ) * ρ_lo))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hdiv : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
  refine hlim.liminf_eq.symm.trans_le ?_
  exact Filter.liminf_le_liminf (Eventually.of_forall hlower)
    (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
    (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

/-- Abstract wandering-clock two-world `liminf` lower bound for a shared non-Zeno playback
running in two worlds whose play times differ by `2 * x r`. Factored on abstract `World H R`
so elaboration never unfolds `PathSample.buildWorld`. -/
private theorem twoWorld_liminf_ge_of_rates {w₁ w₂ : World H R}
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) (hR : 0 < R)
    {ρ_lo ρ_hi s : ℝ} (hρlo : 0 < ρ_lo) (hρle : ρ_lo ≤ ρ_hi)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (x : Fin R → ℝ) (o : Fin R → ℝ)
    (hsrc : w₂.source = w₁.source) (htgt : w₂.target = w₁.target)
    (hplayShift : ∀ r n, w₂.playTime plays r n = (w₁.playTime plays r n).map (· + 2 * x r))
    (hcap_lb : ∀ (n : ℕ), (n : ℝ) / ρ_hi ≤ w₁.source.capture n)
    (hcap_ub : ∀ (n : ℕ), w₁.source.capture n ≤ (n : ℝ) / ρ_lo)
    (hcap_step : ∀ (n : ℕ), 1 / ρ_hi ≤ w₁.source.capture (n + 1) - w₁.source.capture n)
    (hcap_unb : ∀ T : Time, ∃ n, T ≤ w₁.source.capture n)
    (hout_ub : ∀ r (k : ℕ), (w₁.speaker r).out k ≤ o r + (k : ℝ) / ρ_lo)
    (hout_unb : ∀ r (T : Time), ∃ k, T ≤ (w₁.speaker r).out k)
    (hpos_play : ∀ r k z, plays r k = some z → 0 ≤ z)
    (hslow_play : ∀ r k z₁ z₂, plays r k = some z₁ → plays r (k + 1) = some z₂ →
      z₁ < z₂ → z₂ < z₁ + 2 → z₁ + s ≤ z₂)
    (hbudget : ∀ r : Fin R, 6 * speakerShiftCost c x r ≤ (c.missed : ℝ) * ρ_lo) :
    let M₀ := ENNReal.ofReal ((c.missed : ℝ) * ρ_lo)
    ENNReal.ofReal (shiftCost c x * s * (ρ_lo / ρ_hi) ^ 2)
      ≤ liminf (fun n : ℕ =>
          min M₀ (w₁.accruedCost plays c ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1))
            + min M₀ (w₂.accruedCost plays c ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1)))
        atTop := by
  classical
  dsimp only
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * ρ_lo)
  set B : ℝ := shiftCost c x * s * (ρ_lo / ρ_hi) ^ 2
  have hρhi : 0 < ρ_hi := lt_of_lt_of_le hρlo hρle
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hB_le_M : B ≤ (c.missed : ℝ) * ρ_lo := by
    have hsum_bud : ∑ r : Fin R, 6 * speakerShiftCost c x r
        ≤ ∑ _ : Fin R, (c.missed : ℝ) * ρ_lo := Finset.sum_le_sum fun r _ => hbudget r
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_bud
    have havg_bud : 6 * ((∑ r : Fin R, speakerShiftCost c x r) / (R : ℝ))
        ≤ (c.missed : ℝ) * ρ_lo := by
      rw [mul_div_assoc', div_le_iff₀ hRpos]; linarith
    have hsc_le : shiftCost c x ≤ (c.missed : ℝ) * ρ_lo := by
      have h1 := shiftCost_le_avg_speakerShiftCost c hR x
      linarith [shiftCost_nonneg c x]
    have hrat1 : (ρ_lo / ρ_hi) ^ 2 ≤ 1 := by
      have h1 : ρ_lo / ρ_hi ≤ 1 := (div_le_one hρhi).mpr hρle
      have h0 : 0 ≤ ρ_lo / ρ_hi := div_nonneg hρlo.le hρhi.le
      nlinarith
    have h1 : shiftCost c x * s ≤ shiftCost c x :=
      mul_le_of_le_one_right (shiftCost_nonneg c x) hs1
    have h2 : shiftCost c x * s * (ρ_lo / ρ_hi) ^ 2 ≤ shiftCost c x * s :=
      mul_le_of_le_one_right (mul_nonneg (shiftCost_nonneg c x) hs0.le) hrat1
    linarith
  set γ : ℝ := (s / 2) * (ρ_lo / ρ_hi)
  have hγpos : 0 < γ := by positivity
  have hγle : γ ≤ 1 / 2 := by
    have h1 : ρ_lo / ρ_hi ≤ 1 := (div_le_one hρhi).mpr hρle
    have h2 : s / 2 ≤ 1 / 2 := by linarith
    calc γ = (s / 2) * (ρ_lo / ρ_hi) := rfl
      _ ≤ (1 / 2) * 1 := mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ = 1 / 2 := mul_one _
  let a : ℝ := 1 + Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    (fun r : Fin R => ρ_lo * |o r|)
  have ha0 : 0 ≤ a := by
    have h0 : 0 ≤ ρ_lo * |o ⟨0, hR⟩| := by positivity
    have h1 := h0.trans (Finset.le_sup' (f := fun r : Fin R => ρ_lo * |o r|)
      (Finset.mem_univ ⟨0, hR⟩))
    dsimp only [a]; linarith
  let κ : Fin R → ℝ := fun r => (2 / ρ_hi) * (speakerShiftCost c x r / (R : ℝ))
  let π : ℝ := (c.missed : ℝ) / (R : ℝ)
  have hκ0 : ∀ r, 0 ≤ κ r := fun r =>
    mul_nonneg (by positivity) (div_nonneg (speakerShiftCost_nonneg c x r) hRpos.le)
  have hπ0 : 0 ≤ π := div_nonneg c.missed.coe_nonneg hRpos.le
  have hκle : ∀ r, κ r ≤ π / 3 := fun r => by
    have hb := hbudget r
    have h1 : 6 * speakerShiftCost c x r ≤ (c.missed : ℝ) * ρ_hi := by
      have : (c.missed : ℝ) * ρ_lo ≤ (c.missed : ℝ) * ρ_hi :=
        mul_le_mul_of_nonneg_left hρle c.missed.coe_nonneg
      linarith
    dsimp only [κ, π]
    have h2 : 3 * ((2 / ρ_hi) * (speakerShiftCost c x r / (R : ℝ)))
        = (6 * speakerShiftCost c x r) / ((R : ℝ) * ρ_hi) := by
      field_simp [hρhi.ne', hRpos.ne']; ring
    have h3 : (6 * speakerShiftCost c x r) / ((R : ℝ) * ρ_hi)
        ≤ ((c.missed : ℝ) * ρ_hi) / ((R : ℝ) * ρ_hi) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h4 : ((c.missed : ℝ) * ρ_hi) / ((R : ℝ) * ρ_hi) = (c.missed : ℝ) / (R : ℝ) := by
      field_simp [hρhi.ne', hRpos.ne']
    linarith
  let Cr : Fin R → ℝ := fun r =>
    κ r * ((firstFrames (plays r) : ℝ) + 1) + (π / 3) * (s * a + s + 1)
  let Ctot : ℝ := ∑ r : Fin R, Cr r
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun r _ => by
    dsimp only [Cr]
    have := hκ0 r
    have hff : (0 : ℝ) ≤ firstFrames (plays r) := Nat.cast_nonneg _
    positivity
  have hfin_T : ∀ T : Time, (a + 1) / ρ_lo ≤ T →
      ENNReal.ofReal (B * T - Ctot)
        ≤ w₁.accruedCost plays c T + w₂.accruedCost plays c T := by
    intro T hT
    have hρT : a + 1 ≤ ρ_lo * T := by
      have h1 := (div_le_iff₀ hρlo).mp hT; linarith
    have hT0 : 0 < T := by
      by_contra hle; push Not at hle
      have : ρ_lo * T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρlo.le hle
      linarith
    have hγT_le : γ * T ≤ T := by nlinarith
    have hcap_ex := hcap_unb (γ * T)
    set N : ℕ := Nat.find hcap_ex
    have hN_lo : ρ_lo * (γ * T) ≤ (N : ℝ) := by
      have h1 : γ * T ≤ (N : ℝ) / ρ_lo := (Nat.find_spec hcap_ex).trans (hcap_ub N)
      have h2 := (le_div_iff₀ hρlo).mp h1
      linarith
    have hN_hi : (N : ℝ) ≤ ρ_hi * (γ * T) + 1 := by
      cases hN : N with
      | zero => simp only [Nat.cast_zero]; positivity
      | succ M =>
        have hlt : w₁.source.capture M < γ * T :=
          not_le.mp (Nat.find_min hcap_ex (by omega))
        have h1 : (M : ℝ) / ρ_hi < γ * T := lt_of_le_of_lt (hcap_lb M) hlt
        have h2 := (div_lt_iff₀ hρhi).mp h1
        push_cast; linarith
    have hρhiγ : ρ_hi * (γ * T) = (s / 2) * ρ_lo * T := by
      dsimp only [γ]; field_simp [hρhi.ne']
    have hN_hi' : (N : ℝ) ≤ (s / 2) * ρ_lo * T + 1 := by linarith
    let g : ℕ → ℝ := fun n => 2 * shiftCost c x
      - 2 * ∑ r : Fin R, (unplayedAt (plays r) n : ℝ) * (speakerShiftCost c x r / (R : ℝ))
    have hsum_g : (2 * shiftCost c x / ρ_hi) * (N : ℝ)
          - ∑ r : Fin R, κ r * (neverPlayed (plays r) N : ℝ)
        = ∑ n ∈ Finset.range N, g n * (1 / ρ_hi) := by
      have h1 : ∑ n ∈ Finset.range N,
            ∑ r : Fin R, (unplayedAt (plays r) n : ℝ) * (speakerShiftCost c x r / (R : ℝ))
          = ∑ r : Fin R,
              (speakerShiftCost c x r / (R : ℝ)) * (neverPlayed (plays r) N : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [neverPlayed_eq_sum, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [← Finset.sum_mul]
      dsimp only [g, κ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, h1, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r _ => by ring
    have hframes_ge : ENNReal.ofReal ((2 * shiftCost c x / ρ_hi) * (N : ℝ)
          - ∑ r : Fin R, κ r * (neverPlayed (plays r) N : ℝ))
        ≤ (c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
          + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
          + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
            + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T) := by
      have hframe_n : ∀ n : ℕ, ENNReal.ofReal (g n)
          ≤ (c.sync : ℝ≥0∞) * w₁.syncCost plays n
            + (c.tracking : ℝ≥0∞) * w₁.trackingCost plays n
            + ((c.sync : ℝ≥0∞) * w₂.syncCost plays n
              + (c.tracking : ℝ≥0∞) * w₂.trackingCost plays n) := fun n => by
        refine (w₁.frame_add_ge w₂ plays c hR x n hsrc htgt (fun r => hplayShift r n)).trans_eq ?_
        ring
      have hacc_γ : w₁.accruedFrames (fun n => ENNReal.ofReal (g n)) (γ * T)
          ≤ (c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) (γ * T)
            + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) (γ * T)
            + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) (γ * T)
              + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) (γ * T)) := by
        rw [w₁.accruedFrames_weighted, w₂.accruedFrames_weighted,
          w₁.accruedFrames_congr_source hsrc]
        have hadd := w₁.accruedFrames_weighted 1 1
          (fun n => (c.sync : ℝ≥0∞) * w₁.syncCost plays n
            + (c.tracking : ℝ≥0∞) * w₁.trackingCost plays n)
          (fun n => (c.sync : ℝ≥0∞) * w₂.syncCost plays n
            + (c.tracking : ℝ≥0∞) * w₂.trackingCost plays n) (γ * T)
        simp only [one_mul] at hadd
        rw [hadd]
        exact w₁.accruedFrames_mono hframe_n (γ * T)
      have hmono_T : (c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) (γ * T)
            + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) (γ * T)
            + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) (γ * T)
              + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) (γ * T))
          ≤ (c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
            + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
            + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
              + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T) :=
        add_le_add
          (add_le_add (mul_le_mul_right (accruedFrames_mono_time w₁ _ hγT_le) _)
            (mul_le_mul_right (accruedFrames_mono_time w₁ _ hγT_le) _))
          (add_le_add (mul_le_mul_right (accruedFrames_mono_time w₂ _ hγT_le) _)
            (mul_le_mul_right (accruedFrames_mono_time w₂ _ hγT_le) _))
      refine le_trans ?_ (hacc_γ.trans hmono_T)
      rw [hsum_g, w₁.accruedFrames_eq_sum _ hcap_ex]
      refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ 1 / ρ_hi)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hcap_step n)) _
    have hout_ex := fun r => hout_unb r T
    have hmiss_eq := w₁.weighted_missed_eq plays c hR hout_ex
    have hcancel : ∀ r : Fin R,
        κ r * (neverPlayed (plays r) N : ℝ)
          - π * (missedBefore (plays r) (Nat.find (hout_ex r)) : ℝ) ≤ Cr r := by
      intro r
      set K := Nat.find (hout_ex r)
      have hTK : T ≤ o r + (K : ℝ) / ρ_lo := (Nat.find_spec (hout_ex r)).trans (hout_ub r K)
      have hKlo : ρ_lo * T - a ≤ (K : ℝ) := by
        have h1 : T - o r ≤ (K : ℝ) / ρ_lo := by linarith
        have h2 := (le_div_iff₀ hρlo).mp h1
        have h3 : ρ_lo * o r ≤ ρ_lo * |o r| := mul_le_mul_of_nonneg_left (le_abs_self _) hρlo.le
        have h4 : ρ_lo * |o r| ≤ a := by
          have hsup := Finset.le_sup' (f := fun r' : Fin R => ρ_lo * |o r'|) (Finset.mem_univ r)
          dsimp only [a]; linarith
        linarith
      have hKge1 : 1 ≤ K := by
        have : (1 : ℝ) ≤ (K : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = K := ⟨K - 1, by omega⟩
      have hqeq : missedBefore (plays r) (m + 1) = missedBefore (plays r) K :=
        congrArg (missedBefore (plays r)) hm
      have hmlo : ρ_lo * T - a - 1 ≤ (m : ℝ) := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (K : ℝ) := by rw [hm]
        push_cast at hcast; linarith
      have hNP_le : (neverPlayed (plays r) N : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast neverPlayed_le (plays r) N
      have hff0 : (0 : ℝ) ≤ firstFrames (plays r) := Nat.cast_nonneg _
      by_cases hcase : (N : ℝ) ≤ s * (m : ℝ) - 3 * (missedBefore (plays r) (m + 1) : ℝ)
      · have hpay := neverPlayed_le_of_missed hs0.le hs1 (hpos_play r) (hslow_play r) hcase
        have hpayR : (neverPlayed (plays r) N : ℝ)
            ≤ (firstFrames (plays r) : ℝ) + 3 * (missedBefore (plays r) K : ℝ) := by
          rw [← hqeq]; exact_mod_cast hpay
        have h1 := mul_le_mul_of_nonneg_left hpayR (hκ0 r)
        have h2 : 3 * κ r * (missedBefore (plays r) K : ℝ)
            ≤ π * (missedBefore (plays r) K : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hκle r]) (Nat.cast_nonneg _)
        have h3 : 0 ≤ (π / 3) * (s * a + s + 1) := by positivity
        have h4 : 0 ≤ κ r := hκ0 r
        dsimp only [Cr]; linarith
      · have hlt : s * (m : ℝ) - 3 * (missedBefore (plays r) (m + 1) : ℝ) < (N : ℝ) :=
          not_le.mp hcase
        rw [hqeq] at hlt
        have hsm : s * (ρ_lo * T - a - 1) ≤ s * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hmlo hs0.le
        have h3q : (s / 2) * ρ_lo * T - (s * a + s + 1)
            ≤ 3 * (missedBefore (plays r) K : ℝ) := by nlinarith
        have hB1 : (π / 3) * ((s / 2) * ρ_lo * T - (s * a + s + 1))
            ≤ π * (missedBefore (plays r) K : ℝ) := by
          have := mul_le_mul_of_nonneg_left h3q (by positivity : (0 : ℝ) ≤ π / 3)
          linarith
        have hB2 : κ r * (neverPlayed (plays r) N : ℝ)
            ≤ κ r * ((s / 2) * ρ_lo * T + 1) :=
          mul_le_mul_of_nonneg_left (hNP_le.trans hN_hi') (hκ0 r)
        have hB3 : κ r * ((s / 2) * ρ_lo * T) ≤ (π / 3) * ((s / 2) * ρ_lo * T) :=
          mul_le_mul_of_nonneg_right (hκle r) (by positivity)
        have hB4 : 0 ≤ κ r * (firstFrames (plays r) : ℝ) := mul_nonneg (hκ0 r) hff0
        dsimp only [Cr]; linarith
    have hrate_eq : (2 * shiftCost c x / ρ_hi) * (ρ_lo * (γ * T)) = B * T := by
      dsimp only [B, γ]; field_simp [hρhi.ne']
    have hmain_real : B * T - Ctot
        ≤ ((2 * shiftCost c x / ρ_hi) * (N : ℝ)
            - ∑ r : Fin R, κ r * (neverPlayed (plays r) N : ℝ))
          + ((c.missed : ℝ) / (R : ℝ)
            * ∑ r : Fin R, (missedBefore (plays r) (Nat.find (hout_ex r)) : ℝ)) := by
      have hN_term : B * T ≤ (2 * shiftCost c x / ρ_hi) * (N : ℝ) := by
        rw [← hrate_eq]
        exact mul_le_mul_of_nonneg_left hN_lo (div_nonneg (by linarith [shiftCost_nonneg c x])
          hρhi.le)
      have hsum_cancel : ∑ r : Fin R, κ r * (neverPlayed (plays r) N : ℝ)
            - π * ∑ r : Fin R, (missedBefore (plays r) (Nat.find (hout_ex r)) : ℝ)
          ≤ Ctot := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun r _ => hcancel r
      dsimp only [π] at hsum_cancel
      linarith
    have hacc_split : ((c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
          + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
          + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
            + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T))
          + (c.missed : ℝ≥0∞) * w₁.accruedOutputs
            (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        ≤ w₁.accruedCost plays c T + w₂.accruedCost plays c T := by
      unfold World.accruedCost
      have hw1_le : (c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
            + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
            + (c.missed : ℝ≥0∞) * w₁.accruedOutputs
              (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          ≤ (c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w₁.accruedFrames (w₁.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w₁.accruedOutputs (w₁.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w₁.accruedOutputs
              (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞) * w₁.accruedOutputs
              (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T :=
        le_add_right (add_le_add (le_add_right (add_le_add le_self_add le_rfl)) le_rfl)
      have hw2_le : (c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
            + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T
          ≤ (c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w₂.accruedFrames (w₂.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w₂.accruedOutputs (w₂.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w₂.accruedOutputs
              (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞) * w₂.accruedOutputs
              (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T :=
        le_add_right (le_add_right (le_add_right (add_le_add le_self_add le_rfl)))
      calc ((c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
              + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
              + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
                + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T))
              + (c.missed : ℝ≥0∞) * w₁.accruedOutputs
                (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          = ((c.sync : ℝ≥0∞) * w₁.accruedFrames (w₁.syncCost plays) T
              + (c.tracking : ℝ≥0∞) * w₁.accruedFrames (w₁.trackingCost plays) T
              + (c.missed : ℝ≥0∞) * w₁.accruedOutputs
                (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T)
            + ((c.sync : ℝ≥0∞) * w₂.accruedFrames (w₂.syncCost plays) T
              + (c.tracking : ℝ≥0∞) * w₂.accruedFrames (w₂.trackingCost plays) T) := by ring
        _ ≤ _ := add_le_add hw1_le hw2_le
    calc ENNReal.ofReal (B * T - Ctot)
        ≤ ENNReal.ofReal (((2 * shiftCost c x / ρ_hi) * (N : ℝ)
              - ∑ r : Fin R, κ r * (neverPlayed (plays r) N : ℝ))
            + ((c.missed : ℝ) / (R : ℝ)
              * ∑ r : Fin R, (missedBefore (plays r) (Nat.find (hout_ex r)) : ℝ))) :=
          ENNReal.ofReal_le_ofReal hmain_real
      _ ≤ ENNReal.ofReal ((2 * shiftCost c x / ρ_hi) * (N : ℝ)
              - ∑ r : Fin R, κ r * (neverPlayed (plays r) N : ℝ))
            + ENNReal.ofReal ((c.missed : ℝ) / (R : ℝ)
              * ∑ r : Fin R, (missedBefore (plays r) (Nat.find (hout_ex r)) : ℝ)) :=
          ENNReal.ofReal_add_le
      _ ≤ _ := (add_le_add hframes_ge (le_of_eq hmiss_eq.symm)).trans hacc_split
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (B - Ctot / ((n : ℝ) + 1))
        ≤ min M₀ (w₁.accruedCost plays c ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1))
          + min M₀ (w₂.accruedCost plays c ((n : ℝ) + 1) / ENNReal.ofReal ((n : ℝ) + 1)) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((a + 1) / ρ_lo)
    filter_upwards [eventually_ge_atTop N₀] with n hn
    set T : ℝ := (n : ℝ) + 1
    have hTpos : 0 < T := by positivity
    have hTge : (a + 1) / ρ_lo ≤ T := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [T]; linarith
    have hle_M0 : ENNReal.ofReal (B - Ctot / T) ≤ M₀ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hCT : 0 ≤ Ctot / T := div_nonneg hCtot0 hTpos.le
      linarith
    have hdiv : ENNReal.ofReal (B - Ctot / T)
        = ENNReal.ofReal (B * T - Ctot) / ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_div_of_pos hTpos]; congr 1; field_simp [hTpos.ne']
    have hsum_le : ENNReal.ofReal (B - Ctot / T)
        ≤ w₁.accruedCost plays c T / ENNReal.ofReal T
          + w₂.accruedCost plays c T / ENNReal.ofReal T := by
      rw [hdiv, ← ENNReal.add_div]
      exact ENNReal.div_le_div_right (hfin_T T hTge) _
    exact min_add_ge_of_le_add hle_M0 hsum_le
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (B - Ctot / ((n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal B)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hdiv : Tendsto (fun n : ℕ => Ctot / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  refine hlim.liminf_eq.symm.trans_le ?_
  exact Filter.liminf_le_liminf hev
    (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
    (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

/-- **Deterministic-horizon two-world `liminf` lower bound for EVERY `CodedSolution H R Msg`**
(NO `CarriesFramesOn` restriction!) comparing a regular `UnifiedWorld` path `(θ, ω)` and its
exact host-time gauge shift `gaugeShift dep Δ (θ, ω)`. Handles both non-Zeno and stalled runs. -/
theorem coded_twoWorld_liminf_ge [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg)
    {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (Δ : H → ℝ) (hΔs : Δ dep.sender = 0)
    (hsplit : GaugeSplitFeasible θ ω Δ) (hint : GaugeIntCounts θ ω Δ)
    (hstep₁ : τ.WithinStep (PathSample.buildWorld θ ω hreg dep) lookahead uMax)
    (hbudget : ∀ r : Fin R,
      6 * speakerShiftCost c (fun r' => Δ (dep.host r') / 2) r
        ≤ (c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate))) :
    let w₁ := PathSample.buildWorld θ ω hreg dep
    let w₂ := PathSample.buildWorld (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
      (hreg.gaugeShift dep Δ) dep
    let M₀ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
    ENNReal.ofReal (shiftCost c (fun r => Δ (dep.host r) / 2) * (1 - uMax)
        * Real.exp (-4 * maxClockLogRate))
      ≤ liminf (fun n : ℕ =>
          min M₀ (w₁.accruedCost (τ.plays w₁ lookahead) c ((n : ℝ) + 1)
              / ENNReal.ofReal ((n : ℝ) + 1))
            + min M₀ (w₂.accruedCost (τ.plays w₂ lookahead) c ((n : ℝ) + 1)
              / ENNReal.ofReal ((n : ℝ) + 1))) atTop := by
  classical
  dsimp only
  set w₁ := PathSample.buildWorld θ ω hreg dep
  set w₂ := PathSample.buildWorld (gaugeShift dep Δ (θ, ω)).1 (gaugeShift dep Δ (θ, ω)).2
    (hreg.gaugeShift dep Δ) dep
  set ρ_lo : ℝ := dep.rate * Real.exp (-maxClockLogRate)
  set ρ_hi : ℝ := dep.rate * Real.exp maxClockLogRate
  set x : Fin R → ℝ := fun r => Δ (dep.host r) / 2
  have hρlo : 0 < ρ_lo := mul_pos dep.rate_pos (Real.exp_pos _)
  have hρle : ρ_lo ≤ ρ_hi :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [maxClockLogRate_pos]))
      dep.rate_pos.le
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hexp4 : (ρ_lo / ρ_hi) ^ 2 = Real.exp (-4 * maxClockLogRate) := by
    dsimp only [ρ_lo, ρ_hi]
    have h1 : (dep.rate * Real.exp (-maxClockLogRate))
          / (dep.rate * Real.exp maxClockLogRate)
        = Real.exp (-2 * maxClockLogRate) := by
      rw [mul_div_mul_left _ _ dep.rate_pos.ne', ← Real.exp_sub]; congr 1; ring
    rw [h1, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hB_le_M : shiftCost c x * (1 - uMax) * Real.exp (-4 * maxClockLogRate)
      ≤ (c.missed : ℝ) * ρ_lo := by
    have hsum_bud : ∑ r : Fin R, 6 * speakerShiftCost c x r
        ≤ ∑ _ : Fin R, (c.missed : ℝ) * ρ_lo := Finset.sum_le_sum fun r _ => hbudget r
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_bud
    have havg_bud : 6 * ((∑ r : Fin R, speakerShiftCost c x r) / (R : ℝ))
        ≤ (c.missed : ℝ) * ρ_lo := by
      rw [mul_div_assoc', div_le_iff₀ hRpos]; linarith
    have hsc_le : shiftCost c x ≤ (c.missed : ℝ) * ρ_lo := by
      have h1 := shiftCost_le_avg_speakerShiftCost c hR x
      linarith [shiftCost_nonneg c x]
    have hexp1 : Real.exp (-4 * maxClockLogRate) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
    have h1 : shiftCost c x * (1 - uMax) ≤ shiftCost c x :=
      mul_le_of_le_one_right (shiftCost_nonneg c x) (by linarith)
    have h2 : shiftCost c x * (1 - uMax) * Real.exp (-4 * maxClockLogRate)
        ≤ shiftCost c x * (1 - uMax) :=
      mul_le_of_le_one_right (mul_nonneg (shiftCost_nonneg c x) (by linarith)) hexp1
    linarith
  by_cases hprog₁ : ∀ T : Time, ∃ n, T < τ.eventTime w₁ lookahead n
  · by_cases hprog₂ : ∀ T : Time, ∃ n, T < τ.eventTime w₂ lookahead n
    · have hplays : τ.plays w₂ lookahead = τ.plays w₁ lookahead :=
        coded_plays_gaugeShift_eq τ hreg dep lookahead Δ hΔs hsplit hint hprog₁ hprog₂
      have hw₂ : w₂ = w₁.shiftHosts Δ (hnet_of_unifiedGaugeShift dep Δ θ ω hreg hsplit) :=
        buildWorld_gaugeShift_eq_shiftHosts hreg dep Δ hΔs hsplit hint
      have hsrc : w₂.source = w₁.source := by rw [hw₂]; rfl
      have htgt : w₂.target = w₁.target := by rw [hw₂]; rfl
      have hplayShift : ∀ r n, w₂.playTime (τ.plays w₁ lookahead) r n
          = (w₁.playTime (τ.plays w₁ lookahead) r n).map (· + 2 * x r) := fun r n => by
        rw [hw₂, w₁.playTime_shiftHosts Δ _ (τ.plays w₁ lookahead) r n]
        have h2x : Δ (w₁.host r) = 2 * x r := by
          change Δ (dep.host r) = 2 * (Δ (dep.host r) / 2); ring
        rw [h2x]
      have hmain := twoWorld_liminf_ge_of_rates (τ.plays w₁ lookahead) c hR hρlo hρle
        (sub_pos.mpr hu1) (by linarith) x (fun r => PathSample.devStartTime ω (dep.device r))
        hsrc htgt hplayShift
        (fun n => (captureAt_bounds hreg dep n).1)
        (fun n => (captureAt_bounds hreg dep n).2)
        (fun n => captureAt_step_ge hreg dep n)
        (fun T => captureAt_unbounded hreg dep T)
        (fun r k => (outAt_bounds hreg dep r k).2)
        (fun r T => outAt_unbounded hreg dep r T)
        (fun r k z hzk => (τ.coded_plays_implies_held w₁ lookahead hzk).1)
        (fun r k z₁ z₂ h1 h2 hlt1 hlt2 => by
          have hab := (abs_le.mp (hstep₁ r k z₁ z₂ h1 h2 hlt1 hlt2)).1
          linarith)
        hbudget
      rw [hexp4] at hmain
      simpa only [hplays] using hmain
    · push Not at hprog₂
      obtain ⟨T₀, hT₀⟩ := hprog₂
      have hnone₂ : ∀ r : Fin R, ∃ K₀, ∀ k, K₀ ≤ k → τ.plays w₂ lookahead r k = none := fun r => by
        obtain ⟨b₀, hb₀⟩ := asked_unbounded (hreg.gaugeShift dep Δ) dep r T₀
        exact ⟨(w₂.speaker r).first b₀, fun k hk =>
          τ.plays_eq_none_of_stalled w₂ lookahead hT₀ r hb₀ hk⟩
      have hstall₂ := liminf_accrued_ge_of_eventually_none_rates w₂ (τ.plays w₂ lookahead) c hR
        hρlo (fun r => PathSample.devStartTime (gaugeShift dep Δ (θ, ω)).2 (dep.device r))
        (fun r k => (outAt_bounds (hreg.gaugeShift dep Δ) dep r k).2)
        (fun r T => outAt_unbounded (hreg.gaugeShift dep Δ) dep r T) hnone₂
      refine (ENNReal.ofReal_le_ofReal hB_le_M).trans (hstall₂.trans ?_)
      exact Filter.liminf_le_liminf (Eventually.of_forall fun _ => le_add_self)
        (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
        (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
  · push Not at hprog₁
    obtain ⟨T₀, hT₀⟩ := hprog₁
    have hnone₁ : ∀ r : Fin R, ∃ K₀, ∀ k, K₀ ≤ k → τ.plays w₁ lookahead r k = none := fun r => by
      obtain ⟨b₀, hb₀⟩ := asked_unbounded hreg dep r T₀
      exact ⟨(w₁.speaker r).first b₀, fun k hk =>
        τ.plays_eq_none_of_stalled w₁ lookahead hT₀ r hb₀ hk⟩
    have hstall₁ := liminf_accrued_ge_of_eventually_none_rates w₁ (τ.plays w₁ lookahead) c hR
      hρlo (fun r => PathSample.devStartTime ω (dep.device r))
      (fun r k => (outAt_bounds hreg dep r k).2)
      (fun r T => outAt_unbounded hreg dep r T) hnone₁
    refine (ENNReal.ofReal_le_ofReal hB_le_M).trans (hstall₁.trans ?_)
    exact Filter.liminf_le_liminf (Eventually.of_forall fun _ => le_self_add)
      (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
      (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

/-- **Long-run Graph-Laplacian scaling denominator** balancing the Graph-Laplacian peer-mesh
information `8 * gaugeLaplacianInfo dep θ u` against the missed-sample skip-payment budget
`(3 / 2) * (∑ r, speakerShiftCost c (u ∘ dep.host) r) / (c.missed * ρ_lo)`. Depends ONLY on
static hyperparameters `θ_s`. -/
def gaugeLongRunDenom [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ) : ℝ :=
  max (8 * gaugeLaplacianInfo dep θ u)
    ((3 / 2) * (∑ r : Fin R, speakerShiftCost c (fun r' => u (dep.host r')) r)
      / ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate))))

/-- **Long-run Graph-Laplacian Bayes asymmetry floor** at static hyperparameters `θ` for weights
`c`, speed bound `uMax < 1`, and host-shift direction `u : H → ℝ`. Strictly positive whenever
`0 < (c.missed : ℝ)`, `uMax < 1`, and `0 < shiftCost c (u ∘ dep.host)`. -/
def gaugeAsymLongRunFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (uMax : ℝ) (u : H → ℝ) : ℝ :=
  if (c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ u = 0 then 0
  else splitCutoffMean θ * shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
    * Real.exp (-4 * maxClockLogRate) / (16 * gaugeLongRunDenom dep θ c u)

theorem gaugeLongRunDenom_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) (u : H → ℝ)
    (hI : 0 < gaugeLaplacianInfo dep θ u) :
    0 < gaugeLongRunDenom dep θ c u :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem gaugeLongRunDenom_static [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ_s : StaticHyperPaths H R) (θ_d₁ θ_d₂ : DynHyperPaths H R) (c : Weights) (u : H → ℝ) :
    gaugeLongRunDenom dep (assembleHyper θ_s θ_d₁) c u
      = gaugeLongRunDenom dep (assembleHyper θ_s θ_d₂) c u := by
  unfold gaugeLongRunDenom
  rw [gaugeLaplacianInfo_static dep θ_s θ_d₁ θ_d₂ u]

theorem gaugeAsymLongRunFloor_nonneg [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) {uMax : ℝ} (hu1 : uMax ≤ 1) (u : H → ℝ) :
    0 ≤ gaugeAsymLongRunFloor dep θ c uMax u := by
  unfold gaugeAsymLongRunFloor
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hIpos : 0 < gaugeLaplacianInfo dep θ u :=
      lt_of_le_of_ne (gaugeLaplacianInfo_nonneg dep θ u) (Ne.symm h.2)
    have hDpos : 0 < gaugeLongRunDenom dep θ c u := gaugeLongRunDenom_pos dep θ c u hIpos
    have hsc0 : 0 ≤ shiftCost c (fun r => u (dep.host r)) := shiftCost_nonneg c _
    have hsm : 0 < splitCutoffMean θ := splitCutoffMean_pos θ
    have hs0 : 0 ≤ 1 - uMax := by linarith
    positivity

theorem gaugeAsymLongRunFloor_pos [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ : HyperPaths H R) (c : Weights) {uMax : ℝ} (hu1 : uMax < 1) (u : H → ℝ)
    (hcm : 0 < (c.missed : ℝ))
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < gaugeAsymLongRunFloor dep θ c uMax u := by
  have hIpos : 0 < gaugeLaplacianInfo dep θ u :=
    gaugeLaplacianInfo_pos_of_shiftCost_pos dep θ hpos
  have hDpos : 0 < gaugeLongRunDenom dep θ c u := gaugeLongRunDenom_pos dep θ c u hIpos
  have hcond : ¬ ((c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ u = 0) :=
    not_or.mpr ⟨hcm.ne', hIpos.ne'⟩
  unfold gaugeAsymLongRunFloor
  rw [ite_eq_right hcond]
  have hsm : 0 < splitCutoffMean θ := splitCutoffMean_pos θ
  have hs0 : 0 < 1 - uMax := sub_pos.mpr hu1
  positivity

theorem gaugeAsymLongRunFloor_static [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (θ_s : StaticHyperPaths H R) (θ_d₁ θ_d₂ : DynHyperPaths H R) (c : Weights)
    (uMax : ℝ) (u : H → ℝ) :
    gaugeAsymLongRunFloor dep (assembleHyper θ_s θ_d₁) c uMax u
      = gaugeAsymLongRunFloor dep (assembleHyper θ_s θ_d₂) c uMax u := by
  unfold gaugeAsymLongRunFloor
  rw [splitCutoffMean_static θ_s θ_d₁ θ_d₂,
    gaugeLaplacianInfo_static dep θ_s θ_d₁ θ_d₂ u,
    gaugeLongRunDenom_static dep θ_s θ_d₁ θ_d₂ c u]

theorem measurable_gaugeLongRunDenom [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (u : H → ℝ) :
    Measurable fun θ : HyperPaths H R => gaugeLongRunDenom dep θ c u :=
  (measurable_const.mul (measurable_gaugeLaplacianInfo dep u)).max measurable_const

theorem measurable_gaugeAsymLongRunFloor [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (c : Weights) (uMax : ℝ) (u : H → ℝ) :
    Measurable fun θ : HyperPaths H R => gaugeAsymLongRunFloor dep θ c uMax u := by
  unfold gaugeAsymLongRunFloor
  have hset : MeasurableSet
      {θ : HyperPaths H R | (c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ u = 0} :=
    (MeasurableSet.const ((c.missed : ℝ) = 0)).union
      ((measurableSet_singleton 0).preimage (measurable_gaugeLaplacianInfo dep u))
  refine Measurable.ite hset measurable_const ?_
  exact (((measurable_splitCutoffMean.mul measurable_const).mul measurable_const).mul
    measurable_const).div (measurable_const.mul (measurable_gaugeLongRunDenom dep c u))

/-- **Conditional horizon `liminf` Graph-Laplacian Bayes asymmetry lower bound on `UnifiedWorld`**
for EVERY `CodedSolution H R Msg` (NO `CarriesFramesOn` restriction!) at static hyperparameter
draw `θ_s : StaticHyperSpace H R`. -/
theorem cond_longRun_gaugeAsym_liminf [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    (θ_s : StaticHyperSpace H R) (τ : CodedSolution H R Msg)
    (F : ℕ → PathSpace H R → ℝ≥0∞) (hFm : ∀ n, Measurable (F n))
    (hF_eq : ∀ (n : ℕ) (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
      (PathSample.buildWorld θ ω hreg dep).accruedCost
        (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F n (θ, ω))
    (hstep : ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax) :
    let M₀ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
    ENNReal.ofReal (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
      ≤ liminf (fun n : ℕ =>
          ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
              / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop := by
  dsimp only
  let θ_sp : StaticHyperPaths H R := extractStaticHyper θ_s
  let θ₀ : HyperPaths H R := staticToHyper θ_sp
  set ρ_lo : ℝ := dep.rate * Real.exp (-maxClockLogRate)
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * ρ_lo)
  by_cases hzero : (c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ₀ u = 0
  · unfold gaugeAsymLongRunFloor
    rw [ite_eq_left hzero, ENNReal.ofReal_zero]
    exact zero_le
  push Not at hzero
  have hcm_pos : 0 < (c.missed : ℝ) := lt_of_le_of_ne c.missed.coe_nonneg (Ne.symm hzero.1)
  have hIpos : 0 < gaugeLaplacianInfo dep θ₀ u :=
    lt_of_le_of_ne (gaugeLaplacianInfo_nonneg dep θ₀ u) (Ne.symm hzero.2)
  have hρlo : 0 < ρ_lo := mul_pos dep.rate_pos (Real.exp_pos _)
  set D : ℝ := gaugeLongRunDenom dep θ₀ c u
  have hDpos : 0 < D := gaugeLongRunDenom_pos dep θ₀ c u hIpos
  let ε : ℝ := 1 / Real.sqrt D
  have hεpos : 0 < ε := by positivity
  have hε2 : ε ^ 2 = 1 / D := by
    dsimp only [ε]; rw [div_pow, one_pow, Real.sq_sqrt hDpos.le]
  let Δ : H → ℝ := fun h => ε * u h
  have hΔs : Δ dep.sender = 0 := by dsimp only [Δ]; rw [hu_s, mul_zero]
  have hIΔ : gaugeLaplacianInfo dep θ₀ Δ ≤ 1 / 8 := by
    dsimp only [Δ]
    rw [gaugeLaplacianInfo_smul, hε2]
    have h8I : 8 * gaugeLaplacianInfo dep θ₀ u ≤ D := le_max_left _ _
    have h1 : 1 / D * gaugeLaplacianInfo dep θ₀ u = gaugeLaplacianInfo dep θ₀ u / D := by ring
    rw [h1, div_le_iff₀ hDpos]; linarith
  have hbudget : ∀ r : Fin R,
      6 * speakerShiftCost c (fun r' => Δ (dep.host r') / 2) r ≤ (c.missed : ℝ) * ρ_lo := by
    intro r
    have hhalf : (fun r' : Fin R => Δ (dep.host r') / 2) = fun r' => (ε / 2) * u (dep.host r') :=
      funext fun r' => by dsimp only [Δ]; ring
    rw [hhalf, speakerShiftCost_smul]
    have hle_sum : speakerShiftCost c (fun r' => u (dep.host r')) r
        ≤ ∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r' :=
      Finset.single_le_sum (fun r' _ => speakerShiftCost_nonneg c _ r') (Finset.mem_univ r)
    have hDge : (3 / 2) * (∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r')
          / ((c.missed : ℝ) * ρ_lo) ≤ D := le_max_right _ _
    have hDmul : (3 / 2) * (∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r')
        ≤ D * ((c.missed : ℝ) * ρ_lo) := (div_le_iff₀ (mul_pos hcm_pos hρlo)).mp hDge
    have h6eq : 6 * (ε / 2) ^ 2 = (3 / 2) / D := by rw [div_pow, hε2]; ring
    have hmul : (3 / 2) / D * speakerShiftCost c (fun r' => u (dep.host r')) r
        ≤ (3 / 2) / D * ∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r' :=
      mul_le_mul_of_nonneg_left hle_sum (by positivity)
    have hfinal : (3 / 2) / D
          * ∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r'
        ≤ (c.missed : ℝ) * ρ_lo := by
      have hrew : (3 / 2) / D
            * ∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r'
          = ((3 / 2) * ∑ r' : Fin R, speakerShiftCost c (fun r'' => u (dep.host r'')) r') / D := by
        ring
      rw [hrew, div_le_iff₀ hDpos]; linarith
    rw [← mul_assoc, h6eq]; exact hmul.trans hfinal
  let obsP : ℕ → PathSpace H R → ℝ≥0∞ := fun n p =>
    min M₀ (F n p / ENNReal.ofReal ((n : ℝ) + 1))
  have hobsP_m : ∀ n, Measurable (obsP n) := fun n =>
    measurable_const.min ((hFm n).div_const _)
  have hmp_cond : MeasurePreserving (extractCond (H := H) (R := R)) condMeasure condPathMeasure :=
    ⟨measurable_extractCond, map_extractCond_eq⟩
  have hass : Measurable fun q : DynHyperPaths H R × DynPaths H R => assemblePaths θ_sp q :=
    measurable_assemblePaths.comp (measurable_const.prodMk measurable_id)
  have hassRaw : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      extractPaths (assembleRaw θ_s q) :=
    measurable_extractPaths.comp
      (measurable_assembleRaw.comp (measurable_const.prodMk measurable_id))
  -- Step 1: For every horizon `n`, `∫⁻ w * (obsP n p + obsP n (G_Δ p)) ≤ 2 * ∫⁻ obsP n p`.
  have hcouple_n : ∀ n : ℕ,
      ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
          * (obsP n (extractPaths (assembleRaw θ_s q))
            + obsP n (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q)))) ∂condMeasure
        ≤ 2 * ∫⁻ q, obsP n (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
    intro n
    have hO_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
        obsP n (assemblePaths θ_sp q) := (hobsP_m n).comp hass
    have hW_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
        gaugeCouplingWeight dep Δ (assemblePaths θ_sp q)
          * (obsP n (assemblePaths θ_sp q)
            + obsP n (gaugeShiftM dep Δ (assemblePaths θ_sp q))) :=
      ((measurable_gaugeCouplingWeight dep Δ).comp hass).mul
        (hO_cond.add ((hobsP_m n).comp ((measurable_gaugeShiftM dep Δ).comp hass)))
    have hpull_O : ∫⁻ q, obsP n (assemblePaths θ_sp q) ∂condPathMeasure
        = ∫⁻ q, obsP n (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
      rw [← hmp_cond.map_eq, lintegral_map hO_cond measurable_extractCond]
      exact lintegral_congr fun q => by rw [extractPaths_assembleRaw θ_s q]
    have hpull_W : ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_sp q)
            * (obsP n (assemblePaths θ_sp q)
              + obsP n (gaugeShiftM dep Δ (assemblePaths θ_sp q))) ∂condPathMeasure
        = ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
            * (obsP n (extractPaths (assembleRaw θ_s q))
              + obsP n (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q)))) ∂condMeasure := by
      rw [← hmp_cond.map_eq, lintegral_map hW_cond measurable_extractCond]
      exact lintegral_congr fun q => by rw [extractPaths_assembleRaw θ_s q]
    rw [← hpull_W, ← hpull_O]
    exact lintegral_gaugeCoupling_add_le_condPath dep Δ θ_sp (hobsP_m n)
  -- Step 2: Fatou on `liminf_n` + `coded_twoWorld_liminf_ge` pathwise a.e.
  set B : ℝ := shiftCost c (fun r => Δ (dep.host r) / 2) * (1 - uMax)
    * Real.exp (-4 * maxClockLogRate)
  have hW_raw_m : ∀ n, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
        * (obsP n (extractPaths (assembleRaw θ_s q))
          + obsP n (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q)))) := fun n =>
    ((measurable_gaugeCouplingWeight dep Δ).comp hassRaw).mul
      (((hobsP_m n).comp hassRaw).add
        ((hobsP_m n).comp ((measurable_gaugeShiftM dep Δ).comp hassRaw)))
  have hwm_raw : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) :=
    (measurable_gaugeCouplingWeight dep Δ).comp hassRaw
  have hae_int := ae_gaugeIntCounts_cond Δ θ_s
  have hfatou : (∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure)
        * ENNReal.ofReal B
      ≤ 2 * liminf (fun n : ℕ =>
          ∫⁻ q, obsP n (extractPaths (assembleRaw θ_s q)) ∂condMeasure) atTop := by
    have hpt_ae : ∀ᵐ q ∂condMeasure,
        gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) * ENNReal.ofReal B
          ≤ liminf (fun n : ℕ =>
              gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
                * (obsP n (extractPaths (assembleRaw θ_s q))
                  + obsP n (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q))))) atTop := by
      filter_upwards [hae_int, hstep] with q hint hst
      set p : PathSpace H R := extractPaths (assembleRaw θ_s q)
      by_cases hfeas : GaugeSplitFeasibleM p Δ
      · have hreg : PathsRegular p.1 p.2 := extractRegular _ _
        have hrc : PathsRightCont p.1 p.2 := extractRightCont _ _
        have hfeas' : GaugeSplitFeasible p.1 p.2 Δ := (gaugeSplitFeasibleM_iff p Δ).mp hfeas
        have hsh : gaugeShiftM dep Δ p = gaugeShift dep Δ p :=
          gaugeShiftM_eq_gaugeShift dep Δ hreg hrc
        have h2w := coded_twoWorld_liminf_ge τ hreg dep hR lookahead c hu0 hu1 Δ hΔs hfeas' hint
          hst hbudget
        have hrew_n : ∀ n : ℕ,
            obsP n p + obsP n (gaugeShiftM dep Δ p)
              = min M₀ ((PathSample.buildWorld p.1 p.2 hreg dep).accruedCost
                  (τ.plays (PathSample.buildWorld p.1 p.2 hreg dep) lookahead) c ((n : ℝ) + 1)
                  / ENNReal.ofReal ((n : ℝ) + 1))
                + min M₀ ((PathSample.buildWorld (gaugeShift dep Δ p).1 (gaugeShift dep Δ p).2
                    (hreg.gaugeShift dep Δ) dep).accruedCost
                  (τ.plays (PathSample.buildWorld (gaugeShift dep Δ p).1 (gaugeShift dep Δ p).2
                    (hreg.gaugeShift dep Δ) dep) lookahead) c ((n : ℝ) + 1)
                  / ENNReal.ofReal ((n : ℝ) + 1)) := fun n => by
          dsimp only [obsP]
          rw [hsh, hF_eq n p.1 p.2 hreg,
            hF_eq n (gaugeShift dep Δ p).1 (gaugeShift dep Δ p).2 (hreg.gaugeShift dep Δ)]
        simp_rw [hrew_n]
        exact (mul_le_mul_right h2w _).trans (const_mul_liminf_le _ _)
      · have hw0 : gaugeCouplingWeight dep Δ p = 0 := Set.indicator_of_notMem hfeas _
        rw [hw0, zero_mul]
        exact zero_le
    calc (∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure)
            * ENNReal.ofReal B
        = ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
            * ENNReal.ofReal B ∂condMeasure := (lintegral_mul_const _ hwm_raw).symm
      _ ≤ ∫⁻ q, liminf (fun n : ℕ =>
            gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
              * (obsP n (extractPaths (assembleRaw θ_s q))
                + obsP n (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q))))) atTop
            ∂condMeasure := lintegral_mono_ae hpt_ae
      _ ≤ liminf (fun n : ℕ =>
            ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q))
              * (obsP n (extractPaths (assembleRaw θ_s q))
                + obsP n (gaugeShiftM dep Δ (extractPaths (assembleRaw θ_s q))))
              ∂condMeasure) atTop := lintegral_liminf_le hW_raw_m
      _ ≤ liminf (fun n : ℕ =>
            2 * ∫⁻ q, obsP n (extractPaths (assembleRaw θ_s q)) ∂condMeasure) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hcouple_n)
            (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
            (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
      _ ≤ 2 * liminf (fun n : ℕ =>
            ∫⁻ q, obsP n (extractPaths (assembleRaw θ_s q)) ∂condMeasure) atTop :=
          liminf_two_mul_le _
  -- Step 3: Coupling mass lower bound `∫⁻ w ≥ ofReal (splitCutoffMean θ₀ / 2)` and divide by 2.
  have hw_pull : ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure
      = ∫⁻ q, gaugeCouplingWeight dep Δ (assemblePaths θ_sp q) ∂condPathMeasure := by
    have hwm_cond : Measurable fun q : DynHyperPaths H R × DynPaths H R =>
        gaugeCouplingWeight dep Δ (assemblePaths θ_sp q) :=
      (measurable_gaugeCouplingWeight dep Δ).comp hass
    rw [← hmp_cond.map_eq, lintegral_map hwm_cond measurable_extractCond]
    exact lintegral_congr fun q => by rw [extractPaths_assembleRaw θ_s q]
  have hw_lb : ENNReal.ofReal (splitCutoffMean θ₀ / 2)
      ≤ ∫⁻ q, gaugeCouplingWeight dep Δ (extractPaths (assembleRaw θ_s q)) ∂condMeasure := by
    rw [hw_pull]
    have h1 := lintegral_gaugeCouplingWeight_ge_condPath dep Δ θ_sp defaultDynHyperPaths hIΔ
    have hsqrt_le : Real.sqrt (2 * gaugeLaplacianInfo dep θ₀ Δ) ≤ 1 / 2 := by
      have hsq : 2 * gaugeLaplacianInfo dep θ₀ Δ ≤ (1 / 2) ^ 2 := by linarith
      calc Real.sqrt (2 * gaugeLaplacianInfo dep θ₀ Δ)
          ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    change splitCutoffMean θ₀ / 2
      ≤ splitCutoffMean θ₀ * (1 - Real.sqrt (2 * gaugeLaplacianInfo dep θ₀ Δ))
    nlinarith [splitCutoffMean_pos θ₀]
  have h2le : ENNReal.ofReal 2 * ENNReal.ofReal (gaugeAsymLongRunFloor dep θ₀ c uMax u)
      ≤ 2 * liminf (fun n : ℕ =>
          ∫⁻ q, obsP n (extractPaths (assembleRaw θ_s q)) ∂condMeasure) atTop := by
    have heq2 : ENNReal.ofReal 2 * ENNReal.ofReal (gaugeAsymLongRunFloor dep θ₀ c uMax u)
        = ENNReal.ofReal (splitCutoffMean θ₀ / 2) * ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (div_nonneg (splitCutoffMean_pos θ₀).le (by norm_num))]
      congr 1
      have hhalf : (fun r : Fin R => Δ (dep.host r) / 2) = fun r => (ε / 2) * u (dep.host r) :=
        funext fun r => by dsimp only [Δ]; ring
      have hB_eq : B = shiftCost c (fun r => u (dep.host r)) * (1 - uMax)
          * Real.exp (-4 * maxClockLogRate) / (4 * D) := by
        dsimp only [B]
        rw [hhalf, shiftCost_smul, div_pow, hε2]
        ring
      have hcond : ¬ ((c.missed : ℝ) = 0 ∨ gaugeLaplacianInfo dep θ₀ u = 0) :=
        not_or.mpr hzero
      unfold gaugeAsymLongRunFloor
      rw [ite_eq_right hcond, hB_eq]
      ring
    rw [heq2]
    exact (mul_le_mul_left hw_lb _).trans hfatou
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq] at h2le
  exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    ENNReal.ofReal_ne_top h2le

/-- **Conditional long-run (`leastExpectedCost`) Graph-Laplacian Bayes asymmetry lower bound on
`UnifiedWorld`:** for ANY finite deployment `dep : Deployment H R` (`0 < R`), ANY static
hyperparameter draw `θ_s : StaticHyperSpace H R`, ANY host-shift direction `u : H → ℝ` fixing
`dep.sender`, and EVERY `CodedSolution H R Msg` (**NO `CarriesFramesOn` restriction!**), both
`expectedCost` and `avgExpectedCost` under `condMeasure` are at least
`gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u`. -/
theorem cond_longRun_gaugeAsym_lower [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    (θ_s : StaticHyperSpace H R) (τ : CodedSolution H R Msg)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax) :
    ENNReal.ofReal (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
      ≤ τ.leastExpectedCost condMeasure
          (fun q => unifiedWorld dep (assembleRaw θ_s q)) lookahead c := by
  choose F hFm hF_eq using hacc
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  have hliminf := cond_longRun_gaugeAsym_liminf dep hR lookahead c hu0 hu1 u hu_s θ_s τ
    F hFm hF_eq hstep
  have hle_sup : liminf (fun n : ℕ => ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
        / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop
      ≤ limsup (fun n : ℕ => ∫⁻ q, min M₀ (F n (extractPaths (assembleRaw θ_s q))
        / ENNReal.ofReal ((n : ℝ) + 1)) ∂condMeasure) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hleast := τ.limsup_lintegral_le_leastExpectedCost (P := condMeasure)
    (world := fun q => unifiedWorld dep (assembleRaw θ_s q)) (lookahead := lookahead) (c := c)
    hT (obs := fun n q => min M₀ (F n (extractPaths (assembleRaw θ_s q))
      / ENNReal.ofReal ((n : ℝ) + 1)))
    (M := M₀) ENNReal.ofReal_ne_top (fun _ _ => min_le_left _ _) (e := fun _ => 0)
    (Eventually.of_forall fun q n => by
      rw [add_zero]
      refine (min_le_right _ _).trans_eq ?_
      have h1 := hF_eq n (extractHyper (assembleRaw θ_s q).1) (extractDyn (assembleRaw θ_s q).2)
        (extractRegular _ _)
      change F n (extractHyper (assembleRaw θ_s q).1, extractDyn (assembleRaw θ_s q).2)
        / ENNReal.ofReal ((n : ℝ) + 1) = _
      rw [← h1]; rfl)
  rw [limsup_const, add_zero] at hleast
  exact hliminf.trans (hle_sup.trans hleast)

/-- **Integrated long-run (`leastExpectedCost`) Graph-Laplacian Bayes asymmetry lower bound on
`UnifiedWorld`:** for ANY finite deployment `dep : Deployment H R` (`0 < R`), ANY host-shift
direction `u : H → ℝ` fixing `dep.sender`, and EVERY `CodedSolution H R Msg` (**NO
`CarriesFramesOn` restriction — star, peer-to-peer, or arbitrary multi-hop relaying!**),
integrating the static Graph-Laplacian floor over `staticHyperMeasure` lower-bounds BOTH
`expectedCost` and `avgExpectedCost` (`leastExpectedCost`) under `unifiedMeasure`. -/
theorem unified_longRun_gaugeAsym_lower [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    (τ : CodedSolution H R Msg)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  choose F hFm hF_eq using hacc
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  -- Disintegrate `hstep` onto `staticHyperMeasure`-a.e. `θ_s` using a measurable null hull.
  have hstep_ae : ∀ᵐ θ_s ∂staticHyperMeasure, ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax := by
    let S : Set (UnifiedSpace H R) :=
      {p : UnifiedSpace H R | ¬ τ.WithinStep (unifiedWorld dep p) lookahead uMax}
    let E : Set (UnifiedSpace H R) := toMeasurable unifiedMeasure S
    have hE_m : MeasurableSet E := measurableSet_toMeasurable unifiedMeasure S
    have hSE : S ⊆ E := subset_toMeasurable unifiedMeasure S
    have hE0 : unifiedMeasure E = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.mp hstep
    let A : Set (StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R)) :=
      (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw a.1 a.2) ⁻¹' E
    have hA_m : MeasurableSet A := hE_m.preimage measurable_assembleRaw
    have hA0 : (staticHyperMeasure.prod condMeasure) A = 0 := by
      rw [← Measure.map_apply measurable_assembleRaw hE_m, map_assembleRaw_eq]
      exact hE0
    rw [Measure.prod_apply hA_m] at hA0
    have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA_m)).mp hA0
    refine hae.mono fun θ_s hθ => ?_
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) hθ
    exact hSE hq
  let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    min M₀ (F n (extractPaths p) / ENNReal.ofReal ((n : ℝ) + 1))
  have hobs_m : ∀ n, Measurable (obs n) := fun n =>
    measurable_const.min (((hFm n).comp measurable_extractPaths).div_const _)
  have hobs_ass : ∀ n, Measurable
      fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        obs n (assembleRaw a.1 a.2) := fun n =>
    (hobs_m n).comp measurable_assembleRaw
  have hcond_ae : ∀ᵐ θ_s ∂staticHyperMeasure,
      ENNReal.ofReal (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ≤ liminf (fun n : ℕ => ∫⁻ q, obs n (assembleRaw θ_s q) ∂condMeasure) atTop :=
    hstep_ae.mono fun θ_s hst =>
      cond_longRun_gaugeAsym_liminf dep hR lookahead c hu0 hu1 u hu_s θ_s τ F hFm hF_eq hst
  have hfatou : ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure
      ≤ liminf (fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure) atTop := by
    have h1 := (lintegral_mono_ae hcond_ae).trans
      (lintegral_liminf_le fun n => Measurable.lintegral_prod_right (hobs_ass n))
    have h2 : (fun n : ℕ =>
          ∫⁻ θ_s, (∫⁻ q, obs n (assembleRaw θ_s q) ∂condMeasure) ∂staticHyperMeasure)
        = fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure := funext fun n => by
      rw [← map_assembleRaw_eq, lintegral_map (hobs_m n) measurable_assembleRaw,
        MeasureTheory.lintegral_prod _ (hobs_ass n).aemeasurable]
    rwa [h2] at h1
  have hle_sup : liminf (fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure) atTop
      ≤ limsup (fun n : ℕ => ∫⁻ p, obs n p ∂unifiedMeasure) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hleast := τ.limsup_lintegral_le_leastExpectedCost (P := unifiedMeasure)
    (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
    hT (obs := obs) (M := M₀) ENNReal.ofReal_ne_top (fun _ _ => min_le_left _ _) (e := fun _ => 0)
    (Eventually.of_forall fun p n => by
      rw [add_zero]
      dsimp only [obs]
      refine (min_le_right _ _).trans_eq ?_
      have h1 := hF_eq n (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      change F n (extractHyper p.1, extractDyn p.2) / ENNReal.ofReal ((n : ℝ) + 1) = _
      rw [← h1]; rfl)
  rw [limsup_const, add_zero] at hleast
  exact hfatou.trans (hle_sup.trans hleast)

/-- **Strict positivity of the integrated long-run Graph-Laplacian Bayes asymmetry floor on
`UnifiedWorld`** whenever `0 < (c.missed : ℝ)`, `uMax < 1`, and
`0 < shiftCost c (fun r => u (dep.host r))`. -/
theorem unified_longRun_gaugeAsym_floor_pos [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (c : Weights) {uMax : ℝ} (hu1 : uMax < 1) (u : H → ℝ)
    (hcm : 0 < (c.missed : ℝ))
    (hpos : 0 < shiftCost c (fun r => u (dep.host r))) :
    0 < ∫⁻ θ_s, ENNReal.ofReal
      (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂staticHyperMeasure := by
  have hm : Measurable fun θ_s : StaticHyperSpace H R =>
      ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u) :=
    ((measurable_gaugeAsymLongRunFloor dep c uMax u).comp
      ((measurable_assembleHyper.comp (measurable_id.prodMk measurable_const)).comp
        measurable_extractStaticHyper)).ennreal_ofReal
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have hae := (lintegral_eq_zero_iff hm).mp h0
  have hne : ∀ᵐ θ_s : StaticHyperSpace H R ∂staticHyperMeasure, False :=
    hae.mono fun θ_s hθ => (ENNReal.ofReal_pos.mpr
      (gaugeAsymLongRunFloor_pos dep _ c hu1 u hcm hpos)).ne' hθ
  have huniv : staticHyperMeasure (Set.univ : Set (StaticHyperSpace H R)) = 0 := by
    rw [ae_iff] at hne
    simp at hne
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

end GraphLaplacianLower

end Unisono.Spec.UnifiedWorld
