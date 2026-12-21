-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorld
public import Unisono.Spec.Models.UnifiedWorldKernel

/-!
# Machine-Checked Bridge Between `UnifiedWorldKernel` and `UnifiedWorld`

Instantiates `WorldScalar ℝ` and proves the equalities listed below. Generator
discretization, finite histories and floating-point error are outside these equalities.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorldKernel

open Unisono.Spec Unisono.Spec.Processes Unisono.Spec.UnifiedWorld
  Unisono.Spec.UnifiedWorld.PathSample

open Classical in
/-- Real-number instance of `WorldScalar`, matching `UnifiedWorld.lean` operations identically. -/
instance : WorldScalar ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  ofNat n := (n : ℝ)
  ofInt z := (z : ℝ)
  ofFrac n d := (n : ℝ) / (d : ℝ)
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  min := min
  max := max
  abs := abs
  sqrt := Real.sqrt
  floorNat := Nat.floor
  floorInt := Int.floor
  exp := Real.exp
  log := Real.log
  tanh := Real.tanh
  fract := Int.fract

private theorem sQ_real (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl

theorem maxClockLogRateK_eq : (maxClockLogRateK : ℝ) = maxClockLogRate := by
  unfold maxClockLogRateK maxClockLogRate; simp [sQ_real]

theorem splitShiftInfoK_eq (ν : ℝ) :
    splitShiftInfoK ν =
      ((6 + 8 * (1 + ν^2) * Real.exp (ν^2 / 2) + 2 * (1 + 4 * ν^2) * Real.exp (2 * ν^2)) / ν^2
        + (6 + 8 * Real.exp (ν^2 / 2) + 2 * Real.exp (2 * ν^2))) / 4 := by
  norm_num [splitShiftInfoK, sAdd, sMul, sDiv, sExp, s1, AlgScalar.add, AlgScalar.mul,
    AlgScalar.div, AlgScalar.one, WorldScalar.exp]
  ring_nf

theorem splitShiftInfoK_nonneg (ν : ℝ) : 0 ≤ splitShiftInfoK ν := by
  rw [splitShiftInfoK_eq]
  positivity

theorem sigmoidK_eq (x : ℝ) : sigmoidK x = sigmoid x := by
  unfold sigmoidK sigmoid; simp [sDiv, sAdd, sExp, sNeg, s1, AlgScalar.div, AlgScalar.add,
    AlgScalar.neg, AlgScalar.one, WorldScalar.exp, one_div]

theorem unitModK_eq (z : ℝ) : unitModK z = unitMod z := by
  unfold unitModK unitMod; simp [sDiv, sAdd, sTanh, s1, sQ_real, AlgScalar.div, AlgScalar.add,
    AlgScalar.one, WorldScalar.tanh]

theorem logNormK_eq (μ σ g : ℝ) : logNormK μ σ g = PathSample.logNorm μ σ g := rfl

theorem clampLogRateK_eq (x : ℝ) : clampLogRateK x = clampLogRate x := by
  unfold clampLogRateK clampLogRate
  rw [show (sMul maxClockLogRateK (sTanh (sDiv x maxClockLogRateK)) : ℝ)
    = maxClockLogRateK * Real.tanh (x / maxClockLogRateK) from rfl, maxClockLogRateK_eq]

theorem softmaxLoad2K_eq (a : Fin 2 → ℝ) (k : Fin 2) :
    softmaxLoad2K (a 0) (a 1) (decide (k = 1)) = softmaxLoad a k := by
  unfold softmaxLoad2K softmaxLoad
  fin_cases k
  · simp [sExp, sAdd, sDiv, s1, AlgScalar.add, AlgScalar.div, AlgScalar.one, WorldScalar.exp,
      Fin.sum_univ_two]
  · simp [sExp, sAdd, sDiv, s1, AlgScalar.add, AlgScalar.div, AlgScalar.one, WorldScalar.exp,
      Fin.sum_univ_two]

section ModelEquality

-- Every identity below is uniform over the supplied law on real scalars.
set_option linter.concreteInstances false
variable [prior : WorldPrior ℝ]

variable {H : Type} {R : ℕ} (θ : HyperPaths H R) (ω : DynPaths H R)

theorem macRetryBackoffK_eq (p u : ℝ) : macRetryBackoffK p u = macRetryBackoff p u := rfl

theorem macExhaustionK_eq (p : ℝ) : macExhaustionK p = p ^ (prior.retryLimit + 1) := by
  unfold macExhaustionK
  generalize prior.retryLimit = n
  induction n with
  | zero => exact (pow_one p).symm
  | succ n ih =>
    rw [retrySteps, pow_succ p (n + 1)]
    exact congrArg (· * p) ih

/-- The evaluator and the path law use the same load, duration, sign
and magnitude coordinates at each host redraw. -/
theorem devBiasK_eq (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) (t : Time) :
    devBiasLoadK (θ (.xiHostOs (PathSample.devHost dep x))) (θ (.devBiasParam x BiasDraw.load m)) =
      PathSample.devBiasLoad θ dep x m ∧
    devBiasMeanK (θ (.devBiasParam x BiasDraw.duration m)) = PathSample.devBiasMean θ x m ∧
    (let k := PathSample.hostRegime θ (PathSample.devHost dep x) t
     if 0 < backlog (PathSample.devBiasEp θ ω dep x) t then
       (if 0 ≤ θ (.devBiasParam x BiasDraw.sign k) then (1 : ℝ) else -1) *
         devBiasAmpK (θ (.devBiasParam x BiasDraw.magnitude k))
     else 0) = PathSample.devBiasStep θ ω dep x t := by
  refine ⟨?_, rfl, rfl⟩
  unfold devBiasLoadK
  rw [sigmoidK_eq]
  rfl

/-- Callback scale and volatility at the actual request time. The
last factor is the unit exponential mark for this block. -/
theorem devCbJitterK_eq (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) :
    let h := PathSample.devHost dep x
    let m := PathSample.hostRegime θ h t
    devCbScaleK (θ (.xiHostOs h)) (θ (.devRegimeParam x DeviceDraw.callbackScale m)) *
        Real.exp (jitVolK (θ (.devRegimeParam x DeviceDraw.callbackVolatility m)) *
          Real.tanh (PathSample.devGP θ x DeviceGP.callback t)) * max 0 (ω (.devCbExp x b))
      = PathSample.devCbJitter θ ω dep x b t := by
  dsimp only [jitVolK]
  rw [sigmoidK_eq]
  rfl

/-- The native device clock uses a fixed quantization phase. Both error
components are evaluated at the sampled frame time, before callback delay. -/
theorem devReportK_eq (dep : Deployment H R) (x : Option (Fin R)) (t : Time) :
    (let m := PathSample.hostRegime θ (PathSample.devHost dep x) t
     let mark := fun j => θ (.devRegimeParam x j m)
     devRepStdK (mark DeviceDraw.reportScale) *
       Real.exp (jitVolK (mark DeviceDraw.reportVolatility) *
         Real.tanh (PathSample.devGP θ x DeviceGP.report t)) *
       ω (.devReportGP x) (t / devRepTimeK (θ (.devReportTimeG x)))) =
        PathSample.devReportGpErr θ ω dep x t ∧
    (let step := devQuantStepK (θ (.devQuantStepG x))
     step * (Int.fract (t / step + ω (.devQuantU x 0)) - 1 / 2)) =
        PathSample.devQuantErr θ ω x t := by
  refine ⟨?_, rfl⟩
  dsimp only [jitVolK]
  rw [sigmoidK_eq]
  rfl

theorem switchRates_eq (i j : H) :
    swRateHostK (θ (.swHostRateG i)) = PathSample.hostSwRate θ i ∧
    swRateLinkK (θ (.swLinkRateG i j)) = PathSample.linkSwRate θ i j ∧
    swRateChannelK (θ .swChannelRateG) = PathSample.chSwRate θ ∧
    swRateTargetK (θ .swTargetRateG) = PathSample.targetSwRate θ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem modulation_eq (i j : H) (x : Option (Fin R)) (h : HostGP) (l : LinkGP)
    (v : DeviceGP) (t : Time) :
    θ (.hostModGP i h) (t / scaleDrawK prior.hostModulationTime (θ (.hostModTimeG i h))) =
      PathSample.hostGP θ i h t ∧
    θ (.linkModGP i j l) (t / scaleDrawK prior.linkModulationTime (θ (.linkModTimeG i j l))) =
      PathSample.linkGP θ i j l t ∧
    θ (.devModGP x v) (t / scaleDrawK prior.deviceModulationTime (θ (.devModTimeG x v))) =
      PathSample.devGP θ x v t ∧
    θ .chModGP (t / scaleDrawK prior.channelModulationTime (θ .chModTimeG)) =
      PathSample.chGP θ t :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem xiNetK_eq (h : H) :
    xiNetK (θ .xiGlobalNet) (θ (.xiHostNet h)) = PathSample.xiNet θ h := by
  rfl

theorem baseRttK_eq [DecidableEq H] {i j : H} (hne : i ≠ j) :
    baseRttK (xiPairNet θ i j) (θ (.xiPairRoute (pairOf i j hne)))
      (θ (.pairBaseRttG (pairOf i j hne)))
    = PathSample.baseRtt θ i j := by
  unfold PathSample.baseRtt
  rw [dite_eq_right hne]
  rfl

theorem splitSpreadK_eq [DecidableEq H] {i j : H} (hne : i ≠ j) :
    splitSpreadK (xiPairNet θ i j) (θ (.xiPairRoute (pairOf i j hne)))
      (θ (.pairSplitSpreadG (pairOf i j hne)))
    = PathSample.splitSpread θ i j := by
  unfold PathSample.splitSpread splitSpreadK
  rw [dite_eq_right hne]
  dsimp only
  rw [sigmoidK_eq]
  rfl

theorem hostNicScaleK_eq (h : H) :
    hostNicScaleK (PathSample.xiNet θ h) (θ (.hostNicScaleG h))
      = PathSample.hostNicScale θ h := by
  rfl

theorem txNicBaseK_eq (h : H) :
    txNicBaseK (PathSample.hostNicScale θ h) (ω (.hostNicSplitG h))
      = PathSample.txNicBase θ ω h := by
  unfold txNicBaseK PathSample.txNicBase
  rw [sigmoidK_eq]
  rfl

theorem rxNicBaseK_eq (h : H) :
    rxNicBaseK (PathSample.hostNicScale θ h) (ω (.hostNicSplitG h))
      = PathSample.rxNicBase θ ω h := by
  unfold rxNicBaseK PathSample.rxNicBase
  rw [sigmoidK_eq]
  rfl

theorem hostBlockLoadK_eq (h : H) (m : ℤ) (t : Time) (k : Fin 2) :
    hostBlockLoadK (PathSample.xiOs θ h) (PathSample.xiNet θ h)
      (θ (.hostRegimeParam h HostDraw.pauseLoad m)) (θ (.hostRegimeParam h HostDraw.pauseModulation m))
      (θ (.hostRegimeParam h HostDraw.stormLoad m)) (θ (.hostRegimeParam h HostDraw.stormModulation m))
      (PathSample.hostGP θ h 0 t) (PathSample.hostGP θ h 1 t) (decide (k = 1))
    = PathSample.hostBlockLoad θ h m t k := by
  unfold hostBlockLoadK PathSample.hostBlockLoad
  fin_cases k <;>
    simp [softmaxLoad2K, softmaxLoad, Fin.sum_univ_two, sigmoidK_eq, sDiv, sExp, sAdd,
      sMul, sTanh, s1, AlgScalar.one, AlgScalar.div, AlgScalar.add, AlgScalar.mul,
      WorldScalar.exp, WorldScalar.tanh]

theorem linkBlockLoadK_eq (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    linkBlockLoadK (PathSample.xiPairNet θ i j)
      (θ (.linkRegimeParam i j LinkDraw.pauseLoad m)) (θ (.linkRegimeParam i j LinkDraw.pauseModulation m))
      (θ (.linkRegimeParam i j LinkDraw.outageLoad m)) (θ (.linkRegimeParam i j LinkDraw.outageModulation m))
      (PathSample.linkGP θ i j 0 t) (PathSample.linkGP θ i j 1 t) (decide (k = 1))
    = PathSample.linkBlockLoad θ i j m t k := by
  unfold linkBlockLoadK PathSample.linkBlockLoad
  fin_cases k <;>
    simp [softmaxLoad2K, softmaxLoad, Fin.sum_univ_two, sigmoidK_eq, sDiv, sExp, sAdd,
      sMul, sTanh, s1, AlgScalar.one, AlgScalar.div, AlgScalar.add, AlgScalar.mul,
      WorldScalar.exp, WorldScalar.tanh]

theorem macFailProbK_eq (i j : H) (rel ct sb chb : Time) :
    let m := PathSample.linkRegime θ i j rel
    let stormBoost : ℝ := (if 0 < sb then 1 else 0) + (if 0 < chb then 1 else 0)
    macFailProbK (PathSample.xiPairNet θ i j) (θ (.linkRegimeParam i j LinkDraw.failure m))
      (PathSample.linkGP θ i j 6 rel) (PathSample.chGP θ ct) stormBoost
    = PathSample.macFailProb θ i j rel ct sb chb := by
  unfold macFailProbK PathSample.macFailProb
  simp only [sigmoidK_eq]
  rfl

theorem dropProbK_eq (i j : H) (t : Time) :
    let m := PathSample.linkRegime θ i j t
    dropProbK (PathSample.xiPairNet θ i j) (θ (.linkRegimeParam i j LinkDraw.drop m))
      (θ (.linkRegimeParam i j LinkDraw.dropModulation m)) (PathSample.linkGP θ i j 6 t)
    = PathSample.dropProbAt θ i j t := by
  unfold dropProbK PathSample.dropProbAt
  simp only [sigmoidK_eq]
  rfl

theorem targetLatencyK_eq (t : Time) :
    targetLatencyK (θ (.targetRegimeParam (PathSample.targetRegime θ t)))
    = PathSample.targetLatencyAt θ t := by
  rfl

end ModelEquality

end Unisono.Spec.UnifiedWorldKernel
