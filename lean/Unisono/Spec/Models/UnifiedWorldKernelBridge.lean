/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldKernel
public import Unisono.Spec.Models.UnifiedWorld

/-!
# Machine-Checked Bridge Between `UnifiedWorldKernel` and `UnifiedWorld`

Instantiates `WorldScalar ℝ` and proves every formula in `UnifiedWorldKernel` agrees identically
with the corresponding definition in `Unisono.Spec.Models.UnifiedWorld`, guaranteeing that the
native Lean simulator (`lean/UnifiedEval.lean`, instantiated at `K = Float`) uses the exact same
model formulas and constants as all formal Lean theorems.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorldKernel

open Unisono.Spec Unisono.Spec.GenerativeWorld Unisono.Spec.UnifiedWorld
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

theorem macRetryBackoffK_eq (p u : ℝ) : macRetryBackoffK p u = macRetryBackoff p u := by
  unfold macRetryBackoffK macRetryBackoff
  have hlt : ∀ a b : ℝ, AlgScalar.lt a b = decide (a < b) := fun _ _ => rfl
  simp only [hlt, decide_eq_true_eq, sMul, sQ_real, s1, s0, AlgScalar.mul, AlgScalar.one,
    AlgScalar.zero, Int.cast_ofNat, Nat.cast_one, div_one]
  have hp2 : p * p = p ^ 2 := by ring
  have hp3 : p ^ 2 * p = p ^ 3 := by ring
  have hp4 : p ^ 3 * p = p ^ 4 := by ring
  rw [hp2, hp3, hp4]

section ModelEquality

variable {H : Type} {R : ℕ} (θ : HyperPaths H R) (ω : DynPaths H R)

theorem xiNetK_eq (h : H) :
    xiNetK (θ .xiGlobalNet) (θ (.xiHostNet h)) = PathSample.xiNet θ h := by
  unfold xiNetK PathSample.xiNet; simp [sAdd, sMul, sQ_real, AlgScalar.add, AlgScalar.mul]

theorem baseRttK_eq [DecidableEq H] {i j : H} (hne : i ≠ j) :
    baseRttK (xiPairNet θ i j) (θ (.xiPairRoute (pairOf i j hne)))
      (θ (.pairBaseRttG (pairOf i j hne)))
    = PathSample.baseRtt θ i j := by
  unfold baseRttK PathSample.baseRtt
  rw [dite_eq_right hne, logNormK_eq]
  simp [sAdd, sMul, sLog, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.log]

theorem splitSpreadK_eq [DecidableEq H] {i j : H} (hne : i ≠ j) :
    splitSpreadK (xiPairNet θ i j) (θ (.xiPairRoute (pairOf i j hne)))
      (θ (.pairSplitSpreadG (pairOf i j hne)))
    = PathSample.splitSpread θ i j := by
  unfold splitSpreadK PathSample.splitSpread
  rw [dite_eq_right hne]; dsimp only
  rw [sigmoidK_eq]
  have harg : (sAdd (sAdd (sQ (-6) 5) (sMul (sQ 7 5)
        (sAdd (xiPairNet θ i j) (sMul (sQ 2 5) (θ (.xiPairRoute (pairOf i j hne)))))))
      (sMul (sQ 3 10) (θ (.pairSplitSpreadG (pairOf i j hne)))) : ℝ)
      = -6 / 5 + 7 / 5 * (xiPairNet θ i j + 2 / 5 * θ (.xiPairRoute (pairOf i j hne)))
        + 3 / 10 * θ (.pairSplitSpreadG (pairOf i j hne)) := by
    simp only [sAdd, sMul, sQ_real, AlgScalar.add, AlgScalar.mul]; ring
  rw [harg]; simp [sMul, sQ_real, AlgScalar.mul]

theorem hostNicScaleK_eq (h : H) :
    hostNicScaleK (PathSample.xiNet θ h) (θ (.hostNicScaleG h))
      = PathSample.hostNicScale θ h := by
  unfold hostNicScaleK PathSample.hostNicScale
  rw [logNormK_eq]
  simp [sAdd, sMul, sLog, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.log]

theorem txNicBaseK_eq (h : H) :
    txNicBaseK (PathSample.hostNicScale θ h) (ω (.hostNicSplitG h))
      = PathSample.txNicBase θ ω h := by
  unfold txNicBaseK PathSample.txNicBase
  rw [sigmoidK_eq]
  simp [sMul, sQ_real, AlgScalar.mul]

theorem rxNicBaseK_eq (h : H) :
    rxNicBaseK (PathSample.hostNicScale θ h) (ω (.hostNicSplitG h))
      = PathSample.rxNicBase θ ω h := by
  unfold rxNicBaseK PathSample.rxNicBase
  rw [sigmoidK_eq]
  have h1 : (sMul (sQ (-1) 2) (ω (.hostNicSplitG h)) : ℝ) = -(1 / 2) * ω (.hostNicSplitG h) := by
    simp only [sMul, sQ_real, AlgScalar.mul]; ring
  rw [h1]; simp [sMul, sQ_real, AlgScalar.mul]

theorem hostBlockLoadK_eq (h : H) (m : ℤ) (t : Time) (k : Fin 2) :
    hostBlockLoadK (PathSample.xiOs θ h) (PathSample.xiNet θ h)
      (θ (.hostRegimeParam h 0 m)) (θ (.hostRegimeParam h 1 m))
      (θ (.hostRegimeParam h 2 m)) (θ (.hostRegimeParam h 3 m))
      (PathSample.hostGP θ h 0 t) (PathSample.hostGP θ h 1 t) (decide (k = 1))
    = PathSample.hostBlockLoad θ h m t k := by
  unfold hostBlockLoadK PathSample.hostBlockLoad
  have ha0 : sAdd (sAdd (sAdd (sQ (-7) 1) (sMul (sQ 3 2) (xiOs θ h)))
        (sMul (sQ 2 5) (θ (.hostRegimeParam h 0 m))))
      (sMul (sigmoidK (sMul (sQ 1 2) (θ (.hostRegimeParam h 1 m))))
        (sTanh (hostGP θ h 0 t)))
      = (-7 + (3 / 2) * xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (hostGP θ h 0 t) := by
    rw [sigmoidK_eq]
    simp [sAdd, sMul, sTanh, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.tanh]
  have ha1 : sAdd (sAdd (sAdd (sQ (-65) 10) (sMul (sQ 2 1) (xiNet θ h)))
        (sMul (sQ 2 5) (θ (.hostRegimeParam h 2 m))))
      (sMul (sigmoidK (sMul (sQ 1 2) (θ (.hostRegimeParam h 3 m))))
        (sTanh (hostGP θ h 1 t)))
      = (-65 / 10 + 2 * xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (hostGP θ h 1 t) := by
    rw [sigmoidK_eq]
    simp [sAdd, sMul, sTanh, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.tanh]
  have hs := softmaxLoad2K_eq (fun j : Fin 2 =>
    if j = 0 then (-7 + (3 / 2) * xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (hostGP θ h 0 t)
    else (-65 / 10 + 2 * xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (hostGP θ h 1 t)) k
  simp only [↓reduceIte, one_ne_zero] at hs
  dsimp only; rw [ha0, ha1, hs]; simp [sMul, sQ_real, AlgScalar.mul]

theorem linkBlockLoadK_eq (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    linkBlockLoadK (PathSample.xiPairNet θ i j)
      (θ (.linkRegimeParam i j 0 m)) (θ (.linkRegimeParam i j 1 m))
      (θ (.linkRegimeParam i j 2 m)) (θ (.linkRegimeParam i j 3 m))
      (PathSample.linkGP θ i j 0 t) (PathSample.linkGP θ i j 1 t) (decide (k = 1))
    = PathSample.linkBlockLoad θ i j m t k := by
  unfold linkBlockLoadK PathSample.linkBlockLoad
  have ha0 : sAdd (sAdd (sAdd (sQ (-6) 1) (sMul (sQ 7 5) (xiPairNet θ i j)))
        (sMul (sQ 2 5) (θ (.linkRegimeParam i j 0 m))))
      (sMul (sigmoidK (sMul (sQ 1 2) (θ (.linkRegimeParam i j 1 m))))
        (sTanh (linkGP θ i j 0 t)))
      = (-6 + (7 / 5) * xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m)) * Real.tanh (linkGP θ i j 0 t) := by
    rw [sigmoidK_eq]
    simp [sAdd, sMul, sTanh, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.tanh]
  have ha1 : sAdd (sAdd (sAdd (sQ (-7) 1) (sMul (sQ 2 1) (xiPairNet θ i j)))
        (sMul (sQ 2 5) (θ (.linkRegimeParam i j 2 m))))
      (sMul (sigmoidK (sMul (sQ 1 2) (θ (.linkRegimeParam i j 3 m))))
        (sTanh (linkGP θ i j 1 t)))
      = (-7 + 2 * xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m)) * Real.tanh (linkGP θ i j 1 t) := by
    rw [sigmoidK_eq]
    simp [sAdd, sMul, sTanh, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.tanh]
  have hs := softmaxLoad2K_eq (fun l : Fin 2 =>
    if l = 0 then (-6 + (7 / 5) * xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m)) * Real.tanh (linkGP θ i j 0 t)
    else (-7 + 2 * xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m)) * Real.tanh (linkGP θ i j 1 t)) k
  simp only [↓reduceIte, one_ne_zero] at hs
  dsimp only; rw [ha0, ha1, hs]; simp [sMul, sQ_real, AlgScalar.mul]

theorem macFailProbK_eq (i j : H) (rel ct sb chb : Time) :
    let m := PathSample.linkRegime θ i j rel
    let stormBoost : ℝ := (if 0 < sb then 1 else 0) + (if 0 < chb then 1 else 0)
    macFailProbK (PathSample.xiPairNet θ i j) (θ (.linkRegimeParam i j 28 m))
      (PathSample.linkGP θ i j 6 rel) (PathSample.chGP θ ct) stormBoost
    = PathSample.macFailProb θ i j rel ct sb chb := by
  intro m stormBoost
  unfold macFailProbK PathSample.macFailProb
  rw [sigmoidK_eq]
  simp [sAdd, sMul, sTanh, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.tanh, m, stormBoost]

theorem dropProbK_eq (i j : H) (t : Time) :
    let m := PathSample.linkRegime θ i j t
    dropProbK (PathSample.xiPairNet θ i j) (θ (.linkRegimeParam i j 26 m))
      (θ (.linkRegimeParam i j 27 m)) (PathSample.linkGP θ i j 6 t)
    = PathSample.dropProbAt θ i j t := by
  intro m
  unfold dropProbK PathSample.dropProbAt
  rw [sigmoidK_eq, sigmoidK_eq]
  simp [sAdd, sMul, sTanh, sQ_real, AlgScalar.add, AlgScalar.mul, WorldScalar.tanh, m]

theorem targetLatencyK_eq (t : Time) :
    targetLatencyK (θ (.targetRegimeParam 0 (PathSample.targetRegime θ t)))
    = PathSample.targetLatencyAt θ t := by
  unfold targetLatencyK targetLogSpreadK PathSample.targetLatencyAt
  rw [logNormK_eq]
  simp [sLog, sQ_real, WorldScalar.log]

end ModelEquality

end Unisono.Spec.UnifiedWorldKernel
