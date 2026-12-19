/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunLongRun
public import Unisono.Solutions.Adaptive.MeanRate

/-!
# The average expected cost of a run from the mean rates of its counts

`run_cost_le_of_rates` of `Unisono.Solutions.Adaptive.RunLongRun` bounds the long-run cost of one
run by `runCostRate` at the long-run rates of its counts. This file gives the same bound for the
average expected cost (`CodedSolution.avgExpectedCost`), at the rates at which the means of the
counts grow.

The bound of what accrues in the first `N` seconds is affine in the counts, with coefficients
that are not negative, so its mean is at most the same expression in the means of the counts.

* `fixedPartOf`, `frameRestOf`, `outputRestOf`: the three parts of the bound of
  `run_cost_le_fixedCost_of_step` as functions of the counts, without the credit for the least
  cost of holding a decision.
* `sessionFrameRest_eq_frameRestOf`, `sessionOutputRest_eq_outputRestOf`: the two rests of
  `Unisono.Solutions.Adaptive.RunMaster` are these functions at the counts of the run.
* `meanRateLe_outsideBound`, `meanRateLe_speakerFrameBound`, `meanRateLe_speakerOutputBound`,
  `meanRateLe_fixedPartOf`, `meanRateLe_frameRestOf`, `meanRateLe_outputRestOf`: the mean rates
  of the parts from the mean rates of the counts.
* `coded_avgExpectedCost_le_runCostRate`: if almost surely the cost accrued in the first `N`
  seconds from true time `0` is at most the three parts at counts that depend on the outcome,
  the average expected cost is at most `runCostRate` at the mean rates of the counts.

What this file does not show: the almost sure bound, which `run_cost_le_fixedCost_of_step` gives
for the adaptive algorithm, and the mean rates of the counts.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R}

/-! ## The three parts as functions of the counts -/

/-- **The part of the bound that the comparison with a fixed decision covers, as a function of
the counts** (`fixedPartOf`): twice the cost of the decision `y` for `blocks` capture blocks and
`late r` late records of speaker `r`; `cmax` for the `first` blocks of the first round, for
`adaptTime / blockDur` blocks in each of `rounds` rounds, and for `timers` blocks handed over
since the last timer event at the round ends; and the weight `F` in flight. -/
def fixedPartOf (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) (y : Decision R)
    (cmax blocks first rounds timers F : ℝ) (late : Fin R → ℝ) : ℝ :=
  2 * (blocks * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y
      + ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities) * ∑ r, late r)
    + cmax * first
    + cmax * (rounds * (adaptTime / (ToldConfig.ofTold m).blockDur) + timers)
    + ((((R + 1) * gridSteps : ℕ) : ℝ) + 1) * F

/-- **The remainder of the frame costs as a function of the counts** (`frameRestOf`), for `nr`
rounds, `first` blocks in the first round, `blocks` blocks, and for each speaker `far r` samples
with a far target, `rd r` rounds of its host, and the sums `rt₁ r`, `rt₂ r` over old capture
references. -/
def frameRestOf (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ ρ ε θ δ Λ : ℝ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) (nr : ℕ) (first blocks : ℝ) (far rd rt₁ rt₂ : Fin R → ℝ) : ℝ :=
  δ * ((1 + ε) * ((1 + θ) * (((ToldConfig.ofTold m).capBlock : ℝ) * first
          * ((c.latency : ℝ) * m.targetLatency))
        + ((ToldConfig.ofTold m).capBlock : ℝ) * blocks * shiftBound c θ σ σ₀)
    + (R : ℝ)⁻¹ * ∑ r : Fin R, speakerFrameBound m la c u adaptTime Δ ρ ε Λ (σ r) nr
        (((ToldConfig.ofTold m).capBlock : ℝ) * blocks)
        (outsideBound m la c u adaptTime Δ Λ (σ r) (far r) (rd r) (rt₁ r)) (rt₂ r))

/-- **The remainder of the output costs as a function of the counts** (`outputRestOf`): for each
speaker, `mu r` samples muted for another cause, `low r` samples with a low position, `far r`
with a far target, `rd r` rounds of its host, the sum `rt₁ r` over old capture references,
`wc r` frames missed at the first played sample, and `ns r` samples. -/
def outputRestOf (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ E ρ χ Λ : ℝ)
    (σ : Fin R → ℝ) (mu low far rd rt₁ wc ns : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, speakerOutputBound m la c u adaptTime Δ E ρ χ Λ (σ r)
    (mu r) (low r) 0 (far r) (rd r) (rt₁ r) (wc r) (ns r)

/-- `sessionFrameRest` is `frameRestOf` at the counts of the run. -/
theorem sessionFrameRest_eq_frameRestOf (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ ε θ δ Λ : ℝ) (σ : Fin R → ℝ) (σ₀ : ℝ) (k₀ : ℕ → ℕ) (nr : ℕ)
    (B n : Fin R → ℕ → ℕ) (X : Fin R → ℕ → ℝ) (N : Fin R → ℕ) :
    sessionFrameRest m w la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ k₀ nr B n X N
      = frameRestOf m la c u adaptTime Δ ρ ε θ δ Λ σ σ₀ nr
          (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ 1 : ℝ)
          (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr : ℝ)
          (fun r => (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1) : ℝ))
          (fun r => (runRound m w la c u adaptTime r (n r) (N r + 1) : ℝ))
          (fun r => refAgeTail m w la c u adaptTime r (B r) (n r)
            (fun s => m.rate * Real.exp m.clockTolerance * s
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1))
          (fun r => refAgeTail m w la c u adaptTime r (B r) (n r)
            (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (N r)) := by
  unfold sessionFrameRest frameRestOf
  simp only [Nat.cast_mul]

/-- `sessionOutputRest` is `outputRestOf` at the counts of the run. -/
theorem sessionOutputRest_eq_outputRestOf (m : Told H R) (w : World H R) (la : ℕ+)
    (c : Weights) (u adaptTime Δ E ρ χ Λ : ℝ) (σ : Fin R → ℝ) (B n : Fin R → ℕ → ℕ)
    (X : Fin R → ℕ → ℝ) (N : Fin R → ℕ) (M : ℕ) (Wc : Fin R → ℝ) :
    sessionOutputRest m w la c u adaptTime Δ E ρ χ Λ σ B n X N M Wc
      = outputRestOf m la c u adaptTime Δ E ρ χ Λ σ
          (fun r => (mutedOtherCount m w la c u adaptTime r (B r) (n r) (N r) M : ℝ))
          (fun r => (lowCount (X r) E (N r) : ℝ))
          (fun r => (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1) : ℝ))
          (fun r => (runRound m w la c u adaptTime r (n r) (N r + 1) : ℝ))
          (fun r => refAgeTail m w la c u adaptTime r (B r) (n r)
            (fun s => m.rate * Real.exp m.clockTolerance * s
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1))
          Wc (fun r => (N r : ℝ)) :=
  rfl

/-! ## The mean rates of the parts -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq H] in
/-- **The mean rate of the samples outside the barrier** (`meanRateLe_outsideBound`). -/
theorem meanRateLe_outsideBound (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {Δ Λ σ : ℝ} (hfall : 0 < runFall m c u Δ)
    (hpA : 0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ) {Far Rd RT : ℕ → Ω → ℝ} {φ a : ℝ}
    (hFar : MeanRateLe P Far φ) (hRd : MeanRateLe P Rd 0) (hRT : MeanRateLe P RT a) :
    MeanRateLe P
      (fun N ω => outsideBound m la c u adaptTime Δ Λ σ (Far N ω) (Rd N ω) (RT N ω))
      (outsideRate m la c u adaptTime Δ Λ σ φ a) := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hre : 0 ≤ m.rate * Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).maxLat :=
    mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hmax
  have h := (((hRd.const_mul hre).add ((hFar.add (MeanRateLe.const 1)).const_mul hpA)).add
    hRT).const_mul (inv_nonneg.2 hfall.le)
  refine (h.mono_fun fun N => ae_of_all _ fun ω => le_of_eq ?_).mono (le_of_eq ?_)
  · dsimp only [outsideBound]
    ring
  · unfold outsideRate
    ring

omit [DecidableEq H] [IsProbabilityMeasure P] in
/-- **The mean rate of the frame bound of a speaker** (`meanRateLe_speakerFrameBound`). -/
theorem meanRateLe_speakerFrameBound (m : Told H R) (la : ℕ+) (c : Weights) {u : ℝ}
    (adaptTime : ℝ) {Δ ρ ε Λ : ℝ} (σ : ℝ) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hε : 0 < ε) (hΛ : 0 ≤ Λ) (hfall : 0 ≤ runFall m c u Δ)
    {nr : ℕ → Ω → ℕ} {Nf O RT : ℕ → Ω → ℝ} {νf o a : ℝ}
    (hnr : MeanRateLe P (fun N ω => (nr N ω : ℝ)) 0) (hNf : MeanRateLe P Nf νf)
    (hO : MeanRateLe P O o) (hRT : MeanRateLe P RT a) :
    MeanRateLe P (fun N ω => speakerFrameBound m la c u adaptTime Δ ρ ε Λ σ (nr N ω) (Nf N ω)
        (O N ω) (RT N ω))
      (speakerFrameRate m la c u adaptTime Δ ρ ε Λ σ νf o a) := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hcalm := calmDev_nonneg m c hu hρ hfall
  have hd1 := devCost_nonneg c hε σ hcalm
  have hd2 := devCost_nonneg c hε σ (add_nonneg hcalm hmax)
  have hmm := mismatchBound_one_nonneg m la hu
    (by linarith [abs_nonneg σ] :
      0 ≤ (paramsOfTold m la c u adaptTime).maxLat + |σ| + calmDev m c u Δ ρ)
  have hdA := devAtAge_nonneg m la c adaptTime hu hh hΔ hρ hε hΛ σ
  have h := ((hNf.const_mul hd1).add (hnr.const_mul (mul_nonneg hmm hd2))).add
    (((hO.const_mul hdA).add hRT).const_mul (by norm_num : (0 : ℝ) ≤ 2))
  refine (h.mono_fun fun N => ae_of_all _ fun ω => le_of_eq ?_).mono (le_of_eq ?_)
  · dsimp only [speakerFrameBound]
    rw [mismatchBound_eq_mul]
    ring
  · unfold speakerFrameRate
    ring

omit [DecidableEq H] in
/-- **The mean rate of the output bound of a speaker** (`meanRateLe_speakerOutputBound`),
without the late records. -/
theorem meanRateLe_speakerOutputBound (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {Δ ρ χ Λ : ℝ} (E σ : ℝ) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ) (hρ : 0 ≤ ρ) (hfall : 0 < runFall m c u Δ)
    (hpA : 0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ)
    {Mu Low Far Rd RT Wc Ns : ℕ → Ω → ℝ} {μ φ a ν : ℝ}
    (hMu : MeanRateLe P Mu μ) (hLow : MeanRateLe P Low 0) (hFar : MeanRateLe P Far φ)
    (hRd : MeanRateLe P Rd 0) (hRT : MeanRateLe P RT a) (hWc : MeanRateLe P Wc 0)
    (hNs : MeanRateLe P Ns ν) :
    MeanRateLe P (fun N ω => speakerOutputBound m la c u adaptTime Δ E ρ χ Λ σ (Mu N ω)
        (Low N ω) 0 (Far N ω) (Rd N ω) (RT N ω) (Wc N ω) (Ns N ω))
      (speakerOutputRate m la c u adaptTime Δ E ρ Λ σ μ φ a ν) := by
  have hOB := meanRateLe_outsideBound m la c u adaptTime hfall hpA hFar hRd hRT
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hha : 0 < debtDrain m χ := debtDrain_pos m hκ hχ0
  have hre : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have he0 : 0 ≤ Real.exp m.clockTolerance := (Real.exp_pos _).le
  have two : (0 : ℝ) ≤ 2 := by norm_num
  have hdebt : 0 ≤ (m.rate * Real.exp m.clockTolerance
      * (paramsOfTold m la c u adaptTime).maxLat + debtDrain m χ) / debtDrain m χ :=
    div_nonneg (add_nonneg (mul_nonneg hre hmax) hha.le) hha.le
  have hbad := ((((hMu.add hLow).add (hFar.const_mul two)).add (MeanRateLe.const 2)).add
    (hOB.const_mul two)).add (hRd.const_mul hdebt)
  have hmis := c.missed.coe_nonneg
  have h := (((((hbad.const_mul (badSampleCost_nonneg m c hρ hfall.le)).add
    (hRd.const_mul (mul_nonneg (mul_nonneg hmis hre) hmax))).add
    (((hOB.const_mul hpA).add hRT).const_mul
      (mul_nonneg (mul_nonneg two hmis) (mul_nonneg he0 he0)))).add
    (hWc.const_mul hmis)).add (MeanRateLe.const (c.discontinuities : ℝ))).add
    (hNs.const_mul (mul_nonneg c.roughness.coe_nonneg (sampleRoughnessOfPaceChange_nonneg m u
      (optGainE c m.rate * (E + ρ + runFall m c u Δ) + optGain c m.rate * u))))
  refine (h.mono_fun fun N => ae_of_all _ fun ω => le_of_eq ?_).mono (le_of_eq ?_)
  · dsimp only [speakerOutputBound, badBound, debtBound]
    ring
  · unfold speakerOutputRate
    ring

variable {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ}

omit [DecidableEq H] in
/-- **The mean rate of the part that the comparison covers** (`meanRateLe_fixedPartOf`). -/
theorem meanRateLe_fixedPartOf (hT : 0 ≤ adaptTime)
    (hbd : 0 < (ToldConfig.ofTold m).blockDur) {cmax : ℝ} (hcmax0 : 0 ≤ cmax) (y : Decision R)
    {Blocks First Rounds Timers F : ℕ → Ω → ℝ} {Late : Fin R → ℕ → Ω → ℝ} {βU : ℝ}
    {q : Fin R → ℝ} (hβU : MeanRateLe P Blocks βU) (hfirst : MeanRateLe P First 0)
    (hrounds : MeanRateLe P Rounds 0) (htimers : MeanRateLe P Timers 0)
    (hFr : MeanRateLe P F 0) (hlate : ∀ r, MeanRateLe P (Late r) (q r)) :
    MeanRateLe P (fun N ω => fixedPartOf m la c u adaptTime y cmax (Blocks N ω) (First N ω)
        (Rounds N ω) (Timers N ω) (F N ω) fun r => Late r N ω)
      (2 * (holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y * βU
        + ((paramsOfTold m la c u adaptTime).weights.missed
          + (paramsOfTold m la c u adaptTime).weights.discontinuities) * ∑ r, q r)) := by
  have hhold := holdCost_nonneg m la c u adaptTime y
  have hK0 : (0 : ℝ) ≤ (((R + 1) * gridSteps : ℕ) : ℝ) + 1 :=
    add_nonneg (Nat.cast_nonneg _) zero_le_one
  have h := (((((hβU.const_mul hhold).add ((MeanRateLe.sum Finset.univ fun r _ =>
    hlate r).const_mul (lateWeight_nonneg m la c u adaptTime))).const_mul
    (by norm_num : (0 : ℝ) ≤ 2)).add (hfirst.const_mul hcmax0)).add
    (((hrounds.const_mul (div_nonneg hT hbd.le)).add htimers).const_mul hcmax0)).add
    (hFr.const_mul hK0)
  refine (h.mono_fun fun N => ae_of_all _ fun ω => le_of_eq ?_).mono (le_of_eq (by ring))
  dsimp only [fixedPartOf]
  ring

omit [DecidableEq H] in
/-- **The mean rate of the remainder of the frame costs** (`meanRateLe_frameRestOf`). -/
theorem meanRateLe_frameRestOf (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ) (htl : 0 ≤ m.targetLatency)
    {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ) (σ : Fin R → ℝ) (σ₀ : ℝ)
    {nr : ℕ → Ω → ℕ} {First Blocks : ℕ → Ω → ℝ} {Far Rd RT₁ RT₂ : Fin R → ℕ → Ω → ℝ}
    {βU : ℝ} {φ a₁ a₂ : Fin R → ℝ} (hnr : MeanRateLe P (fun N ω => (nr N ω : ℝ)) 0)
    (hfirst : MeanRateLe P First 0) (hβU : MeanRateLe P Blocks βU)
    (hfar : ∀ r, MeanRateLe P (Far r) (φ r)) (hrd : ∀ r, MeanRateLe P (Rd r) 0)
    (hage₁ : ∀ r, MeanRateLe P (RT₁ r) (a₁ r)) (hage₂ : ∀ r, MeanRateLe P (RT₂ r) (a₂ r)) :
    MeanRateLe P (fun N ω => frameRestOf m la c u adaptTime Δ ρ ε θ δ Λ σ σ₀ (nr N ω)
        (First N ω) (Blocks N ω) (fun r => Far r N ω) (fun r => Rd r N ω)
        (fun r => RT₁ r N ω) fun r => RT₂ r N ω)
      (δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU * shiftBound c θ σ σ₀)
        + (R : ℝ)⁻¹ * ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
            (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
            (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r))) := by
  have hpA := fun r => potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)
  have hNf : MeanRateLe P (fun N ω => ((ToldConfig.ofTold m).capBlock : ℝ) * Blocks N ω)
      (((ToldConfig.ofTold m).capBlock : ℝ) * βU) := hβU.const_mul (Nat.cast_nonneg _)
  have hsum := MeanRateLe.sum Finset.univ fun r _ =>
    meanRateLe_speakerFrameBound m la c adaptTime (σ r) hu hh hΔ hρ hε hΛ hfall.le hnr hNf
      (meanRateLe_outsideBound m la c u adaptTime hfall (hpA r) (hfar r) (hrd r) (hage₁ r))
      (hage₂ r)
  have hk1 : 0 ≤ (1 + θ) * (((ToldConfig.ofTold m).capBlock : ℝ)
      * ((c.latency : ℝ) * m.targetLatency)) :=
    mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg c.latency.coe_nonneg htl))
  have h := ((((hfirst.const_mul hk1).add (hNf.const_mul
    (shiftBound_nonneg c hθ σ σ₀))).const_mul (by linarith : (0 : ℝ) ≤ 1 + ε)).add
    (hsum.const_mul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)))).const_mul hδ0
  refine (h.mono_fun fun N => ae_of_all _ fun ω => le_of_eq ?_).mono (le_of_eq ?_)
  · dsimp only [frameRestOf]
    ring
  · ring

omit [DecidableEq H] in
/-- **The mean rate of the remainder of the output costs** (`meanRateLe_outputRestOf`). -/
theorem meanRateLe_outputRestOf (hh : 0 < optGainE c m.rate)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ)
    (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ) (σ : Fin R → ℝ)
    {Mu Low Far Rd RT₁ Wc Ns : Fin R → ℕ → Ω → ℝ} {ν : ℝ} {φ μ a₁ : Fin R → ℝ}
    (hmuted : ∀ r, MeanRateLe P (Mu r) (μ r)) (hlow : ∀ r, MeanRateLe P (Low r) 0)
    (hfar : ∀ r, MeanRateLe P (Far r) (φ r)) (hrd : ∀ r, MeanRateLe P (Rd r) 0)
    (hage₁ : ∀ r, MeanRateLe P (RT₁ r) (a₁ r)) (hWc : ∀ r, MeanRateLe P (Wc r) 0)
    (hNs : ∀ r, MeanRateLe P (Ns r) ν) :
    MeanRateLe P (fun N ω => outputRestOf m la c u adaptTime Δ E ρ χ Λ σ (fun r => Mu r N ω)
        (fun r => Low r N ω) (fun r => Far r N ω) (fun r => Rd r N ω) (fun r => RT₁ r N ω)
        (fun r => Wc r N ω) fun r => Ns r N ω)
      ((R : ℝ)⁻¹
        * ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r) (a₁ r) ν) := by
  have hsum := MeanRateLe.sum Finset.univ fun r _ =>
    meanRateLe_speakerOutputBound m la c u adaptTime E (σ r) hκ hχ0 hρ hfall
      (potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)) (hmuted r) (hlow r) (hfar r)
      (hrd r) (hage₁ r) (hWc r) (hNs r)
  exact (hsum.const_mul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R))).mono_fun fun N =>
    ae_of_all _ fun ω => le_of_eq rfl

end Mean

/-! ## The average expected cost -/

section Cost

variable {Ω Msg : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {world : Ω → World H R} {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ}

/-- **The average expected cost from the mean rates of the counts**
(`coded_avgExpectedCost_le_runCostRate`). Let almost surely the cost that a coded solution
accrues in the first `N` seconds from a true time `t₀` be at most `C` times `fixedPartOf`,
plus `frameRestOf` and `outputRestOf`, at counts that depend on `N` and on the outcome, and let
the cost accrued before true time `t₀` have a finite upper integral. Let the means of the blocks
grow at rate at most `βU`, of the records late at the decision `y` at rate `q r`, of the samples
with a far target at rate `φ r`, of the samples muted for another cause at rate `μ r`, of the sums
over old capture references at rates `a₁ r` and `a₂ r`, of the samples at rate `ν`, and the
means of the other counts at rate `0`. Then the average expected cost is at most `runCostRate`
at these rates, without the credit for the least cost of holding a decision. -/
theorem coded_avgExpectedCost_le_runCostRate (τ : CodedSolution H R Msg) (t₀ : Time)
    (h0 : upperLintegral P (fun ω => (world ω).accruedCost (τ.plays (world ω) la) c t₀) ≠ ⊤)
    (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ)
    (hT : 0 ≤ adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {cmax : ℝ} (hcmax0 : 0 ≤ cmax) (y : Decision R) {C : ℝ}
    (hC : 0 ≤ C) {Rounds : ℕ → Ω → ℕ} {Blocks First Timers F : ℕ → Ω → ℝ}
    {Late Far Rd Mu Low RT₁ RT₂ Wc Ns : Fin R → ℕ → Ω → ℝ}
    (hpath : ∀ᵐ ω ∂P, ∀ N : ℕ,
      (world ω).alignedAccruedCost (τ.plays (world ω) la) c t₀ (N : ℝ)
        ≤ ENNReal.ofReal (C * fixedPartOf m la c u adaptTime y cmax (Blocks N ω) (First N ω)
              (Rounds N ω) (Timers N ω) (F N ω) (fun r => Late r N ω)
          + max 0 (frameRestOf m la c u adaptTime Δ ρ ε θ δ Λ σ σ₀ (Rounds N ω + 1) (First N ω)
              (Blocks N ω) (fun r => Far r N ω) (fun r => Rd r N ω) (fun r => RT₁ r N ω)
              fun r => RT₂ r N ω)
          + max 0 (outputRestOf m la c u adaptTime Δ E ρ χ Λ σ (fun r => Mu r N ω)
              (fun r => Low r N ω) (fun r => Far r N ω) (fun r => Rd r N ω)
              (fun r => RT₁ r N ω) (fun r => Wc r N ω) fun r => Ns r N ω)))
    {βU ν : ℝ} {q φ μ a₁ a₂ : Fin R → ℝ} (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν) (hq : ∀ r, 0 ≤ q r)
    (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hβU : MeanRateLe P Blocks βU) (hfirst : MeanRateLe P First 0)
    (hrounds : MeanRateLe P (fun N ω => (Rounds N ω : ℝ)) 0)
    (htimers : MeanRateLe P Timers 0) (hFr : MeanRateLe P F 0)
    (hlate : ∀ r, MeanRateLe P (Late r) (q r)) (hfar : ∀ r, MeanRateLe P (Far r) (φ r))
    (hrd : ∀ r, MeanRateLe P (Rd r) 0) (hmuted : ∀ r, MeanRateLe P (Mu r) (μ r))
    (hlow : ∀ r, MeanRateLe P (Low r) 0) (hage₁ : ∀ r, MeanRateLe P (RT₁ r) (a₁ r))
    (hage₂ : ∀ r, MeanRateLe P (RT₂ r) (a₂ r)) (hWc : ∀ r, MeanRateLe P (Wc r) 0)
    (hNs : ∀ r, MeanRateLe P (Ns r) ν) :
    τ.avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C 0 βU 0 ν
          q φ μ a₁ a₂) := by
  have hnr : MeanRateLe P (fun N ω => ((Rounds N ω + 1 : ℕ) : ℝ)) 0 :=
    ((hrounds.add (MeanRateLe.const 1)).mono_fun fun N => ae_of_all _ fun ω =>
      le_of_eq (by simp)).mono (by norm_num)
  have hIN := meanRateLe_fixedPartOf (la := la) (c := c) (u := u) hT hbd hcmax0 y hβU hfirst
    hrounds htimers hFr hlate
  have hFR := meanRateLe_frameRestOf (la := la) (adaptTime := adaptTime) hu hh hΔ hρ hΛ hfall
    htl hθ hε hδ0 σ σ₀ hnr hfirst hβU hfar hrd hage₁ hage₂
  have hOR := meanRateLe_outputRestOf (la := la) (adaptTime := adaptTime) (E := E) hh hκ hχ0
    hΔ hρ hΛ hfall σ hmuted hlow hfar hrd hage₁ hWc hNs
  have hg0 := runCostRate_nonneg (m := m) (la := la) (adaptTime := adaptTime) (Λ := Λ) E hu hh
    hΔ hρ hΛ hfall hθ hε hδ0 σ σ₀ y (holdCost_nonneg m la c u adaptTime y) le_rfl hβU0 hν hq hφ
    hμ ha₁ ha₂ hC
  refine coded_avgExpectedCost_le_of_meanRateLe τ la c t₀ h0 hg0 hpath
    ((((hIN.const_mul hC).add hFR.max_zero).add hOR.max_zero).mono (le_of_eq ?_))
  unfold runCostRate
  ring

/-- **The long-run cost rate with an arbitrary `heldAndLate` mean rate `Hrate`**
(`runCostRateOfHeld`): replaces the `FollowLeader` `2×` term inside `runCostRate` by `Hrate`, so
tighter stochastic bounds (such as `DirectLocalBound`) plug into the identical rest terms. -/
def runCostRateOfHeld (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ E ρ ε θ δ Λ : ℝ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) (C Hrate βU ν : ℝ) (φ μ a₁ a₂ : Fin R → ℝ) : ℝ :=
  C * Hrate
    + δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU * shiftBound c θ σ σ₀)
      + (R : ℝ)⁻¹ * ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
          (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
          (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r))
    + (R : ℝ)⁻¹ * ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r) (a₁ r) ν

omit [DecidableEq H] in
theorem runCostRateOfHeld_nonneg (E : ℝ) (hu0 : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ) {θ ε δ : ℝ} (hθ : 0 < θ)
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (σ : Fin R → ℝ) (σ₀ : ℝ) {C Hrate βU ν : ℝ}
    {φ μ a₁ a₂ : Fin R → ℝ} (hC : 0 ≤ C) (hH : 0 ≤ Hrate) (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν)
    (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r) :
    0 ≤ runCostRateOfHeld m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ C Hrate βU ν φ μ a₁ a₂ := by
  have h1 : 0 ≤ C * Hrate := mul_nonneg hC hH
  have hNf : 0 ≤ ((ToldConfig.ofTold m).capBlock : ℝ) * βU :=
    mul_nonneg (Nat.cast_nonneg _) hβU0
  have h2 : 0 ≤ δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU
        * shiftBound c θ σ σ₀)
      + (R : ℝ)⁻¹ * ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
          (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
          (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r)) :=
    mul_nonneg hδ0 (add_nonneg
      (mul_nonneg (by linarith) (mul_nonneg hNf (shiftBound_nonneg c hθ σ σ₀)))
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ =>
        speakerFrameRate_nonneg m la c adaptTime (σ r) hu0 hh hΔ hρ0 hε hΛ hfall.le hNf
          (outsideRate_nonneg m la c u adaptTime hfall
            (potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)) (hφ r) (ha₁ r)) (ha₂ r))))
  have h3 : 0 ≤ (R : ℝ)⁻¹
      * ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r) (a₁ r) ν :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ =>
      speakerOutputRate_nonneg m la c u adaptTime E (σ r) hρ0 hfall
        (potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)) (hμ r) (hφ r) (ha₁ r) hν)
  unfold runCostRateOfHeld; linarith

/-- **Average expected cost from a direct mean-rate bound `Hrate` on `heldAndLate`**
(`coded_avgExpectedCost_le_runCostRateOfHeld`). -/
theorem coded_avgExpectedCost_le_runCostRateOfHeld (τ : CodedSolution H R Msg) (t₀ : Time)
    (h0 : upperLintegral P (fun ω => (world ω).accruedCost (τ.plays (world ω) la) c t₀) ≠ ⊤)
    (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {C : ℝ} (hC : 0 ≤ C) {Rounds : ℕ → Ω → ℕ}
    {Held Blocks First : ℕ → Ω → ℝ}
    {Far Rd Mu Low RT₁ RT₂ Wc Ns : Fin R → ℕ → Ω → ℝ}
    (hpath : ∀ᵐ ω ∂P, ∀ N : ℕ,
      (world ω).alignedAccruedCost (τ.plays (world ω) la) c t₀ (N : ℝ)
        ≤ ENNReal.ofReal (C * Held N ω
          + max 0 (frameRestOf m la c u adaptTime Δ ρ ε θ δ Λ σ σ₀ (Rounds N ω + 1) (First N ω)
              (Blocks N ω) (fun r => Far r N ω) (fun r => Rd r N ω) (fun r => RT₁ r N ω)
              fun r => RT₂ r N ω)
          + max 0 (outputRestOf m la c u adaptTime Δ E ρ χ Λ σ (fun r => Mu r N ω)
              (fun r => Low r N ω) (fun r => Far r N ω) (fun r => Rd r N ω)
              (fun r => RT₁ r N ω) (fun r => Wc r N ω) fun r => Ns r N ω)))
    {Hrate βU ν : ℝ} {φ μ a₁ a₂ : Fin R → ℝ} (hH0 : 0 ≤ Hrate) (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν)
    (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hHeld : MeanRateLe P Held Hrate) (hβU : MeanRateLe P Blocks βU)
    (hfirst : MeanRateLe P First 0) (hrounds : MeanRateLe P (fun N ω => (Rounds N ω : ℝ)) 0)
    (hfar : ∀ r, MeanRateLe P (Far r) (φ r)) (hrd : ∀ r, MeanRateLe P (Rd r) 0)
    (hmuted : ∀ r, MeanRateLe P (Mu r) (μ r)) (hlow : ∀ r, MeanRateLe P (Low r) 0)
    (hage₁ : ∀ r, MeanRateLe P (RT₁ r) (a₁ r)) (hage₂ : ∀ r, MeanRateLe P (RT₂ r) (a₂ r))
    (hWc : ∀ r, MeanRateLe P (Wc r) 0) (hNs : ∀ r, MeanRateLe P (Ns r) ν) :
    τ.avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRateOfHeld m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ C Hrate βU ν
          φ μ a₁ a₂) := by
  have hnr : MeanRateLe P (fun N ω => ((Rounds N ω + 1 : ℕ) : ℝ)) 0 :=
    ((hrounds.add (MeanRateLe.const 1)).mono_fun fun N => ae_of_all _ fun ω =>
      le_of_eq (by simp)).mono (by norm_num)
  have hFR := meanRateLe_frameRestOf (la := la) (adaptTime := adaptTime) hu hh hΔ hρ hΛ hfall
    htl hθ hε hδ0 σ σ₀ hnr hfirst hβU hfar hrd hage₁ hage₂
  have hOR := meanRateLe_outputRestOf (la := la) (adaptTime := adaptTime) (E := E) hh hκ hχ0
    hΔ hρ hΛ hfall σ hmuted hlow hfar hrd hage₁ hWc hNs
  have hg0 := runCostRateOfHeld_nonneg (m := m) (la := la) (adaptTime := adaptTime) (Λ := Λ) E
    hu hh hΔ hρ hΛ hfall hθ hε hδ0 σ σ₀ hC hH0 hβU0 hν hφ hμ ha₁ ha₂
  refine coded_avgExpectedCost_le_of_meanRateLe τ la c t₀ h0 hg0 hpath
    ((((hHeld.const_mul hC).add hFR.max_zero).add hOR.max_zero).mono (le_of_eq ?_))
  unfold runCostRateOfHeld; ring

end Cost

end Unisono.Solutions.Adaptive
