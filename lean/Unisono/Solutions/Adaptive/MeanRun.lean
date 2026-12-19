/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunStepRates
public import Unisono.Solutions.Adaptive.MeanMaster

/-!
# What the adaptive algorithm accrues in its first seconds, as a function of its counts

`coded_avgExpectedCost_le_runCostRate` of `Unisono.Solutions.Adaptive.MeanMaster` asks, for almost
every outcome, for a bound of the cost accrued in the first `N` seconds by `fixedPartOf`,
`frameRestOf` and `outputRestOf` at counts of the run. This file gives that bound for the adaptive
algorithm at any step of the run that covers the first `N` seconds.

* `run_aligned_le_parts`: `run_cost_le_fixedCost_of_step` for the session of the first `t`
  seconds from true time `0`, in terms of the three functions of the counts, and without the
  credit for the least cost of holding a decision.

* `adaptive_avgExpectedCost_le_runCostRate`: in a random world, the average expected cost of
  the adaptive algorithm is at most `runCostRate` at the rates at which the means of its counts
  grow, the counts taken at steps and sample counts that cover the first seconds in almost every
  outcome.

What this file does not show: the mean rates of the counts, and that the cost accrued before
true time `0` has a finite mean.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The cost of the first seconds of the algorithm as a function of its counts**
(`run_aligned_le_parts`). Take a step `s` of the run by which a block is captured, let the
frames captured in `[t₀, t₀ + t)` belong to the blocks captured by step `s`, and let `N r`
samples of each speaker cover those seconds, with requests handled before step `s`, as
`run_cost_le_fixedCost_of_step` asks. Then the cost accrued in `[t₀, t₀ + t)` is at most `C`
times `fixedPartOf`, plus `frameRestOf` and `outputRestOf`, at: the blocks captured by step `s`, the
blocks of the first round, the rounds of the sender, the blocks handed over since the last timer
event at the round ends, a bound `F` of the weight in flight, the records late at the fixed
decision `y`, and the counts of the samples below `N r`. -/
theorem run_aligned_le_parts (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : ∀ r, RunRequests m w la c u adaptTime r (B r) (n r)) (hu1 : u < 1)
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hEρ : E ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime w la s)
    (hT : 0 ≤ adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur) {s : ℕ}
    (hpos : 0 < senderBlocks m w la c u adaptTime s)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (t₀ t : Time)
    (hI : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      j < (ToldConfig.ofTold m).capBlock * senderBlocks m w la c u adaptTime s)
    (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {N : Fin R → ℕ}
    (hN : ∀ r, outIndexBefore hw hd r (t₀ + t) + 2 ≤ N r)
    (hM : ∀ r, ∀ k < N r, n r k + 1 ≤ s)
    (hK : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t ∧ x ≤ (j : ℝ)) → k < N r)
    {F cmax : ℝ}
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (hF : ∀ e ≤ senderRound m w la c u adaptTime s + 1,
      (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime s) s
        (senderRound m w la c u adaptTime s + 1)).inFlight e ≤ F)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities)) :
    w.alignedAccruedCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
      ≤ ENNReal.ofReal (C * fixedPartOf m la c u adaptTime y cmax
            (senderBlocks m w la c u adaptTime s) (roundBlocks m w la c u adaptTime s 1)
            (senderRound m w la c u adaptTime s)
            (∑ e ∈ Finset.range (senderRound m w la c u adaptTime s),
              (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                (roundEnds m w la c u adaptTime s (e + 1)) : ℝ)) F
            (fun r => (((netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
              r).filter fun x => blockLateAt
                (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
                (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
        + max 0 (frameRestOf m la c u adaptTime Δ ρ ε θ δ Λ σ σ₀
            (senderRound m w la c u adaptTime s + 1) (roundBlocks m w la c u adaptTime s 1)
            (senderBlocks m w la c u adaptTime s)
            (fun r => (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1) : ℝ))
            (fun r => (runRound m w la c u adaptTime r (n r) (N r + 1) : ℝ))
            (fun r => refAgeTail m w la c u adaptTime r (B r) (n r)
              (fun s => m.rate * Real.exp m.clockTolerance * s
                + potentialCap m la c u adaptTime Δ
                  ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1))
            (fun r => refAgeTail m w la c u adaptTime r (B r) (n r)
              (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (N r)))
        + max 0 (outputRestOf m la c u adaptTime Δ E ρ χ Λ σ
            (fun r => (mutedOtherCount m w la c u adaptTime r (B r) (n r) (N r) s : ℝ))
            (fun r => (lowCount (X r) E (N r) : ℝ))
            (fun r => (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1) : ℝ))
            (fun r => (runRound m w la c u adaptTime r (n r) (N r + 1) : ℝ))
            (fun r => refAgeTail m w la c u adaptTime r (B r) (n r)
              (fun s => m.rate * Real.exp m.clockTolerance * s
                + potentialCap m la c u adaptTime Δ
                  ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1))
            (fun r => ((windowFirstMiss
              ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
              (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)) : ℕ) : ℝ))
            fun r => (N r : ℝ))) := by
  have hlast := roundBlocks_last m w la c u adaptTime s
  have hC : 0 ≤ C := le_trans (by
    have := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)
    positivity) hCα
  have h := run_cost_le_fixedCost_of_step (E := E) hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0
    hEρ hρ hρr hmild hpass hT hbd hpos htl hθ hε hδ0 σ σ₀ hX hΛ t₀ t
    (by simpa only [hlast] using hI) hδ htgt (N := N) hN hM hK
    le_rfl (holdCost_nonneg m la c u adaptTime) hcmax hF y hCα hCβ
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlast' : stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (roundEnds m w la c u adaptTime s) (senderRound m w la c u adaptTime s + 1)
      = senderBlocks m w la c u adaptTime s := hlast
  rw [sessionFrameRest_eq_frameRestOf, sessionOutputRest_eq_outputRestOf]
  simp only [hlast']
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hC) le_rfl) le_rfl
  have h1 : ((roundBlocks m w la c u adaptTime s 1 : ℝ)
      - roundBlocks m w la c u adaptTime s 0)
        * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
          (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (roundEnds m w la c u adaptTime s) 0)
      ≤ cmax * (roundBlocks m w la c u adaptTime s 1 : ℝ) := by
    have h0 : (roundBlocks m w la c u adaptTime s 0 : ℝ) = 0 := by
      exact_mod_cast rfl
    rw [h0, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hcmax _) (Nat.cast_nonneg _)
  unfold fixedPartOf fixedCost
  linarith

omit [DecidableEq H] in
/-- `outputRestOf` grows with the frames missed at the first played sample. -/
theorem outputRestOf_le_of_wc_le (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ χ Λ : ℝ) (σ : Fin R → ℝ) (mu low far rd rt₁ ns : Fin R → ℝ)
    {wc wc' : Fin R → ℝ} (h : ∀ r, wc r ≤ wc' r) :
    outputRestOf m la c u adaptTime Δ E ρ χ Λ σ mu low far rd rt₁ wc ns
      ≤ outputRestOf m la c u adaptTime Δ E ρ χ Λ σ mu low far rd rt₁ wc' ns := by
  unfold outputRestOf
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg R))
  unfold speakerOutputBound
  have h1 := mul_le_mul_of_nonneg_left (h r) c.missed.coe_nonneg
  linarith

/-- **The average expected cost of the adaptive algorithm from the mean rates of its counts**
(`adaptive_avgExpectedCost_le_runCostRate`). In a random world let, for almost every outcome
`ω` and every whole number `N` of seconds, a step `s ω N` of the run and sample counts
`Ns ω N r` cover the first `N` seconds from a true time `t₀` as `run_aligned_le_parts`
asks, with `F N ω` a bound of
the weight in flight and `Wc r N ω` a bound of the frames missed at the first played sample.
Let the cost accrued before true time `t₀` have a finite upper integral. Then the average
expected cost is at most `runCostRate`, without the credit for the least cost of holding a
decision, at the rates at which the means of these counts grow: the blocks captured by step
`s ω N` at rate at most `βU`, the records late at the fixed decision `y` at rate `q r`, the
samples with a far target at rate `φ r`, the samples muted for another cause at rate `μ r`, the
sums over old capture references at rates `a₁ r` and `a₂ r`, the samples at rate `ν`, and the
other counts at rate `0`. -/
theorem adaptive_avgExpectedCost_le_runCostRate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → Draw H R} {world : Ω → World H R} (hR : 0 < R)
    (hu1 : u < 1) (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hEρ : E ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (hT : 0 ≤ adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) (hΛ : 0 ≤ Λ) {cmax : ℝ}
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ} {F : ℕ → Ω → ℝ} {Wc : Fin R → ℕ → Ω → ℝ}
    {t₀ : Time}
    (h0 : upperLintegral P (fun ω => (world ω).accruedCost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c t₀) ≠ ⊤)
    (hrun : ∀ᵐ ω ∂P, ∃ (hw : Devices m f (D ω) (world ω)) (hd : (D ω).Regular f),
      (∀ r, RunRequests m (world ω) la c u adaptTime r (B ω r) (n ω r))
      ∧ (∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s)
      ∧ (∀ r k, (world ω).captured (X ω r k) = ((world ω).speaker r).out k
          - runAim m (world ω) la c u adaptTime r (n ω r) (σ r) k)
      ∧ (∀ j, (world ω).source.capture (j + 1) - (world ω).source.capture j ≤ δ)
      ∧ (∀ j, (world ω).target j = m.targetLatency)
      ∧ ∀ N : ℕ, 0 < senderBlocks m (world ω) la c u adaptTime (s ω N)
        ∧ (∀ j, t₀ ≤ (world ω).source.capture j →
          (world ω).source.capture j < t₀ + (N : ℝ) →
          j < (ToldConfig.ofTold m).capBlock
            * senderBlocks m (world ω) la c u adaptTime (s ω N))
        ∧ (∀ r, outIndexBefore hw hd r (t₀ + (N : ℝ)) + 2 ≤ Ns ω N r)
        ∧ (∀ r, ∀ k < Ns ω N r, n ω r k + 1 ≤ s ω N)
        ∧ (∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k
            = some x →
          (∃ j, t₀ ≤ (world ω).source.capture j ∧ (world ω).source.capture j < t₀ + (N : ℝ)
            ∧ x ≤ (j : ℝ)) → k < Ns ω N r)
        ∧ (∀ e ≤ senderRound m (world ω) la c u adaptTime (s ω N) + 1,
          (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
            (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
            (senderRound m (world ω) la c u adaptTime (s ω N) + 1)).inFlight e ≤ F N ω)
        ∧ ∀ r, ((windowFirstMiss
            ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r)
            (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + (N : ℝ))) : ℕ) : ℝ)
          ≤ Wc r N ω)
    {βU ν : ℝ} {q φ μ a₁ a₂ : Fin R → ℝ} (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν) (hq : ∀ r, 0 ≤ q r)
    (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hβU : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ)) βU)
    (hfirst : MeanRateLe P
      (fun N ω => (roundBlocks m (world ω) la c u adaptTime (s ω N) 1 : ℝ)) 0)
    (hrounds : MeanRateLe P
      (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ)) 0)
    (htimers : MeanRateLe P (fun N ω =>
      ∑ e ∈ Finset.range (senderRound m (world ω) la c u adaptTime (s ω N)),
        (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
          (roundEnds m (world ω) la c u adaptTime (s ω N) (e + 1)) : ℝ)) 0)
    (hFr : MeanRateLe P F 0)
    (hlate : ∀ r, MeanRateLe P (fun N ω => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la (s ω N) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hfar : ∀ r, MeanRateLe P (fun N ω => (farCount m (world ω) la c u adaptTime r (B ω r)
      (n ω r) E (X ω r) (Ns ω N r + 1) : ℝ)) (φ r))
    (hrd : ∀ r, MeanRateLe P (fun N ω =>
      (runRound m (world ω) la c u adaptTime r (n ω r) (Ns ω N r + 1) : ℝ)) 0)
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r))
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (hage₁ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
        (n ω r) (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns ω N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
      (n ω r) (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns ω N r)) (a₂ r))
    (hWc : ∀ r, MeanRateLe P (Wc r) 0)
    (hNs : ∀ r, MeanRateLe P (fun N ω => (Ns ω N r : ℝ)) ν) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C 0 βU 0 ν
          q φ μ a₁ a₂) := by
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hu0 : 0 ≤ u := by
    have := Real.one_le_exp (by linarith [m.clockTolerance_nonneg] : 0 ≤ 2 * m.clockTolerance)
    linarith
  have hC : 0 ≤ C := le_trans (by
    have := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)
    positivity) hCα
  have hcmax0 : 0 ≤ cmax := (holdCost_nonneg m la c u adaptTime y).trans (hcmax y)
  refine coded_avgExpectedCost_le_runCostRate (adaptiveCodedSolutionOfTold m la c u adaptTime)
    t₀ h0 hu0 hh hκ hχ0 hΔ hρ0 hΛ hfall hT hbd htl hθ hε hδ0 σ σ₀ hcmax0 y hC
    (Rounds := fun N ω => senderRound m (world ω) la c u adaptTime (s ω N)) ?_ hβU0 hν hq hφ hμ
    ha₁ ha₂ hβU hfirst hrounds htimers hFr hlate hfar hrd hmuted hlow hage₁ hage₂ hWc hNs
  filter_upwards [hrun] with ω hω N
  obtain ⟨hw, hd, hreq, hpass, hX, hδ, htgt, hcover⟩ := hω
  obtain ⟨hpos, hI, hNs', hM, hK, hF, hW⟩ := hcover N
  have h := run_aligned_le_parts hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild
    hpass hT hbd hpos htl hθ hε hδ0 σ σ₀ hX hΛ t₀ (N : ℝ) hI hδ htgt hNs' hM hK hcmax hF y hCα hCβ
  refine h.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (max_le_max le_rfl ?_)))
  exact outputRestOf_le_of_wc_le m la c u adaptTime Δ E ρ χ Λ σ _ _ _ _ _ _ hW

/-- **The average expected cost of the adaptive algorithm directly from a mean rate `Hrate` of
`heldAndLate`** (`adaptive_avgExpectedCost_le_runCostRateOfHeld`). -/
theorem adaptive_avgExpectedCost_le_runCostRateOfHeld {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → Draw H R} {world : Ω → World H R} (hR : 0 < R)
    (hu1 : u < 1) (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hEρ : E ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) (hΛ : 0 ≤ Λ) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ} {Wc : Fin R → ℕ → Ω → ℝ} {t₀ : Time}
    (h0 : upperLintegral P (fun ω => (world ω).accruedCost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c t₀) ≠ ⊤)
    (hrun : ∀ᵐ ω ∂P, ∃ (hw : Devices m f (D ω) (world ω)) (hd : (D ω).Regular f),
      (∀ r, RunRequests m (world ω) la c u adaptTime r (B ω r) (n ω r))
      ∧ (∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s)
      ∧ (∀ r k, (world ω).captured (X ω r k) = ((world ω).speaker r).out k
          - runAim m (world ω) la c u adaptTime r (n ω r) (σ r) k)
      ∧ (∀ j, (world ω).source.capture (j + 1) - (world ω).source.capture j ≤ δ)
      ∧ (∀ j, (world ω).target j = m.targetLatency)
      ∧ ∀ N : ℕ, (∀ j, t₀ ≤ (world ω).source.capture j →
          (world ω).source.capture j < t₀ + (N : ℝ) →
          j < (ToldConfig.ofTold m).capBlock
            * senderBlocks m (world ω) la c u adaptTime (s ω N))
        ∧ (∀ r, outIndexBefore hw hd r (t₀ + (N : ℝ)) + 2 ≤ Ns ω N r)
        ∧ (∀ r, ∀ k < Ns ω N r, n ω r k + 1 ≤ s ω N)
        ∧ (∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k
            = some x →
          (∃ j, t₀ ≤ (world ω).source.capture j ∧ (world ω).source.capture j < t₀ + (N : ℝ)
            ∧ x ≤ (j : ℝ)) → k < Ns ω N r)
        ∧ ∀ r, ((windowFirstMiss
            ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r)
            (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + (N : ℝ))) : ℕ) : ℝ)
          ≤ Wc r N ω)
    {Hrate βU ν : ℝ} {φ μ a₁ a₂ : Fin R → ℝ} (hH0 : 0 ≤ Hrate) (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν)
    (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hHeld : MeanRateLe P (fun N ω => heldAndLate (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la
      (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
      (senderRound m (world ω) la c u adaptTime (s ω N) + 1)) Hrate)
    (hβU : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ)) βU)
    (hfirst : MeanRateLe P
      (fun N ω => (roundBlocks m (world ω) la c u adaptTime (s ω N) 1 : ℝ)) 0)
    (hrounds : MeanRateLe P
      (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ)) 0)
    (hfar : ∀ r, MeanRateLe P (fun N ω => (farCount m (world ω) la c u adaptTime r (B ω r)
      (n ω r) E (X ω r) (Ns ω N r + 1) : ℝ)) (φ r))
    (hrd : ∀ r, MeanRateLe P (fun N ω =>
      (runRound m (world ω) la c u adaptTime r (n ω r) (Ns ω N r + 1) : ℝ)) 0)
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r))
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (hage₁ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
        (n ω r) (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns ω N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
      (n ω r) (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns ω N r)) (a₂ r))
    (hWc : ∀ r, MeanRateLe P (Wc r) 0)
    (hNs : ∀ r, MeanRateLe P (fun N ω => (Ns ω N r : ℝ)) ν) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRateOfHeld m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ C Hrate βU ν
          φ μ a₁ a₂) := by
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hu0 : 0 ≤ u := by
    have := Real.one_le_exp (by linarith [m.clockTolerance_nonneg] : 0 ≤ 2 * m.clockTolerance)
    linarith
  have hC : 0 ≤ C := le_trans (by
    have := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)
    positivity) hCα
  refine coded_avgExpectedCost_le_runCostRateOfHeld (adaptiveCodedSolutionOfTold m la c u adaptTime)
    t₀ h0 hu0 hh hκ hχ0 hΔ hρ0 hΛ hfall htl hθ hε hδ0 σ σ₀ hC
    (Rounds := fun N ω => senderRound m (world ω) la c u adaptTime (s ω N)) ?_ hH0 hβU0 hν hφ hμ
    ha₁ ha₂ hHeld hβU hfirst hrounds hfar hrd hmuted hlow hage₁ hage₂ hWc hNs
  filter_upwards [hrun] with ω hω N
  obtain ⟨hw, hd, hreq, hpass, hX, hδ, htgt, hcover⟩ := hω
  obtain ⟨hI, hNs', hM, hK, hW⟩ := hcover N
  have hlast := roundBlocks_last m (world ω) la c u adaptTime (s ω N)
  have h := run_cost_le_heldAndLate_of_step (E := E) hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ
    hρ0 hEρ hρ hρr hmild hpass htl hθ hε hδ0 σ σ₀ hX hΛ t₀ (N : ℝ)
    (by simpa only [hlast] using hI) hδ htgt hNs' hM hK hCα hCβ
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlast' : stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
      (roundEnds m (world ω) la c u adaptTime (s ω N))
      (senderRound m (world ω) la c u adaptTime (s ω N) + 1)
      = senderBlocks m (world ω) la c u adaptTime (s ω N) := hlast
  rw [sessionFrameRest_eq_frameRestOf, sessionOutputRest_eq_outputRestOf]
  simp only [hlast']
  exact add_le_add le_rfl (max_le_max le_rfl
    (outputRestOf_le_of_wc_le m la c u adaptTime Δ E ρ χ Λ σ _ _ _ _ _ _ hW))

end Unisono.Solutions.Adaptive
