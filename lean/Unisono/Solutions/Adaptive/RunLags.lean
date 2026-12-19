/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunCover

/-!
# The long-run cost of a run from lags that grow slower than linearly

`run_cost_le_of_time_rates` of `Unisono.Solutions.Adaptive.RunHorizon` asks for times and sample
counts that cover the first seconds of the run. `Unisono.Solutions.Adaptive.RunCover` builds them
from three lags. This file puts the two together.

* `run_cost_le_of_lags`: the long-run cost of a run is at most `runCostRate` at the rates of its
  counts, taken at the time `coverTime` and at the sample counts `coverCount`, when the time from
  the capture of a block to its handover, the time from the first output sample of a playback
  block to the handling of its request, and a bound of the latency of the played samples grow
  slower than linearly.

What this file does not show: that the lags grow slower than linearly, and the rates of the
counts.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H]

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R} {la : ℕ+} {c : Weights}
  {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The long-run cost of a run from lags that grow slower than linearly**
(`run_cost_le_of_lags`): `run_cost_le_of_time_rates` at the time `coverTime` that covers the
first `N` seconds and at the counts `coverCount` of output samples. Let `L r k` bound the latency
of what speaker `r` plays at output sample `k`, and let `L r`, the time from the capture of the
first frame of a block to its handover, and the time from the first output sample of a playback
block to the handling of its request grow slower than linearly. Then the long-run cost is at most
`runCostRate` at the rates of the counts, with `rate e^κ` output samples per second. -/
theorem run_cost_le_of_lags (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    (hT : 0 < adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {amin cmax : ℝ} (hamin0 : 0 ≤ amin)
    (hamin : ∀ z, amin ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z)
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    (hfin : w.accruedCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c 0 ≠ ⊤)
    {L : Fin R → ℕ → ℝ} (hL : ∀ r, GrowthRateLe (L r) 0)
    (hcov : ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k → T + L r k ≤ (w.speaker r).out k)
    (hlat : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (w.speaker r).out k - w.captured x ≤ L r k)
    (hV : GrowthRateLe (fun j => w.source.handed j - w.source.capture (w.source.first j)) 0)
    (hW : ∀ r, GrowthRateLe
      (fun j => (w.speaker r).asked j - (w.speaker r).out ((w.speaker r).first j)) 0)
    {F : ℕ → ℝ}
    (hF : ∀ N, ∀ t ≤ senderRound m w la c u adaptTime
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) + 1,
      (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (stepAfter _ w la hpass (coverTime hw hd L hcov B N)))
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N))
        (senderRound m w la c u adaptTime
          (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) + 1)).inFlight t ≤ F N)
    {q φ μ a₁ a₂ : Fin R → ℝ}
    (hq : ∀ r, 0 ≤ q r) (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r)
    (ha₂ : ∀ r, 0 ≤ a₂ r)
    {G : ℕ → ℝ} (hG : ∀ N, ∀ s' ≤ stepAfter _ w la hpass (coverTime hw hd L hcov B N),
      (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s' : ℝ) ≤ G N)
    (hG2 : GrowthRateLe (fun N => G N ^ 2) 0)
    (hFr : GrowthRateLe F 0)
    (hlate : ∀ r, GrowthRateLe (fun N => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hfar : ∀ r, GrowthRateLe (fun N : ℕ =>
      (farCount m w la c u adaptTime r (B r) (n r) E (X r)
        (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1) : ℝ)) (φ r))
    (hmuted : ∀ r, GrowthRateLe (fun N : ℕ =>
      (mutedOtherCount m w la c u adaptTime r (B r) (n r)
        (coverCount hw hd r (L r) (hcov r) (N : ℝ))
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) : ℝ)) (μ r))
    (hage₁ : ∀ r, GrowthRateLe (fun N : ℕ => refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ
        (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1))
      (a₁ r))
    (hage₂ : ∀ r, GrowthRateLe (fun N : ℕ => refAgeTail m w la c u adaptTime r (B r) (n r)
      (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (coverCount hw hd r (L r) (hcov r) (N : ℝ)))
      (a₂ r)) :
    w.cost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin
          (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock)
          (m.rate * Real.exp (-m.clockTolerance) / (ToldConfig.ofTold m).capBlock)
          (m.rate * Real.exp m.clockTolerance) q φ μ a₁ a₂) := by
  refine run_cost_le_of_time_rates hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr
    hmild hpass hT hbd htl hθ hε hδ0 σ σ₀ hX hΛ hδ htgt hamin0 hamin hcmax y hCα hCβ hfin
    (τ := coverTime hw hd L hcov B)
    (Ns := fun N r => coverCount hw hd r (L r) (hcov r) (N : ℝ))
    (handed_zero_le_coverTime hw hd L hcov B)
    (fun N b hb => handed_le_coverTime hw hd L hcov B hb)
    (asked_le_coverTime hw hd L hcov B)
    (growthRateLe_coverTime hw hd L hcov B hL hV hW fun r k => (hreq r k).1)
    (fun N r => outIndexBefore_add_two_le_coverCount hw hd r (L r) (hcov r) (N : ℝ))
    (fun N r k x hx hj => ?_) hF
    (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hq hφ hμ ha₁ ha₂ hG hG2 hFr hlate hfar
    hmuted hage₁ hage₂ fun r => growthRateLe_coverCount hw hd r (L r) (hcov r) (hL r)
  obtain ⟨j, -, hjN, hxj⟩ := hj
  exact lt_coverCount_of_plays hw hd r (L r) (hcov r) (hlat r) hx ⟨j, hjN, hxj⟩

end Unisono.Solutions.Adaptive
