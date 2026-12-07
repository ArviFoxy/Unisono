/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanStepRates
public import Unisono.Solutions.Adaptive.MeanTail

/-!
# The average expected cost of the adaptive algorithm from probabilities of single samples

`adaptive_avgExpectedCost_le_runCostRate` of `Unisono.Solutions.Adaptive.MeanRun` asks for the
mean rates of the counts of a run. `adaptive_avgExpectedCost_le_of_probabilities` replaces
those that follow from simpler facts:

* the rounds of the sender, the blocks of its first round, the blocks handed over since the
  last timer event at the round ends and the rounds of the hosts, by a bound of the blocks
  handed over between two timer events whose square has mean rate `0`;
* the samples with a far target and the samples muted for a cause other than a late record, by
  a bound of the probability of the event at each single sample from sample `k₀` on, and the
  number of samples by a sequence `nS` of rate `ν` that it exceeds by an amount of mean rate
  `0`.

What this file does not show: the probabilities, the bound of the blocks between timer events,
the excess of the number of samples, and the mean rates that remain hypotheses.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {la : ℕ+}
  {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ}

/-- **The average expected cost of the adaptive algorithm from probabilities of single samples**
(`adaptive_avgExpectedCost_le_of_probabilities`): `adaptive_avgExpectedCost_le_runCostRate` at
the rates `pφ r * ν` of the samples with a far target and `pμ r * ν` of the samples muted for a
cause other than a late record, where `pφ r` and `pμ r` bound the probability of the event at
each sample from sample `k₀` on and `ν` is the rate of the number of samples. -/
theorem adaptive_avgExpectedCost_le_of_probabilities {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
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
    (hT : 0 < adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) (hΛ : 0 ≤ Λ) {cmax : ℝ}
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ} {F : ℕ → Ω → ℝ} {Wc : Fin R → ℕ → Ω → ℝ} {t₀ : Time}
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
        ∧ (∀ r, n ω r (Ns ω N r + 1) + 1 ≤ s ω N)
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
    {βU ν : ℝ} {q pφ μ a₁ a₂ : Fin R → ℝ} (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν) (hq : ∀ r, 0 ≤ q r)
    (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hβU : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ)) βU)
    (hFr : MeanRateLe P F 0)
    (hlate : ∀ r, MeanRateLe P (fun N ω => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la (s ω N) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (hage₁ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
        (n ω r) (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns ω N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
      (n ω r) (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns ω N r)) (a₂ r))
    (hWc : ∀ r, MeanRateLe P (Wc r) 0)
    {G : ℕ → Ω → ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ N, ∀ s' ≤ s ω N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la s' : ℝ) ≤ G N ω)
    (hG2 : MeanRateLe P (fun N ω => G N ω ^ 2) 0)
    {nS : ℕ → ℕ} (hnS : GrowthRateLe (fun N => (nS N : ℝ)) ν)
    (hex : ∀ r, MeanRateLe P (fun N ω => (Ns ω N r : ℝ) - nS N) 0) (k₀ : ℕ)
    (hfarP : ∀ r k, k₀ ≤ k → P {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|}
      ≤ ENNReal.ofReal (pφ r))
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r)) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C 0 βU 0 ν
          q (fun r => pφ r * ν) μ a₁ a₂) := by
  have hc0 : 0 ≤ 2 * (ToldConfig.ofTold m).blockDur / adaptTime * βU :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two hbd.le) hT.le) hβU0
  have hsq := meanRateLe_senderRound_sq (P := P) (world := world) (s := s) (m := m) (la := la)
    (c := c) (u := u) hT hbd.le hβU
  have hrounds := meanRateLe_senderRound (c := c) (u := u) hT hbd.le hβU0 hβU
  have hnS1 : GrowthRateLe (fun N => ((nS N + 1 : ℕ) : ℝ)) ν :=
    ((hnS.add (GrowthRateLe.const 1)).mono (le_of_eq (add_zero ν))).mono_fun fun N =>
      le_of_eq (by push_cast; ring)
  have hex1 : ∀ r, MeanRateLe P
      (fun N ω => ((Ns ω N r + 1 : ℕ) : ℝ) - (nS N + 1 : ℕ)) 0 := fun r =>
    (hex r).mono_fun fun N => ae_of_all _ fun ω => le_of_eq (by push_cast; ring)
  have hNs : ∀ r, MeanRateLe P (fun N ω => (Ns ω N r : ℝ)) ν := fun r =>
    (((MeanRateLe.of_growthRateLe (A := fun N _ => (nS N : ℝ)) hν hnS
      fun N => ae_of_all _ fun _ => le_rfl).add (hex r)).mono
        (le_of_eq (add_zero ν))).mono_fun fun N => ae_of_all _ fun ω => le_of_eq (by ring)
  have hfar : ∀ r, MeanRateLe P (fun N ω => (farCount m (world ω) la c u adaptTime r (B ω r)
      (n ω r) E (X ω r) (Ns ω N r + 1) : ℝ)) (pφ r * ν) := fun r =>
    MeanRateLe.count_le_index_of_le (J := fun N ω => Ns ω N r + 1) (n := fun N => nS N + 1)
      (A := fun _ k => {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|})
      k₀ (hpφ0 r) hν (fun _ k hk => hfarP r k hk) hnS1 (hex1 r)
  have hrd : ∀ r, MeanRateLe P (fun N ω =>
      (runRound m (world ω) la c u adaptTime r (n ω r) (Ns ω N r + 1) : ℝ)) 0 := fun r =>
    hrounds.mono_fun fun N => hrun.mono fun ω hω => by
      obtain ⟨hw, hd, hreq, hpass, hX, hδ, htgt, hcover⟩ := hω
      obtain ⟨hpos, hI, hNs', hM, hK, hF, hW⟩ := hcover N
      exact Nat.cast_le.2 ((host_epochId_le_sender _ _ (world ω) la _ ((world ω).host r)).trans
        (sender_epochId_mono _ _ (world ω) la ((Nat.le_succ _).trans (hM r))))
  refine adaptive_avgExpectedCost_le_runCostRate hR hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr
    hmild hT.le hbd htl hθ hε hδ0 σ σ₀ hΛ hcmax y hCα hCβ (f := f) (D := D) (B := B) (n := n)
    (X := X)
    (s := s) (Ns := Ns) (F := F) (Wc := Wc) h0 ?_ hβU0 hν hq (fun r => mul_nonneg (hpφ0 r) hν)
    hμ0 ha₁ ha₂ hβU
    (meanRateLe_roundBlocks_one hT.le hbd hG (hG2.of_sq le_rfl)) hrounds
    (meanRateLe_timerBlocks_sum hc0 hsq hG hG2) hFr hlate hfar hrd hmuted hlow hage₁ hage₂ hWc
    hNs
  filter_upwards [hrun] with ω hω
  obtain ⟨hw, hd, hreq, hpass, hX, hδ, htgt, hcover⟩ := hω
  refine ⟨hw, hd, hreq, hpass, hX, hδ, htgt, fun N => ?_⟩
  obtain ⟨hpos, hI, hNs', hM, hK, hF, hW⟩ := hcover N
  exact ⟨hpos, hI, hNs', fun r k hk => Nat.succ_le_of_lt
    (((hreq r).step_mono (show k ≤ Ns ω N r + 1 by omega)).trans_lt
      (Nat.lt_of_succ_le (hM r))), hK, hF, hW⟩

/-- **Direct `heldAndLate`-rate variant of `adaptive_avgExpectedCost_le_of_probabilities`**
(`adaptive_avgExpectedCost_le_of_heldAndLate_probs`). -/
theorem adaptive_avgExpectedCost_le_of_heldAndLate_probs {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R} {world : Ω → World H R}
    (hR : 0 < R) (hu1 : u < 1) (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hEρ : E ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (hT : 0 < adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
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
        ∧ (∀ r, n ω r (Ns ω N r + 1) + 1 ≤ s ω N)
        ∧ (∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k
            = some x →
          (∃ j, t₀ ≤ (world ω).source.capture j ∧ (world ω).source.capture j < t₀ + (N : ℝ)
            ∧ x ≤ (j : ℝ)) → k < Ns ω N r)
        ∧ ∀ r, ((windowFirstMiss
            ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r)
            (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + (N : ℝ))) : ℕ) : ℝ)
          ≤ Wc r N ω)
    {Hrate βU ν : ℝ} {pφ μ a₁ a₂ : Fin R → ℝ} (hH0 : 0 ≤ Hrate) (hβU0 : 0 ≤ βU) (hν : 0 ≤ ν)
    (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hHeld : MeanRateLe P (fun N ω => heldAndLate (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la
      (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
      (senderRound m (world ω) la c u adaptTime (s ω N) + 1)) Hrate)
    (hβU : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ)) βU)
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (hage₁ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
        (n ω r) (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns ω N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
      (n ω r) (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns ω N r)) (a₂ r))
    (hWc : ∀ r, MeanRateLe P (Wc r) 0)
    {G : ℕ → Ω → ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ N, ∀ s' ≤ s ω N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la s' : ℝ) ≤ G N ω)
    (hG2 : MeanRateLe P (fun N ω => G N ω ^ 2) 0)
    {nS : ℕ → ℕ} (hnS : GrowthRateLe (fun N => (nS N : ℝ)) ν)
    (hex : ∀ r, MeanRateLe P (fun N ω => (Ns ω N r : ℝ) - nS N) 0) (k₀ : ℕ)
    (hfarP : ∀ r k, k₀ ≤ k → P {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|}
      ≤ ENNReal.ofReal (pφ r))
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r)) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRateOfHeld m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ C Hrate βU ν
          (fun r => pφ r * ν) μ a₁ a₂) := by
  have hrounds := meanRateLe_senderRound (c := c) (u := u) hT hbd.le hβU0 hβU
  have hnS1 : GrowthRateLe (fun N => ((nS N + 1 : ℕ) : ℝ)) ν :=
    ((hnS.add (GrowthRateLe.const 1)).mono (le_of_eq (add_zero ν))).mono_fun fun N =>
      le_of_eq (by push_cast; ring)
  have hex1 : ∀ r, MeanRateLe P
      (fun N ω => ((Ns ω N r + 1 : ℕ) : ℝ) - (nS N + 1 : ℕ)) 0 := fun r =>
    (hex r).mono_fun fun N => ae_of_all _ fun ω => le_of_eq (by push_cast; ring)
  have hNs : ∀ r, MeanRateLe P (fun N ω => (Ns ω N r : ℝ)) ν := fun r =>
    (((MeanRateLe.of_growthRateLe (A := fun N _ => (nS N : ℝ)) hν hnS
      fun N => ae_of_all _ fun _ => le_rfl).add (hex r)).mono
        (le_of_eq (add_zero ν))).mono_fun fun N => ae_of_all _ fun ω => le_of_eq (by ring)
  have hfar : ∀ r, MeanRateLe P (fun N ω => (farCount m (world ω) la c u adaptTime r (B ω r)
      (n ω r) E (X ω r) (Ns ω N r + 1) : ℝ)) (pφ r * ν) := fun r =>
    MeanRateLe.count_le_index_of_le (J := fun N ω => Ns ω N r + 1) (n := fun N => nS N + 1)
      (A := fun _ k => {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|})
      k₀ (hpφ0 r) hν (fun _ k hk => hfarP r k hk) hnS1 (hex1 r)
  have hrd : ∀ r, MeanRateLe P (fun N ω =>
      (runRound m (world ω) la c u adaptTime r (n ω r) (Ns ω N r + 1) : ℝ)) 0 := fun r =>
    hrounds.mono_fun fun N => hrun.mono fun ω hω => by
      obtain ⟨hw, hd, hreq, hpass, hX, hδ, htgt, hcover⟩ := hω
      obtain ⟨hI, hNs', hM, hK, hW⟩ := hcover N
      exact Nat.cast_le.2 ((host_epochId_le_sender _ _ (world ω) la _ ((world ω).host r)).trans
        (sender_epochId_mono _ _ (world ω) la ((Nat.le_succ _).trans (hM r))))
  refine adaptive_avgExpectedCost_le_runCostRateOfHeld hR hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ
    hρr hmild htl hθ hε hδ0 σ σ₀ hΛ hCα hCβ (f := f) (D := D) (B := B) (n := n) (X := X)
    (s := s) (Ns := Ns) (Wc := Wc) h0 ?_ hH0 hβU0 hν (fun r => mul_nonneg (hpφ0 r) hν) hμ0 ha₁ ha₂
    hHeld hβU (meanRateLe_roundBlocks_one hT.le hbd hG (hG2.of_sq le_rfl)) hrounds hfar hrd hmuted
    hlow hage₁ hage₂ hWc hNs
  filter_upwards [hrun] with ω hω
  obtain ⟨hw, hd, hreq, hpass, hX, hδ, htgt, hcover⟩ := hω
  refine ⟨hw, hd, hreq, hpass, hX, hδ, htgt, fun N => ?_⟩
  obtain ⟨hI, hNs', hM, hK, hW⟩ := hcover N
  exact ⟨hI, hNs', fun r k hk => Nat.succ_le_of_lt
    (((hreq r).step_mono (show k ≤ Ns ω N r + 1 by omega)).trans_lt
      (Nat.lt_of_succ_le (hM r))), hK, hW⟩

end Unisono.Solutions.Adaptive
