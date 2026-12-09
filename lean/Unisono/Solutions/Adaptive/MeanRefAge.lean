/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanLags
public import Unisono.Solutions.Adaptive.RunRefAgeTail

/-!
# The average expected cost of the adaptive algorithm from the tail of the reference age

`adaptive_avgExpectedCost_le_of_tails` of `Unisono.Solutions.Adaptive.MeanLags` asks for
variables with one exponential tail that bound the latency of what a speaker plays, and for the
mean rates of the sums over the samples with an old capture reference. This file takes the age
of the capture reference of the receiver (`streaming_refAge_expTail`):

* `latencyByAge_le_refAge`: the latency bound of a played sample is at most a constant plus
  `e^(2 κ)` times the age of the capture reference.
* `adaptive_avgExpectedCost_le_of_refAge`: the bound of the average expected cost in a member of
  the streaming model. The two sums over old capture references contribute terms that decay
  exponentially in the age threshold `Λ`, with constants that do not depend on `Λ`.

What this file does not show: the mean rate of the late blocks, the samples played early in
the run, and the probabilities of a far target and of a muted sample. These remain
hypotheses.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

section Latency

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The latency bound of a played sample at age zero of the capture reference**
(`latencyAtZero`): the constant part of `latencyByAge`. -/
def latencyAtZero (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ ρ σ : ℝ) : ℝ :=
  (paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate
    + (Real.exp m.clockTolerance
        * (ρ + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1) - 1) / m.rate

/-- **The latency bound of a played sample is at most a constant plus `e^(2 κ)` times the age of
the capture reference** (`latencyByAge_le_refAge`). -/
theorem latencyByAge_le_refAge (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ ρ σ : ℝ) (r : Fin R) (B n : ℕ → ℕ) (k : ℕ) :
    latencyByAge m w la c u adaptTime Δ ρ σ r B n k
      ≤ latencyAtZero m la c u adaptTime Δ ρ σ
        + Real.exp m.clockTolerance * Real.exp m.clockTolerance
          * refAge m w la c u adaptTime r n k := by
  have hp : postedAge m w la c u adaptTime r B n k ≤ refAge m w la c u adaptTime r n k := by
    unfold postedAge
    split_ifs
    exacts [le_rfl, refAge_nonneg m w la c u adaptTime r n k]
  have he := Real.exp_pos m.clockTolerance
  have hr := m.rate_pos
  have key : ∀ pa pc : ℝ, (Real.exp m.clockTolerance
      * (ρ + (m.rate * Real.exp m.clockTolerance * pa + pc) + 1) - 1) / m.rate
      = (Real.exp m.clockTolerance * (ρ + pc + 1) - 1) / m.rate
        + Real.exp m.clockTolerance * Real.exp m.clockTolerance * pa := fun pa pc => by
    rw [div_add' _ _ _ hr.ne']
    congr 1
    ring
  have h1 := mul_le_mul_of_nonneg_left hp (mul_pos he he).le
  unfold latencyByAge latencyAtZero
  rw [key]
  linarith

/-- **The latency bound of the run of the outcome `ω`** (`latencyByAgeOf`): `latencyByAge` in
the world of `ω`, at the blocks `B ω r` of the samples and the steps `n ω r` that handle their
requests. -/
def latencyByAgeOf {Ω : Type} (m : Told H R) (world : Ω → World H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ ρ : ℝ) (σ : Fin R → ℝ) (B n : Ω → Fin R → ℕ → ℕ) (ω : Ω) (r : Fin R)
    (k : ℕ) : ℝ :=
  latencyByAge m (world ω) la c u adaptTime Δ ρ (σ r) r (B ω r) (n ω r) k

end Latency

section Cost

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}
  {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ : ℝ}

/-- **The average expected cost of the adaptive algorithm from the tail of the reference age**
(`adaptive_avgExpectedCost_le_of_refAge`): `adaptive_avgExpectedCost_le_of_tails` in a member of
the streaming model, at the latency bound `latencyByAge`. When the delays of the links, the
pauses of the hosts and the handling jitters of the devices have exponential moments, the
capture buffer covers the quiet jitter of the capture device, and the audio lane has room for
the blocks of one limiter window, there are constants `Kc r` and `αc r > 0` such that, for every
age threshold `Λ`, the average expected cost is at most `runCostRate` with the two sums over old
capture references replaced by terms proportional to `Kc r e^(-αc r Λ)`. -/
theorem adaptive_avgExpectedCost_le_of_refAge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {world : Ω → World H R} (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hexH : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Nw : ℕ}
    (hmsg : (m.captureBuffer + Nw) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + Nw) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hNw : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((Nw + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {θl Ml θj Mj θd Md θh Mh : ℝ}
    (hsub : MemberSubExp f θl Ml) (hst : MemberStable f θl Ml)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θl Ml)
    (hstS : ∀ h, f.stormRate h * (Ml - 1) ≤ θl)
    (hsubC : SubExpLaw f.channelStormLaw θl Ml) (hstC : f.channelStormRate * (Ml - 1) ≤ θl)
    (hjit : JitterSubExp f θj Mj)
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) {θp Mp θq Mq : Fin R → ℝ}
    (hsubDr : ∀ r, SubExpLaw (f.deviceJitterLaw (some (m.device r))) (θp r) (Mp r))
    (hsubHr : ∀ r, SubExpLaw (f.hostPauseLength (m.host r)) (θq r) (Mq r))
    (hgapr : ∀ r, f.hostPauseRate (m.host r) * (Mq r - 1) < θq r)
    (hR : 0 < R)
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
    (σ : Fin R → ℝ) (σ₀ : ℝ) {cmax : ℝ}
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    (hroom : ⌊(ToldConfig.ofTold m).rateBound / (paramsOfTold m la c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m la c u adaptTime).fbMsgs)
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ}
    (hs : ∀ ω N, s ω N = coverStepOf m world la c u adaptTime
      (coverTimeOf hB (latencyByAgeOf m world la c u adaptTime Δ ρ σ B n) B) ω N)
    (hNs : ∀ ω N r, Ns ω N r = coverCountOf hB r
      (fun ω => latencyByAgeOf m world la c u adaptTime Δ ρ σ B n ω r) N ω)
    (hrun : ∀ᵐ ω ∂P, (∀ r, RunRequests m (world ω) la c u adaptTime r (B ω r) (n ω r))
      ∧ (∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s)
      ∧ (∀ r k, (world ω).captured (X ω r k) = ((world ω).speaker r).out k
          - runAim m (world ω) la c u adaptTime r (n ω r) (σ r) k)
      ∧ (∀ j, (world ω).source.capture (j + 1) - (world ω).source.capture j ≤ δ)
      ∧ (∀ j, (world ω).target j = m.targetLatency))
    {q pφ μ : Fin R → ℝ} (hq : ∀ r, 0 ≤ q r) (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r)
    (hlate : ∀ r, MeanRateLe P (fun N ω => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la (s ω N) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (k₀ : ℕ)
    (hfarP : ∀ r k, k₀ ≤ k → P {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|}
      ≤ ENNReal.ofReal (pφ r))
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r)) :
    ∃ Kc αc : Fin R → ℝ, (∀ r, 0 ≤ Kc r) ∧ (∀ r, 0 < αc r) ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
        ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C 0
          (m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ)) 0
          (m.rate * Real.exp m.clockTolerance) q
          (fun r => pφ r * (m.rate * Real.exp m.clockTolerance)) μ
          (fun r => (m.rate * Real.exp m.clockTolerance
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate))
            * Kc r * Real.exp (-αc r * Λ) * (m.rate * Real.exp m.clockTolerance))
          (fun r => devAtAge m la c u adaptTime Δ ρ ε (σ r) 1
            * Kc r * Real.exp (-αc r * Λ) * (m.rate * Real.exp m.clockTolerance))) := by
  have _ := hD.prob
  have hu : 0 ≤ u := by
    have h1 := Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])
    linarith
  have hν : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hpc : ∀ r, 0 ≤ potentialCap m la c u adaptTime Δ
      ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate) := fun r =>
    potentialCap_nonneg m la c u adaptTime hh hΔ
      (add_nonneg (add_nonneg hmax (abs_nonneg _)) (one_div_pos.2 m.rate_pos).le)
  choose Ca αa hCa hαa htailA using fun r => streaming_refAge_expTail (world := world) hD hB
    hexH la c u hT hmsg hfr hNw hsub hst (hsubS m.sender) (hstS m.sender) hsubC hstC hjit hsubD
    hbuf r (hsubDr r)
    (hsubHr r) (hgapr r)
  choose K hK0 hK using fun r =>
    exists_meanRateLe_refAgeTail (P := P) (m := m) (hCa r).le (hαa r)
  have hA : ∀ r k (x : ℝ), P {ω | x < refAge m (world ω) la c u adaptTime r (n ω r) k}
      ≤ ENNReal.ofReal (Ca r * Real.exp (-αa r * x)) := fun r k x =>
    htailA r (fun ω => B ω r) (fun ω => n ω r) (hrun.mono fun ω h => h.1 r) k x
  have hb : 0 < Real.exp m.clockTolerance * Real.exp m.clockTolerance :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hLA : ∀ᵐ ω ∂P, ∀ r k, latencyByAgeOf m world la c u adaptTime Δ ρ σ B n ω r k
      ≤ (∑ r : Fin R, |latencyAtZero m la c u adaptTime Δ ρ (σ r)|)
        + Real.exp m.clockTolerance * Real.exp m.clockTolerance
          * refAge m (world ω) la c u adaptTime r (n ω r) k :=
    ae_of_all _ fun ω r k => (latencyByAge_le_refAge m (world ω) la c u adaptTime Δ ρ (σ r) r
      (B ω r) (n ω r) k).trans (by
        have h1 := Finset.single_le_sum
          (f := fun r => |latencyAtZero m la c u adaptTime Δ ρ (σ r)|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ r)
        have h2 := le_abs_self (latencyAtZero m la c u adaptTime Δ ρ (σ r))
        linarith)
  have hcov := ae_out_cover_of_expTail hD hB (fun r => (hCa r).le) hαa hb hA hLA
  have hexc : ∀ r, ∃ C' α' : ℝ, 0 ≤ C' ∧ 0 < α' ∧ ∀ N i : ℕ,
      P {ω | sampleCap m f N + i < Ns ω N r}
        ≤ ENNReal.ofReal (C' * Real.exp (-α' * i)) := fun r => by
    obtain ⟨C', α', hC', hα', h⟩ := exists_measure_lt_coverCountOf_le hD hB r (hCa r).le
      (hαa r) hb (hA r) (hLA.mono fun ω h k => h r k) (hcov.mono fun ω h => h r)
    refine ⟨C', α', hC', hα', fun N i => (measure_mono fun ω hω => ?_).trans (h N i)⟩
    have h' : sampleCap m f N + i < Ns ω N r := hω
    rw [hNs ω N r] at h'
    exact h'
  refine ⟨fun r => (K r + Ca r) / 2, fun r => αa r / 2,
    fun r => div_nonneg (add_nonneg (hK0 r) (hCa r).le) zero_le_two,
    fun r => half_pos (hαa r), fun Λ hΛ => ?_⟩
  refine adaptive_avgExpectedCost_le_of_tails hD hB hexH hmsg hfr hNw hsub hst hsubS hstS
    hsubC hstC hjit hsubD hsubH hgap hsubDr hsubHr hgapr hbuf hroom
    hR hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild hT hbd htl hθ hε hδ0 σ σ₀ hΛ hcmax y
    hCα hCβ htick (fun r => (hCa r).le) hαa hb hA hLA hcov hs hNs ?_ hq hpφ0 hμ0
    (fun r => mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hν (hpc r))
      (div_nonneg (add_nonneg (hK0 r) (hCa r).le) zero_le_two)) (Real.exp_pos _).le) hν)
    (fun r => mul_nonneg (mul_nonneg (mul_nonneg
      (devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε zero_le_one (σ r))
      (div_nonneg (add_nonneg (hK0 r) (hCa r).le) zero_le_two)) (Real.exp_pos _).le) hν)
    hlate hlow (fun r => ?_) (fun r => ?_) k₀ hfarP hmuted
  · filter_upwards [hrun, hD.ae_regular] with ω h hd
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun r k x hx =>
      run_latency_le_latencyByAge (hB ω).toDevices hd (h.1 r) hu hh hΔ hρ0 htl (σ r)
        (h.2.2.1 r) hx⟩
  · obtain ⟨C', α', hC', hα', h⟩ := hexc r
    refine (hK r world la c u adaptTime r (fun ω => B ω r) (fun ω => n ω r)
      (fun N ω => Ns ω N r + 1) (fun N => sampleCap m f N + 1) _ _ Λ _ C' α'
      (add_nonneg hν (hpc r)) hν hC' hα' (hA r)
      (fun s hs => add_nonneg (mul_nonneg hν hs) (hpc r))
      (fun s hs => linear_le_sq hν (hpc r) hs)
      ((((growthRateLe_sampleCap m f).add (GrowthRateLe.const 1)).mono
        (le_of_eq (add_zero _))).mono_fun fun N => le_of_eq (by push_cast; ring))
      fun N i => (measure_mono fun ω hω => ?_).trans (h N i)).mono (le_of_eq ?_)
    · have h' : sampleCap m f N + 1 + i < Ns ω N r + 1 := hω
      show sampleCap m f N + i < Ns ω N r
      omega
    · rw [show -αa r * Λ / 2 = -(αa r / 2) * Λ by ring]
  · obtain ⟨C', α', hC', hα', h⟩ := hexc r
    refine (hK r world la c u adaptTime r (fun ω => B ω r) (fun ω => n ω r)
      (fun N ω => Ns ω N r) (sampleCap m f) _ _ Λ _ C' α'
      (devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε zero_le_one (σ r)) hν hC' hα' (hA r)
      (fun s hs => devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε hs (σ r))
      (fun s hs => devAtAge_le_sq m la c adaptTime hu hh hΔ hρ0 hε hs (σ r))
      (growthRateLe_sampleCap m f) h).mono (le_of_eq ?_)
    rw [show -αa r * Λ / 2 = -(αa r / 2) * Λ by ring]

/-- **Direct `heldAndLate`-rate variant of `adaptive_avgExpectedCost_le_of_refAge`**
(`adaptive_avgExpectedCost_le_of_heldAndLate_refAge`). -/
theorem adaptive_avgExpectedCost_le_of_heldAndLate_refAge {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R} (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hexH : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Nw : ℕ}
    (hmsg : (m.captureBuffer + Nw) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + Nw) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hNw : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((Nw + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {θl Ml θj Mj θd Md θh Mh : ℝ}
    (hsub : MemberSubExp f θl Ml) (hst : MemberStable f θl Ml)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θl Ml)
    (hstS : ∀ h, f.stormRate h * (Ml - 1) ≤ θl)
    (hsubC : SubExpLaw f.channelStormLaw θl Ml) (hstC : f.channelStormRate * (Ml - 1) ≤ θl)
    (hjit : JitterSubExp f θj Mj)
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) {θp Mp θq Mq : Fin R → ℝ}
    (hsubDr : ∀ r, SubExpLaw (f.deviceJitterLaw (some (m.device r))) (θp r) (Mp r))
    (hsubHr : ∀ r, SubExpLaw (f.hostPauseLength (m.host r)) (θq r) (Mq r))
    (hgapr : ∀ r, f.hostPauseRate (m.host r) * (Mq r - 1) < θq r)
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
    (σ : Fin R → ℝ) (σ₀ : ℝ) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ}
    (hs : ∀ ω N, s ω N = coverStepOf m world la c u adaptTime
      (coverTimeOf hB (latencyByAgeOf m world la c u adaptTime Δ ρ σ B n) B) ω N)
    (hNs : ∀ ω N r, Ns ω N r = coverCountOf hB r
      (fun ω => latencyByAgeOf m world la c u adaptTime Δ ρ σ B n ω r) N ω)
    (hrun : ∀ᵐ ω ∂P, (∀ r, RunRequests m (world ω) la c u adaptTime r (B ω r) (n ω r))
      ∧ (∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s)
      ∧ (∀ r k, (world ω).captured (X ω r k) = ((world ω).speaker r).out k
          - runAim m (world ω) la c u adaptTime r (n ω r) (σ r) k)
      ∧ (∀ j, (world ω).source.capture (j + 1) - (world ω).source.capture j ≤ δ)
      ∧ (∀ j, (world ω).target j = m.targetLatency))
    {Hrate : ℝ} {pφ μ : Fin R → ℝ} (hH0 : 0 ≤ Hrate)
    (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r)
    (hHeld : MeanRateLe P (fun N ω => heldAndLate (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la
      (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
      (senderRound m (world ω) la c u adaptTime (s ω N) + 1)) Hrate)
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (k₀ : ℕ)
    (hfarP : ∀ r k, k₀ ≤ k → P {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|}
      ≤ ENNReal.ofReal (pφ r))
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r)) :
    ∃ Kc αc : Fin R → ℝ, (∀ r, 0 ≤ Kc r) ∧ (∀ r, 0 < αc r) ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
        ≤ ENNReal.ofReal (runCostRateOfHeld m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ C Hrate
          (m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ))
          (m.rate * Real.exp m.clockTolerance)
          (fun r => pφ r * (m.rate * Real.exp m.clockTolerance)) μ
          (fun r => (m.rate * Real.exp m.clockTolerance
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate))
            * Kc r * Real.exp (-αc r * Λ) * (m.rate * Real.exp m.clockTolerance))
          (fun r => devAtAge m la c u adaptTime Δ ρ ε (σ r) 1
            * Kc r * Real.exp (-αc r * Λ) * (m.rate * Real.exp m.clockTolerance))) := by
  have _ := hD.prob
  have hu : 0 ≤ u := by
    have h1 := Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])
    linarith
  have hν : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hpc : ∀ r, 0 ≤ potentialCap m la c u adaptTime Δ
      ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate) := fun r =>
    potentialCap_nonneg m la c u adaptTime hh hΔ
      (add_nonneg (add_nonneg hmax (abs_nonneg _)) (one_div_pos.2 m.rate_pos).le)
  choose Ca αa hCa hαa htailA using fun r => streaming_refAge_expTail (world := world) hD hB
    hexH la c u hT hmsg hfr hNw hsub hst (hsubS m.sender) (hstS m.sender) hsubC hstC hjit hsubD
    hbuf r (hsubDr r) (hsubHr r) (hgapr r)
  choose K hK0 hK using fun r =>
    exists_meanRateLe_refAgeTail (P := P) (m := m) (hCa r).le (hαa r)
  have hA : ∀ r k (x : ℝ), P {ω | x < refAge m (world ω) la c u adaptTime r (n ω r) k}
      ≤ ENNReal.ofReal (Ca r * Real.exp (-αa r * x)) := fun r k x =>
    htailA r (fun ω => B ω r) (fun ω => n ω r) (hrun.mono fun ω h => h.1 r) k x
  have hb : 0 < Real.exp m.clockTolerance * Real.exp m.clockTolerance :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hLA : ∀ᵐ ω ∂P, ∀ r k, latencyByAgeOf m world la c u adaptTime Δ ρ σ B n ω r k
      ≤ (∑ r : Fin R, |latencyAtZero m la c u adaptTime Δ ρ (σ r)|)
        + Real.exp m.clockTolerance * Real.exp m.clockTolerance
          * refAge m (world ω) la c u adaptTime r (n ω r) k :=
    ae_of_all _ fun ω r k => (latencyByAge_le_refAge m (world ω) la c u adaptTime Δ ρ (σ r) r
      (B ω r) (n ω r) k).trans (by
        have h1 := Finset.single_le_sum
          (f := fun r => |latencyAtZero m la c u adaptTime Δ ρ (σ r)|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ r)
        have h2 := le_abs_self (latencyAtZero m la c u adaptTime Δ ρ (σ r))
        linarith)
  have hcov := ae_out_cover_of_expTail hD hB (fun r => (hCa r).le) hαa hb hA hLA
  have hexc : ∀ r, ∃ C' α' : ℝ, 0 ≤ C' ∧ 0 < α' ∧ ∀ N i : ℕ,
      P {ω | sampleCap m f N + i < Ns ω N r}
        ≤ ENNReal.ofReal (C' * Real.exp (-α' * i)) := fun r => by
    obtain ⟨C', α', hC', hα', h⟩ := exists_measure_lt_coverCountOf_le hD hB r (hCa r).le
      (hαa r) hb (hA r) (hLA.mono fun ω h k => h r k) (hcov.mono fun ω h => h r)
    refine ⟨C', α', hC', hα', fun N i => (measure_mono fun ω hω => ?_).trans (h N i)⟩
    have h' : sampleCap m f N + i < Ns ω N r := hω
    rw [hNs ω N r] at h'; exact h'
  refine ⟨fun r => (K r + Ca r) / 2, fun r => αa r / 2,
    fun r => div_nonneg (add_nonneg (hK0 r) (hCa r).le) zero_le_two,
    fun r => half_pos (hαa r), fun Λ hΛ => ?_⟩
  refine adaptive_avgExpectedCost_le_of_heldAndLate_tails hD hB hexH hsubD hsubH hgap hsubDr hsubHr
    hgapr hR hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild hT hbd htl hθ hε hδ0 σ σ₀ hΛ hCα
    hCβ htick (fun r => (hCa r).le) hαa hb hA hLA hcov hs hNs ?_ hH0 hpφ0 hμ0
    (fun r => mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hν (hpc r))
      (div_nonneg (add_nonneg (hK0 r) (hCa r).le) zero_le_two)) (Real.exp_pos _).le) hν)
    (fun r => mul_nonneg (mul_nonneg (mul_nonneg
      (devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε zero_le_one (σ r))
      (div_nonneg (add_nonneg (hK0 r) (hCa r).le) zero_le_two)) (Real.exp_pos _).le) hν)
    hHeld hlow (fun r => ?_) (fun r => ?_) k₀ hfarP hmuted
  · filter_upwards [hrun, hD.ae_regular] with ω h hd
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun r k x hx =>
      run_latency_le_latencyByAge (hB ω).toDevices hd (h.1 r) hu hh hΔ hρ0 htl (σ r)
        (h.2.2.1 r) hx⟩
  · obtain ⟨C', α', hC', hα', h⟩ := hexc r
    refine (hK r world la c u adaptTime r (fun ω => B ω r) (fun ω => n ω r)
      (fun N ω => Ns ω N r + 1) (fun N => sampleCap m f N + 1) _ _ Λ _ C' α'
      (add_nonneg hν (hpc r)) hν hC' hα' (hA r)
      (fun s hs => add_nonneg (mul_nonneg hν hs) (hpc r))
      (fun s hs => linear_le_sq hν (hpc r) hs)
      ((((growthRateLe_sampleCap m f).add (GrowthRateLe.const 1)).mono
        (le_of_eq (add_zero _))).mono_fun fun N => le_of_eq (by push_cast; ring))
      fun N i => (measure_mono fun ω hω => ?_).trans (h N i)).mono (le_of_eq ?_)
    · have h' : sampleCap m f N + 1 + i < Ns ω N r + 1 := hω
      show sampleCap m f N + i < Ns ω N r; omega
    · rw [show -αa r * Λ / 2 = -(αa r / 2) * Λ by ring]
  · obtain ⟨C', α', hC', hα', h⟩ := hexc r
    refine (hK r world la c u adaptTime r (fun ω => B ω r) (fun ω => n ω r)
      (fun N ω => Ns ω N r) (sampleCap m f) _ _ Λ _ C' α'
      (devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε zero_le_one (σ r)) hν hC' hα' (hA r)
      (fun s hs => devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε hs (σ r))
      (fun s hs => devAtAge_le_sq m la c adaptTime hu hh hΔ hρ0 hε hs (σ r))
      (growthRateLe_sampleCap m f) h).mono (le_of_eq ?_)
    rw [show -αa r * Λ / 2 = -(αa r / 2) * Λ by ring]

end Cost

end Unisono.Solutions.Adaptive

end
