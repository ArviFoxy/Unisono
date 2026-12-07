/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanRefAge
public import Unisono.Solutions.Adaptive.RunSetup
public import Unisono.Solutions.Adaptive.AlgorithmArqBridge

/-!
# The requests, the reference positions and the counts of the run of an outcome

`adaptive_avgExpectedCost_le_of_refAge` of `Unisono.Solutions.Adaptive.MeanRefAge` is stated for
any blocks `B`, steps `n` and reference positions `X` of the output samples that a run has, and
asks that the run passes every true time, that the capture gaps are bounded and that the target
latency is constant. This file fixes them for the run of the adaptive algorithm in the world of
every outcome, and shows these facts in a member of the streaming model.

* `runBlockOf`, `runStepOf`: the block of every output sample of a speaker and the step of the
  run that handles the request of that block (`runRequests_of_exists`).
* `runPosOf`: the reference position of every output sample, at which the audio captured is the
  output time less the latency aimed at (`runPosOf_spec`).
* `meanRateLe_lowCount`: the samples with a reference position below a fixed position have mean
  rate zero.
* `adaptive_avgExpectedCost_le_of_run`: the bound of the average expected cost for these.

What this file does not show: the mean rate of the late blocks, and the probabilities of a far
target and of a muted sample. These remain hypotheses.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

section Defs

variable {H : Type} {R : ℕ} [DecidableEq H] {Ω : Type}

open Classical in
/-- **The block of every output sample of speaker `r`, in the run of the outcome `ω`**
(`runBlockOf`); zero when the run does not handle the requests of all samples. -/
def runBlockOf (m : Told H R) (world : Ω → World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ω : Ω) (r : Fin R) : ℕ → ℕ :=
  if h : ∃ B n : ℕ → ℕ, RunRequests m (world ω) la c u adaptTime r B n then h.choose
  else fun _ => 0

open Classical in
/-- **The step of the run of the outcome `ω` that handles the request of the block of every
output sample of speaker `r`** (`runStepOf`); zero when the run does not handle the requests of
all samples. -/
def runStepOf (m : Told H R) (world : Ω → World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ω : Ω) (r : Fin R) : ℕ → ℕ :=
  if h : ∃ B n : ℕ → ℕ, RunRequests m (world ω) la c u adaptTime r B n then h.choose_spec.choose
  else fun _ => 0

/-- The blocks and the steps of the outcome are those of the requests of its run, when the run
handles the requests of all samples. -/
theorem runRequests_of_exists {m : Told H R} {world : Ω → World H R} {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ω : Ω} {r : Fin R}
    (h : ∃ B n : ℕ → ℕ, RunRequests m (world ω) la c u adaptTime r B n) :
    RunRequests m (world ω) la c u adaptTime r (runBlockOf m world la c u adaptTime ω r)
      (runStepOf m world la c u adaptTime ω r) := by
  unfold runBlockOf runStepOf
  rw [dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec

open Classical in
/-- **The reference position of every output sample of speaker `r`, in the run of the outcome
`ω`** (`runPosOf`): a position of the source whose capture time is the output time of the sample
less the latency aimed at; zero when there is none. -/
def runPosOf (m : Told H R) (world : Ω → World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (σ : Fin R → ℝ) (ω : Ω) (r : Fin R) : ℕ → ℝ :=
  if h : ∃ X : ℕ → ℝ, ∀ k, (world ω).captured (X k) = ((world ω).speaker r).out k
      - runAim m (world ω) la c u adaptTime r (runStepOf m world la c u adaptTime ω r) (σ r) k
  then h.choose else fun _ => 0

theorem runPosOf_spec {m : Told H R} {world : Ω → World H R} {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {σ : Fin R → ℝ} {ω : Ω} {r : Fin R}
    (h : ∃ X : ℕ → ℝ, ∀ k, (world ω).captured (X k) = ((world ω).speaker r).out k
      - runAim m (world ω) la c u adaptTime r (runStepOf m world la c u adaptTime ω r) (σ r) k)
    (k : ℕ) :
    (world ω).captured (runPosOf m world la c u adaptTime σ ω r k)
      = ((world ω).speaker r).out k - runAim m (world ω) la c u adaptTime r
          (runStepOf m world la c u adaptTime ω r) (σ r) k := by
  unfold runPosOf
  rw [dite_eq_left h]
  exact h.choose_spec k

end Defs

section Low

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

omit [DecidableEq H] [Countable H] [MeasurableSpace Ω] in
/-- The bound of the output samples before a time grows with the time. -/
theorem outIndexCap_mono (m : Told H R) (f : Member m) (r : Fin R) {s t : ℝ} (h : s ≤ t) :
    outIndexCap m f r s ≤ outIndexCap m f r t := by
  unfold outIndexCap
  have h1 : s + outZeroBound m f r ≤ t + outZeroBound m f r := by linarith
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 m.rate_pos.le) (Real.exp_pos _).le)

/-- **The samples with a reference position below a fixed position have mean rate zero**
(`meanRateLe_lowCount`): in a member of the streaming model they are among the samples that
leave before a fixed time. -/
theorem meanRateLe_lowCount (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {la : ℕ+} {c : Weights} {u adaptTime : ℝ} (htl : 0 ≤ m.targetLatency) (r : Fin R)
    {n : Ω → ℕ → ℕ} (σ : ℝ) {X : Ω → ℕ → ℝ}
    (hX : ∀ᵐ ω ∂P, ∀ k, (world ω).captured (X ω k) = ((world ω).speaker r).out k
      - runAim m (world ω) la c u adaptTime r (n ω) σ k) (E : ℝ) (J : ℕ → Ω → ℕ) :
    MeanRateLe P (fun N ω => (lowCount (X ω) E (J N ω) : ℝ)) 0 := by
  have _ := hD.prob
  refine MeanRateLe.of_le_const (b := (outIndexCap m f r (captureZeroBound m f
    + max E 0 * (Real.exp m.clockTolerance / m.rate)
    + ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1) : ℝ)) fun N => ?_
  filter_upwards [hX, hD.ae_regular, streaming_ae_abs_offset_le hD m.sender,
    streaming_ae_abs_offset_le hD (m.host r)] with ω hXω hd hoS hoR
  have hw := (hB ω).toDevices
  have h1 := lowCount_le hw hd htl r (n ω) σ hXω E (J N ω)
  have h2 := outIndexBefore_le_outIndexCap (hB ω) hd (hD.shaped ω) r hoR
    ((world ω).captured E + ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1)
  have h3 := (devices_captured_sub_bounds hw hd (le_max_left E 0)).1
  have h4 := (devices_captured_sub_bounds hw hd (le_max_right E 0)).2
  have h5 := (world ω).captured_natCast 0
  rw [Nat.cast_zero] at h5
  have h6 := abs_le.1 (streaming_abs_capture_zero_le (hB ω) (hD.shaped ω) hoS)
  have h7 : 0 ≤ (max E 0 - E) * (Real.exp (-m.clockTolerance) / m.rate) :=
    mul_nonneg (sub_nonneg.2 (le_max_left E 0)) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  have h8 : (world ω).captured E ≤ captureZeroBound m f
      + max E 0 * (Real.exp m.clockTolerance / m.rate) := by
    rw [sub_zero] at h4
    linarith [h6.2]
  have h9 := outIndexCap_mono m f r (show (world ω).captured E
      + ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1
    ≤ captureZeroBound m f + max E 0 * (Real.exp m.clockTolerance / m.rate)
      + ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1 by linarith)
  exact_mod_cast (h1.trans h2).trans h9

end Low

section Cost

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}
  {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ : ℝ}

/-- **The average expected cost of the adaptive algorithm, at the requests and the reference
positions of its run** (`adaptive_avgExpectedCost_le_of_run`):
`adaptive_avgExpectedCost_le_of_refAge` at the blocks `runBlockOf`, the steps `runStepOf` and the
reference positions `runPosOf` of the run of every outcome. In a member of the streaming model
the run handles the request of every sample and passes every true time, the capture gaps are at
most `e^κ / rate`, the target latency is constant, and the samples with a low reference position
have mean rate zero. -/
theorem adaptive_avgExpectedCost_le_of_run {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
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
    (hδ : Real.exp m.clockTolerance / m.rate ≤ δ)
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    (hroom : ⌊(ToldConfig.ofTold m).rateBound / (paramsOfTold m la c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m la c u adaptTime).fbMsgs)
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ}
    (hBdef : B = runBlockOf m world la c u adaptTime)
    (hndef : n = runStepOf m world la c u adaptTime)
    (hXdef : X = runPosOf m world la c u adaptTime σ)
    (hs : ∀ ω N, s ω N = coverStepOf m world la c u adaptTime
      (coverTimeOf hB (latencyByAgeOf m world la c u adaptTime Δ ρ σ B n) B) ω N)
    (hNs : ∀ ω N r, Ns ω N r = coverCountOf hB r
      (fun ω => latencyByAgeOf m world la c u adaptTime Δ ρ σ B n ω r) N ω)
    {q pφ μ : Fin R → ℝ} (hq : ∀ r, 0 ≤ q r) (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r)
    (hlate : ∀ r, MeanRateLe P (fun N ω => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la (s ω N) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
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
  subst hBdef hndef hXdef
  have hreq : ∀ᵐ ω ∂P, ∀ r, RunRequests m (world ω) la c u adaptTime r
      (runBlockOf m world la c u adaptTime ω r) (runStepOf m world la c u adaptTime ω r) := by
    filter_upwards [hD.ae_regular] with ω hd r
    exact runRequests_of_exists (exists_runRequests m (world ω) la c u adaptTime
      (fun T => (adaptive_passes (hB ω) hexH hd la c u hT la T).imp fun _ h => h.le) r)
  have hX : ∀ᵐ ω ∂P, ∀ r k, (world ω).captured (runPosOf m world la c u adaptTime σ ω r k)
      = ((world ω).speaker r).out k - runAim m (world ω) la c u adaptTime r
          (runStepOf m world la c u adaptTime ω r) (σ r) k := by
    filter_upwards [hD.ae_regular] with ω hd r k
    exact runPosOf_spec (exists_positions (hB ω).toDevices hd r _) k
  refine adaptive_avgExpectedCost_le_of_refAge hD hB hexH hmsg hfr hNw hsub hst hsubS hstS hsubC
    hstC hjit hsubD hbuf hsubH hgap hsubDr hsubHr hgapr hR hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ
    hρ hρr hmild hT hbd htl hθ hε hδ0 σ σ₀ hcmax y hCα hCβ htick hroom hs hNs ?_ hq hpφ0 hμ0
    hlate (fun r => ?_) k₀ hfarP hmuted
  · filter_upwards [hD.ae_regular, hreq, hX] with ω hd hreqω hXω
    exact ⟨hreqω, fun T => adaptive_passes (hB ω) hexH hd la c u hT la T, hXω,
      fun j => ((devices_capture_succ_bounds (hB ω).toDevices hd j).2).trans hδ,
      (hB ω).target_eq⟩
  · exact meanRateLe_lowCount hD hB htl r (σ r) (hX.mono fun ω h k => h r k) E
      (fun N ω => Ns ω N r)

/-- **Direct `heldAndLate`-rate variant of `adaptive_avgExpectedCost_le_of_run`**
(`adaptive_avgExpectedCost_le_of_heldAndLate_run`). -/
theorem adaptive_avgExpectedCost_le_of_heldAndLate_run {Ω : Type} [MeasurableSpace Ω]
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
    (hδ : Real.exp m.clockTolerance / m.rate ≤ δ)
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ}
    (hBdef : B = runBlockOf m world la c u adaptTime)
    (hndef : n = runStepOf m world la c u adaptTime)
    (hXdef : X = runPosOf m world la c u adaptTime σ)
    (hs : ∀ ω N, s ω N = coverStepOf m world la c u adaptTime
      (coverTimeOf hB (latencyByAgeOf m world la c u adaptTime Δ ρ σ B n) B) ω N)
    (hNs : ∀ ω N r, Ns ω N r = coverCountOf hB r
      (fun ω => latencyByAgeOf m world la c u adaptTime Δ ρ σ B n ω r) N ω)
    {Hrate : ℝ} {pφ μ : Fin R → ℝ} (hH0 : 0 ≤ Hrate)
    (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r)
    (hHeld : MeanRateLe P (fun N ω => heldAndLate (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la
      (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
      (senderRound m (world ω) la c u adaptTime (s ω N) + 1)) Hrate)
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
  subst hBdef hndef hXdef
  have hreq : ∀ᵐ ω ∂P, ∀ r, RunRequests m (world ω) la c u adaptTime r
      (runBlockOf m world la c u adaptTime ω r) (runStepOf m world la c u adaptTime ω r) := by
    filter_upwards [hD.ae_regular] with ω hd r
    exact runRequests_of_exists (exists_runRequests m (world ω) la c u adaptTime
      (fun T => (adaptive_passes (hB ω) hexH hd la c u hT la T).imp fun _ h => h.le) r)
  have hX : ∀ᵐ ω ∂P, ∀ r k, (world ω).captured (runPosOf m world la c u adaptTime σ ω r k)
      = ((world ω).speaker r).out k - runAim m (world ω) la c u adaptTime r
          (runStepOf m world la c u adaptTime ω r) (σ r) k := by
    filter_upwards [hD.ae_regular] with ω hd r k
    exact runPosOf_spec (exists_positions (hB ω).toDevices hd r _) k
  refine adaptive_avgExpectedCost_le_of_heldAndLate_refAge hD hB hexH hmsg hfr hNw hsub hst hsubS
    hstS hsubC hstC hjit hsubD hbuf hsubH hgap hsubDr hsubHr hgapr hR hu1 hg hh hκ hχ0 hχ1 hδu hΔ
    hρ0 hEρ hρ hρr hmild hT hbd htl hθ hε hδ0 σ σ₀ hCα hCβ htick hs hNs ?_ hH0 hpφ0 hμ0 hHeld
    (fun r => ?_) k₀ hfarP hmuted
  · filter_upwards [hD.ae_regular, hreq, hX] with ω hd hreqω hXω
    exact ⟨hreqω, fun T => adaptive_passes (hB ω) hexH hd la c u hT la T, hXω,
      fun j => ((devices_capture_succ_bounds (hB ω).toDevices hd j).2).trans hδ,
      (hB ω).target_eq⟩
  · exact meanRateLe_lowCount hD hB htl r (σ r) (hX.mono fun ω h k => h r k) E
      (fun N ω => Ns ω N r)

end Cost

end Unisono.Solutions.Adaptive

end
