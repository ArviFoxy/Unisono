/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunLongRun

/-!
# The rates of a run that hold on every path

`run_cost_le_of_rates` of `Unisono.Solutions.Adaptive.RunLongRun` asks for the rates of several
counts of a run. This file shows those that follow, on every path, from the rate of the blocks
that the sender captures and from a bound of the blocks handed over between two timer events of
the sender.

* `roundBlocks_last`: the blocks captured when the round after the current one begins are those
  captured by the step.
* `growthRateLe_senderRound_sq`, `growthRateLe_senderRound`: the square of the number of rounds
  grows at most linearly, so the number of rounds has rate `0`.
* `growthRateLe_roundBlocks_one`, `growthRateLe_timerBlocks_sum`: the blocks of the first round
  and the blocks handed over since the last timer event, summed over the round ends, have rate
  `0` when the square of the largest number of blocks between two timer events has rate `0`.
* `lowCount_le`: the samples whose position is before a given time are finitely many.
* `run_cost_le_of_step_rates`: `run_cost_le_of_rates` with these rates discharged.

What this file does not show: the rates that depend on the draws of the world; these remain
hypotheses of `run_cost_le_of_step_rates`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ}

/-- The blocks that the sender has captured by step `s` of the run. -/
abbrev senderBlocks (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (s : ℕ) : ℕ :=
  (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
    (ToldConfig.ofTold m).sender).capCount

/-- The blocks captured when the round after the current one begins, seen from step `s`, are
those captured by step `s`. -/
theorem roundBlocks_last (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (s : ℕ) :
    roundBlocks m w la c u adaptTime s (senderRound m w la c u adaptTime s + 1)
      = senderBlocks m w la c u adaptTime s := by
  show (hostAt _ _ w la (roundEnd _ _ w la s (senderRound m w la c u adaptTime s)) _).capCount
    = _
  rw [roundEnd_of_le _ _ _ _ le_rfl]

/-- **The square of the number of rounds grows at most linearly**
(`growthRateLe_senderRound_sq`): at rate `2 blockDur / adaptTime` times the rate of the blocks
captured. -/
theorem growthRateLe_senderRound_sq (hT : 0 < adaptTime)
    (hbd : 0 ≤ (ToldConfig.ofTold m).blockDur) {s : ℕ → ℕ} {βU : ℝ}
    (hβU : GrowthRateLe (fun N => (senderBlocks m w la c u adaptTime (s N) : ℝ)) βU) :
    GrowthRateLe (fun N => (senderRound m w la c u adaptTime (s N) : ℝ) ^ 2)
      (2 * (ToldConfig.ofTold m).blockDur / adaptTime * βU) :=
  (hβU.const_mul (div_nonneg (mul_nonneg zero_le_two hbd) hT.le)).mono_fun fun N => by
    have h := sender_round_sq_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (show 0 < (paramsOfTold m la c u adaptTime).adaptTime from hT) hbd (s N)
    simp only [show (paramsOfTold m la c u adaptTime).adaptTime = adaptTime from rfl] at h
    refine h.trans (le_of_eq ?_)
    ring

/-- **The number of rounds has rate `0`** (`growthRateLe_senderRound`). -/
theorem growthRateLe_senderRound (hT : 0 < adaptTime)
    (hbd : 0 ≤ (ToldConfig.ofTold m).blockDur) {s : ℕ → ℕ} {βU : ℝ} (hβU0 : 0 ≤ βU)
    (hβU : GrowthRateLe (fun N => (senderBlocks m w la c u adaptTime (s N) : ℝ)) βU) :
    GrowthRateLe (fun N => (senderRound m w la c u adaptTime (s N) : ℝ)) 0 :=
  (growthRateLe_senderRound_sq hT hbd hβU).of_sq
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hbd) hT.le) hβU0)

/-- **The blocks of the first round have rate `0`** (`growthRateLe_roundBlocks_one`) when the
blocks handed over between two timer events of the sender do. -/
theorem growthRateLe_roundBlocks_one (hT : 0 ≤ adaptTime)
    (hbd : 0 < (ToldConfig.ofTold m).blockDur) {s : ℕ → ℕ} {G : ℕ → ℝ}
    (hG : ∀ N, ∀ s' ≤ s N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la s' : ℝ) ≤ G N)
    (hG0 : GrowthRateLe G 0) :
    GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N) 1 : ℝ)) 0 :=
  (((GrowthRateLe.const (adaptTime / (ToldConfig.ofTold m).blockDur)).add hG0).mono_fun
    fun N => by
      have h := roundEnd_blocks_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (show 0 ≤ (paramsOfTold m la c u adaptTime).adaptTime from hT) (s := s N) (e := 0)
        (Nat.zero_le _)
      simp only [show (paramsOfTold m la c u adaptTime).adaptTime = adaptTime from rfl] at h
      have h0 : (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (s N)) 0 : ℝ)
          = 0 := Nat.cast_zero
      have hg := hG N _ (roundEnd_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w
        la (s N) 0)
      rw [h0, sub_zero] at h
      simp only [zero_add, Nat.cast_one, one_mul] at h
      have hc : adaptTime / (ToldConfig.ofTold m).blockDur * (ToldConfig.ofTold m).blockDur
          = adaptTime := div_mul_cancel₀ _ hbd.ne'
      have h1 : (roundBlocks m w la c u adaptTime (s N) 1 : ℝ)
          ≤ adaptTime / (ToldConfig.ofTold m).blockDur
            + timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
              (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (s N) 0) := by
        refine le_of_mul_le_mul_right ?_ hbd
        rw [add_mul, hc]
        exact h
      linarith).mono (le_of_eq (add_zero 0))

/-- **The blocks handed over since the last timer event, summed over the round ends, have rate
`0`** (`growthRateLe_timerBlocks_sum`) when the square of the number of rounds grows at most
linearly and the square of the largest number of blocks between two timer events has rate
`0`. -/
theorem growthRateLe_timerBlocks_sum {s : ℕ → ℕ} {G : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hsq : GrowthRateLe (fun N => (senderRound m w la c u adaptTime (s N) : ℝ) ^ 2) U)
    (hG : ∀ N, ∀ s' ≤ s N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la s' : ℝ) ≤ G N)
    (hG2 : GrowthRateLe (fun N => G N ^ 2) 0) :
    GrowthRateLe (fun N => ∑ e ∈ Finset.range (senderRound m w la c u adaptTime (s N)),
      (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (s N) (e + 1)) : ℝ)) 0 :=
  (GrowthRateLe.mul_of_sq hU hsq hG2).mono_fun fun N =>
    (Finset.sum_le_sum fun e _ => hG N _ (roundEnd_le (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la (s N) (e + 1))).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

/-- **The samples with a position before a given time are finitely many** (`lowCount_le`): when
the positions `X k` of the samples of speaker `r` are those at which the audio captured is the
output time less the latency aimed at, the samples with `X k < E` are among those played before
a fixed time. -/
theorem lowCount_le (hw : Devices m f d w) (hd : d.Regular f) (htl : 0 ≤ m.targetLatency)
    (r : Fin R) (n : ℕ → ℕ) (σ : ℝ) {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (E : ℝ) (N : ℕ) :
    lowCount X E N ≤ outIndexBefore hw hd r
      (w.captured E + ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) + 1) := by
  unfold lowCount
  rw [← Finset.card_range (outIndexBefore hw hd r _)]
  refine Finset.card_le_card fun k hk => ?_
  rw [Finset.mem_filter] at hk
  rw [Finset.mem_range, ← out_lt_iff_lt_outIndexBefore]
  have h1 := (devices_captured_sub_bounds hw hd hk.2.le).1
  have h2 : 0 ≤ (E - X k) * (Real.exp (-m.clockTolerance) / m.rate) :=
    mul_nonneg (by linarith [hk.2]) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  have h3 := abs_runAim_le m w la c u adaptTime htl r n σ k
  have h4 := le_abs_self (runAim m w la c u adaptTime r n σ k)
  have h5 := hX k
  linarith

section Session

variable {Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The long-run cost of a run from the rates that depend on the draws**
(`run_cost_le_of_step_rates`): `run_cost_le_of_rates` with the rates that hold on every path
discharged. The steps `s N` and sample counts `Ns N r` cover the first `N` seconds, with the
request of sample `Ns N r + 1` of every speaker handled before step `s N`; the blocks captured
by step `s N` grow at a rate between `βL` and `βU`; and `G N` bounds the blocks handed over
between two timer events of the sender up to step `s N`, with the square of `G` of rate `0`. -/
theorem run_cost_le_of_step_rates (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    {s : ℕ → ℕ} {Ns : ℕ → Fin R → ℕ} {F : ℕ → ℝ}
    (hpos : ∀ N, 0 < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (s N)
      (ToldConfig.ofTold m).sender).capCount)
    (hI : ∀ (N : ℕ) j, 0 ≤ w.source.capture j → w.source.capture j < (N : ℝ) →
      j < (ToldConfig.ofTold m).capBlock * senderBlocks m w la c u adaptTime (s N))
    (hN : ∀ (N : ℕ) r, outIndexBefore hw hd r (N : ℝ) + 2 ≤ Ns N r)
    (hM : ∀ N r, n r (Ns N r + 1) + 1 ≤ s N)
    (hK : ∀ (N : ℕ) r k x,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, 0 ≤ w.source.capture j ∧ w.source.capture j < (N : ℝ) ∧ x ≤ (j : ℝ)) →
        k < Ns N r)
    (hF : ∀ N, ∀ t ≤ senderRound m w la c u adaptTime (s N) + 1,
      (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (s N)) (s N)
        (senderRound m w la c u adaptTime (s N) + 1)).inFlight t ≤ F N)
    {βU βL ν : ℝ} {q φ μ a₁ a₂ : Fin R → ℝ} (hβL0 : 0 ≤ βL) (hβLU : βL ≤ βU) (hν : 0 ≤ ν)
    (hq : ∀ r, 0 ≤ q r) (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r)
    (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hβU : GrowthRateLe (fun N => (senderBlocks m w la c u adaptTime (s N) : ℝ)) βU)
    (hβL : GrowthRateLe (fun N => -(senderBlocks m w la c u adaptTime (s N) : ℝ)) (-βL))
    {G : ℕ → ℝ} (hG : ∀ N, ∀ s' ≤ s N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la s' : ℝ) ≤ G N)
    (hG2 : GrowthRateLe (fun N => G N ^ 2) 0)
    (hFr : GrowthRateLe F 0)
    (hlate : ∀ r, GrowthRateLe (fun N => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la (s N) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hfar : ∀ r, GrowthRateLe (fun N =>
      (farCount m w la c u adaptTime r (B r) (n r) E (X r) (Ns N r + 1) : ℝ)) (φ r))
    (hmuted : ∀ r, GrowthRateLe (fun N =>
      (mutedOtherCount m w la c u adaptTime r (B r) (n r) (Ns N r) (s N) : ℝ)) (μ r))
    (hage₁ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
      (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns N r)) (a₂ r))
    (hNs : ∀ r, GrowthRateLe (fun N => (Ns N r : ℝ)) ν) :
    w.cost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν
          q φ μ a₁ a₂) := by
  have hβU0 : 0 ≤ βU := hβL0.trans hβLU
  have hc0 : 0 ≤ 2 * (ToldConfig.ofTold m).blockDur / adaptTime * βU :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two hbd.le) hT.le) hβU0
  have hsq := growthRateLe_senderRound_sq (m := m) (w := w) (la := la) (c := c) (u := u) hT
    hbd.le hβU
  have hrounds := hsq.of_sq hc0
  refine run_cost_le_of_rates hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild hpass hT.le
    hbd htl hθ hε hδ0 σ σ₀ hX hΛ hδ htgt hamin0 hamin hcmax y hCα hCβ hfin hpos
    (by simpa only [roundBlocks_last] using hI) hN
    (fun N r k hk => ((hreq r).step_mono (show k ≤ Ns N r + 1 by omega)).trans_lt
      (Nat.lt_of_succ_le (hM N r)))
    hK hF hβL0 hβLU hν hq hφ hμ ha₁ ha₂ (by simpa only [roundBlocks_last] using hβU)
    (by simpa only [roundBlocks_last] using hβL)
    (growthRateLe_roundBlocks_one hT.le hbd hG (hG2.of_sq le_rfl)) hrounds
    (growthRateLe_timerBlocks_sum hc0 hsq hG hG2) hFr hlate hfar hmuted
    (fun r => GrowthRateLe.of_le_const fun N =>
      Nat.cast_le.2 (lowCount_le hw hd htl r (n r) (σ r) (hX r) E (Ns N r)))
    (fun r => hrounds.mono_fun fun N => Nat.cast_le.2
      ((host_epochId_le_sender _ _ w la _ (w.host r)).trans
        (sender_epochId_mono _ _ w la ((Nat.le_succ _).trans (hM N r)))))
    hage₁ hage₂ hNs

end Session

end Unisono.Solutions.Adaptive
