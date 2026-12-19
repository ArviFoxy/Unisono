/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanRun

/-!
# The mean rates of a run that follow from the blocks captured

`adaptive_avgExpectedCost_le_runCostRate` of `Unisono.Solutions.Adaptive.MeanRun` asks for the
mean rates of several counts of a run in a random world. This file shows those that follow, in
every outcome, from the blocks that the sender captures and from a bound of the blocks handed
over between two timer events of the sender. It is the counterpart for means of
`Unisono.Solutions.Adaptive.RunStepRates`.

* `meanRateLe_senderRound_sq`, `meanRateLe_senderRound`: the square of the number of rounds has
  a mean that grows at most linearly, so the number of rounds has mean rate `0`.
* `meanRateLe_roundBlocks_one`, `meanRateLe_timerBlocks_sum`: the blocks of the first round and
  the blocks handed over since the last timer event, summed over the round ends, have mean rate
  `0` when the square of the largest number of blocks between two timer events has mean rate
  `0`.

What this file does not show: the mean rates that depend on the draws of the world.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {la : ℕ+} {c : Weights}
  {u adaptTime : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
  {s : Ω → ℕ → ℕ}

/-- **The mean of the square of the number of rounds grows at most linearly**
(`meanRateLe_senderRound_sq`): at rate `2 blockDur / adaptTime` times the mean rate of the
blocks captured. -/
theorem meanRateLe_senderRound_sq (hT : 0 < adaptTime)
    (hbd : 0 ≤ (ToldConfig.ofTold m).blockDur) {βU : ℝ}
    (hβU : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ)) βU) :
    MeanRateLe P (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ) ^ 2)
      (2 * (ToldConfig.ofTold m).blockDur / adaptTime * βU) :=
  (hβU.const_mul (div_nonneg (mul_nonneg zero_le_two hbd) hT.le)).mono_fun fun N =>
    ae_of_all _ fun ω => by
      have h := sender_round_sq_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
        (world ω) la (show 0 < (paramsOfTold m la c u adaptTime).adaptTime from hT) hbd (s ω N)
      simp only [show (paramsOfTold m la c u adaptTime).adaptTime = adaptTime from rfl] at h
      refine h.trans (le_of_eq ?_)
      ring

/-- **The number of rounds has mean rate `0`** (`meanRateLe_senderRound`). -/
theorem meanRateLe_senderRound [IsProbabilityMeasure P] (hT : 0 < adaptTime)
    (hbd : 0 ≤ (ToldConfig.ofTold m).blockDur) {βU : ℝ} (hβU0 : 0 ≤ βU)
    (hβU : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ)) βU) :
    MeanRateLe P (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ)) 0 :=
  (meanRateLe_senderRound_sq hT hbd hβU).of_sq
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hbd) hT.le) hβU0)

/-- **The blocks of the first round have mean rate `0`** (`meanRateLe_roundBlocks_one`) when
the blocks handed over between two timer events of the sender do. -/
theorem meanRateLe_roundBlocks_one [IsProbabilityMeasure P] (hT : 0 ≤ adaptTime)
    (hbd : 0 < (ToldConfig.ofTold m).blockDur) {G : ℕ → Ω → ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ N, ∀ s' ≤ s ω N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la s' : ℝ) ≤ G N ω)
    (hG0 : MeanRateLe P G 0) :
    MeanRateLe P (fun N ω => (roundBlocks m (world ω) la c u adaptTime (s ω N) 1 : ℝ)) 0 :=
  (((MeanRateLe.const (adaptTime / (ToldConfig.ofTold m).blockDur)).add hG0).mono_fun
    fun N => hG.mono fun ω hω => by
      have h := roundEnd_blocks_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
        (world ω) la (show 0 ≤ (paramsOfTold m la c u adaptTime).adaptTime from hT)
        (s := s ω N) (e := 0) (Nat.zero_le _)
      simp only [show (paramsOfTold m la c u adaptTime).adaptTime = adaptTime from rfl] at h
      have h0 : (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω)
          la (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
            (s ω N)) 0 : ℝ) = 0 := Nat.cast_zero
      have hg := hω N _ (roundEnd_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
        (world ω) la (s ω N) 0)
      rw [h0, sub_zero] at h
      simp only [zero_add, Nat.cast_one, one_mul] at h
      have hc : adaptTime / (ToldConfig.ofTold m).blockDur * (ToldConfig.ofTold m).blockDur
          = adaptTime := div_mul_cancel₀ _ hbd.ne'
      have h1 : (roundBlocks m (world ω) la c u adaptTime (s ω N) 1 : ℝ)
          ≤ adaptTime / (ToldConfig.ofTold m).blockDur
            + timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
              (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
                (s ω N) 0) := by
        refine le_of_mul_le_mul_right ?_ hbd
        rw [add_mul, hc]
        exact h
      linarith).mono (le_of_eq (add_zero 0))

/-- **The blocks handed over since the last timer event, summed over the round ends, have mean
rate `0`** (`meanRateLe_timerBlocks_sum`) when the mean of the square of the number of rounds
grows at most linearly and the square of the largest number of blocks between two timer events
has mean rate `0`. -/
theorem meanRateLe_timerBlocks_sum {G : ℕ → Ω → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hsq : MeanRateLe P
      (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ) ^ 2) U)
    (hG : ∀ᵐ ω ∂P, ∀ N, ∀ s' ≤ s ω N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la s' : ℝ) ≤ G N ω)
    (hG2 : MeanRateLe P (fun N ω => G N ω ^ 2) 0) :
    MeanRateLe P (fun N ω =>
      ∑ e ∈ Finset.range (senderRound m (world ω) la c u adaptTime (s ω N)),
        (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
          (roundEnds m (world ω) la c u adaptTime (s ω N) (e + 1)) : ℝ)) 0 :=
  (MeanRateLe.mul_of_sq hU hsq hG2).mono_fun fun N => hG.mono fun ω hω =>
    (Finset.sum_le_sum fun e _ => hω N _ (roundEnd_le (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la (s ω N) (e + 1))).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

end Unisono.Solutions.Adaptive
