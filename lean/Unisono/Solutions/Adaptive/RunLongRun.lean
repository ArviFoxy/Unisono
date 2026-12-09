/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.GrowthRate

/-!
# The long-run cost of a run from the long-run rates of its counts

`run_cost_le_fixedCost_of_step` of `Unisono.Solutions.Adaptive.RunMaster` bounds the cost of a
session by counts of events of the run up to a step `s` and up to `N r` output samples. This
file takes, for every whole number `N` of seconds, a step `s N` and sample counts `Ns N r` that
cover the first `N` seconds, and rates at which the counts grow with `N`
(`GrowthRateLe` of `Unisono.Solutions.Adaptive.GrowthRate`), and bounds the long-run cost.

* `outsideRate`, `speakerFrameRate`, `speakerOutputRate`: the rates of `outsideBound`,
  `speakerFrameBound` and `speakerOutputBound` when their counts grow at given rates
  (`growthRateLe_outsideBound`, `growthRateLe_speakerFrameBound`,
  `growthRateLe_speakerOutputBound`). Counts of the rounds reached, of the samples with a low
  position and of the frames missed at the first sample must have rate `0`.
* `exists_windowFirstMiss_le`: the frames missed at the first played sample of a window are
  bounded however long the window is.
* `runCostRate`: the bound of the long-run cost. With `βU` and `βL` the largest and least number
  of blocks per second, `q r` the records of speaker `r` per second that are late at the fixed
  decision `y`, `φ r` the samples per second with a far target, `μ r` those muted for another
  cause, `a₁ r` and `a₂ r` the rates of the two sums over old capture references, and `ν` the
  samples per second, it is `C` times `2 (βU holdCost y + late weight * ∑ q r) - βL amin`, plus
  the rates of the two remainders of the master inequality.
* `run_cost_le_of_rates`: the long-run cost of a run is at most `runCostRate`.

What this file does not show: that steps and sample counts covering the first `N` seconds
exist, and any of the rates; these are hypotheses of `run_cost_le_of_rates`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-! ## Signs and linearity of the parts -/

omit [DecidableEq H] in
/-- What a bad sample costs at most is not negative. -/
theorem badSampleCost_nonneg (m : Told H R) (c : Weights) {u Δ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfall : 0 ≤ runFall m c u Δ) : 0 ≤ badSampleCost m c u Δ ρ := by
  unfold badSampleCost
  have he : 1 ≤ Real.exp m.clockTolerance := Real.one_le_exp m.clockTolerance_nonneg
  have he0 : 0 ≤ Real.exp m.clockTolerance := (Real.exp_pos _).le
  have h1 : 0 ≤ Real.exp m.clockTolerance * (ρ + 1) - 1 := by nlinarith
  have h2 := mul_nonneg he0 he0
  have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he0) h1
  have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2) hfall
  have h5 := mul_nonneg c.missed.coe_nonneg (by linarith :
    0 ≤ 2 * (Real.exp m.clockTolerance * Real.exp m.clockTolerance)
      + 2 * Real.exp m.clockTolerance * (Real.exp m.clockTolerance * (ρ + 1) - 1)
      + 2 * (Real.exp m.clockTolerance * Real.exp m.clockTolerance) * runFall m c u Δ)
  have h6 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) c.roughness.coe_nonneg)
    (badSampleRoughness_nonneg m u)
  have h7 := c.discontinuities.coe_nonneg
  linarith

omit [DecidableEq H] in
/-- `mismatchBound` is proportional to the number of rounds. -/
theorem mismatchBound_eq_mul (m : Told H R) (la : ℕ+) (u : ℝ) (nr : ℕ) (L : ℝ) :
    mismatchBound m la u nr L = nr * mismatchBound m la u 1 L := by
  unfold mismatchBound
  rw [Nat.cast_one, one_mul]

omit [DecidableEq H] in
theorem mismatchBound_one_nonneg (m : Told H R) (la : ℕ+) {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) :
    0 ≤ mismatchBound m la u 1 L := by
  unfold mismatchBound
  have h1 := frameErr_nonneg m hu
  have h2 : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have h3 : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have h4 := mul_nonneg h3
    (by linarith : 0 ≤ L + frameErr m u + Real.exp m.clockTolerance / m.rate)
  have h5 : (0 : ℝ) ≤ (((la : ℕ) / m.devBlockSize none + 2 : ℕ) : ℝ) * m.devBlockSize none :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.cast_one, one_mul]
  linarith

/-- **The frames missed at the first played sample of a window are bounded**
(`exists_windowFirstMiss_le`), however far the window reaches. -/
theorem exists_windowFirstMiss_le (p : ℕ → Option ℝ) (a : ℕ) :
    ∃ W : ℕ, ∀ b, windowFirstMiss p a b ≤ W := by
  classical
  by_cases hex : ∃ k, a ≤ k ∧ (p k).isSome
  · refine ⟨missedAt p (Nat.find hex), fun b => ?_⟩
    unfold windowFirstMiss
    split_ifs with h
    · refine le_of_eq (congrArg (missedAt p) ?_)
      obtain ⟨k, hk, hp⟩ := id h
      have hk' := Finset.mem_Ico.1 hk
      have hfind_le : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk'.1, hp⟩
      have hmem : Nat.find hex ∈ (Finset.Ico a b).filter fun k => (p k).isSome :=
        Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(Nat.find_spec hex).1,
          lt_of_le_of_lt hfind_le hk'.2⟩, (Nat.find_spec hex).2⟩
      refine le_antisymm (Finset.min'_le _ _ hmem) ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1
        (Finset.min'_mem ((Finset.Ico a b).filter fun k => (p k).isSome) ⟨_, hmem⟩)
      exact Nat.find_min' hex ⟨(Finset.mem_Ico.1 h1).1, h2⟩
    · exact Nat.zero_le _
  · refine ⟨0, fun b => ?_⟩
    unfold windowFirstMiss
    split_ifs with h
    · obtain ⟨k, hk, hp⟩ := id h
      exact absurd ⟨k, (Finset.mem_Ico.1 hk).1, hp⟩ hex
    · exact le_rfl

/-! ## The rates of the parts -/

/-- **The rate of `outsideBound`** (`outsideRate`) when `φ` samples per second have a far target
and the ages of the capture reference beyond `Λ` add up to `a` per second. -/
def outsideRate (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ Λ σ φ a : ℝ) : ℝ :=
  (φ * potentialAtAge m la c u adaptTime Δ Λ σ + a) / runFall m c u Δ

/-- **The rate of `speakerFrameBound`** (`speakerFrameRate`) for `νf` frames per second, `o`
samples per second outside the barrier and a rate `a` of the sum over old references. -/
def speakerFrameRate (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ ρ ε Λ σ νf o a : ℝ) : ℝ :=
  νf * devCost c ε σ (calmDev m c u Δ ρ) + 2 * (o * devAtAge m la c u adaptTime Δ ρ ε σ Λ + a)

/-- **The rate of `speakerOutputBound`** (`speakerOutputRate`) without late records, for `μ`
samples per second muted for another cause, `φ` with a far target, a rate `a` of the sum over
old references, and `ν` samples per second. -/
def speakerOutputRate (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ Λ σ μ φ a ν : ℝ) : ℝ :=
  badSampleCost m c u Δ ρ * (μ + 2 * φ + 2 * outsideRate m la c u adaptTime Δ Λ σ φ a)
    + 2 * (c.missed : ℝ) * (Real.exp m.clockTolerance * Real.exp m.clockTolerance)
      * (outsideRate m la c u adaptTime Δ Λ σ φ a * potentialAtAge m la c u adaptTime Δ Λ σ + a)
    + (c.roughness : ℝ) * (ν * sampleRoughnessOfPaceChange m u
      (optGainE c m.rate * (E + ρ + runFall m c u Δ) + optGain c m.rate * u))

omit [DecidableEq H] in
theorem outsideRate_nonneg (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {Δ Λ σ φ a : ℝ} (hfall : 0 < runFall m c u Δ)
    (hpA : 0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ) (hφ : 0 ≤ φ) (ha : 0 ≤ a) :
    0 ≤ outsideRate m la c u adaptTime Δ Λ σ φ a :=
  div_nonneg (add_nonneg (mul_nonneg hφ hpA) ha) hfall.le

omit [DecidableEq H] in
theorem speakerFrameRate_nonneg (m : Told H R) (la : ℕ+) (c : Weights) {u : ℝ}
    (adaptTime : ℝ) {Δ ρ ε Λ : ℝ} (σ : ℝ) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hε : 0 < ε) (hΛ : 0 ≤ Λ) (hfall : 0 ≤ runFall m c u Δ)
    {νf o a : ℝ} (hν : 0 ≤ νf) (ho : 0 ≤ o) (ha : 0 ≤ a) :
    0 ≤ speakerFrameRate m la c u adaptTime Δ ρ ε Λ σ νf o a := by
  have h1 := mul_nonneg hν (devCost_nonneg c hε σ (calmDev_nonneg m c hu hρ hfall))
  have h2 := mul_nonneg ho (devAtAge_nonneg m la c adaptTime hu hh hΔ hρ hε hΛ σ)
  unfold speakerFrameRate
  linarith

omit [DecidableEq H] in
theorem speakerOutputRate_nonneg (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {Δ ρ Λ : ℝ} (E σ : ℝ) (hρ : 0 ≤ ρ) (hfall : 0 < runFall m c u Δ)
    (hpA : 0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ) {μ φ a ν : ℝ} (hμ : 0 ≤ μ)
    (hφ : 0 ≤ φ) (ha : 0 ≤ a) (hν : 0 ≤ ν) :
    0 ≤ speakerOutputRate m la c u adaptTime Δ E ρ Λ σ μ φ a ν := by
  have ho := outsideRate_nonneg m la c u adaptTime hfall hpA hφ ha
  have he0 : 0 ≤ Real.exp m.clockTolerance := (Real.exp_pos _).le
  have h1 := mul_nonneg (badSampleCost_nonneg m c hρ hfall.le)
    (by linarith : 0 ≤ μ + 2 * φ + 2 * outsideRate m la c u adaptTime Δ Λ σ φ a)
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    c.missed.coe_nonneg) (mul_nonneg he0 he0)) (add_nonneg (mul_nonneg ho hpA) ha)
  have h3 := mul_nonneg c.roughness.coe_nonneg (mul_nonneg hν
    (sampleRoughnessOfPaceChange_nonneg m u
      (optGainE c m.rate * (E + ρ + runFall m c u Δ) + optGain c m.rate * u)))
  unfold speakerOutputRate
  linarith

omit [DecidableEq H] in
/-- **The rate of the samples outside the barrier** (`growthRateLe_outsideBound`). -/
theorem growthRateLe_outsideBound (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {Δ Λ σ : ℝ} (hfall : 0 < runFall m c u Δ)
    (hpA : 0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ) {Far Rd RT : ℕ → ℝ} {φ a : ℝ}
    (hFar : GrowthRateLe Far φ) (hRd : GrowthRateLe Rd 0) (hRT : GrowthRateLe RT a) :
    GrowthRateLe (fun N => outsideBound m la c u adaptTime Δ Λ σ (Far N) (Rd N) (RT N))
      (outsideRate m la c u adaptTime Δ Λ σ φ a) := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hre : 0 ≤ m.rate * Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).maxLat :=
    mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hmax
  have h := (((hRd.const_mul hre).add ((hFar.add (GrowthRateLe.const 1)).const_mul hpA)).add
    hRT).const_mul (inv_nonneg.2 hfall.le)
  refine (h.mono_fun fun N => le_of_eq ?_).mono (le_of_eq ?_)
  · unfold outsideBound
    ring
  · unfold outsideRate
    ring

omit [DecidableEq H] in
/-- **The rate of the frame bound of a speaker** (`growthRateLe_speakerFrameBound`). -/
theorem growthRateLe_speakerFrameBound (m : Told H R) (la : ℕ+) (c : Weights) {u : ℝ}
    (adaptTime : ℝ) {Δ ρ ε Λ : ℝ} (σ : ℝ) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hε : 0 < ε) (hΛ : 0 ≤ Λ) (hfall : 0 ≤ runFall m c u Δ)
    {nr : ℕ → ℕ} {Nf O RT : ℕ → ℝ} {νf o a : ℝ}
    (hnr : GrowthRateLe (fun N => (nr N : ℝ)) 0) (hNf : GrowthRateLe Nf νf)
    (hO : GrowthRateLe O o) (hRT : GrowthRateLe RT a) :
    GrowthRateLe (fun N => speakerFrameBound m la c u adaptTime Δ ρ ε Λ σ (nr N) (Nf N) (O N)
        (RT N))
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
  refine (h.mono_fun fun N => le_of_eq ?_).mono (le_of_eq ?_)
  · unfold speakerFrameBound
    rw [mismatchBound_eq_mul]
    ring
  · unfold speakerFrameRate
    ring

omit [DecidableEq H] in
/-- **The rate of the output bound of a speaker** (`growthRateLe_speakerOutputBound`), without
the late records. -/
theorem growthRateLe_speakerOutputBound (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {Δ ρ χ Λ : ℝ} (E σ : ℝ) (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ)
    (hρ : 0 ≤ ρ)
    (hfall : 0 < runFall m c u Δ) (hpA : 0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ)
    {Mu Low Far Rd RT Wc Ns : ℕ → ℝ} {μ φ a ν : ℝ}
    (hMu : GrowthRateLe Mu μ) (hLow : GrowthRateLe Low 0) (hFar : GrowthRateLe Far φ)
    (hRd : GrowthRateLe Rd 0) (hRT : GrowthRateLe RT a) (hWc : GrowthRateLe Wc 0)
    (hNs : GrowthRateLe Ns ν) :
    GrowthRateLe (fun N => speakerOutputBound m la c u adaptTime Δ E ρ χ Λ σ (Mu N) (Low N) 0
        (Far N) (Rd N) (RT N) (Wc N) (Ns N))
      (speakerOutputRate m la c u adaptTime Δ E ρ Λ σ μ φ a ν) := by
  have hOB := growthRateLe_outsideBound m la c u adaptTime hfall hpA hFar hRd hRT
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
  have hbad := ((((hMu.add hLow).add (hFar.const_mul two)).add (GrowthRateLe.const 2)).add
    (hOB.const_mul two)).add (hRd.const_mul hdebt)
  have hmis := c.missed.coe_nonneg
  have h := (((((hbad.const_mul (badSampleCost_nonneg m c hρ hfall.le)).add
    (hRd.const_mul (mul_nonneg (mul_nonneg hmis hre) hmax))).add
    (((hOB.const_mul hpA).add hRT).const_mul
      (mul_nonneg (mul_nonneg two hmis) (mul_nonneg he0 he0)))).add
    (hWc.const_mul hmis)).add (GrowthRateLe.const (c.discontinuities : ℝ))).add
    (hNs.const_mul (mul_nonneg c.roughness.coe_nonneg (sampleRoughnessOfPaceChange_nonneg m u
      (optGainE c m.rate * (E + ρ + runFall m c u Δ) + optGain c m.rate * u))))
  refine (h.mono_fun fun N => le_of_eq ?_).mono (le_of_eq ?_)
  · unfold speakerOutputBound badBound debtBound
    ring
  · unfold speakerOutputRate
    ring

/-! ## The rates of the three parts of the master inequality -/

section Session

variable {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The rate of the part of the master inequality that the comparison covers**
(`growthRateLe_fixedPart`). -/
theorem growthRateLe_fixedPart (hT : 0 ≤ adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    {amin cmax : ℝ} (hamin0 : 0 ≤ amin)
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {s : ℕ → ℕ} {F : ℕ → ℝ} {βU βL : ℝ} {q : Fin R → ℝ}
    (hβU : GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N)
      (senderRound m w la c u adaptTime (s N) + 1) : ℝ)) βU)
    (hβL : GrowthRateLe (fun N => -(roundBlocks m w la c u adaptTime (s N)
      (senderRound m w la c u adaptTime (s N) + 1) : ℝ)) (-βL))
    (hfirst : GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N) 1 : ℝ)) 0)
    (hrounds : GrowthRateLe (fun N => (senderRound m w la c u adaptTime (s N) : ℝ)) 0)
    (htimers : GrowthRateLe (fun N => ∑ e ∈ Finset.range (senderRound m w la c u adaptTime (s N)),
      (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (s N) (e + 1)) : ℝ)) 0)
    (hFr : GrowthRateLe F 0)
    (hlate : ∀ r, GrowthRateLe (fun N => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la (s N) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r)) :
    GrowthRateLe (fun N => 2 * fixedCost (ToldConfig.ofTold m)
            (paramsOfTold m la c u adaptTime) w la (s N)
            (roundBlocks m w la c u adaptTime (s N) (senderRound m w la c u adaptTime (s N) + 1)) y
          + ((roundBlocks m w la c u adaptTime (s N) 1 : ℝ)
              - roundBlocks m w la c u adaptTime (s N) 0)
            * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
              (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                (roundEnds m w la c u adaptTime (s N)) 0)
          + cmax * (senderRound m w la c u adaptTime (s N)
              * (adaptTime / (ToldConfig.ofTold m).blockDur)
            + ∑ e ∈ Finset.range (senderRound m w la c u adaptTime (s N)),
              (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                (roundEnds m w la c u adaptTime (s N) (e + 1)) : ℝ))
          + (((R + 1) * gridSteps : ℕ) + 1) * F N
          - roundBlocks m w la c u adaptTime (s N)
            (senderRound m w la c u adaptTime (s N) + 1) * amin)
      (2 * (holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y * βU
          + ((paramsOfTold m la c u adaptTime).weights.missed
            + (paramsOfTold m la c u adaptTime).weights.discontinuities) * ∑ r, q r)
        - amin * βL) := by
  have hhold := holdCost_nonneg m la c u adaptTime y
  have hcmax0 : 0 ≤ cmax := hhold.trans (hcmax y)
  have hK0 : (0 : ℝ) ≤ (((R + 1) * gridSteps : ℕ) : ℝ) + 1 :=
    add_nonneg (Nat.cast_nonneg _) zero_le_one
  have h := ((((((hβU.const_mul hhold).add ((GrowthRateLe.sum Finset.univ fun r _ =>
    hlate r).const_mul (lateWeight_nonneg m la c u adaptTime))).const_mul
    (by norm_num : (0 : ℝ) ≤ 2)).add (hfirst.const_mul hcmax0)).add
    (((hrounds.const_mul (div_nonneg hT hbd.le)).add htimers).const_mul hcmax0)).add
    (hFr.const_mul hK0)).add (hβL.const_mul hamin0)
  refine (h.mono_fun fun N => ?_).mono (le_of_eq (by ring))
  have h1 : ((roundBlocks m w la c u adaptTime (s N) 1 : ℝ)
      - roundBlocks m w la c u adaptTime (s N) 0)
        * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
          (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (roundEnds m w la c u adaptTime (s N)) 0)
      ≤ cmax * (roundBlocks m w la c u adaptTime (s N) 1 : ℝ) := by
    have h0 : (roundBlocks m w la c u adaptTime (s N) 0 : ℝ) = 0 := by
      exact_mod_cast rfl
    rw [h0, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hcmax _) (Nat.cast_nonneg _)
  unfold fixedCost
  linarith

/-- **The rate of the remainder of the frame costs** (`growthRateLe_sessionFrameRest`). -/
theorem growthRateLe_sessionFrameRest (w : World H R) (hu : 0 ≤ u)
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (hfall : 0 < runFall m c u Δ) (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ)
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (σ : Fin R → ℝ) (σ₀ : ℝ) (X : Fin R → ℕ → ℝ) {s : ℕ → ℕ}
    {Ns : ℕ → Fin R → ℕ} {βU : ℝ} {φ a₁ a₂ : Fin R → ℝ}
    (hβU : GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N)
      (senderRound m w la c u adaptTime (s N) + 1) : ℝ)) βU)
    (hfirst : GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N) 1 : ℝ)) 0)
    (hrounds : GrowthRateLe (fun N => (senderRound m w la c u adaptTime (s N) : ℝ)) 0)
    (hfar : ∀ r, GrowthRateLe (fun N =>
      (farCount m w la c u adaptTime r (B r) (n r) E (X r) (Ns N r + 1) : ℝ)) (φ r))
    (hrd : ∀ r, GrowthRateLe (fun N =>
      (runRound m w la c u adaptTime r (n r) (Ns N r + 1) : ℝ)) 0)
    (hage₁ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns N r + 1)) (a₁ r))
    (hage₂ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
      (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns N r)) (a₂ r)) :
    GrowthRateLe (fun N => sessionFrameRest m w la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀
        (roundEnds m w la c u adaptTime (s N)) (senderRound m w la c u adaptTime (s N) + 1) B n X
        (Ns N))
      (δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU * shiftBound c θ σ σ₀)
        + (R : ℝ)⁻¹ * ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
            (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
            (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r))) := by
  have hpA := fun r => potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)
  have hnr : GrowthRateLe (fun N => ((senderRound m w la c u adaptTime (s N) + 1 : ℕ) : ℝ)) 0 :=
    ((hrounds.add (GrowthRateLe.const 1)).mono_fun fun N => le_of_eq (by simp)).mono
      (by norm_num)
  have hNf : GrowthRateLe (fun N => (((ToldConfig.ofTold m).capBlock
      * roundBlocks m w la c u adaptTime (s N)
        (senderRound m w la c u adaptTime (s N) + 1) : ℕ) : ℝ))
      (((ToldConfig.ofTold m).capBlock : ℝ) * βU) :=
    (hβU.const_mul (Nat.cast_nonneg _)).mono_fun fun N => le_of_eq (Nat.cast_mul _ _)
  have hsum := GrowthRateLe.sum Finset.univ fun r _ =>
    growthRateLe_speakerFrameBound m la c adaptTime (σ r) hu hh hΔ hρ hε hΛ hfall.le hnr hNf
      (growthRateLe_outsideBound m la c u adaptTime hfall (hpA r) (hfar r) (hrd r) (hage₁ r))
      (hage₂ r)
  have hk1 : 0 ≤ (1 + θ) * (((ToldConfig.ofTold m).capBlock : ℝ)
      * ((c.latency : ℝ) * m.targetLatency)) :=
    mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg c.latency.coe_nonneg htl))
  have h := ((((hfirst.const_mul hk1).add (hNf.const_mul
    (shiftBound_nonneg c hθ σ σ₀))).const_mul (by linarith : (0 : ℝ) ≤ 1 + ε)).add
    (hsum.const_mul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)))).const_mul hδ0
  refine (h.mono_fun fun N => le_of_eq ?_).mono (le_of_eq ?_)
  · unfold sessionFrameRest
    ring
  · ring

/-- **The rate of the remainder of the output costs** (`growthRateLe_sessionOutputRest`). -/
theorem growthRateLe_sessionOutputRest (hw : Devices m f d w) (hd : d.Regular f)
    (hh : 0 < optGainE c m.rate) (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ)
    (hΔ : 0 < Δ)
    (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ) (σ : Fin R → ℝ)
    {X : Fin R → ℕ → ℝ} {s : ℕ → ℕ} {Ns : ℕ → Fin R → ℕ} {ν : ℝ} {φ μ a₁ : Fin R → ℝ}
    (hfar : ∀ r, GrowthRateLe (fun N =>
      (farCount m w la c u adaptTime r (B r) (n r) E (X r) (Ns N r + 1) : ℝ)) (φ r))
    (hmuted : ∀ r, GrowthRateLe (fun N =>
      (mutedOtherCount m w la c u adaptTime r (B r) (n r) (Ns N r) (s N) : ℝ)) (μ r))
    (hlow : ∀ r, GrowthRateLe (fun N => (lowCount (X r) E (Ns N r) : ℝ)) 0)
    (hrd : ∀ r, GrowthRateLe (fun N =>
      (runRound m w la c u adaptTime r (n r) (Ns N r + 1) : ℝ)) 0)
    (hage₁ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns N r + 1)) (a₁ r))
    (hNs : ∀ r, GrowthRateLe (fun N => (Ns N r : ℝ)) ν) :
    GrowthRateLe (fun N => sessionOutputRest m w la c u adaptTime Δ E ρ χ Λ σ B n X (Ns N) (s N)
        fun r => ((windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
          (outIndexBefore hw hd r 0) (outIndexBefore hw hd r (N : ℝ)) : ℕ) : ℝ))
      ((R : ℝ)⁻¹
        * ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r) (a₁ r) ν) := by
  have hWc : ∀ r, GrowthRateLe (fun N : ℕ => ((windowFirstMiss
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
      (outIndexBefore hw hd r 0) (outIndexBefore hw hd r (N : ℝ)) : ℕ) : ℝ)) 0 := fun r => by
    obtain ⟨W, hW⟩ := exists_windowFirstMiss_le
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) (outIndexBefore hw hd r 0)
    exact GrowthRateLe.of_le_const (b := (W : ℝ)) fun N => by exact_mod_cast hW _
  have hsum := GrowthRateLe.sum Finset.univ fun r _ =>
    growthRateLe_speakerOutputBound m la c u adaptTime E (σ r) hκ hχ0 hρ hfall
      (potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)) (hmuted r) (hlow r) (hfar r)
      (hrd r) (hage₁ r) (hWc r) (hNs r)
  exact (hsum.const_mul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R))).mono_fun fun N =>
    le_of_eq rfl

/-! ## The long-run cost -/

/-- **The bound of the long-run cost of a run** (`runCostRate`). `βU` and `βL` are the largest
and least number of blocks per second, `q r` the records of speaker `r` per second that are late
at the fixed decision `y`, `φ r` the samples per second with a far target, `μ r` those muted for
a cause other than a late record, `a₁ r` and `a₂ r` the rates of the two sums over capture
references older than `Λ`, and `ν` the samples per second. The first term is `C` times twice the
cost of `y`, less `amin` per block; the other two are the rates of `sessionFrameRest` and
`sessionOutputRest`. -/
def runCostRate (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ E ρ ε θ δ Λ : ℝ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) (y : Decision R) (C amin βU βL ν : ℝ)
    (q φ μ a₁ a₂ : Fin R → ℝ) : ℝ :=
  C * (2 * (holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y * βU
        + ((paramsOfTold m la c u adaptTime).weights.missed
          + (paramsOfTold m la c u adaptTime).weights.discontinuities) * ∑ r, q r)
      - amin * βL)
    + δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU * shiftBound c θ σ σ₀)
      + (R : ℝ)⁻¹ * ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
          (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
          (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r))
    + (R : ℝ)⁻¹ * ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r) (a₁ r) ν

omit [DecidableEq H] in
/-- **The three parts of the bound of the long-run cost are not negative**
(`runCostRate_parts_nonneg`) when the rates are not negative, the least number `βL` of blocks
per second is at most the largest `βU`, and `amin` is at most the cost of holding the decision
`y`: the part that the comparison covers, and the rates of the two remainders. -/
theorem runCostRate_parts_nonneg (E : ℝ) (hu0 : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ) {θ ε δ : ℝ} (hθ : 0 < θ)
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (σ : Fin R → ℝ) (σ₀ : ℝ) (y : Decision R) {amin : ℝ}
    (hamin : amin ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y)
    {βU βL ν : ℝ} {q φ μ a₁ a₂ : Fin R → ℝ} (hβL0 : 0 ≤ βL) (hβLU : βL ≤ βU)
    (hν : 0 ≤ ν) (hq : ∀ r, 0 ≤ q r) (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r)
    (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r):
    0 ≤ 2 * (holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y * βU
        + ((paramsOfTold m la c u adaptTime).weights.missed
          + (paramsOfTold m la c u adaptTime).weights.discontinuities) * ∑ r, q r)
        - amin * βL
      ∧ 0 ≤ δ * ((1 + ε) * (((ToldConfig.ofTold m).capBlock : ℝ) * βU * shiftBound c θ σ σ₀)
        + (R : ℝ)⁻¹ * ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
            (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
            (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r))
      ∧ 0 ≤ (R : ℝ)⁻¹ * ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r)
        (a₁ r) ν := by
  have hRinv : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  have hcb : (0 : ℝ) ≤ ((ToldConfig.ofTold m).capBlock : ℝ) := Nat.cast_nonneg _
  have hβU0 : 0 ≤ βU := hβL0.trans hβLU
  have hpA := fun r => potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ (σ r)
  have hhold := holdCost_nonneg m la c u adaptTime y
  have hgI0 : 0 ≤ 2 * (holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y * βU
      + ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities) * ∑ r, q r)
      - amin * βL := by
    have h1 := mul_le_mul hamin hβLU hβL0 hhold
    have h2 := mul_nonneg hhold hβU0
    have h3 := mul_nonneg (lateWeight_nonneg m la c u adaptTime)
      (Finset.sum_nonneg fun r _ => hq r : (0 : ℝ) ≤ ∑ r, q r)
    linarith
  have hsF : (0 : ℝ) ≤ ∑ r, speakerFrameRate m la c u adaptTime Δ ρ ε Λ (σ r)
      (((ToldConfig.ofTold m).capBlock : ℝ) * βU)
      (outsideRate m la c u adaptTime Δ Λ (σ r) (φ r) (a₁ r)) (a₂ r) :=
    Finset.sum_nonneg fun r _ =>
      speakerFrameRate_nonneg m la c adaptTime (σ r) hu0 hh hΔ hρ0 hε hΛ hfall.le
        (mul_nonneg hcb hβU0)
        (outsideRate_nonneg m la c u adaptTime hfall (hpA r) (hφ r) (ha₁ r)) (ha₂ r)
  have hsO : (0 : ℝ) ≤ ∑ r, speakerOutputRate m la c u adaptTime Δ E ρ Λ (σ r) (μ r) (φ r)
      (a₁ r) ν :=
    Finset.sum_nonneg fun r _ =>
      speakerOutputRate_nonneg m la c u adaptTime E (σ r) hρ0 hfall (hpA r) (hμ r) (hφ r)
        (ha₁ r) hν
  have hgF0 := mul_nonneg hδ0 (add_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε)
    (mul_nonneg (mul_nonneg hcb hβU0) (shiftBound_nonneg c hθ σ σ₀))) (mul_nonneg hRinv hsF))
  have hgO0 := mul_nonneg hRinv hsO
  exact ⟨hgI0, hgF0, hgO0⟩

omit [DecidableEq H] in
/-- **The bound of the long-run cost is not negative** (`runCostRate_nonneg`), under the
conditions of `runCostRate_parts_nonneg` and for `0 ≤ C`. -/
theorem runCostRate_nonneg (E : ℝ) (hu0 : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hfall : 0 < runFall m c u Δ) {θ ε δ : ℝ} (hθ : 0 < θ)
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (σ : Fin R → ℝ) (σ₀ : ℝ) (y : Decision R) {amin : ℝ}
    (hamin : amin ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) y)
    {βU βL ν : ℝ} {q φ μ a₁ a₂ : Fin R → ℝ} (hβL0 : 0 ≤ βL) (hβLU : βL ≤ βU)
    (hν : 0 ≤ ν) (hq : ∀ r, 0 ≤ q r) (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r)
    (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r) {C : ℝ} (hC0 : 0 ≤ C) :
    0 ≤ runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin βU βL ν q φ μ a₁ a₂ := by
  obtain ⟨hI, hF, hO⟩ := runCostRate_parts_nonneg (m := m) (la := la) (adaptTime := adaptTime)
    E hu0 hh hΔ hρ0 hΛ hfall hθ hε hδ0 σ σ₀ y hamin hβL0 hβLU hν hq hφ hμ ha₁ ha₂
  have h1 := mul_nonneg hC0 hI
  unfold runCostRate
  linarith

/-- **The long-run cost of a run from the rates of its counts** (`run_cost_le_of_rates`). For
every whole number `N` of seconds take a step `s N` of the run and sample counts `Ns N r` that
cover the first `N` seconds as `run_cost_le_fixedCost_of_step` asks, and a bound `F N` of the
weight in flight. Let the blocks captured by step `s N` grow at a rate between `βL` and `βU`,
the records late at the fixed decision `y` at rate `q r`, the samples with a far target at rate
`φ r`, the samples muted for another cause at rate `μ r`, the sums over old capture references
at rates `a₁ r` and `a₂ r`, and the samples at rate `ν`; let the blocks of the first round, the
rounds, the blocks since the last timer event at the round ends, the weight in flight and the
samples with a low position have rate `0`; and let finitely much accrue before true time `0`.
Then the long-run cost is at most `runCostRate`. -/
theorem run_cost_le_of_rates (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    (hT : 0 ≤ adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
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
      j < (ToldConfig.ofTold m).capBlock * roundBlocks m w la c u adaptTime (s N)
        (senderRound m w la c u adaptTime (s N) + 1))
    (hN : ∀ (N : ℕ) r, outIndexBefore hw hd r (N : ℝ) + 2 ≤ Ns N r)
    (hM : ∀ N r, ∀ k < Ns N r, n r k + 1 ≤ s N)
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
    (hβU : GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N)
      (senderRound m w la c u adaptTime (s N) + 1) : ℝ)) βU)
    (hβL : GrowthRateLe (fun N => -(roundBlocks m w la c u adaptTime (s N)
      (senderRound m w la c u adaptTime (s N) + 1) : ℝ)) (-βL))
    (hfirst : GrowthRateLe (fun N => (roundBlocks m w la c u adaptTime (s N) 1 : ℝ)) 0)
    (hrounds : GrowthRateLe (fun N => (senderRound m w la c u adaptTime (s N) : ℝ)) 0)
    (htimers : GrowthRateLe (fun N => ∑ e ∈ Finset.range (senderRound m w la c u adaptTime (s N)),
      (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (s N) (e + 1)) : ℝ)) 0)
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
    (hlow : ∀ r, GrowthRateLe (fun N => (lowCount (X r) E (Ns N r) : ℝ)) 0)
    (hrd : ∀ r, GrowthRateLe (fun N =>
      (runRound m w la c u adaptTime r (n r) (Ns N r + 1) : ℝ)) 0)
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
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hu0 : 0 ≤ u := by
    have := Real.one_le_exp (by linarith [m.clockTolerance_nonneg] : 0 ≤ 2 * m.clockTolerance)
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hCα
  have hIN := growthRateLe_fixedPart hT hbd hamin0 hcmax y hβU hβL hfirst hrounds htimers hFr
    hlate
  have hFR := growthRateLe_sessionFrameRest (E := E) (B := B) (n := n) w hu0 hh hΔ hρ0 hΛ hfall
    htl hθ hε hδ0 σ σ₀ X hβU hfirst hrounds hfar hrd hage₁ hage₂
  have hOR := growthRateLe_sessionOutputRest hw hd hh hκ hχ0 hΔ hρ0 hΛ hfall σ hfar hmuted hlow
    hrd hage₁ hNs
  obtain ⟨-, hgF0, hgO0⟩ := runCostRate_parts_nonneg (m := m) (la := la)
    (adaptTime := adaptTime) E hu0 hh hΔ hρ0 hΛ hfall hθ hε hδ0 σ σ₀ y (hamin y) hβL0 hβLU hν hq
    hφ hμ ha₁ ha₂
  have hg0 := runCostRate_nonneg (m := m) (la := la) (adaptTime := adaptTime) E hu0 hh hΔ hρ0
    hΛ hfall hθ hε hδ0 σ σ₀ y (hamin y) hβL0 hβLU hν hq hφ hμ ha₁ ha₂ hC0
  refine cost_le_of_aligned_growthRateLe hg0 hfin (fun N => ?_)
    ((((hIN.const_mul hC0).add (hFR.max_zero hgF0)).add (hOR.max_zero hgO0)).mono
      (le_of_eq rfl))
  have h := run_cost_le_fixedCost_of_step (E := E) hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ
    hρr hmild hpass hT hbd (hpos N) htl hθ hε hδ0 σ σ₀ hX hΛ 0 (N : ℝ)
    (by simpa only [zero_add] using hI N) hδ htgt (N := Ns N)
    (fun r => by simpa only [zero_add] using hN N r) (hM N)
    (by simpa only [zero_add] using hK N) hamin0 hamin hcmax (hF N) y hCα hCβ
  simp only [zero_add] at h
  exact h

end Session

end Unisono.Solutions.Adaptive
