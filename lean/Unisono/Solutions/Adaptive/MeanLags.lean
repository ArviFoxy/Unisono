/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunCoverTails
public import Unisono.Solutions.Adaptive.MeanCounts
public import Unisono.Solutions.Adaptive.RunLags
public import Unisono.Solutions.Adaptive.RandomHorizon
public import Unisono.Solutions.Adaptive.InFlightRate

/-!
# The average expected cost of the adaptive algorithm from tails of the lags

`adaptive_avgExpectedCost_le_of_probabilities` of `Unisono.Solutions.Adaptive.MeanCounts` asks
for a step `s ω N` and counts `Ns ω N r` of output samples that cover the first `N` seconds of
the run, and for the mean rates of what the run does up to them. This file takes the step after
the time `coverTimeOf` and the counts `coverCountOf`, and derives from tails of the lags:

* the mean rate of the capture blocks handed over by that step
  (`meanRateLe_senderBlocks_coverStepOf`);
* the mean of the excess of the count of samples over the linear bound `sampleCap`
  (`exists_measure_lt_coverCountOf_le`, `meanRateLe_natCast_sub_of_tail`);
* that the output samples cover every time (`ae_out_cover_of_expTail`);
* the bound of the average expected cost (`adaptive_avgExpectedCost_le_of_tails`).

What this file does not show: the tails of the variables `A r k` that bound the latency, the
mean rates of the late blocks and of the sums over old capture references, and the
probabilities of a far target and of a muted sample. These remain hypotheses. The records in
flight have mean rate zero by `exists_inFlight_meanRate`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

/-! ## The mean of the excess of an index -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **An index that exceeds a number by more than `i` with a probability that decays
exponentially in `i`** (`meanRateLe_natCast_sub_of_tail`) exceeds it by an amount of mean rate
zero. -/
theorem meanRateLe_natCast_sub_of_tail {J : ℕ → Ω → ℕ} {n : ℕ → ℕ} {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α)
    (h : ∀ N (i : ℕ), P {ω | n N + i < J N ω} ≤ ENNReal.ofReal (C * Real.exp (-α * i))) :
    MeanRateLe P (fun N ω => (J N ω : ℝ) - n N) 0 := by
  set r := Real.exp (-α) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine MeanRateLe.of_meanPos_le le_rfl (GrowthRateLe.const (C * (1 - r)⁻¹)) fun N => ?_
  refine (meanPos_natCast_sub_le_tsum (J N) (n N)).trans ?_
  have hterm : ∀ j : ℕ, P {ω | n N + j < J N ω} ≤ ENNReal.ofReal (C * r ^ j) := fun j =>
    (h N j).trans (le_of_eq (by
      rw [hr, ← Real.exp_natCast_mul, show (j : ℝ) * -α = -α * j from mul_comm _ _]))
  calc ∑' j : ℕ, P {ω | n N + j < J N ω}
      ≤ ∑' j : ℕ, ENNReal.ofReal (C * r ^ j) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (C * (1 - r)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC (pow_pos hr0 j).le)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0.le hr1]

end Generic

/-! ## What the step after the covering time covers, in one world -/

section Pathwise

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **What the step after the time that covers the first `N` seconds covers**
(`run_cover_facts`): a capture block is handed over by it, the frames captured before second
`N` are in the blocks handed over by it, the request of the sample after the count of every
speaker is handled before it, and the count holds every sample that plays a frame captured
before second `N`. -/
theorem run_cover_facts (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : ∀ r, RunRequests m w la c u adaptTime r (B r) (n r))
    (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime w la s)
    {L : Fin R → ℕ → ℝ}
    (hcov : ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k → T + L r k ≤ (w.speaker r).out k)
    (hlat : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (w.speaker r).out k - w.captured x ≤ L r k) (N : ℕ) :
    0 < senderBlocks m w la c u adaptTime (stepAfter _ w la hpass (coverTime hw hd L hcov B N))
      ∧ (∀ j, w.source.capture j < (N : ℝ) → j < (ToldConfig.ofTold m).capBlock
          * senderBlocks m w la c u adaptTime
            (stepAfter _ w la hpass (coverTime hw hd L hcov B N)))
      ∧ (∀ r, n r (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1) + 1
          ≤ stepAfter _ w la hpass (coverTime hw hd L hcov B N))
      ∧ ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
          (∃ j : ℕ, w.source.capture j < (N : ℝ) ∧ x ≤ (j : ℝ)) →
          k < coverCount hw hd r (L r) (hcov r) (N : ℝ) := by
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  have hcount := (hostAt_sender (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la hs
    (stepAfter _ w la hpass (coverTime hw hd L hcov B N))).1
  have hcap : (N : ℝ) ≤ w.source.capture ((ToldConfig.ofTold m).capBlock
      * senderBlocks m w la c u adaptTime
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N))) :=
    capture_senderBlocks_stepAfter_ge hw hpass fun b hb => handed_le_coverTime hw hd L hcov B hb
  refine ⟨?_, fun j hj => ?_, fun r => ?_, fun r k x hx hj => ?_⟩
  · exact lt_of_lt_of_eq (lt_of_le_of_lt (Nat.zero_le _)
      (lt_handedNext_stepAfter _ w la hpass (handed_zero_le_coverTime hw hd L hcov B N)))
      hcount.symm
  · exact w.source.capture_strictMono.lt_iff_lt.1 (hj.trans_le hcap)
  · exact Nat.succ_le_of_lt (request_lt_stepAfter _ w la hpass (hreq r _).2.1
      (asked_le_coverTime hw hd L hcov B N r))
  · exact lt_coverCount_of_plays hw hd r (L r) (hcov r) (hlat r) hx hj

end Pathwise

/-! ## The linear bound of the count of samples -/

section Cap

variable {H : Type} {R : ℕ} (m : Told H R) (f : Member m)

/-- **The linear bound of the counts of output samples for the first `N` seconds**
(`sampleCap`): above the bound `outIndexCap` of every speaker, plus two. -/
def sampleCap (N : ℕ) : ℕ :=
  ⌈((N : ℝ) + ∑ r : Fin R, outZeroBound m f r) * m.rate * Real.exp m.clockTolerance⌉₊ + 2

theorem outIndexCap_add_two_le_sampleCap (r : Fin R) (N : ℕ) :
    outIndexCap m f r (N : ℝ) + 2 ≤ sampleCap m f N := by
  unfold sampleCap outIndexCap
  refine Nat.add_le_add_right (Nat.ceil_mono ?_) 2
  have h1 : outZeroBound m f r ≤ ∑ r : Fin R, outZeroBound m f r :=
    Finset.single_le_sum (f := fun r => outZeroBound m f r)
      (fun i _ => outZeroBound_nonneg m f i) (Finset.mem_univ r)
  have h0 : (N : ℝ) + outZeroBound m f r ≤ (N : ℝ) + ∑ r : Fin R, outZeroBound m f r := by
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 m.rate_pos.le)
    (Real.exp_pos m.clockTolerance).le

/-- The bound grows at the nominal rate of the fastest clock. -/
theorem growthRateLe_sampleCap :
    GrowthRateLe (fun N => (sampleCap m f N : ℝ)) (m.rate * Real.exp m.clockTolerance) := by
  refine (((GrowthRateLe.natCast_mul (m.rate * Real.exp m.clockTolerance)).add
    (GrowthRateLe.const ((∑ r : Fin R, outZeroBound m f r) * m.rate
      * Real.exp m.clockTolerance + 3))).mono (le_of_eq (add_zero _))).mono_fun fun N => ?_
  have hZ : 0 ≤ ∑ r : Fin R, outZeroBound m f r :=
    Finset.sum_nonneg fun r _ => outZeroBound_nonneg m f r
  have h1 := (Nat.ceil_lt_add_one (show 0 ≤ ((N : ℝ) + ∑ r : Fin R, outZeroBound m f r)
      * m.rate * Real.exp m.clockTolerance from
    mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg N) hZ) m.rate_pos.le)
      (Real.exp_pos _).le)).le
  unfold sampleCap
  push_cast
  linarith

end Cap

/-! ## The step and the counts that cover the first seconds, as functions of the outcome -/

section Outcome

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

open Classical in
/-- **The first step of the run after the time `τ N ω`, in the world of the outcome `ω`**
(`coverStepOf`); zero when the events of the run do not pass every time. -/
def coverStepOf (m : Told H R) (world : Ω → World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (τ : ℕ → Ω → ℝ) (ω : Ω) (N : ℕ) : ℕ :=
  if hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s
  then stepAfter _ (world ω) la hpass (τ N ω) else 0

/-- **The capture blocks handed over by the step after a time `τ N` have the mean rate of the
fastest clock** (`meanRateLe_senderBlocks_coverStepOf`), when `τ N - N` has an exponential tail
with a factor that grows linearly in `N`. -/
theorem meanRateLe_senderBlocks_coverStepOf (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {τ : ℕ → Ω → ℝ} (hτ : LinTail P (fun N ω => τ N ω - (N : ℝ)))
    (hpass : ∀ᵐ ω ∂P, ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s) :
    MeanRateLe P (fun N ω => (senderBlocks m (world ω) la c u adaptTime
        (coverStepOf m world la c u adaptTime τ ω N) : ℝ))
      (m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ)) := by
  have _ := hD.prob
  have hcb : (0 : ℝ) < ((ToldConfig.ofTold m).capBlock : ℝ) := by
    rw [capBlock_ofTold]
    exact_mod_cast m.devBlockSize_pos none
  have hre : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  set β := m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ) with hβ
  have hβ0 : 0 ≤ β := div_nonneg hre hcb.le
  have h1 : MeanRateLe P (fun N (_ : Ω) => β * (N : ℝ)) β :=
    MeanRateLe.of_growthRateLe hβ0 (GrowthRateLe.natCast_mul β) fun N =>
      ae_of_all _ fun _ => le_rfl
  have h2 := (hτ.max_zero.meanRateLe).const_mul hβ0
  have h3 := MeanRateLe.const (P := P)
    (β * captureZeroBound m f + ((ToldConfig.ofTold m).capBlock : ℝ)⁻¹)
  refine (((h1.add h2).add h3).mono (le_of_eq (by ring))).mono_fun fun N => ?_
  filter_upwards [hpass, hD.ae_regular, streaming_ae_abs_offset_le hD m.sender]
    with ω hp hd hoff
  have hstep : coverStepOf m world la c u adaptTime τ ω N
      = stepAfter _ (world ω) la hp (τ N ω) := by
    unfold coverStepOf
    rw [dite_eq_left hp]
  rw [hstep]
  have h4 := senderBlocks_stepAfter_mul_le (hB ω).toDevices hd hp (τ N ω)
  have h5 := abs_le.1 (streaming_abs_capture_zero_le (hB ω) (hD.shaped ω) hoff)
  have hz := captureZeroBound_nonneg m f
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hm := le_max_left 0 (τ N ω - (N : ℝ))
  have h6 : max 0 (m.rate * Real.exp m.clockTolerance * (τ N ω - (world ω).source.capture 0))
      ≤ m.rate * Real.exp m.clockTolerance
        * ((N : ℝ) + captureZeroBound m f + max 0 (τ N ω - (N : ℝ))) :=
    max_le (mul_nonneg hre (by linarith)) (mul_le_mul_of_nonneg_left
      (by linarith [le_max_right 0 (τ N ω - (N : ℝ)), h5.1]) hre)
  have h7 : (senderBlocks m (world ω) la c u adaptTime
        (stepAfter _ (world ω) la hp (τ N ω)) : ℝ)
      ≤ (m.rate * Real.exp m.clockTolerance
        * ((N : ℝ) + captureZeroBound m f + max 0 (τ N ω - (N : ℝ))) + 1)
        / ((ToldConfig.ofTold m).capBlock : ℝ) := (le_div_iff₀ hcb).2 (by linarith)
  refine h7.trans (le_of_eq ?_)
  rw [hβ, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **The count of samples exceeds its linear bound by more than `i` with a probability that
decays exponentially in `i`** (`exists_measure_lt_coverCountOf_le`), when the latency bound of
every sample is at most `a + b V k` for variables `V k` with one exponential tail. -/
theorem exists_measure_lt_coverCountOf_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (r : Fin R) {V : ℕ → Ω → ℝ} {C α a b : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hb : 0 < b)
    (hV : ∀ k (t : ℝ), P {ω | t < V k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t)))
    {L : Ω → ℕ → ℝ} (hL : ∀ᵐ ω ∂P, ∀ k, L ω k ≤ a + b * V k ω)
    (hcov : ∀ᵐ ω ∂P, ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k →
      T + L ω k ≤ ((world ω).speaker r).out k) :
    ∃ C' α' : ℝ, 0 ≤ C' ∧ 0 < α' ∧ ∀ N i : ℕ,
      P {ω | sampleCap m f N + i < coverCountOf hB r L N ω}
        ≤ ENNReal.ofReal (C' * Real.exp (-α' * i)) := by
  have hδ : 0 < Real.exp (-m.clockTolerance) / m.rate / b :=
    div_pos (div_pos (Real.exp_pos _) m.rate_pos) hb
  have hr1 : Real.exp (-(α * (Real.exp (-m.clockTolerance) / m.rate / b))) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith)
  refine ⟨C * Real.exp (α * (a / b))
      * (1 - Real.exp (-(α * (Real.exp (-m.clockTolerance) / m.rate / b))))⁻¹,
    α * (Real.exp (-m.clockTolerance) / m.rate / b),
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (inv_nonneg.2 (by linarith)),
    mul_pos hα hδ, ?_⟩
  intro N i
  refine measure_lt_coverCount_le (nS := sampleCap m f)
    (Ns := fun ω N => coverCountOf hB r L N ω) (L := L) (a := a) hC hα hb hV hD hB r
    (outIndexCap_add_two_le_sampleCap m f r) ?_ hL N i
  filter_upwards [hD.ae_regular, hcov] with ω hd hc N
  exact ⟨hd, hc, (coverCountOf_eq hB r L N hd hc).le⟩

/-- **The output samples cover every time at a latency bound below variables with one
exponential tail** (`ae_out_cover_of_expTail`): almost surely, for every time `T`, the output
times from some sample on are at least `T` plus the bound. -/
theorem ae_out_cover_of_expTail (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {A : Fin R → ℕ → Ω → ℝ} {C α : Fin R → ℝ} {a b : ℝ} (hC : ∀ r, 0 ≤ C r)
    (hα : ∀ r, 0 < α r) (hb : 0 < b)
    (hA : ∀ r k (x : ℝ), P {ω | x < A r k ω}
      ≤ ENNReal.ofReal (C r * Real.exp (-α r * x)))
    {L : Ω → Fin R → ℕ → ℝ} (hL : ∀ᵐ ω ∂P, ∀ r k, L ω r k ≤ a + b * A r k ω) :
    ∀ᵐ ω ∂P, ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k →
      T + L ω r k ≤ ((world ω).speaker r).out k := by
  have hsub : ∀ᵐ ω ∂P, ∀ r, ∀ η : ℝ, 0 < η → ∃ b' : ℝ, ∀ n : ℕ, A r n ω ≤ η * n + b' :=
    ae_all_iff.2 fun r => ae_sublinear_of_expTail (hC r) (hα r) fun k x _ => hA r k x
  filter_upwards [hsub, hL, hD.ae_regular] with ω h1 h2 hd r T
  refine exists_out_cover (hB ω).toDevices hd r (fun η hη => ?_) T
  obtain ⟨b', hb'⟩ := h1 r (η / b) (div_pos hη hb)
  refine ⟨a + b * b', fun k => (h2 r k).trans ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (hb' k) hb.le
  have e : b * (η / b) = η := by field_simp
  have h4 : b * (η / b * (k : ℝ) + b') = η * k + b * b' := by
    calc b * (η / b * (k : ℝ) + b') = b * (η / b) * k + b * b' := by ring
      _ = η * k + b * b' := by rw [e]
  rw [zero_add]
  linarith

end Outcome

/-! ## A true time before the stream starts -/

section Start

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- No cost has accrued by a true time at which no frame is captured yet and no output sample
has left. -/
theorem accruedCost_eq_zero_of_le (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    {T : Time} (hc : T ≤ w.source.capture 0) (ho : ∀ r, T ≤ (w.speaker r).out 0) :
    w.accruedCost plays c T = 0 := by
  have hF : ∀ cost : ℕ → ℝ≥0∞, w.accruedFrames cost T = 0 := fun cost => by
    unfold World.accruedFrames
    refine tsum_eq_zero_iff.2 fun j => ?_
    have h : ¬ w.source.capture j < T :=
      not_lt.2 (hc.trans (w.source.capture_strictMono.monotone (Nat.zero_le j)))
    simp only [h, ite_false]
  have hO : ∀ cost : Fin R → ℕ → ℝ≥0∞, w.accruedOutputs cost T = 0 := fun cost => by
    unfold World.accruedOutputs
    have h : ∀ r k, ¬ (w.speaker r).out k < T := fun r k =>
      not_lt.2 ((ho r).trans ((w.speaker r).out_strictMono.monotone (Nat.zero_le k)))
    simp only [h, ite_false, tsum_zero, Finset.sum_const_zero, mul_zero]
  unfold World.accruedCost
  simp only [hF, hO, mul_zero, add_zero]

/-- **A true time before the stream starts** (`preStartTime`): minus the bounds of the capture
time of frame `0` and of the times at which output sample `0` of each speaker leaves. -/
def preStartTime (m : Told H R) (f : Member m) : ℝ :=
  -(captureZeroBound m f + ∑ r : Fin R, outZeroBound m f r)

theorem preStartTime_nonpos (m : Told H R) (f : Member m) : preStartTime m f ≤ 0 := by
  have h1 := captureZeroBound_nonneg m f
  have h2 : 0 ≤ ∑ r : Fin R, outZeroBound m f r :=
    Finset.sum_nonneg fun r _ => outZeroBound_nonneg m f r
  unfold preStartTime
  linarith

/-- No frame is captured before `preStartTime`. -/
theorem preStartTime_le_capture (hB : Builds m f d w) (hs : d.Shaped f)
    (hoff : |d.offset m.sender| ≤ f.offsetRange) : preStartTime m f ≤ w.source.capture 0 := by
  have h1 := abs_le.1 (streaming_abs_capture_zero_le hB hs hoff)
  have h2 : 0 ≤ ∑ r : Fin R, outZeroBound m f r :=
    Finset.sum_nonneg fun r _ => outZeroBound_nonneg m f r
  unfold preStartTime
  linarith [h1.1]

/-- No output sample leaves before `preStartTime`. -/
theorem preStartTime_le_out (hB : Builds m f d w) (hs : d.Shaped f) (r : Fin R)
    (hoff : |d.offset (m.host r)| ≤ f.offsetRange) :
    preStartTime m f ≤ (w.speaker r).out 0 := by
  have h1 := abs_le.1 (streaming_abs_out_zero_le hB hs r hoff)
  have h2 : outZeroBound m f r ≤ ∑ r : Fin R, outZeroBound m f r :=
    Finset.single_le_sum (f := fun r => outZeroBound m f r)
      (fun i _ => outZeroBound_nonneg m f i) (Finset.mem_univ r)
  have h3 := captureZeroBound_nonneg m f
  unfold preStartTime
  linarith [h1.1]

/-- No output sample is counted before `preStartTime`. -/
theorem outIndexBefore_preStartTime (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (r : Fin R) (hoff : |d.offset (m.host r)| ≤ f.offsetRange) :
    outIndexBefore hB.toDevices hd r (preStartTime m f) = 0 := by
  by_contra h
  have h1 := (out_lt_iff_lt_outIndexBefore hB.toDevices hd r (preStartTime m f) 0).2
    (Nat.pos_of_ne_zero h)
  linarith [preStartTime_le_out hB hs r hoff]

end Start

/-! ## The average expected cost from tails of the lags -/

section Cost

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ}

/-- **The average expected cost of the adaptive algorithm from tails of the lags**
(`adaptive_avgExpectedCost_le_of_tails`): `adaptive_avgExpectedCost_le_of_probabilities` at the
step after the time `coverTimeOf` and at the counts `coverCountOf` of output samples. Let the
handling jitters of the devices and the pauses of the hosts have exponential moments, let the
pauses leave the hosts idle part of the time, and let `L ω r k ≤ a + b A r k ω` bound the latency
of what speaker `r` plays at output sample `k`, for variables `A r k` with one exponential tail.
Then the capture blocks handed over have the mean rate of the fastest clock, the blocks handed
over between two timer events have a square of mean rate zero, and the counts of samples have
the mean rate `rate e^κ` of the fastest clock. -/
theorem adaptive_avgExpectedCost_le_of_tails [Fintype H] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω}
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
    {θl Ml θj Mj : ℝ} (hsub : MemberSubExp f θl Ml) (hst : MemberStable f θl Ml)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θl Ml)
    (hstS : ∀ h, f.stormRate h * (Ml - 1) ≤ θl)
    (hsubC : SubExpLaw f.channelStormLaw θl Ml) (hstC : f.channelStormRate * (Ml - 1) ≤ θl)
    (hjit : JitterSubExp f θj Mj)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) {θp Mp θq Mq : Fin R → ℝ}
    (hsubDr : ∀ r, SubExpLaw (f.deviceJitterLaw (some (m.device r))) (θp r) (Mp r))
    (hsubHr : ∀ r, SubExpLaw (f.hostPauseLength (m.host r)) (θq r) (Mq r))
    (hgapr : ∀ r, f.hostPauseRate (m.host r) * (Mq r - 1) < θq r)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (hroom : ⌊(ToldConfig.ofTold m).rateBound / (paramsOfTold m la c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m la c u adaptTime).fbMsgs)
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
    (σ : Fin R → ℝ) (σ₀ : ℝ) (hΛ : 0 ≤ Λ) {cmax : ℝ}
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ}
    {A : Fin R → ℕ → Ω → ℝ} {Ca αa : Fin R → ℝ} {a b : ℝ} (hCa : ∀ r, 0 ≤ Ca r)
    (hαa : ∀ r, 0 < αa r) (hb : 0 < b)
    (hA : ∀ r k (x : ℝ), P {ω | x < A r k ω}
      ≤ ENNReal.ofReal (Ca r * Real.exp (-αa r * x)))
    {L : Ω → Fin R → ℕ → ℝ} (hLA : ∀ᵐ ω ∂P, ∀ r k, L ω r k ≤ a + b * A r k ω)
    (hcov : ∀ᵐ ω ∂P, ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k →
      T + L ω r k ≤ ((world ω).speaker r).out k)
    (hs : ∀ ω N, s ω N = coverStepOf m world la c u adaptTime (coverTimeOf hB L B) ω N)
    (hNs : ∀ ω N r, Ns ω N r = coverCountOf hB r (fun ω => L ω r) N ω)
    (hrun : ∀ᵐ ω ∂P, (∀ r, RunRequests m (world ω) la c u adaptTime r (B ω r) (n ω r))
      ∧ (∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s)
      ∧ (∀ r k, (world ω).captured (X ω r k) = ((world ω).speaker r).out k
          - runAim m (world ω) la c u adaptTime r (n ω r) (σ r) k)
      ∧ (∀ j, (world ω).source.capture (j + 1) - (world ω).source.capture j ≤ δ)
      ∧ (∀ j, (world ω).target j = m.targetLatency)
      ∧ (∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k
          = some x → ((world ω).speaker r).out k - (world ω).captured x ≤ L ω r k))
    {q pφ μ a₁ a₂ : Fin R → ℝ} (hq : ∀ r, 0 ≤ q r)
    (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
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
    (k₀ : ℕ)
    (hfarP : ∀ r k, k₀ ≤ k → P {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|}
      ≤ ENNReal.ofReal (pφ r))
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r)) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C 0
          (m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ)) 0
          (m.rate * Real.exp m.clockTolerance) q
          (fun r => pφ r * (m.rate * Real.exp m.clockTolerance)) μ a₁ a₂) := by
  have _ := hD.prob
  have hBk : ∀ᵐ ω ∂P, ∀ r k, k ∈ ((world ω).speaker r).block (B ω r k) :=
    hrun.mono fun ω h r k => (h.1 r k).1
  have hTail := linTail_coverTimeOf_sub hD hB hexH hsubD hsubH hgap hsubDr hsubHr hgapr hCa
    hαa hb hA hLA hBk hcov
  have hre : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hcb : (0 : ℝ) < ((ToldConfig.ofTold m).capBlock : ℝ) := by
    rw [capBlock_ofTold]
    exact_mod_cast m.devBlockSize_pos none
  have hoffS := streaming_ae_abs_offset_le hD m.sender
  have hoffR : ∀ᵐ ω ∂P, ∀ r : Fin R, |(D ω).offset (m.host r)| ≤ f.offsetRange :=
    ae_all_iff.2 fun r => streaming_ae_abs_offset_le hD (m.host r)
  have hpassAe : ∀ᵐ ω ∂P, ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s := hrun.mono fun ω h => h.2.1
  have hstepAe : ∀ᵐ ω ∂P, ∀ N, ∃ hpass : ∀ t : Time, ∃ n, t < (adaptiveCodedSolution
        (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)).eventTime (world ω) la n,
      s ω N = stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime)) (world ω) la hpass (coverTimeOf hB L B N ω) := by
    filter_upwards [hpassAe] with ω hp N
    refine ⟨hp, ?_⟩
    rw [hs ω N]
    unfold coverStepOf
    rw [dite_eq_left hp]
  have hGb : ∀ᵐ ω ∂P, ∀ N, ∀ s' ≤ s ω N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la s' : ℝ)
      ≤ timerBlockBound m (world ω) (paramsOfTold m la c u adaptTime)
        (fun N => coverTimeOf hB L B N ω) N := by
    filter_upwards [hpassAe, hD.ae_regular] with ω hp hd N s' hs'
    have hstep : s ω N = stepAfter _ (world ω) la hp (coverTimeOf hB L B N ω) := by
      rw [hs ω N]
      unfold coverStepOf
      rw [dite_eq_left hp]
    rw [hstep] at hs'
    exact timerBlocks_le_timerBlockBound (hB ω).toDevices hd _ la htick hp
      (fun N => coverTimeOf hB L B N ω) N hs'
  have hβA : MeanRateLe P
      (fun N ω => (senderBlocks m (world ω) la c u adaptTime (s ω N) : ℝ))
      (m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ)) :=
    (meanRateLe_senderBlocks_coverStepOf hD hB la c u adaptTime hTail hpassAe).mono_fun
      fun N => ae_of_all _ fun ω => le_of_eq (by rw [hs ω N])
  have hRd : MeanRateLe P
      (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ)) 0 :=
    meanRateLe_senderRound hT hbd.le (div_nonneg hre hcb.le) hβA
  obtain ⟨F, hFr, hFW⟩ := exists_inFlight_meanRate hD hB hexH la c u hT hmsg hfr hNw hsub hst
    hsubS hstS hsubC hstC hjit hsubD hbuf htick hroom hbd hTail hstepAe hGb
    ((meanRateLe_timerBlockBound_sq hD hB hexH hsubD hsubH hgap
      (paramsOfTold m la c u adaptTime) hTail).of_sq le_rfl) hRd
  refine adaptive_avgExpectedCost_le_of_probabilities (f := f) (D := D) hR hu1 hg hh hκ hχ0
    hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild hT hbd htl hθ hε hδ0 σ σ₀ hΛ hcmax y hCα hCβ
    (G := fun N ω => timerBlockBound m (world ω) (paramsOfTold m la c u adaptTime)
      (fun N => coverTimeOf hB L B N ω) N)
    (nS := sampleCap m f) (Wc := fun _ _ _ => 0) (t₀ := preStartTime m f) ?_ ?_
    (div_nonneg hre hcb.le) hre hq hpφ0 hμ0 ha₁ ha₂ ?_ hFr hlate
    hlow hage₁ hage₂ (fun _ => MeanRateLe.const 0) ?_ ?_ (growthRateLe_sampleCap m f)
    (fun r => ?_) k₀ hfarP hmuted
  · refine upperLintegral_ne_top_of_ae_eq_zero ?_
    filter_upwards [hoffS, hoffR] with ω hoS hoR
    exact accruedCost_eq_zero_of_le _ _ c (preStartTime_le_capture (hB ω) (hD.shaped ω) hoS)
      fun r => preStartTime_le_out (hB ω) (hD.shaped ω) r (hoR r)
  · filter_upwards [hrun, hD.ae_regular, hcov, hoffR, hFW] with ω h hd hc hoR hfw
    obtain ⟨hreq, hpass, hX, hδ', htgt, hlat⟩ := h
    refine ⟨(hB ω).toDevices, hd, hreq, hpass, hX, hδ', htgt, fun N => ?_⟩
    have hstep : s ω N = stepAfter _ (world ω) la hpass
        (coverTime (hB ω).toDevices hd (L ω) hc (B ω) N) := by
      rw [hs ω N]
      unfold coverStepOf coverTimeOf
      rw [dite_eq_left hpass, dite_eq_left ⟨hd, hc⟩]
    have hcnt : ∀ r, Ns ω N r
        = coverCount (hB ω).toDevices hd r (L ω r) (hc r) (N : ℝ) := fun r => by
      rw [hNs ω N r]
      exact coverCountOf_eq hB r (fun ω => L ω r) N hd (hc r)
    obtain ⟨f1, f2, f4, f5⟩ := run_cover_facts (hB ω).toDevices hd hreq hpass hc hlat N
    have hNle : preStartTime m f + (N : ℝ) ≤ (N : ℝ) := by
      linarith [preStartTime_nonpos m f]
    refine ⟨by rw [hstep]; exact f1,
      fun j _ hj => by rw [hstep]; exact f2 j (hj.trans_le hNle),
      fun r => by
        rw [hcnt r]
        exact (Nat.add_le_add_right (outIndexBefore_mono _ hd r hNle) 2).trans
          (outIndexBefore_add_two_le_coverCount _ hd r (L ω r) (hc r) (N : ℝ)),
      fun r => by rw [hcnt r, hstep]; exact f4 r, fun r k x hx hj => ?_, hfw N,
      fun r => ?_⟩
    · obtain ⟨j, -, hjN, hxj⟩ := hj
      rw [hcnt r]
      exact f5 r k x hx ⟨j, hjN.trans_le hNle, hxj⟩
    · rw [outIndexBefore_preStartTime (hB ω) hd (hD.shaped ω) r (hoR r), windowFirstMiss_zero]
      exact le_of_eq Nat.cast_zero
  · exact (meanRateLe_senderBlocks_coverStepOf hD hB la c u adaptTime hTail
      (hrun.mono fun ω h => h.2.1)).mono_fun fun N => ae_of_all _ fun ω =>
        le_of_eq (by rw [hs ω N])
  · filter_upwards [hrun, hD.ae_regular] with ω h hd N s' hs'
    have hp := h.2.1
    have hstep : s ω N = stepAfter _ (world ω) la hp (coverTimeOf hB L B N ω) := by
      rw [hs ω N]
      unfold coverStepOf
      rw [dite_eq_left hp]
    rw [hstep] at hs'
    exact timerBlocks_le_timerBlockBound (hB ω).toDevices hd _ la htick hp
      (fun N => coverTimeOf hB L B N ω) N hs'
  · exact meanRateLe_timerBlockBound_sq hD hB hexH hsubD hsubH hgap _ hTail
  · obtain ⟨C', α', hC', hα', htl'⟩ := exists_measure_lt_coverCountOf_le hD hB r (hCa r)
      (hαa r) hb (hA r) (hLA.mono fun ω h k => h r k) (hcov.mono fun ω h => h r)
    exact (meanRateLe_natCast_sub_of_tail hC' hα' htl').mono_fun fun N => ae_of_all _ fun ω =>
      le_of_eq (by rw [hNs ω N r])

/-- **Direct `heldAndLate`-rate variant of `adaptive_avgExpectedCost_le_of_tails`**
(`adaptive_avgExpectedCost_le_of_heldAndLate_tails`). -/
theorem adaptive_avgExpectedCost_le_of_heldAndLate_tails [Fintype H] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R} (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hexH : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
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
    (σ : Fin R → ℝ) (σ₀ : ℝ) (hΛ : 0 ≤ Λ) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    {B n : Ω → Fin R → ℕ → ℕ} {X : Ω → Fin R → ℕ → ℝ} {s : Ω → ℕ → ℕ}
    {Ns : Ω → ℕ → Fin R → ℕ}
    {A : Fin R → ℕ → Ω → ℝ} {Ca αa : Fin R → ℝ} {a b : ℝ} (hCa : ∀ r, 0 ≤ Ca r)
    (hαa : ∀ r, 0 < αa r) (hb : 0 < b)
    (hA : ∀ r k (x : ℝ), P {ω | x < A r k ω}
      ≤ ENNReal.ofReal (Ca r * Real.exp (-αa r * x)))
    {L : Ω → Fin R → ℕ → ℝ} (hLA : ∀ᵐ ω ∂P, ∀ r k, L ω r k ≤ a + b * A r k ω)
    (hcov : ∀ᵐ ω ∂P, ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k →
      T + L ω r k ≤ ((world ω).speaker r).out k)
    (hs : ∀ ω N, s ω N = coverStepOf m world la c u adaptTime (coverTimeOf hB L B) ω N)
    (hNs : ∀ ω N r, Ns ω N r = coverCountOf hB r (fun ω => L ω r) N ω)
    (hrun : ∀ᵐ ω ∂P, (∀ r, RunRequests m (world ω) la c u adaptTime r (B ω r) (n ω r))
      ∧ (∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la s)
      ∧ (∀ r k, (world ω).captured (X ω r k) = ((world ω).speaker r).out k
          - runAim m (world ω) la c u adaptTime r (n ω r) (σ r) k)
      ∧ (∀ j, (world ω).source.capture (j + 1) - (world ω).source.capture j ≤ δ)
      ∧ (∀ j, (world ω).target j = m.targetLatency)
      ∧ (∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k
          = some x → ((world ω).speaker r).out k - (world ω).captured x ≤ L ω r k))
    {Hrate : ℝ} {pφ μ a₁ a₂ : Fin R → ℝ} (hH0 : 0 ≤ Hrate)
    (hpφ0 : ∀ r, 0 ≤ pφ r) (hμ0 : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r) (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hHeld : MeanRateLe P (fun N ω => heldAndLate (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la
      (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
      (senderRound m (world ω) la c u adaptTime (s ω N) + 1)) Hrate)
    (hlow : ∀ r, MeanRateLe P (fun N ω => (lowCount (X ω r) E (Ns ω N r) : ℝ)) 0)
    (hage₁ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
        (n ω r) (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns ω N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω r)
      (n ω r) (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns ω N r)) (a₂ r))
    (k₀ : ℕ)
    (hfarP : ∀ r k, k₀ ≤ k → P {ω | E < |stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) (world ω) la r (n ω r k) (B ω r k) k - X ω r k|}
      ≤ ENNReal.ofReal (pφ r))
    (hmuted : ∀ r, MeanRateLe P (fun N ω => (mutedOtherCount m (world ω) la c u adaptTime r
      (B ω r) (n ω r) (Ns ω N r) (s ω N) : ℝ)) (μ r)) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).avgExpectedCost P world la c
      ≤ ENNReal.ofReal (runCostRateOfHeld m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ C Hrate
          (m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ))
          (m.rate * Real.exp m.clockTolerance)
          (fun r => pφ r * (m.rate * Real.exp m.clockTolerance)) μ a₁ a₂) := by
  have _ := hD.prob
  have hBk : ∀ᵐ ω ∂P, ∀ r k, k ∈ ((world ω).speaker r).block (B ω r k) :=
    hrun.mono fun ω h r k => (h.1 r k).1
  have hTail := linTail_coverTimeOf_sub hD hB hexH hsubD hsubH hgap hsubDr hsubHr hgapr hCa
    hαa hb hA hLA hBk hcov
  have hre : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hcb : (0 : ℝ) < ((ToldConfig.ofTold m).capBlock : ℝ) := by
    rw [capBlock_ofTold]; exact_mod_cast m.devBlockSize_pos none
  have hoffS := streaming_ae_abs_offset_le hD m.sender
  have hoffR : ∀ᵐ ω ∂P, ∀ r : Fin R, |(D ω).offset (m.host r)| ≤ f.offsetRange :=
    ae_all_iff.2 fun r => streaming_ae_abs_offset_le hD (m.host r)
  refine adaptive_avgExpectedCost_le_of_heldAndLate_probs (f := f) (D := D) hR hu1 hg hh hκ hχ0
    hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild hT hbd htl hθ hε hδ0 σ σ₀ hΛ hCα hCβ
    (G := fun N ω => timerBlockBound m (world ω) (paramsOfTold m la c u adaptTime)
      (fun N => coverTimeOf hB L B N ω) N)
    (nS := sampleCap m f) (Wc := fun _ _ _ => 0) (t₀ := preStartTime m f) ?_ ?_
    hH0 (div_nonneg hre hcb.le) hre hpφ0 hμ0 ha₁ ha₂ hHeld ?_ hlow hage₁ hage₂
    (fun _ => MeanRateLe.const 0) ?_ ?_ (growthRateLe_sampleCap m f) (fun r => ?_) k₀ hfarP hmuted
  · refine upperLintegral_ne_top_of_ae_eq_zero ?_
    filter_upwards [hoffS, hoffR] with ω hoS hoR
    exact accruedCost_eq_zero_of_le _ _ c (preStartTime_le_capture (hB ω) (hD.shaped ω) hoS)
      fun r => preStartTime_le_out (hB ω) (hD.shaped ω) r (hoR r)
  · filter_upwards [hrun, hD.ae_regular, hcov, hoffR] with ω h hd hc hoR
    obtain ⟨hreq, hpass, hX, hδ', htgt, hlat⟩ := h
    refine ⟨(hB ω).toDevices, hd, hreq, hpass, hX, hδ', htgt, fun N => ?_⟩
    have hstep : s ω N = stepAfter _ (world ω) la hpass
        (coverTime (hB ω).toDevices hd (L ω) hc (B ω) N) := by
      rw [hs ω N]; unfold coverStepOf coverTimeOf; rw [dite_eq_left hpass, dite_eq_left ⟨hd, hc⟩]
    have hcnt : ∀ r, Ns ω N r
        = coverCount (hB ω).toDevices hd r (L ω r) (hc r) (N : ℝ) := fun r => by
      rw [hNs ω N r]; exact coverCountOf_eq hB r (fun ω => L ω r) N hd (hc r)
    obtain ⟨_, f2, f4, f5⟩ := run_cover_facts (hB ω).toDevices hd hreq hpass hc hlat N
    have hNle : preStartTime m f + (N : ℝ) ≤ (N : ℝ) := by linarith [preStartTime_nonpos m f]
    refine ⟨fun j _ hj => by rw [hstep]; exact f2 j (hj.trans_le hNle),
      fun r => by
        rw [hcnt r]
        exact (Nat.add_le_add_right (outIndexBefore_mono _ hd r hNle) 2).trans
          (outIndexBefore_add_two_le_coverCount _ hd r (L ω r) (hc r) (N : ℝ)),
      fun r => by rw [hcnt r, hstep]; exact f4 r, fun r k x hx hj => ?_, fun r => ?_⟩
    · obtain ⟨j, -, hjN, hxj⟩ := hj
      rw [hcnt r]; exact f5 r k x hx ⟨j, hjN.trans_le hNle, hxj⟩
    · rw [outIndexBefore_preStartTime (hB ω) hd (hD.shaped ω) r (hoR r), windowFirstMiss_zero]
      exact le_of_eq Nat.cast_zero
  · exact (meanRateLe_senderBlocks_coverStepOf hD hB la c u adaptTime hTail
      (hrun.mono fun ω h => h.2.1)).mono_fun fun N => ae_of_all _ fun ω =>
        le_of_eq (by rw [hs ω N])
  · filter_upwards [hrun, hD.ae_regular] with ω h hd N s' hs'
    have hp := h.2.1
    have hstep : s ω N = stepAfter _ (world ω) la hp (coverTimeOf hB L B N ω) := by
      rw [hs ω N]; unfold coverStepOf; rw [dite_eq_left hp]
    rw [hstep] at hs'
    exact timerBlocks_le_timerBlockBound (hB ω).toDevices hd _ la htick hp
      (fun N => coverTimeOf hB L B N ω) N hs'
  · exact meanRateLe_timerBlockBound_sq hD hB hexH hsubD hsubH hgap _ hTail
  · obtain ⟨C', α', hC', hα', htl'⟩ := exists_measure_lt_coverCountOf_le hD hB r (hCa r)
      (hαa r) hb (hA r) (hLA.mono fun ω h k => h r k) (hcov.mono fun ω h => h r)
    exact (meanRateLe_natCast_sub_of_tail hC' hα' htl').mono_fun fun N => ae_of_all _ fun ω =>
      le_of_eq (by rw [hNs ω N r])

end Cost

end Unisono.Solutions.Adaptive

end
