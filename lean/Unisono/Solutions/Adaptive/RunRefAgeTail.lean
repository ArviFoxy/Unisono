/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/

module
public import Unisono.Solutions.Adaptive.RunMessageNumbers
public import Unisono.Solutions.Adaptive.RunAge
public import Unisono.Solutions.Adaptive.RunOutput
public import Unisono.Solutions.Adaptive.RunDeviceLags
public import Unisono.Solutions.Adaptive.RunTimerBlocks

/-!
# The tail of the age of the capture reference in the run of the adaptive algorithm

The age of the capture reference at an output sample (`refAge`) is the distance between the
capture time of the reference frame that the host of the speaker holds when it handles the
request of the sample, and the time of the next output sample. The cost bound of the adaptive
algorithm needs the tail of this age in the real run, in which the sender sends nothing for a
block that the capture device has overwritten.

* `capRef_capture_le_eventTime`: the reference frame that a host holds at a step of the run
  was captured at or before the time of that step.
* `refAge_le_max`: for one run, the age is at most the larger of the delivery lag dominator of
  the sample (`refAgeDom`) plus a constant, and the lag of the request of the block of the
  sample.
* `streaming_refAge_expTail`: under the prior of a member of the model, the age has one
  exponential tail for all output samples.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

section Pathwise

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- **The reference frame of a host was captured before the current step**
(`capRef_capture_le_eventTime`): in a run that passes every true time, the frame that host `h`
holds as its capture reference before step `n` was captured at or before the time of step `n`. -/
theorem capRef_capture_le_eventTime (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    (hpass : ∀ T : Time, ∃ n,
      T < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (h : H) (n : ℕ) {ref : ℕ} {cr tl : ℝ}
    (hcap : (hostStateAt (ToldConfig.ofTold m) p w la h n).capRef = some (ref, cr, tl)) :
    w.source.capture ref
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n := by
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  have hfirst : ∀ b, w.source.first b = b * (ToldConfig.ofTold m).capBlock := fun b => by
    rw [capBlock_ofTold]; exact hw.capture_first b
  obtain ⟨⟨-, -, hzero, hsucc⟩, -, hrem⟩ := hostStateAt_capRef_invariants hw p la n
  by_cases hh : h = m.sender
  · subst hh
    cases hnext : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).handedNext with
    | zero => rw [hzero hnext] at hcap; exact absurd hcap (by simp)
    | succ b =>
      obtain ⟨cr', tl', hc⟩ := hsucc b hnext
      rw [hc] at hcap
      obtain rfl : b * (ToldConfig.ofTold m).capBlock = ref := (Prod.ext_iff.1
        (Option.some.inj hcap)).1
      obtain ⟨n₀, -, ht, hcount⟩ := handover_step (ToldConfig.ofTold m) p w la hs hpass b
      rw [(hostAt_sender (ToldConfig.ofTold m) p w la hs n₀).1] at hcount
      have hle : n₀ ≤ n := not_lt.1 fun hn => by
        have h1 := handedNext_mono (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la hn.le
        simp only [hcount, hnext] at h1
        omega
      rw [← hfirst b]
      exact (devices_capture_first_le_handed hw b).trans
        (ht.symm.le.trans (CodedSolution.eventTime_mono _ w la hle))
  · obtain ⟨hnone, hsome⟩ := hrem h hh
    cases hmax : (hostStateAt (ToldConfig.ofTold m) p w la h n).rxMax with
    | none => rw [hnone hmax] at hcap; exact absurd hcap (by simp)
    | some M =>
      obtain ⟨r₀, cr', tl', hc, hr₀, -⟩ := hsome M hmax
      rw [hc] at hcap
      obtain rfl : r₀ * (ToldConfig.ofTold m).capBlock = ref := (Prod.ext_iff.1
        (Option.some.inj hcap)).1
      obtain ⟨n', hn', hM⟩ := rxMax_handed (cfg := ToldConfig.ofTold m) (p := p) (la := la) hs
        hfirst hpass (j := h) hh n M hmax
      rw [← hfirst r₀]
      exact (devices_capture_first_le_handed hw r₀).trans ((w.source.handed_mono hr₀).trans
        (hM.trans (CodedSolution.eventTime_mono _ w la hn'.le)))

/-- The block of an output sample is the quotient of its index by the size of a playback block. -/
theorem runRequests_block_eq (hw : Devices m f d w) {la : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {r : Fin R} {B n : ℕ → ℕ} (hreq : RunRequests m w la c u adaptTime r B n) (k : ℕ) :
    B k = k / m.devBlockSize (some (m.device r)) := by
  have h := (mem_block_iff _ _ _).1 (hreq k).1
  rw [hw.speaker_first, hw.speaker_first] at h
  exact (Nat.div_eq_of_lt_le h.1 h.2).symm

/-- **The age of the capture reference in one run** (`refAge_le_max`): at output sample `k` it
is at most the larger of two quantities. The first is the dominator of the delivery lag of the
sample (`refAgeDom`), plus the span of the blocks of one group of the erasure code, plus the
longest time between two output samples. The second is the time by which the request of the
block of the sample is handled after the first output sample of the block. -/
theorem refAge_le_max [Fintype H] (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {r : Fin R} {Q : ℕ → ℕ} {B n : ℕ → ℕ}
    (hpass : ∀ T : Time, ∃ n,
      T < (adaptiveCodedSolutionOfTold m la c u adaptTime).eventTime w la n)
    (hEmit : ∀ b_cap, w.host r ≠ m.sender → capBlockKeptM m f b_cap d →
      HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap (Q b_cap))
    (hreq : RunRequests m w la c u adaptTime r B n) (k : ℕ) :
    refAge m w la c u adaptTime r n k
      ≤ max (refAgeDom m f r Q k d
          + ((((paramsOfTold m la c u adaptTime).fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m
          + Real.exp m.clockTolerance / m.rate)
        ((w.speaker r).asked (B k) - (w.speaker r).out ((w.speaker r).first (B k))) := by
  have hslack : 0 ≤ ((((paramsOfTold m la c u adaptTime).fecK : ℕ) - 1 : ℕ) : ℝ)
      * capBlockSpanHi m := mul_nonneg (Nat.cast_nonneg _) (capBlockSpanHi_pos m).le
  have hstep : 0 ≤ Real.exp m.clockTolerance / m.rate :=
    div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hdom := refAgeDom_nonneg m f r Q k d
  obtain ⟨hk, -, hE⟩ := hreq k
  unfold refAge
  cases hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) (n k)).capRef with
  | none =>
    show (0 : ℝ) ≤ _
    exact le_max_of_le_left (by linarith)
  | some x =>
    obtain ⟨ref, refRead, tgt⟩ := x
    show |(w.speaker r).out (k + 1) - w.source.capture ref| ≤ _
    refine abs_le'.2 ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
    · have h1 := algo_refAge_le_refAgeDom hB hd hs la c u adaptTime hEmit hk hE hcap
      have h2 := devices_out_add_le hB.toDevices hd r k 1
      simp only [Nat.cast_one, one_mul] at h2
      linarith
    · have ht : (adaptiveCodedSolutionOfTold m la c u adaptTime).eventTime w la (n k)
          = (w.speaker r).asked (B k) := by
        unfold CodedSolution.eventTime; rw [hE]; rfl
      have h1 := capRef_capture_le_eventTime hB.toDevices (paramsOfTold m la c u adaptTime) la
        hpass (w.host r) (n k) hcap
      have h2 : (w.speaker r).out ((w.speaker r).first (B k)) ≤ (w.speaker r).out (k + 1) :=
        (w.speaker r).out_strictMono.monotone
          (((mem_block_iff _ _ _).1 hk).1.trans (Nat.le_succ k))
      have h3 : w.source.capture ref ≤ (w.speaker r).asked (B k) := ht ▸ h1
      linarith

end Pathwise

section Tail

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **One exponential tail for the age of the capture reference at every output sample**
(`streaming_refAge_expTail`): in the worlds built from the streaming model, when the delays of
the links, the pauses of the hosts and the handling jitters of the devices have exponential
moments, the capture buffer covers the quiet jitter of the capture device, and the audio lane
has room for the blocks of one limiter window, there are constants `C` and `α > 0` with
`P (t < refAge k) ≤ C e^(-α t)` for every output sample `k` of speaker `r` and every `t`, in the
run of the adaptive algorithm, whichever steps of the run handle the requests. -/
theorem streaming_refAge_expTail (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (la : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) {N : ℕ}
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {θ M θj Mj θd Md θp Mp θh Mh : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (r : Fin R)
    (hsubD : SubExpLaw (f.deviceJitterLaw (some (m.device r))) θp Mp)
    (hsubH : SubExpLaw (f.hostPauseLength (m.host r)) θh Mh)
    (hgap : f.hostPauseRate (m.host r) * (Mh - 1) < θh) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (B n : Ω → ℕ → ℕ),
      (∀ᵐ ω ∂P, RunRequests m (world ω) la c u adaptTime r (B ω) (n ω)) →
      ∀ (k : ℕ) (t : ℝ), P {ω | t < refAge m (world ω) la c u adaptTime r (n ω) k}
        ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  set p := paramsOfTold m la c u adaptTime with hp
  set Q : ℕ → Ω → ℕ := fun b ω => handoverNumber f p la (m.host r) b (D ω) with hQ
  obtain ⟨C₁, α₁, hC₁, hα₁, htail₁⟩ := streaming_refAgeDom_expTail hD hsub hst hsubS hstS hsubC
    hstC hjit hdev r (Q := Q)
    (fun hr => streaming_keptNumbers_adaptive (world := world) hD hB hex la c u hadapt hmsg hfr
      hN hr) hbuf
  obtain ⟨C₂, α₂, hC₂, hα₂, htail₂⟩ := exists_asked_lag_tail hD r hsubD hsubH hgap
  set c₀ : ℝ := (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m
    + Real.exp m.clockTolerance / m.rate with hc₀
  have hc₀0 : 0 ≤ c₀ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (capBlockSpanHi_pos m).le)
    (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  set α : ℝ := min α₁ α₂ with hα
  have hα0 : 0 < α := lt_min hα₁ hα₂
  set C : ℝ := C₁ * Real.exp (α₁ * c₀) + C₂ + 1 with hC
  have hA0 : 0 ≤ C₁ * Real.exp (α₁ * c₀) := mul_nonneg hC₁.le (Real.exp_pos _).le
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, α, by linarith, hα0, fun B n hreq k t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (-α * t) := Real.one_le_exp (by nlinarith)
    nlinarith
  set b := k / m.devBlockSize (some (m.device r)) with hb
  have hcov : {ω | t < refAge m (world ω) la c u adaptTime r (n ω) k}
      ≤ᵐ[P] ({ω | t - c₀ < refAgeDom m f r (fun b => Q b ω) k (D ω)}
        ∪ {ω | t < (D ω).askedAtM f r b - (D ω).requestAt f r b} : Set Ω) := by
    filter_upwards [ae_run_canSend_kept hD hB hex la c u hadapt hmsg hfr hN,
      streaming_handoverEmitsAudio_adaptive hD hB hex la c u hadapt hmsg hfr hN, hreq]
      with ω hR hEm hrq hlt
    have hw := (hB ω).toDevices
    have hhost : (world ω).host r = m.host r := congrFun hw.host_eq r
    have hmax := refAge_le_max (hB ω) hR.1.regular hR.1.shaped la c u adaptTime
      (Q := fun b => Q b ω) hR.1.passes
      (fun b_cap hne hk => by
        rw [hhost] at hne ⊢
        exact hEm r hne b_cap hk) hrq k
    rw [runRequests_block_eq hw hrq k, ← hb] at hmax
    rcases lt_max_iff.1 (lt_of_lt_of_le hlt hmax) with h1 | h1
    · left
      show t - c₀ < _
      rw [hc₀]
      linarith
    · right
      show t < _
      have h2 := asked_eq_askedAtM (hB ω) hex hR.1.regular hR.1.shaped r b
      have h3 := devices_out_eq_outAt hw hR.1.regular r (((world ω).speaker r).first b)
      rw [hw.speaker_first] at h3
      have h4 := requestAt_le_outAt (f := f) hR.1.regular r b
      rw [hw.speaker_first] at h1
      linarith
  have hexp₁ : Real.exp (-α₁ * (t - c₀)) ≤ Real.exp (α₁ * c₀) * Real.exp (-α * t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : α * t ≤ α₁ * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
    linarith
  have hexp₂ : Real.exp (-α₂ * t) ≤ Real.exp (-α * t) := by
    refine Real.exp_le_exp.2 ?_
    have : α * t ≤ α₂ * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    linarith
  calc P {ω | t < refAge m (world ω) la c u adaptTime r (n ω) k}
      ≤ P ({ω | t - c₀ < refAgeDom m f r (fun b => Q b ω) k (D ω)}
        ∪ {ω | t < (D ω).askedAtM f r b - (D ω).requestAt f r b}) := measure_mono_ae hcov
    _ ≤ P {ω | t - c₀ < refAgeDom m f r (fun b => Q b ω) k (D ω)}
        + P {ω | t < (D ω).askedAtM f r b - (D ω).requestAt f r b} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-α₁ * (t - c₀)))
        + ENNReal.ofReal (C₂ * Real.exp (-α₂ * t)) :=
        add_le_add (htail₁ k (t - c₀)) (htail₂ b t ht)
    _ = ENNReal.ofReal (C₁ * Real.exp (-α₁ * (t - c₀)) + C₂ * Real.exp (-α₂ * t)) :=
        (ENNReal.ofReal_add (mul_nonneg hC₁.le (Real.exp_pos _).le)
          (mul_nonneg hC₂ (Real.exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hexp₁ hC₁.le
        have h2 := mul_le_mul_of_nonneg_left hexp₂ hC₂
        have h3 := (Real.exp_pos (-α * t)).le
        rw [hC]
        nlinarith

end Tail

end Unisono.Solutions.Adaptive

end
