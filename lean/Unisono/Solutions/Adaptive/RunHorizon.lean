/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunExpected
public import Unisono.Solutions.Adaptive.AlgorithmArqRegular

/-!
# The step of a run after a given time

`run_cost_le_of_step_rates` of `Unisono.Solutions.Adaptive.RunStepRates` asks, for every whole
number `N` of seconds, for a step `s N` of the run that covers the first `N` seconds. This file
takes the step to be the first one whose event is after a time `T N`, and reads off what the
run has done by that step from `T N`.

* `stepAfter`: the first step of a run whose event is after a time `T`.
* `lt_handedNext_stepAfter`, `handed_le_of_lt_handedNext_stepAfter`: the capture blocks handed
  over before that step are those handed over by time `T`.
* `request_lt_stepAfter`: a request of a playback block made by time `T` is handled before
  that step.
* `senderBlocks_stepAfter_mul_le`, `capture_senderBlocks_stepAfter_ge`: the blocks captured by
  that step are at most those of `T` seconds at the fastest device clock, and hold every frame
  captured before `N` when every block with such a frame is handed over by time `T`.
* `run_cost_le_of_time_rates`: `run_cost_le_of_step_rates` at the first steps after times
  `τ N` of rate `1`, with the rates of the blocks captured discharged.

What this file does not show: that such times `τ N` exist.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H]

section Step

variable {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
  (hpass : ∀ T : Time, ∃ s, T < σ.eventTime w la s)

open Classical in
/-- **The first step of the run whose event is after time `T`** (`stepAfter`). -/
def stepAfter (T : Time) : ℕ := Nat.find (hpass T)

/-- The event of the step after `T` is after `T`. -/
theorem lt_eventTime_stepAfter (T : Time) : T < σ.eventTime w la (stepAfter σ w la hpass T) := by
  classical
  exact Nat.find_spec (hpass T)

/-- The events of the steps before the step after `T` are at `T` or earlier. -/
theorem eventTime_le_of_lt_stepAfter {T : Time} {s : ℕ} (h : s < stepAfter σ w la hpass T) :
    σ.eventTime w la s ≤ T := by
  classical
  exact not_lt.1 (Nat.find_min (hpass T) h)

/-- A capture block handed over by time `T` is handed over before the step after `T`. -/
theorem lt_handedNext_stepAfter {T : Time} {b : ℕ} (h : w.source.handed b ≤ T) :
    b < (σ.states w la (stepAfter σ w la hpass T)).handedNext := by
  have h1 := (σ.eventTime_dueFrom w la (stepAfter σ w la hpass T)).1
  have h2 := lt_eventTime_stepAfter σ w la hpass T
  by_contra hge
  have h3 := w.source.handed_mono (not_lt.1 hge)
  linarith

/-- **A request made by time `T` is handled before the step after `T`**
(`request_lt_stepAfter`): if at step `n` the next request of speaker `r` is that of playback
block `b`, and that request is made by time `T`, then `n` is before the step after `T`. -/
theorem request_lt_stepAfter {T : Time} {r : Fin R} {b n : ℕ}
    (hb : (σ.states w la n).askedNext r = b) (h : (w.speaker r).asked b ≤ T) :
    n < stepAfter σ w la hpass T := by
  have h1 := (σ.eventTime_dueFrom w la (stepAfter σ w la hpass T)).2.1 r
  have h2 := lt_eventTime_stepAfter σ w la hpass T
  by_contra hge
  have h3 := askedNext_monotone σ w la r (not_lt.1 hge)
  dsimp only at h3
  rw [hb] at h3
  have h4 := (w.speaker r).asked_mono h3
  linarith

end Step

section Adaptive

variable (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
  (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution cfg p).eventTime w la s)

/-- A capture block handed over before the step after `T` is handed over by time `T`. -/
theorem handed_le_of_lt_handedNext_stepAfter (hs : w.sender = cfg.sender) {T : Time} {b : ℕ}
    (h : b < ((adaptiveCodedSolution cfg p).states w la
      (stepAfter (adaptiveCodedSolution cfg p) w la hpass T)).handedNext) :
    w.source.handed b ≤ T := by
  cases hn : stepAfter (adaptiveCodedSolution cfg p) w la hpass T with
  | zero =>
    rw [hn] at h
    exact absurd h (Nat.not_lt_zero b)
  | succ n =>
    rw [hn] at h
    exact (handed_le_eventTime hs hpass h).trans
      (eventTime_le_of_lt_stepAfter _ w la hpass (by omega))

end Adaptive

/-! ## The blocks captured by the step after a time -/

section Blocks

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R} {la : ℕ+} {c : Weights}
  {u adaptTime : ℝ}

omit [DecidableEq H] in
/-- The capture time of frame `n` is between `n` nominal sample times at the fastest and at the
slowest device clock after that of frame `0`. -/
theorem devices_capture_sub_zero_bounds (hw : Devices m f d w) (hd : d.Regular f) (n : ℕ) :
    (n : ℝ) * (Real.exp (-m.clockTolerance) / m.rate) ≤ w.source.capture n - w.source.capture 0
      ∧ w.source.capture n - w.source.capture 0
        ≤ (n : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := devices_capture_succ_bounds hw hd n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

omit [DecidableEq H] in
/-- A capture block is handed over after its last frame is captured. -/
theorem devices_capture_last_le_handed (hw : Devices m f d w) (hd : d.Regular f) (b : ℕ) :
    w.source.capture (w.source.first (b + 1) - 1) ≤ w.source.handed b := by
  have h := hw.capture_handed b
  rw [h]
  have h1 := le_fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
    + d.deviceJitter none b') b
  have h2 := hd.deviceJitter_nonneg none b
  have h3 := backlog_nonneg (d.hostPaused w.sender)
    (fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
      + d.deviceJitter none b') b)
  linarith

/-- **At most the blocks of `T` seconds at the fastest device clock are captured by the step
after `T`** (`senderBlocks_stepAfter_mul_le`), counted in frames. -/
theorem senderBlocks_stepAfter_mul_le (hw : Devices m f d w) (hd : d.Regular f)
    (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime w la s) (T : Time) :
    (senderBlocks m w la c u adaptTime (stepAfter _ w la hpass T) : ℝ)
        * ((ToldConfig.ofTold m).capBlock : ℝ)
      ≤ max 0 (m.rate * Real.exp m.clockTolerance * (T - w.source.capture 0)) + 1 := by
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  have hcount := (hostAt_sender (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la hs
    (stepAfter _ w la hpass T)).1
  rcases Nat.eq_zero_or_pos (senderBlocks m w la c u adaptTime (stepAfter _ w la hpass T))
    with h0 | hpos
  · rw [h0]
    have := le_max_left 0 (m.rate * Real.exp m.clockTolerance * (T - w.source.capture 0))
    simp only [Nat.cast_zero, zero_mul]
    linarith
  · obtain ⟨b, hb⟩ : ∃ b, senderBlocks m w la c u adaptTime (stepAfter _ w la hpass T) = b + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hlt : b < ((adaptiveCodedSolution (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime)).states w la (stepAfter _ w la hpass T)).handedNext := by
      rw [← hcount]
      show b < senderBlocks m w la c u adaptTime (stepAfter _ w la hpass T)
      omega
    have h1 := handed_le_of_lt_handedNext_stepAfter (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la hpass hs hlt
    have h2 := devices_capture_last_le_handed hw hd b
    have hcb := capBlock_ofTold m
    have hbs := m.devBlockSize_pos none
    rw [hw.capture_first (b + 1)] at h2
    have h3 := (devices_capture_sub_zero_bounds hw hd ((b + 1) * m.devBlockSize none - 1)).1
    have hcast : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ)
        = ((b + 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos b) hbs), Nat.cast_mul, Nat.cast_one]
    rw [hcast] at h3
    have hE : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hr := m.rate_pos
    have h4 : ((b + 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) - 1
        ≤ m.rate * Real.exp m.clockTolerance * (T - w.source.capture 0) := by
      have h5 : (((b + 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) - 1)
          * (Real.exp (-m.clockTolerance) / m.rate) ≤ T - w.source.capture 0 := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5
        (mul_nonneg hr.le (Real.exp_pos m.clockTolerance).le)
      have h7 : m.rate * Real.exp m.clockTolerance
          * ((((b + 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) - 1)
            * (Real.exp (-m.clockTolerance) / m.rate))
          = ((b + 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) - 1 := by
        field_simp
        linear_combination (((b + 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) - 1) * hE
      linarith
    rw [hb, hcb]
    have := le_max_right 0 (m.rate * Real.exp m.clockTolerance * (T - w.source.capture 0))
    linarith

/-- **The blocks captured by the step after `T` hold the frames captured before `N`**
(`capture_senderBlocks_stepAfter_ge`) when every block whose first frame is captured before `N`
is handed over by time `T`. -/
theorem capture_senderBlocks_stepAfter_ge (hw : Devices m f d w)
    (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime w la s) {T N : ℝ}
    (hcover : ∀ b, w.source.capture (w.source.first b) < N → w.source.handed b ≤ T) :
    N ≤ w.source.capture ((ToldConfig.ofTold m).capBlock
      * senderBlocks m w la c u adaptTime (stepAfter _ w la hpass T)) := by
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  have hcount := (hostAt_sender (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la hs
    (stepAfter _ w la hpass T)).1
  by_contra hlt
  rw [not_le] at hlt
  have hcb := capBlock_ofTold m
  rw [hcb, mul_comm, ← hw.capture_first] at hlt
  have h1 := lt_handedNext_stepAfter _ w la hpass (hcover _ hlt)
  rw [← hcount] at h1
  exact lt_irrefl _ h1

end Blocks

/-! ## The long-run cost from times that cover the seconds -/

section Session

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R} {la : ℕ+} {c : Weights}
  {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The long-run cost of a run from times that cover the seconds**
(`run_cost_le_of_time_rates`): `run_cost_le_of_step_rates` at the first step after a time
`τ N`, for times `τ N` by which every capture block with a frame before second `N` is handed
over and the request of sample `Ns N r + 1` of every speaker is made, and that exceed `N` by
little: `τ` has rate `1`. The blocks captured then grow at a rate between the nominal rates at
the slowest and at the fastest device clock. -/
theorem run_cost_le_of_time_rates (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    {τ : ℕ → ℝ} {Ns : ℕ → Fin R → ℕ} {F : ℕ → ℝ}
    (hτ0 : ∀ N, w.source.handed 0 ≤ τ N)
    (hτcap : ∀ (N : ℕ) b, w.source.capture (w.source.first b) < (N : ℝ) →
      w.source.handed b ≤ τ N)
    (hτreq : ∀ N r, (w.speaker r).asked (B r (Ns N r + 1)) ≤ τ N)
    (hτrate : GrowthRateLe τ 1)
    (hN : ∀ (N : ℕ) r, outIndexBefore hw hd r (N : ℝ) + 2 ≤ Ns N r)
    (hK : ∀ (N : ℕ) r k x,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, 0 ≤ w.source.capture j ∧ w.source.capture j < (N : ℝ) ∧ x ≤ (j : ℝ)) →
        k < Ns N r)
    (hF : ∀ N, ∀ t ≤ senderRound m w la c u adaptTime (stepAfter _ w la hpass (τ N)) + 1,
      (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (stepAfter _ w la hpass (τ N))) (stepAfter _ w la hpass (τ
          N))
        (senderRound m w la c u adaptTime (stepAfter _ w la hpass (τ N)) + 1)).inFlight t ≤ F N)
    {ν : ℝ} {q φ μ a₁ a₂ : Fin R → ℝ} (hν : 0 ≤ ν)
    (hq : ∀ r, 0 ≤ q r) (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r)
    (ha₂ : ∀ r, 0 ≤ a₂ r)
    {G : ℕ → ℝ} (hG : ∀ N, ∀ s' ≤ stepAfter _ w la hpass (τ N), (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la s' : ℝ) ≤ G N)
    (hG2 : GrowthRateLe (fun N => G N ^ 2) 0)
    (hFr : GrowthRateLe F 0)
    (hlate : ∀ r, GrowthRateLe (fun N => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la (stepAfter _ w la hpass (τ N)) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hfar : ∀ r, GrowthRateLe (fun N =>
      (farCount m w la c u adaptTime r (B r) (n r) E (X r) (Ns N r + 1) : ℝ)) (φ r))
    (hmuted : ∀ r, GrowthRateLe (fun N =>
      (mutedOtherCount m w la c u adaptTime r (B r) (n r) (Ns N r) (stepAfter _ w la hpass (τ N)) :
        ℝ)) (μ r))
    (hage₁ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (Ns N r + 1))
      (a₁ r))
    (hage₂ : ∀ r, GrowthRateLe (fun N => refAgeTail m w la c u adaptTime r (B r) (n r)
      (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (Ns N r)) (a₂ r))
    (hNs : ∀ r, GrowthRateLe (fun N => (Ns N r : ℝ)) ν) :
    w.cost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin
          (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock)
          (m.rate * Real.exp (-m.clockTolerance) / (ToldConfig.ofTold m).capBlock) ν
          q φ μ a₁ a₂) := by
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  have hcb : (0 : ℝ) < ((ToldConfig.ofTold m).capBlock : ℝ) := by
    rw [capBlock_ofTold]
    exact_mod_cast m.devBlockSize_pos none
  have hr := m.rate_pos
  have hE : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he := Real.exp_pos m.clockTolerance
  have he' := Real.exp_pos (-m.clockTolerance)
  have hc0 : 0 ≤ m.rate * Real.exp m.clockTolerance := (mul_pos hr he).le
  have hcount := fun N => (hostAt_sender (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
    w la hs (stepAfter _ w la hpass (τ N))).1
  have hcov := fun N : ℕ => capture_senderBlocks_stepAfter_ge hw hpass (hτcap N)
  have hβU : GrowthRateLe (fun N => (senderBlocks m w la c u adaptTime
      (stepAfter _ w la hpass (τ N)) : ℝ))
      (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock) := by
    have h1 := ((hτrate.add (GrowthRateLe.const (-w.source.capture 0))).const_mul hc0).max_zero
      (by nlinarith)
    refine (((h1.add (GrowthRateLe.const 1)).const_mul (inv_nonneg.2 hcb.le)).mono_fun
      fun N => ?_).mono (le_of_eq (by ring))
    have h2 := senderBlocks_stepAfter_mul_le hw hd hpass (τ N)
    rw [inv_mul_eq_div, le_div_iff₀ hcb]
    simpa only [sub_eq_add_neg] using h2
  have hβL : GrowthRateLe (fun N => -(senderBlocks m w la c u adaptTime
      (stepAfter _ w la hpass (τ N)) : ℝ))
      (-(m.rate * Real.exp (-m.clockTolerance) / (ToldConfig.ofTold m).capBlock)) := by
    refine (((GrowthRateLe.natCast_mul
      (-(m.rate * Real.exp (-m.clockTolerance) / (ToldConfig.ofTold m).capBlock))).add
      (GrowthRateLe.const (m.rate * Real.exp (-m.clockTolerance)
        / (ToldConfig.ofTold m).capBlock * w.source.capture 0))).mono_fun fun N => ?_).mono
      (le_of_eq (add_zero _))
    have h1 := hcov N
    have h2 := (devices_capture_sub_zero_bounds hw hd ((ToldConfig.ofTold m).capBlock
      * senderBlocks m w la c u adaptTime (stepAfter _ w la hpass (τ N)))).2
    push_cast at h2
    have h3 : (N : ℝ) - w.source.capture 0
        ≤ ((ToldConfig.ofTold m).capBlock : ℝ)
          * (senderBlocks m w la c u adaptTime (stepAfter _ w la hpass (τ N)) : ℝ)
          * (Real.exp m.clockTolerance / m.rate) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3
      (div_nonneg (mul_pos hr he').le hcb.le)
    have h5 : m.rate * Real.exp (-m.clockTolerance) / ((ToldConfig.ofTold m).capBlock : ℝ)
        * (((ToldConfig.ofTold m).capBlock : ℝ)
          * (senderBlocks m w la c u adaptTime (stepAfter _ w la hpass (τ N)) : ℝ)
          * (Real.exp m.clockTolerance / m.rate))
        = (senderBlocks m w la c u adaptTime (stepAfter _ w la hpass (τ N)) : ℝ) := by
      field_simp
      linear_combination (senderBlocks m w la c u adaptTime
        (stepAfter _ w la hpass (τ N)) : ℝ) * hE
    linarith
  refine run_cost_le_of_step_rates hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild hpass
    hT hbd htl hθ hε hδ0 σ σ₀ hX hΛ hδ htgt hamin0 hamin hcmax y hCα hCβ hfin
    (fun N => ?_) (fun N j _ hj => ?_) hN (fun N r => ?_) hK hF
    (div_nonneg (mul_pos hr he').le hcb.le) ?_ hν hq hφ hμ ha₁ ha₂ hβU hβL hG hG2 hFr hlate
    hfar hmuted hage₁ hage₂ hNs
  · rw [hcount N]
    exact lt_of_le_of_lt (Nat.zero_le _) (lt_handedNext_stepAfter _ w la hpass (hτ0 N))
  · exact w.source.capture_strictMono.lt_iff_lt.1 (hj.trans_le (hcov N))
  · exact Nat.succ_le_of_lt (request_lt_stepAfter _ w la hpass (hreq r (Ns N r + 1)).2.1
      (hτreq N r))
  · have h1 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
      Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hr.le) hcb.le

end Session

end Unisono.Solutions.Adaptive
