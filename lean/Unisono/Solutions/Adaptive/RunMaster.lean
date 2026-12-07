/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunSessionFrames
public import Unisono.Solutions.Adaptive.RoundEnds

/-!
# The cost of a session against any fixed decision

This file joins the bounds of a session: the frame costs (`run_frames_le_counts`), the output
costs (`run_output_le_counts`) and the comparison of the decisions of the rounds with any fixed
decision (`heldAndLate_le_two_mul_fixedCost`).

* `netList_round_le`: every record made before a step belongs to a round that the sender has
  reached at that step.
* `holdCost_nonneg`: the cost of holding a decision is not negative.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H]

section Run

variable (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)

/-- **Every record made before step `N` belongs to a round that the sender has reached at step
`N`** (`netList_round_le`). -/
theorem netList_round_le (r : Fin R) (N : ℕ) :
    ∀ b ∈ netList cfg p w la N r, b.round ≤ (hostAt cfg p w la N cfg.sender).epochId := by
  induction N with
  | zero => intro b hb; cases hb
  | succ N ih =>
    have hmono := sender_epochId_mono cfg p w la (Nat.le_succ N)
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la N (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      intro b hb
      rw [netList_succ_handles cfg p w la hat] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact (ih b hb).trans hmono
      · rcases eventRecs_round cfg p _ _ _ r b hb with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]
          exact (host_epochId_le_sender cfg p w la N (cfg.host r)).trans hmono
        · rw [h1, ← hostAt_succ cfg p w la hat]
          exact host_epochId_le_sender cfg p w la (N + 1) (cfg.host r)
    · rw [netList_succ_of_not cfg p w la hat]
      exact fun b hb => (ih b hb).trans hmono

end Run

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

omit [DecidableEq H] in
/-- The cost of holding a decision is not negative. -/
theorem holdCost_nonneg (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (z : Decision R) :
    0 ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hsync : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).weights.sync := c.sync.coe_nonneg
  have hlat : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).weights.latency :=
    c.latency.coe_nonneg
  have htrk : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).weights.tracking :=
    c.tracking.coe_nonneg
  exact Finset.sum_nonneg fun r _ => add_nonneg (mul_nonneg hsync (sq_nonneg _))
    (add_nonneg (mul_nonneg hlat (piecewiseGrid_nonneg hmax _)) (mul_nonneg htrk (sq_nonneg _)))

omit [DecidableEq H] in
/-- The weight of a late record in the choice of the levels is not negative. -/
theorem lateWeight_nonneg (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    0 ≤ (paramsOfTold m la c u adaptTime).weights.missed
      + (paramsOfTold m la c u adaptTime).weights.discontinuities := by
  have h1 : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).weights.missed :=
    mul_nonneg c.missed.coe_nonneg m.rate_pos.le
  have h2 : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).weights.discontinuities :=
    mul_nonneg c.discontinuities.coe_nonneg
      (div_nonneg m.rate_pos.le (Nat.cast_nonneg _))
  exact add_nonneg h1 h2

/-! ## The algebra of the comparison -/

/-- Two bounds, each with a part that the comparison with a fixed decision covers: if the frame
bound is `α HC` plus a rest and the output bound is `β LT` plus a rest, with `α ≤ C`,
`β ≤ C π` and `HC + π LT ≤ U`, then the two add up to at most `C U` plus the positive parts of
the rests. -/
theorem ofReal_add_ofReal_le_of_parts {Fb Ob HC LT α β C π restF restO U : ℝ}
    (hF : Fb ≤ α * HC + restF) (hO : Ob ≤ β * LT + restO) (hHC : 0 ≤ HC) (hLT : 0 ≤ LT)
    (hα0 : 0 ≤ α) (hα : α ≤ C) (hβ : β ≤ C * π) (hπ : 0 ≤ π) (hU : HC + π * LT ≤ U) :
    ENNReal.ofReal Fb + ENNReal.ofReal Ob
      ≤ ENNReal.ofReal (C * U + max 0 restF + max 0 restO) := by
  have hC : 0 ≤ C := hα0.trans hα
  have h1 : Fb ≤ C * HC + max 0 restF := by
    have := mul_le_mul_of_nonneg_right hα hHC
    linarith [le_max_right 0 restF]
  have h2 : Ob ≤ C * π * LT + max 0 restO := by
    have := mul_le_mul_of_nonneg_right hβ hLT
    linarith [le_max_right 0 restO]
  have h3 : 0 ≤ C * HC + max 0 restF :=
    add_nonneg (mul_nonneg hC hHC) (le_max_left _ _)
  have h4 : 0 ≤ C * π * LT + max 0 restO :=
    add_nonneg (mul_nonneg (mul_nonneg hC hπ) hLT) (le_max_left _ _)
  refine (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)).trans ?_
  rw [← ENNReal.ofReal_add h3 h4]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left hU hC
  linarith

omit [DecidableEq H] in
/-- `speakerOutputBound` is affine in the number of late records, with slope `lateBlockCost`. -/
theorem speakerOutputBound_late (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ χ Λ σ Mu Low Late Far Rd RT Wc Ns : ℝ) :
    speakerOutputBound m la c u adaptTime Δ E ρ χ Λ σ Mu Low Late Far Rd RT Wc Ns
      = lateBlockCost m la c u Δ ρ χ * Late
        + speakerOutputBound m la c u adaptTime Δ E ρ χ Λ σ Mu Low 0 Far Rd RT Wc Ns := by
  unfold speakerOutputBound
  ring

section Run

variable (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)

/-- If every record made before step `M` belongs to one of the first `n` rounds, `heldAndLate`
is the cost of holding the decisions of the rounds plus the weight of all records made before
step `M` that are late at their own level. -/
theorem heldAndLate_eq_of_round_lt (k : ℕ → ℕ) {M n : ℕ}
    (hround : ∀ r, ∀ x ∈ netList cfg p w la M r, x.round < n) :
    heldAndLate cfg p w la k M n
      = ∑ e ∈ Finset.range n,
          (((stepBlocks cfg p w la k (e + 1) : ℕ) : ℝ) - stepBlocks cfg p w la k e)
            * holdCost cfg p (stepDecision cfg p w la k e)
        + (p.weights.missed + p.weights.discontinuities)
          * ∑ r : Fin R, (((netList cfg p w la M r).filter fun x =>
              blockLateAt x.level (x.outcome cfg p r)).length : ℝ) := by
  unfold heldAndLate
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  refine List.filter_congr fun x hx => ?_
  rw [decide_eq_true (hround r x hx), Bool.true_and]

end Run

/-! ## The cost of a session -/

/-- **The part of the frame bound of a session that the comparison does not cover**
(`sessionFrameRest`): the latency cost of the target latency for the frames of round `0`, the
cost `shiftBound` of the shifts for every frame, and the mean over the speakers of
`speakerFrameBound`, times the longest frame `δ`. -/
def sessionFrameRest (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ ε θ δ Λ : ℝ) (σ : Fin R → ℝ) (σ₀ : ℝ) (k₀ : ℕ → ℕ) (nr : ℕ)
    (B n : Fin R → ℕ → ℕ) (X : Fin R → ℕ → ℝ) (N : Fin R → ℕ) : ℝ :=
  δ * ((1 + ε) * ((1 + θ) * (((ToldConfig.ofTold m).capBlock : ℝ)
          * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ 1
          * ((c.latency : ℝ) * m.targetLatency))
        + (((ToldConfig.ofTold m).capBlock
            * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr
              : ℕ) : ℝ) * shiftBound c θ σ σ₀)
    + (R : ℝ)⁻¹ * ∑ r : Fin R, speakerFrameBound m la c u adaptTime Δ ρ ε Λ (σ r) nr
        (((ToldConfig.ofTold m).capBlock
          * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr
            : ℕ) : ℝ)
        (outsideBound m la c u adaptTime Δ Λ (σ r)
          (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1))
          (runRound m w la c u adaptTime r (n r) (N r + 1))
          (refAgeTail m w la c u adaptTime r (B r) (n r)
            (fun s => m.rate * Real.exp m.clockTolerance * s
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1)))
        (refAgeTail m w la c u adaptTime r (B r) (n r)
          (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (N r)))

/-- **The part of the output bound of a session that the comparison does not cover**
(`sessionOutputRest`): the mean over the speakers of `speakerOutputBound` without the late
records, with `Wc r` samples missed at the first played sample. -/
def sessionOutputRest (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ χ Λ : ℝ) (σ : Fin R → ℝ) (B n : Fin R → ℕ → ℕ) (X : Fin R → ℕ → ℝ)
    (N : Fin R → ℕ) (M : ℕ) (Wc : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, speakerOutputBound m la c u adaptTime Δ E ρ χ Λ (σ r)
    (mutedOtherCount m w la c u adaptTime r (B r) (n r) (N r) M)
    (lowCount (X r) E (N r)) 0
    (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1))
    (runRound m w la c u adaptTime r (n r) (N r + 1))
    (refAgeTail m w la c u adaptTime r (B r) (n r)
      (fun s => m.rate * Real.exp m.clockTolerance * s
        + potentialCap m la c u adaptTime Δ
          ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1))
    (Wc r) (N r)

section Session

variable {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The cost of a session against any fixed decision** (`run_cost_le_fixedCost`). Take the
rounds that end at the steps `k₀`, a session `[t₀, t₀ + t)` whose frames belong to the blocks of
the first `nr` rounds, `N r` samples of each speaker that cover the session and the frames of
the session, with requests handled before step `M`, and let every record made before step `M`
belong to one of the first `nr` rounds. Let `C` be at least the duration of a block divided by
the number of speakers, times `(1 + ε) (1 + θ)`, and at least what a late record costs the
outputs, divided by the weight of a late record in the choice of the levels. Then the cost of
the session is at most `C` times: twice the cost of any fixed decision `y` on the records made
before step `M`, the cost of the first round, the growth of the rounds, and the weight in
flight; plus `sessionFrameRest` and `sessionOutputRest`. -/
theorem run_cost_le_fixedCost (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    {k₀ : ℕ → ℕ} (hkm : Monotone k₀) {nr : ℕ}
    (hk : ∀ e, e + 1 < nr →
      (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k₀ e)
        (ToldConfig.ofTold m).sender).epochId = e
      ∧ (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k₀ e + 1)
        (ToldConfig.ofTold m).sender).epochId = e + 1)
    (hend : ∀ e, e < nr →
      (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k₀ e)
        (ToldConfig.ofTold m).sender).epochId ≤ e)
    (hpos : 0 < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k₀ 0)
      (ToldConfig.ofTold m).sender).capCount)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (t₀ t : Time)
    (hI : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      j < (ToldConfig.ofTold m).capBlock
        * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr)
    (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {N : Fin R → ℕ} {M : ℕ}
    (hN : ∀ r, outIndexBefore hw hd r (t₀ + t) + 2 ≤ N r)
    (hM : ∀ r, ∀ k < N r, n r k + 1 ≤ M)
    (hK : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t ∧ x ≤ (j : ℝ)) → k < N r)
    (hround : ∀ r, ∀ x ∈ netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      M r, x.round < nr)
    (hNk : ∀ e ≤ nr, ∀ s, stepKnown (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      k₀ e s ≤ (netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la M s).length)
    {amin F : ℝ} (hamin0 : 0 ≤ amin)
    (hamin : ∀ z, amin ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z)
    (hF : ∀ t ≤ nr, (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      k₀ M nr).inFlight t ≤ F) (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities)) :
    w.alignedAccruedCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
      ≤ ENNReal.ofReal (C * (2 * fixedCost (ToldConfig.ofTold m)
            (paramsOfTold m la c u adaptTime) w la M
            (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr) y
          + ((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ 1 : ℝ)
              - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ 0)
            * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
              (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ 0)
          + ∑ e ∈ Finset.range nr,
            holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
              (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀
                (e + 1)) * max 0
              (((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀
                    (e + 2) : ℝ)
                  - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀
                    (e + 1))
                - ((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀
                    (e + 1) : ℝ)
                  - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀
                    e))
          + (((R + 1) * gridSteps : ℕ) + 1) * F
          - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr * amin)
        + max 0 (sessionFrameRest m w la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ k₀ nr B n X N)
        + max 0 (sessionOutputRest m w la c u adaptTime Δ E ρ χ Λ σ B n X N M fun r =>
            windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
              (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)))) := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hlate := lateWeight_nonneg m la c u adaptTime
  have hFr := run_frames_le_counts (E := E) hR hw hd hreq hu1 hg hh hδu hΔ hρ0 hρ hρr hmild
    hpass hkm hk hend htl hθ hε hδ0 σ σ₀ hX hΛ t₀ t hI hδ htgt hK
  have hOut := run_output_le_counts hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr
    hmild htl hX hΛ t₀ t hN hM
  have hHL := heldAndLate_le_two_mul_fixedCost (ToldConfig.ofTold m)
    (paramsOfTold m la c u adaptTime) w la c.sync.coe_nonneg hmax htl hlate hkm hpos hk hNk
    hamin0 hamin hF y
  rw [heldAndLate_eq_of_round_lt _ _ w la k₀ hround] at hHL
  rw [alignedAccruedCost_eq]
  refine (add_le_add hFr hOut).trans (ofReal_add_ofReal_le_of_parts
    (α := δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹)
    (β := (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ)
    (HC := ∑ e ∈ Finset.range nr,
      (((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ (e + 1)
          : ℕ) : ℝ)
        - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ e)
      * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
        (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ e))
    (LT := ∑ r : Fin R, (lateOwnCount m w la c u adaptTime M r : ℝ))
    (le_of_eq ?_) (le_of_eq ?_) ?_ ?_ ?_ hCα hCβ hlate ?_)
  · unfold sessionFrameRest
    ring
  · unfold sessionOutputRest
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [speakerOutputBound_late (Late := (lateOwnCount m w la c u adaptTime M r : ℝ))]
    ring
  · exact Finset.sum_nonneg fun e _ => mul_nonneg
      (sub_nonneg.2 (Nat.cast_le.2 (stepBlocks_mono _ _ w la hkm (Nat.le_succ e))))
      (holdCost_nonneg m la c u adaptTime _)
  · exact Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  · have := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)
    positivity
  · unfold lateOwnCount
    linarith

/-- The round of the sender at step `s` of the run. -/
abbrev senderRound (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (s : ℕ) : ℕ :=
  (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
    (ToldConfig.ofTold m).sender).epochId

/-- The steps at which the rounds of the sender end, up to step `s` of the run. -/
abbrev roundEnds (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (s : ℕ) : ℕ → ℕ :=
  roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s

/-- The blocks captured when the rounds of the sender begin, up to step `s` of the run. -/
abbrev roundBlocks (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (s : ℕ) : ℕ → ℕ :=
  stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
    (roundEnds m w la c u adaptTime s)

/-- **The cost of a session of the algorithm against any fixed decision**
(`run_cost_le_fixedCost_of_step`). Take a step `s` of the run by which a block is captured, and
let the rounds be those of the sender, of which it has reached round `e` at step `s`. Let the
frames of the session `[t₀, t₀ + t)` belong to the blocks captured by step `s`, and let `N r`
samples of each speaker cover the session and its frames, with requests handled before step
`s`. For `C` as in `run_cost_le_fixedCost` and `cmax` at least the cost of holding any decision,
the cost of the session is at most `C` times: twice the cost of any fixed decision `y` on the
records made before step `s`, the cost of the first round, `cmax` for `adaptTime / blockDur`
blocks for each round and for the blocks handed over since the last timer event of the sender
at the end of each round, and the weight in flight; plus `sessionFrameRest` and
`sessionOutputRest`. -/
theorem run_cost_le_fixedCost_of_step (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    (hT : 0 ≤ adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur) {s : ℕ}
    (hpos : 0 < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
      (ToldConfig.ofTold m).sender).capCount)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (t₀ t : Time)
    (hI : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      j < (ToldConfig.ofTold m).capBlock
        * roundBlocks m w la c u adaptTime s (senderRound m w la c u adaptTime s + 1))
    (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {N : Fin R → ℕ}
    (hN : ∀ r, outIndexBefore hw hd r (t₀ + t) + 2 ≤ N r)
    (hM : ∀ r, ∀ k < N r, n r k + 1 ≤ s)
    (hK : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t ∧ x ≤ (j : ℝ)) → k < N r)
    {amin F cmax : ℝ} (hamin0 : 0 ≤ amin)
    (hamin : ∀ z, amin ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z)
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (hF : ∀ t ≤ senderRound m w la c u adaptTime s + 1,
      (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime s) s
        (senderRound m w la c u adaptTime s + 1)).inFlight t ≤ F)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities)) :
    w.alignedAccruedCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
      ≤ ENNReal.ofReal (C * (2 * fixedCost (ToldConfig.ofTold m)
            (paramsOfTold m la c u adaptTime) w la s
            (roundBlocks m w la c u adaptTime s (senderRound m w la c u adaptTime s + 1)) y
          + ((roundBlocks m w la c u adaptTime s 1 : ℝ) - roundBlocks m w la c u adaptTime s 0)
            * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
              (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                (roundEnds m w la c u adaptTime s) 0)
          + cmax * (senderRound m w la c u adaptTime s
              * (adaptTime / (ToldConfig.ofTold m).blockDur)
            + ∑ e ∈ Finset.range (senderRound m w la c u adaptTime s),
              (timerBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                (roundEnds m w la c u adaptTime s (e + 1)) : ℝ))
          + (((R + 1) * gridSteps : ℕ) + 1) * F
          - roundBlocks m w la c u adaptTime s (senderRound m w la c u adaptTime s + 1) * amin)
        + max 0 (sessionFrameRest m w la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀
            (roundEnds m w la c u adaptTime s) (senderRound m w la c u adaptTime s + 1) B n X N)
        + max 0 (sessionOutputRest m w la c u adaptTime Δ E ρ χ Λ σ B n X N s fun r =>
            windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
              (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)))) := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hC : 0 ≤ C := le_trans (by
    have := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)
    positivity) hCα
  have hgrow := roundEnd_growth_sum_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
    w la hT hbd s (holdCost_nonneg m la c u adaptTime) hcmax
  simp only [show (paramsOfTold m la c u adaptTime).adaptTime = adaptTime from rfl] at hgrow
  refine (run_cost_le_fixedCost (E := E) hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr
    hmild hpass (roundEnd_mono _ _ w la s)
    (fun e he => (roundEnd_spec _ _ w la (Nat.lt_of_succ_lt_succ he)).2)
    (fun e _ => roundEnd_epochId_le _ _ w la s e) (roundEnd_capCount_pos _ _ w la hpos) htl hθ
    hε hδ0 σ σ₀ hX hΛ t₀ t hI hδ htgt hN hM hK
    (fun r x hx => Nat.lt_succ_of_le (netList_round_le _ _ w la r s x hx))
    (fun e _ r => stepKnown_le_length _ _ w la hmax (fun e => roundEnd_le _ _ w la s e) e r)
    hamin0 hamin hF y hCα hCβ).trans (ENNReal.ofReal_le_ofReal ?_)
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hC) le_rfl) le_rfl
  linarith

/-- **The cost of a session directly in terms of `heldAndLate`**
(`run_cost_le_heldAndLate_of_step`): same bound as `run_cost_le_fixedCost_of_step`, stopping right before the adversarial `FollowLeader`
`2×` bound so callers may substitute tighter stochastic bounds on `heldAndLate`. -/
theorem run_cost_le_heldAndLate_of_step (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
      (paramsOfTold m la c u adaptTime)).eventTime w la s) {s : ℕ}
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (t₀ t : Time)
    (hI : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      j < (ToldConfig.ofTold m).capBlock
        * roundBlocks m w la c u adaptTime s (senderRound m w la c u adaptTime s + 1))
    (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {N : Fin R → ℕ}
    (hN : ∀ r, outIndexBefore hw hd r (t₀ + t) + 2 ≤ N r)
    (hM : ∀ r, ∀ k < N r, n r k + 1 ≤ s)
    (hK : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t ∧ x ≤ (j : ℝ)) → k < N r)
    {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities)) :
    w.alignedAccruedCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
      ≤ ENNReal.ofReal (C * heldAndLate (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
            w la (roundEnds m w la c u adaptTime s) s (senderRound m w la c u adaptTime s + 1)
        + max 0 (sessionFrameRest m w la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀
            (roundEnds m w la c u adaptTime s) (senderRound m w la c u adaptTime s + 1) B n X N)
        + max 0 (sessionOutputRest m w la c u adaptTime Δ E ρ χ Λ σ B n X N s fun r =>
            windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
              (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)))) := by
  have hlate := lateWeight_nonneg m la c u adaptTime
  have hkm := roundEnd_mono (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
  have hk : ∀ e, e + 1 < senderRound m w la c u adaptTime s + 1 →
      (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime s e) (ToldConfig.ofTold m).sender).epochId = e
      ∧ (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime s e + 1) (ToldConfig.ofTold m).sender).epochId = e + 1 :=
    fun e he => (roundEnd_spec _ _ w la (Nat.lt_of_succ_lt_succ he)).2
  have hend : ∀ e, e < senderRound m w la c u adaptTime s + 1 →
      (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime s e) (ToldConfig.ofTold m).sender).epochId ≤ e :=
    fun e _ => roundEnd_epochId_le _ _ w la s e
  have hround : ∀ r, ∀ x ∈ netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      s r, x.round < senderRound m w la c u adaptTime s + 1 :=
    fun r x hx => Nat.lt_succ_of_le (netList_round_le _ _ w la r s x hx)
  have hFr := run_frames_le_counts (E := E) hR hw hd hreq hu1 hg hh hδu hΔ hρ0 hρ hρr hmild
    hpass hkm hk hend htl hθ hε hδ0 σ σ₀ hX hΛ t₀ t hI hδ htgt hK
  have hOut := run_output_le_counts hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr hmild
    htl hX hΛ t₀ t hN hM
  have hEq := heldAndLate_eq_of_round_lt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
    w la (roundEnds m w la c u adaptTime s) hround
  rw [alignedAccruedCost_eq]
  refine (add_le_add hFr hOut).trans (ofReal_add_ofReal_le_of_parts
    (α := δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹)
    (β := (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ)
    (HC := ∑ e ∈ Finset.range (senderRound m w la c u adaptTime s + 1),
      (((roundBlocks m w la c u adaptTime s (e + 1) : ℕ) : ℝ)
        - roundBlocks m w la c u adaptTime s e)
      * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
        (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (roundEnds m w la c u adaptTime s) e))
    (LT := ∑ r : Fin R, (lateOwnCount m w la c u adaptTime s r : ℝ))
    (le_of_eq ?_) (le_of_eq ?_) ?_ ?_ ?_ hCα hCβ hlate ?_)
  · unfold sessionFrameRest; ring
  · unfold sessionOutputRest
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [speakerOutputBound_late (Late := (lateOwnCount m w la c u adaptTime s r : ℝ))]
    ring
  · exact Finset.sum_nonneg fun e _ => mul_nonneg
      (sub_nonneg.2 (Nat.cast_le.2 (stepBlocks_mono _ _ w la hkm (Nat.le_succ e))))
      (holdCost_nonneg m la c u adaptTime _)
  · exact Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  · have := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R); positivity
  · unfold lateOwnCount; linarith

end Session

end Unisono.Solutions.Adaptive
