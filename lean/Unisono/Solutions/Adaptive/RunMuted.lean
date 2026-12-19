/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunTracking
public import Unisono.Solutions.Adaptive.MutedSamples

/-!
# The muted samples of a run, counted by its late records

`card_muted_le` of `Unisono.Solutions.Adaptive.MutedSamples` counts the samples that a speaker does
not play by the records that are late at their own level, given reference positions near the
candidates of the samples. This file supplies the reference positions for a run of the adaptive
algorithm: the positions `X k` whose latency at output sample `k` is a given `z k`, for example the
level in force at the sample.

A sample is set aside as far (`runFar`) when one of these holds: it is the first sample; `z` changed
recently (`levelDebt`); the playback was outside the barrier of the regulator after the sample
before (`runPotential`); the target of the sample is farther than `E` from `X k`; or `X k < E`, at
the start of the stream.

* `levelDebt`: Lindley's recursion on the changes of `z`. It falls by half a sample of position
  per output sample, so the positions `X` of two samples at which it is small are at least half a
  sample per output sample apart (`refPos_sub_ge`).
* `run_card_muted_le`: the samples of a run that are not played number at most those with another
  cause or far, plus a fixed number for each record that is late at its own level.

What this file does not show: how many samples are far.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- **The part of the advance of a position that the changes of the latency may use up**
(`debtDrain`): the fraction `χ` of `2 - e^(2 κ)`, which a position advances by per output sample
at least while the latency does not change. -/
def debtDrain (m : Told H R) (χ : ℝ) : ℝ := χ * (2 - Real.exp (2 * m.clockTolerance))

/-- **What a position advances by per output sample at least, when the latency has not changed
recently** (`calmAdvance`): the other fraction, `(1 - χ) (2 - e^(2 κ))`. -/
def calmAdvance (m : Told H R) (χ : ℝ) : ℝ := (1 - χ) * (2 - Real.exp (2 * m.clockTolerance))

omit [DecidableEq H] in
/-- `debtDrain` is positive for a positive fraction. -/
theorem debtDrain_pos (m : Told H R) (hκ : Real.exp (2 * m.clockTolerance) < 2) {χ : ℝ}
    (hχ0 : 0 < χ) : 0 < debtDrain m χ :=
  mul_pos hχ0 (by linarith)

omit [DecidableEq H] in
/-- `calmAdvance` is positive for a fraction below one. -/
theorem calmAdvance_pos (m : Told H R) (hκ : Real.exp (2 * m.clockTolerance) < 2) {χ : ℝ}
    (hχ1 : χ < 1) : 0 < calmAdvance m χ :=
  mul_pos (by linarith) (by linarith)

open Classical in
/-- What a change of the latency `z` at output sample `k` adds to `levelDebt`: the positions that
it moves the reference by, `rate e^κ |z k - z (k - 1)|`, and `debtDrain` once. -/
def levelJump (m : Told H R) (χ : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  m.rate * Real.exp m.clockTolerance * |z k - z (k - 1)|
    + if z k = z (k - 1) then 0 else debtDrain m χ

/-- **How recently the latency `z` changed** (`levelDebt`): Lindley's recursion that falls by
`debtDrain` per output sample and rises by `levelJump` at a change of `z`. -/
def levelDebt (m : Told H R) (χ : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  lindley (debtDrain m χ) (levelJump m χ z)

omit [DecidableEq H] in
/-- A change adds nothing negative. -/
theorem levelJump_nonneg (m : Told H R) (hκ : Real.exp (2 * m.clockTolerance) < 2) {χ : ℝ}
    (hχ0 : 0 < χ) (z : ℕ → ℝ) (k : ℕ) : 0 ≤ levelJump m χ z k := by
  unfold levelJump
  have h1 : 0 ≤ m.rate * Real.exp m.clockTolerance * |z k - z (k - 1)| :=
    mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) (abs_nonneg _)
  split_ifs
  · linarith
  · linarith [debtDrain_pos m hκ hχ0]

omit [DecidableEq H] in
/-- The positions `X` advance by one per output sample, up to the clock tolerance and the changes
of `z`. -/
private theorem refPos_advance (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R}
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    (2 - Real.exp (2 * m.clockTolerance)) * ((k₂ - k₁ : ℕ) : ℝ)
        - ∑ j ∈ Finset.Ico k₁ k₂, m.rate * Real.exp m.clockTolerance * |z (j + 1) - z j|
      ≤ X k₂ - X k₁ := by
  induction k₂, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, show k + 1 - k₁ = (k - k₁) + 1 by omega]
    have hstep := abs_captured_step_le_of_drift hw hd (le_refl |z (k + 1) - z k|) (hX k)
      (hX (k + 1))
    unfold targetDrift at hstep
    obtain ⟨h1, -⟩ := abs_le.1 hstep
    push_cast
    linarith

omit [DecidableEq H] in
/-- **The positions of two samples at which the debt is small are apart** (`refPos_sub_ge`):
by at least `calmAdvance` per output sample between them. -/
theorem refPos_sub_ge (hw : Devices m f d w) (hd : d.Regular f)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) {χ : ℝ} (hχ0 : 0 < χ) {r : Fin R}
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h₂ : levelDebt m χ z k₂ < debtDrain m χ) :
    calmAdvance m χ * ((k₂ - k₁ : ℕ) : ℝ) ≤ X k₂ - X k₁ := by
  classical
  have hα : 0 < debtDrain m χ := debtDrain_pos m hκ hχ0
  have hadv := refPos_advance hw hd hX hk
  have hL := lindley_ge (debtDrain m χ) (levelJump m χ z) hk
  have hL0 := lindley_nonneg (c := debtDrain m χ) (levelJump_nonneg m hκ hχ0 z) k₁
  have hcast : (0 : ℝ) ≤ ((k₂ - k₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsum : ∑ j ∈ Finset.Ico k₁ k₂, levelJump m χ z (j + 1)
      = ∑ j ∈ Finset.Ico k₁ k₂, m.rate * Real.exp m.clockTolerance * |z (j + 1) - z j|
        + ∑ j ∈ Finset.Ico k₁ k₂, (if z (j + 1) = z j then 0 else debtDrain m χ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold levelJump
    rw [Nat.add_sub_cancel]
  change levelDebt m χ z k₁ + _ - _ ≤ levelDebt m χ z k₂ at hL
  change 0 ≤ levelDebt m χ z k₁ at hL0
  rw [hsum] at hL
  have hsplit : calmAdvance m χ * ((k₂ - k₁ : ℕ) : ℝ)
      = (2 - Real.exp (2 * m.clockTolerance)) * ((k₂ - k₁ : ℕ) : ℝ)
        - debtDrain m χ * ((k₂ - k₁ : ℕ) : ℝ) := by
    unfold calmAdvance debtDrain
    ring
  have hdn : 0 ≤ debtDrain m χ * ((k₂ - k₁ : ℕ) : ℝ) := mul_nonneg hα.le hcast
  rw [hsplit]
  by_cases hall : ∀ j ∈ Finset.Ico k₁ k₂, z (j + 1) = z j
  · have h0 : ∑ j ∈ Finset.Ico k₁ k₂, m.rate * Real.exp m.clockTolerance * |z (j + 1) - z j|
        = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hall j hj, sub_self, abs_zero, mul_zero]
    rw [h0] at hadv
    linarith
  · push Not at hall
    obtain ⟨j₀, hj₀, hne⟩ := hall
    have h1 : debtDrain m χ
        ≤ ∑ j ∈ Finset.Ico k₁ k₂, (if z (j + 1) = z j then 0 else debtDrain m χ) := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j =>
        if z (j + 1) = z j then 0 else debtDrain m χ) (fun j _ => ?_) hj₀)
      · rw [ite_eq_right hne]
      · split_ifs
        · exact le_rfl
        · exact hα.le
    linarith

/-- **A sample that is set aside** (`runFar`), against the positions `X` of the latencies `z`: the
first sample; one at which `z` changed recently; one before which the playback was outside the
barrier of the regulator; one whose target is farther than `E` from `X k`; or one with `X k < E`. -/
def runFar (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) (r : Fin R)
    (B n : ℕ → ℕ) (Δ E ρ χ : ℝ) (X z : ℕ → ℝ) (k : ℕ) : Prop :=
  k = 0 ∨ debtDrain m χ ≤ levelDebt m χ z k
    ∨ min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1))
      ≤ runPotential m w la c u adaptTime r B n Δ ρ X (k - 1)
    ∨ E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k - X k|
    ∨ X k < E

open Classical in
/-- **The muted samples of a run, counted** (`run_card_muted_le`). Let `X k` be the position whose
latency at output sample `k` of speaker `r` is `z k`. Among the first `N` samples, whose requests
are handled before step `M`, those that are not played number at most those with another cause
(`MutedOther`) or set aside (`runFar`), plus
`⌊(capBlock - 1 + 2 lookahead + 2 (ρ + min (h Δ / 2) (u - δ) + 1 + u)) / calmAdvance⌋ + 1` for
each record made before step `M` that is late at its own level. -/
theorem run_card_muted_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ E ρ χ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ} {N M : ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
        = some (.asked r (B k)))
    (hM : ∀ k < N, n k + 1 ≤ M) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hh : 0 < optGainE c m.rate) (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ)
    (hEρ : E ≤ ρ) {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) :
    ((Finset.range N).filter fun k =>
        (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none).card
      ≤ ((Finset.range N).filter fun k => MutedOther m w la c u adaptTime r (B k) (n k) k M
          ∨ runFar m w la c u adaptTime r B n Δ E ρ χ X z k).card
        + (⌊((((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ)
            + 2 * (ρ + min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1))
              + 1 + u)) / calmAdvance m χ⌋₊ + 1)
          * ((netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la M r).filter
              fun x => blockLateAt x.level
                (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length := by
  have hα : 0 < calmAdvance m χ := calmAdvance_pos m hκ hχ1
  have hδ : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have hu : 0 ≤ u := by linarith
  have hc' : 0 < min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1)) :=
    lt_min (by positivity) (by linarith)
  have hrun := algorithm_gapRun m w la c u adaptTime r hreq
  obtain ⟨hg1, hg2, hg3⟩ := paramsOfTold_gains m la c u adaptTime
  refine card_muted_le hw la c u adaptTime (Finset.range N) B n
    (fun k hk => ⟨(hreq k).1, (hreq k).2.1, (hreq k).2.2, hM k (Finset.mem_range.1 hk)⟩)
    (runFar m w la c u adaptTime r B n Δ E ρ χ X z) X hα (fun k _ hfar => ?_)
    (fun k₁ _ k₂ _ hk _ hfar₂ => ?_)
  · -- the candidate of a sample that is not set aside is near its position
    unfold runFar at hfar
    push Not at hfar
    obtain ⟨hk0, -, hΨ, hgood, hE⟩ := hfar
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hcand := stepAskedCand_eq_gapCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
      w la r (n (j + 1)) (B (j + 1)) (j + 1)
    rw [stepAskedPre_succ _ _ w la (hreq j).1 (hreq j).2.1 (hreq j).2.2 (hreq (j + 1)).1
      (hreq (j + 1)).2.1 (hreq (j + 1)).2.2, hg1, hg2, hg3] at hcand
    rw [hcand]
    exact hrun.abs_cand_sub_lt hu hh hΔ X hc' hEρ hΨ hgood hE
  · -- the positions of two samples that are not set aside are apart
    unfold runFar at hfar₂
    push Not at hfar₂
    exact refPos_sub_ge hw hd hκ hχ0 hX hk hfar₂.2.1

end Unisono.Solutions.Adaptive
