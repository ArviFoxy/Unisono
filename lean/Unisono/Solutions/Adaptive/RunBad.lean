/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunSetup

/-!
# The bad samples of a run, counted by their causes

`Unisono.Solutions.Adaptive.RunOutput` bounds the output cost of a run of the adaptive algorithm
by the number of its bad samples (`runBad`): those that are muted, after which the potential of
the regulator is at least its fall per sample, or whose target is far from the reference
position. This file counts them by causes, in every world with devices.

* `card_filter_pred_le`: the indices `k < N` with a property of `k - 1` number at most one more
  than those with the property.
* `run_card_bad_le`: among the first `N` samples of a speaker, the bad ones number at most those
  muted for a cause other than a late record (`MutedOther`), plus one, plus those at which the
  latency `z` changed recently, plus twice those after which the potential is at least its fall,
  plus twice those with a far target, plus those with a reference position before `E`, plus a
  fixed number for each record that is late at its own level.

* `card_levelDebt_le`, `run_card_outside_le'`: the samples at which the latency changed recently,
  and those outside the barrier, are counted by the total change of `z`, the number of its
  changes and the charges of the samples.

What this file does not show: how often each cause occurs.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-- The indices `k < N` with a property of `k - 1` number at most one more than those with the
property. -/
theorem card_filter_pred_le (p : ℕ → Prop) [DecidablePred p] [DecidablePred fun k => p (k - 1)]
    (N : ℕ) :
    ((Finset.range N).filter fun k => p (k - 1)).card ≤ ((Finset.range N).filter p).card + 1 := by
  classical
  have hsub : ((Finset.range N).filter fun k => p (k - 1))
      ⊆ insert 0 (((Finset.range N).filter p).image Nat.succ) := fun k hk => by
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k - 1, ?_, by omega⟩)
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hk.2⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1))

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

open Classical in
/-- **The bad samples of a run, counted by their causes** (`run_card_bad_le`). Let `X k` be the
position whose latency at output sample `k` of speaker `r` is `z k`. Among the first `N` samples,
whose requests are handled before step `M`, the bad ones for the threshold `runFall` number at
most: those muted for another cause (`MutedOther`); one; those at which `z` changed recently
(`levelDebt`); twice those after which the potential is at least `runFall`, plus one; twice
those whose target is farther than `E` from `X k`; those with `X k < E`; and
`⌊(capBlock - 1 + 2 lookahead + 2 (ρ + runFall + 1 + u)) / calmAdvance⌋ + 1` for each record
made before step `M` that is late at its own level. -/
theorem run_card_bad_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ E ρ χ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ} {N M : ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n)
    (hM : ∀ k < N, n k + 1 ≤ M) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hh : 0 < optGainE c m.rate) (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ)
    (hEρ : E ≤ ρ) {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) :
    ((Finset.range N).filter fun k =>
        runBad m w la c u adaptTime r B n Δ E ρ X (runFall m c u Δ) k).card
      ≤ ((Finset.range N).filter fun k =>
          MutedOther m w la c u adaptTime r (B k) (n k) k M).card
        + 1
        + ((Finset.range N).filter fun k => debtDrain m χ ≤ levelDebt m χ z k).card
        + (2 * ((Finset.range N).filter fun k =>
            runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card + 1)
        + 2 * ((Finset.range N).filter fun k =>
            E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
              (n k) (B k) k - X k|).card
        + ((Finset.range N).filter fun k => X k < E).card
        + (⌊((((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ)
            + 2 * (ρ + runFall m c u Δ + 1 + u)) / calmAdvance m χ⌋₊ + 1)
          * ((netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la M r).filter
              fun x => blockLateAt x.level
                (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length := by
  have hmuted := run_card_muted_le hw hd la c adaptTime hreq hM hκ hχ0 hχ1 hh hδu hΔ hEρ hX (N := N)
  -- the three ways of being bad
  have sub1 : ((Finset.range N).filter fun k =>
        runBad m w la c u adaptTime r B n Δ E ρ X (runFall m c u Δ) k)
      ⊆ ((Finset.range N).filter fun k =>
          (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none)
        ∪ (((Finset.range N).filter fun k =>
            runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k)
          ∪ ((Finset.range N).filter fun k =>
            E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
              (n k) (B k) k - X k|)) := fun k hk => by
    rw [Finset.mem_filter] at hk
    obtain ⟨hkN, hbad⟩ := hk
    unfold runBad at hbad
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  -- the causes of a muted sample
  have sub2 : ((Finset.range N).filter fun k =>
        MutedOther m w la c u adaptTime r (B k) (n k) k M
          ∨ runFar m w la c u adaptTime r B n Δ E ρ χ X z k)
      ⊆ ((Finset.range N).filter fun k => MutedOther m w la c u adaptTime r (B k) (n k) k M)
        ∪ (((Finset.range N).filter fun k => k = 0)
          ∪ (((Finset.range N).filter fun k => debtDrain m χ ≤ levelDebt m χ z k)
            ∪ (((Finset.range N).filter fun k =>
                runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X (k - 1))
              ∪ (((Finset.range N).filter fun k =>
                  E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
                    w la r (n k) (B k) k - X k|)
                ∪ ((Finset.range N).filter fun k => X k < E))))) := fun k hk => by
    rw [Finset.mem_filter] at hk
    obtain ⟨hkN, hcause⟩ := hk
    unfold runFar at hcause
    simp only [Finset.mem_union, Finset.mem_filter]
    unfold runFall
    tauto
  have c1 := (Finset.card_le_card sub1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have c2 := (Finset.card_le_card sub2).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _)) _))
  have c3 := card_filter_pred_le
    (fun k => runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k) N
  have c4 : ((Finset.range N).filter fun k => k = 0).card ≤ 1 := by
    refine (Finset.card_le_card (t := {0}) fun k hk => ?_).trans (Finset.card_singleton 0).le
    rw [Finset.mem_filter] at hk
    exact Finset.mem_singleton.2 hk.2
  unfold runFall at *
  omega

open Classical in
omit [DecidableEq H] in
/-- **The samples at which the latency changed recently, counted** (`card_levelDebt_le`): among
the first `N` samples, `debtDrain` times their number is at most `rate e^κ` times the total
change of `z` over the first `N + 1` samples, plus `debtDrain` for each change. -/
theorem card_levelDebt_le (m : Told H R) (hκ : Real.exp (2 * m.clockTolerance) < 2) {χ : ℝ}
    (hχ0 : 0 < χ) (z : ℕ → ℝ) (N : ℕ) :
    debtDrain m χ
        * (((Finset.range N).filter fun k => debtDrain m χ ≤ levelDebt m χ z k).card : ℝ)
      ≤ m.rate * Real.exp m.clockTolerance * ∑ k ∈ Finset.range N, |z (k + 1) - z k|
        + debtDrain m χ * (((Finset.range N).filter fun k => z (k + 1) ≠ z k).card : ℝ) := by
  have h := lindley_card_le (c := debtDrain m χ) (levelJump_nonneg m hκ hχ0 z) N
  refine h.trans (le_of_eq ?_)
  have hcard : (((Finset.range N).filter fun k => z (k + 1) ≠ z k).card : ℝ)
      = ∑ k ∈ Finset.range N, if z (k + 1) = z k then (0 : ℝ) else 1 := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hz : z (k + 1) = z k <;> simp [hz]
  rw [hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold levelJump
  simp only [Nat.add_sub_cancel]
  by_cases hz : z (k + 1) = z k <;> simp [hz]

open Classical in
/-- **The samples outside the barrier, counted by the changes and the charges**
(`run_card_outside_le'`): `runFall` times the number of the first `N` samples after which the
potential is at least `runFall` is at most the potential after the first sample, plus `rate e^κ`
times the total change of `z`, plus the charges of the samples. -/
theorem run_card_outside_le' (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ E ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n)
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u) (hΔ : 0 < Δ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) (N : ℕ) :
    runFall m c u Δ * (((Finset.range N).filter fun k =>
        runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card : ℝ)
      ≤ runPotential m w la c u adaptTime r B n Δ ρ X 0
        + m.rate * Real.exp m.clockTolerance * ∑ k ∈ Finset.range N, |z (k + 2) - z (k + 1)|
        + ∑ k ∈ Finset.range N, runCharge m w la c u adaptTime r B n Δ E ρ X (k + 1) := by
  have h := run_card_outside_le hw hd la c adaptTime hreq hg hh hδu hΔ hρ hρr hmild hX N
  have h0 := runPotential_nonneg m w la c u adaptTime r B n Δ ρ X N
  unfold runFall at *
  linarith

end Unisono.Solutions.Adaptive
