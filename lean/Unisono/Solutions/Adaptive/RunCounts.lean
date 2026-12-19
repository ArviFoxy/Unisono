/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunAge

/-!
# The bad samples of a speaker, counted by what causes them

A speaker aims at the latency of its level, less a shift `σ`, plus one sample (`runAim`). This
file bounds the number of its bad samples, the samples outside the barrier and the excess of the
potential by counts whose causes lie outside the playback:

* `mutedOtherCount`: the samples muted for a cause other than a late record or a far position;
* `farCount`: the samples whose target is farther than `E` from the position aimed at;
* `lowCount`: the samples whose position aimed at is below `E`;
* `lateOwnCount`: the records that are late at their own level;
* `refAgeTail`: the ages of the capture reference beyond `Λ`;
* the round of the host, which bounds how often the level changes.

Results:

* `sum_abs_runAim_change_le`: the total change of the latency aimed at is at most `maxLat` for
  each round.
* `run_outside_le_counts`: the samples after which the potential is at least `runFall`.
* `run_bad_le_counts`: the bad samples.
* `run_excess_le_counts`: the excess of the potential over `runFall`.

What this file does not show: how large these counts are.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-! ## The latency aimed at -/

/-- **The latency that speaker `r` aims at for output sample `k`** (`runAim`): its level, less
the shift `σ`, plus one sample. -/
def runAim (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (n : ℕ → ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  runLevel m w la c u adaptTime r n k - σ + 1 / m.rate

/-- The level at every output sample lies between `0` and `maxLat`. -/
theorem runLevel_mem (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (htl : 0 ≤ m.targetLatency) (r : Fin R) (n : ℕ → ℕ) (k : ℕ) :
    0 ≤ runLevel m w la c u adaptTime r n k
      ∧ runLevel m w la c u adaptTime r n k ≤ (paramsOfTold m la c u adaptTime).maxLat := by
  rw [runLevel_eq_roundLevels]
  exact told_roundLevels_mem m w la c u adaptTime htl _ r

/-- The latency aimed at is at most `maxLat + |σ| + 1 / rate` in size. -/
theorem abs_runAim_le (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (htl : 0 ≤ m.targetLatency) (r : Fin R) (n : ℕ → ℕ) (σ : ℝ) (k : ℕ) :
    |runAim m w la c u adaptTime r n σ k|
      ≤ (paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate := by
  obtain ⟨h0, h1⟩ := runLevel_mem m w la c u adaptTime htl r n k
  have hr : 0 < 1 / m.rate := one_div_pos.2 m.rate_pos
  unfold runAim
  rw [abs_le]
  constructor <;> linarith [neg_abs_le σ, le_abs_self σ]

/-- The latency aimed at changes when the level does. -/
theorem runAim_sub (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (n : ℕ → ℕ) (σ : ℝ) (k k' : ℕ) :
    runAim m w la c u adaptTime r n σ k' - runAim m w la c u adaptTime r n σ k
      = runLevel m w la c u adaptTime r n k' - runLevel m w la c u adaptTime r n k := by
  unfold runAim
  ring

open Classical in
/-- **The total change of the latency aimed at** (`sum_abs_runAim_change_le`): over the first `N`
output samples, at most `maxLat` for each round that the host has reached by sample `N`. -/
theorem sum_abs_runAim_change_le (hreq : RunRequests m w la c u adaptTime r B n)
    (htl : 0 ≤ m.targetLatency) (σ : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, |runAim m w la c u adaptTime r n σ (k + 1)
        - runAim m w la c u adaptTime r n σ k|
      ≤ (paramsOfTold m la c u adaptTime).maxLat * runRound m w la c u adaptTime r n N := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hpt : ∀ k ∈ Finset.range N, |runAim m w la c u adaptTime r n σ (k + 1)
        - runAim m w la c u adaptTime r n σ k|
      ≤ if runLevel m w la c u adaptTime r n (k + 1) ≠ runLevel m w la c u adaptTime r n k
        then (paramsOfTold m la c u adaptTime).maxLat else 0 := fun k _ => by
    rw [runAim_sub]
    obtain ⟨h0, h1⟩ := runLevel_mem m w la c u adaptTime htl r n k
    obtain ⟨h0', h1'⟩ := runLevel_mem m w la c u adaptTime htl r n (k + 1)
    split_ifs with hch
    · rw [abs_le]
      constructor <;> linarith
    · rw [not_not] at hch
      rw [hch, sub_self, abs_zero]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hmax
  exact_mod_cast le_trans (Nat.le_add_right _ _) (card_runLevel_change_le hreq N)

open Classical in
/-- The latency aimed at changes, among the first `N` output samples, at most as often as the
round of the host grows. -/
theorem card_runAim_change_le (hreq : RunRequests m w la c u adaptTime r B n) (σ : ℝ) (N : ℕ) :
    ((Finset.range N).filter fun k => runAim m w la c u adaptTime r n σ (k + 1)
        ≠ runAim m w la c u adaptTime r n σ k).card
      ≤ runRound m w la c u adaptTime r n N := by
  refine le_trans (Finset.card_le_card fun k hk => ?_)
    (le_trans (Nat.le_add_right _ _) (card_runLevel_change_le hreq N))
  rw [Finset.mem_filter] at hk ⊢
  refine ⟨hk.1, fun he => hk.2 ?_⟩
  have h := runAim_sub m w la c u adaptTime r n σ k (k + 1)
  rw [he, sub_self] at h
  linarith

/-! ## The counts -/

open Classical in
/-- The samples, among the first `N`, muted for a cause other than a late record or a far
position, seen before step `M`. -/
def mutedOtherCount (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (N M : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => MutedOther m w la c u adaptTime r (B k) (n k) k M).card

open Classical in
/-- The samples, among the first `N`, whose target is farther than `E` from the position `X k`. -/
def farCount (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (E : ℝ) (X : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k =>
    E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n k) (B k) k - X k|).card

open Classical in
/-- The samples, among the first `N`, whose position `X k` is below `E`. -/
def lowCount (X : ℕ → ℝ) (E : ℝ) (N : ℕ) : ℕ := ((Finset.range N).filter fun k => X k < E).card

/-- The records made for speaker `r` before step `M` that are late at their own level. -/
def lateOwnCount (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (M : ℕ) (r : Fin R) : ℕ :=
  ((netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la M r).filter
    fun x => blockLateAt x.level
      (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length

open Classical in
/-- The samples, among the first `N`, after which the potential is at least `runFall`. -/
def outsideCount (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ ρ : ℝ) (X : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k =>
    runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card

open Classical in
/-- The bad samples among the first `N`, for the threshold `runFall`. -/
def badCount (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ E ρ : ℝ) (X : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k =>
    runBad m w la c u adaptTime r B n Δ E ρ X (runFall m c u Δ) k).card

/-- The samples that one late record mutes at most. -/
def mutedPerLate (m : Told H R) (la : ℕ+) (c : Weights) (u Δ ρ χ : ℝ) : ℕ :=
  ⌊((((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ)
    + 2 * (ρ + runFall m c u Δ + 1 + u)) / calmAdvance m χ⌋₊ + 1

theorem farCount_mono (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (E : ℝ) (X : ℕ → ℝ) {N N' : ℕ} (h : N ≤ N') :
    farCount m w la c u adaptTime r B n E X N ≤ farCount m w la c u adaptTime r B n E X N' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-! ## The samples outside the barrier, the bad samples and the excess -/

section Bounds

variable {Δ E ρ χ Λ σ : ℝ} {X : ℕ → ℝ}

/-- **The samples outside the barrier, by the counts** (`run_outside_le_counts`): `runFall` times
the number of the first `N` samples after which the potential is at least `runFall` is at most
`rate e^κ maxLat` for each round reached, `rate e^κ Λ + potentialCap` for each sample with a far
target and once more, and `refAgeTail` beyond the age `Λ`. -/
theorem run_outside_le_counts (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hg : 0 ≤ optGain c m.rate)
    (hh : 0 < optGainE c m.rate) (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (htl : 0 ≤ m.targetLatency)
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (hΛ : 0 ≤ Λ) (N : ℕ) :
    runFall m c u Δ * (outsideCount m w la c u adaptTime r B n Δ ρ X N : ℝ)
      ≤ m.rate * Real.exp m.clockTolerance * ((paramsOfTold m la c u adaptTime).maxLat
          * runRound m w la c u adaptTime r n (N + 1))
        + ((farCount m w la c u adaptTime r B n E X (N + 1) : ℝ) + 1)
          * (m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate))
        + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ (N + 1) := by
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have h := run_card_outside_le_refAge hw hd hreq hg hh hδu hΔ hρ0 hρ hρr hmild hX
    (abs_runAim_le m w la c u adaptTime htl r n σ) hΛ N
  have hV : ∑ k ∈ Finset.range N, |runAim m w la c u adaptTime r n σ (k + 2)
        - runAim m w la c u adaptTime r n σ (k + 1)|
      ≤ (paramsOfTold m la c u adaptTime).maxLat * runRound m w la c u adaptTime r n (N + 1) := by
    refine le_trans ?_ (sum_abs_runAim_change_le hreq htl σ (N + 1))
    rw [Finset.sum_range_succ' _ N]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have h' := mul_le_mul_of_nonneg_left hV hrE
  unfold outsideCount farCount
  linarith

/-- **The bad samples, by the counts** (`run_bad_le_counts`): among the first `N` samples, whose
requests are handled before step `M`, the bad ones number at most those muted for another cause,
those with a low position, `mutedPerLate` for each record late at its own level, twice those with
a far target, two, twice those outside the barrier, and those at which the latency aimed at
changed recently; `debtDrain` times the latter is at most `rate e^κ maxLat + debtDrain` for
each round reached. -/
theorem run_bad_le_counts (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) {N M : ℕ} (hM : ∀ k < N, n k + 1 ≤ M)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hh : 0 < optGainE c m.rate)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hEρ : E ≤ ρ)
    (htl : 0 ≤ m.targetLatency)
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k) :
    ∃ D : ℕ, badCount m w la c u adaptTime r B n Δ E ρ X N
        ≤ mutedOtherCount m w la c u adaptTime r B n N M + lowCount X E N
          + mutedPerLate m la c u Δ ρ χ * lateOwnCount m w la c u adaptTime M r
          + 2 * farCount m w la c u adaptTime r B n E X N + 2
          + 2 * outsideCount m w la c u adaptTime r B n Δ ρ X N + D
      ∧ debtDrain m χ * (D : ℝ)
        ≤ (m.rate * Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).maxLat
          + debtDrain m χ) * runRound m w la c u adaptTime r n N := by
  classical
  refine ⟨((Finset.range N).filter fun k =>
    debtDrain m χ ≤ levelDebt m χ (runAim m w la c u adaptTime r n σ) k).card, ?_, ?_⟩
  · have h := run_card_bad_le hw hd la c adaptTime hreq hM hκ hχ0 hχ1 hh hδu hΔ hEρ hX
    unfold badCount mutedOtherCount lowCount lateOwnCount farCount outsideCount mutedPerLate
    omega
  · have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
      mul_nonneg m.rate_pos.le (Real.exp_pos _).le
    have hha : 0 ≤ debtDrain m χ := (debtDrain_pos m hκ hχ0).le
    have h := card_levelDebt_le m hκ hχ0 (runAim m w la c u adaptTime r n σ) N
    have h1 := mul_le_mul_of_nonneg_left (sum_abs_runAim_change_le hreq htl σ N) hrE
    have h2 : (((Finset.range N).filter fun k => runAim m w la c u adaptTime r n σ (k + 1)
          ≠ runAim m w la c u adaptTime r n σ k).card : ℝ)
        ≤ runRound m w la c u adaptTime r n N := by
      exact_mod_cast card_runAim_change_le hreq σ N
    have h3 := mul_le_mul_of_nonneg_left h2 hha
    linarith

/-- **The excess of the potential, by the counts** (`run_excess_le_counts`): over the first `N`
samples, the excess over `runFall` is at most `rate e^κ Λ + potentialCap` for each sample outside
the barrier, plus `refAgeTail` beyond the age `Λ`. -/
theorem run_excess_le_counts (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hfall : 0 ≤ runFall m c u Δ) (htl : 0 ≤ m.targetLatency)
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (hΛ : 0 ≤ Λ) (N : ℕ) :
    ∑ k ∈ Finset.range N, runExcess m w la c u adaptTime r B n Δ ρ X (runFall m c u Δ) k
      ≤ (outsideCount m w la c u adaptTime r B n Δ ρ X N : ℝ)
          * (m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate))
        + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ N :=
  run_sum_excess_le hw hd hreq hu hh hΔ hρ0 hfall hX
    (abs_runAim_le m w la c u adaptTime htl r n σ) hΛ N

end Bounds

end Unisono.Solutions.Adaptive
