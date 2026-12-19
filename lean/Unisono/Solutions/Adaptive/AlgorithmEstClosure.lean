/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmDeviceCalm
public import Unisono.Solutions.Adaptive.AlgorithmEpochErm
public import Unisono.Solutions.Adaptive.ClampedRegulator
public import Unisono.Solutions.Adaptive.UniversalMargin

/-!
# From accurate target positions to the cost of the adaptive algorithm

The steps from the target positions of the samples
(`Unisono.Solutions.Adaptive.AlgorithmDeviceCalm`) to bounds of the cost of
`Unisono.Solutions.Adaptive.Algorithm`, in every member of the streaming model. True time is cut
into cells of length `W`; `κ` is `m.clockTolerance`.

* **Section 1: the latency of a speaker.** A `PlayedSegment` is a stretch of samples that are played
  within an error of given latencies, with a bound of their roughness. A stretch with bounded
  target errors that starts inside the barrier of the clamped regulator is a `ClampedSegment`. It is
  a played segment from its first sample on (`ClampedSegment.playedSegment`): within
  `clampedLatErr` of its latency, and with the roughness of the sum of the squares of its pace
  changes, `clampedRough` per sample and `clampedEdge` once. A frame is played within `frameErr`,
  about `(u + 2 κ) / rate`, of the latency of the sample before it (`abs_frameLatency_sub_le`). A
  speaker that plays again after a gap plays at its target (`adaptiveCodedSolutionOfTold_resume_eq`),
  so at a good resume (`GoodResume`) the latency drops by at most what that of the segments does,
  plus their error twice (`drop_le_of_good_resume`).
* **Section 2: the output cost.** Samples that play continuously miss nothing. A resume misses the
  frames captured in its latency drop (`sum_missedAt_Ico_le_of_resumes`) and breaks the playback
  once (`sum_discontinuityAt_Ico_le_of_resumes`); the roughness is that of the samples in segments,
  that of the segments, and that of the other samples (`sum_roughnessCost_le_of_segments`); together
  `alignedOutputAccrued_le_of_resumes`. `PlayoutRun` lists the facts of a run on which its cost
  depends, and `PlayoutRun.bounds` gives its latencies, within `goodErr` plus an excess of the cell,
  and its output cost. Every played sample is within `badErr`, for the age of its reference frame
  (`sampleErr_le_badErr`).
* **Section 3: the cost of a session, cell by cell.** It is the sum over the cells of
  `cellFrameCost`, plus the output cost (`alignedAccruedCost_le_cells`). Latency errors add their
  cross term with the synchronization and the tracking cost of the levels (`quadWeights`) but none
  with the latency, which is linear (`lintegral_cellFrameCost_le`). The levels may depend on the
  asymmetry shift (`expected_coupledObj_shifted_le`).
* **Section 4: run packages.** `RunPackage` lists what is needed of the runs. It gives the restart
  cost (`adaptiveCodedSolutionOfTold_alignedRestartExpectedCost_le_of_runPackages`) and, with
  `LongRunWitness`, the long-run cost
  (`adaptiveCodedSolutionOfTold_expectedCost_le_of_runPackages`), hence the margins
  (`adaptiveCodedSolutionOfTold_codedOptimalWithin_of_runPackages`,
  `adaptiveCodedSolutionOfTold_multiplicative_of_runPackages`).

Nothing is asked of all samples or cells of a run alike. Pauses of links and hosts of any length
come up again and again, so no constant bounds the ages of all reference frames or the drops at all
resumes: the excess of a cell, the drops at the resumes that are not good (`PlayoutRun.extra`), the
roughness of the samples that are in no segment (`PlayoutRun.rough`) and the counts are those of the
run, and `RunPackage` asks for their means.

Where the parts of a package come from: `RunPackage.playout` from the delivery of the blocks and
from the segments; `RunPackage.excess_avg` from `streaming_cellEstimates_fail_le`, the probability
that blocks are missing and the tail of the ages of the reference frames, with `exists_rare_bound`
for the moments of an excess on a rare event. `Unisono.Solutions.Adaptive.RunPackageParts` gives
`RunPackage.cost` from the risk of the level choice and `LongRunWitness.converges` from a variance
bound.

What this file does not show:

* That the runs of the algorithm have the segments and the fields of `PlayoutRun`, `RunPackage` and
  `LongRunWitness`; they are hypotheses of the theorems of Section 4. The level choice changes the
  levels at multiples of a period of the sender's clock, which do not fall on the boundaries of the
  cells; a cell in which the levels change has an excess.
* That a segment starts inside the barrier: `InBarrier.of_resume` shows it for a resume, at which
  the algorithm plays the target of the sample and from then on tracks that of the next one; after a
  change of the level it takes `InBarrier.of_abs_le` and a small change, or a stretch in no segment.
* How large `targetErr` and `cellEstimatesFail` are. `Unisono.Solutions.Adaptive.RegimeEstCerts`
  evaluates them in the deployments of `Unisono.Solutions.Regimes`.
* A bound of the long-run cost by a function of the draw shifted in time, as in
  `expectedCost_le_of_stationary_epoch_erm`: the shift `Draw.shiftTime` moves the processes in time,
  but not the sequences that are numbered by messages and blocks (drops, jitters of messages and
  callbacks, report outliers), so the cost of a cell is not a function of the shifted draw.
  `LongRunWitness.converges` asks that the averages converge instead.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## Section 1: the latency of a speaker -/

section PlayedSegments

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **A played segment** (`PlayedSegment`). Speaker `r` plays each sample `k` of `k₀, …, k₀ + N + 1`
within `e` of the latency `y k`, and any `n` samples of `k₀, …, k₀ + N - 1` in a row have roughness
at most `ρ₁ n + ρ₀`. The clamped regulator gives such segments (`ClampedSegment.playedSegment`),
from its first sample on and whatever the errors of the targets are. So does the regulator in a
`TrackedSegment` of `Unisono.Solutions.Adaptive.UnclampedRegulator`, after a warm-up, with `ρ₀ = 0`.
-/
structure PlayedSegment (w : World H R) (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (y : ℕ → ℝ)
    (e ρ₁ ρ₀ : ℝ) (k₀ N : ℕ) : Prop where
  /-- The samples are played at their latencies. -/
  latency : ∀ k, k₀ ≤ k → k ≤ k₀ + N + 1 → ∀ x, plays r k = some x →
    |((w.speaker r).out k - w.captured x) - y k| ≤ e
  /-- The roughness of the samples. -/
  rough : ∀ a b, k₀ ≤ a → a ≤ b → b ≤ k₀ + N →
    ∑ k ∈ Finset.Ico a b, w.roughnessCost plays r k ≤ ENNReal.ofReal (ρ₁ * ((b : ℝ) - a) + ρ₀)

/-- **The roughness of a window from its segments** (`sum_roughnessCost_le_of_segments`). Let `seg`
give the first sample of the played segment that a sample is in, if it is in one. The samples of a
window have at most the roughness `ρ₁` for each sample in a segment, `ρ₀` for each segment that
meets the window, and that of the other samples. -/
theorem sum_roughnessCost_le_of_segments (w : World H R) (plays : Fin R → ℕ → Option ℝ) (r : Fin R)
    (seg : ℕ → Option ℕ) {e ρ₁ ρ₀ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₀ : 0 ≤ ρ₀)
    (hseg : ∀ k s, seg k = some s → s ≤ k ∧ (∀ i, s ≤ i → i ≤ k → seg i = some s)
      ∧ ∃ y N, PlayedSegment w plays r y e ρ₁ ρ₀ s N ∧ k < s + N)
    (a b : ℕ) {T S : ℕ} {Q : ℝ}
    (hT : ((Finset.Ico a b).filter fun k => (seg k).isSome = true).card ≤ T)
    (hS : (((Finset.Ico a b).filter fun k => (seg k).isSome = true).image seg).card ≤ S)
    (hQ0 : 0 ≤ Q) (hQ : ∑ k ∈ (Finset.Ico a b).filter (fun k => ¬ (seg k).isSome = true),
      w.roughnessCost plays r k ≤ ENNReal.ofReal Q) :
    ∑ k ∈ Finset.Ico a b, w.roughnessCost plays r k
      ≤ ENNReal.ofReal (ρ₁ * T + ρ₀ * S + Q) := by
  classical
  set J := (Finset.Ico a b).filter fun k => (seg k).isSome = true with hJ
  have hmaps : ∀ k ∈ J, seg k ∈ J.image seg := fun k hk => Finset.mem_image_of_mem seg hk
  -- one segment
  have hone : ∀ j ∈ J.image seg, ∑ k ∈ J.filter (fun k => seg k = j), w.roughnessCost plays r k
      ≤ ENNReal.ofReal (ρ₁ * ((J.filter fun k => seg k = j).card : ℝ) + ρ₀) := fun j hj => by
    obtain ⟨k', hk', hkj⟩ := Finset.mem_image.1 hj
    have hne : (J.filter fun k => seg k = j).Nonempty := ⟨k', Finset.mem_filter.2 ⟨hk', hkj⟩⟩
    set M := (J.filter fun k => seg k = j).max' hne with hM
    obtain ⟨hMJ, hMj⟩ := Finset.mem_filter.1 ((J.filter fun k => seg k = j).max'_mem hne)
    obtain ⟨hMI, hMs⟩ := Finset.mem_filter.1 hMJ
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hMs
    have hjs : j = some s := by rw [← hMj, hs]
    obtain ⟨h1, h2, y, N, hp, h3⟩ := hseg _ _ hs
    have h4 := Finset.mem_Ico.1 hMI
    have hfib : J.filter (fun k => seg k = j) = Finset.Ico (max a s) (M + 1) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico, max_le_iff]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩
        have h8 := (J.filter fun k => seg k = j).le_max' k
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 h5, h6⟩, h7⟩)
        exact ⟨⟨h5.1, (hseg k s (h7.trans hjs)).1⟩, by omega⟩
      · rintro ⟨⟨h5, h6⟩, h7⟩
        have h8 := h2 k h6 (by omega)
        exact ⟨⟨⟨h5, by omega⟩, by rw [h8]; rfl⟩, by rw [h8, hjs]⟩
    rw [hfib, Nat.card_Ico]
    refine (hp.rough _ _ (le_max_right a s) (by omega) (by omega)).trans_eq ?_
    rw [Nat.cast_sub (by omega)]
  have hsome : ∑ k ∈ J, w.roughnessCost plays r k ≤ ENNReal.ofReal (ρ₁ * T + ρ₀ * S) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum hone).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      add_nonneg (mul_nonneg hρ₁ (Nat.cast_nonneg _)) hρ₀, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_const,
      nsmul_eq_mul, mul_comm _ ρ₀]
    have h1 : (J.card : ℝ) ≤ T := by exact_mod_cast hT
    have h2 : ((J.image seg).card : ℝ) ≤ S := by exact_mod_cast hS
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left h1 hρ₁)
      (mul_le_mul_of_nonneg_left h2 hρ₀))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico a b) fun k => (seg k).isSome = true,
    ENNReal.ofReal_add (by positivity) hQ0]
  exact add_le_add hsome hQ

/-- The positions of a latency advance by about one per sample. -/
private theorem abs_captured_step_le (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {k : ℕ}
    {x x' z : ℝ} (hx : w.captured x = (w.speaker r).out k - z)
    (hx' : w.captured x' = (w.speaker r).out (k + 1) - z) :
    |x' - x - 1| ≤ Real.exp (2 * m.clockTolerance) - 1 := by
  obtain ⟨h1, h2⟩ := devices_out_succ_bounds hw hd r k
  have hrate := m.rate_pos
  have hp := Real.exp_pos (-m.clockTolerance)
  have hdiff : w.captured x' - w.captured x
      = (w.speaker r).out (k + 1) - (w.speaker r).out k := by
    rw [hx, hx']
    ring
  have hle : x ≤ x' := by
    by_contra hlt
    have h3 := (devices_captured_sub_bounds hw hd (not_le.1 hlt).le).1
    have h4 := mul_nonneg (sub_nonneg.2 (not_le.1 hlt).le) (div_pos hp hrate).le
    linarith [div_pos hp hrate]
  obtain ⟨h3, h4⟩ := devices_captured_sub_bounds hw hd hle
  rw [hdiff] at h3 h4
  have hup : x' - x ≤ Real.exp (2 * m.clockTolerance) := by
    have h5 := h3.trans h2
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hrate] at h5
    rwa [show 2 * m.clockTolerance = m.clockTolerance - -m.clockTolerance by ring, Real.exp_sub,
      le_div_iff₀ hp]
  have hlo : Real.exp (-(2 * m.clockTolerance)) ≤ x' - x := by
    have h5 := h1.trans h4
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hrate] at h5
    rwa [show -(2 * m.clockTolerance) = -m.clockTolerance - m.clockTolerance by ring, Real.exp_sub,
      div_le_iff₀ (Real.exp_pos m.clockTolerance)]
  rw [abs_le]
  constructor <;> linarith [Real.add_one_le_exp (2 * m.clockTolerance),
    Real.add_one_le_exp (-(2 * m.clockTolerance))]

variable [DecidableEq H]

/-- **A part of a clamped segment is one** (`ClampedSegment.sub`): the regulator is inside the
barrier at every sample of the segment. -/
theorem ClampedSegment.sub (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {r : Fin R} {z E Δ B : ℝ} {k₀ N : ℕ} (hE : 0 ≤ E) (hΔ : 0 < Δ)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u)
    (hB : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ B)
    (hseg : ClampedSegment m w la c u adaptTime r z E Δ B k₀ N) {i₀ N' : ℕ} (hN : i₀ + N' ≤ N) :
    ClampedSegment m w la c u adaptTime r z E Δ B (k₀ + i₀) N' := by
  classical
  obtain ⟨b_of, n_of, hstep, htarget, hstart⟩ := hseg.steps
  have hδ : 0 ≤ Real.exp (2 * m.clockTolerance) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by linarith [m.clockTolerance_nonneg])]
  choose x hx using fun i : ℕ => exists_captured_eq hw hd ((w.speaker r).out (k₀ + i + 1) - z)
  have hxstep : ∀ i, |x (i + 1) - x i - 1| ≤ Real.exp (2 * m.clockTolerance) - 1 := fun i =>
    abs_captured_step_le hw hd (hx i) (hx (i + 1))
  have huniq : ∀ i x', w.captured x' = (w.speaker r).out (k₀ + i + 1) - z → x' = x i :=
    fun i x' hx' => by
      have hc : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
      have heq : w.captured x' = w.captured (x i) := by rw [hx', hx i]
      rcases le_total x' (x i) with h | h
      · have h1 := (devices_captured_sub_bounds hw hd h).1
        nlinarith
      · have h1 := (devices_captured_sub_bounds hw hd h).1
        nlinarith
  set ξ : ℕ → ℝ := fun i => if i < N + 1 then
    stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) - x i else 0 with hξ
  have hξ_le : ∀ i, |ξ i| ≤ E := fun i => by
    by_cases hi : i < N + 1
    · simp only [hξ, ite_eq_left hi]
      exact htarget i hi (x i) (hx i)
    · simp only [hξ, ite_eq_right hi, abs_zero]
      exact hE
  have htgt : ∀ i < N + 1, stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
      w la r (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξ i := fun i hi => by
    simp only [hξ, ite_eq_left hi]
    ring
  have hmatch := adaptiveCodedSolutionOfTold_matches_lqrRun m la c u adaptTime w r k₀ (N + 1)
    b_of n_of x ξ _ hstep hseg.played rfl htgt i₀ (by omega)
  have hinv := (clamped_lqr_barrier_invariant c m.rate hδ hδu hΔ hB hxstep hξ_le
    (hstart (x 0) (hx 0)) i₀).1
  refine ⟨⟨fun i => b_of (i₀ + i), fun i => n_of (i₀ + i), fun i hi => ?_, fun i hi x' hx' => ?_,
    fun x' hx' => ?_⟩, fun i hi => ?_⟩
  · rw [Nat.add_assoc]
    exact hstep (i₀ + i) (by omega)
  · rw [Nat.add_assoc k₀ i₀ i] at hx' ⊢
    exact htarget (i₀ + i) (by omega) x' hx'
  · simp only [Nat.add_zero]
    rw [hmatch.1, huniq i₀ x' hx']
    exact hinv
  · rw [Nat.add_assoc]
    exact hseg.played (i₀ + i) (by omega)

/-- The roughness of a sample of a clamped segment, on average (`clampedMeanSq`). -/
def clampedRough (m : Told H R) (c : Weights) (u E : ℝ) : ℝ :=
  sampleRoughnessOfPaceChange m u (Real.sqrt (clampedMeanSq (optGain c m.rate) (optGainE c m.rate) u
    (Real.exp (2 * m.clockTolerance) - 1) E))

/-- What the two ends of a clamped segment add to its roughness (`clampedEdgeSq`). -/
def clampedEdge (m : Told H R) (c : Weights) (u E B : ℝ) : ℝ :=
  clampedRough m c u E + 2 * m.rate * Real.exp (5 * m.clockTolerance)
    * clampedEdgeSq (optGain c m.rate) (optGainE c m.rate) u B

omit [DecidableEq H] in
/-- The two parts of the roughness of a clamped segment are not negative. -/
theorem clampedRough_nonneg (m : Told H R) (c : Weights) {u E B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) :
    0 ≤ clampedRough m c u E ∧ 0 ≤ clampedEdge m c u E B := by
  have h1 : 0 ≤ clampedRough m c u E := by
    have := m.rate_pos.le
    unfold clampedRough sampleRoughnessOfPaceChange
    positivity
  have h2 := (optGainE_pos c m.rate).le
  have h3 := (optGain_pos c m.rate).le
  have h4 : 0 ≤ clampedEdgeSq (optGain c m.rate) (optGainE c m.rate) u B :=
    div_nonneg (by positivity) (by linarith [optGain_lt_one c m.rate])
  have h5 := m.rate_pos.le
  refine ⟨h1, add_nonneg h1 ?_⟩
  positivity

/-- **The latency error of a clamped segment** (`clampedLatErr`), for a position error of at most
`B`. The regulator's position at a sample tracks the target of the next one, so a sample is played
one sample period before its latency; this is the error around the latency minus `1 / rate`. -/
def clampedLatErr (m : Told H R) (B : ℝ) : ℝ :=
  (Real.exp m.clockTolerance * (B + 1) - 1) / m.rate

omit [DecidableEq H] in
/-- The latency error of a clamped segment is not negative, and at least that of a target within `E
≤ B` of its position, as a good resume needs it (`GoodResume`). -/
theorem clampedLatErr_nonneg (m : Told H R) {E B : ℝ} (hE : 0 ≤ E) (h : E ≤ B) :
    0 ≤ clampedLatErr m B ∧ Real.exp m.clockTolerance * E ≤ m.rate * clampedLatErr m B := by
  have h1 := Real.one_le_exp m.clockTolerance_nonneg
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos m.clockTolerance).le
  have h3 : Real.exp m.clockTolerance * E ≤ m.rate * clampedLatErr m B := by
    unfold clampedLatErr
    rw [mul_div_cancel₀ _ m.rate_pos.ne']
    linarith
  refine ⟨?_, h3⟩
  have h4 := mul_nonneg (Real.exp_pos m.clockTolerance).le hE
  exact (mul_nonneg_iff_of_pos_left m.rate_pos).1 (h4.trans h3)

/-- **A clamped segment is a played segment, from its first sample on**
(`ClampedSegment.playedSegment`), for target errors of at most `E`, whatever part of them is fast:
its latency is `z - 1 / rate`, with the error `clampedLatErr` of a position error of `B`. -/
theorem ClampedSegment.playedSegment (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+}
    {c : Weights} {u adaptTime : ℝ} {r : Fin R} {z E Δ B : ℝ} {k₀ N : ℕ} (hu1 : u < 1) (hE : 0 ≤ E)
    (hΔ : 0 < Δ) (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u)
    (hB : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ B)
    (hseg : ClampedSegment m w la c u adaptTime r z E Δ B k₀ N) :
    PlayedSegment w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r
      (fun _ => z - 1 / m.rate) (clampedLatErr m B) (clampedRough m c u E) (clampedEdge m c u E B)
      k₀ N := by
  refine ⟨fun k hk1 hk2 x hx => ?_, fun a b ha hab hb => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
    exact ((adaptiveCodedSolutionOfTold_clampedSegment_bounds hw hd hu1 hE hΔ hδu hB hseg).1 i
      (by omega) x hx).1
  · obtain ⟨i₀, rfl⟩ : ∃ i, a = k₀ + i := ⟨a - k₀, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, b = k₀ + i₀ + n := ⟨b - (k₀ + i₀), by omega⟩
    refine (adaptiveCodedSolutionOfTold_clampedSegment_bounds hw hd hu1 hE hΔ hδu hB
      (hseg.sub hw hd hE hΔ hδu hB (N' := n) (by omega))).2.2.trans_eq ?_
    congr 1
    unfold clampedEdge clampedRough
    push_cast
    ring

end PlayedSegments

section FramesAndResumes

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **The latency of a frame and that of the sample played before it** differ by at most `frameErr`,
about `(u + 2 κ) / rate` with `κ = m.clockTolerance` (`abs_frameLatency_sub_le`). -/
def frameErr (m : Told H R) (u : ℝ) : ℝ :=
  ((1 + u) * Real.exp m.clockTolerance - Real.exp (-m.clockTolerance)) / m.rate

/-- **The latency of a played frame** (`abs_frameLatency_sub_le`): it is played between two samples
of neighbouring positions, and its latency is within `frameErr` of that of the first one. -/
theorem abs_frameLatency_sub_le (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    {r : Fin R} {n : ℕ} {l : ℝ} (hl : w.latency plays r n = some l) :
    ∃ k x y, plays r k = some x ∧ plays r (k + 1) = some y ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y
      ∧ |l - ((w.speaker r).out k - w.captured x)| ≤ frameErr m u := by
  classical
  unfold World.latency World.playTime Spec.playTime at hl
  rw [Option.map_eq_some_iff] at hl
  obtain ⟨t_play, ht, rfl⟩ := hl
  split_ifs at ht with hex
  set k := Nat.find hex with hk_def
  obtain ⟨x, y, hx, hy, hxy, hxy2, hxn, hny⟩ := Nat.find_spec hex
  rw [← hk_def] at hx hy
  simp only [hx, hy, Option.some.injEq] at ht
  refine ⟨k, x, y, hx, hy, hxn, hny, ?_⟩
  have hyx : 0 < y - x := sub_pos.2 hxy
  set θ := ((n : ℝ) - x) / (y - x) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hxn) hyx.le
  have hθ1 : θ ≤ 1 := (div_le_one hyx).2 (by linarith)
  have hnx : (n : ℝ) - x = θ * (y - x) := (div_mul_cancel₀ _ hyx.ne').symm
  set A := Real.exp m.clockTolerance / m.rate with hA
  set B := Real.exp (-m.clockTolerance) / m.rate with hB
  have hB0 : 0 ≤ B := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hBA : B ≤ A := div_le_div_of_nonneg_right
    (Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])) m.rate_pos.le
  obtain ⟨ho1, ho2⟩ := devices_out_succ_bounds hw hd r k
  have hcap : w.captured (n : ℝ) = w.source.capture n := by simp [World.captured]
  obtain ⟨hc1, hc2⟩ := devices_captured_sub_bounds hw hd hxn
  rw [hcap, hnx] at hc1 hc2
  obtain ⟨hs1, hs2⟩ := abs_le.1 (hstep r k x y hx hy hxy hxy2)
  have hframe : frameErr m u = (1 + u) * A - B := by
    unfold frameErr
    rw [hA, hB]
    ring
  set D := (w.speaker r).out (k + 1) - (w.speaker r).out k with hD
  have e : t_play - w.source.capture n - ((w.speaker r).out k - w.captured x)
      = θ * D - (w.source.capture n - w.captured x) := by
    rw [← ht, hθ, hD]
    ring
  have h1 : θ * B ≤ θ * D := mul_le_mul_of_nonneg_left ho1 hθ0
  have h2 : θ * D ≤ θ * A := mul_le_mul_of_nonneg_left ho2 hθ0
  have hA0 : 0 ≤ A := hB0.trans hBA
  have h3 : θ * (y - x) * A ≤ θ * (1 + u) * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hθ0) hA0
  have h4 : θ * (1 - u) * B ≤ θ * (y - x) * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hθ0) hB0
  have h5 : u * B ≤ u * A := mul_le_mul_of_nonneg_left hBA hu0
  have h6 : 0 ≤ (1 + u) * A - B := by nlinarith [mul_nonneg hu0 hA0]
  have h7 : θ * ((1 + u) * A - B) ≤ (1 + u) * A - B := by
    have := mul_le_mul_of_nonneg_right hθ1 h6
    linarith
  have h8 : θ * (u * B) ≤ θ * (u * A) := mul_le_mul_of_nonneg_left h5 hθ0
  rw [e, hframe, abs_le]
  constructor <;> nlinarith

/-- **A good resume** (`GoodResume`). Speaker `r` plays sample `j` in a played segment, and plays
again at sample `k`. Either sample `k` is in a played segment too; or it plays at most at the larger
of the position of sample `j` and a target, which is at most `ξ` beyond the position with a latency
`l`, with `e^κ ξ` at most `rate e` (`adaptiveCodedSolutionOfTold_resume_eq` in
`Unisono.Solutions.Adaptive.PlayoutResume`). The latency of the segment is at most `ΔL` lower at
`k`. -/
def GoodResume (m : Told H R) (w : World H R) (plays : Fin R → ℕ → Option ℝ) (r : Fin R)
    (e ρ₁ ρ₀ ΔL : ℝ) (j k : ℕ) : Prop :=
  ∃ (y : ℕ → ℝ) (k₁ N₁ : ℕ), PlayedSegment w plays r y e ρ₁ ρ₀ k₁ N₁
    ∧ k₁ ≤ j ∧ j ≤ k₁ + N₁ + 1
    ∧ ((∃ (y' : ℕ → ℝ) (k₂ N₂ : ℕ), PlayedSegment w plays r y' e ρ₁ ρ₀ k₂ N₂
        ∧ k₂ ≤ k ∧ k ≤ k₂ + N₂ + 1 ∧ y j ≤ y' k + ΔL)
      ∨ ∃ l tgt ξ : ℝ, y j ≤ l + ΔL ∧ 0 ≤ ξ ∧ Real.exp m.clockTolerance * ξ ≤ m.rate * e
        ∧ (∀ x z, plays r j = some x → plays r k = some z → z ≤ max x tgt)
        ∧ ∀ x, w.captured x = (w.speaker r).out k - l → tgt ≤ x + ξ)

/-- **The latency drops by little at a good resume** (`drop_le_of_good_resume`): at most by what the
latency of the segment drops by, plus the error of a sample twice. -/
theorem drop_le_of_good_resume (hw : Devices m f d w) (hd : d.Regular f)
    {plays : Fin R → ℕ → Option ℝ} {r : Fin R} {e ρ₁ ρ₀ ΔL : ℝ} {j k : ℕ} {x z : ℝ} (he : 0 ≤ e)
    (hΔL : 0 ≤ ΔL) (hjk : j < k) (hx : plays r j = some x) (hz : plays r k = some z)
    (hres : GoodResume m w plays r e ρ₁ ρ₀ ΔL j k) :
    ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured z) ≤ ΔL + 2 * e := by
  obtain ⟨y, k₁, N₁, hseg, h1, h2, hk⟩ := hres
  have hj := abs_le.1 (hseg.latency j h1 h2 x hx)
  rcases hk with ⟨y', k₂, N₂, hseg', h3, h4, h5⟩ | ⟨l, tgt, ξ, h5, hξ, hξe, hmax, htgt⟩
  · have hk := abs_le.1 (hseg'.latency k h3 h4 z hz)
    linarith [hj.2, hk.1]
  · -- positions and their capture times have the same order
    have hmono : ∀ {p q : ℝ}, p ≤ q → w.captured p ≤ w.captured q := fun {p q} hpq => by
      have h6 := (devices_captured_sub_bounds hw hd hpq).1
      have h7 : 0 ≤ (q - p) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (sub_nonneg.2 hpq) (div_pos (Real.exp_pos _) m.rate_pos).le
      linarith
    rcases le_max_iff.1 (hmax x z hx hz) with hle | hle
    · -- it does not play beyond the last position
      have hout := ((w.speaker r).out_strictMono hjk).le
      linarith [hmono hle]
    · -- it does not play beyond the target
      obtain ⟨x', hx'⟩ := exists_captured_eq hw hd ((w.speaker r).out k - l)
      have hcap := (devices_captured_sub_bounds hw hd (show x' ≤ x' + ξ by linarith)).2
      have hz' := hmono (hle.trans (htgt x' hx'))
      have h6 : ξ * (Real.exp m.clockTolerance / m.rate) ≤ e := by
        rw [mul_div_assoc', div_le_iff₀ m.rate_pos]
        linarith
      rw [add_sub_cancel_left] at hcap
      linarith [hj.2]

end FramesAndResumes

/-! ## Section 2: the output cost of a run -/

section ResumeCost

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **A resume in a window** (`resumesIn`): the samples of `[a, b)` after the first that play the
source while the sample before does not. -/
def resumesIn (p : ℕ → Option ℝ) (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun k => a < k ∧ (p k).isSome = true ∧ p (k - 1) = none

/-- There are at most as many resumes in a window as samples that do not play the source. -/
theorem card_resumesIn_le (p : ℕ → Option ℝ) (a b : ℕ) :
    (resumesIn p a b).card ≤ ((Finset.Ico a b).filter fun k => p k = none).card := by
  refine Finset.card_le_card_of_injOn (fun k => k - 1) (fun k hk => ?_) fun k hk k' hk' he => ?_
  · obtain ⟨h1, h2, -, h4⟩ := Finset.mem_filter.1 hk
    have h3 := Finset.mem_Ico.1 h1
    have h5 : a ≤ k - 1 ∧ k - 1 < b := by omega
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 h5, h4⟩
  · have h1 := (Finset.mem_filter.1 hk).2.1
    have h2 := (Finset.mem_filter.1 hk').2.1
    dsimp only at he
    omega

/-- **What the latency drops by at a resume** (`latencyDrop`): the latency of the last sample that
is played before sample `k`, minus the latency of sample `k`. -/
def latencyDrop (w : World H R) (p : ℕ → Option ℝ) (r : Fin R) (k : ℕ) : ℝ :=
  match p (Nat.findGreatest (fun i => (p i).isSome = true) (k - 1)), p k with
  | some x, some z =>
    ((w.speaker r).out (Nat.findGreatest (fun i => (p i).isSome = true) (k - 1)) - w.captured x)
      - ((w.speaker r).out k - w.captured z)
  | _, _ => 0

/-- The latency drop at the first sample `k` played after sample `j`. -/
theorem latencyDrop_eq (w : World H R) {p : ℕ → Option ℝ} (r : Fin R) {j k : ℕ} {x z : ℝ}
    (hjk : j < k) (hx : p j = some x) (hz : p k = some z)
    (hnone : ∀ i, j < i → i < k → p i = none) :
    latencyDrop w p r k
      = ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured z) := by
  have hj : (p j).isSome = true := by simp [hx]
  have hfg : Nat.findGreatest (fun i => (p i).isSome = true) (k - 1) = j := by
    refine le_antisymm ?_ (Nat.le_findGreatest (by omega) hj)
    by_contra hgt
    have hle : Nat.findGreatest (fun i => (p i).isSome = true) (k - 1) ≤ k - 1 :=
      Nat.findGreatest_le (k - 1)
    have hspec : (p (Nat.findGreatest (fun i => (p i).isSome = true) (k - 1))).isSome = true :=
      Nat.findGreatest_spec (P := fun i => (p i).isSome = true) (show j ≤ k - 1 by omega) hj
    rw [hnone _ (not_le.1 hgt) (by omega)] at hspec
    simp at hspec
  unfold latencyDrop
  rw [hfg, hx, hz]

/-- The last sample of `[a, k)` that plays the source, if there is one. -/
private theorem exists_last_played (p : ℕ → Option ℝ) {a k : ℕ}
    (h : ∃ i ∈ Finset.Ico a k, (p i).isSome = true) :
    ∃ j, a ≤ j ∧ j < k ∧ (p j).isSome = true ∧ ∀ i, j < i → i < k → p i = none := by
  classical
  set S := (Finset.Ico a k).filter fun i => (p i).isSome = true with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hp⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (S.max'_mem hne)
  have h3 := Finset.mem_Ico.1 h1
  refine ⟨S.max' hne, h3.1, h3.2, h2, fun i hi hik => ?_⟩
  by_contra hno
  have hsome : (p i).isSome = true := by
    cases hp : p i with
    | none => exact absurd hp hno
    | some x => rfl
  have h4 := S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hik⟩, hsome⟩)
  omega

/-- The missed samples at the first played sample of a window are those of `windowFirstMiss`. -/
private theorem windowFirstMiss_eq (p : ℕ → Option ℝ) {a b j : ℕ} (haj : a ≤ j) (hjb : j < b)
    (hj : (p j).isSome = true) (hno : ∀ i ∈ Finset.Ico a j, p i = none) :
    windowFirstMiss p a b = missedAt p j := by
  have hex : ∃ k ∈ Finset.Ico a b, (p k).isSome = true := ⟨j, Finset.mem_Ico.2 ⟨haj, hjb⟩, hj⟩
  unfold windowFirstMiss
  rw [dite_eq_left hex]
  congr 1
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨haj, hjb⟩, hj⟩))
    (Finset.le_min' _ _ _ fun k hk => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  by_contra hlt
  have h3 := hno k (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 h1).1, not_le.1 hlt⟩)
  rw [h3] at h2
  exact absurd h2 (by simp)

/-- **The missed samples of one gap** (`sum_missedAt_Ioc_le`): a resume at `k` after the last played
sample `j`, across which the latency drops by at most `Δ`, misses at most `e^(2 κ)` samples for
every sample of the gap, `e^(2 κ)` more, and the frames captured in `Δ`. -/
theorem sum_missedAt_Ioc_le (hw : Devices m f d w) (hd : d.Regular f) {p : ℕ → Option ℝ}
    {r : Fin R} {j k : ℕ} {x y Δ : ℝ} (hjk : j < k) (hx : p j = some x) (hy : p k = some y)
    (hnone : ∀ i, j < i → i < k → p i = none) (hxy : x ≤ y) (hΔ : 0 ≤ Δ)
    (hdrop : ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ Δ) :
    ∑ i ∈ Finset.Ioc j k, (missedAt p i : ℝ)
      ≤ Real.exp (2 * m.clockTolerance) * ((k - 1 - j : ℕ) : ℝ)
        + (Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δ) := by
  have hG : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hE : 1 ≤ Real.exp (2 * m.clockTolerance) :=
    Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
  have hpot := regular_resume_potential_le hw hd r hjk.le hxy
  have hmul := mul_le_mul_of_nonneg_left hdrop hG
  have hcast : ((k - j : ℕ) : ℝ) = ((k - 1 - j : ℕ) : ℝ) + 1 := by
    have : k - j = (k - 1 - j) + 1 := by omega
    rw [this]
    push_cast
    ring
  refine (sum_missedAt_gap_le p hjk hx hy hnone hxy).trans (max_le ?_ ?_)
  · rw [hcast]
    have h0 : (0 : ℝ) ≤ ((k - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hG hΔ]
  · rw [hcast] at hpot
    linarith

/-- What a sample adds to the bound of the missed samples of a window from `a`, beyond those of the
samples that do not play: at a resume, across which the latency drops by at most `Δ`. -/
private def resumeMiss (m : Told H R) (p : ℕ → Option ℝ) (a : ℕ) (Δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if a < k ∧ (p k).isSome = true ∧ p (k - 1) = none then
    Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δ k else 0

private theorem resumeMiss_nonneg (m : Told H R) (p : ℕ → Option ℝ) (a : ℕ) {Δ : ℕ → ℝ}
    (hΔ : ∀ k, 0 ≤ Δ k) (k : ℕ) : 0 ≤ resumeMiss m p a Δ k := by
  have h1 := mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos m.clockTolerance).le) (hΔ k)
  have h2 := Real.exp_pos (2 * m.clockTolerance)
  unfold resumeMiss
  split_ifs <;> linarith

/-- The missed samples from one played sample of a window to the next. -/
private theorem sum_missedAt_next_le (hw : Devices m f d w) (hd : d.Regular f) {p : ℕ → Option ℝ}
    {r : Fin R} {a i j : ℕ} {x y : ℝ} {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k) (hai : a ≤ i) (hij : i < j)
    (hx : p i = some x) (hy : p j = some y) (hgap : ∀ l, i < l → l < j → p l = none) (hxy : x ≤ y)
    (hcont : j = i + 1 → x < y ∧ y < x + 2)
    (hdrop : i + 1 < j →
      ((w.speaker r).out i - w.captured x) - ((w.speaker r).out j - w.captured y) ≤ Δ j) :
    ∑ l ∈ Finset.Ioc i j, (missedAt p l : ℝ)
      ≤ Real.exp (2 * m.clockTolerance) * ∑ l ∈ Finset.Ioc i j, (if p l = none then (1 : ℝ) else 0)
        + ∑ l ∈ Finset.Ioc i j, resumeMiss m p a Δ l := by
  have hρ0 := resumeMiss_nonneg m p a hΔ
  rcases (Nat.succ_le_of_lt hij).eq_or_lt with hnext | hgap'
  · -- the next sample
    have hj : j = i + 1 := hnext.symm
    subst hj
    obtain ⟨h2, h3⟩ := hcont rfl
    have hone : Finset.Ioc i (i + 1) = {i + 1} := by
      ext l
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hone, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      missedAt_eq_zero_of_continuous p hx hy h2 h3, hy]
    have := hρ0 (i + 1)
    simpa using this
  · -- a resume
    have hj : (p j).isSome = true := by simp [hy]
    have h2 := sum_missedAt_Ioc_le hw hd (r := r) hij hx hy hgap hxy (hΔ j) (hdrop hgap')
    have h3 : ∑ l ∈ Finset.Ioc i j, (if p l = none then (1 : ℝ) else 0)
        = ((j - 1 - i : ℕ) : ℝ) := by
      have h4 : Finset.Ioc i j = insert j (Finset.Ioo i j) := by
        ext l
        simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [h4, Finset.sum_insert (by simp), ite_eq_right (by simp [hy]), zero_add]
      have h5 : ∀ l ∈ Finset.Ioo i j, (if p l = none then (1 : ℝ) else 0) = 1 := fun l hl => by
        rw [ite_eq_left (hgap l (Finset.mem_Ioo.1 hl).1 (Finset.mem_Ioo.1 hl).2)]
      rw [Finset.sum_congr rfl h5, Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one]
      congr 1
      omega
    have h6 : Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δ j
        ≤ ∑ l ∈ Finset.Ioc i j, resumeMiss m p a Δ l := by
      have h7 : resumeMiss m p a Δ j
          = Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δ j :=
        ite_eq_left ⟨by omega, hj, hgap (j - 1) (by omega) (by omega)⟩
      rw [← h7]
      exact Finset.single_le_sum (fun l _ => hρ0 l) (Finset.mem_Ioc.2 ⟨hij, le_rfl⟩)
    rw [h3]
    linarith

/-- **The missed samples of a window, resume by resume** (`sum_missedAt_Ico_le_of_resumes`). A
playback that is monotone, and continuous where it plays consecutive samples, misses in `[a, b)` at
most `e^(2 κ)` samples for every sample that does not play the source; for every resume `k`, across
which the latency drops by at most `Δ k`, `e^(2 κ)` samples and the frames captured in `Δ k`; and
those of the first played sample. Samples that play the source continuously miss none. -/
theorem sum_missedAt_Ico_le_of_resumes (hw : Devices m f d w) (hd : d.Regular f)
    (p : ℕ → Option ℝ) (r : Fin R) (a b : ℕ) {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k)
    (hmono : ∀ j k x y, j < k → p j = some x → p k = some y → x ≤ y)
    (hcont : ∀ k x y, p k = some x → p (k + 1) = some y → x < y ∧ y < x + 2)
    (hdrop : ∀ j k x y, a ≤ j → j + 1 < k → k < b → p j = some x → p k = some y →
      (∀ i, j < i → i < k → p i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ Δ k) :
    ∑ k ∈ Finset.Ico a b, (missedAt p k : ℝ)
      ≤ Real.exp (2 * m.clockTolerance)
          * (((Finset.Ico a b).filter fun k => p k = none).card : ℝ)
        + ∑ k ∈ resumesIn p a b, (Real.exp (2 * m.clockTolerance)
          + m.rate * Real.exp m.clockTolerance * Δ k)
        + (windowFirstMiss p a b : ℝ) := by
  classical
  set E := Real.exp (2 * m.clockTolerance) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
  set μ : ℕ → ℝ := fun k => if p k = none then 1 else 0 with hμ
  set ρ : ℕ → ℝ := resumeMiss m p a Δ with hρ
  set F := (windowFirstMiss p a b : ℝ) with hF
  have hρ0 : ∀ k, 0 ≤ ρ k := resumeMiss_nonneg m p a hΔ
  -- a stretch that does not play the source
  have hmuted : ∀ s e, (∀ i ∈ Finset.Ico s e, p i = none) →
      ∑ i ∈ Finset.Ico s e, (missedAt p i : ℝ) ≤ E * ∑ i ∈ Finset.Ico s e, μ i := fun s e hs => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hs i hi
    have h2 : (missedAt p i : ℝ) = 1 := by simp [missedAt, h1]
    rw [h2]
    simp only [hμ, h1, ite_true]
    linarith
  -- up to a played sample
  have key : ∀ j, a ≤ j → j < b → (p j).isSome = true →
      ∑ i ∈ Finset.Ico a (j + 1), (missedAt p i : ℝ)
        ≤ E * ∑ i ∈ Finset.Ico a (j + 1), μ i + ∑ i ∈ Finset.Ico a (j + 1), ρ i + F := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro haj hjb hj
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hj
      by_cases hex : ∃ i ∈ Finset.Ico a j, (p i).isSome = true
      · obtain ⟨i, hai, hij, hi, hgap⟩ := exists_last_played p hex
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hi
        have h1 := ih i hij hai (hij.trans hjb) hi
        have hIoc : Finset.Ico (i + 1) (j + 1) = Finset.Ioc i j := by
          ext l
          simp only [Finset.mem_Ico, Finset.mem_Ioc]
          omega
        have hsplit : ∀ g : ℕ → ℝ, ∑ l ∈ Finset.Ico a (j + 1), g l
            = ∑ l ∈ Finset.Ico a (i + 1), g l + ∑ l ∈ Finset.Ioc i j, g l := fun g => by
          rw [← hIoc]
          exact (Finset.sum_Ico_consecutive g (by omega) (by omega)).symm
        have hstep := sum_missedAt_next_le hw hd (r := r) (a := a) hΔ hai hij hx hy hgap
          (hmono i j x y hij hx hy) (fun he => hcont i x y hx (by rw [← he]; exact hy))
          (fun hgap' => hdrop i j x y hai hgap' hjb hx hy hgap)
        rw [hsplit, hsplit μ, hsplit ρ]
        linarith
      · have hno : ∀ i ∈ Finset.Ico a j, p i = none := fun i hi => by
          cases hp : p i with
          | none => rfl
          | some z => exact absurd ⟨i, hi, by simp [hp]⟩ hex
        have h1 := hmuted a j hno
        have h2 : (missedAt p j : ℝ) = F := by rw [hF, windowFirstMiss_eq p haj hjb hj hno]
        have hμj : μ j = 0 := by simp [hμ, hy]
        rw [Finset.sum_Ico_succ_top haj, Finset.sum_Ico_succ_top haj, h2, hμj, add_zero]
        have h3 : 0 ≤ ∑ i ∈ Finset.Ico a (j + 1), ρ i := Finset.sum_nonneg fun i _ => hρ0 i
        linarith
  -- the whole window
  have hcard : (((Finset.Ico a b).filter fun k => p k = none).card : ℝ)
      = ∑ k ∈ Finset.Ico a b, μ k := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have hres : ∑ k ∈ resumesIn p a b, (E + m.rate * Real.exp m.clockTolerance * Δ k)
      = ∑ k ∈ Finset.Ico a b, ρ k := by
    unfold resumesIn
    rw [Finset.sum_filter]
    rfl
  rw [hcard, hres]
  by_cases hex : ∃ i ∈ Finset.Ico a b, (p i).isSome = true
  · obtain ⟨j, haj, hjb, hj, hgap⟩ := exists_last_played p hex
    have h1 := key j haj hjb hj
    have hsplit : ∀ g : ℕ → ℝ, ∑ l ∈ Finset.Ico a b, g l
        = ∑ l ∈ Finset.Ico a (j + 1), g l + ∑ l ∈ Finset.Ico (j + 1) b, g l := fun g =>
      (Finset.sum_Ico_consecutive g (by omega) (by omega)).symm
    have h2 := hmuted (j + 1) b fun i hi =>
      hgap i (by have := (Finset.mem_Ico.1 hi).1; omega) (Finset.mem_Ico.1 hi).2
    rw [hsplit, hsplit μ, hsplit ρ]
    have h3 : 0 ≤ ∑ i ∈ Finset.Ico (j + 1) b, ρ i := Finset.sum_nonneg fun i _ => hρ0 i
    linarith
  · have hno : ∀ i ∈ Finset.Ico a b, p i = none := fun i hi => by
      cases hp : p i with
      | none => rfl
      | some z => exact absurd ⟨i, hi, by simp [hp]⟩ hex
    have h1 := hmuted a b hno
    have h3 : 0 ≤ ∑ i ∈ Finset.Ico a b, ρ i := Finset.sum_nonneg fun i _ => hρ0 i
    have h4 : 0 ≤ F := Nat.cast_nonneg _
    linarith

/-- **The discontinuities of a window, resume by resume** (`sum_discontinuityAt_Ico_le_of_resumes`):
a gap breaks the playback once, however long it lasts, so there are at most as many discontinuities
in `[a, b)` as resumes, and one more. -/
theorem sum_discontinuityAt_Ico_le_of_resumes (p : ℕ → Option ℝ) (a b : ℕ)
    (hcont : ∀ k x y, p k = some x → p (k + 1) = some y → x < y ∧ y < x + 2) :
    ∑ k ∈ Finset.Ico a b, discontinuityAt p k ≤ (resumesIn p a b).card + 1 := by
  classical
  set S := (Finset.Ico a b).filter fun k => (p k).isSome = true ∧ p (k + 1) = none with hS
  have hsum : ∑ k ∈ Finset.Ico a b, discontinuityAt p k ≤ S.card := by
    rw [hS, Finset.card_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold discontinuityAt
    by_cases hk : (p k).isSome = true ∧ p (k + 1) = none
    · rw [ite_eq_left hk]
      split_ifs <;> omega
    · rw [ite_eq_right hk, ite_eq_right]
      rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
      cases hp : p (k + 1) with
      | none => exact hk ⟨h1, hp⟩
      | some y =>
        obtain ⟨h3, h4⟩ := hcont k x y hx hp
        exact h2 ⟨x, y, hx, hp, h3, h4⟩
  refine hsum.trans ?_
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp
  -- every stop but the last is followed by a resume in the window
  set M := S.max' hne with hM
  have hresume : ∀ k ∈ S.erase M, ∃ l, k < l ∧ l ≤ M ∧ l ∈ resumesIn p a b
      ∧ ∀ i, k < i → i < l → p i = none := fun k hk => by
    obtain ⟨hkM, hkS⟩ := Finset.mem_erase.1 hk
    have hklt : k < M := lt_of_le_of_ne (S.le_max' k hkS) hkM
    obtain ⟨hk1, hk2, hk3⟩ := Finset.mem_filter.1 hkS
    obtain ⟨hM1, hM2, -⟩ := Finset.mem_filter.1 (S.max'_mem hne)
    have hex : ∃ l, k < l ∧ (p l).isSome = true := ⟨M, hklt, hM2⟩
    set l := Nat.find hex with hl
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have h3 : l ≤ M := Nat.find_min' hex ⟨hklt, hM2⟩
    have h4 : ∀ i, k < i → i < l → p i = none := fun i hi hil => by
      have h5 := Nat.find_min hex hil
      cases hp : p i with
      | none => rfl
      | some z => exact absurd ⟨hi, by simp [hp]⟩ h5
    have h6 : l ≠ k + 1 := fun he => by
      rw [← hl, he, hk3] at h2
      simp at h2
    have hak := (Finset.mem_Ico.1 hk1).1
    have hMb := (Finset.mem_Ico.1 hM1).2
    exact ⟨l, h1, h3, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega, h2,
      h4 (l - 1) (by omega) (by omega)⟩, h4⟩
  choose! ν hν using hresume
  have hcard : (S.erase M).card ≤ (resumesIn p a b).card := by
    refine Finset.card_le_card_of_injOn ν (fun k hk => (hν k hk).2.2.1) fun k hk k' hk' he => ?_
    by_contra hne'
    have hplayed : ∀ i ∈ S.erase M, (p i).isSome = true := fun i hi =>
      (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2.1
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 := (hν k hk).2.2.2 k' hlt (by rw [he]; exact (hν k' hk').1)
      have h2 := hplayed k' hk'
      rw [h1] at h2
      simp at h2
    · have h1 := (hν k' hk').2.2.2 k hlt (by rw [← he]; exact (hν k hk).1)
      have h2 := hplayed k hk
      rw [h1] at h2
      simp at h2
  have hone : (S.erase M).card + 1 = S.card := Finset.card_erase_add_one (S.max'_mem hne)
  omega

end ResumeCost

section ResumeOutput

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- The outputs of a session are those of a window of samples. -/
private theorem tsum_out_window (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R)
    (cost : ℕ → ℝ≥0∞) (t₀ t : Time) :
    (∑' k, if (w.speaker r).out k < t₀ + t then
        (if t₀ ≤ (w.speaker r).out k then cost k else 0) else 0)
      = ∑ k ∈ Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)),
          cost k := by
  have hmem : ∀ k, k ∈ Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))
      ↔ t₀ ≤ (w.speaker r).out k ∧ (w.speaker r).out k < t₀ + t := fun k => by
    rw [Finset.mem_Ico, ← out_lt_iff_lt_outIndexBefore, ← not_lt, ← out_lt_iff_lt_outIndexBefore,
      not_lt]
  rw [tsum_eq_sum fun k hk => ?_]
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := (hmem k).1 hk
    rw [ite_eq_left h2, ite_eq_left h1]
  · split_ifs with h1 h2
    · exact absurd ((hmem k).2 ⟨h2, h1⟩) hk
    · rfl
    · rfl

/-- The missed samples of a window, from the numbers of samples that do not play and of resumes, and
what the latency drops at the resumes that are not good exceed the drop of a good one by. -/
private theorem sum_missedAt_le_of_goodResumes (hw : Devices m f d w) (hd : d.Regular f)
    {p : ℕ → Option ℝ} {r : Fin R} {a b : ℕ} (GoodResume : ℕ → Prop) [DecidablePred GoodResume]
    {Δg X : ℝ} {M P W : ℕ} (hΔg : 0 ≤ Δg)
    (hmono : ∀ j k x y, j < k → p j = some x → p k = some y → x ≤ y)
    (hcont : ∀ k x y, p k = some x → p (k + 1) = some y → x < y ∧ y < x + 2)
    (hgoodDrop : ∀ j k x y, GoodResume k → j + 1 < k → p j = some x → p k = some y →
      (∀ i, j < i → i < k → p i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ Δg)
    (hM : ((Finset.Ico a b).filter fun k => p k = none).card ≤ M)
    (hP : (resumesIn p a b).card ≤ P)
    (hX : ∑ k ∈ (resumesIn p a b).filter (fun k => ¬ GoodResume k),
      max 0 (latencyDrop w p r k - Δg) ≤ X) (hW : windowFirstMiss p a b ≤ W) :
    ∑ k ∈ Finset.Ico a b, (missedAt p k : ℝ≥0∞)
      ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (M : ℝ)
        + (Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δg) * (P : ℝ)
        + m.rate * Real.exp m.clockTolerance * X + (W : ℝ)) := by
  classical
  set E := Real.exp (2 * m.clockTolerance) with hE
  set G := m.rate * Real.exp m.clockTolerance with hGdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hG0 : 0 ≤ G := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hnat : ∑ k ∈ Finset.Ico a b, (missedAt p k : ℝ≥0∞)
      = ENNReal.ofReal (∑ k ∈ Finset.Ico a b, (missedAt p k : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
    exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_natCast _).symm
  rw [hnat]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := sum_missedAt_Ico_le_of_resumes hw hd p r a b
    (Δ := fun k => Δg + if GoodResume k then 0 else max 0 (latencyDrop w p r k - Δg))
    (fun k => by
      split_ifs
      · linarith
      · linarith [le_max_left 0 (latencyDrop w p r k - Δg)])
    hmono hcont fun j k x y _ hjk _ hx hy hn => by
      by_cases hk : GoodResume k
      · simp only [hk, ite_true, add_zero]
        exact hgoodDrop j k x y hk hjk hx hy hn
      · simp only [hk, ite_false]
        rw [← latencyDrop_eq w r (by omega) hx hy hn]
        linarith [le_max_right 0 (latencyDrop w p r k - Δg)]
  have h2 : ∑ k ∈ resumesIn p a b,
      (E + G * (Δg + if GoodResume k then 0 else max 0 (latencyDrop w p r k - Δg)))
      = (E + G * Δg) * ((resumesIn p a b).card : ℝ)
        + G * ∑ k ∈ (resumesIn p a b).filter (fun k => ¬ GoodResume k),
          max 0 (latencyDrop w p r k - Δg) := by
    have e : ∀ k, E + G * (Δg + if GoodResume k then 0 else max 0 (latencyDrop w p r k - Δg))
        = (E + G * Δg) + if ¬ GoodResume k then G * max 0 (latencyDrop w p r k - Δg)
          else 0 := fun k => by
      by_cases hk : GoodResume k
      · simp [hk]
      · simp only [hk, ite_false, not_false_eq_true, ite_true]
        ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.mul_sum]
    ring
  have h3 : (((Finset.Ico a b).filter fun k => p k = none).card : ℝ) ≤ M := by exact_mod_cast hM
  have h4 : ((resumesIn p a b).card : ℝ) ≤ P := by exact_mod_cast hP
  have h6 : (windowFirstMiss p a b : ℝ) ≤ W := by exact_mod_cast hW
  have h7 := mul_le_mul_of_nonneg_left h3 hE0
  have h8 := mul_le_mul_of_nonneg_left h4 (add_nonneg hE0 (mul_nonneg hG0 hΔg))
  have h9 := mul_le_mul_of_nonneg_left hX hG0
  rw [h2] at h1
  linarith

/-- **The output cost of a session, resume by resume** (`alignedOutputAccrued_le_of_resumes`). Let
the latency drop by at most `Δg` at a good resume. Per speaker the outputs cost at most: for every
sample that does not play the source, `e^(2 κ)` missed samples; for every resume, `e^(2 κ)` missed
samples, the frames captured in `Δg`, and a discontinuity; for every resume that is not good, the
frames captured in what its latency drop exceeds `Δg` by (`latencyDrop`); the roughness of the
samples; and the boundary of the session. -/
theorem alignedOutputAccrued_le_of_resumes (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) (GoodResume : Fin R → ℕ → Prop)
    [∀ r, DecidablePred (GoodResume r)] {Δg : ℝ} (hΔg : 0 ≤ Δg)
    (hmono : ∀ r j k x y, j < k → plays r j = some x → plays r k = some y → x ≤ y)
    (hcont : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2)
    (hgoodDrop : ∀ r j k x y, GoodResume r k → j + 1 < k → plays r j = some x → plays r k = some y →
      (∀ i, j < i → i < k → plays r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ Δg)
    (t₀ t : Time) {M_cnt P_cnt W_cnt : Fin R → ℕ} {X Q : Fin R → ℝ}
    (hM : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter fun k => plays r k = none).card ≤ M_cnt r)
    (hP : ∀ r, (resumesIn (plays r) (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).card ≤ P_cnt r)
    (hX : ∀ r, ∑ k ∈ (resumesIn (plays r) (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter (fun k => ¬ GoodResume r k),
        max 0 (latencyDrop w (plays r) r k - Δg) ≤ X r)
    (hQ : ∀ r, 0 ≤ Q r ∧ ∑ k ∈ Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t)), w.roughnessCost plays r k ≤ ENNReal.ofReal (Q r))
    (hW : ∀ r, windowFirstMiss (plays r) (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t)) ≤ W_cnt r) :
    alignedOutputAccrued w plays c t₀ t ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
      ((c.missed : ℝ) * (Real.exp (2 * m.clockTolerance) * (M_cnt r : ℝ)
          + (Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δg)
            * (P_cnt r : ℝ)
          + m.rate * Real.exp m.clockTolerance * X r + (W_cnt r : ℝ))
        + (c.discontinuities : ℝ) * ((P_cnt r : ℝ) + 1) + (c.roughness : ℝ) * Q r)) := by
  classical
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set E := Real.exp (2 * m.clockTolerance) with hE
  set G := m.rate * Real.exp m.clockTolerance with hGdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hG0 : 0 ≤ G := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hX0 : ∀ r, 0 ≤ X r := fun r =>
    (Finset.sum_nonneg fun k _ => le_max_left _ _).trans (hX r)
  set a : Fin R → ℕ := fun r => outIndexBefore hw hd r t₀ with ha
  set b : Fin R → ℕ := fun r => outIndexBefore hw hd r (t₀ + t) with hb
  -- the two other costs of a speaker
  have hmiss : ∀ r, ∑ k ∈ Finset.Ico (a r) (b r), (missedAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal (E * (M_cnt r : ℝ) + (E + G * Δg) * (P_cnt r : ℝ) + G * X r
        + (W_cnt r : ℝ)) := fun r =>
    sum_missedAt_le_of_goodResumes hw hd (GoodResume r) hΔg (hmono r) (hcont r) (hgoodDrop r)
      (hM r) (hP r) (hX r) (hW r)
  have hdisc : ∀ r, ∑ k ∈ Finset.Ico (a r) (b r), (discontinuityAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((P_cnt r : ℝ) + 1) := fun r => by
    have h1 := (sum_discontinuityAt_Ico_le_of_resumes (plays r) (a r) (b r) (hcont r)).trans
      (Nat.add_le_add_right (hP r) 1)
    rw [← Nat.cast_sum, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h1)
  -- together
  have hone : ∀ r, (c.roughness : ℝ≥0∞) * ∑ k ∈ Finset.Ico (a r) (b r), w.roughnessCost plays r k
      + (c.missed : ℝ≥0∞) * ∑ k ∈ Finset.Ico (a r) (b r), (missedAt (plays r) k : ℝ≥0∞)
      + (c.discontinuities : ℝ≥0∞)
        * ∑ k ∈ Finset.Ico (a r) (b r), (discontinuityAt (plays r) k : ℝ≥0∞)
      ≤ ENNReal.ofReal ((c.missed : ℝ) * (E * (M_cnt r : ℝ) + (E + G * Δg) * (P_cnt r : ℝ)
          + G * X r + (W_cnt r : ℝ)) + (c.discontinuities : ℝ) * ((P_cnt r : ℝ) + 1)
        + (c.roughness : ℝ) * Q r) := fun r => by
    have h1 := c.roughness.coe_nonneg
    have h2 := c.missed.coe_nonneg
    have h3 := c.discontinuities.coe_nonneg
    have h4 : 0 ≤ G * Δg := mul_nonneg hG0 hΔg
    have h5 : 0 ≤ G * X r := mul_nonneg hG0 (hX0 r)
    have h6 := (hQ r).1
    refine (add_le_add (add_le_add (mul_le_mul_right (hQ r).2 _) (mul_le_mul_right (hmiss r) _))
      (mul_le_mul_right (hdisc r) _)).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h3,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hmerge : alignedOutputAccrued w plays c t₀ t = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      ((c.roughness : ℝ≥0∞) * ∑ k ∈ Finset.Ico (a r) (b r), w.roughnessCost plays r k
        + (c.missed : ℝ≥0∞) * ∑ k ∈ Finset.Ico (a r) (b r), (missedAt (plays r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞)
          * ∑ k ∈ Finset.Ico (a r) (b r), (discontinuityAt (plays r) k : ℝ≥0∞)) := by
    unfold alignedOutputAccrued World.accruedOutputs World.outputsFrom
    simp_rw [tsum_out_window hw hd]
    simp only [mul_left_comm _ (R : ℝ≥0∞)⁻¹, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum,
      ha, hb]
  rw [hmerge, ENNReal.ofReal_mul (inv_nonneg.2 hRpos.le), ENNReal.ofReal_inv_of_pos hRpos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun r _ => by
      have h1 := c.roughness.coe_nonneg
      have h2 := c.missed.coe_nonneg
      have h3 := c.discontinuities.coe_nonneg
      have h4 : 0 ≤ G * Δg := mul_nonneg hG0 hΔg
      have h5 : 0 ≤ G * X r := mul_nonneg hG0 (hX0 r)
      have h6 := (hQ r).1
      positivity]
  exact mul_le_mul_right (Finset.sum_le_sum fun r _ => hone r) _

end ResumeOutput

section PlayoutRun

/-- **The counts of a run** (`PlayoutCounts`): for a session of length `t`, the samples of speaker
`r` that leave in it, by kind. -/
structure PlayoutCounts (R : ℕ) where
  /-- The first sample of the played segment that the sample is tracked in (`PlayedSegment`), if it
  is tracked in one. -/
  segment : Fin R → ℕ → Option ℕ
  /-- The sample is a good resume (`GoodResume`). -/
  goodResume : Fin R → ℕ → Bool
  /-- At least the number of samples that do not play the source. -/
  nMuted : ℝ → Fin R → ℕ
  /-- At least the number of resumes (`resumesIn`). -/
  nResume : ℝ → Fin R → ℕ
  /-- At least what the latency drops at the resumes that are not good exceed the drop of a good
  one by, in total. -/
  extraDrop : ℝ → Fin R → ℝ
  /-- At least the number of tracked samples. -/
  nTracked : ℝ → Fin R → ℕ
  /-- At least the number of the segments that they are in. -/
  nSegments : ℝ → Fin R → ℕ
  /-- At least the roughness of the samples that are not tracked, in total. -/
  extraRough : ℝ → Fin R → ℝ
  /-- At least the missed samples counted at the first played sample (`windowFirstMiss`). -/
  nFirst : ℝ → Fin R → ℕ

/-- **The output cost of a session** of length `t` with counts `C`
(`alignedOutputAccrued_le_of_resumes`): the samples that are not played; the missed samples and the
discontinuities of the resumes, across which the latency drops by at most `Δg` when they are good;
the missed samples of the larger drops at the others; the roughness, `ρ₁` for each tracked sample,
`ρ₀` for each segment, and that of the other samples; and the boundary of the session. -/
def PlayoutCounts.output {H : Type} {R : ℕ} (C : PlayoutCounts R) (m : Told H R) (c : Weights)
    (Δg ρ₁ ρ₀ t : ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R,
    ((c.missed : ℝ) * (Real.exp (2 * m.clockTolerance) * (C.nMuted t r : ℝ)
        + (Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance * Δg)
          * (C.nResume t r : ℝ)
        + m.rate * Real.exp m.clockTolerance * C.extraDrop t r + (C.nFirst t r : ℝ))
      + (c.discontinuities : ℝ) * ((C.nResume t r : ℝ) + 1)
      + (c.roughness : ℝ) * (ρ₁ * (C.nTracked t r : ℝ) + ρ₀ * (C.nSegments t r : ℝ)
        + C.extraRough t r))

/-- The largest latency of a sample that is played on a reference frame of age at most `A`. -/
def ageCap {H : Type} {R : ℕ} (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime A : ℝ) : ℝ :=
  A + ((paramsOfTold m la c u adaptTime).maxLat + 1) * Real.exp m.clockTolerance

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- The latency error of a tracked sample (`PlayedSegment`), with that of the frames between two
samples, for segments whose latency is within `β` of that of the cell. -/
def goodErr (m : Told H R) (u e β : ℝ) : ℝ :=
  e + frameErr m u + β

/-- The latency error of any played sample, on a reference frame of age at most `A` and for a
latency of at most `Lmax` (`sampleErr_le_badErr`). -/
def badErr (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime A Lmax : ℝ) : ℝ :=
  max Lmax (ageCap m la c u adaptTime A) + frameErr m u

/-- **The reference frame of a sample is not old** (`RefAgeAt`): when speaker `r` plays sample `k`,
it leaves at most `A` after the capture of the reference frame of its request. Every sample has its
own `A`: the ages of all samples of a run have no common bound, because pauses of links and hosts of
any length come up again and again. For a sample that plays a frame, `A` can be the delivery age of
the frame, which has an exponential tail (`algorithmOfTold_refAge_le_refAgeFrameDomReal` in
`Unisono.Solutions.Adaptive.AlgorithmRefAgeTail`). -/
def RefAgeAt (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) (r : Fin R)
    (k : ℕ) (A : ℝ) : Prop :=
  ∀ x b n_step ref refRead tgt,
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
    k ∈ (w.speaker r).block b →
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).askedNext r = b →
    earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.due)
      = some (.asked r b) →
    (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) n_step).capRef = some (ref, refRead, tgt) →
    (w.speaker r).out k - w.source.capture ref ≤ A

/-- No sample is played before the frame at its position is captured. -/
theorem sampleLatency_nonneg {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    0 ≤ (w.speaker r).out k - w.captured x := by
  linarith [(codedSolution_plays_causal _ w la hx).2]

/-- The latency of a played sample is at most `ageCap`. -/
theorem RefAgeAt.sampleLatency_le (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+} {c : Weights}
    {u adaptTime A : ℝ} {r : Fin R} {k : ℕ} {x : ℝ}
    (hage : RefAgeAt m w la c u adaptTime r k A)
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    (w.speaker r).out k - w.captured x ≤ ageCap m la c u adaptTime A := by
  obtain ⟨-, b, n, ref, refRead, tgt, hk, hb, he, hcr, hle⟩ :=
    adaptiveCodedSolution_sampleLatency_age_le hw hd la c u adaptTime hx
  have h1 := hage x b n ref refRead tgt hx hk hb he hcr
  unfold ageCap
  linarith

/-- **The latency error of any played sample** (`sampleErr_le_badErr`). Over the samples that play
the frames of a cell it bounds the excess of the cell in a `PlayoutRun`, by the ages of their
reference frames. -/
theorem sampleErr_le_badErr (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+} {c : Weights}
    {u adaptTime A Lmax y : ℝ} {r : Fin R} {k : ℕ} {x : ℝ}
    (hage : RefAgeAt m w la c u adaptTime r k A) (hy : max y 0 ≤ Lmax)
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    |((w.speaker r).out k - w.captured x) - max y 0| + frameErr m u
      ≤ badErr m la c u adaptTime A Lmax := by
  have h0 := sampleLatency_nonneg hx
  have h1 := hage.sampleLatency_le hw hd hx
  unfold badErr
  refine add_le_add (abs_le.2 ⟨?_, ?_⟩) le_rfl
  · linarith [le_max_left Lmax (ageCap m la c u adaptTime A)]
  · linarith [le_max_right Lmax (ageCap m la c u adaptTime A), le_max_right y 0]

/-- **The latency drops by at most `ageCap` at any resume** (`latencyDrop_le_ageCap`), for the age
of the reference frame of the last sample before it. It bounds the terms of `PlayoutRun.extra`. -/
theorem latencyDrop_le_ageCap (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+} {c : Weights}
    {u adaptTime A : ℝ} {r : Fin R} {j k : ℕ} {x z : ℝ} (hjk : j < k)
    (hage : RefAgeAt m w la c u adaptTime r j A)
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r j = some x)
    (hz : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some z)
    (hnone : ∀ i, j < i → i < k →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r i = none) :
    latencyDrop w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) r k
      ≤ ageCap m la c u adaptTime A := by
  rw [latencyDrop_eq w r hjk hx hz hnone]
  linarith [hage.sampleLatency_le hw hd hx, sampleLatency_nonneg hz]

/-- **The latency drops by at most that of a segment at any resume after it**
(`latencyDrop_le_of_played`), whatever the target at the resume. -/
theorem latencyDrop_le_of_played {la : ℕ+} {Msg : Type} {σ : CodedSolution H R Msg} {r : Fin R}
    {y : ℕ → ℝ} {e ρ₁ ρ₀ : ℝ} {k₀ N j k : ℕ} {x z : ℝ}
    (hseg : PlayedSegment w (σ.plays w la) r y e ρ₁ ρ₀ k₀ N) (h1 : k₀ ≤ j) (h2 : j ≤ k₀ + N + 1)
    (hjk : j < k) (hx : σ.plays w la r j = some x) (hz : σ.plays w la r k = some z)
    (hnone : ∀ i, j < i → i < k → σ.plays w la r i = none) :
    latencyDrop w (σ.plays w la r) r k ≤ y j + e := by
  rw [latencyDrop_eq w r hjk hx hz hnone]
  linarith [(abs_le.1 (hseg.latency j h1 h2 x hx)).2, (codedSolution_plays_causal σ w la hz).2]

/-- Consecutive played samples advance by about one. -/
private theorem plays_step_sub_one_le {la : ℕ+} {c : Weights} {u adaptTime : ℝ} (hu0 : 0 ≤ u)
    {r : Fin R} {k : ℕ} {x y : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y) :
    |y - x - 1| ≤ u := by
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, -⟩ := exists_asked_step_of_plays _ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, -⟩ := exists_asked_step_of_plays _ w la hy
  obtain ⟨h1, h2, h3⟩ := adaptiveCodedSolutionOfTold_lqr_step m la c u adaptTime w hk₁ hb₁ he₁ hx
    hk₂ hb₂ he₂ hy
  set s := stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n₁ b₁ k
    with hs
  have hs' : s = (x, s.2) := Prod.ext h1 rfl
  rw [← h2, h3, hs']
  unfold lqrPlayStep
  exact abs_step_sub_one_le hu0 (x, s.2)

/-- **What a run does in a session from `t₀`** (`PlayoutRun`), in one world, cut into cells of
length `W`: the facts of a run on which its cost depends. In cell `i` speaker `r` plays segments
with latencies within `β` of `y i r`, up to an error `e`, or is at most `excess i r` farther from it
than a sample of such a segment; at a good resume the latency drops by at most `ΔL`; the segments
have roughness `ρ₁` per sample and `ρ₀` each; and the counts are right. Nothing is asked of all
samples alike: the excess, the good resumes and the counts are those of the run. -/
structure PlayoutRun (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (C : PlayoutCounts R) (e ρ₁ ρ₀ β ΔL t₀ W : ℝ) (y excess : ℕ → Fin R → ℝ) :
    Prop where
  /-- The excess is not negative, nor is the roughness of the samples that are not tracked. -/
  nonneg : (∀ i r, 0 ≤ excess i r) ∧ ∀ t r, 0 ≤ C.extraRough t r
  /-- The tracked samples are in played segments. -/
  tracked : ∀ r k s, C.segment r k = some s → s ≤ k
    ∧ (∀ i, s ≤ i → i ≤ k → C.segment r i = some s)
    ∧ ∃ v N, PlayedSegment w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r v
      e ρ₁ ρ₀ s N ∧ k < s + N
  /-- The samples that play the frames of a cell are in a segment with its latency, or are within
  the excess of it. -/
  cell : ∀ (i n : ℕ) (r : Fin R) (k : ℕ) (x z : ℝ), t₀ + (i : ℝ) * W ≤ w.source.capture n →
    w.source.capture n < t₀ + ((i + 1 : ℕ) : ℝ) * W →
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some z →
    x ≤ (n : ℝ) → (n : ℝ) ≤ z →
    (∃ v k₀ N, PlayedSegment w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r v
        e ρ₁ ρ₀ k₀ N ∧ |v k - y i r| ≤ β ∧ k₀ ≤ k ∧ k ≤ k₀ + N + 1)
    ∨ |((w.speaker r).out k - w.captured x) - max (y i r) 0| + frameErr m u
      ≤ goodErr m u e β + excess i r
  /-- The good resumes are good. -/
  resume : ∀ r j k x z, C.goodResume r k = true → j + 1 < k →
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r j = some x →
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some z →
    (∀ i, j < i → i < k →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r i = none) →
    GoodResume m w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r e ρ₁ ρ₀ ΔL j k
  /-- The drops at the other resumes. -/
  extra : ∀ t r, ∑ k ∈ (resumesIn ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
      (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))).filter
        (fun k => ¬ C.goodResume r k = true),
      max 0 (latencyDrop w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) r k
        - (ΔL + 2 * e)) ≤ C.extraDrop t r
  /-- The number of samples that do not play the source, for example from the missing blocks by
  `card_muted_Ico_le_of_bad_and_missing_blocks`. -/
  count_muted : ∀ t r, ((Finset.Ico (outIndexBefore hw hd r t₀)
    (outIndexBefore hw hd r (t₀ + t))).filter fun k =>
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none).card ≤ C.nMuted t r
  /-- The number of resumes, at most that of the samples that do not play (`card_resumesIn_le`). -/
  count_resume : ∀ t r, (resumesIn
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) (outIndexBefore hw hd r t₀)
    (outIndexBefore hw hd r (t₀ + t))).card ≤ C.nResume t r
  /-- The number of tracked samples. -/
  count_tracked : ∀ t r, ((Finset.Ico (outIndexBefore hw hd r t₀)
    (outIndexBefore hw hd r (t₀ + t))).filter fun k => (C.segment r k).isSome = true).card
    ≤ C.nTracked t r
  /-- The number of segments that the tracked samples are in. -/
  count_segments : ∀ t r, (((Finset.Ico (outIndexBefore hw hd r t₀)
    (outIndexBefore hw hd r (t₀ + t))).filter fun k => (C.segment r k).isSome = true).image
      (C.segment r)).card ≤ C.nSegments t r
  /-- The roughness of the samples that are not tracked: at most `badSampleRoughness` for each that
  is played (`sum_roughnessCost_le_of_good_bad`), and less for a sample at which the level changes
  (`roughnessCost_le_of_pace_change`). -/
  rough : ∀ t r, ∑ k ∈ (Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter (fun k => ¬ (C.segment r k).isSome = true),
    w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
      ≤ ENNReal.ofReal (C.extraRough t r)
  /-- The missed samples at the start. -/
  count_first : ∀ t r, windowFirstMiss
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) (outIndexBefore hw hd r t₀)
    (outIndexBefore hw hd r (t₀ + t)) ≤ C.nFirst t r

/-- **The latencies and the output cost of a run** (`PlayoutRun.bounds`): the frames of cell `i` are
played within `goodErr` plus the excess of the latency of the cell, and the outputs cost at most
`PlayoutCounts.output`, with the drop of `drop_le_of_good_resume` at a good resume. -/
theorem PlayoutRun.bounds (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f) {la : ℕ+}
    {c : Weights} {u adaptTime : ℝ} {C : PlayoutCounts R} {e ρ₁ ρ₀ β ΔL t₀ W : ℝ}
    {y excess : ℕ → Fin R → ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (he : 0 ≤ e) (hρ₁ : 0 ≤ ρ₁)
    (hρ₀ : 0 ≤ ρ₀) (hΔL : 0 ≤ ΔL) (hW : 0 < W)
    (hrun : PlayoutRun hw hd la c u adaptTime C e ρ₁ ρ₀ β ΔL t₀ W y excess) :
    EpochLatencyWithin w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) t₀ W
        (fun i r => max (y i r) 0)
        (fun r n => goodErr m u e β + excess (epochOf t₀ W (w.source.capture n)) r)
      ∧ ∀ t, alignedOutputAccrued w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c
          t₀ t ≤ ENNReal.ofReal (C.output m c (ΔL + 2 * e) ρ₁ ρ₀ t) := by
  classical
  have hstep : ∀ r k x z,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some z →
      |z - x - 1| ≤ u := fun r k x z hx hz => plays_step_sub_one_le hu0 hx hz
  constructor
  · intro i n r l hlo hhi hl
    have hi := ((epochOf_eq_iff hW i).1 ⟨hlo, hhi⟩).2
    show |l - max (y i r) 0| ≤ goodErr m u e β + excess (epochOf t₀ W (w.source.capture n)) r
    rw [hi]
    obtain ⟨k, x, z, hx, hz, hxn, hnz, hdiff⟩ := abs_frameLatency_sub_le hw hd _ hu0
      (fun r k x z hx hz _ _ => hstep r k x z hx hz) hl
    have htri : |l - max (y i r) 0| ≤ |l - ((w.speaker r).out k - w.captured x)|
        + |((w.speaker r).out k - w.captured x) - max (y i r) 0| := abs_sub_le _ _ _
    rcases hrun.cell i n r k x z hlo hhi hx hz hxn hnz with ⟨v, k₀, N, hseg, hβ, h1, h2⟩ | h
    · have h3 := hseg.latency k h1 h2 x hx
      have h4 : |((w.speaker r).out k - w.captured x) - max (y i r) 0|
          ≤ |((w.speaker r).out k - w.captured x) - y i r| := by
        conv_lhs => rw [← max_eq_left (sampleLatency_nonneg hx)]
        exact abs_max_sub_max_le_abs _ _ _
      have h5 := hrun.nonneg.1 i r
      have h6 : |((w.speaker r).out k - w.captured x) - y i r|
          ≤ |((w.speaker r).out k - w.captured x) - v k| + |v k - y i r| := abs_sub_le _ _ _
      unfold goodErr
      linarith
    · linarith
  · intro t
    exact alignedOutputAccrued_le_of_resumes hR hw hd _ c
      (fun r k => C.goodResume r k = true) (show 0 ≤ ΔL + 2 * e by linarith)
      (fun r j k x z hjk hx hz =>
        adaptiveCodedSolutionOfTold_plays_mono m la c hu0 hu1.le adaptTime w la r hjk hx hz)
      (fun r k x z hx hz => ⟨by linarith [(abs_le.1 (hstep r k x z hx hz)).1],
        by linarith [(abs_le.1 (hstep r k x z hx hz)).2]⟩)
      (fun r j k x z hk hjk hx hz hn => drop_le_of_good_resume hw hd he hΔL (by omega) hx hz
        (hrun.resume r j k x z hk hjk hx hz hn))
      t₀ t (hrun.count_muted t) (hrun.count_resume t) (hrun.extra t)
      (Q := fun r => ρ₁ * (C.nTracked t r : ℝ) + ρ₀ * (C.nSegments t r : ℝ) + C.extraRough t r)
      (fun r => ⟨by have := hrun.nonneg.2 t r; positivity,
        sum_roughnessCost_le_of_segments w _ r (C.segment r) hρ₁ hρ₀ (hrun.tracked r) _ _
          (hrun.count_tracked t r) (hrun.count_segments t r) (hrun.nonneg.2 t r) (hrun.rough t r)⟩)
      (hrun.count_first t)

end PlayoutRun

/-! ## Section 3: the cost of a session, cell by cell -/

section CellCost

variable {H : Type} {R : ℕ}

/-- **The cost of the frames of a cell of true time, per second** (`cellFrameCost`): the cost
`coupledObj` of the levels `Y`, plus what latency errors of at most `η` add (`framePerturb`). -/
def cellFrameCost (c : Weights) (L_tgt : ℝ) (Y η : Fin R → ℝ) : ℝ :=
  coupledObj R c L_tgt (fun _ _ => 0) Y + framePerturb c Y L_tgt (fun r _ => η r) 0

/-- The cost of a cell is not negative. -/
theorem cellFrameCost_nonneg (c : Weights) (L_tgt : ℝ) {Y η : Fin R → ℝ} (hY : ∀ r, 0 ≤ Y r)
    (hη : ∀ r, 0 ≤ η r) : 0 ≤ cellFrameCost c L_tgt Y η :=
  add_nonneg (coupledObj_zero_nonneg c L_tgt Y hY)
    (framePerturb_nonneg c Y L_tgt (fun r _ => hη r) 0)

/-- **The accrued cost, cell by cell** (`alignedAccruedCost_le_cells`). Cut the session from `t₀`
into cells of length `W`. If every frame captured in cell `e` is played within `η e r` of the level
`Y e r`, the cost accrued in `[t₀, t₀ + t)` is at most the sum over the cells of `cellFrameCost`
times the cell's capture time, plus what the outputs accrue. -/
theorem alignedAccruedCost_le_cells (hR : 0 < R) (c : Weights) {w : World H R}
    {plays : Fin R → ℕ → Option ℝ} {L_tgt t₀ W t : ℝ} {M : ℕ} (hW : 0 < W) (hM : t ≤ M * W)
    (Y η : ℕ → Fin R → ℝ) (hY : ∀ e r, 0 ≤ Y e r) (hη : ∀ e r, 0 ≤ η e r)
    (hlat : EpochLatencyWithin w plays t₀ W Y
      (fun r n => η (epochOf t₀ W (w.source.capture n)) r))
    (htgt : ∀ n, t₀ ≤ w.source.capture n → w.target n = L_tgt) :
    w.alignedAccruedCost plays c t₀ t
      ≤ (∑ e ∈ Finset.range M, ENNReal.ofReal (cellFrameCost c L_tgt (Y e) (η e))
          * alignedFrameSpan w (t₀ + (e : ℝ) * W) (min W (t - (e : ℝ) * W)))
        + alignedOutputAccrued w plays c t₀ t := by
  classical
  rw [alignedAccruedCost_eq]
  refine add_le_add ?_ le_rfl
  -- the frame costs, frame by frame
  set F : ℕ → ℝ≥0∞ := fun n => (c.sync : ℝ≥0∞) * w.syncCost plays n
    + c.latency * w.latencyCost plays n + c.tracking * w.trackingCost plays n with hF
  have hsum : (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost plays) t₀ t
      + c.latency * alignedFrameAccrued w (w.latencyCost plays) t₀ t
      + c.tracking * alignedFrameAccrued w (w.trackingCost plays) t₀ t
      = alignedFrameAccrued w F t₀ t := by
    have e : w.framesFrom t₀ F = fun n => ((c.sync : ℝ≥0∞) * w.framesFrom t₀ (w.syncCost plays) n
        + c.latency * w.framesFrom t₀ (w.latencyCost plays) n)
        + c.tracking * w.framesFrom t₀ (w.trackingCost plays) n := by
      funext n
      unfold World.framesFrom
      split_ifs <;> simp [hF]
    unfold alignedFrameAccrued
    rw [e, accruedFrames_add, accruedFrames_add, accruedFrames_const_mul, accruedFrames_const_mul,
      accruedFrames_const_mul]
  rw [hsum]
  have hframe : ∀ n, t₀ ≤ w.source.capture n →
      F n ≤ ENNReal.ofReal (cellFrameCost c L_tgt (Y (epochOf t₀ W (w.source.capture n)))
        (η (epochOf t₀ W (w.source.capture n)))) := fun n hn => by
    obtain ⟨h1, h2⟩ := epochOf_bounds hW hn
    refine (frameCost_le_of_frame hR c
      (η := fun r n => η (epochOf t₀ W (w.source.capture n)) r)
      (fun r l hl => hlat _ n r l h1 h2 hl) (hY _) (fun r => hη _ r) (htgt n hn)).trans ?_
    rw [← ENNReal.ofReal_add (coupledObj_zero_nonneg c L_tgt _ (hY _))
      (framePerturb_nonneg (η := fun r n => η (epochOf t₀ W (w.source.capture n)) r) c _ L_tgt
        (fun r n => hη _ r) n)]
    rfl
  -- the exchange of the sums over frames and cells
  have hterm : ∀ n, (if w.source.capture n < t₀ + t then w.framesFrom t₀ F n
        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      ≤ ∑ e ∈ Finset.range M, ENNReal.ofReal (cellFrameCost c L_tgt (Y e) (η e))
        * (if w.source.capture n < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W) then
          w.framesFrom (t₀ + (e : ℝ) * W) (fun _ => 1) n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := fun n => by
    by_cases h : w.source.capture n < t₀ + t ∧ t₀ ≤ w.source.capture n
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := epochOf_bounds hW h2
      set e := epochOf t₀ W (w.source.capture n) with he
      have heM : e < M := by
        have : (e : ℝ) * W < M * W := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right this hW.le
      have hin : w.source.capture n < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W) := by
        rw [add_min]
        push_cast at h4
        exact lt_min (by linarith) (by linarith)
      refine le_trans ?_ (Finset.single_le_sum (f := fun e =>
        ENNReal.ofReal (cellFrameCost c L_tgt (Y e) (η e))
        * (if w.source.capture n < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W) then
          w.framesFrom (t₀ + (e : ℝ) * W) (fun _ => 1) n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
        (fun _ _ => zero_le) (Finset.mem_range.2 heM))
      simp only [World.framesFrom, h1, h2, h3, hin, ite_true, one_mul]
      exact mul_le_mul_left (hframe n h2) _
    · rw [not_and_or] at h
      have h0 : (if w.source.capture n < t₀ + t then w.framesFrom t₀ F n
          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 := by
        unfold World.framesFrom
        rcases h with h | h <;> simp [h]
      rw [h0]
      exact zero_le
  calc alignedFrameAccrued w F t₀ t
      ≤ ∑' n, ∑ e ∈ Finset.range M, ENNReal.ofReal (cellFrameCost c L_tgt (Y e) (η e))
        * (if w.source.capture n < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W) then
          w.framesFrom (t₀ + (e : ℝ) * W) (fun _ => 1) n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
        tsum_le_tsum hterm
    _ = ∑ e ∈ Finset.range M, ∑' n, ENNReal.ofReal (cellFrameCost c L_tgt (Y e) (η e))
        * (if w.source.capture n < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W) then
          w.framesFrom (t₀ + (e : ℝ) * W) (fun _ => 1) n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = _ := Finset.sum_congr rfl fun e _ => ENNReal.tsum_mul_left

/-- What the latency errors of a cell add in expectation: errors of at most `ηg` plus an excess, of
mean `x₁` and mean square `x₂` over the speakers and the outcomes. -/
def cellPerturb (c : Weights) (ε α ηg x₁ x₂ : ℝ) : ℝ :=
  (c.latency : ℝ) * (ηg + x₁) + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
    * ((1 + α) * ηg ^ 2 + (1 + α⁻¹) * x₂)

/-- **The weights of the quadratic costs** (`quadWeights`): those of synchronization and tracking,
without that of the latency. -/
def quadWeights (c : Weights) : Weights := { c with latency := 0 }

/-- What latency errors add is linear in them for the latency, and quadratic for the rest. -/
private theorem framePerturb_eq_quad (c : Weights) (Y : Fin R → ℝ) (L_tgt : ℝ) (η : Fin R → ℝ) :
    framePerturb c Y L_tgt (fun r _ => η r) 0
      = framePerturb (quadWeights c) Y L_tgt (fun r _ => η r) 0
        + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, η r) := by
  unfold framePerturb quadWeights
  simp only [NNReal.coe_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The expected cost of the frames of a cell** (`lintegral_cellFrameCost_le`), when the errors
are at most `ηg` plus an excess `x ω r`. The cross term of levels and errors is split by the weight
`ε`, and only the synchronization and the tracking cost of the levels (`quadWeights`), of mean at
most `βq`, have one; the latency is linear. An error of `ηg + X` on an event of probability at most
`p` is one with means `p X` and `p X ^ 2` (`exists_rare_bound`). -/
theorem lintegral_cellFrameCost_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (Y x : Ω → Fin R → ℝ)
    {ε α ηg β βq : ℝ} (hε : 0 < ε) (hα : 0 < α) (hY : ∀ ω r, 0 ≤ Y ω r) (hηg : 0 ≤ ηg)
    (hx : ∀ ω r, 0 ≤ x ω r) (hxi : ∀ r, Integrable (fun ω => x ω r) P)
    (hx2 : ∀ r, Integrable (fun ω => x ω r ^ 2) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (Y ω)) P)
    (hβ : ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (Y ω) ∂P ≤ β)
    (hquad : Integrable (fun ω => coupledObj R (quadWeights c) L_tgt (fun _ _ => 0) (Y ω)) P)
    (hβq : ∫ ω, coupledObj R (quadWeights c) L_tgt (fun _ _ => 0) (Y ω) ∂P ≤ βq) :
    ∫⁻ ω, ENNReal.ofReal (cellFrameCost c L_tgt (Y ω) fun r => ηg + x ω r) ∂P
      ≤ ENNReal.ofReal (β + ε * βq + cellPerturb c ε α ηg ((R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω r ∂P)
        ((R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω r ^ 2 ∂P)) := by
  have hobj0 : ∀ ω, 0 ≤ coupledObj R c L_tgt (fun _ _ => 0) (Y ω) := fun ω =>
    coupledObj_zero_nonneg c L_tgt _ (hY ω)
  have hI0 : 0 ≤ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (Y ω) ∂P := integral_nonneg hobj0
  have hq0 : 0 ≤ ∫ ω, coupledObj R (quadWeights c) L_tgt (fun _ _ => 0) (Y ω) ∂P :=
    integral_nonneg fun ω => coupledObj_zero_nonneg (quadWeights c) L_tgt _ (hY ω)
  have hη : ∀ ω r, 0 ≤ ηg + x ω r := fun ω r => add_nonneg hηg (hx ω r)
  have hRi : (0 : ℝ) ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  have hRpos : (R : ℝ) ≠ 0 := by positivity
  have hl := c.latency.coe_nonneg
  set x₁ := (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω r ∂P with hx₁
  set x₂ := (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω r ^ 2 ∂P with hx₂
  have hx₁0 : 0 ≤ x₁ :=
    mul_nonneg hRi (Finset.sum_nonneg fun r _ => integral_nonneg fun ω => hx ω r)
  have hx₂0 : 0 ≤ x₂ :=
    mul_nonneg hRi (Finset.sum_nonneg fun r _ => integral_nonneg fun ω => sq_nonneg _)
  set q := (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
    * ((1 + α) * ηg ^ 2 + (1 + α⁻¹) * x₂) with hq
  have hqn : 0 ≤ q := by
    have h2 := c.sync.coe_nonneg
    have h3 := c.tracking.coe_nonneg
    rw [hq]
    positivity
  -- the latency
  have hmean : ∀ ω, (R : ℝ)⁻¹ * ∑ r, (ηg + x ω r) = ηg + (R : ℝ)⁻¹ * ∑ r, x ω r := fun ω => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, inv_mul_cancel_left₀ hRpos]
  have hlati : Integrable (fun ω => (c.latency : ℝ) * (ηg + (R : ℝ)⁻¹ * ∑ r, x ω r)) P :=
    ((integrable_const ηg).add ((integrable_finsetSum _ fun r _ => hxi r).const_mul _)).const_mul _
  have hlat : ∫⁻ ω, ENNReal.ofReal ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (ηg + x ω r))) ∂P
      = ENNReal.ofReal ((c.latency : ℝ) * (ηg + x₁)) := by
    simp only [hmean]
    rw [← ofReal_integral_eq_lintegral_ofReal hlati (Eventually.of_forall fun ω =>
      mul_nonneg hl (add_nonneg hηg (mul_nonneg hRi (Finset.sum_nonneg fun r _ => hx ω r)))),
      integral_const_mul, integral_add (integrable_const ηg)
        ((integrable_finsetSum _ fun r _ => hxi r).const_mul _), integral_const_mul,
      integral_finsetSum _ fun r _ => hxi r]
    simp [hx₁]
  -- the quadratic costs
  have hpert := lintegral_framePerturb_second_moment_le P hR (quadWeights c) L_tgt Y
    (fun ω r _ => ηg + x ω r) 0 hε hα hY hηg x hx
    (fun ω r => (abs_of_nonneg (hη ω r)).le) hquad hxi hx2
  have hquadP : ∫⁻ ω, ENNReal.ofReal (framePerturb (quadWeights c) (Y ω) L_tgt
      (fun r _ => ηg + x ω r) 0) ∂P ≤ ENNReal.ofReal (ε * βq + q) := by
    refine hpert.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_left hβq hε.le
    have h2 : ((quadWeights c).latency : ℝ) = 0 := rfl
    have h3 : ((quadWeights c).sync : ℝ) = c.sync := rfl
    have h4 : ((quadWeights c).tracking : ℝ) = c.tracking := rfl
    rw [h2, h3, h4, zero_mul, add_zero]
    linarith
  have hmeasO : AEMeasurable
      (fun ω => ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (Y ω))) P :=
    hobj.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmeasL : AEMeasurable
      (fun ω => ENNReal.ofReal ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (ηg + x ω r)))) P := by
    simp only [hmean]
    exact hlati.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hεβ : 0 ≤ ε * βq := mul_nonneg hε.le (hq0.trans hβq)
  calc ∫⁻ ω, ENNReal.ofReal (cellFrameCost c L_tgt (Y ω) fun r => ηg + x ω r) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (Y ω))
          + (ENNReal.ofReal ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (ηg + x ω r)))
            + ENNReal.ofReal (framePerturb (quadWeights c) (Y ω) L_tgt
              (fun r _ => ηg + x ω r) 0))) ∂P := by
        refine lintegral_mono fun ω => ?_
        unfold cellFrameCost
        rw [framePerturb_eq_quad, add_comm (framePerturb (quadWeights c) _ _ _ _)]
        exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ENNReal.ofReal_add_le)
    _ = ENNReal.ofReal (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (Y ω) ∂P)
        + (ENNReal.ofReal ((c.latency : ℝ) * (ηg + x₁))
          + ∫⁻ ω, ENNReal.ofReal (framePerturb (quadWeights c) (Y ω) L_tgt
            (fun r _ => ηg + x ω r) 0) ∂P) := by
        rw [lintegral_add_left' hmeasO, lintegral_add_left' hmeasL, hlat,
          ofReal_integral_eq_lintegral_ofReal hobj (Eventually.of_forall hobj0)]
    _ ≤ ENNReal.ofReal β + (ENNReal.ofReal ((c.latency : ℝ) * (ηg + x₁))
          + ENNReal.ofReal (ε * βq + q)) :=
        add_le_add (ENNReal.ofReal_le_ofReal hβ) (add_le_add le_rfl hquadP)
    _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hl (add_nonneg hηg hx₁0)) (add_nonneg hεβ hqn),
          ← ENNReal.ofReal_add (hI0.trans hβ)
            (add_nonneg (mul_nonneg hl (add_nonneg hηg hx₁0)) (add_nonneg hεβ hqn))]
        congr 1
        unfold cellPerturb
        rw [← hq]
        ring

/-- Sums over the cells of a session of length `t`, the last one cut off, of numbers whose prefix
sums are at most `A k + B`. -/
private theorem sum_mul_cell_weights_le {W t A B : ℝ} (hW : 0 < W) (ht : 0 ≤ t) {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, ∑ e ∈ Finset.range k, f e ≤ A * k + B) :
    ∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), f e * min W (t - (e : ℝ) * W) ≤ A * t + B * W := by
  set N := ⌊t / W⌋₊ with hN
  have hN1 : (N : ℝ) * W ≤ t := (le_div_iff₀ hW).1 (Nat.floor_le (div_nonneg ht hW.le))
  have hN2 : t < ((N : ℝ) + 1) * W := (div_lt_iff₀ hW).1 (Nat.lt_floor_add_one _)
  have hfull : ∀ e ∈ Finset.range N, f e * min W (t - (e : ℝ) * W) = f e * W := fun e he => by
    have h1 : (e : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 he
    rw [min_eq_left (by nlinarith)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl hfull, ← Finset.sum_mul,
    min_eq_right (by linarith)]
  have h1 := hf N
  have h2 := hf (N + 1)
  rw [Finset.sum_range_succ] at h2
  push_cast at h2
  set S := ∑ e ∈ Finset.range N, f e with hS
  have hs0 : 0 ≤ t - N * W := by linarith
  have hs1 : 0 ≤ W - (t - N * W) := by linarith
  have e1 : S * W + f N * (t - N * W) = (W - (t - N * W)) * S + (t - N * W) * (S + f N) := by ring
  rw [e1]
  have h3 := mul_le_mul_of_nonneg_left h1 hs1
  have h4 := mul_le_mul_of_nonneg_left h2 hs0
  have e2 : (W - (t - N * W)) * (A * N + B) + (t - N * W) * (A * ((N : ℝ) + 1) + B)
      = A * t + B * W := by ring
  linarith

end CellCost

section CellMaster

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **Restart cost from expected costs of cells** (`alignedRenewalCost_le_of_cells`). Sessions start
at `tStart`, end at rate `lam`, and are cut into cells of length `W`. Let the frames of cell `e`
cost at most `B e` per second in expectation, and the outputs of a session of length `t` at most `o
e` per second of cell `e`, plus `o'`. If the prefix sums of `B e + o e` are at most `T k + T₀`, the
restart cost is at most `T (1 + a / W) + lam (T₀ (W + a) + a T + o')`, for a capture time of at most
`s + a` in `s` seconds. -/
theorem alignedRenewalCost_le_of_cells {P : Measure Ω} [IsProbabilityMeasure P] (hR : 0 < R)
    (c : Weights) (L_tgt : ℝ) {W a lam : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (hlam : 0 < lam)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (tStart : Ω → Time)
    (Y η : Ω → ℕ → Fin R → ℝ) {B o : ℕ → ℝ} {T T₀ o' : ℝ}
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (plays ω) c (tStart ω) t) P)
    (hY : ∀ ω e r, 0 ≤ Y ω e r) (hη : ∀ ω e r, 0 ≤ η ω e r)
    (hcell : ∀ e, AEMeasurable (fun ω => cellFrameCost c L_tgt (Y ω e) (η ω e)) P)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W (Y ω)
      (fun r n => η ω (epochOf (tStart ω) W ((world ω).source.capture n)) r))
    (htgt : ∀ᵐ ω ∂P, ∀ n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ (e : ℕ) (s : ℝ), 0 ≤ s →
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) s ≤ ENNReal.ofReal (s + a))
    (hB0 : ∀ e, 0 ≤ B e) (hB : ∀ e, ∫⁻ ω, ENNReal.ofReal (cellFrameCost c L_tgt (Y ω e) (η ω e)) ∂P
      ≤ ENNReal.ofReal (B e))
    (ho0 : ∀ e, 0 ≤ o e) (ho' : 0 ≤ o')
    (hout : ∀ t > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (plays ω) c (tStart ω) t ∂P
      ≤ ENNReal.ofReal
        ((∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), o e * min W (t - (e : ℝ) * W)) + o'))
    (hpre : ∀ k : ℕ, ∑ e ∈ Finset.range k, (B e + o e) ≤ T * k + T₀) (hT : 0 ≤ T) (hT0 : 0 ≤ T₀) :
    alignedRenewalCost lam P world plays tStart c
      ≤ ENNReal.ofReal (T * (1 + a / W) + lam * (T₀ * (W + a) + a * T + o')) := by
  have hstart0 : 0 ≤ T₀ * (W + a) + a * T + o' := by positivity
  have hrate0 : 0 ≤ T * (1 + a / W) := by positivity
  have hbound : ∀ t > 0, ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P
      ≤ ENNReal.ofReal (T₀ * (W + a) + a * T + o')
        + ENNReal.ofReal (T * (1 + a / W)) * ENNReal.ofReal t := by
    intro t ht
    set N := ⌊t / W⌋₊ with hN
    have hN1 : (N : ℝ) * W ≤ t :=
      (le_div_iff₀ hW).1 (Nat.floor_le (div_nonneg ht.le hW.le))
    have hN2 : t ≤ ((N + 1 : ℕ) : ℝ) * W := by
      push_cast
      exact ((div_lt_iff₀ hW).1 (Nat.lt_floor_add_one _)).le
    have hw0 : ∀ e ∈ Finset.range (N + 1), 0 ≤ min W (t - (e : ℝ) * W) := fun e he => by
      have h1 : (e : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
      exact le_min hW.le (by nlinarith)
    have hpath : ∀ᵐ ω ∂P, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t
        ≤ (∑ e ∈ Finset.range (N + 1), ENNReal.ofReal (cellFrameCost c L_tgt (Y ω e) (η ω e))
            * ENNReal.ofReal (min W (t - (e : ℝ) * W) + a))
          + alignedOutputAccrued (world ω) (plays ω) c (tStart ω) t := by
      filter_upwards [hlat, htgt, hspan] with ω h1 h2 h3
      refine (alignedAccruedCost_le_cells hR c hW hN2 (Y ω) (η ω) (hY ω) (hη ω) h1 h2).trans
        (add_le_add (Finset.sum_le_sum fun e he => ?_) le_rfl)
      exact mul_le_mul_right (h3 e _ (hw0 e he)) _
    have hBw : ∀ e ∈ Finset.range (N + 1), 0 ≤ B e * (min W (t - (e : ℝ) * W) + a) :=
      fun e he => mul_nonneg (hB0 e) (add_nonneg (hw0 e he) ha)
    have how : 0 ≤ (∑ e ∈ Finset.range (N + 1), o e * min W (t - (e : ℝ) * W)) + o' :=
      add_nonneg (Finset.sum_nonneg fun e he => mul_nonneg (ho0 e) (hw0 e he)) ho'
    calc ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P
        ≤ ∫⁻ ω, ((∑ e ∈ Finset.range (N + 1),
              ENNReal.ofReal (cellFrameCost c L_tgt (Y ω e) (η ω e))
              * ENNReal.ofReal (min W (t - (e : ℝ) * W) + a))
            + alignedOutputAccrued (world ω) (plays ω) c (tStart ω) t) ∂P := lintegral_mono_ae hpath
      _ = (∑ e ∈ Finset.range (N + 1),
              (∫⁻ ω, ENNReal.ofReal (cellFrameCost c L_tgt (Y ω e) (η ω e)) ∂P)
              * ENNReal.ofReal (min W (t - (e : ℝ) * W) + a))
            + ∫⁻ ω, alignedOutputAccrued (world ω) (plays ω) c (tStart ω) t ∂P := by
          rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun e _ =>
            (hcell e).ennreal_ofReal.mul_const _), lintegral_finsetSum' _ fun e _ =>
              (hcell e).ennreal_ofReal.mul_const _]
          congr 1
          exact Finset.sum_congr rfl fun e _ => lintegral_mul_const'' _ (hcell e).ennreal_ofReal
      _ ≤ (∑ e ∈ Finset.range (N + 1), ENNReal.ofReal (B e * (min W (t - (e : ℝ) * W) + a)))
            + ENNReal.ofReal
              ((∑ e ∈ Finset.range (N + 1), o e * min W (t - (e : ℝ) * W)) + o') := by
          refine add_le_add (Finset.sum_le_sum fun e he => ?_) (hout t ht)
          rw [ENNReal.ofReal_mul (hB0 e)]
          exact mul_le_mul_left (hB e) _
      _ = ENNReal.ofReal ((∑ e ∈ Finset.range (N + 1), B e * (min W (t - (e : ℝ) * W) + a))
            + ((∑ e ∈ Finset.range (N + 1), o e * min W (t - (e : ℝ) * W)) + o')) := by
          rw [← ENNReal.ofReal_sum_of_nonneg hBw,
            ← ENNReal.ofReal_add (Finset.sum_nonneg hBw) how]
      _ ≤ ENNReal.ofReal ((T₀ * (W + a) + a * T + o') + T * (1 + a / W) * t) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := sum_mul_cell_weights_le hW ht.le (f := fun e => B e + o e) hpre
          rw [← hN] at h1
          have h2 := hpre (N + 1)
          have h3 : ∑ e ∈ Finset.range (N + 1), B e ≤ ∑ e ∈ Finset.range (N + 1), (B e + o e) :=
            Finset.sum_le_sum fun e _ => by linarith [ho0 e]
          have h4 : (N : ℝ) ≤ t / W := (le_div_iff₀ hW).2 hN1
          have e1 : (∑ e ∈ Finset.range (N + 1), B e * (min W (t - (e : ℝ) * W) + a))
              + ((∑ e ∈ Finset.range (N + 1), o e * min W (t - (e : ℝ) * W)) + o')
              = (∑ e ∈ Finset.range (N + 1), (B e + o e) * min W (t - (e : ℝ) * W))
                + a * (∑ e ∈ Finset.range (N + 1), B e) + o' := by
            rw [Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun e _ => by ring
          rw [e1]
          push_cast at h2
          have h5 := mul_le_mul_of_nonneg_left (h3.trans h2) ha
          have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha hT)
          have e2 : T * (1 + a / W) * t = T * t + a * T * (t / W) := by ring
          rw [e2]
          nlinarith
      _ = ENNReal.ofReal (T₀ * (W + a) + a * T + o')
            + ENNReal.ofReal (T * (1 + a / W)) * ENNReal.ofReal t := by
          rw [ENNReal.ofReal_add hstart0 (mul_nonneg hrate0 ht.le), ENNReal.ofReal_mul hrate0]
  refine (alignedRenewalCost_le_of_expected_transient hlam hmeas hbound).trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_add (mul_nonneg hlam.le hstart0) hrate0,
    add_comm]

/-- **The long-run cost from the costs of cells** (`cost_le_limsup_cells`): if the cost accrued over
`M` cells from `t₀` is at most `W` times the sum of the cells' numbers `x e`, up to a constant, the
long-run cost is at most the limit superior of their averages. -/
theorem cost_le_limsup_cells (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    {t₀ W : ℝ} (hW : 0 < W) (hfin : w.accruedCost plays c t₀ ≠ ⊤) (x : ℕ → ℝ≥0∞) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hacc : ∀ M : ℕ, w.alignedAccruedCost plays c t₀ ((M : ℝ) * W)
      ≤ (∑ e ∈ Finset.range M, x e) * ENNReal.ofReal W + B) :
    w.cost plays c ≤ limsup (fun M : ℕ => (∑ e ∈ Finset.range M, x e) / M) atTop := by
  set ℓ := limsup (fun M : ℕ => (∑ e ∈ Finset.range M, x e) / M) atTop with hℓ
  by_cases htop : ℓ = ⊤
  · rw [htop]
    exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine cost_le_of_aligned_epoch_rate w plays c hW ENNReal.toReal_nonneg hfin fun ε hε => ?_
  have hK0 : 0 ≤ ℓ.toReal := ENNReal.toReal_nonneg
  have hlt : ℓ < ENNReal.ofReal (ℓ.toReal + ε / 2) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have h1 := (eventually_lt_of_limsup_lt hlt).exists_forall_of_atTop
  obtain ⟨M₀, hM₀⟩ := h1
  have hBR : ∀ᶠ M : ℕ in atTop, B.toReal ≤ ε / 2 * (((M + 1 : ℕ) : ℝ) * W) := by
    have ht : Tendsto (fun M : ℕ => ε / 2 * (((M + 1 : ℕ) : ℝ) * W)) atTop atTop :=
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        hW).const_mul_atTop (by linarith)
    exact ht.eventually_ge_atTop _
  filter_upwards [hBR, eventually_ge_atTop M₀] with M hM1 hM2
  have h2 := hM₀ (M + 1) (by omega)
  have hM0 : ((M + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  have h3 : ∑ e ∈ Finset.range (M + 1), x e
      ≤ ENNReal.ofReal (ℓ.toReal + ε / 2) * ((M + 1 : ℕ) : ℝ≥0∞) :=
    (ENNReal.div_le_iff hM0 (ENNReal.natCast_ne_top _)).1 h2.le
  calc w.alignedAccruedCost plays c t₀ (((M + 1 : ℕ) : ℝ) * W)
      ≤ (∑ e ∈ Finset.range (M + 1), x e) * ENNReal.ofReal W + B := hacc (M + 1)
    _ ≤ ENNReal.ofReal (ℓ.toReal + ε / 2) * ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal W
          + ENNReal.ofReal (ε / 2 * (((M + 1 : ℕ) : ℝ) * W)) := by
        refine add_le_add (mul_le_mul_left h3 _) ?_
        rw [← ENNReal.ofReal_toReal hB]
        exact ENNReal.ofReal_le_ofReal hM1
    _ = ENNReal.ofReal ((ℓ.toReal + ε) * (((M + 1 : ℕ) : ℝ) * W)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1
        ring

end CellMaster

section LevelShift

variable {R : ℕ}

/-- Levels cut off at zero cost at most the levels themselves, plus the latency weight of what was
cut off: they are no farther apart, and no farther from the target latency. -/
private theorem coupledObj_max_zero_le (c : Weights) {L_tgt : ℝ} (hL : 0 ≤ L_tgt)
    (y : Fin R → ℝ) :
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => max (y r) 0)
      ≤ coupledObj R c L_tgt (fun _ _ => 0) y
        + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, max (-y r) 0) := by
  have hRi : (0 : ℝ) ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  have hvar : Optimal.V2.varFin (fun r => max (y r) 0) ≤ Optimal.V2.varFin y := by
    refine (varFin_le_meanSq _ (max (Optimal.V2.meanFin y) 0)).trans ?_
    unfold Optimal.V2.varFin
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hRi
    rw [← sq_abs, ← sq_abs (y r - Optimal.V2.meanFin y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _) 2
  have hterm : ∀ r, Optimal.V2.levelPenalty c L_tgt (max (y r) 0)
      ≤ Optimal.V2.levelPenalty c L_tgt (y r) + (c.latency : ℝ) * max (-y r) 0 := fun r => by
    unfold Optimal.V2.levelPenalty
    have ht := c.tracking.coe_nonneg
    rcases le_total 0 (y r) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      linarith
    · rw [max_eq_right h, max_eq_left (by linarith)]
      have h3 : (0 - L_tgt) ^ 2 ≤ (y r - L_tgt) ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 ht
      linarith
  unfold coupledObj
  simp only [add_zero]
  have h5 := mul_le_mul_of_nonneg_left hvar c.sync.coe_nonneg
  have h6 : (R : ℝ)⁻¹ * ∑ r, Optimal.V2.levelPenalty c L_tgt (max (y r) 0)
      ≤ (R : ℝ)⁻¹ * ∑ r, (Optimal.V2.levelPenalty c L_tgt (y r) + (c.latency : ℝ) * max (-y r) 0) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm r) hRi
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at h6
  have e : (R : ℝ)⁻¹ * ((c.latency : ℝ) * ∑ r, max (-y r) 0)
      = (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, max (-y r) 0) := by ring
  rw [e] at h6
  linarith

/-- The cost of a shift does not depend on its sign. -/
private theorem shiftCost_neg (c : Weights) (x : Fin R → ℝ) :
    Optimal.V2.shiftCost c (fun r => -x r)
      = Optimal.V2.shiftCost c x := by
  have hm : Optimal.V2.meanFin (fun r => -x r) = -Optimal.V2.meanFin x := by
    simp [Optimal.V2.meanFin, Finset.sum_neg_distrib]
  unfold Optimal.V2.shiftCost Optimal.V2.varFin
  rw [hm]
  have h1 : ∀ r, (-x r - -Optimal.V2.meanFin x) ^ 2 = (x r - Optimal.V2.meanFin x) ^ 2 :=
    fun r => by ring
  simp only [h1, neg_sq]

private theorem continuous_coupledObj (c : Weights) (L_tgt : ℝ) :
    Continuous fun L : Fin R → ℝ => coupledObj R c L_tgt (fun _ _ => 0) L := by
  unfold coupledObj Optimal.V2.varFin Optimal.V2.meanFin Optimal.V2.levelPenalty
  fun_prop

private theorem continuous_cellFrameCost (c : Weights) (L_tgt : ℝ) :
    Continuous fun p : (Fin R → ℝ) × (Fin R → ℝ) => cellFrameCost c L_tgt p.1 p.2 := by
  unfold cellFrameCost coupledObj framePerturb syncPerturb Optimal.V2.varFin Optimal.V2.meanFin
    Optimal.V2.levelPenalty
  fun_prop

variable {Ω : Type} [MeasurableSpace Ω]

private theorem aemeasurable_cellFrameCost {P : Measure Ω} (c : Weights) (L_tgt : ℝ)
    {Y η : Ω → Fin R → ℝ} (hY : ∀ r, AEMeasurable (fun ω => Y ω r) P)
    (hη : ∀ r, AEMeasurable (fun ω => η ω r) P) :
    AEMeasurable (fun ω => cellFrameCost c L_tgt (Y ω) (η ω)) P := by
  have hm : Measurable fun p : (Fin R → ℝ) × (Fin R → ℝ) => cellFrameCost c L_tgt p.1 p.2 :=
    (continuous_cellFrameCost c L_tgt).measurable
  have hp : AEMeasurable (fun ω => (Y ω, η ω)) P :=
    (aemeasurable_pi_iff.2 hY).prodMk (aemeasurable_pi_iff.2 hη)
  have h := hm.comp_aemeasurable hp
  simpa only [Function.comp_def] using h

/-- **The expected cost of levels shifted by the asymmetry** (`expected_coupledObj_shifted_le`). Let
the levels `L ≥ 0` be played with latency `L - s` (or zero, if that is negative), for a shift `s` of
mean zero whose cost has mean at most `S`. The expected cost of the latencies is at most that of the
levels, plus `S + 2 √(V S)`, where `V` bounds the fluctuation of the levels around a fixed vector
`Ldet`, plus the latency weight times `N`, the mean of what the shift exceeds the levels by. The
levels may depend on the shift. -/
theorem expected_coupledObj_shifted_le (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R)
    (c : Weights) {L_tgt : ℝ} (hLt : 0 ≤ L_tgt) (Ldet : Fin R → ℝ) (L s : Ω → Fin R → ℝ)
    {S V N : ℝ} (hL : ∀ ω r, 0 ≤ L ω r) (hLm : ∀ r, AEMeasurable (fun ω => L ω r) P)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hs : ∀ r, Integrable (fun ω => s ω r) P)
    (hshift : Integrable (fun ω => Optimal.V2.shiftCost c (s ω)) P)
    (hmean : ∀ r, ∫ ω, s ω r ∂P = 0)
    (hS : ∫ ω, Optimal.V2.shiftCost c (s ω) ∂P ≤ S)
    (hV : ∫ ω, syncCost c (fun r => L ω r - Ldet r) ∂P
      + ∫ ω, trackShiftCost c (fun r => L ω r - Ldet r) ∂P ≤ V)
    (hN : ∫ ω, (R : ℝ)⁻¹ * ∑ r, max (s ω r - L ω r) 0 ∂P ≤ N) :
    Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => max (L ω r - s ω r) 0)) P
      ∧ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => max (L ω r - s ω r) 0) ∂P
        ≤ ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P
          + (S + 2 * Real.sqrt (V * S) + (c.latency : ℝ) * N) := by
  set δ : Ω → Fin R → ℝ := fun ω r => -s ω r with hδ
  have hδi : ∀ r, Integrable (fun ω => δ ω r) P := fun r => (hs r).neg
  have hδshift : Integrable (fun ω => Optimal.V2.shiftCost c (δ ω)) P := by
    simpa only [hδ, shiftCost_neg] using hshift
  have hδmean : ∀ r, ∫ ω, δ ω r ∂P = 0 := fun r => by
    simp only [hδ, integral_neg, hmean r, neg_zero]
  have hδS : ∫ ω, Optimal.V2.shiftCost c (δ ω) ∂P ≤ S := by
    simpa only [hδ, shiftCost_neg] using hS
  have hδm : ∀ r, AEMeasurable (fun ω => δ ω r) P := fun r =>
    (hδi r).aestronglyMeasurable.aemeasurable
  -- the levels plus the shift
  have hsum := integrable_coupledObj_add_shift hR c L_tgt L δ hL hLm hobj hδi hδshift
  have hcs := expected_coupledObj_add_shift_centered_le P hR c L_tgt Ldet L δ hL hLm hobj hδi
    hδshift hδmean
  have hsplit : ∫ ω, syncCost c (δ ω) ∂P + ∫ ω, trackShiftCost c (δ ω) ∂P
      = ∫ ω, Optimal.V2.shiftCost c (δ ω) ∂P :=
    (integral_add (integrable_syncCost_of_shiftCost c hδm hδshift)
      (integrable_trackShiftCost_of_shiftCost c hδm hδshift)).symm
  set a := ∫ ω, syncCost c (fun r => L ω r - Ldet r) ∂P with ha
  set b := ∫ ω, trackShiftCost c (fun r => L ω r - Ldet r) ∂P with hb
  set sa := ∫ ω, syncCost c (δ ω) ∂P with hsa
  set sb := ∫ ω, trackShiftCost c (δ ω) ∂P with hsb
  have ha0 : 0 ≤ a := integral_nonneg fun ω => syncCost_nonneg c _
  have hb0 : 0 ≤ b := integral_nonneg fun ω => trackShiftCost_nonneg c _
  have hsa0 : 0 ≤ sa := integral_nonneg fun ω => syncCost_nonneg c _
  have hsb0 : 0 ≤ sb := integral_nonneg fun ω => trackShiftCost_nonneg c _
  have hcross : Real.sqrt (a * sa) + Real.sqrt (b * sb) ≤ Real.sqrt (V * S) := by
    refine le_trans ?_ (Real.sqrt_le_sqrt (mul_le_mul hV (hsplit.le.trans hδS)
      (add_nonneg hsa0 hsb0) ((add_nonneg ha0 hb0).trans hV)))
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.sqrt_mul ha0, Real.sqrt_mul hb0]
    have e1 := Real.sq_sqrt ha0
    have e2 := Real.sq_sqrt hb0
    have e3 := Real.sq_sqrt hsa0
    have e4 := Real.sq_sqrt hsb0
    nlinarith [sq_nonneg (Real.sqrt a * Real.sqrt sb - Real.sqrt b * Real.sqrt sa)]
  -- the cut-off at zero
  have hneg : Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, max (s ω r - L ω r) 0) P := by
    refine (integrable_finsetSum _ fun r _ => ?_).const_mul _
    refine (hs r).norm.mono' (((hs r).aestronglyMeasurable.aemeasurable.sub (hLm r)).max
      aemeasurable_const).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (s ω r), hL ω r]) (abs_nonneg _)
  have hpt : ∀ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => max (L ω r - s ω r) 0)
      ≤ coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r)
        + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, max (s ω r - L ω r) 0) := fun ω => by
    have h := coupledObj_max_zero_le c hLt (fun r => L ω r - s ω r)
    simp only [neg_sub] at h
    simpa only [hδ, ← sub_eq_add_neg] using h
  have hdom : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r)
      + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, max (s ω r - L ω r) 0)) P := hsum.add (hneg.const_mul _)
  have hmeas : AEMeasurable
      (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => max (L ω r - s ω r) 0)) P :=
    (continuous_coupledObj c L_tgt).measurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun r =>
      ((hLm r).sub (hs r).aestronglyMeasurable.aemeasurable).max aemeasurable_const)
  have hint : Integrable
      (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => max (L ω r - s ω r) 0)) P := by
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (coupledObj_zero_nonneg c L_tgt _ fun r => le_max_right _ _)]
    exact hpt ω
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_add hsum (hneg.const_mul _), integral_const_mul]
  have hlN := mul_le_mul_of_nonneg_left hN c.latency.coe_nonneg
  linarith

end LevelShift

/-! ## Section 4: run packages and the cost of the algorithm -/

section RunPackages

variable {H : Type} {R : ℕ}

/-- **The numbers of a run package** (`RunBudget`). -/
structure RunBudget where
  /-- The length of a cell of true time. -/
  W : ℝ
  /-- The error of the latencies of the played segments (`PlayedSegment`). -/
  err : ℝ
  /-- The roughness of a sample of a played segment. -/
  rough : ℝ
  /-- The roughness that a played segment adds once. -/
  edge : ℝ
  /-- The distance of the latencies of the segments from those of the cell. -/
  β : ℝ
  /-- What the latency drops by at a good resume. -/
  ΔL : ℝ
  /-- The weight of the cross term of levels and errors, in the synchronization and the tracking
  cost. -/
  young : ℝ
  /-- The weight of the cross term of small and large errors. -/
  young' : ℝ
  /-- The weight of the cross term of the levels and the asymmetry shift. -/
  cross : ℝ
  /-- The mean of the excess of the latency errors, on average over the cells. -/
  x₁ : ℝ
  /-- What the first cells add to it. -/
  x₁₀ : ℝ
  /-- The mean square of the excess, on average over the cells. -/
  x₂ : ℝ
  /-- What the first cells add to it. -/
  x₂₀ : ℝ
  /-- The expected cost per second of the levels and outputs of a cell, on average. -/
  U : ℝ
  /-- What the first cells add to it. -/
  U₀ : ℝ
  /-- The expected synchronization and tracking cost of the levels of a cell per second, on
  average. -/
  Uq : ℝ
  /-- What the first cells add to it. -/
  Uq₀ : ℝ
  /-- The cost of the asymmetry shift. -/
  S : ℝ
  /-- The output cost at the boundaries of a session. -/
  o' : ℝ

/-- The latency error of the tracked samples of a run package (`goodErr`). -/
def RunBudget.latErr (b : RunBudget) (m : Told H R) (u : ℝ) : ℝ :=
  goodErr m u b.err b.β

/-- What the latency drops by at a good resume of a run package (`drop_le_of_good_resume`). -/
def RunBudget.drop (b : RunBudget) : ℝ :=
  b.ΔL + 2 * b.err

/-- What the asymmetry shift adds to the cost of the levels. -/
def RunBudget.shift (b : RunBudget) : ℝ :=
  (1 + b.cross⁻¹) * b.S

/-- **The expected cost of a cell per second**, on average over the cells: of its levels and outputs
and the asymmetry shift, of the cross term of levels and errors, which the latency does not have,
and of the errors. -/
def RunBudget.perCell (b : RunBudget) (m : Told H R) (c : Weights) (u : ℝ) : ℝ :=
  b.U + b.shift + b.young * (b.Uq + b.shift)
    + cellPerturb c b.young b.young' (b.latErr m u) b.x₁ b.x₂

/-- What the first cells add to `RunBudget.perCell`. -/
def RunBudget.perCell₀ (b : RunBudget) (m : Told H R) (c : Weights) (u : ℝ) : ℝ :=
  b.U₀ + b.young * b.Uq₀
    + (cellPerturb c b.young b.young' (b.latErr m u) b.x₁₀ b.x₂₀
      - cellPerturb c b.young b.young' (b.latErr m u) 0 0)

/-- **The cost rate of a run package**: the cost of a cell, times `1 + a / W` for the capture time
`a = e^κ / rate` that a cell of length `W` may exceed its length by. -/
def RunBudget.rate (b : RunBudget) (m : Told H R) (c : Weights) (u : ℝ) : ℝ :=
  b.perCell m c u * (1 + Real.exp m.clockTolerance / m.rate / b.W)

/-- **The cost of a start of a run package**, charged once per session. -/
def RunBudget.start (b : RunBudget) (m : Told H R) (c : Weights) (u : ℝ) : ℝ :=
  b.perCell₀ m c u * (b.W + Real.exp m.clockTolerance / m.rate)
    + Real.exp m.clockTolerance / m.rate * b.perCell m c u + b.o'

/-- **The numbers of a run package fit** (`RunBudget.Valid`). -/
structure RunBudget.Valid (b : RunBudget) (u : ℝ) : Prop where
  /-- Cells have positive length. -/
  W_pos : 0 < b.W
  /-- The errors are not negative. -/
  err_nonneg : 0 ≤ b.err ∧ 0 ≤ b.β ∧ 0 ≤ b.ΔL
  /-- The roughness is not negative. -/
  rough_nonneg : 0 ≤ b.rough ∧ 0 ≤ b.edge
  /-- The costs are not negative. -/
  cost_nonneg : 0 ≤ b.U ∧ 0 ≤ b.U₀ ∧ 0 ≤ b.S ∧ 0 ≤ b.o'
  /-- The quadratic costs are not negative. -/
  quad_nonneg : 0 ≤ b.Uq ∧ 0 ≤ b.Uq₀
  /-- The excess is not negative. -/
  excess_nonneg : 0 ≤ b.x₁ ∧ 0 ≤ b.x₁₀ ∧ 0 ≤ b.x₂ ∧ 0 ≤ b.x₂₀
  /-- The weights of the cross terms are positive. -/
  young_pos : 0 < b.young ∧ 0 < b.young' ∧ 0 < b.cross
  /-- The speed bound is zero or more and below one. -/
  speed : 0 ≤ u ∧ u < 1

/-- The latency error in a good cell is not negative. -/
theorem RunBudget.Valid.latErr_nonneg {b : RunBudget} {u : ℝ} (hb : b.Valid u) (m : Told H R) :
    0 ≤ b.latErr m u := by
  obtain ⟨he, hβ, -⟩ := hb.err_nonneg
  have h3 : 0 ≤ frameErr m u := by
    refine div_nonneg ?_ m.rate_pos.le
    have h4 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
      Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
    have h5 := mul_nonneg hb.speed.1 (Real.exp_pos m.clockTolerance).le
    linarith
  unfold RunBudget.latErr goodErr
  linarith

private theorem cellPerturb_nonneg (c : Weights) {ε α ηg x₁ x₂ : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hηg : 0 ≤ ηg) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) : 0 ≤ cellPerturb c ε α ηg x₁ x₂ := by
  have h1 := c.latency.coe_nonneg
  have h2 := c.sync.coe_nonneg
  have h3 := c.tracking.coe_nonneg
  unfold cellPerturb
  positivity

/-- A cross term, split by a weight. -/
private theorem two_mul_sqrt_le {V S θ : ℝ} (hV : 0 ≤ V) (hS : 0 ≤ S) (hθ : 0 < θ) :
    2 * Real.sqrt (V * S) ≤ θ * V + θ⁻¹ * S := by
  have h1 : Real.sqrt (V * S) = Real.sqrt (θ * V) * Real.sqrt (θ⁻¹ * S) := by
    rw [← Real.sqrt_mul (mul_nonneg hθ.le hV)]
    congr 1
    field_simp
  have h2 := Real.sq_sqrt (mul_nonneg hθ.le hV)
  have h3 := Real.sq_sqrt (mul_nonneg (inv_pos.2 hθ).le hS)
  rw [h1]
  nlinarith [sq_nonneg (Real.sqrt (θ * V) - Real.sqrt (θ⁻¹ * S))]

/-- The cost of errors is affine in the moments of the excess. -/
private theorem cellPerturb_affine (c : Weights) (ε α ηg x₁ x₂ : ℝ) :
    cellPerturb c ε α ηg x₁ x₂ = cellPerturb c ε α ηg 0 0 + ((c.latency : ℝ) * x₁
      + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) * (1 + α⁻¹) * x₂) := by
  unfold cellPerturb
  ring

/-- The capture time of the frames captured in `t` seconds is at most `t` plus a frame. -/
private theorem alignedFrameSpan_le {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (t₀ t : Time) :
    alignedFrameSpan w t₀ t ≤ ENNReal.ofReal (t + Real.exp m.clockTolerance / m.rate) := by
  classical
  have hex : ∀ T : Time, ∃ n, T ≤ w.source.capture n := fun T => by
    obtain ⟨x, hx⟩ := exists_captured_eq hw hd T
    refine ⟨⌈x⌉₊, ?_⟩
    rw [← hx]
    have h := devices_captured_sub_bounds hw hd (Nat.le_ceil x)
    have hc : w.captured ((⌈x⌉₊ : ℕ) : ℝ) = w.source.capture ⌈x⌉₊ := by simp [World.captured]
    rw [hc] at h
    have h2 : 0 ≤ ((⌈x⌉₊ : ℝ) - x) * (Real.exp (-m.clockTolerance) / m.rate) :=
      mul_nonneg (sub_nonneg.2 (Nat.le_ceil x)) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
    linarith [h.1]
  set a := Nat.find (hex t₀) with ha
  set b := Nat.find (hex (t₀ + t)) with hb
  have hlt : ∀ T n, w.source.capture n < T ↔ n < Nat.find (hex T) := fun T n => by
    constructor
    · intro h
      by_contra hge
      have h1 := Nat.find_spec (hex T)
      have h2 := w.source.capture_strictMono.monotone (not_lt.1 hge)
      linarith
    · exact fun h => not_le.1 (Nat.find_min (hex T) h)
  have hsum : alignedFrameSpan w t₀ t = ∑ n ∈ Finset.Ico a b,
      ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
    unfold alignedFrameSpan alignedFrameAccrued World.accruedFrames World.framesFrom
    rw [tsum_eq_sum (s := Finset.Ico a b) fun n hn => by
      split_ifs with h1 h2
      · exact absurd (Finset.mem_Ico.2 ⟨not_lt.1 (mt (hlt t₀ n).2 (not_lt.2 h2)),
          (hlt (t₀ + t) n).1 h1⟩) hn
      · simp
      · rfl]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
    have h3 : w.source.capture n < t₀ + t := (hlt (t₀ + t) n).2 h2
    have h4 : t₀ ≤ w.source.capture n := not_lt.1 (mt (hlt t₀ n).1 (not_lt.2 h1))
    simp [h3, h4]
  rw [hsum]
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    exact zero_le
  · rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
      sub_nonneg.2 (w.source.capture_strictMono (Nat.lt_succ_self n)).le,
      Finset.sum_Ico_sub (f := w.source.capture) hab.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t₀ ≤ w.source.capture a := Nat.find_spec (hex t₀)
    have h2 : w.source.capture (b - 1) < t₀ + t := (hlt (t₀ + t) (b - 1)).2 (by omega)
    have h3 := (devices_capture_succ_bounds hw hd (b - 1)).2
    rw [show b - 1 + 1 = b by omega] at h3
    linarith

variable [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {Wd : Ω → World H R}

/-- **What is needed of the runs of the algorithm** (`RunPackage`), in the worlds `Wd ω` built from
the draws `D ω`, for sessions that start at `tStart ω` and are cut into cells of length `b.W`. In
cell `e` speaker `r` plays at the level `L ω e r` minus its asymmetry shift: the algorithm's level
minus a sample period (`ClampedSegment.playedSegment`). `x ω e r` is the excess of its latency
error, for what the estimates or the delivery around the cell spoil; `C ω` counts the samples; `o
e`, `U e` and `Uq e` bound the output cost of the cell, the cost of its levels and outputs, and the
synchronization and tracking cost of its levels. -/
structure RunPackage (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (P : Measure Ω) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (b : RunBudget) (tStart : Ω → Time) (L x : Ω → ℕ → Fin R → ℝ)
    (C : Ω → PlayoutCounts R) (Ldet : Fin R → ℝ) (U Uq o : ℕ → ℝ) : Prop where
  /-- The start of the session is measurable, and finitely much accrues before it. -/
  start : AEMeasurable tStart P ∧ ∀ᵐ ω ∂P, (Wd ω).accruedCost
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) c (tStart ω) ≠ ⊤
  /-- The run tracks the levels, minus the asymmetry shift, up to the excess. -/
  playout : ∀ᵐ ω ∂P, ∃ hd : (D ω).Regular f, PlayoutRun (hW ω) hd la c u adaptTime (C ω) b.err
    b.rough b.edge b.β b.ΔL (tStart ω) b.W
    (fun e r => L ω e r - measuredShift m f (D ω).edgeSplits (m.host r)) (x ω)
  /-- The levels are not negative, and measurable, with integrable cost. -/
  level : (∀ ω e r, 0 ≤ L ω e r) ∧ (∀ e r, AEMeasurable (fun ω => L ω e r) P)
    ∧ ∀ e, Integrable (fun ω => coupledObj R c m.targetLatency (fun _ _ => 0) (L ω e)) P
  /-- The cost of the levels and the outputs of a cell, with the weighted cost of the levels'
  fluctuation around a fixed vector and that of what the shift exceeds the levels by. -/
  cost : ∀ e, 0 ≤ o e ∧ ∫ ω, coupledObj R c m.targetLatency (fun _ _ => 0) (L ω e) ∂P + o e
    + b.cross * (∫ ω, syncCost c (fun r => L ω e r - Ldet r) ∂P
      + ∫ ω, trackShiftCost c (fun r => L ω e r - Ldet r) ∂P)
    + (c.latency : ℝ) * ∫ ω, (R : ℝ)⁻¹ * ∑ r,
      max (measuredShift m f (D ω).edgeSplits (m.host r) - L ω e r) 0 ∂P ≤ U e
  /-- The average cost over the first cells. -/
  cost_avg : ∀ k : ℕ, ∑ e ∈ Finset.range k, U e ≤ b.U * k + b.U₀
  /-- The synchronization and tracking cost of the levels of a cell, with the weighted cost of the
  levels' fluctuation. The bound `U e` of `cost` can serve as `Uq e`. -/
  quad : ∀ e, ∫ ω, coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0) (L ω e) ∂P
    + b.cross * (∫ ω, syncCost c (fun r => L ω e r - Ldet r) ∂P
      + ∫ ω, trackShiftCost c (fun r => L ω e r - Ldet r) ∂P) ≤ Uq e
  /-- The average of these costs over the first cells. -/
  quad_avg : ∀ k : ℕ, ∑ e ∈ Finset.range k, Uq e ≤ b.Uq * k + b.Uq₀
  /-- The excess is not negative, with integrable square. -/
  excess : (∀ ω e r, 0 ≤ x ω e r) ∧ ∀ e r, Integrable (fun ω => x ω e r) P
    ∧ Integrable (fun ω => x ω e r ^ 2) P
  /-- The moments of the excess over the first cells. -/
  excess_avg : ∀ k : ℕ,
    ∑ e ∈ Finset.range k, (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ∂P ≤ b.x₁ * k + b.x₁₀
      ∧ ∑ e ∈ Finset.range k, (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ^ 2 ∂P ≤ b.x₂ * k + b.x₂₀
  /-- The expected output cost of a session. -/
  out : ∀ t > 0, ∫⁻ ω, ENNReal.ofReal ((C ω).output m c b.drop b.rough b.edge t) ∂P
    ≤ ENNReal.ofReal
      ((∑ e ∈ Finset.range (⌊t / b.W⌋₊ + 1), o e * min b.W (t - (e : ℝ) * b.W)) + b.o')

/-- The latencies of cell `e`: the levels minus the asymmetry shift, or zero. -/
def cellPlayLatency (m : Told H R) (f : Member m) (D : Ω → Draw H R) (L : Ω → ℕ → Fin R → ℝ)
    (ω : Ω) (e : ℕ) (r : Fin R) : ℝ :=
  max (L ω e r - measuredShift m f (D ω).edgeSplits (m.host r)) 0

/-- The latency error of cell `e`. -/
def cellErr (m : Told H R) (u : ℝ) (b : RunBudget) (x : Ω → ℕ → Fin R → ℝ) (ω : Ω) (e : ℕ)
    (r : Fin R) : ℝ :=
  b.latErr m u + x ω e r

/-- The bound of the expected cost of the frames of cell `e`, per second. -/
private def frameBound (m : Told H R) (c : Weights) (u : ℝ) (b : RunBudget) (P : Measure Ω)
    (x : Ω → ℕ → Fin R → ℝ) (U Uq o : ℕ → ℝ) (e : ℕ) : ℝ :=
  (U e - o e + b.shift) + b.young * (Uq e + b.shift)
    + cellPerturb c b.young b.young' (b.latErr m u)
      ((R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ∂P) ((R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ^ 2 ∂P)

omit [Fintype H] [DecidableEq H] in
/-- The cost of levels without the latency is at most that with it. -/
private theorem coupledObj_quadWeights_le (c : Weights) (L_tgt : ℝ) {L : Fin R → ℝ}
    (hL : ∀ r, 0 ≤ L r) : coupledObj R (quadWeights c) L_tgt (fun _ _ => 0) L
      ≤ coupledObj R c L_tgt (fun _ _ => 0) L := by
  unfold coupledObj Optimal.V2.levelPenalty quadWeights
  simp only [NNReal.coe_zero, zero_mul, zero_add, add_zero]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg R)))
  have := mul_nonneg c.latency.coe_nonneg (hL r)
  linarith

/-- The expected cost of the latencies of a cell, and their synchronization and tracking cost. -/
private theorem RunPackage.level_le {hW : ∀ ω, Devices m f (D ω) (Wd ω)} {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {b : RunBudget} {tStart : Ω → Time} {L x : Ω → ℕ → Fin R → ℝ}
    {C : Ω → PlayoutCounts R} {Ldet : Fin R → ℝ} {U Uq o : ℕ → ℝ}
    (hD : Prior m f P D) (hR : 0 < R) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax)
    (hb : b.Valid u)
    (hS : ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ≤ ENNReal.ofReal b.S)
    (hpkg : RunPackage hW P la c u adaptTime b tStart L x C Ldet U Uq o) (e : ℕ) :
    (Integrable (fun ω => coupledObj R c m.targetLatency (fun _ _ => 0)
          (cellPlayLatency m f D L ω e)) P
        ∧ ∫ ω, coupledObj R c m.targetLatency (fun _ _ => 0) (cellPlayLatency m f D L ω e) ∂P
          ≤ U e - o e + b.shift)
      ∧ Integrable (fun ω => coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0)
          (cellPlayLatency m f D L ω e)) P
        ∧ ∫ ω, coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0)
          (cellPlayLatency m f D L ω e) ∂P ≤ Uq e + b.shift := by
  have hprob : IsProbabilityMeasure P := hD.prob
  obtain ⟨h1, h2, h3, -⟩ := measuredBlue_shiftCost_le hD c hR hex hk0 hk hkk
  simp_rw [← shiftCost_eq] at h2 h3
  obtain ⟨hLnn, hLm, hLint⟩ := hpkg.level
  have hSint : ∫ ω, Optimal.V2.shiftCost c
      (fun r => measuredShift m f (D ω).edgeSplits (m.host r)) ∂P ≤ b.S := by
    have h4 := ofReal_integral_eq_lintegral_ofReal h2
      (Eventually.of_forall fun ω => shiftCost_nonneg c _)
    exact (ENNReal.ofReal_le_ofReal_iff hb.cost_nonneg.2.2.1).1 (h4.le.trans (h3.trans hS))
  have hLquad : Integrable (fun ω => coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0)
      (L ω e)) P := by
    refine (hLint e).mono' ((continuous_coupledObj (quadWeights c)
      m.targetLatency).measurable.comp_aemeasurable
        (aemeasurable_pi_iff.2 (hLm e))).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (coupledObj_zero_nonneg _ _ _ (hLnn ω e))]
    exact coupledObj_quadWeights_le c m.targetLatency (hLnn ω e)
  obtain ⟨hYint, hYle⟩ := expected_coupledObj_shifted_le P hR c m.targetLatency_nonneg Ldet
    (fun ω => L ω e) (fun ω r => measuredShift m f (D ω).edgeSplits (m.host r))
    (fun ω => hLnn ω e) (hLm e) (hLint e) (fun r => (h1 (m.host r)).1) h2
    (fun r => (h1 (m.host r)).2) hSint le_rfl le_rfl
  obtain ⟨hQint, hQle⟩ := expected_coupledObj_shifted_le P hR (quadWeights c)
    m.targetLatency_nonneg Ldet
    (fun ω => L ω e) (fun ω r => measuredShift m f (D ω).edgeSplits (m.host r))
    (fun ω => hLnn ω e) (hLm e) hLquad (fun r => (h1 (m.host r)).1) h2
    (fun r => (h1 (m.host r)).2) hSint le_rfl le_rfl
  set V := ∫ ω, syncCost c (fun r => L ω e r - Ldet r) ∂P
    + ∫ ω, trackShiftCost c (fun r => L ω e r - Ldet r) ∂P with hV
  have hV0 : 0 ≤ V := add_nonneg (integral_nonneg fun ω => syncCost_nonneg c _)
    (integral_nonneg fun ω => trackShiftCost_nonneg c _)
  have h7 := two_mul_sqrt_le hV0 hb.cost_nonneg.2.2.1 hb.young_pos.2.2
  refine ⟨⟨hYint, ?_⟩, hQint, ?_⟩
  · have h5 := (hpkg.cost e).2
    have h6 : ∫ ω, coupledObj R c m.targetLatency (fun _ _ => 0)
          (cellPlayLatency m f D L ω e) ∂P
        ≤ ∫ ω, coupledObj R c m.targetLatency (fun _ _ => 0) (L ω e) ∂P
          + (b.S + 2 * Real.sqrt (V * b.S) + (c.latency : ℝ) * ∫ ω, (R : ℝ)⁻¹ * ∑ r,
            max (measuredShift m f (D ω).edgeSplits (m.host r) - L ω e r) 0 ∂P) := hYle
    unfold RunBudget.shift
    linarith
  · have h5 := hpkg.quad e
    have h6 : ∫ ω, coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0)
          (cellPlayLatency m f D L ω e) ∂P
        ≤ ∫ ω, coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0) (L ω e) ∂P
          + (b.S + 2 * Real.sqrt (V * b.S) + (0 : ℝ) * ∫ ω, (R : ℝ)⁻¹ * ∑ r,
            max (measuredShift m f (D ω).edgeSplits (m.host r) - L ω e r) 0 ∂P) := hQle
    unfold RunBudget.shift
    linarith

/-- **The expected cost of the frames of a cell of a run package.** -/
private theorem RunPackage.cell_le {hW : ∀ ω, Devices m f (D ω) (Wd ω)} {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {b : RunBudget} {tStart : Ω → Time} {L x : Ω → ℕ → Fin R → ℝ}
    {C : Ω → PlayoutCounts R} {Ldet : Fin R → ℝ} {U Uq o : ℕ → ℝ}
    (hD : Prior m f P D) (hR : 0 < R) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax)
    (hb : b.Valid u)
    (hS : ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ≤ ENNReal.ofReal b.S)
    (hpkg : RunPackage hW P la c u adaptTime b tStart L x C Ldet U Uq o) (e : ℕ) :
    0 ≤ frameBound m c u b P x U Uq o e
      ∧ AEMeasurable (fun ω => cellFrameCost c m.targetLatency (cellPlayLatency m f D L ω e)
        (cellErr m u b x ω e)) P
      ∧ ∫⁻ ω, ENNReal.ofReal (cellFrameCost c m.targetLatency (cellPlayLatency m f D L ω e)
          (cellErr m u b x ω e)) ∂P ≤ ENNReal.ofReal (frameBound m c u b P x U Uq o e) := by
  have hprob : IsProbabilityMeasure P := hD.prob
  obtain ⟨h1, -⟩ := measuredBlue_shiftCost_le hD c hR hex hk0 hk hkk
  obtain ⟨-, hLm, -⟩ := hpkg.level
  obtain ⟨hx0, hxi⟩ := hpkg.excess
  obtain ⟨⟨hY, hβ⟩, hQ, hβq⟩ := hpkg.level_le hD hR hex hk0 hk hkk hb hS e
  have hY0 : ∀ ω r, 0 ≤ cellPlayLatency m f D L ω e r := fun ω r => le_max_right _ _
  have hI0 : 0 ≤ ∫ ω, coupledObj R c m.targetLatency (fun _ _ => 0)
      (cellPlayLatency m f D L ω e) ∂P :=
    integral_nonneg fun ω => coupledObj_zero_nonneg c _ _ (hY0 ω)
  have hQ0 : 0 ≤ ∫ ω, coupledObj R (quadWeights c) m.targetLatency (fun _ _ => 0)
      (cellPlayLatency m f D L ω e) ∂P :=
    integral_nonneg fun ω => coupledObj_zero_nonneg _ _ _ (hY0 ω)
  have hRi : (0 : ℝ) ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  refine ⟨?_, ?_, ?_⟩
  · have hm₁ : 0 ≤ (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ∂P :=
      mul_nonneg hRi (Finset.sum_nonneg fun r _ => integral_nonneg fun ω => hx0 ω e r)
    have hm₂ : 0 ≤ (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ^ 2 ∂P :=
      mul_nonneg hRi (Finset.sum_nonneg fun r _ => integral_nonneg fun ω => sq_nonneg _)
    have h7 := cellPerturb_nonneg c hb.young_pos.1 hb.young_pos.2.1 (hb.latErr_nonneg m) hm₁ hm₂
    have h8 := mul_nonneg hb.young_pos.1.le (hQ0.trans hβq)
    have h9 := hI0.trans hβ
    unfold frameBound
    linarith
  · have hYm : ∀ r, AEMeasurable (fun ω => cellPlayLatency m f D L ω e r) P := fun r =>
      ((hLm e r).sub (h1 (m.host r)).1.aestronglyMeasurable.aemeasurable).max aemeasurable_const
    have hηm : ∀ r, AEMeasurable (fun ω => cellErr m u b x ω e r) P := fun r =>
      aemeasurable_const.add (hxi e r).1.aestronglyMeasurable.aemeasurable
    exact aemeasurable_cellFrameCost c m.targetLatency
      (Y := fun ω => cellPlayLatency m f D L ω e) (η := fun ω => cellErr m u b x ω e) hYm hηm
  · exact lintegral_cellFrameCost_le P hR c m.targetLatency
      (fun ω => cellPlayLatency m f D L ω e) (fun ω => x ω e) (ε := b.young) (α := b.young')
      (ηg := b.latErr m u) (β := U e - o e + b.shift) (βq := Uq e + b.shift)
      hb.young_pos.1 hb.young_pos.2.1 hY0 (hb.latErr_nonneg m) (fun ω r => hx0 ω e r)
      (fun r => (hxi e r).1) (fun r => (hxi e r).2) hY hβ hQ hβq

/-- The prefix sums of the bounds of a run package. -/
private theorem RunPackage.prefix_le {hW : ∀ ω, Devices m f (D ω) (Wd ω)} {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {b : RunBudget} {tStart : Ω → Time} {L x : Ω → ℕ → Fin R → ℝ}
    {C : Ω → PlayoutCounts R} {Ldet : Fin R → ℝ} {U Uq o : ℕ → ℝ} (hb : b.Valid u)
    (hpkg : RunPackage hW P la c u adaptTime b tStart L x C Ldet U Uq o) (k : ℕ) :
    ∑ e ∈ Finset.range k, (frameBound m c u b P x U Uq o e + o e)
      ≤ b.perCell m c u * k + b.perCell₀ m c u := by
  set K₀ := cellPerturb c b.young b.young' (b.latErr m u) 0 0 with hK₀
  set K₂ := (1 + b.young⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) * (1 + b.young'⁻¹) with hK₂
  set m₁ : ℕ → ℝ := fun e => (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ∂P with hm₁
  set m₂ : ℕ → ℝ := fun e => (R : ℝ)⁻¹ * ∑ r, ∫ ω, x ω e r ^ 2 ∂P with hm₂
  have hl := c.latency.coe_nonneg
  have hK₂0 : 0 ≤ K₂ := by
    have h1 := c.sync.coe_nonneg
    have h2 := c.tracking.coe_nonneg
    have h3 := hb.young_pos.1
    have h4 := hb.young_pos.2.1
    positivity
  have hterm : ∀ e, frameBound m c u b P x U Uq o e + o e = U e + b.young * Uq e
      + ((c.latency : ℝ) * m₁ e + K₂ * m₂ e) + ((1 + b.young) * b.shift + K₀) := fun e => by
    unfold frameBound
    rw [cellPerturb_affine]
    ring
  have hsum : ∑ e ∈ Finset.range k, (U e + b.young * Uq e
        + ((c.latency : ℝ) * m₁ e + K₂ * m₂ e) + ((1 + b.young) * b.shift + K₀))
      = ∑ e ∈ Finset.range k, U e + b.young * ∑ e ∈ Finset.range k, Uq e
        + ((c.latency : ℝ) * ∑ e ∈ Finset.range k, m₁ e + K₂ * ∑ e ∈ Finset.range k, m₂ e)
        + k * ((1 + b.young) * b.shift + K₀) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun e _ => hterm e, hsum]
  have h1 := mul_le_mul_of_nonneg_left (hpkg.quad_avg k) hb.young_pos.1.le
  have h2 : (c.latency : ℝ) * ∑ e ∈ Finset.range k, m₁ e ≤ (c.latency : ℝ) * (b.x₁ * k + b.x₁₀) :=
    mul_le_mul_of_nonneg_left (hpkg.excess_avg k).1 hl
  have h3 : K₂ * ∑ e ∈ Finset.range k, m₂ e ≤ K₂ * (b.x₂ * k + b.x₂₀) :=
    mul_le_mul_of_nonneg_left (hpkg.excess_avg k).2 hK₂0
  have h4 := hpkg.cost_avg k
  unfold RunBudget.perCell RunBudget.perCell₀
  rw [cellPerturb_affine c _ _ _ b.x₁ b.x₂, cellPerturb_affine c _ _ _ b.x₁₀ b.x₂₀, ← hK₀, ← hK₂]
  linarith

omit [Fintype H] [DecidableEq H] in
private theorem RunBudget.Valid.perCell_nonneg {c : Weights} {u : ℝ} {b : RunBudget}
    (hb : b.Valid u) : 0 ≤ b.perCell m c u ∧ 0 ≤ b.perCell₀ m c u := by
  obtain ⟨hU, hU₀, hS, -⟩ := hb.cost_nonneg
  obtain ⟨hUq, hUq₀⟩ := hb.quad_nonneg
  obtain ⟨h1, h2, h3, h4⟩ := hb.excess_nonneg
  have hy := hb.young_pos.1.le
  have hsh : 0 ≤ b.shift :=
    mul_nonneg (by linarith [inv_pos.2 hb.young_pos.2.2]) hS
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg hU hsh) (mul_nonneg hy (add_nonneg hUq hsh)))
      (cellPerturb_nonneg c hb.young_pos.1 hb.young_pos.2.1 (hb.latErr_nonneg m) h1 h3)
  · unfold RunBudget.perCell₀
    rw [cellPerturb_affine, add_sub_cancel_left]
    have h5 := c.latency.coe_nonneg
    have h6 := c.sync.coe_nonneg
    have h7 := c.tracking.coe_nonneg
    have h8 := hb.young_pos.1
    have h9 := hb.young_pos.2.1
    positivity

/-- What the run of a package does, almost surely. -/
private theorem RunPackage.ae_run [Countable H] {hW : ∀ ω, Devices m f (D ω) (Wd ω)} {la : ℕ+}
    {c : Weights} {u adaptTime : ℝ} {b : RunBudget} {tStart : Ω → Time}
    {L x : Ω → ℕ → Fin R → ℝ} {C : Ω → PlayoutCounts R} {Ldet : Fin R → ℝ} {U Uq o : ℕ → ℝ}
    (hR : 0 < R) (hb : b.Valid u)
    (hpkg : RunPackage hW P la c u adaptTime b tStart L x C Ldet U Uq o) :
    ∀ᵐ ω ∂P, EpochLatencyWithin (Wd ω)
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) (tStart ω) b.W
        (cellPlayLatency m f D L ω) (fun r n => cellErr m u b x ω
          (epochOf (tStart ω) b.W ((Wd ω).source.capture n)) r)
      ∧ (∀ t, alignedOutputAccrued (Wd ω)
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) c (tStart ω) t
        ≤ ENNReal.ofReal ((C ω).output m c b.drop b.rough b.edge t))
      ∧ ∀ (e : ℕ) (s : ℝ), 0 ≤ s → alignedFrameSpan (Wd ω) (tStart ω + (e : ℝ) * b.W) s
        ≤ ENNReal.ofReal (s + Real.exp m.clockTolerance / m.rate) := by
  filter_upwards [hpkg.playout] with ω ⟨hd, hrun⟩
  obtain ⟨hlat, hout⟩ := hrun.bounds hR (hW ω) hd hb.speed.1 hb.speed.2 hb.err_nonneg.1
    hb.rough_nonneg.1 hb.rough_nonneg.2 hb.err_nonneg.2.2 hb.W_pos
  exact ⟨hlat, hout, fun e s _ => alignedFrameSpan_le (hW ω) hd _ s⟩

/-- **The restart cost of the algorithm from run packages**
(`adaptiveCodedSolutionOfTold_alignedRestartExpectedCost_le_of_runPackages`). When sessions end at
rate `lam`, the cost of the algorithm is at most `RunBudget.rate` plus `lam` times
`RunBudget.start`. The first bound is for the sessions of the coded run; the second is the same for
the uncoded solution with the same plays (`CodedSolution.toUncoded`). -/
theorem adaptiveCodedSolutionOfTold_alignedRestartExpectedCost_le_of_runPackages
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (Wd ω)) (hR : 0 < R)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax)
    {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {b : RunBudget} (hb : b.Valid u)
    (hS : ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ≤ ENNReal.ofReal b.S) {tStart : Ω → Time} {L x : Ω → ℕ → Fin R → ℝ}
    {C : Ω → PlayoutCounts R} {Ldet : Fin R → ℝ} {U Uq o : ℕ → ℝ}
    (hpkg : RunPackage (fun ω => (hB ω).toDevices) P la c u adaptTime b tStart L x C Ldet U Uq o)
    {lam : ℝ} (hlam : 0 < lam) :
    alignedRenewalCost lam P Wd
        (fun ω => (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) tStart c
      ≤ ENNReal.ofReal (b.rate m c u + lam * b.start m c u)
    ∧ alignedRestartExpectedCost lam hlam P Wd tStart
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).toUncoded la) la c
      ≤ ENNReal.ofReal (b.rate m c u + lam * b.start m c u) := by
  have hprob : IsProbabilityMeasure P := hD.prob
  have hrun := hpkg.ae_run hR hb
  have hcell := fun e => hpkg.cell_le hD hR hex hk0 hk hkk hb hS e
  obtain ⟨hT, hT0⟩ := hb.perCell_nonneg
  obtain ⟨A, hA, hAeq⟩ := adaptiveCodedSolutionOfTold_accruedCost_measurable_joint m f la c u
    adaptTime hex
  have hmain : alignedRenewalCost lam P Wd
      (fun ω => (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) tStart c
      ≤ ENNReal.ofReal (b.rate m c u + lam * b.start m c u) := by
    refine alignedRenewalCost_le_of_cells hR c m.targetLatency hb.W_pos
      (div_pos (Real.exp_pos _) m.rate_pos).le hlam Wd _ tStart (cellPlayLatency m f D L)
      (cellErr m u b x) (B := frameBound m c u b P x U Uq o) (o := o)
      (aemeasurable_alignedAccruedCost hA hD.aemeasurable hpkg.start.1
        (hAeq Ω P D Wd hD hB) hpkg.start.2)
      (fun ω e r => le_max_right _ _)
      (fun ω e r => add_nonneg (hb.latErr_nonneg m) (hpkg.excess.1 ω e r))
      (fun e => (hcell e).2.1) (hrun.mono fun ω h => h.1)
      (Eventually.of_forall fun ω n _ => (hB ω).target_eq n) (hrun.mono fun ω h => h.2.2)
      (fun e => (hcell e).1) (fun e => (hcell e).2.2) (fun e => (hpkg.cost e).1)
      hb.cost_nonneg.2.2.2 (fun t ht => (lintegral_mono_ae (hrun.mono fun ω h =>
        h.2.1 t)).trans (hpkg.out t ht)) (hpkg.prefix_le hb) hT hT0
  refine ⟨hmain, le_of_eq_of_le ?_ hmain⟩
  unfold alignedRestartExpectedCost
  congr 1
  funext ω
  exact CodedSolution.toUncoded_plays_eq _ _ _

end RunPackages

section LongRun

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {Wd : Ω → World H R}

/-- The cost of cell `e` per second in outcome `ω`, for the output cost `oω ω e` of the cell. -/
def cellNumber (m : Told H R) (f : Member m) (D : Ω → Draw H R) (c : Weights) (u : ℝ)
    (b : RunBudget) (L x : Ω → ℕ → Fin R → ℝ) (oω : Ω → ℕ → ℝ) (ω : Ω) (e : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (cellFrameCost c m.targetLatency (cellPlayLatency m f D L ω e)
      (cellErr m u b x ω e))
    * ENNReal.ofReal (1 + Real.exp m.clockTolerance / m.rate / b.W) + ENNReal.ofReal (oω ω e)

/-- **What the long run needs besides a run package** (`LongRunWitness`): the output cost of the
first `M` cells is at most the sum of random numbers `oω ω e` of mean at most `o e`, times the
length of a cell, up to a constant, and the averages of the costs of the cells converge almost
surely. The limit may be random: it may depend on what the run keeps for ever, such as the splits of
the links' delays. -/
structure LongRunWitness (P : Measure Ω) (m : Told H R) (f : Member m) (D : Ω → Draw H R) (la : ℕ+)
    (c : Weights) (u : ℝ) (b : RunBudget) (L x : Ω → ℕ → Fin R → ℝ) (C : Ω → PlayoutCounts R)
    (o : ℕ → ℝ) (oω : Ω → ℕ → ℝ) : Prop where
  /-- The output costs of the cells are not negative, and measurable. -/
  out_meas : (∀ ω e, 0 ≤ oω ω e) ∧ ∀ e, AEMeasurable (fun ω => oω ω e) P
  /-- Their means. -/
  out_mean : ∀ e, ∫⁻ ω, ENNReal.ofReal (oω ω e) ∂P ≤ ENNReal.ofReal (o e)
  /-- They bound the output cost of the first cells. -/
  out_path : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ M : ℕ,
    (C ω).output m c b.drop b.rough b.edge ((M : ℝ) * b.W)
      ≤ b.W * (∑ e ∈ Finset.range M, oω ω e) + B
  /-- The averages of the costs of the cells converge. -/
  converges : ∀ᵐ ω ∂P,
    limsup (fun M : ℕ => (∑ e ∈ Finset.range M, cellNumber m f D c u b L x oω ω e) / M) atTop
      ≤ liminf (fun M : ℕ => (∑ e ∈ Finset.range M, cellNumber m f D c u b L x oω ω e) / M) atTop

/-- **The long-run cost of the algorithm from run packages**
(`adaptiveCodedSolutionOfTold_expectedCost_le_of_runPackages`): the expected long-run cost of the
algorithm is at most `RunBudget.rate`. -/
theorem adaptiveCodedSolutionOfTold_expectedCost_le_of_runPackages
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (Wd ω)) (hR : 0 < R)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax)
    {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {b : RunBudget} (hb : b.Valid u)
    (hS : ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ≤ ENNReal.ofReal b.S) {tStart : Ω → Time} {L x : Ω → ℕ → Fin R → ℝ}
    {C : Ω → PlayoutCounts R} {Ldet : Fin R → ℝ} {U Uq o : ℕ → ℝ} {oω : Ω → ℕ → ℝ}
    (hpkg : RunPackage (fun ω => (hB ω).toDevices) P la c u adaptTime b tStart L x C Ldet U Uq o)
    (hlong : LongRunWitness P m f D la c u b L x C o oω) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).expectedCost P Wd la c
      ≤ ENNReal.ofReal (b.rate m c u) := by
  have hprob : IsProbabilityMeasure P := hD.prob
  have hcell := fun e => hpkg.cell_le hD hR hex hk0 hk hkk hb hS e
  obtain ⟨hT, hT0⟩ := hb.perCell_nonneg
  set a := Real.exp m.clockTolerance / m.rate with ha
  have ha0 : 0 ≤ a := (div_pos (Real.exp_pos _) m.rate_pos).le
  have hWpos := hb.W_pos
  have hq0 : 0 ≤ 1 + a / b.W := by positivity
  obtain ⟨ho0, hom⟩ := hlong.out_meas
  set z : Ω → ℕ → ℝ≥0∞ := fun ω e => cellNumber m f D c u b L x oω ω e with hz
  have hzm : ∀ e, AEMeasurable (fun ω => z ω e) P := fun e =>
    ((hcell e).2.1.ennreal_ofReal.mul_const _).add (hom e).ennreal_ofReal
  -- the cost of a path is at most the limit of the averages
  have hpath : ∀ᵐ ω ∂P, (Wd ω).cost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) c
      ≤ liminf (fun M : ℕ => (∑ e ∈ Finset.range M, z ω e) / M) atTop := by
    filter_upwards [hpkg.ae_run hR hb, hpkg.start.2, hlong.out_path, hlong.converges]
      with ω ⟨hlat, hout, hspan⟩ hfin ⟨B, hB'⟩ hconv
    refine le_trans ?_ hconv
    refine cost_le_limsup_cells (Wd ω) _ c hWpos hfin (z ω) (B := ENNReal.ofReal B)
      ENNReal.ofReal_ne_top fun M => ?_
    refine (alignedAccruedCost_le_cells hR c hWpos le_rfl (cellPlayLatency m f D L ω)
      (cellErr m u b x ω) (fun e r => le_max_right _ _)
      (fun e r => add_nonneg (hb.latErr_nonneg m) (hpkg.excess.1 ω e r)) hlat
      (fun n _ => (hB ω).target_eq n)).trans ?_
    have hspan' : ∀ e ∈ Finset.range M,
        ENNReal.ofReal (cellFrameCost c m.targetLatency (cellPlayLatency m f D L ω e)
            (cellErr m u b x ω e))
          * alignedFrameSpan (Wd ω) (tStart ω + (e : ℝ) * b.W) (min b.W (M * b.W - (e : ℝ) * b.W))
        ≤ ENNReal.ofReal (cellFrameCost c m.targetLatency (cellPlayLatency m f D L ω e)
            (cellErr m u b x ω e)) * ENNReal.ofReal (1 + a / b.W) * ENNReal.ofReal b.W :=
      fun e he => by
      have h1 : (e : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 he
      rw [min_eq_left (by nlinarith), mul_assoc, ← ENNReal.ofReal_mul hq0]
      refine mul_le_mul_right ((hspan e b.W hWpos.le).trans_eq ?_) _
      congr 1
      field_simp
      ring
    have hout' : alignedOutputAccrued (Wd ω)
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) c (tStart ω) (M * b.W)
        ≤ ENNReal.ofReal b.W * (∑ e ∈ Finset.range M, ENNReal.ofReal (oω ω e))
          + ENNReal.ofReal B := by
      refine (hout _).trans ((ENNReal.ofReal_le_ofReal (hB' M)).trans ?_)
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
      rw [ENNReal.ofReal_mul hWpos.le, ENNReal.ofReal_sum_of_nonneg fun e _ => ho0 ω e]
    refine (add_le_add (Finset.sum_le_sum hspan') hout').trans_eq ?_
    rw [← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hz, cellNumber, ← ha]
    rw [add_mul, mul_comm (ENNReal.ofReal b.W)]
  -- the means of the averages
  have hmean : ∀ M : ℕ, 1 ≤ M → ∫⁻ ω, (∑ e ∈ Finset.range M, z ω e) / M ∂P
      ≤ ENNReal.ofReal (b.rate m c u + b.perCell₀ m c u * (1 + a / b.W) / M) := fun M hM => by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hterm : ∀ e, ∫⁻ ω, z ω e ∂P
        ≤ ENNReal.ofReal ((frameBound m c u b P x U Uq o e + o e) * (1 + a / b.W)) := fun e => by
      have h1 : ∫⁻ ω, z ω e ∂P = (∫⁻ ω, ENNReal.ofReal (cellFrameCost c m.targetLatency
            (cellPlayLatency m f D L ω e) (cellErr m u b x ω e)) ∂P)
            * ENNReal.ofReal (1 + a / b.W)
          + ∫⁻ ω, ENNReal.ofReal (oω ω e) ∂P := by
        rw [← lintegral_mul_const'' _ (hcell e).2.1.ennreal_ofReal]
        exact lintegral_add_left' ((hcell e).2.1.ennreal_ofReal.mul_const _) _
      rw [h1]
      have h2 := (hcell e).1
      have h3 := (hpkg.cost e).1
      refine (add_le_add (mul_le_mul_left (hcell e).2.2 _) (hlong.out_mean e)).trans ?_
      rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (mul_nonneg h2 hq0) h3]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : 0 ≤ o e * (a / b.W) := mul_nonneg h3 (div_nonneg ha0 hWpos.le)
      nlinarith
    have h5 : ∑ e ∈ Finset.range M, ∫⁻ ω, z ω e ∂P
        ≤ ENNReal.ofReal ((b.perCell m c u * M + b.perCell₀ m c u) * (1 + a / b.W)) := by
      refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun e _ =>
        mul_nonneg (add_nonneg (hcell e).1 (hpkg.cost e).1) hq0, ← Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpkg.prefix_le hb M) hq0)
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum _ fun e _ => hzm e),
      lintegral_finsetSum' _ fun e _ => hzm e, ← div_eq_mul_inv]
    refine (ENNReal.div_le_div_right h5 _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hMpos]
    congr 1
    unfold RunBudget.rate
    rw [← ha]
    field_simp
  have hlim : Tendsto (fun M : ℕ => ENNReal.ofReal
      (b.rate m c u + b.perCell₀ m c u * (1 + a / b.W) / M)) atTop
      (𝓝 (ENNReal.ofReal (b.rate m c u))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := b.rate m c u)).add
      (tendsto_const_div_atTop_nhds_zero_nat (b.perCell₀ m c u * (1 + a / b.W)))
  have hexp : (adaptiveCodedSolutionOfTold m la c u adaptTime).expectedCost P Wd la c
      = ∫⁻ ω, (Wd ω).cost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) c ∂P :=
    rfl
  rw [hexp]
  calc ∫⁻ ω, (Wd ω).cost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (Wd ω) la) c ∂P
      ≤ ∫⁻ ω, liminf (fun M : ℕ => (∑ e ∈ Finset.range M, z ω e) / M) atTop ∂P :=
        lintegral_mono_ae hpath
    _ ≤ liminf (fun M : ℕ => ∫⁻ ω, (∑ e ∈ Finset.range M, z ω e) / M ∂P) atTop :=
        lintegral_liminf_le' fun M =>
          (Finset.aemeasurable_fun_sum _ fun e _ => hzm e).div_const _
    _ ≤ liminf (fun M : ℕ => ENNReal.ofReal
          (b.rate m c u + b.perCell₀ m c u * (1 + a / b.W) / M)) atTop :=
        liminf_le_liminf ((eventually_ge_atTop 1).mono hmean)
    _ = ENNReal.ofReal (b.rate m c u) := hlim.liminf_eq

/-- **The runs of the algorithm in the worlds of a member have packages with the numbers `b`**
(`HasRunPackages`). -/
def HasRunPackages (m : Told H R) (f : Member m) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (b : RunBudget) (P : Measure Ω) (D : Ω → Draw H R) (Wd : Ω → World H R)
    (hB : ∀ ω, Builds m f (D ω) (Wd ω)) : Prop :=
  ∃ (tStart : Ω → Time) (L x : Ω → ℕ → Fin R → ℝ) (C : Ω → PlayoutCounts R) (Ldet : Fin R → ℝ)
    (U Uq o : ℕ → ℝ) (oω : Ω → ℕ → ℝ),
    RunPackage (fun ω => (hB ω).toDevices) P la c u adaptTime b tStart L x C Ldet U Uq o
      ∧ LongRunWitness P m f D la c u b L x C o oω

/-- **The algorithm is optimal within an explicit margin, from run packages**
(`adaptiveCodedSolutionOfTold_codedOptimalWithin_of_runPackages`): in every member that satisfies
`P_adm`, the algorithm costs at most `RunBudget.rate` minus `universalCodedFloor` more than every
coded solution of `CodedCompared`. -/
theorem adaptiveCodedSolutionOfTold_codedOptimalWithin_of_runPackages (hR : 0 < R)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax)
    {la : ℕ+} {c : Weights} {u adaptTime : ℝ} (hu : 0 ≤ u) (b : Member m → RunBudget)
    (C_lvl : Member m → ℝ) (P_adm : Member m → Prop) [DecidablePred P_adm]
    (hb : ∀ f, P_adm f → (b f).Valid u)
    (hS : ∀ f, P_adm f → ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ≤ ENNReal.ofReal (b f).S)
    (hpkg : ∀ f, P_adm f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
      (Wd : Ω → World H R), Prior m f P D → ∀ hB : (∀ ω, Builds m f (D ω) (Wd ω)),
      HasRunPackages m f la c u adaptTime (b f) P D Wd hB) :
    CodedOptimalWithin m (fun f => CodedCompared m f la c u) la c
      (fun f => if P_adm f then
        ENNReal.ofReal ((b f).rate m c u) - universalCodedFloor m f c u (C_lvl f) else ⊤)
      (adaptiveCodedSolutionOfTold m la c u adaptTime) := by
  refine codedOptimalWithin_universal_of_upper (fun f => (b f).rate m c u) C_lvl P_adm
    (fun f _ => adaptiveCodedSolutionOfTold_codedCompared m f la c hu adaptTime hex)
    fun f hf Ω _ P Wd ⟨D, hD, hB⟩ => ?_
  obtain ⟨tStart, L, x, C, Ldet, U, Uq, o, oω, h1, h2⟩ := hpkg f hf Ω P D Wd hD hB
  exact adaptiveCodedSolutionOfTold_expectedCost_le_of_runPackages hD hB hR hex hk0 hk hkk
    (hb f hf) (hS f hf) h1 h2

/-- **The algorithm is optimal within a factor, from run packages**
(`adaptiveCodedSolutionOfTold_multiplicative_of_runPackages`): where `RunBudget.rate` is at most `1
+ δ` times a number below `universalCodedFloor`, the algorithm costs at most `1 + δ` times as much
as every coded solution of `CodedCompared`. -/
theorem adaptiveCodedSolutionOfTold_multiplicative_of_runPackages
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (Wd ω)) (hR : 0 < R)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax)
    {la : ℕ+} {c : Weights} {u adaptTime C_lvl floor_real δ : ℝ} {b : RunBudget}
    (hb : b.Valid u)
    (hS : ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ≤ ENNReal.ofReal b.S) (hpkg : HasRunPackages m f la c u adaptTime b P D Wd hB)
    (hδ : 0 ≤ δ) (hfloor0 : 0 ≤ floor_real)
    (hfloor_le : ENNReal.ofReal floor_real ≤ universalCodedFloor m f c u C_lvl)
    (hrate : b.rate m c u ≤ (1 + δ) * floor_real) :
    ENNReal.ofReal (b.rate m c u) - universalCodedFloor m f c u C_lvl
        ≤ ENNReal.ofReal (δ * floor_real)
      ∧ ∀ (Msg' : Type) (σ' : CodedSolution H R Msg'), CodedCompared m f la c u Msg' σ' →
        (adaptiveCodedSolutionOfTold m la c u adaptTime).expectedCost P Wd la c
          ≤ ENNReal.ofReal (1 + δ) * σ'.expectedCost P Wd la c := by
  obtain ⟨tStart, L, x, C, Ldet, U, Uq, o, oω, h1, h2⟩ := hpkg
  exact coded_multiplicative_optimality_of_upper_le ⟨D, hD, hB⟩ hδ hfloor0 hfloor_le hrate
    (adaptiveCodedSolutionOfTold_expectedCost_le_of_runPackages hD hB hR hex hk0 hk hkk hb hS h1 h2)

end LongRun

end Unisono.Solutions.Adaptive
