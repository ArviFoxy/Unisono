/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunMuted
public import Unisono.Solutions.Adaptive.AlgorithmEstClosure

/-!
# What the output samples of a run of the algorithm cost

The missed samples, the discontinuities and the roughness of a run of the adaptive algorithm, in
every world with devices, in terms of counts of its samples. `X k` is the position whose latency
at output sample `k` of a speaker is any given `z k`, and the potential is that of
`Unisono.Solutions.Adaptive.RunTracking`.

* `RunRequests`: the block of every sample and the step that handles its request.
* `sum_resumesIn_Ico_le`: the stretches from the sample played last before a resume to the resume
  do not overlap.
* `run_step_sub_one_le`, `run_pace_change_le`: the step between samples played one after the
  other, and how much it changes.
* `runExcess`, `run_sum_resume_drop_le`: what the latency drops by at the resumes, in total, is at
  most the total change of `z`, the excess of the potential over a threshold, and a constant for
  each resume.
* `runBad`, `run_roughness_le`: the roughness of the samples, a small constant for each and a
  large one for those next to a sample that is muted, far from its position or has a far target.
* `run_output_le`: the output cost of a session from these counts.

What this file does not show: how large the counts are.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

/-! ## The stretches before the resumes -/

/-- **The stretches before the resumes do not overlap** (`sum_resumesIn_Ico_le`): summing a
nonnegative `g` from the sample played last before each resume up to the resume gives at most the
sum of `g` over all samples of the window and before it. -/
theorem sum_resumesIn_Ico_le (p : ℕ → Option ℝ) (a b : ℕ) {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ k ∈ resumesIn p a b,
        ∑ i ∈ Finset.Ico (Nat.findGreatest (fun i => (p i).isSome = true) (k - 1)) k, g i
      ≤ ∑ i ∈ Finset.range b, g i := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hg i
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 hi
    have hkb := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).2
    exact Finset.mem_range.2 (lt_trans (Finset.mem_Ico.1 hik).2 hkb)
  · intro k hk k' hk' hne
    change Disjoint _ _
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    have key : ∀ k₁ k₂, k₁ ∈ resumesIn p a b → k₁ < k₂ →
        i ∈ Finset.Ico (Nat.findGreatest (fun i => (p i).isSome = true) (k₁ - 1)) k₁ →
        i ∈ Finset.Ico (Nat.findGreatest (fun i => (p i).isSome = true) (k₂ - 1)) k₂ →
        False := by
      intro k₁ k₂ h₁ hlt hi₁ hi₂
      have hs : (p k₁).isSome = true := (Finset.mem_filter.1 h₁).2.2.1
      have hle : k₁ ≤ Nat.findGreatest (fun i => (p i).isSome = true) (k₂ - 1) :=
        Nat.le_findGreatest (by omega) hs
      have h3 := (Finset.mem_Ico.1 hi₁).2
      have h4 := (Finset.mem_Ico.1 hi₂).1
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k k' hk h hi hi'
    · exact key k' k hk' h hi' hi

/-! ## Stops and resumes of any playback -/

/-- **A playback resumes at most once more than it stops** (`card_resumes_le_card_stops`): among
the first `n` pairs of consecutive samples, those that go from muted to played number at most
those that go from played to muted, plus one. -/
theorem card_resumes_le_card_stops (p : ℕ → Option ℝ) (n : ℕ) :
    ((Finset.range n).filter fun k => (p (k + 1)).isSome = true ∧ p k = none).card
      ≤ ((Finset.range n).filter fun k => (p k).isSome = true ∧ p (k + 1) = none).card + 1 := by
  have key : ∀ n, (p n = none →
        ((Finset.range n).filter fun k => (p (k + 1)).isSome = true ∧ p k = none).card
          ≤ ((Finset.range n).filter fun k => (p k).isSome = true ∧ p (k + 1) = none).card)
      ∧ ((Finset.range n).filter fun k => (p (k + 1)).isSome = true ∧ p k = none).card
        ≤ ((Finset.range n).filter fun k => (p k).isSome = true ∧ p (k + 1) = none).card + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [Finset.card_filter, Finset.sum_range_succ] at ih1 ih2 ⊢
      generalize (∑ k ∈ Finset.range n,
        if (p (k + 1)).isSome = true ∧ p k = none then 1 else 0) = a at ih1 ih2 ⊢
      generalize (∑ k ∈ Finset.range n,
        if (p k).isSome = true ∧ p (k + 1) = none then 1 else 0) = b at ih1 ih2 ⊢
      rcases hn : p n with _ | x
      · have ha := ih1 hn
        rcases hn1 : p (n + 1) with _ | y
        · simp
          omega
        · simp
          omega
      · rcases hn1 : p (n + 1) with _ | y
        · simp
          omega
        · simp
          omega
  exact (key n).2

/-- **The resumes of a window number at most the stops before its end, plus one**
(`card_resumesIn_le_stops`). -/
theorem card_resumesIn_le_stops (p : ℕ → Option ℝ) (a b : ℕ) :
    (resumesIn p a b).card
      ≤ ((Finset.range b).filter fun k => (p k).isSome = true ∧ p (k + 1) = none).card + 1 := by
  refine le_trans ?_ (card_resumes_le_card_stops p b)
  refine Finset.card_le_card_of_injOn (fun k => k - 1) (fun k hk => ?_) fun k hk k' hk' he => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hk
    have h5 := Finset.mem_Ico.1 h1
    have h6 : k - 1 < b := by omega
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, ?_, h4⟩
    have h7 : k - 1 + 1 = k := by omega
    simpa only [h7] using h3
  · have h1 := (Finset.mem_filter.1 hk).2.1
    have h2 := (Finset.mem_filter.1 hk').2.1
    have he' : k - 1 = k' - 1 := he
    omega

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-! ## The requests of the samples -/

/-- **The requests of the samples of speaker `r`** (`RunRequests`): output sample `k` is in block
`B k`, and step `n k` of the run handles the request of that block. -/
def RunRequests (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) : Prop :=
  ∀ k, k ∈ (w.speaker r).block (B k)
    ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
    ∧ earliest
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
      = some (.asked r (B k))

/-- The least fall of the potential per sample outside the barrier: `min (h Δ / 2) (u - δ)` with
`h` the gain of the regulator on the distance and `δ = e^(2 κ) - 1`. -/
def runFall (m : Told H R) (c : Weights) (u Δ : ℝ) : ℝ :=
  min (optGainE c m.rate * Δ / 2) (u - (Real.exp (2 * m.clockTolerance) - 1))

/-- The host computes a position for a sample that the speaker plays. -/
theorem run_post_of_plays (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    {u : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k)
      (B k) k).1 = some (k, x) :=
  stepAskedPost_of_plays (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w hreq
    (by rw [(paramsOfTold_gains m la c u adaptTime).2.2]; exact hu) hx

/-! ## Samples played one after the other -/

/-- Two samples played one after the other are a step within the speed bound of `1` apart. -/
theorem run_step_sub_one_le (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    {u : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) {k : ℕ} {x y : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y) :
    |y - x - 1| ≤ u := by
  obtain ⟨e, hq⟩ := (algorithm_gapRun m w la c u adaptTime r hreq).step_sub_one hu
    (run_post_of_plays m w la c adaptTime hreq hu hx)
    (run_post_of_plays m w la c adaptTime hreq hu hy)
  rw [e]
  exact hq

/-- **The step changes little between played samples** (`run_pace_change_le`): across three samples
played one after the other, by at most the gain on the distance times the distance of the third
target from its position `X`, `ρ` and the potential after the second, plus the gain on the pace
times the speed bound. -/
theorem run_pace_change_le (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (X : ℕ → ℝ)
    {k : ℕ} {x y z' : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y)
    (hz : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 2) = some z') :
    |(z' - y) - (y - x)|
      ≤ optGainE c m.rate
          * (|stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
              (n (k + 2)) (B (k + 2)) (k + 2) - X (k + 2)| + ρ
            + runPotential m w la c u adaptTime r B n Δ ρ X (k + 1))
        + optGain c m.rate * u := by
  have hrun := algorithm_gapRun m w la c u adaptTime r hreq
  have hpy := run_post_of_plays m w la c adaptTime hreq hu hy
  have h1 := hrun.pace_change_le hu hh.le hg (run_post_of_plays m w la c adaptTime hreq hu hx)
    hpy (run_post_of_plays m w la c adaptTime hreq hu hz)
  have h2 := hrun.abs_err_le (δ := Real.exp (2 * m.clockTolerance) - 1) (ρ := ρ) hu hh hΔ X hpy
  have h3 : |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n (k + 2)) (B (k + 2)) (k + 2) - y|
      ≤ |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n (k + 2)) (B (k + 2)) (k + 2) - X (k + 2)| + |X (k + 2) - y| := abs_sub_le _ _ _
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hh.le) le_rfl)
  unfold runPotential
  linarith

/-! ## The latency drops at the resumes -/

/-- **How much later one played sample is than another** (`run_latency_sub_le`): the latency of
sample `j` exceeds that of sample `k` by at most the change of `z`, `e^κ / rate` times the two
potentials, and `2 (e^κ (ρ + 1) - 1) / rate`. -/
theorem run_latency_sub_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {j k : ℕ} {x y : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r j = some x)
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some y) :
    ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y)
      ≤ |z (j + 1) - z (k + 1)|
        + Real.exp m.clockTolerance / m.rate
          * (runPotential m w la c u adaptTime r B n Δ ρ X j
            + runPotential m w la c u adaptTime r B n Δ ρ X k)
        + 2 * ((Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate) := by
  have h1 := abs_le.1 (run_latency_le hw hd la c adaptTime hreq hu hh hΔ hX (ρ := ρ) (Δ := Δ) hx)
  have h2 := abs_le.1 (run_latency_le hw hd la c adaptTime hreq hu hh hΔ hX (ρ := ρ) (Δ := Δ) hy)
  have e : ∀ Ψ : ℝ, (Real.exp m.clockTolerance * (ρ + Ψ + 1) - 1) / m.rate
      = (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate
        + Real.exp m.clockTolerance / m.rate * Ψ := fun Ψ => by ring
  rw [e] at h1 h2
  have h3 := le_abs_self (z (j + 1) - z (k + 1))
  linarith [h1.2, h2.1]

open Classical in
/-- **The excess of the potential** after sample `k` over a threshold `c₀` (`runExcess`), counted
when the host computes a position for the sample. -/
def runExcess (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ ρ : ℝ) (X : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) : ℝ :=
  if ∃ x, (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k)
      (B k) k).1 = some (k, x)
  then max 0 (runPotential m w la c u adaptTime r B n Δ ρ X k - c₀) else 0

/-- The excess is not negative. -/
theorem runExcess_nonneg (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ ρ : ℝ) (X : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    0 ≤ runExcess m w la c u adaptTime r B n Δ ρ X c₀ k := by
  unfold runExcess
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- The potential after a played sample is at most the threshold plus the excess. -/
theorem runPotential_le_excess (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    {u : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (Δ ρ : ℝ) (X : ℕ → ℝ)
    (c₀ : ℝ) {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    runPotential m w la c u adaptTime r B n Δ ρ X k
      ≤ c₀ + runExcess m w la c u adaptTime r B n Δ ρ X c₀ k := by
  unfold runExcess
  rw [ite_eq_left ⟨x, run_post_of_plays m w la c adaptTime hreq hu hx⟩]
  linarith [le_max_right 0 (runPotential m w la c u adaptTime r B n Δ ρ X k - c₀)]

/-- **The latency drops at the resumes, in total** (`run_sum_resume_drop_le`). Over the resumes of
a window that ends at sample `b`, what the latency drops by beyond `2 (e^κ (ρ + 1) - 1) / rate`
sums to at most the total change of `z` before `b`, plus `e^κ / rate` times: twice a threshold
`c₀` for each resume, and twice the excess of the potential over `c₀` before `b`. -/
theorem run_sum_resume_drop_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+)
    (c : Weights) {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ)
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (a b : ℕ) :
    ∑ k ∈ resumesIn ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) a b,
        max 0 (latencyDrop w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) r k
          - 2 * ((Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate))
      ≤ ∑ i ∈ Finset.range b, |z (i + 2) - z (i + 1)|
        + Real.exp m.clockTolerance / m.rate
          * (2 * c₀ * ((resumesIn
              ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) a b).card : ℝ)
            + 2 * ∑ i ∈ Finset.range b, runExcess m w la c u adaptTime r B n Δ ρ X c₀ i) := by
  classical
  set p := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r with hp
  set G := Real.exp m.clockTolerance / m.rate with hG
  have hG0 : 0 ≤ G := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  set exc := runExcess m w la c u adaptTime r B n Δ ρ X c₀ with hexc
  have hexc0 : ∀ i, 0 ≤ exc i := runExcess_nonneg m w la c u adaptTime r B n Δ ρ X c₀
  set g : ℕ → ℝ := fun i => |z (i + 2) - z (i + 1)| + G * exc i with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => add_nonneg (abs_nonneg _) (mul_nonneg hG0 (hexc0 i))
  have hΔg : 0 ≤ 2 * ((Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate) := by
    have h1 : 1 ≤ Real.exp m.clockTolerance * (ρ + 1) := by
      nlinarith [Real.one_le_exp m.clockTolerance_nonneg]
    exact mul_nonneg zero_le_two (div_nonneg (by linarith) m.rate_pos.le)
  -- one resume
  have hone : ∀ k ∈ resumesIn p a b,
      max 0 (latencyDrop w p r k - 2 * ((Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate))
        ≤ ∑ i ∈ Finset.Ico (Nat.findGreatest (fun i => (p i).isSome = true) (k - 1)) k, g i
          + G * (2 * c₀ + exc k) := by
    intro k hk
    obtain ⟨hkI, hak, hsome, hprev⟩ := Finset.mem_filter.1 hk
    set j := Nat.findGreatest (fun i => (p i).isSome = true) (k - 1) with hj
    have hrhs : 0 ≤ ∑ i ∈ Finset.Ico j k, g i + G * (2 * c₀ + exc k) :=
      add_nonneg (Finset.sum_nonneg fun i _ => hg0 i)
        (mul_nonneg hG0 (by linarith [hexc0 k]))
    refine max_le hrhs ?_
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    rcases hpj : p j with _ | x
    · have h0 : latencyDrop w p r k = 0 := by
        simp only [latencyDrop, ← hj, hpj]
      rw [h0]
      linarith
    · have hjle : j ≤ k - 1 := Nat.findGreatest_le (k - 1)
      have hjk : j < k := by omega
      have hnone : ∀ i, j < i → i < k → p i = none := by
        intro i hji hik
        have h1 := Nat.findGreatest_is_greatest (P := fun i => (p i).isSome = true) hji
          (show i ≤ k - 1 by omega)
        simpa using h1
      rw [latencyDrop_eq w r hjk hpj hy hnone]
      have hsub := run_latency_sub_le hw hd la c adaptTime hreq hu hh hΔ hX (ρ := ρ) (Δ := Δ)
        hpj hy
      have hΨj := runPotential_le_excess m w la c adaptTime hreq hu Δ ρ X c₀ hpj
      have hΨk := runPotential_le_excess m w la c adaptTime hreq hu Δ ρ X c₀ hy
      have htel : |z (j + 1) - z (k + 1)| ≤ ∑ i ∈ Finset.Ico j k, |z (i + 2) - z (i + 1)| := by
        have e := Finset.sum_Ico_sub (fun i => z (i + 1)) hjk.le
        rw [abs_sub_comm, ← e]
        exact Finset.abs_sum_le_sum_abs _ _
      have hjmem : exc j ≤ ∑ i ∈ Finset.Ico j k, exc i :=
        Finset.single_le_sum (f := exc) (fun i _ => hexc0 i)
          (Finset.mem_Ico.2 ⟨le_rfl, hjk⟩)
      have hsplit : ∑ i ∈ Finset.Ico j k, g i
          = ∑ i ∈ Finset.Ico j k, |z (i + 2) - z (i + 1)|
            + G * ∑ i ∈ Finset.Ico j k, exc i := by
        rw [hg, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsplit]
      have h5 : G * (runPotential m w la c u adaptTime r B n Δ ρ X j
            + runPotential m w la c u adaptTime r B n Δ ρ X k)
          ≤ G * (∑ i ∈ Finset.Ico j k, exc i + (2 * c₀ + exc k)) :=
        mul_le_mul_of_nonneg_left (by linarith) hG0
      linarith
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 := sum_resumesIn_Ico_le p a b hg0
  have h2 : ∑ i ∈ Finset.range b, g i
      = ∑ i ∈ Finset.range b, |z (i + 2) - z (i + 1)| + G * ∑ i ∈ Finset.range b, exc i := by
    rw [hg, Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : ∑ k ∈ resumesIn p a b, exc k ≤ ∑ i ∈ Finset.range b, exc i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2
      (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).2) fun i _ _ => hexc0 i
  have h4 : ∑ k ∈ resumesIn p a b, G * (2 * c₀ + exc k)
      = G * (2 * c₀ * ((resumesIn p a b).card : ℝ) + ∑ k ∈ resumesIn p a b, exc k) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h4]
  have h6 := mul_le_mul_of_nonneg_left h3 hG0
  nlinarith

/-! ## The roughness -/

/-- **A sample that is muted, far from its position, or has a far target** (`runBad`): speaker `r`
does not play sample `k`, or the potential after it is at least `c₀`, or its target is farther
than `E` from `X k`. -/
def runBad (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (Δ E ρ : ℝ) (X : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) : Prop :=
  (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none
    ∨ c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k
    ∨ E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k - X k|

open Classical in
/-- **The roughness of the samples of a run** (`run_roughness_le`): each sample of `I` costs at
most the roughness of a step that changes by `h (E + ρ + c₀) + g u`, and the played ones with one
of the next two samples muted, far from its position or with a far target (`runBad`) at most the
roughness of any played sample besides. Here `h` and `g` are the gains of the regulator. -/
theorem run_roughness_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ E ρ c₀ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (X : ℕ → ℝ)
    (I : Finset ℕ) :
    ∑ k ∈ I, w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
      ≤ ENNReal.ofReal ((I.card : ℝ) * sampleRoughnessOfPaceChange m u
            (optGainE c m.rate * (E + ρ + c₀) + optGain c m.rate * u)
          + ((I.filter fun k =>
              ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome = true
                ∧ (runBad m w la c u adaptTime r B n Δ E ρ X c₀ (k + 1)
                  ∨ runBad m w la c u adaptTime r B n Δ E ρ X c₀ (k + 2))).card : ℝ)
            * badSampleRoughness m u) := by
  set plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la with hplays
  set bad := runBad m w la c u adaptTime r B n Δ E ρ X c₀ with hbad
  set Good : ℕ → Prop := fun k => ¬ (bad (k + 1) ∨ bad (k + 2)) ∧ (plays r k).isSome = true
    with hGood
  have hstep : ∀ i x y, plays r i = some x → plays r (i + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u := fun i x y hx hy _ _ =>
    run_step_sub_one_le m w la c adaptTime hreq hu0 hx hy
  have hgood : ∀ k ∈ I, Good k → w.roughnessCost plays r k
      ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u
        (optGainE c m.rate * (E + ρ + c₀) + optGain c m.rate * u)) := by
    intro k _ hk
    obtain ⟨hnb, hsome⟩ := hk
    push Not at hnb
    obtain ⟨hb1, hb2⟩ := hnb
    rw [hbad] at hb1 hb2
    unfold runBad at hb1 hb2
    push Not at hb1 hb2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hb1.1
    obtain ⟨z', hz⟩ := Option.ne_none_iff_exists'.1 hb2.1
    have hpc := run_pace_change_le m w la c adaptTime hreq hu0 hg hh hΔ X (ρ := ρ) (Δ := Δ)
      hx hy hz
    refine roughnessCost_le_of_pace_change hw hd plays r k hu1 hx hy hz
      (run_step_sub_one_le m w la c adaptTime hreq hu0 hx hy)
      (run_step_sub_one_le m w la c adaptTime hreq hu0 hy hz) (hpc.trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hh.le) le_rfl
    linarith [hb2.2.2, hb1.2.1]
  have h := sum_roughnessCost_le_of_good_bad hw hd plays r I Good hu0 hu1 hstep hgood
  refine h.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
      (sampleRoughnessOfPaceChange_nonneg m u _)
  · refine mul_le_mul_of_nonneg_right ?_ (badSampleRoughness_nonneg m u)
    have hsub : (I.filter fun k => ¬ Good k ∧ (plays r k).isSome = true)
        ⊆ I.filter fun k => (plays r k).isSome = true ∧ (bad (k + 1) ∨ bad (k + 2)) := by
      intro k hk
      obtain ⟨hkI, hng, hs⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_filter.2 ⟨hkI, hs, ?_⟩
      by_contra hcon
      exact hng ⟨hcon, hs⟩
    exact_mod_cast Finset.card_le_card hsub

open Classical in
/-- **The played samples just before a bad one** (`card_played_before_bad_le`): among the samples
before `b`, the played ones with one of the next two samples bad number at most twice the stops
up to `b` plus twice the samples before `b + 2` that are far from their positions or have a far
target. A stop is a played sample followed by a muted one. -/
theorem card_played_before_bad_le {m : Told H R} {w : World H R} {la : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ} {Δ E ρ c₀ : ℝ} {X : ℕ → ℝ} {b S O : ℕ}
    (hStop : ((Finset.range (b + 1)).filter fun k =>
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome = true
        ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = none).card ≤ S)
    (hOth : ((Finset.range (b + 2)).filter fun k =>
      c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k
        ∨ E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n k) (B k) k - X k|).card ≤ O) (a : ℕ) :
    ((Finset.Ico a b).filter fun k =>
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome = true
          ∧ (runBad m w la c u adaptTime r B n Δ E ρ X c₀ (k + 1)
            ∨ runBad m w la c u adaptTime r B n Δ E ρ X c₀ (k + 2))).card ≤ 2 * S + 2 * O := by
  set p := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r with hp
  set stop : ℕ → Prop := fun k => (p k).isSome = true ∧ p (k + 1) = none with hstop
  set oth : ℕ → Prop := fun k => c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k
    ∨ E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n k) (B k) k - X k| with hoth
  have hshift : ∀ (P : ℕ → Prop) [DecidablePred P] (j e : ℕ), j ≤ e →
      ((Finset.Ico a b).filter fun k => P (k + j)).card
        ≤ ((Finset.range (b + e)).filter P).card := by
    intro P _ j e hje
    refine Finset.card_le_card_of_injOn (fun k => k + j) (fun k hk => ?_)
      fun k₁ _ k₂ _ he => Nat.add_right_cancel he
    obtain ⟨hkI, hkb⟩ := Finset.mem_filter.1 hk
    have hkb' := (Finset.mem_Ico.1 hkI).2
    change k + j ∈ _
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hkb⟩
  have hsub : ((Finset.Ico a b).filter fun k => (p k).isSome = true
        ∧ (runBad m w la c u adaptTime r B n Δ E ρ X c₀ (k + 1)
          ∨ runBad m w la c u adaptTime r B n Δ E ρ X c₀ (k + 2)))
      ⊆ (((Finset.Ico a b).filter fun k => stop (k + 0))
          ∪ (Finset.Ico a b).filter fun k => stop (k + 1))
        ∪ (((Finset.Ico a b).filter fun k => oth (k + 1))
          ∪ (Finset.Ico a b).filter fun k => oth (k + 2)) := by
    intro k hk
    obtain ⟨hkI, hs, hb⟩ := Finset.mem_filter.1 hk
    simp only [Finset.mem_union, Finset.mem_filter, hkI, true_and]
    unfold runBad at hb
    by_cases h1 : p (k + 1) = none
    · exact Or.inl (Or.inl ⟨hs, h1⟩)
    · rcases hb with (hm | ho) | (hm | ho)
      · exact absurd hm h1
      · exact Or.inr (Or.inl ho)
      · exact Or.inl (Or.inr ⟨Option.isSome_iff_ne_none.2 h1, hm⟩)
      · exact Or.inr (Or.inr ho)
  have h1 := hshift stop 0 1 (Nat.zero_le _)
  have h2 := hshift stop 1 1 le_rfl
  have h3 := hshift oth 1 2 (by omega)
  have h4 := hshift oth 2 2 le_rfl
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hS : ((Finset.range (b + 1)).filter stop).card ≤ S := hStop
  have hO : ((Finset.range (b + 2)).filter oth).card ≤ O := hOth
  omega

/-! ## The output cost of a session -/

open Classical in
/-- **The output cost of a session of a run** (`run_output_le`). For every speaker `r` let `X r k`
be the position whose latency at output sample `k` is `z r k`. Up to the end of a session, let
`𝔅 r` bound the number of muted samples, `𝔖 r` the number of stops (a played sample followed by a
muted one), `𝔒 r` the number of samples far from their positions or with a far target, `V r` the
total change of `z r`, `Xc r` the excess of the potential over `c₀` (`runExcess`), `Ns r` the
number of samples, and `Wc r` the missed samples at the first played sample. Then the outputs cost
at most: `e^(2 κ)` missed samples for each muted sample; for each stop and once more, `e^(2 κ)`
missed samples, the frames captured in `2 (e^κ (ρ + 1) - 1) / rate` and in `2 e^κ c₀ / rate`, and
a discontinuity; the frames captured in `V r` and in `2 e^κ Xc r / rate`; the roughness of a
smooth step for each sample; and that of any played sample twice for each stop and each of the
`𝔒 r`. -/
theorem run_output_le (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+)
    (c : Weights) {u Δ E ρ c₀ : ℝ} (adaptTime : ℝ) {B n : Fin R → ℕ → ℕ}
    (hreq : ∀ r, RunRequests m w la c u adaptTime r (B r) (n r)) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ)
    (hc₀ : 0 ≤ c₀) {X z : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k) = (w.speaker r).out k - z r k) (t₀ t : Time)
    {𝔅 𝔖 𝔒 Wc Ns : Fin R → ℕ} {V Xc : Fin R → ℝ}
    (hMut : ∀ r, ((Finset.range (outIndexBefore hw hd r (t₀ + t))).filter fun k =>
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none).card ≤ 𝔅 r)
    (hStop : ∀ r, ((Finset.range (outIndexBefore hw hd r (t₀ + t) + 1)).filter fun k =>
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome = true
        ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = none).card
      ≤ 𝔖 r)
    (hOth : ∀ r, ((Finset.range (outIndexBefore hw hd r (t₀ + t) + 2)).filter fun k =>
      c₀ ≤ runPotential m w la c u adaptTime r (B r) (n r) Δ ρ (X r) k
        ∨ E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n r k) (B r k) k - X r k|).card ≤ 𝔒 r)
    (hV : ∀ r, ∑ i ∈ Finset.range (outIndexBefore hw hd r (t₀ + t)),
      |z r (i + 2) - z r (i + 1)| ≤ V r)
    (hXc : ∀ r, ∑ i ∈ Finset.range (outIndexBefore hw hd r (t₀ + t)),
      runExcess m w la c u adaptTime r (B r) (n r) Δ ρ (X r) c₀ i ≤ Xc r)
    (hNs : ∀ r, outIndexBefore hw hd r (t₀ + t) - outIndexBefore hw hd r t₀ ≤ Ns r)
    (hWc : ∀ r, windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
      (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)) ≤ Wc r) :
    alignedOutputAccrued w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
        ((c.missed : ℝ) * (Real.exp (2 * m.clockTolerance) * (𝔅 r : ℝ)
            + (Real.exp (2 * m.clockTolerance) + m.rate * Real.exp m.clockTolerance
              * (2 * ((Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate))) * ((𝔖 r + 1 : ℕ) : ℝ)
            + m.rate * Real.exp m.clockTolerance * (V r + Real.exp m.clockTolerance / m.rate
              * (2 * c₀ * ((𝔖 r + 1 : ℕ) : ℝ) + 2 * Xc r)) + (Wc r : ℝ))
          + (c.discontinuities : ℝ) * (((𝔖 r + 1 : ℕ) : ℝ) + 1)
          + (c.roughness : ℝ) * ((Ns r : ℝ) * sampleRoughnessOfPaceChange m u
              (optGainE c m.rate * (E + ρ + c₀) + optGain c m.rate * u)
            + (2 * (𝔖 r : ℝ) + 2 * (𝔒 r : ℝ)) * badSampleRoughness m u))) := by
  set plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la with hplays
  set G := Real.exp m.clockTolerance / m.rate with hG
  have hG0 : 0 ≤ G := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hΔg : 0 ≤ 2 * ((Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate) := by
    have h1 : 1 ≤ Real.exp m.clockTolerance * (ρ + 1) := by
      nlinarith [Real.one_le_exp m.clockTolerance_nonneg]
    exact mul_nonneg zero_le_two (div_nonneg (by linarith) m.rate_pos.le)
  have hmono : ∀ r j k x y, j < k → plays r j = some x → plays r k = some y → x ≤ y :=
    fun r j k x y hjk hx hy =>
      adaptiveCodedSolutionOfTold_plays_mono m la c hu0 hu1.le adaptTime w la r hjk hx hy
  have hcont : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2 :=
    fun r k x y hx hy => by
      have h := abs_le.1 (run_step_sub_one_le m w la c adaptTime (hreq r) hu0 hx hy)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hM : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter fun k => plays r k = none).card ≤ 𝔅 r :=
    fun r => (Finset.card_le_card fun k hk => by
      obtain ⟨hkI, hk0⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_Ico.1 hkI).2, hk0⟩).trans
        (hMut r)
  have hstopb : ∀ r, ((Finset.range (outIndexBefore hw hd r (t₀ + t))).filter fun k =>
      (plays r k).isSome = true ∧ plays r (k + 1) = none).card ≤ 𝔖 r :=
    fun r => (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono (Nat.le_succ _)))).trans (hStop r)
  have hP : ∀ r, (resumesIn (plays r) (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).card ≤ 𝔖 r + 1 :=
    fun r => (card_resumesIn_le_stops (plays r) _ _).trans (Nat.add_le_add_right (hstopb r) 1)
  refine alignedOutputAccrued_le_of_resumes hR hw hd plays c (fun _ _ => False) hΔg hmono hcont
    (fun _ _ _ _ _ h => h.elim) t₀ t (M_cnt := 𝔅) (P_cnt := fun r => 𝔖 r + 1) (W_cnt := Wc)
    (X := fun r => V r + G * (2 * c₀ * ((𝔖 r + 1 : ℕ) : ℝ) + 2 * Xc r))
    (Q := fun r => (Ns r : ℝ) * sampleRoughnessOfPaceChange m u
        (optGainE c m.rate * (E + ρ + c₀) + optGain c m.rate * u)
      + (2 * (𝔖 r : ℝ) + 2 * (𝔒 r : ℝ)) * badSampleRoughness m u) hM hP (fun r => ?_)
    (fun r => ⟨?_, ?_⟩) hWc
  · -- the latency drops
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => le_max_left _ _).trans ?_
    refine (run_sum_resume_drop_le hw hd la c adaptTime (hreq r) hu0 hh hΔ hρ0 (hX r) hc₀
      (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))).trans ?_
    refine add_le_add (hV r) (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hG0)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hP r) (by linarith)
    · linarith [hXc r]
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sampleRoughnessOfPaceChange_nonneg m u _))
      (mul_nonneg (by positivity) (badSampleRoughness_nonneg m u))
  · -- the roughness
    refine (run_roughness_le hw hd la c adaptTime (hreq r) hu0 hu1 hg hh hΔ (X r) (E := E)
      (ρ := ρ) (c₀ := c₀) (Δ := Δ) _).trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
    · refine mul_le_mul_of_nonneg_right ?_ (sampleRoughnessOfPaceChange_nonneg m u _)
      rw [Nat.card_Ico]
      exact_mod_cast hNs r
    · refine mul_le_mul_of_nonneg_right ?_ (badSampleRoughness_nonneg m u)
      exact_mod_cast (card_played_before_bad_le (hStop r) (hOth r)
        (outIndexBefore hw hd r t₀))

end Unisono.Solutions.Adaptive
