/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunMismatch

/-!
# How far the latencies of the played frames are from the levels of their rounds

The cost of the frames of a run is compared with the cost of the levels of the round that captured
each frame (`run_frames_le`). This file bounds, for one speaker, the sum over the frames of any
monotone function of the distance between the latency of the frame and that level.

A frame is played between two output samples `k` and `k + 1`. Its latency is the level that the
host holds at sample `k + 1`, up to an error `err k` of the playback at sample `k`. Three kinds of
frames are told apart by a threshold `A` on that error:

* the error is at most `A` and the host holds the round of the frame: the distance is at most `A`;
* the error is at most `A` and the host holds another round: the distance is at most `A + maxLat`,
  and these frames number at most a constant per round (`card_mismatch_le`);
* the error is more than `A`: the distance is at most `err k + maxLat`, and each sample is that of
  at most two frames.

Main statements:

* `roundLevels_mem`: the levels of every round lie between `0` and `maxLat`.
* `FrameSamples`: a choice, for every played frame, of the two samples between which it is played.
* `FrameSamples.sum_deviation_le`: the bound for any error `err`.
* `run_sum_deviation_le`: the bound with the error given by the potential of the playback.

What this file does not show: how many samples have a large potential, or how large it is.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Counting -/

/-- A set of natural numbers within a real interval shorter than `2` has at most two members. -/
theorem card_le_two_of_mem_Icc {J : Finset ℕ} {x y : ℝ} (hxy : y < x + 2)
    (hJ : ∀ j ∈ J, x ≤ (j : ℝ) ∧ (j : ℝ) ≤ y) : J.card ≤ 2 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : J ⊆ {J.min' hne, J.min' hne + 1} := by
      intro b hb
      have h1 : J.min' hne ≤ b := Finset.min'_le J b hb
      have h2 := (hJ _ (Finset.min'_mem J hne)).1
      have h3 := (hJ b hb).2
      have h4 : (b : ℝ) < ((J.min' hne + 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h5 : b < J.min' hne + 2 := by exact_mod_cast h4
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A sum over `J` of a function of `g j`, when at most two members of `J` have the same `g j`, is
at most twice the sum of the function over the values. -/
theorem sum_comp_le_two_mul {J K : Finset ℕ} {g : ℕ → ℕ} {F : ℕ → ℝ} (hF : ∀ k ∈ K, 0 ≤ F k)
    (hg : ∀ j ∈ J, g j ∈ K) (hfib : ∀ k ∈ K, (J.filter fun j => g j = k).card ≤ 2) :
    ∑ j ∈ J, F (g j) ≤ 2 * ∑ k ∈ K, F k := by
  rw [← Finset.sum_fiberwise_of_maps_to hg fun j => F (g j), Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 : ∑ j ∈ J.filter (fun j => g j = k), F (g j)
      = ((J.filter fun j => g j = k).card : ℝ) * F k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [h1]
  have h2 : ((J.filter fun j => g j = k).card : ℝ) ≤ 2 := by exact_mod_cast hfib k hk
  exact mul_le_mul_of_nonneg_right h2 (hF k hk)

/-! ## The levels of the rounds -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **The levels of every round lie between `0` and `maxLat`** (`roundLevels_mem`), when the
target latency does. -/
theorem roundLevels_mem (hmax : 0 ≤ p.maxLat) (htl : 0 ≤ cfg.targetLatency)
    (htm : cfg.targetLatency ≤ p.maxLat) (e : ℕ) (r : Fin R) :
    0 ≤ roundLevels cfg p w la e r ∧ roundLevels cfg p w la e r ≤ p.maxLat := by
  classical
  cases e with
  | zero =>
    rw [roundLevels_zero]
    exact ⟨htl, htm⟩
  | succ e =>
    by_cases hex : ∃ s, (hostAt cfg p w la s cfg.sender).epochId = e + 1
    · have h00 : (hostAt cfg p w la 0 cfg.sender).epochId = 0 := rfl
      have hspec := Nat.find_spec hex
      have h0 : Nat.find hex ≠ 0 := by
        intro h
        rw [h, h00] at hspec
        exact absurd hspec (Nat.succ_ne_zero e).symm
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero h0
      have hmin := Nat.find_min hex (show s < Nat.find hex by omega)
      rw [hs] at hspec
      have hse : (hostAt cfg p w la s cfg.sender).epochId = e := by
        rcases sender_round_step cfg p w la s with h | h
        · rw [h.1] at hspec
          exact absurd hspec hmin
        · have := h.1
          omega
      rw [roundLevels_succ cfg p w la hmax (k := fun _ => s) hse hspec]
      exact ⟨piecewiseGrid_nonneg hmax _, piecewiseGrid_le_maxLat hmax _⟩
    · unfold roundLevels
      rw [dite_eq_right hex]
      exact ⟨htl, htm⟩

end Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-- The levels of every round of a run lie between `0` and `maxLat`. -/
theorem told_roundLevels_mem (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (htl : 0 ≤ m.targetLatency) (e : ℕ) (r : Fin R) :
    0 ≤ roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la e r
      ∧ roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la e r
        ≤ (paramsOfTold m la c u adaptTime).maxLat := by
  have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have h8 : 8 * m.targetLatency ≤ (paramsOfTold m la c u adaptTime).maxLat := by
    unfold paramsOfTold
    simp only [deriveProtocolParams]
    exact le_max_left _ _
  have htm : (ToldConfig.ofTold m).targetLatency ≤ (paramsOfTold m la c u adaptTime).maxLat := by
    have e1 : (ToldConfig.ofTold m).targetLatency = m.targetLatency := rfl
    rw [e1]
    linarith
  exact roundLevels_mem (ToldConfig.ofTold m) _ w la (by linarith) htl htm e r

omit [DecidableEq H] in
/-- The error of the latency of a frame against that of the sample before it is not negative. -/
theorem frameErr_nonneg (m : Told H R) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ frameErr m u := by
  unfold frameErr
  refine div_nonneg ?_ m.rate_pos.le
  have h1 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
    Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
  nlinarith [Real.exp_pos m.clockTolerance]

/-! ## The deviation of a frame -/

omit [DecidableEq H] in
/-- **The deviation of the latency of frame `j` at speaker `r` from the level `lev j`**
(`latencyDeviation`): their distance, and zero if the speaker does not play the frame. -/
def latencyDeviation (w : World H R) (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (lev : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  (w.latency plays r j).elim 0 fun l => |l - lev j|

omit [DecidableEq H] in
/-- The deviation of a frame is not negative. -/
theorem latencyDeviation_nonneg (w : World H R) (plays : Fin R → ℕ → Option ℝ) (r : Fin R)
    (lev : ℕ → ℝ) (j : ℕ) : 0 ≤ latencyDeviation w plays r lev j := by
  unfold latencyDeviation
  cases w.latency plays r j with
  | none => exact le_rfl
  | some l => exact abs_nonneg _

omit [DecidableEq H] in
/-- The deviation of a played frame is the distance of its latency from the level. -/
theorem latencyDeviation_of_some {plays : Fin R → ℕ → Option ℝ} {lev : ℕ → ℝ} {j : ℕ} {l : ℝ}
    (h : w.latency plays r j = some l) : latencyDeviation w plays r lev j = |l - lev j| := by
  unfold latencyDeviation
  rw [h]
  rfl

/-- **The frames that may be played under another round, at most** (`mismatchBound`): the bound
of `card_mismatch_le` for `nr` rounds and frames of latency at most `Lcap`. -/
def mismatchBound (m : Told H R) (la : ℕ+) (u : ℝ) (nr : ℕ) (Lcap : ℝ) : ℝ :=
  (nr : ℝ) * ((((la : ℕ) / m.devBlockSize none + 2 : ℕ) : ℝ) * m.devBlockSize none
    + (m.rate * Real.exp m.clockTolerance
        * (Lcap + frameErr m u + Real.exp m.clockTolerance / m.rate) + 1))

/-- **A choice of the samples between which the frames of a speaker are played**
(`FrameSamples`). Every frame `j` that speaker `r` plays is played between the samples `kOf j`
and `kOf j + 1`, of positions `xOf j` and `yOf j`; its latency is within `frameErr` of that of
the first sample, and within `err (kOf j)` of the level that the host holds at the request of the
second sample, less `σ`. -/
def FrameSamples (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (n : ℕ → ℕ) (σ : ℝ) (err : ℕ → ℝ) (kOf : ℕ → ℕ) (xOf yOf : ℕ → ℝ) : Prop :=
  ∀ j l, w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l →
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (kOf j) = some (xOf j)
    ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (kOf j + 1) = some (yOf j)
    ∧ xOf j ≤ (j : ℝ) ∧ (j : ℝ) ≤ yOf j
    ∧ |l - ((w.speaker r).out (kOf j) - w.captured (xOf j))| ≤ frameErr m u
    ∧ |l - (runLevel m w la c u adaptTime r n (kOf j + 1) - σ)| ≤ err (kOf j)

variable {σ : ℝ} {err : ℕ → ℝ} {kOf : ℕ → ℕ} {xOf yOf : ℕ → ℝ}

/-- **The deviation of a played frame from the level of any round `e`**
(`FrameSamples.deviation_le`): at most the error of its sample, plus `maxLat` if the host holds
another round. -/
theorem FrameSamples.deviation_le
    (hsel : FrameSamples m w la c u adaptTime r n σ err kOf xOf yOf) (htl : 0 ≤ m.targetLatency)
    (e : ℕ) {j : ℕ} {l : ℝ}
    (hl : w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l) :
    |l - (roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la e r - σ)|
      ≤ err (kOf j) + if runRound m w la c u adaptTime r n (kOf j + 1) = e then 0
          else (paramsOfTold m la c u adaptTime).maxLat := by
  obtain ⟨-, -, -, -, -, h6⟩ := hsel j l hl
  have htri := abs_sub_le l (runLevel m w la c u adaptTime r n (kOf j + 1) - σ)
    (roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la e r - σ)
  have hdiff : |runLevel m w la c u adaptTime r n (kOf j + 1) - σ
        - (roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la e r - σ)|
      ≤ if runRound m w la c u adaptTime r n (kOf j + 1) = e then 0
          else (paramsOfTold m la c u adaptTime).maxLat := by
    rw [runLevel_eq_roundLevels]
    split_ifs with he
    · rw [he]
      simp
    · have h1 := told_roundLevels_mem m w la c u adaptTime htl
        (runRound m w la c u adaptTime r n (kOf j + 1)) r
      have h2 := told_roundLevels_mem m w la c u adaptTime htl e r
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

/-- **Each sample is that of at most two frames** (`FrameSamples.sum_comp_le`): a sum over played
frames of a function of their samples is at most twice the sum of the function over the
samples. -/
theorem FrameSamples.sum_comp_le
    (hsel : FrameSamples m w la c u adaptTime r n σ err kOf xOf yOf)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hu1 : u < 1) (J K : Finset ℕ)
    (F : ℕ → ℝ) (hF : ∀ k ∈ K, 0 ≤ F k)
    (hJ : ∀ j ∈ J,
      (∃ l, w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l)
        ∧ kOf j ∈ K) :
    ∑ j ∈ J, F (kOf j) ≤ 2 * ∑ k ∈ K, F k := by
  refine sum_comp_le_two_mul hF (fun j hj => (hJ j hj).2) fun k _ => ?_
  rcases (J.filter fun j => kOf j = k).eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
  · rw [he]
    simp
  · obtain ⟨hj₀J, hk₀⟩ := Finset.mem_filter.1 hj₀
    obtain ⟨l₀, hl₀⟩ := (hJ j₀ hj₀J).1
    obtain ⟨hx₀, hy₀, -, -, -, -⟩ := hsel j₀ l₀ hl₀
    have hstep := abs_le.1 (run_step_sub_one_le m w la c adaptTime hreq hu hx₀ hy₀)
    refine card_le_two_of_mem_Icc (x := xOf j₀) (y := yOf j₀) (by linarith [hstep.2])
      fun j hj => ?_
    obtain ⟨hjJ, hkj⟩ := Finset.mem_filter.1 hj
    obtain ⟨l, hl⟩ := (hJ j hjJ).1
    obtain ⟨hx, hy, hxj, hjy, -, -⟩ := hsel j l hl
    rw [hkj, ← hk₀] at hx hy
    have ex : xOf j = xOf j₀ := Option.some.inj (hx.symm.trans hx₀)
    have ey : yOf j = yOf j₀ := Option.some.inj (hy.symm.trans hy₀)
    rw [← ex, ← ey]
    exact ⟨hxj, hjy⟩

/-- **The frames of small error that are played under another round, counted**
(`FrameSamples.card_mismatch_le`): the played frames of the first `nr` rounds whose sample has an
error of at most `A`, while the host holds a round other than that of the frame, number at most
`mismatchBound` for the latency `maxLat + |σ| + A`. -/
theorem FrameSamples.card_mismatch_le
    (hsel : FrameSamples m w la c u adaptTime r n σ err kOf xOf yOf) (hw : Devices m f d w)
    (hd : d.Regular f) (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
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
    (htl : 0 ≤ m.targetLatency) {A : ℝ} (hA : 0 ≤ A) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j / m.devBlockSize none
        < stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr
      ∧ (∃ l, w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l)
      ∧ err (kOf j) ≤ A
      ∧ runRound m w la c u adaptTime r n (kOf j + 1)
        ≠ blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
          (j / m.devBlockSize none)) :
    (J.card : ℝ)
      ≤ mismatchBound m la u nr ((paramsOfTold m la c u adaptTime).maxLat + |σ| + A) := by
  have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have hL : 0 ≤ (paramsOfTold m la c u adaptTime).maxLat + |σ| + A := by
    have := abs_nonneg σ
    linarith
  refine Unisono.Solutions.Adaptive.card_mismatch_le hw hd hreq hu hpass hkm hk hend hL J
    fun j hj => ?_
  obtain ⟨hjn, ⟨l, hl⟩, herr, hne⟩ := hJ j hj
  obtain ⟨-, hy, hxj, hjy, h5, h6⟩ := hsel j l hl
  refine ⟨hjn, kOf j, xOf j, yOf j, l, hy, hxj, hjy, h5, ?_, hne⟩
  have h1 := (abs_le.1 (h6.trans herr)).2
  have h2 : runLevel m w la c u adaptTime r n (kOf j + 1)
      ≤ (paramsOfTold m la c u adaptTime).maxLat := by
    rw [runLevel_eq_roundLevels]
    exact (told_roundLevels_mem m w la c u adaptTime htl _ r).2
  have h3 := neg_le_abs σ
  linarith

/-- **A monotone function of the deviation of one frame** (`FrameSamples.apply_deviation_le`):
at most its value at `A`, plus its value at `A + maxLat` if the error of the sample is at most `A`
and the host holds another round, plus its value at the error plus `maxLat` if the error is more
than `A`. -/
theorem FrameSamples.apply_deviation_le
    (hsel : FrameSamples m w la c u adaptTime r n σ err kOf xOf yOf) (htl : 0 ≤ m.targetLatency)
    {A : ℝ} (hA : 0 ≤ A) {φ : ℝ → ℝ} (hφ : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) (hφ0 : 0 ≤ φ 0)
    (e : ℕ → ℕ) (j : ℕ) [Decidable ((∃ l, w.latency
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l)
      ∧ err (kOf j) ≤ A ∧ runRound m w la c u adaptTime r n (kOf j + 1) ≠ e j)]
    [Decidable ((∃ l, w.latency
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l)
      ∧ A < err (kOf j))] :
    φ (latencyDeviation w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r
        (fun j => roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (e j) r
          - σ) j)
      ≤ φ A
        + (if (∃ l, w.latency
              ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l)
            ∧ err (kOf j) ≤ A ∧ runRound m w la c u adaptTime r n (kOf j + 1) ≠ e j
          then φ (A + (paramsOfTold m la c u adaptTime).maxLat) else 0)
        + (if (∃ l, w.latency
              ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l)
            ∧ A < err (kOf j)
          then φ (err (kOf j) + (paramsOfTold m la c u adaptTime).maxLat) else 0) := by
  have hM : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have hφn : ∀ a, 0 ≤ a → 0 ≤ φ a := fun a ha => hφ0.trans (hφ 0 a le_rfl ha)
  by_cases hex : ∃ l,
      w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l
  swap
  · have hnone : w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j
        = none := by
      rcases h : w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j
        with _ | l
      · rfl
      · exact absurd ⟨l, h⟩ hex
    have h0 : latencyDeviation w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r
        (fun j => roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (e j) r
          - σ) j = 0 := by
      unfold latencyDeviation
      rw [hnone]
      rfl
    rw [h0, ite_eq_right (fun h => hex h.1), ite_eq_right (fun h => hex h.1), add_zero, add_zero]
    exact hφ 0 A le_rfl hA
  · obtain ⟨l, hlat⟩ := hex
    have hex : ∃ l,
        w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l :=
      ⟨l, hlat⟩
    rw [latencyDeviation_of_some hlat]
    have hdev := hsel.deviation_le htl (e j) hlat
    simp only [hex, true_and]
    by_cases hbad : A < err (kOf j)
    · rw [ite_eq_left hbad, ite_eq_right (fun h => absurd h.1 (not_le.2 hbad)), add_zero]
      have h1 : |l - (roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (e j) r - σ)| ≤ err (kOf j) + (paramsOfTold m la c u adaptTime).maxLat := by
        refine hdev.trans (add_le_add le_rfl ?_)
        split_ifs
        · linarith
        · exact le_rfl
      have h2 := hφ _ _ (abs_nonneg _) h1
      have h3 := hφn A hA
      linarith
    · rw [ite_eq_right hbad, add_zero]
      rw [not_lt] at hbad
      by_cases hmis : runRound m w la c u adaptTime r n (kOf j + 1) = e j
      · rw [ite_eq_left hmis, add_zero] at hdev
        rw [ite_eq_right (fun h => h.2 hmis), add_zero]
        exact hφ _ _ (abs_nonneg _) (hdev.trans hbad)
      · rw [ite_eq_right hmis] at hdev
        rw [ite_eq_left ⟨hbad, hmis⟩]
        have h2 := hφ _ _ (abs_nonneg _) (hdev.trans (add_le_add hbad le_rfl))
        have h3 := hφn A hA
        linarith

open Classical in
/-- **A monotone function of the deviations, summed over the frames of the first rounds**
(`FrameSamples.sum_deviation_le`). Take the rounds that end at the steps `k₀`, with the sender in
a round of at most `e` at the step `k₀ e` for every `e < nr`, and a monotone `φ` on the
non-negative reals with `0 ≤ φ 0`. For a set `J` of frames of the first `nr` rounds, the sum of
`φ` of the deviation of the latency from the level of the round of the frame, less `σ`, is at most
`φ A` for every frame, `φ (A + maxLat)` for `mismatchBound` frames, and twice the sum over the
samples `k` of error more than `A` of `φ (err k + maxLat)`. Here `K` holds the samples of the
frames. -/
theorem FrameSamples.sum_deviation_le
    (hsel : FrameSamples m w la c u adaptTime r n σ err kOf xOf yOf) (hw : Devices m f d w)
    (hd : d.Regular f) (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hu1 : u < 1)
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
    (htl : 0 ≤ m.targetLatency) {A : ℝ} (hA : 0 ≤ A) (J K : Finset ℕ)
    (hJ : ∀ j ∈ J, j < m.devBlockSize none
        * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr)
    (hK : ∀ j ∈ J,
      (∃ l, w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l) →
      kOf j ∈ K)
    {φ : ℝ → ℝ} (hφ : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) (hφ0 : 0 ≤ φ 0) :
    ∑ j ∈ J,
        φ (latencyDeviation w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r
          (fun j => roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
              (j / m.devBlockSize none)) r - σ) j)
      ≤ (J.card : ℝ) * φ A
        + mismatchBound m la u nr ((paramsOfTold m la c u adaptTime).maxLat + |σ| + A)
          * φ (A + (paramsOfTold m la c u adaptTime).maxLat)
        + 2 * ∑ k ∈ K.filter (fun k => A < err k),
            φ (err k + (paramsOfTold m la c u adaptTime).maxLat) := by
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m la c u adaptTime with hp
  set S := stepBlocks cfg p w la k₀ with hS
  set cb := m.devBlockSize none with hcb
  set plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la with hplays
  have hM : (10 : ℝ) ≤ p.maxLat := deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have hφn : ∀ a, 0 ≤ a → 0 ≤ φ a := fun a ha => hφ0.trans (hφ 0 a le_rfl ha)
  set P₁ : ℕ → Prop := fun j => (∃ l, w.latency plays r j = some l)
    ∧ err (kOf j) ≤ A ∧ runRound m w la c u adaptTime r n (kOf j + 1) ≠ blockRound S (j / cb)
    with hP₁
  set P₂ : ℕ → Prop := fun j => (∃ l, w.latency plays r j = some l) ∧ A < err (kOf j) with hP₂
  have hpt := Finset.sum_le_sum fun j (_ : j ∈ J) =>
    hsel.apply_deviation_le htl hA hφ hφ0 (fun j => blockRound S (j / cb)) j
  have hsplit : ∑ j ∈ J, (φ A
        + (if P₁ j then φ (A + p.maxLat) else 0)
        + (if P₂ j then φ (err (kOf j) + p.maxLat) else 0))
      = (J.card : ℝ) * φ A
        + ((J.filter P₁).card : ℝ) * φ (A + p.maxLat)
        + ∑ j ∈ J.filter P₂, φ (err (kOf j) + p.maxLat) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((J.filter P₁).card : ℝ)
      ≤ mismatchBound m la u nr (p.maxLat + |σ| + A) :=
    hsel.card_mismatch_le hw hd hreq hu hpass hkm hk hend htl hA _ fun j hj => by
      obtain ⟨hjN, hP⟩ := Finset.mem_filter.1 hj
      exact ⟨Nat.div_lt_of_lt_mul (hJ j hjN), hP.1, hP.2.1, hP.2.2⟩
  have h2 : ∑ j ∈ J.filter P₂, φ (err (kOf j) + p.maxLat)
      ≤ 2 * ∑ k ∈ K.filter (fun k => A < err k), φ (err k + p.maxLat) :=
    hsel.sum_comp_le hreq hu hu1 _ _ (fun k => φ (err k + p.maxLat))
      (fun k hk' => hφn _ (by linarith [(Finset.mem_filter.1 hk').2]))
      fun j hj => by
        obtain ⟨hjN, hP⟩ := Finset.mem_filter.1 hj
        exact ⟨hP.1, Finset.mem_filter.2 ⟨hK j hjN hP.1, hP.2⟩⟩
  have h3 := mul_le_mul_of_nonneg_right h1 (hφn (A + p.maxLat) (by linarith))
  refine hpt.trans ?_
  rw [hsplit]
  linarith

/-! ## With the potential of the playback -/

omit [DecidableEq H] in
/-- **The error of the latency of a played frame when the potential is zero**
(`playedFrameErr`): `frameErr + (e^κ (ρ + 1) - 1) / rate`. -/
def playedFrameErr (m : Told H R) (u ρ : ℝ) : ℝ :=
  frameErr m u + (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate

omit [DecidableEq H] in
/-- The error of the latency of a played frame when the potential is zero is not negative. -/
theorem playedFrameErr_nonneg (m : Told H R) {u ρ : ℝ} (hu : 0 ≤ u) (hρ : 0 ≤ ρ) :
    0 ≤ playedFrameErr m u ρ := by
  unfold playedFrameErr
  have h1 := frameErr_nonneg m hu
  have h2 : 1 ≤ Real.exp m.clockTolerance := Real.one_le_exp m.clockTolerance_nonneg
  have h3 : 0 ≤ (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate :=
    div_nonneg (by nlinarith) m.rate_pos.le
  linarith

/-- **The samples of the played frames, with the potential as the error**
(`exists_frameSamples`). Let `X k` be the position whose latency at output sample `k` of speaker
`r` is the level that its host holds at the request of the sample, less `σ - 1 / rate`. Then
there is a choice of the samples of the played frames with the error
`playedFrameErr + e^κ / rate` times the potential after the first sample. -/
theorem exists_frameSamples (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    {Δ : ℝ} (hΔ : 0 < Δ) (ρ σ : ℝ) {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k)
      = (w.speaker r).out k - (runLevel m w la c u adaptTime r n k - σ + 1 / m.rate)) :
    ∃ (kOf : ℕ → ℕ) (xOf yOf : ℕ → ℝ), FrameSamples m w la c u adaptTime r n σ
      (fun k => playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
        * runPotential m w la c u adaptTime r B n Δ ρ X k) kOf xOf yOf := by
  have hex : ∀ j, ∃ (k : ℕ) (x y : ℝ), ∀ l,
      w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x
      ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y
      ∧ x ≤ (j : ℝ) ∧ (j : ℝ) ≤ y
      ∧ |l - ((w.speaker r).out k - w.captured x)| ≤ frameErr m u
      ∧ |l - (runLevel m w la c u adaptTime r n (k + 1) - σ)|
        ≤ playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
          * runPotential m w la c u adaptTime r B n Δ ρ X k := by
    intro j
    rcases hlat : w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j
      with _ | l
    · exact ⟨0, 0, 0, fun l hl => nomatch hl⟩
    · obtain ⟨k, x, y, hx, hy, hxj, hjy, h5, h6⟩ := run_frame_latency_le' hw hd la c adaptTime
        hreq hu hh hΔ (z := fun k => runLevel m w la c u adaptTime r n k - σ + 1 / m.rate) hX
        (ρ := ρ) hlat
      refine ⟨k, x, y, fun l' hl' => ?_⟩
      cases hl'
      refine ⟨hx, hy, hxj, hjy, h5, ?_⟩
      have h6' : |l - (runLevel m w la c u adaptTime r n (k + 1) - σ + 1 / m.rate - 1 / m.rate)|
          ≤ frameErr m u + (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate
            + Real.exp m.clockTolerance / m.rate
              * runPotential m w la c u adaptTime r B n Δ ρ X k := h6
      have e : runLevel m w la c u adaptTime r n (k + 1) - σ + 1 / m.rate - 1 / m.rate
          = runLevel m w la c u adaptTime r n (k + 1) - σ := by ring
      rw [e] at h6'
      exact h6'
  choose kOf xOf yOf h using hex
  exact ⟨kOf, xOf, yOf, fun j l hl => h j l hl⟩

/-- **A monotone function of the deviations of a run, summed over frames of the first
rounds** (`run_sum_deviation_le`). Take the rounds that end at the steps `k₀`, with the sender in
a round of at most `e` at the step `k₀ e` for every `e < nr`, and a monotone `φ` on the
non-negative reals with `0 ≤ φ 0`. Let `X k` be the position whose latency at output sample `k` of
speaker `r` is the level that its host holds, less `σ - 1 / rate`, let `J` be a set of frames of
the first `nr` rounds, and let `K` hold the samples whose positions are at most a frame of `J`.
With `A = playedFrameErr + e^κ c₀ / rate`, the sum over `J` of `φ` of the deviation of the
latency from the level of the round of the frame, less `σ`, is at most `φ A` for every frame,
`φ (A + maxLat)` for `mismatchBound` frames, and twice the sum over the samples of `K` with a
potential above `c₀` of `φ (playedFrameErr + e^κ / rate * potential + maxLat)`. -/
theorem run_sum_deviation_le (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hh : 0 < optGainE c m.rate) {Δ ρ c₀ : ℝ} (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hc₀ : 0 ≤ c₀)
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
    (htl : 0 ≤ m.targetLatency) (σ : ℝ) {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k)
      = (w.speaker r).out k - (runLevel m w la c u adaptTime r n k - σ + 1 / m.rate))
    (J K : Finset ℕ)
    (hJ : ∀ j ∈ J, j < m.devBlockSize none
        * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr)
    (hK : ∀ k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j ∈ J, x ≤ (j : ℝ)) → k ∈ K)
    {φ : ℝ → ℝ} (hφ : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) (hφ0 : 0 ≤ φ 0) :
    ∑ j ∈ J,
        φ (latencyDeviation w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r
          (fun j => roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
              (j / m.devBlockSize none)) r - σ) j)
      ≤ (J.card : ℝ) * φ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * c₀)
        + mismatchBound m la u nr ((paramsOfTold m la c u adaptTime).maxLat + |σ|
            + (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * c₀))
          * φ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * c₀
            + (paramsOfTold m la c u adaptTime).maxLat)
        + 2 * ∑ k ∈ K.filter (fun k => c₀ < runPotential m w la c u adaptTime r B n Δ ρ X k),
            φ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
              * runPotential m w la c u adaptTime r B n Δ ρ X k
              + (paramsOfTold m la c u adaptTime).maxLat) := by
  have hG : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have hA : 0 ≤ playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * c₀ :=
    add_nonneg (playedFrameErr_nonneg m hu hρ) (mul_nonneg hG.le hc₀)
  obtain ⟨kOf, xOf, yOf, hsel⟩ := exists_frameSamples hw hd hreq hu hh hΔ ρ σ hX
  have hmain := hsel.sum_deviation_le hw hd hreq hu hu1 hpass hkm hk hend htl hA J K hJ
    (fun j hj hl => by
      obtain ⟨l, hl⟩ := hl
      obtain ⟨hx, -, hxj, -, -, -⟩ := hsel j l hl
      exact hK (kOf j) (xOf j) hx ⟨j, hj, hxj⟩) hφ hφ0
  have hfilt : K.filter (fun k => playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * c₀
        < playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
          * runPotential m w la c u adaptTime r B n Δ ρ X k)
      = K.filter (fun k => c₀ < runPotential m w la c u adaptTime r B n Δ ρ X k) :=
    Finset.filter_congr fun k _ => by
      rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hG]
  rw [hfilt] at hmain
  exact hmain

end Unisono.Solutions.Adaptive
