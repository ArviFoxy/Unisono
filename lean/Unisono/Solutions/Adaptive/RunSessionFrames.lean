/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunSessionOutput

/-!
# The frame costs of a session, by what causes the deviations

`run_frames_le` bounds the synchronization, latency and tracking costs of the frames of a window
by the cost of holding the decisions of the rounds, plus a function of the deviation of every
latency from the level of its round. `run_sum_deviation_le` bounds sums of such functions by the
potential of the playback, and `Unisono.Solutions.Adaptive.RunSessionOutput` bounds the potential
by counts whose causes lie outside the playback. This file puts them together.

* `devCost`: what a deviation `v` of a latency costs a frame, for a speaker of shift `σ`.
* `run_sum_window_deviation_le`: the sum of `devCost` over a set of frames of one speaker.
* `run_frames_le_counts`: the frame costs of a window are at most the cost of holding the
  decisions of the rounds, plus the mean over the speakers of `speakerFrameBound`.

What this file does not show: how large the counts are.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-! ## What a deviation costs -/

/-- **What a deviation `v` of a latency costs a frame** (`devCost`), for a speaker of shift `σ`:
the latency weight times `v + |σ|`, plus `(1 + 1 / ε) (2 sync + tracking)` times its square. -/
def devCost (c : Weights) (ε σ v : ℝ) : ℝ :=
  (c.latency : ℝ) * (v + |σ|)
    + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) * (v + |σ|) ^ 2

/-- `devCost` grows with the deviation. -/
theorem devCost_mono (c : Weights) {ε : ℝ} (hε : 0 < ε) (σ : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : devCost c ε σ a ≤ devCost c ε σ b := by
  unfold devCost
  have hσ := abs_nonneg σ
  have h1 : (a + |σ|) ^ 2 ≤ (b + |σ|) ^ 2 := by nlinarith
  have hk : 0 ≤ (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) :=
    mul_nonneg (by have := inv_pos.2 hε; linarith)
      (by have := c.sync.coe_nonneg; have := c.tracking.coe_nonneg; linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  have h3 := mul_le_mul_of_nonneg_left (show a + |σ| ≤ b + |σ| by linarith) c.latency.coe_nonneg
  linarith

/-- `devCost` of a deviation that is not negative is not negative. -/
theorem devCost_nonneg (c : Weights) {ε : ℝ} (hε : 0 < ε) (σ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ devCost c ε σ a := by
  unfold devCost
  have hσ := abs_nonneg σ
  have hk : 0 ≤ (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) :=
    mul_nonneg (by have := inv_pos.2 hε; linarith)
      (by have := c.sync.coe_nonneg; have := c.tracking.coe_nonneg; linarith)
  have h2 := mul_nonneg hk (sq_nonneg (a + |σ|))
  have h3 := mul_nonneg c.latency.coe_nonneg (show 0 ≤ a + |σ| by linarith)
  linarith

/-- `devCost` over the first `Nf` frames, of a deviation that vanishes outside a set `P` of
frames: if it adds up over `P` to at most `devCost` of `A` for every frame of `P`, plus `Bd`,
then it adds up over all frames to at most `devCost` of `A` for every frame, plus `Bd`. -/
theorem sum_range_devCost_ite_le (c : Weights) {ε : ℝ} (hε : 0 < ε) (σ : ℝ) (P : ℕ → Prop)
    [DecidablePred P] (a : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (Nf : ℕ) {Bd : ℝ}
    (h : ∑ j ∈ (Finset.range Nf).filter P, devCost c ε σ (a j)
      ≤ (((Finset.range Nf).filter P).card : ℝ) * devCost c ε σ A + Bd) :
    ∑ j ∈ Finset.range Nf, devCost c ε σ (if P j then a j else 0)
      ≤ (Nf : ℝ) * devCost c ε σ A + Bd := by
  have h1 : ∑ j ∈ Finset.range Nf, devCost c ε σ (if P j then a j else 0)
      = ∑ j ∈ (Finset.range Nf).filter P, devCost c ε σ (a j)
        + ∑ j ∈ (Finset.range Nf).filter (fun j => ¬ P j), devCost c ε σ 0 := by
    rw [← Finset.sum_ite]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have h3 : ∑ j ∈ (Finset.range Nf).filter (fun j => ¬ P j), devCost c ε σ 0
      ≤ (((Finset.range Nf).filter (fun j => ¬ P j)).card : ℝ) * devCost c ε σ A :=
    (Finset.sum_le_sum fun j _ => devCost_mono c hε σ le_rfl hA).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard : (((Finset.range Nf).filter P).card : ℝ)
      + (((Finset.range Nf).filter (fun j => ¬ P j)).card : ℝ) = (Nf : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range Nf) P
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h4 : (((Finset.range Nf).filter P).card : ℝ) * devCost c ε σ A
      + (((Finset.range Nf).filter (fun j => ¬ P j)).card : ℝ) * devCost c ε σ A
      = (Nf : ℝ) * devCost c ε σ A := by rw [← add_mul, hcard]
  linarith

/-- The deviation of a played frame when the potential is at most `runFall`. -/
def calmDev (m : Told H R) (c : Weights) (u Δ ρ : ℝ) : ℝ :=
  playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * runFall m c u Δ

/-- **What the deviation costs when the capture reference has age `s`** (`devAtAge`): `devCost`
of the deviation that the potential `potentialAtAge` allows, plus `maxLat`. -/
def devAtAge (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ ρ ε σ s : ℝ) : ℝ :=
  devCost c ε σ (playedFrameErr m u ρ
    + Real.exp m.clockTolerance / m.rate * potentialAtAge m la c u adaptTime Δ s σ
    + (paramsOfTold m la c u adaptTime).maxLat)

/-- **The bound of the deviation costs of one speaker** (`speakerFrameBound`), for `nr` rounds,
`Nf` frames, `O` samples outside the barrier and the tail `RT` of `devAtAge` over the ages:
`devCost` of `calmDev` for every frame, `devCost` of `calmDev + maxLat` for the frames that may
be played under another round, and twice `devAtAge` for the samples outside the barrier. -/
def speakerFrameBound (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ ρ ε Λ σ : ℝ)
    (nr : ℕ) (Nf O RT : ℝ) : ℝ :=
  Nf * devCost c ε σ (calmDev m c u Δ ρ)
    + mismatchBound m la u nr ((paramsOfTold m la c u adaptTime).maxLat + |σ| + calmDev m c u Δ ρ)
      * devCost c ε σ (calmDev m c u Δ ρ + (paramsOfTold m la c u adaptTime).maxLat)
    + 2 * (O * devAtAge m la c u adaptTime Δ ρ ε σ Λ + RT)

omit [DecidableEq H] in
/-- The deviation of a played frame at a low potential is not negative. -/
theorem calmDev_nonneg (m : Told H R) (c : Weights) {u Δ ρ : ℝ} (hu : 0 ≤ u) (hρ : 0 ≤ ρ)
    (hfall : 0 ≤ runFall m c u Δ) : 0 ≤ calmDev m c u Δ ρ :=
  add_nonneg (playedFrameErr_nonneg m hu hρ)
    (mul_nonneg (div_pos (Real.exp_pos _) m.rate_pos).le hfall)

omit [DecidableEq H] in
/-- `devAtAge` is not negative at an age that is not negative. -/
theorem devAtAge_nonneg (m : Told H R) (la : ℕ+) (c : Weights) {u : ℝ} (adaptTime : ℝ)
    {Δ ρ ε Λ : ℝ} (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ)
    (hε : 0 < ε) (hΛ : 0 ≤ Λ) (σ : ℝ) : 0 ≤ devAtAge m la c u adaptTime Δ ρ ε σ Λ := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have h1 := mul_nonneg (div_pos (Real.exp_pos m.clockTolerance) m.rate_pos).le
    (potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ σ)
  exact devCost_nonneg c hε σ (by linarith [playedFrameErr_nonneg m hu hρ])

section Session

variable {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ Λ : ℝ}

/-- **The deviation costs of a set of frames of one speaker** (`run_sum_window_deviation_le`).
Take the rounds that end at the steps `k₀`, a set `J` of frames of the first `nr` rounds, and let
every sample of speaker `r` that plays a position at or below a frame of `J` be among the first
`N`. Then `devCost` of the deviations of the latencies from the levels of the rounds of the
frames, less `σ`, adds up over `J` to at most `devCost` of `calmDev` for every frame, `devCost`
of `calmDev + maxLat` for `mismatchBound` frames, and twice `devAtAge` at the age `Λ` for every
sample outside the barrier among the first `N`, plus the tail of `devAtAge` beyond `Λ`. -/
theorem run_sum_window_deviation_le (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R}
    {B n : ℕ → ℕ} (hreq : RunRequests m w la c u adaptTime r B n) (hu1 : u < 1)
    (hh : 0 < optGainE c m.rate) (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ ρ)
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
    (htl : 0 ≤ m.targetLatency) {ε : ℝ} (hε : 0 < ε) (σ : ℝ) {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (hΛ : 0 ≤ Λ) (J : Finset ℕ) (N : ℕ)
    (hJ : ∀ j ∈ J, j < (ToldConfig.ofTold m).capBlock
        * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr)
    (hK : ∀ k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j ∈ J, x ≤ (j : ℝ)) → k < N) :
    ∑ j ∈ J, devCost c ε σ
        (latencyDeviation w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r
          (fun j => roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
              (j / (ToldConfig.ofTold m).capBlock)) r - σ) j)
      ≤ (J.card : ℝ) * devCost c ε σ (calmDev m c u Δ ρ)
        + mismatchBound m la u nr
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + calmDev m c u Δ ρ)
          * devCost c ε σ (calmDev m c u Δ ρ + (paramsOfTold m la c u adaptTime).maxLat)
        + 2 * ((outsideCount m w la c u adaptTime r B n Δ ρ X N : ℝ)
            * devAtAge m la c u adaptTime Δ ρ ε σ Λ
          + refAgeTail m w la c u adaptTime r B n (devAtAge m la c u adaptTime Δ ρ ε σ) Λ N) := by
  classical
  have hu : 0 ≤ u := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hG : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have hpfe := playedFrameErr_nonneg m hu hρ0
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  set K := (Finset.range N).filter fun k =>
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome with hKdef
  have hdev := run_sum_deviation_le (Δ := Δ) (ρ := ρ) hw hd hreq hu hu1 hh hΔ hρ0 hfall.le hpass
    hkm hk hend htl σ hX J K (by rw [← ofTold_capBlock m]; exact hJ)
    (fun k x hx hj => Finset.mem_filter.2 ⟨Finset.mem_range.2 (hK k x hx hj), by rw [hx]; rfl⟩)
    (φ := devCost c ε σ) (fun a b ha hab => devCost_mono c hε σ ha hab)
    (devCost_nonneg c hε σ le_rfl)
  rw [← ofTold_capBlock m] at hdev
  -- the samples of high potential
  set S := K.filter (fun k => runFall m c u Δ
    < runPotential m w la c u adaptTime r B n Δ ρ X k) with hSdef
  have hψm : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      devCost c ε σ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * x
          + (paramsOfTold m la c u adaptTime).maxLat)
        ≤ devCost c ε σ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * y
          + (paramsOfTold m la c u adaptTime).maxLat) := fun x y hx hxy =>
    devCost_mono c hε σ (by have := mul_nonneg hG.le hx; linarith)
      (by have := mul_le_mul_of_nonneg_left hxy hG.le; linarith)
  have hpot : ∑ k ∈ S, devCost c ε σ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
        * runPotential m w la c u adaptTime r B n Δ ρ X k
        + (paramsOfTold m la c u adaptTime).maxLat)
      ≤ (S.card : ℝ) * devAtAge m la c u adaptTime Δ ρ ε σ Λ
        + refAgeTail m w la c u adaptTime r B n (devAtAge m la c u adaptTime Δ ρ ε σ) Λ N :=
    run_sum_apply_potential_le hw hd hreq hu hh hΔ hρ0 hX
      (abs_runAim_le m w la c u adaptTime htl r n σ) hΛ S (fun k hk => by
        obtain ⟨hkK, -⟩ := Finset.mem_filter.1 hk
        obtain ⟨hkN, hsome⟩ := Finset.mem_filter.1 hkK
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
        exact ⟨Finset.mem_range.1 hkN, x, run_post_of_plays m w la c adaptTime hreq hu hx⟩)
      (ψ := fun x => devCost c ε σ (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate * x
        + (paramsOfTold m la c u adaptTime).maxLat)) hψm
      (devCost_nonneg c hε σ (by linarith))
  have hcard : (S.card : ℝ) ≤ outsideCount m w la c u adaptTime r B n Δ ρ X N := by
    have : S.card ≤ outsideCount m w la c u adaptTime r B n Δ ρ X N :=
      Finset.card_le_card fun k hk => by
        obtain ⟨hkK, hc⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hkK).1, hc.le⟩
    exact_mod_cast this
  have hA0 : 0 ≤ devAtAge m la c u adaptTime Δ ρ ε σ Λ :=
    devCost_nonneg c hε σ (by
      have := mul_nonneg hG.le (potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ σ)
      linarith)
  have h5 := mul_le_mul_of_nonneg_right hcard hA0
  unfold calmDev
  linarith

/-- **The frame costs of a window, by the counts** (`run_frames_le_counts`). Take the rounds
that end at the steps `k₀`, let the frames captured in `[t₀, t₀ + t)` belong to the blocks of the
first `nr` rounds, each lasting at most `δ`, and let every sample of speaker `r` that plays a
position at or below such a frame be among the first `N r`. Then the synchronization, latency
and tracking costs of the window are at most `δ` times: `(1 + ε) (1 + θ)` times the cost of
holding the decisions of the rounds for their frames and the latency cost of the target latency
for the frames of round `0`; `(1 + ε)` times `shiftBound` for every frame; and the mean over the
speakers of `speakerFrameBound` at the samples outside the barrier and the tail of the ages. -/
theorem run_frames_le_counts (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
    {B n : Fin R → ℕ → ℕ} (hreq : ∀ r, RunRequests m w la c u adaptTime r (B r) (n r))
    (hu1 : u < 1) (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ)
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
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (t₀ t : Time)
    (hI : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      j < (ToldConfig.ofTold m).capBlock
        * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr)
    (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {N : Fin R → ℕ}
    (hK : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (∃ j, t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t ∧ x ≤ (j : ℝ)) → k < N r) :
    (c.sync : ℝ≥0∞) * alignedFrameAccrued w
          (w.syncCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la)) t₀ t
        + c.latency * alignedFrameAccrued w
          (w.latencyCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la)) t₀ t
        + c.tracking * alignedFrameAccrued w
          (w.trackingCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la)) t₀ t
      ≤ ENNReal.ofReal (δ * ((1 + ε) * ((1 + θ)
            * (((ToldConfig.ofTold m).capBlock : ℝ) * ((R : ℝ)⁻¹ * ∑ e ∈ Finset.range nr,
                (((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀
                    (e + 1) : ℕ) : ℝ)
                  - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ e)
                * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
                    (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                      k₀ e))
              + ((ToldConfig.ofTold m).capBlock : ℝ)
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
              (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (N r)))) := by
  classical
  have hu : 0 ≤ u := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hcalm := calmDev_nonneg m c (Δ := Δ) hu hρ0 hfall.le
  set plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la with hplays
  set Nf := (ToldConfig.ofTold m).capBlock
    * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr with hNf
  set lev : Fin R → ℕ → ℝ := fun r j =>
    roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
        (j / (ToldConfig.ofTold m).capBlock)) r - σ r with hlev
  set η : ℕ → Fin R → ℝ := fun j r =>
    if t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t
      then latencyDeviation w plays r (lev r) j else 0 with hηdef
  have hη0 : ∀ j r, 0 ≤ η j r := fun j r => by
    simp only [hηdef]
    split_ifs
    · exact latencyDeviation_nonneg w plays r (lev r) j
    · exact le_rfl
  refine (run_frames_le hR m w la c u adaptTime htl hkm hk plays hθ hε hδ0 σ σ₀ hη0 t₀ t hI hδ
    htgt (fun j h1 h2 r l hl => ?_)).trans ?_
  · simp only [hηdef]
    split_ifs with hP
    · unfold latencyDeviation
      rw [hl]
      exact le_rfl
    · exact absurd ⟨h1, h2⟩ hP
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hδ0)
  have hA : ∀ j, (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|))
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|) ^ 2)
      = (R : ℝ)⁻¹ * ∑ r, devCost c ε (σ r) (η j r) := fun j => by
    have e1 : ∑ r, ((c.latency : ℝ) * (η j r + |σ r|)
          + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) * (η j r + |σ r|) ^ 2)
        = (c.latency : ℝ) * ∑ r, (η j r + |σ r|)
          + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) * ∑ r, (η j r + |σ r|) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    unfold devCost
    rw [e1]
    ring
  rw [Finset.sum_congr rfl fun j _ => hA j, ← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg R))
  have h2 := run_sum_window_deviation_le (Δ := Δ) (Λ := Λ) hw hd (hreq r) hu1 hh hδu hΔ hρ0
    hpass hkm hk hend htl hε (σ r) (hX r) hΛ
    ((Finset.range Nf).filter fun j => t₀ ≤ w.source.capture j ∧ w.source.capture j < t₀ + t)
    (N r) (fun j hj => Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    (fun k x hx ⟨j, hj, hxj⟩ => hK r k x hx
      ⟨j, (Finset.mem_filter.1 hj).2.1, (Finset.mem_filter.1 hj).2.2, hxj⟩)
  have hO := run_outside_le_outsideBound (Λ := Λ) hw hd (hreq r) hg hh hδu hΔ hρ0 hρ hρr hmild
    htl (hX r) hΛ (N r)
  have h5 := mul_le_mul_of_nonneg_right hO
    (devAtAge_nonneg m la c adaptTime hu hh hΔ hρ0 hε hΛ (σ r))
  rw [add_assoc] at h2
  refine (sum_range_devCost_ite_le c hε (σ r) _ _ hcalm Nf h2).trans ?_
  unfold speakerFrameBound
  linarith

end Session

end Unisono.Solutions.Adaptive
