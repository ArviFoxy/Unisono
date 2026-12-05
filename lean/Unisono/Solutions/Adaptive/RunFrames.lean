/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunOutput

/-!
# What the frames of a run of the algorithm cost

The synchronization, latency and tracking costs of the frames that a run of the adaptive
algorithm plays, in every world with devices.

* `run_frame_latency_le`: a played frame has the latency `z (k + 1) - 1 / rate` of the sample `k`
  that plays it, up to `frameErr`, `(e^κ (ρ + 1) - 1) / rate` and `e^κ / rate` times the
  potential after that sample. Here `z` is any latency sequence with positions `X`
  (`Unisono.Solutions.Adaptive.RunTracking`).
* `sq_add_le_young`: `(a + b)² ≤ (1 + θ) a² + (1 + 1 / θ) b²`.
* `shiftBound`, `coupledObj_shift_le`: the cost `coupledObj` of the latencies `max 0 (lev r - σ r)`
  that the levels `lev r` have when speaker `r` is shifted by `σ r` is at most `1 + θ` times the
  cost of the levels around any centre, plus `shiftBound`, which depends on the shifts only.
* `coupledObj_le_holdCost`: for the grid levels of a decision, that cost of the levels is the cost
  `holdCost` of holding the decision, which the algorithm minimizes, divided by the number of
  speakers.

What this file does not show: which levels the hosts hold when the frames are played.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-! ## The latency of a played frame -/

/-- **The latency of a played frame** (`run_frame_latency_le`). Let `X k` be the position whose
latency at output sample `k` of speaker `r` is `z k`. A frame `n` that speaker `r` plays is
played between two samples `k` and `k + 1`, and its latency is `z (k + 1) - 1 / rate` up to
`frameErr + (e^κ (ρ + 1) - 1) / rate` plus `e^κ / rate` times the potential after sample `k`. -/
theorem run_frame_latency_le (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {j : ℕ} {l : ℝ}
    (hl : w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l) :
    ∃ k x y, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x
      ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y
      ∧ x ≤ (j : ℝ) ∧ (j : ℝ) ≤ y
      ∧ |l - (z (k + 1) - 1 / m.rate)|
        ≤ frameErr m u + (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate
          + Real.exp m.clockTolerance / m.rate
            * runPotential m w la c u adaptTime r B n Δ ρ X k := by
  obtain ⟨k, x, y, hx, hy, hxj, hjy, hfr⟩ := abs_frameLatency_sub_le hw hd
    ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) hu
    (fun r' k' x' y' hx' hy' _ _ => by
      obtain ⟨b₁, n₁, hk₁, hb₁, he₁, -⟩ := exists_asked_step_of_plays _ w la hx'
      obtain ⟨b₂, n₂, hk₂, hb₂, he₂, -⟩ := exists_asked_step_of_plays _ w la hy'
      obtain ⟨h1, h2, h3⟩ := adaptiveCodedSolutionOfTold_lqr_step m la c u adaptTime w hk₁ hb₁ he₁
        hx' hk₂ hb₂ he₂ hy'
      set s := stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r'
        n₁ b₁ k' with hs
      have hs' : s = (x', s.2) := Prod.ext h1 rfl
      rw [← h2, h3, hs']
      exact abs_step_sub_one_le hu (x', s.2)) hl
  refine ⟨k, x, y, hx, hy, hxj, hjy, ?_⟩
  have hlat := run_latency_le hw hd la c adaptTime hreq hu hh hΔ hX (ρ := ρ) (Δ := Δ) hx
  have e : (Real.exp m.clockTolerance
        * (ρ + runPotential m w la c u adaptTime r B n Δ ρ X k + 1) - 1) / m.rate
      = (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate
        + Real.exp m.clockTolerance / m.rate
          * runPotential m w la c u adaptTime r B n Δ ρ X k := by ring
  rw [e] at hlat
  have htri := abs_sub_le l ((w.speaker r).out k - w.captured x) (z (k + 1) - 1 / m.rate)
  linarith

/-! ## The cost of shifted levels -/

/-- `(a + b)² ≤ (1 + θ) a² + (1 + 1 / θ) b²`. -/
theorem sq_add_le_young {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + θ⁻¹) * b ^ 2 := by
  have h : 0 ≤ θ * (a - θ⁻¹ * b) ^ 2 := mul_nonneg hθ.le (sq_nonneg _)
  have e : θ * (a - θ⁻¹ * b) ^ 2 = θ * a ^ 2 - 2 * a * b + θ⁻¹ * b ^ 2 := by
    field_simp
    ring
  nlinarith

/-- **What the shifts of the speakers add to the cost of levels** (`shiftBound`): for shifts `σ r`
and any reference shift `σ₀`, `1 + 1 / θ` times the synchronization cost of the shifts around `σ₀`
and their tracking cost, plus the latency cost of their sizes. -/
def shiftBound (c : Weights) (θ : ℝ) (σ : Fin R → ℝ) (σ₀ : ℝ) : ℝ :=
  (1 + θ⁻¹) * ((R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * (σ r - σ₀) ^ 2 + (c.tracking : ℝ) * σ r ^ 2))
    + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, |σ r|)

/-- **The cost of shifted levels** (`coupledObj_shift_le`). Let speaker `r` hold the level
`lev r ≥ 0` and be shifted by `σ r`, so that its latency is `max 0 (lev r - σ r)`. For any centre
`μ`, reference shift `σ₀` and `θ > 0`, the cost `coupledObj` of these latencies is at most `1 + θ`
times the mean over the speakers of the synchronization cost of the level around `μ`, its latency
cost and its tracking cost, plus `shiftBound`. -/
theorem coupledObj_shift_le (c : Weights) (L_tgt : ℝ) {θ : ℝ} (hθ : 0 < θ) {lev : Fin R → ℝ}
    (hlev : ∀ r, 0 ≤ lev r) (σ : Fin R → ℝ) (μ σ₀ : ℝ) :
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => max 0 (lev r - σ r))
      ≤ (1 + θ) * ((R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * (lev r - μ) ^ 2
          + ((c.latency : ℝ) * lev r + (c.tracking : ℝ) * (lev r - L_tgt) ^ 2)))
        + shiftBound c θ σ σ₀ := by
  have hRinv : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  have hs := c.sync.coe_nonneg
  have hl := c.latency.coe_nonneg
  have ht := c.tracking.coe_nonneg
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
  set L : Fin R → ℝ := fun r => max 0 (lev r - σ r) with hL
  -- the latency of a speaker is within its shift of its level
  have hnear : ∀ r, |L r - lev r| ≤ |σ r| := fun r => by
    rw [hL]
    dsimp only
    rcases le_total 0 (lev r - σ r) with h | h
    · rw [max_eq_right h]
      have e : lev r - σ r - lev r = -σ r := by ring
      rw [e, abs_neg]
    · rw [max_eq_left h, zero_sub, abs_neg, abs_of_nonneg (hlev r)]
      exact le_trans (by linarith) (le_abs_self _)
  -- synchronization
  have hvar : Optimal.V2.varFin L ≤ (R : ℝ)⁻¹ * ∑ r, ((1 + θ) * (lev r - μ) ^ 2
      + (1 + θ⁻¹) * (σ r - σ₀) ^ 2) := by
    refine (Optimal.V2.varFin_le_meanSq L (max 0 (μ - σ₀))).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hRinv)
    have h1 : |L r - max 0 (μ - σ₀)| ≤ |(lev r - σ r) - (μ - σ₀)| := by
      rw [hL]
      dsimp only
      rw [max_comm 0 (lev r - σ r), max_comm 0 (μ - σ₀)]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : (L r - max 0 (μ - σ₀)) ^ 2 ≤ ((lev r - μ) + (-(σ r - σ₀))) ^ 2 := by
      rw [← sq_abs (L r - max 0 (μ - σ₀)), ← sq_abs ((lev r - μ) + (-(σ r - σ₀)))]
      refine pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_of_eq ?_)) 2
      congr 1
      ring
    have h3 := sq_add_le_young hθ (lev r - μ) (-(σ r - σ₀))
    rw [neg_sq] at h3
    exact h2.trans h3
  -- one speaker's latency and tracking
  have hone : ∀ r, Optimal.V2.levelPenalty c L_tgt (L r) + 0
      ≤ (1 + θ) * ((c.latency : ℝ) * lev r + (c.tracking : ℝ) * (lev r - L_tgt) ^ 2)
        + ((1 + θ⁻¹) * ((c.tracking : ℝ) * σ r ^ 2) + (c.latency : ℝ) * |σ r|) := fun r => by
    have hn := abs_le.1 (hnear r)
    have h1 : L r ≤ lev r + |σ r| := by linarith [hn.2]
    have h2 : (L r - L_tgt) ^ 2 ≤ (1 + θ) * (lev r - L_tgt) ^ 2 + (1 + θ⁻¹) * σ r ^ 2 := by
      have h3 := sq_add_le_young hθ (lev r - L_tgt) (L r - lev r)
      have e : lev r - L_tgt + (L r - lev r) = L r - L_tgt := by ring
      rw [e] at h3
      have h4 : (L r - lev r) ^ 2 ≤ σ r ^ 2 := by
        rw [← sq_abs (L r - lev r), ← sq_abs (σ r)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hnear r) 2
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + θ⁻¹ by linarith)
      linarith
    unfold Optimal.V2.levelPenalty
    have h6 := mul_le_mul_of_nonneg_left h1 hl
    have h7 := mul_le_mul_of_nonneg_left h2 ht
    have h8 : 0 ≤ θ * ((c.latency : ℝ) * lev r) := mul_nonneg hθ.le (mul_nonneg hl (hlev r))
    nlinarith
  unfold coupledObj shiftBound
  have hA := mul_le_mul_of_nonneg_left hvar hs
  have hB := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hone r)
    hRinv
  refine (add_le_add hA hB).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ## The cost of one frame against levels that are shifted -/

omit [DecidableEq H] in
/-- **The cost of one frame against shifted levels** (`frameCost_le_of_levels`). Let every speaker
`r` that plays frame `n` play it with a latency within `η r` of `lev r - σ r`, where `lev r ≥ 0`.
For any centre `μ`, reference shift `σ₀`, `θ > 0` and `ε > 0`, the weighted synchronization,
latency and tracking cost of the frame is at most `(1 + ε)` times `(1 + θ)` times the mean over the
speakers of the cost of the levels around `μ`, plus `shiftBound`, plus the latency weight times the
mean of `η r + |σ r|`, plus `(1 + 1 / ε) (2 sync + tracking)` times the mean of its square. -/
theorem frameCost_le_of_levels (hR : 0 < R) (c : Weights) {w : World H R}
    {plays : Fin R → ℕ → Option ℝ} {lev σ η : Fin R → ℝ} {L_tgt θ ε : ℝ} {n : ℕ} (μ σ₀ : ℝ)
    (hθ : 0 < θ) (hε : 0 < ε) (hlev : ∀ r, 0 ≤ lev r) (hη0 : ∀ r, 0 ≤ η r)
    (hη : ∀ r l, w.latency plays r n = some l → |l - (lev r - σ r)| ≤ η r)
    (htgt : w.target n = L_tgt) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal ((1 + ε) * ((1 + θ) * ((R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * (lev r - μ) ^ 2
            + ((c.latency : ℝ) * lev r + (c.tracking : ℝ) * (lev r - L_tgt) ^ 2)))
          + shiftBound c θ σ σ₀)
        + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (η r + |σ r|))
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * ((R : ℝ)⁻¹ * ∑ r, (η r + |σ r|) ^ 2)) := by
  set L : Fin R → ℝ := fun r => max 0 (lev r - σ r) with hL
  have hL0 : ∀ r, 0 ≤ L r := fun r => le_max_left _ _
  have hη'0 : ∀ r (_ : ℕ), 0 ≤ η r + |σ r| := fun r _ => add_nonneg (hη0 r) (abs_nonneg _)
  have hη' : ∀ r l, w.latency plays r n = some l → |l - L r| ≤ η r + |σ r| := fun r l hl => by
    have h1 := hη r l hl
    have h2 : |(lev r - σ r) - L r| ≤ |σ r| := by
      rw [hL]
      dsimp only
      rcases le_total 0 (lev r - σ r) with h | h
      · rw [max_eq_right h, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left h, sub_zero, abs_of_nonpos h]
        exact le_trans (by linarith [hlev r]) (le_abs_self _)
    have h3 := abs_sub_le l (lev r - σ r) (L r)
    linarith
  have hframe := frameCost_le_of_frame hR c (η := fun r _ => η r + |σ r|) hη' hL0
    (fun r => hη'0 r n) htgt
  have hobj0 := coupledObj_zero_nonneg c L_tgt L hL0
  have hpert0 := framePerturb_nonneg c L L_tgt hη'0 n
  rw [← ENNReal.ofReal_add hobj0 hpert0] at hframe
  refine hframe.trans (ENNReal.ofReal_le_ofReal ?_)
  have hyoung := framePerturb_le_young hR c L L_tgt (fun r _ => η r + |σ r|) n hε hL0
  have hshift := coupledObj_shift_le c L_tgt hθ hlev σ μ σ₀
  have habs : ∀ r, abs (η r + |σ r|) = η r + |σ r| := fun r => abs_of_nonneg (hη'0 r n)
  simp only [habs] at hyoung
  have hmul := mul_le_mul_of_nonneg_left hshift (show 0 ≤ 1 + ε by linarith)
  linarith

/-! ## The frames of a window -/

omit [DecidableEq H] in
/-- **The cost of the frames captured in a window, as a finite sum**
(`alignedFrameAccrued_le_sum`). If the frames captured in `[t₀, t₀ + t)` lie in the finite set
`I`, each lasts at most `δ`, and frame `n` costs at most `G n`, the cost that the frames of the
window accrue is at most `δ` times the sum of `G` over `I`. -/
theorem alignedFrameAccrued_le_sum (w : World H R) (cost : ℕ → ℝ≥0∞) (t₀ t : Time)
    (I : Finset ℕ) {G : ℕ → ℝ} {δ : ℝ}
    (hI : ∀ n, t₀ ≤ w.source.capture n → w.source.capture n < t₀ + t → n ∈ I)
    (hδ0 : 0 ≤ δ) (hδ : ∀ n ∈ I, w.source.capture (n + 1) - w.source.capture n ≤ δ)
    (hG0 : ∀ n ∈ I, 0 ≤ G n)
    (hG : ∀ n ∈ I, t₀ ≤ w.source.capture n → w.source.capture n < t₀ + t →
      cost n ≤ ENNReal.ofReal (G n)) :
    alignedFrameAccrued w cost t₀ t ≤ ENNReal.ofReal (δ * ∑ n ∈ I, G n) := by
  classical
  unfold alignedFrameAccrued World.accruedFrames World.framesFrom
  calc (∑' n, if w.source.capture n < t₀ + t then
          (if t₀ ≤ w.source.capture n then cost n else 0)
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      ≤ ∑' n, if n ∈ I then ENNReal.ofReal (δ * G n) else 0 := by
        refine tsum_le_tsum fun n => ?_
        by_cases h1 : w.source.capture n < t₀ + t
        · by_cases h2 : t₀ ≤ w.source.capture n
          · have hn := hI n h2 h1
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hn, mul_comm δ (G n),
              ENNReal.ofReal_mul (hG0 n hn)]
            exact mul_le_mul' (hG n hn h2 h1) (ENNReal.ofReal_le_ofReal (hδ n hn))
          · rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
            exact zero_le
        · rw [ite_eq_right h1]
          exact zero_le
    _ = ∑ n ∈ I, ENNReal.ofReal (δ * G n) := by
        rw [tsum_eq_sum (s := I) (fun n hn => ite_eq_right hn)]
        exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
    _ = ENNReal.ofReal (δ * ∑ n ∈ I, G n) := by
        rw [Finset.mul_sum]
        exact (ENNReal.ofReal_sum_of_nonneg fun n hn => mul_nonneg hδ0 (hG0 n hn)).symm

omit [DecidableEq H] in
/-- The weighted synchronization, latency and tracking costs that the frames of a window accrue
are the accrued cost of the weighted sum of the three costs of each frame. -/
theorem alignedFrameAccrued_weighted (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ t : Time) :
    (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost plays) t₀ t
        + c.latency * alignedFrameAccrued w (w.latencyCost plays) t₀ t
        + c.tracking * alignedFrameAccrued w (w.trackingCost plays) t₀ t
      = alignedFrameAccrued w (fun n => (c.sync : ℝ≥0∞) * w.syncCost plays n
          + c.latency * w.latencyCost plays n + c.tracking * w.trackingCost plays n) t₀ t := by
  have hadd : ∀ f g : ℕ → ℝ≥0∞, w.framesFrom t₀ (fun n => f n + g n)
      = fun n => w.framesFrom t₀ f n + w.framesFrom t₀ g n := fun f g => by
    funext n
    unfold World.framesFrom
    split_ifs <;> simp
  have hmul : ∀ (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞), w.framesFrom t₀ (fun n => a * f n)
      = fun n => a * w.framesFrom t₀ f n := fun a f => by
    funext n
    unfold World.framesFrom
    split_ifs <;> simp
  unfold alignedFrameAccrued
  rw [hadd, hadd, hmul, hmul, hmul, accruedFrames_add, accruedFrames_add,
    accruedFrames_const_mul, accruedFrames_const_mul, accruedFrames_const_mul]

/-! ## The cost of holding a decision -/

omit [DecidableEq H] in
/-- The weights of the level search of the algorithm on synchronization, latency and tracking
are those of the objective. -/
theorem paramsOfTold_weights (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    (paramsOfTold m la c u adaptTime).weights.sync = c.sync
      ∧ (paramsOfTold m la c u adaptTime).weights.latency = c.latency
      ∧ (paramsOfTold m la c u adaptTime).weights.tracking = c.tracking :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq H] in
/-- **The cost of the levels of a decision, shifted** (`coupledObj_le_holdCost`). When the
speakers hold the grid levels of the decision `x` and speaker `r` is shifted by `σ r`, the cost
`coupledObj` of their latencies is at most `1 + θ` times the cost `holdCost` of holding the
decision, divided by the number of speakers, plus `shiftBound`. -/
theorem coupledObj_le_holdCost (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : Decision R) (σ : Fin R → ℝ) (σ₀ : ℝ) :
    coupledObj R c m.targetLatency (fun _ _ => 0)
        (fun r => max 0 (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (x (some r)) - σ r))
      ≤ (1 + θ) * ((R : ℝ)⁻¹
          * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) x)
        + shiftBound c θ σ σ₀ := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have h := coupledObj_shift_le c m.targetLatency hθ
    (lev := fun r => latencyGrid (paramsOfTold m la c u adaptTime).maxLat (x (some r)))
    (fun r => piecewiseGrid_nonneg hmax _) σ
    (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (x none)) σ₀
  refine h.trans (le_of_eq ?_)
  obtain ⟨h1, h2, h3⟩ := paramsOfTold_weights m la c u adaptTime
  unfold holdCost
  rw [h1, h2, h3]
  rfl

end Unisono.Solutions.Adaptive
