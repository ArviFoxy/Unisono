/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunFrames

/-!
# The frames of a run, by the round of the sender that captured them

The sender of the adaptive algorithm works in rounds and holds one decision of levels per round.
This file assigns every capture block, and with it every frame, to the round in which the sender
captured it, and sums a cost of the levels of the rounds over the frames.

* `blockRound`, `blockRound_eq`: for block counts `S e` at the starts of the rounds, the round of
  block `b` is the first `e` with `b < S (e + 1)`.
* `sum_blockRound`, `sum_range_mul_div`: a sum over the blocks, or over the frames, of a function
  of their round is the sum over the rounds of the function times the number of blocks of the
  round.
* `stepBlocks_mono`: the block counts at the ends of the rounds of a run do not decrease.
* `levelsCost`, `roundCentre`, `round_levelsCost_le`: the cost per second of the levels of round
  `e` around a centre is the cost `holdCost` of holding the decision of the round, divided by the
  number of speakers; in round `0`, whose levels are the target latency, it is at most the latency
  cost of the target latency.
* `sum_frames_levelsCost_le`: summed over the frames of the first `n` rounds, that cost is at most
  the size of a capture block times the cost of holding the decisions of the rounds for their
  blocks, plus the latency cost of the target latency for the blocks of round `0`.

What this file does not show: which levels the hosts hold when they play a frame.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

/-! ## The round of a block -/

/-- **The round of block `b`** (`blockRound`), for block counts `S e` at the starts of the rounds:
the first round `e` with `b < S (e + 1)`. -/
def blockRound (S : ℕ → ℕ) (b : ℕ) : ℕ := sInf {e | b < S (e + 1)}

/-- A block counted from the start of round `e` and before the start of round `e + 1` has round
`e`. -/
theorem blockRound_eq {S : ℕ → ℕ} (hS : Monotone S) {e b : ℕ} (h1 : S e ≤ b)
    (h2 : b < S (e + 1)) : blockRound S b = e := by
  unfold blockRound
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨e, h2⟩ fun e' he' => ?_)
  by_contra hlt
  have h3 : S (e' + 1) ≤ S e := hS (by omega)
  have h4 : b < S (e' + 1) := he'
  omega

/-- A block counted before the start of round `n` has a round before `n`. -/
theorem blockRound_lt {S : ℕ → ℕ} {n b : ℕ} (h : b < S n) (hS0 : S 0 = 0) : blockRound S b < n := by
  cases n with
  | zero => rw [hS0] at h; exact absurd h (Nat.not_lt_zero b)
  | succ n => exact Nat.lt_succ_of_le (Nat.sInf_le h)

/-- **A sum over the blocks of a function of their round** (`sum_blockRound`) is the sum over the
rounds of the function times the number of blocks of the round. -/
theorem sum_blockRound {S : ℕ → ℕ} (hS : Monotone S) (hS0 : S 0 = 0) (F : ℕ → ℝ) (n : ℕ) :
    ∑ b ∈ Finset.range (S n), F (blockRound S b)
      = ∑ e ∈ Finset.range n, ((S (e + 1) : ℝ) - S e) * F e := by
  induction n with
  | zero => rw [hS0, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  | succ n ih =>
    have hle : S n ≤ S (n + 1) := hS (Nat.le_succ n)
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_range_add_sum_Ico _ hle]
    congr 1
    have hc : ∀ b ∈ Finset.Ico (S n) (S (n + 1)), F (blockRound S b) = F n := fun b hb => by
      rw [Finset.mem_Ico] at hb
      rw [blockRound_eq hS hb.1 hb.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hle]

/-- A sum over the frames of a function of their block is the size of a block times the sum over
the blocks. -/
theorem sum_range_mul_div (B : ℕ) (hB : 0 < B) (F : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (B * N), F (j / B) = B * ∑ b ∈ Finset.range N, F b := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : B * N ≤ B * (N + 1) := Nat.mul_le_mul_left B (Nat.le_succ N)
    have hc : ∀ j ∈ Finset.Ico (B * N) (B * (N + 1)), F (j / B) = F N := fun j hj => by
      rw [Finset.mem_Ico] at hj
      rw [Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hj.1) (by rw [mul_comm]; exact hj.2)]
    have h2 : B * (N + 1) - B * N = B := by
      rw [Nat.mul_succ]
      omega
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih, Finset.sum_range_succ,
      Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, h2]
    ring

/-! ## The rounds of a run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- The block counts at the ends of the rounds do not decrease. -/
theorem stepBlocks_mono {k : ℕ → ℕ} (hkm : Monotone k) : Monotone (stepBlocks cfg p w la k) :=
  monotone_nat_of_le_succ fun e => by
    cases e with
    | zero => exact Nat.zero_le _
    | succ e => exact sender_capCount_mono cfg p w la (hkm (Nat.le_succ e))

omit [DecidableEq H] in
/-- **The cost per second of levels around a centre** (`levelsCost`), averaged over the speakers:
the synchronization cost of each level around the centre `μ`, and its latency and tracking
costs. -/
def levelsCost (lev : Fin R → ℝ) (μ : ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r, (p.weights.sync * (lev r - μ) ^ 2
    + (p.weights.latency * lev r + p.weights.tracking * (lev r - cfg.targetLatency) ^ 2))

/-- **The centre of round `e`** (`roundCentre`): the target latency in round `0`, and the grid
level of the centre of the decision of a later round. -/
def roundCentre (k : ℕ → ℕ) (e : ℕ) : ℝ :=
  if e = 0 then cfg.targetLatency else latencyGrid p.maxLat (stepDecision cfg p w la k e none)

/-- **The cost of the levels of a round** (`round_levelsCost_le`). When round `e` ends at step
`k e` for every round before the last of the first `n`, the cost per second of the levels of a
round `e < n` around its centre is at most the cost of holding the decision of the round, divided
by the number of speakers, plus the latency cost of the target latency in round `0`. -/
theorem round_levelsCost_le (hmax : 0 ≤ p.maxLat) (hlat : 0 ≤ p.weights.latency)
    (htl : 0 ≤ cfg.targetLatency) {k : ℕ → ℕ} {n : ℕ}
    (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1)
    (hhold : 0 ≤ holdCost cfg p (stepDecision cfg p w la k 0)) {e : ℕ} (he : e < n) :
    levelsCost cfg p (roundLevels cfg p w la e) (roundCentre cfg p w la k e)
      ≤ (R : ℝ)⁻¹ * holdCost cfg p (stepDecision cfg p w la k e)
        + if e = 0 then p.weights.latency * cfg.targetLatency else 0 := by
  have hRinv : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  cases e with
  | zero =>
    rw [roundLevels_zero, ite_eq_left rfl]
    unfold levelsCost roundCentre
    rw [ite_eq_left rfl]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (R : ℝ)⁻¹ * ((R : ℝ) * (p.weights.latency * cfg.targetLatency))
        ≤ p.weights.latency * cfg.targetLatency := by
      rcases Nat.eq_zero_or_pos R with h0 | hpos
      · subst h0
        simp only [Nat.cast_zero, zero_mul, mul_zero]
        exact mul_nonneg hlat htl
      · have hR : (R : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        rw [inv_mul_cancel_left₀ hR]
    have h2 := mul_nonneg hRinv hhold
    linarith
  | succ e =>
    obtain ⟨hk0, hk1⟩ := hk e he
    rw [roundLevels_succ cfg p w la hmax hk0 hk1, ite_eq_right (Nat.succ_ne_zero e), add_zero]
    unfold levelsCost roundCentre holdCost
    rw [ite_eq_right (Nat.succ_ne_zero e)]

/-- **The cost of the levels of the rounds, summed over the frames**
(`sum_frames_levelsCost_le`). Each frame `j` belongs to capture block `j / capBlock`, and each
block to the round in which the sender captured it. Summed over the frames of the first `n`
rounds, the cost per second of the levels of the round of the frame around the centre of the
round is at most the size of a capture block times the cost of holding the decisions of the
rounds for their blocks, divided by the number of speakers, plus the latency cost of the target
latency for the frames of round `0`. -/
theorem sum_frames_levelsCost_le (hmax : 0 ≤ p.maxLat) (hlat : 0 ≤ p.weights.latency)
    (htl : 0 ≤ cfg.targetLatency) {k : ℕ → ℕ} (hkm : Monotone k) {n : ℕ}
    (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1)
    (hhold : 0 ≤ holdCost cfg p (stepDecision cfg p w la k 0)) {B : ℕ} (hB : 0 < B) :
    ∑ j ∈ Finset.range (B * stepBlocks cfg p w la k n),
        levelsCost cfg p (roundLevels cfg p w la (blockRound (stepBlocks cfg p w la k) (j / B)))
          (roundCentre cfg p w la k (blockRound (stepBlocks cfg p w la k) (j / B)))
      ≤ B * ((R : ℝ)⁻¹ * ∑ e ∈ Finset.range n,
            (((stepBlocks cfg p w la k (e + 1) : ℕ) : ℝ) - stepBlocks cfg p w la k e)
              * holdCost cfg p (stepDecision cfg p w la k e))
        + B * stepBlocks cfg p w la k 1 * (p.weights.latency * cfg.targetLatency) := by
  have hS := stepBlocks_mono cfg p w la hkm
  have hdiff : ∀ e, (0 : ℝ) ≤ (stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e :=
    fun e => sub_nonneg.2 (Nat.cast_le.2 (hS (Nat.le_succ e)))
  rw [sum_range_mul_div B hB
    (fun b => levelsCost cfg p (roundLevels cfg p w la (blockRound (stepBlocks cfg p w la k) b))
      (roundCentre cfg p w la k (blockRound (stepBlocks cfg p w la k) b))),
    sum_blockRound hS rfl
      (fun e => levelsCost cfg p (roundLevels cfg p w la e) (roundCentre cfg p w la k e))]
  have hsum : ∑ e ∈ Finset.range n,
        ((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e)
          * levelsCost cfg p (roundLevels cfg p w la e) (roundCentre cfg p w la k e)
      ≤ ∑ e ∈ Finset.range n,
        (((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e)
            * ((R : ℝ)⁻¹ * holdCost cfg p (stepDecision cfg p w la k e))
          + if e = 0 then (stepBlocks cfg p w la k 1 : ℝ)
              * (p.weights.latency * cfg.targetLatency) else 0) :=
    Finset.sum_le_sum fun e he => by
      have h1 := mul_le_mul_of_nonneg_left
        (round_levelsCost_le cfg p w la hmax hlat htl hk hhold (Finset.mem_range.1 he)) (hdiff e)
      refine h1.trans (le_of_eq ?_)
      by_cases h0 : e = 0
      · subst h0
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have : (stepBlocks cfg p w la k 0 : ℝ) = 0 := by exact_mod_cast rfl
        rw [this]
        ring
      · rw [ite_eq_right h0, ite_eq_right h0]
        ring
  have hite : ∑ e ∈ Finset.range n, (if e = 0 then (stepBlocks cfg p w la k 1 : ℝ)
        * (p.weights.latency * cfg.targetLatency) else 0)
      ≤ (stepBlocks cfg p w la k 1 : ℝ) * (p.weights.latency * cfg.targetLatency) := by
    rw [Finset.sum_ite_eq' (Finset.range n) 0]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hlat htl)
  rw [Finset.sum_add_distrib] at hsum
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h3 := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add le_rfl hite)) hB0
  refine h3.trans (le_of_eq ?_)
  have e2 : ∑ e ∈ Finset.range n,
        ((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e)
          * ((R : ℝ)⁻¹ * holdCost cfg p (stepDecision cfg p w la k e))
      = (R : ℝ)⁻¹ * ∑ e ∈ Finset.range n,
        ((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e)
          * holdCost cfg p (stepDecision cfg p w la k e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [e2]
  ring

omit [DecidableEq H] in
/-- The cost per second of levels that are not negative is not negative. -/
theorem levelsCost_nonneg (hsync : 0 ≤ p.weights.sync) (hlat : 0 ≤ p.weights.latency)
    (htrk : 0 ≤ p.weights.tracking) {lev : Fin R → ℝ} (hlev : ∀ r, 0 ≤ lev r) (μ : ℝ) :
    0 ≤ levelsCost cfg p lev μ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ =>
    add_nonneg (mul_nonneg hsync (sq_nonneg _))
      (add_nonneg (mul_nonneg hlat (hlev r)) (mul_nonneg htrk (sq_nonneg _))))

/-- The levels of a round are not negative. -/
theorem roundLevels_nonneg (hmax : 0 ≤ p.maxLat) (htl : 0 ≤ cfg.targetLatency) {k : ℕ → ℕ} {n : ℕ}
    (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1) {e : ℕ} (he : e < n)
    (r : Fin R) : 0 ≤ roundLevels cfg p w la e r := by
  cases e with
  | zero => rw [roundLevels_zero]; exact htl
  | succ e =>
    obtain ⟨hk0, hk1⟩ := hk e he
    rw [roundLevels_succ cfg p w la hmax hk0 hk1]
    exact piecewiseGrid_nonneg hmax _

end Run

/-! ## The frames of the first rounds of a run -/

section Frames

open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
/-- What the shifts of the speakers add to the cost of levels is not negative. -/
theorem shiftBound_nonneg (c : Weights) {θ : ℝ} (hθ : 0 < θ) (σ : Fin R → ℝ) (σ₀ : ℝ) :
    0 ≤ shiftBound c θ σ σ₀ := by
  unfold shiftBound
  have hRinv : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  have h1 : 0 ≤ ∑ r, ((c.sync : ℝ) * (σ r - σ₀) ^ 2 + (c.tracking : ℝ) * σ r ^ 2) :=
    Finset.sum_nonneg fun r _ => add_nonneg (mul_nonneg c.sync.coe_nonneg (sq_nonneg _))
      (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))
  have h2 : 0 ≤ ∑ r, |σ r| := Finset.sum_nonneg fun r _ => abs_nonneg _
  have h3 : 0 < θ⁻¹ := inv_pos.2 hθ
  have h4 := mul_nonneg (show 0 ≤ 1 + θ⁻¹ by linarith) (mul_nonneg hRinv h1)
  have h5 := mul_nonneg c.latency.coe_nonneg (mul_nonneg hRinv h2)
  linarith

/-- **What the frames of the first rounds of a run cost** (`run_frames_le`). Let round `e` of the
sender end at step `k e` for every round before the last of the first `n`, and let the frames
captured in `[t₀, t₀ + t)` belong to the blocks of these rounds, each lasting at most `δ`. Let
every speaker `r` that plays such a frame `j` play it with a latency within `η j r` of the level
of the round of the frame, less a shift `σ r`. Then the synchronization, latency and tracking costs of
the frames of the window are at most `δ` times the following: `(1 + ε) (1 + θ)` times the cost of
holding the decisions of the rounds for their frames, divided by the number of speakers, and the
latency cost of the target latency for the frames of round `0`; `(1 + ε)` times `shiftBound` for
every frame; and for every frame the latency weight times the mean of `η j r + |σ r|` plus
`(1 + 1 / ε) (2 sync + tracking)` times the mean of its square. -/
theorem run_frames_le (hR : 0 < R) (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (htl : 0 ≤ m.targetLatency) {k : ℕ → ℕ} (hkm : Monotone k) {n : ℕ}
    (hk : ∀ e, e + 1 < n →
      (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k e) m.sender).epochId
          = e
        ∧ (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k e + 1)
          m.sender).epochId = e + 1)
    (plays : Fin R → ℕ → Option ℝ) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {η : ℕ → Fin R → ℝ} (hη0 : ∀ j r, 0 ≤ η j r) (t₀ t : Time)
    (hI : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      j < (ToldConfig.ofTold m).capBlock
        * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k n)
    (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency)
    (hη : ∀ j, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      ∀ r l, w.latency plays r j = some l →
        |l - (roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k)
              (j / (ToldConfig.ofTold m).capBlock)) r - σ r)| ≤ η j r) :
    (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost plays) t₀ t
        + c.latency * alignedFrameAccrued w (w.latencyCost plays) t₀ t
        + c.tracking * alignedFrameAccrued w (w.trackingCost plays) t₀ t
      ≤ ENNReal.ofReal (δ * ((1 + ε) * ((1 + θ)
            * (((ToldConfig.ofTold m).capBlock : ℝ) * ((R : ℝ)⁻¹ * ∑ e ∈ Finset.range n,
                (((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k
                    (e + 1) : ℕ) : ℝ)
                  - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k e)
                * holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
                    (stepDecision (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
                      k e))
              + ((ToldConfig.ofTold m).capBlock : ℝ)
                * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k 1
                * ((c.latency : ℝ) * m.targetLatency))
          + (((ToldConfig.ofTold m).capBlock
              * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k n : ℕ)
                : ℝ) * shiftBound c θ σ σ₀)
        + ∑ j ∈ Finset.range ((ToldConfig.ofTold m).capBlock
            * stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k n),
          ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|))
            + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
              * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|) ^ 2)))) := by
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m la c u adaptTime with hp
  set S := stepBlocks cfg p w la k with hS
  set N := cfg.capBlock * S n with hN
  have hcap : 0 < cfg.capBlock := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hmax : (0 : ℝ) ≤ p.maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hsync : (0 : ℝ) ≤ p.weights.sync := c.sync.coe_nonneg
  have hlat : (0 : ℝ) ≤ p.weights.latency := c.latency.coe_nonneg
  have htrk : (0 : ℝ) ≤ p.weights.tracking := c.tracking.coe_nonneg
  have htl' : (0 : ℝ) ≤ cfg.targetLatency := htl
  have hRinv : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg R)
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hround : ∀ j, j < N → blockRound S (j / cfg.capBlock) < n := fun j hj =>
    blockRound_lt (Nat.div_lt_of_lt_mul hj) rfl
  have hlev : ∀ j, j < N → ∀ r, 0 ≤ roundLevels cfg p w la (blockRound S (j / cfg.capBlock)) r :=
    fun j hj r => roundLevels_nonneg cfg p w la hmax htl' hk (hround j hj) r
  have hhold : 0 ≤ holdCost cfg p (stepDecision cfg p w la k 0) :=
    Finset.sum_nonneg fun r _ => add_nonneg (mul_nonneg hsync (sq_nonneg _))
      (add_nonneg (mul_nonneg hlat (piecewiseGrid_nonneg hmax _)) (mul_nonneg htrk (sq_nonneg _)))
  set G : ℕ → ℝ := fun j => (1 + ε) * ((1 + θ)
        * levelsCost cfg p (roundLevels cfg p w la (blockRound S (j / cfg.capBlock)))
          (roundCentre cfg p w la k (blockRound S (j / cfg.capBlock)))
        + shiftBound c θ σ σ₀)
      + ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|))
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|) ^ 2)) with hG
  have hpert0 : ∀ j, 0 ≤ (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|))
      + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
        * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|) ^ 2) := fun j =>
    add_nonneg (mul_nonneg c.latency.coe_nonneg (mul_nonneg hRinv
        (Finset.sum_nonneg fun r _ => add_nonneg (hη0 j r) (abs_nonneg _))))
      (mul_nonneg (mul_nonneg (by linarith)
          (by linarith [c.sync.coe_nonneg, c.tracking.coe_nonneg]))
        (mul_nonneg hRinv (Finset.sum_nonneg fun r _ => sq_nonneg _)))
  have hG0 : ∀ j ∈ Finset.range N, 0 ≤ G j := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    have h1 := levelsCost_nonneg cfg p hsync hlat htrk (hlev j hj')
      (roundCentre cfg p w la k (blockRound S (j / cfg.capBlock)))
    have h2 := shiftBound_nonneg c hθ σ σ₀
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) h1) h2))
      (hpert0 j)
  have hGle : ∀ j ∈ Finset.range N, t₀ ≤ w.source.capture j → w.source.capture j < t₀ + t →
      (c.sync : ℝ≥0∞) * w.syncCost plays j + c.latency * w.latencyCost plays j
          + c.tracking * w.trackingCost plays j ≤ ENNReal.ofReal (G j) := fun j hj hj1 hj2 => by
    have hj' := Finset.mem_range.1 hj
    have h := frameCost_le_of_levels hR c (w := w) (plays := plays)
      (roundCentre cfg p w la k (blockRound S (j / cfg.capBlock))) σ₀ hθ hε (hlev j hj')
      (hη0 j) (hη j hj1 hj2) (htgt j)
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hG]
    exact add_assoc _ _ _
  rw [alignedFrameAccrued_weighted]
  have hA := alignedFrameAccrued_le_sum w _ t₀ t (Finset.range N) (G := G) (δ := δ)
    (fun j h1 h2 => Finset.mem_range.2 (hI j h1 h2)) hδ0 (fun j _ => hδ j) hG0 hGle
  refine hA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hδ0))
  have hsplit : ∑ j ∈ Finset.range N, G j
      = (1 + ε) * ((1 + θ) * ∑ j ∈ Finset.range N,
            levelsCost cfg p (roundLevels cfg p w la (blockRound S (j / cfg.capBlock)))
              (roundCentre cfg p w la k (blockRound S (j / cfg.capBlock)))
          + (N : ℝ) * shiftBound c θ σ σ₀)
        + ∑ j ∈ Finset.range N, ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|))
          + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
            * ((R : ℝ)⁻¹ * ∑ r, (η j r + |σ r|) ^ 2)) := by
    rw [hG, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit]
  have hsum := sum_frames_levelsCost_le cfg p w la hmax hlat htl' hkm hk hhold hcap
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 + θ by linarith)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 (le_refl ((N : ℝ) * shiftBound c θ σ σ₀)))
    (show 0 ≤ 1 + ε by linarith)
  exact add_le_add h2 le_rfl

end Frames

end Unisono.Solutions.Adaptive
