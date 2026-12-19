/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RoundCaptured

/-!
# Frames played under a round other than the one that captured them

A frame is captured in one round of the sender and played by a speaker whose host holds a round.
The two differ only near the ends of the rounds: a host is never behind the round that captured
its capture reference, and it is never ahead of the sender.

* `blockRound_le_of_capturedBy`: a block captured while the round of the sender was at most `ρ`
  has a round of at most `ρ`.
* `card_blockRound_sub_ne_le`: at most `c` blocks per round have a round other than that of the
  block `c` blocks before.
* `run_played_ref`: a played sample was requested before it left the device, and its position is
  at most a capture block and the lookahead after the capture reference of the host.
* `capRef_capturedBy_all`: the capture reference of every host, the sender included.
* `run_blockRound_le_runRound`: for a frame at or before the position of a played sample, the
  round of the block `la / capBlock + 2` blocks before is at most the round of the host.
* `card_capture_window_le`: the frames captured in a window of length `W` number at most
  `rate e^κ W + 1`.
* `run_frame_capture_window`: a frame played after the sender has left a round was captured
  shortly before.
* `card_mismatch_le`: the frames of bounded latency that are played under a round other than the
  one that captured them number at most a constant per round.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Rounds of blocks -/

/-- A block counted before the start of round `n` is counted from the start of its round and
before the start of the next. -/
theorem blockRound_spec {S : ℕ → ℕ} {n b : ℕ} (h : b < S n) (hS0 : S 0 = 0) :
    S (blockRound S b) ≤ b ∧ b < S (blockRound S b + 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, hS0] at h
      exact absurd h (Nat.not_lt_zero b)
    · exact h0
  have hne : {e | b < S (e + 1)}.Nonempty := ⟨n - 1, by
    show b < S (n - 1 + 1)
    rw [Nat.sub_add_cancel hn]
    exact h⟩
  have hmem : b < S (blockRound S b + 1) := Nat.sInf_mem hne
  refine ⟨?_, hmem⟩
  rcases Nat.eq_zero_or_pos (blockRound S b) with h0 | h0
  · rw [h0, hS0]
    exact Nat.zero_le b
  · by_contra hlt
    have h1 : blockRound S b - 1 ∈ {e | b < S (e + 1)} := by
      show b < S (blockRound S b - 1 + 1)
      rw [Nat.sub_add_cancel h0]
      exact not_le.1 hlt
    have h2 : blockRound S b ≤ blockRound S b - 1 := Nat.sInf_le h1
    omega

/-- **At most `c` blocks per round have a round other than that of the block `c` blocks before**
(`card_blockRound_sub_ne_le`). -/
theorem card_blockRound_sub_ne_le {S : ℕ → ℕ} (hS : Monotone S) (hS0 : S 0 = 0) (c n : ℕ) :
    ((Finset.range (S n)).filter fun b => blockRound S (b - c) ≠ blockRound S b).card ≤ n * c := by
  have hsub : ((Finset.range (S n)).filter fun b => blockRound S (b - c) ≠ blockRound S b)
      ⊆ (Finset.range n).biUnion fun e => Finset.Ico (S e) (S e + c) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbn, hne⟩ := hb
    obtain ⟨h1, h2⟩ := blockRound_spec hbn hS0
    rw [Finset.mem_biUnion]
    refine ⟨blockRound S b, Finset.mem_range.2 (blockRound_lt hbn hS0), ?_⟩
    rw [Finset.mem_Ico]
    refine ⟨h1, ?_⟩
    by_contra hge
    exact hne (blockRound_eq hS (by omega) (by omega))
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hc : ∀ e ∈ Finset.range n, (Finset.Ico (S e) (S e + c)).card = c := fun e _ => by
    rw [Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **A block captured while the round of the sender was at most `ρ` has a round of at most
`ρ`** (`blockRound_le_of_capturedBy`), for the rounds that end at the steps `k`. -/
theorem blockRound_le_of_capturedBy {k : ℕ → ℕ} {n : ℕ}
    (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1) {b ρ : ℕ}
    (hb : b < stepBlocks cfg p w la k n) (hcap : CapturedBy cfg p w la b ρ) :
    blockRound (stepBlocks cfg p w la k) b ≤ ρ := by
  by_cases hρ : ρ + 1 < n
  · obtain ⟨s, h1, h2⟩ := hcap
    obtain ⟨hk0, hk1⟩ := hk ρ hρ
    have hs : s ≤ k ρ := by
      by_contra hlt
      have h3 : (hostAt cfg p w la (k ρ + 1) cfg.sender).epochId
          ≤ (hostAt cfg p w la s cfg.sender).epochId :=
        sender_epochId_mono cfg p w la (show k ρ + 1 ≤ s by omega)
      omega
    have hcc : (hostAt cfg p w la s cfg.sender).capCount
        ≤ (hostAt cfg p w la (k ρ) cfg.sender).capCount := sender_capCount_mono cfg p w la hs
    have hlt : b < stepBlocks cfg p w la k (ρ + 1) := lt_of_lt_of_le h1 hcc
    exact Nat.sInf_le hlt
  · have h1 := blockRound_lt hb (show stepBlocks cfg p w la k 0 = 0 from rfl)
    omega

end Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-- **A played sample** (`run_played_ref`) was requested before it left the device, and its
position is at most a capture block and the lookahead after the frame of the capture reference
that its host holds when it handles the request. -/
theorem run_played_ref (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) {k : ℕ}
    {x : ℝ} (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    (w.speaker r).asked (B k) < (w.speaker r).out k
      ∧ ∃ ref refRead tgt,
        (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (n k)
          (w.host r)).capRef = some (ref, refRead, tgt)
        ∧ x ≤ (ref : ℝ) + (m.devBlockSize none : ℝ) + ((la : ℕ) : ℝ) := by
  have hu' : 0 ≤ (paramsOfTold m la c u adaptTime).speedBound := by
    rw [(paramsOfTold_gains m la c u adaptTime).2.2]
    exact hu
  constructor
  · have hx' : (adaptiveCodedSolution (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime)).plays w (paramsOfTold m la c u adaptTime).lookahead r k
        = some x := hx
    rw [plays_eq_of_asked (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w (hreq k).1
      (hreq k).2.1 (hreq k).2.2] at hx'
    split_ifs at hx' with hc
    exact hc.1
  · have hk := run_post_of_plays m w la c adaptTime hreq hu hx
    obtain ⟨hgd, hcand⟩ := (stepAskedPost_fst_eq_iff (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la hreq hu').1 hk
    unfold askedGuard at hgd
    simp only [Bool.and_eq_true] at hgd
    have ha := hgd.2
    unfold ageBounded at ha
    rcases hc : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) (n k)).capRef with _ | ⟨ref, refRead, tgt⟩
    · simp [hc] at ha
    simp only [hc, decide_eq_true_eq] at ha
    rw [hcand] at ha
    have hcb : (ToldConfig.ofTold m).capBlock = m.devBlockSize none := ofTold_capBlock m
    have hla : (paramsOfTold m la c u adaptTime).lookahead = la := rfl
    rw [hcb, hla] at ha
    exact ⟨ref, refRead, tgt, hc, ha.2⟩

/-- **The round of a host is not behind the round in which the block of its capture reference
was captured**, for every host (`capRef_capturedBy_all`). -/
theorem capRef_capturedBy_all (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ)
    (h : H) {ref : ℕ} {cr tl : ℝ}
    (hc : (hostAt (ToldConfig.ofTold m) p w la n h).capRef = some (ref, cr, tl)) :
    CapturedBy (ToldConfig.ofTold m) p w la (ref / (ToldConfig.ofTold m).capBlock)
      (hostAt (ToldConfig.ofTold m) p w la n h).epochId := by
  by_cases hh : h = m.sender
  · subst hh
    have hpos : 0 < (ToldConfig.ofTold m).capBlock := by
      rw [ofTold_capBlock]
      exact m.devBlockSize_pos none
    have hinv := (hostStateAt_capRef_invariants hw p la n).1
    rcases Nat.eq_zero_or_pos
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).handedNext with h0 | h0
    · have hnone : (hostAt (ToldConfig.ofTold m) p w la n m.sender).capRef = none :=
        hinv.2.2.1 h0
      rw [hnone] at hc
      cases hc
    · obtain ⟨b, hb⟩ := Nat.exists_eq_add_one_of_ne_zero h0.ne'
      obtain ⟨cr', tl', hcr⟩ := hinv.2.2.2 b hb
      have hcr' : (hostAt (ToldConfig.ofTold m) p w la n m.sender).capRef
          = some (b * (ToldConfig.ofTold m).capBlock, cr', tl') := hcr
      rw [hcr'] at hc
      have href : b * (ToldConfig.ofTold m).capBlock = ref :=
        congrArg Prod.fst (Option.some.inj hc)
      have hcount : (hostAt (ToldConfig.ofTold m) p w la n m.sender).capCount
          = ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).handedNext := hinv.1
      refine ⟨n, ?_, le_rfl⟩
      rw [← href, Nat.mul_div_cancel _ hpos]
      show b < (hostAt (ToldConfig.ofTold m) p w la n m.sender).capCount
      rw [hcount, hb]
      exact Nat.lt_succ_self b
  · exact capRef_capturedBy hw p la n hh hc

/-- **The round of a host against the round of the frames that it plays**
(`run_blockRound_le_runRound`): for a frame `j` at or before the position of a played sample
`k`, the round of the block `la / capBlock + 2` blocks before the block of `j` is at most the
round that the host of the speaker holds when it handles the request of sample `k`. -/
theorem run_blockRound_le_runRound (hw : Devices m f d w)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) {k₀ : ℕ → ℕ} {nr : ℕ}
    (hk : ∀ e, e + 1 < nr →
      (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k₀ e)
        (ToldConfig.ofTold m).sender).epochId = e
      ∧ (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (k₀ e + 1)
        (ToldConfig.ofTold m).sender).epochId = e + 1) {k : ℕ} {y : ℝ}
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some y) {j : ℕ}
    (hj : (j : ℝ) ≤ y)
    (hjn : j / m.devBlockSize none
      < stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr) :
    blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
        (j / m.devBlockSize none - ((la : ℕ) / m.devBlockSize none + 2))
      ≤ runRound m w la c u adaptTime r n k := by
  obtain ⟨-, ref, refRead, tgt, hc, hle⟩ := run_played_ref hreq hu hy
  have hcap := capRef_capturedBy_all hw (paramsOfTold m la c u adaptTime) la (n k) (w.host r) hc
  rw [ofTold_capBlock] at hcap
  have hcb : 0 < m.devBlockSize none := m.devBlockSize_pos none
  have hjle : j ≤ ref + (la : ℕ) + m.devBlockSize none := by
    have h1 : (j : ℝ) ≤ ((ref + (la : ℕ) + m.devBlockSize none : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have h1 : j / m.devBlockSize none
      ≤ (ref + (la : ℕ) + m.devBlockSize none) / m.devBlockSize none :=
    Nat.div_le_div_right hjle
  rw [Nat.add_div_right _ hcb] at h1
  have h2 : (ref + (la : ℕ)) / m.devBlockSize none
      ≤ ref / m.devBlockSize none + (la : ℕ) / m.devBlockSize none + 1 := by
    rw [Nat.add_div hcb]
    split_ifs <;> omega
  have h3 : j / m.devBlockSize none - ((la : ℕ) / m.devBlockSize none + 2)
      ≤ ref / m.devBlockSize none := by
    apply Nat.sub_le_of_le_add
    calc j / m.devBlockSize none ≤ (ref + (la : ℕ)) / m.devBlockSize none + 1 := h1
      _ ≤ ref / m.devBlockSize none + (la : ℕ) / m.devBlockSize none + 1 + 1 :=
        Nat.add_le_add_right h2 1
      _ = ref / m.devBlockSize none + ((la : ℕ) / m.devBlockSize none + 2) := by ring
  exact blockRound_le_of_capturedBy (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
    hk (lt_of_le_of_lt (Nat.sub_le _ _) hjn) (hcap.anti h3)

omit [DecidableEq H] in
/-- **The frames captured in a window** (`card_capture_window_le`): a set of frames captured in
a window of length `W` has at most `rate e^κ W + 1` members. -/
theorem card_capture_window_le (hw : Devices m f d w) (hd : d.Regular f) {T W : ℝ}
    (hW : 0 ≤ W) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, T - W < w.source.capture j ∧ w.source.capture j ≤ T) :
    (J.card : ℝ) ≤ m.rate * Real.exp m.clockTolerance * W + 1 := by
  have hpos : 0 < m.rate * Real.exp m.clockTolerance := mul_pos m.rate_pos (Real.exp_pos _)
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]
    have := mul_nonneg hpos.le hW
    linarith
  · set a := J.min' hne with ha_def
    set b := J.max' hne with hb_def
    have hab : a ≤ b := J.min'_le b (J.max'_mem hne)
    have hsub : J ⊆ Finset.Icc a b := fun j hj =>
      Finset.mem_Icc.2 ⟨J.min'_le j hj, J.le_max' j hj⟩
    have hcard : J.card ≤ b + 1 - a := by
      have h1 := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at h1
    have ha := hJ a (J.min'_mem hne)
    have hb := hJ b (J.max'_mem hne)
    have hcapt := (devices_captured_sub_bounds hw hd
      (show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.2 hab)).1
    have hca : w.captured (a : ℝ) = w.source.capture a := by
      unfold World.captured
      rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]
    have hcb : w.captured (b : ℝ) = w.source.capture b := by
      unfold World.captured
      rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]
    rw [hca, hcb] at hcapt
    have hlt : ((b : ℝ) - a) * (Real.exp (-m.clockTolerance) / m.rate) < W := by
      linarith [ha.1, hb.2]
    have hmul : (b : ℝ) - a < m.rate * Real.exp m.clockTolerance * W := by
      have h1 := mul_lt_mul_of_pos_left hlt hpos
      have e : m.rate * Real.exp m.clockTolerance
          * (((b : ℝ) - a) * (Real.exp (-m.clockTolerance) / m.rate)) = (b : ℝ) - a := by
        have hr : m.rate ≠ 0 := m.rate_pos.ne'
        have he : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp
        linear_combination ((b : ℝ) - a) * he
      linarith
    have hcardR : (J.card : ℝ) ≤ (b : ℝ) + 1 - a := by
      have h1 : ((J.card : ℕ) : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_le.2 hcard
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1
      exact h1
    linarith

/-- **The latency of a played frame, with the samples around it** (`run_frame_latency_le'`):
`run_frame_latency_le`, and besides the latency is within `frameErr` of the time from the capture
of the position of the first sample to its output. -/
theorem run_frame_latency_le' (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u Δ ρ : ℝ} (adaptTime : ℝ) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ)
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {j : ℕ} {l : ℝ}
    (hl : w.latency ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r j = some l) :
    ∃ k x y, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x
      ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y
      ∧ x ≤ (j : ℝ) ∧ (j : ℝ) ≤ y
      ∧ |l - ((w.speaker r).out k - w.captured x)| ≤ frameErr m u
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
  refine ⟨k, x, y, hx, hy, hxj, hjy, hfr, ?_⟩
  have hlat := run_latency_le hw hd la c adaptTime hreq hu hh hΔ hX (ρ := ρ) (Δ := Δ) hx
  have e : (Real.exp m.clockTolerance
        * (ρ + runPotential m w la c u adaptTime r B n Δ ρ X k + 1) - 1) / m.rate
      = (Real.exp m.clockTolerance * (ρ + 1) - 1) / m.rate
        + Real.exp m.clockTolerance / m.rate
          * runPotential m w la c u adaptTime r B n Δ ρ X k := by ring
  rw [e] at hlat
  have htri := abs_sub_le l ((w.speaker r).out k - w.captured x) (z (k + 1) - 1 / m.rate)
  linarith

/-- **A frame played after the sender has left a round was captured shortly before**
(`run_frame_capture_window`). Let frame `j`, of a block that the sender has captured before step
`s`, be played between samples `k` and `k + 1` with latency within `frameErr` of `l`, while the
host holds, at the request of sample `k + 1`, a round after that of the sender at step `s`. Then
`j` was captured before step `s`, and less than `l + frameErr + e^κ / rate` before it. -/
theorem run_frame_capture_window (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime w la s) {k : ℕ} {x y : ℝ}
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y)
    {j : ℕ} (hxj : x ≤ (j : ℝ)) {l : ℝ}
    (hl : |l - ((w.speaker r).out k - w.captured x)| ≤ frameErr m u) {s : ℕ}
    (hjb : j / m.devBlockSize none
      < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
        (ToldConfig.ofTold m).sender).capCount)
    (hround : (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la s
        (ToldConfig.ofTold m).sender).epochId < runRound m w la c u adaptTime r n (k + 1)) :
    (adaptiveCodedSolution (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)).eventTime
          w la s - (l + frameErr m u + Real.exp m.clockTolerance / m.rate)
        < w.source.capture j
      ∧ w.source.capture j
        ≤ (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime w la s := by
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m la c u adaptTime with hp
  set σ := adaptiveCodedSolution cfg p with hσ
  have hsnd : w.sender = cfg.sender := hw.sender_eq
  have hcbpos : 0 < m.devBlockSize none := m.devBlockSize_pos none
  -- the frame is captured before step `s`
  have hcc : (hostAt cfg p w la s cfg.sender).capCount
      = (σ.states w la s).handedNext := (hostAt_sender cfg p w la hsnd s).1
  have hbh : j / m.devBlockSize none < (σ.states w la s).handedNext := by
    rw [← hcc]
    exact hjb
  have hk0pos : s ≠ 0 := by
    intro h0
    have h00 : (σ.states w la 0).handedNext = 0 := rfl
    rw [h0, h00] at hbh
    exact absurd hbh (Nat.not_lt_zero _)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero hk0pos
  have hhand : w.source.handed (j / m.devBlockSize none) ≤ σ.eventTime w la q :=
    handed_le_eventTime (cfg := cfg) (p := p) (w := w) (la := la) hsnd hpass (by
      rw [← hq]
      exact hbh)
  have hTq : σ.eventTime w la q ≤ σ.eventTime w la s :=
    CodedSolution.eventTime_mono σ w la (by omega)
  have hjlt : j < (j / m.devBlockSize none + 1) * m.devBlockSize none := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ j hcbpos
  have hjle : j ≤ w.source.first (j / m.devBlockSize none + 1) - 1 := by
    rw [hw.capture_first]
    exact Nat.le_sub_one_of_lt hjlt
  have hcapj : w.source.capture j ≤ w.source.handed (j / m.devBlockSize none) :=
    (w.source.capture_strictMono.monotone hjle).trans (w.source.handed_after _)
  -- the sender has left its round of step `s` before the request of the next sample
  have hr1 : (hostAt cfg p w la s cfg.sender).epochId
      < (hostAt cfg p w la (n (k + 1)) (w.host r)).epochId := hround
  have hr2 : (hostAt cfg p w la (n (k + 1)) (w.host r)).epochId
      ≤ (hostAt cfg p w la (n (k + 1)) cfg.sender).epochId :=
    host_epochId_le_sender cfg p w la (n (k + 1)) (w.host r)
  have hstep : s ≤ n (k + 1) := by
    by_contra hge
    have h3 : (hostAt cfg p w la (n (k + 1)) cfg.sender).epochId
        ≤ (hostAt cfg p w la s cfg.sender).epochId :=
      sender_epochId_mono cfg p w la (show n (k + 1) ≤ s by omega)
    omega
  have hT : σ.eventTime w la s ≤ σ.eventTime w la (n (k + 1)) :=
    CodedSolution.eventTime_mono σ w la hstep
  have he' : earliest ((σ.states w la (n (k + 1))).toState.key w)
      ((σ.states w la (n (k + 1))).toState.due) = some (.asked r (B (k + 1))) :=
    (hreq (k + 1)).2.2
  have hev : σ.eventTime w la (n (k + 1)) = (w.speaker r).asked (B (k + 1)) := by
    unfold CodedSolution.eventTime
    rw [he']
    rfl
  obtain ⟨hasked, -⟩ := run_played_ref hreq hu hy
  have hout := (devices_out_succ_bounds hw hd r k).2
  -- the frame is captured after the position of the first sample
  have hcapt := (devices_captured_sub_bounds hw hd hxj).1
  have hcj : w.captured (j : ℝ) = w.source.capture j := by
    unfold World.captured
    rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]
  rw [hcj] at hcapt
  have hfac : 0 ≤ ((j : ℝ) - x) * (Real.exp (-m.clockTolerance) / m.rate) :=
    mul_nonneg (sub_nonneg.2 hxj) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  refine ⟨by linarith, ?_⟩
  linarith

/-- **Few frames are played under a round other than the one that captured them**
(`card_mismatch_le`). Take the rounds that end at the steps `k₀`, and a set `J` of frames of
blocks counted before the start of round `nr`, with the sender in a round of at most `e` at the
step `k₀ e` for every `e < nr`. Let each frame of `J` be played between two samples `k` and
`k + 1` with a latency of at most `Lcap`, while the host of the speaker holds, at the request of
sample `k + 1`, a round that is not the round of the block of the frame. Then `J` has at most
`nr` times `(la / capBlock + 2) capBlock + rate e^κ (Lcap + frameErr + e^κ / rate) + 1`
members. -/
theorem card_mismatch_le (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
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
        (ToldConfig.ofTold m).sender).epochId ≤ e) {Lcap : ℝ} (hL : 0 ≤ Lcap)
    (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j / m.devBlockSize none
        < stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀ nr
      ∧ ∃ k x y l, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y
        ∧ x ≤ (j : ℝ) ∧ (j : ℝ) ≤ y
        ∧ |l - ((w.speaker r).out k - w.captured x)| ≤ frameErr m u ∧ l ≤ Lcap
        ∧ runRound m w la c u adaptTime r n (k + 1)
          ≠ blockRound (stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la k₀)
            (j / m.devBlockSize none)) :
    (J.card : ℝ) ≤ (nr : ℝ) * ((((la : ℕ) / m.devBlockSize none + 2 : ℕ) : ℝ) * m.devBlockSize none
      + (m.rate * Real.exp m.clockTolerance
          * (Lcap + frameErr m u + Real.exp m.clockTolerance / m.rate) + 1)) := by
  classical
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m la c u adaptTime with hp
  set S := stepBlocks cfg p w la k₀ with hS
  set cb := m.devBlockSize none with hcb
  set cc := (la : ℕ) / cb + 2 with hcc
  have hcbpos : 0 < cb := m.devBlockSize_pos none
  have hSm : Monotone S := stepBlocks_mono cfg p w la hkm
  have hS0 : S 0 = 0 := rfl
  have hfe : 0 ≤ frameErr m u := by
    unfold frameErr
    refine div_nonneg ?_ m.rate_pos.le
    have h1 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
      Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
    nlinarith [Real.exp_pos m.clockTolerance]
  set W := Lcap + frameErr m u + Real.exp m.clockTolerance / m.rate with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ Real.exp m.clockTolerance / m.rate :=
      div_nonneg (Real.exp_pos _).le m.rate_pos.le
    rw [hW]
    linarith
  -- the frames whose block is within `cc` blocks of the start of its round
  set J₁ := J.filter fun j => blockRound S (j / cb - cc) ≠ blockRound S (j / cb) with hJ₁
  set J₂ := J.filter fun j => ¬ blockRound S (j / cb - cc) ≠ blockRound S (j / cb) with hJ₂
  have hsplit : J₁.card + J₂.card = J.card :=
    Finset.card_filter_add_card_filter_not _
  have h1 : J₁.card ≤ cb * (nr * cc) := by
    have himg : J₁.image (fun j => j / cb)
        ⊆ (Finset.range (S nr)).filter fun b => blockRound S (b - cc) ≠ blockRound S b := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      rw [hJ₁, Finset.mem_filter] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hJ j hj.1).1, hj.2⟩
    have hcard := (Finset.card_le_card himg).trans (card_blockRound_sub_ne_le hSm hS0 cc nr)
    refine (Finset.card_le_mul_card_image (f := fun j => j / cb) J₁ cb fun b _ => ?_).trans
      (Nat.mul_le_mul_left cb hcard)
    have hfib : (J₁.filter fun j => j / cb = b) ⊆ Finset.Ico (b * cb) (b * cb + cb) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico, ← hj.2]
      refine ⟨Nat.div_mul_le_self j cb, ?_⟩
      have := Nat.lt_mul_div_succ j hcbpos
      rw [mul_comm, Nat.succ_mul] at this
      exact this
    refine (Finset.card_le_card hfib).trans ?_
    rw [Nat.card_Ico]
    omega
  -- the others were captured shortly before the end of their round
  have h2 : (J₂.card : ℝ) ≤ (nr : ℝ) * (m.rate * Real.exp m.clockTolerance * W + 1) := by
    set T : ℕ → ℝ := fun e => (adaptiveCodedSolution cfg p).eventTime w la (k₀ e) with hT
    have hsub : J₂ ⊆ (Finset.range nr).biUnion fun e =>
        J₂.filter fun j => T e - W < w.source.capture j ∧ w.source.capture j ≤ T e := by
      intro j hj
      have hj' := hj
      rw [hJ₂, Finset.mem_filter] at hj'
      obtain ⟨hjJ, heq⟩ := hj'
      rw [not_not] at heq
      obtain ⟨hjn, k, x, y, l, hy, hxj, hjy, hl, hlL, hne⟩ := hJ j hjJ
      have hle := run_blockRound_le_runRound hw hreq hu hk hy hjy hjn
      have hle' : blockRound S (j / cb) ≤ runRound m w la c u adaptTime r n (k + 1) := by
        rw [← heq]
        exact hle
      have hlt : blockRound S (j / cb) < runRound m w la c u adaptTime r n (k + 1) :=
        lt_of_le_of_ne hle' (Ne.symm hne)
      have he : blockRound S (j / cb) < nr := blockRound_lt hjn hS0
      have hwin := run_frame_capture_window hw hd hreq hu hpass hy hxj hl
        (s := k₀ (blockRound S (j / cb))) (blockRound_spec hjn hS0).2
        (lt_of_le_of_lt (hend _ he) hlt)
      rw [Finset.mem_biUnion]
      refine ⟨blockRound S (j / cb), Finset.mem_range.2 he, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨hj, ?_, hwin.2⟩
      have h3 := hwin.1
      show T (blockRound S (j / cb)) - W < w.source.capture j
      rw [hW]
      simp only [hT]
      linarith
    have hcardN := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcardR : (J₂.card : ℝ) ≤ ∑ e ∈ Finset.range nr,
        (((J₂.filter fun j => T e - W < w.source.capture j ∧ w.source.capture j ≤ T e).card : ℕ)
          : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hcardN
      rwa [Nat.cast_sum] at this
    refine hcardR.trans ?_
    have hterm : ∀ e ∈ Finset.range nr,
        (((J₂.filter fun j => T e - W < w.source.capture j ∧ w.source.capture j ≤ T e).card : ℕ)
          : ℝ) ≤ m.rate * Real.exp m.clockTolerance * W + 1 := fun e _ =>
      card_capture_window_le hw hd hW0 _ fun j hj => (Finset.mem_filter.1 hj).2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1R : (J₁.card : ℝ) ≤ (cb : ℝ) * ((nr : ℝ) * (cc : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this
    exact this
  have hsplitR : (J.card : ℝ) = (J₁.card : ℝ) + (J₂.card : ℝ) := by
    rw [← hsplit]
    push_cast
    ring
  rw [hsplitR]
  nlinarith [h1R, h2]

end Unisono.Solutions.Adaptive
