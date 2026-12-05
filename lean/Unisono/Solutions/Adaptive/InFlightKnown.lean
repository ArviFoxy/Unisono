/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.FeedbackSlotsProb
public import Unisono.Solutions.Adaptive.RunMessageNumbers
public import Unisono.Solutions.Adaptive.DeliveryAgeTail
public import Unisono.Solutions.Adaptive.RunTimerBlocks
public import Unisono.Solutions.Adaptive.RoundEnds

/-!
# The records in flight when the sender has learnt the records of a receiver

The records in flight in a round are those that the sender does not hold when the round begins.
`card_inFlight_le` of `Unisono.Solutions.Adaptive.RunInFlight` counts them, for one speaker, by
the blocks that the sender has counted less the blocks that the host of the speaker knew of at a
step whose records the sender holds. This file bounds that difference by a length of time, in
one run read from a draw of the streaming model.

* `audio_handled_of_delivery`: when the audio message of a block is delivered, its receiver
  handles it at the time of the delivery.
* `capCount_le_of_handed`: the blocks handed over by a time `τ` number at most those captured
  between a time `x` and `τ`, plus the blocks whose capture starts before `x`.
* `card_inFlight_remote_le`: for a speaker on a host other than the sender, when the sender has
  learnt the records of the host (`KnownBy`) before a round begins, and the host has received a
  block captured from the time `x` on before the records were reported, the records in flight in
  the round number at most the capacity of the cache, the size of a group, the blocks of the
  round, and the blocks captured between `x` and the beginning of the round.
* `card_inFlight_le_blocks`: without any knowledge, the count is at most the capacity of the
  cache, the size of a group and the blocks counted by the end of the round; for a speaker on
  the sender, the blocks of the round in place of all blocks.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
  {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}

/-- **A delivered audio message is handled** (`audio_handled_of_delivery`): when the sender can
send block `b` to the remote host `j` and the draw delivers the message of the block at the time
`t`, the host handles an audio message of the block at a step at the time `t`. -/
theorem audio_handled_of_delivery [Countable H]
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {j : H}
    (hj : j ∈ (ToldConfig.ofTold m).remotes) {b : ℕ}
    (hcan : CanSend (ToldConfig.ofTold m) p w la j b) {t : Time}
    (hdel : d.deliveryAtM f m.sender j (d.handedAtM f b) (handoverNumber f p la j b d)
      = some t) :
    ∃ n first capRead tgt info cs fr stamp,
      HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n j
        (.received m.sender (.audio b first capRead tgt true info, cs) fr stamp)
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n = t := by
  obtain ⟨n, l, -, ⟨first, capRead, tgt, info, cs, hs⟩, ht, -, hnum⟩ :=
    handoverNumber_spec hR hj hcan
  rw [deliveryAtM_eq_of_regular_shaped hR.regular hR.shaped] at hdel
  have hdel' : ¬ d.lost f m.sender j (d.handedAtM f b) (handoverNumber f p la j b d)
      ∧ d.observed f m.sender j (d.handedAtM f b) (handoverNumber f p la j b d) = t := by
    unfold Draw.delivery at hdel
    split_ifs at hdel with hl
    exact ⟨hl, Option.some.inj hdel⟩
  rw [hnum, ← hR.handed, ← ht] at hdel'
  obtain ⟨n', cs', fr, stamp, -, hat, ht'⟩ := handled_of_not_lost hR hs rfl hdel'.1
  exact ⟨n', first, capRead, tgt, info, cs', fr, stamp, hat, ht'.trans hdel'.2⟩

/-- **A block that the sender has counted is handed over at an earlier step.** -/
theorem handed_step_lt {cfg : ToldConfig H R ℝ} (hR : RunOfDraw f cfg p w la d) {s b : ℕ}
    (hb : b < (hostAt cfg p w la s cfg.sender).capCount) :
    ∃ n < s, (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b := by
  obtain ⟨n, -, htime, hcount⟩ := handover_step cfg p w la hR.sender hR.passes b
  refine ⟨n, ?_, htime⟩
  by_contra hge
  have h := sender_capCount_mono cfg p w la (not_lt.1 hge)
  simp only [hcount] at h
  omega

omit [DecidableEq H] in
/-- **The blocks handed over by a time** (`capCount_le_of_handed`): when the first `n` blocks
are handed over by the time `τ` and the capture of block `b₀` starts at the time `x` or later,
`n` is at most `b₀ + 1` plus the time from `x` to `τ` in blocks of the fastest clock. -/
theorem capCount_le_of_handed (hB : Builds m f d w) (hd : d.Regular f) (hsh : d.Shaped f)
    {n b₀ : ℕ} {τ x : ℝ} (hτ : ∀ b < n, w.source.handed b ≤ τ)
    (hx : x ≤ d.captureAtM f (b₀ * m.devBlockSize none)) :
    (n : ℝ) ≤ b₀ + 1 + max 0 (τ - x) / capBlockSpanLo m := by
  have hlo := capBlockSpanLo_pos m
  have hnn : 0 ≤ max 0 (τ - x) / capBlockSpanLo m := div_nonneg (le_max_left _ _) hlo.le
  rcases Nat.lt_or_ge (b₀ + 1) n with hlt | hge
  · have h1 := (captureAtM_block_bounds hd hsh (show b₀ ≤ n - 1 by omega)).1
    have h2 := devices_capture_first_le_handed hB.toDevices (n - 1)
    rw [hB.toDevices.capture_first, (builds_times_eq_AtM hB hd hsh).1] at h2
    have h3 := hτ (n - 1) (by omega)
    have h4 : ((n - 1 - b₀ : ℕ) : ℝ) = (n : ℝ) - 1 - b₀ := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [h4] at h1
    have h5 : ((n : ℝ) - 1 - b₀) * capBlockSpanLo m ≤ max 0 (τ - x) :=
      (by linarith : ((n : ℝ) - 1 - b₀) * capBlockSpanLo m ≤ τ - x).trans (le_max_right _ _)
    have h6 : (n : ℝ) - 1 - b₀ ≤ max 0 (τ - x) / capBlockSpanLo m := (le_div_iff₀ hlo).2 h5
    linarith
  · have h1 : (n : ℝ) ≤ (b₀ : ℝ) + 1 := by exact_mod_cast hge
    linarith

/-- **A host knows of a block that it has received before the step of its records**
(`le_nextBlock_of_delivered`): when every step before the time `t₀` at which the host of a
remote speaker handles an event is before step `ν`, and the audio message of block `b` is
delivered to the host before `t₀`, the host knows of block `b` at step `ν`. -/
theorem le_nextBlock_of_delivered [Countable H]
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {r : Fin R} (hh : m.host r ≠ m.sender)
    {ν b : ℕ} {t₀ t : Time}
    (hν : ∀ n' obs, HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n'
      ((ToldConfig.ofTold m).host r) obs →
      (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n' < t₀ → n' < ν)
    (hcan : capBlockKeptM m f b d → CanSend (ToldConfig.ofTold m) p w la (m.host r) b)
    (hdel : capBlockDelivAtM m f r (fun b => handoverNumber f p la (m.host r) b d) b d = some t)
    (ht : t < t₀) :
    b + 1 ≤ nextBlock (hostAt (ToldConfig.ofTold m) p w la ν ((ToldConfig.ofTold m).host r)) := by
  unfold capBlockDelivAtM at hdel
  rw [ite_eq_right hh] at hdel
  split_ifs at hdel with hk
  obtain ⟨n, first, capRead, tgt, info, cs, fr, stamp, hat, htime⟩ :=
    audio_handled_of_delivery hR (host_mem_remotes hh) (hcan hk) hdel
  have hn : n < ν := hν n _ hat (htime ▸ ht)
  obtain ⟨Mx, hM, hle⟩ := le_rxMax_of_audio (cfg := ToldConfig.ofTold m) hh hat hn
  change b + 1 ≤ nextBlock (hostAt (ToldConfig.ofTold m) p w la ν (m.host r))
  unfold nextBlock
  rw [hM]
  exact Nat.succ_le_succ hle

/-- **The records in flight of a remote speaker when the sender has learnt its records**
(`card_inFlight_remote_le`). For a speaker `r` on a host other than the sender and the round
`e + 1`: suppose that the sender has learnt the records of the host by a time `t₂` before the
step at which round `e` ends, that the blocks counted at that step are handed over by the time
`τ`, that the capture of block `b₀` starts at the time `x` or later, and that `b₀` is `0` or the
host has received a block from `b₀` on before the time from which its records were reported.
Then the records in flight of `r` in round `e + 1` number at most the capacity of the cache,
the size of a group, the blocks of the round, and `1` plus the time from `x` to `τ` in blocks of
the fastest clock. -/
theorem card_inFlight_remote_le [Countable H] (hB : Builds m f d w)
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (hmax : 0 ≤ p.maxLat) {r : Fin R}
    (hh : m.host r ≠ m.sender) {M e b₀ : ℕ} {t₀ t₁ t₂ τ x : ℝ}
    (hkn : KnownBy (ToldConfig.ofTold m) p w la r t₀ t₁ t₂) (ht₁ : t₁ ≤ t₂)
    (ht₂ : t₂ < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la
      (roundEnd (ToldConfig.ofTold m) p w la M e))
    (hτ : ∀ b < (hostAt (ToldConfig.ofTold m) p w la
      (roundEnd (ToldConfig.ofTold m) p w la M e) (ToldConfig.ofTold m).sender).capCount,
      w.source.handed b ≤ τ)
    (hx : x ≤ d.captureAtM f (b₀ * m.devBlockSize none))
    (hfw : b₀ = 0 ∨ ∃ b t, b₀ ≤ b ∧ t < t₀
      ∧ capBlockDelivAtM m f r (fun b => handoverNumber f p la (m.host r) b d) b d = some t)
    (hcan : ∀ b, capBlockKeptM m f b d → CanSend (ToldConfig.ofTold m) p w la (m.host r) b) :
    (((Finset.range (netList (ToldConfig.ofTold m) p w la M r).length).filter fun i =>
        (recSeq (ToldConfig.ofTold m) p w la r i).round ≤ e + 1
          ∧ stepKnown (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M)
            (e + 1) r ≤ i).card : ℝ)
      ≤ p.cacheCap + ((p.fecK : ℕ) : ℝ)
        + ((stepBlocks (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M)
            (e + 1 + 1) : ℝ)
          - stepBlocks (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M)
            (e + 1))
        + 1 + max 0 (τ - x) / capBlockSpanLo m := by
  set cfg := ToldConfig.ofTold m with hcfg
  set k := roundEnd cfg p w la M with hk
  obtain ⟨ν, g1, g2, g3⟩ := hkn
  have hνM : ν ≤ M := (g1 _ (ht₁.trans ht₂.le)).trans (roundEnd_le cfg p w la M e)
  have hkn' : (netList cfg p w la ν r).length ≤ stepKnown cfg p w la k (e + 1) r := g3 _ ht₂
  have hcard := card_inFlight_le hB.toDevices p la hmax r hνM hkn'
  rw [ite_eq_right (show ¬ cfg.host r = cfg.sender from hh)] at hcard
  have hnb : b₀ ≤ nextBlock (hostAt cfg p w la ν (cfg.host r)) := by
    rcases hfw with h0 | ⟨b, t, hb, ht, hdel⟩
    · rw [h0]
      exact Nat.zero_le _
    · exact (hb.trans (Nat.le_succ b)).trans
        (le_nextBlock_of_delivered hR hh g2 (hcan b) hdel ht)
  have hcap : ((stepBlocks cfg p w la k (e + 1) : ℕ) : ℝ)
      ≤ b₀ + 1 + max 0 (τ - x) / capBlockSpanLo m :=
    capCount_le_of_handed hB hR.regular hR.shaped hτ hx
  have hmono : stepBlocks cfg p w la k (e + 1) ≤ stepBlocks cfg p w la k (e + 1 + 1) :=
    stepBlocks_mono cfg p w la (roundEnd_mono cfg p w la M) (Nat.le_succ _)
  have hnn : 0 ≤ max 0 (τ - x) / capBlockSpanLo m :=
    div_nonneg (le_max_left _ _) (capBlockSpanLo_pos m).le
  set S₂ := stepBlocks cfg p w la k (e + 1 + 1) with hS₂
  set S₁ := stepBlocks cfg p w la k (e + 1) with hS₁
  set nb := nextBlock (hostAt cfg p w la ν (cfg.host r)) with hnbd
  have h2 : p.cacheCap - 1 + (S₂ + ((p.fecK : ℕ) - 1) - nb)
      ≤ p.cacheCap + (S₂ + (p.fecK : ℕ) - b₀) := by omega
  have h3 : ((S₂ + (p.fecK : ℕ) - b₀ : ℕ) : ℝ)
      ≤ ((p.fecK : ℕ) : ℝ) + ((S₂ : ℝ) - S₁) + 1 + max 0 (τ - x) / capBlockSpanLo m := by
    have hS : (S₁ : ℝ) ≤ S₂ := by exact_mod_cast hmono
    rcases Nat.le_total b₀ (S₂ + (p.fecK : ℕ)) with h | h
    · rw [Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have hK : (0 : ℝ) ≤ ((p.fecK : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  refine le_trans ((Nat.cast_le (α := ℝ)).2 (hcard.trans h2)) ?_
  rw [Nat.cast_add]
  linarith

omit [DecidableEq H] in
/-- **The records in flight without any knowledge** (`card_inFlight_le_blocks`): those of a
speaker in round `t` number at most the capacity of the cache, the size of a group, and the
blocks counted when round `t` ends; for a speaker on the sender, less the blocks counted when
round `t` begins. -/
theorem card_inFlight_le_blocks [DecidableEq H] (hw : Devices m f d w) (p : ProtocolParams ℝ)
    (la : ℕ+) (hmax : 0 ≤ p.maxLat) (r : Fin R) (M t : ℕ) :
    (((Finset.range (netList (ToldConfig.ofTold m) p w la M r).length).filter fun i =>
        (recSeq (ToldConfig.ofTold m) p w la r i).round ≤ t
          ∧ stepKnown (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M)
            t r ≤ i).card : ℝ)
      ≤ p.cacheCap + ((p.fecK : ℕ) : ℝ)
        + ((stepBlocks (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M)
            (t + 1) : ℝ)
          - if (ToldConfig.ofTold m).host r = (ToldConfig.ofTold m).sender then
              (stepBlocks (ToldConfig.ofTold m) p w la
                (roundEnd (ToldConfig.ofTold m) p w la M) t : ℝ)
            else 0) := by
  set cfg := ToldConfig.ofTold m with hcfg
  set k := roundEnd cfg p w la M with hk
  have h0 : (netList cfg p w la 0 r).length ≤ stepKnown cfg p w la k t r := by
    rw [show netList cfg p w la 0 r = [] from rfl]
    exact Nat.zero_le _
  have hcard := card_inFlight_le hw p la hmax r (Nat.zero_le M) h0
  have hmono : stepBlocks cfg p w la k t ≤ stepBlocks cfg p w la k (t + 1) :=
    stepBlocks_mono cfg p w la (roundEnd_mono cfg p w la M) (Nat.le_succ _)
  set S₂ := stepBlocks cfg p w la k (t + 1) with hS₂
  set S₁ := stepBlocks cfg p w la k t with hS₁
  by_cases hloc : cfg.host r = cfg.sender
  · rw [ite_eq_left hloc] at hcard ⊢
    have h2 : p.cacheCap - 1 + (S₂ + ((p.fecK : ℕ) - 1) - S₁)
        ≤ p.cacheCap + (p.fecK : ℕ) + (S₂ - S₁) := by omega
    refine le_trans ((Nat.cast_le (α := ℝ)).2 (hcard.trans h2)) (le_of_eq ?_)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hmono]
  · rw [ite_eq_right hloc] at hcard ⊢
    have h2 : p.cacheCap - 1 + (S₂ + ((p.fecK : ℕ) - 1)
        - nextBlock (hostAt cfg p w la 0 (cfg.host r))) ≤ p.cacheCap + (p.fecK : ℕ) + S₂ := by
      omega
    refine le_trans ((Nat.cast_le (α := ℝ)).2 (hcard.trans h2)) (le_of_eq ?_)
    rw [Nat.cast_add, Nat.cast_add, sub_zero]

end Run

end Unisono.Solutions.Adaptive
