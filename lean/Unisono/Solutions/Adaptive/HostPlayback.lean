/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.PlaybackPotential

/-!
# The playback of a speaker as its host computes it

The host of a speaker handles the request of each block of output samples with one pass over the
samples (`playBlock`), from the sample played last and the state of the regulator that the pass
over the block before left. This file states that as one recursion over all output samples of the
speaker, block boundaries included: a playback with gaps (`GapRun` of
`Unisono.Solutions.Adaptive.PlaybackPotential`).

The host computes a position for a sample whether or not the request of its block came before the
sample left. The world plays the sample only if it did. So the recursion is over what the host
computes, and `plays_eq_of_asked` says what the world plays.

* `stepAskedPre`, `stepAskedPost`: the sample played last and the state of the regulator before
  and after a sample.
* `stepAskedPost_eq_gapStep`, `stepAskedPre_succ`, `stepAskedPre_zero`: one sample is one
  `gapStep`; the state before a sample is the state after the sample before it; no sample is
  played before the first.
* `hostPlayback_gapRun`: the playback of a speaker is a `GapRun`.
* `plays_eq_of_asked`, `stepAskedPost_fst_eq_iff`, `stepAskedPost_of_plays`: a sample plays the
  candidate position when its request is in time and the guard accepts the candidate, and nothing
  otherwise.

What this file does not show: what the targets of the samples are, or how far they are from the
positions of a latency.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-- The candidate of a sample of `playBlock` is that of `gapCand`. -/
theorem playSampleCand_eq_gapCand (p : ProtocolParams ℝ) (target : ℝ) (k : ℕ)
    (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) :
    playSampleCand p target k acc
      = gapCand p.gainE p.gain p.speedBound target k (acc.1, acc.2.1) := by
  rcases acc with ⟨_ | ⟨k', x⟩, lqr, plays⟩ <;> rfl

/-- One sample of `playBlock` is one `gapStep`, on the sample played last and the state of the
regulator. -/
theorem playSample_eq_gapStep (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℝ) (k : ℕ)
    (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) :
    ((playSample p guard target k acc).1, (playSample p guard target k acc).2.1)
      = gapStep p.gainE p.gain p.speedBound guard target k (acc.1, acc.2.1) := by
  rw [playSample_eq_ite, playSampleCand_eq_gapCand]
  unfold gapStep
  split_ifs <;> rfl

variable [DecidableEq H]

/-- **The sample played last and the state of the regulator before sample `k`** of block `b`,
whose request is handled at step `n` (`stepAskedPre`). -/
def stepAskedPre (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n b k : ℕ) : Option (ℕ × ℝ) × (ℝ × ℝ) :=
  let st := hostStateAt cfg p w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let acc := playBlockPreState p (askedGuard cfg p (w.host r) st)
    (askedTarget cfg p (w.host r) st now r ((w.speaker r).block b) ((w.speaker r).reported b))
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k
  (acc.1, acc.2.1)

/-- **The sample played last and the state of the regulator after sample `k`** of block `b`,
whose request is handled at step `n` (`stepAskedPost`). -/
def stepAskedPost (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n b k : ℕ) : Option (ℕ × ℝ) × (ℝ × ℝ) :=
  let st := hostStateAt cfg p w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let acc := playBlockPostState p (askedGuard cfg p (w.host r) st)
    (askedTarget cfg p (w.host r) st now r ((w.speaker r).block b) ((w.speaker r).reported b))
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k
  (acc.1, acc.2.1)

/-- The state of the regulator after a sample is `stepAskedPostLqr`. -/
theorem stepAskedPost_snd (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    (stepAskedPost cfg p w la r n b k).2 = stepAskedPostLqr cfg p w la r n b k := rfl

/-- The candidate of a sample is that of `gapCand`. -/
theorem stepAskedCand_eq_gapCand (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    stepAskedCand cfg p w la r n b k
      = gapCand p.gainE p.gain p.speedBound (stepAskedTargetAt cfg p w la r n b k) k
        (stepAskedPre cfg p w la r n b k) :=
  playSampleCand_eq_gapCand p _ k _

/-- **One sample is one `gapStep`** (`stepAskedPost_eq_gapStep`). -/
theorem stepAskedPost_eq_gapStep (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    stepAskedPost cfg p w la r n b k
      = gapStep p.gainE p.gain p.speedBound
        (askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n))
        (stepAskedTargetAt cfg p w la r n b k) k (stepAskedPre cfg p w la r n b k) :=
  playSample_eq_gapStep p _ _ k _

/-- **The state before a sample is the state after the sample before it**
(`stepAskedPre_succ`), in the same block or across the boundary of two blocks. -/
theorem stepAskedPre_succ (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {r : Fin R} {k b₁ n₁ b₂ n₂ : ℕ} (hk₁ : k ∈ (w.speaker r).block b₁)
    (hb₁ : ((adaptiveCodedSolution cfg p).states w la n₁).askedNext r = b₁)
    (he₁ : earliest (((adaptiveCodedSolution cfg p).states w la n₁).toState.key w)
      (((adaptiveCodedSolution cfg p).states w la n₁).toState.due) = some (.asked r b₁))
    (hk₂ : k + 1 ∈ (w.speaker r).block b₂)
    (hb₂ : ((adaptiveCodedSolution cfg p).states w la n₂).askedNext r = b₂)
    (he₂ : earliest (((adaptiveCodedSolution cfg p).states w la n₂).toState.key w)
      (((adaptiveCodedSolution cfg p).states w la n₂).toState.due) = some (.asked r b₂)) :
    stepAskedPre cfg p w la r n₂ b₂ (k + 1) = stepAskedPost cfg p w la r n₁ b₁ k := by
  set σ := adaptiveCodedSolution cfg p
  have hmem₁ := (mem_block_iff (w.speaker r) b₁ k).1 hk₁
  have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_succ_self b₁)
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
    unfold stepAskedPre stepAskedPost
    dsimp only
    rw [playBlockPreState_succ p _ _ _ _ hmem₁.1]
  · have hk_last : k = (w.speaker r).first b₁
        + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
    set st₁ := hostStateAt cfg p w la (w.host r) n₁ with hst₁
    have hpost_full := playBlockPostState_last p (askedGuard cfg p (w.host r) st₁)
      (askedTarget cfg p (w.host r) st₁ ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r
        ((w.speaker r).block b₁) ((w.speaker r).reported b₁))
      (st₁.lastPlayed r) (st₁.lqr r) (s := (w.speaker r).first b₁)
      (m := (w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) (by omega)
    rw [← hk_last] at hpost_full
    have hblk : playBlock p (askedGuard cfg p (w.host r) st₁)
        (askedTarget cfg p (w.host r) st₁ ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r
          ((w.speaker r).block b₁) ((w.speaker r).reported b₁))
        (st₁.lastPlayed r) (st₁.lqr r) ((w.speaker r).block b₁)
        = playBlockPostState p (askedGuard cfg p (w.host r) st₁)
          (askedTarget cfg p (w.host r) st₁ ((w.clock (w.host r)).read ((w.speaker r).asked b₁))
            r ((w.speaker r).block b₁) ((w.speaker r).reported b₁))
          (st₁.lastPlayed r) (st₁.lqr r) ((w.speaker r).first b₁) k := hpost_full.symm
    have hexact := stepHost_asked_exact cfg p (w.host r) st₁
      ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
      ((w.speaker r).reported b₁)
    have hv1 : hostStateAt cfg p w la (w.host r) (n₁ + 1)
        = (stepHost Nat.floor Int.floor cfg p (w.host r) st₁
            ⟨(w.clock (w.host r)).read ((w.speaker r).asked b₁),
              .asked r ((w.speaker r).block b₁) ((w.speaker r).reported b₁)⟩).1 := by
      rw [hst₁]
      unfold hostStateAt
      rw [asked_step_views σ w la he₁, Function.update_self, List.map_append,
        List.map_singleton, runHost_concat]
      rfl
    have hn12 : n₁ + 1 ≤ n₂ := asked_step_lt σ w la hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hno : ∀ n, n₁ + 1 ≤ n → n < n₂ →
        earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
          ≠ some (.asked r ((σ.states w la n).askedNext r)) := fun n h1 h2 he => by
      have ha1 : (σ.states w la (n₁ + 1)).askedNext r ≤ (σ.states w la n).askedNext r :=
        askedNext_monotone σ w la r h1
      have ha2 : (σ.states w la n).askedNext r ≤ (σ.states w la n₂).askedNext r :=
        askedNext_monotone σ w la r h2.le
      rw [askedNext_succ_of_asked σ w la he₁] at ha1
      rw [hb₂] at ha2
      have hbn : (σ.states w la n).askedNext r = b₁ + 1 := by omega
      rw [hbn] at he
      exact absurd (asked_step_eq σ w la hbn he hb₂ he₂) (by omega)
    have hsame_last := lastAt_eq_of_no_asked cfg p w la r hn12 hno
    have hsame_lqr := lqrAt_eq_of_no_asked cfg p w la r hn12 hno
    have h1 : (hostStateAt cfg p w la (w.host r) n₂).lastPlayed r
        = (hostStateAt cfg p w la (w.host r) (n₁ + 1)).lastPlayed r := hsame_last
    have h2 : (hostStateAt cfg p w la (w.host r) n₂).lqr r
        = (hostStateAt cfg p w la (w.host r) (n₁ + 1)).lqr r := hsame_lqr
    unfold stepAskedPre stepAskedPost playBlockPreState
    dsimp only
    rw [hfirst, Nat.sub_self, List.range'_zero, List.foldl_nil, h1, h2, hv1, hexact.2.1,
      hexact.2.2, hblk]

/-- **No sample is played before the first** (`stepAskedPre_zero`). -/
theorem stepAskedPre_zero (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {r : Fin R} {n : ℕ}
    (hb : ((adaptiveCodedSolution cfg p).states w la n).askedNext r = 0) :
    stepAskedPre cfg p w la r n 0 0 = (none, lqrAt cfg p w la r n) := by
  set σ := adaptiveCodedSolution cfg p
  have hno : ∀ j, 0 ≤ j → j < n →
      earliest ((σ.states w la j).toState.key w) ((σ.states w la j).toState.due)
        ≠ some (.asked r ((σ.states w la j).askedNext r)) := fun j _ hj he => by
    have h1 := askedNext_succ_of_asked σ w la he
    have h2 : (σ.states w la (j + 1)).askedNext r ≤ (σ.states w la n).askedNext r :=
      askedNext_monotone σ w la r (show j + 1 ≤ n by omega)
    omega
  have hlast := lastAt_eq_of_no_asked cfg p w la r (Nat.zero_le n) hno
  have h0 : lastAt cfg p w la r 0 = none := rfl
  have h1 : (hostStateAt cfg p w la (w.host r) n).lastPlayed r = none := hlast.trans h0
  unfold stepAskedPre playBlockPreState
  dsimp only
  rw [Nat.zero_sub, List.range'_zero, List.foldl_nil, h1]
  rfl

/-- The guard of a request accepts no negative position. -/
theorem askedGuard_nonneg (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) {x : ℝ} (hx : askedGuard cfg p h st x = true) : 0 ≤ x := by
  unfold askedGuard at hx
  simp only [Bool.and_eq_true] at hx
  exact ((candPlayable_eq_true_iff p.lookahead st.held x).1 hx.1.2).1

/-- **The playback of a speaker is a playback with gaps** (`hostPlayback_gapRun`). Let `B k` be
the block of output sample `k` of speaker `r` and `n k` the step that handles its request. Then the
samples played last and the states of the regulator after the samples follow `gapStep`, with the
guards of the requests and the targets that the host computes. -/
theorem hostPlayback_gapRun (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolution cfg p).states w la (n k)).askedNext r = B k
      ∧ earliest (((adaptiveCodedSolution cfg p).states w la (n k)).toState.key w)
          (((adaptiveCodedSolution cfg p).states w la (n k)).toState.due)
        = some (.asked r (B k))) :
    GapRun p.gainE p.gain p.speedBound
      (fun k => askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) (n k)))
      (fun k => stepAskedTargetAt cfg p w la r (n k) (B k) k)
      (fun k => stepAskedPost cfg p w la r (n k) (B k) k) := by
  refine ⟨⟨lqrAt cfg p w la r (n 0), ?_⟩, fun k => ?_, fun k x hx => askedGuard_nonneg cfg p _ _ hx⟩
  · have hB0 : B 0 = 0 := by
      have h1 := ((mem_block_iff (w.speaker r) (B 0) 0).1 (hreq 0).1).1
      by_contra hne
      have h2 := (w.speaker r).first_strictMono (Nat.pos_of_ne_zero hne)
      rw [(w.speaker r).first_zero] at h2
      omega
    have h1 := (hreq 0).2.1
    rw [hB0] at h1
    rw [stepAskedPost_eq_gapStep, hB0, stepAskedPre_zero cfg p w la h1]
  · rw [stepAskedPost_eq_gapStep, stepAskedPre_succ cfg p w la (hreq k).1 (hreq k).2.1 (hreq k).2.2
      (hreq (k + 1)).1 (hreq (k + 1)).2.1 (hreq (k + 1)).2.2]

/-- **What the world plays at a sample** (`plays_eq_of_asked`): the candidate position, when the
request of the block came before the sample left and the guard accepts the candidate; nothing
otherwise. -/
theorem plays_eq_of_asked (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolution cfg p).states w p.lookahead n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.key w)
      (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.due) = some (.asked r b)) :
    (adaptiveCodedSolution cfg p).plays w p.lookahead r k
      = if (w.speaker r).asked b < (w.speaker r).out k
          ∧ askedGuard cfg p (w.host r) (hostStateAt cfg p w p.lookahead (w.host r) n)
            (stepAskedCand cfg p w p.lookahead r n b k).1 = true
        then some (stepAskedCand cfg p w p.lookahead r n b k).1 else none := by
  set σ := adaptiveCodedSolution cfg p
  set st := hostStateAt cfg p w p.lookahead (w.host r) n
  set cand := stepAskedCand cfg p w p.lookahead r n b k
  rw [plays_eq_at_asked_step σ w p.lookahead hk hb he]
  have hact : (σ (w.host r) ((σ.states w p.lookahead n).views (w.host r)
      ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
      = if askedGuard cfg p (w.host r) st cand.1 = true then some cand.1 else none := by
    dsimp only [σ]
    rw [adaptiveCodedSolution_append]
    dsimp only [toHostEvent, toObs, HostAction.toCodedAction]
    change playAt (stepHost Nat.floor Int.floor cfg p (w.host r) st
      ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2.plays k = _
    rw [(stepHost_asked_exact cfg p (w.host r) st _ r _ _).1]
    have hmem := (mem_block_iff (w.speaker r) b k).1 hk
    have hlt := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
    exact playBlock_playAt_eq_of_guard p (askedGuard cfg p (w.host r) st)
      (askedTarget cfg p (w.host r) st ((w.clock (w.host r)).read ((w.speaker r).asked b)) r
        ((w.speaker r).block b) ((w.speaker r).reported b))
      (st.lastPlayed r) (st.lqr r) (s := (w.speaker r).first b)
      (m := (w.speaker r).first (b + 1) - (w.speaker r).first b) hmem.1 (by omega)
  rw [hact]
  by_cases htime : (w.speaker r).asked b < (w.speaker r).out k
  · by_cases hgd : askedGuard cfg p (w.host r) st cand.1 = true
    · rw [ite_eq_left htime, ite_eq_left hgd, ite_eq_left ⟨htime, hgd⟩]
      have hcp : candPlayable Nat.floor p.lookahead st.held cand.1 = true := by
        unfold askedGuard at hgd
        simp only [Bool.and_eq_true] at hgd
        exact hgd.1.2
      obtain ⟨h0, hheld⟩ := (candPlayable_eq_true_iff p.lookahead st.held cand.1).1 hcp
      unfold playable
      dsimp only
      rw [ite_eq_left ⟨h0, fun j hj =>
        (hostStateAt_held_subset cfg p w p.lookahead n (w.host r)).2 j (hheld j hj)⟩]
    · rw [ite_eq_left htime, ite_eq_right hgd, ite_eq_right fun h => hgd h.2]
      rfl
  · rw [ite_eq_right htime, ite_eq_right fun h => htime h.1]

/-- **The host computes a position for a sample exactly when the guard accepts the candidate**
(`stepAskedPost_fst_eq_iff`): after the sample, the sample played last is this one, at the
candidate position. -/
theorem stepAskedPost_fst_eq_iff (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolution cfg p).states w la (n k)).askedNext r = B k
      ∧ earliest (((adaptiveCodedSolution cfg p).states w la (n k)).toState.key w)
          (((adaptiveCodedSolution cfg p).states w la (n k)).toState.due)
        = some (.asked r (B k))) (hu : 0 ≤ p.speedBound) {k : ℕ} {x : ℝ} :
    (stepAskedPost cfg p w la r (n k) (B k) k).1 = some (k, x)
      ↔ askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) (n k))
          (stepAskedCand cfg p w la r (n k) (B k) k).1 = true
        ∧ (stepAskedCand cfg p w la r (n k) (B k) k).1 = x := by
  have hrun := hostPlayback_gapRun cfg p w la r hreq
  rw [stepAskedPost_eq_gapStep, stepAskedCand_eq_gapCand]
  refine gapStep_fst_eq_iff fun k' x' hk' => ?_
  cases k with
  | zero =>
    have hB0 : B 0 = 0 := by
      have h1 := ((mem_block_iff (w.speaker r) (B 0) 0).1 (hreq 0).1).1
      by_contra hne
      have h2 := (w.speaker r).first_strictMono (Nat.pos_of_ne_zero hne)
      rw [(w.speaker r).first_zero] at h2
      omega
    have h1 := (hreq 0).2.1
    rw [hB0] at h1
    rw [hB0, stepAskedPre_zero cfg p w la h1] at hk'
    simp at hk'
  | succ k =>
    rw [stepAskedPre_succ cfg p w la (hreq k).1 (hreq k).2.1 (hreq k).2.2
      (hreq (k + 1)).1 (hreq (k + 1)).2.1 (hreq (k + 1)).2.2] at hk'
    exact Nat.lt_succ_of_le (hrun.inv hu k k' x' hk').1

/-- **A played sample is one that the host computes** (`stepAskedPost_of_plays`): after it, the
sample played last is this one, at the position that the world plays. -/
theorem stepAskedPost_of_plays (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolution cfg p).states w p.lookahead (n k)).askedNext r = B k
      ∧ earliest (((adaptiveCodedSolution cfg p).states w p.lookahead (n k)).toState.key w)
          (((adaptiveCodedSolution cfg p).states w p.lookahead (n k)).toState.due)
        = some (.asked r (B k))) (hu : 0 ≤ p.speedBound) {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolution cfg p).plays w p.lookahead r k = some x) :
    (stepAskedPost cfg p w p.lookahead r (n k) (B k) k).1 = some (k, x) := by
  rw [plays_eq_of_asked cfg p w (hreq k).1 (hreq k).2.1 (hreq k).2.2] at hx
  split_ifs at hx with hc
  injection hx with hx
  exact (stepAskedPost_fst_eq_iff cfg p w p.lookahead hreq hu).2 ⟨hc.2, hx⟩

end Unisono.Solutions.Adaptive
