/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge

/-!
# What the algorithm plays after a gap

A speaker of `Unisono.Solutions.Adaptive.Algorithm` that plays again after samples that play nothing
plays at the target position that its host computes, and not before a full step `1 + u` past its
last position, and its regulator starts there without a pace (`adaptiveCodedSolutionOfTold_resume_eq`), when the requests
of the samples between came in time. It gives the second case of `GoodResume` in
`Unisono.Solutions.Adaptive.AlgorithmEstClosure`: played positions are not negative
(`codedSolution_plays_causal`), so the position is at most the larger of a full step past the last
position and the target. A `ClampedSegment` can start at the sample (`InBarrier.of_resume` of
`Unisono.Solutions.Adaptive.ClampedRegulator`).

A request that comes after its sample left is different: the sample plays nothing, but the host's
regulator goes on, and after the gap it plays where the regulator is (`stepAskedCand`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

section ResumeRule

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- What a request of a speaker plays and keeps. -/
private theorem stepHost_asked_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    let pb := playBlock p (askedGuard cfg p h st) (askedTarget cfg p h st now r outs rep)
      (st.lastPlayed r) (st.lqr r) outs
    (stepHost Nat.floor Int.floor cfg p h st ⟨now, .asked r outs rep⟩).2.plays = pb.2.2
      ∧ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .asked r outs rep⟩).1.lastPlayed r
        = pb.1 := by
  unfold stepHost stepAsked askedGuard askedTarget offsetFromSender
  cases st.ticking <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨rfl, by rw [Function.update_self]; rfl⟩

/-- One output sample, by the host's guard. -/
private theorem playSample_eq (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℝ) (k : ℕ)
    (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) :
    playSample p guard target k acc =
      if guard (playSampleCand p target k acc).1 then
        (some (k, (playSampleCand p target k acc).1), playSampleCand p target k acc,
          acc.2.2 ++ [(k, (playSampleCand p target k acc).1)])
      else acc := by
  rcases acc with ⟨_ | ⟨k', x⟩, lqr, plays⟩
  · rfl
  · simp [playSample, playSampleCand]

/-- The last played sample in the state of the request of block `b`, before sample `k`. -/
private def lastBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (r : Fin R)
    (n b k : ℕ) : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) :=
  let st := hostStateAt cfg p w p.lookahead (w.host r) n
  playBlockPreState p (askedGuard cfg p (w.host r) st)
    (askedTarget cfg p (w.host r) st ((w.clock (w.host r)).read ((w.speaker r).asked b)) r
      ((w.speaker r).block b) ((w.speaker r).reported b))
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k

/-- The host's guard for sample `k` of block `b`. -/
private abbrev guardAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (r : Fin R)
    (n b k : ℕ) : Prop :=
  askedGuard cfg p (w.host r) (hostStateAt cfg p w p.lookahead (w.host r) n)
    (stepAskedCand cfg p w p.lookahead r n b k).1 = true

variable {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {r : Fin R}

/-- A sample is played when its request comes in time and the host's guard passes. -/
private theorem plays_eq_of_asked {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolution cfg p).states w p.lookahead n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.key w)
      (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.due) = some (.asked r b)) :
    (adaptiveCodedSolution cfg p).plays w p.lookahead r k =
      if (w.speaker r).asked b < (w.speaker r).out k ∧ guardAt cfg p w r n b k then
        some (stepAskedCand cfg p w p.lookahead r n b k).1 else none := by
  set σ := adaptiveCodedSolution cfg p
  have hmem := (mem_block_iff (w.speaker r) b k).1 hk
  have hlt := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
  have hnext : k < (w.speaker r).first ((σ.states w p.lookahead (n + 1)).askedNext r) := by
    rw [askedNext_succ_of_asked σ w p.lookahead he]
    exact hmem.2
  have hex : ∃ m, k < (w.speaker r).first ((σ.states w p.lookahead m).askedNext r) :=
    ⟨n + 1, hnext⟩
  have hfind : Nat.find hex = n + 1 := by
    refine le_antisymm (Nat.find_min' hex hnext) ?_
    by_contra hlt'
    have hmon : (σ.states w p.lookahead (Nat.find hex)).askedNext r
        ≤ (σ.states w p.lookahead n).askedNext r :=
      askedNext_monotone σ w p.lookahead r (by omega)
    rw [hb] at hmon
    have hf := (w.speaker r).first_strictMono.monotone hmon
    have hspec := Nat.find_spec hex
    omega
  have hact : (σ (w.host r) ((σ.states w p.lookahead n).views (w.host r)
      ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
      = if guardAt cfg p w r n b k then some (stepAskedCand cfg p w p.lookahead r n b k).1
        else none := by
    dsimp only [σ]
    rw [adaptiveCodedSolution_append]
    dsimp only [toHostEvent, toObs, HostAction.toCodedAction]
    change playAt (stepHost Nat.floor Int.floor cfg p (w.host r)
      (hostStateAt cfg p w p.lookahead (w.host r) n)
      ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2.plays k = _
    rw [(stepHost_asked_eq cfg p (w.host r) _ _ r _ _).1]
    exact playBlock_playAt_eq_of_guard p _ _ _ _ (s := (w.speaker r).first b)
      (m := (w.speaker r).first (b + 1) - (w.speaker r).first b) hmem.1 (by omega)
  have hplays : σ.plays w p.lookahead r k = if (w.speaker r).asked b < (w.speaker r).out k then
      playable p.lookahead ((σ.states w p.lookahead n).held (w.host r))
        (if guardAt cfg p w r n b k then some (stepAskedCand cfg p w p.lookahead r n b k).1
          else none) else none := by
    unfold CodedSolution.plays
    simp only [hex, ↓reduceDIte, hfind]
    change ((σ.states w p.lookahead n).step σ w p.lookahead).plays r k = _
    unfold CodedState.step
    rw [he]
    unfold CodedState.handle
    simp only [Observation.frames, Finset.union_empty, true_and, hk, ↓reduceIte]
    rw [hact]
  rw [hplays]
  by_cases htime : (w.speaker r).asked b < (w.speaker r).out k
  swap
  · rw [ite_eq_right htime, ite_eq_right fun h => htime h.1]
  by_cases hg : guardAt cfg p w r n b k
  swap
  · rw [ite_eq_left htime, ite_eq_right hg, ite_eq_right fun h => hg h.2]
    simp [playable]
  -- a guard that passes lets the sample play
  have hcand : candPlayable Nat.floor p.lookahead
      (hostStateAt cfg p w p.lookahead (w.host r) n).held
      (stepAskedCand cfg p w p.lookahead r n b k).1 = true := by
    have hg' := hg
    unfold guardAt askedGuard at hg'
    simp only [Bool.and_eq_true] at hg'
    exact hg'.1.2
  obtain ⟨h0, hheld⟩ := (candPlayable_eq_true_iff _ _ _).1 hcand
  have hsub := (hostStateAt_held_subset cfg p w p.lookahead n (w.host r)).2
  rw [ite_eq_left htime, ite_eq_left hg, ite_eq_left ⟨htime, hg⟩]
  unfold playable
  dsimp only
  rw [ite_eq_left ⟨h0, fun j hj => hsub j (hheld j hj)⟩]

/-- The last played sample before a sample, from that before the sample before. -/
private theorem lastBefore_succ {b₁ b₂ n₁ n₂ k : ℕ} (hk₁ : k ∈ (w.speaker r).block b₁)
    (hb₁ : ((adaptiveCodedSolution cfg p).states w p.lookahead n₁).askedNext r = b₁)
    (he₁ : earliest (((adaptiveCodedSolution cfg p).states w p.lookahead n₁).toState.key w)
      (((adaptiveCodedSolution cfg p).states w p.lookahead n₁).toState.due) = some (.asked r b₁))
    (hk₂ : k + 1 ∈ (w.speaker r).block b₂)
    (hb₂ : ((adaptiveCodedSolution cfg p).states w p.lookahead n₂).askedNext r = b₂)
    (he₂ : earliest (((adaptiveCodedSolution cfg p).states w p.lookahead n₂).toState.key w)
      (((adaptiveCodedSolution cfg p).states w p.lookahead n₂).toState.due) = some (.asked r b₂)) :
    (lastBefore cfg p w r n₂ b₂ (k + 1)).1 = if guardAt cfg p w r n₁ b₁ k then
      some (k, (stepAskedCand cfg p w p.lookahead r n₁ b₁ k).1)
      else (lastBefore cfg p w r n₁ b₁ k).1 := by
  set σ := adaptiveCodedSolution cfg p
  set st := hostStateAt cfg p w p.lookahead (w.host r) n₁
  have hmem₁ := (mem_block_iff (w.speaker r) b₁ k).1 hk₁
  have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_succ_self b₁)
  -- the state after the sample
  have hpost : (playSample p (askedGuard cfg p (w.host r) st) (askedTarget cfg p (w.host r) st
      ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
      ((w.speaker r).reported b₁) k) k (lastBefore cfg p w r n₁ b₁ k)).1
      = if guardAt cfg p w r n₁ b₁ k then
        some (k, (stepAskedCand cfg p w p.lookahead r n₁ b₁ k).1)
        else (lastBefore cfg p w r n₁ b₁ k).1 := by
    have h := playSample_eq p (askedGuard cfg p (w.host r) st) (askedTarget cfg p (w.host r) st
      ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
      ((w.speaker r).reported b₁) k) k (lastBefore cfg p w r n₁ b₁ k)
    rw [h]
    by_cases hg : guardAt cfg p w r n₁ b₁ k
    · rw [ite_eq_left hg]
      exact congrArg Prod.fst (ite_eq_left hg)
    · rw [ite_eq_right hg]
      exact congrArg Prod.fst (ite_eq_right hg)
  rw [← hpost]
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq σ w p.lookahead hb₁ he₁ hb₂ he₂
    unfold lastBefore playBlockPreState
    dsimp only
    rw [show k + 1 - (w.speaker r).first b₂ = (k - (w.speaker r).first b₂) + 1 by omega,
      List.range'_1_concat, show (w.speaker r).first b₂ + (k - (w.speaker r).first b₂) = k by omega,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  · have hlast : lastAt cfg p w p.lookahead r (n₁ + 1) = (playBlock p
        (askedGuard cfg p (w.host r) st) (askedTarget cfg p (w.host r) st
          ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
          ((w.speaker r).reported b₁)) (st.lastPlayed r) (st.lqr r)
          ((w.speaker r).block b₁)).1 := by
      rw [← (stepHost_asked_eq cfg p (w.host r) _ _ r _ _).2]
      unfold lastAt
      rw [asked_step_views σ w p.lookahead he₁, Function.update_self, List.map_append,
        List.map_singleton, runHost_concat]
      rfl
    have hn12 : n₁ + 1 ≤ n₂ := asked_step_lt σ w p.lookahead hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hsame := lastAt_eq_of_no_asked cfg p w p.lookahead r hn12 fun n h1 h2 he => by
      have ha1 : (σ.states w p.lookahead (n₁ + 1)).askedNext r
          ≤ (σ.states w p.lookahead n).askedNext r := askedNext_monotone σ w p.lookahead r h1
      have ha2 : (σ.states w p.lookahead n).askedNext r ≤ (σ.states w p.lookahead n₂).askedNext r :=
        askedNext_monotone σ w p.lookahead r h2.le
      rw [askedNext_succ_of_asked σ w p.lookahead he₁] at ha1
      rw [hb₂] at ha2
      have hbn : (σ.states w p.lookahead n).askedNext r = b₁ + 1 := by omega
      rw [hbn] at he
      exact absurd (asked_step_eq σ w p.lookahead hbn he hb₂ he₂) (by omega)
    have hstart : (lastBefore cfg p w r n₂ (b₁ + 1) (k + 1)).1
        = lastAt cfg p w p.lookahead r n₂ := by
      unfold lastBefore playBlockPreState
      dsimp only
      rw [hfirst, Nat.sub_self, List.range'_zero, List.foldl_nil]
      rfl
    rw [hstart, hsame, hlast]
    unfold lastBefore playBlockPreState playBlock PlaybackDevice.block
    dsimp only
    rw [show (w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁
        = (k - (w.speaker r).first b₁) + 1 by omega, List.range'_1_concat,
      show (w.speaker r).first b₁ + (k - (w.speaker r).first b₁) = k by omega,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The algorithm plays again at its target** (`adaptiveCodedSolutionOfTold_resume_eq`). Let
speaker `r` play sample `j`, and next sample `k > j + 1`, whose block `b` is requested at step `n`,
and let the requests of the samples between come before these leave. Then sample `k` plays the
largest of a full step `1 + u` past the position of sample `j`, zero, and the target position that
the host computes, and the regulator goes on from that position without a pace. -/
theorem adaptiveCodedSolutionOfTold_resume_eq (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (w : World H R) {r : Fin R} {j k b n : ℕ} {x z : ℝ} (hjk : j + 1 < k)
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r j = some x)
    (hz : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some z)
    (hnone : ∀ i, j < i → i < k →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r i = none)
    (htime : ∀ i b', j < i → i < k → i ∈ (w.speaker r).block b' →
      (w.speaker r).asked b' < (w.speaker r).out i)
    (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.due)
        = some (.asked r b)) :
    z = max (x + 1 + u) (max 0 (stepAskedTargetAt (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la r n b k))
      ∧ stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k
        = (z, 0) := by
  set cfg := ToldConfig.ofTold m
  set p := paramsOfTold m la c u adaptTime
  set σ := adaptiveCodedSolution cfg p
  -- the steps that handle the requests of the blocks before
  have hstep : ∀ i b', i ≤ k → i ∈ (w.speaker r).block b' → ∃ n',
      (σ.states w la n').askedNext r = b'
        ∧ earliest ((σ.states w la n').toState.key w) ((σ.states w la n').toState.due)
          = some (.asked r b') := fun i b' hik hi => by
    rcases (block_le hi hk hik).eq_or_lt with rfl | hlt
    · exact ⟨n, hb, he⟩
    · obtain ⟨n', -, h1, h2⟩ := exists_asked_step_of_askedNext_gt σ w la
        (lt_of_lt_of_eq hlt hb.symm)
      exact ⟨n', h1, h2⟩
  have hblock : ∀ i, ∃ b', i ∈ (w.speaker r).block b' := fun i => by
    have hex : ∃ b', i < (w.speaker r).first (b' + 1) :=
      ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) ((w.speaker r).first_strictMono.id_le (i + 1))⟩
    refine ⟨Nat.find hex, (mem_block_iff _ _ _).2 ⟨?_, Nat.find_spec hex⟩⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, (w.speaker r).first_zero]
      exact Nat.zero_le i
    · have h1 := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h1
      exact not_lt.1 h1
  -- the last played sample before sample `i`
  have key : ∀ i, j + 1 ≤ i → i ≤ k → ∀ b' n', i ∈ (w.speaker r).block b' →
      (σ.states w la n').askedNext r = b' →
      earliest ((σ.states w la n').toState.key w) ((σ.states w la n').toState.due)
        = some (.asked r b') → (lastBefore cfg p w r n' b' i).1 = some (j, x) := by
    intro i hji
    induction i, hji using Nat.le_induction with
    | base =>
      intro hik b' n' hi hb' he'
      obtain ⟨b₁, hi₁⟩ := hblock j
      obtain ⟨n₁, hb₁, he₁⟩ := hstep j b₁ (by omega) hi₁
      have h1 := plays_eq_of_asked (cfg := cfg) (p := p) hi₁ hb₁ he₁
      have hx' : σ.plays w p.lookahead r j = some x := hx
      rw [hx'] at h1
      split_ifs at h1 with hg
      have h2 := lastBefore_succ (cfg := cfg) (p := p) hi₁ hb₁ he₁ hi hb' he'
      rw [h2, ite_eq_left hg.2, ← Option.some.inj h1]
    | succ i hji ih =>
      intro hik b' n' hi hb' he'
      obtain ⟨b₁, hi₁⟩ := hblock i
      obtain ⟨n₁, hb₁, he₁⟩ := hstep i b₁ (by omega) hi₁
      have h1 := plays_eq_of_asked (cfg := cfg) (p := p) hi₁ hb₁ he₁
      have hn : σ.plays w p.lookahead r i = none := hnone i (by omega) (by omega)
      rw [hn] at h1
      have hg : ¬ guardAt cfg p w r n₁ b₁ i := fun hg => by
        rw [ite_eq_left ⟨htime i b₁ (by omega) (by omega) hi₁, hg⟩] at h1
        exact absurd h1 (by simp)
      rw [lastBefore_succ (cfg := cfg) (p := p) hi₁ hb₁ he₁ hi hb' he', ite_eq_right hg]
      exact ih (by omega) b₁ n₁ hi₁ hb₁ he₁
  have h1 := plays_eq_of_asked (cfg := cfg) (p := p) hk hb he
  have hz' : σ.plays w p.lookahead r k = some z := hz
  rw [hz'] at h1
  split_ifs at h1 with hg
  have hcand : stepAskedCand cfg p w p.lookahead r n b k
      = (max (x + 1 + u) (max 0 (stepAskedTargetAt cfg p w la r n b k)), 0) := by
    have h2 : stepAskedCand cfg p w p.lookahead r n b k
        = playSampleCand p (stepAskedTargetAt cfg p w la r n b k) k
          (lastBefore cfg p w r n b k) := rfl
    rw [h2]
    unfold playSampleCand
    rw [key k (by omega) le_rfl b n hk hb he]
    dsimp only
    rw [ite_eq_right (by omega)]
    rfl
  have hz0 : z = (stepAskedCand cfg p w p.lookahead r n b k).1 := Option.some.inj h1
  refine ⟨by rw [hz0, hcand], ?_⟩
  -- the state of the regulator is the candidate of the sample
  have hpost : stepAskedPostLqr cfg p w p.lookahead r n b k
      = stepAskedCand cfg p w p.lookahead r n b k := by
    set st := hostStateAt cfg p w p.lookahead (w.host r) n
    have h3 : stepAskedPostLqr cfg p w p.lookahead r n b k
        = (playSample p (askedGuard cfg p (w.host r) st) (askedTarget cfg p (w.host r) st
          ((w.clock (w.host r)).read ((w.speaker r).asked b)) r ((w.speaker r).block b)
          ((w.speaker r).reported b) k) k (lastBefore cfg p w r n b k)).2.1 := rfl
    rw [h3, playSample_eq]
    exact congrArg (fun q : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => q.2.1)
      (ite_eq_left hg.2)
  have hpost' : stepAskedPostLqr cfg p w la r n b k
      = stepAskedCand cfg p w p.lookahead r n b k := hpost
  rw [hpost', hz0, hcand]

end ResumeRule

end Unisono.Solutions.Adaptive
