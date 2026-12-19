/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmEmission

/-!
# The sender holds the frames of the symbols that it sends

A capture device with a finite buffer overwrites a block that is not read in time; the handover of
such a block brings no frames, and the sender never holds them. The adaptive algorithm therefore
sends the systematic symbol of a block only at a handover that brings its frames, retransmits only
blocks of its cache, and sends the parity symbols of a group only when its cache holds the earlier
blocks of the group.

* `handed_frames_held`: the sender holds the frames of every block that the capture device kept
  and has handed over.
* `audio_symbolFrom`: every symbol that the sender sends at an event is computed only from blocks
  of its cache and from the block of a handover that brings frames.
* `cache_brought`: the handover of every block of the sender's cache brought frames.
* `symbol_needs_held`: the sender holds the frames of the symbols that it sends.
* `cache_blocks`, `mem_cache`, `groupCached_of_brought`: the cache of the sender holds the last
  `cacheCap` blocks handed over with their frames.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The sender holds the frames of the kept blocks handed over** (`handed_frames_held`), for a
capture device with blocks of `bs` frames. -/
theorem handed_frames_held {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    {bs : ℕ} (hfirst : ∀ b, w.source.first b = b * bs) (n : ℕ) :
    ∀ b < (σ.states w la n).handedNext, w.source.kept b = true →
      Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (σ.states w la n).held w.sender := by
  induction n with
  | zero =>
    exact fun b hb => absurd hb (by simp [CodedSolution.states, CodedState.start, State.start])
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, hheld, -, -, -, -, hheld', -, -, hhand, hnext, -⟩ :=
      coded_step σ w la n
    have hmono : (σ.states w la n).held w.sender ⊆ (σ.states w la (n + 1)).held w.sender :=
      codedSolution_held_mono σ w la w.sender (Nat.le_succ n)
    intro b' hb' hk
    rcases hnext with ⟨b, hb, hb1, hb0⟩ | ⟨hb, -⟩
    · by_cases hlt : b' < b
      · exact (ih b' (by rw [hb0]; exact hlt) hk).trans hmono
      · have hbb : b = b' := by rw [hb1] at hb'; omega
        subst hbb
        obtain ⟨rfl, rfl, -⟩ := hhand b hb
        intro x hx
        rw [hheld', CodedState.handle_held, ite_eq_left rfl]
        refine Finset.mem_union_right _ ?_
        simp only [Observation.frames, List.map_map, List.mem_toFinset, List.mem_map,
          Function.comp_apply]
        refine ⟨x, ?_, rfl⟩
        rw [CaptureDevice.brings_of_kept hk, CaptureDevice.block, hfirst, hfirst,
          List.mem_range'_1]
        have := Finset.mem_Ico.1 hx
        omega
    · exact (ih b' (hb ▸ hb') hk).trans hmono

/-- Symbol `i` of group `g` is computed only from blocks in the set `K`. -/
def SymbolFrom (p : ProtocolParams ℝ) (K : ℕ → Prop) (g i : ℕ) : Prop :=
  (i < (p.fecK : ℕ) ∧ K (g * (p.fecK : ℕ) + i)) ∨ ∀ i' < (p.fecK : ℕ), K (g * (p.fecK : ℕ) + i')

/-- A symbol computed from blocks in `K` is computed from blocks in every larger set. -/
theorem SymbolFrom.mono {p : ProtocolParams ℝ} {K K' : ℕ → Prop} {g i : ℕ}
    (h : SymbolFrom p K g i) (hK : ∀ s, K s → K' s) : SymbolFrom p K' g i :=
  h.imp (fun h => ⟨h.1, hK _ h.2⟩) fun h i' hi' => hK _ (h i' hi')

/-- The systematic symbol of a block in `K`. -/
theorem symbolFrom_systematic (p : ProtocolParams ℝ) {K : ℕ → Prop} {s : ℕ} (hs : K s) :
    SymbolFrom p K (s / (p.fecK : ℕ)) (s % (p.fecK : ℕ)) := by
  refine Or.inl ⟨Nat.mod_lt _ p.fecK.pos, ?_⟩
  rw [Nat.div_add_mod']
  exact hs

/-- When the identifiers `ids` contain the `n` blocks before block `b`, they contain block
`b - (i + 1)` for every `i < n`. -/
theorem groupCached_mem {ids : List ℕ} {b n i : ℕ} (h : groupCached ids b n = true) (hi : i < n) :
    ∃ s ∈ ids, s + (i + 1) = b := by
  unfold groupCached at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.any_eq_true] at h1
  obtain ⟨s, hs, hd⟩ := h1
  exact ⟨s, hs, of_decide_eq_true hd⟩

/-- The symbols of a handover are computed from the blocks of the cache and from the block handed
over, which brings frames. -/
theorem handedSymbols_symbolFrom (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (dst : H) :
    ∀ a ∈ handedSymbols cfg p st now frames rep dst,
      SymbolFrom p (fun s => s ∈ st.cache.map Prod.fst ∨ (frames ≠ [] ∧ s = st.capCount))
        a.2.2.1 a.2.2.2 := by
  intro a ha
  unfold handedSymbols at ha
  dsimp only at ha
  split_ifs at ha with hst hgrp
  · exact absurd ha List.not_mem_nil
  · have hne : frames ≠ [] := fun h => hst (by rw [h]; rfl)
    rcases List.mem_cons.1 ha with rfl | h1
    · exact symbolFrom_systematic p (Or.inr ⟨hne, rfl⟩)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1
      refine Or.inr fun i' hi' => ?_
      dsimp only
      have hk := p.fecK.pos
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hgrp.1
      have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      have h2 : st.capCount = (p.fecK : ℕ) * q' + ((p.fecK : ℕ) - 1) := by
        rw [Nat.mul_succ] at hq
        omega
      have hdiv : st.capCount / (p.fecK : ℕ) = q' := by
        rw [h2, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv]
      by_cases hlast : i' = (p.fecK : ℕ) - 1
      · refine Or.inr ⟨hne, ?_⟩
        rw [h2, hlast, Nat.mul_comm]
      · refine Or.inl ?_
        obtain ⟨s, hs, hsb⟩ := groupCached_mem hgrp.2 (i := (p.fecK : ℕ) - 2 - i') (by omega)
        have hs' : s = q' * (p.fecK : ℕ) + i' := by
          rw [h2, Nat.mul_comm] at hsb
          omega
        rw [← hs']
        exact hs
  · have hne : frames ≠ [] := fun h => hst (by rw [h]; rfl)
    rw [List.mem_singleton.1 ha]
    exact symbolFrom_systematic p (Or.inr ⟨hne, rfl⟩)

/-- The retransmissions of a list of blocks are computed from blocks of the cache. -/
theorem foldl_retransmissionStep_symbolFrom (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) {K : ℕ → Prop} (hK : ∀ x ∈ st.cache, K x.1) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (∀ y ∈ acc.1, SymbolFrom p K y.2.2.1 y.2.2.2) →
      ∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1,
        SymbolFrom p K y.2.2.1 y.2.2.2
  | [], _, h => h
  | s :: q, acc, h => by
    rw [List.foldl_cons]
    refine foldl_retransmissionStep_symbolFrom cfg p st origin now hK q _ fun y hy => ?_
    unfold retransmissionStep at hy
    split_ifs at hy
    · split at hy
      · rename_i x hx
        rcases List.mem_append.1 hy with hy | hy
        · exact h y hy
        · rw [List.mem_singleton.1 hy]
          exact symbolFrom_systematic p (hK x (List.mem_of_find?_eq_some hx))
      · exact h y hy
    · exact h y hy

/-- **The symbols that the sender sends at an event are computed from blocks that it holds**
(`audio_symbolFrom`): the blocks of its cache, and the block of a handover that brings frames. -/
theorem audio_symbolFrom (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) :
    ∀ a ∈ (handlerOutcome cfg p cfg.sender st e).audio,
      SymbolFrom p (fun s => s ∈ st.cache.map Prod.fst
        ∨ ∃ frames rep, e.obs = .handed frames rep ∧ frames ≠ [] ∧ s = st.capCount)
        a.2.2.1 a.2.2.2 := by
  rcases e with ⟨now, obs⟩
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hcap : st0.capCount = st.capCount := by rw [hst0]; split_ifs <;> rfl
  have hca : st0.cache = st.cache := by rw [hst0]; split_ifs <;> rfl
  cases obs with
  | handed frames rep =>
    intro a ha
    have ha' : a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 now frames rep) := ha
    obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1 ha'
    refine (handedSymbols_symbolFrom cfg p st0 now frames rep dst a ha').mono fun s hs => ?_
    rw [hca, hcap] at hs
    exact hs.imp id fun h => ⟨frames, rep, rfl, h⟩
  | asked r outs rep => exact fun a ha => absurd ha List.not_mem_nil
  | received origin contents brought stamp =>
    intro a ha
    cases contents with
    | feedback epoch missing stats =>
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
      have haudio : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
          = if arqPaced p st1 origin now then
              ((retransmissionQueue st1 origin missing).foldl
                (retransmissionStep cfg p st1 origin now) ([], st1.lastRetx origin)).1
            else [] := by
        unfold handlerOutcome
        dsimp only
        rw [← hst0]
        unfold stepReceived
        dsimp only
        rw [ite_eq_left rfl]
        exact receiveFeedback_audio cfg p origin st1 now epoch missing stats
      rw [haudio] at ha
      split_ifs at ha with hp
      · have hK : ∀ x ∈ st1.cache, x.1 ∈ st.cache.map Prod.fst := fun x hx =>
          List.mem_map.2 ⟨x, (show st1.cache = st.cache from hca) ▸ hx, rfl⟩
        exact (foldl_retransmissionStep_symbolFrom cfg p st1 origin now hK _
          ([], st1.lastRetx origin) (fun y hy => absurd hy List.not_mem_nil) a ha).mono
            fun s hs => Or.inl hs
      · exact absurd ha List.not_mem_nil
    | ping t1 => exact absurd ha List.not_mem_nil
    | pong t1 t2 t3 => exact absurd ha List.not_mem_nil
    | edgeReport peer e =>
      have hnil : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.edgeReport peer e) brought stamp⟩).audio = [] := by
        unfold handlerOutcome stepReceived
        dsimp only
        split_ifs <;> rfl
      rw [hnil] at ha
      exact absurd ha List.not_mem_nil
    | sync info => exact absurd ha List.not_mem_nil
    | audio seq first capRead tgt fresh info =>
      have hnil : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩).audio
          = [] := by
        unfold handlerOutcome stepReceived
        dsimp only
        rw [ite_eq_left rfl]
      rw [hnil] at ha
      exact absurd ha List.not_mem_nil
  | timer =>
    intro a ha
    have hnil : (handlerOutcome cfg p cfg.sender st ⟨now, .timer⟩).audio = [] := by
      unfold handlerOutcome stepTimer
      dsimp only
      rw [ite_eq_left rfl]
    rw [hnil] at ha
    exact absurd ha List.not_mem_nil

/-- A handover adds the block to the cache only when it brings frames. -/
theorem stepHost_handed_cache_mem (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) :
    ∀ e ∈ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .handed frames rep⟩).1.cache,
      e ∈ st.cache ∨ (e.1 = st.capCount ∧ frames ≠ []) := by
  have hcap : (if st.ticking then st else { st with epochStart := now }).capCount
      = st.capCount := by
    split_ifs <;> rfl
  have hcache : (if st.ticking then st else { st with epochStart := now }).cache = st.cache := by
    split_ifs <;> rfl
  intro e he
  have key : ∀ (x : ℕ × ℕ × ℝ × ℝ) (l : List (ℕ × ℕ × ℝ × ℝ)),
      e ∈ (if frames.isEmpty then l else pushBounded p.cacheCap x l) →
        e ∈ l ∨ (e = x ∧ frames ≠ []) := by
    intro x l h
    cases frames with
    | nil => exact Or.inl h
    | cons y ys =>
      rcases List.mem_append.1 (List.mem_of_mem_drop h) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨List.mem_singleton.1 h1, List.cons_ne_nil _ _⟩
  rcases key _ _ he with h1 | ⟨h1, hne⟩
  · exact Or.inl (hcache ▸ h1)
  · rw [h1]
    exact Or.inr ⟨hcap, hne⟩

/-- **The handover of every block of the sender's cache brought frames** (`cache_brought`). -/
theorem cache_brought (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (hs : w.sender = cfg.sender) (n : ℕ) :
    ∀ e ∈ (hostAt cfg p w la n cfg.sender).cache, w.source.brings e.1 ≠ [] := by
  induction n with
  | zero => exact fun e he => absurd he List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt
        rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      rcases hnext with ⟨b, hb, hb1, hb0⟩ | ⟨hb, hobs⟩
      · obtain ⟨-, rfl, -⟩ := hhand b hb
        intro e he
        rcases stepHost_handed_cache_mem cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n))
          ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b) e he
          with h3 | ⟨h3, hne⟩
        · exact ih e h3
        · rw [h3, (hostAt_sender cfg p w la hs n).1, hb0]
          exact fun h0 => hne (by rw [h0]; rfl)
      · have hkeep := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
          ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
          (fun fr rep hcon => by
            cases obs with
            | handed fr' rep' => exact hobs fr' rep' rfl
            | asked _ _ _ => exact absurd hcon nofun
            | received _ _ _ _ => exact absurd hcon nofun
            | timer => exact absurd hcon nofun)
        rw [(Prod.mk.inj hkeep).2]
        exact ih
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt
        rw [hviews, Function.update_of_ne (Ne.symm hh)]
      rw [hsame]
      exact ih

omit [DecidableEq H] in
/-- A capture device still has a block whose handover brings frames. -/
theorem kept_of_brings_ne_nil {w : World H R} {b : ℕ} (h : w.source.brings b ≠ []) :
    w.source.kept b = true := by
  by_contra hk
  exact h (CaptureDevice.brings_of_not_kept (Bool.eq_false_iff.2 hk))

/-- **A symbol that the sender sends is computed from kept blocks that the capture device has
handed over** (`symbolKept_of_sendsAt`). -/
theorem symbolKept_of_sendsAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (hs : w.sender = cfg.sender) (n : ℕ) {s : H × Msg H R ℝ × CodedSend}
    (hsend : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) :
    s.2.2 = .raw ∅ ∨ ∃ g i, s.2.2 = .fec (fecGroup p.fecK cfg.capBlock g) i
      ∧ SymbolFrom p (fun s' =>
          s' < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext
            ∧ w.source.kept s' = true) g i := by
  obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
    coded_step (adaptiveCodedSolution cfg p) w la n
  have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
      = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
        (((adaptiveCodedSolution cfg p).states w la n).views h
          ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
    rw [hv', handle_views_eq, hv]
  have hmono := handedNext_mono (adaptiveCodedSolution cfg p) w la (Nat.le_succ n)
  by_cases hh : h = cfg.sender
  · subst hh
    have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
      unfold HandlesAt
      rw [hviews, Function.update_self]
    rw [sendsAt_adaptive cfg p w la hat] at hsend
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hsend
    dsimp only
    rcases hcs : c.2.2 with _ | ⟨g, i⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨g, i, rfl, ?_⟩
      have hcand := mem_handlerCands_of_mem_sends hc
      rw [handlerCands, ite_eq_left rfl] at hcand
      rcases List.mem_append.1 hcand with h1 | h1
      · obtain ⟨a, ha, hac⟩ := List.mem_map.1 h1
        have hgi : a.2.2 = (g, i) := by
          have h2 := congrArg (fun x => x.2.2) hac
          dsimp only at h2
          rw [hcs] at h2
          exact Option.some.inj h2
        have h3 := audio_symbolFrom cfg p (hostAt cfg p w la n cfg.sender) _ a ha
        rw [hgi] at h3
        refine h3.mono fun s' hs' => ?_
        rcases hs' with hmem | ⟨frames, rep, hobs, hne, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmem
          exact ⟨lt_of_lt_of_le ((hostAt_sender cfg p w la hs n).2 x hx) hmono,
            kept_of_brings_ne_nil (cache_brought cfg p w la hs n x hx)⟩
        · rcases hnext with ⟨b, hb, hb1, hb0⟩ | ⟨-, hno⟩
          · obtain ⟨-, rfl, -⟩ := hhand b hb
            obtain ⟨rfl, -⟩ := Obs.handed.inj hobs
            rw [(hostAt_sender cfg p w la hs n).1, hb0, hb1]
            exact ⟨Nat.lt_succ_self b,
              kept_of_brings_ne_nil fun h0 => hne (by rw [h0]; rfl)⟩
          · cases obs with
            | handed fr' rep' => exact absurd rfl (hno fr' rep')
            | asked _ _ _ => exact absurd hobs nofun
            | received _ _ _ _ => exact absurd hobs nofun
            | timer => exact absurd hobs nofun
      · obtain ⟨a, -, hac⟩ := List.mem_map.1 h1
        rw [← hac] at hcs
        exact absurd hcs nofun
  · have hnil : sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender = [] := by
      simp only [sendsAt, hviews, Function.update_of_ne (Ne.symm hh), ↓reduceIte]
    rw [hnil] at hsend
    exact absurd hsend List.not_mem_nil

/-- **The sender holds the frames of the symbols that it sends** (`symbol_needs_held`). -/
theorem symbol_needs_held (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (hs : w.sender = cfg.sender) (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (n : ℕ) {s : H × Msg H R ℝ × CodedSend}
    (hsend : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) :
    s.2.2.needs ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held cfg.sender := by
  rcases symbolKept_of_sendsAt cfg p w la hs n hsend with h1 | ⟨g, i, hgi, hsym⟩
  · rw [h1]
    exact Finset.empty_subset _
  have hblock : ∀ s', s' < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext
      ∧ w.source.kept s' = true →
      Finset.Ico (s' * cfg.capBlock) ((s' + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held cfg.sender := fun s' hs' => by
    rw [← hs]
    exact handed_frames_held (adaptiveCodedSolution cfg p) w la hfirst (n + 1) s' hs'.1 hs'.2
  rw [hgi]
  simp only [CodedSend.needs, FecGroup.needs]
  split_ifs with hik
  · rcases hsym with ⟨-, h1⟩ | h1
    · exact hblock _ h1
    · exact hblock _ (h1 i hik)
  · rcases hsym with ⟨h1, -⟩ | h1
    · exact absurd h1 hik
    · exact Finset.biUnion_subset.2 fun i' _ => hblock _ (h1 i' i'.isLt)

/-- A handover that brings frames adds its block to the cache and drops the oldest ones above
`cacheCap`; a handover that brings none leaves the cache as it is. -/
theorem stepHost_handed_cache (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st ⟨now, .handed frames rep⟩).1.cache.map Prod.fst
      = if frames = [] then st.cache.map Prod.fst
        else (st.cache.map Prod.fst ++ [st.capCount]).drop (st.cache.length + 1 - p.cacheCap) := by
  have h1 : (if st.ticking then st else { st with epochStart := now }).cache = st.cache := by
    split_ifs <;> rfl
  have h2 : (if st.ticking then st else { st with epochStart := now }).capCount = st.capCount := by
    split_ifs <;> rfl
  cases frames with
  | nil =>
    rw [ite_eq_left rfl]
    exact congrArg (List.map Prod.fst) h1
  | cons y ys =>
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    refine (List.map_drop ..).trans ?_
    rw [List.map_append, h1]
    exact congrArg
      (fun x => (st.cache.map Prod.fst ++ [x]).drop (st.cache.length + 1 - p.cacheCap)) h2

/-- The blocks among the first `c` whose handovers bring frames: those that the capture device
still has when it hands them over. -/
def broughtBlocks (w : World H R) (c : ℕ) : List ℕ :=
  (List.range c).filter fun s => decide (w.source.brings s ≠ [])

omit [DecidableEq H] in
/-- One more block joins the blocks whose handovers bring frames when its handover does. -/
theorem broughtBlocks_succ (w : World H R) (c : ℕ) :
    broughtBlocks w (c + 1)
      = if w.source.brings c = [] then broughtBlocks w c else broughtBlocks w c ++ [c] := by
  unfold broughtBlocks
  rw [List.range_succ, List.filter_append]
  by_cases h : w.source.brings c = []
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

omit [DecidableEq H] in
/-- A block whose handover brings frames is among the last `cap` such blocks when fewer than
`cap` blocks follow it. -/
theorem mem_drop_broughtBlocks {w : World H R} {c s cap : ℕ} (h₁ : s < c) (h₂ : c ≤ s + cap)
    (hbr : w.source.brings s ≠ []) :
    s ∈ (broughtBlocks w c).drop ((broughtBlocks w c).length - cap) := by
  unfold broughtBlocks
  obtain ⟨d, rfl⟩ : ∃ d, c = s + d := ⟨c - s, by omega⟩
  rw [List.range_add, List.filter_append, List.length_append, List.drop_append_of_le_length ?_]
  · exact List.mem_append_right _ (List.mem_filter.2
      ⟨List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩, decide_eq_true hbr⟩)
  · have := List.length_filter_le (fun s => decide (w.source.brings s ≠ []))
      ((List.range d).map (s + ·))
    rw [List.length_map, List.length_range] at this
    omega

/-- Adding an element to the last `cap` elements of a list and keeping the last `cap` gives the
last `cap` elements of the longer list. -/
theorem drop_append_singleton_drop {α : Type} (L : List α) (x : α) (cap : ℕ) :
    (L.drop (L.length - cap) ++ [x]).drop ((L.drop (L.length - cap)).length + 1 - cap)
      = (L ++ [x]).drop (L.length + 1 - cap) := by
  rw [List.drop_append, List.drop_append, List.drop_drop, List.length_drop]
  congr 2 <;> omega

/-- **The cache of the sender** (`cache_blocks`): the last `cacheCap` blocks that the capture device
has handed over with their frames. -/
theorem cache_blocks (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (hs : w.sender = cfg.sender) (n : ℕ) :
    (hostAt cfg p w la n cfg.sender).cache.map Prod.fst
      = (broughtBlocks w ((adaptiveCodedSolution cfg p).states w la n).handedNext).drop
        ((broughtBlocks w ((adaptiveCodedSolution cfg p).states w la n).handedNext).length
          - p.cacheCap) := by
  induction n with
  | zero =>
    have h0 : ((adaptiveCodedSolution cfg p).states w la 0).handedNext = 0 := rfl
    rw [h0]
    simp only [broughtBlocks, List.range_zero, List.filter_nil, List.drop_nil]
    rfl
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    rcases hnext with ⟨b, hb, hb1, hb0⟩ | ⟨hb, hobs⟩
    · obtain ⟨rfl, rfl, -⟩ := hhand b hb
      rw [hs] at hviews
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)) := by
        unfold HandlesAt
        rw [hviews, Function.update_self]
      have hcount := (hostAt_sender cfg p w la hs n).1
      rw [hostAt_succ cfg p w la hat, hb1]
      set st := hostAt cfg p w la n cfg.sender with hst
      rw [hb0] at ih hcount
      have hlen : st.cache.length
          = ((broughtBlocks w b).drop ((broughtBlocks w b).length - p.cacheCap)).length := by
        rw [← List.length_map (f := Prod.fst), ih]
      refine (stepHost_handed_cache cfg p cfg.sender st _ _ _).trans ?_
      rw [broughtBlocks_succ]
      by_cases hbr : w.source.brings b = []
      · have hf : ((w.source.brings b).map fun k => (k, w.target k)) = [] := by rw [hbr]; rfl
        rw [ite_eq_left hf, ite_eq_left hbr, ih]
      · have hf : ((w.source.brings b).map fun k => (k, w.target k)) ≠ [] :=
          fun h => hbr (List.map_eq_nil_iff.1 h)
        rw [ite_eq_right hf, ite_eq_right hbr, ih, hcount, hlen, List.length_append,
          List.length_singleton]
        exact drop_append_singleton_drop _ b _
    · rw [hb]
      by_cases hh : h = cfg.sender
      · subst hh
        have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
          unfold HandlesAt
          rw [hviews, Function.update_self]
        have hkeep := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
          ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
          (fun fr rep hcon => by
            cases obs with
            | handed fr' rep' => exact hobs fr' rep' rfl
            | _ => exact absurd hcon nofun)
        rw [hostAt_succ cfg p w la hat, (Prod.mk.inj hkeep).2]
        exact ih
      · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
          unfold hostAt
          rw [hviews, Function.update_of_ne (Ne.symm hh)]
        rw [hsame]
        exact ih

/-- A block that has been handed over with its frames, with fewer than `cacheCap` blocks after it,
is in the cache of the sender. -/
theorem mem_cache {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}
    (hs : w.sender = cfg.sender) {n s : ℕ}
    (h₁ : s < ((adaptiveCodedSolution cfg p).states w la n).handedNext)
    (h₂ : ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ s + p.cacheCap)
    (hbr : w.source.brings s ≠ []) :
    ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s := by
  have hmem : s ∈ (hostAt cfg p w la n cfg.sender).cache.map Prod.fst := by
    rw [cache_blocks cfg p w la hs n]
    exact mem_drop_broughtBlocks h₁ h₂ hbr
  exact List.mem_map.1 hmem

/-- **The cache holds the blocks before the next one** (`groupCached_of_brought`): the `k` blocks
before the block that the capture device hands over next are in the cache of the sender, when
their handovers brought frames and `k` is at most `cacheCap`. -/
theorem groupCached_of_brought {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R}
    {la : ℕ+} (hs : w.sender = cfg.sender) {n k : ℕ} (hk : k ≤ p.cacheCap)
    (hkB : k ≤ ((adaptiveCodedSolution cfg p).states w la n).handedNext)
    (hbr : ∀ s, s < ((adaptiveCodedSolution cfg p).states w la n).handedNext →
      ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ s + k →
      w.source.brings s ≠ []) :
    groupCached ((hostAt cfg p w la n cfg.sender).cache.map Prod.fst)
      ((adaptiveCodedSolution cfg p).states w la n).handedNext k = true := by
  unfold groupCached
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [List.any_eq_true]
  obtain ⟨e, he, heq⟩ := mem_cache (cfg := cfg) (p := p) (la := la) (n := n) hs
    (s := ((adaptiveCodedSolution cfg p).states w la n).handedNext - (i + 1)) (by omega)
    (by omega) (hbr _ (by omega) (by omega))
  exact ⟨_, List.mem_map.2 ⟨e, he, heq⟩, decide_eq_true (by omega)⟩

end Unisono.Solutions.Adaptive

end
