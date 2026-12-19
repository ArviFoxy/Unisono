/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDeliveryBound
public import Unisono.Solutions.Adaptive.LoadPrefactorCore

/-!
# Direct-Sender Causality Lower Bound & Exogenous `CausalLateExog` Closure

Provides the direct-sender causality half of Link 1 (`RunArqClosure`) directly on
`adaptiveCodedSolution`:

* **Section 1 — 1-hop direct-sender causality (`DirectInv`):**
  Because `adaptiveCodedSolution` never relays audio through non-sender hosts
  (`algo_nonSender_sends_empty`), every frame `n ∈ w.source.block b` held by (or brought to) a
  non-sender host `h ≠ w.sender` must arrive via a **direct** `w.sender → h` delivery sent at or
  after `w.source.handed b` (`algo_direct_held`, `algo_direct_brought`).
* **Section 2 — Exogenous `CausalLateExog` blocking (`algo_not_held_of_causalLateExog`,
  `algo_no_brought_of_causalLateExog`):**
  Combines Section 1 with `RunArqDeliveryBound.causalLateExog_blocks_all_sends` to prove with
  **zero FEC group shift** that under `CausalLateExog f m.sender h t₀ tDead d` (with
  `t₀ ≤ w.source.handed b`), no frame of block `b` is held by `h` at or before `tDead`, and no
  message delivered to `h` at or before `tDead` brings any frame of block `b` into `receiveAudio`.
* **Section 3 — Exogenous `CausalLateExog` probability lower bounds:**
  Provides direct lower bounds on `P {ω | CausalLateExog f m.sender h (t₀ ω) (t₀ ω + L) (D ω)}`
  for capture-determined `t₀` independent of network processes, matching the empirical lower CDF
  `p_lo` used in `RunErmClosure`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

/-! ## Section 1 — 1-Hop Direct-Sender Causality Invariant (`DirectInv`) -/

section DirectCausality

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem nonSender_adaptive_sends_empty (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hh : h ≠ cfg.sender) (view : List (Event H R (Msg H R ℝ × CodedSend)))
    {s : H × Msg H R ℝ × CodedSend}
    (hs : s ∈ (adaptiveCodedSolution cfg p h view).sends) :
    s.2.2 = .raw ∅ := by
  cases view using List.reverseRecOn with
  | nil =>
    simp only [adaptiveCodedSolution, List.map_nil, runHostStep, List.foldl_nil,
      HostAction.toCodedAction, List.map_nil, List.not_mem_nil] at hs
  | append_singleton v e =>
    rw [adaptiveCodedSolution_append] at hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    rcases List.mem_append.1 (mem_handlerCands_of_mem_sends hc) with h1 | h1
    · obtain ⟨a, ha, -⟩ := List.mem_map.1 h1
      rw [ite_eq_right hh] at ha
      exact absurd ha List.not_mem_nil
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
      rfl

private theorem mem_handle_inFlight_with_send {Msg' : Type} (σ : CodedSolution H R Msg')
    (w : World H R) (la : ℕ+) (st : CodedState H R Msg') (h : H) (t : Time)
    (obs : Observation H R (Msg' × CodedSend)) {M : InFlight H (Msg' × CodedSend)}
    (hM : M ∈ (st.handle σ w la h t obs).inFlight) :
    M ∈ st.inFlight ∨ ∃ s ∈ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends,
      ∃ q, M.origin = h ∧ M.destination = s.1
        ∧ M.contents.2 = s.2.2.authorize (st.held h ∪ obs.frames)
        ∧ w.network.deliver h s.1 t q = some M.arrival
        ∧ M.contents.2.needs ⊆ st.held h ∪ obs.frames := by
  have key : ∀ (sends : List (H × Msg' × CodedSend)) (s0 : CodedState H R Msg'),
      M ∈ (s0.sendAll w h t (st.held h ∪ obs.frames) sends).inFlight →
      M ∈ s0.inFlight ∨ ∃ a ∈ sends, ∃ q, M.origin = h ∧ M.destination = a.1
        ∧ M.contents.2 = a.2.2.authorize (st.held h ∪ obs.frames)
        ∧ w.network.deliver h a.1 t q = some M.arrival
        ∧ M.contents.2.needs ⊆ st.held h ∪ obs.frames := by
    intro sends
    induction sends with
    | nil => exact fun s0 hm => Or.inl hm
    | cons a l ih =>
      intro s0 hm
      rcases ih _ hm with hm | ⟨b, hb, hrest⟩
      · simp only [CodedState.send] at hm
        split at hm
        · rename_i x hx
          rcases List.mem_append.1 hm with hm | hm
          · exact Or.inl hm
          · rw [List.mem_singleton.1 hm]
            exact Or.inr ⟨a, List.mem_cons_self, _, rfl, rfl, rfl, hx,
              CodedSend.needs_authorize _ _⟩
        · exact Or.inl hm
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hrest⟩
  exact key _ (st.observe w h t obs) hM

/-- Frame `n` has directly reached host `h` by step `N`: on `w.sender`, block `b` was handed by
some event `< N`; on `h ≠ w.sender`, a **direct** `w.sender → h` delivery sent at or after
`w.source.handed b` arrived at some event `< N`. -/
def DirectReached (σ : CodedSolution H R (Msg H R ℝ)) (w : World H R) (la : ℕ+)
    (N n : ℕ) (h : H) : Prop :=
  ∃ b, n ∈ w.source.block b ∧ ∃ j < N,
    (h = w.sender ∧ w.source.handed b ≤ σ.eventTime w la j)
    ∨ (h ≠ w.sender ∧ ∃ s q, w.source.handed b ≤ s
        ∧ w.network.deliver w.sender h s q = some (σ.eventTime w la j))

private theorem DirectReached.succ {σ : CodedSolution H R (Msg H R ℝ)} {w : World H R} {la : ℕ+}
    {N n : ℕ} {h : H} (hr : DirectReached σ w la N n h) :
    DirectReached σ w la (N + 1) n h := by
  obtain ⟨b, hb, j, hj, hrest⟩ := hr
  exact ⟨b, hb, j, Nat.lt_succ_of_lt hj, hrest⟩

/-- Every in-flight coded audio message with nonempty `needs` originates directly at `w.sender`,
was sent at `s ≥ w.source.handed b` for each frame `n ∈ needs`, and is delivered by `w.network`. -/
def DirectSentFrom (w : World H R) (M : InFlight H (Msg H R ℝ × CodedSend)) : Prop :=
  ∃ s q, w.network.deliver M.origin M.destination s q = some M.arrival
    ∧ ∀ n ∈ M.contents.2.needs,
        M.origin = w.sender ∧ ∃ b, n ∈ w.source.block b ∧ w.source.handed b ≤ s

/-- 1-hop direct-sender invariant at step `N` of `adaptiveCodedSolution`. -/
structure DirectInv (σ : CodedSolution H R (Msg H R ℝ)) (w : World H R) (la : ℕ+)
    (N : ℕ) (st : CodedState H R (Msg H R ℝ)) : Prop where
  held : ∀ h, ∀ n ∈ st.held h, DirectReached σ w la N n h
  symbols : ∀ h g, ∀ i ∈ st.symbols h g, ∀ n ∈ g.needs i, DirectReached σ w la N n h
  inFlight : ∀ M ∈ st.inFlight, DirectSentFrom w M

private theorem DirectInv.succ {σ : CodedSolution H R (Msg H R ℝ)} {w : World H R} {la : ℕ+}
    {N : ℕ} {st : CodedState H R (Msg H R ℝ)} (hinv : DirectInv σ w la N st) :
    DirectInv σ w la (N + 1) st :=
  ⟨fun h n hn => (hinv.held h n hn).succ, fun h g i hi n hn => (hinv.symbols h g i hi n hn).succ,
    hinv.inFlight⟩

private theorem DirectInv.handle (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {w : World H R} (hsend : cfg.sender = w.sender) (la : ℕ+) {N : ℕ}
    {st : CodedState H R (Msg H R ℝ)}
    (hinv : DirectInv (adaptiveCodedSolution cfg p) w la N st)
    {h : H} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hobs : ∀ n ∈ obs.frames, DirectReached (adaptiveCodedSolution cfg p) w la (N + 1) n h)
    (hsym : ∀ g, ∀ i ∈ st.symbolsAfter h obs g, ∀ n ∈ g.needs i,
      DirectReached (adaptiveCodedSolution cfg p) w la (N + 1) n h) :
    DirectInv (adaptiveCodedSolution cfg p) w la (N + 1)
      (st.handle (adaptiveCodedSolution cfg p) w la h
        ((adaptiveCodedSolution cfg p).eventTime w la N) obs) := by
  let σ := adaptiveCodedSolution cfg p
  have hheld : ∀ n ∈ st.held h ∪ obs.frames, DirectReached σ w la (N + 1) n h := by
    intro n hn
    rcases Finset.mem_union.1 hn with hn | hn
    · exact (hinv.held h n hn).succ
    · exact hobs n hn
  refine ⟨fun h' n hn => ?_, fun h' g i hi n hn => ?_, fun M hM => ?_⟩
  · rw [CodedState.handle_held] at hn
    split_ifs at hn with hh
    · exact hh ▸ hheld n hn
    · exact (hinv.held h' n hn).succ
  · rw [CodedState.handle_symbols] at hi
    split_ifs at hi with hh
    · exact hh ▸ hsym g i hi n hn
    · exact (hinv.symbols h' g i hi n hn).succ
  · rcases mem_handle_inFlight_with_send σ w la st h (σ.eventTime w la N) obs hM with
      hM | ⟨s, hs, q, ho, hdst, hcont, hdel, hneeds⟩
    · exact hinv.inFlight M hM
    · refine ⟨σ.eventTime w la N, q, by rw [ho, hdst]; exact hdel, fun n hn => ?_⟩
      by_cases hh : h = w.sender
      · subst hh
        obtain ⟨b, hb, j, hj, hcase⟩ := hheld n (hneeds hn)
        have hle : w.source.handed b ≤ σ.eventTime w la j := by
          rcases hcase with ⟨_, h1⟩ | ⟨hne, _⟩
          · exact h1
          · exact absurd rfl hne
        exact ⟨ho, b, hb, hle.trans (σ.eventTime_mono w la (Nat.lt_succ_iff.1 hj))⟩
      · have hemp := nonSender_adaptive_sends_empty cfg p (by rw [hsend]; exact hh) _ hs
        rw [hcont, hemp] at hn
        simp [CodedSend.authorize, CodedSend.needs] at hn

private theorem DirectInv.step (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {w : World H R} (hsend : cfg.sender = w.sender) (la : ℕ+) {N : ℕ}
    (hinv : DirectInv (adaptiveCodedSolution cfg p) w la N
      ((adaptiveCodedSolution cfg p).states w la N)) :
    DirectInv (adaptiveCodedSolution cfg p) w la (N + 1)
      ((adaptiveCodedSolution cfg p).states w la (N + 1)) := by
  let σ := adaptiveCodedSolution cfg p
  set st := σ.states w la N with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w la N = (st.toState.key w e).1 := by
    simp only [CodedSolution.eventTime, ← hst, he]
  show DirectInv σ w la (N + 1) (st.step σ w la)
  unfold CodedState.step
  rw [he]
  rcases e with b | ⟨r, b⟩ | q | q
  · have ht' : w.source.handed b = σ.eventTime w la N := by rw [ht]; rfl
    dsimp only; rw [ht']
    have hh := hinv.handle cfg p hsend la (h := w.sender)
      (obs := .handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b))
      (fun n hn => ⟨b, (CaptureDevice.mem_brings.1 (by simpa [Observation.frames] using hn)).2,
        N, Nat.lt_succ_self N, Or.inl ⟨rfl, ht'.le⟩⟩)
      (fun g i hi n hn => (hinv.symbols w.sender g i hi n hn).succ)
    exact ⟨hh.held, hh.symbols, hh.inFlight⟩
  · have ht' : (w.speaker r).asked b = σ.eventTime w la N := by rw [ht]; rfl
    dsimp only; rw [ht']
    have hh := hinv.handle cfg p hsend la (h := w.host r)
      (obs := .asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (fun n hn => by simp [Observation.frames] at hn)
      (fun g i hi n hn => (hinv.symbols (w.host r) g i hi n hn).succ)
    exact ⟨hh.held, hh.symbols, hh.inFlight⟩
  · dsimp only
    rcases hm : st.inFlight[q]? with _ | M
    · exact hinv.succ
    · have ht' : M.arrival = σ.eventTime w la N := by simp [ht, State.key, hm]
      obtain ⟨s, q', hdel, hneeds⟩ := hinv.inFlight M (List.mem_of_getElem? hm)
      have hreach : ∀ n ∈ M.contents.2.needs, DirectReached σ w la (N + 1) n M.destination := by
        intro n hn
        obtain ⟨horig, b, hb, hs⟩ := hneeds n hn
        refine ⟨b, hb, N, Nat.lt_succ_self N, ?_⟩
        by_cases hd : M.destination = w.sender
        · exact Or.inl ⟨hd, hs.trans (by
            have hle := w.network.reach_mem M.origin M.destination s q' M.arrival hdel
            linarith [hle.1, hle.2])⟩
        · exact Or.inr ⟨hd, s, q', hs, by rw [← horig, ← ht']; exact hdel⟩
      have hinv₀ : DirectInv σ w la N
          ({ st with inFlight := st.inFlight.eraseIdx q } : CodedState H R (Msg H R ℝ)) :=
        ⟨hinv.held, hinv.symbols, fun M' hM' => hinv.inFlight M' (List.mem_of_mem_eraseIdx hM')⟩
      dsimp only; rw [ht']
      obtain ⟨a, rch, o, d', ⟨c, sd⟩, F⟩ := M
      cases sd with
      | raw F' =>
        exact hinv₀.handle cfg p hsend la
          (fun n hn => hreach n (by simpa [Observation.frames, CodedState.brought,
            CodedSend.needs] using hn))
          (fun g i hi n hn => (hinv.symbols d' g i hi n hn).succ)
      | fec g i =>
        refine hinv₀.handle cfg p hsend la (fun n hn => ?_) (fun g' i' hi' n hn => ?_)
        · simp only [Observation.frames, CodedState.brought] at hn
          obtain ⟨i', hi', hn'⟩ := FecGroup.exists_needs_of_mem_recovered hn
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          · exact hreach n hn'
          · exact (hinv.symbols d' g i' hi' n hn').succ
        · simp only [CodedState.symbolsAfter, Function.update_apply] at hi'
          split_ifs at hi' with hg
          · subst hg
            rcases Finset.mem_insert.1 hi' with rfl | hi'
            · exact hreach n hn
            · exact (hinv.symbols d' g' i' hi' n hn).succ
          · exact (hinv.symbols d' g' i' hi' n hn).succ
  · dsimp only
    rcases hu : st.timers[q]? with _ | u
    · exact hinv.succ
    · have ht' : u.time = σ.eventTime w la N := by simp [ht, State.key, hu]
      dsimp only; rw [ht']
      have hinv₀ : DirectInv σ w la N
          ({ st with timers := st.timers.eraseIdx q } : CodedState H R (Msg H R ℝ)) :=
        ⟨hinv.held, hinv.symbols, hinv.inFlight⟩
      exact hinv₀.handle cfg p hsend la (fun n hn => by simp [Observation.frames] at hn)
        (fun g i hi n hn => (hinv.symbols u.host g i hi n hn).succ)

/-- **1-hop direct-sender invariant at every step `N` of `adaptiveCodedSolution`.** -/
theorem algo_directInv (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {w : World H R} (hsend : cfg.sender = w.sender) (la : ℕ+) :
    ∀ N, DirectInv (adaptiveCodedSolution cfg p) w la N
      ((adaptiveCodedSolution cfg p).states w la N)
  | 0 => ⟨fun _ _ hn => by simp [CodedSolution.states, CodedState.start, State.start] at hn,
      fun _ _ _ hi => by simp [CodedSolution.states, CodedState.start] at hi,
      fun _ hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm⟩
  | N + 1 => (algo_directInv cfg p hsend la N).step cfg p hsend la

/-- **Direct-sender arrival for every held frame (`algo_direct_held`):**
if a non-sender host `h ≠ w.sender` holds frame `n ∈ w.source.block b` at step `N`, then a direct
`w.sender → h` delivery sent at or after `w.source.handed b` arrived at some step `j < N`. -/
theorem algo_direct_held (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {w : World H R} (hsend : cfg.sender = w.sender) (la : ℕ+) {N b n : ℕ} {h : H}
    (hh : h ≠ w.sender) (hnb : n ∈ w.source.block b)
    (hn : n ∈ ((adaptiveCodedSolution cfg p).states w la N).held h) :
    ∃ j < N, ∃ s q, w.source.handed b ≤ s
      ∧ w.network.deliver w.sender h s q
          = some ((adaptiveCodedSolution cfg p).eventTime w la j) := by
  obtain ⟨b', hb', j, hj, hcase⟩ := (algo_directInv cfg p hsend la N).held h n hn
  rw [block_eq_of_mem hb' hnb] at hcase
  rcases hcase with ⟨heq, _⟩ | ⟨_, s, q, hs, hdel⟩
  · exact absurd heq hh
  · exact ⟨j, hj, s, q, hs, hdel⟩

/-- **Direct-sender arrival for every frame brought by a received message (`algo_direct_brought`):**
if a non-sender host `h ≠ w.sender` handles a `.received` event at step `N` that brings frame
`n ∈ w.source.block b`, then a direct `w.sender → h` delivery sent at or after `w.source.handed b`
arrived at some step `j ≤ N`. -/
theorem algo_direct_brought (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {w : World H R} (hsend : cfg.sender = w.sender) (la : ℕ+) {N b n : ℕ} {h : H}
    (hh : h ≠ w.sender) (hnb : n ∈ w.source.block b)
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la N h obs)
    (hn : n ∈ obs.frames) :
    ∃ j ≤ N, ∃ s q, w.source.handed b ≤ s
      ∧ w.network.deliver w.sender h s q
          = some ((adaptiveCodedSolution cfg p).eventTime w la j) := by
  let σ := adaptiveCodedSolution cfg p
  have hheld : n ∈ (σ.states w la (N + 1)).held h := by
    obtain ⟨h', obs', hcase⟩ := step_eq_cases σ w la N
    have hmatch : ∀ (st' : CodedState H R (Msg H R ℝ)),
        (σ.states w la (N + 1)).views
          = (st'.handle σ w la h' (σ.eventTime w la N) obs').views →
        (σ.states w la (N + 1)).held
          = (st'.handle σ w la h' (σ.eventTime w la N) obs').held →
        st'.views = (σ.states w la N).views →
        n ∈ (σ.states w la (N + 1)).held h := by
      intro st' hvn hhn hvw
      have h1 : (σ.states w la (N + 1)).views h
          = (σ.states w la N).views h ++ [⟨(w.clock h).read (σ.eventTime w la N), obs⟩] := hat
      rw [hvn, handle_views_eq, hvw] at h1
      by_cases hhh : h = h'
      · subst hhh
        rw [Function.update_self] at h1
        have h2 := List.append_inj_right' h1 rfl
        simp only [List.cons.injEq, and_true] at h2
        have hobs_eq : obs' = obs := congrArg Event.observation h2
        rw [hhn, CodedState.handle_held]
        simp only [↓reduceIte, hobs_eq]
        exact Finset.mem_union_right _ hn
      · rw [Function.update_of_ne hhh] at h1
        have hlen := congrArg List.length h1
        simp at hlen
    rcases hcase with ⟨_, _, _, hs⟩ | ⟨_, _, _, _, _, _, hs⟩ | ⟨q, _, _, _, hs⟩
      | ⟨q, _, _, _, _, _, hs⟩
    · exact hmatch (σ.states w la N) (by rw [hs]) (by rw [hs]) rfl
    · exact hmatch (σ.states w la N) (by rw [hs]) (by rw [hs]) rfl
    · exact hmatch { σ.states w la N with inFlight := (σ.states w la N).inFlight.eraseIdx q }
        (congrArg (fun s => s.views) hs) (congrArg (fun s => s.held) hs) rfl
    · exact hmatch { σ.states w la N with timers := (σ.states w la N).timers.eraseIdx q }
        (congrArg (fun s => s.views) hs) (congrArg (fun s => s.held) hs) rfl
  obtain ⟨j, hj, s, q, hs, hdel⟩ := algo_direct_held cfg p hsend la hh hnb hheld
  exact ⟨j, Nat.lt_succ_iff.1 hj, s, q, hs, hdel⟩

end DirectCausality

/-! ## Section 2 — Exogenous `CausalLateExog` Blocking (Zero 32 ms FEC Shift) -/

section CausalLateBlocking

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
private theorem capture_last_le_handed {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hS : d.Shaped f) (b : ℕ) :
    w.source.capture ((b + 1) * m.devBlockSize none - 1) ≤ w.source.handed b := by
  have hhd := hB.capture_handed b
  let g : ℕ → Time := fun b' =>
    w.source.capture (w.source.first (b' + 1) - 1) + d.deviceJitter none b'
  set q := fifoMax g b
  have hfn : w.source.first (b + 1) = (b + 1) * m.devBlockSize none := hB.capture_first (b + 1)
  have hbp : 0 ≤ GenerativeWorld.backlog (d.hostPaused w.sender) q := backlog_nonneg _ q
  have hdj : 0 ≤ d.deviceJitter none b := hS.deviceJitter_nonneg none b
  have hfm : g b ≤ q := le_fifoMax g b
  dsimp only [g] at hfm
  rw [hfn] at hfm
  linarith

/-- **Exogenous `CausalLateExog` blocks every frame of block `b` from being held at `tDead`**
(`algo_not_held_of_causalLateExog`): if `CausalLateExog f m.sender h t₀ tDead d` holds with
`t₀ ≤ w.source.handed b` (for instance `t₀ = w.source.capture ((b + 1) * bs - 1)`), then no frame
`n ∈ w.source.block b` is in `(states w la N).held h` at any step `N` whose processed events all
occurred at or before `tDead` — regardless of MDS-FEC or ARQ. -/
theorem algo_not_held_of_causalLateExog {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (hS : d.Shaped f) (hd : d.Regular f)
    {h : H} (hh : h ≠ m.sender)
    (hto : GenerativeWorld.Tame (d.outage m.sender h))
    (htm : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htc : GenerativeWorld.Tame d.channelStorm)
    (p : ProtocolParams ℝ) (la : ℕ+) {b n : ℕ}
    (hnb : n ∈ w.source.block b) {t₀ tDead : Time} (ht₀ : t₀ ≤ w.source.handed b)
    (hlate : CausalLateExog f d m.sender h t₀ tDead) {N : ℕ}
    (hN : ∀ j < N, (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la j ≤ tDead) :
    n ∉ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la N).held h := by
  intro hmem
  have hsend : (ToldConfig.ofTold m).sender = w.sender := hB.sender_eq.symm
  obtain ⟨j, hj, s, q, hs, hdel⟩ :=
    algo_direct_held (ToldConfig.ofTold m) p hsend la (by rwa [hB.sender_eq]) hnb hmem
  rw [hB.sender_eq, hB.deliver] at hdel
  have hblk := causalLateExog_blocks_all_sends hS (ht₀.trans hs) q
    ((hd.hostPaused_tame m.sender).bddAbove (hS.hostPaused_monotone m.sender) s)
    ((hd.linkPaused_tame m.sender h).bddAbove (hS.linkPaused_monotone m.sender h) _)
    (hto.bddAbove (hS.outage_monotone m.sender h) _)
    (htm.bddAbove (hS.mediumStorm_monotone m.sender) _)
    (htc.bddAbove hS.channelStorm_monotone _) hlate
  unfold Draw.delivery at hdel
  rcases hblk with hlost | hgt
  · rw [ite_eq_left hlost] at hdel; cases hdel
  · by_cases hlost : d.lost f m.sender h s q
    · rw [ite_eq_left hlost] at hdel; cases hdel
    · rw [ite_eq_right hlost] at hdel
      have heq := Option.some.inj hdel
      linarith [hN j hj]

/-- **Exogenous `CausalLateExog` blocks `heldAt ... h tDead`:**
no frame of block `b` is held at host `h ≠ m.sender` at true time `tDead`
(`algo_not_heldAt_of_causalLateExog`). -/
theorem algo_not_heldAt_of_causalLateExog {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (hS : d.Shaped f) (hd : d.Regular f)
    {h : H} (hh : h ≠ m.sender)
    (hto : GenerativeWorld.Tame (d.outage m.sender h))
    (htm : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htc : GenerativeWorld.Tame d.channelStorm)
    (p : ProtocolParams ℝ) (la : ℕ+) {b n : ℕ}
    (hnb : n ∈ w.source.block b) {t₀ tDead : Time} (ht₀ : t₀ ≤ w.source.handed b)
    (hlate : CausalLateExog f d m.sender h t₀ tDead) :
    n ∉ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la h tDead := by
  intro ⟨N, hN_le, hmem⟩
  have hN : ∀ j < N + 1,
      (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la j ≤ tDead := fun j hj =>
    ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime_mono w la
      (Nat.lt_succ_iff.1 hj)).trans hN_le
  exact algo_not_held_of_causalLateExog hB hS hd hh hto htm htc p la hnb ht₀ hlate hN hmem

/-- **Exogenous `CausalLateExog` blocks `receiveAudio` from crediting block `b` at or before
`tDead` (`algo_no_brought_of_causalLateExog`):** at any step `N` with `eventTime N ≤ tDead`, no
frame `n ∈ w.source.block b` is brought to `h ≠ m.sender`. -/
theorem algo_no_brought_of_causalLateExog {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (hS : d.Shaped f) (hd : d.Regular f)
    {h : H} (hh : h ≠ m.sender)
    (hto : GenerativeWorld.Tame (d.outage m.sender h))
    (htm : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htc : GenerativeWorld.Tame d.channelStorm)
    (p : ProtocolParams ℝ) (la : ℕ+) {b n : ℕ}
    (hnb : n ∈ w.source.block b) {t₀ tDead : Time} (ht₀ : t₀ ≤ w.source.handed b)
    (hlate : CausalLateExog f d m.sender h t₀ tDead) {N : ℕ}
    (hN : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la N ≤ tDead)
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la N h obs) :
    n ∉ obs.frames := by
  intro hn
  have hsend : (ToldConfig.ofTold m).sender = w.sender := hB.sender_eq.symm
  obtain ⟨j, hj, s, q, hs, hdel⟩ :=
    algo_direct_brought (ToldConfig.ofTold m) p hsend la (by rwa [hB.sender_eq]) hnb hat hn
  rw [hB.sender_eq, hB.deliver] at hdel
  have hblk := causalLateExog_blocks_all_sends hS (ht₀.trans hs) q
    ((hd.hostPaused_tame m.sender).bddAbove (hS.hostPaused_monotone m.sender) s)
    ((hd.linkPaused_tame m.sender h).bddAbove (hS.linkPaused_monotone m.sender h) _)
    (hto.bddAbove (hS.outage_monotone m.sender h) _)
    (htm.bddAbove (hS.mediumStorm_monotone m.sender) _)
    (htc.bddAbove hS.channelStorm_monotone _) hlate
  unfold Draw.delivery at hdel
  rcases hblk with hlost | hgt
  · rw [ite_eq_left hlost] at hdel; cases hdel
  · by_cases hlost : d.lost f m.sender h s q
    · rw [ite_eq_left hlost] at hdel; cases hdel
    · rw [ite_eq_right hlost] at hdel
      have heq := Option.some.inj hdel
      have htj := ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime_mono w la hj).trans hN
      linarith

/-- Convenience specialization at `t₀ = w.source.capture ((b + 1) * m.devBlockSize none - 1)`
(zero 32 ms FEC shift). -/
theorem algo_not_heldAt_of_causalLateExog_capture {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (hS : d.Shaped f) (hd : d.Regular f)
    {h : H} (hh : h ≠ m.sender)
    (hto : GenerativeWorld.Tame (d.outage m.sender h))
    (htm : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htc : GenerativeWorld.Tame d.channelStorm)
    (p : ProtocolParams ℝ) (la : ℕ+) {b n : ℕ}
    (hnb : n ∈ w.source.block b) {tDead : Time}
    (hlate : CausalLateExog f d m.sender h
      (w.source.capture ((b + 1) * m.devBlockSize none - 1)) tDead) :
    n ∉ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la h tDead :=
  algo_not_heldAt_of_causalLateExog hB hS hd hh hto htm htc p la hnb
    (capture_last_le_handed hB hS b) hlate

end CausalLateBlocking

/-! ## Section 3 — Exogenous `CausalLateExog` Survival Lower Bounds -/

section CausalLateLower

open Unisono.Solutions.Optimal.V2

/-- **Single-episode lower bound on `pauseLaw` (`pauseLaw_Ioi_ge_single`):**
`pauseLaw c μ (Ioi L) ≥ ofReal (exp (-c) * c) * μ (Ioi L)` from the `n = 1` term of the compound
Poisson series. -/
theorem pauseLaw_Ioi_ge_single (c : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℝ) :
    ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ)) * μ (Set.Ioi L)
      ≤ GenerativeWorld.pauseLaw c μ (Set.Ioi L) := by
  have h1 : GenerativeWorld.sumLaw μ 1 = μ := by
    rw [GenerativeWorld.sumLaw, GenerativeWorld.sumLaw, Measure.dirac_zero_conv]
  rw [GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Ioi]
  refine le_trans ?_ (le_tsum _ (1 : ℕ))
  simp only [smul_apply, smul_eq_mul, h1, poissonMeasure_singleton_eq, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  exact le_rfl

/-- **Disjoint-interval grid lower bound on `backlogM` survival**
(`episodeProcess_backlogM_gt_ge_grid`): dividing `[-K * δ, 0]` into `K` disjoint intervals of
length `δ > 0`, independent increments yield
`1 - ∏ k ∈ Finset.range K, (1 - ofReal (exp (-rate * δ) * (rate * δ)) * μ (Ioi (L + (k+1)*δ)))
  ≤ P {ω | L < backlogM (X ω) 0}` whenever `X` is a.s. tame. -/
theorem episodeProcess_backlogM_gt_ge_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → Time → ℝ}
    (hX : EpisodeProcess rate μ X P) (htame : ∀ᵐ ω ∂P, GenerativeWorld.Tame (X ω))
    (K : ℕ) {δ L : ℝ} (hδ : 0 < δ) :
    1 - ∏ k ∈ Finset.range K,
        (1 - ENNReal.ofReal (Real.exp (-(rate * δ)) * (rate * δ))
          * μ (Set.Ioi (L + ((k + 1 : ℕ) : ℝ) * δ)))
      ≤ P {ω | L < backlogM (X ω) 0} := by
  have _ := hX.prob
  let τ : Fin (K + 1) → ℝ := fun i => -((K - i.val : ℕ) : ℝ) * δ
  have hτ_mono : Monotone τ := by
    intro i j hij
    dsimp only [τ]
    have hle : (K - j.val : ℕ) ≤ K - i.val := Nat.sub_le_sub_left hij K
    have hle' : ((K - j.val : ℕ) : ℝ) ≤ ((K - i.val : ℕ) : ℝ) := Nat.cast_le.2 hle
    nlinarith
  have hind := hX.increments K τ hτ_mono
  let Δ : Fin K → Ω → ℝ := fun i ω => X ω (τ i.succ) - X ω (τ i.castSucc)
  let B : Fin K → Set ℝ := fun i => Set.Iic (L + ((K - i.val : ℕ) : ℝ) * δ)
  have hsub : {ω | backlogM (X ω) 0 ≤ L} ≤ᵐ[P] ⋂ i : Fin K, Δ i ⁻¹' B i := by
    filter_upwards [htame] with ω htw hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Δ, B]
    intro i
    by_contra hgt
    push Not at hgt
    have hmono := hX.monotone ω
    have hrc := hX.rightContinuous ω
    have h0 : τ i.succ ≤ 0 := by
      dsimp only [τ]; nlinarith [Nat.cast_nonneg (α := ℝ) (K - i.succ.val)]
    have h1 : τ i.castSucc ≤ 0 := (hτ_mono (Fin.castSucc_le_succ i)).trans h0
    have hbdd := htw.bddAbove hmono 0
    have hle_b : X ω 0 - X ω (τ i.castSucc) - (0 - τ i.castSucc)
        ≤ GenerativeWorld.backlog (X ω) 0 :=
      le_csSup hbdd ⟨τ i.castSucc, h1, rfl⟩
    rw [← backlogM_eq_backlog hmono hrc 0] at hle_b
    have hXle : X ω (τ i.succ) ≤ X ω 0 := hmono h0
    have hτc : -(τ i.castSucc) = ((K - i.val : ℕ) : ℝ) * δ := by simp [τ]
    linarith
  have hcompl : P {ω | backlogM (X ω) 0 ≤ L} ≤ P (⋂ i : Fin K, Δ i ⁻¹' B i) :=
    measure_mono_ae hsub
  have hinter : P (⋂ i : Fin K, Δ i ⁻¹' B i) = ∏ i : Fin K, P (Δ i ⁻¹' B i) := by
    have hEq : (⋂ i : Fin K, Δ i ⁻¹' B i) = ⋂ i ∈ (Finset.univ : Finset (Fin K)), Δ i ⁻¹' B i := by
      simp
    rw [hEq]
    exact hind.measure_inter_preimage_eq_mul Finset.univ fun i _ => measurableSet_Iic
  have hterm : ∀ i : Fin K, P (Δ i ⁻¹' B i)
      ≤ 1 - ENNReal.ofReal (Real.exp (-(rate * δ)) * (rate * δ))
          * μ (Set.Ioi (L + ((K - i.val : ℕ) : ℝ) * δ)) := by
    intro i
    have hlaw := hX.law (τ i.castSucc) (τ i.succ) (hτ_mono (Fin.castSucc_le_succ i))
    have hdt : τ i.succ - τ i.castSucc = δ := by
      dsimp only [τ]
      have hsub1 : (K - i.val : ℕ) = (K - i.succ.val : ℕ) + 1 := by
        simp only [Fin.val_succ]; omega
      simp only [Fin.val_castSucc]; rw [hsub1]; push_cast; ring
    rw [hdt] at hlaw
    have hpre : P (Δ i ⁻¹' B i)
        = GenerativeWorld.pauseLaw (Real.toNNReal (rate * δ)) μ (B i) := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
    rw [hpre]
    have hprob : IsProbabilityMeasure (GenerativeWorld.pauseLaw (Real.toNNReal (rate * δ)) μ) :=
      ⟨by rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.univ]
          exact measure_univ⟩
    have hcompl_eq : B i = (Set.Ioi (L + ((K - i.val : ℕ) : ℝ) * δ))ᶜ := Set.compl_Ioi.symm
    rw [hcompl_eq, prob_compl_eq_one_sub measurableSet_Ioi]
    refine tsub_le_tsub_left ?_ 1
    have hge := pauseLaw_Ioi_ge_single (Real.toNNReal (rate * δ)) μ
      (L + ((K - i.val : ℕ) : ℝ) * δ)
    have hrδ : 0 ≤ rate * δ := mul_nonneg hX.rate_nonneg hδ.le
    simpa only [Real.coe_toNNReal _ hrδ] using hge
  have hprod_le : ∏ i : Fin K, P (Δ i ⁻¹' B i)
      ≤ ∏ k ∈ Finset.range K,
          (1 - ENNReal.ofReal (Real.exp (-(rate * δ)) * (rate * δ))
            * μ (Set.Ioi (L + ((k + 1 : ℕ) : ℝ) * δ))) := by
    have h1 := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin K)))
      (fun (i : Fin K) _ => hterm i)
    refine h1.trans_eq ?_
    rw [Fin.prod_univ_eq_prod_range (fun j => 1 - ENNReal.ofReal (Real.exp (-(rate * δ))
      * (rate * δ)) * μ (Set.Ioi (L + ((K - j : ℕ) : ℝ) * δ)))]
    refine Finset.prod_bij (fun j _ => K - 1 - j) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
      (fun k hk => ?_) (fun j hj => ?_)
    · rw [Finset.mem_range] at hj ⊢; omega
    · rw [Finset.mem_range] at hj₁ hj₂; omega
    · rw [Finset.mem_range] at hk
      exact ⟨K - 1 - k, Finset.mem_range.2 (by omega), by omega⟩
    · rw [Finset.mem_range] at hj
      have heq : K - j = (K - 1 - j) + 1 := by omega
      rw [heq]
  have hle_compl : P {ω | backlogM (X ω) 0 ≤ L}
      ≤ ∏ k ∈ Finset.range K,
          (1 - ENNReal.ofReal (Real.exp (-(rate * δ)) * (rate * δ))
            * μ (Set.Ioi (L + ((k + 1 : ℕ) : ℝ) * δ))) :=
    hcompl.trans (hinter ▸ hprod_le)
  have hnot_le : {ω | L < backlogM (X ω) 0} = {ω | backlogM (X ω) 0 ≤ L}ᶜ := by
    ext ω; simp [not_le]
  rw [hnot_le]
  have hsum_ge : (1 : ℝ≥0∞) ≤ P {ω | backlogM (X ω) 0 ≤ L} + P {ω | backlogM (X ω) 0 ≤ L}ᶜ := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω | backlogM (X ω) 0 ≤ L} ∪ {ω | backlogM (X ω) 0 ≤ L}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ P {ω | backlogM (X ω) 0 ≤ L} + P {ω | backlogM (X ω) 0 ≤ L}ᶜ := measure_union_le _ _
  exact tsub_le_iff_left.2 (hsum_ge.trans (add_le_add_left hle_compl _))

end CausalLateLower

end Unisono.Solutions.Adaptive
