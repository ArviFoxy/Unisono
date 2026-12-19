/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWired
public import Unisono.Solutions.Adaptive.AlgorithmDeviceCalm

/-!
# Unconditional Wired-Regime ARQ Per-Block Delivery Closure

Closes unconditional per-block delivery tail bounds directly on `adaptiveCodedSolutionOfTold` for
wired speaker links (where storm couplings, storm jitter factors, and storm-loss rates vanish),
combining `RunArqDrainWiredDet` (`wired_Nt_tick_arq_det`, `retx_audio_after_outage_clear`,
`measure_epTwo_elem_at_le`, `measure_epThree_elem_at_le`) with `RunArqDrainWired` (`eraseOutage`,
`keepDraw`, `measure_redrawn_sup_gt_le`, `measure_chosen_freshOwn_delay_wired_le`):

* **Section 1:** sender cache membership (`mem_sender_cache_of_handed`), strict timer spacing
  (`timer_reading_add_tick_le`), arrival-to-`HandlesAt` bridge (`handlesAt_of_arrival`), and exact
  `SendRule` first-hit bridges (`gridFbRule_firstAt`, `handoverNumber_spec_cs`,
  `retxWindowRule_firstAt`).
* **Section 2:** deterministic draw-level bridge `wired_Nt_tick_held_of_draw` discharging all
  hypotheses of `wired_Nt_tick_arq_det` for any `N_t ≥ 1` and trigger offset `k_trig ≥ 1`.

The probabilistic failure bounds and unconditional 1-tier / 2-tier wired delivery theorems sit on
top of this file in `RunArqDrainWiredProb.lean`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open GenerativeWorld (refOrientation)

/-! ## Section 1 — Sender Cache, Timer Spacing & `SendRule` First-Hit Bridges -/

section WiredRunHelpers

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem pushBounded_suffix {α : Type} (cap : ℕ) (x : α) (l : List α)
    (hcap : 0 < cap) :
    ∃ pref, pushBounded cap x l = pref ++ [x] := by
  unfold pushBounded
  set d := l.length + 1 - cap
  have hd_le : d ≤ l.length := by dsimp only [d]; omega
  refine ⟨l.drop d, ?_⟩
  exact List.drop_append_of_le_length (l₁ := l) (l₂ := [x]) hd_le

private theorem pushBounded_keep_entry {α : Type} {cap : ℕ} {x e : α} {l pref suf : List α}
    (hl : l = pref ++ e :: suf) (hsuf : suf.length + 2 ≤ cap) :
    ∃ pref', pushBounded cap x l = pref' ++ e :: (suf ++ [x]) := by
  unfold pushBounded
  have happ : l ++ [x] = pref ++ e :: (suf ++ [x]) := by simp [hl, List.append_assoc]
  rw [happ]
  set d := (pref ++ e :: (suf ++ [x])).length - cap
  have hd_le : d ≤ pref.length := by
    have hlen : (pref ++ e :: (suf ++ [x])).length = pref.length + (suf.length + 2) := by
      simp
    dsimp only [d]; omega
  refine ⟨pref.drop d, ?_⟩
  have hlen : l.length + 1 - cap = d := by simp [d, hl]; omega
  rw [hlen]
  exact List.drop_append_of_le_length (l₁ := pref) (l₂ := e :: (suf ++ [x])) hd_le

/-- **Sender cache membership (`mem_sender_cache_of_handed`):** whenever `0 < p.cacheCap`,
block `b` was kept by the capture device (`w.source.brings b ≠ []`), `b` has already been handed
over (`b < (states n).handedNext`), and fewer than `p.cacheCap` blocks have been handed over since
(`(states n).handedNext ≤ b + p.cacheCap`), block `b` is still in `cfg.sender`'s cache at step `n`.
-/
theorem mem_sender_cache_of_handed (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender) (hcap : 0 < p.cacheCap)
    {b : ℕ} (hkept : w.source.brings b ≠ []) (n : ℕ)
    (hlt : b < ((adaptiveCodedSolution cfg p).states w la n).handedNext)
    (hle : ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ b + p.cacheCap) :
    ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b := by
  suffices hinv : ∀ m,
      b < ((adaptiveCodedSolution cfg p).states w la m).handedNext →
      ((adaptiveCodedSolution cfg p).states w la m).handedNext ≤ b + p.cacheCap →
      ∃ pref e suf, (hostAt cfg p w la m cfg.sender).cache = pref ++ e :: suf
        ∧ e.1 = b
        ∧ suf.length + 1 ≤ ((adaptiveCodedSolution cfg p).states w la m).handedNext - b by
    obtain ⟨pref, e, suf, hc, he, -⟩ := hinv n hlt hle
    exact ⟨e, hc ▸ List.mem_append_right pref List.mem_cons_self, he⟩
  intro m
  induction m with
  | zero => intro h0; exact absurd h0 (Nat.not_lt_zero _)
  | succ m ih =>
    intro hlt' hle'
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la m
    have hviews : ((adaptiveCodedSolution cfg p).states w la (m + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la m).views h
          (((adaptiveCodedSolution cfg p).states w la m).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la m), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      rcases hnext with ⟨c, hc_eq, hhn1, hhn0⟩ | ⟨hhn1, hno_hand⟩
      · obtain ⟨-, rfl, -⟩ := hhand c hc_eq
        have hcc : (hostAt cfg p w la m cfg.sender).capCount = c := by
          rw [(hostAt_sender cfg p w la hs m).1, hhn0]
        set st := hostAt cfg p w la m cfg.sender
        set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)
        set fr := (w.source.brings c).map fun k => (k, w.target k)
        set rep := w.source.reported c
        set st0 := if st.ticking then st else { st with epochStart := now }
        have hst0_cache : st0.cache = st.cache := by dsimp only [st0]; split_ifs <;> rfl
        have hst0_cc : st0.capCount = c := by
          have : st0.capCount = st.capCount := by dsimp only [st0]; split_ifs <;> rfl
          exact this.trans hcc
        have hcache_step : ∃ (f0 : ℕ) (cr0 tl0 : ℝ),
            (stepHost Nat.floor Int.floor cfg p cfg.sender st
              ⟨now, toObs (Observation.handed fr rep)⟩).1.cache
            = if fr.isEmpty then st.cache
              else pushBounded p.cacheCap (c, f0, cr0, tl0) st.cache := by
          have hsh_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st
              ⟨now, toObs (Observation.handed fr rep)⟩).1.cache
              = (stepHanded cfg p cfg.sender st0 now fr rep).state.cache := rfl
          rw [hsh_eq]; unfold stepHanded; dsimp only; rw [hst0_cache, hst0_cc]
          exact ⟨_, _, _, rfl⟩
        obtain ⟨f0, cr0, tl0, hcache_eq⟩ := hcache_step
        rw [hcache_eq]
        by_cases hbc : b = c
        · subst hbc
          have hne : fr.isEmpty = false := by
            rw [List.isEmpty_eq_false_iff]; intro h; exact hkept (List.map_eq_nil_iff.1 h)
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨pref, hp⟩ := pushBounded_suffix p.cacheCap (b, f0, cr0, tl0) st.cache hcap
          refine ⟨pref, _, [], hp, rfl, ?_⟩
          rw [hhn1]; simp
        · have hlt_m : b < ((adaptiveCodedSolution cfg p).states w la m).handedNext := by
            rw [hhn1] at hlt'; omega
          have hle_m : ((adaptiveCodedSolution cfg p).states w la m).handedNext
              ≤ b + p.cacheCap := by
            rw [hhn1] at hle'; omega
          obtain ⟨pref, e, suf, hc_m, he_m, hsuf_m⟩ := ih hlt_m hle_m
          split_ifs with hemp
          · exact ⟨pref, e, suf, hc_m, he_m, by rw [hhn1]; omega⟩
          · have hsuf2 : suf.length + 2 ≤ p.cacheCap := by rw [hhn1] at hle'; omega
            obtain ⟨pref', hp'⟩ := pushBounded_keep_entry hc_m hsuf2 (x := (c, f0, cr0, tl0))
            refine ⟨pref', e, suf ++ [_], hp', he_m, ?_⟩
            rw [List.length_append, List.length_singleton, hhn1]; omega
      · have hcache_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender
              (hostAt cfg p w la m cfg.sender)
              ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m),
                toObs obs⟩).1.cache
            = (hostAt cfg p w la m cfg.sender).cache := by
          have hsf := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la m cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m), toObs obs⟩
            (fun fr rep hcon => by
              cases obs with
              | handed fr' rep' => exact hno_hand fr' rep' rfl
              | asked _ _ _ | received _ _ _ _ | timer => cases hcon)
          exact congrArg Prod.snd hsf
        rw [hcache_eq]
        rw [hhn1] at hlt' hle' ⊢
        exact ih hlt' hle'
    · have hnot : ¬ ∃ o, HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender o := by
        rintro ⟨o, ho⟩
        have hlen := congrArg List.length ho
        rw [hviews, Function.update_of_ne (Ne.symm hh), List.length_append,
          List.length_singleton] at hlen
        omega
      rw [hostAt_succ_of_not cfg p w la m cfg.sender hnot]
      rcases hnext with ⟨c, hc_eq, -, -⟩ | ⟨hhn1, -⟩
      · obtain ⟨hsend_eq, -, -⟩ := hhand c hc_eq
        exact absurd (hsend_eq.trans hs) hh
      · rw [hhn1] at hlt' hle' ⊢
        exact ih hlt' hle'

private theorem views_prefix_of_le {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (h : H) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    ((σ.states w la n₁).views h).IsPrefix ((σ.states w la n₂).views h) := by
  induction hle with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    obtain ⟨h', obs', st', hv, -, -, -, -, hv', -⟩ := coded_step σ w la m
    rw [hv', handle_views_eq, hv]
    by_cases hh : h = h'
    · subst hh; rw [Function.update_self]; exact List.prefix_append _ _
    · rw [Function.update_of_ne hh]

/-- **Strict timer spacing on host `h` (`timer_reading_add_tick_le`):** if `n₁ < n₂` and host `h`
handles `.timer` at both `n₁` and `n₂`, then its clock advances by at least `p.tick` between them.
-/
theorem timer_reading_add_tick_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c) (htick : 0 < p.tick)
    {h : H} {n₁ n₂ : ℕ} (hlt : n₁ < n₂)
    (hat₁ : HandlesAt (adaptiveCodedSolution cfg p) w la n₁ h .timer)
    (hat₂ : HandlesAt (adaptiveCodedSolution cfg p) w la n₂ h .timer) :
    (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n₁) + p.tick
      ≤ (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n₂) := by
  have hmem_n1 : ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n₁), .timer⟩
      ∈ ((adaptiveCodedSolution cfg p).states w la n₂).views h := by
    have hmem1 : ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n₁), .timer⟩
        ∈ ((adaptiveCodedSolution cfg p).states w la (n₁ + 1)).views h := by
      rw [hat₁]; exact List.mem_append_right _ List.mem_cons_self
    have hpref := views_prefix_of_le (adaptiveCodedSolution cfg p) w la h (Nat.succ_le_of_lt hlt)
    exact hpref.subset hmem1
  have hmem_r1 : (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n₁)
      ∈ timerEventReadings (((adaptiveCodedSolution cfg p).states w la n₂).views h) := by
    unfold timerEventReadings
    exact List.mem_filterMap.2 ⟨_, hmem_n1, rfl⟩
  obtain ⟨u, hu, huh, hut⟩ := handlesAt_timer_fires _ w la hat₂
  have hu_filt : u ∈ (((adaptiveCodedSolution cfg p).states w la n₂).timers.filter
      fun v => decide (v.host = h)) := List.mem_filter.2 ⟨hu, by simpa using huh⟩
  rcases algo_timer_grid (cfg := cfg) (lookahead := la) hsurj htick n₂ h with
    ⟨-, hf⟩ | ⟨e, rest, u', N, -, htr, hf, -, hread⟩
  · rw [hf] at hu_filt; exact absurd hu_filt List.not_mem_nil
  · rw [hf] at hu_filt
    obtain rfl := List.mem_singleton.1 hu_filt
    rw [htr] at hmem_r1
    obtain ⟨l, hl_rng, hl_eq⟩ := List.mem_map.1 hmem_r1
    have hl_lt : l < N := List.mem_range.1 hl_rng
    rw [← hl_eq, ← hut, hread]
    have hle_z : ((⌊e.reading / p.tick⌋ + 1 + (l : ℤ) : ℤ) : ℝ) + 1
        ≤ ((⌊e.reading / p.tick⌋ + 1 + (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (show ⌊e.reading / p.tick⌋ + 1 + (l : ℤ) + 1
        ≤ ⌊e.reading / p.tick⌋ + 1 + (N : ℤ) by omega)
    nlinarith

private theorem foldl_gateStep_sublist (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ)
    (W now : ℝ) :
    ∀ (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))),
      (cands.foldl (gateStep budget cost W now) acc).2.Sublist (acc.2 ++ cands)
  | [], acc => by simp
  | x :: cands, acc => by
    have ih := foldl_gateStep_sublist budget cost W now cands (gateStep budget cost W now acc x)
    rcases gateStep_snd budget cost W now acc x with h2 | h2
    · rw [h2, List.append_assoc] at ih; exact ih
    · rw [h2] at ih
      exact ih.trans (List.Sublist.append_left (List.sublist_cons_self x cands) acc.2)

private theorem sends_sublist_handlerCands (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).2.sends.Sublist
      (handlerCands cfg h (handlerOutcome cfg p h st e)) := by
  have heq : (stepHost Nat.floor Int.floor cfg p h st e).2.sends
      = ((handlerCands cfg h (handlerOutcome cfg p h st e)).foldl
        (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
        ((handlerOutcome cfg p h st e).state.log, [])).2 := by
    rcases e with ⟨now, obs⟩; cases obs <;> rfl
  rw [heq]
  simpa only [List.nil_append] using foldl_gateStep_sublist
    (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading
    (handlerCands cfg h (handlerOutcome cfg p h st e))
    ((handlerOutcome cfg p h st e).state.log, [])

/-- Every `.feedback` sent by host `j ≠ cfg.sender` to `cfg.sender` occurs at a `.timer` step on
`j`, and `stepTimer` emits at most one `.feedback` per step. -/
theorem feedback_send_imp_timer_unique (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {j : H} (hj : j ≠ cfg.sender) {n l : ℕ}
    {s : H × Msg H R ℝ × CodedSend}
    (hs : (sendsAt (adaptiveCodedSolution cfg p) w la n j)[l]? = some s)
    (hfb : s.2 ∈ feedbackContent) :
    HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer
      ∧ ∀ l' s', (sendsAt (adaptiveCodedSolution cfg p) w la n j)[l']? = some s' →
          s'.2 ∈ feedbackContent → l' = l := by
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem (List.mem_of_getElem? hs))
  have hs_mem := List.mem_of_getElem? hs
  rw [sendsAt_adaptive cfg p w la hat] at hs_mem
  obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.1 hs_mem
  have hcand := mem_handlerCands_of_mem_sends hc_mem
  obtain ⟨ep, miss, stats, hmsg_eq⟩ := hfb
  have hc21 : c.2.1 = s.2.1 := congrArg (fun z => z.2.1) hc_eq
  set st := hostAt cfg p w la n j
  set now := (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  have htim : obs = .timer := by
    cases obs with
    | timer => rfl
    | handed frames rep =>
      exfalso
      have hctrl_no : (handlerOutcome cfg p j st
            ⟨now, toObs (Observation.handed frames rep)⟩).ctrl = [] := rfl
      unfold handlerCands at hcand
      simp only [hj, ↓reduceIte, hctrl_no, List.map_nil, List.append_nil] at hcand
      exact absurd hcand List.not_mem_nil
    | asked r' out' rep' =>
      exfalso
      have hctrl_no : (handlerOutcome cfg p j st
            ⟨now, toObs (Observation.asked r' out' rep')⟩).ctrl = [] := rfl
      unfold handlerCands at hcand
      simp only [hj, ↓reduceIte, hctrl_no, List.map_nil, List.append_nil] at hcand
      exact absurd hcand List.not_mem_nil
    | received orig cont br stp =>
      exfalso
      rcases cont with ⟨m', cs'⟩
      have hctrl_no : (handlerOutcome cfg p j st
            ⟨now, toObs (Observation.received orig (m', cs') br stp)⟩).ctrl = [] := by
        unfold handlerOutcome stepReceived
        dsimp only [toObs]
        cases m' with
        | ping _ | sync _ => rfl
        | pong _ _ _ => simp only [receivePong, hj, ↓reduceIte]
        | audio _ _ _ _ _ _ => simp only [hj, ↓reduceIte, receiveAudio]
        | edgeReport _ _ => simp only [hj, false_and, ↓reduceIte]
        | feedback _ _ _ => simp only [hj, ↓reduceIte]
      unfold handlerCands at hcand
      simp only [hj, ↓reduceIte, hctrl_no, List.map_nil, List.append_nil] at hcand
      exact absurd hcand List.not_mem_nil
  subst htim
  refine ⟨hat, fun l' s' hs' hfb' => ?_⟩
  have hcount : ((sendsAt (adaptiveCodedSolution cfg p) w la n j).filter
      fun x : H × Msg H R ℝ × CodedSend =>
        match x.2.1 with | .feedback _ _ _ => true | _ => false).length ≤ 1 := by
    rw [sendsAt_adaptive cfg p w la hat, List.filter_map, List.length_map]
    have hsub := sends_sublist_handlerCands cfg p j st ⟨now, .timer⟩
    refine (List.Sublist.length_le (hsub.filter _)).trans ?_
    unfold handlerCands handlerOutcome stepTimer
    dsimp only [toObs]
    rw [ite_eq_right hj, ite_eq_right hj]
    simp only [List.map_nil, List.nil_append]
    set st0 := if st.ticking then st else { st with epochStart := now }
    let Pfb : H × Msg H R ℝ × Option (ℕ × ℕ) → Bool := fun x =>
      match x.2.1 with | .feedback _ _ _ => true | _ => false
    have hpings : (((cfg.peers j).map fun d => (d, Msg.ping now)).map
        fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
      simp [Pfb]
    have hrep : ((if st0.ready then (cfg.peers j).filterMap fun d =>
          if d = cfg.sender then none else (peerEdge p now (st0.probes d)).map fun e =>
            (cfg.sender, Msg.edgeReport d e)
        else []).map fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      split_ifs at hy with hr
      · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hy
        by_cases hds : d = cfg.sender
        · simp [hds] at hd
        · simp only [hds, ↓reduceIte] at hd
          cases hpe : peerEdge p now (st0.probes d) with
          | none => simp [hpe] at hd
          | some e => simp [hpe] at hd; subst hd; simp [Pfb]
      · cases hy
    have hpongs : (((cfg.peers j).filterMap fun d =>
          (st0.pend d).map fun x => (d, Msg.pong x.1 x.2 now)).map
        fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hy
      cases hpd : st0.pend d with
      | none => simp [hpd] at hd
      | some v => simp [hpd] at hd; subst hd; simp [Pfb]
    have hfb_len : (((if (!((cfg.speakersOn j).any fun r =>
            decide (0 < (st0.epochStats r).total))) ∧ st0.missing.isEmpty then []
          else [(cfg.sender, Msg.feedback st0.epochId st0.missing
            ((cfg.speakersOn j).map fun r => (r, st0.epochStats r)))]).map
        fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb).length ≤ 1 := by
      split_ifs <;> simp [Pfb]
    have hmap_app : ∀ l₁ l₂ : List (H × Msg H R ℝ),
        ((l₁ ++ l₂).map fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb
          = (l₁.map fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb
            ++ (l₂.map fun x => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb := fun l₁ l₂ => by
      rw [List.map_append, List.filter_append]
    change (((((cfg.peers j).map fun d => (d, Msg.ping now))
        ++ (if st0.ready then (cfg.peers j).filterMap fun d =>
              if d = cfg.sender then none else (peerEdge p now (st0.probes d)).map fun e =>
                (cfg.sender, Msg.edgeReport d e) else [])
        ++ (if (!((cfg.speakersOn j).any fun r => decide (0 < (st0.epochStats r).total)))
              ∧ st0.missing.isEmpty then []
            else [(cfg.sender, Msg.feedback st0.epochId st0.missing
              ((cfg.speakersOn j).map fun r => (r, st0.epochStats r)))])
        ++ ((cfg.peers j).filterMap fun d =>
              (st0.pend d).map fun x : ℝ × ℝ => (d, Msg.pong x.1 x.2 now))).map
        fun x : H × Msg H R ℝ => (x.1, x.2, (none : Option (ℕ × ℕ)))).filter Pfb).length ≤ 1
    rw [hmap_app, hmap_app, hmap_app, hpings, hrep, hpongs]
    simpa only [List.nil_append, List.append_nil] using hfb_len
  obtain ⟨ep', miss', stats', hmsg_eq'⟩ := hfb'
  let P : H × Msg H R ℝ × CodedSend → Bool := fun x =>
    match x.2.1 with | .feedback _ _ _ => true | _ => false
  have hcount' : ((sendsAt (adaptiveCodedSolution cfg p) w la n j).filter P).length ≤ 1 := hcount
  have hP1 : P s = true := by dsimp only [P]; rw [hmsg_eq]
  have hP2 : P s' = true := by dsimp only [P]; rw [hmsg_eq']
  have hlt1 := (List.getElem?_eq_some_iff.1 hs).1
  have hlt2 := (List.getElem?_eq_some_iff.1 hs').1
  have heq1 := (List.getElem?_eq_some_iff.1 hs).2
  have heq2 := (List.getElem?_eq_some_iff.1 hs').2
  by_contra hne
  have h2 : ∀ (L : List (H × Msg H R ℝ × CodedSend)) (i k : ℕ), i < k →
      (hi : i < L.length) → (hk : k < L.length) → P L[i] = true → P L[k] = true →
      2 ≤ (L.filter P).length := by
    intro L; induction L with
    | nil => intro i k _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons x xs ih =>
      intro i k hik hi hk hPi hPk
      cases i with
      | zero =>
        cases k with
        | zero => omega
        | succ k' =>
          dsimp only [List.getElem_cons_zero] at hPi
          rw [List.filter_cons_of_pos hPi, List.length_cons]
          have hk' : k' < xs.length := by simpa using hk
          have hmem : xs[k']'hk' ∈ xs.filter P := List.mem_filter.2 ⟨List.getElem_mem hk', hPk⟩
          have hpos : 1 ≤ (xs.filter P).length := List.length_pos_of_mem hmem
          omega
      | succ i' =>
        cases k with
        | zero => omega
        | succ k' =>
          have ih' := ih i' k' (by omega) (by simpa using hi) (by simpa using hk) hPi hPk
          rw [List.filter_cons]; split_ifs <;> simp <;> omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := h2 _ l' l hlt hlt2 hlt1 (heq2 ▸ hP2) (heq1 ▸ hP1); omega
  · have := h2 _ l l' hgt hlt1 hlt2 (heq1 ▸ hP1) (heq2 ▸ hP2); omega

/-- `SendRule` selecting the `.feedback` message sent by host `j` to `m.sender` at receiver clock
grid reading `zOf d * p.tick` (within `[zOf d * p.tick - p.tick / 2, zOf d * p.tick + p.tick / 2)`).
-/
def gridFbRule {m : Told H R} (p : ProtocolParams ℝ) (j : H) (zOf : Draw H R → ℤ) :
    SendRule H R (Msg H R ℝ) :=
  feedbackTickRule j m.sender
    (fun d => (zOf d : ℝ) * p.tick - p.tick / 2)
    (fun d => (zOf d : ℝ) * p.tick + p.tick / 2)

omit [DecidableEq H] in
theorem gridFbRule_decided [MeasurableSpace H] {m : Told H R} (p : ProtocolParams ℝ) (j : H)
    {zOf : Draw H R → ℤ} (hm : Measurable zOf) (hinv : ∀ c d, zOf (maskDraw c d) = zOf d) :
    (gridFbRule (m := m) p j zOf).Decided :=
  feedbackTickRule_decided j m.sender
    (((measurable_of_countable fun z : ℤ => (z : ℝ)).comp hm).mul_const p.tick
      |>.sub_const (p.tick / 2))
    (((measurable_of_countable fun z : ℤ => (z : ℝ)).comp hm).mul_const p.tick
      |>.add_const (p.tick / 2))
    (fun c d => by simp [hinv]) (fun c d => by simp [hinv])

/-- **Unique first-hit for `gridFbRule` (`gridFbRule_firstAt`):** in a regular run, any `.feedback`
sent by `j ≠ m.sender` at timer step `n_fb` with receiver clock reading `zOf d * p.tick` is the
unique `firstAt` of `gridFbRule`, so its packet number equals `(gridFbRule ...).number`. -/
theorem gridFbRule_firstAt [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htick : 0 < p.tick)
    {j : H} (hj : j ≠ m.sender) {zOf : Draw H R → ℤ}
    (hm : Measurable zOf) (hinv : ∀ c d, zOf (maskDraw c d) = zOf d)
    {n_fb l : ℕ} {ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    (hs : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j)[l]?
      = some (m.sender, Msg.feedback ep miss stats, .raw ∅))
    (hread : (w.clock j).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
      = (zOf d : ℝ) * p.tick) :
    d ∈ (gridFbRule (m := m) p j zOf).firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
        m f la (toLex (n_fb, l))
      ∧ (gridFbRule (m := m) p j zOf).number (adaptiveCodedSolution (ToldConfig.ofTold m) p)
          m f la d
        = numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la j m.sender n_fb l := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  set cfg := ToldConfig.ofTold m
  have hσ := adaptiveCodedSolution_codedMeasurable cfg p
  have hx := gridFbRule_decided (m := m) p j hm hinv
  have hsurj : ∀ h c, ∃ t, (w.clock h).read t = c := fun h c =>
    ⟨d.timeOf f h c, by rw [hR.clock]; exact hR.regular.reading_timeOf h c⟩
  set t₀ : Time := d.timeOf f j ((zOf d : ℝ) * p.tick - p.tick / 2)
  set t₁ : Time := d.timeOf f j ((zOf d : ℝ) * p.tick + p.tick / 2)
  have h0 : (gridFbRule (m := m) p j zOf).start d = (w.clock j).read t₀ := by
    change (zOf d : ℝ) * p.tick - p.tick / 2 = (w.clock j).read t₀
    rw [hR.clock, hR.regular.reading_timeOf]
  have h1 : (gridFbRule (m := m) p j zOf).stop d = (w.clock j).read t₁ := by
    change (zOf d : ℝ) * p.tick + p.tick / 2 = (w.clock j).read t₁
    rw [hR.clock, hR.regular.reading_timeOf]
  have hfb_mem : ((Msg.feedback ep miss stats : Msg H R ℝ), CodedSend.raw ∅)
      ∈ (feedbackContent : Set (Msg H R ℝ × CodedSend)) :=
    ⟨ep, miss, stats, rfl⟩
  obtain ⟨hat_fb, huniq_l⟩ := feedback_send_imp_timer_unique cfg p w la hj hs hfb_mem
  have hsent : SentIn (adaptiveCodedSolution cfg p) w la j m.sender
      feedbackContent t₀ t₁ n_fb l := by
    refine ⟨⟨_, hs, rfl, hfb_mem⟩, ?_, ?_⟩
    · refine ((w.clock j).strictMono.le_iff_le).1 ?_
      rw [← h0, hread]; change (zOf d : ℝ) * p.tick - p.tick / 2 ≤ (zOf d : ℝ) * p.tick; linarith
    · refine ((w.clock j).strictMono.lt_iff_lt).1 ?_
      rw [← h1, hread]; change (zOf d : ℝ) * p.tick < (zOf d : ℝ) * p.tick + p.tick / 2; linarith
  have hfirst : FirstSent (adaptiveCodedSolution cfg p) w la j m.sender feedbackContent
      t₀ t₁ n_fb l := by
    refine ⟨hsent, fun n' l' hsent' => ?_⟩
    obtain ⟨⟨s', hs', -, hfb'⟩, ht0', ht1'⟩ := hsent'
    obtain ⟨hat', -⟩ := feedback_send_imp_timer_unique cfg p w la hj hs' hfb'
    have hr0' : (zOf d : ℝ) * p.tick - p.tick / 2
        ≤ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n') := by
      have := (w.clock j).strictMono.monotone ht0'
      rw [← h0] at this; exact this
    have hr1' : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n')
        < (zOf d : ℝ) * p.tick + p.tick / 2 := by
      have := (w.clock j).strictMono ht1'
      rw [← h1] at this; exact this
    have hn_eq : n' = n_fb := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := timer_reading_add_tick_le cfg p w la hsurj htick hlt hat' hat_fb; linarith
      · have := timer_reading_add_tick_le cfg p w la hsurj htick hgt hat_fb hat'; linarith
    subst hn_eq
    exact Or.inr ⟨rfl, (huniq_l l' s' hs' hfb').symm.le⟩
  have hfat : d ∈ (gridFbRule (m := m) p j zOf).firstAt (adaptiveCodedSolution cfg p) m f la
      (toLex (n_fb, l)) :=
    (SendRule.mem_isAt_iff hσ hR.states hx h0 h1 n_fb l).2 hfirst
  exact ⟨hfat, (SendRule.number_eq hfat).trans (sentBefore_eq_numberAt hR.states n_fb l j m.sender)⟩

/-- Extracting `HandlesAt` from an `.arrival` event of a `CodedSolution`, plus block membership in
`brought` when the payload carries systematic symbol `s % k` of `fecGroup k bs (s / k)`. -/
theorem handlesAt_of_arrival {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {n q : ℕ} {msg : InFlight H (Msg × CodedSend)}
    (he : earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
      = some (.arrival q))
    (hq : (σ.states w la n).inFlight[q]? = some msg) :
    ∃ br stp,
      HandlesAt σ w la n msg.destination (.received msg.origin msg.contents br stp)
      ∧ ∀ (k : ℕ+) (bs s : ℕ), 0 < bs →
          msg.contents.2 = .fec (fecGroup k bs (s / (k : ℕ))) (s % (k : ℕ)) →
          s * bs ∈ br := by
  set st := σ.states w la n with hst
  set br := st.brought msg
  set stp := (w.clock msg.destination).read msg.reached
  have hstep : σ.states w la (n + 1)
      = ({ st with inFlight := st.inFlight.eraseIdx q }).handle σ w la msg.destination msg.arrival
          (.received msg.origin msg.contents br stp) := by
    change st.step σ w la = _
    unfold CodedState.step
    rw [he]; dsimp only; rw [hq]
  have htime : σ.eventTime w la n = msg.arrival := by
    unfold CodedSolution.eventTime; rw [← hst, he]
    dsimp only [Unisono.Spec.State.key, CodedState.toState]
    rw [hq]; rfl
  refine ⟨br, stp, ?_, fun k bs s hbs hsym => ?_⟩
  · unfold HandlesAt
    rw [hstep, handle_views_eq, Function.update_self, htime]
  · change s * bs ∈ st.brought msg
    unfold CodedState.brought; rw [hsym]
    have hsub := blockFrames_subset_recovered_of_mem_sys k bs s
      (S := insert (s % (k : ℕ)) (st.symbols msg.destination (fecGroup k bs (s / (k : ℕ)))))
      (Finset.mem_insert_self _ _)
    exact hsub (Finset.mem_Ico.2 ⟨le_rfl, by nlinarith⟩)

/-- `handoverNumber_spec` extended with the exact systematic `.fec` `CodedSend` payload. -/
theorem handoverNumber_spec_cs [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {j : H} (hj : j ∈ (ToldConfig.ofTold m).remotes) {b : ℕ}
    (hcan : CanSend (ToldConfig.ofTold m) p w la j b) :
    let cfg := ToldConfig.ofTold m
    ∃ n l first capRead tgt info,
      d ∈ (handoverRule f p j b).firstAt (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]?
          = some (j, Msg.audio b first capRead tgt true info,
            .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)))
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b
      ∧ handoverNumber f p la j b d
        = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  intro cfg
  obtain ⟨n, l, hfat, ⟨first, cr, tgt, info, cs, hget⟩, ht, -, hnum⟩ :=
    handoverNumber_spec hR hj hcan
  have hσ := adaptiveCodedSolution_codedMeasurable cfg p
  have hx := handoverRule_decided f p j b
  set t₁ : Time := d.timeOf f m.sender (d.readingAtM f m.sender (d.handedAtM f b) + 1)
  have h0 : (handoverRule f p j b).start d = (w.clock m.sender).read (w.source.handed b) := by
    change d.readingAtM f m.sender (d.handedAtM f b) = (w.clock m.sender).read (w.source.handed b)
    rw [hR.clock, hR.handed, Draw.readingAtM_eq hR.regular]
  have h1 : (handoverRule f p j b).stop d = (w.clock m.sender).read t₁ := by
    change d.readingAtM f m.sender (d.handedAtM f b) + 1 = (w.clock m.sender).read t₁
    rw [hR.clock, hR.regular.reading_timeOf]
  have hfirst := (SendRule.mem_isAt_iff hσ hR.states hx h0 h1 n l).1 hfat
  obtain ⟨⟨s, hs, -, -, hcs⟩, -, -⟩ := hfirst.1
  have hget' : (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]?
      = some (j, Msg.audio b first cr tgt true info, cs) := hget
  dsimp only [handoverRule, freshOwnRule] at hs
  rw [hget'] at hs; injection hs with hs_eq; subst hs_eq
  dsimp only at hcs; rw [hcs] at hget'
  exact ⟨n, l, first, cr, tgt, info, hfat, hget', ht, hnum⟩

/-- **First-hit extraction for `retxBlockRule` (`retxWindowRule_firstAt`):** whenever block `s` is
retransmitted on `.audioRetx` at some step `n` with sender clock reading in `[tStart d, tStop d)`,
there is a first such `(n₀, l₀)` with `n₀ ≤ n`, whose packet number equals
`(retxBlockRule ...).number`. -/
theorem retxWindowRule_firstAt [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {j : H} {s : ℕ} {tStart tStop : Draw H R → ℝ}
    (hm1 : Measurable tStart) (hm2 : Measurable tStop)
    (hi1 : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hi2 : ∀ c d, tStop (maskDraw c d) = tStop d)
    {n : ℕ} {msg : Msg H R ℝ}
    (hsend : (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
        (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)
    (hlane : msg.lane = .audioRetx)
    (hr_lo : tStart d ≤ (w.clock m.sender).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
    (hr_hi : (w.clock m.sender).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n) < tStop d) :
    let cfg := ToldConfig.ofTold m
    let r := retxBlockRule p cfg.capBlock m.sender j s tStart tStop
    ∃ n₀ ≤ n, ∃ l₀ msg₀,
      (sendsAt (adaptiveCodedSolution cfg p) w la n₀ m.sender)[l₀]?
        = some (j, msg₀, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg₀.lane = .audioRetx
      ∧ tStart d ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₀)
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₀) < tStop d
      ∧ d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la (toLex (n₀, l₀))
      ∧ r.number (adaptiveCodedSolution cfg p) m f la d
        = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n₀ l₀ := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  intro cfg r
  have hσ := adaptiveCodedSolution_codedMeasurable cfg p
  have hx := retxBlockRule_decided p cfg.capBlock m.sender j s hm1 hm2 hi1 hi2
  set t₀ : Time := d.timeOf f m.sender (tStart d)
  set t₁ : Time := d.timeOf f m.sender (tStop d)
  have h0 : r.start d = (w.clock m.sender).read t₀ := by
    change tStart d = (w.clock m.sender).read t₀
    rw [hR.clock, hR.regular.reading_timeOf]
  have h1 : r.stop d = (w.clock m.sender).read t₁ := by
    change tStop d = (w.clock m.sender).read t₁
    rw [hR.clock, hR.regular.reading_timeOf]
  have hcont := (retx_send_imp_feedback cfg p w la hR.sender hR.passes hsend hlane).2.2
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hsend
  have hsent : SentIn (adaptiveCodedSolution cfg p) w la m.sender j
      (retxBlockContent p cfg.capBlock s) t₀ t₁ n l := by
    refine ⟨⟨_, hl, rfl, hcont⟩, ?_, ?_⟩
    · refine ((w.clock m.sender).strictMono.le_iff_le).1 ?_; rw [← h0]; exact hr_lo
    · refine ((w.clock m.sender).strictMono.lt_iff_lt).1 ?_; rw [← h1]; exact hr_hi
  obtain ⟨n₀, l₀, hfirst⟩ := hsent.exists_first
  have hn₀_le : n₀ ≤ n := by
    rcases hfirst.2 n l hsent with h | ⟨h, -⟩ <;> exact h.le
  obtain ⟨⟨s₀, hs₀, hdest₀, hcont₀⟩, ht0₀, ht1₀⟩ := hfirst.1
  rcases s₀ with ⟨dst₀, msg₀, cs₀⟩
  dsimp only at hdest₀ hcont₀
  rw [hdest₀] at hs₀
  obtain ⟨⟨first₀, cr₀, tl₀, info₀, hmsg₀⟩, hcs₀⟩ := hcont₀
  dsimp only at hmsg₀ hcs₀
  have hlane₀ : msg₀.lane = .audioRetx := by rw [hmsg₀]; rfl
  have hcs₀' : cs₀ = codedSendOf p.fecK cfg.capBlock
      (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))) := hcs₀
  rw [hcs₀'] at hs₀
  have hfat : d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la (toLex (n₀, l₀)) :=
    (SendRule.mem_isAt_iff hσ hR.states hx h0 h1 n₀ l₀).2 hfirst
  refine ⟨n₀, hn₀_le, l₀, msg₀, hs₀, hlane₀, ?_, ?_, hfat,
    (SendRule.number_eq hfat).trans (sentBefore_eq_numberAt hR.states n₀ l₀ m.sender j)⟩
  · have := (w.clock m.sender).strictMono.monotone ht0₀; rwa [← h0] at this
  · have := (w.clock m.sender).strictMono ht1₀; rwa [← h1] at this

end WiredRunHelpers

/-! ## Section 2 — Deterministic Draw-Level `N_t`-Tick Wired ARQ Bridge -/

section WiredDetBridge

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Timing and jitter parameters for a single wired ARQ tier with `N_t` paced receiver ticks and
trigger block `b + k_trig`. -/
structure WiredArqPlan (m : Told H R) (f : Member m) (p : ProtocolParams ℝ) (j : H) (L : ℝ) where
  N_t : ℕ
  hNt : 0 < N_t
  k_trig : ℕ
  hk_trig : 0 < k_trig
  τ : ℝ
  hτ : 0 ≤ τ
  e_cap : ℝ
  he_cap : 0 ≤ e_cap
  B_trig_jit : ℝ
  hB_trig : 0 ≤ B_trig_jit
  B_rev_jit : ℝ
  hB_rev : 0 ≤ B_rev_jit
  B_retx_jit : ℝ
  hB_retx : 0 ≤ B_retx_jit
  t_retx_hi_off : ℝ
  ht_retx_hi :
    Real.exp m.clockTolerance
        * (((k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate) + τ
      + (f.roundTrip m.sender j + B_trig_jit)
      + (N_t : ℝ) * (Real.exp m.clockTolerance * p.tick)
      + (f.roundTrip j m.sender + B_rev_jit)
      ≤ t_retx_hi_off
  hL_fit :
    Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) + τ
      + t_retx_hi_off + (f.roundTrip m.sender j + B_retx_jit) ≤ L
  hsep_jit :
    Real.exp m.clockTolerance * (3 * p.tick / 4) + B_rev_jit
      < Real.exp (-m.clockTolerance) * p.tick
  hcd_jit :
    Real.exp m.clockTolerance * (Real.exp m.clockTolerance * p.tick + B_rev_jit)
      + 3 * p.tick / 4 ≤ p.retxCooldown
  hmid_jit :
    3 ≤ N_t →
    f.roundTrip j m.sender + B_rev_jit + f.roundTrip m.sender j + B_retx_jit
      < 2 * (Real.exp (-m.clockTolerance) * p.tick)
  hcache_lat :
    Real.exp m.clockTolerance
        * (Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate)
            + τ + t_retx_hi_off)
      + e_cap ≤ p.maxLat
  hcache_blocks :
    Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate)
      + τ + t_retx_hi_off
      < Real.exp (-m.clockTolerance)
          * ((((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)
  B_old_jit : ℝ
  hB_old : 0 ≤ B_old_jit
  hOld_fit :
    f.roundTrip m.sender j + B_old_jit
      ≤ Real.exp (-m.clockTolerance)
          * ((((N_t * p.arqBatchCap) * m.devBlockSize none : ℕ) : ℝ) / m.rate) - τ

/-- Number of older blocks `M_abs := N_t * p.arqBatchCap - 1` absorbed by `N_t` paced batches. -/
def WiredArqPlan.M_abs {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) : ℕ :=
  pl.N_t * p.arqBatchCap - 1

/-- Clock-determined receiver grid index `z₀(d)` strictly after `t_trig + rtt + B_trig_jit`. -/
def WiredArqPlan.z0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (b : ℕ) (d : Draw H R) : ℤ :=
  ⌊d.readingAtM f j
      (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) / p.tick⌋ + 1

/-- Receiver timer grid time `u_k(d) = d.timeOfM f j ((z₀ d + k) * p.tick)` for `k : ℤ`. -/
def WiredArqPlan.gridTime {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Time :=
  d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick)

/-- Old-block upper cutoff time `t_old_cut(d) = captureAtM((b - M_abs) * bs - 1) + τ`. -/
def WiredArqPlan.oldCut {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (b : ℕ) (d : Draw H R) : Time :=
  d.captureAtM f ((b - pl.M_abs) * m.devBlockSize none - 1) + pl.τ

/-- Lower gap `g_lo_old` from `t_old_cut` to `t₀ = readyAtM f b d`. -/
def WiredArqPlan.gLoOld {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) : ℝ :=
  Real.exp (-m.clockTolerance)
    * ((((pl.M_abs + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate) - pl.τ

/-- Upper cache window span `g_hi_old` from `captureAt((b - (p.cacheCap - 1) + 1) * bs - 1)` to
`t₀`. -/
def WiredArqPlan.gHiOld {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) : ℝ :=
  Real.exp m.clockTolerance
    * ((((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate) + pl.τ

/-- Reverse earlier-tick delay threshold `D(m') = (m' + 1) * tick_lo - e_c * (3 * p.tick / 4)`. -/
def WiredArqPlan.prevRevSlack {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (_pl : WiredArqPlan m f p j L) (m' : ℕ) : ℝ :=
  ((m' + 1 : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick)
    - Real.exp m.clockTolerance * (3 * p.tick / 4)

theorem WiredArqPlan.z0_keepDraw_clockDev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b : ℕ) (d : Draw H R) :
    pl.z0 b (keepDraw (clockDevParts H R) d) = pl.z0 b d := by
  unfold WiredArqPlan.z0
  rw [keepDraw_clockDev_readyAtM, keepDraw_clockDev_readingAtM]

theorem WiredArqPlan.gridTime_keepDraw_clockDev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) :
    pl.gridTime b k (keepDraw (clockDevParts H R) d) = pl.gridTime b k d := by
  unfold WiredArqPlan.gridTime
  rw [pl.z0_keepDraw_clockDev, keepDraw_clockDev_timeOfM]

omit [DecidableEq H] in
theorem WiredArqPlan.measurable_z0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b : ℕ) :
    Measurable (pl.z0 b) := by
  unfold WiredArqPlan.z0
  have hm_arg : Measurable fun d : Draw H R =>
      readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit :=
    ((measurable_readyAtM f (b + pl.k_trig)).add_const _).add_const _
  exact (Int.measurable_floor.comp
    ((measurable_readingAtM f j hm_arg).div_const p.tick)).add_const 1

omit [DecidableEq H] in
theorem WiredArqPlan.measurable_gridTime {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b : ℕ) (k : ℤ) :
    Measurable (pl.gridTime b k) := by
  unfold WiredArqPlan.gridTime
  exact measurable_timeOfM f j
    (((measurable_of_countable fun z : ℤ => (z : ℝ)).comp
      ((pl.measurable_z0 b).add_const k)).mul_const p.tick)

theorem WiredArqPlan.z0_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b : ℕ) (c : H × H → ℕ) (d : Draw H R) :
    pl.z0 b (maskDraw c d) = pl.z0 b d := by
  rw [← pl.z0_keepDraw_clockDev b (maskDraw c d),
    keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), pl.z0_keepDraw_clockDev]

/-- Bundled wired-link zero-storm & nonneg-jitter conditions on both directions `(m.sender, j)`
and `(j, m.sender)`. -/
structure WiredPairClean {m : Told H R} (f : Member m) (j : H) (d : Draw H R) : Prop where
  scF : f.stormCoupling m.sender j = 0
  ccF : f.channelCoupling m.sender j = 0
  sjfF : f.stormJitterFactor m.sender j = 0
  cjfF : f.channelJitterFactor m.sender j = 0
  slF : ∀ t, GenerativeWorld.backlog (d.stormLoss m.sender j) t = 0
  scR : f.stormCoupling j m.sender = 0
  ccR : f.channelCoupling j m.sender = 0
  sjfR : f.stormJitterFactor j m.sender = 0
  cjfR : f.channelJitterFactor j m.sender = 0
  slR : ∀ t, GenerativeWorld.backlog (d.stormLoss j m.sender) t = 0
  tx0_nn : ∀ t, 0 ≤ d.txJitter m.sender t
  txj_nn : ∀ t, 0 ≤ d.txJitter j t
  ownF_nn : ∀ t, 0 ≤ d.jitter m.sender j t
  ownR_nn : ∀ t, 0 ≤ d.jitter j m.sender t
  pktF_nn : ∀ q, 0 ≤ d.pktJitter m.sender j q
  pktR_nn : ∀ q, 0 ≤ d.pktJitter j m.sender q
  rx0_nn : ∀ t, 0 ≤ d.rxJitter m.sender t
  rxj_nn : ∀ t, 0 ≤ d.rxJitter j t

/-- Deterministic draw-level good-ARQ conditions for a `WiredArqPlan` at block `b`. -/
structure WiredArqGood {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R) : Prop where
  orig_b : CaptureOrigin m w p.devWin pl.e_cap b
  can_b : CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d b
  can_trig : CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d (b + pl.k_trig)
  hp0_zero : GenerativeWorld.backlog (d.hostPaused m.sender) (readyAtM f b d) = 0
    ∧ d.hostPaused m.sender (readyAtM f b d + pl.t_retx_hi_off)
        = d.hostPaused m.sender (readyAtM f b d)
  lp0j_zero : GenerativeWorld.backlog (d.linkPaused m.sender j) (readyAtM f b d) = 0
    ∧ d.linkPaused m.sender j (readyAtM f b d + pl.t_retx_hi_off)
        = d.linkPaused m.sender j (readyAtM f b d)
  hpj_zero : GenerativeWorld.backlog (d.hostPaused j) (readyAtM f b d) = 0
    ∧ d.hostPaused j (d.captureAt f (b * m.devBlockSize none) + L)
        = d.hostPaused j (readyAtM f b d)
  rev_lp_out : ∀ k : Fin pl.N_t,
    GenerativeWorld.backlog (d.linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) d) = 0
    ∧ GenerativeWorld.backlog (d.outage j m.sender) (pl.gridTime b (k.val : ℤ) d) = 0
  out_trig : GenerativeWorld.backlog (d.outage m.sender j) (readyAtM f (b + pl.k_trig) d) = 0
  out_no_jump : d.outage m.sender j (d.captureAt f (b * m.devBlockSize none) + L)
    = d.outage m.sender j (readyAtM f b d)
  trig_ok :
    (∃ t, d ∈ (handoverRule f p j (b + pl.k_trig)).firstAt
      (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
    d.dropped m.sender j (handoverNumber f p la j (b + pl.k_trig) d) = false
    ∧ d.txJitter m.sender (readyAtM f (b + pl.k_trig) d)
      + d.jitter m.sender j (readyAtM f (b + pl.k_trig) d)
      + d.pktJitter m.sender j (handoverNumber f p la j (b + pl.k_trig) d)
      + d.rxJitter j (d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d)
          (handoverNumber f p la j (b + pl.k_trig) d))
      ≤ pl.B_trig_jit
  retx_b_ok :
    let r := retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b
      (fun d' => d'.readingAtM f m.sender (readyAtM f b d') - 1)
      (fun d' => d'.readingAtM f m.sender (readyAtM f b d' + pl.t_retx_hi_off) + 1)
    (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
    d.dropped m.sender j (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d) = false
    ∧ ∀ t ∈ Set.Icc (readyAtM f b d) (readyAtM f b d + pl.t_retx_hi_off),
      ∀ t_arr ∈ Set.Icc (readyAtM f b d) (d.captureAt f (b * m.devBlockSize none) + L),
        d.txJitter m.sender t + d.jitter m.sender j t
          + d.pktJitter m.sender j
              (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)
          + d.rxJitter j t_arr ≤ pl.B_retx_jit
  retx_mid_ok : 3 ≤ pl.N_t → ∀ s ∈ Finset.Ico (b - pl.M_abs) b,
    let r := retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j s
      (fun d' => d'.readingAtM f m.sender (pl.gridTime b 0 d'))
      (fun d' => d'.readingAtM f m.sender (readyAtM f b d' + pl.t_retx_hi_off) + 1)
    (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
    d.dropped m.sender j (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d) = false
    ∧ ∀ t ∈ Set.Icc (readyAtM f b d) (readyAtM f b d + pl.t_retx_hi_off),
      ∀ t_arr ∈ Set.Icc (readyAtM f b d) (d.captureAt f (b * m.devBlockSize none) + L),
        d.txJitter m.sender t + d.jitter m.sender j t
          + d.pktJitter m.sender j
              (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)
          + d.rxJitter j t_arr ≤ pl.B_retx_jit
  rev_ok : ∀ k : Fin pl.N_t,
    let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))
    let q := r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d
    let uk := pl.gridTime b (k.val : ℤ) d
    (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
    d.dropped j m.sender q = false
    ∧ d.txJitter j uk + d.jitter j m.sender uk + d.pktJitter j m.sender q
      + d.rxJitter m.sender (d.arrivesAtRx f j m.sender uk q) ≤ pl.B_rev_jit
  prev_rev_ok : ∀ m' : ℕ,
    let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' - ((m' + 1 : ℕ) : ℤ))
    let q := r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d
    let um := pl.gridTime b (-((m' + 1 : ℕ) : ℤ)) d
    (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
    d.observed f j m.sender um q - um - d.split j m.sender * f.roundTrip j m.sender
      ≤ pl.prevRevSlack m'
  old_ok : pl.M_abs < b →
    GenerativeWorld.backlog (d.hostPaused m.sender) (pl.oldCut b d) = 0
    ∧ GenerativeWorld.backlog (d.linkPaused m.sender j) (pl.oldCut b d) = 0
    ∧ (∀ t ∈ Set.Icc (readyAtM f b d - pl.gHiOld) (readyAtM f b d - pl.gLoOld),
        GenerativeWorld.backlog (d.outage m.sender j) t = 0)
    ∧ ∀ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
        CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d s
        ∧ ((∃ t, d ∈ (handoverRule f p j s).firstAt
              (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
          d.dropped m.sender j (handoverNumber f p la j s d) = false
          ∧ d.txJitter m.sender (d.leaves m.sender (w.source.handed s))
            + d.jitter m.sender j (d.released m.sender j (w.source.handed s))
            + d.pktJitter m.sender j (handoverNumber f p la j s d)
            + d.rxJitter j (d.arrivesAtRx f m.sender j (w.source.handed s)
                (handoverNumber f p la j s d)) ≤ pl.B_old_jit)

/-- Bundled deterministic clock/grid facts for a `WiredArqPlan` on a regular draw. -/
private structure WiredGridFacts {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (w : World H R) (b : ℕ) (d : Draw H R) :
    Prop where
  clk : ∀ (h : H) {s₁ s₂ : Time}, s₁ ≤ s₂ →
    Real.exp (-m.clockTolerance) * (s₂ - s₁) ≤ (w.clock h).read s₂ - (w.clock h).read s₁
    ∧ (w.clock h).read s₂ - (w.clock h).read s₁ ≤ Real.exp m.clockTolerance * (s₂ - s₁)
  cap_gap_b : readyAtM f b d - d.captureAt f (b * m.devBlockSize none)
    ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) + pl.τ
  cap_b_le_t0 : d.captureAt f (b * m.devBlockSize none) ≤ readyAtM f b d
  hi_le_dead : readyAtM f b d + pl.t_retx_hi_off + f.roundTrip m.sender j + pl.B_retx_jit
    ≤ d.captureAt f (b * m.devBlockSize none) + L
  t0_le_trig : readyAtM f b d ≤ readyAtM f (b + pl.k_trig) d
  grid_eq : ∀ z : ℤ, pl.gridTime b z d = d.timeOf f j (((pl.z0 b d + z : ℤ) : ℝ) * p.tick)
  grid_read : ∀ z : ℤ,
    (w.clock j).read (pl.gridTime b z d) = ((pl.z0 b d + z : ℤ) : ℝ) * p.tick
  u0_gt : readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit
    < pl.gridTime b 0 d
  grid_step : ∀ z₁ z₂ : ℤ, z₁ ≤ z₂ →
    ((z₂ - z₁ : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick)
      ≤ pl.gridTime b z₂ d - pl.gridTime b z₁ d
    ∧ pl.gridTime b z₂ d - pl.gridTime b z₁ d
      ≤ ((z₂ - z₁ : ℤ) : ℝ) * (Real.exp m.clockTolerance * p.tick)
  u_le_hi : ∀ k : Fin pl.N_t,
    pl.gridTime b (k.val : ℤ) d + f.roundTrip j m.sender + pl.B_rev_jit
      ≤ readyAtM f b d + pl.t_retx_hi_off
  trig_le_hi : readyAtM f (b + pl.k_trig) d ≤ readyAtM f b d + pl.t_retx_hi_off

private theorem mk_wiredGridFacts {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htick : 0 < p.tick)
    (pl : WiredArqPlan m f p j L) (hgood : WiredArqGood pl w la b d) :
    WiredGridFacts pl w b d := by
  have hd := hR.regular
  have hsh := hR.shaped
  have hclk : ∀ (h : H) {s₁ s₂ : Time}, s₁ ≤ s₂ →
      Real.exp (-m.clockTolerance) * (s₂ - s₁) ≤ (w.clock h).read s₂ - (w.clock h).read s₁
      ∧ (w.clock h).read s₂ - (w.clock h).read s₁ ≤ Real.exp m.clockTolerance * (s₂ - s₁) := by
    intro h s₁ s₂ hle
    rw [hR.clock, hR.clock, Draw.reading_eq, Draw.reading_eq]
    have h1 := clockAdvance_sub_bounds (hd.clock_continuous h) (hd.abs_logRateAt_le h) hle
    simpa [add_sub_add_left_eq_sub] using h1
  have hcap_gap_b : readyAtM f b d - d.captureAt f (b * m.devBlockSize none)
      ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) + pl.τ := by
    have h1 : readyAtM f b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ :=
      hgood.can_b.1
    have hbs := m.devBlockSize_pos none
    have hle_i : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
    have hsub : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
        = ((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    rw [hsub] at hdev; unfold Draw.captureAt at h1 ⊢; linarith
  have hcap_b_le_t0 : d.captureAt f (b * m.devBlockSize none) ≤ readyAtM f b d := by
    have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hbs := m.devBlockSize_pos none
    have hle_i : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have h2 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).1
    have hpos : 0 ≤ Real.exp (-m.clockTolerance)
        * ((((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right
        (Nat.cast_le.2 hle_i) m.rate_pos.le))
    unfold Draw.captureAt at h1 ⊢; linarith
  have hhi_le_dead : readyAtM f b d + pl.t_retx_hi_off + f.roundTrip m.sender j + pl.B_retx_jit
      ≤ d.captureAt f (b * m.devBlockSize none) + L := by linarith [hcap_gap_b, pl.hL_fit]
  have ht0_le_trig : readyAtM f b d ≤ readyAtM f (b + pl.k_trig) d := by
    unfold readyAtM fifoMax
    refine Finset.sup'_le _ _ fun k hk =>
      Finset.le_sup' (f := fun b' =>
          Draw.captureAtM f d ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b')
        (Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
  have htrig_sub : readyAtM f (b + pl.k_trig) d - readyAtM f b d
      ≤ Real.exp m.clockTolerance * (((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate)
        + pl.τ := by
    have h1 : readyAtM f (b + pl.k_trig) d
        ≤ d.captureAt f ((b + pl.k_trig + 1) * m.devBlockSize none - 1) + pl.τ := hgood.can_trig.1
    have h2 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hbs := m.devBlockSize_pos none
    have hle_i : (b + 1) * m.devBlockSize none - 1
        ≤ (b + pl.k_trig + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
    have hsub : (((b + pl.k_trig + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        = ((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
      have hp1 : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hbs
      have hm : (b + pl.k_trig + 1) * m.devBlockSize none
          = (b + 1) * m.devBlockSize none + pl.k_trig * m.devBlockSize none := by ring
      omega
    rw [hsub] at hdev; unfold Draw.captureAt at h1 h2; linarith
  have hgrid_eq : ∀ z : ℤ, pl.gridTime b z d = d.timeOf f j (((pl.z0 b d + z : ℤ) : ℝ) * p.tick) :=
    fun z => Draw.timeOfM_eq hd j _
  have hgrid_read : ∀ z : ℤ,
      (w.clock j).read (pl.gridTime b z d) = ((pl.z0 b d + z : ℤ) : ℝ) * p.tick := fun z => by
    rw [hgrid_eq z, hR.clock, hd.reading_timeOf]
  have hu0_gt : readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit
      < pl.gridTime b 0 d := by
    refine ((w.clock j).strictMono.lt_iff_lt).1 ?_
    rw [hgrid_read 0, add_zero, hR.clock, ← Draw.readingAtM_eq hd]
    have hfl := Int.lt_floor_add_one
      (d.readingAtM f j
        (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) / p.tick)
    have hmul := mul_lt_mul_of_pos_right hfl htick
    rw [div_mul_cancel₀ _ htick.ne'] at hmul
    unfold WiredArqPlan.z0; push_cast at hmul ⊢; exact hmul
  have hu0_le : pl.gridTime b 0 d
      ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit
        + Real.exp m.clockTolerance * p.tick := by
    have hle_clk := (hclk j hu0_gt.le).1
    rw [hgrid_read 0, add_zero, hR.clock, ← Draw.readingAtM_eq hd] at hle_clk
    have hfl := Int.floor_le
      (d.readingAtM f j
        (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) / p.tick)
    have hmul : ((⌊d.readingAtM f j
          (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) / p.tick⌋
          : ℤ) : ℝ) * p.tick
        ≤ d.readingAtM f j
          (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) :=
      (mul_le_mul_of_nonneg_right hfl htick.le).trans_eq (div_mul_cancel₀ _ htick.ne')
    have hdiff : ((pl.z0 b d : ℤ) : ℝ) * p.tick
        - d.readingAtM f j
          (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) ≤ p.tick := by
      unfold WiredArqPlan.z0; push_cast; linarith
    have hexp_inv : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsc := mul_le_mul_of_nonneg_left (hle_clk.trans hdiff) (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, hexp_inv, one_mul] at hsc; linarith
  have hgrid_step : ∀ z₁ z₂ : ℤ, z₁ ≤ z₂ →
      ((z₂ - z₁ : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick)
        ≤ pl.gridTime b z₂ d - pl.gridTime b z₁ d
      ∧ pl.gridTime b z₂ d - pl.gridTime b z₁ d
        ≤ ((z₂ - z₁ : ℤ) : ℝ) * (Real.exp m.clockTolerance * p.tick) := by
    intro z₁ z₂ hz
    have hle_t : pl.gridTime b z₁ d ≤ pl.gridTime b z₂ d := by
      refine ((w.clock j).strictMono.le_iff_le).1 ?_
      rw [hgrid_read, hgrid_read]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show pl.z0 b d + z₁ ≤ pl.z0 b d + z₂ by omega)) htick.le
    obtain ⟨h1, h2⟩ := hclk j hle_t
    rw [hgrid_read, hgrid_read] at h1 h2
    have hsub : ((pl.z0 b d + z₂ : ℤ) : ℝ) * p.tick - ((pl.z0 b d + z₁ : ℤ) : ℝ) * p.tick
        = ((z₂ - z₁ : ℤ) : ℝ) * p.tick := by push_cast; ring
    rw [hsub] at h1 h2
    have hexp1 : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    constructor
    · have hsc := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-m.clockTolerance)).le
      have h1' : Real.exp (-m.clockTolerance) * (Real.exp m.clockTolerance
          * (pl.gridTime b z₂ d - pl.gridTime b z₁ d))
          = pl.gridTime b z₂ d - pl.gridTime b z₁ d := by
        rw [← mul_assoc, hexp1, one_mul]
      nlinarith
    · have hsc := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m.clockTolerance).le
      have h2' : Real.exp m.clockTolerance * (Real.exp (-m.clockTolerance)
          * (pl.gridTime b z₂ d - pl.gridTime b z₁ d))
          = pl.gridTime b z₂ d - pl.gridTime b z₁ d := by
        rw [← mul_assoc, hexp2, one_mul]
      nlinarith
  have hu_le_hi : ∀ k : Fin pl.N_t,
      pl.gridTime b (k.val : ℤ) d + f.roundTrip j m.sender + pl.B_rev_jit
        ≤ readyAtM f b d + pl.t_retx_hi_off := fun k => by
    have hstep := (hgrid_step 0 (k.val : ℤ) (Int.natCast_nonneg _)).2
    have hk_le : ((k.val : ℕ) : ℝ) + 1 ≤ (pl.N_t : ℝ) := by exact_mod_cast k.isLt
    have htk_pos : 0 ≤ Real.exp m.clockTolerance * p.tick :=
      mul_nonneg (Real.exp_pos _).le htick.le
    have hk_mul : ((k.val : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick)
        + Real.exp m.clockTolerance * p.tick
        ≤ (pl.N_t : ℝ) * (Real.exp m.clockTolerance * p.tick) := by nlinarith
    have hsub0 : (((k.val : ℤ) - 0 : ℤ) : ℝ) = (k.val : ℝ) := by simp
    rw [hsub0] at hstep
    linarith [htrig_sub, hu0_le, pl.ht_retx_hi]
  have htrig_le_hi : readyAtM f (b + pl.k_trig) d ≤ readyAtM f b d + pl.t_retx_hi_off := by
    have h0 := hu_le_hi ⟨0, pl.hNt⟩
    simp only [Nat.cast_zero] at h0
    have hr1 := (f.roundTrip_pos m.sender j).le
    have hr2 := (f.roundTrip_pos j m.sender).le
    linarith [hu0_gt, pl.hB_trig, pl.hB_rev]
  exact ⟨hclk, hcap_gap_b, hcap_b_le_t0, hhi_le_dead, ht0_le_trig, hgrid_eq, hgrid_read,
    hu0_gt, hgrid_step, hu_le_hi, htrig_le_hi⟩

/-- Helper A: trigger block `b + pl.k_trig` arrives at `j` before `pl.gridTime b 0 d`. -/
private theorem wired_trigger_arrives [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (hj_rem : j ∈ (ToldConfig.ofTold m).remotes)
    (hclean : WiredPairClean f j d) (pl : WiredArqPlan m f p j L)
    (hgood : WiredArqGood pl w la b d) (hgf : WiredGridFacts pl w b d) :
    let cfg := ToldConfig.ofTold m
    ∃ n_trig orig seq first cr tl fr inf cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n_trig j
        (.received orig (.audio seq first cr tl fr inf, cs) br stp)
      ∧ (b + pl.k_trig) * cfg.capBlock ∈ br
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_trig
          ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit := by
  intro cfg
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hhp0_trig : GenerativeWorld.backlog (d.hostPaused m.sender) (readyAtM f (b + pl.k_trig) d)
      = 0 :=
    backlog_zero_on_Icc (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
      hgf.t0_le_trig hgf.trig_le_hi hgood.hp0_zero.1 hgood.hp0_zero.2
  have hlp0j_trig : GenerativeWorld.backlog (d.linkPaused m.sender j)
      (readyAtM f (b + pl.k_trig) d) = 0 :=
    backlog_zero_on_Icc (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j)
      hgf.t0_le_trig hgf.trig_le_hi hgood.lp0j_zero.1 hgood.lp0j_zero.2
  have hlv_trig : d.leaves m.sender (readyAtM f (b + pl.k_trig) d)
      = readyAtM f (b + pl.k_trig) d := by unfold Draw.leaves; rw [hhp0_trig, add_zero]
  have hrel_trig : d.released m.sender j (readyAtM f (b + pl.k_trig) d)
      = readyAtM f (b + pl.k_trig) d := by unfold Draw.released; rw [hlv_trig, hlp0j_trig, add_zero]
  have hhand_trig : w.source.handed (b + pl.k_trig) = readyAtM f (b + pl.k_trig) d := by
    rw [hR.handed (b + pl.k_trig)]
    change readyAtM f (b + pl.k_trig) d
        + GenerativeWorld.backlogM (d.hostPaused m.sender) (readyAtM f (b + pl.k_trig) d)
      = readyAtM f (b + pl.k_trig) d
    rw [GenerativeWorld.backlogM_eq (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) (GenerativeWorld.isBacklog_backlog
        (hR.regular.hostPaused_tame m.sender) (hsh.hostPaused_monotone m.sender) _),
      hhp0_trig, add_zero]
  obtain ⟨n_s, l_s, first, cr, tl, inf, hfat_tr, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR hj_rem hgood.can_trig.2
  have htrig_ok := hgood.trig_ok ⟨toLex (n_s, l_s), hfat_tr⟩
  have hnlost_trig : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l_s) := by
    rw [ht_s, hhand_trig, ← hnum_s]; unfold Draw.lost
    rw [hrel_trig, hlv_trig, hgood.out_trig, htrig_ok.1, hclean.slF]; simp
  obtain ⟨n', q', msg', -, he', hq', ht', -, hdest', hcont'⟩ :=
    arrives_of_not_lost hR.deliver hR.passes hget_s hnlost_trig
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock ((b + pl.k_trig) / (p.fecK : ℕ)))
        ((b + pl.k_trig) % (p.fecK : ℕ))).authorize
        (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock ((b + pl.k_trig) / (p.fecK : ℕ)))
          ((b + pl.k_trig) % (p.fecK : ℕ)) := by
    have hneeds := symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget_s)
    simp only [CodedSend.authorize, CodedSend.needs] at hneeds ⊢
    exact ite_eq_left_iff.2 fun h => absurd hneeds h
  obtain ⟨br, stp, hat', hbr'⟩ := handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he' hq'
  rw [hdest', hcont', hauth] at hat'
  have hbr_mem : (b + pl.k_trig) * cfg.capBlock ∈ br :=
    hbr' p.fecK cfg.capBlock (b + pl.k_trig) hcb_pos (by rw [hcont', hauth])
  set q_tr := handoverNumber f p la j (b + pl.k_trig) d
  have hsp1 := (hsh.split_mem m.sender j).1.le
  have hsp2 := (hsh.split_mem m.sender j).2.le
  have hrtt := (f.roundTrip_pos m.sender j).le
  have harr_eq : d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr
      = readyAtM f (b + pl.k_trig) d + d.split m.sender j * f.roundTrip m.sender j
        + d.txJitter m.sender (readyAtM f (b + pl.k_trig) d)
        + d.jitter m.sender j (readyAtM f (b + pl.k_trig) d)
        + d.pktJitter m.sender j q_tr := by
    unfold Draw.arrivesAtRx
    rw [hlv_trig, hrel_trig, hclean.scF, hclean.ccF, hclean.sjfF, hclean.cjfF]
    simp only [zero_mul, ite_self, add_zero, one_mul]; ring
  have hrch_eq : d.reaches f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr
      = readyAtM f (b + pl.k_trig) d + d.split m.sender j * f.roundTrip m.sender j
        + d.txJitter m.sender (readyAtM f (b + pl.k_trig) d)
        + d.jitter m.sender j (readyAtM f (b + pl.k_trig) d)
        + d.pktJitter m.sender j q_tr
        + d.rxJitter j (d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr) :=
    congrArg (· + d.rxJitter j _) harr_eq
  have hrch_ge : readyAtM f b d ≤ d.reaches f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr := by
    rw [hrch_eq]
    nlinarith [hgf.t0_le_trig, hclean.tx0_nn (readyAtM f (b + pl.k_trig) d),
      hclean.ownF_nn (readyAtM f (b + pl.k_trig) d), hclean.pktF_nn q_tr,
      hclean.rxj_nn (d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr)]
  have hrch_le : d.reaches f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr
      ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit := by
    have hj := htrig_ok.2
    rw [hrch_eq]
    nlinarith
  have hrch_le_dead : d.reaches f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr
      ≤ d.captureAt f (b * m.devBlockSize none) + L := by
    have h0 := hgf.u_le_hi ⟨0, pl.hNt⟩
    simp only [Nat.cast_zero] at h0
    have hr2 := (f.roundTrip_pos j m.sender).le
    linarith [hgf.u0_gt, hgf.hi_le_dead, pl.hB_rev, pl.hB_retx]
  have hhpj_r : GenerativeWorld.backlog (d.hostPaused j)
      (d.reaches f m.sender j (readyAtM f (b + pl.k_trig) d) q_tr) = 0 :=
    backlog_zero_on_Icc (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
      hrch_ge hrch_le_dead hgood.hpj_zero.1 hgood.hpj_zero.2
  have hobs_le : (adaptiveCodedSolution cfg p).eventTime w la n'
      ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit := by
    rw [ht', ht_s, hhand_trig, ← hnum_s]
    unfold Draw.observed; rw [hhpj_r, add_zero]; exact hrch_le
  exact ⟨n', msg'.origin, b + pl.k_trig, first, cr, tl, true, inf, _, br, stp, hat', hbr_mem,
    hobs_le⟩

/-- Geometry helper for `wired_old_block_not_missing`: release time of an old block `s` lies in
`[t₀ - gHiOld, t₀ - gLoOld]`. -/
private theorem wired_old_block_times {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (pl : WiredArqPlan m f p j L) (hgood : WiredArqGood pl w la b d) {s : ℕ}
    (hMabs : pl.M_abs < b) (hs_ge_lo : b - (p.cacheCap - 1) ≤ s) (hs_small : s < b - pl.M_abs) :
    d.released m.sender j (w.source.handed s) ≤ pl.oldCut b d
      ∧ pl.oldCut b d ≤ readyAtM f b d - pl.gLoOld
      ∧ readyAtM f b d - pl.gHiOld ≤ d.released m.sender j (w.source.handed s) := by
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨hhp_old, hlp_old, -, hold_blk⟩ := hgood.old_ok hMabs
  obtain ⟨hcan_s, -⟩ := hold_blk s (Finset.mem_Ico.2 ⟨hs_ge_lo, hs_small⟩)
  have hready_s_le : readyAtM f s d ≤ pl.oldCut b d := by
    have h1 := hcan_s.1
    have hle_i : (s + 1) * m.devBlockSize none - 1 ≤ (b - pl.M_abs) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).1
    have hpos : 0 ≤ Real.exp (-m.clockTolerance)
        * ((((b - pl.M_abs) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right
        (Nat.cast_le.2 hle_i) m.rate_pos.le))
    unfold WiredArqPlan.oldCut; rw [Draw.captureAtM_eq hd]; unfold Draw.captureAt at h1 ⊢; linarith
  have hhand_s : w.source.handed s = d.leaves m.sender (readyAtM f s d) := by
    rw [hR.handed s]
    change readyAtM f s d + GenerativeWorld.backlogM (d.hostPaused m.sender) (readyAtM f s d)
      = d.leaves m.sender (readyAtM f s d)
    unfold Draw.leaves
    rw [GenerativeWorld.backlogM_eq (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) (GenerativeWorld.isBacklog_backlog
        (hd.hostPaused_tame m.sender) (hsh.hostPaused_monotone m.sender) _)]
  have hrel_s_le_cut : d.released m.sender j (w.source.handed s) ≤ pl.oldCut b d := by
    have hlv_cut : d.leaves m.sender (pl.oldCut b d) = pl.oldCut b d := by
      unfold Draw.leaves; rw [hhp_old, add_zero]
    have hrel_cut : d.released m.sender j (pl.oldCut b d) = pl.oldCut b d := by
      unfold Draw.released; rw [hlv_cut, hlp_old, add_zero]
    rw [hhand_s]
    exact (released_mono hsh m.sender j
      ((leaves_mono hsh m.sender hready_s_le).trans_eq hlv_cut)).trans_eq hrel_cut
  have hcut_le_t0_lo : pl.oldCut b d ≤ readyAtM f b d - pl.gLoOld := by
    have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hbs := m.devBlockSize_pos none
    have hle_i : (b - pl.M_abs) * m.devBlockSize none - 1 ≤ (b + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).1
    have hsub : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - (((b - pl.M_abs) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        = (((pl.M_abs + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
      have hp1 : 1 ≤ (b - pl.M_abs) * m.devBlockSize none := Nat.mul_pos (by omega) hbs
      have hadd : b + 1 = (b - pl.M_abs) + (pl.M_abs + 1) := by omega
      have hmul : (b + 1) * m.devBlockSize none
          = (b - pl.M_abs) * m.devBlockSize none + (pl.M_abs + 1) * m.devBlockSize none := by
        rw [hadd, Nat.add_mul]
      omega
    rw [hsub] at hdev; unfold WiredArqPlan.oldCut WiredArqPlan.gLoOld
    rw [Draw.captureAtM_eq hd]; unfold Draw.captureAt at h1 ⊢; linarith
  have hrel_s_ge_hi : readyAtM f b d - pl.gHiOld ≤ d.released m.sender j (w.source.handed s) := by
    have h1 : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d := by
      have := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have h2 : readyAtM f s d ≤ d.released m.sender j (w.source.handed s) := by
      rw [hhand_s]
      have hlv_le : ∀ t, t ≤ d.leaves m.sender t := fun t => by
        unfold Draw.leaves
        rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
        linarith [backlogM_nonneg (hsh.hostPaused_right m.sender) t]
      have hrel_le : ∀ t, t ≤ d.released m.sender j t := fun t => by
        unfold Draw.released
        rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
          (hsh.linkPaused_right m.sender j)]
        linarith [hlv_le t, backlogM_nonneg (hsh.linkPaused_right m.sender j) (d.leaves m.sender t)]
      exact (hlv_le _).trans (hrel_le _)
    have h3 := hgood.can_b.1
    have hbs := m.devBlockSize_pos none
    have hle_i : (s + 1) * m.devBlockSize none - 1 ≤ (b + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
    have hgap_le : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        ≤ (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hp1 : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hbs
      have hsub_nat : (b + 1) * m.devBlockSize none - (s + 1) * m.devBlockSize none
          = (b - s) * m.devBlockSize none := by rw [← Nat.sub_mul]; congr 1; omega
      have hmul_le := Nat.mul_le_mul_right (m.devBlockSize none) (show b - s ≤ p.cacheCap - 1 by
        omega)
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap_le (Real.exp_pos m.clockTolerance).le
    unfold WiredArqPlan.gHiOld; unfold Draw.captureAt at h1 h3; linarith
  exact ⟨hrel_s_le_cut, hcut_le_t0_lo, hrel_s_ge_hi⟩

/-- Helper B0: any old block `s ∈ [b - (cacheCap - 1), b - M_abs)` is delivered by `readyAtM f b d`
and therefore cannot be in `missing` at any receiver step `n_fb` at or after `u₀`. -/
private theorem wired_old_block_not_missing [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {r : Fin R} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (hr : m.host r ≠ m.sender)
    (hbatch_pos : 0 < p.arqBatchCap) (hclean : WiredPairClean f (m.host r) d)
    (pl : WiredArqPlan m f p (m.host r) L) (hgood : WiredArqGood pl w la b d)
    (hgf : WiredGridFacts pl w b d) {n_fb : ℕ}
    (hge_u0 : pl.gridTime b 0 d
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
    {s : ℕ} (hMabs : pl.M_abs < b) (hs_ge_lo : b - (p.cacheCap - 1) ≤ s)
    (hs_small : s < b - pl.M_abs) :
    s ∉ (hostAt (ToldConfig.ofTold m) p w la n_fb (m.host r)).missing := by
  let cfg := ToldConfig.ofTold m
  let j := m.host r
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  obtain ⟨-, -, hout_old, hold_blk⟩ := hgood.old_ok hMabs
  obtain ⟨hcan_s, hold_s⟩ := hold_blk s (Finset.mem_Ico.2 ⟨hs_ge_lo, hs_small⟩)
  obtain ⟨hrel_s_le_cut, hcut_le_t0_lo, hrel_s_ge_hi⟩ :=
    wired_old_block_times hR pl hgood hMabs hs_ge_lo hs_small
  have hout_s0 : GenerativeWorld.backlog (d.outage m.sender j)
      (d.released m.sender j (w.source.handed s)) = 0 :=
    hout_old _ ⟨hrel_s_ge_hi, hrel_s_le_cut.trans hcut_le_t0_lo⟩
  obtain ⟨n_s, l_s, first_s, cr_s, tgt_s, inf_s, hfat_s, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR (host_mem_remotes hr) hcan_s.2
  obtain ⟨hdrop_s, hjit_s⟩ := hold_s ⟨toLex (n_s, l_s), hfat_s⟩
  have hnlost_s : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l_s) := by
    rw [ht_s, ← hnum_s]; unfold Draw.lost; rw [hout_s0, hdrop_s, hclean.slF]; simp
  obtain ⟨n_as, q_as, msg_as, -, he_as, hq_as, ht_as, -, hdest_as, hcont_as⟩ :=
    arrives_of_not_lost hR.deliver hR.passes hget_s hnlost_s
  have hauth_s : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ)))
        (s % (p.fecK : ℕ))).authorize
        (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))) (s % (p.fecK : ℕ)) := by
    have hneeds := symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget_s)
    simp only [CodedSend.authorize, CodedSend.needs] at hneeds ⊢
    exact ite_eq_left_iff.2 fun h => absurd hneeds h
  obtain ⟨br_s, stp_s, hat_s, hbr_s⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_as hq_as
  rw [hdest_as, hcont_as, hauth_s] at hat_s
  have hs_in_br : s * cfg.capBlock ∈ br_s :=
    hbr_s p.fecK cfg.capBlock s hcb_pos (by rw [hcont_as, hauth_s])
  have hobs_s_le_t0 : (adaptiveCodedSolution cfg p).eventTime w la n_as ≤ readyAtM f b d := by
    rw [ht_as, ht_s, ← hnum_s]
    have harr_s : d.arrivesAtRx f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
        = d.released m.sender j (w.source.handed s)
          + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender (d.leaves m.sender (w.source.handed s))
          + d.jitter m.sender j (d.released m.sender j (w.source.handed s))
          + d.pktJitter m.sender j (handoverNumber f p la j s d) := by
      unfold Draw.arrivesAtRx
      rw [hclean.scF, hclean.ccF, hclean.sjfF, hclean.cjfF]
      simp only [zero_mul, ite_self, add_zero, one_mul]; ring
    have hrch_eq : d.reaches f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
        = d.released m.sender j (w.source.handed s)
          + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender (d.leaves m.sender (w.source.handed s))
          + d.jitter m.sender j (d.released m.sender j (w.source.handed s))
          + d.pktJitter m.sender j (handoverNumber f p la j s d)
          + d.rxJitter j (d.arrivesAtRx f m.sender j (w.source.handed s)
              (handoverNumber f p la j s d)) :=
      congrArg (· + d.rxJitter j _) harr_s
    have hrch_s_le : d.reaches f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
        ≤ readyAtM f b d := by
      rw [hrch_eq]
      have hsp := (hsh.split_mem m.sender j).2.le
      have hrtt := (f.roundTrip_pos m.sender j).le
      have hMabs_eq : pl.M_abs + 1 = pl.N_t * p.arqBatchCap := by
        unfold WiredArqPlan.M_abs; have := Nat.mul_pos pl.hNt hbatch_pos; omega
      have hfit' : f.roundTrip m.sender j + pl.B_old_jit ≤ pl.gLoOld := by
        unfold WiredArqPlan.gLoOld; rw [hMabs_eq]; exact pl.hOld_fit
      nlinarith only [hsp, hrtt, hfit', hrel_s_le_cut, hcut_le_t0_lo, hjit_s]
    unfold Draw.observed
    exact (add_backlog_mono (hsh.hostPaused_monotone j) hrch_s_le).trans (by
      dsimp only; rw [hgood.hpj_zero.1, add_zero])
  have hn_as_lt : n_as < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith only [this, hobs_s_le_t0, hgf.t0_le_trig, hgf.u0_gt, pl.hB_trig, hge_u0, hr1]
  exact (receiver_not_missing_of_brought cfg p w la hr hcb_pos hat_s hs_in_br n_fb hn_as_lt).2

/-- Helper B: at any receiver step `n_fb` in `[u₀, t_retx_hi]`, if `b` is not held at `tDead` then
`b ∈ missing` and no old block `s < b - M_abs` belongs to `missing`. -/
private theorem wired_miss_at_ge_u0 [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {r : Fin R} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (hr : m.host r ≠ m.sender)
    (hbatch_pos : 0 < p.arqBatchCap) (hclean : WiredPairClean f (m.host r) d)
    (pl : WiredArqPlan m f p (m.host r) L) (hgood : WiredArqGood pl w la b d)
    (hgf : WiredGridFacts pl w b d)
    {n_trig : ℕ} {orig_t : H} {seq_t first_t : ℕ} {cr_t tl_t : ℝ} {fr_t : Bool}
    {inf_t : SyncInfo R ℝ} {cs_t : CodedSend} {br_t : Finset ℕ} {stp_t : ℝ}
    (hat_trig : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_trig (m.host r)
      (.received orig_t (.audio seq_t first_t cr_t tl_t fr_t inf_t, cs_t) br_t stp_t))
    (hbr_trig : (b + pl.k_trig) * (ToldConfig.ofTold m).capBlock ∈ br_t)
    (ht_trig_arr : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_trig
      ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender (m.host r) + pl.B_trig_jit)
    (hnot_held : ¬ (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
        ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la (m.host r)
          (d.captureAt f (b * m.devBlockSize none) + L))
    {n_fb : ℕ}
    (hge_u0 : pl.gridTime b 0 d
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
    (hle_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      ≤ readyAtM f b d + pl.t_retx_hi_off) :
    b ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb (m.host r)).missing
    ∧ ∀ s ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb (m.host r)).missing,
        s < b → b - pl.M_abs ≤ s := by
  let cfg := ToldConfig.ofTold m
  let j := m.host r
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hn_trig_lt : n_trig < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith [ht_trig_arr, hgf.u0_gt]
  obtain ⟨M, hM, hMb⟩ :=
    (receiver_not_missing_of_brought cfg p w la hr hcb_pos hat_trig hbr_trig n_fb hn_trig_lt).1
  have hM_lt : M < b + (p.cacheCap - 1) := by
    by_contra hMge; push Not at hMge
    obtain ⟨n_sM, n_aM, -, -, h1M, h2M, hhand_M, -, -, -⟩ :=
      rxMax_imp_delivered_from_sender_ge cfg p w la hR.sender hR.passes hr n_fb M hM
    have hM_time : w.source.handed M ≤ readyAtM f b d + pl.t_retx_hi_off :=
      hhand_M.trans ((CodedSolution.eventTime_mono _ w la (h1M.trans h2M).le).trans hle_hi)
    have hcap_M : d.captureAt f ((M + 1) * m.devBlockSize none - 1) ≤ w.source.handed M := by
      have h0 := captureAt_add_le_readyAtM hd hsh (b := M) le_rfl
      rw [sub_self, mul_zero, add_zero] at h0
      rw [hR.handed M]; exact h0.trans (readyAtM_le hsh M)
    have hbs := m.devBlockSize_pos none
    have hidx_le : b * m.devBlockSize none + (p.cacheCap - 1) * m.devBlockSize none
        ≤ (M + 1) * m.devBlockSize none - 1 := by
      have h2 := Nat.mul_le_mul_right (m.devBlockSize none) hMge
      have h3 : (M + 1) * m.devBlockSize none = M * m.devBlockSize none + m.devBlockSize none := by
        ring
      rw [Nat.add_mul] at h2; omega
    have hidx_le0 : b * m.devBlockSize none ≤ (M + 1) * m.devBlockSize none - 1 := by omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx_le0) m.rate_pos.le)).1
    have hgap_ge : (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        ≤ (((M + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hidx_le0]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) m.rate_pos.le
    have hsc := mul_le_mul_of_nonneg_left hgap_ge (Real.exp_pos (-m.clockTolerance)).le
    unfold Draw.captureAt at hcap_M
    have hcap_g := hgf.cap_gap_b; unfold Draw.captureAt at hcap_g
    linarith [pl.hcache_blocks]
  have hnot_held_fb : ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := fun hsub => by
    have hle_d : (adaptiveCodedSolution cfg p).eventTime w la n_fb
        ≤ d.captureAt f (b * m.devBlockSize none) + L := by
      have hr1 := (f.roundTrip_pos m.sender j).le
      linarith [hle_hi, hgf.hi_le_dead, pl.hB_retx]
    have hsub1 : Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_fb + 1)).held j :=
      hsub.trans (codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (Nat.le_succ n_fb))
    exact hnot_held (subset_heldAt hle_d hsub1)
  have hb_miss : b ∈ (hostAt cfg p w la n_fb j).missing :=
    mem_missing_of_not_held cfg p w la n_fb hr (Nat.sub_le _ _)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) hM (by omega) hM_lt hnot_held_fb
  refine ⟨hb_miss, fun s hs_miss hs_lt => ?_⟩
  by_cases hMabs : pl.M_abs < b
  · by_contra hs_small; push Not at hs_small
    have hmw : MissingWithin (p.cacheCap - 1) (hostAt cfg p w la n_fb j) :=
      (receiver_records_inv (cfg := cfg) (p := p) (w := w) (la := la) hR.sender hr n_fb).1
    have hs_ge_lo : b - (p.cacheCap - 1) ≤ s := by
      obtain ⟨M', hM', -, hM'lt⟩ := hmw.2 s hs_miss
      rw [hM] at hM'; injection hM' with hMeq; subst hMeq; omega
    exact wired_old_block_not_missing hR hr hbatch_pos hclean pl hgood hgf hge_u0 hMabs
      hs_ge_lo hs_small hs_miss
  · omega

/-- Helper C: if `b` is not held at `tDead`, every clean tick `k : Fin pl.N_t` fires at `j` and
delivers its `.feedback` to `m.sender` inside `[u_k + split*rtt, u_k + split*rtt + B_rev_jit]`. -/
private theorem wired_clean_ticks_arrive [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    (hfb_room : ⌊(ToldConfig.ofTold m).rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs)
    (hclean : WiredPairClean f j d) (pl : WiredArqPlan m f p j L)
    (hgood : WiredArqGood pl w la b d) (hgf : WiredGridFacts pl w b d)
    {n_trig : ℕ} {obs_trig : Observation H R (Msg H R ℝ × CodedSend)}
    (hat_trig : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_trig j obs_trig)
    (ht_trig_arr : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_trig
      ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit)
    (hmiss_u0 : ∀ n_fb, pl.gridTime b 0 d
        ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb →
      (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
        ≤ readyAtM f b d + pl.t_retx_hi_off →
      b ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (k : Fin pl.N_t) :
    let cfg := ToldConfig.ofTold m
    ∃ m_k,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la m_k cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp))
      ∧ pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
          ≤ (adaptiveCodedSolution cfg p).eventTime w la m_k
      ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k
          ≤ pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
            + pl.B_rev_jit := by
  intro cfg
  have hsh := hR.shaped
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hR.regular.reading_timeOf h c'⟩
  have hgt_trig : (adaptiveCodedSolution cfg p).eventTime w la n_trig
      < d.timeOf f j (((pl.z0 b d + (k.val : ℤ) : ℤ) : ℝ) * p.tick) := by
    rw [← hgf.grid_eq (k.val : ℤ)]
    have hstep := (hgf.grid_step 0 (k.val : ℤ) (Int.natCast_nonneg _)).1
    have hnn : 0 ≤ (((k.val : ℤ) - 0 : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick) :=
      mul_nonneg (by simp) (mul_nonneg (Real.exp_pos _).le htick.le)
    linarith [ht_trig_arr, hgf.u0_gt]
  have hread_gt : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_trig)
      < ((pl.z0 b d + (k.val : ℤ) : ℤ) : ℝ) * p.tick := by
    have h1 := (w.clock j).strictMono hgt_trig
    conv_rhs at h1 => rw [hR.clock, hR.regular.reading_timeOf]
    exact h1
  obtain ⟨n_fb, hat_fb, hread_fb⟩ :=
    timer_on_grid cfg p htick w la (hsurj j) hR.passes hat_trig (z := pl.z0 b d + (k.val : ℤ))
      hread_gt
  have ht_fb_grid : (adaptiveCodedSolution cfg p).eventTime w la n_fb
      = pl.gridTime b (k.val : ℤ) d := by
    refine (w.clock j).strictMono.injective ?_
    rw [hread_fb, hgf.grid_read]
  have huk_ge_u0 : pl.gridTime b 0 d ≤ pl.gridTime b (k.val : ℤ) d := by
    have hstep := (hgf.grid_step 0 (k.val : ℤ) (Int.natCast_nonneg _)).1
    have hnn : 0 ≤ (((k.val : ℤ) - 0 : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick) :=
      mul_nonneg (by simp) (mul_nonneg (Real.exp_pos _).le htick.le)
    linarith
  have huk_le_hi : pl.gridTime b (k.val : ℤ) d ≤ readyAtM f b d + pl.t_retx_hi_off := by
    have h1 := hgf.u_le_hi k; have hr2 := (f.roundTrip_pos j m.sender).le; linarith [pl.hB_rev]
  have hb_miss_fb := hmiss_u0 n_fb (ht_fb_grid ▸ huk_ge_u0) (ht_fb_grid ▸ huk_le_hi)
  have hroom_fb := always_hasRoom_timerFeedback hsurj htick hj hfb_room hat_fb
  obtain ⟨ep_f, stats_f, hmem_fb⟩ := timer_feedback_sent hj hb_miss_fb hroom_fb
  obtain ⟨l_fb, hl_fb⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat_fb hmem_fb)
  obtain ⟨hfat_fb, hnum_fb⟩ := gridFbRule_firstAt hR htick hj
    ((pl.measurable_z0 b).add_const (k.val : ℤ))
    (fun c' d' => by simp [pl.z0_maskDraw]) hl_fb hread_fb
  have hrev_k := hgood.rev_ok k ⟨toLex (n_fb, l_fb), hfat_fb⟩
  set uk := pl.gridTime b (k.val : ℤ) d
  have huk_ge_t0 : readyAtM f b d ≤ uk := by
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith [hgf.t0_le_trig, hgf.u0_gt, pl.hB_trig, huk_ge_u0]
  have huk_le_dead : uk ≤ d.captureAt f (b * m.devBlockSize none) + L := by
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith [huk_le_hi, hgf.hi_le_dead, pl.hB_retx]
  have hlv_rev : d.leaves j uk = uk := by
    unfold Draw.leaves
    rw [backlog_zero_on_Icc (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
      huk_ge_t0 huk_le_dead hgood.hpj_zero.1 hgood.hpj_zero.2, add_zero]
  have hrel_rev : d.released j m.sender uk = uk := by
    unfold Draw.released; rw [hlv_rev, (hgood.rev_lp_out k).1, add_zero]
  have hnlost_fb : ¬ d.lost f j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
      (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb) := by
    rw [ht_fb_grid, ← hnum_fb]; unfold Draw.lost
    rw [hrel_rev, hlv_rev, (hgood.rev_lp_out k).2, hrev_k.1, hclean.slR]; simp
  obtain ⟨m_k, q_k, msg_k, -, he_k, hq_k, ht_k, horig_k, hdest_k, hcont_k⟩ :=
    arrives_of_not_lost hR.deliver hR.passes hl_fb hnlost_fb
  obtain ⟨br_k, stp_k, hat_k, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_k hq_k
  rw [hdest_k, horig_k, hcont_k] at hat_k
  have hsp1 := (hsh.split_mem j m.sender).1.le
  have hsp2 := (hsh.split_mem j m.sender).2.le
  have hrtt_r := (f.roundTrip_pos j m.sender).le
  set q_fb := (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))).number
    (adaptiveCodedSolution cfg p) m f la d
  have harr_rev : d.arrivesAtRx f j m.sender uk q_fb
      = uk + d.split j m.sender * f.roundTrip j m.sender
        + d.txJitter j uk + d.jitter j m.sender uk + d.pktJitter j m.sender q_fb := by
    unfold Draw.arrivesAtRx
    rw [hlv_rev, hrel_rev, hclean.scR, hclean.ccR, hclean.sjfR, hclean.cjfR]
    simp only [zero_mul, ite_self, add_zero, one_mul]; ring
  have hrch_eq : d.reaches f j m.sender uk q_fb
      = uk + d.split j m.sender * f.roundTrip j m.sender
        + d.txJitter j uk + d.jitter j m.sender uk + d.pktJitter j m.sender q_fb
        + d.rxJitter m.sender (d.arrivesAtRx f j m.sender uk q_fb) :=
    congrArg (· + d.rxJitter m.sender _) harr_rev
  have hrch_ge : uk + d.split j m.sender * f.roundTrip j m.sender
      ≤ d.reaches f j m.sender uk q_fb := by
    rw [hrch_eq]
    nlinarith [hclean.txj_nn uk, hclean.ownR_nn uk, hclean.pktR_nn q_fb,
      hclean.rx0_nn (d.arrivesAtRx f j m.sender uk q_fb)]
  have hrch_le : d.reaches f j m.sender uk q_fb
      ≤ uk + d.split j m.sender * f.roundTrip j m.sender + pl.B_rev_jit := by
    have hj := hrev_k.2
    rw [hrch_eq]; linarith
  have hrch_le_hi : d.reaches f j m.sender uk q_fb ≤ readyAtM f b d + pl.t_retx_hi_off := by
    have := hgf.u_le_hi k; nlinarith
  have hhp0_r : GenerativeWorld.backlog (d.hostPaused m.sender)
      (d.reaches f j m.sender uk q_fb) = 0 :=
    backlog_zero_on_Icc (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
      (by nlinarith) hrch_le_hi hgood.hp0_zero.1 hgood.hp0_zero.2
  have hobs_eq : (adaptiveCodedSolution cfg p).eventTime w la m_k
      = d.reaches f j m.sender uk q_fb := by
    dsimp only at ht_k
    rw [ht_k]
    change d.observed f j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
        (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
      = d.reaches f j m.sender uk q_fb
    rw [ht_fb_grid, ← hnum_fb]; unfold Draw.observed; rw [hhp0_r, add_zero]
  exact ⟨m_k, ⟨ep_f, (hostAt cfg p w la n_fb j).missing, stats_f, _, br_k, stp_k, hat_k⟩,
    hobs_eq ▸ hrch_ge, hobs_eq ▸ hrch_le⟩

/-- Helper D: any receiver timer `n_fb` whose `.feedback` arrives at `n ≤ m_step k` within
`3 * p.tick / 4` of `m_step k` on the sender's clock satisfies `u_k ≤ eventTime n_fb`. -/
private theorem wired_fb_timer_ge_uk [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    (hclean : WiredPairClean f j d) (pl : WiredArqPlan m f p j L)
    (hgood : WiredArqGood pl w la b d) (hgf : WiredGridFacts pl w b d)
    {m_step : Fin pl.N_t → ℕ}
    (hm_lo : ∀ k : Fin pl.N_t,
      pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
        ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k))
    (k : Fin pl.N_t) {n n_fb l_fb ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    (hn_le : n ≤ m_step k)
    (hat_fb : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j .timer)
    (hget_fb : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j)[l_fb]?
      = some (m.sender, Msg.feedback ep miss stats, .raw ∅))
    (hdel_fb : w.network.deliver j m.sender
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la j m.sender n_fb l_fb)
      = some ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
    (hwin_n : (w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k)) - 3 * p.tick / 4
      < (w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)) :
    pl.gridTime b (k.val : ℤ) d
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb := by
  let cfg := ToldConfig.ofTold m
  have hsh := hR.shaped
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hR.regular.reading_timeOf h c'⟩
  obtain ⟨z, hz_read⟩ := timer_reading_grid hsurj htick hat_fb
  have hfb_time : (adaptiveCodedSolution cfg p).eventTime w la n_fb
      = pl.gridTime b (z - pl.z0 b d) d := by
    refine (w.clock j).strictMono.injective ?_
    rw [hz_read, hgf.grid_read]; congr 1; push_cast; ring
  have hdel_obs : (adaptiveCodedSolution cfg p).eventTime w la n
      = d.observed f j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
          (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb) := by
    rw [hR.deliver] at hdel_fb; unfold Draw.delivery at hdel_fb
    split_ifs at hdel_fb with hlost
    exact (Option.some.inj hdel_fb).symm
  have hdt_n : (adaptiveCodedSolution cfg p).eventTime w la (m_step k)
      - (adaptiveCodedSolution cfg p).eventTime w la n
      < Real.exp m.clockTolerance * (3 * p.tick / 4) := by
    have hc1 := (hgf.clk m.sender
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn_le)).1
    have hsc := mul_lt_mul_of_pos_left (show (w.clock m.sender).read
          ((adaptiveCodedSolution cfg p).eventTime w la (m_step k))
        - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        < 3 * p.tick / 4 by linarith) (Real.exp_pos m.clockTolerance)
    have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsc2 := mul_le_mul_of_nonneg_left hc1 (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, hexp, one_mul] at hsc2; linarith
  have hz_ge : pl.z0 b d + (k.val : ℤ) ≤ z := by
    by_contra hlt_z; push Not at hlt_z
    by_cases hlt_z0 : z < pl.z0 b d
    · set m' : ℕ := (pl.z0 b d - z - 1).toNat
      have hm'_eq : z = pl.z0 b d - ((m' + 1 : ℕ) : ℤ) := by omega
      have hread_m' : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
          = ((pl.z0 b d - ((m' + 1 : ℕ) : ℤ) : ℤ) : ℝ) * p.tick := by rw [hz_read, hm'_eq]
      obtain ⟨hfat_m', hnum_m'⟩ := gridFbRule_firstAt hR htick hj
        ((pl.measurable_z0 b).sub_const ((m' + 1 : ℕ) : ℤ))
        (fun c' d' => by simp [pl.z0_maskDraw]) hget_fb hread_m'
      have hfb_um : (adaptiveCodedSolution cfg p).eventTime w la n_fb
          = pl.gridTime b (-((m' + 1 : ℕ) : ℤ)) d := by rw [hfb_time]; congr 1; omega
      have hprev := hgood.prev_rev_ok m' ⟨toLex (n_fb, l_fb), hfat_m'⟩
      rw [hfb_um, ← hnum_m'] at hdel_obs
      have hstep := (hgf.grid_step (-((m' + 1 : ℕ) : ℤ)) (k.val : ℤ) (by omega)).1
      have hdiff_ge : ((m' + 1 : ℕ) : ℝ)
          ≤ (((k.val : ℤ) - (-((m' + 1 : ℕ) : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast (show ((m' + 1 : ℕ) : ℤ) ≤ (k.val : ℤ) - (-((m' + 1 : ℕ) : ℤ)) by omega)
      have htk_pos : 0 ≤ Real.exp (-m.clockTolerance) * p.tick :=
        mul_nonneg (Real.exp_pos _).le htick.le
      unfold WiredArqPlan.prevRevSlack at hprev
      nlinarith [hm_lo k, hdel_obs, hdt_n, hstep, hprev]
    · set r' : ℕ := (z - pl.z0 b d).toNat
      have hr'_lt : r' < pl.N_t := by omega
      have hr'_eq : z = pl.z0 b d + (r' : ℤ) := by omega
      let k' : Fin pl.N_t := ⟨r', hr'_lt⟩
      have hread_k' : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
          = ((pl.z0 b d + (k'.val : ℤ) : ℤ) : ℝ) * p.tick := by rw [hz_read, hr'_eq]
      obtain ⟨hfat_k', hnum_k'⟩ := gridFbRule_firstAt hR htick hj
        ((pl.measurable_z0 b).add_const (k'.val : ℤ))
        (fun c' d' => by simp [pl.z0_maskDraw]) hget_fb hread_k'
      have hrev_k' := hgood.rev_ok k' ⟨toLex (n_fb, l_fb), hfat_k'⟩
      have hfb_uk' : (adaptiveCodedSolution cfg p).eventTime w la n_fb
          = pl.gridTime b (k'.val : ℤ) d := by
        rw [hfb_time]; congr 1; dsimp only [k']; omega
      set uk' := pl.gridTime b (k'.val : ℤ) d
      have huk'_ge_u0 : pl.gridTime b 0 d ≤ uk' := by
        have hstep := (hgf.grid_step 0 (k'.val : ℤ) (Int.natCast_nonneg _)).1
        have hnn : 0 ≤ (((k'.val : ℤ) - 0 : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick) :=
          mul_nonneg (by simp) (mul_nonneg (Real.exp_pos _).le htick.le)
        linarith
      have huk'_ge_t0 : readyAtM f b d ≤ uk' := by
        have hr1 := (f.roundTrip_pos m.sender j).le
        linarith [hgf.t0_le_trig, hgf.u0_gt, pl.hB_trig, huk'_ge_u0]
      have huk'_le_hi : uk' ≤ readyAtM f b d + pl.t_retx_hi_off := by
        have := hgf.u_le_hi k'; have hr2 := (f.roundTrip_pos j m.sender).le; linarith [pl.hB_rev]
      have huk'_le_dead : uk' ≤ d.captureAt f (b * m.devBlockSize none) + L := by
        have hr1 := (f.roundTrip_pos m.sender j).le
        linarith [huk'_le_hi, hgf.hi_le_dead, pl.hB_retx]
      have hlv_r : d.leaves j uk' = uk' := by
        unfold Draw.leaves
        rw [backlog_zero_on_Icc (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
          huk'_ge_t0 huk'_le_dead hgood.hpj_zero.1 hgood.hpj_zero.2, add_zero]
      have hrel_r : d.released j m.sender uk' = uk' := by
        unfold Draw.released; rw [hlv_r, (hgood.rev_lp_out k').1, add_zero]
      set q_k' := (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k'.val : ℤ))).number
        (adaptiveCodedSolution cfg p) m f la d
      have hsp1 := (hsh.split_mem j m.sender).1.le
      have hsp2 := (hsh.split_mem j m.sender).2.le
      have hrtt_r := (f.roundTrip_pos j m.sender).le
      have harr_k' : d.arrivesAtRx f j m.sender uk' q_k'
          = uk' + d.split j m.sender * f.roundTrip j m.sender
            + d.txJitter j uk' + d.jitter j m.sender uk' + d.pktJitter j m.sender q_k' := by
        unfold Draw.arrivesAtRx
        rw [hlv_r, hrel_r, hclean.scR, hclean.ccR, hclean.sjfR, hclean.cjfR]
        simp only [zero_mul, ite_self, add_zero, one_mul]; ring
      have hrch_eq : d.reaches f j m.sender uk' q_k'
          = uk' + d.split j m.sender * f.roundTrip j m.sender
            + d.txJitter j uk' + d.jitter j m.sender uk' + d.pktJitter j m.sender q_k'
            + d.rxJitter m.sender (d.arrivesAtRx f j m.sender uk' q_k') :=
        congrArg (· + d.rxJitter m.sender _) harr_k'
      have hrch_le : d.reaches f j m.sender uk' q_k'
          ≤ uk' + d.split j m.sender * f.roundTrip j m.sender + pl.B_rev_jit := by
        have hj := hrev_k'.2
        rw [hrch_eq]; linarith
      have hrch_ge_t0 : readyAtM f b d ≤ d.reaches f j m.sender uk' q_k' := by
        rw [hrch_eq]
        nlinarith [huk'_ge_t0, hclean.txj_nn uk', hclean.ownR_nn uk', hclean.pktR_nn q_k',
          hclean.rx0_nn (d.arrivesAtRx f j m.sender uk' q_k')]
      have hrch_le_hi : d.reaches f j m.sender uk' q_k' ≤ readyAtM f b d + pl.t_retx_hi_off := by
        have := hgf.u_le_hi k'; nlinarith
      have hhp0_r : GenerativeWorld.backlog (d.hostPaused m.sender)
          (d.reaches f j m.sender uk' q_k') = 0 :=
        backlog_zero_on_Icc (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
          hrch_ge_t0 hrch_le_hi hgood.hp0_zero.1 hgood.hp0_zero.2
      have hn_le_ub : (adaptiveCodedSolution cfg p).eventTime w la n
          ≤ uk' + d.split j m.sender * f.roundTrip j m.sender + pl.B_rev_jit := by
        rw [hdel_obs, hfb_uk', ← hnum_k']
        unfold Draw.observed; rw [hhp0_r, add_zero]; exact hrch_le
      have hlt_k' : (k'.val : ℤ) < (k.val : ℤ) := by dsimp only [k']; omega
      have hstep := (hgf.grid_step (k'.val : ℤ) (k.val : ℤ) hlt_k'.le).1
      have hdiff_ge1 : (1 : ℝ) ≤ (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ (k.val : ℤ) - (k'.val : ℤ) by omega)
      have htk_pos : 0 ≤ Real.exp (-m.clockTolerance) * p.tick :=
        mul_nonneg (Real.exp_pos _).le htick.le
      nlinarith [hm_lo k, hn_le_ub, hdt_n, hstep, pl.hsep_jit]
  rw [hfb_time]
  have hstep := (hgf.grid_step (k.val : ℤ) (z - pl.z0 b d) (by omega)).1
  have hnn : 0 ≤ (((z - pl.z0 b d - (k.val : ℤ) : ℤ) : ℝ))
      * (Real.exp (-m.clockTolerance) * p.tick) :=
    mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ z - pl.z0 b d - (k.val : ℤ) by omega))
      (mul_nonneg (Real.exp_pos _).le htick.le)
  linarith

/-- Helper E: block `b` is cached and non-stale at any sender feedback step `n` within `3*tick/4`
of `m_step k` and at or before `readyAtM f b d + pl.t_retx_hi_off`. -/
private theorem wired_cache_b_at [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htick : 0 < p.tick) (hj : j ≠ m.sender) (hcap_ge2 : 2 ≤ p.cacheCap)
    (hclean : WiredPairClean f j d) (pl : WiredArqPlan m f p j L)
    (hgood : WiredArqGood pl w la b d) (hgf : WiredGridFacts pl w b d)
    (hhand_b : w.source.handed b = readyAtM f b d)
    {m_step : Fin pl.N_t → ℕ}
    (hm_lo : ∀ k : Fin pl.N_t,
      pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
        ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k))
    {n : ℕ}
    (hn_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
      ≤ readyAtM f b d + pl.t_retx_hi_off)
    (hfb_n : ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender
        (.received j (.feedback ep miss stats, cs) br stp))
    (hwin : ∃ k : Fin pl.N_t, n ≤ m_step k ∧
      (w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k))
        - 3 * p.tick / 4
      < (w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)) :
    ∃ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache,
      e.1 = b
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - e.2.2.1 ≤ p.maxLat := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨ep, miss, stats, cs, br, stp, hat_n⟩ := hfb_n
  obtain ⟨k, hn_le, hwin_n⟩ := hwin
  obtain ⟨n_fb, hn_fb, l_fb, hat_fb, hget_fb, -, hdel_fb⟩ :=
    feedback_received_imp_timer_sent cfg p w la hj hat_n
  have hge_uk := wired_fb_timer_ge_uk hR htick hj hclean pl hgood hgf hm_lo k hn_le hat_fb
    hget_fb hdel_fb hwin_n
  have hn_gt_t0 : readyAtM f b d < (adaptiveCodedSolution cfg p).eventTime w la n := by
    have hstep := (hgf.grid_step 0 (k.val : ℤ) (Int.natCast_nonneg _)).1
    have hnn : 0 ≤ (((k.val : ℤ) - 0 : ℤ) : ℝ)
        * (Real.exp (-m.clockTolerance) * p.tick) :=
      mul_nonneg (by simp) (mul_nonneg (Real.exp_pos _).le htick.le)
    have hfb_le_n := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn_fb.le
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith [hgf.t0_le_trig, hgf.u0_gt, pl.hB_trig, hge_uk, hfb_le_n]
  have hb_lt_hn : b < ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
    obtain ⟨n_hb, hat_hb, ht_hb, hcc_hb⟩ := handover_step cfg p w la hR.sender hR.passes b
    have hlt_n : n_hb < n := by
      by_contra hge
      have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      linarith [ht_hb, hhand_b]
    have hhn_succ : ((adaptiveCodedSolution cfg p).states w la (n_hb + 1)).handedNext = b + 1 := by
      obtain ⟨h_s, obs_s, st', hv, -, -, -, -, hv', -, -, -, -, -, hnext, -⟩ :=
        coded_step (adaptiveCodedSolution cfg p) w la n_hb
      have hviews : ((adaptiveCodedSolution cfg p).states w la (n_hb + 1)).views
          = Function.update ((adaptiveCodedSolution cfg p).states w la n_hb).views h_s
            (((adaptiveCodedSolution cfg p).states w la n_hb).views h_s
              ++ [⟨(w.clock h_s).read ((adaptiveCodedSolution cfg p).eventTime w la n_hb),
                obs_s⟩]) := by rw [hv', handle_views_eq, hv]
      rcases hnext with ⟨c, -, hhn1, hhn0⟩ | ⟨-, hno_h⟩
      · rw [← (hostAt_sender cfg p w la hR.sender n_hb).1, hcc_hb] at hhn0; rw [hhn1, hhn0]
      · exfalso
        have hhs : h_s = cfg.sender := by
          by_contra hne
          have hlen := congrArg List.length hat_hb
          rw [hviews, Function.update_of_ne (Ne.symm hne), List.length_append,
            List.length_singleton] at hlen; omega
        subst hhs
        have hveq : ((adaptiveCodedSolution cfg p).states w la n_hb).views cfg.sender
              ++ [⟨(w.clock cfg.sender).read
                    ((adaptiveCodedSolution cfg p).eventTime w la n_hb), obs_s⟩]
            = ((adaptiveCodedSolution cfg p).states w la n_hb).views cfg.sender
              ++ [⟨(w.clock cfg.sender).read
                    ((adaptiveCodedSolution cfg p).eventTime w la n_hb),
                .handed ((w.source.brings b).map fun k => (k, w.target k))
                  (w.source.reported b)⟩] := by
          have h1 : ((adaptiveCodedSolution cfg p).states w la (n_hb + 1)).views cfg.sender = _ :=
            hat_hb
          rw [hviews, Function.update_self] at h1; exact h1
        exact hno_h _ _ (congrArg Event.observation
          (List.singleton_injective (List.append_cancel_left hveq)))
    have hmono := handedNext_mono (adaptiveCodedSolution cfg p) w la (Nat.succ_le_of_lt hlt_n)
    dsimp only at hmono; rw [Nat.succ_eq_add_one, hhn_succ] at hmono; omega
  have hhn_le : ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ b + p.cacheCap := by
    by_contra hgt; push Not at hgt
    have hlt_n1 : b + p.cacheCap - 1
        < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext := by
      have hmono := handedNext_mono (adaptiveCodedSolution cfg p) w la (Nat.le_succ n)
      dsimp only at hmono; rw [Nat.succ_eq_add_one] at hmono; omega
    have hhand_le := handed_le_eventTime hR.sender hR.passes hlt_n1
    have hcap_le : d.captureAt f ((b + p.cacheCap) * m.devBlockSize none - 1)
        ≤ w.source.handed (b + p.cacheCap - 1) := by
      have hsub1 : (b + p.cacheCap - 1) + 1 = b + p.cacheCap := by omega
      have h0 := captureAt_add_le_readyAtM hd hsh (b := b + p.cacheCap - 1) le_rfl
      rw [sub_self, mul_zero, add_zero, hsub1] at h0
      rw [hR.handed]; exact h0.trans (readyAtM_le hsh _)
    have hbs := m.devBlockSize_pos none
    have hidx_le : b * m.devBlockSize none + (p.cacheCap - 1) * m.devBlockSize none
        ≤ (b + p.cacheCap) * m.devBlockSize none - 1 := by
      have h1 : b + p.cacheCap = b + (p.cacheCap - 1) + 1 := by omega
      have h2 : (b + p.cacheCap) * m.devBlockSize none
          = b * m.devBlockSize none + (p.cacheCap - 1) * m.devBlockSize none
            + m.devBlockSize none := by rw [h1, Nat.add_mul, Nat.add_mul, one_mul]
      omega
    have hidx_le0 : b * m.devBlockSize none ≤ (b + p.cacheCap) * m.devBlockSize none - 1 := by omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx_le0) m.rate_pos.le)).1
    have hgap_ge : (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        ≤ (((b + p.cacheCap) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hidx_le0]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) m.rate_pos.le
    have hsc := mul_le_mul_of_nonneg_left hgap_ge (Real.exp_pos (-m.clockTolerance)).le
    unfold Draw.captureAt at hcap_le
    have hcap_g := hgf.cap_gap_b; unfold Draw.captureAt at hcap_g
    linarith [pl.hcache_blocks]
  have hkept_b : w.source.brings b ≠ [] := by
    obtain ⟨n_hb, hat_hb, -, -⟩ := handover_step cfg p w la hR.sender hR.passes b
    intro hnil; exact (hgood.can_b.2 n_hb hat_hb).1 (List.map_eq_nil_iff.2 hnil)
  obtain ⟨e, he_mem, he1⟩ := mem_sender_cache_of_handed cfg p w la hR.sender
    (by omega) hkept_b n hb_lt_hn hhn_le
  have herr := cache_capRead_of_captureOrigin hB p la hgood.orig_b n e he_mem he1
  rw [hB.toDevices.capture_first, devices_capture_eq_captureAt hB.toDevices hd] at herr
  have hdt_n : (adaptiveCodedSolution cfg p).eventTime w la n
      - d.captureAt f (b * m.devBlockSize none)
      ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate)
        + pl.τ + pl.t_retx_hi_off := by linarith [hgf.cap_gap_b, hn_hi]
  have hc2 := (hgf.clk m.sender
    (show d.captureAt f (b * m.devBlockSize none) ≤ (adaptiveCodedSolution cfg p).eventTime w la n
      by linarith [hgf.cap_b_le_t0, hn_gt_t0])).2
  have hsc := mul_le_mul_of_nonneg_left hdt_n (Real.exp_pos m.clockTolerance).le
  exact ⟨e, he_mem, he1, by linarith [(abs_le.1 herr).1, pl.hcache_lat]⟩

/-- Helper F: middle-block retransmission delivery before `n_fb₂` (used when `N_t ≥ 3`). -/
private theorem wired_mid_deliv_at [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {j : H} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    (hclean : WiredPairClean f j d) (pl : WiredArqPlan m f p j L)
    (hgood : WiredArqGood pl w la b d) (hgf : WiredGridFacts pl w b d)
    (hrel_Icc : ∀ t, readyAtM f b d ≤ t → t ≤ readyAtM f b d + pl.t_retx_hi_off →
      d.leaves m.sender t = t ∧ d.released m.sender j t = t)
    {m_step : Fin pl.N_t → ℕ}
    (hm_lo : ∀ k : Fin pl.N_t,
      pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
        ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k))
    (hm_ub : ∀ k : Fin pl.N_t,
      (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k)
        ≤ pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender + pl.B_rev_jit)
    (hm_hi : ∀ k : Fin pl.N_t,
      (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k)
        ≤ readyAtM f b d + pl.t_retx_hi_off)
    {k₁ k₂ : Fin pl.N_t} (hgap : k₁.val + 2 ≤ k₂.val) {n₁ : ℕ} (hn₁ : n₁ ≤ m_step k₁)
    {n₂ : ℕ} (hn₂ : n₂ ≤ m_step k₂)
    (hw₁ : (w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k₁))
      - 3 * p.tick / 4
      < (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n₁))
    (hw₂ : (w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la (m_step k₂))
      - 3 * p.tick / 4
      < (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n₂))
    {n_fb₂ l_fb₂ ep₂ : ℕ} {miss₂ : List ℕ} {stats₂ : List (Fin R × SpeakerStats)}
    (hat_fb₂ : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb₂ j .timer)
    (hget_fb₂ : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb₂ j)[l_fb₂]?
      = some (m.sender, Msg.feedback ep₂ miss₂ stats₂, .raw ∅))
    (hdel_fb₂ : w.network.deliver j m.sender
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb₂)
        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la j m.sender n_fb₂ l_fb₂)
      = some ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n₂))
    {s : ℕ} (hs_lt : s < b) (hs_ge : b - pl.M_abs ≤ s)
    (hfb₁ : ∃ ep₁ miss₁ stats₁ cs₁ br₁ stp₁,
      HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n₁ m.sender
        (.received j (.feedback ep₁ miss₁ stats₁, cs₁) br₁ stp₁))
    (hretx₁ : ∃ msg₁, msg₁.lane = .audioRetx ∧
      (j, msg₁, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n₁ m.sender) :
    ∃ n_a orig seq first cr tl fr inf cs br stp,
      n_a < n_fb₂
      ∧ HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_a j
          (.received orig (.audio seq first cr tl fr inf, cs) br stp)
      ∧ s * (ToldConfig.ofTold m).capBlock ∈ br := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have h3Nt : 3 ≤ pl.N_t := by omega
  obtain ⟨ep₁, miss₁, stats₁, cs₁, br₁, stp₁, hat₁⟩ := hfb₁
  obtain ⟨msg₁, hlane₁, hsend₁⟩ := hretx₁
  obtain ⟨n_fb₁, hn_fb₁, l_fb₁, hat_fb₁, hget_fb₁, -, hdel_fb₁⟩ :=
    feedback_received_imp_timer_sent cfg p w la hj hat₁
  have hge_uk1 := wired_fb_timer_ge_uk hR htick hj hclean pl hgood hgf hm_lo k₁ hn₁ hat_fb₁
    hget_fb₁ hdel_fb₁ hw₁
  have hge_uk2 := wired_fb_timer_ge_uk hR htick hj hclean pl hgood hgf hm_lo k₂ hn₂ hat_fb₂
    hget_fb₂ hdel_fb₂ hw₂
  have hu0_le_n1 : pl.gridTime b 0 d ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁ := by
    have hstep := (hgf.grid_step 0 (k₁.val : ℤ) (Int.natCast_nonneg _)).1
    have hnn : 0 ≤ (((k₁.val : ℤ) - 0 : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick) :=
      mul_nonneg (by simp) (mul_nonneg (Real.exp_pos _).le htick.le)
    have hfb_le_n1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn_fb₁.le
    linarith
  have hn1_le_hi : (adaptiveCodedSolution cfg p).eventTime w la n₁
      ≤ readyAtM f b d + pl.t_retx_hi_off :=
    (CodedSolution.eventTime_mono _ w la hn₁).trans (hm_hi k₁)
  let tStart_s : Draw H R → ℝ := fun d' => d'.readingAtM f m.sender (pl.gridTime b 0 d')
  let tStop_s : Draw H R → ℝ := fun d' =>
    d'.readingAtM f m.sender (readyAtM f b d' + pl.t_retx_hi_off) + 1
  have hm1 : Measurable tStart_s := measurable_readingAtM f m.sender (pl.measurable_gridTime b 0)
  have hm2 : Measurable tStop_s :=
    (measurable_readingAtM f m.sender ((measurable_readyAtM f b).add_const _)).add_const 1
  have hi1 : ∀ c' d', tStart_s (maskDraw c' d') = tStart_s d' := fun c' d' => by
    dsimp only [tStart_s]
    rw [← keepDraw_clockDev_readingAtM f (maskDraw c' d'),
      ← pl.gridTime_keepDraw_clockDev b 0 (maskDraw c' d'),
      keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h),
      pl.gridTime_keepDraw_clockDev, keepDraw_clockDev_readingAtM]
  have hi2 : ∀ c' d', tStop_s (maskDraw c' d') = tStop_s d' := fun c' d' => by
    dsimp only [tStop_s]
    rw [← keepDraw_clockDev_readingAtM f (maskDraw c' d'),
      ← keepDraw_clockDev_readyAtM f b (maskDraw c' d'),
      keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h),
      keepDraw_clockDev_readyAtM, keepDraw_clockDev_readingAtM]
  have hr_lo : tStart_s d ≤ (w.clock m.sender).read
      ((adaptiveCodedSolution cfg p).eventTime w la n₁) := by
    dsimp only [tStart_s]; rw [Draw.readingAtM_eq hd, ← hR.clock]
    exact (w.clock m.sender).strictMono.monotone hu0_le_n1
  have hr_hi : (w.clock m.sender).read
      ((adaptiveCodedSolution cfg p).eventTime w la n₁) < tStop_s d := by
    dsimp only [tStop_s]; rw [Draw.readingAtM_eq hd, ← hR.clock]
    have := (w.clock m.sender).strictMono.monotone hn1_le_hi; linarith
  obtain ⟨n₀, hn₀_le, l₀, msg₀, hget₀, hlane₀, hr_lo₀, -, hfat₀, hnum₀⟩ :=
    retxWindowRule_firstAt hR hm1 hm2 hi1 hi2 hsend₁ hlane₁ hr_lo hr_hi
  set tn₀ := (adaptiveCodedSolution cfg p).eventTime w la n₀
  have htn₀_ge_u0 : pl.gridTime b 0 d ≤ tn₀ := by
    refine ((w.clock m.sender).strictMono.le_iff_le).1 ?_
    dsimp only [tStart_s] at hr_lo₀; rw [Draw.readingAtM_eq hd, ← hR.clock] at hr_lo₀; exact hr_lo₀
  have htn₀_ge_t_trig : readyAtM f (b + pl.k_trig) d ≤ tn₀ := by
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith [hgf.u0_gt, pl.hB_trig, htn₀_ge_u0]
  have htn₀_ge_t0 : readyAtM f b d ≤ tn₀ := hgf.t0_le_trig.trans htn₀_ge_t_trig
  have htn₀_le_hi : tn₀ ≤ readyAtM f b d + pl.t_retx_hi_off :=
    (CodedSolution.eventTime_mono _ w la hn₀_le).trans hn1_le_hi
  have htn₀_le_m1 : tn₀ ≤ pl.gridTime b (k₁.val : ℤ) d + f.roundTrip j m.sender + pl.B_rev_jit := by
    have hle := (CodedSolution.eventTime_mono _ w la (hn₀_le.trans hn₁)).trans (hm_ub k₁)
    have hsp := (hsh.split_mem j m.sender).2.le
    have hrtt := (f.roundTrip_pos j m.sender).le
    nlinarith
  have hlv₀ := (hrel_Icc tn₀ htn₀_ge_t0 htn₀_le_hi).1
  have hrel₀ := (hrel_Icc tn₀ htn₀_ge_t0 htn₀_le_hi).2
  have hhi_le_d : readyAtM f b d + pl.t_retx_hi_off
      ≤ d.captureAt f (b * m.devBlockSize none) + L := by
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith [hgf.hi_le_dead, pl.hB_retx]
  have htn₀_le_dead : tn₀ ≤ d.captureAt f (b * m.devBlockSize none) + L :=
    htn₀_le_hi.trans hhi_le_d
  have hout₀ : GenerativeWorld.backlog (d.outage m.sender j) (d.released m.sender j tn₀) = 0 := by
    rw [hrel₀]
    have hno_from_trig : d.outage m.sender j (d.captureAt f (b * m.devBlockSize none) + L)
        = d.outage m.sender j (readyAtM f (b + pl.k_trig) d) := by
      have h1 := hsh.outage_monotone m.sender j hgf.t0_le_trig
      have h2 := hsh.outage_monotone m.sender j (hgf.trig_le_hi.trans hhi_le_d)
      linarith [hgood.out_no_jump]
    exact backlog_zero_on_Icc (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)
      htn₀_ge_t_trig htn₀_le_dead hgood.out_trig hno_from_trig
  have hmid_ok := hgood.retx_mid_ok h3Nt s (Finset.mem_Ico.2 ⟨hs_ge, hs_lt⟩)
    ⟨toLex (n₀, l₀), hfat₀⟩
  have hnlost₀ : ¬ d.lost f m.sender j tn₀
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n₀ l₀) := by
    rw [← hnum₀]; unfold Draw.lost; rw [hout₀, hmid_ok.1, hclean.slF]; simp
  obtain ⟨n_a, q_a, msg_a, -, he_a, hq_a, ht_a, -, hdest_a, hcont_a⟩ :=
    arrives_of_not_lost hR.deliver hR.passes hget₀ hnlost₀
  have hauth_a : (codedSendOf p.fecK cfg.capBlock
        (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))).authorize
        (((adaptiveCodedSolution cfg p).states w la (n₀ + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))) (s % (p.fecK : ℕ)) := by
    have hneeds := symbol_needs_held cfg p w la hR.sender hR.first n₀ (List.mem_of_getElem? hget₀)
    simp only [codedSendOf, CodedSend.authorize, CodedSend.needs] at hneeds ⊢
    exact ite_eq_left_iff.2 fun h => absurd hneeds h
  obtain ⟨br_a, stp_a, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hdest_a, hcont_a, hauth_a] at hat_a
  have hs_in_br : s * cfg.capBlock ∈ br_a :=
    hbr_a p.fecK cfg.capBlock s hcb_pos (by rw [hcont_a, hauth_a])
  have hobs_lt_fb2 : (adaptiveCodedSolution cfg p).eventTime w la n_a
      < (adaptiveCodedSolution cfg p).eventTime w la n_fb₂ := by
    rw [ht_a, ← hnum₀]
    set q_m := (retxBlockRule p cfg.capBlock m.sender j s tStart_s tStop_s).number
      (adaptiveCodedSolution cfg p) m f la d
    have hsp1 := (hsh.split_mem m.sender j).1.le
    have hsp2 := (hsh.split_mem m.sender j).2.le
    have hrtt := (f.roundTrip_pos m.sender j).le
    have harr_eq : d.arrivesAtRx f m.sender j tn₀ q_m
        = tn₀ + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender tn₀ + d.jitter m.sender j tn₀ + d.pktJitter m.sender j q_m := by
      unfold Draw.arrivesAtRx; rw [hlv₀, hrel₀, hclean.scF, hclean.ccF, hclean.sjfF, hclean.cjfF]
      simp only [zero_mul, ite_self, add_zero, one_mul]; ring
    have hrch_eq : d.reaches f m.sender j tn₀ q_m
        = tn₀ + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender tn₀ + d.jitter m.sender j tn₀ + d.pktJitter m.sender j q_m
          + d.rxJitter j (d.arrivesAtRx f m.sender j tn₀ q_m) :=
      congrArg (· + d.rxJitter j _) harr_eq
    have harr_ge : readyAtM f b d ≤ d.arrivesAtRx f m.sender j tn₀ q_m := by
      rw [harr_eq]
      nlinarith only [hsp1, hrtt, htn₀_ge_t0, hclean.tx0_nn tn₀, hclean.ownF_nn tn₀,
        hclean.pktF_nn q_m]
    have harr_le : d.arrivesAtRx f m.sender j tn₀ q_m
        ≤ d.captureAt f (b * m.devBlockSize none) + L := by
      have hj0 := hmid_ok.2 tn₀ ⟨htn₀_ge_t0, htn₀_le_hi⟩ tn₀ ⟨htn₀_ge_t0, htn₀_le_dead⟩
      rw [harr_eq]; nlinarith only [hsp2, hrtt, hj0, htn₀_le_hi, hgf.hi_le_dead, hclean.rxj_nn tn₀]
    have hrch_le_tn0 : d.reaches f m.sender j tn₀ q_m
        ≤ tn₀ + f.roundTrip m.sender j + pl.B_retx_jit := by
      have hj1 := hmid_ok.2 tn₀ ⟨htn₀_ge_t0, htn₀_le_hi⟩ _ ⟨harr_ge, harr_le⟩
      rw [hrch_eq]; nlinarith only [hsp2, hrtt, hj1]
    have hrch_ge : readyAtM f b d ≤ d.reaches f m.sender j tn₀ q_m := by
      unfold Draw.reaches; linarith [harr_ge, hclean.rxj_nn (d.arrivesAtRx f m.sender j tn₀ q_m)]
    have hrch_le_dead : d.reaches f m.sender j tn₀ q_m
        ≤ d.captureAt f (b * m.devBlockSize none) + L := by
      linarith [hrch_le_tn0, htn₀_le_hi, hgf.hi_le_dead]
    have hstep2 := (hgf.grid_step (k₁.val : ℤ) (k₂.val : ℤ) (by omega)).1
    have hdiff_ge2 : (2 : ℝ) ≤ (((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ≤ (k₂.val : ℤ) - (k₁.val : ℤ) by omega)
    have htk_pos : 0 ≤ Real.exp (-m.clockTolerance) * p.tick :=
      mul_nonneg (Real.exp_pos _).le htick.le
    have hhpj_a : GenerativeWorld.backlog (d.hostPaused j) (d.reaches f m.sender j tn₀ q_m) = 0 :=
      backlog_zero_on_Icc (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
        hrch_ge hrch_le_dead hgood.hpj_zero.1 hgood.hpj_zero.2
    unfold Draw.observed; rw [hhpj_a, add_zero]
    nlinarith [hrch_le_tn0, htn₀_le_m1, hstep2, hge_uk2, pl.hmid_jit h3Nt]
  have hn_a_lt : n_a < n_fb₂ := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith
  cases hmsg_eq : msg₀ with
  | ping _ | pong _ _ _ | sync _ | edgeReport _ _ | feedback _ _ _ =>
    rw [hmsg_eq] at hlane₀; cases hlane₀
  | audio seq_a first_a cr_a tl_a fr_a inf_a =>
    rw [hmsg_eq] at hat_a
    exact ⟨n_a, msg_a.origin, seq_a, first_a, cr_a, tl_a, fr_a, inf_a, _, br_a, stp_a,
      hn_a_lt, hat_a, hs_in_br⟩

/-- Helper G: any `.audioRetx` send of block `b` at or before `readyAtM f b d + pl.t_retx_hi_off`
delivers block `b` to `m.host r` by `d.captureAt f (b * m.devBlockSize none) + L`. -/
private theorem wired_retx_b_deliv_at [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {r : Fin R} {b : ℕ} {L : ℝ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hr : m.host r ≠ m.sender) (hclean : WiredPairClean f (m.host r) d)
    (pl : WiredArqPlan m f p (m.host r) L) (hgood : WiredArqGood pl w la b d)
    (hgf : WiredGridFacts pl w b d) (hhand_b : w.source.handed b = readyAtM f b d)
    (hrel_Icc : ∀ t, readyAtM f b d ≤ t → t ≤ readyAtM f b d + pl.t_retx_hi_off →
      d.leaves m.sender t = t ∧ d.released m.sender (m.host r) t = t)
    {n_prev : ℕ}
    (hn_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_prev
      ≤ readyAtM f b d + pl.t_retx_hi_off)
    (hretx_b : ∃ msg_p, msg_p.lane = .audioRetx ∧
      (m.host r, msg_p, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
          (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_prev m.sender) :
    (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
        ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la (m.host r)
          (d.captureAt f (b * m.devBlockSize none) + L) := by
  let cfg := ToldConfig.ofTold m
  let j := m.host r
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨msg_p, hlane_p, hsend_p⟩ := hretx_b
  have hretx_info := retx_send_imp_feedback cfg p w la hR.sender hR.passes hsend_p hlane_p
  have ht_lo_p : readyAtM f b d ≤ (adaptiveCodedSolution cfg p).eventTime w la n_prev :=
    hhand_b ▸ hretx_info.2.1
  let tStart_b : Draw H R → ℝ := fun d' => d'.readingAtM f m.sender (readyAtM f b d') - 1
  let tStop_b : Draw H R → ℝ := fun d' =>
    d'.readingAtM f m.sender (readyAtM f b d' + pl.t_retx_hi_off) + 1
  have hm1 : Measurable tStart_b :=
    (measurable_readingAtM f m.sender (measurable_readyAtM f b)).sub_const 1
  have hm2 : Measurable tStop_b :=
    (measurable_readingAtM f m.sender ((measurable_readyAtM f b).add_const _)).add_const 1
  have hi1 : ∀ c' d', tStart_b (maskDraw c' d') = tStart_b d' := fun c' d' => by
    dsimp only [tStart_b]
    rw [← keepDraw_clockDev_readingAtM f (maskDraw c' d'),
      ← keepDraw_clockDev_readyAtM f b (maskDraw c' d'),
      keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h),
      keepDraw_clockDev_readyAtM, keepDraw_clockDev_readingAtM]
  have hi2 : ∀ c' d', tStop_b (maskDraw c' d') = tStop_b d' := fun c' d' => by
    dsimp only [tStop_b]
    rw [← keepDraw_clockDev_readingAtM f (maskDraw c' d'),
      ← keepDraw_clockDev_readyAtM f b (maskDraw c' d'),
      keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h),
      keepDraw_clockDev_readyAtM, keepDraw_clockDev_readingAtM]
  have hr_lo : tStart_b d ≤ (w.clock m.sender).read
      ((adaptiveCodedSolution cfg p).eventTime w la n_prev) := by
    dsimp only [tStart_b]; rw [Draw.readingAtM_eq hd, ← hR.clock]
    have := (w.clock m.sender).strictMono.monotone ht_lo_p; linarith
  have hr_hi : (w.clock m.sender).read
      ((adaptiveCodedSolution cfg p).eventTime w la n_prev) < tStop_b d := by
    dsimp only [tStop_b]; rw [Draw.readingAtM_eq hd, ← hR.clock]
    have := (w.clock m.sender).strictMono.monotone hn_hi; linarith
  obtain ⟨n₀, hn₀_le, l₀, msg₀, hget₀, hlane₀, -, -, hfat₀, hnum₀⟩ :=
    retxWindowRule_firstAt hR hm1 hm2 hi1 hi2 hsend_p hlane_p hr_lo hr_hi
  have hretx_b_ok := hgood.retx_b_ok ⟨toLex (n₀, l₀), hfat₀⟩
  have hinfo₀ := retx_send_imp_feedback cfg p w la hR.sender hR.passes
    (List.mem_of_getElem? hget₀) hlane₀
  obtain ⟨ep₀, miss₀, stats₀, cs₀, br₀, stp₀, hat₀, hb_miss₀⟩ := hinfo₀.1
  set tn₀ := (adaptiveCodedSolution cfg p).eventTime w la n₀
  have htn₀_ge : readyAtM f b d ≤ tn₀ := hhand_b ▸ hinfo₀.2.1
  have htn₀_le : tn₀ ≤ readyAtM f b d + pl.t_retx_hi_off :=
    (CodedSolution.eventTime_mono _ w la hn₀_le).trans hn_hi
  have hlv₀ := (hrel_Icc tn₀ htn₀_ge htn₀_le).1
  have hrel₀ := (hrel_Icc tn₀ htn₀_ge htn₀_le).2
  have htn₀_le_dead : tn₀ ≤ d.captureAt f (b * m.devBlockSize none) + L := by
    have hr1 := (f.roundTrip_pos m.sender j).le
    linarith [htn₀_le, hgf.hi_le_dead, pl.hB_retx]
  have hout₀ : GenerativeWorld.backlog (d.outage m.sender j) (d.released m.sender j tn₀) = 0 :=
    retx_audio_after_outage_clear hB hsh p la hR.passes hr hat₀ hb_miss₀ hhand_b
      hgood.out_no_jump (hrel₀.symm ▸ htn₀_le_dead)
  have hnlost₀ : ¬ d.lost f m.sender j tn₀
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n₀ l₀) := by
    rw [← hnum₀]; unfold Draw.lost; rw [hout₀, hretx_b_ok.1, hclean.slF]; simp
  obtain ⟨n_a, q_a, msg_a, he_a, hq_a, ht_a, hdest_a, hcont_a⟩ :=
    symbol_arrives hR.sender hR.first hR.deliver hR.passes hget₀ rfl rfl hnlost₀
  have hobs_le_dead : (adaptiveCodedSolution cfg p).eventTime w la n_a
      ≤ d.captureAt f (b * m.devBlockSize none) + L := by
    rw [ht_a]
    change d.observed f m.sender j tn₀
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n₀ l₀)
      ≤ d.captureAt f (b * m.devBlockSize none) + L
    rw [← hnum₀]
    set q_b := (retxBlockRule p cfg.capBlock m.sender j b tStart_b tStop_b).number
      (adaptiveCodedSolution cfg p) m f la d
    have hsp1 := (hsh.split_mem m.sender j).1.le
    have hsp2 := (hsh.split_mem m.sender j).2.le
    have hrtt := (f.roundTrip_pos m.sender j).le
    have harr_eq : d.arrivesAtRx f m.sender j tn₀ q_b
        = tn₀ + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender tn₀ + d.jitter m.sender j tn₀ + d.pktJitter m.sender j q_b := by
      unfold Draw.arrivesAtRx; rw [hlv₀, hrel₀, hclean.scF, hclean.ccF, hclean.sjfF, hclean.cjfF]
      simp only [zero_mul, ite_self, add_zero, one_mul]; ring
    have hrch_eq : d.reaches f m.sender j tn₀ q_b
        = tn₀ + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender tn₀ + d.jitter m.sender j tn₀ + d.pktJitter m.sender j q_b
          + d.rxJitter j (d.arrivesAtRx f m.sender j tn₀ q_b) :=
      congrArg (· + d.rxJitter j _) harr_eq
    have harr_ge : readyAtM f b d ≤ d.arrivesAtRx f m.sender j tn₀ q_b := by
      rw [harr_eq]
      nlinarith only [hsp1, hrtt, htn₀_ge, hclean.tx0_nn tn₀, hclean.ownF_nn tn₀,
        hclean.pktF_nn q_b]
    have harr_le : d.arrivesAtRx f m.sender j tn₀ q_b
        ≤ d.captureAt f (b * m.devBlockSize none) + L := by
      have hj0 := hretx_b_ok.2 tn₀ ⟨htn₀_ge, htn₀_le⟩ tn₀ ⟨htn₀_ge, htn₀_le_dead⟩
      rw [harr_eq]; nlinarith only [hsp2, hrtt, hj0, htn₀_le, hgf.hi_le_dead, hclean.rxj_nn tn₀]
    have hrch_le : d.reaches f m.sender j tn₀ q_b
        ≤ d.captureAt f (b * m.devBlockSize none) + L := by
      have hj1 := hretx_b_ok.2 tn₀ ⟨htn₀_ge, htn₀_le⟩ _ ⟨harr_ge, harr_le⟩
      rw [hrch_eq]; nlinarith only [hsp2, hrtt, hj1, htn₀_le, hgf.hi_le_dead]
    have hrch_ge : readyAtM f b d ≤ d.reaches f m.sender j tn₀ q_b := by
      unfold Draw.reaches; linarith [harr_ge, hclean.rxj_nn (d.arrivesAtRx f m.sender j tn₀ q_b)]
    have hhpj_a : GenerativeWorld.backlog (d.hostPaused j)
        (d.reaches f m.sender j tn₀ q_b) = 0 :=
      backlog_zero_on_Icc (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
        hrch_ge hrch_le hgood.hpj_zero.1 hgood.hpj_zero.2
    unfold Draw.observed; rw [hhpj_a, add_zero]; exact hrch_le
  exact held_of_own_symbol he_a hq_a hdest_a hcont_a hobs_le_dead

/-- **Deterministic draw-level `N_t`-tick wired ARQ closure (`wired_Nt_tick_held_of_draw`):**
on any regular shaped draw `d` with `Builds m f d w`, `RunOfDraw`, `WiredPairClean`, and
`WiredArqGood pl w la b d`, block `b` IS held by `m.host r` at
`d.captureAt f (b * m.devBlockSize none) + L`. -/
theorem wired_Nt_tick_held_of_draw [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {d : Draw H R} {w : World H R} {la : ℕ+}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htick : 0 < p.tick) {r : Fin R} (hr : m.host r ≠ m.sender) {b : ℕ} {L : ℝ}
    (hclean : WiredPairClean f (m.host r) d)
    (hpace_win : 3 * p.tick / 4 ≤ (ToldConfig.ofTold m).rateBound)
    (hmsg_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound / (3 * p.tick / 4)) + 1)
      * p.arqBatchCap ≤ p.retxMsgs)
    (hfr_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound / (3 * p.tick / 4)) + 1)
      * p.arqBatchCap * (ToldConfig.ofTold m).capBlock ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    (hbatch_pos : 0 < p.arqBatchCap)
    (hfb_room : ⌊(ToldConfig.ofTold m).rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs)
    (hcap_ge2 : 2 ≤ p.cacheCap)
    (pl : WiredArqPlan m f p (m.host r) L) (hgood : WiredArqGood pl w la b d) :
    (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
        ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la (m.host r)
          (d.captureAt f (b * m.devBlockSize none) + L) := by
  let cfg := ToldConfig.ofTold m
  let j := m.host r
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hgf := mk_wiredGridFacts hR htick pl hgood
  have hhand_b : w.source.handed b = readyAtM f b d := by
    rw [hR.handed b]
    change readyAtM f b d + GenerativeWorld.backlogM (d.hostPaused m.sender) (readyAtM f b d)
      = readyAtM f b d
    rw [GenerativeWorld.backlogM_eq (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) (GenerativeWorld.isBacklog_backlog
        (hR.regular.hostPaused_tame m.sender) (hsh.hostPaused_monotone m.sender) _),
      hgood.hp0_zero.1, add_zero]
  have hrel_Icc : ∀ t, readyAtM f b d ≤ t → t ≤ readyAtM f b d + pl.t_retx_hi_off →
      d.leaves m.sender t = t ∧ d.released m.sender j t = t := fun t h1 h2 => by
    have hlv : d.leaves m.sender t = t := by
      unfold Draw.leaves
      rw [backlog_zero_on_Icc (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
        h1 h2 hgood.hp0_zero.1 hgood.hp0_zero.2, add_zero]
    have hrel : d.released m.sender j t = t := by
      unfold Draw.released
      rw [hlv, backlog_zero_on_Icc (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j) h1 h2 hgood.lp0j_zero.1 hgood.lp0j_zero.2, add_zero]
    exact ⟨hlv, hrel⟩
  obtain ⟨n_trig, orig_t, seq_t, first_t, cr_t, tl_t, fr_t, inf_t, cs_t, br_t, stp_t,
    hat_trig, hbr_trig, ht_trig_arr⟩ :=
    wired_trigger_arrives hR (host_mem_remotes hr) hclean pl hgood hgf
  by_contra hnot_held
  have hm_ex : ∀ k : Fin pl.N_t, _ := fun k =>
    wired_clean_ticks_arrive hR htick hr hfb_room hclean pl hgood hgf hat_trig ht_trig_arr
      (fun n_fb h1 h2 =>
        (wired_miss_at_ge_u0 hR hr hbatch_pos hclean pl hgood hgf hat_trig hbr_trig ht_trig_arr
          hnot_held h1 h2).1) k
  let m_step : Fin pl.N_t → ℕ := fun k => (hm_ex k).choose
  have hm_spec : ∀ k : Fin pl.N_t,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la (m_step k) cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp))
      ∧ pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
          ≤ (adaptiveCodedSolution cfg p).eventTime w la (m_step k)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la (m_step k)
          ≤ pl.gridTime b (k.val : ℤ) d + d.split j m.sender * f.roundTrip j m.sender
            + pl.B_rev_jit := fun k => (hm_ex k).choose_spec
  have hm_sep : ∀ k₁ k₂ : Fin pl.N_t, k₁ < k₂ →
      3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₂))
          - (w.clock cfg.sender).read
              ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₁)) := by
    intro k₁ k₂ hlt
    have hstep := (hgf.grid_step (k₁.val : ℤ) (k₂.val : ℤ) (by exact_mod_cast hlt.le)).1
    have hk_ge1 : (1 : ℝ) ≤ (((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℝ) :=
      by exact_mod_cast (show (1 : ℤ) ≤ (k₂.val : ℤ) - (k₁.val : ℤ) by omega)
    have htk_pos : 0 ≤ Real.exp (-m.clockTolerance) * p.tick :=
      mul_nonneg (Real.exp_pos _).le htick.le
    have hdt : Real.exp m.clockTolerance * (3 * p.tick / 4)
        < (adaptiveCodedSolution cfg p).eventTime w la (m_step k₂)
          - (adaptiveCodedSolution cfg p).eventTime w la (m_step k₁) := by
      nlinarith [(hm_spec k₁).2.2, (hm_spec k₂).2.1, pl.hsep_jit]
    have hle_t : (adaptiveCodedSolution cfg p).eventTime w la (m_step k₁)
        ≤ (adaptiveCodedSolution cfg p).eventTime w la (m_step k₂) := by
      have : 0 ≤ Real.exp m.clockTolerance * (3 * p.tick / 4) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      linarith
    have hc1 := (hgf.clk cfg.sender hle_t).1
    have hsc := mul_lt_mul_of_pos_left hdt (Real.exp_pos (-m.clockTolerance))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hsc; linarith
  have hm_mono : StrictMono m_step := fun k₁ k₂ hlt => by
    have hsep := hm_sep k₁ k₂ hlt
    by_contra hge
    have hle := (w.clock cfg.sender).strictMono.monotone
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge))
    linarith [htick]
  have hm_hi : ∀ k : Fin pl.N_t,
      (adaptiveCodedSolution cfg p).eventTime w la (m_step k)
        ≤ readyAtM f b d + pl.t_retx_hi_off := fun k => by
    have hsp := (hsh.split_mem j m.sender).2.le
    have hrtt := (f.roundTrip_pos j m.sender).le
    nlinarith [(hm_spec k).2.2, hgf.u_le_hi k]
  have hcd_step : ∀ k₁ k₂ : Fin pl.N_t, k₁.val + 1 = k₂.val →
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₂))
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₁))
        + 3 * p.tick / 4 ≤ p.retxCooldown := fun k₁ k₂ hadj => by
    have hlt : k₁ < k₂ := Fin.lt_def.2 (by omega)
    have hstep := (hgf.grid_step (k₁.val : ℤ) (k₂.val : ℤ) (by exact_mod_cast hlt.le)).2
    have hdiff1 : (((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℝ) = 1 := by
      exact_mod_cast (show (k₂.val : ℤ) - (k₁.val : ℤ) = 1 by omega)
    rw [hdiff1, one_mul] at hstep
    have hc2 := (hgf.clk cfg.sender
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (hm_mono hlt).le)).2
    have hdt : (adaptiveCodedSolution cfg p).eventTime w la (m_step k₂)
        - (adaptiveCodedSolution cfg p).eventTime w la (m_step k₁)
        ≤ Real.exp m.clockTolerance * p.tick + pl.B_rev_jit := by
      linarith [(hm_spec k₁).2.1, (hm_spec k₂).2.2]
    have hsc := mul_le_mul_of_nonneg_left hdt (Real.exp_pos m.clockTolerance).le
    linarith [hc2, pl.hcd_jit]
  have hheld_res := wired_Nt_tick_arq_det cfg p htick hpace_win hcb_pos w la hr
    hmsg_retx hfr_retx hcap_big hbatch_pos pl.hNt (b := b)
    (t_retx_hi := readyAtM f b d + pl.t_retx_hi_off)
    (tDead := d.captureAt f (b * m.devBlockSize none) + L)
    (m_step := m_step) hm_mono (fun k => (hm_spec k).1) hm_sep hm_hi hcd_step
    (fun n hn_hi hfb_n hwin =>
      wired_cache_b_at hB hR htick hr hcap_ge2 hclean pl hgood hgf hhand_b
        (fun k' => (hm_spec k').2.1) hn_hi hfb_n hwin)
    (fun hnh k n hn_le ⟨ep, miss, stats, cs, br, stp, hat_n⟩ hwin_n => by
      obtain ⟨n_fb, hn_fb, l_fb, hat_fb, hget_fb, hmiss_eq, hdel_fb⟩ :=
        feedback_received_imp_timer_sent cfg p w la hr hat_n
      have hge_uk := wired_fb_timer_ge_uk hR htick hr hclean pl hgood hgf
        (fun k' => (hm_spec k').2.1) k hn_le hat_fb hget_fb hdel_fb hwin_n
      have hge_u0 : pl.gridTime b 0 d ≤ (adaptiveCodedSolution cfg p).eventTime w la n_fb := by
        have hstep := (hgf.grid_step 0 (k.val : ℤ) (Int.natCast_nonneg _)).1
        have hnn : 0 ≤ (((k.val : ℤ) - 0 : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * p.tick) :=
          mul_nonneg (by simp) (mul_nonneg (Real.exp_pos _).le htick.le)
        linarith
      have hle_hi : (adaptiveCodedSolution cfg p).eventTime w la n_fb
          ≤ readyAtM f b d + pl.t_retx_hi_off :=
        (CodedSolution.eventTime_mono _ w la (hn_fb.le.trans hn_le)).trans (hm_hi k)
      obtain ⟨hb_m, hge_m⟩ := wired_miss_at_ge_u0 hR hr hbatch_pos hclean pl hgood hgf
        hat_trig hbr_trig ht_trig_arr hnh hge_u0 hle_hi
      exact ⟨ep, miss, stats, cs, br, stp, n_fb, hat_n, hmiss_eq, hmiss_eq ▸ hb_m,
        fun s hs hslt => hge_m s (hmiss_eq ▸ hs) hslt⟩)
    (fun k₁ k₂ hgap n₁ hn₁ n₂ hn₂ hw₁ hw₂ n_fb₂ l_fb₂ ep₂ miss₂ stats₂ cs₂ br₂ stp₂ _ hat_fb₂
        hget_fb₂ hdel_fb₂ _ s hs_lt hs_ge hfb₁ hretx₁ =>
      wired_mid_deliv_at hR htick hr hclean pl hgood hgf hrel_Icc
        (fun k' => (hm_spec k').2.1) (fun k' => (hm_spec k').2.2) hm_hi
        hgap hn₁ hn₂ hw₁ hw₂ hat_fb₂ hget_fb₂ hdel_fb₂ hs_lt hs_ge hfb₁ hretx₁)
    (fun n_prev hn_hi hretx_b =>
      wired_retx_b_deliv_at hB hR hr hclean pl hgood hgf hhand_b hrel_Icc hn_hi hretx_b)
  exact hnot_held hheld_res

end WiredDetBridge

end Unisono.Solutions.Adaptive
