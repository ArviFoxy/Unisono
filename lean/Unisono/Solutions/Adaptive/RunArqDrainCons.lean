/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainPacing

/-!
# Feedback Tracing, Backward Full-Batch Emission, and ARQ Conservation

Deterministic bridge lemmas connecting runs of `adaptiveCodedSolution` to paced
retransmission conservation (`arq_backFwd_conservation`), tracing feedback messages
to receiver timer steps and proving full-batch emission above the cooldown threshold.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Feedback Tracing, Backward Full Batches, and Combined Conservation -/

section BackFwdConservation

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Every message in transit at step `n` was sent at an earlier step `n' < n` with matching origin,
destination, arrival time, and packet number. -/
theorem inFlight_origin_step {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (n : ℕ) :
    ∀ msg ∈ (σ.states w la n).inFlight,
      ∃ n' < n, ∃ l s,
        (sendsAt σ w la n' msg.origin)[l]? = some s
        ∧ s.1 = msg.destination
        ∧ s.2.1 = msg.contents.1
        ∧ w.network.deliver msg.origin msg.destination (σ.eventTime w la n')
            (numberAt σ w la msg.origin msg.destination n' l) = some msg.arrival := by
  induction n with
  | zero => exact fun _ h => absurd h List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, hsc, hheld, -, -, hv', -, -, -, hf, -, -, hsub, -⟩ :=
      coded_step σ w la n
    intro msg hmsg
    rw [hf] at hmsg
    have hviews : (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h
        ((σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    have hsends_eq : sendsAt σ w la n h
        = (σ h ((σ.states w la n).views h
            ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends := by
      simp only [sendsAt, hviews, Function.update_self, List.length_append, List.length_singleton,
        Nat.add_eq_left, one_ne_zero, ↓reduceIte]
    have haux : ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
        msg ∈ (st.sendAll w h (σ.eventTime w la n) (st.held h) sends).inFlight →
        msg ∈ st.inFlight
          ∨ ∃ l s, sends[l]? = some s ∧ msg.origin = h ∧ s.1 = msg.destination
              ∧ s.2.1 = msg.contents.1
              ∧ w.network.deliver h s.1 (σ.eventTime w la n)
                  (st.sentCount h s.1 + countTo sends l s.1) = some msg.arrival := by
      intro sends
      induction sends with
      | nil => intro _ hm; exact Or.inl hm
      | cons x xs ihs =>
        intro st hm
        rcases ihs (st.send w h (σ.eventTime w la n) x.1 x.2.1 (x.2.2.authorize (st.held h))) hm
          with h1 | ⟨l, s, hget, horig, hdst, hc1, hdel⟩
        · simp only [CodedState.send] at h1
          split at h1
          · rename_i a ha
            rcases List.mem_append.1 h1 with hold | hnew
            · exact Or.inl hold
            · rw [List.mem_singleton.1 hnew]
              right
              refine ⟨0, x, rfl, rfl, rfl, rfl, ?_⟩
              simp [countTo, ha]
          · exact Or.inl h1
        · right
          refine ⟨l + 1, s, by simpa using hget, horig, hdst, hc1, ?_⟩
          have hcnt : (st.send w h (σ.eventTime w la n) x.1 x.2.1
                (x.2.2.authorize (st.held h))).sentCount h s.1 + countTo xs l s.1
              = st.sentCount h s.1 + countTo (x :: xs) (l + 1) s.1 := by
            rw [countTo_eq_countP, countTo_eq_countP, List.take_succ_cons, List.countP_cons]
            by_cases hx : x.1 = s.1
            · simp only [CodedState.send, hx, Function.update_self, decide_true, ↓reduceIte]; omega
            · simp only [CodedState.send, Function.update_self,
                Function.update_of_ne (Ne.symm hx), hx, decide_false, Bool.false_eq_true,
                ↓reduceIte]; omega
          rwa [hcnt] at hdel
    have hobs_held : (st'.observe w h (σ.eventTime w la n) obs).held h
        = st'.held h ∪ obs.frames := by
      simp [CodedState.observe]
    have hmsg' : msg ∈ ((st'.observe w h (σ.eventTime w la n) obs).sendAll w h
        (σ.eventTime w la n) ((st'.observe w h (σ.eventTime w la n) obs).held h)
        (σ h (st'.views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends).inFlight := by
      rw [hobs_held]
      exact hmsg
    rcases haux (σ h (st'.views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends
        (st'.observe w h (σ.eventTime w la n) obs) hmsg' with
      h1 | ⟨l, s, hget, horig, hdst, hc1, hdel⟩
    · obtain ⟨n', hn', rest⟩ := ih msg (hsub msg h1)
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), rest⟩
    · refine ⟨n, Nat.lt_succ_self n, l, s, ?_, hdst, hc1, ?_⟩
      · rw [horig, hsends_eq]; rwa [hv] at hget
      · rw [horig, ← hdst]
        unfold numberAt
        rw [hsends_eq, ← hsc]
        simpa [hv, CodedState.observe] using hdel

/-- Full arrival trace: if host `h` handles `.received origin (msg, cs) fr stp` at step `n`, then
there is an in-flight entry at step `n` with matching origin, destination, contents, and arrival
time `eventTime n`. -/
theorem inFlight_full_of_handlesAt {Msg : Type} {σ : CodedSolution H R Msg} {w : World H R}
    {la : ℕ+} {n : ℕ} {h origin : H} {c : Msg × CodedSend} {fr : Finset ℕ} {stamp : ℝ}
    (hat : HandlesAt σ w la n h (.received origin c fr stamp)) :
    ∃ msg ∈ (σ.states w la n).inFlight,
      msg.origin = origin ∧ msg.destination = h ∧ msg.contents = c
      ∧ msg.arrival = σ.eventTime w la n := by
  set st := σ.states w la n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w la n = (st.toState.key w e).1 := by
    unfold CodedSolution.eventTime; rw [← hst, he]
  have hs : σ.states w la (n + 1) = st.step σ w la := rfl
  have hcase : ∀ (h' : H) (t : Time) (obs : Observation H R (Msg × CodedSend)),
      (σ.states w la (n + 1)).views
        = Function.update st.views h' (st.views h' ++ [⟨(w.clock h').read t, obs⟩]) →
      h = h' ∧ obs = .received origin c fr stamp := fun h' t obs hviews => by
    unfold HandlesAt at hat
    rw [hviews, ← hst] at hat
    by_cases hh : h = h'
    · subst hh
      rw [Function.update_self] at hat
      exact ⟨rfl, (Event.mk.inj (List.singleton_injective (List.append_cancel_left hat))).2⟩
    · rw [Function.update_of_ne hh] at hat
      exact absurd (congrArg List.length hat) (by simp)
  rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
    | ⟨q, hq, rfl⟩
  · have h1 := hcase w.sender (w.source.handed st.handedNext)
      (.handed ((w.source.brings st.handedNext).map fun k => (k, w.target k))
        (w.source.reported st.handedNext))
      (by
        rw [hs]; unfold CodedState.step; rw [he]; dsimp only
        exact handle_views_eq (la := la) ..)
    exact absurd h1.2 nofun
  · have h1 := hcase (w.host r) ((w.speaker r).asked (st.askedNext r))
      (.asked r ((w.speaker r).block (st.askedNext r)) ((w.speaker r).reported (st.askedNext r)))
      (by
        rw [hs]; unfold CodedState.step; rw [he]; dsimp only
        exact handle_views_eq (la := la) ..)
    exact absurd h1.2 nofun
  · have hm := List.getElem?_eq_getElem hq
    have harr : σ.eventTime w la n = st.inFlight[q].arrival := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    obtain ⟨hh, hobs⟩ := hcase st.inFlight[q].destination st.inFlight[q].arrival
      (.received st.inFlight[q].origin st.inFlight[q].contents (st.brought st.inFlight[q])
        ((w.clock st.inFlight[q].destination).read st.inFlight[q].reached))
      (by
        rw [hs]; unfold CodedState.step; rw [he]; simp only [hm]
        exact handle_views_eq (la := la) ..)
    obtain ⟨horig, hc, -, -⟩ := Observation.received.inj hobs
    exact ⟨st.inFlight[q], List.getElem_mem hq, horig, hh.symm, hc, harr.symm⟩
  · have hm := List.getElem?_eq_getElem hq
    have h1 := hcase st.timers[q].host st.timers[q].time .timer
      (by
        rw [hs]; unfold CodedState.step; rw [he]; simp only [hm]
        exact handle_views_eq (la := la) ..)
    exact absurd h1.2 nofun

/-- In `stepHost`, the only event on `h ≠ cfg.sender` that emits a `.feedback` candidate is
`.timer`, and the emitted missing list equals `st.missing`. -/
private theorem feedback_ctrl_imp_timer (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    {dst : H} {ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    (hc : (dst, Msg.feedback ep miss stats) ∈ (handlerOutcome cfg p h st e).ctrl) :
    e.obs = .timer ∧ dst = cfg.sender ∧ miss = st.missing := by
  rcases e with ⟨now, obs⟩
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hmiss0 : st0.missing = st.missing := by rw [hst0]; split_ifs <;> rfl
  cases obs with
  | handed _ _ | asked _ _ _ => exact absurd hc List.not_mem_nil
  | timer =>
    change (dst, Msg.feedback ep miss stats) ∈ (stepTimer cfg p h st0 now).ctrl at hc
    unfold stepTimer at hc; dsimp only at hc
    rw [ite_eq_right hh] at hc
    rcases List.mem_append.1 hc with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · rcases List.mem_append.1 h2 with h3 | h3
        · obtain ⟨d, -, hd⟩ := List.mem_map.1 h3; exact absurd (congrArg Prod.snd hd) nofun
        · by_cases hr : st0.ready = true
          · rw [ite_eq_left hr] at h3
            obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h3
            by_cases hds : d = cfg.sender
            · simp [hds] at hd
            · rw [ite_eq_right hds] at hd
              obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hd
              exact absurd (congrArg Prod.snd hx) nofun
          · rw [ite_eq_right hr] at h3; exact absurd h3 List.not_mem_nil
      · split_ifs at h2
        · exact absurd h2 List.not_mem_nil
        · rw [List.mem_singleton] at h2
          obtain ⟨hdst, hmsg⟩ := Prod.mk.inj h2
          obtain ⟨-, hmiss, -⟩ := Msg.feedback.inj hmsg
          exact ⟨rfl, hdst, hmiss.trans hmiss0⟩
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h1
      obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hd
      exact absurd (congrArg Prod.snd hx) nofun
  | received orig cont br stp =>
    change (dst, Msg.feedback ep miss stats) ∈
      (stepReceived Nat.floor cfg p h st0 now orig cont br stp).ctrl at hc
    unfold stepReceived at hc; dsimp only at hc
    cases cont with
    | ping _ | sync _ => exact absurd hc List.not_mem_nil
    | pong _ _ _ =>
      unfold receivePong at hc; dsimp only at hc; rw [ite_eq_right hh] at hc
      exact absurd hc List.not_mem_nil
    | edgeReport _ _ =>
      simp only [hh, false_and, ↓reduceIte] at hc; exact absurd hc List.not_mem_nil
    | feedback _ _ _ =>
      simp only [ite_eq_right hh] at hc; exact absurd hc List.not_mem_nil
    | audio _ _ _ _ _ _ =>
      simp only [ite_eq_right hh, receiveAudio] at hc; exact absurd hc List.not_mem_nil

/-- **Feedback tracing (`feedback_received_imp_timer_sent`):**
any `.received j (.feedback ep miss stats, cs)` handled by `cfg.sender` from `j ≠ cfg.sender` at
step `n` was sent by `j` at an earlier `.timer` step `n_fb < n` with
`miss = (hostAt ... n_fb j).missing` and network delivery `t_{n_fb} ↦ t_n`. -/
theorem feedback_received_imp_timer_sent (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {j : H} (hj : j ≠ cfg.sender) {n ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received j (.feedback ep miss stats, cs) br stp)) :
    ∃ n_fb < n, ∃ l,
      HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l]?
          = some (cfg.sender, .feedback ep miss stats, .raw ∅)
      ∧ miss = (hostAt cfg p w la n_fb j).missing
      ∧ w.network.deliver j cfg.sender
          ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
          (numberAt (adaptiveCodedSolution cfg p) w la j cfg.sender n_fb l)
          = some ((adaptiveCodedSolution cfg p).eventTime w la n) := by
  obtain ⟨msg, hmsg, horig, hdst, hc, harr⟩ := inFlight_full_of_handlesAt hat
  obtain ⟨n_fb, hn_fb, l, s, hget, hs1, hsc1, hdel⟩ :=
    inFlight_origin_step (adaptiveCodedSolution cfg p) w la n msg hmsg
  rw [horig] at hget hdel; rw [hdst] at hs1 hdel; rw [harr] at hdel
  have hs_msg : s.2.1 = .feedback ep miss stats := hsc1.trans (congrArg Prod.fst hc)
  have hmem : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n_fb j := List.mem_of_getElem? hget
  obtain ⟨obs, hat_fb⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hmem)
  rw [sendsAt_adaptive cfg p w la hat_fb] at hmem
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.1 hmem
  have hcand := mem_handlerCands_of_mem_sends hc_mem
  unfold handlerCands at hcand
  rw [ite_eq_right hj, List.map_nil, List.nil_append] at hcand
  obtain ⟨a, ha_ctrl, rfl⟩ := List.mem_map.1 hcand
  dsimp only at hs1 hs_msg
  have ha_eq : a = (cfg.sender, .feedback ep miss stats) := Prod.ext hs1 hs_msg
  rw [ha_eq] at ha_ctrl
  obtain ⟨hobs, -, hmiss⟩ := feedback_ctrl_imp_timer cfg p hj _ _ ha_ctrl
  have hobs_t : obs = .timer := by
    cases obs with
    | timer => rfl
    | handed _ _ | asked _ _ _ | received _ _ _ _ => exact absurd hobs nofun
  subst hobs_t
  refine ⟨n_fb, hn_fb, l, hat_fb, ?_, hmiss, hdel⟩
  have hs_eq : (a.1, a.2, codedSendOf p.fecK cfg.capBlock none)
      = (cfg.sender, Msg.feedback ep miss stats, CodedSend.raw ∅) := by
    rw [ha_eq]; rfl
  rwa [hs_eq] at hget

/-- Tail-preservation helper for `pushBounded`. -/
private theorem mem_pushBounded_of_tail {α : Type} {cap : ℕ} {x y : α} {l : List α}
    (hy : y ∈ l) (htail : ∀ a b, l = a ++ y :: b → b.length + 2 ≤ cap) :
    y ∈ pushBounded cap x l := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  have hlen_b : b.length + 2 ≤ cap := htail a b rfl
  unfold pushBounded
  have hidx : (a ++ y :: b).length + 1 - cap ≤ a.length := by
    simp only [List.length_append, List.length_cons]; omega
  have htot : a.length < ((a ++ y :: b) ++ [x]).length := by
    simp only [List.length_append, List.length_cons]; omega
  refine List.mem_drop_iff_getElem.2 ⟨a.length - ((a ++ y :: b).length + 1 - cap), by
    simp only [List.length_append, List.length_cons] at hidx htot ⊢; omega, ?_⟩
  have heq : (a ++ y :: b).length + 1 - cap + (a.length - ((a ++ y :: b).length + 1 - cap))
      = a.length := by omega
  simp only [heq, List.append_assoc, List.getElem_append_right (le_rfl : a.length ≤ a.length),
    Nat.sub_self, List.cons_append, List.getElem_cons_zero]

/-- Single-step invariant of `recordRetx`. -/
private theorem recordRetx_step_inv {p : ProtocolParams ℝ} {rec : List (ℕ × ℝ)} {s : ℕ} {now : ℝ}
    (hnd : (rec.map Prod.fst).Nodup) (hmono : rec.Pairwise (fun a b => a.2 ≤ b.2))
    (hle_now : ∀ x ∈ rec, x.2 ≤ now) :
    let rec' := recordRetx p.cacheCap rec s now
    (rec'.map Prod.fst).Nodup
    ∧ rec'.length ≤ p.cacheCap
    ∧ rec'.Pairwise (fun a b => a.2 ≤ b.2)
    ∧ (∀ x ∈ rec', x ∈ rec ∨ x = (s, now))
    ∧ ((rec'.filter fun x => decide (x.2 = now)).length
        ≤ (rec.filter fun x => decide (x.2 = now)).length + 1) := by
  intro rec'
  set f := rec.filter fun e => !decide (e.1 = s) with hf
  have hsub_f : f.Sublist rec := List.filter_sublist
  have hsub_r : rec'.Sublist (f ++ [(s, now)]) := by
    dsimp only [rec', recordRetx, pushBounded]; exact List.drop_sublist _ _
  have hnd_f : (f.map Prod.fst).Nodup := (hsub_f.map Prod.fst).nodup hnd
  have hs_not : s ∉ f.map Prod.fst := by
    intro hm
    obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hm
    have h1 := (List.mem_filter.1 hx).2
    simp [hxs] at h1
  have hnd_app : ((f ++ [(s, now)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_singleton]
    exact List.nodup_append.2 ⟨hnd_f, List.nodup_singleton s, fun u hu v hv => by
      have hv' : v = s := List.mem_singleton.1 hv
      rw [hv']; exact fun hEq => hs_not (hEq ▸ hu)⟩
  have hmono_app : (f ++ [(s, now)]).Pairwise (fun a b => a.2 ≤ b.2) := by
    refine List.pairwise_append.2 ⟨hmono.sublist hsub_f, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.1 hb]
    exact hle_now a (hsub_f.subset ha)
  have hlen_r : rec'.length ≤ p.cacheCap := by
    dsimp only [rec', recordRetx, pushBounded]
    simp only [List.length_drop, List.length_append, List.length_singleton]; omega
  refine ⟨(hsub_r.map Prod.fst).nodup hnd_app, hlen_r,
    hmono_app.sublist hsub_r, fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 (hsub_r.subset hx) with h1 | h1
    · exact Or.inl (hsub_f.subset h1)
    · exact Or.inr (List.mem_singleton.1 h1)
  · calc (rec'.filter fun x => decide (x.2 = now)).length
        ≤ ((f ++ [(s, now)]).filter fun x => decide (x.2 = now)).length :=
          (hsub_r.filter _).length_le
      _ = (f.filter fun x => decide (x.2 = now)).length
          + ([(s, now)].filter fun x => decide (x.2 = now)).length := by
            rw [List.filter_append, List.length_append]
      _ ≤ (rec.filter fun x => decide (x.2 = now)).length + 1 := by
            have h1 := (hsub_f.filter (fun x => decide (x.2 = now))).length_le
            simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil,
              List.length_singleton]
            omega

/-- Helper: if `q` has at least `k` elements `s` that are off cooldown and fresh in `st.cache`,
then `foldl (retransmissionStep ...)` emits at least `min p.arqBatchCap (acc.1.length + k)`
items. -/
private theorem foldl_retransmissionStep_len_ge (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    (hcool_st : ((st.lastRetx origin).filter fun e => decide (now - e.2 ≤ p.retxCooldown)).length
      ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      q.Nodup →
      acc.1.length ≤ p.arqBatchCap →
      (acc.2.map Prod.fst).Nodup →
      acc.2.Pairwise (fun a b => a.2 ≤ b.2) →
      (∀ z ∈ acc.2, z.2 ≤ now) →
      (∀ z ∈ acc.2, z ∈ st.lastRetx origin ∨ z.2 = now) →
      (acc.2.filter fun e => decide (e.2 = now)).length ≤ acc.1.length →
      (∀ s ∈ q, onRetxCooldown p.retxCooldown (st.lastRetx origin) now s = false →
        onRetxCooldown p.retxCooldown acc.2 now s = false) →
      min p.arqBatchCap (acc.1.length +
        (q.filter fun s =>
          decide (onRetxCooldown p.retxCooldown (st.lastRetx origin) now s = false
            ∧ ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).length)
        ≤ (q.foldl (retransmissionStep cfg p st origin now) acc).1.length
  | [], acc, _, hlen, _, _, _, _, _, _ => by simp [hlen]
  | u :: q, acc, hnd, hlen, hnd2, hmono, hle, hsrc, hcnt, hoff => by
    obtain ⟨huq, hndq⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    set acc' := retransmissionStep cfg p st origin now acc u with hacc'
    by_cases hfull : p.arqBatchCap ≤ acc.1.length
    · have heq : acc.1.length = p.arqBatchCap := le_antisymm hlen hfull
      have hlen_grow :
          acc.1.length ≤ (q.foldl (retransmissionStep cfg p st origin now) acc').1.length := by
        have hstep_le : acc.1.length ≤ acc'.1.length := by
          dsimp only [acc', retransmissionStep]; split_ifs
          · cases st.cache.find? _ <;> simp
          · exact le_rfl
        have htail := (foldl_retransmissionStep_append cfg p st origin now q acc').choose_spec.1
        have hlen2 :
            acc'.1.length ≤ (q.foldl (retransmissionStep cfg p st origin now) acc').1.length := by
          rw [htail, List.length_append]; omega
        exact hstep_le.trans hlen2
      exact (min_le_left _ _).trans (heq ▸ hlen_grow)
    · push Not at hfull
      have hgood_u : decide (onRetxCooldown p.retxCooldown (st.lastRetx origin) now u = false
          ∧ ∃ e ∈ st.cache, e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) = true →
          acc'.1.length = acc.1.length + 1 := by
        intro hdu
        obtain ⟨hcu_st, hcache_u⟩ := of_decide_eq_true hdu
        have hcu : onRetxCooldown p.retxCooldown acc.2 now u = false :=
          hoff u List.mem_cons_self hcu_st
        have hfind_ne : (st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat))
            ≠ none := by
          rw [ne_eq, List.find?_eq_none]
          push Not
          obtain ⟨e, he, he1, hlat⟩ := hcache_u
          exact ⟨e, he, decide_eq_true ⟨he1, hlat⟩⟩
        obtain ⟨e, he_find⟩ := Option.ne_none_iff_exists'.1 hfind_ne
        dsimp only [acc', retransmissionStep]
        rw [ite_eq_left ⟨hfull, by simp [hcu]⟩, he_find]
        simp
      have hstep_inv : acc'.1.length ≤ p.arqBatchCap
          ∧ (acc'.2.map Prod.fst).Nodup
          ∧ acc'.2.Pairwise (fun a b => a.2 ≤ b.2)
          ∧ (∀ z ∈ acc'.2, z.2 ≤ now)
          ∧ (∀ z ∈ acc'.2, z ∈ st.lastRetx origin ∨ z.2 = now)
          ∧ (acc'.2.filter fun e => decide (e.2 = now)).length ≤ acc'.1.length
          ∧ (∀ s ∈ q, onRetxCooldown p.retxCooldown (st.lastRetx origin) now s = false →
              onRetxCooldown p.retxCooldown acc'.2 now s = false) := by
        dsimp only [acc', retransmissionStep]
        split_ifs with hc
        · cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
          | none =>
            exact ⟨hlen, hnd2, hmono, hle, hsrc, hcnt,
              fun s hs hcs => hoff s (List.mem_cons_of_mem u hs) hcs⟩
          | some e =>
            obtain ⟨r1, -, r3, r4, r5⟩ := recordRetx_step_inv (p := p) (s := u) hnd2 hmono hle
            refine ⟨by simp only [List.length_append, List.length_singleton]; omega, r1, r3,
              fun z hz => by rcases r4 z hz with h1 | rfl; exact hle z h1; exact le_rfl,
              fun z hz => by rcases r4 z hz with h1 | rfl; exact hsrc z h1; exact Or.inr rfl,
              by simp only [List.length_append, List.length_singleton]; omega, fun s hs hcs => ?_⟩
            have hne : s ≠ u := fun heq => huq (heq ▸ hs)
            have hcs_acc := hoff s (List.mem_cons_of_mem u hs) hcs
            rw [onRetxCooldown, List.any_eq_false] at hcs_acc ⊢
            intro z hz hdec
            obtain ⟨rfl, hcdz⟩ := of_decide_eq_true hdec
            rcases r4 (z.1, z.2) hz with h1 | h1
            · exact hcs_acc z h1 (decide_eq_true ⟨rfl, hcdz⟩)
            · exact hne (congrArg Prod.fst h1)
        · exact ⟨hlen, hnd2, hmono, hle, hsrc, hcnt,
            fun s hs hcs => hoff s (List.mem_cons_of_mem u hs) hcs⟩
      have hih := foldl_retransmissionStep_len_ge cfg p st origin now hcap_big hcool_st q acc' hndq
        hstep_inv.1 hstep_inv.2.1 hstep_inv.2.2.1 hstep_inv.2.2.2.1 hstep_inv.2.2.2.2.1
        hstep_inv.2.2.2.2.2.1 hstep_inv.2.2.2.2.2.2
      have hacc_le : acc.1.length ≤ acc'.1.length := by
        dsimp only [acc', retransmissionStep]; split_ifs
        · cases st.cache.find? _ <;> simp
        · exact le_rfl
      rw [List.filter_cons]
      split_ifs with hdu
      · rw [List.length_cons]
        rw [hgood_u hdu] at hih
        calc min p.arqBatchCap (acc.1.length + ((q.filter _).length + 1))
            = min p.arqBatchCap (acc.1.length + 1 + (q.filter _).length) := by congr 1; omega
          _ ≤ (q.foldl (retransmissionStep cfg p st origin now) acc').1.length := hih
      · exact (min_le_min_left _ (Nat.add_le_add_right hacc_le _)).trans hih

/-- **Off-cooldown batch emission (`retx_batch_ge_min_offCooldown`):**
at a sender-paced feedback step `n` from `j ≠ cfg.sender` with deterministic `.audioRetx` room,
`cfg.sender` emits a set `S` of distinct blocks `s < b` in `miss`, each fresh in `st.cache` and
off cooldown, with `min p.arqBatchCap offElig.card ≤ S.card ≤ p.arqBatchCap`. In particular,
when `offElig.card < p.arqBatchCap`, `S = offElig` (every off-cooldown eligible block is emitted),
and when `p.arqBatchCap ≤ offElig.card`, `S.card = p.arqBatchCap`. -/
theorem retx_batch_ge_min_offCooldown (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound)
    (w : World H R) (la : ℕ+) {j : H}
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    {n ep b : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hpaced : arqPaced p (hostAt cfg p w la n cfg.sender) j
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true) :
    let st := hostAt cfg p w la n cfg.sender
    let now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    let elig : Finset ℕ := miss.toFinset.filter fun s => s < b ∧
      ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
    let offElig : Finset ℕ := elig.filter fun s =>
      onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
    ∃ S : Finset ℕ, min p.arqBatchCap offElig.card ≤ S.card ∧ S.card ≤ p.arqBatchCap ∧
      ∀ s ∈ S, s < b ∧ s ∈ miss
        ∧ (∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)
        ∧ s ∈ (handlerOutcome cfg p cfg.sender st
            ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
        ∧ onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
        ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
  classical
  intro st now elig offElig
  have hwin : 0 ≤ cfg.rateBound := by linarith
  have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
  obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
  have hle_now : ∀ x ∈ st.lastRetx j, x.2 + 3 * p.tick / 4 ≤ now := fun x hx => by
    rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
    · have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced y hy); linarith
    · linarith
  have hle_now' : ∀ x ∈ st.lastRetx j, x.2 ≤ now := fun x hx => by linarith [hle_now x hx]
  have hcool_st := card_onCooldown_le_of_paced htick hinv hle_now'
  have hzero_now : ((st.lastRetx j).filter fun e => decide (e.2 = now)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx hdec; have := hle_now x hx; have : x.2 = now := of_decide_eq_true hdec; linarith
  set q := retransmissionQueue st j miss with hq
  have hq_nd : q.Nodup := nodup_sortNat (List.nodup_dedup miss)
  have hq_pw : q.Pairwise (· < ·) := pairwise_lt_retransmissionQueue st j miss
  let pref := q.filter fun s => decide (s < b)
  let suf := q.filter fun s => !decide (s < b)
  have hq_split : q = pref ++ suf := by
    have haux : ∀ l : List ℕ, l.Pairwise (· < ·) →
        l = (l.filter fun s => decide (s < b)) ++ (l.filter fun s => !decide (s < b)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hpw
        obtain ⟨hx, hpw'⟩ := List.pairwise_cons.1 hpw
        by_cases hxb : x < b
        · simp only [List.filter_cons, decide_eq_true hxb, Bool.not_true, ↓reduceIte,
            Bool.false_eq_true, List.cons_append]
          exact congrArg (x :: ·) (ih hpw')
        · have hxs_ge : ∀ y ∈ xs, ¬ y < b := fun y hy => by have := hx y hy; omega
          have hf1 : (xs.filter fun s => decide (s < b)) = [] :=
            List.filter_eq_nil_iff.2 fun y hy => by simp [hxs_ge y hy]
          have hf2 : (xs.filter fun s => !decide (s < b)) = xs :=
            List.filter_eq_self.2 fun y hy => by simp [hxs_ge y hy]
          simp [decide_eq_false hxb, hf1, hf2]
    exact haux q hq_pw
  have hpref_nd : pref.Nodup := List.filter_sublist.nodup hq_nd
  have hoff_eq : (pref.filter fun s =>
        decide (onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
          ∧ ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).length = offElig.card := by
    have hnd_f : (pref.filter fun s =>
        decide (onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
          ∧ ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).Nodup :=
      List.filter_sublist.nodup hpref_nd
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1; ext s
    simp only [List.mem_toFinset, List.mem_filter, pref, q, retransmissionQueue, mem_sortNat,
      List.mem_dedup, decide_eq_true_eq, offElig, elig, Finset.mem_filter]
    tauto
  set step := retransmissionStep cfg p st j now with hstep
  set acc := pref.foldl step ([], st.lastRetx j) with hacc
  have hlen_ge : min p.arqBatchCap offElig.card ≤ acc.1.length := by
    have h1 := foldl_retransmissionStep_len_ge cfg p st j now hcap_big hcool_st pref
      ([], st.lastRetx j) hpref_nd (Nat.zero_le _) hinv.nodup_keys hinv.mono_time hle_now'
      (fun _ h => Or.inl h) (by rw [hzero_now]; exact Nat.zero_le _) (fun _ _ h => h)
    rwa [hoff_eq, List.length_nil, zero_add] at h1
  have hspec := foldl_retransmissionStep_spec cfg p st j now pref ([], st.lastRetx j)
    (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
  have hlen_le : acc.1.length ≤ p.arqBatchCap := hspec.1
  have hblocks : (acc.1.map retxSeqOf).Nodup
      ∧ (∀ x ∈ acc.1, x.1 = j ∧ x.2.1.lane = .audioRetx
          ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
          ∧ ∃ e ∈ st.cache, e.1 = retxSeqOf x ∧ now - e.2.2.1 ≤ p.maxLat)
      ∧ (∀ s ∈ acc.1.map retxSeqOf, s ∈ pref) := by
    have haux : ∀ (l : List ℕ), l.Nodup →
        ∀ (a0 : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
          (a0.1.map retxSeqOf).Nodup →
          (∀ x ∈ a0.1, x.1 = j ∧ x.2.1.lane = .audioRetx
            ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
            ∧ (∃ e ∈ st.cache, e.1 = retxSeqOf x ∧ now - e.2.2.1 ≤ p.maxLat)
            ∧ retxSeqOf x ∉ l) →
          let out := l.foldl step a0
          (out.1.map retxSeqOf).Nodup
            ∧ (∀ x ∈ out.1, x.1 = j ∧ x.2.1.lane = .audioRetx
                ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
                ∧ ∃ e ∈ st.cache, e.1 = retxSeqOf x ∧ now - e.2.2.1 ≤ p.maxLat)
            ∧ (∀ s ∈ out.1.map retxSeqOf, s ∈ a0.1.map retxSeqOf ∨ s ∈ l) := by
      intro l; induction l with
      | nil =>
        intro _ a0 hnd0 hall0
        exact ⟨hnd0, fun x hx => ⟨(hall0 x hx).1, (hall0 x hx).2.1, (hall0 x hx).2.2.1,
          (hall0 x hx).2.2.2.1⟩, fun _ h => Or.inl h⟩
      | cons u l ihl =>
        intro hndl a0 hnd0 hall0
        obtain ⟨hul, hndl'⟩ := List.nodup_cons.1 hndl
        rw [List.foldl_cons]
        have hstep_b : ((step a0 u).1.map retxSeqOf).Nodup
            ∧ (∀ x ∈ (step a0 u).1, x.1 = j ∧ x.2.1.lane = .audioRetx
                ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
                ∧ (∃ e ∈ st.cache, e.1 = retxSeqOf x ∧ now - e.2.2.1 ≤ p.maxLat)
                ∧ retxSeqOf x ∉ l)
            ∧ (∀ s ∈ (step a0 u).1.map retxSeqOf, s ∈ a0.1.map retxSeqOf ∨ s = u) := by
          dsimp only [step, retransmissionStep]; split_ifs
          · cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
            | none =>
              exact ⟨hnd0, fun x hx => ⟨(hall0 x hx).1, (hall0 x hx).2.1, (hall0 x hx).2.2.1,
                (hall0 x hx).2.2.2.1, fun hm => (hall0 x hx).2.2.2.2 (List.mem_cons_of_mem u hm)⟩,
                fun _ h => Or.inl h⟩
            | some e =>
              have hdec_e := List.find?_some hfind
              have hmem_e := List.mem_of_find?_eq_some hfind
              obtain ⟨he1, hlat_e⟩ := of_decide_eq_true hdec_e
              have hnot : u ∉ a0.1.map retxSeqOf := fun hm => by
                obtain ⟨x, hx, hxu⟩ := List.mem_map.1 hm
                exact (hall0 x hx).2.2.2.2 (hxu ▸ List.mem_cons_self)
              refine ⟨?_, ?_, ?_⟩
              · rw [List.map_append, List.map_singleton, retxSeqOf, he1]
                exact List.nodup_append.2 ⟨hnd0, List.nodup_singleton _, fun v hv w hw heq => by
                  rw [List.mem_singleton.1 hw] at heq
                  dsimp only [retxSeqOf] at heq
                  exact hnot (heq ▸ hv)⟩
              · intro x hx
                rcases List.mem_append.1 hx with h1 | h1
                · exact ⟨(hall0 x h1).1, (hall0 x h1).2.1, (hall0 x h1).2.2.1,
                    (hall0 x h1).2.2.2.1,
                    fun hm => (hall0 x h1).2.2.2.2 (List.mem_cons_of_mem u hm)⟩
                · rw [List.mem_singleton.1 h1]
                  exact ⟨rfl, rfl, by simp [retxSeqOf], ⟨e, hmem_e, rfl, hlat_e⟩,
                    by simpa [retxSeqOf, he1] using hul⟩
              · intro s hs
                rw [List.map_append, List.map_singleton, retxSeqOf, he1] at hs
                rcases List.mem_append.1 hs with h1 | h1
                · exact Or.inl h1
                · exact Or.inr (List.mem_singleton.1 h1)
          · exact ⟨hnd0, fun x hx => ⟨(hall0 x hx).1, (hall0 x hx).2.1, (hall0 x hx).2.2.1,
              (hall0 x hx).2.2.2.1, fun hm => (hall0 x hx).2.2.2.2 (List.mem_cons_of_mem u hm)⟩,
              fun _ h => Or.inl h⟩
        obtain ⟨r1, r2, r3⟩ := ihl hndl' (step a0 u) hstep_b.1 hstep_b.2.1
        refine ⟨r1, r2, fun s hs => ?_⟩
        rcases r3 s hs with h1 | h1
        · rcases hstep_b.2.2 s h1 with h2 | rfl
          · exact Or.inl h2
          · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem u h1)
    obtain ⟨r1, r2, r3⟩ := haux pref hpref_nd ([], st.lastRetx j) List.nodup_nil
      (fun _ h => absurd h List.not_mem_nil)
    exact ⟨r1, r2, fun s hs => (r3 s hs).resolve_left List.not_mem_nil⟩
  have hcool_out : ∀ x ∈ acc.1,
      onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf x) = false := by
    have haux : ∀ (l : List ℕ) (a0 : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        l.Nodup →
        a0.1.length ≤ p.arqBatchCap →
        (a0.2.map Prod.fst).Nodup →
        a0.2.Pairwise (fun a b => a.2 ≤ b.2) →
        (∀ z ∈ a0.2, z.2 ≤ now) →
        (∀ z ∈ a0.2, z ∈ st.lastRetx j ∨ z.2 = now) →
        (a0.2.filter fun e => decide (e.2 = now)).length ≤ a0.1.length →
        (∀ x ∈ a0.1, onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf x) = false) →
        (∀ s ∈ l, onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true →
          onRetxCooldown p.retxCooldown a0.2 now s = true) →
        ∀ x ∈ (l.foldl step a0).1,
          onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf x) = false := by
      intro l; induction l with
      | nil => intro _ _ _ _ _ _ _ _ ha _; exact ha
      | cons u l ihl =>
        intro a0 hndl hlen0 hnd2 hmono0 hle0 hsrc0 hcnt0 ha0 hcimp
        obtain ⟨-, hndl'⟩ := List.nodup_cons.1 hndl
        rw [List.foldl_cons]
        have hstep_c : (step a0 u).1.length ≤ p.arqBatchCap
            ∧ ((step a0 u).2.map Prod.fst).Nodup
            ∧ (step a0 u).2.Pairwise (fun a b => a.2 ≤ b.2)
            ∧ (∀ z ∈ (step a0 u).2, z.2 ≤ now)
            ∧ (∀ z ∈ (step a0 u).2, z ∈ st.lastRetx j ∨ z.2 = now)
            ∧ ((step a0 u).2.filter fun e => decide (e.2 = now)).length ≤ (step a0 u).1.length
            ∧ (∀ x ∈ (step a0 u).1,
                onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf x) = false)
            ∧ (∀ s ∈ l, onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true →
                onRetxCooldown p.retxCooldown (step a0 u).2 now s = true) := by
          dsimp only [step, retransmissionStep]; split_ifs with hc
          · cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
            | none =>
              exact ⟨hlen0, hnd2, hmono0, hle0, hsrc0, hcnt0, ha0,
                fun s hs h => hcimp s (List.mem_cons_of_mem u hs) h⟩
            | some e =>
              have hdec_e := List.find?_some hfind
              have he1 : e.1 = u := (of_decide_eq_true hdec_e).1
              have hcu : onRetxCooldown p.retxCooldown a0.2 now u = false := by
                have := hc.2; simp at this; exact this
              have hcu_st : onRetxCooldown p.retxCooldown (st.lastRetx j) now u = false := by
                cases hst_c : onRetxCooldown p.retxCooldown (st.lastRetx j) now u with
                | false => rfl
                | true =>
                  exact absurd (hcimp u List.mem_cons_self hst_c)
                    (by rw [hcu]; exact Bool.false_ne_true)
              obtain ⟨r1, -, r3, r4, r5⟩ := recordRetx_step_inv (p := p) (s := u) hnd2 hmono0 hle0
              refine ⟨by simp only [List.length_append, List.length_singleton]; omega, r1, r3,
                fun z hz => by rcases r4 z hz with h1 | rfl; exact hle0 z h1; exact le_rfl,
                fun z hz => by rcases r4 z hz with h1 | rfl; exact hsrc0 z h1; exact Or.inr rfl,
                by simp only [List.length_append, List.length_singleton]; omega,
                fun x hx => by
                  rcases List.mem_append.1 hx with h1 | h1
                  · exact ha0 x h1
                  · rw [List.mem_singleton.1 h1]; simpa [retxSeqOf, he1] using hcu_st,
                fun s hs hcs => ?_⟩
              obtain ⟨e', he', hdec'⟩ := List.any_eq_true.1
                (hcimp s (List.mem_cons_of_mem u hs) hcs)
              obtain ⟨rfl, hcd'⟩ := of_decide_eq_true hdec'
              by_cases hsu : e'.1 = u
              · rw [hsu] at hcs; rw [hcu_st] at hcs; exact Bool.noConfusion hcs
              · set f := a0.2.filter fun z => !decide (z.1 = u)
                have hmem_f : e' ∈ f := List.mem_filter.2 ⟨he', by simp [hsu]⟩
                have hmono_f : f.Pairwise (fun a b => a.2 ≤ b.2) :=
                  hmono0.sublist List.filter_sublist
                have hle_f : ∀ z ∈ f, z.2 ≤ now := fun z hz => hle0 z (List.mem_filter.1 hz).1
                have hlen_cd : (f.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length
                    ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                      + a0.1.length := by
                  have hsub_cd : (f.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length
                      ≤ (a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length :=
                    (List.filter_sublist.filter _).length_le
                  have hsplit_len :
                      (a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length
                      ≤ ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                          fun z => decide (z ∈ st.lastRetx j)).length
                        + ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                          fun z => decide (z.2 = now)).length := by
                    have haux2 : ∀ (xs : List (ℕ × ℝ)), (∀ z ∈ xs, z ∈ st.lastRetx j ∨ z.2 = now) →
                        xs.length ≤ (xs.filter fun z => decide (z ∈ st.lastRetx j)).length
                          + (xs.filter fun z => decide (z.2 = now)).length := by
                      intro xs; induction xs with
                      | nil => intro _; simp
                      | cons y ys ihy =>
                        intro hys
                        have htail := ihy fun z hz => hys z (List.mem_cons_of_mem y hz)
                        rcases hys y List.mem_cons_self with h1 | h1
                        · simp only [List.length_cons, List.filter_cons, decide_eq_true h1,
                            ↓reduceIte]
                          split_ifs <;> simp <;> omega
                        · simp only [List.length_cons, List.filter_cons, decide_eq_true h1,
                            ↓reduceIte]
                          split_ifs <;> simp <;> omega
                    exact haux2 _ fun z hz => hsrc0 z (List.mem_filter.1 hz).1
                  have hpart1 : ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                        fun z => decide (z ∈ st.lastRetx j)).length
                      ≤ ((st.lastRetx j).filter fun z =>
                          decide (now - z.2 ≤ p.retxCooldown)).length := by
                    have hnd_a : ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                        fun z => decide (z ∈ st.lastRetx j)).Nodup :=
                      List.Nodup.of_map Prod.fst
                        (((List.filter_sublist.trans List.filter_sublist).map Prod.fst).nodup hnd2)
                    have hsub_st :
                        ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                          fun z => decide (z ∈ st.lastRetx j)).toFinset
                        ⊆ ((st.lastRetx j).filter fun z =>
                          decide (now - z.2 ≤ p.retxCooldown)).toFinset := by
                      intro z hz
                      rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hz
                      rw [List.mem_toFinset, List.mem_filter]
                      exact ⟨of_decide_eq_true hz.2, hz.1.2⟩
                    calc _ = ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                              fun z => decide (z ∈ st.lastRetx j)).toFinset.card :=
                            (List.toFinset_card_of_nodup hnd_a).symm
                      _ ≤ ((st.lastRetx j).filter fun z =>
                              decide (now - z.2 ≤ p.retxCooldown)).toFinset.card :=
                            Finset.card_le_card hsub_st
                      _ ≤ ((st.lastRetx j).filter fun z =>
                              decide (now - z.2 ≤ p.retxCooldown)).length := List.toFinset_card_le _
                  have hpart2 : ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                        fun z => decide (z.2 = now)).length ≤ a0.1.length := by
                    have hsub2 : ((a0.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                          fun z => decide (z.2 = now)).Sublist
                        (a0.2.filter fun z => decide (z.2 = now)) := by
                      rw [List.filter_comm]; exact List.filter_sublist
                    exact hsub2.length_le.trans hcnt0
                  have hcool_st' :
                      ((st.lastRetx j).filter fun e => decide (now - e.2 ≤ p.retxCooldown)).length
                      ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap :=
                    hcool_st
                  omega
                have hmem_pb : e' ∈ pushBounded p.cacheCap (u, now) f := by
                  refine mem_pushBounded_of_tail hmem_f fun pre post hf_eq => ?_
                  have hpw_pp : (pre ++ e' :: post).Pairwise (fun a b => a.2 ≤ b.2) := by
                    rw [← hf_eq]; exact hmono_f
                  have hpost_cd : ∀ z ∈ e' :: post, now - z.2 ≤ p.retxCooldown := fun z hz => by
                    rcases List.mem_cons.1 hz with rfl | hz'
                    · exact hcd'
                    · have hpair := (List.pairwise_append.1 hpw_pp).2.1
                      have hge : e'.2 ≤ z.2 := (List.pairwise_cons.1 hpair).1 z hz'
                      linarith
                  have hsub_ep : (e' :: post).Sublist f := by
                    rw [hf_eq]; exact List.sublist_append_right pre (e' :: post)
                  have hfilt_ep : ((e' :: post).filter fun z => decide (now - z.2 ≤ p.retxCooldown))
                      = e' :: post :=
                    List.filter_eq_self.2 fun z hz => decide_eq_true (hpost_cd z hz)
                  have hlen_post : post.length + 1
                      ≤ (f.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length := by
                    calc post.length + 1 = (e' :: post).length := by simp
                      _ = ((e' :: post).filter fun z =>
                            decide (now - z.2 ≤ p.retxCooldown)).length := by rw [hfilt_ep]
                      _ ≤ _ := (hsub_ep.filter _).length_le
                  have hcb_ge : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                      + p.arqBatchCap ≤ p.cacheCap := by
                    have : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap
                        = (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                          + p.arqBatchCap := by ring
                    omega
                  omega
                exact List.any_eq_true.2 ⟨e', hmem_pb, decide_eq_true ⟨rfl, hcd'⟩⟩
          · exact ⟨hlen0, hnd2, hmono0, hle0, hsrc0, hcnt0, ha0,
              fun s hs h => hcimp s (List.mem_cons_of_mem u hs) h⟩
        exact ihl (step a0 u) hndl' hstep_c.1 hstep_c.2.1 hstep_c.2.2.1 hstep_c.2.2.2.1
          hstep_c.2.2.2.2.1 hstep_c.2.2.2.2.2.1 hstep_c.2.2.2.2.2.2.1 hstep_c.2.2.2.2.2.2.2
    exact haux pref ([], st.lastRetx j) hpref_nd (Nat.zero_le _) hinv.nodup_keys hinv.mono_time
      hle_now' (fun _ h => Or.inl h) (by rw [hzero_now]; exact Nat.zero_le _)
      (fun _ h => absurd h List.not_mem_nil) (fun _ _ h => h)
  -- Connect `acc.1` to `handlerOutcome.audio` and `sendsAt`.
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
  have hp1 : arqPaced p st1 j now = true := by dsimp only [st1, st0]; split_ifs <;> exact hpaced
  have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
  have hstep1 : retransmissionStep cfg p st1 j now = step := by
    dsimp only [st1, st0, step]; split_ifs <;> rfl
  have hq1 : retransmissionQueue st1 j miss = q := by
    dsimp only [st1, st0, q]; split_ifs <;> rfl
  set o := handlerOutcome cfg p cfg.sender st
    ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩ with ho
  have haudio : o.audio = (q.foldl step ([], st.lastRetx j)).1 := by
    rw [ho]; unfold handlerOutcome stepReceived; dsimp only
    rw [ite_eq_left rfl, receiveFeedback_audio cfg p j st1 now ep miss stats, hp1]
    simp only [↓reduceIte, hq1, hstep1, hlr1]
  obtain ⟨Ltail, hLtail, -⟩ := foldl_retransmissionStep_append cfg p st j now suf acc
  have haudio_split : o.audio = acc.1 ++ Ltail := by
    rw [haudio, hq_split, List.foldl_append]; exact hLtail
  have hroom := always_hasRoom_audioRetx cfg p htick hwin w la j n now hpaced le_rfl hmsg hfr
  set S : Finset ℕ := (acc.1.map retxSeqOf).toFinset
  have hScard : S.card = acc.1.length := by
    rw [List.toFinset_card_of_nodup hblocks.1, List.length_map]
  refine ⟨S, by omega, by omega, fun s hs => ?_⟩
  · have hs_mem : s ∈ acc.1.map retxSeqOf := List.mem_toFinset.1 hs
    have hs_pref : s ∈ pref := hblocks.2.2 s hs_mem
    have hs_filt := List.mem_filter.1 hs_pref
    have hs_lt : s < b := of_decide_eq_true hs_filt.2
    have hs_miss : s ∈ miss := by
      have := hs_filt.1; rwa [hq, retransmissionQueue, mem_sortNat, List.mem_dedup] at this
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs_mem
    obtain ⟨hx_j, hx_lane, hx_sym, hx_cache⟩ := hblocks.2.1 x hx
    refine ⟨hs_lt, hs_miss, hx_cache, ?_, hcool_out x hx, ?_⟩
    · rw [haudio_split, List.map_append]; exact List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    · set g : H × Msg H R ℝ × ℕ × ℕ → H × Msg H R ℝ × Option (ℕ × ℕ) :=
        fun a => (a.1, a.2.1, some a.2.2) with hg
      have hctrl : o.ctrl = [] := by
        rw [ho]; unfold handlerOutcome stepReceived; simp only [↓reduceIte]
      have hcands : handlerCands cfg cfg.sender o = acc.1.map g ++ Ltail.map g := by
        rw [handlerCands, ite_eq_left rfl, hctrl, List.map_nil, List.append_nil, haudio_split,
          List.map_append]
      have hgx :
          g x = (j, x.2.1, some (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))) := by
        dsimp only [g]; rw [hx_j, hx_sym]
      have hsend_step : g x ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
          ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).2.sends := by
        change g x ∈ ((handlerCands cfg cfg.sender o).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) (o.state.log, [])).2
        rw [hcands, List.foldl_append, show o.state.log = st.log from handlerOutcome_log cfg p
          cfg.sender st _]
        refine foldl_gateStep_mem _ _ (foldl_gateStep_mem_of_room _ _
          (List.mem_map.2 ⟨x, hx, rfl⟩) ?_ ?_)
        · refine (Nat.add_le_add_left ((List.length_filter_le _ _).trans
            (show (acc.1.map g).length ≤ p.arqBatchCap by
              rw [List.length_map]; exact hlen_le)) _).trans ?_
          rw [show (g x).2.1.lane = .audioRetx from hx_lane, show (g x).1 = j from hx_j]
          exact hroom.1
        · rw [show (g x).2.1.lane = .audioRetx from hx_lane, show (g x).1 = j from hx_j]
          refine (Nat.add_le_add_left ?_ _).trans hroom.2
          refine (List.sum_le_length_nsmul _ cfg.capBlock fun z hz => ?_).trans ?_
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
            obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
            simp [hg, sendCost]
          · rw [smul_eq_mul, List.length_map]
            exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
              (by rw [List.length_map]; exact hlen_le))
      refine ⟨x.2.1, ?_⟩
      rw [sendsAt_adaptive cfg p w la hat]
      refine List.mem_map.2 ⟨g x, hsend_step, ?_⟩
      rw [hgx]

/-- **Backward full-batch emission (`retx_full_batch_of_ge_thresh`):**
at a sender-paced feedback step `n` from `j ≠ cfg.sender` where at least
`(⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1) * p.arqBatchCap + p.arqBatchCap` distinct blocks
`s < b` in `miss` are fresh in `st.cache`, and `.audioRetx` has deterministic room, `cfg.sender`
emits a full batch `S` of `p.arqBatchCap` distinct blocks `s < b` in `miss` (each off cooldown). -/
theorem retx_full_batch_of_ge_thresh (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound)
    (w : World H R) (la : ℕ+) {j : H}
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    {n ep b : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hpaced : arqPaced p (hostAt cfg p w la n cfg.sender) j
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true)
    (hthresh : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap + p.arqBatchCap
      ≤ (miss.toFinset.filter fun s => s < b ∧
          ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s ∧
            (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) - e.2.2.1
              ≤ p.maxLat).card) :
    ∃ S : Finset ℕ, S.card = p.arqBatchCap ∧
      ∀ s ∈ S, s < b ∧ s ∈ miss
        ∧ s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
              .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
        ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
            ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) s = false
        ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
  classical
  set st := hostAt cfg p w la n cfg.sender
  set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
  obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
  have hle_now' : ∀ x ∈ st.lastRetx j, x.2 ≤ now := fun x hx => by
    rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
    · have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced y hy); linarith
    · linarith
  let elig : Finset ℕ := miss.toFinset.filter fun s => s < b ∧
    ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
  let offElig : Finset ℕ := elig.filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
  have hcool_card : (elig.filter fun s =>
      onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true).card
      ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap :=
    card_blocks_onCooldown_le htick hinv hle_now' elig
  have hoff_card : p.arqBatchCap ≤ offElig.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := elig)
      (p := fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true)
    have h2 : (elig.filter fun s => ¬ onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true)
        = offElig := by
      ext s; simp only [Finset.mem_filter, offElig, Bool.not_eq_true]
    rw [h2] at h1
    have hthresh' : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
        + p.arqBatchCap ≤ elig.card := hthresh
    omega
  obtain ⟨S, hSge, hSle, hSspec⟩ :=
    retx_batch_ge_min_offCooldown cfg p htick hpace_win w la hmsg hfr hcap_big (b := b) hat hpaced
  have hSge' : min p.arqBatchCap offElig.card ≤ S.card := hSge
  refine ⟨S, by omega, fun s hs => ?_⟩
  obtain ⟨h1, h2, -, h3, h4, h5⟩ := hSspec s hs
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Combined backward + forward paced-ARQ busy-period conservation (`arq_backFwd_conservation`):**
for any finset `C_clean` of feedback steps on `cfg.sender` from `j ≠ cfg.sender` pairwise separated
by `> 3 * p.tick / 4` on `cfg.sender`'s clock, let `φ : C_clean → ℕ` be the injection into paced
feedback steps (`exists_paced_bursts_of_clean_feedbacks`). Partition `C_clean` into:
- `C_bad_rev`: steps whose paced partner `φ m` lies in `B_rev` (late reverse feedback),
- `C_bc`: steps whose paced partner `φ m` has `b` on cooldown or emits `b` (covered by `E_b`
  within `p.retxCooldown + 3 * p.tick / 4`, contributing at most `(c_cd + 1) * E_b.card` steps of
  `C_clean`),
- `C_old`: remaining steps, where every `φ m` satisfies either the forward `b ∈ miss` condition or
  the backward `Q_thresh` condition, hence emits a full batch of `p.arqBatchCap` distinct blocks
  `s < b` in `U` with exact clean multiplicity `c_dup = 1` (`retx_clean_card_le_one`).

Then:
`p.arqBatchCap * C_clean.card ≤ U.card + W_older.card + p.arqBatchCap * B_rev.card
  + (⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 2) * p.arqBatchCap * E_b.card`. -/
theorem arq_backFwd_conservation (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound)
    (hcb : 0 < cfg.capBlock) (w : World H R) (la : ℕ+) {j : H} (hj : j ≠ cfg.sender)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    {rateHi D_fwd D_rev : ℝ} (hrate : 0 ≤ rateHi)
    (hclk : ∀ t₁ t₂, t₁ ≤ t₂ →
      (w.clock cfg.sender).read t₂ - (w.clock cfg.sender).read t₁ ≤ rateHi * (t₂ - t₁))
    (hcd_cover : rateHi * (D_fwd + D_rev) ≤ p.retxCooldown)
    {b : ℕ} {C_clean E_b U : Finset ℕ} {W_older : Finset (ℕ × ℕ)} {P_rev : ℕ → ℕ → Prop}
    (hC_fb : ∀ m ∈ C_clean, ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp))
    (hC_sep : ∀ m₁ ∈ C_clean, ∀ m₂ ∈ C_clean, m₁ < m₂ →
      3 * p.tick / 4 < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₁))
    (hPaced_info : ∀ m ∈ C_clean, ∀ n ≤ m,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      arqPaced p (hostAt cfg p w la n cfg.sender) j
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true →
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) →
      ¬ P_rev m n →
      ∃ ep miss stats cs br stp n_fb,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
        ∧ miss = (hostAt cfg p w la n_fb j).missing
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n
            - (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ D_rev
        ∧ (∀ s ∈ miss, s < b →
            (∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s
              ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                  - e.2.2.1 ≤ p.maxLat) → s ∈ U)
        ∧ ((b ∈ miss ∧ ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b
              ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                  - e.2.2.1 ≤ p.maxLat)
          ∨ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap + p.arqBatchCap
              ≤ (miss.toFinset.filter fun s => s < b ∧
                  ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s ∧
                    (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                      - e.2.2.1 ≤ p.maxLat).card))
    (hEb_cover : ∀ n,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      (onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
        ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      (∃ m ∈ C_clean, n ≤ m ∧
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) →
      ∃ n_b ∈ E_b,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown)
    (hclean : ∀ n, ∀ s ∈ U, (n, s) ∉ W_older →
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      (∃ m ∈ C_clean, n ≤ m ∧
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) →
      (∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      ∃ n_arr orig seq first capRead tgtLat fresh info cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
          (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
        ∧ s * cfg.capBlock ∈ br
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_arr
            ≤ (adaptiveCodedSolution cfg p).eventTime w la n + D_fwd) :
    ∃ C_bad ⊆ C_clean,
      (∀ m ∈ C_bad, ∃ n ≤ m,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ∧ (∃ ep miss stats cs br stp,
            HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
              (.received j (.feedback ep miss stats, cs) br stp))
        ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
            ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
        ∧ P_rev m n)
      ∧ p.arqBatchCap * C_clean.card
          ≤ U.card + W_older.card + p.arqBatchCap * C_bad.card
            + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap * E_b.card := by
  classical
  have hwin : 0 ≤ cfg.rateBound := by linarith
  set δ : ℝ := 3 * p.tick / 4 with hδ_def
  have hδ : 0 < δ := by linarith
  set c_cd : ℕ := Nat.floor (p.retxCooldown / δ) + 1 with hccd_def
  obtain ⟨φ, hφ_inj, hφ_spec⟩ :=
    exists_paced_bursts_of_clean_feedbacks cfg p htick w la j hC_fb hC_sep
  let isBCool : ℕ → Prop := fun n =>
    onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
      ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender
  let C_bad := C_clean.filter fun m => P_rev m (φ m)
  let C_good := C_clean.filter fun m => ¬ P_rev m (φ m)
  let C_bc := C_good.filter fun m => isBCool (φ m)
  let C_old := C_good.filter fun m => ¬ isBCool (φ m)
  have hcard_split : C_clean.card = C_bad.card + C_bc.card + C_old.card := by
    have h1 : C_clean.card = C_bad.card + C_good.card := by
      have h := Finset.card_filter_add_card_filter_not (s := C_clean) (p := fun m => P_rev m (φ m))
      exact h.symm
    have h2 : C_good.card = C_bc.card + C_old.card := by
      have h := Finset.card_filter_add_card_filter_not (s := C_good) (p := fun m => isBCool (φ m))
      exact h.symm
    omega
  -- Part 1: `C_bad ⊆ C_clean` with `φ m` witnessing `P_rev m (φ m)`.
  have hCbad_sub : C_bad ⊆ C_clean := Finset.filter_subset _ _
  have hCbad_spec : ∀ m ∈ C_bad, ∃ n ≤ m,
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      ∧ (∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp))
      ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
      ∧ P_rev m n := fun m hm => by
    have hCm := (Finset.mem_filter.1 hm).1
    have hsp := hφ_spec m hCm
    exact ⟨φ m, hsp.1, hsp.2.2.2.1, hsp.2.1, hsp.2.2.1, (Finset.mem_filter.1 hm).2⟩
  -- Part 2: `C_bc.card ≤ (c_cd + 1) * E_b.card` via `card_spaced_timestamps_le` on `C_clean`.
  have hCbc_le : C_bc.card ≤ (c_cd + 1) * E_b.card := by
    let readAt : ℕ → ℝ := fun n =>
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    have hcov : C_bc ⊆ E_b.biUnion fun n_b =>
        C_clean.filter fun m => readAt n_b ≤ readAt m
          ∧ readAt m - readAt n_b ≤ p.retxCooldown + δ := by
      intro m hm
      have hgm := (Finset.mem_filter.1 hm).1
      have hCm := (Finset.mem_filter.1 hgm).1
      have hbc := (Finset.mem_filter.1 hm).2
      have hsp := hφ_spec m hCm
      obtain ⟨n_b, hnb, h1, h2⟩ := hEb_cover (φ m) hsp.2.1 hbc ⟨m, hCm, hsp.1, hsp.2.2.2.1⟩
      exact Finset.mem_biUnion.2 ⟨n_b, hnb, Finset.mem_filter.2
        ⟨hCm, h1.trans hsp.2.2.2.2, by dsimp only [readAt, δ] at *; linarith [hsp.2.2.2.1]⟩⟩
    have hfiber : ∀ n_b ∈ E_b,
        (C_clean.filter fun m => readAt n_b ≤ readAt m
          ∧ readAt m - readAt n_b ≤ p.retxCooldown + δ).card ≤ c_cd + 1 := by
      intro n_b _
      let F := C_clean.filter fun m => readAt n_b ≤ readAt m
        ∧ readAt m - readAt n_b ≤ p.retxCooldown + δ
      have hinj : Set.InjOn readAt F := fun m₁ hm₁ m₂ hm₂ heq => by
        by_contra hne
        wlog hlt : m₁ < m₂ generalizing m₁ m₂
        · exact this m₂ hm₂ m₁ hm₁ heq.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
        have hsp := hC_sep m₁ (Finset.mem_filter.1 hm₁).1 m₂ (Finset.mem_filter.1 hm₂).1 hlt
        dsimp only [readAt] at heq; linarith
      rw [← Finset.card_image_of_injOn hinj]
      have hD : p.retxCooldown + δ < ((c_cd + 1 : ℕ) : ℝ) * δ := by
        have h1 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (p.retxCooldown / δ))
        push_cast [hccd_def]; linarith
      refine card_spaced_timestamps_le (lo := readAt n_b) (D := p.retxCooldown + δ) hδ hD
        (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ hlt => ?_)
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hm
        exact ⟨h1, by linarith⟩
      · obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.1 ht₁
        obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.1 ht₂
        have hlt_m : m₁ < m₂ := by
          by_contra hge
          have hm := (w.clock cfg.sender).strictMono.monotone
            (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge))
          dsimp only [readAt] at hlt; linarith
        exact (hC_sep m₁ (Finset.mem_filter.1 hm₁).1 m₂ (Finset.mem_filter.1 hm₂).1 hlt_m).le
    calc C_bc.card
        ≤ (E_b.biUnion fun n_b => C_clean.filter fun m => readAt n_b ≤ readAt m
            ∧ readAt m - readAt n_b ≤ p.retxCooldown + δ).card := Finset.card_le_card hcov
      _ ≤ ∑ n_b ∈ E_b, (C_clean.filter fun m => readAt n_b ≤ readAt m
            ∧ readAt m - readAt n_b ≤ p.retxCooldown + δ).card := Finset.card_biUnion_le
      _ ≤ ∑ _n_b ∈ E_b, (c_cd + 1) := Finset.sum_le_sum hfiber
      _ = (c_cd + 1) * E_b.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Part 3: Map `C_old` injectively to `R_old := C_old.image φ`, each emitting a full batch in `U`.
  let R_old := C_old.image φ
  have hRold_card : R_old.card = C_old.card :=
    Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq =>
      hφ_inj (Finset.mem_filter.1 (Finset.mem_filter.1 hm₁).1).1
        (Finset.mem_filter.1 (Finset.mem_filter.1 hm₂).1).1 heq
  have hbatch_ex : ∀ n ∈ R_old, ∃ S : Finset ℕ, S.card = p.arqBatchCap ∧ S ⊆ U ∧
      ∃ ep miss stats cs br stp n_fb,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
        ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
            ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
        ∧ miss = (hostAt cfg p w la n_fb j).missing
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n
            - (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ D_rev
        ∧ (∃ m ∈ C_clean, n ≤ m ∧
            (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - δ
              < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n))
        ∧ ∀ s ∈ S,
            s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
                ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
                  .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
            ∧ s ∈ miss
            ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
                ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) s
                = false
            ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
                (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
                ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
    intro n hn
    obtain ⟨m, hm_old, rfl⟩ := Finset.mem_image.1 hn
    have hm_good := (Finset.mem_filter.1 hm_old).1
    have hnot_bc : ¬ isBCool (φ m) := (Finset.mem_filter.1 hm_old).2
    have hCm : m ∈ C_clean := (Finset.mem_filter.1 hm_good).1
    have hnot_Brev : ¬ P_rev m (φ m) := (Finset.mem_filter.1 hm_good).2
    have hsp := hφ_spec m hCm
    obtain ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hmiss_eq, hrev, hU_sub, hcase⟩ :=
      hPaced_info m hCm (φ m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hnot_Brev
    set st := hostAt cfg p w la (φ m) cfg.sender
    set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (φ m))
    rcases hcase with ⟨hb_miss, hb_cache⟩ | hthresh
    · -- Forward case: apply `arq_busyPeriod_conservation`? Directly `retx_sent_or_older_batch`!
      have hcool_b : onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false :=
        Bool.eq_false_iff.2 fun ht => hnot_bc (Or.inl ht)
      have hroom := always_hasRoom_audioRetx cfg p htick hwin w la j (φ m) now hsp.2.2.1 le_rfl
        hmsg hfr
      rcases retx_sent_or_older_batch hb_miss hb_cache hcool_b hsp.2.2.1 hroom with
        ⟨msg, hmsg_b⟩ | ⟨S, hSc, hS⟩
      · exfalso; apply hnot_bc; right
        refine ⟨msg, ?_⟩
        rw [sendsAt_adaptive cfg p w la hat]
        exact List.mem_map.2 ⟨_, hmsg_b, rfl⟩
      · -- Extract `s ∈ audio.map retxSeqOf`, `onRetxCooldown = false`, and `s ∈ U` (cached & fresh)
        set e : HostEvent H R ℝ :=
          ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩
        have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
          dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
        set st0 := if st.ticking then st else { st with epochStart := now }
        set st1 : HostState H R ℝ :=
          { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
        have hp1 : arqPaced p st1 j now = true := by
          dsimp only [st1, st0]; split_ifs <;> exact hsp.2.2.1
        have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
        have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
          dsimp only [st1, st0]; split_ifs <;> rfl
        have haud_eq : (handlerOutcome cfg p cfg.sender st e).audio
            = ((retransmissionQueue st j miss).foldl
                (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
          dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
          rw [receiveFeedback_audio cfg p j st1 now ep miss stats, hp1]
          simp only [↓reduceIte, hlr1, hstep1]; rfl
        have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr (φ m)
        obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
        have hle_now : ∀ x ∈ st.lastRetx j, x.2 + 3 * p.tick / 4 ≤ now := fun x hx => by
          rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
          · have h1 := of_decide_eq_true (List.all_eq_true.1 hsp.2.2.1 y hy); linarith
          · linarith
        have hle_now' : ∀ x ∈ st.lastRetx j, x.2 ≤ now := fun x hx => by linarith [hle_now x hx]
        have hcool_st := card_onCooldown_le_of_paced htick hinv hle_now'
        have hzero_now : ((st.lastRetx j).filter fun x => decide (x.2 = now)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx hdec
          have := hle_now x hx; have : x.2 = now := of_decide_eq_true hdec; linarith
        have haud_props : ∀ a ∈ (handlerOutcome cfg p cfg.sender st e).audio,
            onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf a) = false
            ∧ a.2.2 = (retxSeqOf a / (p.fecK : ℕ), retxSeqOf a % (p.fecK : ℕ))
            ∧ ∃ ce ∈ st.cache, ce.1 = retxSeqOf a ∧ now - ce.2.2.1 ≤ p.maxLat := by
          rw [haud_eq]
          have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
              q.Nodup →
              acc.1.length ≤ p.arqBatchCap →
              (acc.2.map Prod.fst).Nodup →
              acc.2.Pairwise (fun a b => a.2 ≤ b.2) →
              (∀ z ∈ acc.2, z.2 ≤ now) →
              (∀ z ∈ acc.2, z ∈ st.lastRetx j ∨ z.2 = now) →
              (acc.2.filter fun e => decide (e.2 = now)).length ≤ acc.1.length →
              (∀ a ∈ acc.1,
                onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf a) = false
                ∧ a.2.2 = (retxSeqOf a / (p.fecK : ℕ), retxSeqOf a % (p.fecK : ℕ))
                ∧ ∃ ce ∈ st.cache, ce.1 = retxSeqOf a ∧ now - ce.2.2.1 ≤ p.maxLat) →
              (∀ v ∈ q, onRetxCooldown p.retxCooldown (st.lastRetx j) now v = true →
                onRetxCooldown p.retxCooldown acc.2 now v = true) →
              ∀ a ∈ (q.foldl (retransmissionStep cfg p st j now) acc).1,
                onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf a) = false
                ∧ a.2.2 = (retxSeqOf a / (p.fecK : ℕ), retxSeqOf a % (p.fecK : ℕ))
                ∧ ∃ ce ∈ st.cache, ce.1 = retxSeqOf a ∧ now - ce.2.2.1 ≤ p.maxLat := by
            intro q; induction q with
            | nil => intro _ _ _ _ _ _ _ _ ha _; exact ha
            | cons u q ihq =>
              intro acc hndq hlen hnd2 hmono hle0 hsrc0 hcnt0 ha0 hcimp
              obtain ⟨-, hndq'⟩ := List.nodup_cons.1 hndq
              rw [List.foldl_cons]
              set acc' := retransmissionStep cfg p st j now acc u
              have hstep_p : acc'.1.length ≤ p.arqBatchCap
                  ∧ (acc'.2.map Prod.fst).Nodup
                  ∧ acc'.2.Pairwise (fun a b => a.2 ≤ b.2)
                  ∧ (∀ z ∈ acc'.2, z.2 ≤ now)
                  ∧ (∀ z ∈ acc'.2, z ∈ st.lastRetx j ∨ z.2 = now)
                  ∧ (acc'.2.filter fun e => decide (e.2 = now)).length ≤ acc'.1.length
                  ∧ (∀ a ∈ acc'.1,
                      onRetxCooldown p.retxCooldown (st.lastRetx j) now (retxSeqOf a) = false
                      ∧ a.2.2 = (retxSeqOf a / (p.fecK : ℕ), retxSeqOf a % (p.fecK : ℕ))
                      ∧ ∃ ce ∈ st.cache, ce.1 = retxSeqOf a ∧ now - ce.2.2.1 ≤ p.maxLat)
                  ∧ (∀ v ∈ q, onRetxCooldown p.retxCooldown (st.lastRetx j) now v = true →
                      onRetxCooldown p.retxCooldown acc'.2 now v = true) := by
                dsimp only [acc', retransmissionStep]; split_ifs with hc
                · cases hfind : st.cache.find? fun ce =>
                      decide (ce.1 = u ∧ now - ce.2.2.1 ≤ p.maxLat) with
                  | none =>
                    exact ⟨hlen, hnd2, hmono, hle0, hsrc0, hcnt0, ha0,
                      fun v hv h => hcimp v (List.mem_cons_of_mem u hv) h⟩
                  | some ce =>
                    have hce_mem : ce ∈ st.cache := List.mem_of_find?_eq_some hfind
                    have hdec_ce := List.find?_some hfind
                    obtain ⟨hce1, hcelat⟩ := of_decide_eq_true hdec_ce
                    have hcu : onRetxCooldown p.retxCooldown acc.2 now u = false := by
                      have := hc.2; simp at this; exact this
                    have hcu_st : onRetxCooldown p.retxCooldown (st.lastRetx j) now u = false := by
                      cases hst_c : onRetxCooldown p.retxCooldown (st.lastRetx j) now u with
                      | false => rfl
                      | true =>
                        exact absurd (hcimp u List.mem_cons_self hst_c)
                          (by rw [hcu]; exact Bool.false_ne_true)
                    obtain ⟨r1, -, r3, r4, r5⟩ :=
                      recordRetx_step_inv (p := p) (s := u) hnd2 hmono hle0
                    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, r1, r3,
                      fun z hz => by rcases r4 z hz with h1 | rfl; exact hle0 z h1; exact le_rfl,
                      fun z hz => by
                        rcases r4 z hz with h1 | rfl; exact hsrc0 z h1; exact Or.inr rfl,
                      by simp only [List.length_append, List.length_singleton]; omega,
                      fun a ha => by
                        rcases List.mem_append.1 ha with h1 | h1
                        · exact ha0 a h1
                        · rw [List.mem_singleton.1 h1]
                          exact ⟨by simpa [retxSeqOf, hce1] using hcu_st,
                            by simp [retxSeqOf], ⟨ce, hce_mem, by simp [retxSeqOf], hcelat⟩⟩,
                      fun v hv hcv => ?_⟩
                    obtain ⟨e', he', hdec'⟩ := List.any_eq_true.1
                      (hcimp v (List.mem_cons_of_mem u hv) hcv)
                    obtain ⟨rfl, hcd'⟩ := of_decide_eq_true hdec'
                    by_cases hvu : e'.1 = u
                    · rw [hvu] at hcv; rw [hcu_st] at hcv; exact Bool.noConfusion hcv
                    · set f := acc.2.filter fun z => !decide (z.1 = u)
                      have hmem_f : e' ∈ f := List.mem_filter.2 ⟨he', by simp [hvu]⟩
                      have hmono_f : f.Pairwise (fun a b => a.2 ≤ b.2) :=
                        hmono.sublist List.filter_sublist
                      have hlen_cd : (f.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length
                          ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                            + acc.1.length := by
                        have hsub_cd :
                            (f.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length
                            ≤ (acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length :=
                          (List.filter_sublist.filter _).length_le
                        have hsplit_len :
                            (acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length
                            ≤ ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                                fun z => decide (z ∈ st.lastRetx j)).length
                              + ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                                fun z => decide (z.2 = now)).length := by
                          have haux2 : ∀ (xs : List (ℕ × ℝ)),
                              (∀ z ∈ xs, z ∈ st.lastRetx j ∨ z.2 = now) →
                              xs.length ≤ (xs.filter fun z => decide (z ∈ st.lastRetx j)).length
                                + (xs.filter fun z => decide (z.2 = now)).length := by
                            intro xs; induction xs with
                            | nil => intro _; simp
                            | cons y ys ihy =>
                              intro hys
                              have htail := ihy fun z hz => hys z (List.mem_cons_of_mem y hz)
                              rcases hys y List.mem_cons_self with h1 | h1
                              · simp only [List.length_cons, List.filter_cons, decide_eq_true h1,
                                  ↓reduceIte]
                                split_ifs <;> simp <;> omega
                              · simp only [List.length_cons, List.filter_cons, decide_eq_true h1,
                                  ↓reduceIte]
                                split_ifs <;> simp <;> omega
                          exact haux2 _ fun z hz => hsrc0 z (List.mem_filter.1 hz).1
                        have hpart1 :
                            ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                              fun z => decide (z ∈ st.lastRetx j)).length
                            ≤ ((st.lastRetx j).filter fun z =>
                              decide (now - z.2 ≤ p.retxCooldown)).length := by
                          have hnd_a :
                              ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                                fun z => decide (z ∈ st.lastRetx j)).Nodup :=
                            List.Nodup.of_map Prod.fst
                              (((List.filter_sublist.trans List.filter_sublist).map Prod.fst).nodup
                                hnd2)
                          have hsub_st :
                              ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                                fun z => decide (z ∈ st.lastRetx j)).toFinset
                              ⊆ ((st.lastRetx j).filter fun z =>
                                decide (now - z.2 ≤ p.retxCooldown)).toFinset := by
                            intro z hz
                            rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hz
                            rw [List.mem_toFinset, List.mem_filter]
                            exact ⟨of_decide_eq_true hz.2, hz.1.2⟩
                          calc _ =
                                ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                                    fun z => decide (z ∈ st.lastRetx j)).toFinset.card :=
                                  (List.toFinset_card_of_nodup hnd_a).symm
                            _ ≤ _ := Finset.card_le_card hsub_st
                            _ ≤ _ := List.toFinset_card_le _
                        have hpart2 :
                            ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                              fun z => decide (z.2 = now)).length ≤ acc.1.length := by
                          have hsub2 :
                              ((acc.2.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).filter
                                fun z => decide (z.2 = now)).Sublist
                              (acc.2.filter fun z => decide (z.2 = now)) := by
                            rw [List.filter_comm]; exact List.filter_sublist
                          exact hsub2.length_le.trans hcnt0
                        have hcool_st' :
                            ((st.lastRetx j).filter fun e =>
                              decide (now - e.2 ≤ p.retxCooldown)).length
                            ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1)
                              * p.arqBatchCap := hcool_st
                        omega
                      have hmem_pb : e' ∈ pushBounded p.cacheCap (u, now) f := by
                        refine mem_pushBounded_of_tail hmem_f fun pre post hf_eq => ?_
                        have hpw_pp : (pre ++ e' :: post).Pairwise (fun a b => a.2 ≤ b.2) := by
                          rw [← hf_eq]; exact hmono_f
                        have hpost_cd :
                            ∀ z ∈ e' :: post, now - z.2 ≤ p.retxCooldown := fun z hz => by
                          rcases List.mem_cons.1 hz with rfl | hz'
                          · exact hcd'
                          · have hpair := (List.pairwise_append.1 hpw_pp).2.1
                            have hge : e'.2 ≤ z.2 := (List.pairwise_cons.1 hpair).1 z hz'
                            linarith
                        have hsub_ep : (e' :: post).Sublist f := by
                          rw [hf_eq]; exact List.sublist_append_right pre (e' :: post)
                        have hfilt_ep :
                            ((e' :: post).filter fun z => decide (now - z.2 ≤ p.retxCooldown))
                            = e' :: post :=
                          List.filter_eq_self.2 fun z hz => decide_eq_true (hpost_cd z hz)
                        have hlen_post : post.length + 1
                            ≤ (f.filter fun z => decide (now - z.2 ≤ p.retxCooldown)).length := by
                          calc post.length + 1 = (e' :: post).length := by simp
                            _ = ((e' :: post).filter fun z =>
                                  decide (now - z.2 ≤ p.retxCooldown)).length := by rw [hfilt_ep]
                            _ ≤ _ := (hsub_ep.filter _).length_le
                        have hcb_ge :
                            (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                              + p.arqBatchCap ≤ p.cacheCap := by
                          have h1 : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2)
                                * p.arqBatchCap ≤ p.cacheCap := by
                            rwa [← hδ_def]
                          have : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap
                              = (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                                + p.arqBatchCap := by ring
                          omega
                        omega
                      exact List.any_eq_true.2 ⟨e', hmem_pb, decide_eq_true ⟨rfl, hcd'⟩⟩
                · exact ⟨hlen, hnd2, hmono, hle0, hsrc0, hcnt0, ha0,
                    fun v hv h => hcimp v (List.mem_cons_of_mem u hv) h⟩
              exact ihq acc' hndq' hstep_p.1 hstep_p.2.1 hstep_p.2.2.1 hstep_p.2.2.2.1
                hstep_p.2.2.2.2.1 hstep_p.2.2.2.2.2.1 hstep_p.2.2.2.2.2.2.1 hstep_p.2.2.2.2.2.2.2
          exact haux _ ([], st.lastRetx j) (nodup_sortNat (List.nodup_dedup _)) (Nat.zero_le _)
            hinv.nodup_keys hinv.mono_time hle_now' (fun _ h => Or.inl h)
            (by rw [hzero_now]; exact Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
            (fun _ _ h => h)
        have hS_props : ∀ s ∈ S,
            s ∈ (handlerOutcome cfg p cfg.sender st e).audio.map retxSeqOf
            ∧ onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
            ∧ (∃ ce ∈ st.cache, ce.1 = s ∧ now - ce.2.2.1 ≤ p.maxLat)
            ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
                (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
                ∈ sendsAt (adaptiveCodedSolution cfg p) w la (φ m) cfg.sender := by
          intro s hs
          obtain ⟨-, -, msg, hmsg_s⟩ := hS s hs
          have hcands_mem := mem_handlerCands_of_mem_sends hmsg_s
          have haud_mem : (j, msg, some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))
              ∈ (handlerOutcome cfg p cfg.sender st e).audio.map
                  fun a => (a.1, a.2.1, some a.2.2) := by
            unfold handlerCands at hcands_mem
            rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hcands_mem
            exact hcands_mem
          obtain ⟨a, ha_aud, ha_eq⟩ := List.mem_map.1 haud_mem
          obtain ⟨ha_cool, ha_dm, ha_cache⟩ := haud_props a ha_aud
          have ha22 : a.2.2 = (s / (p.fecK : ℕ), s % (p.fecK : ℕ)) :=
            Option.some.inj (congrArg (fun z => z.2.2) ha_eq)
          have hseq_eq : retxSeqOf a = s := by
            have h1 : retxSeqOf a / (p.fecK : ℕ) = s / (p.fecK : ℕ) :=
              congrArg Prod.fst (ha_dm.symm.trans ha22)
            have h2 : retxSeqOf a % (p.fecK : ℕ) = s % (p.fecK : ℕ) :=
              congrArg Prod.snd (ha_dm.symm.trans ha22)
            have h3 := Nat.div_add_mod (retxSeqOf a) (p.fecK : ℕ)
            have h4 := Nat.div_add_mod s (p.fecK : ℕ)
            rw [← h3, ← h4, h1, h2]
          rw [hseq_eq] at ha_cool ha_cache
          refine ⟨List.mem_map.2 ⟨a, ha_aud, hseq_eq⟩, ha_cool, ha_cache, msg, ?_⟩
          rw [sendsAt_adaptive cfg p w la hat]
          exact List.mem_map.2 ⟨_, hmsg_s, rfl⟩
        refine ⟨S, hSc, fun s hs => hU_sub s (hS s hs).2.1 (hS s hs).1 (hS_props s hs).2.2.1,
          ep, miss, stats, cs, br, stp, n_fb, hat, hsp.2.2.1, hmiss_eq, hrev,
          ⟨m, hCm, hsp.1, hsp.2.2.2.1⟩, fun s hs =>
            ⟨(hS_props s hs).1, (hS s hs).2.1, (hS_props s hs).2.1, (hS_props s hs).2.2.2⟩⟩
    · -- Backward threshold case: apply `retx_full_batch_of_ge_thresh`!
      obtain ⟨S, hSc, hS⟩ := retx_full_batch_of_ge_thresh cfg p htick hpace_win w la hmsg hfr
        hcap_big hat hsp.2.2.1 hthresh
      -- Every `s ∈ S` is in `audio.map retxSeqOf`, hence fresh in `st.cache`, hence in `U`!
      have hcache_of_aud : ∀ s ∈ S, ∃ ce ∈ st.cache, ce.1 = s ∧ now - ce.2.2.1 ≤ p.maxLat := by
        intro s hs
        have haud_s := (hS s hs).2.2.1
        set st0 := if st.ticking then st else { st with epochStart := now }
        set st1 : HostState H R ℝ :=
          { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
        have hp1 : arqPaced p st1 j now = true := by
          dsimp only [st1, st0]; split_ifs <;> exact hsp.2.2.1
        have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
        have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
          dsimp only [st1, st0]; split_ifs <;> rfl
        have haud_eq : (handlerOutcome cfg p cfg.sender st
            ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio
            = ((retransmissionQueue st j miss).foldl
                (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
          unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
          rw [receiveFeedback_audio cfg p j st1 now ep miss stats, hp1]
          simp only [↓reduceIte, hlr1, hstep1]; rfl
        rw [haud_eq] at haud_s
        obtain ⟨a, ha_f, rfl⟩ := List.mem_map.1 haud_s
        have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            (∀ x ∈ acc.1, ∃ ce ∈ st.cache, ce.1 = retxSeqOf x ∧ now - ce.2.2.1 ≤ p.maxLat) →
            ∀ x ∈ (q.foldl (retransmissionStep cfg p st j now) acc).1,
              ∃ ce ∈ st.cache, ce.1 = retxSeqOf x ∧ now - ce.2.2.1 ≤ p.maxLat := by
          intro q; induction q with
          | nil => intro _ h; exact h
          | cons u q ihq =>
            intro acc hacc x hx; rw [List.foldl_cons] at hx
            refine ihq _ (fun y hy => ?_) x hx
            unfold retransmissionStep at hy; split_ifs at hy
            · cases hfind : st.cache.find? fun ce =>
                  decide (ce.1 = u ∧ now - ce.2.2.1 ≤ p.maxLat) with
              | none => rw [hfind] at hy; exact hacc y hy
              | some ce =>
                rw [hfind] at hy
                rcases List.mem_append.1 hy with h1 | h1
                · exact hacc y h1
                · rw [List.mem_singleton.1 h1]
                  have hdec_ce := List.find?_some hfind
                  exact ⟨ce, List.mem_of_find?_eq_some hfind, by simp [retxSeqOf],
                    (of_decide_eq_true hdec_ce).2⟩
            · exact hacc y hy
        exact haux _ ([], st.lastRetx j) (fun _ h => absurd h List.not_mem_nil) a ha_f
      refine ⟨S, hSc, fun s hs => hU_sub s (hS s hs).2.1 (hS s hs).1 (hcache_of_aud s hs),
        ep, miss, stats, cs, br, stp, n_fb, hat, hsp.2.2.1, hmiss_eq, hrev,
        ⟨m, hCm, hsp.1, hsp.2.2.2.1⟩, fun s hs =>
          ⟨(hS s hs).2.2.1, (hS s hs).2.1, (hS s hs).2.2.2.1, (hS s hs).2.2.2.2⟩⟩
  let S : ℕ → Finset ℕ := fun n => if h : n ∈ R_old then (hbatch_ex n h).choose else ∅
  have hcons : p.arqBatchCap * R_old.card ≤ 1 * U.card + W_older.card := by
    refine arq_burst_conservation (R_good := R_old) (U := U) (S := S) (W := W_older)
      (B := p.arqBatchCap) (c_dup := 1)
      (fun n hn => by dsimp only [S]; rw [dite_eq_left hn]; exact (hbatch_ex n hn).choose_spec.1)
      (fun n hn => by dsimp only [S]; rw [dite_eq_left hn]; exact (hbatch_ex n hn).choose_spec.2.1)
      (fun s hsU => ?_)
    refine retx_clean_card_le_one cfg p htick hpace_win hcb w la hj hmsg hfr hcap_big hrate hclk
      hcd_cover (R_clean := R_old) (S := S) (W := W_older) (s := s) (fun n hn => ?_)
      (fun n hn hsS hW => ?_)
    · obtain ⟨-, -, ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, hmiss_eq, hrev, -, hSall⟩ :=
        (hbatch_ex n hn).choose_spec
      refine ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, fun hsS => ?_, hmiss_eq, hrev⟩
      dsimp only [S] at hsS; rw [dite_eq_left hn] at hsS
      obtain ⟨h1, h2, h3, -⟩ := hSall s hsS
      exact ⟨h1, h2, h3⟩
    · dsimp only [S] at hsS; rw [dite_eq_left hn] at hsS
      obtain ⟨_, _, ep, miss, stats, cs, br, stp, _, hat, _, _, _, hmc, hSall⟩ :=
        (hbatch_ex n hn).choose_spec
      exact hclean n s hsU hW ⟨ep, miss, stats, cs, br, stp, hat⟩ hmc (hSall s hsS).2.2.2
  rw [hRold_card] at hcons
  have hmul_bc : p.arqBatchCap * C_bc.card ≤ (c_cd + 1) * p.arqBatchCap * E_b.card := by
    calc p.arqBatchCap * C_bc.card
        ≤ p.arqBatchCap * ((c_cd + 1) * E_b.card) := Nat.mul_le_mul_left _ hCbc_le
      _ = (c_cd + 1) * p.arqBatchCap * E_b.card := by ring
  have hccd_add : c_cd + 1 = Nat.floor (p.retxCooldown / δ) + 2 := by rw [hccd_def]
  rw [hccd_add] at hmul_bc
  refine ⟨C_bad, hCbad_sub, hCbad_spec, ?_⟩
  rw [hcard_split, mul_add, mul_add]
  omega

end BackFwdConservation

end Unisono.Solutions.Adaptive
