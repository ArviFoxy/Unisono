/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainDet
public import Unisono.Solutions.Adaptive.RunArqDrainStep
public import Unisono.Solutions.Adaptive.RunInFlight

/-!
# Sender Cooldown Invariants, Exact `c_dup = 1`, and Paced-ARQ Conservation

Proves the deterministic run-level paced-ARQ properties directly on `adaptiveCodedSolution`:

* **Section 1 — Sender `lastRetx` invariants, cooldown cardinality cap, and `c_dup = 1`:**
  - `runHost_lastRetx_inv`: inductive invariant on `(hostAt cfg p w la n cfg.sender).lastRetx j`
    under `always_hasRoom_audioRetx`, tracking spaced timestamps (`≥ 3 * p.tick / 4`),
    per-timestamp multiplicity `≤ p.arqBatchCap`, distinct keys, monotone timestamps, and
    `length ≤ p.cacheCap`.
  - `card_onCooldown_le_of_paced`: at any step `n`, at most
    `(⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1) * p.arqBatchCap` blocks are on `retxCooldown`.
  - `onRetxCooldown_preserved_of_paced`: once block `s` is retransmitted at a paced step `n₁`
    (with `(⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 2) * p.arqBatchCap ≤ p.cacheCap`),
    `onRetxCooldown` remains `true` at every later step `n₂ > n₁` within `p.retxCooldown`.
  - `retx_clean_card_le_one`: exact `c_dup = 1` for cleanly-delivered retransmissions whenever
    `exp κ * (D_fwd + D_rev) ≤ p.retxCooldown`.
* **Section 2 — Clean-feedback-to-paced-burst injection and busy-period conservation:**
  - `exists_paced_bursts_of_clean_feedbacks`: any set `C_clean` of feedback arrivals on
    `cfg.sender` whose sender-clock readings are spaced by `> 3 * p.tick / 4` injects into
    distinct paced (`arqPaced = true`) feedback steps inside `(now_k - 3 * p.tick / 4, now_k]`.
  - `arq_busyPeriod_conservation`: combines `retx_sent_or_older_batch`,
    `retx_emitted_lt_batch_implies_cooldown`, `card_onCooldown_le_of_paced`,
    `retx_clean_card_le_one`, and `arq_burst_conservation` to bound `B * R_good.card` by
    `U_init + U_new + W.card` on any missed block `b`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

/-! ## Section 1 — Sender `lastRetx` Invariants, Cooldown Cap & `c_dup = 1` -/

section LastRetxInvariants

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem stepHost_lastRetx_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.lastRetx
      = (handlerOutcome cfg p h st e).state.lastRetx := by
  unfold stepHost handlerOutcome; cases e.obs <;> rfl

private theorem stepHost_rxMax_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.rxMax
      = (handlerOutcome cfg p h st e).state.rxMax := by
  unfold stepHost handlerOutcome; cases e.obs <;> rfl

private theorem stepHost_missing_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.missing
      = (handlerOutcome cfg p h st e).state.missing := by
  unfold stepHost handlerOutcome; cases e.obs <;> rfl

private theorem stepHost_log_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.log
      = ((handlerCands cfg h (handlerOutcome cfg p h st e)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          ((handlerOutcome cfg p h st e).state.log, [])).1 := by
  unfold stepHost handlerOutcome handlerCands gateSends; cases e.obs <;> rfl

private theorem receiveFeedback_lastRetx_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (origin : H) (st : HostState H R ℝ) (now : ℝ) (ep : ℕ) (miss : List ℕ)
    (stats : List (Fin R × SpeakerStats)) :
    (receiveFeedback cfg p origin st now ep miss stats).1.lastRetx origin
      = if arqPaced p st origin now then
          ((retransmissionQueue st origin miss).foldl
            (retransmissionStep cfg p st origin now) ([], st.lastRetx origin)).2
        else st.lastRetx origin := by
  unfold receiveFeedback arqPaced retransmissionQueue retransmissionStep syncFor
  simp only [Function.update_self]
  split_ifs
  · convert rfl
    cases List.find? (fun e => decide (e.1 = _ ∧ now - e.2.2.1 ≤ p.maxLat)) st.cache <;> rfl
  · rfl

omit [DecidableEq H] in
private theorem applySync_rxMax_eq (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    (applySync st info).rxMax = st.rxMax
      ∧ (applySync st info).missing = st.missing := by
  unfold applySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

private theorem pushBounded_length_le {α : Type} (cap : ℕ) (x : α) (l : List α) :
    (pushBounded cap x l).length ≤ cap := by
  unfold pushBounded
  rw [List.length_drop, List.length_append, List.length_singleton]
  omega

private theorem pushBounded_mem_self {α : Type} {cap : ℕ} (hcap : 1 ≤ cap) (x : α) (l : List α) :
    x ∈ pushBounded cap x l := by
  unfold pushBounded
  have hget : (l ++ [x])[l.length]'(by simp) = x := by simp
  refine List.mem_drop_iff_getElem.2 ⟨l.length - (l.length + 1 - cap), ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]; omega
  · have heq : l.length + 1 - cap + (l.length - (l.length + 1 - cap)) = l.length := by omega
    simp only [heq, hget]

private theorem pushBounded_sublist {α : Type} (cap : ℕ) (x : α) (l : List α) :
    (pushBounded cap x l).Sublist (l ++ [x]) :=
  List.drop_sublist _ _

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

/-- **Structural invariant of `(st.lastRetx j)` under sender pacing (`LastRetxInv`):**
1. `(st.lastRetx j).map Prod.fst` has no duplicates (`Nodup`);
2. `(st.lastRetx j).length ≤ p.cacheCap`;
3. timestamps are nondecreasing (`Pairwise (fun a b => a.2 ≤ b.2)`);
4. every timestamp `x.2` belongs to a strictly `3 * p.tick / 4`-spaced list `ts` where each `t ∈ ts`
   is either still present in `st.log .audioRetx j` or already aged past `cfg.rateBound`
   (`t + cfg.rateBound < now`);
5. at most `p.arqBatchCap` entries in `st.lastRetx j` share any single timestamp `t`. -/
structure LastRetxInv (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (j : H)
    (st : HostState H R ℝ) (now : ℝ) : Prop where
  nodup_keys : ((st.lastRetx j).map Prod.fst).Nodup
  length_le : (st.lastRetx j).length ≤ p.cacheCap
  mono_time : (st.lastRetx j).Pairwise (fun a b => a.2 ≤ b.2)
  exists_ts : ∃ ts : List ℝ,
    ts.Pairwise (fun a b => a + 3 * p.tick / 4 ≤ b)
    ∧ (∀ x ∈ st.lastRetx j, x.2 ∈ ts)
    ∧ (∀ t ∈ ts, (∃ y ∈ st.log .audioRetx j, y.1 = t) ∨ t + cfg.rateBound < now)
    ∧ (∀ t ∈ ts, ((st.lastRetx j).filter fun x => decide (x.2 = t)).length ≤ p.arqBatchCap)

private theorem recordRetx_step_inv {p : ProtocolParams ℝ} {rec : List (ℕ × ℝ)} {s : ℕ} {now : ℝ}
    (hnd : (rec.map Prod.fst).Nodup) (hmono : rec.Pairwise (fun a b => a.2 ≤ b.2))
    (hle_now : ∀ x ∈ rec, x.2 ≤ now) :
    let rec' := recordRetx p.cacheCap rec s now
    (rec'.map Prod.fst).Nodup
    ∧ rec'.length ≤ p.cacheCap
    ∧ rec'.Pairwise (fun a b => a.2 ≤ b.2)
    ∧ (∀ x ∈ rec', x ∈ rec ∨ x = (s, now))
    ∧ ((rec'.filter fun x => decide (x.2 = now)).length
        ≤ (rec.filter fun x => decide (x.2 = now)).length + 1)
    ∧ (∀ t, t ≠ now →
        (rec'.filter fun x => decide (x.2 = t)).length
          ≤ (rec.filter fun x => decide (x.2 = t)).length) := by
  intro rec'
  set f := rec.filter fun e => !decide (e.1 = s) with hf
  have hsub_f : f.Sublist rec := List.filter_sublist
  have hsub_r : rec'.Sublist (f ++ [(s, now)]) := pushBounded_sublist p.cacheCap (s, now) f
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
  refine ⟨(hsub_r.map Prod.fst).nodup hnd_app, pushBounded_length_le p.cacheCap _ _,
    hmono_app.sublist hsub_r, fun x hx => ?_, ?_, fun t ht => ?_⟩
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
          have h1 := (hsub_f.filter (fun x : ℕ × ℝ => decide (x.2 = now))).length_le
          have h2 : ([(s, now)].filter fun x : ℕ × ℝ => decide (x.2 = now)).length ≤ 1 := by
            simp
          omega
  · calc (rec'.filter fun x => decide (x.2 = t)).length
        ≤ ((f ++ [(s, now)]).filter fun x => decide (x.2 = t)).length :=
          (hsub_r.filter _).length_le
      _ = (f.filter fun x => decide (x.2 = t)).length := by
          rw [List.filter_append, List.length_append]
          simp [Ne.symm ht]
      _ ≤ (rec.filter fun x => decide (x.2 = t)).length := (hsub_f.filter _).length_le

private theorem foldl_retransmissionStep_lastRetx (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (acc.2.map Prod.fst).Nodup →
      acc.2.length ≤ p.cacheCap →
      acc.2.Pairwise (fun a b => a.2 ≤ b.2) →
      (∀ x ∈ acc.2, x.2 ≤ now) →
      (acc.2.filter fun x => decide (x.2 = now)).length ≤ acc.1.length →
      acc.1.length ≤ p.arqBatchCap →
      let out := q.foldl (retransmissionStep cfg p st origin now) acc
      (out.2.map Prod.fst).Nodup
      ∧ out.2.length ≤ p.cacheCap
      ∧ out.2.Pairwise (fun a b => a.2 ≤ b.2)
      ∧ (∀ x ∈ out.2, x ∈ acc.2 ∨ x.2 = now)
      ∧ (out.2.filter fun x => decide (x.2 = now)).length ≤ out.1.length
      ∧ out.1.length ≤ p.arqBatchCap
      ∧ (∀ t, t ≠ now →
          (out.2.filter fun x => decide (x.2 = t)).length
            ≤ (acc.2.filter fun x => decide (x.2 = t)).length)
  | [], acc, hnd, hlen, hmono, _, hnow, hcap =>
      ⟨hnd, hlen, hmono, fun _ hx => Or.inl hx, hnow, hcap, fun _ _ => le_rfl⟩
  | s :: q, acc, hnd, hlen, hmono, hle, hnow, hcap => by
    rw [List.foldl_cons]
    set acc' := retransmissionStep cfg p st origin now acc s with hacc'
    have hstep : (acc'.2.map Prod.fst).Nodup ∧ acc'.2.length ≤ p.cacheCap
        ∧ acc'.2.Pairwise (fun a b => a.2 ≤ b.2) ∧ (∀ x ∈ acc'.2, x.2 ≤ now)
        ∧ (∀ x ∈ acc'.2, x ∈ acc.2 ∨ x.2 = now)
        ∧ (acc'.2.filter fun x => decide (x.2 = now)).length ≤ acc'.1.length
        ∧ acc'.1.length ≤ p.arqBatchCap
        ∧ (∀ t, t ≠ now →
            (acc'.2.filter fun x => decide (x.2 = t)).length
              ≤ (acc.2.filter fun x => decide (x.2 = t)).length) := by
      dsimp only [acc', retransmissionStep]
      split_ifs with hc
      · cases hfind : st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
        | none => exact ⟨hnd, hlen, hmono, hle, fun _ h => Or.inl h, hnow, hcap, fun _ _ => le_rfl⟩
        | some e =>
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := recordRetx_step_inv (p := p) (s := s) hnd hmono hle
          refine ⟨r1, r2, r3, fun x hx => ?_, fun x hx => ?_, ?_, ?_, r6⟩
          · rcases r4 x hx with h1 | rfl
            · exact hle x h1
            · exact le_rfl
          · rcases r4 x hx with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr rfl
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [List.length_append, List.length_singleton]; omega
      · exact ⟨hnd, hlen, hmono, hle, fun _ h => Or.inl h, hnow, hcap, fun _ _ => le_rfl⟩
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := foldl_retransmissionStep_lastRetx cfg p st origin now q
      acc' hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2.1
    refine ⟨o1, o2, o3, fun x hx => ?_, o5, o6,
      fun t ht => (o7 t ht).trans (hstep.2.2.2.2.2.2.2 t ht)⟩
    rcases o4 x hx with h1 | h1
    · exact hstep.2.2.2.2.1 x h1
    · exact Or.inr h1

private theorem log_mono_of_gate (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (now : ℝ)
    (j : H) (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    (acc0 : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    (x : ℝ × ℕ) (hx : x ∈ acc0.1 .audioRetx j)
    (hkeep : now - x.1 ≤ cfg.rateBound) :
    x ∈ (cands.foldl (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now)
      acc0).1 .audioRetx j := by
  have haux : ∀ (l : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))),
      x ∈ acc.1 .audioRetx j →
      x ∈ (l.foldl (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) acc).1
        .audioRetx j := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons c cs ih =>
      intro acc h; rw [List.foldl_cons]
      refine ih _ ?_
      unfold gateStep; dsimp only
      split_ifs
      · dsimp only
        by_cases hL : c.2.1.lane = .audioRetx
        · by_cases hJ : c.1 = j
          · rw [hL, hJ, Function.update_self, Function.update_self]
            exact List.mem_append_left _ (List.mem_filter.2 ⟨h, decide_eq_true hkeep⟩)
          · rw [hL, Function.update_self, Function.update_of_ne (Ne.symm hJ)]
            exact h
        · rw [Function.update_of_ne (Ne.symm hL)]
          exact h
      · dsimp only
        by_cases hL : c.2.1.lane = .audioRetx
        · by_cases hJ : c.1 = j
          · rw [hL, hJ, Function.update_self, Function.update_self]
            exact List.mem_filter.2 ⟨h, decide_eq_true hkeep⟩
          · rw [hL, Function.update_self, Function.update_of_ne (Ne.symm hJ)]
            exact h
        · rw [Function.update_of_ne (Ne.symm hL)]
          exact h
  exact haux cands acc0 hx

private theorem log_has_retx_of_room (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hwin : 0 ≤ cfg.rateBound) (now : ℝ)
    (j : H) (st : HostState H R ℝ) (epoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × SpeakerStats)) (brought : List ℕ) (stamp : ℝ)
    (hpaced : arqPaced p st j now = true)
    (hroom : HasRoom cfg p st.log now .audioRetx j p.arqBatchCap (p.arqBatchCap * cfg.capBlock))
    (hne : (handlerOutcome cfg p cfg.sender st
      ⟨now, .received j (.feedback epoch missing stats) brought stamp⟩).audio ≠ []) :
    ∃ y ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
      ⟨now, .received j (.feedback epoch missing stats) brought stamp⟩).1.log .audioRetx j,
      y.1 = now := by
  set e : HostEvent H R ℝ := ⟨now, .received j (.feedback epoch missing stats) brought stamp⟩
  set out := handlerOutcome cfg p cfg.sender st e with hout
  have hctrl : out.ctrl = [] := by
    dsimp only [out, e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
  have hlog0 : out.state.log = st.log := handlerOutcome_log cfg p cfg.sender st e
  have hcands : handlerCands cfg cfg.sender out
      = out.audio.map fun a => (a.1, a.2.1, some a.2.2) := by
    unfold handlerCands; rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil]
  cases ha : out.audio with
  | nil => exact absurd ha hne
  | cons a rest =>
    have ha_props : a.1 = j ∧ a.2.1.lane = .audioRetx := by
      set st0 := if st.ticking then st else { st with epochStart := now }
      set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held brought }
      have hp1 : arqPaced p st1 j now = true := by
        dsimp only [st1, st0]; split_ifs <;> exact hpaced
      have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
      have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
        dsimp only [st1, st0]; split_ifs <;> rfl
      have haud_eq : out.audio = ((retransmissionQueue st j missing).foldl
          (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
        dsimp only [out, e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
        rw [receiveFeedback_audio cfg p j st1 now epoch missing stats, hp1]
        simp only [↓reduceIte, hstep1, hlr1]; rfl
      have hmem_a : a ∈ ((retransmissionQueue st j missing).foldl
          (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
        rw [← haud_eq, ha]; exact List.mem_cons_self
      have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
          (∀ z ∈ acc.1, z.1 = j ∧ z.2.1.lane = .audioRetx) →
          ∀ z ∈ (q.foldl (retransmissionStep cfg p st j now) acc).1,
            z.1 = j ∧ z.2.1.lane = .audioRetx := by
        intro q; induction q with
        | nil => intro _ h; exact h
        | cons s q ih =>
          intro acc hacc z hz; rw [List.foldl_cons] at hz
          refine ih _ (fun w hw => ?_) z hz
          unfold retransmissionStep at hw; split_ifs at hw
          · split at hw
            · rcases List.mem_append.1 hw with h1 | h1
              · exact hacc w h1
              · rw [List.mem_singleton.1 h1]; exact ⟨rfl, rfl⟩
            · exact hacc w hw
          · exact hacc w hw
      exact haux _ ([], st.lastRetx j) (fun _ h => absurd h List.not_mem_nil) a hmem_a
    have hstep_log : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.log .audioRetx j
        = ((handlerCands cfg cfg.sender out).foldl
            (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now)
            (st.log, [])).1 .audioRetx j := by
      rw [stepHost_log_eq, hlog0]
    rw [hstep_log, hcands, ha, List.map_cons, List.foldl_cons]
    refine ⟨(now, sendCost cfg (some a.2.2)),
      log_mono_of_gate cfg p now j _ _ (now, sendCost cfg (some a.2.2)) ?_ (by linarith), rfl⟩
    unfold gateStep; dsimp only
    have hcost_a : sendCost cfg (some a.2.2) = cfg.capBlock := rfl
    have h1_le : 1 ≤ p.arqBatchCap := by
      by_contra h0; push Not at h0
      have hb0 : p.arqBatchCap = 0 := by omega
      have hhaud : out.audio.length ≤ p.arqBatchCap := by
        set st0 := if st.ticking then st else { st with epochStart := now }
        set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held brought }
        have hp1 : arqPaced p st1 j now = true := by
          dsimp only [st1, st0]; split_ifs <;> exact hpaced
        have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
        have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
          dsimp only [st1, st0]; split_ifs <;> rfl
        have haud_eq : out.audio = ((retransmissionQueue st j missing).foldl
            (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
          dsimp only [out, e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
          rw [receiveFeedback_audio cfg p j st1 now epoch missing stats, hp1]
          simp only [↓reduceIte, hstep1, hlr1]; rfl
        rw [haud_eq]
        have hlen_le : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            acc.1.length ≤ p.arqBatchCap →
            (q.foldl (retransmissionStep cfg p st j now) acc).1.length ≤ p.arqBatchCap := by
          intro q; induction q with
          | nil => intro _ h; exact h
          | cons s q ih =>
            intro acc hacc; rw [List.foldl_cons]; refine ih _ ?_
            unfold retransmissionStep; split_ifs with hc
            · split
              · simp only [List.length_append, List.length_singleton]; omega
              · exact hacc
            · exact hacc
        exact hlen_le _ ([], st.lastRetx j) (Nat.zero_le _)
      rw [ha, hb0] at hhaud; simp at hhaud
    have hroom1 : HasRoom cfg p st.log now .audioRetx j 1 cfg.capBlock :=
      ⟨by have := hroom.1; omega, by
        have hmul : 1 * cfg.capBlock ≤ p.arqBatchCap * cfg.capBlock :=
          Nat.mul_le_mul_right cfg.capBlock h1_le
        have := hroom.2; omega⟩
    have hbud : (st.log .audioRetx j |>.filter fun x => decide (now - x.1 ≤ cfg.rateBound)).length
          + 1 ≤ (laneBudget cfg p .audioRetx).1
        ∧ ((st.log .audioRetx j |>.filter fun x => decide (now - x.1 ≤ cfg.rateBound)).map
            Prod.snd).sum + cfg.capBlock ≤ (laneBudget cfg p .audioRetx).2 := by
      simpa [HasRoom, laneBudget] using hroom1
    rw [ha_props.2, ha_props.1, hcost_a, ite_eq_left hbud]
    dsimp only
    rw [Function.update_self, Function.update_self]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Inductive `LastRetxInv` along any run of `adaptiveCodedSolution` (`hostAt_lastRetx_inv`):**
under `0 < p.tick`, `0 ≤ cfg.rateBound`, and `always_hasRoom_audioRetx` budget inequalities,
`(hostAt cfg p w la n cfg.sender).lastRetx j` satisfies `LastRetxInv` at every step `n`. -/
theorem hostAt_lastRetx_inv (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound) (w : World H R) (la : ℕ+)
    (j : H)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames) :
    ∀ n, LastRetxInv cfg p j (hostAt cfg p w la n cfg.sender)
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n))
  | 0 => ⟨List.nodup_nil, Nat.zero_le _, List.Pairwise.nil,
      ⟨[], List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩⟩
  | n + 1 => by
    have hwin : 0 ≤ cfg.rateBound := by linarith
    have ih := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
    have hstep_mono : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (n + 1)) :=
      (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono _ w la (Nat.le_succ n))
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      set st := hostAt cfg p w la n cfg.sender with hst
      set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      set now1 := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (n + 1))
      set e : HostEvent H R ℝ := ⟨now, toObs obs⟩ with he_def
      have hlog_pres : ∀ t, ((∃ y ∈ st.log .audioRetx j, y.1 = t) ∨ t + cfg.rateBound < now) →
          (∃ y ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.log .audioRetx j, y.1 = t)
            ∨ t + cfg.rateBound < now1 := by
        rintro t (⟨y, hy, rfl⟩ | hold)
        · by_cases hkeep : now - y.1 ≤ cfg.rateBound
          · left
            refine ⟨y, ?_, rfl⟩
            rw [stepHost_log_eq, handlerOutcome_log cfg p cfg.sender st e]
            exact log_mono_of_gate cfg p now j _ (st.log, []) y hy hkeep
          · right; linarith
        · right; linarith
      by_cases hfb : ∃ ep miss stats cs br stp,
          obs = .received j (.feedback ep miss stats, cs) br stp ∧ arqPaced p st j now = true
      · obtain ⟨ep, miss, stats, cs, br, stp, rfl, hpaced⟩ := hfb
        obtain ⟨ts, hts_pw, hts_mem, hts_log, hts_cnt⟩ := ih.exists_ts
        have hts_le_now : ∀ t ∈ ts, t + 3 * p.tick / 4 ≤ now := fun t ht => by
          rcases hts_log t ht with ⟨y, hy, rfl⟩ | hold
          · have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced y hy)
            linarith
          · linarith
        have hle_now : ∀ x ∈ st.lastRetx j, x.2 + 3 * p.tick / 4 ≤ now := fun x hx =>
          hts_le_now x.2 (hts_mem x hx)
        have hlr_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.lastRetx j
            = ((retransmissionQueue st j miss).foldl
                (retransmissionStep cfg p st j now) ([], st.lastRetx j)).2 := by
          set st0 := if st.ticking then st else { st with epochStart := now }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j now = true := by
            dsimp only [st1, st0]; split_ifs <;> exact hpaced
          have hlr1 : st1.lastRetx j = st.lastRetx j := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          rw [stepHost_lastRetx_eq]
          dsimp only [e, toObs, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
          rw [receiveFeedback_lastRetx_eq, hp1, ite_eq_left rfl, hlr1, hstep1]; rfl
        have hzero_now : ((st.lastRetx j).filter fun x => decide (x.2 = now)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx hdec
          have h1 := hle_now x hx
          have h2 : x.2 = now := of_decide_eq_true hdec
          linarith
        obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := foldl_retransmissionStep_lastRetx cfg p st j now
          (retransmissionQueue st j miss) ([], st.lastRetx j) ih.nodup_keys ih.length_le
          ih.mono_time (fun x hx => by linarith [hle_now x hx])
          (by rw [hzero_now]; exact Nat.zero_le _) (Nat.zero_le _)
        refine ⟨hlr_eq ▸ o1, hlr_eq ▸ o2, hlr_eq ▸ o3, ?_⟩
        by_cases hne_aud : (handlerOutcome cfg p cfg.sender st e).audio = []
        · have hno_new : ∀ x ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.lastRetx j,
              x.2 ≠ now := fun x hx heq => by
            have hcnt_pos : 0 < (((stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.lastRetx j
                ).filter fun z => decide (z.2 = now)).length :=
              List.length_pos_iff.2
                (List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true heq⟩))
            rw [hlr_eq] at hcnt_pos
            have haud_eq : (handlerOutcome cfg p cfg.sender st e).audio
                = ((retransmissionQueue st j miss).foldl
                    (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
              set st0 := if st.ticking then st else { st with epochStart := now }
              set st1 : HostState H R ℝ :=
                { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
              have hp1 : arqPaced p st1 j now = true := by
                dsimp only [st1, st0]; split_ifs <;> exact hpaced
              have hlr1 : st1.lastRetx j = st.lastRetx j := by
                dsimp only [st1, st0]; split_ifs <;> rfl
              have hstep1 : retransmissionStep cfg p st1 j now
                  = retransmissionStep cfg p st j now := by dsimp only [st1, st0]; split_ifs <;> rfl
              dsimp only [e, toObs, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
              rw [receiveFeedback_audio cfg p j st1 now ep miss stats, hp1]
              simp only [↓reduceIte, hlr1, hstep1]; rfl
            rw [← haud_eq, hne_aud, List.length_nil] at o5; omega
          refine ⟨ts, hts_pw, fun x hx => ?_, fun t ht => hlog_pres t (hts_log t ht),
            fun t ht => ?_⟩
          · rcases o4 x (hlr_eq ▸ hx) with h1 | h1
            · exact hts_mem x h1
            · exact absurd h1 (hno_new x hx)
          · have htn : t ≠ now := fun h => by linarith [hts_le_now t ht]
            rw [hlr_eq]; exact (o7 t htn).trans (hts_cnt t ht)
        · have hroom :=
            always_hasRoom_audioRetx cfg p htick hwin w la j n now hpaced le_rfl hmsg hfr
          obtain ⟨y_new, hy_new, hy_new1⟩ := log_has_retx_of_room cfg p hwin now j st ep miss stats
            (br.sort (· ≤ ·)) stp hpaced hroom hne_aud
          refine ⟨ts ++ [now], ?_, fun x hx => ?_, fun t ht => ?_, fun t ht => ?_⟩
          · refine List.pairwise_append.2 ⟨hts_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            rw [List.mem_singleton.1 hb]
            exact hts_le_now a ha
          · rcases o4 x (hlr_eq ▸ hx) with h1 | h1
            · exact List.mem_append_left _ (hts_mem x h1)
            · exact List.mem_append_right _ (by rw [h1]; exact List.mem_singleton_self _)
          · rcases List.mem_append.1 ht with h1 | h1
            · exact hlog_pres t (hts_log t h1)
            · rw [List.mem_singleton.1 h1]; exact Or.inl ⟨y_new, hy_new, hy_new1⟩
          · rcases List.mem_append.1 ht with h1 | h1
            · have htn : t ≠ now := fun h => by linarith [hts_le_now t h1]
              rw [hlr_eq]; exact (o7 t htn).trans (hts_cnt t h1)
            · rw [List.mem_singleton.1 h1, hlr_eq]; exact o5.trans o6
      · have hsame_lr : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.lastRetx j
            = st.lastRetx j := by
          rw [stepHost_lastRetx_eq]
          dsimp only [e, handlerOutcome]
          set st0 := if st.ticking then st else { st with epochStart := now }
          have h0 : st0.lastRetx j = st.lastRetx j := by dsimp only [st0]; split_ifs <;> rfl
          cases hobs : obs with
          | handed _ _ | asked _ _ _ => exact h0
          | timer => dsimp only [toObs, stepTimer]; rw [ite_eq_left rfl]; exact h0
          | received orig cont br stp =>
            rcases cont with ⟨msg, cs⟩
            cases msg with
            | ping _ => dsimp only [toObs, stepReceived]; split_ifs <;> exact h0
            | pong _ _ _ =>
              dsimp only [toObs, stepReceived, receivePong]; rw [ite_eq_left rfl]
              split <;> exact h0
            | edgeReport _ _ => dsimp only [toObs, stepReceived]; split_ifs <;> exact h0
            | sync _ => dsimp only [toObs, stepReceived]; rw [ite_eq_left rfl]; exact h0
            | audio _ _ _ _ _ _ => dsimp only [toObs, stepReceived]; rw [ite_eq_left rfl]; exact h0
            | feedback ep miss stats =>
              dsimp only [toObs, stepReceived]; rw [ite_eq_left rfl]
              by_cases hoj : orig = j
              · subst hoj
                have hnp : arqPaced p st orig now ≠ true := fun hp =>
                  hfb ⟨ep, miss, stats, cs, br, stp, hobs, hp⟩
                have hpf : arqPaced p st orig now = false := Bool.eq_false_iff.2 hnp
                set st1 : HostState H R ℝ :=
                  { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
                have hp1 : arqPaced p st1 orig now = false := by
                  have : st1.log .audioRetx orig = st.log .audioRetx orig := by
                    dsimp only [st1, st0]; split_ifs <;> rfl
                  unfold arqPaced; rw [this]; exact hpf
                rw [receiveFeedback_lastRetx_eq, hp1, ite_eq_right Bool.false_ne_true]
                exact h0
              · unfold receiveFeedback; dsimp only
                rw [Function.update_of_ne (Ne.symm hoj)]; exact h0
        obtain ⟨ts, hts_pw, hts_mem, hts_log, hts_cnt⟩ := ih.exists_ts
        exact ⟨hsame_lr ▸ ih.nodup_keys, hsame_lr ▸ ih.length_le, hsame_lr ▸ ih.mono_time,
          ⟨ts, hts_pw, fun x hx => hts_mem x (hsame_lr ▸ hx),
            fun t ht => hlog_pres t (hts_log t ht), fun t ht => hsame_lr ▸ hts_cnt t ht⟩⟩
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
      rw [hsame]
      obtain ⟨ts, hts_pw, hts_mem, hts_log, hts_cnt⟩ := ih.exists_ts
      exact ⟨ih.nodup_keys, ih.length_le, ih.mono_time,
        ⟨ts, hts_pw, hts_mem,
          fun t ht => (hts_log t ht).imp id (fun hlt => lt_of_lt_of_le hlt hstep_mono),
          hts_cnt⟩⟩

omit [DecidableEq H] in
/-- **Sender cooldown cardinality cap (`card_onCooldown_le_of_paced`):**
at any step `n` and sender clock reading `now` above all recorded `lastRetx` timestamps,
the number of entries in `st.lastRetx j` currently on `retxCooldown` is at most
`(⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1) * p.arqBatchCap` (equals `3 * B = 18` for
`retxCooldown = 2 * tick`). -/
theorem card_onCooldown_le_of_paced {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    (htick : 0 < p.tick) {j : H} {st : HostState H R ℝ} {now₀ : ℝ}
    (hinv : LastRetxInv cfg p j st now₀)
    {now : ℝ} (hle : ∀ x ∈ st.lastRetx j, x.2 ≤ now) :
    ((st.lastRetx j).filter fun e => decide (now - e.2 ≤ p.retxCooldown)).length
      ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap := by
  obtain ⟨ts, hts_pw, hts_mem, -, hts_cnt⟩ := hinv.exists_ts
  set δ : ℝ := 3 * p.tick / 4 with hδ_def
  have hδ : 0 < δ := by linarith
  set c : ℕ := Nat.floor (p.retxCooldown / δ) + 1 with hc_def
  let L := (st.lastRetx j).filter fun e => decide (now - e.2 ≤ p.retxCooldown)
  let T : Finset ℝ := (L.map Prod.snd).toFinset
  have hT_sub : ∀ t ∈ T, t ∈ ts := fun t ht => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    exact hts_mem e (List.mem_filter.1 he).1
  have hT_sep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ < t₂ → δ ≤ t₂ - t₁ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have h1 := hT_sub t₁ ht₁
    have h2 := hT_sub t₂ ht₂
    have hpw_ord : ∀ (l : List ℝ), l.Pairwise (fun a b => a + δ ≤ b) →
        ∀ a ∈ l, ∀ b ∈ l, a < b → a + δ ≤ b := by
      intro l
      induction l with
      | nil => intro _ _ ha; exact absurd ha List.not_mem_nil
      | cons x xs ih =>
        intro hpw a ha b hb hab
        obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hpw
        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · exact absurd hab (lt_irrefl _)
        · exact hx b hb'
        · exfalso; have := hx a ha'; linarith
        · exact ih hxs a ha' b hb' hab
    linarith [hpw_ord ts hts_pw t₁ h1 t₂ h2 hlt]
  have hT_card : T.card ≤ c := by
    have hD : p.retxCooldown < (c : ℝ) * δ := by
      have h1 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (p.retxCooldown / δ))
      simpa [hc_def, Nat.cast_add, Nat.cast_one] using h1
    refine card_spaced_timestamps_le (lo := now - p.retxCooldown) (D := p.retxCooldown) hδ hD
      (fun t ht => ?_) hT_sep
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    have h1 := of_decide_eq_true (List.mem_filter.1 he).2
    have h2 := hle e (List.mem_filter.1 he).1
    exact ⟨by linarith, by linarith⟩
  -- Partition `L` by timestamp `t ∈ T`: each fiber has length `≤ p.arqBatchCap`!
  have hL_le : L.length ≤ ∑ t ∈ T, (L.filter fun x => decide (x.2 = t)).length := by
    have haux : ∀ (l : List (ℕ × ℝ)), (∀ x ∈ l, x.2 ∈ T) →
        l.length = ∑ t ∈ T, (l.filter fun x => decide (x.2 = t)).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hmem
        simp only [List.length_cons, List.filter_cons]
        rw [ih fun y hy => hmem y (List.mem_cons_of_mem x hy)]
        have hxT : x.2 ∈ T := hmem x List.mem_cons_self
        have hstep : ∑ t ∈ T, (if decide (x.2 = t) = true
                then x :: xs.filter (fun y => decide (y.2 = t))
              else xs.filter (fun y => decide (y.2 = t))).length
            = (∑ t ∈ T, (xs.filter fun y => decide (y.2 = t)).length)
              + ∑ t ∈ T, if x.2 = t then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : x.2 = t
          · simp [ht]
          · simp [ht]
        rw [hstep, Finset.sum_ite_eq T x.2, ite_eq_left hxT]
    exact le_of_eq (haux L fun x hx => List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩))
  calc L.length
      ≤ ∑ t ∈ T, (L.filter fun x => decide (x.2 = t)).length := hL_le
    _ ≤ ∑ t ∈ T, ((st.lastRetx j).filter fun x => decide (x.2 = t)).length :=
        Finset.sum_le_sum fun t _ => (List.filter_sublist.filter _).length_le
    _ ≤ ∑ _t ∈ T, p.arqBatchCap := Finset.sum_le_sum fun t ht => hts_cnt t (hT_sub t ht)
    _ = T.card * p.arqBatchCap := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ c * p.arqBatchCap := Nat.mul_le_mul_right p.arqBatchCap hT_card

private theorem hostAt_log_audioRetx_le_reading (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (j : H) :
    ∀ n, ∀ y ∈ (hostAt cfg p w la n cfg.sender).log .audioRetx j,
      y.1 ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  | 0, _, hy => absurd hy List.not_mem_nil
  | n + 1, y, hy => by
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    have hstep_mono : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (n + 1)) :=
      (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono _ w la (Nat.le_succ n))
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat] at hy
      set st := hostAt cfg p w la n cfg.sender
      set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      set e : HostEvent H R ℝ := ⟨now, toObs obs⟩
      have hsub := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
        now .audioRetx j (handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e))
        ((handlerOutcome cfg p cfg.sender st e).state.log, [])
      rw [handlerOutcome_log cfg p cfg.sender] at hsub
      rw [stepHost_log_eq, handlerOutcome_log cfg p cfg.sender] at hy
      rcases List.mem_append.1 (hsub.subset hy) with hold | hnew
      · exact (hostAt_log_audioRetx_le_reading cfg p w la j n y hold).trans hstep_mono
      · obtain ⟨c, -, hcy⟩ := List.mem_map.1 hnew
        have hy1 : y.1 = now := (congrArg Prod.fst hcy).symm
        rw [hy1]; exact hstep_mono
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
      rw [hsame] at hy
      exact (hostAt_log_audioRetx_le_reading cfg p w la j n y hy).trans hstep_mono

/-- Every timestamp stored in `(hostAt cfg p w la n cfg.sender).lastRetx j` is at most the
sender clock reading at step `n`. -/
theorem hostAt_lastRetx_le_reading (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound) (w : World H R) (la : ℕ+)
    (j : H)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (n : ℕ) :
    ∀ x ∈ (hostAt cfg p w la n cfg.sender).lastRetx j,
      x.2 ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) := by
  intro x hx
  have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
  obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
  rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
  · rw [← hy1]
    exact hostAt_log_audioRetx_le_reading cfg p w la j n y hy
  · linarith

omit [DecidableEq H] in
/-- Every block `s` with `onRetxCooldown = true` is a first component of a recent `lastRetx` entry,
so the finset of all blocks on cooldown at step `n` has cardinality at most
`(⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1) * p.arqBatchCap`. -/
theorem card_blocks_onCooldown_le {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    (htick : 0 < p.tick) {j : H} {st : HostState H R ℝ} {now₀ : ℝ}
    (hinv : LastRetxInv cfg p j st now₀)
    {now : ℝ} (hle : ∀ x ∈ st.lastRetx j, x.2 ≤ now) (U : Finset ℕ) :
    (U.filter fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true).card
      ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap := by
  let L := (st.lastRetx j).filter fun e => decide (now - e.2 ≤ p.retxCooldown)
  have hsub : U.filter (fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true)
      ⊆ (L.map Prod.fst).toFinset := by
    intro s hs
    have hc := (Finset.mem_filter.1 hs).2
    obtain ⟨e, he, hdec⟩ := List.any_eq_true.1 hc
    obtain ⟨rfl, hle_cd⟩ := of_decide_eq_true hdec
    exact List.mem_toFinset.2
      (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true hle_cd⟩, rfl⟩)
  calc (U.filter fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true).card
      ≤ (L.map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L.map Prod.fst).length := List.toFinset_card_le _
    _ = L.length := List.length_map Prod.fst
    _ ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap :=
        card_onCooldown_le_of_paced htick hinv hle

private theorem mem_retransmissionStep_lastRetx_of_emitted (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ)
    (hbatch_cap : p.arqBatchCap ≤ p.cacheCap) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      q.Nodup →
      acc.1.length ≤ p.arqBatchCap →
      (∀ x ∈ acc.1, retxSeqOf x ∉ q) →
      (∀ s ∈ acc.1.map retxSeqOf, (s, now) ∈ acc.2) →
      (acc.2.map Prod.fst).Nodup →
      acc.2.Pairwise (fun a b => a.2 ≤ b.2) →
      (∀ x ∈ acc.2, x.2 ≤ now) →
      (acc.2.filter fun e => decide (e.2 = now)).length ≤ acc.1.length →
      ∀ s ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1.map retxSeqOf,
        (s, now) ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).2
  | [], acc, _, _, _, hacc_mem, _, _, _, _ => hacc_mem
  | u :: q, acc, hnd, hlen, hnotq, hacc_mem, hnd2, hmono, hle_now, hcnt => by
    obtain ⟨huq, hndq⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    set acc' := retransmissionStep cfg p st origin now acc u with hacc'
    have hstep_ok : acc'.1.length ≤ p.arqBatchCap
        ∧ (∀ x ∈ acc'.1, retxSeqOf x ∉ q)
        ∧ (∀ s ∈ acc'.1.map retxSeqOf, (s, now) ∈ acc'.2)
        ∧ (acc'.2.map Prod.fst).Nodup
        ∧ acc'.2.Pairwise (fun a b => a.2 ≤ b.2)
        ∧ (∀ x ∈ acc'.2, x.2 ≤ now)
        ∧ (acc'.2.filter fun e => decide (e.2 = now)).length ≤ acc'.1.length := by
      dsimp only [acc', retransmissionStep]
      split_ifs with hc
      · cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
        | none =>
          exact ⟨hlen, fun x hx hm => hnotq x hx (List.mem_cons_of_mem u hm),
            hacc_mem, hnd2, hmono, hle_now, hcnt⟩
        | some e =>
          have he1 : e.1 = u := by
            have h1 := List.find?_some hfind; simp only [decide_eq_true_eq] at h1; exact h1.1
          have hcap1 : 1 ≤ p.cacheCap := by omega
          have hlen' : (acc.1 ++ [(origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
              (syncFor cfg p st origin), e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))]).length
              ≤ p.arqBatchCap := by simp only [List.length_append, List.length_singleton]; omega
          obtain ⟨r1, -, r3, r4, r5, -⟩ :=
            recordRetx_step_inv (p := p) (s := u) hnd2 hmono hle_now
          set f := acc.2.filter fun z => !decide (z.1 = u) with hf
          have hmono_f : f.Pairwise (fun a b => a.2 ≤ b.2) := hmono.sublist List.filter_sublist
          have hle_f : ∀ z ∈ f, z.2 ≤ now := fun z hz => hle_now z (List.mem_filter.1 hz).1
          refine ⟨hlen', fun x hx => ?_, fun s hs => ?_, r1, r3, fun x hx => ?_, ?_⟩
          · rcases List.mem_append.1 hx with h1 | h1
            · exact fun hm => hnotq x h1 (List.mem_cons_of_mem u hm)
            · rw [List.mem_singleton.1 h1]; simpa [retxSeqOf, he1] using huq
          · rw [List.map_append, List.map_singleton, retxSeqOf, he1] at hs
            rcases List.mem_append.1 hs with h1 | h1
            · have hs_ne : s ≠ u := by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
                exact fun heq => hnotq x hx (heq ▸ List.mem_cons_self)
              have hs_f : (s, now) ∈ f :=
                List.mem_filter.2 ⟨hacc_mem s h1, by simp [hs_ne]⟩
              refine mem_pushBounded_of_tail hs_f fun a b hfab => ?_
              have hpw : (a ++ (s, now) :: b).Pairwise (fun x y => x.2 ≤ y.2) := by
                rw [← hfab]; exact hmono_f
              have hb_now : ∀ z ∈ b, z.2 = now := fun z hz => by
                have hpair := (List.pairwise_append.1 hpw).2.1
                have hge : now ≤ z.2 := (List.pairwise_cons.1 hpair).1 z hz
                have hzf : z ∈ f := by
                  rw [hf, hfab]; exact List.mem_append_right a (List.mem_cons_of_mem _ hz)
                exact le_antisymm (hle_f z hzf) hge
              have hsub_sb : ((s, now) :: b).Sublist f := by
                rw [hf, hfab]; exact List.sublist_append_right a ((s, now) :: b)
              have hfilt_eq : (((s, now) :: b).filter fun z => decide (z.2 = now))
                  = (s, now) :: b := by
                refine List.filter_eq_self.2 fun z hz => decide_eq_true ?_
                rcases List.mem_cons.1 hz with rfl | hz'
                · rfl
                · exact hb_now z hz'
              have hlen_sb : b.length + 1 ≤ (f.filter fun z => decide (z.2 = now)).length := by
                calc b.length + 1 = ((s, now) :: b).length := by simp
                  _ = (((s, now) :: b).filter fun z => decide (z.2 = now)).length := by
                      rw [hfilt_eq]
                  _ ≤ (f.filter fun z => decide (z.2 = now)).length := (hsub_sb.filter _).length_le
              have hf_le : (f.filter fun z => decide (z.2 = now)).length
                  ≤ (acc.2.filter fun z => decide (z.2 = now)).length :=
                (List.filter_sublist.filter _).length_le
              omega
            · rw [List.mem_singleton.1 h1]; exact pushBounded_mem_self hcap1 (u, now) f
          · rcases r4 x hx with h1 | rfl
            · exact hle_now x h1
            · exact le_rfl
          · simp only [List.length_append, List.length_singleton]; omega
      · exact ⟨hlen, fun x hx hm => hnotq x hx (List.mem_cons_of_mem u hm),
          hacc_mem, hnd2, hmono, hle_now, hcnt⟩
    exact mem_retransmissionStep_lastRetx_of_emitted cfg p st origin now hbatch_cap q acc'
      hndq hstep_ok.1 hstep_ok.2.1 hstep_ok.2.2.1 hstep_ok.2.2.2.1 hstep_ok.2.2.2.2.1
      hstep_ok.2.2.2.2.2.1 hstep_ok.2.2.2.2.2.2

private theorem foldl_retransmissionStep_preserve_cool (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) (s : ℕ)
    (t0 : ℝ) (hcd : now - t0 ≤ p.retxCooldown)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    (hcool_st : ((st.lastRetx origin).filter fun e => decide (now - e.2 ≤ p.retxCooldown)).length
      ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      acc.1.length ≤ p.arqBatchCap →
      (acc.2.map Prod.fst).Nodup →
      acc.2.Pairwise (fun a b => a.2 ≤ b.2) →
      (∀ x ∈ acc.2, x.2 ≤ now) →
      (∀ x ∈ acc.2, x ∈ st.lastRetx origin ∨ x.2 = now) →
      (acc.2.filter fun e => decide (e.2 = now)).length ≤ acc.1.length →
      (∃ t, (s, t) ∈ acc.2 ∧ t0 ≤ t) →
      ∃ t, (s, t) ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).2 ∧ t0 ≤ t
  | [], _, _, _, _, _, _, _, hex => hex
  | u :: q, acc, hlen, hnd, hmono, hle, hsrc, hcnt, ⟨t, hst_mem, ht0⟩ => by
    rw [List.foldl_cons]
    set acc' := retransmissionStep cfg p st origin now acc u with hacc'
    have hstep : acc'.1.length ≤ p.arqBatchCap
        ∧ (acc'.2.map Prod.fst).Nodup
        ∧ acc'.2.Pairwise (fun a b => a.2 ≤ b.2)
        ∧ (∀ x ∈ acc'.2, x.2 ≤ now)
        ∧ (∀ x ∈ acc'.2, x ∈ st.lastRetx origin ∨ x.2 = now)
        ∧ (acc'.2.filter fun e => decide (e.2 = now)).length ≤ acc'.1.length
        ∧ (∃ t', (s, t') ∈ acc'.2 ∧ t0 ≤ t') := by
      dsimp only [acc', retransmissionStep]
      split_ifs with hc
      · cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
        | none => exact ⟨hlen, hnd, hmono, hle, hsrc, hcnt, ⟨t, hst_mem, ht0⟩⟩
        | some e =>
          have hcap1 : 1 ≤ p.cacheCap := by
            have : 1 ≤ p.arqBatchCap := by omega
            have : p.arqBatchCap ≤ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2)
                * p.arqBatchCap := Nat.le_mul_of_pos_left _ (by omega)
            omega
          obtain ⟨r1, -, r3, r4, r5, -⟩ :=
            recordRetx_step_inv (p := p) (s := u) hnd hmono hle
          set f := acc.2.filter fun z => !decide (z.1 = u) with hf
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, r1, r3,
            fun x hx => ?_, fun x hx => ?_,
            by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
          · rcases r4 x hx with h1 | rfl
            · exact hle x h1
            · exact le_rfl
          · rcases r4 x hx with h1 | rfl
            · exact hsrc x h1
            · exact Or.inr rfl
          · by_cases hsu : s = u
            · subst hsu
              refine ⟨now, pushBounded_mem_self hcap1 (s, now) f, ?_⟩
              exact ht0.trans (hle (s, t) hst_mem)
            · refine ⟨t, ?_, ht0⟩
              have hsf : (s, t) ∈ f := List.mem_filter.2 ⟨hst_mem, by simp [hsu]⟩
              have hmono_f : f.Pairwise (fun a b => a.2 ≤ b.2) :=
                hmono.sublist List.filter_sublist
              have hnd_f : f.Nodup :=
                List.Nodup.of_map Prod.fst ((List.filter_sublist.map Prod.fst).nodup hnd)
              refine mem_pushBounded_of_tail hsf fun a b hfab => ?_
              have hsub_sb : ((s, t) :: b).Sublist f := by
                rw [hf, hfab]; exact List.sublist_append_right a ((s, t) :: b)
              have hsb_nd : ((s, t) :: b).Nodup := hsub_sb.nodup hnd_f
              have hb_ge : ∀ z ∈ b, t ≤ z.2 := fun z hz => by
                have hpw : (a ++ (s, t) :: b).Pairwise (fun x y => x.2 ≤ y.2) := by
                  rw [← hfab]; exact hmono_f
                exact (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 z hz
              let bNow := ((s, t) :: b).filter fun z => decide (z.2 = now)
              let bOld := ((s, t) :: b).filter fun z => !decide (z.2 = now)
              have hsplit_len : b.length + 1 = bNow.length + bOld.length := by
                have hpart : ∀ (l : List (ℕ × ℝ)) (q : ℕ × ℝ → Bool),
                    l.length = (l.filter q).length + (l.filter fun z => !q z).length := by
                  intro l q
                  induction l with
                  | nil => rfl
                  | cons y ys ihy =>
                    simp only [List.length_cons, List.filter_cons]
                    cases q y <;> simp <;> omega
                simpa [bNow, bOld] using hpart ((s, t) :: b) (fun z => decide (z.2 = now))
              have hbNow_le : bNow.length ≤ acc.1.length := by
                calc bNow.length ≤ (f.filter fun z => decide (z.2 = now)).length :=
                      (hsub_sb.filter _).length_le
                  _ ≤ (acc.2.filter fun z => decide (z.2 = now)).length :=
                      (List.filter_sublist.filter _).length_le
                  _ ≤ acc.1.length := hcnt
              have hbOld_le : bOld.length
                  ≤ ((st.lastRetx origin).filter fun e =>
                      decide (now - e.2 ≤ p.retxCooldown)).length := by
                have hbOld_nd : bOld.Nodup := List.filter_sublist.nodup hsb_nd
                have hsub_fin : bOld.toFinset
                    ⊆ ((st.lastRetx origin).filter fun e =>
                        decide (now - e.2 ≤ p.retxCooldown)).toFinset := by
                  intro z hz
                  have hz' := List.mem_toFinset.1 hz
                  have hz_sb := (List.mem_filter.1 hz').1
                  have hz_ne : z.2 ≠ now := by simpa using (List.mem_filter.1 hz').2
                  have hz_f : z ∈ f := hsub_sb.subset hz_sb
                  have hz_acc : z ∈ acc.2 := (List.mem_filter.1 hz_f).1
                  have hz_st : z ∈ st.lastRetx origin :=
                    (hsrc z hz_acc).resolve_right hz_ne
                  have hz_t : t ≤ z.2 := by
                    rcases List.mem_cons.1 hz_sb with rfl | hzb
                    · exact le_rfl
                    · exact hb_ge z hzb
                  exact List.mem_toFinset.2 (List.mem_filter.2
                    ⟨hz_st, decide_eq_true (by linarith)⟩)
                calc bOld.length = bOld.toFinset.card := (List.toFinset_card_of_nodup hbOld_nd).symm
                  _ ≤ ((st.lastRetx origin).filter fun e =>
                        decide (now - e.2 ≤ p.retxCooldown)).toFinset.card :=
                      Finset.card_le_card hsub_fin
                  _ ≤ ((st.lastRetx origin).filter fun e =>
                        decide (now - e.2 ≤ p.retxCooldown)).length := List.toFinset_card_le _
              have hc1 : bNow.length + 1 ≤ p.arqBatchCap := by omega
              have hmul_eq : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap
                  = (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap
                    + p.arqBatchCap := by ring
              omega
      · exact ⟨hlen, hnd, hmono, hle, hsrc, hcnt, ⟨t, hst_mem, ht0⟩⟩
    exact foldl_retransmissionStep_preserve_cool cfg p st origin now s t0 hcd hcap_big hcool_st
      q acc' hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2.1
      hstep.2.2.2.2.2.2

/-- **Cooldown preservation along a run (`onRetxCooldown_preserved_of_paced`):**
if block `s` is emitted in a paced `.feedback` step `n₁` on `cfg.sender` from `j`, then at every
later step `n₂ > n₁` whose sender clock reading is within `p.retxCooldown` of `n₁`'s reading,
`onRetxCooldown p.retxCooldown ((hostAt cfg p w la n₂ cfg.sender).lastRetx j) now₂ s = true`. -/
theorem onRetxCooldown_preserved_of_paced (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound)
    (w : World H R) (la : ℕ+) (j : H)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    {n₁ n₂ : ℕ} (hn : n₁ < n₂) {ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat₁ : HandlesAt (adaptiveCodedSolution cfg p) w la n₁ cfg.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hpaced₁ : arqPaced p (hostAt cfg p w la n₁ cfg.sender) j
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁)) = true)
    {s : ℕ}
    (hemit : s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n₁ cfg.sender)
      ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁),
        .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf)
    (hdt : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)
      - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁)
      ≤ p.retxCooldown) :
    onRetxCooldown p.retxCooldown ((hostAt cfg p w la n₂ cfg.sender).lastRetx j)
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)) s = true := by
  set t₁ := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁) with ht₁
  have hbatch_cap : p.arqBatchCap ≤ p.cacheCap :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans hcap_big
  have hbase : ∃ t, (s, t) ∈ (hostAt cfg p w la (n₁ + 1) cfg.sender).lastRetx j ∧ t₁ ≤ t := by
    refine ⟨t₁, ?_, le_rfl⟩
    rw [hostAt_succ cfg p w la hat₁]
    set st₁ := hostAt cfg p w la n₁ cfg.sender
    have hinv₁ := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n₁
    obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv₁.exists_ts
    have hle₁ : ∀ x ∈ st₁.lastRetx j, x.2 + 3 * p.tick / 4 ≤ t₁ := fun x hx => by
      rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
      · have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced₁ y hy)
        linarith
      · linarith
    have hzero₁ : ((st₁.lastRetx j).filter fun x => decide (x.2 = t₁)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hdec; have := hle₁ x hx; have : x.2 = t₁ := of_decide_eq_true hdec; linarith
    set st0 := if st₁.ticking then st₁ else { st₁ with epochStart := t₁ }
    set st1 : HostState H R ℝ :=
      { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
    have hp1 : arqPaced p st1 j t₁ = true := by dsimp only [st1, st0]; split_ifs <;> exact hpaced₁
    have hlr1 : st1.lastRetx j = st₁.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
    have hstep1 : retransmissionStep cfg p st1 j t₁ = retransmissionStep cfg p st₁ j t₁ := by
      dsimp only [st1, st0]; split_ifs <;> rfl
    have hlr_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st₁
        ⟨t₁, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).1.lastRetx j
        = ((retransmissionQueue st₁ j miss).foldl
            (retransmissionStep cfg p st₁ j t₁) ([], st₁.lastRetx j)).2 := by
      rw [stepHost_lastRetx_eq]
      dsimp only [handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
      rw [receiveFeedback_lastRetx_eq, hp1, ite_eq_left rfl, hlr1, hstep1]; rfl
    have haud_eq : (handlerOutcome cfg p cfg.sender st₁
        ⟨t₁, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio
        = ((retransmissionQueue st₁ j miss).foldl
            (retransmissionStep cfg p st₁ j t₁) ([], st₁.lastRetx j)).1 := by
      dsimp only [handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
      rw [receiveFeedback_audio cfg p j st1 t₁ ep miss stats, hp1]
      simp only [↓reduceIte, hlr1, hstep1]; rfl
    rw [toObs, hlr_eq]
    rw [haud_eq] at hemit
    exact mem_retransmissionStep_lastRetx_of_emitted cfg p st₁ j t₁ hbatch_cap
      (retransmissionQueue st₁ j miss) ([], st₁.lastRetx j) (nodup_sortNat (List.nodup_dedup _))
      (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      hinv₁.nodup_keys hinv₁.mono_time (fun x hx => by linarith [hle₁ x hx])
      (by rw [hzero₁]; exact Nat.zero_le _) s hemit
  have hpres : ∀ m, n₁ + 1 ≤ m → m ≤ n₂ →
      ∃ t, (s, t) ∈ (hostAt cfg p w la m cfg.sender).lastRetx j ∧ t₁ ≤ t := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with hmeq | hlt
      · rw [← hmeq]; exact hbase
      · have ih' := ih (by omega) (by omega)
        obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
          coded_step (adaptiveCodedSolution cfg p) w la m
        have hviews : ((adaptiveCodedSolution cfg p).states w la (m + 1)).views
            = Function.update ((adaptiveCodedSolution cfg p).states w la m).views h
              (((adaptiveCodedSolution cfg p).states w la m).views h
                ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la m), obs⟩]) := by
          rw [hv', handle_views_eq, hv]
        by_cases hh : h = cfg.sender
        · subst hh
          have hatm : HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender obs := by
            unfold HandlesAt; rw [hviews, Function.update_self]
          rw [hostAt_succ cfg p w la hatm]
          set stm := hostAt cfg p w la m cfg.sender
          set nowm := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)
          set em : HostEvent H R ℝ := ⟨nowm, toObs obs⟩
          by_cases hfb : ∃ ep' miss' stats' cs' br' stp',
              obs = .received j (.feedback ep' miss' stats', cs') br' stp'
                ∧ arqPaced p stm j nowm = true
          · obtain ⟨ep', miss', stats', cs', br', stp', rfl, hpacedm⟩ := hfb
            have hinvm := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr m
            obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinvm.exists_ts
            have hlem : ∀ x ∈ stm.lastRetx j, x.2 + 3 * p.tick / 4 ≤ nowm := fun x hx => by
              rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
              · have h1 := of_decide_eq_true (List.all_eq_true.1 hpacedm y hy)
                linarith
              · linarith
            have hzerom : ((stm.lastRetx j).filter fun x => decide (x.2 = nowm)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro x hx hdec; have := hlem x hx; have : x.2 = nowm := of_decide_eq_true hdec
              linarith
            have hcdm : nowm - t₁ ≤ p.retxCooldown := by
              have hmn2 : nowm ≤ (w.clock cfg.sender).read
                  ((adaptiveCodedSolution cfg p).eventTime w la n₂) :=
                (w.clock cfg.sender).strictMono.monotone
                  (CodedSolution.eventTime_mono _ w la (by omega))
              linarith
            have hcoolm := card_onCooldown_le_of_paced htick hinvm
              (fun x hx => by linarith [hlem x hx])
            set st0 := if stm.ticking then stm else { stm with epochStart := nowm }
            set st1 : HostState H R ℝ :=
              { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
            have hp1 : arqPaced p st1 j nowm = true := by
              dsimp only [st1, st0]; split_ifs <;> exact hpacedm
            have hlr1 : st1.lastRetx j = stm.lastRetx j := by
              dsimp only [st1, st0]; split_ifs <;> rfl
            have hstep1 : retransmissionStep cfg p st1 j nowm
                = retransmissionStep cfg p stm j nowm := by
              dsimp only [st1, st0]; split_ifs <;> rfl
            have hlr_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender stm em).1.lastRetx j
                = ((retransmissionQueue stm j miss').foldl
                    (retransmissionStep cfg p stm j nowm) ([], stm.lastRetx j)).2 := by
              rw [stepHost_lastRetx_eq]
              dsimp only [em, toObs, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
              rw [receiveFeedback_lastRetx_eq, hp1, ite_eq_left rfl, hlr1, hstep1]; rfl
            rw [hlr_eq]
            exact foldl_retransmissionStep_preserve_cool cfg p stm j nowm s t₁ hcdm hcap_big
              hcoolm (retransmissionQueue stm j miss') ([], stm.lastRetx j) (Nat.zero_le _)
              hinvm.nodup_keys hinvm.mono_time (fun x hx => by linarith [hlem x hx])
              (fun _ h => Or.inl h) (by rw [hzerom]; exact Nat.zero_le _) ih'
          · have hsame_lr : (stepHost Nat.floor Int.floor cfg p cfg.sender stm em).1.lastRetx j
                = stm.lastRetx j := by
              rw [stepHost_lastRetx_eq]
              dsimp only [em, handlerOutcome]
              set st0 := if stm.ticking then stm else { stm with epochStart := nowm }
              have h0 : st0.lastRetx j = stm.lastRetx j := by dsimp only [st0]; split_ifs <;> rfl
              cases hobs : obs with
              | handed _ _ | asked _ _ _ => exact h0
              | timer => dsimp only [toObs, stepTimer]; rw [ite_eq_left rfl]; exact h0
              | received orig cont br' stp' =>
                rcases cont with ⟨msg, cs'⟩
                cases msg with
                | ping _ => dsimp only [toObs, stepReceived]; split_ifs <;> exact h0
                | pong _ _ _ =>
                  dsimp only [toObs, stepReceived, receivePong]; rw [ite_eq_left rfl]
                  split <;> exact h0
                | edgeReport _ _ => dsimp only [toObs, stepReceived]; split_ifs <;> exact h0
                | sync _ => dsimp only [toObs, stepReceived]; rw [ite_eq_left rfl]; exact h0
                | audio _ _ _ _ _ _ =>
                  dsimp only [toObs, stepReceived]; rw [ite_eq_left rfl]; exact h0
                | feedback ep' miss' stats' =>
                  dsimp only [toObs, stepReceived]; rw [ite_eq_left rfl]
                  by_cases hoj : orig = j
                  · subst hoj
                    have hnp : arqPaced p stm orig nowm ≠ true := fun hp =>
                      hfb ⟨ep', miss', stats', cs', br', stp', hobs, hp⟩
                    have hpf : arqPaced p stm orig nowm = false := Bool.eq_false_iff.2 hnp
                    set st1 : HostState H R ℝ :=
                      { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
                    have hp1 : arqPaced p st1 orig nowm = false := by
                      have : st1.log .audioRetx orig = stm.log .audioRetx orig := by
                        dsimp only [st1, st0]; split_ifs <;> rfl
                      unfold arqPaced; rw [this]; exact hpf
                    rw [receiveFeedback_lastRetx_eq, hp1, ite_eq_right Bool.false_ne_true]
                    exact h0
                  · unfold receiveFeedback; dsimp only
                    rw [Function.update_of_ne (Ne.symm hoj)]; exact h0
            rw [hsame_lr]; exact ih'
        · have hsame : hostAt cfg p w la (m + 1) cfg.sender = hostAt cfg p w la m cfg.sender := by
            unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
          rw [hsame]; exact ih'
  obtain ⟨t, ht_mem, ht1⟩ := hpres n₂ hn le_rfl
  unfold onRetxCooldown
  exact List.any_eq_true.2 ⟨(s, t), ht_mem, decide_eq_true ⟨rfl, by linarith⟩⟩

/-- **Permanent disappearance from `missing` once delivered (`receiver_not_missing_of_brought`):**
if a non-sender host `j` handles an `.audio` message at step `n_arr` whose brought frame set
contains `s * cfg.capBlock` (with `0 < cfg.capBlock`), then `s ∉ (hostAt cfg p w la n j).missing`
for EVERY later step `n > n_arr` (even after `s` falls out of `rxSeen`). -/
theorem receiver_not_missing_of_brought (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {j : H} (hj : j ≠ cfg.sender) (hcb : 0 < cfg.capBlock)
    {n_arr : ℕ} {orig : H} {seq first : ℕ} {capRead tgtLat : ℝ} {fresh : Bool}
    {info : SyncInfo R ℝ} {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
      (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp))
    {s : ℕ} (hs_br : s * cfg.capBlock ∈ br) :
    ∀ n, n_arr < n →
      (∃ top, (hostAt cfg p w la n j).rxMax = some top ∧ s ≤ top)
        ∧ s ∉ (hostAt cfg p w la n j).missing := by
  have hfold_max : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc
      ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons a l ih =>
      intro acc
      have h1 := ih (max acc a)
      refine ⟨(le_max_left acc a).trans h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact (le_max_right acc x).trans h1.1
      · exact h1.2 x hx'
  have hbase : (∃ top, (hostAt cfg p w la (n_arr + 1) j).rxMax = some top ∧ s ≤ top)
      ∧ s ∉ (hostAt cfg p w la (n_arr + 1) j).missing := by
    rw [hostAt_succ cfg p w la hat]
    set st := hostAt cfg p w la n_arr j
    set now := (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_arr)
    set st0 := if st.ticking then st else { st with epochStart := now }
    set st1 : HostState H R ℝ :=
      applySync { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) } info
    have hstep_rx : (stepHost Nat.floor Int.floor cfg p j st
        ⟨now, .received orig (.audio seq first capRead tgtLat fresh info) (br.sort (· ≤ ·)) stp⟩
        ).1.rxMax = (receiveAudio Nat.floor cfg p j st1 now seq first capRead tgtLat
          (br.sort (· ≤ ·))).1.rxMax := by
      rw [stepHost_rxMax_eq]
      dsimp only [handlerOutcome, stepReceived]; rw [ite_eq_right hj]
    have hstep_miss : (stepHost Nat.floor Int.floor cfg p j st
        ⟨now, .received orig (.audio seq first capRead tgtLat fresh info) (br.sort (· ≤ ·)) stp⟩
        ).1.missing = (receiveAudio Nat.floor cfg p j st1 now seq first capRead tgtLat
          (br.sort (· ≤ ·))).1.missing := by
      rw [stepHost_missing_eq]
      dsimp only [handlerOutcome, stepReceived]; rw [ite_eq_right hj]
    rw [toObs, hstep_rx, hstep_miss]
    unfold receiveAudio; dsimp only
    have hs_bb : s ∈ ((br.sort (· ≤ ·)).map fun n => n / cfg.capBlock).dedup := by
      rw [List.mem_dedup, List.mem_map]
      exact ⟨s * cfg.capBlock, (Finset.mem_sort _).2 hs_br, Nat.mul_div_cancel s hcb⟩
    have hs_le_mb : s ≤ (((br.sort (· ≤ ·)).map fun n => n / cfg.capBlock).dedup).foldl max seq :=
      (hfold_max _ seq).2 s hs_bb
    refine ⟨⟨_, rfl, hs_le_mb.trans (le_max_left _ _)⟩, fun hm => ?_⟩
    have hopen := (List.mem_filter.1 hm).1
    rw [mem_sortNat] at hopen
    have hns := of_decide_eq_true (List.mem_filter.1 hopen).2
    exact hns (List.mem_dedup.2 (List.mem_append_right _ hs_bb))
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hneq | hlt
    · rw [← hneq]; exact hbase
    · obtain ⟨⟨top, hrx, hs_top⟩, hmiss⟩ := ih (by omega)
      obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
        coded_step (adaptiveCodedSolution cfg p) w la n
      have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
          = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
            (((adaptiveCodedSolution cfg p).states w la n).views h
              ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
        rw [hv', handle_views_eq, hv]
      by_cases hh : h = j
      · subst h
        have hatn : HandlesAt (adaptiveCodedSolution cfg p) w la n j obs := by
          unfold HandlesAt; rw [hviews, Function.update_self]
        rw [hostAt_succ cfg p w la hatn]
        set st := hostAt cfg p w la n j
        set now := (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        set e : HostEvent H R ℝ := ⟨now, toObs obs⟩
        set st0 := if st.ticking then st else { st with epochStart := now }
        have h0_rx : st0.rxMax = some top := by dsimp only [st0]; split_ifs <;> exact hrx
        have h0_ms : s ∉ st0.missing := by dsimp only [st0]; split_ifs <;> exact hmiss
        cases obs with
        | handed _ _ =>
          refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
          · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome]; exact h0_rx
          · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome]; exact h0_ms
        | asked _ _ _ =>
          refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
          · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome]; exact h0_rx
          · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome]; exact h0_ms
        | timer =>
          refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
          · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome, stepTimer]
            rw [ite_eq_right hj]; exact h0_rx
          · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome, stepTimer]
            rw [ite_eq_right hj]; exact h0_ms
        | received orig' cont' br' stp' =>
          rcases cont' with ⟨msg', cs'⟩
          cases msg' with
          | ping _ =>
            refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
            · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              split_ifs <;> exact hrx
            · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              split_ifs <;> exact hmiss
          | pong _ _ _ =>
            refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
            · rw [stepHost_rxMax_eq]
              dsimp only [e, toObs, handlerOutcome, stepReceived, receivePong]
              rw [ite_eq_right hj]; exact h0_rx
            · rw [stepHost_missing_eq]
              dsimp only [e, toObs, handlerOutcome, stepReceived, receivePong]
              rw [ite_eq_right hj]; exact h0_ms
          | edgeReport _ _ =>
            refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
            · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              split_ifs <;> exact hrx
            · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              split_ifs <;> exact hmiss
          | sync inf' =>
            refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
            · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              rw [ite_eq_right hj]; exact (applySync_rxMax_eq _ inf').1.trans h0_rx
            · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              rw [ite_eq_right hj]
              rw [(applySync_rxMax_eq _ inf').2]; exact h0_ms
          | feedback _ _ _ =>
            refine ⟨⟨top, ?_, hs_top⟩, ?_⟩
            · rw [stepHost_rxMax_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              rw [ite_eq_right hj]; exact h0_rx
            · rw [stepHost_missing_eq]; dsimp only [e, toObs, handlerOutcome, stepReceived]
              rw [ite_eq_right hj]; exact h0_ms
          | audio seq' first' cr' tl' fr' inf' =>
            set st1' : HostState H R ℝ :=
              applySync { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
                inf'
            have h1_rx : st1'.rxMax = some top :=
              (applySync_rxMax_eq _ inf').1.trans h0_rx
            have h1_ms : s ∉ st1'.missing := by
              rw [(applySync_rxMax_eq _ inf').2]; exact h0_ms
            have hrx' : (stepHost Nat.floor Int.floor cfg p j st e).1.rxMax
                = (receiveAudio Nat.floor cfg p j st1' now seq' first' cr' tl'
                    (br'.sort (· ≤ ·))).1.rxMax := by
              rw [stepHost_rxMax_eq]
              dsimp only [e, toObs, handlerOutcome, stepReceived]; rw [ite_eq_right hj]
            have hms' : (stepHost Nat.floor Int.floor cfg p j st e).1.missing
                = (receiveAudio Nat.floor cfg p j st1' now seq' first' cr' tl'
                    (br'.sort (· ≤ ·))).1.missing := by
              rw [stepHost_missing_eq]
              dsimp only [e, toObs, handlerOutcome, stepReceived]; rw [ite_eq_right hj]
            rw [hrx', hms']
            unfold receiveAudio; dsimp only
            rw [h1_rx]; dsimp only [Option.map_some, Option.getD_some]
            refine ⟨⟨_, rfl, hs_top.trans (le_max_right _ _)⟩, fun hm => ?_⟩
            have hopen := (List.mem_filter.1 hm).1
            rw [mem_sortNat] at hopen
            rcases List.mem_append.1 (List.mem_filter.1 hopen).1 with h1 | h1
            · exact h1_ms h1
            · have hrg := (List.mem_filter.1 h1).1
              obtain ⟨i, -, hi⟩ := List.mem_range'.1 hrg
              omega
      · have hsame : hostAt cfg p w la (n + 1) j = hostAt cfg p w la n j := by
          unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
        rw [hsame]; exact ⟨⟨top, hrx, hs_top⟩, hmiss⟩

/-- **Exact `c_dup = 1` for cleanly-delivered retransmissions (`retx_clean_card_le_one`):**
if `R_clean` is a finset of paced `.feedback` steps on `cfg.sender` from `j ≠ cfg.sender` with
reverse transit `≤ D_rev` and forward clean delivery `≤ D_fwd` under
`rateHi * (D_fwd + D_rev) ≤ p.retxCooldown`, then each block `s` is emitted non-wasted
(`(n, s) ∉ W`) in at most ONE step `n ∈ R_clean`. -/
theorem retx_clean_card_le_one (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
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
    {R_clean : Finset ℕ} {S : ℕ → Finset ℕ} {W : Finset (ℕ × ℕ)} {s : ℕ}
    (hfb : ∀ n ∈ R_clean, ∃ ep miss stats cs br stp n_fb,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp)
      ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
      ∧ (s ∈ S n →
          s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
              .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
          ∧ s ∈ miss
          ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
              ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) s
              = false)
      ∧ miss = (hostAt cfg p w la n_fb j).missing
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n
          - (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ D_rev)
    (hclean : ∀ n ∈ R_clean, s ∈ S n → (n, s) ∉ W →
      ∃ n_arr orig seq first capRead tgtLat fresh info cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
          (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
        ∧ s * cfg.capBlock ∈ br
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_arr
            ≤ (adaptiveCodedSolution cfg p).eventTime w la n + D_fwd) :
    (R_clean.filter fun n => s ∈ S n ∧ (n, s) ∉ W).card ≤ 1 := by
  refine Finset.card_le_one.2 fun n₁ hn₁ n₂ hn₂ => ?_
  by_contra hne
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ hn₂ n₁ hn₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨hR₁, hs₁, hW₁⟩ := Finset.mem_filter.1 hn₁
  obtain ⟨hR₂, hs₂, -⟩ := Finset.mem_filter.1 hn₂
  obtain ⟨ep₁, miss₁, stats₁, cs₁, br₁, stp₁, -, hat₁, hpaced₁, hemit₁, -, -⟩ := hfb n₁ hR₁
  obtain ⟨ep₂, miss₂, stats₂, cs₂, br₂, stp₂, n_fb₂, -, -, hemit₂, hmiss₂, hrev₂⟩ := hfb n₂ hR₂
  obtain ⟨h1_aud, -, -⟩ := hemit₁ hs₁
  obtain ⟨-, hs_miss₂, hcool₂⟩ := hemit₂ hs₂
  set t₁ := (adaptiveCodedSolution cfg p).eventTime w la n₁
  set t₂ := (adaptiveCodedSolution cfg p).eventTime w la n₂
  have ht₁₂ : t₁ ≤ t₂ := CodedSolution.eventTime_mono _ w la hlt.le
  by_cases hshort : t₂ - t₁ ≤ D_fwd + D_rev
  · have hdt : (w.clock cfg.sender).read t₂ - (w.clock cfg.sender).read t₁ ≤ p.retxCooldown :=
      (hclk t₁ t₂ ht₁₂).trans ((mul_le_mul_of_nonneg_left hshort hrate).trans hcd_cover)
    have hcool_true := onRetxCooldown_preserved_of_paced cfg p htick hpace_win w la j hmsg hfr
      hcap_big hlt hat₁ hpaced₁ h1_aud hdt
    rw [hcool₂] at hcool_true
    exact Bool.noConfusion hcool_true
  · obtain ⟨n_arr, orig, seq, first, cr, tl, fr, inf, cs_a, br_a, stp_a, hat_a, hs_br, harr⟩ :=
      hclean n₁ hR₁ hs₁ hW₁
    have hgt_t : (adaptiveCodedSolution cfg p).eventTime w la n_arr
        < (adaptiveCodedSolution cfg p).eventTime w la n_fb₂ := by linarith
    have hn_lt : n_arr < n_fb₂ := by
      by_contra hle
      have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hle)
      linarith
    have hnot_miss := (receiver_not_missing_of_brought cfg p w la hj hcb hat_a hs_br n_fb₂ hn_lt).2
    rw [← hmiss₂] at hnot_miss
    exact hnot_miss hs_miss₂

end LastRetxInvariants

/-! ## Section 2 — Clean-Feedback-to-Paced-Burst Injection & Busy-Period Conservation -/

section PacedBurstsAndConservation

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Clean-feedback-to-paced-burst injection (`exists_paced_bursts_of_clean_feedbacks`):**
for any finset `C_clean` of feedback steps on `cfg.sender` from `j` whose sender clock readings are
pairwise separated by `> 3 * p.tick / 4`, there exists an injection `φ : ℕ → ℕ` mapping `C_clean`
into paced (`arqPaced = true`) feedback steps on `cfg.sender` from `j` such that for each
`m ∈ C_clean`, `φ m ≤ m` and `now_m - 3 * p.tick / 4 < now_{φ m} ≤ now_m`. -/
theorem exists_paced_bursts_of_clean_feedbacks (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (w : World H R) (la : ℕ+) (j : H) {C_clean : Finset ℕ}
    (hfb : ∀ m ∈ C_clean, ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp))
    (hsep : ∀ m₁ ∈ C_clean, ∀ m₂ ∈ C_clean, m₁ < m₂ →
      3 * p.tick / 4 < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₁)) :
    ∃ φ : ℕ → ℕ, Set.InjOn φ C_clean ∧ ∀ m ∈ C_clean,
      φ m ≤ m
      ∧ (∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la (φ m) cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp))
      ∧ arqPaced p (hostAt cfg p w la (φ m) cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (φ m))) = true
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (φ m))
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (φ m))
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) := by
  classical
  have hex : ∀ m ∈ C_clean, ∃ n ≤ m,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp))
      ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) := by
    intro m hm
    have hmono : ∀ n' ≤ m,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m) :=
      fun n' hn' => (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono _ w la hn')
    rcases exists_paced_retx_in_window cfg p w la j m hmono with hp | ⟨n', hn', ep, miss, stats,
        cs, br, stp, hat', hlo, hhi, hp'⟩
    · exact ⟨m, le_rfl, hfb m hm, hp, by linarith, le_rfl⟩
    · exact ⟨n', hn'.le, ⟨ep, miss, stats, cs, br, stp, hat'⟩, hp', hlo, hhi⟩
  let φ : ℕ → ℕ := fun m => if h : m ∈ C_clean then (hex m h).choose else m
  refine ⟨φ, fun m₁ hm₁ m₂ hm₂ heq => ?_, fun m hm => by
    have hφ : φ m = (hex m hm).choose := dite_eq_left hm
    rw [hφ]; exact (hex m hm).choose_spec⟩
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ hm₂ m₁ hm₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have h1 := (hex m₁ hm₁).choose_spec
  have h2 := (hex m₂ hm₂).choose_spec
  have hφ1 : φ m₁ = (hex m₁ hm₁).choose := dite_eq_left hm₁
  have hφ2 : φ m₂ = (hex m₂ hm₂).choose := dite_eq_left hm₂
  rw [hφ1, hφ2] at heq
  rw [← heq] at h2
  have hsp := hsep m₁ hm₁ m₂ hm₂ hlt
  linarith [h1.2.2.2, h2.2.2.1]

theorem foldl_retransmissionStep_audio_props (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ)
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
      (∀ x ∈ acc.1, onRetxCooldown p.retxCooldown (st.lastRetx origin) now (retxSeqOf x) = false
        ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))) →
      (∀ v, onRetxCooldown p.retxCooldown (st.lastRetx origin) now v = true →
        onRetxCooldown p.retxCooldown acc.2 now v = true) →
      ∀ x ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1,
        onRetxCooldown p.retxCooldown (st.lastRetx origin) now (retxSeqOf x) = false
        ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
  | [], _, _, _, _, _, _, _, _, hacc, _, x, hx => hacc x hx
  | u :: q, acc, hnd, hlen, hnd2, hmono, hle, hsrc, hcnt, hacc, hcool_imp, x, hx => by
    obtain ⟨-, hndq⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons] at hx
    set acc' := retransmissionStep cfg p st origin now acc u with hacc'
    have hcool_imp' : ∀ v, onRetxCooldown p.retxCooldown (st.lastRetx origin) now v = true →
        onRetxCooldown p.retxCooldown acc'.2 now v = true := by
      intro v hv
      obtain ⟨e, he, hdec⟩ := List.any_eq_true.1 (hcool_imp v hv)
      obtain ⟨rfl, hcdv⟩ := of_decide_eq_true hdec
      have hpres := foldl_retransmissionStep_preserve_cool cfg p st origin now e.1 e.2 hcdv
        hcap_big hcool_st [u] acc hlen hnd2 hmono hle hsrc hcnt ⟨e.2, he, le_rfl⟩
      obtain ⟨t', ht'_mem, ht'_ge⟩ := hpres
      exact List.any_eq_true.2 ⟨(e.1, t'), ht'_mem, decide_eq_true ⟨rfl, by linarith⟩⟩
    have hstep : acc'.1.length ≤ p.arqBatchCap
        ∧ (acc'.2.map Prod.fst).Nodup
        ∧ acc'.2.Pairwise (fun a b => a.2 ≤ b.2)
        ∧ (∀ z ∈ acc'.2, z.2 ≤ now)
        ∧ (∀ z ∈ acc'.2, z ∈ st.lastRetx origin ∨ z.2 = now)
        ∧ (acc'.2.filter fun e => decide (e.2 = now)).length ≤ acc'.1.length
        ∧ (∀ y ∈ acc'.1, onRetxCooldown p.retxCooldown (st.lastRetx origin) now (retxSeqOf y)
            = false ∧ y.2.2 = (retxSeqOf y / (p.fecK : ℕ), retxSeqOf y % (p.fecK : ℕ))) := by
      dsimp only [acc', retransmissionStep]
      split_ifs with hc
      · cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
        | none => exact ⟨hlen, hnd2, hmono, hle, hsrc, hcnt, hacc⟩
        | some e =>
          have he1 : e.1 = u := by
            have h1 := List.find?_some hfind; simp only [decide_eq_true_eq] at h1; exact h1.1
          have hcu : onRetxCooldown p.retxCooldown acc.2 now u = false := by
            have := hc.2; simp at this; exact this
          have hcu_st : onRetxCooldown p.retxCooldown (st.lastRetx origin) now u = false := by
            cases hst_c : onRetxCooldown p.retxCooldown (st.lastRetx origin) now u with
            | false => rfl
            | true => exact absurd (hcool_imp u hst_c) (by rw [hcu]; exact Bool.false_ne_true)
          obtain ⟨r1, -, r3, r4, r5, -⟩ :=
            recordRetx_step_inv (p := p) (s := u) hnd2 hmono hle
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, r1, r3,
            fun z hz => ?_, fun z hz => ?_,
            by simp only [List.length_append, List.length_singleton]; omega, fun y hy => ?_⟩
          · rcases r4 z hz with h1 | rfl
            · exact hle z h1
            · exact le_rfl
          · rcases r4 z hz with h1 | rfl
            · exact hsrc z h1
            · exact Or.inr rfl
          · rcases List.mem_append.1 hy with h1 | h1
            · exact hacc y h1
            · rw [List.mem_singleton.1 h1]; simp [retxSeqOf, he1, hcu_st]
      · exact ⟨hlen, hnd2, hmono, hle, hsrc, hcnt, hacc⟩
    exact foldl_retransmissionStep_audio_props cfg p st origin now hcap_big hcool_st q acc'
      hndq hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2.1
      hstep.2.2.2.2.2.2 hcool_imp' x hx

/-- **Paced-ARQ busy-period conservation (`arq_busyPeriod_conservation`):**
for any block `b` and any finset `R_clean` of paced `.feedback` steps on `cfg.sender` from
`j ≠ cfg.sender` (where `b ∈ missing`, `b` is fresh in cache, `.audioRetx` has deterministic room,
and every feedback in `R_clean` has reverse transit `≤ D_rev`), partition `R_clean` into:
- `R_b_cool`: steps where either `b` is on `retxCooldown` or `b` is emitted (covered within
  `p.retxCooldown` by `E_b`, so at most `(⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1) * E_b.card`
  steps of `R_clean` fall here), and
- `R_older`: remaining steps, each emitting a full batch of `p.arqBatchCap` distinct blocks
  `s < b` in `U`, with exact per-block clean multiplicity `c_dup = 1`.
Therefore `p.arqBatchCap * R_clean.card ≤ U.card + W_older.card
  + (⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1) * p.arqBatchCap * E_b.card`. -/
theorem arq_busyPeriod_conservation (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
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
    {b : ℕ} {R_clean E_b : Finset ℕ} {U : Finset ℕ} {W_older : Finset (ℕ × ℕ)}
    (hR_sep : ∀ n₁ ∈ R_clean, ∀ n₂ ∈ R_clean, n₁ < n₂ →
      3 * p.tick / 4 ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁))
    (hR_fb : ∀ n ∈ R_clean, ∃ ep miss stats cs br stp n_fb,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp)
      ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
      ∧ b ∈ miss
      ∧ (∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b
          ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
              - e.2.2.1 ≤ p.maxLat)
      ∧ miss = (hostAt cfg p w la n_fb j).missing
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n
          - (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ D_rev
      ∧ (∀ s ∈ miss, s < b → s ∈ U))
    (hEb_cover : ∀ n ∈ R_clean,
      (onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
        ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      ∃ n_b ∈ E_b,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown)
    (hclean : ∀ n ∈ R_clean, ∀ s ∈ U, (n, s) ∉ W_older →
      (∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      ∃ n_arr orig seq first capRead tgtLat fresh info cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
          (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
        ∧ s * cfg.capBlock ∈ br
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_arr
            ≤ (adaptiveCodedSolution cfg p).eventTime w la n + D_fwd) :
    p.arqBatchCap * R_clean.card
      ≤ U.card + W_older.card
        + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap * E_b.card := by
  classical
  have hwin : 0 ≤ cfg.rateBound := by linarith
  set δ : ℝ := 3 * p.tick / 4 with hδ_def
  have hδ : 0 < δ := by linarith
  set c_cd : ℕ := Nat.floor (p.retxCooldown / δ) + 1 with hccd_def
  let isBCool : ℕ → Prop := fun n =>
    onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
      ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender
  let R_bc := R_clean.filter isBCool
  let R_old := R_clean.filter fun n => ¬ isBCool n
  have hcard_split : R_clean.card = R_old.card + R_bc.card := by
    have hdisj : Disjoint R_bc R_old := Finset.disjoint_left.2 fun x h1 h2 =>
      (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hunion : R_bc ∪ R_old = R_clean := by
      ext x; simp only [Finset.mem_union, R_bc, R_old, Finset.mem_filter]; tauto
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this; omega
  -- Part 1: `R_bc.card ≤ c_cd * E_b.card`.
  have hRbc_le : R_bc.card ≤ c_cd * E_b.card := by
    let readAt : ℕ → ℝ := fun n =>
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    have hcov : R_bc ⊆ E_b.biUnion fun n_b =>
        R_clean.filter fun n => readAt n_b ≤ readAt n ∧ readAt n - readAt n_b ≤ p.retxCooldown := by
      intro n hn
      obtain ⟨hR, hbc⟩ := Finset.mem_filter.1 hn
      obtain ⟨n_b, hnb, h1, h2⟩ := hEb_cover n hR hbc
      exact Finset.mem_biUnion.2 ⟨n_b, hnb, Finset.mem_filter.2 ⟨hR, h1, h2⟩⟩
    have hfiber : ∀ n_b ∈ E_b,
        (R_clean.filter fun n => readAt n_b ≤ readAt n
          ∧ readAt n - readAt n_b ≤ p.retxCooldown).card ≤ c_cd := by
      intro n_b _
      let F := R_clean.filter fun n => readAt n_b ≤ readAt n
        ∧ readAt n - readAt n_b ≤ p.retxCooldown
      have hinj : Set.InjOn readAt F := fun n₁ hn₁ n₂ hn₂ heq => by
        by_contra hne
        wlog hlt : n₁ < n₂ generalizing n₁ n₂
        · exact this n₂ hn₂ n₁ hn₁ heq.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
        have hsp := hR_sep n₁ (Finset.mem_filter.1 hn₁).1 n₂ (Finset.mem_filter.1 hn₂).1 hlt
        linarith
      have hcard_eq : F.card = (F.image readAt).card := (Finset.card_image_of_injOn hinj).symm
      rw [hcard_eq]
      have hD : p.retxCooldown < (c_cd : ℝ) * δ := by
        have h1 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (p.retxCooldown / δ))
        simpa [hccd_def, Nat.cast_add, Nat.cast_one] using h1
      refine card_spaced_timestamps_le (lo := readAt n_b) (D := p.retxCooldown) hδ hD
        (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ hlt => ?_)
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hn
        exact ⟨h1, by linarith⟩
      · obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.1 ht₁
        obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.1 ht₂
        have hlt_n : n₁ < n₂ := by
          by_contra hge
          have hm : readAt n₂ ≤ readAt n₁ := (w.clock cfg.sender).strictMono.monotone
            (CodedSolution.eventTime_mono _ w la (not_lt.1 hge))
          linarith
        exact hR_sep n₁ (Finset.mem_filter.1 hn₁).1 n₂ (Finset.mem_filter.1 hn₂).1 hlt_n
    calc R_bc.card
        ≤ (E_b.biUnion fun n_b =>
            R_clean.filter fun n => readAt n_b ≤ readAt n
              ∧ readAt n - readAt n_b ≤ p.retxCooldown).card := Finset.card_le_card hcov
      _ ≤ ∑ n_b ∈ E_b, (R_clean.filter fun n => readAt n_b ≤ readAt n
            ∧ readAt n - readAt n_b ≤ p.retxCooldown).card := Finset.card_biUnion_le
      _ ≤ ∑ _n_b ∈ E_b, c_cd := Finset.sum_le_sum hfiber
      _ = c_cd * E_b.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Part 2: For each `n ∈ R_old`, construct a full batch `S n ⊆ U` of `p.arqBatchCap` blocks `< b`.
  have hbatch_ex : ∀ n ∈ R_old, ∃ S : Finset ℕ, S.card = p.arqBatchCap ∧ S ⊆ U ∧
      ∀ s ∈ S,
        (∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp)
          ∧ s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
              ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
                .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
          ∧ s ∈ miss
          ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
              ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) s
              = false)
        ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
    intro n hn
    obtain ⟨hR, hnot_bc⟩ := Finset.mem_filter.1 hn
    obtain ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, hb_miss, hb_cache, -, -, hmiss_U⟩ :=
      hR_fb n hR
    set st := hostAt cfg p w la n cfg.sender
    set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    have hcool_b : onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false :=
      Bool.eq_false_iff.2 fun ht => hnot_bc (Or.inl ht)
    have hroom := always_hasRoom_audioRetx cfg p htick hwin w la j n now hpaced le_rfl hmsg hfr
    rcases retx_sent_or_older_batch hb_miss hb_cache hcool_b hpaced hroom with
      ⟨msg, hmsg_b⟩ | ⟨S, hSc, hS⟩
    · exfalso
      apply hnot_bc
      right
      refine ⟨msg, ?_⟩
      rw [sendsAt_adaptive cfg p w la hat]
      exact List.mem_map.2 ⟨_, hmsg_b, rfl⟩
    · refine ⟨S, hSc, fun s hs => hmiss_U s (hS s hs).2.1 (hS s hs).1, fun s hs => ?_⟩
      obtain ⟨hs_lt, hs_miss, msg, hmsg_s⟩ := hS s hs
      have hsend_s : (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
        rw [sendsAt_adaptive cfg p w la hat]
        exact List.mem_map.2 ⟨_, hmsg_s, rfl⟩
      -- Extract `s ∈ audio.map retxSeqOf` and `onRetxCooldown ... s = false` from `hmsg_s`.
      set e : HostEvent H R ℝ := ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩
      have hcands_mem := mem_handlerCands_of_mem_sends hmsg_s
      have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
        dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
      have haud_mem : (j, msg, some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))
          ∈ (handlerOutcome cfg p cfg.sender st e).audio.map
              fun a => (a.1, a.2.1, some a.2.2) := by
        unfold handlerCands at hcands_mem
        rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hcands_mem
        exact hcands_mem
      obtain ⟨a, ha_aud, ha_eq⟩ := List.mem_map.1 haud_mem
      have ha22 : a.2.2 = (s / (p.fecK : ℕ), s % (p.fecK : ℕ)) :=
        Option.some.inj (congrArg (fun z => z.2.2) ha_eq)
      -- Run `foldl_retransmissionStep_audio_props` on `a ∈ audio`.
      have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
      obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
      have hle_now : ∀ x ∈ st.lastRetx j, x.2 + 3 * p.tick / 4 ≤ now := fun x hx => by
        rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
        · have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced y hy)
          linarith
        · linarith
      have hzero_now : ((st.lastRetx j).filter fun x => decide (x.2 = now)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx hdec; have := hle_now x hx; have : x.2 = now := of_decide_eq_true hdec; linarith
      have hcool_st := card_onCooldown_le_of_paced htick hinv
        (fun x hx => by have := hle_now x hx; linarith)
      set st0 := if st.ticking then st else { st with epochStart := now }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
      have hp1 : arqPaced p st1 j now = true := by dsimp only [st1, st0]; split_ifs <;> exact hpaced
      have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
      have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
        dsimp only [st1, st0]; split_ifs <;> rfl
      have haud_eq : (handlerOutcome cfg p cfg.sender st e).audio
          = ((retransmissionQueue st j miss).foldl
              (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
        dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
        rw [receiveFeedback_audio cfg p j st1 now ep miss stats, hp1]
        simp only [↓reduceIte, hlr1, hstep1]; rfl
      rw [haud_eq] at ha_aud
      obtain ⟨ha_cool, ha_divmod⟩ := foldl_retransmissionStep_audio_props cfg p st j now hcap_big
        hcool_st (retransmissionQueue st j miss) ([], st.lastRetx j)
        (nodup_sortNat (List.nodup_dedup _)) (Nat.zero_le _) hinv.nodup_keys hinv.mono_time
        (fun x hx => by linarith [hle_now x hx]) (fun _ h => Or.inl h)
        (by rw [hzero_now]; exact Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
        (fun _ h => h) a ha_aud
      have hseq_eq : retxSeqOf a = s := by
        have h1 : retxSeqOf a / (p.fecK : ℕ) = s / (p.fecK : ℕ) :=
          congrArg Prod.fst (ha_divmod.symm.trans ha22)
        have h2 : retxSeqOf a % (p.fecK : ℕ) = s % (p.fecK : ℕ) :=
          congrArg Prod.snd (ha_divmod.symm.trans ha22)
        have h3 := Nat.div_add_mod (retxSeqOf a) (p.fecK : ℕ)
        have h4 := Nat.div_add_mod s (p.fecK : ℕ)
        rw [← h3, ← h4, h1, h2]
      rw [hseq_eq] at ha_cool
      refine ⟨⟨ep, miss, stats, cs, br, stp, hat, ?_, hs_miss, ha_cool⟩, msg, hsend_s⟩
      rw [haud_eq]
      exact List.mem_map.2 ⟨a, ha_aud, hseq_eq⟩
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
    · have hR : n ∈ R_clean := (Finset.mem_filter.1 hn).1
      obtain ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, -, -, hmiss_eq, hrev, -⟩ :=
        hR_fb n hR
      refine ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, fun hsS => ?_, hmiss_eq, hrev⟩
      dsimp only [S] at hsS; rw [dite_eq_left hn] at hsS
      obtain ⟨⟨ep', miss', stats', cs', br', stp', hat', h1, h2, h3⟩, -⟩ :=
        (hbatch_ex n hn).choose_spec.2.2 s hsS
      have hobs_eq :
          (Observation.received j (Msg.feedback ep' miss' stats', cs') br' stp' :
            Observation H R (Msg H R ℝ × CodedSend))
          = Observation.received j (Msg.feedback ep miss stats, cs) br stp := by
        unfold HandlesAt at hat hat'
        rw [hat] at hat'
        exact (Event.mk.inj (List.singleton_injective (List.append_cancel_left hat'))).2.symm
      injection hobs_eq with _ hcont hbr hstp
      have hmsg_eq := congrArg Prod.fst hcont
      injection hmsg_eq with hep hmiss hstats
      subst hep hmiss hstats hbr hstp
      exact ⟨h1, h2, h3⟩
    · have hR : n ∈ R_clean := (Finset.mem_filter.1 hn).1
      dsimp only [S] at hsS; rw [dite_eq_left hn] at hsS
      exact hclean n hR s hsU hW ((hbatch_ex n hn).choose_spec.2.2 s hsS).2
  have hmul_bc : p.arqBatchCap * R_bc.card ≤ c_cd * p.arqBatchCap * E_b.card := by
    calc p.arqBatchCap * R_bc.card
        ≤ p.arqBatchCap * (c_cd * E_b.card) := Nat.mul_le_mul_left _ hRbc_le
      _ = c_cd * p.arqBatchCap * E_b.card := by ring
  rw [hcard_split, mul_add]
  omega

end PacedBurstsAndConservation

end Unisono.Solutions.Adaptive
