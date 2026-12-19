/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopLiveness
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopControl
public import Unisono.Solutions.Adaptive.UnifiedGapRunBridge

/-!
# Deterministic Remote Closed-Loop Engine (`UnifiedRemoteClosedLoopDet`)

Purely deterministic pathwise theorems closing the multi-host remote playout loop for
`unifiedSolution` on `UnifiedWorld` (arbitrary finite `[Fintype H] [DecidableEq H]`, arbitrary
`R : ℕ`, fully symbolic in `(dep, lookahead, c, u, knobs)` — zero hardcoded magic constants):

1. **Epoch-gated `st.sync` constancy & change count (`Section 1`):**
   - `unifiedHostStateAt_sync_tag_mono` & `unifiedHostStateAt_sync_changes_le`: once `st.ready`,
     `st.sync` rotates strictly on increases of `info.epochId`, changing at most `st.epochId`
     times across any prefix (independent of `|H|` and `p.tick`).
2. **Linearity split of `blindBlueSolve` & zero-quiet-probe causal clock bound (`Section 2`):**
   - `exactGraphBlue_add`: exact additivity of the grounded-Laplacian solver `exactGraphBlue`.
   - `blindBlueSolve_offset_err_le_directRtt_add`: decomposes mixed multiplicative
     (`α * max rttFloor e.minRtt`) + additive (`δ_add`) edge errors into
     `α * √|E| * max rttFloor R_sh + (|H| - 1) * δ_add` with zero `1 / rttFloor` blowup.
   - `driftCompOneWayEst_causal_offset_err_le`: purely deterministic causality bound on every
     fresh edge `(u, v, e)` (covering all branches of `driftCompOneWayEst`, zero quiet-probe
     assumptions).
3. **Causal ERM lower envelope & linear-`X` playout bounds (`Section 3`):**
   - `unifiedStepHanded_capRead_le_now` & `unifiedReceiveAudio_netDelay_ge_of_A_cap`: deterministic
     `capRead ≤ (w.clock sender).read t_rx` implies `netDelay ≥ -A_cap` on every delivered block.
   - `unifiedRawTarget_err_le_linearX` & `unifiedLinearX_capTime_lt`: sharp linear reference
     `X := dep.rate * (devReading none t_out - lvl_X - A_h)` eliminating `(exp κ - 1) * (maxLat
     + A_cap)` from `E_est`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.ExactLaplacian
open Unisono.Solutions.Optimal.V2

variable {H : Type} {R : ℕ}

/-! ## Section 1: Epoch-Gated `st.sync` Constancy & Change-Count Bound -/

section SyncEpochGating

variable [DecidableEq H]

/-- Monotone epoch tag of `st.sync` on a host: `0` when `none`, `1` when `some info` with
`!info.ready`, and `info.epochId + 2` when `some info` with `info.ready = true`. -/
def syncEpochTag (st : UnifiedState H R ℝ) : ℕ :=
  match st.sync with
  | none => 0
  | some info => if info.ready then info.epochId + 2 else 1

/-- Invariant: `st.ready = true` implies `st.sync = some info` with `info.ready = true`. -/
def SyncReadyExact (st : UnifiedState H R ℝ) : Prop :=
  st.ready = true → ∃ info, st.sync = some info ∧ info.ready = true

/-- Invariant: if `st.sync = some info` then `info.epochId ≤ st.epochId`. -/
def SyncEpochLeInv (st : UnifiedState H R ℝ) : Prop :=
  ∀ info, st.sync = some info → info.epochId ≤ st.epochId

omit [DecidableEq H] in
private theorem unifiedApplySync_syncEpochTag (latGrid : ℕ+) (st : UnifiedState H R ℝ)
    (info : SyncInfo R ℝ) (hre : SyncReadyExact st) (hle : SyncEpochLeInv st) :
    let st' := unifiedApplySync latGrid st info
    SyncReadyExact st'
      ∧ SyncEpochLeInv st'
      ∧ syncEpochTag st ≤ syncEpochTag st'
      ∧ (st.ready = true → st'.sync ≠ st.sync → syncEpochTag st < syncEpochTag st') := by
  unfold unifiedApplySync
  dsimp only
  have hne_ge : st.epochId ≤ (if st.epochId < info.epochId then info.epochId else st.epochId) := by
    split_ifs <;> omega
  have hie_le : info.epochId
      ≤ (if st.epochId < info.epochId then info.epochId else st.epochId) := by
    split_ifs <;> omega
  cases hsy : st.sync with
  | none =>
      simp only [↓reduceIte]
      have hnr : st.ready ≠ true := fun hr => by
        obtain ⟨i, hi, _⟩ := hre hr; rw [hsy] at hi; cases hi
      have hrf : st.ready = false := Bool.eq_false_iff.mpr hnr
      refine ⟨fun hr => ?_, fun i hi => by
        simp only [Option.some.injEq] at hi; subst hi; exact hie_le, ?_, fun hr => absurd hr hnr⟩
      rw [hrf, Bool.false_or] at hr
      exact ⟨info, rfl, hr⟩
      · simp [syncEpochTag, hsy]
  | some prev =>
      cases hacc : (!prev.ready
          || info.ready && decide (prev.epochId < info.epochId)
              && decide (prev.refTime ≤ info.refTime)) with
      | false =>
          simp only [hacc, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hr => by
            obtain ⟨i, hi, hir⟩ := hre hr; rw [hsy] at hi; exact ⟨i, hi, hir⟩,
            fun i hi => (hle i (hsy.trans hi)).trans hne_ge,
            by simp [syncEpochTag, hsy], fun _ hne => (hne rfl).elim⟩
      | true =>
          simp only [hacc, ↓reduceIte]
          refine ⟨fun hr => ?_, fun i hi => by
            simp only [Option.some.injEq] at hi; subst hi; exact hie_le, ?_, ?_⟩
          · rcases Bool.or_eq_true_iff.mp hr with hsr | hir
            · obtain ⟨i, hi, hir'⟩ := hre hsr
              rw [hsy, Option.some.injEq] at hi; subst hi
              simp only [hir', Bool.not_true, Bool.false_or, Bool.and_eq_true] at hacc
              exact ⟨info, rfl, hacc.1.1⟩
            · exact ⟨info, rfl, hir⟩
          · simp only [syncEpochTag, hsy]
            cases hpr : prev.ready with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> omega
            | true =>
                simp only [hpr, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                  decide_eq_true_eq] at hacc
                simp only [hacc.1.1, ↓reduceIte]; omega
          · intro hready _
            obtain ⟨i, hi, hir'⟩ := hre hready
            rw [hsy, Option.some.injEq] at hi; subst hi
            simp only [hir', Bool.not_true, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq] at hacc
            simp only [syncEpochTag, hsy, hir', hacc.1.1, ↓reduceIte]; omega

omit [DecidableEq H] in
private theorem syncEpoch_of_fields {st st1 st2 : UnifiedState H R ℝ}
    (hs : st2.sync = st1.sync) (hr : st2.ready = st1.ready) (he : st2.epochId = st1.epochId)
    (h1 : SyncReadyExact st1 ∧ SyncEpochLeInv st1 ∧ syncEpochTag st ≤ syncEpochTag st1
      ∧ (st.ready = true → st1.sync ≠ st.sync → syncEpochTag st < syncEpochTag st1)) :
    SyncReadyExact st2 ∧ SyncEpochLeInv st2 ∧ syncEpochTag st ≤ syncEpochTag st2
      ∧ (st.ready = true → st2.sync ≠ st.sync → syncEpochTag st < syncEpochTag st2) :=
  ⟨fun h => by obtain ⟨i, hi, hir⟩ := h1.1 (hr ▸ h); exact ⟨i, hs.trans hi, hir⟩,
    fun i hi => by rw [he]; exact h1.2.1 i (hs.symm.trans hi),
    by unfold syncEpochTag at *; rw [hs]; exact h1.2.2.1,
    fun h hne => by unfold syncEpochTag at *; rw [hs]; exact h1.2.2.2 h (hs ▸ hne)⟩

private theorem unifiedStepHost_syncEpochTag (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ)
    (hre : SyncReadyExact st) (hle : SyncEpochLeInv st) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1
    SyncReadyExact st'
      ∧ SyncEpochLeInv st'
      ∧ syncEpochTag st ≤ syncEpochTag st'
      ∧ (st.ready = true → st'.sync ≠ st.sync → syncEpochTag st < syncEpochTag st') := by
  unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := ev.reading }
  have h0 : st0.sync = st.sync ∧ st0.ready = st.ready ∧ st0.epochId = st.epochId := by
    dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hre0 : SyncReadyExact st0 := fun hr => by
    obtain ⟨i, hi, hir⟩ := hre (h0.2.1 ▸ hr); exact ⟨i, h0.1.trans hi, hir⟩
  have hle0 : SyncEpochLeInv st0 := fun i hi => by
    rw [h0.2.2]; exact hle i (h0.1.symm.trans hi)
  have htag0 : syncEpochTag st0 = syncEpochTag st := by unfold syncEpochTag; rw [h0.1]
  have hkeep : ∀ st' : UnifiedState H R ℝ,
      st'.sync = st0.sync → st'.ready = st0.ready → st0.epochId ≤ st'.epochId →
      SyncReadyExact st' ∧ SyncEpochLeInv st'
        ∧ syncEpochTag st ≤ syncEpochTag st'
        ∧ (st.ready = true → st'.sync ≠ st.sync → syncEpochTag st < syncEpochTag st') := by
    intro st' hs hr he
    refine ⟨fun h1 => by obtain ⟨i, hi, hir⟩ := hre0 (hr ▸ h1); exact ⟨i, hs.trans hi, hir⟩,
      fun i hi => (hle0 i (hs.symm.trans hi)).trans he,
      by rw [← htag0]; unfold syncEpochTag; rw [hs],
      fun _ hne => (hne (hs.trans h0.1)).elim⟩
  cases hobs : ev.obs with
  | handed frames reported =>
      refine syncEpoch_of_fields (st1 := (unifiedStepHanded cfg up h st0 ev.reading frames
        reported).state) rfl rfl rfl (hkeep _ rfl rfl le_rfl)
  | asked r outputs reported =>
      refine syncEpoch_of_fields (st1 := (unifiedStepAsked Nat.floor cfg up h st0 ev.reading r
        outputs reported).state) rfl rfl rfl (hkeep _ rfl rfl le_rfl)
  | timer =>
      refine syncEpoch_of_fields (st1 := (unifiedStepTimer cfg up h st0 ev.reading).state)
        rfl rfl rfl ?_
      unfold unifiedStepTimer
      by_cases hhs : h = cfg.sender
      · simp only [hhs, ↓reduceIte]
        exact hkeep _ rfl rfl (by dsimp only; split_ifs <;> omega)
      · simp only [hhs, ↓reduceIte]
        exact hkeep _ rfl rfl le_rfl
  | received orig msg brought stamp =>
      refine syncEpoch_of_fields (st1 := (unifiedStepReceived cfg up h st0 ev.reading orig msg
        brought stamp).state) rfl rfl rfl ?_
      unfold unifiedStepReceived; dsimp only
      cases msg with
      | ping _ => dsimp only; split_ifs <;> exact hkeep _ rfl rfl le_rfl
      | pong _ _ _ =>
          unfold unifiedReceivePong
          by_cases hhs : h = cfg.sender
          · simp only [hhs, ↓reduceIte]
            cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
                up.base ev.reading _ <;> exact hkeep _ rfl rfl le_rfl
          · simp only [hhs, ↓reduceIte]
            split_ifs <;> exact hkeep _ rfl rfl le_rfl
      | edgeReport _ _ => dsimp only; split_ifs <;> exact hkeep _ rfl rfl le_rfl
      | feedback _ _ _ =>
          dsimp only; split_ifs <;> exact hkeep _ rfl rfl le_rfl
      | sync info =>
          dsimp only; split_ifs
          · exact hkeep _ rfl rfl le_rfl
          · set st0h : UnifiedState H R ℝ :=
              { st0 with held := addHeld up.base.cacheCap st0.held brought }
            have h1 := unifiedApplySync_syncEpochTag up.knobs.latGrid st0h info hre0 hle0
            have hst0h_sync : st0h.sync = st.sync := h0.1
            have hst0h_ready : st0h.ready = st.ready := h0.2.1
            have hst0h_tag : syncEpochTag st0h = syncEpochTag st := by
              unfold syncEpochTag; rw [hst0h_sync]
            refine ⟨h1.1, h1.2.1, by rw [← hst0h_tag]; exact h1.2.2.1, fun hr hne => by
              have hne' : (unifiedApplySync up.knobs.latGrid st0h info).sync ≠ st0h.sync := by
                rw [hst0h_sync]; exact hne
              rw [← hst0h_tag]; exact h1.2.2.2 (hst0h_ready.symm ▸ hr) hne'⟩
      | audio seq first capRead tgtLat _ info =>
          dsimp only; split_ifs
          · exact hkeep _ rfl rfl le_rfl
          · set st0h : UnifiedState H R ℝ :=
              { st0 with held := addHeld up.base.cacheCap st0.held brought }
            set sA := unifiedApplySync up.knobs.latGrid st0h info
            have h1 := unifiedApplySync_syncEpochTag up.knobs.latGrid st0h info hre0 hle0
            have hst0h_sync : st0h.sync = st.sync := h0.1
            have hst0h_ready : st0h.ready = st.ready := h0.2.1
            have hst0h_tag : syncEpochTag st0h = syncEpochTag st := by
              unfold syncEpochTag; rw [hst0h_sync]
            have hkeepA : (unifiedReceiveAudio cfg up.knobs up.base h sA ev.reading seq first
                capRead tgtLat brought).1.sync = sA.sync
                ∧ (unifiedReceiveAudio cfg up.knobs up.base h sA ev.reading seq first capRead
                    tgtLat brought).1.ready = sA.ready
                ∧ (unifiedReceiveAudio cfg up.knobs up.base h sA ev.reading seq first capRead
                    tgtLat brought).1.epochId = sA.epochId := by
              unfold unifiedReceiveAudio; exact ⟨rfl, rfl, rfl⟩
            refine ⟨fun hr => by
                obtain ⟨i, hi, hir⟩ := h1.1 (hkeepA.2.1 ▸ hr)
                exact ⟨i, hkeepA.1.trans hi, hir⟩,
              fun i hi => by
                rw [hkeepA.2.2]; exact h1.2.1 i (hkeepA.1.symm.trans hi),
              by
                have hle_sA : syncEpochTag st0h ≤ syncEpochTag sA := h1.2.2.1
                rw [hst0h_tag] at hle_sA
                have htag_eq : syncEpochTag (unifiedReceiveAudio cfg up.knobs up.base h sA
                    ev.reading seq first capRead tgtLat brought).1 = syncEpochTag sA := by
                  unfold syncEpochTag; rw [hkeepA.1]
                rw [htag_eq]; exact hle_sA,
              fun hr hne => by
                have hne' : sA.sync ≠ st0h.sync := by rw [hst0h_sync]; rwa [hkeepA.1] at hne
                have hlt_sA : syncEpochTag st0h < syncEpochTag sA :=
                  h1.2.2.2 (hst0h_ready.symm ▸ hr) hne'
                rw [hst0h_tag] at hlt_sA
                have htag_eq : syncEpochTag (unifiedReceiveAudio cfg up.knobs up.base h sA
                    ev.reading seq first capRead tgtLat brought).1 = syncEpochTag sA := by
                  unfold syncEpochTag; rw [hkeepA.1]
                rw [htag_eq]; exact hlt_sA⟩

private theorem runUnifiedHostStep_syncEpochTag (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (evs : List (HostEvent H R ℝ)) :
    let st := (runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1
    SyncReadyExact st ∧ SyncEpochLeInv st := by
  unfold runUnifiedHostStep
  have hinit : SyncReadyExact (UnifiedState.init (H := H) (R := R) up.knobs.latGrid)
      ∧ SyncEpochLeInv (UnifiedState.init (H := H) (R := R) up.knobs.latGrid) :=
    ⟨fun h => by simp [UnifiedState.init] at h, fun _ h => by simp [UnifiedState.init] at h⟩
  suffices ∀ (l : List (HostEvent H R ℝ)) (acc : UnifiedState H R ℝ × _),
      SyncReadyExact acc.1 → SyncEpochLeInv acc.1 →
      SyncReadyExact (l.foldl (fun p e => unifiedStepHost Nat.floor Int.floor cfg up h p.1 e) acc).1
        ∧ SyncEpochLeInv (l.foldl
            (fun p e => unifiedStepHost Nat.floor Int.floor cfg up h p.1 e) acc).1 by
    exact this evs _ hinit.1 hinit.2
  intro l; induction l with
  | nil => intro acc h1 h2; exact ⟨h1, h2⟩
  | cons e es ih =>
      intro acc h1 h2
      have hs := unifiedStepHost_syncEpochTag cfg up h acc.1 e h1 h2
      exact ih _ hs.1 hs.2.1

private theorem codedViews_step_eq_or_append {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    (σ.states w la (n + 1)).views h = (σ.states w la n).views h
      ∨ ∃ ev, (σ.states w la (n + 1)).views h = (σ.states w la n).views h ++ [ev] := by
  have hhandle : ∀ (cs cs0 : CodedState H R Msg) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg × CodedSend)),
      cs0.views = cs.views →
      (cs0.handle σ w la h₀ t obs).views h = cs.views h
        ∨ ∃ ev, (cs0.handle σ w la h₀ t obs).views h = cs.views h ++ [ev] := by
    intro cs cs0 h₀ t obs hv
    have heq : (cs0.handle σ w la h₀ t obs).views
        = Function.update cs0.views h₀ (cs0.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩]) := by
      unfold CodedState.handle CodedState.sendAll
      have hfl : ∀ (held : Finset ℕ) (l : List (H × (Msg × CodedSend))) (s : CodedState H R Msg),
          (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).views
            = s.views := by
        intro held l; induction l with
        | nil => intro _; rfl
        | cons a tl ih =>
            intro s; rw [List.foldl_cons, ih]; unfold CodedState.send
            cases w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) <;> rfl
      rw [hfl]; rfl
    rw [heq, hv]
    by_cases hh : h = h₀
    · subst hh; right; exact ⟨_, Function.update_self ..⟩
    · left; exact Function.update_of_ne hh ..
  set cs := σ.states w la n
  change (cs.step σ w la).views h = cs.views h ∨ ∃ ev, (cs.step σ w la).views h = cs.views h ++ [ev]
  unfold CodedState.step
  cases earliest (cs.toState.key w) cs.toState.due with
  | none => left; rfl
  | some ev0 =>
      cases ev0 with
      | handed _ => exact hhandle cs { cs with handedNext := _, held := _ } _ _ _ rfl
      | asked _ _ => exact hhandle cs { cs with askedNext := _ } _ _ _ rfl
      | timer q =>
          dsimp only
          cases cs.timers[q]? with
          | none => left; rfl
          | some _ => exact hhandle cs { cs with timers := _ } _ _ _ rfl
      | arrival q =>
          dsimp only
          cases cs.inFlight[q]? with
          | none => left; rfl
          | some _ => exact hhandle cs { cs with inFlight := _, held := _ } _ _ _ rfl

/-- **Monotone epoch-gated `st.sync` invariant (`unifiedHostStateAt_sync_tag_mono`):**
along every run of `unifiedSolution`, for any host `h` and `n₁ ≤ n₂`:
1. `SyncReadyExact (stAt n₁)` and `SyncEpochLeInv (stAt n₁)`,
2. `syncEpochTag (stAt n₁) ≤ syncEpochTag (stAt n₂)`,
3. Once `(stAt n₁).ready = true`, any change `(stAt n₂).sync ≠ (stAt n₁).sync` strictly increases
   `syncEpochTag`. -/
theorem unifiedHostStateAt_sync_tag_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    SyncReadyExact (stAt n₁)
      ∧ SyncEpochLeInv (stAt n₁)
      ∧ syncEpochTag (stAt n₁) ≤ syncEpochTag (stAt n₂)
      ∧ ((stAt n₁).ready = true → (stAt n₂).sync ≠ (stAt n₁).sync →
          syncEpochTag (stAt n₁) < syncEpochTag (stAt n₂)) := by
  intro stAt
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  have hinv_all : ∀ n, SyncReadyExact (stAt n) ∧ SyncEpochLeInv (stAt n) := fun n =>
    runUnifiedHostStep_syncEpochTag cfg up h _
  have hstep1 : ∀ n, syncEpochTag (stAt n) ≤ syncEpochTag (stAt (n + 1))
      ∧ ((stAt n).ready = true → (stAt (n + 1)).sync ≠ (stAt n).sync →
          syncEpochTag (stAt n) < syncEpochTag (stAt (n + 1))) := fun n => by
    rcases codedViews_step_eq_or_append σ w la h n with hsame | ⟨ev, happ⟩
    · have heq : stAt (n + 1) = stAt n := by unfold stAt unifiedHostStateAt; rw [hsame]
      rw [heq]; exact ⟨le_rfl, fun _ hne => (hne rfl).elim⟩
    · have hst : stAt (n + 1)
          = (unifiedStepHost Nat.floor Int.floor cfg up h (stAt n) (toHostEvent ev)).1 := by
        unfold stAt unifiedHostStateAt; rw [happ, List.map_append, List.map_singleton]
        unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hst]
      have hs := unifiedStepHost_syncEpochTag cfg up h (stAt n) (toHostEvent ev)
        (hinv_all n).1 (hinv_all n).2
      exact ⟨hs.2.2.1, hs.2.2.2⟩
  refine ⟨(hinv_all n₁).1, (hinv_all n₁).2, ?_⟩
  induction n₂, hle using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ hne => (hne rfl).elim⟩
  | succ m hm ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨hs1, hs2⟩ := hstep1 m
      refine ⟨h1.trans hs1, fun hr hne => ?_⟩
      by_cases hmid : (stAt m).sync = (stAt n₁).sync
      · have hrm : (stAt m).ready = true :=
          unifiedHostStateAt_ready_mono dep lookahead c u knobs w la h hm hr
        have hne' : (stAt (m + 1)).sync ≠ (stAt m).sync := hmid ▸ hne
        exact lt_of_le_of_lt h1 (hs2 hrm hne')
      · exact lt_of_lt_of_le (h2 hr hmid) hs1

/-- **Epoch-gated `st.sync` change-count bound (`unifiedHostStateAt_sync_changes_le`):**
for ANY monotone sequence of step indices `step : ℕ → ℕ`, after `ready = true`, `st.sync` changes
at most `(stAt (step K)).epochId` times on `Finset.range K` (completely independent of `|H|` and
`p.tick`!). -/
theorem unifiedHostStateAt_sync_changes_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H)
    {step : ℕ → ℕ} (hmono : Monotone step) (K : ℕ) :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    ((Finset.range K).filter fun i =>
      (stAt (step i)).ready = true ∧ (stAt (step (i + 1))).sync ≠ (stAt (step i)).sync).card
      ≤ (stAt (step K)).epochId := by
  intro stAt
  set S := (Finset.range K).filter fun i =>
    (stAt (step i)).ready = true ∧ (stAt (step (i + 1))).sync ≠ (stAt (step i)).sync
  have htag_ge2 : ∀ i ∈ S, 2 ≤ syncEpochTag (stAt (step i)) := fun i hi => by
    have hre := (unifiedHostStateAt_sync_tag_mono dep lookahead c u knobs w la h
      (le_refl (step i))).1
    obtain ⟨info, hsy, hir⟩ := hre (Finset.mem_filter.mp hi).2.1
    unfold syncEpochTag; rw [hsy]; simp [hir]
  have htag_le : ∀ n, syncEpochTag (stAt n) ≤ (stAt n).epochId + 2 := fun n => by
    have hle := (unifiedHostStateAt_sync_tag_mono dep lookahead c u knobs w la h (le_refl n)).2.1
    unfold syncEpochTag
    cases hsy : (stAt n).sync with
    | none => simp
    | some info =>
        have hi : info.epochId ≤ (stAt n).epochId := hle info hsy
        cases hir : info.ready
        · simp [hir]
        · simp [hir]; omega
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a < b →
      syncEpochTag (stAt (step a)) < syncEpochTag (stAt (step b)) := fun a ha b hb hab => by
    have h1 := (unifiedHostStateAt_sync_tag_mono dep lookahead c u knobs w la h
      (hmono (Nat.le_succ a))).2.2.2
      (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
    have h2 := (unifiedHostStateAt_sync_tag_mono dep lookahead c u knobs w la h
      (hmono (Nat.succ_le_of_lt hab))).2.2.1
    exact lt_of_lt_of_le h1 h2
  have hmaps : ∀ i ∈ S,
      syncEpochTag (stAt (step i)) - 2 ∈ Finset.range (stAt (step K)).epochId := by
    intro i hi
    rw [Finset.mem_range]
    have hiK : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hge2 := htag_ge2 i hi
    have hlt1 := (unifiedHostStateAt_sync_tag_mono dep lookahead c u knobs w la h
      (hmono (Nat.le_succ i))).2.2.2
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    have hleK := (unifiedHostStateAt_sync_tag_mono dep lookahead c u knobs w la h
      (hmono (Nat.succ_le_of_lt hiK))).2.2.1
    have htop := htag_le (step K)
    change syncEpochTag (stAt (step i)) < syncEpochTag (stAt (step (i + 1))) at hlt1
    change syncEpochTag (stAt (step (i + 1))) ≤ syncEpochTag (stAt (step K)) at hleK
    omega
  have hcard := Finset.card_le_card_of_injOn (fun i => syncEpochTag (stAt (step i)) - 2)
    (fun i hi => Finset.mem_coe.mpr (hmaps i hi))
    (fun a ha b hb heq => by
      have ha2 := htag_ge2 a ha; have hb2 := htag_ge2 b hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have := hinj a ha b hb hlt; dsimp only at heq; omega
      · rfl
      · have := hinj b hb a ha hgt; dsimp only at heq; omega)
  simpa using hcard

end SyncEpochGating

/-! ## Section 2: Linearity Split of `blindBlueSolve` & Zero-Quiet-Probe Causal Clock Bound -/

section BlindBlueLinearityAndCausalClock

/-- **Exact additivity of `exactGraphBlue` (`exactGraphBlue_add`):**
for any connected nonnegative-weight pairwise graph, `exactGraphBlue` is linear in the edge
observation matrix `a`. -/
theorem exactGraphBlue_add [Fintype H] [DecidableEq H] {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → ℝ} (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (a₁ a₂ : H → H → ℝ) :
    exactGraphBlue nonSender sender w (fun u v => a₁ u v + a₂ u v)
      = fun h => exactGraphBlue nonSender sender w a₁ h
          + exactGraphBlue nonSender sender w a₂ h := by
  set x₁ := exactGraphBlue nonSender sender w a₁
  set x₂ := exactGraphBlue nonSender sender w a₂
  obtain ⟨h10, h1eq⟩ := exactGraphBlue_spec hc hw0 hconn a₁
  obtain ⟨h20, h2eq⟩ := exactGraphBlue_spec hc hw0 hconn a₂
  refine exactGraphBlue_eq_unique hc hw0 hconn (fun u v => a₁ u v + a₂ u v)
    (by dsimp only [x₁, x₂]; rw [h10, h20, add_zero]) fun v hv => ?_
  have hlap : lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (fun h => x₁ h + x₂ h) v
      = lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) x₁ v
        + lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) x₂ v := by
    unfold lapApply
    have hsub : ∀ (P : H × H → Prop) [DecidablePred P] (f g : H × H → ℝ),
        (∑ e : H × H, if P e then w e.1 e.2 * (f e + g e) else 0)
          = (∑ e : H × H, if P e then w e.1 e.2 * f e else 0)
            + ∑ e : H × H, if P e then w e.1 e.2 * g e else 0 := fun P _ f g => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    simp_rw [show ∀ e : H × H, (x₁ e.2 + x₂ e.2) - (x₁ e.1 + x₂ e.1)
      = (x₁ e.2 - x₁ e.1) + (x₂ e.2 - x₂ e.1) from fun _ => by ring]
    rw [hsub (fun e => e.2 = v), hsub (fun e => e.1 = v)]; ring
  have hrhs : lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
        (fun e : H × H => a₁ e.1 e.2 + a₂ e.1 e.2) v
      = lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
            (fun e : H × H => a₁ e.1 e.2) v
        + lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2)
            (fun e : H × H => a₂ e.1 e.2) v := by
    unfold lapRhs
    have hsub : ∀ (P : H × H → Prop) [DecidablePred P],
        (∑ e : H × H, if P e then w e.1 e.2 * (a₁ e.1 e.2 + a₂ e.1 e.2) else 0)
          = (∑ e : H × H, if P e then w e.1 e.2 * a₁ e.1 e.2 else 0)
            + ∑ e : H × H, if P e then w e.1 e.2 * a₂ e.1 e.2 else 0 := fun P _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hsub (fun e => e.2 = v), hsub (fun e => e.1 = v)]; ring
  rw [hlap, hrhs, h1eq v hv, h2eq v hv]

private theorem edgeLookup_mem_det [DecidableEq H] {edges : List (H × H × EdgeEst ℝ)}
    {u v : H} {e : EdgeEst ℝ} (h : edgeLookup edges u v = some e) :
    (u, v, e) ∈ edges ∨ ∃ e', (v, u, e') ∈ edges ∧ e = e'.reverse := by
  unfold edgeLookup at h
  cases hf1 : edges.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
  | some x =>
      rw [hf1] at h; simp only [Option.some.injEq] at h
      have hp := List.find?_some hf1; simp only [decide_eq_true_eq] at hp
      left; have hm := List.mem_of_find?_eq_some hf1
      rcases x with ⟨x1, x2, x3⟩; dsimp only at hp h; rcases hp with ⟨rfl, rfl⟩; subst h; exact hm
  | none =>
      rw [hf1] at h
      cases hf2 : edges.find? (fun x => decide (x.1 = v ∧ x.2.1 = u)) with
      | some x =>
          rw [hf2] at h; simp only [Option.map_some, Option.some.injEq] at h
          have hp := List.find?_some hf2; simp only [decide_eq_true_eq] at hp
          right; have hm := List.mem_of_find?_eq_some hf2
          rcases x with ⟨x1, x2, x3⟩; dsimp only at hp h; rcases hp with ⟨rfl, rfl⟩
          exact ⟨x3, hm, h.symm⟩
      | none => rw [hf2] at h; cases h

private theorem edgeLookup_swap_det [DecidableEq H] {edges : List (H × H × EdgeEst ℝ)}
    (hA : AntisymmEdges edges) {u v : H} (hne : u ≠ v) :
    edgeLookup edges v u = (edgeLookup edges u v).map EdgeEst.reverse := by
  unfold edgeLookup
  cases hf1 : edges.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
  | some x =>
      have hx := List.find?_some hf1; simp only [decide_eq_true_eq] at hx
      have hm := List.mem_of_find?_eq_some hf1
      have hnone : edges.find? (fun y => decide (y.1 = v ∧ y.2.1 = u)) = none := by
        rw [List.find?_eq_none]; intro y hy; simp only [decide_eq_true_eq, not_and]
        intro h1 h2
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        dsimp only at hx h1 h2; rcases hx with ⟨rfl, rfl⟩; subst h1 h2
        exact hA _ hm _ hy hne ⟨rfl, rfl⟩
      rw [hnone]; simp
  | none =>
      cases hf2 : edges.find? (fun x => decide (x.1 = v ∧ x.2.1 = u)) with
      | some x =>
          simp only [Option.map_some]
          congr 1; unfold EdgeEst.reverse; simp
      | none => simp

/-- **Linearity-split Graph-BLUE direct-RTT + additive error bound
(`blindBlueSolve_offset_err_le_directRtt_add`):**
whenever every active edge `(u, v, e)` satisfies a MIXED multiplicative + additive error
`|e.offsetAt now - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt + δ_add`, host `h` satisfies
`|(blindBlueSolve ... h).1 - φ h| ≤ α * √|active| * max p.rttFloor R_sh + (|H| - 1) * δ_add`!
Zero `1 / rttFloor` amplification on `δ_add` and zero dependence on non-direct edges' RTT! -/
theorem blindBlueSolve_offset_err_le_directRtt_add [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ)
    (hrtt : 0 < p.rttFloor) (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      dep.sender v)
    {φ : H → ℝ} (hφ0 : φ dep.sender = 0) {α δ_add : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ_add)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.offsetAt now - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt + δ_add)
    {h : H} {R_sh : ℝ}
    (hdirect : h = dep.sender ∨ ∃ e_sh,
      edgeLookup (freshEdges p.adaptTime now edges) dep.sender h = some e_sh
        ∧ e_sh.minRtt ≤ R_sh) :
    |(blindBlueSolve (UnifiedConfig.ofDeployment dep) p edges now h).1 - φ h|
      ≤ α * Real.sqrt ((freshEdges p.adaptTime now edges).length : ℝ) * max p.rttFloor R_sh
        + ((Fintype.card H - 1 : ℕ) : ℝ) * δ_add := by
  set cfg := UnifiedConfig.ofDeployment dep
  set active := freshEdges p.adaptTime now edges
  have hcov : CoversNonSender cfg.remotes cfg.sender := coversNonSender_of_deployment dep
  set w : H → H → ℝ := fun u v =>
    if u = v then 0 else ((edgeLookup active u v).map fun e =>
      measuredEdgeWeight p.rttFloor e.minRtt).getD 0
  set a : H → H → ℝ := fun u v => ((edgeLookup active u v).map fun e => e.offsetAt now).getD 0
  have hw0 : ∀ u v, 0 ≤ w u v := fun u v => by
    dsimp only [w]; split_ifs
    · exact le_rfl
    · cases edgeLookup active u v with
      | none => exact le_rfl
      | some e => exact (measuredEdgeWeight_pos hrtt e.minRtt).le
  have hw_conn : ∀ v : H,
      Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) cfg.sender v := by
    intro v
    induction hconn v with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        obtain ⟨hne, hsome⟩ := hstep; obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
        refine Relation.ReflTransGen.tail ih (Or.inl ?_)
        dsimp only [w]; simp only [hne, ↓reduceIte, he, Option.map_some, Option.getD_some]
        exact measuredEdgeWeight_pos hrtt e.minRtt
  -- Split `r u v := a u v - (φ v - φ u)` into bounded additive part `r₂` (`|r₂| ≤ δ_add`)
  -- and multiplicative residual `r₁` (`|r₁| ≤ α * max p.rttFloor est.minRtt`).
  set r : H → H → ℝ := fun u v => a u v - (φ v - φ u)
  set r₂ : H → H → ℝ := fun u v => max (-δ_add) (min δ_add (r u v))
  set a₁ : H → H → ℝ := fun u v => a u v - r₂ u v
  have ha_eq : a = fun u v => a₁ u v + r₂ u v := by funext u v; dsimp only [a₁]; ring
  have hfst : (blindBlueSolve cfg p edges now h).1 = exactGraphBlue cfg.remotes cfg.sender w a h :=
    rfl
  rw [hfst, ha_eq, exactGraphBlue_add hcov (fun u v _ => hw0 u v) hw_conn a₁ r₂]
  set x₁ := exactGraphBlue cfg.remotes cfg.sender w a₁
  set x₂ := exactGraphBlue cfg.remotes cfg.sender w r₂
  -- 1. Bound `|x₂ h| ≤ (|H| - 1) * δ_add` via `exactGraphBlue_cut_bound`.
  have hr2_le : ∀ u v, |r₂ u v| ≤ δ_add := fun u v => by
    dsimp only [r₂]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hx2 : |x₂ h| ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * δ_add := by
    have hcut := exactGraphBlue_cut_bound hcov hδ (θ := fun _ => (0 : ℝ)) rfl
      (fun u v _ => hw0 u v) hw_conn (fun u v _ _ => by simpa using hr2_le u v) h
    simpa using hcut
  -- 2. Bound `|x₁ h - φ h| ≤ α * √|active| * max p.rttFloor R_sh` via `exactGraphBlue_energy_le`.
  have hr1_le : ∀ u v est, u ≠ v → edgeLookup active u v = some est →
      |a₁ u v - (φ v - φ u)| ≤ α * max p.rttFloor est.minRtt := fun u v est hne hest => by
    have hru : |r u v| ≤ α * max p.rttFloor est.minRtt + δ_add := by
      dsimp only [r, a]; rw [hest, Option.map_some, Option.getD_some]
      rcases edgeLookup_mem_det hest with hm | ⟨e', hm, rfl⟩
      · exact hedge u v est hm hne
      · have hrev : e'.reverse.offsetAt now = -e'.offsetAt now := by
          unfold EdgeEst.reverse EdgeEst.offsetAt; ring
        rw [hrev, show -e'.offsetAt now - (φ v - φ u) = -(e'.offsetAt now - (φ u - φ v)) by ring,
          abs_neg]
        exact hedge v u e' hm hne.symm
    have hsub : a₁ u v - (φ v - φ u) = r u v - max (-δ_add) (min δ_add (r u v)) := by
      dsimp only [a₁, r₂, r]; ring
    rw [hsub]
    rcases le_total (r u v) (-δ_add) with hlo | hge
    · rw [min_eq_right (by linarith), max_eq_left hlo, abs_of_nonpos (by linarith)]
      have := (abs_le.mp hru).1; linarith
    · rcases le_total (r u v) δ_add with hmid | hhi
      · rw [min_eq_right hmid, max_eq_right hge, sub_self, abs_zero]
        exact mul_nonneg hα (le_trans hrtt.le (le_max_left _ _))
      · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        have := (abs_le.mp hru).2; linarith
  have hx1 : |x₁ h - φ h| ≤ α * Real.sqrt (active.length : ℝ) * max p.rttFloor R_sh := by
    rcases hdirect with rfl | ⟨e_sh, hsh, hR_sh⟩
    · have hx10 : x₁ dep.sender = 0 :=
        (exactGraphBlue_spec hcov (fun u v _ => hw0 u v) hw_conn a₁).1
      rw [hx10, hφ0, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (le_trans hrtt.le (le_max_left _ _))
    · by_cases hhs : h = dep.sender
      · subst hhs
        have hx10 : x₁ dep.sender = 0 :=
          (exactGraphBlue_spec hcov (fun u v _ => hw0 u v) hw_conn a₁).1
        rw [hx10, hφ0, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (le_trans hrtt.le (le_max_left _ _))
      · have hne : dep.sender ≠ h := Ne.symm hhs
        have henergy := exactGraphBlue_energy_le hcov hw0 hw_conn a₁ hφ0
        have hx10 : x₁ dep.sender = 0 :=
          (exactGraphBlue_spec hcov (fun u v _ => hw0 u v) hw_conn a₁).1
        let S : Finset (H × H) :=
          Finset.univ.filter fun e : H × H => e.1 ≠ e.2 ∧ (edgeLookup active e.1 e.2).isSome
        have hS_card : S.card ≤ 2 * active.length := by
          let E_dir : Finset (H × H) := (active.map fun e => (e.1, e.2.1)).toFinset
          have hsub : S ⊆ E_dir ∪ E_dir.image Prod.swap := fun e he => by
            obtain ⟨_, hsome⟩ := (Finset.mem_filter.mp he).2
            obtain ⟨est, hest⟩ := Option.isSome_iff_exists.mp hsome
            rcases edgeLookup_mem_det hest with hm | ⟨est', hm, _⟩
            · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩))
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨(e.2, e.1), List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩), rfl⟩)
          have hE : E_dir.card ≤ active.length := (List.toFinset_card_le _).trans (by simp)
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 : (E_dir.image Prod.swap).card ≤ E_dir.card := Finset.card_image_le
          omega
        have hrhs_le : (∑ e : H × H, w e.1 e.2 * (a₁ e.1 e.2 - (φ e.2 - φ e.1)) ^ 2)
            ≤ 2 * (active.length : ℝ) * α ^ 2 := by
          have hsum_eq : (∑ e : H × H, w e.1 e.2 * (a₁ e.1 e.2 - (φ e.2 - φ e.1)) ^ 2)
              = ∑ e ∈ S, w e.1 e.2 * (a₁ e.1 e.2 - (φ e.2 - φ e.1)) ^ 2 := by
            symm; refine Finset.sum_subset (Finset.subset_univ S) fun e _ hneS => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hneS
            by_cases hd : e.1 = e.2
            · simp [w, hd]
            · simp [w, hd, Option.not_isSome_iff_eq_none.mp (hneS hd)]
          rw [hsum_eq]; refine (Finset.sum_le_sum (g := fun _ => α ^ 2) fun e he => ?_).trans ?_
          · obtain ⟨he_ne, hsome⟩ := (Finset.mem_filter.mp he).2
            obtain ⟨est, hest⟩ := Option.isSome_iff_exists.mp hsome
            have hbd := hr1_le e.1 e.2 est he_ne hest
            have hmp : 0 < max p.rttFloor est.minRtt := lt_of_lt_of_le hrtt (le_max_left _ _)
            have hsq : (a₁ e.1 e.2 - (φ e.2 - φ e.1)) ^ 2
                ≤ α ^ 2 * (max p.rttFloor est.minRtt) ^ 2 := by
              rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
            simp only [w, he_ne, ↓reduceIte, hest, Option.map_some, Option.getD_some,
              measuredEdgeWeight]
            exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hmp.ne'])
          · rw [Finset.sum_const, nsmul_eq_mul]
            have : (S.card : ℝ) ≤ 2 * (active.length : ℝ) := by exact_mod_cast hS_card
            nlinarith [sq_nonneg α]
        have hsh' : edgeLookup active dep.sender h = some e_sh := hsh
        have hw_sh : w dep.sender h = measuredEdgeWeight p.rttFloor e_sh.minRtt := by
          simp [w, hne, hsh']
        have hw_hs : w h dep.sender = measuredEdgeWeight p.rttFloor e_sh.minRtt := by
          have hswap := edgeLookup_swap_det hA hne; rw [hsh'] at hswap
          simp [w, hhs, hswap, EdgeEst.reverse]
        have hlhs_ge : 2 * measuredEdgeWeight p.rttFloor R_sh * (x₁ h - φ h) ^ 2
            ≤ ∑ e : H × H, w e.1 e.2 * ((x₁ e.2 - φ e.2) - (x₁ e.1 - φ e.1)) ^ 2 := by
          have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun e : H × H => w e.1 e.2 * ((x₁ e.2 - φ e.2) - (x₁ e.1 - φ e.1)) ^ 2)
            (Finset.subset_univ ({(dep.sender, h), (h, dep.sender)} : Finset (H × H)))
            fun e _ _ => mul_nonneg (hw0 e.1 e.2) (sq_nonneg _)
          rw [Finset.sum_pair (fun heq => hne (congrArg Prod.fst heq))] at hsum_ge
          dsimp only at hsum_ge
          rw [hx10, hφ0] at hsum_ge
          rw [show w dep.sender h * (x₁ h - φ h - (0 - 0)) ^ 2
              + w h dep.sender * (0 - 0 - (x₁ h - φ h)) ^ 2
              = 2 * measuredEdgeWeight p.rttFloor e_sh.minRtt * (x₁ h - φ h) ^ 2 by
                rw [hw_sh, hw_hs]; ring] at hsum_ge
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (measuredEdgeWeight_antitone hrtt hR_sh) zero_le_two) (sq_nonneg _)).trans hsum_ge
        have hmax_pos : 0 < max p.rttFloor R_sh := lt_of_lt_of_le hrtt (le_max_left _ _)
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        have hcomb := hlhs_ge.trans (henergy.trans hrhs_le)
        unfold measuredEdgeWeight at hcomb
        have h2 := mul_le_mul_of_nonneg_left (show (1 / (max p.rttFloor R_sh * max p.rttFloor R_sh))
            * (x₁ h - φ h) ^ 2 ≤ (active.length : ℝ) * α ^ 2 by linarith)
          (mul_pos hmax_pos hmax_pos).le
        rwa [show (max p.rttFloor R_sh * max p.rttFloor R_sh)
              * ((1 / (max p.rttFloor R_sh * max p.rttFloor R_sh)) * (x₁ h - φ h) ^ 2)
            = (x₁ h - φ h) ^ 2 by field_simp [hmax_pos.ne'],
          show (max p.rttFloor R_sh * max p.rttFloor R_sh) * ((active.length : ℝ) * α ^ 2)
            = (α * Real.sqrt (active.length : ℝ) * max p.rttFloor R_sh) ^ 2 by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring] at h2
  have htri := abs_add_le (x₁ h - φ h) (x₂ h)
  rw [show (x₁ h - φ h) + x₂ h = (x₁ h + x₂ h) - φ h by ring] at htri
  linarith

/-- Helper: host clock offset difference `(c_j t - c_i t) - (c_j t₀ - c_i t₀)` changes at most by
`(Real.exp (2 * maxClockLogRate) - 1) * |c_i t - c_i t₀|` (purely deterministic, zero wander
or skew event!). -/
theorem hostOffset_diff_le_of_clockRead (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (i j : H) (t₀ t : Time) :
    let ci := PathSample.hostReading θ ω i
    let cj := PathSample.hostReading θ ω j
    |(cj t - ci t) - (cj t₀ - ci t₀)| ≤ (Real.exp (2 * maxClockLogRate) - 1) * |ci t - ci t₀| := by
  intro ci cj
  set κ := maxClockLogRate
  have hci := PathSample.continuous_hostLogRateAt θ ω hreg i
  have hcj := PathSample.continuous_hostLogRateAt θ ω hreg j
  have hbi := PathSample.abs_hostLogRateAt_le θ ω i
  have hbj := PathSample.abs_hostLogRateAt_le θ ω j
  have hrew : (cj t - ci t) - (cj t₀ - ci t₀)
      = (clockAdvance (PathSample.hostLogRateAt θ ω j) t
          - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
        - (clockAdvance (PathSample.hostLogRateAt θ ω i) t
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀) := by
    dsimp only [ci, cj]; unfold PathSample.hostReading; ring
  have hci_eq : ci t - ci t₀ = clockAdvance (PathSample.hostLogRateAt θ ω i) t
      - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀ := by
    dsimp only [ci]; unfold PathSample.hostReading; ring
  have h1m : 1 - Real.exp (-2 * κ) ≤ Real.exp (2 * κ) - 1 := by
    have h1 := Real.add_one_le_exp (-2 * κ)
    have h2 := Real.add_one_le_exp (2 * κ)
    linarith
  have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-2 * κ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep : ∀ {a b : Time}, a ≤ b →
      |(clockAdvance (PathSample.hostLogRateAt θ ω j) b
          - clockAdvance (PathSample.hostLogRateAt θ ω j) a)
        - (clockAdvance (PathSample.hostLogRateAt θ ω i) b
          - clockAdvance (PathSample.hostLogRateAt θ ω i) a)|
      ≤ (Real.exp (2 * κ) - 1)
          * (clockAdvance (PathSample.hostLogRateAt θ ω i) b
            - clockAdvance (PathSample.hostLogRateAt θ ω i) a) := fun {a b} hab => by
    have hi := clockAdvance_sub_bounds hci hbi hab
    have hj := clockAdvance_sub_bounds hcj hbj hab
    set di := clockAdvance (PathSample.hostLogRateAt θ ω i) b
      - clockAdvance (PathSample.hostLogRateAt θ ω i) a
    set dj := clockAdvance (PathSample.hostLogRateAt θ ω j) b
      - clockAdvance (PathSample.hostLogRateAt θ ω j) a
    have hdi_nn : 0 ≤ di := le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hab)) hi.1
    have hhi_b : dj ≤ Real.exp (2 * κ) * di := by
      calc dj ≤ Real.exp κ * (b - a) := hj.2
        _ = Real.exp (2 * κ) * (Real.exp (-κ) * (b - a)) := by
            rw [← mul_assoc, ← Real.exp_add, show 2 * κ + -κ = κ by ring]
        _ ≤ Real.exp (2 * κ) * di := mul_le_mul_of_nonneg_left hi.1 (Real.exp_pos _).le
    have hlo_b : Real.exp (-2 * κ) * di ≤ dj := by
      calc Real.exp (-2 * κ) * di
          ≤ Real.exp (-2 * κ) * (Real.exp κ * (b - a)) :=
            mul_le_mul_of_nonneg_left hi.2 (Real.exp_pos _).le
        _ = Real.exp (-κ) * (b - a) := by
            rw [← mul_assoc, ← Real.exp_add, show -2 * κ + κ = -κ by ring]
        _ ≤ dj := hj.1
    rw [abs_le]
    exact ⟨by nlinarith only [hlo_b, h1m, hdi_nn], by linarith⟩
  rw [hrew, hci_eq]
  rcases le_total t₀ t with hle | hle
  · have hdi_nn : 0 ≤ clockAdvance (PathSample.hostLogRateAt θ ω i) t
        - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀ :=
      le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle))
        (clockAdvance_sub_bounds hci hbi hle).1
    rw [abs_of_nonneg hdi_nn]; exact hstep hle
  · have hdi_nn : 0 ≤ clockAdvance (PathSample.hostLogRateAt θ ω i) t₀
        - clockAdvance (PathSample.hostLogRateAt θ ω i) t :=
      le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle))
        (clockAdvance_sub_bounds hci hbi hle).1
    rw [abs_sub_comm (clockAdvance _ t), abs_of_nonneg hdi_nn,
      show (clockAdvance (PathSample.hostLogRateAt θ ω j) t
          - clockAdvance (PathSample.hostLogRateAt θ ω j) t₀)
        - (clockAdvance (PathSample.hostLogRateAt θ ω i) t
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t₀)
      = -((clockAdvance (PathSample.hostLogRateAt θ ω j) t₀
          - clockAdvance (PathSample.hostLogRateAt θ ω j) t)
        - (clockAdvance (PathSample.hostLogRateAt θ ω i) t₀
          - clockAdvance (PathSample.hostLogRateAt θ ω i) t)) by ring, abs_neg]
    exact hstep hle

/-- **Purely deterministic causal offset error for `driftCompOneWayEst`
(`driftCompOneWayEst_causal_offset_err_le`):**
requires ZERO quiet-probe assumptions and ZERO clock-skew events! For ANY valid physical probe list
on `UnifiedWorld` (where every valid exchange is a `PhysicalProbe θ ω i j x` with timestamps
`≤ now_e`), if `driftCompOneWayEst` returns `some e`, then at ANY time `t_now` with
`now := hostReading i t_now` satisfying `|now - e.refTime| ≤ W_age`:
`|e.offsetAt now - (hostReading j t_now - hostReading i t_now)|`
`≤ (Real.exp (2 * maxClockLogRate) / 2) * e.minRtt`
`  + (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew) * (W + W_age + maxReplyLag / 2)`! -/
theorem driftCompOneWayEst_causal_offset_err_le [DecidableEq H]
    (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω) {i j : H}
    {slopeGridHalf knotEnds : ℕ+} {slopePenFrac maxReplyLag rttFloor t_e tCut W W_age : ℝ}
    {xs : List (EdgeObs ℝ)} {e : EdgeEst ℝ}
    (hW : W = PathSample.hostReading θ ω i t_e - tCut) (hW0 : 0 ≤ W) (hWage0 : 0 ≤ W_age)
    (hrlag0 : 0 ≤ maxReplyLag) (hrtt0 : 0 ≤ rttFloor)
    (hphys_all : ∀ x ∈ validExchanges maxReplyLag xs, Nonempty (PhysicalProbe θ ω i j x))
    (hrec_le : ∀ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      x.sendTime ≤ PathSample.hostReading θ ω i t_e
        ∧ x.recvTime ≤ PathSample.hostReading θ ω i t_e)
    (he : driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor
        (PathSample.hostReading θ ω i t_e) tCut xs = some e)
    (t_now : Time) (hage : |PathSample.hostReading θ ω i t_now - e.refTime| ≤ W_age) :
    let ci := PathSample.hostReading θ ω i
    let cj := PathSample.hostReading θ ω j
    |e.slope| ≤ maxRelSkew
      ∧ |e.offsetAt (ci t_now) - (cj t_now - ci t_now)|
          ≤ (Real.exp (2 * maxClockLogRate) / 2) * e.minRtt
            + (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
                * (W + W_age + maxReplyLag / 2) := by
  intro ci cj
  set now_e := ci t_e
  set κ := maxClockLogRate
  set γ := Real.exp (2 * κ) - 1
  have hγ0 : 0 ≤ γ := by
    dsimp only [γ]
    linarith [Real.one_le_exp (show 0 ≤ 2 * κ by unfold κ maxClockLogRate; norm_num)]
  have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  have hge1 : 1 ≤ Real.exp (2 * κ) := Real.one_le_exp (by unfold κ maxClockLogRate; norm_num)
  have hci_cont := PathSample.continuous_hostLogRateAt θ ω hreg i
  have hci_bd := PathSample.abs_hostLogRateAt_le θ ω i
  have hcj_cont := PathSample.continuous_hostLogRateAt θ ω hreg j
  have hcj_bd := PathSample.abs_hostLogRateAt_le θ ω j
  -- Helper: single physical probe causal bound (`e = ⟨offsetEst, 0, midTime, max rttFloor rtt⟩`).
  have hsingle : ∀ x ∈ validExchanges maxReplyLag xs,
      |x.midTime - ci t_now| ≤ W_age →
      |x.offsetEst - (cj t_now - ci t_now)|
        ≤ (Real.exp (2 * κ) / 2) * max rttFloor x.rtt
          + (γ + maxRelSkew) * (W + W_age + maxReplyLag / 2) := fun x hx hmid_age => by
    obtain ⟨hp⟩ := hphys_all x hx
    have hval := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at hval
    have h12 : hp.t₁ ≤ hp.t₂ := le_trans (by linarith [trueMinOneWay_pos θ ω i j]) hp.hfwd_ge
    have h34 : hp.t₃ ≤ hp.t₄ := le_trans (by linarith [trueMinOneWay_pos θ ω j i]) hp.hbwd_ge
    have hc2_ge : cj hp.t₁ ≤ cj hp.t₂ := by
      have h := (clockAdvance_sub_bounds hcj_cont hcj_bd h12).1
      have : cj hp.t₂ - cj hp.t₁ = clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₂
          - clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₁ := by
        dsimp only [cj]; unfold PathSample.hostReading; ring
      nlinarith [Real.exp_pos (-κ)]
    have hc4_ge : cj hp.t₃ ≤ cj hp.t₄ := by
      have h := (clockAdvance_sub_bounds hcj_cont hcj_bd h34).1
      have : cj hp.t₄ - cj hp.t₃ = clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₄
          - clockAdvance (PathSample.hostLogRateAt θ ω j) hp.t₃ := by
        dsimp only [cj]; unfold PathSample.hostReading; ring
      nlinarith [Real.exp_pos (-κ)]
    have hf_ge : cj hp.t₁ - ci hp.t₁ ≤ x.replyRecvTime - x.sendTime := by
      rw [hp.hrepRecv, hp.hsend]; linarith
    have hb_ge : -(cj hp.t₄ - ci hp.t₄) ≤ x.recvTime - x.replySendTime := by
      rw [hp.hrecv, hp.hrepSend]; linarith
    have hd1 := hostOffset_diff_le_of_clockRead θ ω hreg i j t_now hp.t₁
    have hd4 := hostOffset_diff_le_of_clockRead θ ω hreg i j t_now hp.t₄
    have h1_dist : |ci hp.t₁ - ci t_now| ≤ W_age + (x.rtt + x.replyLag) / 2 := by
      have heq : ci hp.t₁ - ci t_now = (x.midTime - ci t_now) - (x.recvTime - x.sendTime) / 2 := by
        dsimp only [ci]; rw [← hp.hsend]; unfold EdgeObs.midTime; ring
      have hrtt_eq : x.recvTime - x.sendTime = x.rtt + x.replyLag := by
        unfold EdgeObs.rtt EdgeObs.replyLag; ring
      rw [heq, hrtt_eq]
      have htri := abs_sub (x.midTime - ci t_now) ((x.rtt + x.replyLag) / 2)
      have habs : |(x.rtt + x.replyLag) / 2| = (x.rtt + x.replyLag) / 2 :=
        abs_of_nonneg (by linarith [hval.1, hval.2.2])
      linarith
    have h4_dist : |ci hp.t₄ - ci t_now| ≤ W_age + (x.rtt + x.replyLag) / 2 := by
      have heq : ci hp.t₄ - ci t_now = (x.midTime - ci t_now) + (x.recvTime - x.sendTime) / 2 := by
        dsimp only [ci]; rw [← hp.hrecv]; unfold EdgeObs.midTime; ring
      have hrtt_eq : x.recvTime - x.sendTime = x.rtt + x.replyLag := by
        unfold EdgeObs.rtt EdgeObs.replyLag; ring
      rw [heq, hrtt_eq]
      have htri := abs_add_le (x.midTime - ci t_now) ((x.rtt + x.replyLag) / 2)
      have habs : |(x.rtt + x.replyLag) / 2| = (x.rtt + x.replyLag) / 2 :=
        abs_of_nonneg (by linarith [hval.1, hval.2.2])
      linarith
    set offN := cj t_now - ci t_now
    set F := (x.replyRecvTime - x.sendTime) - offN
    set B := (x.recvTime - x.replySendTime) + offN
    have hFB_sum : F + B = x.rtt := by dsimp only [F, B]; unfold EdgeObs.rtt; ring
    have hF_lb : -(γ * (W_age + (x.rtt + maxReplyLag) / 2)) ≤ F := by
      have h1 := (abs_le.mp hd1).1
      have h2 : γ * |ci hp.t₁ - ci t_now| ≤ γ * (W_age + (x.rtt + maxReplyLag) / 2) :=
        mul_le_mul_of_nonneg_left (h1_dist.trans (by linarith [hval.2.1])) hγ0
      dsimp only [F, offN]; linarith
    have hB_lb : -(γ * (W_age + (x.rtt + maxReplyLag) / 2)) ≤ B := by
      have h1 := (abs_le.mp hd4).2
      have h2 : γ * |ci hp.t₄ - ci t_now| ≤ γ * (W_age + (x.rtt + maxReplyLag) / 2) :=
        mul_le_mul_of_nonneg_left (h4_dist.trans (by linarith [hval.2.1])) hγ0
      dsimp only [B, offN]; linarith
    have hoff_eq : x.offsetEst - offN = (F - B) / 2 := by
      dsimp only [F, B]; unfold EdgeObs.offsetEst; ring
    have hrtt_le : x.rtt ≤ max rttFloor x.rtt := le_max_right _ _
    rw [hoff_eq, abs_le]
    have hcoef : (1 + γ) / 2 = Real.exp (2 * κ) / 2 := by dsimp only [γ]; ring
    constructor <;> nlinarith only [hFB_sum, hF_lb, hB_lb, hrtt_le, hcoef, hγ0, hmrs0, hW0,
      hWage0, hrlag0]
  -- Now inspect the branches of `driftCompOneWayEst`.
  unfold driftCompOneWayEst at he
  dsimp only at he
  cases hmin : (validExchanges maxReplyLag xs).argmin EdgeObs.rtt with
  | none => simp [hmin] at he
  | some best =>
      rw [hmin] at he; dsimp only at he
      set recent := (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime)
      have hbest_mem : best ∈ validExchanges maxReplyLag xs := List.argmin_mem hmin
      cases hrec : recent with
      | nil =>
          rw [hrec] at he; simp only [Option.some.injEq] at he; subst he
          refine ⟨by simp [hmrs0], ?_⟩
          simpa [EdgeEst.offsetAt] using hsingle best hbest_mem (by rwa [abs_sub_comm])
      | cons r0 rs =>
          cases rs with
          | nil =>
              rw [hrec] at he; simp only [Option.some.injEq] at he; subst he
              have hr0_mem : r0 ∈ validExchanges maxReplyLag xs :=
                (List.mem_filter.mp (hrec ▸ List.mem_cons_self)).1
              refine ⟨by simp [hmrs0], ?_⟩
              simpa [EdgeEst.offsetAt] using hsingle r0 hr0_mem (by rwa [abs_sub_comm])
          | cons r1 rs' =>
              rw [hrec] at he; dsimp only at he
              set pen := slopePenFrac * max 0 (now_e - tCut)
              set cands := (slopeGrid slopeGridHalf
                ++ pairSlopeKnots knotEnds (r0 :: r1 :: rs')).filterMap
                  (evalSlopeCand now_e (r0 :: r1 :: rs'))
              cases hbp : bestSlopeCandPen pen cands with
              | none =>
                  rw [hbp] at he; simp only [Option.some.injEq] at he; subst he
                  refine ⟨by simp [hmrs0], ?_⟩
                  simpa [EdgeEst.offsetAt] using hsingle best hbest_mem (by rwa [abs_sub_comm])
              | some cand =>
                  rcases cand with ⟨rttEst, offEst, sEst⟩
                  rw [hbp] at he; simp only [Option.some.injEq] at he; subst he
                  -- Extract `sEst` in `slopeGrid ++ pairSlopeKnots` and `evalSlopeCand = some`.
                  have hcand_mem : (rttEst, offEst, sEst) ∈ cands := by
                    have haux : ∀ (l : List (ℝ × ℝ × ℝ)) (acc : ℝ × ℝ × ℝ),
                        l.foldl (fun best cur =>
                          if slopeCandScore pen best < slopeCandScore pen cur then cur else best)
                          acc ∈ acc :: l := by
                      intro l; induction l with
                      | nil => intro acc; exact List.mem_cons_self
                      | cons y ys ih =>
                          intro acc; dsimp only [List.foldl_cons]
                          split_ifs
                          · exact List.mem_cons_of_mem _ (ih y)
                          · rcases List.mem_cons.mp (ih acc) with heq | hm
                            · rw [heq]; exact List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
                    cases hc : cands with
                    | nil => rw [hc] at hbp; simp [bestSlopeCandPen] at hbp
                    | cons c0 cs =>
                        rw [hc] at hbp; simp only [bestSlopeCandPen, Option.some.injEq] at hbp
                        rw [← hbp]; exact haux cs c0
                  obtain ⟨s0, hs0_mem, heval⟩ := List.mem_filterMap.mp hcand_mem
                  -- Unpack `evalSlopeCand`.
                  unfold evalSlopeCand at heval
                  cases hfN : (r0 :: r1 :: rs').argmin (compFwdDelay now_e s0) with
                  | none => simp [hfN] at heval
                  | some fN =>
                      cases hbN : (r0 :: r1 :: rs').argmin (compBwdDelay now_e s0) with
                      | none => simp [hfN, hbN] at heval
                      | some bN =>
                          rw [hfN, hbN] at heval; dsimp only at heval
                          split_ifs at heval with hle_fb
                          simp only [Option.some.injEq, Prod.mk.injEq] at heval
                          obtain ⟨hrtt_eq, hoff_eq, hs_eq⟩ := heval
                          subst hs_eq
                          -- 1. `|s0| ≤ maxRelSkew`.
                          have hs0_bd : |s0| ≤ maxRelSkew := by
                            rcases List.mem_append.mp hs0_mem with hsg | hpk
                            · simp only [slopeGrid, List.mem_map] at hsg
                              obtain ⟨z, hz, rfl⟩ := hsg
                              have hz' : ∃ k < 2 * (slopeGridHalf : ℕ) + 1, z = (k : ℤ) := by
                                simpa [List.mem_range] using hz
                              obtain ⟨k, hk_lt, rfl⟩ := hz'
                              have hm_pos : (0 : ℝ) < ((slopeGridHalf : ℕ) : ℝ) :=
                                Nat.cast_pos.mpr slopeGridHalf.pos
                              rw [mul_div_assoc, abs_mul, abs_of_nonneg hmrs0]
                              have hfrac : |((((k : ℤ) - ((slopeGridHalf : ℕ) : ℤ) : ℤ) : ℝ)
                                  / ((slopeGridHalf : ℕ) : ℝ))| ≤ 1 := by
                                rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos, abs_le]
                                have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                                have h2 : (k : ℝ) ≤ 2 * ((slopeGridHalf : ℕ) : ℝ) := by
                                  exact_mod_cast (show k ≤ 2 * (slopeGridHalf : ℕ) by omega)
                                push_cast; constructor <;> linarith
                              nlinarith only [hfrac, hmrs0]
                            · unfold pairSlopeKnots at hpk
                              obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hpk
                              obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
                              rcases List.mem_append.mp h2 with ha | hb
                              · split_ifs at ha
                                · simp only [List.mem_singleton] at ha; subst ha
                                  unfold clampSkew; rw [abs_le]
                                  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
                                · simp at ha
                              · split_ifs at hb
                                · simp only [List.mem_singleton] at hb; subst hb
                                  unfold clampSkew; rw [abs_le]
                                  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
                                · simp at hb
                          refine ⟨hs0_bd, ?_⟩
                          -- 2. Causal lower bounds on `f := compFwdDelay now_e s0 fN` and
                          --    `b := compBwdDelay now_e s0 bN`.
                          have hfN_rec : fN ∈ recent := hrec ▸ List.argmin_mem hfN
                          have hbN_rec : bN ∈ recent := hrec ▸ List.argmin_mem hbN
                          obtain ⟨hpf⟩ := hphys_all fN (List.mem_filter.mp hfN_rec).1
                          obtain ⟨hpb⟩ := hphys_all bN (List.mem_filter.mp hbN_rec).1
                          have hf_tcut : tCut ≤ fN.sendTime := by
                            simpa using (List.mem_filter.mp hfN_rec).2
                          have hb_tcut : tCut ≤ bN.sendTime := by
                            simpa using (List.mem_filter.mp hbN_rec).2
                          have hf_le_now : fN.sendTime ≤ now_e := (hrec_le fN hfN_rec).1
                          have hb_le_now : bN.recvTime ≤ now_e := (hrec_le bN hbN_rec).2
                          have hb_val := (List.mem_filter.mp (List.mem_filter.mp hbN_rec).1).2
                          simp only [decide_eq_true_eq] at hb_val
                          have hb_t4_ge_t1 : bN.sendTime ≤ bN.recvTime := by
                            unfold EdgeObs.rtt EdgeObs.replyLag at hb_val; linarith
                          have hf12 : hpf.t₁ ≤ hpf.t₂ :=
                            le_trans (by linarith [trueMinOneWay_pos θ ω i j]) hpf.hfwd_ge
                          have hb34 : hpb.t₃ ≤ hpb.t₄ :=
                            le_trans (by linarith [trueMinOneWay_pos θ ω j i]) hpb.hbwd_ge
                          have hf_caus :
                              cj hpf.t₁ - ci hpf.t₁ ≤ fN.replyRecvTime - fN.sendTime := by
                            have hc := (clockAdvance_sub_bounds hcj_cont hcj_bd hf12).1
                            have hd : cj hpf.t₂ - cj hpf.t₁
                                = clockAdvance (PathSample.hostLogRateAt θ ω j) hpf.t₂
                                  - clockAdvance (PathSample.hostLogRateAt θ ω j) hpf.t₁ := by
                              dsimp only [cj]; unfold PathSample.hostReading; ring
                            rw [hpf.hrepRecv, hpf.hsend]; nlinarith [Real.exp_pos (-κ)]
                          have hb_caus :
                              -(cj hpb.t₄ - ci hpb.t₄) ≤ bN.recvTime - bN.replySendTime := by
                            have hc := (clockAdvance_sub_bounds hcj_cont hcj_bd hb34).1
                            have hd : cj hpb.t₄ - cj hpb.t₃
                                = clockAdvance (PathSample.hostLogRateAt θ ω j) hpb.t₄
                                  - clockAdvance (PathSample.hostLogRateAt θ ω j) hpb.t₃ := by
                              dsimp only [cj]; unfold PathSample.hostReading; ring
                            rw [hpb.hrecv, hpb.hrepSend]; nlinarith [Real.exp_pos (-κ)]
                          have hfd := hostOffset_diff_le_of_clockRead θ ω hreg i j t_e hpf.t₁
                          have hbd := hostOffset_diff_le_of_clockRead θ ω hreg i j t_e hpb.t₄
                          have hf_w : |ci hpf.t₁ - now_e| ≤ W := by
                            dsimp only [ci]; rw [← hpf.hsend, abs_le]; constructor <;> linarith
                          have hb_w : |ci hpb.t₄ - now_e| ≤ W := by
                            dsimp only [ci]; rw [← hpb.hrecv, abs_le]; constructor <;> linarith
                          set off_e := cj t_e - now_e
                          set F := compFwdDelay now_e s0 fN - off_e
                          set B := compBwdDelay now_e s0 bN + off_e
                          have hFB_sum : F + B = rttEst := by
                            dsimp only [F, B]; rw [← hrtt_eq]; ring
                          have hF_lb : -((γ + maxRelSkew) * W) ≤ F := by
                            dsimp only [F, compFwdDelay]
                            have h1 := (abs_le.mp hfd).1
                            have h2 : γ * |ci hpf.t₁ - now_e| ≤ γ * W :=
                              mul_le_mul_of_nonneg_left hf_w hγ0
                            have h3 : |s0 * (fN.sendTime - now_e)| ≤ maxRelSkew * W := by
                              rw [abs_mul, hpf.hsend]
                              exact mul_le_mul hs0_bd hf_w (abs_nonneg _) hmrs0
                            have h4 := (abs_le.mp h3).2
                            dsimp only [off_e]; linarith
                          have hB_lb : -((γ + maxRelSkew) * W) ≤ B := by
                            dsimp only [B, compBwdDelay]
                            have h1 := (abs_le.mp hbd).2
                            have h2 : γ * |ci hpb.t₄ - now_e| ≤ γ * W :=
                              mul_le_mul_of_nonneg_left hb_w hγ0
                            have h3 : |s0 * (bN.recvTime - now_e)| ≤ maxRelSkew * W := by
                              rw [abs_mul, hpb.hrecv]
                              exact mul_le_mul hs0_bd hb_w (abs_nonneg _) hmrs0
                            have h4 := (abs_le.mp h3).1
                            dsimp only [off_e]; linarith
                          have hoff_err_e : |offEst - off_e|
                              ≤ (1 / 2) * max rttFloor rttEst + (γ + maxRelSkew) * W := by
                            rw [← hoff_eq, show (compFwdDelay now_e s0 fN
                                - compBwdDelay now_e s0 bN) / 2 - off_e = (F - B) / 2 by
                                dsimp only [F, B]; ring, abs_le]
                            have hrm : rttEst ≤ max rttFloor rttEst := le_max_right _ _
                            constructor <;> linarith
                          -- 3. Extrapolate from `now_e` to `ci t_now`.
                          have hdt := hostOffset_diff_le_of_clockRead θ ω hreg i j t_e t_now
                          have hdt_le : |(cj t_now - ci t_now) - off_e| ≤ γ * W_age :=
                            hdt.trans (mul_le_mul_of_nonneg_left hage hγ0)
                          have hse : |s0 * (ci t_now - now_e)| ≤ maxRelSkew * W_age := by
                            rw [abs_mul]; exact mul_le_mul hs0_bd hage (abs_nonneg _) hmrs0
                          have htri : |offEst + s0 * (ci t_now - now_e) - (cj t_now - ci t_now)|
                              ≤ |offEst - off_e| + |s0 * (ci t_now - now_e)|
                                + |(cj t_now - ci t_now) - off_e| := by
                            have h1 := abs_add_le (offEst - off_e)
                              (s0 * (ci t_now - now_e) - ((cj t_now - ci t_now) - off_e))
                            have h2 := abs_sub (s0 * (ci t_now - now_e))
                              ((cj t_now - ci t_now) - off_e)
                            rw [show (offEst - off_e) + (s0 * (ci t_now - now_e)
                                - ((cj t_now - ci t_now) - off_e))
                              = offEst + s0 * (ci t_now - now_e) - (cj t_now - ci t_now) by ring]
                              at h1
                            linarith
                          have hm_nn : 0 ≤ max rttFloor rttEst := le_trans hrtt0 (le_max_left _ _)
                          have h12_le : (1 / 2 : ℝ) * max rttFloor rttEst
                              ≤ (Real.exp (2 * κ) / 2) * max rttFloor rttEst := by nlinarith
                          change |offEst + s0 * (ci t_now - now_e) - (cj t_now - ci t_now)| ≤ _
                          nlinarith only [htri, hoff_err_e, hse, hdt_le, h12_le, hγ0, hmrs0, hrlag0]

end BlindBlueLinearityAndCausalClock

/-! ## Section 3: Causal ERM Lower Envelope & Linear-`X` Playout Bounds -/

section CausalErmAndLinearX

/-- **Deterministic sender `capRead ≤ now` (`unifiedStepHanded_capRead_le_now`):**
for every capture handover with `0 ≤ capBufDur`, `capRead` stored in `Msg.audio` satisfies
`capRead ≤ (w.clock sender).read (handed b)`. -/
theorem unifiedStepHanded_capRead_le_now (now capBufDur rawCapRead : ℝ) (hbuf : 0 ≤ capBufDur) :
    max (now - 2 * capBufDur) (min now rawCapRead) ≤ now :=
  max_le (by linarith) (min_le_left _ _)

/-- **Deterministic causal ERM lower bound (`unifiedReceiveAudio_rawD_ge_of_A_cap`):**
whenever an audio packet `seq` captured at `handed seq` arrives at remote host `h` at time
`t_rx ≥ handed seq` with `capRead ≤ hostReading sender (handed seq)`, `s ≤ seq`, and clock offset
error `offEst - (hostReading h t_rx - hostReading sender t_rx) ≤ A_cap`, the recorded delay
`rawD` in `unifiedReceiveAudio` deterministically satisfies
`speakerLead r + outBlockDur r + la / rate + delayPad - A_cap ≤ rawD` (zero device-filter error,
zero Cox/jitter assumption!). -/
theorem unifiedReceiveAudio_rawD_ge_of_A_cap (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R) (la : ℕ+)
    {t_hand t_rx capRead offEst delayPad A_cap : ℝ} {s seq : ℕ}
    (hcaus : t_hand ≤ t_rx) (hs : s ≤ seq)
    (hcap : capRead ≤ PathSample.hostReading θ ω dep.sender t_hand)
    (hA : offEst - (PathSample.hostReading θ ω (dep.host r) t_rx
        - PathSample.hostReading θ ω dep.sender t_rx) ≤ A_cap) :
    let blockDur := (dep.devBlockSize none : ℝ) / dep.rate
    let outD := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let capReadS := capRead - ((seq : ℝ) - (s : ℝ)) * blockDur
    let netDelay := PathSample.hostReading θ ω (dep.host r) t_rx - offEst - capReadS
    let rawD := netDelay + dep.speakerLead r + outD + ((la : ℕ) : ℝ) / dep.rate + delayPad
    dep.speakerLead r + outD + ((la : ℕ) : ℝ) / dep.rate + delayPad - A_cap ≤ rawD := by
  intro blockDur outD capReadS netDelay rawD
  have hcs_le : PathSample.hostReading θ ω dep.sender t_hand
      ≤ PathSample.hostReading θ ω dep.sender t_rx := by
    have hc := (clockAdvance_sub_bounds (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
      (PathSample.abs_hostLogRateAt_le θ ω dep.sender) hcaus).1
    have hd : PathSample.hostReading θ ω dep.sender t_rx
          - PathSample.hostReading θ ω dep.sender t_hand
        = clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t_rx
          - clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t_hand := by
      unfold PathSample.hostReading; ring
    nlinarith [Real.exp_pos (-maxClockLogRate)]
  have hbd_nn : 0 ≤ blockDur := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hs_le : (s : ℝ) ≤ (seq : ℝ) := Nat.cast_le.mpr hs
  have hcapS_le : capReadS ≤ capRead := by
    dsimp only [capReadS]; nlinarith
  have hnd_ge : -A_cap ≤ netDelay := by
    dsimp only [netDelay]; linarith
  dsimp only [rawD]; linarith

/-- **Linear-`X` raw target error bound (`unifiedRawTarget_err_le_linearX`):**
with `X := dep.rate * (devReading none t_out - lvl_X - A_h)` (instead of evaluating `devReading`
at `t_out - lvl_X - A_h`), the oscillator rate mismatch multiplies ONLY `|t_out - t_ref| ≤ L_ref`,
NOT `maxLat + A_cap`! -/
theorem unifiedRawTarget_err_le_linearX (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R)
    (ref : ℕ) (t_out outRead offEst refRead lvl_alg lvl_X A_h : ℝ)
    {ε_spk ε_clk ε_cap : ℝ}
    (hspk : |outRead - PathSample.hostReading θ ω (dep.host r) t_out| ≤ ε_spk)
    (hclk : |offEst - (PathSample.hostReading θ ω (dep.host r) t_out
        - PathSample.hostReading θ ω dep.sender t_out + A_h)| ≤ ε_clk)
    (hcap : |refRead - PathSample.hostReading θ ω dep.sender (PathSample.captureAt θ ω dep ref)|
        ≤ ε_cap) :
    let t_ref := PathSample.captureAt θ ω dep ref
    let rawTgt := (ref : ℝ) + (outRead - offEst - refRead - lvl_alg) * dep.rate
    let X := dep.rate * (PathSample.devReading θ ω dep none t_out - lvl_X - A_h)
    |rawTgt - X| / dep.rate
      ≤ ε_spk + ε_clk + ε_cap + |lvl_alg - lvl_X|
        + 2 * (Real.exp maxClockLogRate - 1) * |t_out - t_ref| := by
  intro t_ref rawTgt X
  have hrate : 0 < dep.rate := dep.rate_pos
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
  have hch := PathSample.continuous_hostLogRateAt θ ω hreg dep.sender
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
  have hbh := PathSample.abs_hostLogRateAt_le θ ω dep.sender
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
    clockAdvance_surjective hcd
      (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  have href_eq : PathSample.devReading θ ω dep none t_ref = (ref : ℝ) / dep.rate := by
    dsimp only [t_ref]; unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
  have hca_lip : ∀ {ρ : Time → ℝ} (_ : Continuous ρ) (_ : ∀ t, |ρ t| ≤ maxClockLogRate)
      (a b : Time), |clockAdvance ρ a - clockAdvance ρ b - (a - b)|
        ≤ (Real.exp maxClockLogRate - 1) * |a - b| := fun {ρ} hc hb a b => by
    have hlo_exp : 1 - Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate - 1 := by
      linarith [Real.add_one_le_exp (-maxClockLogRate), Real.add_one_le_exp maxClockLogRate]
    rcases le_total b a with hle | hle
    · have hsb := clockAdvance_sub_bounds hc hb hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_le.mpr ⟨by nlinarith [hsb.1, hlo_exp], by nlinarith [hsb.2]⟩
    · have hsb := clockAdvance_sub_bounds hc hb hle
      rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_le.mpr ⟨by nlinarith [hsb.2], by nlinarith [hsb.1, hlo_exp]⟩
  have hdev_err : |(PathSample.devReading θ ω dep none t_out - (ref : ℝ) / dep.rate)
      - (t_out - t_ref)| ≤ (Real.exp maxClockLogRate - 1) * |t_out - t_ref| := by
    rw [← href_eq]; exact hca_lip hcd hbd t_out t_ref
  have hhost_err : |(PathSample.hostReading θ ω dep.sender t_out
        - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref)|
      ≤ (Real.exp maxClockLogRate - 1) * |t_out - t_ref| := by
    have hsub : PathSample.hostReading θ ω dep.sender t_out
          - PathSample.hostReading θ ω dep.sender t_ref
        = clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t_out
          - clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t_ref := by
      unfold PathSample.hostReading; ring
    rw [hsub]; exact hca_lip hch hbh t_out t_ref
  have hdiff : (rawTgt - X) / dep.rate
      = (outRead - PathSample.hostReading θ ω (dep.host r) t_out)
        - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
            - PathSample.hostReading θ ω dep.sender t_out + A_h))
        - (refRead - PathSample.hostReading θ ω dep.sender t_ref)
        - (lvl_alg - lvl_X)
        + ((PathSample.hostReading θ ω dep.sender t_out
            - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref))
        - ((PathSample.devReading θ ω dep none t_out - (ref : ℝ) / dep.rate)
            - (t_out - t_ref)) := by
    dsimp only [rawTgt, X]; field_simp [hrate.ne']; ring
  rw [show |rawTgt - X| / dep.rate = |(rawTgt - X) / dep.rate| by rw [abs_div, abs_of_pos hrate],
    hdiff]
  have h1 := abs_sub_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h))
      - (refRead - PathSample.hostReading θ ω dep.sender t_ref)
      - (lvl_alg - lvl_X)
      + ((PathSample.hostReading θ ω dep.sender t_out
          - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref)))
    0 ((PathSample.devReading θ ω dep none t_out - (ref : ℝ) / dep.rate) - (t_out - t_ref))
  have h2 := abs_add_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h))
      - (refRead - PathSample.hostReading θ ω dep.sender t_ref)
      - (lvl_alg - lvl_X))
    ((PathSample.hostReading θ ω dep.sender t_out
        - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref))
  have h3 := abs_sub_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h))
      - (refRead - PathSample.hostReading θ ω dep.sender t_ref))
    0 (lvl_alg - lvl_X)
  have h4 := abs_sub_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h)))
    0 (refRead - PathSample.hostReading θ ω dep.sender t_ref)
  have h5 := abs_sub_le
    (outRead - PathSample.hostReading θ ω (dep.host r) t_out)
    0 (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
        - PathSample.hostReading θ ω dep.sender t_out + A_h))
  simp only [sub_zero, zero_sub, abs_neg] at h1 h3 h4 h5
  nlinarith only [h1, h2, h3, h4, h5, hspk, hclk, hcap, hhost_err, hdev_err]

/-- **Linear-`X` capture-time upper bound (`unifiedLinearX_capTime_lt`):**
for any capture frame `j` satisfying `(j : ℝ) < dep.rate * (devReading none t_out - lvl_X - A_h)
+ Δ` with `0 ≤ lvl_X + A_h - Δ / dep.rate`, we have
`captureAt j < t_out - Real.exp (-maxClockLogRate) * (lvl_X + A_h - Δ / dep.rate)`. -/
theorem unifiedLinearX_capTime_lt (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) {t_out lvl_X A_h Δ : ℝ}
    (hpos : 0 ≤ lvl_X + A_h - Δ / dep.rate) {j : ℕ}
    (hj : (j : ℝ) < dep.rate * (PathSample.devReading θ ω dep none t_out - lvl_X - A_h) + Δ) :
    PathSample.captureAt θ ω dep j
      < t_out - Real.exp (-maxClockLogRate) * (lvl_X + A_h - Δ / dep.rate) := by
  set t_j := PathSample.captureAt θ ω dep j
  have hrate : 0 < dep.rate := dep.rate_pos
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
    clockAdvance_surjective hcd
      (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  have hdev_j : PathSample.devReading θ ω dep none t_j = (j : ℝ) / dep.rate := by
    dsimp only [t_j]; unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
  have hdiff : lvl_X + A_h - Δ / dep.rate
      < PathSample.devReading θ ω dep none t_out - PathSample.devReading θ ω dep none t_j := by
    rw [hdev_j]
    have hdiv := (div_lt_div_iff_of_pos_right hrate).mpr hj
    rw [add_div, mul_div_cancel_left₀ _ hrate.ne'] at hdiv
    linarith
  have hlt : t_j < t_out := by
    by_contra hge; push Not at hge
    have hsb := (clockAdvance_sub_bounds hcd hbd hge).1
    have hnn : 0 ≤ PathSample.devReading θ ω dep none t_j
        - PathSample.devReading θ ω dep none t_out := by
      unfold PathSample.devReading; nlinarith [Real.exp_pos (-maxClockLogRate)]
    linarith
  have hhi := (clockAdvance_sub_bounds hcd hbd hlt.le).2
  have hgap : lvl_X + A_h - Δ / dep.rate < Real.exp maxClockLogRate * (t_out - t_j) := by
    unfold PathSample.devReading at hdiff; linarith
  have hmul := mul_lt_mul_of_pos_left hgap (Real.exp_pos (-maxClockLogRate))
  have hexp : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hmul
  linarith

/-- **Linear-`X` intra-epoch step smoothness (`unifiedLinearX_step_abs_le`):**
when `lvl_X` and `info` stay constant from output sample `k` to `k + 1` with `|s| ≤ s_bd < 1`,
defining `A_aff t := off + s * (c_h t - off - refTime) / (1 + s) - (c_h t - c_s t)` gives
`|X (k + 1) - X k - 1| ≤ (exp (2κ) - 1) + (exp (2κ) / (1 - s_bd) - 1)`. -/
theorem unifiedLinearX_step_abs_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R)
    {off refTime s s_bd lvl_X : ℝ} (hs_nn : 0 ≤ s_bd) (hs_lt : s_bd < 1)
    (hs : |s| ≤ s_bd) (k : ℕ) :
    let t0 := PathSample.outAt θ ω dep r k
    let t1 := PathSample.outAt θ ω dep r (k + 1)
    let ch := PathSample.hostReading θ ω (dep.host r)
    let cs := PathSample.hostReading θ ω dep.sender
    let A := fun t => off + s * (ch t - off - refTime) / (1 + s) - (ch t - cs t)
    let X := fun t => dep.rate * (PathSample.devReading θ ω dep none t - lvl_X - A t)
    |X t1 - X t0 - 1|
      ≤ (Real.exp (2 * maxClockLogRate) - 1)
        + (Real.exp (2 * maxClockLogRate) / (1 - s_bd) - 1) := by
  intro t0 t1 ch cs A X
  set κ := maxClockLogRate
  have hrate : 0 < dep.rate := dep.rate_pos
  have hden_ge : 1 - s_bd ≤ 1 + s := by linarith [(abs_le.mp hs).1]
  have hden_le : 1 + s ≤ 1 + s_bd := by linarith [(abs_le.mp hs).2]
  have h1m_pos : 0 < 1 - s_bd := by linarith
  have h1p_pos : 0 < 1 + s_bd := by linarith
  have hden_pos : 0 < 1 + s := lt_of_lt_of_le h1m_pos hden_ge
  -- Bound `t1 - t0 ∈ [exp(-κ) / rate, exp(κ) / rate]`.
  have hcd_out := PathSample.continuous_devLogRateAt θ ω hreg dep (some (dep.device r))
  have hbd_out := PathSample.abs_devLogRateAt_le θ ω dep (some (dep.device r))
  have hsurj_out : Function.Surjective
      (clockAdvance (PathSample.devLogRateAt θ ω dep (some (dep.device r)))) :=
    clockAdvance_surjective hcd_out
      (clockAdvance_tendsto_atTop_of_bdd hcd_out hbd_out)
      (clockAdvance_tendsto_atBot_of_bdd hcd_out hbd_out)
  have hdev_out : ∀ m : ℕ, PathSample.devReading θ ω dep (some (dep.device r))
        (PathSample.outAt θ ω dep r m)
      = clockAdvance (PathSample.devLogRateAt θ ω dep (some (dep.device r)))
          (PathSample.devStartTime ω (dep.device r)) + (m : ℝ) / dep.rate := fun m => by
    unfold PathSample.devReading PathSample.outAt PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj_out]
  have hout_diff : PathSample.devReading θ ω dep (some (dep.device r)) t1
      - PathSample.devReading θ ω dep (some (dep.device r)) t0 = 1 / dep.rate := by
    rw [hdev_out (k + 1), hdev_out k]; push_cast; ring
  have ht01 : t0 ≤ t1 := by
    by_contra hgt; push Not at hgt
    have hsb := (clockAdvance_sub_bounds hcd_out hbd_out hgt.le).1
    have hnn : 0 ≤ PathSample.devReading θ ω dep (some (dep.device r)) t0
        - PathSample.devReading θ ω dep (some (dep.device r)) t1 := by
      unfold PathSample.devReading; nlinarith [Real.exp_pos (-κ)]
    have hpos : (0 : ℝ) < 1 / dep.rate := div_pos one_pos hrate
    linarith
  have hsb_out := clockAdvance_sub_bounds hcd_out hbd_out ht01
  have ht_lo : Real.exp (-κ) / dep.rate ≤ t1 - t0 := by
    have h1 : 1 / dep.rate ≤ Real.exp κ * (t1 - t0) := by
      unfold PathSample.devReading at hout_diff; linarith
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-κ)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one_div] at hm
    exact hm
  have ht_hi : t1 - t0 ≤ Real.exp κ / dep.rate := by
    have h1 : Real.exp (-κ) * (t1 - t0) ≤ 1 / dep.rate := by
      unfold PathSample.devReading at hout_diff; linarith
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos κ).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one_div] at hm
    exact hm
  have hdt_nn : 0 ≤ t1 - t0 := sub_nonneg.mpr ht01
  -- Algebraic simplification: `(devRead t1 - A t1) - (devRead t0 - A t0)`
  -- `= (devRead t1 - devRead t0) - (cs t1 - cs t0) + (ch t1 - ch t0) / (1 + s)`.
  have hA_diff : X t1 - X t0
      = dep.rate * ((PathSample.devReading θ ω dep none t1
          - PathSample.devReading θ ω dep none t0)
        - (cs t1 - cs t0) + (ch t1 - ch t0) / (1 + s)) := by
    dsimp only [X, A]; field_simp [hden_pos.ne']; ring
  -- Bound each of the three positive clock increments on `[t0, t1]`.
  have hsb_cap := clockAdvance_sub_bounds (PathSample.continuous_devLogRateAt θ ω hreg dep none)
    (PathSample.abs_devLogRateAt_le θ ω dep none) ht01
  have hsb_h := clockAdvance_sub_bounds (PathSample.continuous_hostLogRateAt θ ω hreg (dep.host r))
    (PathSample.abs_hostLogRateAt_le θ ω (dep.host r)) ht01
  have hsb_s := clockAdvance_sub_bounds (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
    (PathSample.abs_hostLogRateAt_le θ ω dep.sender) ht01
  have hcap_d : Real.exp (-κ) * (t1 - t0) ≤ PathSample.devReading θ ω dep none t1
      - PathSample.devReading θ ω dep none t0
      ∧ PathSample.devReading θ ω dep none t1 - PathSample.devReading θ ω dep none t0
        ≤ Real.exp κ * (t1 - t0) := by
    unfold PathSample.devReading; exact ⟨by linarith [hsb_cap.1], by linarith [hsb_cap.2]⟩
  have hh_d : Real.exp (-κ) * (t1 - t0) ≤ ch t1 - ch t0
      ∧ ch t1 - ch t0 ≤ Real.exp κ * (t1 - t0) := by
    dsimp only [ch]; unfold PathSample.hostReading
    exact ⟨by linarith [hsb_h.1], by linarith [hsb_h.2]⟩
  have hs_d : Real.exp (-κ) * (t1 - t0) ≤ cs t1 - cs t0
      ∧ cs t1 - cs t0 ≤ Real.exp κ * (t1 - t0) := by
    dsimp only [cs]; unfold PathSample.hostReading
    exact ⟨by linarith [hsb_s.1], by linarith [hsb_s.2]⟩
  have hch_nn : 0 ≤ ch t1 - ch t0 := le_trans (mul_nonneg (Real.exp_pos _).le hdt_nn) hh_d.1
  have hdiv_hi : (ch t1 - ch t0) / (1 + s) ≤ Real.exp κ * (t1 - t0) / (1 - s_bd) :=
    div_le_div₀ (mul_nonneg (Real.exp_pos _).le hdt_nn) hh_d.2 h1m_pos hden_ge
  have hdiv_lo : Real.exp (-κ) * (t1 - t0) / (1 + s_bd) ≤ (ch t1 - ch t0) / (1 + s) :=
    div_le_div₀ hch_nn hh_d.1 hden_pos hden_le
  have hrate_hi : dep.rate * (t1 - t0) ≤ Real.exp κ := by
    have hm := mul_le_mul_of_nonneg_left ht_hi hrate.le
    rwa [mul_div_cancel₀ _ hrate.ne'] at hm
  have hrate_lo : Real.exp (-κ) ≤ dep.rate * (t1 - t0) := by
    have hm := mul_le_mul_of_nonneg_left ht_lo hrate.le
    rwa [mul_div_cancel₀ _ hrate.ne'] at hm
  have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by rw [← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-2 * κ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hκ0 : (0 : ℝ) ≤ κ := by unfold κ maxClockLogRate; norm_num
  have hspan_nn : 0 ≤ Real.exp κ - Real.exp (-κ) := by
    linarith [Real.exp_le_exp.mpr (show -κ ≤ κ by linarith)]
  have hX_hi : X t1 - X t0 ≤ (Real.exp (2 * κ) - 1) + Real.exp (2 * κ) / (1 - s_bd) := by
    rw [hA_diff]
    have h1 : (PathSample.devReading θ ω dep none t1 - PathSample.devReading θ ω dep none t0)
        - (cs t1 - cs t0) + (ch t1 - ch t0) / (1 + s)
        ≤ (Real.exp κ - Real.exp (-κ) + Real.exp κ / (1 - s_bd)) * (t1 - t0) := by
      have hrew : Real.exp κ * (t1 - t0) / (1 - s_bd) = Real.exp κ / (1 - s_bd) * (t1 - t0) := by
        ring
      linarith [hcap_d.2, hs_d.1, hdiv_hi, hrew]
    have hcoeff_nn : 0 ≤ Real.exp κ - Real.exp (-κ) + Real.exp κ / (1 - s_bd) :=
      add_nonneg hspan_nn (div_nonneg (Real.exp_pos _).le h1m_pos.le)
    calc dep.rate * ((PathSample.devReading θ ω dep none t1
              - PathSample.devReading θ ω dep none t0)
            - (cs t1 - cs t0) + (ch t1 - ch t0) / (1 + s))
        ≤ dep.rate * ((Real.exp κ - Real.exp (-κ) + Real.exp κ / (1 - s_bd)) * (t1 - t0)) :=
          mul_le_mul_of_nonneg_left h1 hrate.le
      _ = (Real.exp κ - Real.exp (-κ) + Real.exp κ / (1 - s_bd)) * (dep.rate * (t1 - t0)) := by
          ring
      _ ≤ (Real.exp κ - Real.exp (-κ) + Real.exp κ / (1 - s_bd)) * Real.exp κ :=
          mul_le_mul_of_nonneg_left hrate_hi hcoeff_nn
      _ = (Real.exp (2 * κ) - 1) + Real.exp (2 * κ) / (1 - s_bd) := by
          have hmul1 : (Real.exp κ / (1 - s_bd)) * Real.exp κ = Real.exp (2 * κ) / (1 - s_bd) := by
            rw [div_mul_eq_mul_div, he2]
          have hmul2 : (Real.exp κ - Real.exp (-κ)) * Real.exp κ = Real.exp (2 * κ) - 1 := by
            rw [sub_mul, he2, he0]
          rw [add_mul, hmul1, hmul2]
  have hX_lo : -(Real.exp (2 * κ) - 1) + Real.exp (-2 * κ) / (1 + s_bd) ≤ X t1 - X t0 := by
    rw [hA_diff]
    have hdiff_ge : -(Real.exp κ - Real.exp (-κ)) * (dep.rate * (t1 - t0))
        ≤ dep.rate * ((PathSample.devReading θ ω dep none t1
            - PathSample.devReading θ ω dep none t0) - (cs t1 - cs t0)) := by
      have h1 : -(Real.exp κ - Real.exp (-κ)) * (t1 - t0)
          ≤ (PathSample.devReading θ ω dep none t1 - PathSample.devReading θ ω dep none t0)
            - (cs t1 - cs t0) := by linarith only [hcap_d.1, hs_d.2]
      calc -(Real.exp κ - Real.exp (-κ)) * (dep.rate * (t1 - t0))
          = dep.rate * (-(Real.exp κ - Real.exp (-κ)) * (t1 - t0)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hrate.le
    have hneg_ge : -(Real.exp (2 * κ) - 1)
        ≤ -(Real.exp κ - Real.exp (-κ)) * (dep.rate * (t1 - t0)) := by
      have h1 := mul_le_mul_of_nonneg_left hrate_hi hspan_nn
      have h2 : (Real.exp κ - Real.exp (-κ)) * Real.exp κ = Real.exp (2 * κ) - 1 := by
        rw [sub_mul, he2, he0]
      linarith only [h1, h2]
    have hpos_ge : Real.exp (-2 * κ) / (1 + s_bd) ≤ dep.rate * ((ch t1 - ch t0) / (1 + s)) := by
      calc Real.exp (-2 * κ) / (1 + s_bd)
          = (Real.exp (-κ) / (1 + s_bd)) * Real.exp (-κ) := by
            rw [div_mul_eq_mul_div, hem2]
        _ ≤ (Real.exp (-κ) / (1 + s_bd)) * (dep.rate * (t1 - t0)) :=
            mul_le_mul_of_nonneg_left hrate_lo (div_nonneg (Real.exp_pos _).le h1p_pos.le)
        _ = dep.rate * (Real.exp (-κ) * (t1 - t0) / (1 + s_bd)) := by ring
        _ ≤ dep.rate * ((ch t1 - ch t0) / (1 + s)) :=
            mul_le_mul_of_nonneg_left hdiv_lo hrate.le
    have hdist : dep.rate * ((PathSample.devReading θ ω dep none t1
          - PathSample.devReading θ ω dep none t0) - (cs t1 - cs t0) + (ch t1 - ch t0) / (1 + s))
        = dep.rate * ((PathSample.devReading θ ω dep none t1
            - PathSample.devReading θ ω dep none t0) - (cs t1 - cs t0))
          + dep.rate * ((ch t1 - ch t0) / (1 + s)) := by ring
    linarith only [hdiff_ge, hneg_ge, hpos_ge, hdist]
  -- Show `2 ≤ exp(-2κ) / (1 + s_bd) + exp(2κ) / (1 - s_bd)` via AM-GM.
  have hamgm : 2 ≤ Real.exp (-2 * κ) / (1 + s_bd) + Real.exp (2 * κ) / (1 - s_bd) := by
    have hy_pos : 0 < Real.exp (2 * κ) * (1 + s_bd) := mul_pos (Real.exp_pos _) h1p_pos
    have h1m_le : 1 + s_bd ≤ 1 / (1 - s_bd) := by
      rw [le_div_iff₀ h1m_pos]; nlinarith only [sq_nonneg s_bd]
    have hmul_le : Real.exp (2 * κ) * (1 + s_bd) ≤ Real.exp (2 * κ) / (1 - s_bd) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1m_le (Real.exp_pos _).le
    have hinv : Real.exp (-2 * κ) / (1 + s_bd) = 1 / (Real.exp (2 * κ) * (1 + s_bd)) := by
      rw [show (-2 : ℝ) * κ = -(2 * κ) by ring, Real.exp_neg]
      field_simp [(Real.exp_pos (2 * κ)).ne', h1p_pos.ne']
    have hsq : 0 ≤ (Real.exp (2 * κ) * (1 + s_bd) - 1) ^ 2 / (Real.exp (2 * κ) * (1 + s_bd)) :=
      div_nonneg (sq_nonneg _) hy_pos.le
    have hident : 1 / (Real.exp (2 * κ) * (1 + s_bd)) + Real.exp (2 * κ) * (1 + s_bd) - 2
        = (Real.exp (2 * κ) * (1 + s_bd) - 1) ^ 2 / (Real.exp (2 * κ) * (1 + s_bd)) := by
      field_simp [hy_pos.ne']; ring
    linarith only [hinv, hmul_le, hsq, hident]
  rw [abs_le]
  exact ⟨by linarith only [hX_lo, hamgm], by linarith only [hX_hi]⟩

end CausalErmAndLinearX

/-! ## Section 4: Asymmetric Sample-Level Exit-Counted Clamped Mute Bound -/

section AsymmetricSampleExitClampedMute

open scoped Classical

private def exMuted (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : Prop :=
  (A k).1 ≠ some (k, (A k).2.1)

private def exXLast (X : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  match (A k).1 with | none => X k | some (_, x) => x

private def exCand (h g u : ℝ) (tgt : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) : ℕ → ℝ
  | 0 => max 0 (tgt 0)
  | j + 1 => (gapCand h g u (tgt (j + 1)) (j + 1) (A j)).1

private theorem exCand_succ (h g u : ℝ) (tgt : ℕ → ℝ)
    (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (j : ℕ) :
    exCand h g u tgt A (j + 1) = (gapCand h g u (tgt (j + 1)) (j + 1) (A j)).1 := rfl

private theorem exMuted_pos_eq {h g u : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u G tgt A) (k : ℕ)
    (hmut : exMuted A (k + 1)) : (A (k + 1)).1 = (A k).1 := by
  have hst := hr.succ k; unfold gapStep at hst; split_ifs at hst
  · exfalso; apply hmut; rw [hst]
  · rw [hst]

private theorem exCand_step_of_some {h g u : ℝ} (hu : 0 ≤ u)
    {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (_hr : GapRun h g u G tgt A) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    |exCand h g u tgt A (k + 1) - x - 1| ≤ u := by
  rw [exCand_succ]; unfold gapCand; rw [hk]; dsimp only
  rw [ite_eq_left rfl]
  unfold Unisono.Solutions.Optimal.V2.playStep Unisono.Solutions.Optimal.V2.clampPace; dsimp only
  rw [show x + 1 + max (-u) (min u ((A k).2.2 + (h * (tgt (k + 1) - x) - g * (A k).2.2))) - x - 1
      = max (-u) (min u ((A k).2.2 + (h * (tgt (k + 1) - x) - g * (A k).2.2))) by ring]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem exXLast_of_played {h g u : ℝ} (hu : 0 ≤ u)
    {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    (A k).2.1 = x := (hr.inv hu k k x hk).2.1

/-- **1-step `Ldef` bound with ZERO `M_bad` after first play (`gapRun_exit_step_Ldef`):**
whenever `(A k).1 = some (k', x')` and `k + 1` resumes from mute, `gapCand` enforces
`x(k + 1) ≥ x' + 1 + u`, so `Ldef` NEVER jumps by `M_bad` on `¬ EstBlk`! The ONLY jump is at the
unique first-ever played sample (`(A k).1 = none ∧ ¬ exMuted A (k + 1)`). -/
private theorem gapRun_exit_step_Ldef {h g u δ_X M_first_lo : ℝ} {G : ℕ → ℝ → Bool}
    {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hu0 : 0 ≤ u) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_first_lo)
    (hr : GapRun h g u G tgt A)
    (hFirstLo : ∀ k x, (A k).1 = none → (A (k + 1)).1 = some (k + 1, x) →
      X (k + 1) - x ≤ M_first_lo)
    (k : ℕ) :
    let Ldef := fun m => max 0 (X m - exXLast X A m)
    Ldef (k + 1) - Ldef k
      ≤ (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
        + (if exMuted A (k + 1) then 1 + δ_X else 0)
        + (if (A k).1 = none ∧ ¬ exMuted A (k + 1) then M_first_lo else 0) := by
  intro Ldef
  have hju_nn : 0 ≤ max 0 ((X (k + 1) - X k) - (1 + δ_X)) := le_max_left _ _
  have hf_nn : 0 ≤ (if (A k).1 = none ∧ ¬ exMuted A (k + 1) then M_first_lo else 0) := by
    split_ifs <;> linarith
  have hLk_ge0 : 0 ≤ Ldef k := le_max_left _ _
  have hLk_ge1 : X k - exXLast X A k ≤ Ldef k := le_max_right _ _
  have hX_ub : X (k + 1) - X k ≤ 1 + δ_X + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
    linarith [le_max_right (0 : ℝ) ((X (k + 1) - X k) - (1 + δ_X))]
  by_cases hmk1 : exMuted A (k + 1)
  · rw [ite_eq_left hmk1]
    have hnf : ¬ ((A k).1 = none ∧ ¬ exMuted A (k + 1)) := fun h => h.2 hmk1
    rw [ite_eq_right hnf]
    cases hAk : (A k).1 with
    | none =>
        have hA1n : (A (k + 1)).1 = none := (exMuted_pos_eq hr k hmk1).trans hAk
        have h1 : Ldef (k + 1) = 0 := by simp [Ldef, exXLast, hA1n]
        linarith
    | some px =>
        have hx_eq : exXLast X A (k + 1) = exXLast X A k := by
          unfold exXLast; rw [exMuted_pos_eq hr k hmk1, hAk]
        have h1 : Ldef (k + 1)
            ≤ Ldef k + (1 + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
          dsimp only [Ldef]; rw [hx_eq]; exact max_le (by linarith) (by linarith)
        linarith
  · rw [ite_eq_right hmk1]
    have hA1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1) := by
      dsimp only [exMuted] at hmk1; push Not at hmk1; exact hmk1
    have hx1 : exXLast X A (k + 1) = (A (k + 1)).2.1 := by unfold exXLast; rw [hA1]
    have hcand1 : (A (k + 1)).2.1 = exCand h g u tgt A (k + 1) := by
      have hst := hr.succ k; unfold gapStep at hst; split_ifs at hst
      · rw [hst]; rfl
      · exfalso; rw [hst] at hA1
        have := (hr.inv hu0 k (k + 1) (A k).2.1 hA1).1; omega
    cases hAk : (A k).1 with
    | none =>
        rw [ite_eq_left ⟨rfl, hmk1⟩]
        have hfl := hFirstLo k (A (k + 1)).2.1 hAk hA1
        have h1 : Ldef (k + 1) ≤ M_first_lo := by
          dsimp only [Ldef]; rw [hx1]; exact max_le hM0 hfl
        linarith
    | some px =>
        rcases px with ⟨k', x'⟩
        simp only [Option.some_ne_none, false_and, ↓reduceIte]
        have hxk : exXLast X A k = x' := by unfold exXLast; rw [hAk]
        by_cases hcont : k' = k
        · rcases hcont with rfl
          have hstep := (abs_le.mp (exCand_step_of_some hu0 hr hAk)).1
          have h1 : Ldef (k' + 1)
              ≤ Ldef k' + (u + δ_X) + max 0 ((X (k' + 1) - X k') - (1 + δ_X)) := by
            dsimp only [Ldef]; rw [hx1, hcand1]; exact max_le (by linarith) (by linarith)
          linarith
        · have hge : x' + 1 + u ≤ (A (k + 1)).2.1 := by
            rw [hcand1, exCand_succ]; unfold gapCand; rw [hAk]; dsimp only
            rw [ite_eq_right (by omega : k + 1 ≠ k' + 1)]; exact le_max_left _ _
          have h1 : Ldef (k + 1)
              ≤ Ldef k + (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
            dsimp only [Ldef]; rw [hx1]; exact max_le (by linarith) (by linarith)
          linarith

private theorem gapRun_exit_firstPlay_card_le {h g u : ℝ} {G : ℕ → ℝ → Bool}
    {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ} (hr : GapRun h g u G tgt A) (K : ℕ) :
    ((Finset.range K).filter fun k => (A k).1 = none ∧ ¬ exMuted A (k + 1)).card ≤ 1 := by
  have hmono : ∀ a b, a ≤ b → (A a).1 ≠ none → (A b).1 ≠ none := by
    intro a b hab hne
    induction b, hab using Nat.le_induction with
    | base => exact hne
    | succ m _ ih =>
        by_cases hm1 : exMuted A (m + 1)
        · rwa [exMuted_pos_eq hr m hm1]
        · intro hnone; exact hm1 (by unfold exMuted; rw [hnone]; simp)
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hne1 : (A (a + 1)).1 ≠ none := by
      have := ha'.2.2; dsimp only [exMuted] at this; push Not at this; rw [this]; simp
    exact hmono (a + 1) b (by omega) hne1 hb'.2.1
  · have hne1 : (A (b + 1)).1 ≠ none := by
      have := hb'.2.2; dsimp only [exMuted] at this; push Not at this; rw [this]; simp
    exact hmono (b + 1) a (by omega) hne1 ha'.2.1

private theorem gapRun_exit_mutSucc_card_le (A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ) (K : ℕ) :
    ((Finset.range K).filter fun t => exMuted A (t + 1)).card
      ≤ ((Finset.range K).filter (exMuted A)).card + 1 := by
  have hsub : ((Finset.range K).filter fun t => exMuted A (t + 1))
      ⊆ ((Finset.range K).filter fun t => t + 1 < K ∧ exMuted A (t + 1)) ∪ {K - 1} := by
    intro t ht; rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    have ht' := Finset.mem_filter.mp ht; have htr := Finset.mem_range.mp ht'.1
    by_cases hlt : t + 1 < K
    · exact Or.inl ⟨ht'.1, hlt, ht'.2⟩
    · exact Or.inr (by omega)
  have hinj : ((Finset.range K).filter fun t => t + 1 < K ∧ exMuted A (t + 1)).card
      ≤ ((Finset.range K).filter (exMuted A)).card :=
    Finset.card_le_card_of_injOn (fun t => t + 1) (fun t ht => by
      have ht' := Finset.mem_filter.mp ht
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht'.2.1, ht'.2.2⟩))
      (fun _ _ _ _ h => by dsimp only at h; omega)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.range K).filter fun t => t + 1 < K ∧ exMuted A (t + 1)) {K - 1}
  simp only [Finset.card_singleton] at h2; omega

private theorem gapRun_exit_NbadBlk_le {B_s : ℕ} (hBs : 0 < B_s) {δ_X : ℝ} {X : ℕ → ℝ}
    (GoodBlk : ℕ → Prop) (K : ℕ) :
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let JumpBlk := fun b => ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), Jump j
    let JumpEnter := fun b => 0 < b ∧ Jump (b * B_s - 1)
    let GoodBlk' := fun b => GoodBlk b ∧ ¬ JumpBlk b ∧ ¬ JumpEnter b
    let NbadBlk := ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).card
    let Njump := ((Finset.range (K + B_s)).filter Jump).card
    ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card ≤ NbadBlk + 2 * Njump := by
  intro Jump JumpBlk JumpEnter GoodBlk' NbadBlk Njump
  have hsub : ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b)
      ⊆ (((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b)
        ∪ ((Finset.range (K / B_s + 1)).filter JumpBlk))
        ∪ ((Finset.range (K / B_s + 1)).filter JumpEnter) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_union, GoodBlk'] at hb ⊢; tauto
  have hjb_le : ((Finset.range (K / B_s + 1)).filter JumpBlk).card ≤ Njump := by
    let pick : ℕ → ℕ := fun b => if h : JumpBlk b then Classical.choose h else 0
    refine Finset.card_le_card_of_injOn pick (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_)
    · have hb' := Finset.mem_filter.mp hb
      have hp := Classical.choose_spec hb'.2
      have hmem : pick b ∈ Finset.Ico (b * B_s) ((b + 1) * B_s) := by
        dsimp only [pick]; rw [dite_eq_left hb'.2]; exact hp.1
      have hjp : Jump (pick b) := by dsimp only [pick]; rw [dite_eq_left hb'.2]; exact hp.2
      have hb_le : b ≤ K / B_s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'.1)
      have hltK : pick b < K + B_s := by
        have hhi := (Finset.mem_Ico.mp hmem).2
        have hdm : (K / B_s) * B_s ≤ K := Nat.div_mul_le_self K B_s
        have hbm : b * B_s ≤ (K / B_s) * B_s := Nat.mul_le_mul_right B_s hb_le
        rw [Nat.add_mul, one_mul] at hhi; omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hjp⟩)
    · have hb₁' := (Finset.mem_filter.mp hb₁).2; have hb₂' := (Finset.mem_filter.mp hb₂).2
      have hm₁ : pick b₁ ∈ Finset.Ico (b₁ * B_s) ((b₁ + 1) * B_s) := by
        dsimp only [pick]; rw [dite_eq_left hb₁']; exact (Classical.choose_spec hb₁').1
      have hm₂ : pick b₂ ∈ Finset.Ico (b₂ * B_s) ((b₂ + 1) * B_s) := by
        dsimp only [pick]; rw [dite_eq_left hb₂']; exact (Classical.choose_spec hb₂').1
      have hd₁ : pick b₁ / B_s = b₁ := by
        have hlo := (Finset.mem_Ico.mp hm₁).1; have hhi := (Finset.mem_Ico.mp hm₁).2
        rw [Nat.add_mul, one_mul] at hhi
        have : pick b₁ = (pick b₁ - b₁ * B_s) + b₁ * B_s := by omega
        rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
      have hd₂ : pick b₂ / B_s = b₂ := by
        have hlo := (Finset.mem_Ico.mp hm₂).1; have hhi := (Finset.mem_Ico.mp hm₂).2
        rw [Nat.add_mul, one_mul] at hhi
        have : pick b₂ = (pick b₂ - b₂ * B_s) + b₂ * B_s := by omega
        rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
      rw [← hd₁, ← hd₂, heq]
  have hje_le : ((Finset.range (K / B_s + 1)).filter JumpEnter).card ≤ Njump := by
    refine Finset.card_le_card_of_injOn (fun b => b * B_s - 1) (fun b hb => ?_)
      (fun b₁ hb₁ b₂ hb₂ heq => ?_)
    · have hb' := Finset.mem_filter.mp hb
      have hb_le : b ≤ K / B_s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'.1)
      have hdm : (K / B_s) * B_s ≤ K := Nat.div_mul_le_self K B_s
      have hbm : b * B_s ≤ (K / B_s) * B_s := Nat.mul_le_mul_right B_s hb_le
      have hpos : 0 < b * B_s := Nat.mul_pos hb'.2.1 hBs
      have hlt_kb : b * B_s - 1 < K + B_s := by have := le_trans hbm hdm; omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_kb, hb'.2.2⟩)
    · have hb₁' := (Finset.mem_filter.mp hb₁).2.1; have hb₂' := (Finset.mem_filter.mp hb₂).2.1
      have hp₁ : 0 < b₁ * B_s := Nat.mul_pos hb₁' hBs
      have hp₂ : 0 < b₂ * B_s := Nat.mul_pos hb₂' hBs
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right hBs (by omega)
  have hu1 := Finset.card_union_le
    (((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b)
      ∪ ((Finset.range (K / B_s + 1)).filter JumpBlk))
    ((Finset.range (K / B_s + 1)).filter JumpEnter)
  have hu2 := Finset.card_union_le
    ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b)
    ((Finset.range (K / B_s + 1)).filter JumpBlk)
  have hc := (Finset.card_le_card hsub).trans (hu1.trans (Nat.add_le_add hu2 le_rfl))
  omega

/-- **Exit-counted `D_eff` bound (`gapRun_exit_Deff_bound_le`):**
zeroes `D_eff` on `¬ EstBlk` blocks, so `M_bad_hi + (1 - δ_X)` is charged ONLY at block exits
`0 < b ∧ ¬ EstBlk (b - 1) ∧ EstBlk b` (`NbadEstExit`), never on intra-block mute/unmute
oscillations (`NbadEstRes`)! Works for any `R_hi ≥ E_est + 1 + u`. -/
private theorem gapRun_exit_Deff_bound_le {h g u E_est R_hi δ_X M_bad_hi : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hBs : 0 < B_s) (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ1 : δ_X < 1)
    (hM0 : 0 ≤ M_bad_hi) (hR_hi : E_est + 1 + u ≤ R_hi)
    (hr : GapRun h g u G tgt A)
    (EstBlk : ℕ → Prop) (Mhi : Finset ℕ) (K : ℕ)
    (hMhi_sub : Mhi ⊆ Finset.range K)
    (hMhi_gt : ∀ k ∈ Mhi, 0 < k ∧ EstBlk (k / B_s) ∧ exMuted A k
      ∧ (A (k - 1)).1 ≠ none ∧ X k + R_hi < exXLast X A (k - 1) + 1 + u)
    (hX_nn : ∀ k, EstBlk (k / B_s) → 0 ≤ X k + E_est)
    (hEst_upper : ∀ k, EstBlk (k / B_s) →
      ∀ k' x', (A (k - 1)).1 = some (k', x') → tgt k ≤ max (x' + 1 + u) (X k + E_est))
    (hEst_none : ∀ k, EstBlk (k / B_s) → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hBadHi : ∀ k, EstBlk (k / B_s) → exXLast X A k + (1 + u) - (X k + R_hi) ≤ M_bad_hi) :
    let D0 := if EstBlk 0 then max 0 (exXLast X A 0 + (1 + u) - (X 0 + R_hi)) else 0
    let NbadEstExit := ((Finset.range (K / B_s + 1)).filter fun b =>
      0 < b ∧ ¬ EstBlk (b - 1) ∧ EstBlk b).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    (1 - δ_X) * (Mhi.card : ℝ)
      ≤ D0 + (u + δ_X) * (K : ℝ) + sumJumpDown
        + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ) := by
  intro D0 NbadEstExit sumJumpDown
  set D := fun k => max 0 (exXLast X A k + (1 + u) - (X k + R_hi))
  set Deff := fun k => if EstBlk (k / B_s) then D k else 0
  have hDeff_nn : ∀ k, 0 ≤ Deff k := fun k => by
    dsimp only [Deff]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hstep : ∀ k ∈ Finset.range K,
      (if k + 1 ∈ Mhi then 1 - δ_X else 0)
        ≤ Deff k - Deff (k + 1) + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k))
          + (if ¬ EstBlk (k / B_s) ∧ EstBlk ((k + 1) / B_s)
              then M_bad_hi + (1 - δ_X) else 0) := by
    intro k _
    have hjd_nn : 0 ≤ max 0 ((1 - δ_X) - (X (k + 1) - X k)) := le_max_left _ _
    have hbe_nn : 0 ≤ (if ¬ EstBlk (k / B_s) ∧ EstBlk ((k + 1) / B_s)
        then M_bad_hi + (1 - δ_X) else 0) := by split_ifs <;> linarith
    have hX_lb : 1 - δ_X - max 0 ((1 - δ_X) - (X (k + 1) - X k)) ≤ X (k + 1) - X k := by
      linarith [le_max_right (0 : ℝ) ((1 - δ_X) - (X (k + 1) - X k))]
    by_cases hEk1 : EstBlk ((k + 1) / B_s)
    · by_cases hEk : EstBlk (k / B_s)
      · have hDk_eq : Deff k = D k := by dsimp only [Deff]; rw [ite_eq_left hEk]
        have hDk1_eq : Deff (k + 1) = D (k + 1) := by dsimp only [Deff]; rw [ite_eq_left hEk1]
        have hnf : ¬ (¬ EstBlk (k / B_s) ∧ EstBlk ((k + 1) / B_s)) := fun h => h.1 hEk
        rw [hDk_eq, hDk1_eq, ite_eq_right hnf]
        have hDk_ge0 : 0 ≤ D k := le_max_left _ _
        have hDk_ge1 : exXLast X A k + (1 + u) - (X k + R_hi) ≤ D k := le_max_right _ _
        by_cases hmk1 : exMuted A (k + 1)
        · cases hAk : (A k).1 with
          | none =>
              have hA1n : (A (k + 1)).1 = none := (exMuted_pos_eq hr k hmk1).trans hAk
              have hnot_hi : k + 1 ∉ Mhi := fun hh =>
                (hMhi_gt (k + 1) hh).2.2.2.1 (by simpa using hAk)
              rw [ite_eq_right hnot_hi]
              have h0k : D k = 0 := by
                dsimp only [D, exXLast]; rw [hAk]; exact max_eq_left (by linarith)
              have h0k1 : D (k + 1) = 0 := by
                dsimp only [D, exXLast]; rw [hA1n]; exact max_eq_left (by linarith)
              linarith
          | some px =>
              have hx_eq : exXLast X A (k + 1) = exXLast X A k := by
                unfold exXLast; rw [exMuted_pos_eq hr k hmk1, hAk]
              by_cases hhi1 : k + 1 ∈ Mhi
              · rw [ite_eq_left hhi1]
                have hgt := (hMhi_gt (k + 1) hhi1).2.2.2.2
                rw [Nat.add_sub_cancel] at hgt
                have hDk1 : D (k + 1) = exXLast X A k + (1 + u) - (X (k + 1) + R_hi) := by
                  dsimp only [D]; rw [hx_eq]; exact max_eq_right (by linarith)
                rw [hDk1]; linarith
              · rw [ite_eq_right hhi1]
                have hDk1_le : D (k + 1) ≤ D k + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
                  dsimp only [D]; rw [hx_eq]; exact max_le (by linarith) (by linarith)
                linarith
        · have hnot_hi : k + 1 ∉ Mhi := fun hh => hmk1 (hMhi_gt (k + 1) hh).2.2.1
          rw [ite_eq_right hnot_hi]
          have hA1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1) := by
            dsimp only [exMuted] at hmk1; push Not at hmk1; exact hmk1
          have hx1 : exXLast X A (k + 1) = (A (k + 1)).2.1 := by unfold exXLast; rw [hA1]
          have hcand1 : (A (k + 1)).2.1 = exCand h g u tgt A (k + 1) := by
            have hst := hr.succ k; unfold gapStep at hst; split_ifs at hst
            · rw [hst]; rfl
            · exfalso; rw [hst] at hA1
              have := (hr.inv hu0 k (k + 1) (A k).2.1 hA1).1; omega
          by_cases hmk : exMuted A k
          · by_cases hle_x : (A (k + 1)).2.1 ≤ exXLast X A k + 1 + u
            · have hDk1_le : D (k + 1)
                  ≤ D k + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
                dsimp only [D]; rw [hx1]; exact max_le (by linarith) (by linarith)
              linarith
            · push Not at hle_x
              have hA1_eq : (A (k + 1)).2.1 = max 0 (tgt (k + 1)) := by
                rw [hcand1, exCand_succ]; unfold gapCand
                cases hAk : (A k).1 with
                | none => rfl
                | some px =>
                    rcases px with ⟨k', x'⟩
                    have hne : k + 1 ≠ k' + 1 := fun he => hmk (by
                      have : k' = k := by omega
                      subst this; rw [hAk, exXLast_of_played hu0 hr hAk])
                    dsimp only; rw [ite_eq_right hne]
                    have hx' : exXLast X A k = x' := by unfold exXLast; rw [hAk]
                    rw [hcand1, exCand_succ] at hle_x; unfold gapCand at hle_x
                    rw [hAk] at hle_x; dsimp only at hle_x; rw [ite_eq_right hne] at hle_x
                    rw [hx'] at hle_x
                    by_contra hne_max
                    have hlt : max 0 (tgt (k + 1)) ≤ x' + 1 + u := by
                      by_contra hgt; push Not at hgt
                      exact hne_max (max_eq_right hgt.le)
                    rw [max_eq_left hlt] at hle_x; linarith
              have ht_le : max 0 (tgt (k + 1)) ≤ X (k + 1) + E_est := by
                cases hAk : (A k).1 with
                | none =>
                    have he := hEst_none (k + 1) hEk1 (by simpa using hAk)
                    rw [max_eq_right he.1]; linarith [(abs_le.mp he.2).2]
                | some px =>
                    rcases px with ⟨k', x'⟩
                    have hup := hEst_upper (k + 1) hEk1 k' x' (by simpa using hAk)
                    have hx' : exXLast X A k = x' := by unfold exXLast; rw [hAk]
                    have hlt_x : x' + 1 + u < max 0 (tgt (k + 1)) := by linarith
                    by_cases ht0 : 0 ≤ tgt (k + 1)
                    · rw [max_eq_right ht0] at hlt_x ⊢
                      rcases le_total (x' + 1 + u) (X (k + 1) + E_est) with hle' | hgt'
                      · rw [max_eq_right hle'] at hup; exact hup
                      · rw [max_eq_left hgt'] at hup; linarith
                    · push Not at ht0
                      rw [max_eq_left ht0.le]; exact hX_nn (k + 1) hEk1
              have hDk1_eq : D (k + 1) = 0 := by
                dsimp only [D]; rw [hx1, hA1_eq]; exact max_eq_left (by linarith)
              linarith
          · have hAk : (A k).1 = some (k, (A k).2.1) := by
              dsimp only [exMuted] at hmk; push Not at hmk; exact hmk
            have hxk : exXLast X A k = (A k).2.1 := by unfold exXLast; rw [hAk]
            have hstep := (abs_le.mp (exCand_step_of_some hu0 hr hAk)).2
            have hDk1_le : D (k + 1)
                ≤ D k + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
              dsimp only [D]; rw [hx1, hcand1]; exact max_le (by linarith) (by linarith)
            linarith
      · have hDk_eq : Deff k = 0 := by dsimp only [Deff]; rw [ite_eq_right hEk]
        have hDk1_eq : Deff (k + 1) = D (k + 1) := by dsimp only [Deff]; rw [ite_eq_left hEk1]
        have hD1_le : D (k + 1) ≤ M_bad_hi := max_le hM0 (hBadHi (k + 1) hEk1)
        by_cases hhi1 : k + 1 ∈ Mhi
        · rw [ite_eq_left hhi1, hDk_eq, hDk1_eq, ite_eq_left ⟨hEk, hEk1⟩]; linarith
        · rw [ite_eq_right hhi1, hDk_eq, hDk1_eq, ite_eq_left ⟨hEk, hEk1⟩]; linarith
    · have hnot_hi : k + 1 ∉ Mhi := fun hh => hEk1 (hMhi_gt (k + 1) hh).2.1
      have hDk1_eq : Deff (k + 1) = 0 := by dsimp only [Deff]; rw [ite_eq_right hEk1]
      have hnf : ¬ (¬ EstBlk (k / B_s) ∧ EstBlk ((k + 1) / B_s)) := fun h => hEk1 h.2
      rw [ite_eq_right hnot_hi, hDk1_eq, ite_eq_right hnf]
      have := hDeff_nn k; linarith
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ k ∈ Finset.range K, (Deff k - Deff (k + 1)) = Deff 0 - Deff K := by
    have := Finset.sum_range_sub (fun k => -Deff k) K; simp only [neg_sub_neg] at this; exact this
  have hDK_nn : 0 ≤ Deff K := hDeff_nn K
  have hD0_eq : Deff 0 = D0 := by simp [Deff, D0, D]
  have hMhi_sum : ∑ k ∈ Finset.range K, (if k + 1 ∈ Mhi then 1 - δ_X else 0)
      = (Mhi.card : ℝ) * (1 - δ_X) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    congr 1; exact_mod_cast (by
      refine Finset.card_bij (fun k _ => k + 1)
        (fun k hk => (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ?_)
      have hm_pos := (hMhi_gt m hm).1
      have hm_lt := Finset.mem_range.mp (hMhi_sub hm)
      exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rwa [Nat.sub_add_cancel hm_pos]⟩, Nat.sub_add_cancel hm_pos⟩)
  have hexit_card : ((Finset.range K).filter fun k =>
      ¬ EstBlk (k / B_s) ∧ EstBlk ((k + 1) / B_s)).card ≤ NbadEstExit := by
    have hdiv_step : ∀ k, ¬ EstBlk (k / B_s) → EstBlk ((k + 1) / B_s) →
        0 < (k + 1) / B_s ∧ (k + 1) / B_s - 1 = k / B_s ∧ k + 1 = ((k + 1) / B_s) * B_s := by
      intro k hne he
      have hne_div : k / B_s ≠ (k + 1) / B_s := fun h => hne (h ▸ he)
      have h1 := Nat.div_add_mod k B_s; have h2 := Nat.mod_lt k hBs
      have h3 := Nat.div_add_mod (k + 1) B_s; have h4 := Nat.mod_lt (k + 1) hBs
      have hle : k / B_s ≤ (k + 1) / B_s := Nat.div_le_div_right (Nat.le_succ k)
      have hlt : k / B_s < (k + 1) / B_s := lt_of_le_of_ne hle hne_div
      have hq : (k + 1) / B_s = k / B_s + 1 := by
        have hle1 : (k + 1) / B_s ≤ k / B_s + 1 := by
          have : k + 1 < (k / B_s + 2) * B_s := by
            rw [Nat.add_mul, Nat.mul_comm] at *; nlinarith
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hBs).mpr this)
        omega
      refine ⟨hq ▸ Nat.succ_pos _, hq ▸ Nat.add_sub_cancel _ 1, ?_⟩
      rw [hq, Nat.add_mul, one_mul]
      have hge : (k / B_s + 1) * B_s ≤ k + 1 := by
        rw [← hq]; exact Nat.div_mul_le_self (k + 1) B_s
      rw [Nat.add_mul, one_mul] at hge
      rw [Nat.mul_comm] at h1; omega
    refine Finset.card_le_card_of_injOn (fun k => (k + 1) / B_s) (fun k hk => ?_)
      (fun k₁ hk₁ k₂ hk₂ heq => ?_)
    · have hk' := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hk'.1
      obtain ⟨hpos, hsub, _⟩ := hdiv_step k hk'.2.1 hk'.2.2
      have hle : (k + 1) / B_s ≤ K / B_s := Nat.div_le_div_right hkr
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        hpos, ?_, hk'.2.2⟩)
      · dsimp only; omega
      · dsimp only; rw [hsub]; exact hk'.2.1
    · have hk₁' := (Finset.mem_filter.mp hk₁).2; have hk₂' := (Finset.mem_filter.mp hk₂).2
      have he1 := (hdiv_step k₁ hk₁'.1 hk₁'.2).2.2
      have he2 := (hdiv_step k₂ hk₂'.1 hk₂'.2).2.2
      dsimp only at heq; rw [heq] at he1; omega
  have hexit_sum : ∑ k ∈ Finset.range K,
      (if ¬ EstBlk (k / B_s) ∧ EstBlk ((k + 1) / B_s) then M_bad_hi + (1 - δ_X) else 0)
      ≤ (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hexit_card) (by linarith)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [hMhi_sum, htel, hD0_eq] at hsum
  have h1 : (K : ℝ) * (u + δ_X) = (u + δ_X) * (K : ℝ) := mul_comm _ _
  have h2 : (Mhi.card : ℝ) * (1 - δ_X) = (1 - δ_X) * (Mhi.card : ℝ) := mul_comm _ _
  linarith

private theorem gapRun_exit_Mlo_bound_le {h g u E_est R_lo δ_X M_first_lo : ℝ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hu0 : 0 ≤ u) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_first_lo)
    (hr : GapRun h g u G tgt A)
    (Mlo' : Finset ℕ) (K : ℕ)
    (hMlo'_sub : Mlo' ⊆ Finset.range K)
    (hMlo'_drop : ∀ k ∈ Mlo',
      R_lo - E_est - 1 - u
        ≤ max 0 (X k - exXLast X A k) - max 0 (X (k + 1) - exXLast X A (k + 1)))
    (hFirstLo : ∀ k x, (A k).1 = none → (A (k + 1)).1 = some (k + 1, x) →
      X (k + 1) - x ≤ M_first_lo) :
    let L0 := max 0 (X 0 - exXLast X A 0)
    let Nmut := ((Finset.range K).filter (exMuted A)).card
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    (R_lo - E_est - 1 - u) * (Mlo'.card : ℝ)
      ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) + M_first_lo := by
  intro L0 Nmut sumJumpUp
  set Ldef := fun m => max 0 (X m - exXLast X A m)
  have hstep : ∀ k ∈ Finset.range K,
      (if k ∈ Mlo' then R_lo - E_est - 1 - u else 0)
        ≤ Ldef k - Ldef (k + 1) + (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
          + (if exMuted A (k + 1) then 1 + δ_X else 0)
          + (if (A k).1 = none ∧ ¬ exMuted A (k + 1) then M_first_lo else 0) := by
    intro k _
    by_cases hmlo : k ∈ Mlo'
    · rw [ite_eq_left hmlo]
      have hd := hMlo'_drop k hmlo
      have h1 : 0 ≤ max 0 ((X (k + 1) - X k) - (1 + δ_X)) := le_max_left _ _
      have h2 : 0 ≤ (if exMuted A (k + 1) then 1 + δ_X else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if (A k).1 = none ∧ ¬ exMuted A (k + 1) then M_first_lo else 0) := by
        split_ifs <;> linarith
      dsimp only [Ldef]; linarith
    · rw [ite_eq_right hmlo]
      have hst := gapRun_exit_step_Ldef hu0 hδ0 hM0 hr hFirstLo k
      dsimp only at hst; linarith
  have hL_sum := Finset.sum_le_sum hstep
  have hMlo'_sum : ∑ k ∈ Finset.range K, (if k ∈ Mlo' then R_lo - E_est - 1 - u else 0)
      = (Mlo'.card : ℝ) * (R_lo - E_est - 1 - u) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hMlo'_sub]
  have hL_tel : ∑ k ∈ Finset.range K, (Ldef k - Ldef (k + 1)) = Ldef 0 - Ldef K := by
    have := Finset.sum_range_sub (fun k => -Ldef k) K; simp only [neg_sub_neg] at this; exact this
  have hLK_nn : 0 ≤ Ldef K := le_max_left _ _
  have hmut_sum : ∑ k ∈ Finset.range K, (if exMuted A (k + 1) then 1 + δ_X else 0)
      ≤ (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (gapRun_exit_mutSucc_card_le A K))
      (by linarith)
  have hfp_sum : ∑ k ∈ Finset.range K,
      (if (A k).1 = none ∧ ¬ exMuted A (k + 1) then M_first_lo else 0) ≤ M_first_lo := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    have h1 : (((Finset.range K).filter fun k =>
        (A k).1 = none ∧ ¬ exMuted A (k + 1)).card : ℝ) ≤ 1 := by
      exact_mod_cast gapRun_exit_firstPlay_card_le hr K
    nlinarith only [h1, hM0]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hL_sum
  rw [hMlo'_sum, hL_tel] at hL_sum
  have h1 : (K : ℝ) * (u + δ_X) = (u + δ_X) * (K : ℝ) := mul_comm _ _
  have h2 : (Mlo'.card : ℝ) * (R_lo - E_est - 1 - u) = (R_lo - E_est - 1 - u) * (Mlo'.card : ℝ) :=
    mul_comm _ _
  linarith

private theorem sum_disjoint_drop_ex {K : ℕ} (f s : ℕ → ℝ) (hf_nn : 0 ≤ f K)
    (hs_nn : ∀ t < K, 0 ≤ s t) (hstep : ∀ t < K, f (t + 1) - f t ≤ s t)
    {M : ℕ} (a b : Fin M → ℕ)
    (hab : ∀ i, a i ≤ b i) (hbK : ∀ i, b i ≤ K)
    (hord : ∀ i j : Fin M, i < j → b i ≤ a j) :
    ∑ i : Fin M, (f (a i) - f (b i)) ≤ f 0 + ∑ t ∈ Finset.range K, s t := by
  have htel : ∀ p q, p ≤ q → f p - f q = ∑ t ∈ Finset.Ico p q, (f t - f (t + 1)) := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
      (fun i => Finset.Ico (a i) (b i)) := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t hti htj
    have hi := Finset.mem_Ico.mp hti; have hj := Finset.mem_Ico.mp htj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hord i j hlt; omega
    · have := hord j i hlt; omega
  let U := Finset.univ.biUnion fun i : Fin M => Finset.Ico (a i) (b i)
  have hU_sub : U ⊆ Finset.range K := by
    intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (hbK i))
  have hsum_U : ∑ i : Fin M, (f (a i) - f (b i)) = ∑ t ∈ U, (f t - f (t + 1)) := by
    rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ => htel (a i) (b i) (hab i)
  have hfull : f 0 - f K = ∑ t ∈ Finset.range K, (f t - f (t + 1)) := by
    simpa [Nat.Ico_zero_eq_range] using htel 0 K (Nat.zero_le K)
  have hsplit := Finset.sum_sdiff hU_sub (f := fun t => f t - f (t + 1))
  have hcomp : ∑ t ∈ Finset.range K \ U, (f (t + 1) - f t) ≤ ∑ t ∈ Finset.range K, s t := by
    calc ∑ t ∈ Finset.range K \ U, (f (t + 1) - f t)
        ≤ ∑ t ∈ Finset.range K \ U, s t :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1)
      _ ≤ ∑ t ∈ Finset.range K, s t :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun t ht _ => hs_nn t (Finset.mem_range.mp ht)
  have hneg : ∑ t ∈ Finset.range K \ U, (f t - f (t + 1))
      = - ∑ t ∈ Finset.range K \ U, (f (t + 1) - f t) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
  linarith

private theorem gapRun_exit_Bclamp_card_le {h g u E_est δ_X M_first_lo cap : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hBs : 0 < B_s) (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_first_lo)
    (hcap_pos : 0 < cap - 2 * E_est - (B_s : ℝ) * (1 + u + δ_X))
    (hr : GapRun h g u G tgt A)
    (EstBlk : ℕ → Prop)
    (hEst_unclamp : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      ((k / B_s) = 0 ∨ exMuted A ((k / B_s) * B_s - 1)) → X k - E_est ≤ tgt k)
    (hEst_mid : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      0 < k / B_s → ¬ exMuted A ((k / B_s) * B_s - 1) →
      min ((A ((k / B_s) * B_s - 1)).2.1 + 1 + ((k - (k / B_s) * B_s : ℕ) : ℝ) + cap)
        (X k - E_est) ≤ tgt k)
    (hFirstLo : ∀ k x, (A k).1 = none → (A (k + 1)).1 = some (k + 1, x) →
      X (k + 1) - x ≤ M_first_lo)
    (K : ℕ) :
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let JumpBlk := fun b => ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), Jump j
    let capEff := cap - E_est - (B_s : ℝ) * (1 + u + δ_X)
    let B_clamp := (Finset.range (K / B_s + 1)).filter fun b =>
      EstBlk b ∧ ¬ JumpBlk b ∧ 0 < b ∧ ¬ exMuted A (b * B_s - 1)
        ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), exMuted A k)
        ∧ capEff < X (b * B_s - 1) - (A (b * B_s - 1)).2.1
    let NbadEstExit := ((Finset.range (K / B_s + 1)).filter fun b =>
      0 < b ∧ ¬ EstBlk (b - 1) ∧ EstBlk b).card
    let Njump := ((Finset.range (K + B_s)).filter Jump).card
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    let Nmut := ((Finset.range K).filter (exMuted A)).card
    let L0 := max 0 (X 0 - exXLast X A 0)
    (capEff - E_est) * ((B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ))
      ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) + M_first_lo := by
  intro Jump JumpBlk capEff B_clamp NbadEstExit Njump sumJumpUp Nmut L0
  have hB_spec : ∀ {b}, b ∈ B_clamp →
      b ∈ Finset.range (K / B_s + 1) ∧ EstBlk b ∧ ¬ JumpBlk b ∧ 0 < b
        ∧ ¬ exMuted A (b * B_s - 1)
        ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), exMuted A k)
        ∧ capEff < X (b * B_s - 1) - (A (b * B_s - 1)).2.1 := fun hb => by
    simpa only [B_clamp, Finset.mem_filter] using hb
  set Ldef := fun m => max 0 (X m - exXLast X A m)
  set s := fun k => (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
    + (if exMuted A (k + 1) then 1 + δ_X else 0)
    + (if (A k).1 = none ∧ ¬ exMuted A (k + 1) then M_first_lo else 0)
  have hs_nn : ∀ t < K, 0 ≤ s t := fun t _ => by
    dsimp only [s]
    have h1 : 0 ≤ max 0 ((X (t + 1) - X t) - (1 + δ_X)) := le_max_left _ _
    have h2 : 0 ≤ (if exMuted A (t + 1) then 1 + δ_X else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if (A t).1 = none ∧ ¬ exMuted A (t + 1) then M_first_lo else 0) := by
      split_ifs <;> linarith
    linarith
  have hstep : ∀ t < K, Ldef (t + 1) - Ldef t ≤ s t := fun t _ =>
    gapRun_exit_step_Ldef hu0 hδ0 hM0 hr hFirstLo t
  have hsum_s : ∑ t ∈ Finset.range K, s t
      ≤ (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) + M_first_lo := by
    have hmut_sum : ∑ t ∈ Finset.range K, (if exMuted A (t + 1) then 1 + δ_X else 0)
        ≤ (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (gapRun_exit_mutSucc_card_le A K))
        (by linarith)
    have hfp_sum : ∑ t ∈ Finset.range K,
        (if (A t).1 = none ∧ ¬ exMuted A (t + 1) then M_first_lo else 0) ≤ M_first_lo := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      have h1 : (((Finset.range K).filter fun k =>
          (A k).1 = none ∧ ¬ exMuted A (k + 1)).card : ℝ) ≤ 1 := by
        exact_mod_cast gapRun_exit_firstPlay_card_le hr K
      nlinarith only [h1, hM0]
    simp only [s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (K : ℝ) * (u + δ_X) = (u + δ_X) * (K : ℝ) := mul_comm _ _
    linarith
  by_cases hcard1 : B_clamp.card ≤ 1
  · have hle0 : (B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ) ≤ 0 := by
      have h1 : (B_clamp.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      have h2 : (0 : ℝ) ≤ NbadEstExit := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ Njump := Nat.cast_nonneg _
      linarith
    have hprod_le : (capEff - E_est)
        * ((B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by dsimp only [capEff]; linarith) hle0
    have hrhs_nn : 0 ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp
        + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) + M_first_lo := by
      have h0 : 0 ≤ L0 := le_max_left _ _
      have h1 : 0 ≤ sumJumpUp := Finset.sum_nonneg fun _ _ => le_max_left _ _
      have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (Nmut + 1 : ℕ) := Nat.cast_nonneg _
      nlinarith only [h0, h1, h2, h3, hu0, hδ0, hM0]
    linarith
  · push Not at hcard1
    let emb := B_clamp.orderEmbOfFin rfl
    set M := B_clamp.card - 1
    let bAt : Fin M → ℕ := fun i => emb ⟨i.1, by omega⟩
    let bNext : Fin M → ℕ := fun i => emb ⟨i.1 + 1, by omega⟩
    have hb_mem : ∀ i : Fin M, bAt i ∈ B_clamp := fun i => Finset.orderEmbOfFin_mem B_clamp rfl _
    have hbNext_mem : ∀ i : Fin M, bNext i ∈ B_clamp := fun i =>
      Finset.orderEmbOfFin_mem B_clamp rfl _
    have hb_lt_next : ∀ i : Fin M, bAt i < bNext i := fun i => emb.strictMono (by simp)
    have hb_mono : ∀ i j : Fin M, i < j → bNext i ≤ bAt j := fun i j hij =>
      emb.monotone (show (⟨i.1 + 1, by omega⟩ : Fin B_clamp.card) ≤ ⟨j.1, by omega⟩ by
        exact Nat.succ_le_of_lt hij)
    have hb_pos : ∀ i : Fin M, 0 < bAt i := fun i => (hB_spec (hb_mem i)).2.2.2.1
    have hbNext_pos : ∀ i : Fin M, 0 < bNext i := fun i => (hB_spec (hbNext_mem i)).2.2.2.1
    have hbNext_play : ∀ i : Fin M, ¬ exMuted A (bNext i * B_s - 1) := fun i =>
      (hB_spec (hbNext_mem i)).2.2.2.2.1
    have hex_k : ∀ i : Fin M,
        ∃ k, k ∈ Finset.Ico (bAt i * B_s) (min K ((bAt i + 1) * B_s)) ∧ exMuted A k :=
      fun i => (hB_spec (hb_mem i)).2.2.2.2.2.1
    have hbNext_ltK : ∀ i : Fin M, bNext i * B_s - 1 < K := fun i => by
      obtain ⟨k', hk', _⟩ := (hB_spec (hbNext_mem i)).2.2.2.2.2.1
      have h1 := (Finset.mem_Ico.mp hk').1
      have h2 := (Finset.mem_Ico.mp hk').2
      have h3 : k' < K := lt_of_lt_of_le h2 (min_le_left _ _)
      have h4 : 0 < bNext i * B_s := Nat.mul_pos (hbNext_pos i) hBs
      omega
    let kMin : Fin M → ℕ := fun i => Nat.find (hex_k i)
    have hkMin_spec : ∀ i : Fin M,
        kMin i ∈ Finset.Ico (bAt i * B_s) (min K ((bAt i + 1) * B_s)) ∧ exMuted A (kMin i) :=
      fun i => Nat.find_spec (hex_k i)
    have hex_m' : ∀ i : Fin M, ∃ m, kMin i < m ∧ m ≤ bNext i * B_s - 1 ∧ ¬ exMuted A m := by
      intro i
      have hk_hi : kMin i < (bAt i + 1) * B_s :=
        lt_of_lt_of_le (Finset.mem_Ico.mp (hkMin_spec i).1).2 (min_le_right _ _)
      have hbn : (bAt i + 1) * B_s ≤ bNext i * B_s := Nat.mul_le_mul_right B_s (hb_lt_next i)
      have hne : kMin i ≠ bNext i * B_s - 1 := fun heq => hbNext_play i (heq ▸ (hkMin_spec i).2)
      exact ⟨bNext i * B_s - 1, by omega, le_rfl, hbNext_play i⟩
    let mMin : Fin M → ℕ := fun i => Nat.find (hex_m' i)
    have hmMin_spec : ∀ i : Fin M,
        kMin i < mMin i ∧ mMin i ≤ bNext i * B_s - 1 ∧ ¬ exMuted A (mMin i) :=
      fun i => Nat.find_spec (hex_m' i)
    have hmMin_prev_muted : ∀ i : Fin M, exMuted A (mMin i - 1) := fun i => by
      by_cases heq : mMin i - 1 = kMin i
      · exact heq ▸ (hkMin_spec i).2
      · by_contra hnm
        have hlt1 : mMin i - 1 < mMin i := by have := (hmMin_spec i).1; omega
        have hgt : kMin i < mMin i - 1 := by have := (hmMin_spec i).1; omega
        have hle : mMin i - 1 ≤ bNext i * B_s - 1 := by have := (hmMin_spec i).2.1; omega
        exact Nat.find_min (hex_m' i) hlt1 ⟨hgt, hle, hnm⟩
    have hmMin_all_muted : ∀ i : Fin M, ∀ j, kMin i ≤ j → j < mMin i → exMuted A j := by
      intro i j hj1 hj2
      by_cases heq : j = kMin i
      · exact heq ▸ (hkMin_spec i).2
      · by_contra hnm
        have hle : j ≤ bNext i * B_s - 1 := by have := (hmMin_spec i).2.1; omega
        exact Nat.find_min (hex_m' i) hj2 ⟨by omega, hle, hnm⟩
    let Igood : Finset (Fin M) := Finset.univ.filter fun i =>
      EstBlk (mMin i / B_s) ∧ ¬ JumpBlk (mMin i / B_s) ∧ ¬ Jump (bAt i * B_s - 1)
    have hbad_card : (Finset.univ \ Igood).card ≤ NbadEstExit + 2 * Njump := by
      have hsub : Finset.univ \ Igood
          ⊆ ((Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s))
            ∪ (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s)))
            ∪ (Finset.univ.filter fun i : Fin M => Jump (bAt i * B_s - 1)) := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_union, Igood] at hi ⊢
        tauto
      have hblk_strict : StrictMono (fun i : Fin M => mMin i / B_s) := fun i j hij => by
        have h1 : mMin i < bNext i * B_s := by
          have := (hmMin_spec i).2.1; have := Nat.mul_pos (hbNext_pos i) hBs; omega
        have h2 : mMin i / B_s < bNext i := (Nat.div_lt_iff_lt_mul hBs).mpr h1
        have h3 : bNext i ≤ bAt j := hb_mono i j hij
        have h4 : bAt j * B_s ≤ mMin j := by
          have := (Finset.mem_Ico.mp (hkMin_spec j).1).1; have := (hmMin_spec j).1; omega
        have h5 : bAt j ≤ mMin j / B_s := (Nat.le_div_iff_mul_le hBs).mpr h4
        dsimp only; omega
      have h1_le : (Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s)).card
          ≤ NbadEstExit := by
        have hex_e : ∀ i : Fin M, ∃ e, mMin i / B_s < e ∧ EstBlk e := fun i => by
          have h1 : mMin i < bNext i * B_s := by
            have := (hmMin_spec i).2.1; have := Nat.mul_pos (hbNext_pos i) hBs; omega
          exact ⟨bNext i, (Nat.div_lt_iff_lt_mul hBs).mpr h1, (hB_spec (hbNext_mem i)).2.1⟩
        let ePick : Fin M → ℕ := fun i => Nat.find (hex_e i)
        have hePick_gt : ∀ i : Fin M, mMin i / B_s < ePick i := fun i =>
          (Nat.find_spec (hex_e i)).1
        have hePick_est : ∀ i : Fin M, EstBlk (ePick i) := fun i =>
          (Nat.find_spec (hex_e i)).2
        have hePick_le : ∀ i : Fin M, ePick i ≤ bNext i := fun i => by
          have h1 : mMin i < bNext i * B_s := by
            have := (hmMin_spec i).2.1; have := Nat.mul_pos (hbNext_pos i) hBs; omega
          exact Nat.find_min' (hex_e i) ⟨(Nat.div_lt_iff_lt_mul hBs).mpr h1,
            (hB_spec (hbNext_mem i)).2.1⟩
        have hePick_strict : StrictMono ePick := fun i j hij => by
          have h1 : ePick i ≤ bNext i := hePick_le i
          have h2 : bNext i ≤ bAt j := hb_mono i j hij
          have h3 : bAt j * B_s ≤ mMin j := by
            have := (Finset.mem_Ico.mp (hkMin_spec j).1).1; have := (hmMin_spec j).1; omega
          have h4 : bAt j ≤ mMin j / B_s := (Nat.le_div_iff_mul_le hBs).mpr h3
          have h5 : mMin j / B_s < ePick j := hePick_gt j
          omega
        refine Finset.card_le_card_of_injOn ePick (fun i hi => ?_)
          (fun i₁ _ i₂ _ heq => hePick_strict.injective heq)
        have hi' := (Finset.mem_filter.mp hi).2
        have hlt_r : ePick i < K / B_s + 1 :=
          lt_of_le_of_lt (hePick_le i) (Finset.mem_range.mp (hB_spec (hbNext_mem i)).1)
        have hpos_e : 0 < ePick i := Nat.lt_of_le_of_lt (Nat.zero_le _) (hePick_gt i)
        have hprev_neg : ¬ EstBlk (ePick i - 1) := by
          by_cases hEq : ePick i - 1 = mMin i / B_s
          · rwa [hEq]
          · intro he
            have hlt1 : ePick i - 1 < ePick i := by omega
            have hgt1 : mMin i / B_s < ePick i - 1 := by have := hePick_gt i; omega
            exact Nat.find_min (hex_e i) hlt1 ⟨hgt1, he⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hlt_r, hpos_e, hprev_neg, hePick_est i⟩)
      have h2_le : (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s)).card ≤ Njump := by
        let pick : Fin M → ℕ := fun i =>
          if h : JumpBlk (mMin i / B_s) then Classical.choose h else 0
        refine Finset.card_le_card_of_injOn pick (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
        · have hi' := (Finset.mem_filter.mp hi).2
          have hp := Classical.choose_spec hi'
          have hmem : pick i ∈ Finset.Ico ((mMin i / B_s) * B_s) ((mMin i / B_s + 1) * B_s) := by
            dsimp only [pick]; rw [dite_eq_left hi']; exact hp.1
          have hjp : Jump (pick i) := by dsimp only [pick]; rw [dite_eq_left hi']; exact hp.2
          have hltK : mMin i < K := lt_of_le_of_lt (hmMin_spec i).2.1 (hbNext_ltK i)
          have hltKB : pick i < K + B_s := by
            have hhi := (Finset.mem_Ico.mp hmem).2
            have hdm := Nat.div_mul_le_self (mMin i) B_s
            rw [Nat.add_mul, one_mul] at hhi; omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltKB, hjp⟩)
        · have hi₁' := (Finset.mem_filter.mp hi₁).2; have hi₂' := (Finset.mem_filter.mp hi₂).2
          have hm₁ : pick i₁ ∈ Finset.Ico ((mMin i₁ / B_s) * B_s) ((mMin i₁ / B_s + 1) * B_s) := by
            dsimp only [pick]; rw [dite_eq_left hi₁']; exact (Classical.choose_spec hi₁').1
          have hm₂ : pick i₂ ∈ Finset.Ico ((mMin i₂ / B_s) * B_s) ((mMin i₂ / B_s + 1) * B_s) := by
            dsimp only [pick]; rw [dite_eq_left hi₂']; exact (Classical.choose_spec hi₂').1
          have hd : ∀ (b x : ℕ), x ∈ Finset.Ico (b * B_s) ((b + 1) * B_s) → x / B_s = b := by
            intro b x hx
            have hlo := (Finset.mem_Ico.mp hx).1; have hhi := (Finset.mem_Ico.mp hx).2
            rw [Nat.add_mul, one_mul] at hhi
            have : x = (x - b * B_s) + b * B_s := by omega
            rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
          exact hblk_strict.injective (by rw [← hd _ _ hm₁, ← hd _ _ hm₂, heq])
      have h3_le : (Finset.univ.filter fun i : Fin M => Jump (bAt i * B_s - 1)).card ≤ Njump := by
        refine Finset.card_le_card_of_injOn (fun i : Fin M => bAt i * B_s - 1) (fun i hi => ?_)
          (fun i₁ _ i₂ _ heq => ?_)
        · have hi' := (Finset.mem_filter.mp hi).2
          have hltK : bAt i * B_s < K :=
            lt_of_le_of_lt (Finset.mem_Ico.mp (hkMin_spec i).1).1
              (lt_of_lt_of_le (Finset.mem_Ico.mp (hkMin_spec i).1).2 (min_le_left _ _))
          have hpos : 0 < bAt i * B_s := Nat.mul_pos (hb_pos i) hBs
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega), hi'⟩)
        · have hp₁ : 0 < bAt i₁ * B_s := Nat.mul_pos (hb_pos i₁) hBs
          have hp₂ : 0 < bAt i₂ * B_s := Nat.mul_pos (hb_pos i₂) hBs
          have hmul : bAt i₁ * B_s = bAt i₂ * B_s := by dsimp only at heq; omega
          have hbe : bAt i₁ = bAt i₂ := Nat.eq_of_mul_eq_mul_right hBs hmul
          have : (⟨i₁.1, by omega⟩ : Fin B_clamp.card) = ⟨i₂.1, by omega⟩ := emb.injective hbe
          exact Fin.ext (Fin.mk.inj this)
      have hu1 := Finset.card_union_le
        ((Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s))
          ∪ (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s)))
        (Finset.univ.filter fun i : Fin M => Jump (bAt i * B_s - 1))
      have hu2 := Finset.card_union_le
        (Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s))
        (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s))
      have hc := (Finset.card_le_card hsub).trans (hu1.trans (Nat.add_le_add hu2 le_rfl))
      omega
    have hdrop : ∀ i ∈ Igood,
        capEff - E_est ≤ Ldef (bAt i * B_s - 1) - Ldef (mMin i) := by
      intro i hi
      obtain ⟨_, hEm, hJm, hJprev⟩ := Finset.mem_filter.mp hi
      have hbi := hB_spec (hb_mem i)
      have hbi_pos : 0 < bAt i := hbi.2.2.2.1
      have hbi_play : ¬ exMuted A (bAt i * B_s - 1) := hbi.2.2.2.2.1
      have hbi_big : capEff < X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1 := hbi.2.2.2.2.2.2
      have hL_start : Ldef (bAt i * B_s - 1)
          = X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1 := by
        have hA0 : (A (bAt i * B_s - 1)).1
            = some (bAt i * B_s - 1, (A (bAt i * B_s - 1)).2.1) := by
          dsimp only [exMuted] at hbi_play; push Not at hbi_play; exact hbi_play
        dsimp only [Ldef, exXLast]; rw [hA0]
        exact max_eq_right (by dsimp only [capEff] at hbi_big ⊢; linarith)
      have hm_pos : 0 < mMin i := by have := (hmMin_spec i).1; omega
      have hAm : (A (mMin i)).1 = some (mMin i, (A (mMin i)).2.1) := by
        have := (hmMin_spec i).2.2; dsimp only [exMuted] at this; push Not at this; exact this
      have hxm : exXLast X A (mMin i) = (A (mMin i)).2.1 := by unfold exXLast; rw [hAm]
      have hcand_m : (A (mMin i)).2.1 = exCand h g u tgt A (mMin i) := by
        have hst := hr.succ (mMin i - 1); rw [Nat.sub_add_cancel hm_pos] at hst
        unfold gapStep at hst; split_ifs at hst
        · have hsucc : exCand h g u tgt A (mMin i)
              = (gapCand h g u (tgt (mMin i)) (mMin i) (A (mMin i - 1))).1 := by
            have := exCand_succ h g u tgt A (mMin i - 1)
            rwa [Nat.sub_add_cancel hm_pos] at this
          rw [hst, hsucc]
        · exfalso; rw [hst] at hAm
          have := (hr.inv hu0 (mMin i - 1) (mMin i) (A (mMin i - 1)).2.1 hAm).1; omega
      have hxm_ge_tgt : tgt (mMin i) ≤ (A (mMin i)).2.1 := by
        rw [hcand_m]
        have hsucc : exCand h g u tgt A (mMin i)
            = (gapCand h g u (tgt (mMin i)) (mMin i) (A (mMin i - 1))).1 := by
          have := exCand_succ h g u tgt A (mMin i - 1)
          rwa [Nat.sub_add_cancel hm_pos] at this
        rw [hsucc]; unfold gapCand
        cases hprev : (A (mMin i - 1)).1 with
        | none => exact le_max_right _ _
        | some px =>
            rcases px with ⟨k', x'⟩
            have hne : mMin i ≠ k' + 1 := fun heq => by
              have hpm := hmMin_prev_muted i
              have hk' : k' = mMin i - 1 := by omega
              subst hk'
              exact hpm (by rw [hprev, exXLast_of_played hu0 hr hprev])
            dsimp only; rw [ite_eq_right hne]
            exact (le_max_right _ _).trans (le_max_right _ _)
      have hnoJ_m : ∀ j ∈ Finset.Ico ((mMin i / B_s) * B_s) (((mMin i / B_s) + 1) * B_s),
          |X (j + 1) - X j - 1| ≤ δ_X := fun j hj => by
        by_contra hlt; push Not at hlt; exact hJm ⟨j, hj, hlt⟩
      by_cases hsame : mMin i / B_s = bAt i
      · have hmid := hEst_mid (mMin i) hEm hnoJ_m (hsame.symm ▸ hbi_pos) (hsame.symm ▸ hbi_play)
        rw [hsame] at hmid
        rcases le_total ((A (bAt i * B_s - 1)).2.1 + 1 + ((mMin i - bAt i * B_s : ℕ) : ℝ) + cap)
            (X (mMin i) - E_est) with hmin | hmin
        · rw [min_eq_left hmin] at hmid
          have hxm_ge : (A (bAt i * B_s - 1)).2.1 + 1 + ((mMin i - bAt i * B_s : ℕ) : ℝ) + cap
              ≤ (A (mMin i)).2.1 := le_trans hmid hxm_ge_tgt
          have hX_blk : X (mMin i) - X (bAt i * B_s)
              ≤ ((mMin i - bAt i * B_s : ℕ) : ℝ) * (1 + δ_X) := by
            have hlo : bAt i * B_s ≤ mMin i := by
              have := (Finset.mem_Ico.mp (hkMin_spec i).1).1; have := (hmMin_spec i).1; omega
            have hhi : mMin i < (bAt i + 1) * B_s := by
              have h1 := Nat.div_add_mod (mMin i) B_s; have h2 := Nat.mod_lt (mMin i) hBs
              rw [hsame, Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
            have hsum_X : X (mMin i) - X (bAt i * B_s)
                = ∑ j ∈ Finset.Ico (bAt i * B_s) (mMin i), (X (j + 1) - X j) := by
              suffices htel : ∀ a b, a ≤ b →
                  X b - X a = ∑ j ∈ Finset.Ico a b, (X (j + 1) - X j) from htel _ _ hlo
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => simp
              | succ r hr_le ih => rw [Finset.sum_Ico_succ_top hr_le, ← ih]; ring
            rw [hsum_X]
            calc ∑ j ∈ Finset.Ico (bAt i * B_s) (mMin i), (X (j + 1) - X j)
                ≤ ∑ _j ∈ Finset.Ico (bAt i * B_s) (mMin i), (1 + δ_X) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj_in : j ∈ Finset.Ico (bAt i * B_s) ((bAt i + 1) * B_s) :=
                    Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                      lt_trans (Finset.mem_Ico.mp hj).2 hhi⟩
                  have hjj := hnoJ_m j (by rwa [hsame])
                  linarith [(abs_le.mp hjj).2]
              _ = ((mMin i - bAt i * B_s : ℕ) : ℝ) * (1 + δ_X) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hmd_lt : mMin i - bAt i * B_s + 1 ≤ B_s := by
            have h1 := Nat.div_add_mod (mMin i) B_s; have h2 := Nat.mod_lt (mMin i) hBs
            rw [hsame, Nat.mul_comm] at h1; omega
          have hmd_le : ((mMin i - bAt i * B_s : ℕ) : ℝ) + 1 ≤ (B_s : ℝ) := by exact_mod_cast hmd_lt
          have hprev_step : X (bAt i * B_s) - X (bAt i * B_s - 1) ≤ 1 + δ_X := by
            dsimp only [Jump] at hJprev; push Not at hJprev
            have hpos : 0 < bAt i * B_s := Nat.mul_pos hbi_pos hBs
            rw [Nat.sub_add_cancel hpos] at hJprev
            linarith [(abs_le.mp hJprev).2]
          have hLm_le : Ldef (mMin i) ≤ max 0 (X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1
              - (cap - (B_s : ℝ) * δ_X)) := by
            dsimp only [Ldef]; rw [hxm]
            refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
            nlinarith only [hxm_ge, hX_blk, hprev_step, hmd_le, hδ0]
          rcases le_total (X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1
              - (cap - (B_s : ℝ) * δ_X)) 0 with hneg | hpos'
          · rw [max_eq_left hneg] at hLm_le
            have hLnn : 0 ≤ Ldef (mMin i) := le_max_left _ _
            dsimp only [capEff] at hbi_big ⊢; linarith
          · rw [max_eq_right hpos'] at hLm_le
            have hBs_nn : (0 : ℝ) ≤ (B_s : ℝ) := Nat.cast_nonneg B_s
            dsimp only [capEff]; nlinarith only [hL_start, hLm_le, hE0, hu0, hBs_nn]
        · rw [min_eq_right hmin] at hmid
          have hLm : Ldef (mMin i) ≤ E_est := by
            dsimp only [Ldef]; rw [hxm]; exact max_le hE0 (by linarith)
          linarith
      · have hb'_gt : bAt i < mMin i / B_s := by
          have h1 : bAt i * B_s ≤ mMin i := by
            have := (Finset.mem_Ico.mp (hkMin_spec i).1).1; have := (hmMin_spec i).1; omega
          have h2 : bAt i ≤ mMin i / B_s := (Nat.le_div_iff_mul_le hBs).mpr h1
          omega
        have hprev_blk_mut : exMuted A ((mMin i / B_s) * B_s - 1) := by
          refine hmMin_all_muted i ((mMin i / B_s) * B_s - 1) ?_ ?_
          · have hk_hi : kMin i < (bAt i + 1) * B_s :=
              lt_of_lt_of_le (Finset.mem_Ico.mp (hkMin_spec i).1).2 (min_le_right _ _)
            have hle : (bAt i + 1) * B_s ≤ (mMin i / B_s) * B_s :=
              Nat.mul_le_mul_right B_s hb'_gt
            omega
          · have h1 : (mMin i / B_s) * B_s ≤ mMin i := Nat.div_mul_le_self _ _
            have h2 : 0 < (mMin i / B_s) * B_s := Nat.mul_pos (by omega) hBs
            omega
        have hun := hEst_unclamp (mMin i) hEm hnoJ_m (Or.inr hprev_blk_mut)
        have hLm : Ldef (mMin i) ≤ E_est := by
          dsimp only [Ldef]; rw [hxm]; exact max_le hE0 (by linarith)
        linarith
    set ig : Fin Igood.card ≃o Igood := Igood.orderIsoOfFin rfl
    have hdisj_sum := sum_disjoint_drop_ex Ldef s (le_max_left _ _) hs_nn hstep
      (fun j : Fin Igood.card => bAt (ig j).1 * B_s - 1)
      (fun j : Fin Igood.card => mMin (ig j).1)
      (fun j => by
        have h1 := (Finset.mem_Ico.mp (hkMin_spec (ig j).1).1).1
        have h2 := (hmMin_spec (ig j).1).1; omega)
      (fun j => le_of_lt (lt_of_le_of_lt (hmMin_spec (ig j).1).2.1 (hbNext_ltK (ig j).1)))
      (fun j₁ j₂ hlt => by
        have hi : (ig j₁).1 < (ig j₂).1 := ig.strictMono hlt
        have h1 := (hmMin_spec (ig j₁).1).2.1
        have h2 := hb_mono (ig j₁).1 (ig j₂).1 hi
        have h3 : bNext (ig j₁).1 * B_s ≤ bAt (ig j₂).1 * B_s := Nat.mul_le_mul_right B_s h2
        omega)
    have hlow_sum : (Igood.card : ℝ) * (capEff - E_est)
        ≤ ∑ j : Fin Igood.card, (Ldef (bAt (ig j).1 * B_s - 1) - Ldef (mMin (ig j).1)) := by
      calc (Igood.card : ℝ) * (capEff - E_est)
          = ∑ _j : Fin Igood.card, (capEff - E_est) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin Igood.card, (Ldef (bAt (ig j).1 * B_s - 1) - Ldef (mMin (ig j).1)) :=
              Finset.sum_le_sum fun j _ => hdrop (ig j).1 (ig j).2
    have hcard_split : M ≤ Igood.card + (Finset.univ \ Igood).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Igood)
      simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
    have hIgood_ge : (B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ)
        ≤ (Igood.card : ℝ) := by
      have hnat : B_clamp.card ≤ Igood.card + 1 + NbadEstExit + 2 * Njump := by omega
      have hcast : (B_clamp.card : ℝ) ≤ (Igood.card : ℝ) + 1 + (NbadEstExit : ℝ)
          + 2 * (Njump : ℝ) := by exact_mod_cast hnat
      linarith
    have hmul_le : (capEff - E_est)
        * ((B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ))
        ≤ (Igood.card : ℝ) * (capEff - E_est) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hIgood_ge (by dsimp only [capEff]; linarith)
    linarith [hmul_le, hlow_sum, hdisj_sum, hsum_s]

private theorem ex_mute_combine {Nmut B_s NbadBlk Njump B_clamp Mlo' Mhi
    D0 L0 u δ_X K sumJumpDown sumJumpUp M_bad_hi NbadEstExit M_first_lo α β : ℝ}
    (h1mαβ : 0 < 1 - (α + β)) (h1mδ : 0 < 1 - δ_X)
    (hpart : Nmut ≤ (B_s + 1) * (NbadBlk + 2 * Njump) + B_s * B_clamp + Mlo' + Mhi + 2)
    (hMhi : Mhi ≤ (D0 + (u + δ_X) * K + sumJumpDown
      + (M_bad_hi + (1 - δ_X)) * NbadEstExit) / (1 - δ_X))
    (hMlo : Mlo' ≤ α * ((L0 + (u + δ_X) * K + sumJumpUp + M_first_lo) + Nmut + 1))
    (hBc : B_s * B_clamp ≤ B_s * (1 + NbadEstExit + 2 * Njump)
      + β * ((L0 + (u + δ_X) * K + sumJumpUp + M_first_lo) + Nmut + 1)) :
    Nmut ≤ (1 / (1 - (α + β)))
      * ((B_s + 1) * NbadBlk + (4 * B_s + 2) * Njump + B_s * NbadEstExit + B_s + 2 + α + β
        + (D0 + (u + δ_X) * K + sumJumpDown + (M_bad_hi + (1 - δ_X)) * NbadEstExit) / (1 - δ_X)
        + (α + β) * (L0 + (u + δ_X) * K + sumJumpUp + M_first_lo)) := by
  have _ := h1mδ
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1mαβ]; linarith

/-- **Asymmetric sample-level exit-counted clamped mute bound
(`gapRun_clamped_mute_count_sample_exit_le`):**
upgrades `gapRun_clamped_mute_count_le` in two decisive ways:
1. **Asymmetric tube radii `(R_lo, R_hi)`:** accepts `R_hi ≥ E_est + 1 + u` (tight delivery
   deadline!) and large `R_lo = E_est + Δ_lo` (shrinking `α = (1 + δ_X) / (Δ_lo - 1 - u)` without
   shrinking the delivery deadline!).
2. **Exit-counted `NbadEstExit` & zero `M_bad` on `Ldef`:** replaces `M_bad * NbadEstRes` (up to
   `B_s / 2` intra-block resets per bad block) by `(M_bad_hi + 1 - δ_X) * NbadEstExit` (at most `1`
   per contiguous bad-Est run!) and a one-time `O(1)` first-play constant `M_first_lo` on `Ldef`. -/
theorem gapRun_clamped_mute_count_sample_exit_le
    {h g u E_est R_lo R_hi δ_X M_bad_hi M_first_lo cap α β : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hBs : 0 < B_s) (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ1 : δ_X < 1)
    (hMhi0 : 0 ≤ M_bad_hi) (hMlo0 : 0 ≤ M_first_lo) (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ1 : α + β < 1)
    (hR_hi : E_est + 1 + u ≤ R_hi)
    (hR_lo : E_est + 2 * (1 + u) + δ_X < R_lo)
    (hR_ge : 1 + δ_X ≤ α * (R_lo - E_est - 1 - u))
    (hcap_pos : 0 < cap - 2 * E_est - (B_s : ℝ) * (1 + u + δ_X))
    (hcap_ge : (B_s : ℝ) * (1 + δ_X) ≤ β * (cap - 2 * E_est - (B_s : ℝ) * (1 + u + δ_X)))
    (hr : GapRun h g u G tgt A)
    (EstBlk TubeBlk : ℕ → Prop)
    (hX_nn : ∀ k, EstBlk (k / B_s) → 0 ≤ X k + E_est)
    (hEst_none : ∀ k, EstBlk (k / B_s) → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hEst_upper : ∀ k, EstBlk (k / B_s) →
      ∀ k' x', (A (k - 1)).1 = some (k', x') → tgt k ≤ max (x' + 1 + u) (X k + E_est))
    (hEst_unclamp : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      ((k / B_s) = 0 ∨ (A ((k / B_s) * B_s - 1)).1
          ≠ some ((k / B_s) * B_s - 1, (A ((k / B_s) * B_s - 1)).2.1)) →
      X k - E_est ≤ tgt k)
    (hEst_mid : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      0 < k / B_s →
      (A ((k / B_s) * B_s - 1)).1 = some ((k / B_s) * B_s - 1, (A ((k / B_s) * B_s - 1)).2.1) →
      min ((A ((k / B_s) * B_s - 1)).2.1 + 1 + ((k - (k / B_s) * B_s : ℕ) : ℝ) + cap)
        (X k - E_est) ≤ tgt k)
    (hTube : ∀ k, TubeBlk (k / B_s) → ∀ x, X k - R_lo ≤ x ∧ x ≤ X k + R_hi → G k x = true)
    (hBadHi : ∀ k, EstBlk (k / B_s) →
      (match (A k).1 with | none => X k | some (_, x) => x) + (1 + u) - (X k + R_hi) ≤ M_bad_hi)
    (hFirstLo : ∀ k x, (A k).1 = none → (A (k + 1)).1 = some (k + 1, x) →
      X (k + 1) - x ≤ M_first_lo)
    (K : ℕ) :
    let GoodBlk := fun b => EstBlk b ∧ TubeBlk b
    let muted := fun k => (A k).1 ≠ some (k, (A k).2.1)
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let NbadBlk := ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).card
    let NbadEstExit := ((Finset.range (K / B_s + 1)).filter fun b =>
      0 < b ∧ ¬ EstBlk (b - 1) ∧ EstBlk b).card
    let Njump := ((Finset.range (K + B_s)).filter Jump).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    let x0 := match (A 0).1 with | none => X 0 | some (_, x) => x
    let D0 := if EstBlk 0 then max 0 (x0 + (1 + u) - (X 0 + R_hi)) else 0
    let L0 := max 0 (X 0 - x0)
    let Nmut := ((Finset.range K).filter muted).card
    (Nmut : ℝ)
      ≤ (1 / (1 - (α + β)))
        * ((((B_s + 1 : ℕ) : ℝ) * (NbadBlk : ℝ))
          + (((4 * B_s + 2 : ℕ) : ℝ)) * (Njump : ℝ)
          + (B_s : ℝ) * (NbadEstExit : ℝ) + (B_s : ℝ) + 2 + α + β
          + (D0 + (u + δ_X) * (K : ℝ) + sumJumpDown
              + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ)) / (1 - δ_X)
          + (α + β) * (L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + M_first_lo)) := by
  intro GoodBlk muted Jump NbadBlk NbadEstExit Njump sumJumpDown sumJumpUp x0 D0 L0 Nmut
  have hNmut_eq : ((Finset.range K).filter (exMuted A)).card = Nmut := by
    dsimp only [Nmut]; congr 1; ext k; simp [Finset.mem_filter, exMuted, muted]
  have hEst_mid' : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      0 < k / B_s → ¬ exMuted A ((k / B_s) * B_s - 1) →
      min ((A ((k / B_s) * B_s - 1)).2.1 + 1 + ((k - (k / B_s) * B_s : ℕ) : ℝ) + cap)
        (X k - E_est) ≤ tgt k := fun k h1 h2 h3 h4 =>
    hEst_mid k h1 h2 h3 (by dsimp only [exMuted] at h4; push Not at h4; exact h4)
  let JumpBlk := fun b => ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), Jump j
  let JumpEnter := fun b => 0 < b ∧ Jump (b * B_s - 1)
  let GoodBlk' := fun b => GoodBlk b ∧ ¬ JumpBlk b ∧ ¬ JumpEnter b
  let Good' := fun k => GoodBlk' (k / B_s)
  let capEff := cap - E_est - (B_s : ℝ) * (1 + u + δ_X)
  let B_clamp := (Finset.range (K / B_s + 1)).filter fun b =>
    EstBlk b ∧ ¬ JumpBlk b ∧ 0 < b ∧ ¬ exMuted A (b * B_s - 1)
      ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), exMuted A k)
      ∧ capEff < X (b * B_s - 1) - (A (b * B_s - 1)).2.1
  let Mlo := (Finset.range K).filter fun k =>
    0 < k ∧ Good' k ∧ (k / B_s) ∉ B_clamp ∧ exMuted A k ∧ ¬ exMuted A (k - 1)
      ∧ exCand h g u tgt A k < X k - R_lo
  let Mhi := (Finset.range K).filter fun k =>
    0 < k ∧ Good' k ∧ (k / B_s) ∉ B_clamp ∧ exMuted A k
      ∧ ¬ (¬ exMuted A (k - 1) ∧ exCand h g u tgt A k < X k - R_lo)
  let Mlo' := Mlo.filter fun k => k + 1 < K ∧ Good' (k + 1)
  have hEst_lo_of_not_Bclamp : ∀ {b k m : ℕ}, k < K → b = k / B_s → m / B_s = b →
      GoodBlk' b → b ∉ B_clamp → exMuted A k → X m - E_est ≤ tgt m := by
    intro b k m hk hbk hmb hgb hnb hmk
    have hnoJ : ∀ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X := by
      intro j hj; by_contra hlt; push Not at hlt; exact hgb.2.1 ⟨j, hj, hlt⟩
    by_cases hb0 : b = 0
    · exact hEst_unclamp m (hmb.symm ▸ hgb.1.1) (hmb.symm ▸ hnoJ) (Or.inl (hmb.trans hb0))
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      by_cases hprev : exMuted A (b * B_s - 1)
      · exact hEst_unclamp m (hmb.symm ▸ hgb.1.1) (hmb.symm ▸ hnoJ)
          (Or.inr (by rw [hmb]; exact hprev))
      · have hle_cap : X (b * B_s - 1) - (A (b * B_s - 1)).2.1 ≤ capEff := by
          by_contra hgt; push Not at hgt; apply hnb
          have hb_rg : b ∈ Finset.range (K / B_s + 1) := by
            rw [Finset.mem_range, hbk]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.le)
          have hk_ico : k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)) := by
            rw [Finset.mem_Ico]; refine ⟨by rw [hbk]; exact Nat.div_mul_le_self k B_s, lt_min hk ?_⟩
            have h1 := Nat.div_add_mod k B_s; have h2 := Nat.mod_lt k hBs
            rw [← hbk, Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
          simp only [B_clamp, Finset.mem_filter]
          exact ⟨hb_rg, hgb.1.1, hgb.2.1, hb_pos, hprev, ⟨k, hk_ico, hmk⟩, hgt⟩
        have hmid := hEst_mid' m (hmb.symm ▸ hgb.1.1) (hmb.symm ▸ hnoJ)
          (hmb.symm ▸ hb_pos) (by rw [hmb]; exact hprev)
        rw [hmb] at hmid
        have hm_lo : b * B_s ≤ m := by rw [← hmb]; exact Nat.div_mul_le_self m B_s
        have hm_hi : m < (b + 1) * B_s := by
          have h1 := Nat.div_add_mod m B_s; have h2 := Nat.mod_lt m hBs
          rw [hmb, Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
        have hX_blk : X m - X (b * B_s) ≤ ((m - b * B_s : ℕ) : ℝ) * (1 + δ_X) := by
          suffices htel : ∀ a c, a ≤ c → X c - X a = ∑ j ∈ Finset.Ico a c, (X (j + 1) - X j) by
            rw [htel _ _ hm_lo]
            calc ∑ j ∈ Finset.Ico (b * B_s) m, (X (j + 1) - X j)
                ≤ ∑ _j ∈ Finset.Ico (b * B_s) m, (1 + δ_X) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj' := hnoJ j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                    lt_trans (Finset.mem_Ico.mp hj).2 hm_hi⟩)
                  linarith [(abs_le.mp hj').2]
              _ = ((m - b * B_s : ℕ) : ℝ) * (1 + δ_X) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          intro a c hac
          induction c, hac using Nat.le_induction with
          | base => simp
          | succ r hr_le ih => rw [Finset.sum_Ico_succ_top hr_le, ← ih]; ring
        have hX_ent : X (b * B_s) - X (b * B_s - 1) ≤ 1 + δ_X := by
          have hne : ¬ Jump (b * B_s - 1) := fun hj => hgb.2.2 ⟨hb_pos, hj⟩
          dsimp only [Jump] at hne; push Not at hne
          rw [Nat.sub_add_cancel (Nat.mul_pos hb_pos hBs)] at hne
          linarith [(abs_le.mp hne).2]
        have hm_sub_le : ((m - b * B_s : ℕ) : ℝ) + 1 ≤ (B_s : ℝ) := by
          have : m - b * B_s + 1 ≤ B_s := by rw [Nat.add_mul, one_mul] at hm_hi; omega
          exact_mod_cast this
        have hBs_nn : (0 : ℝ) ≤ (B_s : ℝ) := Nat.cast_nonneg B_s
        have hmin_ge : X m - E_est ≤ (A (b * B_s - 1)).2.1 + 1 + ((m - b * B_s : ℕ) : ℝ) + cap := by
          dsimp only [capEff] at hle_cap
          nlinarith only [hle_cap, hX_blk, hX_ent, hm_sub_le, hδ0, hu0, hE0, hBs_nn]
        rw [min_eq_right hmin_ge] at hmid; exact hmid
  have hNbadBlk'_le : ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card
      ≤ NbadBlk + 2 * Njump := by
    have h := gapRun_exit_NbadBlk_le (δ_X := δ_X) (X := X) hBs GoodBlk K
    dsimp only at h
    convert h using 1
    · congr 1; ext b; simp [GoodBlk', JumpBlk, JumpEnter, Jump]
    · dsimp only [NbadBlk, Njump]; congr 1; congr 1; ext b; simp
  obtain ⟨hNbad_le, hNbadEnt_le⟩ := blockPred_bad_and_entry_le hBs GoodBlk' K
  have hMclamp_le : ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp).card
      ≤ B_s * B_clamp.card := by
    have hsub : ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)
        ⊆ B_clamp.biUnion fun b => Finset.Ico (b * B_s) ((b + 1) * B_s) := by
      intro k hk; obtain ⟨_, hkb⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_biUnion]
      refine ⟨k / B_s, hkb, Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self k B_s, ?_⟩⟩
      have h1 := Nat.div_add_mod k B_s; have h2 := Nat.mod_lt k hBs
      rw [Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
    calc ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp).card
        ≤ (B_clamp.biUnion fun b => Finset.Ico (b * B_s) ((b + 1) * B_s)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B_clamp, (Finset.Ico (b * B_s) ((b + 1) * B_s)).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ B_clamp, B_s := Finset.sum_congr rfl fun b _ => by
            rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      _ = B_s * B_clamp.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hpart : Nmut ≤ 1 + ((Finset.range K).filter fun k => ¬ Good' k).card
      + B_s * B_clamp.card + Mlo.card + Mhi.card := by
    have hsub : (Finset.range K).filter (exMuted A)
        ⊆ (({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
          ∪ ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)) ∪ Mlo ∪ Mhi := by
      intro k hk; obtain ⟨hkr, hmk⟩ := Finset.mem_filter.mp hk
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Mlo, Mhi]
      by_cases h0 : k = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
      · by_cases hg : Good' k
        · by_cases hbc : (k / B_s) ∈ B_clamp
          · exact Or.inl (Or.inl (Or.inr ⟨hkr, hbc⟩))
          · by_cases hlo : ¬ exMuted A (k - 1) ∧ exCand h g u tgt A k < X k - R_lo
            · exact Or.inl (Or.inr ⟨hkr, Nat.pos_of_ne_zero h0, hg, hbc, hmk, hlo.1, hlo.2⟩)
            · exact Or.inr ⟨hkr, Nat.pos_of_ne_zero h0, hg, hbc, hmk, hlo⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hkr, hg⟩)))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
        ∪ ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)) ∪ Mlo) Mhi
    have h3 := Finset.card_union_le
      (({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
        ∪ ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)) Mlo
    have h4 := Finset.card_union_le
      ({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
      ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)
    have h5 := Finset.card_union_le ({0} : Finset ℕ) ((Finset.range K).filter fun k => ¬ Good' k)
    simp only [Finset.card_singleton] at h5; rw [← hNmut_eq]; omega
  have hMlo_split : Mlo.card
      ≤ Mlo'.card
        + ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card + 1 := by
    have hsub : Mlo ⊆ Mlo'
        ∪ ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1))
        ∪ {K - 1} := by
      intro k hk; have hk' := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hk'.1
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Mlo']
      by_cases hlt : k + 1 < K
      · by_cases hg1 : Good' (k + 1)
        · exact Or.inl (Or.inl ⟨hk, hlt, hg1⟩)
        · exact Or.inl (Or.inr ⟨hk'.1, hlt, hk'.2.2.1, hg1⟩)
      · exact Or.inr (by omega)
    have hinj : ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1)).card
        ≤ ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card :=
      Finset.card_le_card_of_injOn (fun k => k + 1) (fun k hk => by
        have hk' := Finset.mem_filter.mp hk
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'.2.1,
          hk'.2.2.2, Or.inr (by simpa using hk'.2.2.1)⟩))
        (fun _ _ _ _ h => by dsimp only at h; omega)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Mlo' ∪ ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1))) {K - 1}
    have h3 := Finset.card_union_le Mlo'
      ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1))
    simp only [Finset.card_singleton] at h2; omega
  have hMhi_gt : ∀ k ∈ Mhi, 0 < k ∧ EstBlk (k / B_s) ∧ exMuted A k
      ∧ (A (k - 1)).1 ≠ none ∧ X k + R_hi < exXLast X A (k - 1) + 1 + u := by
    intro k hk
    obtain ⟨hkr, hk_pos, hgk, hnbc, hmk, hnot_lo⟩ := Finset.mem_filter.mp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hfar : exCand h g u tgt A (j + 1) < X (j + 1) - R_lo
        ∨ X (j + 1) + R_hi < exCand h g u tgt A (j + 1) := by
      by_contra hle; push Not at hle
      have hg := hTube (j + 1) hgk.1.2 _ hle
      have hst := hr.succ j; unfold gapStep at hst; rw [← exCand_succ, ite_eq_left hg] at hst
      exact hmk (by rw [hst]; rfl)
    have hlo_tgt : X (j + 1) - E_est ≤ tgt (j + 1) :=
      hEst_lo_of_not_Bclamp (Finset.mem_range.mp hkr) rfl rfl hgk hnbc hmk
    cases hAj : (A j).1 with
    | none =>
        exfalso
        have he := hEst_none (j + 1) hgk.1.1 (by simpa using hAj)
        have hc : exCand h g u tgt A (j + 1) = tgt (j + 1) := by
          rw [exCand_succ]; unfold gapCand; rw [hAj]; exact max_eq_right he.1
        rw [hc] at hfar
        rcases hfar with h1 | h1 <;> linarith [(abs_le.mp he.2).1, (abs_le.mp he.2).2]
    | some px =>
        rcases px with ⟨k', x'⟩
        have hne_none : (A (j + 1 - 1)).1 ≠ none := by simp [hAj]
        have hx' : exXLast X A (j + 1 - 1) = x' := by unfold exXLast; simp [hAj]
        refine ⟨hk_pos, hgk.1.1, hmk, hne_none, ?_⟩
        rw [hx']
        by_cases hcont : k' = j
        · rcases hcont with rfl
          have hnm_j : ¬ exMuted A (k' + 1 - 1) := by
            simpa [exMuted, hAj] using (exXLast_of_played hu0 hr hAj).symm
          have hge_lo : X (k' + 1) - R_lo ≤ exCand h g u tgt A (k' + 1) := by
            by_contra hlt; push Not at hlt; exact hnot_lo ⟨hnm_j, hlt⟩
          have hgt_hi : X (k' + 1) + R_hi < exCand h g u tgt A (k' + 1) := by
            rcases hfar with h1 | h1
            · linarith
            · exact h1
          have hstep := (abs_le.mp (exCand_step_of_some hu0 hr hAj)).2
          linarith
        · have hc : exCand h g u tgt A (j + 1) = max (x' + 1 + u) (max 0 (tgt (j + 1))) := by
            rw [exCand_succ]; unfold gapCand; rw [hAj]; dsimp only
            rw [ite_eq_right (by omega : j + 1 ≠ k' + 1)]
          have hup := hEst_upper (j + 1) hgk.1.1 k' x' (by simpa using hAj)
          have hc_ge : X (j + 1) - E_est ≤ exCand h g u tgt A (j + 1) := by
            rw [hc]; exact hlo_tgt.trans ((le_max_right _ _).trans (le_max_right _ _))
          have hgt_hi : X (j + 1) + R_hi < exCand h g u tgt A (j + 1) := by
            rcases hfar with h1 | h1
            · linarith
            · exact h1
          by_contra hle; push Not at hle
          have h0_le : 0 ≤ X (j + 1) + R_hi := by have := hX_nn (j + 1) hgk.1.1; linarith
          have ht_le : tgt (j + 1) ≤ X (j + 1) + R_hi :=
            hup.trans (max_le hle (by linarith))
          have hc_le : exCand h g u tgt A (j + 1) ≤ X (j + 1) + R_hi := by
            rw [hc]; exact max_le hle (max_le h0_le ht_le)
          linarith
  have hD := gapRun_exit_Deff_bound_le hBs hu0 hE0 hδ0 hδ1 hMhi0 hR_hi hr EstBlk Mhi K
    (Finset.filter_subset _ _) hMhi_gt hX_nn hEst_upper hEst_none hBadHi
  have hMlo'_drop : ∀ k ∈ Mlo',
      R_lo - E_est - 1 - u
        ≤ max 0 (X k - exXLast X A k) - max 0 (X (k + 1) - exXLast X A (k + 1)) := by
    intro k hmlo
    obtain ⟨hk_lo, _, hgk1⟩ := Finset.mem_filter.mp hmlo
    obtain ⟨hkr, hk_pos, hgk, hnbc, hmk, hnm_prev, hcand_lo⟩ := Finset.mem_filter.mp hk_lo
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hAj : (A j).1 = some (j, (A j).2.1) := by
      dsimp only [exMuted] at hnm_prev; push Not at hnm_prev; exact hnm_prev
    have hmut_step := exMuted_pos_eq hr j hmk
    have hxL : exXLast X A (j + 1) = (A j).2.1 := by unfold exXLast; rw [hmut_step, hAj]
    have hstep_j := (abs_le.mp (exCand_step_of_some hu0 hr hAj)).1
    have hLdef_k : R_lo - 1 - u ≤ max 0 (X (j + 1) - exXLast X A (j + 1)) := by
      rw [hxL]; exact le_trans (by linarith) (le_max_right _ _)
    have hX_step : 1 - δ_X ≤ X (j + 2) - X (j + 1) := by
      have hnj : ¬ Jump (j + 1) := by
        intro hj_bad
        have hmem : j + 1 ∈ Finset.Ico (((j + 1) / B_s) * B_s) ((((j + 1) / B_s) + 1) * B_s) := by
          rw [Finset.mem_Ico]; refine ⟨Nat.div_mul_le_self _ _, ?_⟩
          have h1 := Nat.div_add_mod (j + 1) B_s; have h2 := Nat.mod_lt (j + 1) hBs
          rw [Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
        exact hgk.2.1 ⟨j + 1, hmem, hj_bad⟩
      dsimp only [Jump] at hnj; push Not at hnj; linarith [(abs_le.mp hnj).1]
    have htgt2_lo : X (j + 2) - E_est ≤ tgt (j + 2) := by
      by_cases hsame : (j + 2) / B_s = (j + 1) / B_s
      · exact hEst_lo_of_not_Bclamp (Finset.mem_range.mp hkr) rfl hsame hgk hnbc hmk
      · have hdiv_eq : (j + 2) / B_s * B_s = j + 2 := by
          have hle := Nat.div_mul_le_self (j + 2) B_s
          have h1 := Nat.div_add_mod (j + 1) B_s; have h2 := Nat.mod_lt (j + 1) hBs
          have hle1 := Nat.div_le_div_right (c := B_s) (show j + 1 ≤ j + 2 by omega)
          have hgt : (j + 1) / B_s + 1 ≤ (j + 2) / B_s := by omega
          have hm1 : ((j + 1) / B_s + 1) * B_s ≤ (j + 2) / B_s * B_s := Nat.mul_le_mul_right B_s hgt
          rw [Nat.add_mul, one_mul] at hm1; rw [Nat.mul_comm] at h1; omega
        have hnoJ2 : ∀ t ∈ Finset.Ico (((j + 2) / B_s) * B_s) ((((j + 2) / B_s) + 1) * B_s),
            |X (t + 1) - X t - 1| ≤ δ_X := fun t ht => by
          by_contra hlt; push Not at hlt; exact hgk1.2.1 ⟨t, ht, hlt⟩
        exact hEst_unclamp (j + 2) hgk1.1.1 hnoJ2
          (Or.inr (by rw [hdiv_eq]; simpa [exMuted] using hmk))
    have htgt2_hi : tgt (j + 2) ≤ max ((A j).2.1 + 1 + u) (X (j + 2) + E_est) :=
      hEst_upper (j + 2) hgk1.1.1 j (A j).2.1 (by simpa [hmut_step] using hAj)
    have htgt2_hi' : tgt (j + 2) ≤ X (j + 2) + E_est := by
      rw [max_eq_right (by linarith)] at htgt2_hi; exact htgt2_hi
    have hm0_abs : |max 0 (tgt (j + 2)) - X (j + 2)| ≤ E_est := by
      have hXnn2 := hX_nn (j + 2) hgk1.1.1
      rcases le_total 0 (tgt (j + 2)) with h0 | h0
      · rw [max_eq_right h0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [max_eq_left h0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcand2 : (gapCand h g u (tgt (j + 2)) (j + 2) (A (j + 1))).1 = max 0 (tgt (j + 2)) := by
      unfold gapCand; rw [hmut_step, hAj]; dsimp only
      rw [ite_eq_right (by omega : j + 2 ≠ j + 1)]
      have hlt_x : (A j).2.1 + 1 + u ≤ max 0 (tgt (j + 2)) := by
        have := (abs_le.mp hm0_abs).1; linarith
      exact max_eq_right hlt_x
    have hgd2 : G (j + 2) (gapCand h g u (tgt (j + 2)) (j + 2) (A (j + 1))).1 = true := by
      rw [hcand2]
      exact hTube (j + 2) hgk1.1.2 _ ⟨by linarith [(abs_le.mp hm0_abs).1],
        by linarith [(abs_le.mp hm0_abs).2]⟩
    have hA2 : (A (j + 2)).1 = some (j + 2, max 0 (tgt (j + 2))) := by
      have hst := hr.succ (j + 1); unfold gapStep at hst; rw [ite_eq_left hgd2] at hst
      rw [hst, hcand2]
    have hLdef_k1 : max 0 (X (j + 2) - exXLast X A (j + 2)) ≤ E_est := by
      dsimp only [exXLast]; rw [hA2]
      exact max_le hE0 (by linarith [(abs_le.mp hm0_abs).1])
    linarith
  set Lsup := L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) + M_first_lo
  have hL_Mlo' : (R_lo - E_est - 1 - u) * (Mlo'.card : ℝ) ≤ Lsup := by
    have h := gapRun_exit_Mlo_bound_le hu0 hδ0 hMlo0 hr Mlo' K
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hMlo'_drop hFirstLo
    dsimp only at h; rw [hNmut_eq] at h; exact h
  have hBc := gapRun_exit_Bclamp_card_le hBs hu0 hE0 hδ0 hMlo0 hcap_pos hr EstBlk
    hEst_unclamp hEst_mid' hFirstLo K
  have hL_pos : 0 < R_lo - E_est - 1 - u := by linarith
  have h1mδ : 0 < 1 - δ_X := by linarith
  have h1mαβ : 0 < 1 - (α + β) := by linarith
  have hMhi_le : (Mhi.card : ℝ)
      ≤ (D0 + (u + δ_X) * (K : ℝ) + sumJumpDown
          + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ)) / (1 - δ_X) := by
    dsimp only at hD
    have hD0_eq : (if EstBlk 0 then max 0 (exXLast X A 0 + (1 + u) - (X 0 + R_hi)) else 0) = D0 :=
      rfl
    rw [hD0_eq] at hD; rw [le_div_iff₀ h1mδ]; linarith
  have hLsup_nn : 0 ≤ Lsup := by
    have h0 : 0 ≤ L0 := le_max_left _ _
    have h1 : 0 ≤ sumJumpUp := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (Nmut + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith only [h0, h1, h2, h3, hu0, hδ0, hMlo0]
  have h1pδ : 0 < 1 + δ_X := by linarith
  have hMlo'_le : (Mlo'.card : ℝ) ≤ α * (Lsup / (1 + δ_X)) := by
    have hdiv : (Mlo'.card : ℝ) ≤ Lsup / (R_lo - E_est - 1 - u) := by
      rw [le_div_iff₀ hL_pos]; linarith
    have hfrac : 1 / (R_lo - E_est - 1 - u) ≤ α / (1 + δ_X) := by
      rw [div_le_div_iff₀ hL_pos h1pδ]; linarith
    calc (Mlo'.card : ℝ) ≤ Lsup * (1 / (R_lo - E_est - 1 - u)) := by rwa [mul_one_div]
      _ ≤ Lsup * (α / (1 + δ_X)) := mul_le_mul_of_nonneg_left hfrac hLsup_nn
      _ = α * (Lsup / (1 + δ_X)) := by ring
  have hBc_le : (B_s : ℝ) * (B_clamp.card : ℝ)
      ≤ (B_s : ℝ) * (1 + (NbadEstExit : ℝ) + 2 * (Njump : ℝ)) + β * (Lsup / (1 + δ_X)) := by
    have hcapE_pos : 0 < capEff - E_est := by dsimp only [capEff]; linarith
    have hdiv : (B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ)
        ≤ Lsup / (capEff - E_est) := by
      have hBc' : (capEff - E_est)
          * ((B_clamp.card : ℝ) - 1 - (NbadEstExit : ℝ) - 2 * (Njump : ℝ)) ≤ Lsup := by
        dsimp only at hBc
        have hbc_e : B_clamp.card = ({b ∈ Finset.range (K / B_s + 1) |
            EstBlk b ∧ (¬ ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), δ_X < |X (j + 1) - X j - 1|)
              ∧ 0 < b ∧ ¬ exMuted A (b * B_s - 1)
              ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), exMuted A k)
              ∧ cap - E_est - ↑B_s * (1 + u + δ_X)
                < X (b * B_s - 1) - (A (b * B_s - 1)).2.1}).card := by
          dsimp only [B_clamp]; congr 1; ext b; simp [JumpBlk, Jump, capEff]
        have hj_e : Njump = ({k ∈ Finset.range (K + B_s) | δ_X < |X (k + 1) - X k - 1|}).card := rfl
        rw [hbc_e, hj_e]
        dsimp only [Lsup, L0, x0, sumJumpUp, capEff]
        rw [← hNmut_eq]; unfold exXLast at hBc
        convert hBc; cases (A 0).1 <;> rfl
      rw [le_div_iff₀ hcapE_pos]; linarith only [hBc']
    have hBs_nn : (0 : ℝ) ≤ (B_s : ℝ) := Nat.cast_nonneg B_s
    have hmul := mul_le_mul_of_nonneg_left hdiv hBs_nn
    have hfrac : (B_s : ℝ) / (capEff - E_est) ≤ β / (1 + δ_X) := by
      rw [div_le_div_iff₀ hcapE_pos h1pδ]; dsimp only [capEff]; linarith
    have h2 : (B_s : ℝ) * (Lsup / (capEff - E_est)) ≤ β * (Lsup / (1 + δ_X)) := by
      calc (B_s : ℝ) * (Lsup / (capEff - E_est))
          = Lsup * ((B_s : ℝ) / (capEff - E_est)) := by ring
        _ ≤ Lsup * (β / (1 + δ_X)) := mul_le_mul_of_nonneg_left hfrac hLsup_nn
        _ = β * (Lsup / (1 + δ_X)) := by ring
    linarith
  have hLsup_div : Lsup / (1 + δ_X)
      ≤ (L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + M_first_lo) + (Nmut : ℝ) + 1 := by
    have hLbase_nn : 0 ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + M_first_lo := by
      have h0 : 0 ≤ L0 := le_max_left _ _
      have h1 : 0 ≤ sumJumpUp := Finset.sum_nonneg fun _ _ => le_max_left _ _
      have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith only [h0, h1, h2, hu0, hδ0, hMlo0]
    rw [div_le_iff₀ h1pδ]; dsimp only [Lsup]
    have hcast : ((Nmut + 1 : ℕ) : ℝ) = (Nmut : ℝ) + 1 := by push_cast; ring
    rw [hcast]; nlinarith only [hLbase_nn, hδ0]
  have hpart_r : (Nmut : ℝ)
      ≤ (((B_s : ℝ) + 1) * ((NbadBlk : ℝ) + 2 * (Njump : ℝ)))
        + (B_s : ℝ) * (B_clamp.card : ℝ) + (Mlo'.card : ℝ) + (Mhi.card : ℝ) + 2 := by
    have hnat : Nmut ≤ (B_s + 1) * (NbadBlk + 2 * Njump)
        + B_s * B_clamp.card + Mlo'.card + Mhi.card + 2 := by
      have h1 : ((Finset.range K).filter fun k => ¬ Good' k).card
          ≤ B_s * (NbadBlk + 2 * Njump) := by
        have ha : ((Finset.range K).filter fun k => ¬ Good' k).card
            ≤ B_s * ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card := by
          convert hNbad_le using 1
          · congr 1; ext k; simp [Good']
          · congr 2; ext b; simp
        exact ha.trans (Nat.mul_le_mul_left B_s hNbadBlk'_le)
      have h2 : ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card
          ≤ NbadBlk + 2 * Njump := by
        have ha : ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card
            ≤ ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card := by
          convert hNbadEnt_le using 1
          · congr 1; ext j; simp [Good']
          · congr 1; ext b; simp
        exact ha.trans hNbadBlk'_le
      have h3 : B_s * (NbadBlk + 2 * Njump) + (NbadBlk + 2 * Njump)
          = (B_s + 1) * (NbadBlk + 2 * Njump) := by ring
      omega
    have hcast_r : (Nmut : ℝ)
        ≤ (((B_s + 1) * (NbadBlk + 2 * Njump) + B_s * B_clamp.card
            + Mlo'.card + Mhi.card + 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast_r; linarith only [hcast_r]
  have hMlo'_le2 := hMlo'_le.trans (mul_le_mul_of_nonneg_left hLsup_div hα0.le)
  have hBc_le2 : (B_s : ℝ) * (B_clamp.card : ℝ)
      ≤ (B_s : ℝ) * (1 + (NbadEstExit : ℝ) + 2 * (Njump : ℝ))
        + β * ((L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + M_first_lo) + (Nmut : ℝ) + 1) :=
    hBc_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLsup_div hβ0.le))
  have hfin := ex_mute_combine h1mαβ h1mδ hpart_r hMhi_le hMlo'_le2 hBc_le2
  have hc1 : (((B_s + 1 : ℕ) : ℝ)) = (B_s : ℝ) + 1 := by push_cast; ring
  have hc2 : (((4 * B_s + 2 : ℕ) : ℝ)) = 4 * (B_s : ℝ) + 2 := by push_cast; ring
  rw [hc1, hc2]; exact hfin

end AsymmetricSampleExitClampedMute

end Unisono.Solutions.Adaptive.Unified
