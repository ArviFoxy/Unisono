/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedSyncConcentration

/-!
# Inductive Sync-Gate Invariant, Deterministic Synced-Clock Error & All-Busy Cox Bounds

Completes the synchronization invariant and probabilistic queue-tail bridge on `UnifiedWorld`
for `unifiedTightSolution` (100% symbolic parametric in all deployment parameters, all 6
objective weights `c : Weights`, and all `knobs : TightKnobs ℝ`; zero hardcoded magic constants):

1. **Section 1 (`SyncInfoHelpers`):** `lookupEdge_setEdgeEst_*`, `syncInfoFor_good`, and
   `applySync_sync_good`.
2. **Section 2 (`TightSyncInvariant`):** inductive run invariant `TightSyncInv` &
   `tightSyncInv_run` tracking pending pings, in-flight `.ping`/`.pong`/`.sync`/`.audio`
   messages, sender `peerSync` half-windows, sender `edges` (`GoodEdgeEst` + `DueFrom`),
   remote `sync` (`GoodSyncInfo`), remote `pongFence`, and ALL speakers' `outRing` (both
   lower and upper `safeDevReport` bounds).
3. **Section 3 (`DeterministicSyncedOutError`):** proves the deterministic per-sample
   `outEst` error bound (`unifiedTightSolution_played_outEst_err_det`) for EVERY speaker
   and the exact decoupled `syncedOut - r_s(out k) = (e_dev + e_slope + e_off) / (1 + s)`
   deterministic bound (`unifiedTightSolution_played_syncedOut_err_det`) for EVERY remote
   speaker, with `|e_off| ≤ tp.syncBudget + O(κ * syncWin)` where
   the static admission price is bounded by `tightParams_syncBudget_rms_sq_mul_le`.
4. **Section 4 (`SwitchedCoxAllBusyBounds`):** connects `backlog_pos_on_Icc_imp_work_ge` and
   `backlog_gt_grid_imp_work_ge` with `switchedCoxRaw_sub_chernoff_le` to prove non-saturating
   exponential half-window `allBusy` probability bounds (`switchedCox_allBusy_Icc_prob_le` and
   `switchedCox_allBusy_grid_prob_le`) for arbitrary regime-switched Cox queues.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (step_eq_cases states_succ_cases codedSendOf playAt_mem)
open Unisono.Solutions.Adaptive.Unified (switchedCoxRaw_sub_chernoff_le)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld

variable {H : Type} {R : ℕ}

/-! ## Section 1: `syncInfoFor` & `applySync` Preservation Helpers -/

section SyncInfoHelpers

variable [DecidableEq H]

theorem lookupEdge_setEdgeEst_self (edges : List (H × AlgEdgeEst ℝ)) (peer : H)
    (e : AlgEdgeEst ℝ) :
    lookupEdge (setEdgeEst edges peer e) peer = some e := by
  simp [lookupEdge, setEdgeEst]

theorem lookupEdge_setEdgeEst_ne (edges : List (H × AlgEdgeEst ℝ)) {peer₁ peer₂ : H}
    (hne : peer₁ ≠ peer₂) (e : AlgEdgeEst ℝ) :
    lookupEdge (setEdgeEst edges peer₁ e) peer₂ = lookupEdge edges peer₂ := by
  unfold lookupEdge setEdgeEst
  simp only [List.find?_cons, decide_eq_false hne]
  congr 1
  induction edges with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases h1 : hd.1 = peer₁
      · have hne2 : hd.1 ≠ peer₂ := h1 ▸ hne
        have hf1 : decide (hd.1 ≠ peer₁) = false := decide_eq_false (not_not.mpr h1)
        have hf2 : decide (hd.1 = peer₂) = false := decide_eq_false hne2
        simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [decide_eq_true h1, ite_true, List.find?_cons]
        by_cases h2 : hd.1 = peer₂
        · simp [h2]
        · simp only [decide_eq_false h2]; exact ih

/-- If every stored sender edge for `dst` satisfies `GoodEdgeEst` with `e.refTime ≤ now`, then
`syncInfoFor tp st dst now` satisfies `GoodSyncInfo` at `tNow` (`rs tNow = now`). -/
theorem syncInfoFor_good (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (st : AlgState H R ℝ) (dst : H)
    {now : ℝ} {tNow : Time}
    (hnow : ((unifiedWorld dep p).clock dep.sender).read tNow = now)
    (hedge : ∀ e, lookupEdge st.edges dst = some e →
      GoodEdgeEst dep p knobs (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap dst e
        ∧ e.refTime ≤ now) :
    GoodSyncInfo dep lookahead c knobs p dst
      (syncInfoFor (tightParamsOfDeployment dep lookahead c knobs) st dst now) := by
  set tp := tightParamsOfDeployment dep lookahead c knobs
  intro hready
  unfold syncInfoFor at hready ⊢
  dsimp only at hready ⊢
  cases hlk : lookupEdge st.edges dst with
  | none => rw [hlk] at hready; cases hready
  | some e =>
      rw [hlk] at hready
      dsimp only at hready ⊢
      obtain ⟨⟨_, hrtt_nn, t_e, hte_read, hoff_e⟩, hte_le⟩ := hedge e hlk
      simp only [Bool.and_eq_true] at hready
      obtain ⟨⟨hfresh, hgate⟩, _⟩ := hready
      have hage_le : now - e.refTime ≤ tp.fenceAge := of_decide_eq_true hfresh
      have hage_nn : 0 ≤ now - e.refTime := sub_nonneg.mpr hte_le
      have hrtt_le : e.minRtt ≤ 2 * tp.syncBudget := rtt_le_of_sync_radius hgate
      have hcap_nn : 0 ≤ tp.syncSlopeCap := tightParams_syncSlopeCap_nonneg dep lookahead c hk
      have hcl : |clampSymK tp.syncSlopeCap e.slope| ≤ tp.syncSlopeCap :=
        clampSymK_abs_le hcap_nn e.slope
      refine ⟨hcl, tNow, hnow, e.minRtt, hrtt_nn, hrtt_le, ?_⟩
      set rs := ((unifiedWorld dep p).clock dep.sender).read
      set rh := ((unifiedWorld dep p).clock dst).read
      set κp := hostPairClockRate dep p dst
      have hκp_nn : 0 ≤ κp := hostPairClockRate_nonneg dep p dst
      have hdrift : |(rh tNow - rs tNow) - (rh t_e - rs t_e)| ≤ κp * (now - e.refTime) := by
        have h1 := unifiedWorld_clockOffset_sub_abs_le_pair dep p dst t_e tNow
        simpa [rs, rh, κp, hnow, hte_read, abs_of_nonneg hage_nn] using h1
      have hdrift_w : |(rh tNow - rs tNow) - (rh t_e - rs t_e)| ≤ κp * tp.fenceAge :=
        hdrift.trans (mul_le_mul_of_nonneg_left hage_le hκp_nn)
      have hcl_age : |clampSymK tp.syncSlopeCap e.slope * (now - e.refTime)|
          ≤ tp.syncSlopeCap * tp.fenceAge := by
        rw [abs_mul, abs_of_nonneg hage_nn]
        exact mul_le_mul hcl hage_le hage_nn hcap_nn
      have hsplit : (rh tNow - rs tNow)
            - (e.off + clampSymK tp.syncSlopeCap e.slope * (now - e.refTime))
          = ((rh tNow - rs tNow) - (rh t_e - rs t_e))
            + ((rh t_e - rs t_e) - e.off)
            - clampSymK tp.syncSlopeCap e.slope * (now - e.refTime) := by ring
      change |(rh tNow - rs tNow)
        - (e.off + clampSymK tp.syncSlopeCap e.slope * (now - e.refTime))| ≤ _
      rw [hsplit]
      have htri1 := abs_sub
        (((rh tNow - rs tNow) - (rh t_e - rs t_e)) + ((rh t_e - rs t_e) - e.off))
        (clampSymK tp.syncSlopeCap e.slope * (now - e.refTime))
      have htri2 := abs_add_le
        ((rh tNow - rs tNow) - (rh t_e - rs t_e))
        ((rh t_e - rs t_e) - e.off)
      linarith

/-- `applySync` preserves `GoodSyncInfo` on `st.sync`. -/
theorem applySync_sync_good (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (peer : H) (now : ℝ)
    (st : AlgState H R ℝ) (info : AlgSyncInfo R ℝ)
    (hcur : ∀ s, st.sync = some s → GoodSyncInfo dep lookahead c knobs p peer s)
    (hnew : GoodSyncInfo dep lookahead c knobs p peer info) :
    ∀ s, (applySync knobs now st info).sync = some s →
      GoodSyncInfo dep lookahead c knobs p peer s := by
  intro s hs
  unfold applySync at hs; dsimp only at hs
  split_ifs at hs
  · injection hs with heq; subst heq; exact hnew
  · exact hcur s hs

end SyncInfoHelpers

/-! ## Section 2: Inductive Run Invariant `TightSyncInv` -/

section TightSyncInvariant

variable [DecidableEq H]

/-- Inductive synchronization & playback device-ring invariant for `unifiedTightSolution`
at step `n` on `UnifiedWorld`. -/
structure TightSyncInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  pend_good :
    ∀ h peer t1 t2,
      assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).pend peer none
        = some (t1, t2) →
      ∃ s₁ a₂ : Time,
        s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer h
            * PathSample.baseRtt (extractHyper p.1) peer h ≤ a₂
        ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
            n).toState.DueFrom (unifiedWorld dep p) a₂
        ∧ ((unifiedWorld dep p).clock peer).read s₁ = t1
        ∧ ((unifiedWorld dep p).clock h).read a₂ = t2
  inFlight_ping_good :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      ∀ t1, m.contents.1 = .ping t1 →
        ∃ s₁ : Time,
          s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) m.origin m.destination
              * PathSample.baseRtt (extractHyper p.1) m.origin m.destination ≤ m.reached
          ∧ m.reached ≤ m.arrival
          ∧ ((unifiedWorld dep p).clock m.origin).read s₁ = t1
  inFlight_pong_good :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      ∀ t1 t2 t3, m.contents.1 = .pong t1 t2 t3 →
        ∃ s₁ a₂ s₃ : Time,
          s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) m.destination m.origin
              * PathSample.baseRtt (extractHyper p.1) m.destination m.origin ≤ a₂
          ∧ a₂ ≤ s₃
          ∧ s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) m.origin m.destination
              * PathSample.baseRtt (extractHyper p.1) m.origin m.destination ≤ m.reached
          ∧ m.reached ≤ m.arrival
          ∧ ((unifiedWorld dep p).clock m.destination).read s₁ = t1
          ∧ ((unifiedWorld dep p).clock m.origin).read a₂ = t2
          ∧ ((unifiedWorld dep p).clock m.origin).read s₃ = t3
  peerSync_good :
    ∀ peer,
      let ps := assocGet
        (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).peerSync
        peer PeerSyncState.empty
      GoodHalfWin dep p knobs peer ps.prev2
        ∧ GoodHalfWin dep p knobs peer ps.prev1
        ∧ GoodHalfWin dep p knobs peer ps.cur
  edges_good :
    ∀ peer e,
      lookupEdge
        (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).edges peer
        = some e →
      GoodEdgeEst dep p knobs (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap peer e
        ∧ ∃ t_e : Time,
            ((unifiedWorld dep p).clock dep.sender).read t_e = e.refTime
            ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
                n).toState.DueFrom (unifiedWorld dep p) t_e
  inFlight_sync_good :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      (∀ info, m.contents.1 = .sync info →
        GoodSyncInfo dep lookahead c knobs p m.destination info)
      ∧ (∀ seq first capR tgt fr info, m.contents.1 = .audio seq first capR tgt fr info →
        GoodSyncInfo dep lookahead c knobs p m.destination info)
  remote_sync_good :
    ∀ h info, h ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).sync = some info →
      GoodSyncInfo dep lookahead c knobs p h info
  remote_pongFence_good :
    ∀ h t1 t3 t4, h ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).pongFence
        = some (t1, t3, t4) →
      ∃ s₁ s₃ s₄ : Time, s₁ < s₃ ∧ s₃ < s₄
        ∧ ((unifiedWorld dep p).clock h).read s₁ = t1
        ∧ ((unifiedWorld dep p).clock dep.sender).read s₃ = t3
        ∧ ((unifiedWorld dep p).clock h).read s₄ = t4
        ∧ t4 - t1 ≤ (tightParamsOfDeployment dep lookahead c knobs).pongRttCap
  outRing_good :
    ∀ r : Fin R,
      let h := dep.host r
      let stH := tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n
      assocGet stH.outCount r 0
        = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).askedNext r
      ∧ (assocGet stH.outRing r []).length
          ≤ (tightParamsOfDeployment dep lookahead c knobs).devWin
      ∧ (∀ (i : ℕ) (hi : i < (assocGet stH.outRing r []).length),
          (assocGet stH.outRing r [])[i].1 + (assocGet stH.outRing r []).length
            = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
                n).askedNext r + i)
      ∧ (∀ e ∈ assocGet stH.outRing r [],
          ((unifiedWorld dep p).clock h).read (((unifiedWorld dep p).speaker r).asked e.1)
            + dep.speakerLead r
            - 2 * outClampSpan (AlgConfig.ofDeployment dep) (2 * knobs.devWinHalf + 1) r
            - knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r ≤ e.2
          ∧ e.2 ≤ ((unifiedWorld dep p).clock h).read (((unifiedWorld dep p).speaker r).asked e.1)
            + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r + knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r)

private theorem edges_refTime_le_of_due (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    {e : Due R} {t_ev : Time}
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some e)
    (ht : (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p) e).1 = t_ev)
    (ih : TightSyncInv dep lookahead c knobs p la n) (peer : H) (ed : AlgEdgeEst ℝ)
    (hlk : lookupEdge
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).edges peer
      = some ed) :
    GoodEdgeEst dep p knobs (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap peer ed
      ∧ ed.refTime ≤ ((unifiedWorld dep p).clock dep.sender).read t_ev := by
  obtain ⟨hg, t_e, hte_read, hte_due⟩ := ih.edges_good peer ed hlk
  have hle : t_e ≤ t_ev := ht ▸ dueFrom_le_of_mem_due' hte_due (earliest_spec _ _ _ he).1
  exact ⟨hg, hte_read ▸ ((unifiedWorld dep p).clock dep.sender).strictMono.monotone hle⟩

private theorem outRing_good_congr (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (tp : DerivedParams ℝ) (r : Fin R)
    {cnt1 cnt0 ax1 ax0 : ℕ} {ring1 ring0 : List (ℕ × ℝ)}
    (hcnt : cnt1 = cnt0) (hring : ring1 = ring0) (hax : ax1 = ax0)
    (h0 : cnt0 = ax0 ∧ ring0.length ≤ tp.devWin
      ∧ (∀ (i : ℕ) (hi : i < ring0.length), ring0[i].1 + ring0.length = ax0 + i)
      ∧ (∀ e ∈ ring0,
          ((unifiedWorld dep p).clock (dep.host r)).read (((unifiedWorld dep p).speaker r).asked e.1)
            + dep.speakerLead r
            - 2 * outClampSpan (AlgConfig.ofDeployment dep) (2 * knobs.devWinHalf + 1) r
            - knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r ≤ e.2
          ∧ e.2 ≤ ((unifiedWorld dep p).clock (dep.host r)).read
              (((unifiedWorld dep p).speaker r).asked e.1)
            + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r + knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r)) :
    cnt1 = ax1 ∧ ring1.length ≤ tp.devWin
      ∧ (∀ (i : ℕ) (hi : i < ring1.length), ring1[i].1 + ring1.length = ax1 + i)
      ∧ (∀ e ∈ ring1,
          ((unifiedWorld dep p).clock (dep.host r)).read (((unifiedWorld dep p).speaker r).asked e.1)
            + dep.speakerLead r
            - 2 * outClampSpan (AlgConfig.ofDeployment dep) (2 * knobs.devWinHalf + 1) r
            - knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r ≤ e.2
          ∧ e.2 ≤ ((unifiedWorld dep p).clock (dep.host r)).read
              (((unifiedWorld dep p).speaker r).asked e.1)
            + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r + knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r) := by
  subst hcnt; subst hring; subst hax; exact h0

private theorem sendAll_askedNext {Msg : Type} (w : World H R) (h : H)
    (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).askedNext = st.askedNext := by
  induction sends generalizing st with
  | nil => rfl
  | cons _ _ ih =>
      simp only [CodedState.sendAll, List.foldl_cons]
      exact ih _

private theorem tightSyncInv_of_states_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n m : ℕ}
    (heq : (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la m
      = (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n)
    (ih : TightSyncInv dep lookahead c knobs p la n) :
    TightSyncInv dep lookahead c knobs p la m := by
  have hst : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h m
      = tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n := fun h => by
    unfold tightHostStateAt; rw [heq]
  exact
    { pend_good := fun h peer t1 t2 hp => by
        rw [hst h] at hp; rw [heq]; exact ih.pend_good h peer t1 t2 hp
      inFlight_ping_good := fun msg hm => by rw [heq] at hm; exact ih.inFlight_ping_good msg hm
      inFlight_pong_good := fun msg hm => by rw [heq] at hm; exact ih.inFlight_pong_good msg hm
      peerSync_good := fun peer => by dsimp only; rw [hst dep.sender]; exact ih.peerSync_good peer
      edges_good := fun peer ed hlk => by
        rw [hst dep.sender] at hlk; rw [heq]; exact ih.edges_good peer ed hlk
      inFlight_sync_good := fun msg hm => by rw [heq] at hm; exact ih.inFlight_sync_good msg hm
      remote_sync_good := fun h info hne hs => by
        rw [hst h] at hs; exact ih.remote_sync_good h info hne hs
      remote_pongFence_good := fun h t1 t3 t4 hne hf => by
        rw [hst h] at hf; exact ih.remote_pongFence_good h t1 t3 t4 hne hf
      outRing_good := fun r => by
        dsimp only; rw [hst (dep.host r), heq]; exact ih.outRing_good r }

private theorem stepHost_sends_from_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) (b : ℕ)
    (ih : TightSyncInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.handed b)) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let t_ev := w.source.handed b
    let now := (w.clock dep.sender).read t_ev
    let stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
    let obs := Observation.handed (H := H) (R := R) (Msg := AlgMsg H R ℝ × CodedSend)
      ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
    ∀ dst msg sym?, (dst, msg, sym?) ∈ (stepHost cfg tp dep.sender stS ⟨now, toAlgObs obs⟩).2.sends →
      (∀ t1, msg ≠ .ping t1)
      ∧ (∀ t1 t2 t3, msg ≠ .pong t1 t2 t3)
      ∧ (∀ info, msg ≠ .sync info)
      ∧ (∀ seq first capR tgt fr info, msg = .audio seq first capR tgt fr info →
          GoodSyncInfo dep lookahead c knobs p dst info) := by
  intro w cfg tp t_ev now stS obs dst msg sym? hmem
  have hcand := gateOutbound_mem' hmem
  dsimp only [stepHost, obs, toAlgObs] at hcand
  have hctrl : (stepHanded cfg tp dep.sender stS now
      ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)).ctrl = [] := rfl
  rw [hctrl, List.map_nil, List.append_nil] at hcand
  simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte, List.mem_map] at hcand
  obtain ⟨a, ha_mem, ha_eq⟩ := hcand
  injection ha_eq with hd_eq hrest
  injection hrest with hm_eq _
  subst hd_eq; subst hm_eq
  unfold stepHanded at ha_mem; dsimp only at ha_mem
  rw [List.mem_flatMap] at ha_mem
  obtain ⟨d', _, hd'⟩ := ha_mem
  by_cases hlost : (List.map (fun k => (k, w.target k)) (w.source.brings b)).isEmpty = true
  · rw [ite_eq_left hlost] at hd'; cases hd'
  · rw [ite_eq_right hlost] at hd'
    have hkey : (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w
        (.handed b)).1 = t_ev := rfl
    have hedge : ∀ ed, lookupEdge stS.edges d' = some ed →
        GoodEdgeEst dep p knobs tp.syncSlopeCap d' ed ∧ ed.refTime ≤ now := fun ed hlk =>
      edges_refTime_le_of_due dep lookahead c knobs p la n he hkey ih d' ed hlk
    have hsync : ∀ st' : AlgState H R ℝ, st'.edges = stS.edges →
        GoodSyncInfo dep lookahead c knobs p d' (syncInfoFor tp st' d' now) := fun st' hed =>
      syncInfoFor_good dep lookahead c hk p st' d' rfl (fun ed hlk => hedge ed (hed ▸ hlk))
    rcases List.mem_cons.mp hd' with rfl | hpar
    · refine ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h), ?_⟩
      intro _ _ _ _ _ info heq; injection heq with _ _ _ _ _ hinfo; subst hinfo; exact hsync _ rfl
    · cases hp : pacedParitySlot tp.fecK _ stS.capCount with
      | none => rw [hp] at hpar; cases hpar
      | some j =>
          rw [hp] at hpar; dsimp only at hpar
          by_cases hok : ((List.range tp.fecK).all fun m =>
              stS.cache.any fun e => e.1 == (stS.capCount / tp.fecK - 1) * tp.fecK + m) = true
          · rw [ite_eq_left hok, List.mem_singleton] at hpar; subst hpar
            refine ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h),
              fun _ h => (by cases h), ?_⟩
            intro _ _ _ _ _ info heq; injection heq with _ _ _ _ _ hinfo; subst hinfo
            exact hsync _ rfl
          · rw [ite_eq_right hok] at hpar; cases hpar

private theorem stepHost_handed_state_fields (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) :
    let st' := (stepHost cfg tp h st ⟨now, .handed frames rep⟩).1
    st'.pend = st.pend ∧ st'.peerSync = st.peerSync ∧ st'.edges = st.edges
      ∧ st'.sync = st.sync ∧ st'.pongFence = st.pongFence
      ∧ st'.outCount = st.outCount ∧ st'.outRing = st.outRing := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepHost_asked_state_fields (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    let res := stepHost cfg tp h st ⟨now, .asked r outs rep⟩
    res.1.pend = st.pend ∧ res.1.peerSync = st.peerSync ∧ res.1.edges = st.edges
      ∧ res.1.sync = st.sync ∧ res.1.pongFence = st.pongFence
      ∧ res.2.sends = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold stepHost stepAsked; dsimp only
  have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
      (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
  rw [h1]; rfl

private theorem stepHost_timer_state_fields (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) :
    let st' := (stepHost cfg tp h st ⟨now, .timer⟩).1
    st'.pend = st.pend ∧ st'.peerSync = st.peerSync ∧ st'.edges = st.edges
      ∧ st'.sync = st.sync ∧ st'.pongFence = st.pongFence
      ∧ st'.outCount = st.outCount ∧ st'.outRing = st.outRing := by
  unfold stepHost stepTimer; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem tightSyncInv_step_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) (n b : ℕ)
    (ih : TightSyncInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.handed b)) :
    TightSyncInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set t_ev := w.source.handed b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
  have hnext : σ.states w la (n + 1) = { st.handle σ w la dep.sender t_ev obs with handedNext := b + 1 } := by
    change st.step σ w la = _
    unfold CodedState.step; rw [he]; rfl
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have hkey_eq : (st.toState.key w (.handed b)).1 = t_ev := rfl
  have htime_eq : σ.eventTime w la n = t_ev := by unfold CodedSolution.eventTime; rw [he]; rfl
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
    have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
    rwa [hkey_eq] at h1
  have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = dep.sender then
          (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hnext]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h' t_ev obs st rfl
  have hf := stepHost_handed_state_fields cfg tp dep.sender
    (tightHostStateAt dep lookahead c knobs w la dep.sender n)
    ((w.clock dep.sender).read t_ev) ((w.source.brings b).map fun k => (k, w.target k))
    (w.source.reported b)
  have hsend := stepHost_sends_from_handed dep lookahead c hk p la n b ih he
  have hfield_eq : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
        = (tightHostStateAt dep lookahead c knobs w la h' n).pend
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
          = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
          = (tightHostStateAt dep lookahead c knobs w la h' n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
          = (tightHostStateAt dep lookahead c knobs w la h' n).sync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
          = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).outCount
          = (tightHostStateAt dep lookahead c knobs w la h' n).outCount
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).outRing
          = (tightHostStateAt dep lookahead c knobs w la h' n).outRing := fun h' => by
    rw [hviews_eq h']; by_cases hEq : h' = dep.sender
    · subst hEq; rw [ite_eq_left rfl]; exact hf
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
      ∃ dst msg sym?,
        (dst, msg, sym?) ∈ (stepHost cfg tp dep.sender
          (tightHostStateAt dep lookahead c knobs w la dep.sender n)
          ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).2.sends
        ∧ m.origin = dep.sender ∧ m.destination = dst ∧ m.contents.1 = msg
        ∧ t_ev < m.reached ∧ m.reached ≤ m.arrival := by
    intro m hm; rw [hnext] at hm
    rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n dep.sender t_ev obs st
      rfl hm with h1 | ⟨dst, msg, sym?, hsm, ho, hd, hc, hr1, hr2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨dst, msg, sym?, hsm, ho, hd, congrArg Prod.fst hc, hr1, hr2⟩
  refine
    { pend_good := fun h peer t1 t2 hp => by
        rw [(hfield_eq h).1] at hp
        obtain ⟨s₁, a₂, h12, hda, h1, h2⟩ := ih.pend_good h peer t1 t2 hp
        have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
        exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, h1, h2⟩
      inFlight_ping_good := fun m hm t1 hm1 => by
        rcases hinf m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
        · exact ih.inFlight_ping_good m hold t1 hm1
        · exact False.elim ((hsend dst msg sym? hsm).1 t1 (hmc.symm.trans hm1))
      inFlight_pong_good := fun m hm t1 t2 t3 hm1 => by
        rcases hinf m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
        · exact ih.inFlight_pong_good m hold t1 t2 t3 hm1
        · exact False.elim ((hsend dst msg sym? hsm).2.1 t1 t2 t3 (hmc.symm.trans hm1))
      peerSync_good := fun peer => by
        dsimp only; rw [(hfield_eq dep.sender).2.1]; exact ih.peerSync_good peer
      edges_good := fun peer ed hlk => by
        rw [(hfield_eq dep.sender).2.2.1] at hlk
        obtain ⟨hg, t_e, hte, hde⟩ := ih.edges_good peer ed hlk
        have hle : t_e ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hde (earliest_spec _ _ _ he).1
        exact ⟨hg, t_e, hte, dueFrom_mono_time' hle hdue_step⟩
      inFlight_sync_good := fun m hm => by
        rcases hinf m hm with hold | ⟨dst, msg, sym?, hsm, _, hd, hmc, _, _⟩
        · exact ih.inFlight_sync_good m hold
        · refine ⟨fun info hi => False.elim ((hsend dst msg sym? hsm).2.2.1 info (hmc.symm.trans hi)),
            fun seq first capR tgt fr info ha => ?_⟩
          rw [hd]
          exact (hsend dst msg sym? hsm).2.2.2 seq first capR tgt fr info (hmc.symm.trans ha)
      remote_sync_good := fun h info hne hs => by
        rw [(hfield_eq h).2.2.2.1] at hs; exact ih.remote_sync_good h info hne hs
      remote_pongFence_good := fun h t1 t3 t4 hne hf' => by
        rw [(hfield_eq h).2.2.2.2.1] at hf'; exact ih.remote_pongFence_good h t1 t3 t4 hne hf'
      outRing_good := fun r => by
        dsimp only
        have hax : (σ.states w la (n + 1)).askedNext r = st.askedNext r := by
          rw [hnext]; simp [CodedState.handle, sendAll_askedNext, CodedState.observe]
        exact outRing_good_congr dep p knobs tp r
          (congrArg (fun m => assocGet m r 0) (hfield_eq (dep.host r)).2.2.2.2.2.1)
          (congrArg (fun m => assocGet m r []) (hfield_eq (dep.host r)).2.2.2.2.2.2)
          hax (ih.outRing_good r) }

private theorem tightSyncInv_step_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (n : ℕ) (r : Fin R) (b : ℕ)
    (ih : TightSyncInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.asked r b)) :
    TightSyncInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set h := dep.host r
  set t_ev := (w.speaker r).asked b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hnext : σ.states w la (n + 1)
      = { st.handle σ w la h t_ev obs with askedNext := Function.update st.askedNext r (b + 1) } := by
    change st.step σ w la = _
    unfold CodedState.step; rw [he]; rfl
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have hkey_eq : (st.toState.key w (.asked r b)).1 = t_ev := rfl
  have htime_eq : σ.eventTime w la n = t_ev := by unfold CodedSolution.eventTime; rw [he]; rfl
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
    have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
    rwa [hkey_eq] at h1
  have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hnext]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st rfl
  have hf := stepHost_asked_state_fields cfg tp h
    (tightHostStateAt dep lookahead c knobs w la h n)
    ((w.clock h).read t_ev) r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hfield_eq : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
        = (tightHostStateAt dep lookahead c knobs w la h' n).pend
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
          = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
          = (tightHostStateAt dep lookahead c knobs w la h' n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
          = (tightHostStateAt dep lookahead c knobs w la h' n).sync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
          = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence := fun h' => by
    rw [hviews_eq h']; by_cases hEq : h' = h
    · subst hEq; rw [ite_eq_left rfl]; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := by
    intro m hm; rw [hnext] at hm
    rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n h t_ev obs st rfl hm
      with h1 | ⟨_, _, _, hsm, _, _, _, _, _⟩
    · exact h1
    · dsimp only [obs, toAlgObs] at hsm; rw [hf.2.2.2.2.2] at hsm; cases hsm
  have hb_eq : st.askedNext r = b := by
    have hmem := (earliest_spec _ _ _ he).1
    rcases st.toState.mem_due hmem with h1 | ⟨r', h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩
    · cases h1
    · injection h2 with hr' hb'; subst hr'; exact hb'.symm
    · cases h3
    · cases h4
  refine
    { pend_good := fun h' peer t1 t2 hp => by
        rw [(hfield_eq h').1] at hp
        obtain ⟨s₁, a₂, h12, hda, h1, h2⟩ := ih.pend_good h' peer t1 t2 hp
        have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
        exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, h1, h2⟩
      inFlight_ping_good := fun m hm => ih.inFlight_ping_good m (hinf m hm)
      inFlight_pong_good := fun m hm => ih.inFlight_pong_good m (hinf m hm)
      peerSync_good := fun peer => by
        dsimp only; rw [(hfield_eq dep.sender).2.1]; exact ih.peerSync_good peer
      edges_good := fun peer ed hlk => by
        rw [(hfield_eq dep.sender).2.2.1] at hlk
        obtain ⟨hg, t_e, hte, hde⟩ := ih.edges_good peer ed hlk
        have hle : t_e ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hde (earliest_spec _ _ _ he).1
        exact ⟨hg, t_e, hte, dueFrom_mono_time' hle hdue_step⟩
      inFlight_sync_good := fun m hm => ih.inFlight_sync_good m (hinf m hm)
      remote_sync_good := fun h' info hne hs => by
        rw [(hfield_eq h').2.2.2.1] at hs; exact ih.remote_sync_good h' info hne hs
      remote_pongFence_good := fun h' t1 t3 t4 hne hf' => by
        rw [(hfield_eq h').2.2.2.2] at hf'; exact ih.remote_pongFence_good h' t1 t3 t4 hne hf'
      outRing_good := fun r' => by
        dsimp only
        rw [hviews_eq (dep.host r'), hnext]
        dsimp only
        by_cases hrr : r' = r
        · subst hrr
          rw [ite_eq_left rfl, Function.update_self]
          obtain ⟨hcnt0, _, hcon0, hmem0⟩ := ih.outRing_good r'
          have hcnt_b : assocGet (tightHostStateAt dep lookahead c knobs w la h n).outCount r' 0 = b :=
            hcnt0.trans hb_eq
          let now := (w.clock h).read t_ev
          let first := ((w.speaker r').block b).head?.getD 0
          let safeRep0 := safeOutReport cfg knobs r' now
            ((w.speaker r').reported b)
          let safeRep := sSub safeRep0
            (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.outBlock r'))) cfg.rate)
          let resid := sSub safeRep (sMul (AlgScalar.ofNat b) (cfg.outBlockDur r'))
          have hcnt_step : assocGet (stepHost cfg tp h
              (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨now, toAlgObs obs⟩).1.outCount r' 0 = b + 1 := by
            dsimp only [obs, toAlgObs]; unfold stepHost stepAsked; dsimp only
            rw [assocGet_assocSet_self, hcnt_b]
          have hring_step : assocGet (stepHost cfg tp h
              (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨now, toAlgObs obs⟩).1.outRing r' []
              = pushBounded tp.devWin (b, resid)
                  (assocGet (tightHostStateAt dep lookahead c knobs w la h n).outRing r' []) := by
            dsimp only [obs, toAlgObs]; unfold stepHost stepAsked updateDevOrigin; dsimp only
            rw [assocGet_assocSet_self, hcnt_b]; rfl
          rw [hcnt_step, hring_step]
          have hdev_pos : 1 ≤ tp.devWin := by
            unfold tp tightParamsOfDeployment deriveParams; dsimp only; omega
          refine ⟨rfl, ?_, ?_, ?_⟩
          · rw [pushBounded_length]; exact min_le_left _ _
          · intro i hi
            have hcon0' : ∀ (j : ℕ) (hj : j < (assocGet (tightHostStateAt dep lookahead c knobs w la
                h n).outRing r' []).length),
                (assocGet (tightHostStateAt dep lookahead c knobs w la h n).outRing r' [])[j].1
                  + (assocGet (tightHostStateAt dep lookahead c knobs w la h n).outRing r' []).length
                  = b + j := fun j hj => (hcon0 j hj).trans (by rw [hb_eq])
            exact pushBounded_consec hdev_pos _ _ hcon0' i hi
          · intro e he'
            rcases pushBounded_mem tp.devWin _ _ he' with hold | hnew
            · exact hmem0 e hold
            · rw [hnew]
              have hhead : first = b * cfg.outBlock r' := by
                dsimp only [first]; rw [outBlock_eq dep r']
                unfold PlaybackDevice.block
                have hpos := dep.devBlockSize_pos (some (dep.device r'))
                have hsub : (b + 1) * dep.devBlockSize (some (dep.device r'))
                    - b * dep.devBlockSize (some (dep.device r'))
                    = dep.devBlockSize (some (dep.device r')) := by
                  rw [add_mul, one_mul, Nat.add_sub_cancel_left]
                change ((List.range' (b * dep.devBlockSize (some (dep.device r')))
                  ((b + 1) * dep.devBlockSize (some (dep.device r'))
                    - b * dep.devBlockSize (some (dep.device r')))).head?.getD 0)
                  = b * dep.devBlockSize (some (dep.device r'))
                rw [hsub]
                cases hsz : dep.devBlockSize (some (dep.device r')) with
                | zero => omega
                | succ m => simp [List.range']
              have hsr : safeRep = safeRep0 := by
                dsimp only [safeRep]; rw [hhead]
                change safeRep0 - (((b * cfg.outBlock r' : ℕ) : ℝ)
                  - ((b * cfg.outBlock r' : ℕ) : ℝ)) / cfg.rate = safeRep0
                ring
              obtain ⟨hlo, hhi⟩ := safeOutReport_bounds dep hk r'
                now ((w.speaker r').reported b)
              change now + dep.speakerLead r'
                  - 2 * outClampSpan cfg (2 * knobs.devWinHalf + 1) r' - knobs.devClampTol
                  - (b : ℝ) * cfg.outBlockDur r'
                  ≤ safeRep - (b : ℝ) * cfg.outBlockDur r'
                ∧ safeRep - (b : ℝ) * cfg.outBlockDur r'
                  ≤ now + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r' + knobs.devClampTol
                  - (b : ℝ) * cfg.outBlockDur r'
              rw [hsr]; constructor <;> linarith
        · simp only [Function.update_of_ne hrr]
          by_cases hhh : dep.host r' = h
          · rw [ite_eq_left hhh]
            have hcnt_ne : assocGet (stepHost cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.outCount r' 0
                = assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r') n).outCount r' 0 := by
              dsimp only [obs, toAlgObs]; unfold stepHost stepAsked; dsimp only
              rw [assocGet_assocSet_ne _ (Ne.symm hrr) _ _, hhh]
            have hring_ne : assocGet (stepHost cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.outRing r' []
                = assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r') n).outRing r' [] := by
              dsimp only [obs, toAlgObs]; unfold stepHost stepAsked; dsimp only
              rw [assocGet_assocSet_ne _ (Ne.symm hrr) _ _, hhh]
            exact outRing_good_congr dep p knobs tp r' hcnt_ne hring_ne rfl (ih.outRing_good r')
          · rw [ite_eq_right hhh]
            exact ih.outRing_good r' }

private theorem stepReceived_audio_ctrl_feedback (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (origin : H) (seq first : ℕ) (capR tgt : ℝ)
    (fr : Bool) (info : AlgSyncInfo R ℝ) (brought : List ℕ) (stamp : ℝ)
    {c : H × AlgMsg H R ℝ}
    (hc : c ∈ (stepReceived cfg tp h st now origin
      (.audio seq first capR tgt fr info) brought stamp).ctrl) :
    ∃ ep ms stats, c.2 = AlgMsg.feedback ep ms stats := by
  unfold stepReceived at hc; dsimp only at hc
  split_ifs at hc
  · cases hc
  · unfold receiveAudio at hc; dsimp only at hc
    split_ifs at hc <;> first
      | (rw [List.mem_singleton] at hc; exact ⟨_, _, _, congrArg Prod.snd hc⟩)
      | cases hc

private theorem receiveFeedback_snd_info (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (origin : H) (st : AlgState H R ℝ) (now : ℝ) (fbEpoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × AlgSpeakerStats ℝ)) {x : H × AlgMsg H R ℝ × ℕ × ℕ}
    (hx : x ∈ (receiveFeedback cfg p origin st now fbEpoch missing stats).2) :
    ∃ st1 : AlgState H R ℝ, st1.edges = st.edges ∧ x.1 = origin
      ∧ ∃ e ∈ st.cache,
          x.2.1 = AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false (syncInfoFor p st1 origin now) := by
  unfold receiveFeedback at hx; dsimp only at hx
  let emptyS := AlgSpeakerStats.empty (K := ℝ) p.knobs.latGrid
  let nextStats := if fbEpoch == st.epochId then
      stats.foldl (fun acc x =>
        if (assocGet acc x.1 emptyS).total ≤ x.2.total then assocSet acc x.1 x.2
        else acc) st.curRoundStats
    else st.curRoundStats
  let qAll := sortDedupNat missing
  let newNacks := assocGet st.dstNacks origin 0 + qAll.length
  let nextNacks := if qAll.isEmpty then st.dstNacks else assocSet st.dstNacks origin newNacks
  let nextFec := if qAll.isEmpty then st.fecPar
    else
      let targetPar := feedbackParity p newNacks qAll
      assocSet st.fecPar origin (max (assocGet st.fecPar origin 0) targetPar)
  let st1 : AlgState H R ℝ :=
    { st with curRoundStats := nextStats, dstNacks := nextNacks, fecPar := nextFec }
  refine ⟨st1, rfl, ?_⟩
  have hfold_gen : ∀ (xs : List ℕ)
      (f : (List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) → ℕ →
        (List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))),
      (∀ acc s y, y ∈ (f acc s).1 → y ∈ acc.1 ∨
        (y.1 = origin ∧ ∃ e ∈ st.cache,
          y.2.1 = AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false (syncInfoFor p st1 origin now))) →
      ∀ init y, y ∈ (xs.foldl f init).1 → y ∈ init.1 ∨
        (y.1 = origin ∧ ∃ e ∈ st.cache,
          y.2.1 = AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false (syncInfoFor p st1 origin now)) := by
    intro xs f hf
    induction xs with
    | nil => intro init y hy; exact Or.inl hy
    | cons s xs ih =>
        intro init y hy
        rcases ih (f init s) y hy with h1 | h2
        · exact hf init s y h1
        · exact Or.inr h2
  by_cases hp : ((assocGet st.log (.audioRetx, origin) []).all fun y =>
      AlgScalar.le p.knobs.retxPace (sSub now y.1)) = true
  · rw [ite_eq_left hp] at hx
    rcases hfold_gen qAll _ (fun acc s y hy => by
      by_cases hcond : (decide (acc.1.length < p.arqBatchCap)
          && !acc.2.any fun e => e.1 == s && AlgScalar.lt (sSub now e.2) p.knobs.retxCooldown) = true
      · rw [ite_eq_left hcond] at hy
        cases hfd : st.cache.find? fun e =>
            e.1 == s && AlgScalar.le (sSub now e.2.2.1) p.knobs.maxLat with
        | none => rw [hfd] at hy; exact Or.inl hy
        | some e =>
            rw [hfd] at hy
            rcases List.mem_append.mp hy with h1 | h2
            · exact Or.inl h1
            · rw [List.mem_singleton] at h2; subst h2
              exact Or.inr ⟨rfl, e, List.mem_of_find?_eq_some hfd, rfl⟩
      · rw [ite_eq_right hcond] at hy; exact Or.inl hy) ([], assocGet st.lastRetx origin []) x hx with hnil | hok
    · cases hnil
    · exact hok
  · rw [ite_eq_right hp] at hx; cases hx

private theorem tightSyncInv_step_arrival (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) (n idx : ℕ)
    (ih : TightSyncInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx)) :
    TightSyncInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hm0 : st.inFlight[idx]? with
  | none =>
      have hnext : σ.states w la (n + 1) = st := by
        change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hm0]
      exact tightSyncInv_of_states_eq dep lookahead c knobs p la hnext ih
  | some m0 =>
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
      set h := m0.destination
      set t_ev := m0.arrival
      set stamp := (w.clock h).read m0.reached
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
        .received m0.origin m0.contents (st.brought m0) stamp
      have hnext : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hm0]
      have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hm0
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by
        simp [State.key, hm0, t_ev]
      have htime_eq : σ.eventTime w la n = t_ev := by
        unfold CodedSolution.eventTime; rw [he]; exact hkey_eq
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
        have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
        rwa [hkey_eq] at h1
      have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hnext]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hinf_step : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
          ∃ dst msg sym?,
            (dst, msg, sym?) ∈ (stepHost cfg tp h
              (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends
            ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg
            ∧ t_ev < m.reached ∧ m.reached ≤ m.arrival := by
        intro m hm; rw [hnext] at hm
        rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n h t_ev obs st0
          rfl hm with h1 | ⟨dst, msg, sym?, hsm, ho, hd, hc, hr1, hr2⟩
        · exact Or.inl (List.mem_of_mem_eraseIdx h1)
        · exact Or.inr ⟨dst, msg, sym?, hsm, ho, hd, congrArg Prod.fst hc, hr1, hr2⟩
      have hout_pres : ∀ stH,
          (stepHost cfg tp h stH ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.outCount = stH.outCount
          ∧ (stepHost cfg tp h stH ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.outRing = stH.outRing := by
        intro stH
        unfold stepHost; dsimp only [obs, toAlgObs]
        unfold stepReceived
        cases m0.contents.1 <;> dsimp only
        · split_ifs <;> exact ⟨rfl, rfl⟩
        · by_cases hss : h = cfg.sender
          · rw [ite_eq_left hss]
            cases (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock h).read t_ev) _ _ _ stamp _).2 <;>
              exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hss]; split_ifs <;> exact ⟨rfl, rfl⟩
        · split_ifs <;> exact ⟨rfl, rfl⟩
        · split_ifs <;> exact ⟨rfl, rfl⟩
        · split_ifs <;> exact ⟨rfl, rfl⟩
      have hax : ∀ r', (σ.states w la (n + 1)).askedNext r' = st.askedNext r' := fun r' => by
        rw [hnext]; simp only [CodedState.handle, sendAll_askedNext, CodedState.observe]; rfl
      have houtRing_next : ∀ r' : Fin R,
          let h' := dep.host r'
          let stH := tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          assocGet stH.outCount r' 0 = (σ.states w la (n + 1)).askedNext r'
          ∧ (assocGet stH.outRing r' []).length ≤ tp.devWin
          ∧ (∀ (i : ℕ) (hi : i < (assocGet stH.outRing r' []).length),
              (assocGet stH.outRing r' [])[i].1 + (assocGet stH.outRing r' []).length
                = (σ.states w la (n + 1)).askedNext r' + i)
          ∧ (∀ e ∈ assocGet stH.outRing r' [],
              (w.clock h').read ((w.speaker r').asked e.1) + dep.speakerLead r'
                - 2 * outClampSpan cfg (2 * knobs.devWinHalf + 1) r' - knobs.devClampTol
                - (e.1 : ℝ) * cfg.outBlockDur r' ≤ e.2
              ∧ e.2 ≤ (w.clock h').read ((w.speaker r').asked e.1)
                + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r'
                + knobs.devClampTol - (e.1 : ℝ) * cfg.outBlockDur r') := fun r' => by
        dsimp only
        have hcnt_eq : assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r')
            (n + 1)).outCount r' 0
            = assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r') n).outCount r' 0 := by
          rw [hviews_eq (dep.host r')]
          by_cases hEq : dep.host r' = h
          · rw [ite_eq_left hEq, (hout_pres _).1, hEq]
          · rw [ite_eq_right hEq]
        have hring_eq : assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r')
            (n + 1)).outRing r' []
            = assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r') n).outRing r' [] := by
          rw [hviews_eq (dep.host r')]
          by_cases hEq : dep.host r' = h
          · rw [ite_eq_left hEq, (hout_pres _).2, hEq]
          · rw [ite_eq_right hEq]
        exact outRing_good_congr dep p knobs tp r' hcnt_eq hring_eq (hax r') (ih.outRing_good r')
      have hno_sends_helper :
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] →
          ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun hnil m hm => by
        rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _, _, _, _, _⟩
        · exact hold
        · rw [hnil] at hsm; cases hsm
      have hpend_adv : ∀ h' peer t1 t2,
          assocGet (tightHostStateAt dep lookahead c knobs w la h' n).pend peer none = some (t1, t2) →
          ∃ s₁ a₂ : Time,
            s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer h'
                * PathSample.baseRtt (extractHyper p.1) peer h' ≤ a₂
            ∧ (σ.states w la (n + 1)).toState.DueFrom w a₂
            ∧ (w.clock peer).read s₁ = t1 ∧ (w.clock h').read a₂ = t2 := fun h' peer t1 t2 hp => by
        obtain ⟨s₁, a₂, h12, hda, h1, h2⟩ := ih.pend_good h' peer t1 t2 hp
        have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
        exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, h1, h2⟩
      have hedge_adv : ∀ peer ed,
          lookupEdge (tightHostStateAt dep lookahead c knobs w la dep.sender n).edges peer = some ed →
          GoodEdgeEst dep p knobs tp.syncSlopeCap peer ed
            ∧ ∃ t_e : Time, (w.clock dep.sender).read t_e = ed.refTime
              ∧ (σ.states w la (n + 1)).toState.DueFrom w t_e := fun peer ed hlk => by
        obtain ⟨hg, t_e, hte, hde⟩ := ih.edges_good peer ed hlk
        have hle : t_e ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hde (earliest_spec _ _ _ he).1
        exact ⟨hg, t_e, hte, dueFrom_mono_time' hle hdue_step⟩
      -- Case split on the received message constructor
      cases hmsg : m0.contents.1 with
      | ping t1 =>
          have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
            unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
            have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1]; rfl
          have hinf := hno_sends_helper hsends_nil
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
                  = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          refine
            { pend_good := fun h' peer t1' t2' hp => by
                rw [hviews_eq h'] at hp
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hp
                  unfold stepHost at hp; dsimp only [obs, toAlgObs] at hp; rw [hmsg] at hp
                  unfold stepReceived at hp; dsimp only at hp
                  split_ifs at hp
                  · by_cases hpEq : peer = m0.origin
                    · subst hpEq
                      rw [assocGet_assocSet_self] at hp
                      injection hp with hp'; injection hp' with ht1' ht2'; subst ht1'; subst ht2'
                      obtain ⟨s₁, hs1r, hra, hr1⟩ := ih.inFlight_ping_good m0 hm0_mem t1 hmsg
                      exact ⟨s₁, m0.reached, hs1r, dueFrom_mono_time' hra hdue_step, hr1, rfl⟩
                    · rw [assocGet_assocSet_ne _ (Ne.symm hpEq)] at hp
                      exact hpend_adv h peer t1' t2' hp
                  · exact hpend_adv h peer t1' t2' hp
                · rw [ite_eq_right hEq] at hp; exact hpend_adv h' peer t1' t2' hp
              inFlight_ping_good := fun m hm => ih.inFlight_ping_good m (hinf m hm)
              inFlight_pong_good := fun m hm => ih.inFlight_pong_good m (hinf m hm)
              peerSync_good := fun peer => by
                dsimp only; rw [(hst_other dep.sender).1]; exact ih.peerSync_good peer
              edges_good := fun peer ed hlk => by
                rw [(hst_other dep.sender).2.1] at hlk; exact hedge_adv peer ed hlk
              inFlight_sync_good := fun m hm => ih.inFlight_sync_good m (hinf m hm)
              remote_sync_good := fun h' info hne hs => by
                rw [(hst_other h').2.2.1] at hs; exact ih.remote_sync_good h' info hne hs
              remote_pongFence_good := fun h' t1' t3' t4' hne hf' => by
                rw [(hst_other h').2.2.2] at hf'; exact ih.remote_pongFence_good h' t1' t3' t4' hne hf'
              outRing_good := houtRing_next }
      | pong t1 t2 t3 =>
          obtain ⟨s₁, a₂, s₃, h12, h23, h3r, hra, hr1, hr2, hr3⟩ :=
            ih.inFlight_pong_good m0 hm0_mem t1 t2 t3 hmsg
          have hpend_same : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              by_cases hss : h = cfg.sender
              · rw [ite_eq_left hss]
                cases (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock h).read t_ev) t1 t2 t3 stamp _).2 <;>
                  exact ⟨rfl, rfl⟩
              · rw [ite_eq_right hss]; split_ifs <;> exact ⟨rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl⟩
          -- Prove sender `peerSync_good`, `edges_good`, and emitted `.sync` `GoodSyncInfo`
          by_cases hs : h = dep.sender
          · have hr1_s : (w.clock dep.sender).read s₁ = t1 := by rwa [← hs]
            have h12_s : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender m0.origin
                * PathSample.baseRtt (extractHyper p.1) dep.sender m0.origin ≤ a₂ := by rwa [← hs]
            have h3r_s : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) m0.origin dep.sender
                * PathSample.baseRtt (extractHyper p.1) m0.origin dep.sender ≤ m0.reached := by rwa [← hs]
            have hupd := updatePeerSync_good dep p (knobs := knobs) tp.syncSlopeCap
              (tightParams_syncSlopeCap_nonneg dep lookahead c hk) m0.origin (tNow := t_ev) h12_s h3r_s
              hr1_s hr2 hr3 rfl rfl
              (ih.peerSync_good m0.origin).1 (ih.peerSync_good m0.origin).2.1
              (ih.peerSync_good m0.origin).2.2
            set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
            set res := updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev) t1 t2 t3
              ((w.clock dep.sender).read m0.reached)
              (assocGet stS.peerSync m0.origin PeerSyncState.empty)
            have hstep_eq : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩)
                = stepHost cfg tp dep.sender stS
                  ⟨(w.clock dep.sender).read t_ev,
                    .received m0.origin (.pong t1 t2 t3) ((st.brought m0).sort (· ≤ ·))
                      ((w.clock dep.sender).read m0.reached)⟩ := by
              simp only [obs, toAlgObs, hmsg, stamp, stS, hs]
            have hpeer_next : ∀ peer,
                let ps := assocGet
                  (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).peerSync
                  peer PeerSyncState.empty
                GoodHalfWin dep p knobs peer ps.prev2
                  ∧ GoodHalfWin dep p knobs peer ps.prev1
                  ∧ GoodHalfWin dep p knobs peer ps.cur := fun peer => by
              dsimp only
              rw [hviews_eq dep.sender, ite_eq_left hs.symm, hstep_eq]
              have hps_eq : (stepHost cfg tp dep.sender stS
                  ⟨(w.clock dep.sender).read t_ev,
                    .received m0.origin (.pong t1 t2 t3) ((st.brought m0).sort (· ≤ ·))
                      ((w.clock dep.sender).read m0.reached)⟩).1.peerSync
                  = assocSet stS.peerSync m0.origin res.1 := by
                unfold stepHost stepReceived; dsimp only
                simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte]
                cases (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read t_ev) t1 t2 t3
                  ((w.clock cfg.sender).read m0.reached)
                  (assocGet stS.peerSync m0.origin PeerSyncState.empty)).2 <;> rfl
              rw [hps_eq]
              by_cases hpe : peer = m0.origin
              · subst hpe; rw [assocGet_assocSet_self]; exact ⟨hupd.1, hupd.2.1, hupd.2.2.1⟩
              · rw [assocGet_assocSet_ne _ (Ne.symm hpe)]; exact ih.peerSync_good peer
            have hedges_next : ∀ peer ed,
                lookupEdge (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges
                    peer = some ed →
                GoodEdgeEst dep p knobs tp.syncSlopeCap peer ed
                  ∧ ∃ t_e : Time, (w.clock dep.sender).read t_e = ed.refTime
                    ∧ (σ.states w la (n + 1)).toState.DueFrom w t_e := fun peer ed hlk => by
              rw [hviews_eq dep.sender, ite_eq_left hs.symm, hstep_eq] at hlk
              unfold stepHost stepReceived at hlk; dsimp only at hlk
              simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte] at hlk
              cases hres2 : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read t_ev) t1 t2 t3
                  ((w.clock cfg.sender).read m0.reached)
                  (assocGet stS.peerSync m0.origin PeerSyncState.empty)).2 with
              | none =>
                  rw [hres2] at hlk; exact hedge_adv peer ed hlk
              | some eNew =>
                  rw [hres2] at hlk; dsimp only at hlk
                  by_cases hpe : peer = m0.origin
                  · subst hpe
                    rw [lookupEdge_setEdgeEst_self] at hlk
                    injection hlk with heq; subst heq
                    obtain ⟨hge, href⟩ := hupd.2.2.2 eNew hres2
                    exact ⟨hge, t_ev, href.symm, hdue_step⟩
                  · rw [lookupEdge_setEdgeEst_ne _ (Ne.symm hpe)] at hlk
                    exact hedge_adv peer ed hlk
            have hsends_good : ∀ dst msg sym?,
                (dst, msg, sym?) ∈ (stepHost cfg tp h
                  (tightHostStateAt dep lookahead c knobs w la h n)
                  ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
                ∃ info, msg = .sync info ∧ GoodSyncInfo dep lookahead c knobs p dst info := by
              intro dst msg sym? hsm
              rw [hstep_eq] at hsm
              have hcand := gateOutbound_mem' hsm
              dsimp only [stepHost] at hcand
              unfold stepReceived at hcand; dsimp only at hcand
              simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte] at hcand
              cases hres2 : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read t_ev) t1 t2 t3
                  ((w.clock cfg.sender).read m0.reached)
                  (assocGet stS.peerSync m0.origin PeerSyncState.empty)).2 with
              | none =>
                  rw [hres2] at hcand; simp at hcand
              | some eNew =>
                  rw [hres2] at hcand
                  simp only [List.map_nil, List.nil_append, List.mem_map] at hcand
                  obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
                  injection heq with hd' hrest; injection hrest with hm' _
                  subst hd'; subst hm'
                  obtain ⟨hge_new, href_new⟩ := hupd.2.2.2 eNew hres2
                  have hed_new : ∀ peer ed, lookupEdge (setEdgeEst stS.edges m0.origin eNew) peer
                      = some ed → GoodEdgeEst dep p knobs tp.syncSlopeCap peer ed
                        ∧ ed.refTime ≤ (w.clock dep.sender).read t_ev := fun peer ed hlk => by
                    by_cases hpe : peer = m0.origin
                    · subst hpe; rw [lookupEdge_setEdgeEst_self] at hlk
                      injection hlk with heq'; subst heq'; exact ⟨hge_new, href_new.le⟩
                    · rw [lookupEdge_setEdgeEst_ne _ (Ne.symm hpe)] at hlk
                      exact edges_refTime_le_of_due dep lookahead c knobs p la n he hkey_eq ih peer ed hlk
                  by_cases hwk : (!(lookupEdge stS.edges m0.origin).isSome) = true
                  · simp only [hwk, ↓reduceIte, List.mem_map] at hdm
                    obtain ⟨d0, _, hd0⟩ := hdm
                    injection hd0 with hdd hmm; subst hdd; subst hmm
                    exact ⟨_, rfl, syncInfoFor_good dep lookahead c hk p _ d0 rfl (hed_new d0)⟩
                  · simp only [hwk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hdm
                    injection hdm with hdd hmm; subst hdd; subst hmm
                    exact ⟨_, rfl, syncInfoFor_good dep lookahead c hk p _ m0.origin rfl
                      (hed_new m0.origin)⟩
            refine
              { pend_good := fun h' peer t1' t2' hp => by
                  rw [(hpend_same h').1] at hp; exact hpend_adv h' peer t1' t2' hp
                inFlight_ping_good := fun m hm t1' hm1 => by
                  rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                  · exact ih.inFlight_ping_good m hold t1' hm1
                  · obtain ⟨_, hm_sy, _⟩ := hsends_good dst msg sym? hsm
                    rw [hm_sy] at hmc; rw [hmc] at hm1; cases hm1
                inFlight_pong_good := fun m hm t1' t2' t3' hm1 => by
                  rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                  · exact ih.inFlight_pong_good m hold t1' t2' t3' hm1
                  · obtain ⟨_, hm_sy, _⟩ := hsends_good dst msg sym? hsm
                    rw [hm_sy] at hmc; rw [hmc] at hm1; cases hm1
                peerSync_good := hpeer_next
                edges_good := hedges_next
                inFlight_sync_good := fun m hm => by
                  rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, hd, hmc, _, _⟩
                  · exact ih.inFlight_sync_good m hold
                  · obtain ⟨info, hm_sy, hgi⟩ := hsends_good dst msg sym? hsm
                    refine ⟨fun info' hi => ?_, fun _ _ _ _ _ _ ha => ?_⟩
                    · rw [hm_sy] at hmc; rw [hmc] at hi; injection hi with heq; subst heq; rwa [hd]
                    · rw [hm_sy] at hmc; rw [hmc] at ha; cases ha
                remote_sync_good := fun h' info hne hsy => by
                  rw [(hpend_same h').2] at hsy; exact ih.remote_sync_good h' info hne hsy
                remote_pongFence_good := fun h' t1' t3' t4' hne hpf => by
                  rw [hviews_eq h'] at hpf
                  have hne' : h' ≠ h := hs.symm ▸ hne
                  rw [ite_eq_right hne'] at hpf
                  exact ih.remote_pongFence_good h' t1' t3' t4' hne hpf
                outRing_good := houtRing_next }
          · have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              have hne_cfg : h ≠ cfg.sender := hs
              rw [ite_eq_right hne_cfg, ite_eq_right hne_cfg]; rfl
            have hinf := hno_sends_helper hsends_nil
            have hne_s : dep.sender ≠ h := Ne.symm hs
            refine
              { pend_good := fun h' peer t1' t2' hp => by
                  rw [(hpend_same h').1] at hp; exact hpend_adv h' peer t1' t2' hp
                inFlight_ping_good := fun m hm => ih.inFlight_ping_good m (hinf m hm)
                inFlight_pong_good := fun m hm => ih.inFlight_pong_good m (hinf m hm)
                peerSync_good := fun peer => by
                  dsimp only; rw [hviews_eq dep.sender, ite_eq_right hne_s]
                  exact ih.peerSync_good peer
                edges_good := fun peer ed hlk => by
                  rw [hviews_eq dep.sender, ite_eq_right hne_s] at hlk
                  exact hedge_adv peer ed hlk
                inFlight_sync_good := fun m hm => ih.inFlight_sync_good m (hinf m hm)
                remote_sync_good := fun h' info hne hsy => by
                  rw [(hpend_same h').2] at hsy; exact ih.remote_sync_good h' info hne hsy
                remote_pongFence_good := fun h' t1' t3' t4' hne hpf => by
                  rw [hviews_eq h'] at hpf
                  by_cases hEq : h' = h
                  · subst hEq; rw [ite_eq_left rfl] at hpf
                    unfold stepHost at hpf; dsimp only [obs, toAlgObs] at hpf; rw [hmsg] at hpf
                    unfold stepReceived at hpf; dsimp only at hpf
                    have hne_cfg : h ≠ cfg.sender := hs
                    rw [ite_eq_right hne_cfg] at hpf; dsimp only at hpf
                    by_cases hcond : (decide (m0.origin = cfg.sender)
                        && AlgScalar.le (sSub ((w.clock h).read t_ev) t1)
                            tp.pongRttCap) = true
                    · rw [ite_eq_left hcond] at hpf
                      injection hpf with hp'; injection hp' with h1' hrest
                      injection hrest with h3' h4'; subst h1'; subst h3'; subst h4'
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      obtain ⟨horig, hle⟩ := hcond
                      have horig' : m0.origin = dep.sender := horig
                      have h12_lt : s₁ < a₂ := by
                        have hpos := mul_pos (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2)
                            m0.destination m0.origin)
                          (baseRtt_pos_sc (extractHyper p.1) m0.destination m0.origin)
                        linarith
                      have h3r_lt : s₃ < m0.reached := by
                        have hpos := mul_pos (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2)
                            m0.origin m0.destination)
                          (baseRtt_pos_sc (extractHyper p.1) m0.origin m0.destination)
                        linarith
                      have h13 : s₁ < s₃ := lt_of_lt_of_le h12_lt h23
                      have h34 : s₃ < t_ev := lt_of_lt_of_le h3r_lt hra
                      exact ⟨s₁, s₃, t_ev, h13, h34, hr1, horig' ▸ hr3, rfl, of_decide_eq_true hle⟩
                    · rw [ite_eq_right hcond] at hpf
                      exact ih.remote_pongFence_good h t1' t3' t4' hne hpf
                  · rw [ite_eq_right hEq] at hpf
                    exact ih.remote_pongFence_good h' t1' t3' t4' hne hpf
                outRing_good := houtRing_next }
      | sync info =>
          have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
            unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
            have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1]; rfl
          have hinf := hno_sends_helper hsends_nil
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
                  = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          refine
            { pend_good := fun h' peer t1' t2' hp => by
                rw [(hst_other h').1] at hp; exact hpend_adv h' peer t1' t2' hp
              inFlight_ping_good := fun m hm => ih.inFlight_ping_good m (hinf m hm)
              inFlight_pong_good := fun m hm => ih.inFlight_pong_good m (hinf m hm)
              peerSync_good := fun peer => by
                dsimp only; rw [(hst_other dep.sender).2.1]; exact ih.peerSync_good peer
              edges_good := fun peer ed hlk => by
                rw [(hst_other dep.sender).2.2.1] at hlk; exact hedge_adv peer ed hlk
              inFlight_sync_good := fun m hm => ih.inFlight_sync_good m (hinf m hm)
              remote_sync_good := fun h' info' hne hsy => by
                rw [hviews_eq h'] at hsy
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy
                  unfold stepHost at hsy; dsimp only [obs, toAlgObs] at hsy; rw [hmsg] at hsy
                  unfold stepReceived at hsy; dsimp only at hsy
                  have hne_cfg : h ≠ cfg.sender := hne
                  rw [ite_eq_right hne_cfg] at hsy
                  have hgi := (ih.inFlight_sync_good m0 hm0_mem).1 info hmsg
                  exact applySync_sync_good dep lookahead c knobs p h ((w.clock h).read t_ev)
                    _ info (fun s hs => ih.remote_sync_good h s hne hs) hgi info' hsy
                · rw [ite_eq_right hEq] at hsy; exact ih.remote_sync_good h' info' hne hsy
              remote_pongFence_good := fun h' t1' t3' t4' hne hpf => by
                rw [(hst_other h').2.2.2] at hpf; exact ih.remote_pongFence_good h' t1' t3' t4' hne hpf
              outRing_good := houtRing_next }
      | audio seq first capR tgt fr info =>
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
                  = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              by_cases hcond : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
              · rw [ite_eq_left hcond]; exact ⟨rfl, rfl, rfl, rfl⟩
              · rw [ite_eq_right hcond]; unfold receiveAudio applySync; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          have hsends_fb : ∀ dst msg sym?,
              (dst, msg, sym?) ∈ (stepHost cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
              ∃ ep ms stats, msg = AlgMsg.feedback ep ms stats := by
            intro dst msg sym? hsm
            have hcand := gateOutbound_mem' hsm
            dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
            have ha0 : (stepReceived cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ((w.clock h).read t_ev) m0.origin (.audio seq first capR tgt fr info)
                ((st.brought m0).sort (· ≤ ·)) stamp).audio = [] := by
              unfold stepReceived; dsimp only; split_ifs <;> rfl
            rw [ha0] at hcand
            have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1, List.nil_append, List.mem_map] at hcand
            obtain ⟨c', hc', heq⟩ := hcand
            injection heq with _ hrest; injection hrest with hm' _
            subst hm'
            exact stepReceived_audio_ctrl_feedback cfg tp h _ _ _ _ _ _ _ _ _ _ _ hc'
          refine
            { pend_good := fun h' peer t1' t2' hp => by
                rw [(hst_other h').1] at hp; exact hpend_adv h' peer t1' t2' hp
              inFlight_ping_good := fun m hm t1' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                · exact ih.inFlight_ping_good m hold t1' hm1
                · obtain ⟨_, _, _, hfb⟩ := hsends_fb dst msg sym? hsm
                  rw [hfb] at hmc; rw [hmc] at hm1; cases hm1
              inFlight_pong_good := fun m hm t1' t2' t3' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                · exact ih.inFlight_pong_good m hold t1' t2' t3' hm1
                · obtain ⟨_, _, _, hfb⟩ := hsends_fb dst msg sym? hsm
                  rw [hfb] at hmc; rw [hmc] at hm1; cases hm1
              peerSync_good := fun peer => by
                dsimp only; rw [(hst_other dep.sender).2.1]; exact ih.peerSync_good peer
              edges_good := fun peer ed hlk => by
                rw [(hst_other dep.sender).2.2.1] at hlk; exact hedge_adv peer ed hlk
              inFlight_sync_good := fun m hm => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                · exact ih.inFlight_sync_good m hold
                · obtain ⟨_, _, _, hfb⟩ := hsends_fb dst msg sym? hsm
                  rw [hfb] at hmc
                  exact ⟨fun _ hi => (by rw [hmc] at hi; cases hi),
                    fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
              remote_sync_good := fun h' info' hne hsy => by
                rw [hviews_eq h'] at hsy
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy
                  unfold stepHost at hsy; dsimp only [obs, toAlgObs] at hsy; rw [hmsg] at hsy
                  unfold stepReceived at hsy; dsimp only at hsy
                  by_cases hcond : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
                  · rw [ite_eq_left hcond] at hsy
                    exact ih.remote_sync_good h info' hne hsy
                  · rw [ite_eq_right hcond] at hsy
                    have hgi := (ih.inFlight_sync_good m0 hm0_mem).2 seq first capR tgt fr info hmsg
                    have hsync_eq : ∀ stA br, (receiveAudio cfg tp h stA
                        ((w.clock h).read t_ev) seq first capR tgt br).1.sync = stA.sync :=
                      fun _ _ => rfl
                    dsimp only at hsy; rw [hsync_eq] at hsy
                    exact applySync_sync_good dep lookahead c knobs p h ((w.clock h).read t_ev)
                      _ info (fun s hs => ih.remote_sync_good h s hne hs) hgi info' hsy
                · rw [ite_eq_right hEq] at hsy; exact ih.remote_sync_good h' info' hne hsy
              remote_pongFence_good := fun h' t1' t3' t4' hne hpf => by
                rw [(hst_other h').2.2.2] at hpf; exact ih.remote_pongFence_good h' t1' t3' t4' hne hpf
              outRing_good := houtRing_next }
      | feedback fbEp fbMs fbSt =>
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
                  = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hsends_good : ∀ dst msg sym?,
              (dst, msg, sym?) ∈ (stepHost cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
              ∃ seq first capR tgt fr info, msg = .audio seq first capR tgt fr info
                ∧ GoodSyncInfo dep lookahead c knobs p dst info := by
            intro dst msg sym? hsm
            have hcand := gateOutbound_mem' hsm
            dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
            unfold stepReceived at hcand; dsimp only at hcand
            by_cases hs : h = cfg.sender
            · rw [ite_eq_left hs, ite_eq_left hs] at hcand
              simp only [List.map_nil, List.append_nil, List.mem_map] at hcand
              obtain ⟨a, ha_mem, ha_eq⟩ := hcand
              injection ha_eq with hd_eq hrest; injection hrest with hm_eq _
              subst hd_eq; subst hm_eq
              obtain ⟨st1, hst1_ed, hd_orig, e, _, hm_aud⟩ := receiveFeedback_snd_info cfg tp m0.origin _
                ((w.clock h).read t_ev) fbEp fbMs fbSt ha_mem
              rw [hd_orig, hm_aud]
              have hs' : h = dep.sender := hs
              have hedge : ∀ ed, lookupEdge st1.edges m0.origin = some ed →
                  GoodEdgeEst dep p knobs tp.syncSlopeCap m0.origin ed
                    ∧ ed.refTime ≤ (w.clock h).read t_ev := by
                intro ed hlk; rw [hst1_ed, hs'] at hlk; rw [hs']
                exact edges_refTime_le_of_due dep lookahead c knobs p la n he hkey_eq ih m0.origin ed hlk
              exact ⟨_, _, _, _, _, _, rfl,
                syncInfoFor_good dep lookahead c hk p st1 m0.origin (by rw [hs']) hedge⟩
            · rw [ite_eq_right hs, ite_eq_right hs] at hcand; cases hcand
          refine
            { pend_good := fun h' peer t1' t2' hp => by
                rw [(hst_other h').1] at hp; exact hpend_adv h' peer t1' t2' hp
              inFlight_ping_good := fun m hm t1' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                · exact ih.inFlight_ping_good m hold t1' hm1
                · obtain ⟨_, _, _, _, _, _, ha, _⟩ := hsends_good dst msg sym? hsm
                  rw [ha] at hmc; rw [hmc] at hm1; cases hm1
              inFlight_pong_good := fun m hm t1' t2' t3' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc, _, _⟩
                · exact ih.inFlight_pong_good m hold t1' t2' t3' hm1
                · obtain ⟨_, _, _, _, _, _, ha, _⟩ := hsends_good dst msg sym? hsm
                  rw [ha] at hmc; rw [hmc] at hm1; cases hm1
              peerSync_good := fun peer => by
                dsimp only; rw [(hst_other dep.sender).2.1]; exact ih.peerSync_good peer
              edges_good := fun peer ed hlk => by
                rw [(hst_other dep.sender).2.2.1] at hlk; exact hedge_adv peer ed hlk
              inFlight_sync_good := fun m hm => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, hd, hmc, _, _⟩
                · exact ih.inFlight_sync_good m hold
                · obtain ⟨_, _, _, _, _, _, ha, hgi⟩ := hsends_good dst msg sym? hsm
                  rw [ha] at hmc
                  refine ⟨fun _ hi => (by rw [hmc] at hi; cases hi), fun _ _ _ _ _ info ha' => ?_⟩
                  rw [hmc] at ha'; injection ha' with _ _ _ _ _ hi; subst hi; rwa [hd]
              remote_sync_good := fun h' info hne hsy => by
                rw [(hst_other h').2.2.2.1] at hsy; exact ih.remote_sync_good h' info hne hsy
              remote_pongFence_good := fun h' t1' t3' t4' hne hpf => by
                rw [(hst_other h').2.2.2.2] at hpf; exact ih.remote_pongFence_good h' t1' t3' t4' hne hpf
              outRing_good := houtRing_next }

private theorem tightSyncInv_step_timer (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) (n idx : ℕ)
    (ih : TightSyncInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.timer idx)) :
    TightSyncInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hu0 : st.timers[idx]? with
  | none =>
      have hnext : σ.states w la (n + 1) = st := by
        change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hu0]
      exact tightSyncInv_of_states_eq dep lookahead c knobs p la hnext ih
  | some u0 =>
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
      set h := u0.host
      set t_ev := u0.time
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .timer
      have hnext : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hu0]
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hkey_eq : (st.toState.key w (.timer idx)).1 = t_ev := by
        simp [State.key, hu0, t_ev]
      have htime_eq : σ.eventTime w la n = t_ev := by
        unfold CodedSolution.eventTime; rw [he]; exact hkey_eq
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
        have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
        rwa [hkey_eq] at h1
      have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hnext]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hf := stepHost_timer_state_fields cfg tp h
        (tightHostStateAt dep lookahead c knobs w la h n) ((w.clock h).read t_ev)
      have hfield_eq : ∀ h',
          (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
            = (tightHostStateAt dep lookahead c knobs w la h' n).pend
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
              = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
              = (tightHostStateAt dep lookahead c knobs w la h' n).edges
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
              = (tightHostStateAt dep lookahead c knobs w la h' n).sync
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
              = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).outCount
              = (tightHostStateAt dep lookahead c knobs w la h' n).outCount
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).outRing
              = (tightHostStateAt dep lookahead c knobs w la h' n).outRing := fun h' => by
        rw [hviews_eq h']; by_cases hEq : h' = h
        · subst hEq; rw [ite_eq_left rfl]; exact hf
        · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hinf_step : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
          ∃ dst msg sym? q,
            (dst, msg, sym?) ∈ (stepHost cfg tp h
              (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends
            ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg
            ∧ m.reached = w.network.reach h dst t_ev q
            ∧ t_ev < m.reached ∧ m.reached ≤ m.arrival := by
        intro m hm; rw [hnext] at hm
        rcases tightHostStateAt_step_sends_reached_eq dep lookahead c knobs w la n h t_ev obs st0
          rfl hm with h1 | ⟨dst, msg, sym?, q, hsm, ho, hd, hc, hr0, hr1, hr2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨dst, msg, sym?, q, hsm, ho, hd, congrArg Prod.fst hc, hr0, hr1, hr2⟩
      have hsends_cases : ∀ dst msg sym?,
          (dst, msg, sym?) ∈ (stepHost cfg tp h
            (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
          msg = .ping ((w.clock h).read t_ev)
          ∨ (∃ t1 t2, assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend dst none
                = some (t1, t2) ∧ msg = .pong t1 t2 ((w.clock h).read t_ev))
          ∨ (∃ info, msg = .sync info ∧ GoodSyncInfo dep lookahead c knobs p dst info)
          ∨ (∃ ep ms stats, msg = .feedback ep ms stats) := by
        intro dst msg sym? hsm
        have hcand := gateOutbound_mem' hsm
        dsimp only [stepHost, obs, toAlgObs] at hcand
        have ha0 : (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ((w.clock h).read t_ev)).audio = [] := by
          unfold stepTimer; dsimp only; split_ifs <;> rfl
        rw [ha0] at hcand
        have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
            (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
        rw [h1, List.nil_append, List.mem_map] at hcand
        obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
        injection heq with hd' hrest; injection hrest with hm' _
        subst hd'; subst hm'
        unfold stepTimer at hdm; dsimp only at hdm
        by_cases hs : h = cfg.sender
        · rw [ite_eq_left hs] at hdm; dsimp only at hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hping | hsync) | hpong
          · rw [List.mem_map] at hping; obtain ⟨_, _, h2⟩ := hping
            injection h2 with _ hm; exact Or.inl hm.symm
          · rw [List.mem_map] at hsync; obtain ⟨d0, _, h2⟩ := hsync
            injection h2 with hd0 hm; subst hd0; subst hm
            have hs' : h = dep.sender := hs
            have hedge : ∀ ed, lookupEdge
                (tightHostStateAt dep lookahead c knobs w la h n).edges d0 = some ed →
                GoodEdgeEst dep p knobs tp.syncSlopeCap d0 ed
                  ∧ ed.refTime ≤ (w.clock h).read t_ev := by
              intro ed hlk; rw [hs'] at hlk ⊢
              exact edges_refTime_le_of_due dep lookahead c knobs p la n he hkey_eq ih d0 ed hlk
            exact Or.inr (Or.inr (Or.inl ⟨_, rfl,
              syncInfoFor_good dep lookahead c hk p _ d0 (by rw [hs']) hedge⟩))
          · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2⟩ := hpong
            cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
            | none => simp [hp] at h2
            | some xy =>
                simp only [hp, Option.map_some, Option.some.injEq] at h2
                injection h2 with hd0 hm; subst hd0; subst hm
                exact Or.inr (Or.inl ⟨xy.1, xy.2, hp, rfl⟩)
        · rw [ite_eq_right hs] at hdm; dsimp only at hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hping | hfb) | hpong
          · rw [List.mem_map] at hping; obtain ⟨_, _, h2⟩ := hping
            injection h2 with _ hm; exact Or.inl hm.symm
          · split_ifs at hfb
            · cases hfb
            · rw [List.mem_singleton] at hfb
              injection hfb with _ hm; exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hm⟩))
          · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2⟩ := hpong
            cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
            | none => simp [hp] at h2
            | some xy =>
                simp only [hp, Option.map_some, Option.some.injEq] at h2
                injection h2 with hd0 hm; subst hd0; subst hm
                exact Or.inr (Or.inl ⟨xy.1, xy.2, hp, rfl⟩)
      refine
        { pend_good := fun h' peer t1' t2' hp => by
            rw [(hfield_eq h').1] at hp
            obtain ⟨s₁, a₂, h12, hda, h1, h2⟩ := ih.pend_good h' peer t1' t2' hp
            have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
            exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, h1, h2⟩
          inFlight_ping_good := fun m hm t1' hm1 => by
            rcases hinf_step m hm with hold | ⟨dst, msg, sym?, q, hsm, ho, hd, hmc, hr0, _, hr2⟩
            · exact ih.inFlight_ping_good m hold t1' hm1
            · rcases hsends_cases dst msg sym? hsm with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩
              · rw [hmc] at hm1; injection hm1 with ht1; subst ht1
                have hreach_ge : t_ev + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) h dst
                    * PathSample.baseRtt (extractHyper p.1) h dst ≤ m.reached := by
                  rw [hr0]; exact s_add_baseSplit_mul_baseRtt_le_reaches _ _ dep h dst t_ev q
                exact ⟨t_ev, ho ▸ hd ▸ hreach_ge, hr2, ho ▸ rfl⟩
              · rw [hmc] at hm1; cases hm1
              · rw [hmc] at hm1; cases hm1
              · rw [hmc] at hm1; cases hm1
          inFlight_pong_good := fun m hm t1' t2' t3' hm1 => by
            rcases hinf_step m hm with hold | ⟨dst, msg, sym?, q, hsm, ho, hd, hmc, hr0, _, hr2⟩
            · exact ih.inFlight_pong_good m hold t1' t2' t3' hm1
            · rcases hsends_cases dst msg sym? hsm with rfl | ⟨x1, x2, hpend, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩
              · rw [hmc] at hm1; cases hm1
              · rw [hmc] at hm1; injection hm1 with h1 h2 h3; subst h1; subst h2; subst h3
                obtain ⟨s₁, a₂, h12, hda, hr1', hr2'⟩ := ih.pend_good h dst x1 x2 hpend
                have ha_le : a₂ ≤ t_ev :=
                  hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
                have hreach_ge : t_ev + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) h dst
                    * PathSample.baseRtt (extractHyper p.1) h dst ≤ m.reached := by
                  rw [hr0]; exact s_add_baseSplit_mul_baseRtt_le_reaches _ _ dep h dst t_ev q
                exact ⟨s₁, a₂, t_ev, hd ▸ ho ▸ h12, ha_le, ho ▸ hd ▸ hreach_ge, hr2,
                  hd ▸ hr1', ho ▸ hr2', ho ▸ rfl⟩
              · rw [hmc] at hm1; cases hm1
              · rw [hmc] at hm1; cases hm1
          peerSync_good := fun peer => by
            dsimp only; rw [(hfield_eq dep.sender).2.1]; exact ih.peerSync_good peer
          edges_good := fun peer ed hlk => by
            rw [(hfield_eq dep.sender).2.2.1] at hlk
            obtain ⟨hg, t_e, hte, hde⟩ := ih.edges_good peer ed hlk
            have hle : t_e ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hde (earliest_spec _ _ _ he).1
            exact ⟨hg, t_e, hte, dueFrom_mono_time' hle hdue_step⟩
          inFlight_sync_good := fun m hm => by
            rcases hinf_step m hm with hold | ⟨dst, msg, sym?, _, hsm, _, hd, hmc, _, _, _⟩
            · exact ih.inFlight_sync_good m hold
            · rcases hsends_cases dst msg sym? hsm with rfl | ⟨_, _, _, rfl⟩ | ⟨info, rfl, hgi⟩ | ⟨_, _, _, rfl⟩
              · exact ⟨fun _ hi => (by rw [hmc] at hi; cases hi),
                  fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
              · exact ⟨fun _ hi => (by rw [hmc] at hi; cases hi),
                  fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
              · refine ⟨fun info' hi => ?_, fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
                rw [hmc] at hi; injection hi with heq; subst heq; rwa [hd]
              · exact ⟨fun _ hi => (by rw [hmc] at hi; cases hi),
                  fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
          remote_sync_good := fun h' info hne hs => by
            rw [(hfield_eq h').2.2.2.1] at hs; exact ih.remote_sync_good h' info hne hs
          remote_pongFence_good := fun h' t1' t3' t4' hne hpf => by
            rw [(hfield_eq h').2.2.2.2.1] at hpf; exact ih.remote_pongFence_good h' t1' t3' t4' hne hpf
          outRing_good := fun r' => by
            dsimp only
            have hax : (σ.states w la (n + 1)).askedNext r' = st.askedNext r' := by
              rw [hnext]; simp [CodedState.handle, sendAll_askedNext, CodedState.observe, st0]
            exact outRing_good_congr dep p knobs tp r'
              (congrArg (fun m => assocGet m r' 0) (hfield_eq (dep.host r')).2.2.2.2.2.1)
              (congrArg (fun m => assocGet m r' []) (hfield_eq (dep.host r')).2.2.2.2.2.2)
              hax (ih.outRing_good r') }

/-- **Main inductive synchronization & device-ring invariant (`tightSyncInv_run`):**
holds at every step `n` of `unifiedTightSolution` on `UnifiedWorld`. -/
theorem tightSyncInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, TightSyncInv dep lookahead c knobs p la n := by
  intro n
  induction n with
  | zero =>
      have hst0 : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h 0
          = AlgState.init knobs.latGrid := fun h => by
        simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]
        rfl
      refine
        { pend_good := fun h _ _ _ hp => by rw [hst0 h] at hp; simp [AlgState.init, assocGet] at hp
          inFlight_ping_good := fun _ hm => by cases hm
          inFlight_pong_good := fun _ hm => by cases hm
          peerSync_good := fun _ => by
            dsimp only; rw [hst0 dep.sender]
            simp only [AlgState.init, assocGet, List.find?_nil,
              PeerSyncState.empty, GoodHalfWin, HalfSyncWin.empty]
            exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
          edges_good := fun _ _ h => by
            rw [hst0 dep.sender] at h; simp [AlgState.init, lookupEdge] at h
          inFlight_sync_good := fun _ hm => by cases hm
          remote_sync_good := fun h _ _ hs => by rw [hst0 h] at hs; simp [AlgState.init] at hs
          remote_pongFence_good := fun h _ _ _ _ hf => by rw [hst0 h] at hf; simp [AlgState.init] at hf
          outRing_good := fun r => by
            dsimp only; rw [hst0 (dep.host r)]
            simp [AlgState.init, assocGet, CodedSolution.states, CodedState.start, State.start] }
  | succ n ih =>
      set σ := unifiedTightSolution dep lookahead c knobs
      set w := unifiedWorld dep p
      cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
      | none =>
          have hsame : σ.states w la (n + 1) = σ.states w la n := by
            change (σ.states w la n).step σ w la = _; unfold CodedState.step; rw [he]
          exact tightSyncInv_of_states_eq dep lookahead c knobs p la hsame ih
      | some e =>
          cases e with
          | handed b => exact tightSyncInv_step_handed dep lookahead c hk p la n b ih he
          | asked r b => exact tightSyncInv_step_asked dep lookahead c hk p la n r b ih he
          | arrival idx => exact tightSyncInv_step_arrival dep lookahead c hk p la n idx ih he
          | timer idx => exact tightSyncInv_step_timer dep lookahead c hk p la n idx ih he

end TightSyncInvariant

/-! ## Section 3: Deterministic `outEst` & `syncedOut` Error Bounds on Played Samples -/

section DeterministicSyncedOutError

variable [DecidableEq H]

/-- Deterministic two-sided playback device-timestamp error cap for speaker `r` (symbolic in
`dep` and `knobs`). -/
def tightOutDevErrCap (dep : Deployment H R) (r : Fin R) (knobs : TightKnobs ℝ) : ℝ :=
  max (tightLocalDevSlip dep r knobs)
    (((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r
      + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
        * (AlgConfig.ofDeployment dep).outBlockDur r + knobs.devClampTol)

/-- Deterministic maximum sender-clock age `|r_s(out k) - info.refTime|` for any played remote
sample on speaker `r` (guaranteed by `fenceOk`'s `t4 ≤ now ∧ now - t4 ≤ fenceAge ∧
|t3 - info.refTime| ≤ fenceAge` and `pongFence`'s `t4 - t1 ≤ pongRttCap`). -/
def tightSyncAgeCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (r : Fin R) (knobs : TightKnobs ℝ) : ℝ :=
  let tp := tightParamsOfDeployment dep lookahead c knobs
  Real.exp (2 * maxClockLogRate)
    * (dep.speakerLead r + (AlgConfig.ofDeployment dep).outBlockDur r
      + tp.fenceAge + tp.pongRttCap)
    + tp.fenceAge

/-- Deterministic offset-error cap at `info.refTime` on any played remote sample (symbolic in
`dep`, `lookahead`, all 6 weights `c`, and `knobs`), with
the static admission price is bounded by `tightParams_syncBudget_rms_sq_mul_le`. -/
def tightRemoteOffErrCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : ℝ :=
  let tp := tightParamsOfDeployment dep lookahead c knobs
  tp.syncBudget
    + tightSkewSlope * ((9 / 4) * knobs.syncWin + tp.fenceAge)
    + tp.syncSlopeCap * ((3 / 2) * knobs.syncWin + tp.fenceAge)

/-- **Deterministic two-sided playback `outEst` error bound for EVERY speaker (`r : Fin R`,
local or remote!)** at any asked step `n`, block `b` (`askedNext r = b`, `k ∈ block b`,
`asked b < out k`). -/
theorem unifiedTightSolution_outEst_err_det (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R)
    {b n k : ℕ}
    (hnext : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) lookahead
        n).askedNext r = b)
    (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hlt_out : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let h := dep.host r
    let stH := tightHostStateAt dep lookahead c knobs w lookahead h n
    let now := (w.clock h).read ((w.speaker r).asked b)
    let orig1 := stepAskedOrig1 cfg tp stH now r ((w.speaker r).block b) ((w.speaker r).reported b)
    let outEst := orig1 + (k : ℝ) * (1 / dep.rate)
    |outEst - (w.clock h).read ((w.speaker r).out k)| ≤ tightOutDevErrCap dep r knobs := by
  intro w cfg tp h stH now orig1 outEst
  have hinv := tightSyncInv_run dep lookahead c hk p lookahead n
  obtain ⟨hcnt0, hlen0, hcon0, hmem0⟩ := hinv.outRing_good r
  have hcnt_b : assocGet stH.outCount r 0 = b := hcnt0.trans hnext
  let first := ((w.speaker r).block b).head?.getD 0
  let safeRep0 := safeOutReport cfg knobs r now ((w.speaker r).reported b)
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate)
  let resid := sSub safeRep (sMul (AlgScalar.ofNat b) (cfg.outBlockDur r))
  let ring1 := pushBounded tp.devWin (b, resid) (assocGet stH.outRing r [])
  have hdev_pos : 1 ≤ tp.devWin := by
    unfold tp tightParamsOfDeployment deriveParams; dsimp only; omega
  have horig_eq : orig1 = medianK (ring1.map Prod.snd) := by
    unfold orig1 stepAskedOrig1 updateDevOrigin; dsimp only; rw [hcnt_b]; rfl
  have hne : ring1.map Prod.snd ≠ [] := by
    have hlen_pos : 0 < (ring1.map Prod.snd).length := by
      rw [List.length_map, pushBounded_length]; omega
    exact List.ne_nil_of_length_pos hlen_pos
  have hmem_med : orig1 ∈ ring1.map Prod.snd := horig_eq ▸ medianK_mem hne
  rw [List.mem_map] at hmem_med
  obtain ⟨⟨b', rval⟩, hbr_mem, hrval_eq⟩ := hmem_med
  dsimp only at hrval_eq
  have hcon1 : ∀ (i : ℕ) (hi : i < ring1.length), ring1[i].1 + ring1.length = b + 1 + i :=
    pushBounded_consec hdev_pos _ _ (by simpa [hnext] using hcon0)
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbr_mem
  have hbi : b' + ring1.length = b + 1 + i := by
    have := hcon1 i hi; rw [hget] at this; exact this
  have hlen1 : ring1.length ≤ tp.devWin := by rw [pushBounded_length]; exact min_le_left _ _
  have hb'_le : b' ≤ b := by omega
  have hb'_gap : b + 1 - b' ≤ tp.devWin := by omega
  have hrval_bounds :
      (w.clock h).read ((w.speaker r).asked b') + dep.speakerLead r
        - 2 * outClampSpan cfg (2 * knobs.devWinHalf + 1) r - knobs.devClampTol
        - (b' : ℝ) * cfg.outBlockDur r ≤ rval
      ∧ rval ≤ (w.clock h).read ((w.speaker r).asked b')
        + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r + knobs.devClampTol
        - (b' : ℝ) * cfg.outBlockDur r := by
    rcases pushBounded_mem tp.devWin (b, resid) (assocGet stH.outRing r []) hbr_mem with hold | hnew
    · exact hmem0 (b', rval) hold
    · injection hnew with hb_eq hr_eq; rw [hb_eq, hr_eq]
      have hhead : first = b * cfg.outBlock r := by
        dsimp only [first]; rw [outBlock_eq dep r]
        unfold PlaybackDevice.block
        have hpos := dep.devBlockSize_pos (some (dep.device r))
        have hsub : (b + 1) * dep.devBlockSize (some (dep.device r))
            - b * dep.devBlockSize (some (dep.device r))
            = dep.devBlockSize (some (dep.device r)) := by
          rw [add_mul, one_mul, Nat.add_sub_cancel_left]
        change ((List.range' (b * dep.devBlockSize (some (dep.device r)))
          ((b + 1) * dep.devBlockSize (some (dep.device r))
            - b * dep.devBlockSize (some (dep.device r)))).head?.getD 0)
          = b * dep.devBlockSize (some (dep.device r))
        rw [hsub]
        cases hsz : dep.devBlockSize (some (dep.device r)) with
        | zero => omega
        | succ m => simp [List.range']
      have hsr : safeRep = safeRep0 := by
        dsimp only [safeRep]; rw [hhead]
        change safeRep0 - (((b * cfg.outBlock r : ℕ) : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ))
          / cfg.rate = safeRep0
        ring
      obtain ⟨hlo, hhi⟩ := safeOutReport_bounds dep hk r now ((w.speaker r).reported b)
      change _ ≤ safeRep - (b : ℝ) * cfg.outBlockDur r ∧ safeRep - (b : ℝ) * cfg.outBlockDur r ≤ _
      rw [hsr]; constructor <;> linarith
  have hk_bounds : b * dep.devBlockSize (some (dep.device r)) ≤ k
      ∧ k < (b + 1) * dep.devBlockSize (some (dep.device r)) := by
    simp only [PlaybackDevice.block, List.mem_range'] at hk_blk
    obtain ⟨m, hm, rfl⟩ := hk_blk
    rw [one_mul]
    have hmul : (b + 1) * dep.devBlockSize (some (dep.device r))
        = b * dep.devBlockSize (some (dep.device r))
          + dep.devBlockSize (some (dep.device r)) := by rw [add_mul, one_mul]
    have hm' : m < (b + 1) * dep.devBlockSize (some (dep.device r))
        - b * dep.devBlockSize (some (dep.device r)) := hm
    have hlo : b * dep.devBlockSize (some (dep.device r))
        ≤ b * dep.devBlockSize (some (dep.device r)) + m := Nat.le_add_right _ _
    have hhi : b * dep.devBlockSize (some (dep.device r)) + m
        < (b + 1) * dep.devBlockSize (some (dep.device r)) := by omega
    exact ⟨hlo, hhi⟩
  have hbk' : b' * dep.devBlockSize (some (dep.device r)) ≤ k :=
    (Nat.mul_le_mul_right _ hb'_le).trans hk_bounds.1
  have hnat_diff : k - b' * dep.devBlockSize (some (dep.device r))
      ≤ (2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) := by
    have htp_win : tp.devWin = 2 * knobs.devWinHalf + 1 := rfl
    have h1 : k ≤ (b + 1) * dep.devBlockSize (some (dep.device r)) := hk_bounds.2.le
    have h2 : (b + 1) * dep.devBlockSize (some (dep.device r))
        - b' * dep.devBlockSize (some (dep.device r))
        = (b + 1 - b') * dep.devBlockSize (some (dep.device r)) := by rw [Nat.sub_mul]
    have h3 : (b + 1 - b') * dep.devBlockSize (some (dep.device r))
        ≤ (2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) :=
      Nat.mul_le_mul_right _ (htp_win ▸ hb'_gap)
    omega
  have hcast_diff : ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
      ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by
    have hc : ((k - b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
        ≤ (((2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_diff
    rw [Nat.cast_sub hbk'] at hc
    have hdiv := div_le_div_of_nonneg_right hc dep.rate_pos.le
    have hdiv' : ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
        ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
          * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) := by
      have hr : (((2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate
          = ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
            * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) := by
        rw [Nat.cast_mul, mul_div_assoc]
      linarith
    change _ ≤ _ * ((cfg.outBlock r : ℝ) / dep.rate)
    rw [outBlock_eq dep r]; exact hdiv'
  have hkb_eq : (k : ℝ) * (1 / dep.rate) - (b' : ℝ) * cfg.outBlockDur r
      = ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate := by
    unfold AlgConfig.outBlockDur; rw [outBlock_eq dep r]
    change (k : ℝ) * (1 / dep.rate)
        - (b' : ℝ) * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate)
      = ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
    push_cast; ring
  have houtEst_eq : outEst = rval + (k : ℝ) * (1 / dep.rate) := by
    dsimp only [outEst]; rw [← hrval_eq]
  rw [abs_le]
  constructor
  · -- Lower bound: `r_h(out k) - outEst ≤ tightLocalDevSlip dep r knobs`
    set Δ : ℝ := ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
      + dep.speakerLead r
    have hΔ_nn : 0 ≤ Δ := add_nonneg
      (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbk')) dep.rate_pos.le)
      (dep.speakerLead_pos r).le
    have hΔ_le : Δ ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
        * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) + dep.speakerLead r := by
      have h1 : ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
          ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
            * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) := by
        have h' := hcast_diff
        change _ ≤ _ * ((cfg.outBlock r : ℝ) / dep.rate) at h'
        rwa [outBlock_eq dep r] at h'
      dsimp only [Δ]; linarith
    have hout_ask' := unifiedWorld_out_sub_asked_le_of_le dep p r hbk'
    have hread_diff : (w.clock h).read ((w.speaker r).out k)
        - (w.clock h).read ((w.speaker r).asked b') ≤ Real.exp (2 * maxClockLogRate) * Δ := by
      have h1 := unifiedWorld_clock_sub_le_of_time_le dep p h
        (mul_nonneg (Real.exp_pos _).le hΔ_nn) hout_ask'
      have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * Δ)
          = Real.exp (2 * maxClockLogRate) * Δ := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]
      rwa [hexp] at h1
    have hexp_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
      have hpos : (0 : ℝ) < 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
      linarith [Real.add_one_lt_exp hpos.ne']
    have hslip : (w.clock h).read ((w.speaker r).out k) - outEst ≤ tightLocalDevSlip dep r knobs := by
      unfold tightLocalDevSlip
      have hsp_eq : outClampSpan cfg (2 * knobs.devWinHalf + 1) r
          = dep.speakerLead r + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
              * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) := by
        unfold outClampSpan AlgConfig.outBlockDur; rw [outBlock_eq dep r]; rfl
      have h1 := mul_le_mul_of_nonneg_left hΔ_le hexp_nn
      rw [houtEst_eq]
      dsimp only [Δ] at hread_diff h1
      rw [hsp_eq] at hrval_bounds
      linarith [hrval_bounds.1, hkb_eq]
    have hmax : tightLocalDevSlip dep r knobs ≤ tightOutDevErrCap dep r knobs := le_max_left _ _
    linarith
  · -- Upper bound: `outEst - r_h(out k) ≤ exp κ * lead + devWin * outBlockDur + devClampTol`
    have hask_lt : (w.speaker r).asked b' < (w.speaker r).out k :=
      lt_of_le_of_lt ((w.speaker r).asked_mono hb'_le) hlt_out
    have hrh_lt : (w.clock h).read ((w.speaker r).asked b')
        < (w.clock h).read ((w.speaker r).out k) :=
      (w.clock h).strictMono hask_lt
    have hmax : ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r
        + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r
        + knobs.devClampTol ≤ tightOutDevErrCap dep r knobs := le_max_right _ _
    rw [houtEst_eq]
    linarith [hrval_bounds.2, hkb_eq, hcast_diff, hrh_lt, hmax]

private theorem coded_handle_askedNext_aux {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w lookahead h t obs).askedNext = st.askedNext := by
  simp [CodedState.handle, sendAll_askedNext, CodedState.observe]

private theorem coded_askedNext_step_aux {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (n : ℕ) (r : Fin R) :
    (σ.states w lookahead (n + 1)).askedNext r = (σ.states w lookahead n).askedNext r
      ∨ (earliest ((σ.states w lookahead n).toState.key w) (σ.states w lookahead n).toState.due
          = some (.asked r ((σ.states w lookahead n).askedNext r))
        ∧ (σ.states w lookahead (n + 1)).askedNext r
            = (σ.states w lookahead n).askedNext r + 1) := by
  set st := σ.states w lookahead n
  show (st.step σ w lookahead).askedNext r = _ ∨ _
  unfold CodedState.step
  cases he : earliest (st.toState.key w) st.toState.due with
  | none => left; rfl
  | some e =>
      cases e with
      | handed b => left; exact congrFun (coded_handle_askedNext_aux σ w lookahead st _ _ _) r
      | asked r' b =>
          by_cases hrr : r' = r
          · subst hrr
            have hb : b = st.askedNext r' := by
              have hm := (earliest_spec _ _ _ he).1
              rcases st.toState.mem_due hm with h1 | ⟨r0, h2⟩ | ⟨p, _, h3⟩ | ⟨p, _, h4⟩
              · cases h1
              · injection h2 with hr0 hb0; subst hr0; exact hb0
              · cases h3
              · cases h4
            subst hb; right; refine ⟨rfl, ?_⟩
            change (st.step σ w lookahead).askedNext r' = st.askedNext r' + 1
            unfold CodedState.step; rw [he]; simp [Function.update_self]
          · left; dsimp only; simp [Function.update_of_ne (Ne.symm hrr)]
      | arrival p =>
          dsimp only; cases st.inFlight[p]? with
          | none => left; rfl
          | some m => left; exact congrFun (coded_handle_askedNext_aux σ w lookahead _ _ _ _) r
      | timer p =>
          dsimp only; cases st.timers[p]? with
          | none => left; rfl
          | some u => left; exact congrFun (coded_handle_askedNext_aux σ w lookahead _ _ _ _) r

private theorem exists_asked_step_of_plays_lt {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : σ.plays w lookahead r k = some x) :
    ∃ b n, k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead n).askedNext r = b
      ∧ (w.speaker r).asked b < (w.speaker r).out k
      ∧ earliest ((σ.states w lookahead n).toState.key w)
          (σ.states w lookahead n).toState.due = some (.asked r b)
      ∧ (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
          [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
            .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some x := by
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  set m := Nat.find hex
  have hm : k < (w.speaker r).first ((σ.states w lookahead m).askedNext r) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    simp [CodedSolution.states, CodedState.start, State.start, (w.speaker r).first_zero] at hm
  set n := m - 1
  have hmn : m = n + 1 := by omega
  have hprev : ¬ k < (w.speaker r).first ((σ.states w lookahead n).askedNext r) :=
    Nat.find_min hex (by omega)
  rcases coded_askedNext_step_aux σ w lookahead n r with heq | ⟨he, hinc⟩
  · rw [hmn, heq] at hm; exact absurd hm hprev
  · set b := (σ.states w lookahead n).askedNext r
    have hmem : k ∈ (w.speaker r).block b := by
      unfold PlaybackDevice.block; rw [List.mem_range'_1]; rw [hmn, hinc] at hm
      have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b); omega
    rw [hmn] at hx
    change ((σ.states w lookahead n).step σ w lookahead).plays r k = some x at hx
    unfold CodedState.step at hx
    rw [he] at hx
    have hpl : ((σ.states w lookahead n).handle σ w lookahead (w.host r) ((w.speaker r).asked b)
        (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))).plays r k = some x := hx
    simp only [CodedState.handle, true_and, hmem, ite_true] at hpl
    split_ifs at hpl with hlt
    unfold playable at hpl
    cases hp : (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
        [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k with
    | none => simp [hp] at hpl
    | some y =>
        simp only [hp] at hpl
        split_ifs at hpl
        exact ⟨b, n, hmem, rfl, hlt, he, hp.trans hpl⟩

/-- **Main deterministic decoupled synced-clock error bound on played remote samples
(`unifiedTightSolution_played_syncedOut_err_det`):**
whenever `unifiedTightSolution` emits `plays r k = some x` on a remote speaker
(`dep.host r ≠ dep.sender`), at the asked step `n` and block `b` (`k ∈ block b`, `asked b < out k`),
there exist `s, e_dev, e_slope, e_off, rtt : ℝ` such that:
1. `|s| ≤ tp.syncSlopeCap ≤ 1 / 1000`,
2. `syncedOut - r_s(out k) = (e_dev + e_slope + e_off) / (1 + s)`,
3. `|e_dev| ≤ tightOutDevErrCap dep r knobs`,
4. `|e_slope| ≤ (hostPairClockRate dep p h + tp.syncSlopeCap) * tightSyncAgeCap dep lookahead c r knobs`,
5. `0 ≤ rtt ≤ 2 * tp.syncBudget` and
   `|e_off| ≤ rtt / 2 + hostPairClockRate dep p h * ((9 / 4) * knobs.syncWin + tp.fenceAge)
     + tp.syncSlopeCap * ((3 / 2) * knobs.syncWin + tp.fenceAge)`,
6. Combined: `|e_slope + e_off| ≤ rtt / 2 + tp.syncErrGate / 8
     + hostPairClockRate dep p h * ((9 / 4) * knobs.syncWin + tp.fenceAge
       + tightSyncAgeCap dep lookahead c r knobs)`. -/
theorem unifiedTightSolution_played_syncedOut_err_det (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (hrem : dep.host r ≠ dep.sender) {k : ℕ} {x : ℝ}
    (hx : (unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r k
      = some x) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let h := dep.host r
    ∃ b n,
      k ∈ (w.speaker r).block b
      ∧ ((unifiedTightSolution dep lookahead c knobs).states w lookahead n).askedNext r = b
      ∧ (w.speaker r).asked b < (w.speaker r).out k
      ∧ let stH := tightHostStateAt dep lookahead c knobs w lookahead h n
        let now := (w.clock h).read ((w.speaker r).asked b)
        let orig1 := stepAskedOrig1 cfg tp stH now r ((w.speaker r).block b)
          ((w.speaker r).reported b)
        let sp := stepAskedSyncPair cfg h stH orig1
        let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
        ∃ s e_dev e_slope e_off rtt : ℝ,
          |s| ≤ tp.syncSlopeCap
          ∧ syncedOut - (w.clock dep.sender).read ((w.speaker r).out k)
              = (e_dev + e_slope + e_off) / (1 + s)
          ∧ |e_dev| ≤ tightOutDevErrCap dep r knobs
          ∧ |e_slope| ≤ (hostPairClockRate dep p h + tp.syncSlopeCap)
              * tightSyncAgeCap dep lookahead c r knobs
          ∧ 0 ≤ rtt ∧ rtt ≤ 2 * tp.syncBudget
          ∧ |e_off| ≤ |(PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender h - 1 / 2)
                * PathSample.baseRtt (extractHyper p.1) dep.sender h|
              + max 0 (rtt - Real.exp (-maxClockLogRate)
                  * PathSample.baseRtt (extractHyper p.1) dep.sender h) / 2
              + hostPairClockRate dep p h * ((9 / 4) * knobs.syncWin + tp.fenceAge)
              + tp.syncSlopeCap * ((3 / 2) * knobs.syncWin + tp.fenceAge)
          ∧ |e_slope + e_off| ≤ |(PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender h - 1 / 2)
                * PathSample.baseRtt (extractHyper p.1) dep.sender h|
              + max 0 (rtt - Real.exp (-maxClockLogRate)
                  * PathSample.baseRtt (extractHyper p.1) dep.sender h) / 2
              + tp.syncErrGate / 8
              + hostPairClockRate dep p h * ((9 / 4) * knobs.syncWin + tp.fenceAge
                + tightSyncAgeCap dep lookahead c r knobs) := by
  intro w cfg tp h
  set σ := unifiedTightSolution dep lookahead c knobs
  obtain ⟨b, n, hk_blk, hnext, hlt_out, he, hplay⟩ :=
    exists_asked_step_of_plays_lt σ w lookahead hx
  have hplay' : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w lookahead h n)
      ⟨(w.clock h).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2.plays.any
        (fun kv => kv.1 == k) = true ∨ True := Or.inr trivial
  have hguard := by
    have hhost : w.host r = h := rfl
    rw [hhost] at hplay
    dsimp only [σ] at hplay
    rw [unifiedTightSolution_append] at hplay
    simp only [AlgAction.toCodedAction] at hplay
    exact stepAsked_mem_plays_guard cfg tp h
      (tightHostStateAt dep lookahead c knobs w lookahead h n)
      ((w.clock h).read ((w.speaker r).asked b)) r ((w.speaker r).block b)
      ((w.speaker r).reported b) (playAt_mem hplay)
  obtain ⟨hfresh, ref, refRead, tgtLat, _, hfen_rem, _⟩ := hguard
  obtain ⟨t1, t3, t4, info, hpf, hsy, ht4_le, hnow_t4, _, ht3_ref⟩ := hfen_rem hrem
  have hinv := tightSyncInv_run dep lookahead c hk p lookahead n
  have hgi := hinv.remote_sync_good h info hrem hsy
  have hready : info.ready = true := by
    unfold syncIsFresh at hfresh
    rw [ite_eq_right (show h ≠ cfg.sender from hrem), hsy] at hfresh
    simp only [Bool.and_eq_true] at hfresh
    exact hfresh.1.1
  obtain ⟨hsl_info, t_i, hti_read, rtt, hrtt_nn, hrtt_le, hoff_i⟩ := hgi hready
  obtain ⟨s₁, s₃, s₄, hs13, hs34, hrs1, hrs3, hrs4, ht41⟩ :=
    hinv.remote_pongFence_good h t1 t3 t4 hrem hpf
  refine ⟨b, n, hk_blk, hnext, hlt_out, ?_⟩
  set stH := tightHostStateAt dep lookahead c knobs w lookahead h n
  set now := (w.clock h).read ((w.speaker r).asked b)
  set orig1 := stepAskedOrig1 cfg tp stH now r ((w.speaker r).block b) ((w.speaker r).reported b)
  set outEst := orig1 + (k : ℝ) * (1 / dep.rate)
  set s := clampSkewK info.slope
  set rs := (w.clock dep.sender).read
  set rh := (w.clock h).read
  have hs_eq_info : s = info.slope :=
    clampSkewK_eq_self_of_abs_le (hsl_info.trans (tightParams_syncSlopeCap_le_maxRelSkew dep lookahead c knobs))
  have hs_le_cap : |s| ≤ tp.syncSlopeCap := hs_eq_info ▸ hsl_info
  have hsync_eq :
      let sp := stepAskedSyncPair cfg h stH orig1
      sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
        = info.refTime + (1 / (1 + s)) * (outEst - info.off - info.refTime) := by
    dsimp only [stepAskedSyncPair]
    simp only [show h ≠ cfg.sender from hrem, ↓reduceIte, hsy]
    change info.refTime + (1 / (1 + s)) * (orig1 - info.off - info.refTime)
      + (1 / (1 + s)) * ((k : ℝ) * (1 / dep.rate)) = _
    dsimp only [outEst]; ring
  set e_dev : ℝ := outEst - rh ((w.speaker r).out k)
  set e_slope : ℝ := (rh ((w.speaker r).out k) - rh t_i)
    - (1 + s) * (rs ((w.speaker r).out k) - rs t_i)
  set e_off : ℝ := (rh t_i - rs t_i) - info.off
  have he_slope_le : |e_slope|
      ≤ (hostPairClockRate dep p h + tp.syncSlopeCap) * tightSyncAgeCap dep lookahead c r knobs := by
    have hs4_le : s₄ ≤ (w.speaker r).asked b := by
      by_contra hlt
      push Not at hlt
      have : now < t4 := hrs4 ▸ (w.clock h).strictMono hlt
      linarith
    have hs3_lt_out : s₃ < (w.speaker r).out k := lt_trans hs34 (lt_of_le_of_lt hs4_le hlt_out)
    have hdt1 : (w.speaker r).out k - (w.speaker r).asked b
        ≤ Real.exp maxClockLogRate * (dep.speakerLead r + cfg.outBlockDur r) :=
      unifiedWorld_out_sub_asked_le dep p r hk_blk
    have hfa_nn := (tightParams_fenceAge_pos dep lookahead c hk).le
    have hpr_nn := (tightParams_pongRttCap_pos dep lookahead c hk).le
    have hdt2 : (w.speaker r).asked b - s₄ ≤ Real.exp maxClockLogRate * tp.fenceAge :=
      unifiedWorld_clock_sub_le_inv dep p h hfa_nn
        (by change rh ((w.speaker r).asked b) - rh s₄ ≤ _; rw [hrs4]; exact hnow_t4)
    have hdt3 : s₄ - s₁ ≤ Real.exp maxClockLogRate * tp.pongRttCap :=
      unifiedWorld_clock_sub_le_inv dep p h hpr_nn
        (by change rh s₄ - rh s₁ ≤ _; rw [hrs4, hrs1]; exact ht41)
    have hdt_tot : (w.speaker r).out k - s₃
        ≤ Real.exp maxClockLogRate
          * (dep.speakerLead r + cfg.outBlockDur r + tp.fenceAge + tp.pongRttCap) := by
      have : (w.speaker r).out k - s₃ ≤ ((w.speaker r).out k - (w.speaker r).asked b)
          + ((w.speaker r).asked b - s₄) + (s₄ - s₁) := by linarith
      linarith
    have hrs_s3 : |rs ((w.speaker r).out k) - rs s₃|
        ≤ Real.exp (2 * maxClockLogRate)
          * (dep.speakerLead r + cfg.outBlockDur r + tp.fenceAge + tp.pongRttCap) := by
      have hpos_d : 0 ≤ rs ((w.speaker r).out k) - rs s₃ :=
        sub_nonneg.mpr ((w.clock dep.sender).strictMono.monotone hs3_lt_out.le)
      rw [abs_of_nonneg hpos_d]
      have hsum_nn : 0 ≤ dep.speakerLead r + cfg.outBlockDur r + tp.fenceAge + tp.pongRttCap :=
        add_nonneg (add_nonneg (add_nonneg (dep.speakerLead_pos r).le
          (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)) hfa_nn) hpr_nn
      have h1 := unifiedWorld_clock_sub_le_of_time_le dep p dep.sender
        (mul_nonneg (Real.exp_pos _).le hsum_nn) hdt_tot
      have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * (dep.speakerLead r
          + cfg.outBlockDur r + tp.fenceAge + tp.pongRttCap))
          = Real.exp (2 * maxClockLogRate) * (dep.speakerLead r + cfg.outBlockDur r
            + tp.fenceAge + tp.pongRttCap) := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]
      rwa [hexp] at h1
    have hage : |rs ((w.speaker r).out k) - rs t_i| ≤ tightSyncAgeCap dep lookahead c r knobs := by
      have htri : |rs ((w.speaker r).out k) - rs t_i|
          ≤ |rs ((w.speaker r).out k) - rs s₃| + |rs s₃ - rs t_i| := by
        have hrew : rs ((w.speaker r).out k) - rs t_i
            = (rs ((w.speaker r).out k) - rs s₃) + (rs s₃ - rs t_i) := by ring
        rw [hrew]; exact abs_add_le _ _
      have ht3i : |rs s₃ - rs t_i| ≤ tp.fenceAge := by
        rw [hrs3, hti_read]; exact ht3_ref
      unfold tightSyncAgeCap; linarith
    have he_rew : e_slope
        = ((rh ((w.speaker r).out k) - rs ((w.speaker r).out k)) - (rh t_i - rs t_i))
          - s * (rs ((w.speaker r).out k) - rs t_i) := by
      dsimp only [e_slope]; ring
    have hdrift := unifiedWorld_clockOffset_sub_abs_le_pair dep p h t_i ((w.speaker r).out k)
    have hs_mul : |s * (rs ((w.speaker r).out k) - rs t_i)|
        ≤ tp.syncSlopeCap * |rs ((w.speaker r).out k) - rs t_i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hs_le_cap (abs_nonneg _)
    have htri := abs_sub
      ((rh ((w.speaker r).out k) - rs ((w.speaker r).out k)) - (rh t_i - rs t_i))
      (s * (rs ((w.speaker r).out k) - rs t_i))
    have hstep1 : |e_slope|
        ≤ (hostPairClockRate dep p h + tp.syncSlopeCap) * |rs ((w.speaker r).out k) - rs t_i| := by
      rw [he_rew]; linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hage
      (add_nonneg (hostPairClockRate_nonneg dep p h) (tightParams_syncSlopeCap_nonneg dep lookahead c hk)))
  refine ⟨s, e_dev, e_slope, e_off, rtt, hs_le_cap, ?_, ?_, he_slope_le, hrtt_nn, hrtt_le, hoff_i, ?_⟩
  · rw [hsync_eq, ← hti_read]
    exact syncedOut_sub_senderRead_eq outEst (rh ((w.speaker r).out k)) (rs ((w.speaker r).out k))
      (rs t_i) (rh t_i) info.off info.slope
  · exact unifiedTightSolution_outEst_err_det dep lookahead c hk p r hnext hk_blk hlt_out
  · have hcomb := tightParams_syncSlopeCap_mul_totalArm_le dep lookahead c hk r
    have htri := abs_add_le e_slope e_off
    have heq_arm : tp.syncSlopeCap * tightSyncAgeCap dep lookahead c r knobs
          + tp.syncSlopeCap * ((3 / 2) * knobs.syncWin + tp.fenceAge)
        = tp.syncSlopeCap
          * ((3 / 2) * knobs.syncWin + 2 * tp.fenceAge
              + Real.exp (2 * maxClockLogRate)
                  * (dep.speakerLead r + cfg.outBlockDur r + tp.fenceAge + tp.pongRttCap)) := by
      unfold tightSyncAgeCap; ring
    linarith

end DeterministicSyncedOutError

/-! ## Section 4: Non-Saturating Half-Window `allBusy` Bounds for Regime-Switched Cox Queues -/

section SwitchedCoxAllBusyBounds

/-- **Non-saturating continuous-interval `allBusy` probability bound
(`switchedCox_allBusy_Icc_prob_le`):**
for any regime-switched Cox queue `X` on a single-regime interval `[a, b]` (`a < b`, `W := b - a`)
with load `ρ < 1/2`, being strictly busy throughout `[a, b]` requires EITHER carryover
`backlog X a > W / 2` OR work increment `raw b - raw a > W / 2`, yielding an exponential Chernoff
bound `exp (-(W / (2 * mMax)) * (1 - sqrt (2 * ρ))^2)` with ZERO macro-cell saturation! -/
theorem switchedCox_allBusy_Icc_prob_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {a b r₁_cap r₂_cap : ℝ} (hab : a < b) (hr₁ : 0 ≤ r₁_cap) (hr₂ : 0 ≤ r₂_cap)
    (hreg : regimeIdx sw lamSw a = regimeIdx sw lamSw b)
    (hm₁_pos : 0 < mean₁ (regimeIdx sw lamSw a))
    (hm₂_pos : 0 < mean₂ (regimeIdx sw lamSw a))
    (hrate₁ : ∀ u ∈ Set.Icc a b, rate₁ (regimeIdx sw lamSw a) u ≤ r₁_cap)
    (hrate₂ : ∀ u ∈ Set.Icc a b, rate₂ (regimeIdx sw lamSw a) u ≤ r₂_cap)
    (hρ_half : mean₁ (regimeIdx sw lamSw a) * r₁_cap
      + mean₂ (regimeIdx sw lamSw a) * r₂_cap < 1 / 2) :
    let m₀ := regimeIdx sw lamSw a
    let ρ := mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap
    let mMax := max (mean₁ m₀) (mean₂ m₀)
    let W := b - a
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | ∀ u ∈ Set.Icc a b, 0 < backlog (X ω) u}
      ≤ μΩ {ω | W / 2 ≤ backlog (X ω) a}
        + ENNReal.ofReal (Real.exp (-(W / (2 * mMax)) * (1 - Real.sqrt (2 * ρ)) ^ 2)) := by
  intro m₀ ρ mMax W X
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω, X ω b - X ω a ≤ raw ω b - raw ω a := fun ω => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hab.le)
  have hsub : {ω | ∀ u ∈ Set.Icc a b, 0 < backlog (X ω) u}
      ⊆ {ω | W / 2 ≤ backlog (X ω) a} ∪ {ω | W / 2 < raw ω b - raw ω a} := fun ω hpos => by
    have hwork := backlog_pos_on_Icc_imp_work_ge (switchedCox_tame ..) (switchedCox_monotone ..)
      hab.le hpos
    by_cases h1 : W / 2 ≤ backlog (X ω) a
    · exact Or.inl h1
    · push Not at h1
      have hxl := hX_le ω
      refine Or.inr ?_
      change W / 2 < raw ω b - raw ω a
      dsimp only [W, X] at hwork h1 hxl ⊢
      linarith
  have hW_pos : 0 < W := sub_pos.mpr hab
  have hmMax_pos : 0 < mMax := lt_max_of_lt_left hm₁_pos
  have hρ_nn : 0 ≤ ρ := add_nonneg (mul_nonneg hm₁_pos.le hr₁) (mul_nonneg hm₂_pos.le hr₂)
  have hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      mean₁ m ≤ mMax ∧ mean₂ m ≤ mMax := fun m hm => by
    rw [← hreg, Finset.Icc_self, Finset.mem_singleton] at hm
    subst hm; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hload_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      ∀ u ∈ Set.Icc a b, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ := fun m hm u hu => by
    rw [← hreg, Finset.Icc_self, Finset.mem_singleton] at hm
    subst hm
    exact add_le_add (mul_le_mul_of_nonneg_left (hrate₁ u hu) hm₁_pos.le)
      (mul_le_mul_of_nonneg_left (hrate₂ u hu) hm₂_pos.le)
  have hch := switchedCoxRaw_sub_chernoff_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
    hm₁ hm₂ hind hlaw₁ hlaw₂ hab.le hmMax_pos hρ_nn (show 0 < W / 2 by linarith)
    (show ρ * (b - a) < W / 2 by dsimp only [W]; nlinarith) hmean_le hload_le
  have harg : -((W / 2) / mMax) * (1 - Real.sqrt (ρ * (b - a) / (W / 2))) ^ 2
      = -(W / (2 * mMax)) * (1 - Real.sqrt (2 * ρ)) ^ 2 := by
    have hratio : ρ * (b - a) / (W / 2) = 2 * ρ := by
      dsimp only [W]; field_simp [hW_pos.ne']
    rw [hratio]; ring
  rw [harg] at hch
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hch)

/-- **Non-saturating discrete-grid `allBusy` probability bound
(`switchedCox_allBusy_grid_prob_le`):**
for any discrete probe schedule `t : Fin (N + 1) → Time` with `t 0 < t (Fin.last N)` and step
spacing `≤ δ` inside a single-regime interval `[t 0, t (Fin.last N)]` with load `ρ < 1/2`,
every probe seeing `δ < backlog X (t k)` has exponentially decaying probability controlled by
`W := t (Fin.last N) - t 0`! -/
theorem switchedCox_allBusy_grid_prob_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {N : ℕ} {t : Fin (N + 1) → Time} {δ r₁_cap r₂_cap : ℝ}
    (hab : t 0 < t (Fin.last N))
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ δ)
    (hr₁ : 0 ≤ r₁_cap) (hr₂ : 0 ≤ r₂_cap)
    (hreg : regimeIdx sw lamSw (t 0) = regimeIdx sw lamSw (t (Fin.last N)))
    (hm₁_pos : 0 < mean₁ (regimeIdx sw lamSw (t 0)))
    (hm₂_pos : 0 < mean₂ (regimeIdx sw lamSw (t 0)))
    (hrate₁ : ∀ u ∈ Set.Icc (t 0) (t (Fin.last N)),
      rate₁ (regimeIdx sw lamSw (t 0)) u ≤ r₁_cap)
    (hrate₂ : ∀ u ∈ Set.Icc (t 0) (t (Fin.last N)),
      rate₂ (regimeIdx sw lamSw (t 0)) u ≤ r₂_cap)
    (hρ_half : mean₁ (regimeIdx sw lamSw (t 0)) * r₁_cap
      + mean₂ (regimeIdx sw lamSw (t 0)) * r₂_cap < 1 / 2) :
    let m₀ := regimeIdx sw lamSw (t 0)
    let ρ := mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap
    let mMax := max (mean₁ m₀) (mean₂ m₀)
    let W := t (Fin.last N) - t 0
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | ∀ k : Fin (N + 1), δ < backlog (X ω) (t k)}
      ≤ μΩ {ω | W / 2 ≤ backlog (X ω) (t 0)}
        + ENNReal.ofReal (Real.exp (-(W / (2 * mMax)) * (1 - Real.sqrt (2 * ρ)) ^ 2)) := by
  intro m₀ ρ mMax W X
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω, X ω (t (Fin.last N)) - X ω (t 0) ≤ raw ω (t (Fin.last N)) - raw ω (t 0) :=
    fun ω => by
      by_cases ht : Tame (raw ω)
      · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
      · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hab.le)
  have hsub : {ω | ∀ k : Fin (N + 1), δ < backlog (X ω) (t k)}
      ⊆ {ω | W / 2 ≤ backlog (X ω) (t 0)}
        ∪ {ω | W / 2 < raw ω (t (Fin.last N)) - raw ω (t 0)} := fun ω hgt => by
    have hwork := backlog_gt_grid_imp_work_ge (switchedCox_tame ..) (switchedCox_monotone ..)
      hstep hgt
    by_cases h1 : W / 2 ≤ backlog (X ω) (t 0)
    · exact Or.inl h1
    · push Not at h1
      have hxl := hX_le ω
      refine Or.inr ?_
      change W / 2 < raw ω (t (Fin.last N)) - raw ω (t 0)
      dsimp only [W, X] at hwork h1 hxl ⊢
      linarith
  have hW_pos : 0 < W := sub_pos.mpr hab
  have hmMax_pos : 0 < mMax := lt_max_of_lt_left hm₁_pos
  have hρ_nn : 0 ≤ ρ := add_nonneg (mul_nonneg hm₁_pos.le hr₁) (mul_nonneg hm₂_pos.le hr₂)
  have hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t 0)) (regimeIdx sw lamSw (t (Fin.last N))),
      mean₁ m ≤ mMax ∧ mean₂ m ≤ mMax := fun m hm => by
    rw [← hreg, Finset.Icc_self, Finset.mem_singleton] at hm
    subst hm; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hload_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw (t 0)) (regimeIdx sw lamSw (t (Fin.last N))),
      ∀ u ∈ Set.Icc (t 0) (t (Fin.last N)), mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ :=
    fun m hm u hu => by
      rw [← hreg, Finset.Icc_self, Finset.mem_singleton] at hm
      subst hm
      exact add_le_add (mul_le_mul_of_nonneg_left (hrate₁ u hu) hm₁_pos.le)
        (mul_le_mul_of_nonneg_left (hrate₂ u hu) hm₂_pos.le)
  have hch := switchedCoxRaw_sub_chernoff_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
    hm₁ hm₂ hind hlaw₁ hlaw₂ hab.le hmMax_pos hρ_nn (show 0 < W / 2 by linarith)
    (show ρ * (t (Fin.last N) - t 0) < W / 2 by dsimp only [W]; nlinarith) hmean_le hload_le
  have harg : -((W / 2) / mMax) * (1 - Real.sqrt (ρ * (t (Fin.last N) - t 0) / (W / 2))) ^ 2
      = -(W / (2 * mMax)) * (1 - Real.sqrt (2 * ρ)) ^ 2 := by
    have hratio : ρ * (t (Fin.last N) - t 0) / (W / 2) = 2 * ρ := by
      dsimp only [W]; field_simp [hW_pos.ne']
    rw [hratio]; ring
  rw [harg] at hch
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hch)

end SwitchedCoxAllBusyBounds

end Unisono.Solutions.Tight
