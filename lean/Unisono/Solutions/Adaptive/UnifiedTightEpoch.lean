/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightEpochCore

/-!
# Coordinated Frame-Boundary Level Epoch Invariant & `playTime` Decomposition (`UnifiedTightEpoch`)

Completes the deterministic coordinated-epoch inductive invariant (`tightEpochInv_run`) from
`UnifiedTightEpochCore` (handling `stepTimer` and all 5 `stepReceived` message types), and derives
the step-independent canonical epoch `canonicalEpochAt` and the zero-desync `playTime`
decomposition `unifiedTightSolution_playTime_sub_canonical_le` across all speakers.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (fecGroup codedSendOf playAt playAt_mem
  exists_asked_step_of_plays asked_step_eq asked_step_lt askedNext_monotone
  askedNext_succ askedNext_succ_of_asked states_succ_cases step_eq_cases)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_out_sub_bounds
  unifiedWorld_capture_sub_bounds)

variable {H : Type} {R : ℕ}

section TightEpochCompletion

open scoped Classical
variable [DecidableEq H]

/-- Helper: `stepTimer` preserves `TightEpochInv`. -/
private theorem tightEpochInv_step_timer (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) (n idx : ℕ)
    (ih : TightEpochInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.timer idx)) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
  set hist := tightEpochHist dep lookahead c knobs w la n
  cases hget : st.timers[idx]? with
  | none =>
      refine tightEpochInv_of_eq dep lookahead c knobs p la ?_ ?_ ih
      · change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hget]
      · have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
            (unifiedWorld dep p))
            ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
            = some (.timer idx) := he
        have hget' : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).timers[idx]?
            = none := hget
        simp only [tightEpochHist, he', hget']
  | some tm =>
      set h := tm.host
      set t_ev := tm.time
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .timer
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
      have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
      have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hstep]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
        rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
      have hheld : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
        rw [hstep]; dsimp only [CodedState.handle]
        rw [sendAll_held_eq]; dsimp only [CodedState.observe, obs, Observation.frames]
        by_cases hEq : h' = h
        · subst hEq; simp [st0]
        · simp [hEq, st0]
      have hsym : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
        rw [hstep]; dsimp only [CodedState.handle]
        rw [sendAll_symbols_eq]; dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
        by_cases hEq : h' = h
        · subst hEq; simp [st0]
        · simp [hEq, st0]
      have hcap_eq : stS.capCount = st.handedNext :=
        (tightDevRings_exact_run dep lookahead c knobs p la n).1
      -- History & sender level update
      set roundBlocks := stS.capCount - stS.epochCap
      set roundDone := decide (0 < roundBlocks)
        && AlgScalar.le tp.knobs.ermRoundDur (sMul (AlgScalar.ofNat roundBlocks) cfg.blockDur)
      have hhist_next : tightEpochHist dep lookahead c knobs w la (n + 1)
          = if h = dep.sender then
              if roundDone then
                stepEpochHist cfg tp stS stS.edges stS.lastTarget
                  (pushBounded (max 1 tp.knobs.ermWindow) stS.curRoundStats stS.roundHist) hist
              else hist
            else hist := by
        have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
            ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
            = some (.timer idx) := he
        have hget' : ((unifiedTightSolution dep lookahead c knobs).states w la n).timers[idx]? = some tm := hget
        simp only [tightEpochHist, he', hget']; rfl
      have hupd_aux : ∀ (hist1 : List (TightEpoch R)),
          hist1 = (if h = dep.sender then
              if roundDone then
                stepEpochHist cfg tp stS stS.edges stS.lastTarget
                  (pushBounded (max 1 tp.knobs.ermWindow) stS.curRoundStats stS.roundHist) hist
              else hist
            else hist) →
          (hist1 = []
            ↔ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = true)
          ∧ (∀ hne : hist1 ≠ [], (hist1.head hne).sw = 0)
          ∧ (∀ i (hi : i + 1 < hist1.length),
              (hist1[i]'(by omega)).sw + levelSwitchCooldown cfg knobs ≤ (hist1[i + 1]'hi).sw)
          ∧ (∀ e ∈ hist1, e.sw ≤ st.handedNext * cfg.capBlock)
          ∧ (∀ e ∈ hist1, GoodEpoch dep lookahead c knobs p e)
          ∧ (if hne : hist1 ≠ [] then
                (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame
                  = (hist1.getLast hne).sw
                  ∧ levelListFn knobs.maxLat
                      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
                    = (hist1.getLast hne).lv
                  ∧ levelListFn knobs.maxLat
                      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
                    = if h1 : 1 < hist1.length then (hist1[hist1.length - 2]'(by omega)).lv
                      else (hist1.getLast hne).lv
              else (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame = 0)
          ∧ ((tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges ≠ [] →
              (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = false)
          ∧ (∀ prevLv0 lv0 sw0, ValidLevelTriple hist knobs.maxLat prevLv0 lv0 sw0 →
              ValidLevelTriple hist1 knobs.maxLat prevLv0 lv0 sw0)
          ∧ (∀ q < st.handedNext * cfg.capBlock, ∀ sw0, (∀ e ∈ hist, e.sw ≤ q → e.sw ≤ sw0) →
              ∀ e ∈ hist1, e.sw ≤ q → e.sw ≤ sw0)
          ∧ (∀ e ∈ hist1,
              e.sw ≤ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame)
          ∧ ((tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = true →
              stS.levels.isEmpty = true
              ∧ (h = dep.sender → roundDone = false)
              ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).epochCap = stS.epochCap) := by
        rintro _ rfl
        by_cases hhs : h = dep.sender
        · have hstS1_eq : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
              = (stepHost cfg tp dep.sender stS ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1 := by
            rw [hv dep.sender, ite_eq_left hhs.symm, hhs]
          rw [ite_eq_left hhs, hstS1_eq]
          dsimp only [obs, stepHost, toAlgObs, stepTimer]
          have hcfg_s : dep.sender = cfg.sender := rfl
          rw [ite_eq_left hcfg_s]
          by_cases hrd : roundDone = true
          · have hres := updateSenderLevels_stepEpochHist dep lookahead c hk p hR hcap_eq
              ih.hist_empty_iff ih.hist_head_zero ih.hist_spaced ih.hist_sw_le ih.hist_good
              ih.sender_at_tip
              (fun peer est hne hlk => unifiedTightSolution_edge_minRtt_ge_baseRtt dep lookahead c knobs p la n hne hlk)
              (tgtLat := stS.lastTarget)
              (rounds := pushBounded (max 1 tp.knobs.ermWindow) stS.curRoundStats stS.roundHist)
            have hrd_u : (decide (0 < stS.capCount - stS.epochCap)
                && AlgScalar.le tp.knobs.ermRoundDur
                    (sMul (AlgScalar.ofNat (stS.capCount - stS.epochCap)) cfg.blockDur)) = true := hrd
            simp only [hrd, hrd_u, ↓reduceIte]
            obtain ⟨h1, h2, h3, h4, h5, h6, hne_lv, hval, hq, hsw_all⟩ := hres
            exact ⟨h1, h2, h3, h4, h5, h6, fun _ => hne_lv, hval, hq, hsw_all,
              fun h' => by have hc := h'.symm.trans hne_lv; cases hc⟩
          · have hrd_f : roundDone = false := Bool.eq_false_iff.mpr hrd
            have hrd_u : (decide (0 < stS.capCount - stS.epochCap)
                && AlgScalar.le tp.knobs.ermRoundDur
                    (sMul (AlgScalar.ofNat (stS.capCount - stS.epochCap)) cfg.blockDur)) = false := hrd_f
            simp only [hrd_f, hrd_u, Bool.false_eq_true, ↓reduceIte]
            exact ⟨ih.hist_empty_iff, ih.hist_head_zero, ih.hist_spaced, ih.hist_sw_le, ih.hist_good,
              ih.sender_at_tip, ih.edges_nonempty_levels, fun _ _ _ hv => hv,
              fun _ _ _ hold => hold, sender_switchFrame_ge_hist dep lookahead c knobs p la ih,
              fun h' => ⟨h', fun _ => trivial, trivial⟩⟩
        · rw [ite_eq_right hhs, hv dep.sender, ite_eq_right (Ne.symm hhs)]
          exact ⟨ih.hist_empty_iff, ih.hist_head_zero, ih.hist_spaced, ih.hist_sw_le, ih.hist_good,
            ih.sender_at_tip, ih.edges_nonempty_levels, fun _ _ _ hv => hv,
            fun _ _ _ hold => hold, sender_switchFrame_ge_hist dep lookahead c knobs p la ih,
            fun h' => ⟨h', fun hEq => absurd hEq hhs, rfl⟩⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, hval_up, hq_up, hsw_all, hlv_mono⟩ :=
        hupd_aux (tightEpochHist dep lookahead c knobs w la (n + 1)) hhist_next
      have hstS_vt : ValidLevelTriple (tightEpochHist dep lookahead c knobs w la (n + 1)) knobs.maxLat
          (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
          (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
          (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame :=
        sender_validLevelTriple_of_tip h1 h6
      have hnon_sender_pres : ∀ h', h' ≠ dep.sender →
          (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
            = (tightHostStateAt dep lookahead c knobs w la h' n).prevLevels
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
              = (tightHostStateAt dep lookahead c knobs w la h' n).levels
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
              = (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
              = (tightHostStateAt dep lookahead c knobs w la h' n).sync
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
              = (tightHostStateAt dep lookahead c knobs w la h' n).capRef := fun h' hne => by
        rw [hv h']
        by_cases hEq : h' = h
        · subst hEq; rw [ite_eq_left rfl]
          unfold stepHost; dsimp only [obs, toAlgObs]; unfold stepTimer; dsimp only
          have hne_cfg : h ≠ cfg.sender := hne
          rw [ite_eq_right hne_cfg]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hcache_pres : (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).cache
          = stS.cache
        ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).capRef = stS.capRef := by
        rw [hv dep.sender]
        by_cases hEq : dep.sender = h
        · rw [ite_eq_left hEq, ← hEq]
          unfold stepHost; dsimp only [obs, toAlgObs]; unfold stepTimer; dsimp only
          split_ifs <;> exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hEq]; exact ⟨rfl, rfl⟩
      have hsends_ctrl : ∀ dst msg sym?,
          (dst, msg, sym?) ∈ (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
          sym? = none ∧
          (msg = .ping ((w.clock h).read t_ev)
            ∨ (∃ t1 t2, msg = .pong t1 t2 ((w.clock h).read t_ev))
            ∨ (h = dep.sender ∧ msg = .sync (syncInfoFor tp
                (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)) dst
                ((w.clock dep.sender).read t_ev)))
            ∨ (h ≠ dep.sender ∧ ∃ ep ms stats, msg = .feedback ep ms stats)) := by
        intro dst msg sym? hsm
        have hcand := gateOutbound_mem' hsm
        dsimp only [stepHost, obs, toAlgObs] at hcand
        have ha0 : (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ((w.clock h).read t_ev)).audio = [] := by
          unfold stepTimer; dsimp only; split_ifs <;> rfl
        rw [ha0] at hcand
        have h1' : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
            (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
        rw [h1', List.nil_append, List.mem_map] at hcand
        obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
        injection heq with hd' hrest; injection hrest with hm' hsy'
        subst hd'; subst hm'; refine ⟨hsy'.symm, ?_⟩
        unfold stepTimer at hdm; dsimp only at hdm
        by_cases hs : h = cfg.sender
        · rw [ite_eq_left hs] at hdm; dsimp only at hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hping | hsync) | hpong
          · rw [List.mem_map] at hping; obtain ⟨_, _, h2'⟩ := hping
            injection h2' with _ hm'; exact Or.inl hm'.symm
          · rw [List.mem_map] at hsync; obtain ⟨d0, _, h2'⟩ := hsync
            injection h2' with hd0 hm'; subst hd0; subst hm'
            have hs' : h = dep.sender := hs
            refine Or.inr (Or.inr (Or.inl ⟨hs', ?_⟩))
            have hstS1_eq : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                = (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                    ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1 := by
              rw [hv dep.sender, ite_eq_left hs'.symm]
            rw [hstS1_eq]; unfold stepHost; dsimp only [obs, toAlgObs]
            unfold stepTimer; dsimp only; rw [ite_eq_left hs]
            simp only [hs']; unfold syncInfoFor; rfl
          · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2'⟩ := hpong
            cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
            | none => simp [hp] at h2'
            | some xy =>
                simp only [hp, Option.map_some, Option.some.injEq] at h2'
                injection h2' with _ hm'; subst hm'
                exact Or.inr (Or.inl ⟨xy.1, xy.2, rfl⟩)
        · rw [ite_eq_right hs] at hdm; dsimp only at hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hping | hfb) | hpong
          · rw [List.mem_map] at hping; obtain ⟨_, _, h2'⟩ := hping
            injection h2' with _ hm'; exact Or.inl hm'.symm
          · split_ifs at hfb
            · cases hfb
            · rw [List.mem_singleton] at hfb
              injection hfb with _ hm'; exact Or.inr (Or.inr (Or.inr ⟨hs, _, _, _, hm'⟩))
          · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2'⟩ := hpong
            cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
            | none => simp [hp] at h2'
            | some xy =>
                simp only [hp, Option.map_some, Option.some.injEq] at h2'
                injection h2' with _ hm'; subst hm'
                exact Or.inr (Or.inl ⟨xy.1, xy.2, rfl⟩)
      refine
        { hist_empty_iff := h1
          hist_head_zero := h2
          hist_spaced := h3
          hist_sw_le := by rw [hhc]; exact h4
          hist_good := h5
          sender_at_tip := h6
          edges_nonempty_levels := h7
          host_triple := fun h' => by
            by_cases hEq : h' = dep.sender
            · subst hEq; exact hstS_vt
            · obtain ⟨hp1, hp2, hp3, _, _⟩ := hnon_sender_pres h' hEq
              rw [hp1, hp2, hp3]; exact hval_up _ _ _ (ih.host_triple h')
          remote_ready_nonempty := fun h' info hne hsy hr => by
            obtain ⟨_, hp2, _, hp4, _⟩ := hnon_sender_pres h' hne
            rw [hp4] at hsy; rw [hp2]
            exact ih.remote_ready_nonempty h' info hne hsy hr
          inFlight_inv := fun m hm => by
            rw [hstep] at hm
            rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs
                st0 rfl hm with hold | ⟨dst, msg, sym?, hsm, ho, hd, hm1, hm2⟩
            · obtain ⟨hsy, haud, hfb, hraw, hfec⟩ := ih.inFlight_inv m hold
              refine ⟨fun info hi => ⟨hval_up _ _ _ (hsy info hi).1, (hsy info hi).2⟩,
                fun seq first capR tgt fr info ha =>
                  ⟨hval_up _ _ _ (haud seq first capR tgt fr info ha).1,
                    (haud seq first capR tgt fr info ha).2.1,
                    by rw [hhc]; exact (haud seq first capR tgt fr info ha).2.2⟩,
                hfb, hraw, fun g i hgi => ?_⟩
              obtain ⟨hor, hdst, seq, first, capR, tgt, fr, info, ha, hqall⟩ := hfec g i hgi
              refine ⟨hor, hdst, seq, first, capR, tgt, fr, info, ha, fun q hq => ?_⟩
              obtain ⟨hqlt, hswq⟩ := hqall q hq
              exact ⟨by rw [hhc]; exact hqlt, hq_up q hqlt info.switchFrame hswq⟩
            · obtain ⟨rfl, hcases⟩ := hsends_ctrl dst msg sym? hsm
              have hm2' : m.contents.2 = .raw ∅ := hm2.trans (codedSendOf_none_authorize _ _ _)
              have hraw_ok : ∀ F, m.contents.2 = .raw F → F = ∅ := fun F hF => by
                rw [hm2'] at hF; injection hF with heq; exact heq.symm
              rcases hcases with rfl | ⟨t1, t2, rfl⟩ | ⟨hs, rfl⟩ | ⟨hne, ep, ms, stats, rfl⟩
              · exact ⟨fun _ hi => (by rw [hm1] at hi; cases hi),
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha),
                  fun _ _ _ hfb => (by rw [hm1] at hfb; cases hfb), hraw_ok,
                  fun g i hgi => by rw [hm2'] at hgi; cases hgi⟩
              · exact ⟨fun _ hi => (by rw [hm1] at hi; cases hi),
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha),
                  fun _ _ _ hfb => (by rw [hm1] at hfb; cases hfb), hraw_ok,
                  fun g i hgi => by rw [hm2'] at hgi; cases hgi⟩
              · have hinfo_vt := syncInfoFor_validLevelTriple dep lookahead c knobs hR hstS_vt h7 dst
                  ((w.clock dep.sender).read t_ev)
                refine ⟨fun info' hi => ?_,
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha),
                  fun _ _ _ hfb => (by rw [hm1] at hfb; cases hfb), hraw_ok,
                  fun g i hgi => by rw [hm2'] at hgi; cases hgi⟩
                rw [hm1] at hi; injection hi with heq; subst heq
                exact ⟨hinfo_vt.1, fun _ => hinfo_vt.2⟩
              · exact ⟨fun _ hi => (by rw [hm1] at hi; cases hi),
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha),
                  fun _ _ _ _ => ho ▸ hne, hraw_ok,
                  fun g i hgi => by rw [hm2'] at hgi; cases hgi⟩
          symbols_inv := fun h' g i hi q hq => by
            rw [hsym] at hi
            obtain ⟨hqlt, hswq⟩ := ih.symbols_inv h' g i hi q hq
            refine ⟨by rw [hhc]; exact hqlt, ?_⟩
            by_cases hEq : h' = dep.sender
            · subst hEq; exact fun e he _ => hsw_all e he
            · rw [(hnon_sender_pres h' hEq).2.2.1]; exact hq_up q hqlt _ hswq
          held_inv := fun h' q hq => by
            rw [hheld] at hq
            obtain ⟨hqlt, hswq⟩ := ih.held_inv h' q hq
            refine ⟨by rw [hhc]; exact hqlt, ?_⟩
            by_cases hEq : h' = dep.sender
            · subst hEq; exact fun e he _ => hsw_all e he
            · rw [(hnon_sender_pres h' hEq).2.2.1]; exact hq_up q hqlt _ hswq
          cache_capRead := by rw [hhc, hcache_pres.1]; exact ih.cache_capRead
          capRef_exact := fun h' => by
            rw [hhc]
            by_cases hEq : h' = dep.sender
            · subst hEq; rw [hcache_pres.2]; exact ih.capRef_exact dep.sender
            · rw [(hnon_sender_pres h' hEq).2.2.2.2]; exact ih.capRef_exact h'
          sender_ready_or_timer := fun he_lv => by
            obtain ⟨hstS_e, hnot_rd, hep_eq⟩ := hlv_mono he_lv
            obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer hstS_e
            refine ⟨hep_eq.trans hep0, fun htk' => ?_⟩
            by_cases htk : stS.ticking = true
            · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
              rcases list_mem_eraseIdx_or_eq hu_mem hget with hkeep | rfl
              · refine ⟨u, ?_, hu_h, hu_t⟩
                rw [hstep]; dsimp only [CodedState.handle]
                rw [sendAll_timers_eq]; exact List.mem_append_left _ hkeep
              · -- The erased timer WAS `u` at `dep.sender`!
                have hhs : h = dep.sender := hu_h
                by_cases htle : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs)
                · obtain ⟨u', hu'_m, hu'_h, hu'_t⟩ := sender_handle_schedules_timer dep lookahead c hk
                    p la n t_ev obs st0 rfl (Or.inl rfl) htle
                  exact ⟨u', by rw [hstep, hhs]; exact hu'_m, hu'_h, hu'_t⟩
                · -- `t_ev > handed (tightInitRoundBlocks)` forces `roundDone = true`, contradiction!
                  exfalso
                  push Not at htle
                  have hkey_eq : (st.toState.key w (.timer idx)).1 = t_ev := by
                    simp [State.key, hget, t_ev]
                  have hle_hc : t_ev ≤ w.source.handed st.handedNext :=
                    hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
                  have hB_lt : tightInitRoundBlocks dep knobs < st.handedNext := by
                    by_contra hge; push Not at hge
                    have := w.source.handed_mono hge
                    linarith
                  have hrd_true : roundDone = true := by
                    dsimp only [roundDone, roundBlocks]
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    rw [hep0, Nat.sub_zero, hcap_eq]
                    refine ⟨by omega, ?_⟩
                    have hbd_pos : 0 < cfg.blockDur := by
                      unfold AlgConfig.blockDur; rw [capBlock_eq dep]
                      exact div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos none)) dep.rate_pos
                    have hceil : knobs.ermRoundDur / cfg.blockDur
                        ≤ (⌈knobs.ermRoundDur / cfg.blockDur⌉₊ : ℝ) := Nat.le_ceil _
                    have hcast : (⌈knobs.ermRoundDur / cfg.blockDur⌉₊ : ℝ) ≤ (st.handedNext : ℝ) := by
                      have : ⌈knobs.ermRoundDur / cfg.blockDur⌉₊ ≤ st.handedNext := by
                        unfold tightInitRoundBlocks at hB_lt
                        change ⌈knobs.ermRoundDur / cfg.blockDur⌉₊ + 1 < st.handedNext at hB_lt
                        omega
                      exact Nat.cast_le.mpr this
                    have hmul := mul_le_mul_of_nonneg_right (hceil.trans hcast) hbd_pos.le
                    rw [div_mul_cancel₀ _ hbd_pos.ne'] at hmul
                    exact decide_eq_true hmul
                  rw [hnot_rd hhs] at hrd_true; cases hrd_true
            · have htk_f : stS.ticking = false := Bool.eq_false_iff.mpr htk
              have hEq : dep.sender = h := by
                by_contra hne
                rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
              have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
              have hkey_eq : (st.toState.key w (.timer idx)).1 = t_ev := by
                simp [State.key, hget, t_ev]
              have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
                have h1 : t_ev ≤ w.source.handed st.handedNext :=
                  hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
                rw [hhc0] at h1
                exact h1.trans (w.source.handed_mono (Nat.zero_le _))
              obtain ⟨u', hu'_m, hu'_h, hu'_t⟩ := sender_handle_schedules_timer dep lookahead c hk
                p la n t_ev obs st0 rfl (Or.inr htk_f) htev_le
              exact ⟨u', by rw [hstep, ← hEq]; exact hu'_m, hu'_h, hu'_t⟩ }

/-- Helper: `stepReceived` for `.audio` preserves `TightEpochInv` (split out to keep lemmas short). -/
private theorem tightEpochInv_step_arrival_audio (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (la : ℕ+) (n idx : ℕ) (m0 : InFlight H (AlgMsg H R ℝ × CodedSend))
    (seq first : ℕ) (capR tgt : ℝ) (fr : Bool) (info : AlgSyncInfo R ℝ)
    (ih : TightEpochInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx))
    (hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight[idx]?
      = some m0)
    (hmsg : m0.contents.1 = .audio seq first capR tgt fr info) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set h := m0.destination
  set t_ev := m0.arrival
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .received m0.origin m0.contents (st.brought m0) ((w.clock h).read m0.reached)
  set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
  have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hget
  have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
  have hhist : tightEpochHist dep lookahead c knobs w la (n + 1)
      = tightEpochHist dep lookahead c knobs w la n := by
    have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
        ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
        = some (.arrival idx) := he
    have hget' : ((unifiedTightSolution dep lookahead c knobs).states w la n).inFlight[idx]? = some m0 := hget
    simp only [tightEpochHist, he', hget', hmsg]
    split_ifs <;> rfl
  have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hstep]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
  have hsender_pres :
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
        = (tightHostStateAt dep lookahead c knobs w la dep.sender n).prevLevels
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
          = (tightHostStateAt dep lookahead c knobs w la dep.sender n).levels
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame
          = (tightHostStateAt dep lookahead c knobs w la dep.sender n).switchFrame
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges
          = (tightHostStateAt dep lookahead c knobs w la dep.sender n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).cache
          = (tightHostStateAt dep lookahead c knobs w la dep.sender n).cache
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).capRef
          = (tightHostStateAt dep lookahead c knobs w la dep.sender n).capRef
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).epochCap
          = (tightHostStateAt dep lookahead c knobs w la dep.sender n).epochCap := by
    rw [hv dep.sender]
    by_cases hEq : dep.sender = h
    · rw [ite_eq_left hEq]
      unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
      have hcfg_s : h = cfg.sender := hEq.symm
      simp only [hcfg_s, decide_true, Bool.true_or, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm0_inv := ih.inFlight_inv m0 hm0_mem
  have hinfo_vt := (hm0_inv.2.1 seq first capR tgt fr info hmsg).1
  have hinfo_rdy := (hm0_inv.2.1 seq first capR tgt fr info hmsg).2.1
  have hinfo_cap := (hm0_inv.2.1 seq first capR tgt fr info hmsg).2.2
  have hsw_mono_all : ∀ h',
      ValidLevelTriple (tightEpochHist dep lookahead c knobs w la n) knobs.maxLat
        (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
        (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
        (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
      ∧ (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
          ≤ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
      ∧ (h' = h → h ≠ dep.sender → m0.origin = dep.sender →
          info.switchFrame ≤ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame) := by
    intro h'
    rw [hv h']
    by_cases hEq : h' = h
    · subst hEq; rw [ite_eq_left rfl]
      unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
      by_cases hskip : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
      · rw [ite_eq_left hskip]
        refine ⟨ih.host_triple h, le_rfl, fun _ hne hor => ?_⟩
        exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
        rcases hskip with h1' | h2'
        · exact hne h1'
        · exact h2' hor
      · rw [ite_eq_right hskip]; unfold receiveAudio; dsimp only
        have happ := (ih.host_triple h).applySync_pres hinfo_vt
          (kn := tp.knobs) (now := (w.clock h).read t_ev)
        exact ⟨happ.1, happ.2.1, fun _ _ _ => happ.2.2⟩
    · rw [ite_eq_right hEq]
      exact ⟨ih.host_triple h', le_rfl, fun h' => absurd h' hEq⟩
  have hinf_m : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
      (m.origin ≠ dep.sender ∧ m.contents.2 = .raw ∅
        ∧ ∃ ep ms stats, m.contents.1 = .feedback ep ms stats) := by
    intro m hm
    rw [hstep] at hm
    rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs
        st0 rfl hm with hold | ⟨dst, msg, sym?, hsm, ho, _, hm1, hm2⟩
    · exact Or.inl (List.mem_of_mem_eraseIdx hold)
    · have hcand := gateOutbound_mem' hsm
      dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
      unfold stepReceived at hcand; dsimp only at hcand
      by_cases hskip : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
      · rw [ite_eq_left hskip] at hcand; dsimp only at hcand
        have h1' : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
            (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
        rw [h1'] at hcand; cases hcand
      · rw [ite_eq_right hskip] at hcand; dsimp only at hcand
        have hne_s : h ≠ dep.sender := by
          intro heq; apply hskip; simp [heq, cfg, AlgConfig.ofDeployment]
        have h1' : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
            (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
        rw [h1', List.nil_append, List.mem_map] at hcand
        obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
        injection heq with _ hrest; injection hrest with hm' hsy'
        subst hm'; subst hsy'
        have hmem_ite : ∀ (b : Bool) (a : H × AlgMsg H R ℝ),
            (d', m') ∈ (if b = true then [a] else []) → (d', m') = a := fun b a h => by
          cases b <;> simp at h; exact h
        unfold receiveAudio at hdm; dsimp only at hdm
        have hfb_eq := congrArg Prod.snd (hmem_ite _ _ hdm)
        exact Or.inr ⟨ho ▸ hne_s, hm2.trans (codedSendOf_none_authorize _ _ _),
          _, _, _, hm1.trans hfb_eq⟩
  have hsym_next : ∀ h' g i, i ∈ (σ.states w la (n + 1)).symbols h' g →
      ∀ q ∈ g.needs i,
        q < st.handedNext * cfg.capBlock
        ∧ ∀ e ∈ tightEpochHist dep lookahead c knobs w la n, e.sw ≤ q →
            e.sw ≤ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame := by
    intro h' g i hi q hq
    rw [hstep] at hi; dsimp only [CodedState.handle] at hi
    rw [sendAll_symbols_eq] at hi; dsimp only [CodedState.observe, CodedState.symbolsAfter, obs] at hi
    by_cases hEq : h' = h
    · subst hEq
      rw [Function.update_self] at hi
      rcases hc : m0.contents with ⟨mc1, mc2⟩
      rw [hc] at hi
      cases mc2 with
      | raw F =>
          dsimp only at hi
          obtain ⟨h1', h2'⟩ := ih.symbols_inv h g i hi q hq
          exact ⟨h1', fun e he hle => (h2' e he hle).trans (hsw_mono_all h).2.1⟩
      | fec g0 i0 =>
          dsimp only at hi
          have hc2 : m0.contents.2 = .fec g0 i0 := by rw [hc]
          by_cases hg : g = g0
          · subst hg; rw [Function.update_self, Finset.mem_insert] at hi
            rcases hi with rfl | hold
            · obtain ⟨hor, hdst, _, _, _, _, _, info', ha', hqall⟩ := hm0_inv.2.2.2.2 g i hc2
              rw [hmsg] at ha'; injection ha' with _ _ _ _ _ hi_eq; subst hi_eq
              obtain ⟨hqlt, hswq⟩ := hqall q hq
              exact ⟨hqlt, fun e he hle => (hswq e he hle).trans
                ((hsw_mono_all h).2.2 rfl hdst hor)⟩
            · obtain ⟨h1', h2'⟩ := ih.symbols_inv h g i hold q hq
              exact ⟨h1', fun e he hle => (h2' e he hle).trans (hsw_mono_all h).2.1⟩
          · rw [Function.update_of_ne hg] at hi
            obtain ⟨h1', h2'⟩ := ih.symbols_inv h g i hi q hq
            exact ⟨h1', fun e he hle => (h2' e he hle).trans (hsw_mono_all h).2.1⟩
    · rw [Function.update_of_ne hEq] at hi
      obtain ⟨h1', h2'⟩ := ih.symbols_inv h' g i hi q hq
      exact ⟨h1', fun e he hle => (h2' e he hle).trans (hsw_mono_all h').2.1⟩
  dsimp only [w, σ, st] at hhist hhc hsender_pres
  refine
    { hist_empty_iff := by rw [hhist, hsender_pres.2.1]; exact ih.hist_empty_iff
      hist_head_zero := by rw [hhist]; exact ih.hist_head_zero
      hist_spaced := by simp only [hhist]; exact ih.hist_spaced
      hist_sw_le := by rw [hhist, hhc]; exact ih.hist_sw_le
      hist_good := by rw [hhist]; exact ih.hist_good
      sender_at_tip := by
        simp only [hhist, hsender_pres.1, hsender_pres.2.1, hsender_pres.2.2.1]; exact ih.sender_at_tip
      edges_nonempty_levels := by
        simp only [hsender_pres.2.1, hsender_pres.2.2.2.1]; exact ih.edges_nonempty_levels
      host_triple := fun h' => by rw [hhist]; exact (hsw_mono_all h').1
      remote_ready_nonempty := fun h' info' hne hsy hr => by
        rw [hv h'] at hsy ⊢
        by_cases hEq : h' = h
        · subst hEq; rw [ite_eq_left rfl] at hsy ⊢
          unfold stepHost at hsy ⊢; dsimp only [obs, toAlgObs] at hsy ⊢
          rw [hmsg] at hsy ⊢; unfold stepReceived at hsy ⊢; dsimp only at hsy ⊢
          by_cases hskip : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
          · rw [ite_eq_left hskip] at hsy ⊢
            exact ih.remote_ready_nonempty h info' hne hsy hr
          · rw [ite_eq_right hskip] at hsy ⊢; unfold receiveAudio at hsy ⊢; dsimp only at hsy ⊢
            exact applySync_ready_levels_nonempty
              (fun s hs hr' => ih.remote_ready_nonempty h s hne hs hr')
              (hinfo_rdy hne) hsy hr
        · rw [ite_eq_right hEq] at hsy ⊢
          exact ih.remote_ready_nonempty h' info' hne hsy hr
      inFlight_inv := fun m hm => by
        rw [hhist, hhc]
        rcases hinf_m m hm with hold | ⟨hor_ne, hraw0, ep, ms, stats, hfb⟩
        · exact ih.inFlight_inv m hold
        · exact ⟨fun _ hi => (by rw [hfb] at hi; cases hi),
            fun _ _ _ _ _ _ ha => (by rw [hfb] at ha; cases ha),
            fun _ _ _ _ => hor_ne,
            fun F hF => by rw [hraw0] at hF; injection hF with heq; exact heq.symm,
            fun g i hgi => by rw [hraw0] at hgi; cases hgi⟩
      symbols_inv := fun h' g i hi q hq => by
        rw [hhist, hhc]; exact hsym_next h' g i hi q hq
      held_inv := fun h' q hq => by
        rw [hhist, hhc]
        rw [hstep] at hq; dsimp only [CodedState.handle] at hq
        rw [sendAll_held_eq] at hq; dsimp only [CodedState.observe, obs, Observation.frames] at hq
        by_cases hEq : h' = h
        · subst hEq
          rw [Function.update_self, Finset.mem_union] at hq
          rcases hq with hold | hbr
          · obtain ⟨h1', h2'⟩ := ih.held_inv h q hold
            exact ⟨h1', fun e he hle => (h2' e he hle).trans (hsw_mono_all h).2.1⟩
          · unfold CodedState.brought at hbr
            rcases hc : m0.contents with ⟨mc1, mc2⟩
            cases mc2 with
            | raw F =>
                have hc2 : m0.contents.2 = .raw F := by rw [hc]
                rw [hc2] at hbr
                rw [hm0_inv.2.2.2.1 F hc2] at hbr; simp at hbr
            | fec g i =>
                have hc2 : m0.contents.2 = .fec g i := by rw [hc]
                rw [hc2] at hbr
                obtain ⟨j, hj, hqj⟩ := FecGroup.exists_needs_of_mem_recovered hbr
                have hj_sym : j ∈ (σ.states w la (n + 1)).symbols h g := by
                  rw [hstep]; dsimp only [CodedState.handle]
                  rw [sendAll_symbols_eq]; dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
                  rw [hc]; dsimp only; rw [Function.update_self, Function.update_self]
                  exact hj
                exact hsym_next h g j hj_sym q hqj
        · rw [Function.update_of_ne hEq] at hq
          obtain ⟨h1', h2'⟩ := ih.held_inv h' q hq
          exact ⟨h1', fun e he hle => (h2' e he hle).trans (hsw_mono_all h').2.1⟩
      cache_capRead := by rw [hhc, hsender_pres.2.2.2.2.1]; exact ih.cache_capRead
      capRef_exact := fun h' ref refRead tgt' hcr => by
        rw [hhc]
        by_cases hEq : h' = h
        · subst hEq
          rw [hv h, ite_eq_left rfl] at hcr
          unfold stepHost at hcr; dsimp only [obs, toAlgObs] at hcr; rw [hmsg] at hcr
          unfold stepReceived at hcr; dsimp only at hcr
          by_cases hskip : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
          · rw [ite_eq_left hskip] at hcr
            exact ih.capRef_exact h ref refRead tgt' hcr
          · rw [ite_eq_right hskip] at hcr; unfold receiveAudio at hcr; dsimp only at hcr
            have hor : m0.origin = dep.sender := by
              by_contra hne; apply hskip; simp [hne, cfg, AlgConfig.ofDeployment]
            split_ifs at hcr
            · injection hcr with h1'
              injection h1' with href' h2'
              injection h2' with hread' _
              obtain ⟨hseq, hfirst, hcapR⟩ := hinfo_cap hor
              exact ⟨seq, hseq, href'.symm.trans hfirst, hread'.symm.trans hcapR⟩
            · exact ih.capRef_exact h ref refRead tgt' hcr
        · rw [hv h', ite_eq_right hEq] at hcr
          exact ih.capRef_exact h' ref refRead tgt' hcr
      sender_ready_or_timer := fun he_lv => by
        rw [hsender_pres.2.1] at he_lv
        obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer he_lv
        refine ⟨hsender_pres.2.2.2.2.2.2.trans hep0, fun htk' => ?_⟩
        by_cases htk : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = true
        · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
          refine ⟨u, ?_, hu_h, hu_t⟩
          rw [hstep]; dsimp only [CodedState.handle]
          rw [sendAll_timers_eq]; exact List.mem_append_left _ hu_mem
        · have htk_f : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = false :=
            Bool.eq_false_iff.mpr htk
          have hEq : dep.sender = h := by
            by_contra hne
            rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
          have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
          have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by
            simp [State.key, hget, t_ev]
          have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
            have h1 : t_ev ≤ w.source.handed st.handedNext :=
              hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
            rw [hhc0] at h1
            exact h1.trans (w.source.handed_mono (Nat.zero_le _))
          obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
            t_ev obs st0 rfl (Or.inr htk_f) htev_le
          exact ⟨u, by rw [hstep, ← hEq]; exact hu_m, hu_h, hu_t⟩ }

/-- Helper: `stepReceived` for `.pong` preserves `TightEpochInv`. -/
private theorem tightEpochInv_step_arrival_pong (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (la : ℕ+) (hR : 0 < R) (n idx : ℕ) (m0 : InFlight H (AlgMsg H R ℝ × CodedSend))
    (t1 t2 t3 : ℝ)
    (ih : TightEpochInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx))
    (hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight[idx]?
      = some m0)
    (hmsg : m0.contents.1 = .pong t1 t2 t3) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
  set hist := tightEpochHist dep lookahead c knobs w la n
  set h := m0.destination
  set t_ev := m0.arrival
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .received m0.origin m0.contents (st.brought m0) ((w.clock h).read m0.reached)
  set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
  have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hget
  have hm0_inv := ih.inFlight_inv m0 hm0_mem
  have hm0_raw : m0.contents.2 = .raw ∅ := by
    cases hc2 : m0.contents.2 with
    | raw F => rw [hm0_inv.2.2.2.1 F hc2]
    | fec g i =>
        obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := hm0_inv.2.2.2.2 g i hc2
        rw [hmsg] at ha; cases ha
  have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
  have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hstep]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
  have hheld : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
    rw [hstep]; dsimp only [CodedState.handle]
    rw [sendAll_held_eq]; dsimp only [CodedState.observe, obs, Observation.frames]
    have hbr : st.brought m0 = ∅ := by unfold CodedState.brought; rw [hm0_raw]
    rw [hbr]
    by_cases hEq : h' = h
    · subst hEq; simp [st0]
    · simp [hEq, st0]
  have hsym : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
    rw [hstep]; dsimp only [CodedState.handle]
    rw [sendAll_symbols_eq]; dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
    rcases hc : m0.contents with ⟨mc1, mc2⟩
    have hc2 : mc2 = .raw ∅ := by have := hm0_raw; rw [hc] at this; exact this
    subst hc2; dsimp only
    by_cases hEq : h' = h
    · subst hEq; simp [st0]
    · simp [hEq, st0]
  have hcap_eq : stS.capCount = st.handedNext :=
    (tightDevRings_exact_run dep lookahead c knobs p la n).1
  set up := updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev) t1 t2 t3
    ((w.clock dep.sender).read m0.reached) (assocGet stS.peerSync m0.origin PeerSyncState.empty)
  have hhist_next : tightEpochHist dep lookahead c knobs w la (n + 1)
      = if h = dep.sender then
          match up.2 with
          | some e =>
              if !(lookupEdge stS.edges m0.origin).isSome then
                stepEpochHist cfg tp stS (setEdgeEst stS.edges m0.origin e) stS.lastTarget
                  (stS.curRoundStats :: stS.roundHist) hist
              else hist
          | none => hist
        else hist := by
    have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
        ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
        = some (.arrival idx) := he
    have hget' : ((unifiedTightSolution dep lookahead c knobs).states w la n).inFlight[idx]? = some m0 := hget
    simp only [tightEpochHist, he', hget', hmsg]; rfl
  have hupd_aux : ∀ (hist1 : List (TightEpoch R)),
      hist1 = (if h = dep.sender then
          match up.2 with
          | some e =>
              if !(lookupEdge stS.edges m0.origin).isSome then
                stepEpochHist cfg tp stS (setEdgeEst stS.edges m0.origin e) stS.lastTarget
                  (stS.curRoundStats :: stS.roundHist) hist
              else hist
          | none => hist
        else hist) →
      (hist1 = []
        ↔ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = true)
      ∧ (∀ hne : hist1 ≠ [], (hist1.head hne).sw = 0)
      ∧ (∀ i (hi : i + 1 < hist1.length),
          (hist1[i]'(by omega)).sw + levelSwitchCooldown cfg knobs ≤ (hist1[i + 1]'hi).sw)
      ∧ (∀ e ∈ hist1, e.sw ≤ st.handedNext * cfg.capBlock)
      ∧ (∀ e ∈ hist1, GoodEpoch dep lookahead c knobs p e)
      ∧ (if hne : hist1 ≠ [] then
            (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame
              = (hist1.getLast hne).sw
              ∧ levelListFn knobs.maxLat
                  (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
                = (hist1.getLast hne).lv
              ∧ levelListFn knobs.maxLat
                  (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
                = if h1 : 1 < hist1.length then (hist1[hist1.length - 2]'(by omega)).lv
                  else (hist1.getLast hne).lv
          else (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame = 0)
      ∧ ((tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges ≠ [] →
          (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = false)
      ∧ (∀ prevLv0 lv0 sw0, ValidLevelTriple hist knobs.maxLat prevLv0 lv0 sw0 →
          ValidLevelTriple hist1 knobs.maxLat prevLv0 lv0 sw0)
      ∧ (∀ q < st.handedNext * cfg.capBlock, ∀ sw0, (∀ e ∈ hist, e.sw ≤ q → e.sw ≤ sw0) →
          ∀ e ∈ hist1, e.sw ≤ q → e.sw ≤ sw0)
      ∧ (∀ e ∈ hist1,
          e.sw ≤ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame)
      ∧ ((tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = true →
          stS.levels.isEmpty = true)
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).cache = stS.cache
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).capRef = stS.capRef
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).epochCap = stS.epochCap := by
    rintro _ rfl
    by_cases hhs : h = dep.sender
    · have hstS1_eq : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
          = (stepHost cfg tp dep.sender stS ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1 := by
        rw [hv dep.sender, ite_eq_left hhs.symm, hhs]
      have hedges_next_rtt : ∀ peer est, peer ≠ dep.sender →
          lookupEdge (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges peer = some est →
          tightRttFloor dep p knobs peer ≤ est.minRtt := fun peer est hne hlk =>
        unifiedTightSolution_edge_minRtt_ge_baseRtt dep lookahead c knobs p la (n + 1) hne hlk
      have hclk_r : (w.clock h).read m0.reached = (w.clock dep.sender).read m0.reached := by rw [hhs]
      rw [ite_eq_left hhs, hstS1_eq]
      dsimp only [stepHost, obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
      have hcfg_s : dep.sender = cfg.sender := rfl
      rw [ite_eq_left hcfg_s, hclk_r]
      have hup_eq : updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev) t1 t2 t3
          ((w.clock dep.sender).read m0.reached)
          (assocGet stS.peerSync m0.origin PeerSyncState.empty) = up := rfl
      cases hup2 : up.2 with
      | none =>
          have hpair : updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev) t1 t2 t3
              ((w.clock dep.sender).read m0.reached)
              (assocGet stS.peerSync m0.origin PeerSyncState.empty) = (up.1, none) := by
            rw [hup_eq]; exact Prod.ext rfl hup2
          rw [hpair]; dsimp only
          exact ⟨ih.hist_empty_iff, ih.hist_head_zero, ih.hist_spaced, ih.hist_sw_le, ih.hist_good,
            ih.sender_at_tip, ih.edges_nonempty_levels, fun _ _ _ hv => hv,
            fun _ _ _ hold => hold, sender_switchFrame_ge_hist dep lookahead c knobs p la ih,
            id, rfl, rfl, rfl⟩
      | some e0 =>
          have hpair : updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev) t1 t2 t3
              ((w.clock dep.sender).read m0.reached)
              (assocGet stS.peerSync m0.origin PeerSyncState.empty) = (up.1, some e0) := by
            rw [hup_eq]; exact Prod.ext rfl hup2
          rw [hpair]; dsimp only
          by_cases hwk : (lookupEdge stS.edges m0.origin).isSome = true
          · simp only [hwk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hne_old : stS.edges ≠ [] := by
              intro hnil; rw [hnil] at hwk; simp [lookupEdge] at hwk
            exact ⟨ih.hist_empty_iff, ih.hist_head_zero, ih.hist_spaced, ih.hist_sw_le, ih.hist_good,
              ih.sender_at_tip, fun _ => ih.edges_nonempty_levels hne_old,
              fun _ _ _ hv => hv, fun _ _ _ hold => hold,
              sender_switchFrame_ge_hist dep lookahead c knobs p la ih, id, trivial, trivial, trivial⟩
          · have hwk_f : (lookupEdge stS.edges m0.origin).isSome = false := Bool.eq_false_iff.mpr hwk
            simp only [hwk_f, Bool.not_false, ↓reduceIte]
            have hedges1_eq : (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges
                = setEdgeEst stS.edges m0.origin e0 := by
              rw [hstS1_eq]; dsimp only [stepHost, obs, toAlgObs]; rw [hmsg]
              unfold stepReceived; dsimp only; rw [ite_eq_left hcfg_s, hclk_r, hpair]
            have hres := updateSenderLevels_stepEpochHist dep lookahead c hk p hR hcap_eq
              ih.hist_empty_iff ih.hist_head_zero ih.hist_spaced ih.hist_sw_le ih.hist_good
              ih.sender_at_tip
              (fun peer est hne hlk => hedges_next_rtt peer est hne (hedges1_eq.symm ▸ hlk))
              (edges := setEdgeEst stS.edges m0.origin e0)
              (tgtLat := stS.lastTarget) (rounds := stS.curRoundStats :: stS.roundHist)
            obtain ⟨h1, h2, h3, h4, h5, h6, hne_lv, hval, hq, hsw_all⟩ := hres
            exact ⟨h1, h2, h3, h4, h5, h6, fun _ => hne_lv, hval, hq, hsw_all,
              (fun h' => by have hc := h'.symm.trans hne_lv; cases hc), trivial, trivial, trivial⟩
    · rw [ite_eq_right hhs, hv dep.sender, ite_eq_right (Ne.symm hhs)]
      exact ⟨ih.hist_empty_iff, ih.hist_head_zero, ih.hist_spaced, ih.hist_sw_le, ih.hist_good,
        ih.sender_at_tip, ih.edges_nonempty_levels, fun _ _ _ hv => hv,
        fun _ _ _ hold => hold, sender_switchFrame_ge_hist dep lookahead c knobs p la ih,
        id, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hval_up, hq_up, hsw_all, hlv_mono, hcache_eq, hcr_eq, hep_eq⟩ :=
    hupd_aux (tightEpochHist dep lookahead c knobs w la (n + 1)) hhist_next
  have hstS_vt : ValidLevelTriple (tightEpochHist dep lookahead c knobs w la (n + 1)) knobs.maxLat
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame :=
    sender_validLevelTriple_of_tip h1 h6
  have hnon_sender_pres : ∀ h', h' ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
        = (tightHostStateAt dep lookahead c knobs w la h' n).prevLevels
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
          = (tightHostStateAt dep lookahead c knobs w la h' n).levels
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
          = (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
          = (tightHostStateAt dep lookahead c knobs w la h' n).sync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
          = (tightHostStateAt dep lookahead c knobs w la h' n).capRef := fun h' hne => by
    rw [hv h']
    by_cases hEq : h' = h
    · subst hEq; rw [ite_eq_left rfl]
      unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
      have hne_cfg : h ≠ cfg.sender := hne
      rw [ite_eq_right hne_cfg]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hsends_sync : ∀ dst msg sym?,
      (dst, msg, sym?) ∈ (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
        ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
      sym? = none ∧ h = dep.sender
      ∧ msg = .sync (syncInfoFor tp
          (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)) dst
          ((w.clock dep.sender).read t_ev)) := by
    intro dst msg sym? hsm
    have hcand := gateOutbound_mem' hsm
    dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
    unfold stepReceived at hcand; dsimp only at hcand
    by_cases hs : h = cfg.sender
    · rw [ite_eq_left hs] at hcand
      have hs' : h = dep.sender := hs
      generalize hup_g : updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock h).read t_ev) t1 t2 t3
          ((w.clock h).read m0.reached)
          (assocGet (tightHostStateAt dep lookahead c knobs w la h n).peerSync m0.origin
            PeerSyncState.empty) = up' at hcand
      rcases up' with ⟨ps1', est?'⟩
      cases est?' with
      | none =>
          dsimp only at hcand; rw [ite_eq_left hs] at hcand; cases hcand
      | some e0 =>
          dsimp only at hcand; rw [ite_eq_left hs, List.map_nil, List.nil_append, List.mem_map] at hcand
          obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
          injection heq with hd' hrest; injection hrest with hm' hsy'
          subst hd'; subst hm'
          refine ⟨hsy'.symm, hs', ?_⟩
          have hstS1_eq : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
              = (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                  ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1 := by
            rw [hv dep.sender, ite_eq_left hs'.symm]
          by_cases hwk : (!(lookupEdge (tightHostStateAt dep lookahead c knobs w la h n).edges
              m0.origin).isSome) = true
          · simp only [hwk, ↓reduceIte] at hdm
            rw [List.mem_map] at hdm; obtain ⟨d0, _, h2'⟩ := hdm
            injection h2' with hd0 hm0; subst hd0; subst hm0
            rw [hstS1_eq]; unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]
            unfold stepReceived; dsimp only; rw [ite_eq_left hs, hup_g]; dsimp only
            simp only [hwk, ↓reduceIte]; simp only [hs']; unfold syncInfoFor; rfl
          · have hwk_f : (!(lookupEdge (tightHostStateAt dep lookahead c knobs w la h n).edges
                m0.origin).isSome) = false := Bool.eq_false_iff.mpr hwk
            simp only [hwk_f, Bool.false_eq_true, ↓reduceIte] at hdm
            rw [List.mem_singleton] at hdm
            injection hdm with hd0 hm0; subst hd0; subst hm0
            rw [hstS1_eq]; unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]
            unfold stepReceived; dsimp only; rw [ite_eq_left hs, hup_g]; dsimp only
            simp only [hwk_f, Bool.false_eq_true, ↓reduceIte]; simp only [hs']; unfold syncInfoFor; rfl
    · rw [ite_eq_right hs, ite_eq_right hs] at hcand; cases hcand
  refine
    { hist_empty_iff := h1
      hist_head_zero := h2
      hist_spaced := h3
      hist_sw_le := by rw [hhc]; exact h4
      hist_good := h5
      sender_at_tip := h6
      edges_nonempty_levels := h7
      host_triple := fun h' => by
        by_cases hEq : h' = dep.sender
        · subst hEq; exact hstS_vt
        · obtain ⟨hp1, hp2, hp3, _, _⟩ := hnon_sender_pres h' hEq
          rw [hp1, hp2, hp3]; exact hval_up _ _ _ (ih.host_triple h')
      remote_ready_nonempty := fun h' info hne hsy hr => by
        obtain ⟨_, hp2, _, hp4, _⟩ := hnon_sender_pres h' hne
        rw [hp4] at hsy; rw [hp2]
        exact ih.remote_ready_nonempty h' info hne hsy hr
      inFlight_inv := fun m hm => by
        rw [hstep] at hm
        rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs
            st0 rfl hm with hold | ⟨dst, msg, sym?, hsm, _, _, hm1, hm2⟩
        · obtain ⟨hsy, haud, hfb, hraw, hfec⟩ := ih.inFlight_inv m (List.mem_of_mem_eraseIdx hold)
          refine ⟨fun info hi => ⟨hval_up _ _ _ (hsy info hi).1, (hsy info hi).2⟩,
            fun seq first capR tgt fr info ha =>
              ⟨hval_up _ _ _ (haud seq first capR tgt fr info ha).1,
                (haud seq first capR tgt fr info ha).2.1,
                by rw [hhc]; exact (haud seq first capR tgt fr info ha).2.2⟩,
            hfb, hraw, fun g i hgi => ?_⟩
          obtain ⟨hor, hdst, seq, first, capR, tgt, fr, info, ha, hqall⟩ := hfec g i hgi
          refine ⟨hor, hdst, seq, first, capR, tgt, fr, info, ha, fun q hq => ?_⟩
          obtain ⟨hqlt, hswq⟩ := hqall q hq
          exact ⟨by rw [hhc]; exact hqlt, hq_up q hqlt info.switchFrame hswq⟩
        · obtain ⟨rfl, _, rfl⟩ := hsends_sync dst msg sym? hsm
          have hm2' : m.contents.2 = .raw ∅ := hm2.trans (codedSendOf_none_authorize _ _ _)
          have hinfo_vt := syncInfoFor_validLevelTriple dep lookahead c knobs hR hstS_vt h7 dst
            ((w.clock dep.sender).read t_ev)
          refine ⟨fun info' hi => ?_,
            fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha),
            fun _ _ _ hfb => (by rw [hm1] at hfb; cases hfb),
            fun F hF => by rw [hm2'] at hF; injection hF with heq; exact heq.symm,
            fun g i hgi => by rw [hm2'] at hgi; cases hgi⟩
          rw [hm1] at hi; injection hi with heq; subst heq
          exact ⟨hinfo_vt.1, fun _ => hinfo_vt.2⟩
      symbols_inv := fun h' g i hi q hq => by
        rw [hsym] at hi
        obtain ⟨hqlt, hswq⟩ := ih.symbols_inv h' g i hi q hq
        refine ⟨by rw [hhc]; exact hqlt, ?_⟩
        by_cases hEq : h' = dep.sender
        · subst hEq; exact fun e he _ => hsw_all e he
        · rw [(hnon_sender_pres h' hEq).2.2.1]; exact hq_up q hqlt _ hswq
      held_inv := fun h' q hq => by
        rw [hheld] at hq
        obtain ⟨hqlt, hswq⟩ := ih.held_inv h' q hq
        refine ⟨by rw [hhc]; exact hqlt, ?_⟩
        by_cases hEq : h' = dep.sender
        · subst hEq; exact fun e he _ => hsw_all e he
        · rw [(hnon_sender_pres h' hEq).2.2.1]; exact hq_up q hqlt _ hswq
      cache_capRead := by rw [hhc, hcache_eq]; exact ih.cache_capRead
      capRef_exact := fun h' => by
        rw [hhc]
        by_cases hEq : h' = dep.sender
        · subst hEq; rw [hcr_eq]; exact ih.capRef_exact dep.sender
        · rw [(hnon_sender_pres h' hEq).2.2.2.2]; exact ih.capRef_exact h'
      sender_ready_or_timer := fun he_lv => by
        have hstS_e : stS.levels.isEmpty = true := hlv_mono he_lv
        obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer hstS_e
        refine ⟨hep_eq.trans hep0, fun htk' => ?_⟩
        by_cases htk : stS.ticking = true
        · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
          refine ⟨u, ?_, hu_h, hu_t⟩
          rw [hstep]; dsimp only [CodedState.handle]
          rw [sendAll_timers_eq]; exact List.mem_append_left _ hu_mem
        · have htk_f : stS.ticking = false := Bool.eq_false_iff.mpr htk
          have hEq : dep.sender = h := by
            by_contra hne
            rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
          have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
          have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by
            simp [State.key, hget, t_ev]
          have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
            have h1 : t_ev ≤ w.source.handed st.handedNext :=
              hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
            rw [hhc0] at h1
            exact h1.trans (w.source.handed_mono (Nat.zero_le _))
          obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
            t_ev obs st0 rfl (Or.inr htk_f) htev_le
          exact ⟨u, by rw [hstep, ← hEq]; exact hu_m, hu_h, hu_t⟩ }

/-- Helper: `stepReceived` for `.ping`, `.sync`, `.feedback` (dispatches `.pong` & `.audio` to their
focused helpers above). -/
private theorem tightEpochInv_step_arrival (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) (n idx : ℕ)
    (ih : TightEpochInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx)) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hget : st.inFlight[idx]? with
  | none =>
      refine tightEpochInv_of_eq dep lookahead c knobs p la ?_ ?_ ih
      · change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hget]
      · have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
            (unifiedWorld dep p))
            ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
            = some (.arrival idx) := he
        have hget' : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight[idx]?
            = none := hget
        simp only [tightEpochHist, he', hget']
  | some m0 =>
      cases hmsg : m0.contents.1 with
      | pong t1 t2 t3 =>
          exact tightEpochInv_step_arrival_pong dep lookahead c hk p la hR n idx m0 t1 t2 t3 ih he hget hmsg
      | audio seq first capR tgt fr info =>
          exact tightEpochInv_step_arrival_audio dep lookahead c hk p la n idx m0 seq first capR tgt fr info ih he hget hmsg
      | ping t1 =>
          set h := m0.destination; set t_ev := m0.arrival
          set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
            .received m0.origin m0.contents (st.brought m0) ((w.clock h).read m0.reached)
          set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
          have hm0_inv := ih.inFlight_inv m0 (List.mem_of_getElem? hget)
          have hm0_raw : m0.contents.2 = .raw ∅ := by
            cases hc2 : m0.contents.2 with
            | raw F => rw [hm0_inv.2.2.2.1 F hc2]
            | fec g i => obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := hm0_inv.2.2.2.2 g i hc2; rw [hmsg] at ha; cases ha
          have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
            change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
          have hhist : tightEpochHist dep lookahead c knobs w la (n + 1)
              = tightEpochHist dep lookahead c knobs w la n := by
            have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
                ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
                = some (.arrival idx) := he
            have hget' : ((unifiedTightSolution dep lookahead c knobs).states w la n).inFlight[idx]? = some m0 := hget
            simp only [tightEpochHist, he', hget', hmsg]; split_ifs <;> rfl
          have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
              = if h' = h then
                  (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                    ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
                else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
            unfold tightHostStateAt; rw [hstep]
            exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
          have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
          have hheld : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_held_eq]
            dsimp only [CodedState.observe, obs, Observation.frames]
            have hbr : st.brought m0 = ∅ := by unfold CodedState.brought; rw [hm0_raw]
            rw [hbr]; by_cases hEq : h' = h <;> simp [hEq, st0]
          have hsym : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_symbols_eq]
            dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
            rcases hc : m0.contents with ⟨mc1, mc2⟩
            have hc2 : mc2 = .raw ∅ := by have := hm0_raw; rw [hc] at this; exact this
            subst hc2; dsimp only
            by_cases hEq : h' = h <;> simp [hEq, st0]
          have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
            unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
            have h1' : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1']; rfl
          have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun m hm => by
            rw [hstep] at hm
            rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs
                st0 rfl hm with hold | ⟨_, _, _, hsm, _⟩
            · exact List.mem_of_mem_eraseIdx hold
            · rw [hsends_nil] at hsm; cases hsm
          have hpres : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
                = (tightHostStateAt dep lookahead c knobs w la h' n).prevLevels
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
                  = (tightHostStateAt dep lookahead c knobs w la h' n).levels
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
                  = (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).cache
                  = (tightHostStateAt dep lookahead c knobs w la h' n).cache
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
                  = (tightHostStateAt dep lookahead c knobs w la h' n).capRef
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).epochCap
                  = (tightHostStateAt dep lookahead c knobs w la h' n).epochCap := fun h' => by
            rw [hv h']
            by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          dsimp only [w, σ, st] at hhist hhc hpres
          exact
            { hist_empty_iff := by rw [hhist, (hpres dep.sender).2.1]; exact ih.hist_empty_iff
              hist_head_zero := by rw [hhist]; exact ih.hist_head_zero
              hist_spaced := by simp only [hhist]; exact ih.hist_spaced
              hist_sw_le := by rw [hhist, hhc]; exact ih.hist_sw_le
              hist_good := by rw [hhist]; exact ih.hist_good
              sender_at_tip := by
                simp only [hhist, (hpres dep.sender).1, (hpres dep.sender).2.1, (hpres dep.sender).2.2.1]
                exact ih.sender_at_tip
              edges_nonempty_levels := by
                simp only [(hpres dep.sender).2.1, (hpres dep.sender).2.2.2.1]; exact ih.edges_nonempty_levels
              host_triple := fun h' => by
                simp only [hhist, (hpres h').1, (hpres h').2.1, (hpres h').2.2.1]; exact ih.host_triple h'
              remote_ready_nonempty := fun h' info hne => by
                simp only [(hpres h').2.1, (hpres h').2.2.2.2.1]; exact ih.remote_ready_nonempty h' info hne
              inFlight_inv := fun m hm => by simp only [hhist, hhc]; exact ih.inFlight_inv m (hinf m hm)
              symbols_inv := fun h' g i hi q hq => by
                rw [hsym] at hi; simp only [hhist, hhc, (hpres h').2.2.1]; exact ih.symbols_inv h' g i hi q hq
              held_inv := fun h' q hq => by
                rw [hheld] at hq; simp only [hhist, hhc, (hpres h').2.2.1]; exact ih.held_inv h' q hq
              cache_capRead := by simp only [hhc, (hpres dep.sender).2.2.2.2.2.1]; exact ih.cache_capRead
              capRef_exact := fun h' => by simp only [hhc, (hpres h').2.2.2.2.2.2.1]; exact ih.capRef_exact h'
              sender_ready_or_timer := fun he_lv => by
                rw [(hpres dep.sender).2.1] at he_lv
                obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer he_lv
                refine ⟨by rw [(hpres dep.sender).2.2.2.2.2.2.2]; exact hep0, fun htk' => ?_⟩
                by_cases htk : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = true
                · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
                  refine ⟨u, ?_, hu_h, hu_t⟩
                  rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_timers_eq]
                  exact List.mem_append_left _ hu_mem
                · have htk_f : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = false :=
                    Bool.eq_false_iff.mpr htk
                  have hEq : dep.sender = h := by
                    by_contra hne; rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
                  have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
                  have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by simp [State.key, hget, t_ev]
                  have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
                    have h1 : t_ev ≤ w.source.handed st.handedNext :=
                      hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
                    rw [hhc0] at h1; exact h1.trans (w.source.handed_mono (Nat.zero_le _))
                  obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
                    t_ev obs st0 rfl (Or.inr htk_f) htev_le
                  exact ⟨u, by rw [hstep, ← hEq]; exact hu_m, hu_h, hu_t⟩ }
      | sync info =>
          set h := m0.destination; set t_ev := m0.arrival
          set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
            .received m0.origin m0.contents (st.brought m0) ((w.clock h).read m0.reached)
          set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
          have hm0_inv := ih.inFlight_inv m0 (List.mem_of_getElem? hget)
          have hinfo_vt := (hm0_inv.1 info hmsg).1
          have hinfo_rdy := (hm0_inv.1 info hmsg).2
          have hm0_raw : m0.contents.2 = .raw ∅ := by
            cases hc2 : m0.contents.2 with
            | raw F => rw [hm0_inv.2.2.2.1 F hc2]
            | fec g i => obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := hm0_inv.2.2.2.2 g i hc2; rw [hmsg] at ha; cases ha
          have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
            change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
          have hhist : tightEpochHist dep lookahead c knobs w la (n + 1)
              = tightEpochHist dep lookahead c knobs w la n := by
            have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
                ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
                = some (.arrival idx) := he
            have hget' : ((unifiedTightSolution dep lookahead c knobs).states w la n).inFlight[idx]? = some m0 := hget
            simp only [tightEpochHist, he', hget', hmsg]; split_ifs <;> rfl
          have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
              = if h' = h then
                  (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                    ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
                else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
            unfold tightHostStateAt; rw [hstep]
            exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
          have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
          have hheld : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_held_eq]
            dsimp only [CodedState.observe, obs, Observation.frames]
            have hbr : st.brought m0 = ∅ := by unfold CodedState.brought; rw [hm0_raw]
            rw [hbr]; by_cases hEq : h' = h <;> simp [hEq, st0]
          have hsym : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_symbols_eq]
            dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
            rcases hc : m0.contents with ⟨mc1, mc2⟩
            have hc2 : mc2 = .raw ∅ := by have := hm0_raw; rw [hc] at this; exact this
            subst hc2; dsimp only
            by_cases hEq : h' = h <;> simp [hEq, st0]
          have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
            unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
            have h1' : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1']; rfl
          have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun m hm => by
            rw [hstep] at hm
            rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs
                st0 rfl hm with hold | ⟨_, _, _, hsm, _⟩
            · exact List.mem_of_mem_eraseIdx hold
            · rw [hsends_nil] at hsm; cases hsm
          have hsender_pres :
              (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
                = (tightHostStateAt dep lookahead c knobs w la dep.sender n).prevLevels
              ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
                  = (tightHostStateAt dep lookahead c knobs w la dep.sender n).levels
              ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame
                  = (tightHostStateAt dep lookahead c knobs w la dep.sender n).switchFrame
              ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la dep.sender n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).cache
                  = (tightHostStateAt dep lookahead c knobs w la dep.sender n).cache
              ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).epochCap
                  = (tightHostStateAt dep lookahead c knobs w la dep.sender n).epochCap := by
            rw [hv dep.sender]
            by_cases hEq : dep.sender = h
            · rw [ite_eq_left hEq, ← hEq]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              have hcfg_s : dep.sender = cfg.sender := rfl
              rw [ite_eq_left hcfg_s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hcr_pres : ∀ h', (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
              = (tightHostStateAt dep lookahead c knobs w la h' n).capRef := fun h' => by
            rw [hv h']
            by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> rfl
            · rw [ite_eq_right hEq]
          have hvt_sw : ∀ h',
              ValidLevelTriple (tightEpochHist dep lookahead c knobs w la n) knobs.maxLat
                (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
                (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
                (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
              ∧ (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
                  ≤ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame := fun h' => by
            rw [hv h']
            by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              by_cases hs : h = cfg.sender
              · rw [ite_eq_left hs]; exact ⟨ih.host_triple h, le_rfl⟩
              · rw [ite_eq_right hs]
                have happ := (ih.host_triple h).applySync_pres hinfo_vt
                  (kn := tp.knobs) (now := (w.clock h).read t_ev)
                exact ⟨happ.1, happ.2.1⟩
            · rw [ite_eq_right hEq]; exact ⟨ih.host_triple h', le_rfl⟩
          dsimp only [w, σ, st] at hhist hhc hsender_pres hcr_pres
          exact
            { hist_empty_iff := by rw [hhist, hsender_pres.2.1]; exact ih.hist_empty_iff
              hist_head_zero := by rw [hhist]; exact ih.hist_head_zero
              hist_spaced := by simp only [hhist]; exact ih.hist_spaced
              hist_sw_le := by rw [hhist, hhc]; exact ih.hist_sw_le
              hist_good := by rw [hhist]; exact ih.hist_good
              sender_at_tip := by
                simp only [hhist, hsender_pres.1, hsender_pres.2.1, hsender_pres.2.2.1]
                exact ih.sender_at_tip
              edges_nonempty_levels := by
                simp only [hsender_pres.2.1, hsender_pres.2.2.2.1]; exact ih.edges_nonempty_levels
              host_triple := fun h' => by rw [hhist]; exact (hvt_sw h').1
              remote_ready_nonempty := fun h' info' hne hsy hr => by
                rw [hv h'] at hsy ⊢
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy ⊢
                  unfold stepHost at hsy ⊢; dsimp only [obs, toAlgObs] at hsy ⊢
                  rw [hmsg] at hsy ⊢; unfold stepReceived at hsy ⊢; dsimp only at hsy ⊢
                  have hne_cfg : h ≠ cfg.sender := hne
                  rw [ite_eq_right hne_cfg] at hsy ⊢
                  exact applySync_ready_levels_nonempty
                    (fun s hs hr' => ih.remote_ready_nonempty h s hne hs hr')
                    (hinfo_rdy hne) hsy hr
                · rw [ite_eq_right hEq] at hsy ⊢
                  exact ih.remote_ready_nonempty h' info' hne hsy hr
              inFlight_inv := fun m hm => by simp only [hhist, hhc]; exact ih.inFlight_inv m (hinf m hm)
              symbols_inv := fun h' g i hi q hq => by
                rw [hsym] at hi; rw [hhist, hhc]
                obtain ⟨h1', h2'⟩ := ih.symbols_inv h' g i hi q hq
                exact ⟨h1', fun e he hle => (h2' e he hle).trans (hvt_sw h').2⟩
              held_inv := fun h' q hq => by
                rw [hheld] at hq; rw [hhist, hhc]
                obtain ⟨h1', h2'⟩ := ih.held_inv h' q hq
                exact ⟨h1', fun e he hle => (h2' e he hle).trans (hvt_sw h').2⟩
              cache_capRead := by simp only [hhc, hsender_pres.2.2.2.2.1]; exact ih.cache_capRead
              capRef_exact := fun h' => by simp only [hhc, hcr_pres h']; exact ih.capRef_exact h'
              sender_ready_or_timer := fun he_lv => by
                rw [hsender_pres.2.1] at he_lv
                obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer he_lv
                refine ⟨hsender_pres.2.2.2.2.2.trans hep0, fun htk' => ?_⟩
                by_cases htk : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = true
                · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
                  refine ⟨u, ?_, hu_h, hu_t⟩
                  rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_timers_eq]
                  exact List.mem_append_left _ hu_mem
                · have htk_f : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = false :=
                    Bool.eq_false_iff.mpr htk
                  have hEq : dep.sender = h := by
                    by_contra hne; rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
                  have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
                  have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by simp [State.key, hget, t_ev]
                  have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
                    have h1 : t_ev ≤ w.source.handed st.handedNext :=
                      hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
                    rw [hhc0] at h1; exact h1.trans (w.source.handed_mono (Nat.zero_le _))
                  obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
                    t_ev obs st0 rfl (Or.inr htk_f) htev_le
                  exact ⟨u, by rw [hstep, ← hEq]; exact hu_m, hu_h, hu_t⟩ }
      | feedback fbEp miss stats =>
          set h := m0.destination; set t_ev := m0.arrival
          set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
            .received m0.origin m0.contents (st.brought m0) ((w.clock h).read m0.reached)
          set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
          have hm0_inv := ih.inFlight_inv m0 (List.mem_of_getElem? hget)
          have hm0_orig_ne : m0.origin ≠ dep.sender := hm0_inv.2.2.1 fbEp miss stats hmsg
          have hm0_raw : m0.contents.2 = .raw ∅ := by
            cases hc2 : m0.contents.2 with
            | raw F => rw [hm0_inv.2.2.2.1 F hc2]
            | fec g i => obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := hm0_inv.2.2.2.2 g i hc2; rw [hmsg] at ha; cases ha
          have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
            change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
          have hhist : tightEpochHist dep lookahead c knobs w la (n + 1)
              = tightEpochHist dep lookahead c knobs w la n := by
            have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
                ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
                = some (.arrival idx) := he
            have hget' : ((unifiedTightSolution dep lookahead c knobs).states w la n).inFlight[idx]? = some m0 := hget
            simp only [tightEpochHist, he', hget', hmsg]; split_ifs <;> rfl
          have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
              = if h' = h then
                  (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                    ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
                else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
            unfold tightHostStateAt; rw [hstep]
            exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
          have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
          have hheld : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_held_eq]
            dsimp only [CodedState.observe, obs, Observation.frames]
            have hbr : st.brought m0 = ∅ := by unfold CodedState.brought; rw [hm0_raw]
            rw [hbr]; by_cases hEq : h' = h <;> simp [hEq, st0]
          have hsym : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
            rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_symbols_eq]
            dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
            rcases hc : m0.contents with ⟨mc1, mc2⟩
            have hc2 : mc2 = .raw ∅ := by have := hm0_raw; rw [hc] at this; exact this
            subst hc2; dsimp only
            by_cases hEq : h' = h <;> simp [hEq, st0]
          have hpres : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
                = (tightHostStateAt dep lookahead c knobs w la h' n).prevLevels
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
                  = (tightHostStateAt dep lookahead c knobs w la h' n).levels
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
                  = (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).cache
                  = (tightHostStateAt dep lookahead c knobs w la h' n).cache
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
                  = (tightHostStateAt dep lookahead c knobs w la h' n).capRef
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).epochCap
                  = (tightHostStateAt dep lookahead c knobs w la h' n).epochCap := fun h' => by
            rw [hv h']
            by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs
              · unfold receiveFeedback; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hsends_retx : ∀ dst msg sym?,
              (dst, msg, sym?) ∈ (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
              h = dep.sender ∧ dst = m0.origin ∧
              ∃ entry ∈ (tightHostStateAt dep lookahead c knobs w la dep.sender n).cache,
                msg = .audio entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 false
                  (syncInfoFor tp (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                    m0.origin ((w.clock dep.sender).read t_ev)) := by
            intro dst msg sym? hsm
            have hcand := gateOutbound_mem' hsm
            dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
            unfold stepReceived at hcand; dsimp only at hcand
            by_cases hs : h = cfg.sender
            · rw [ite_eq_left hs] at hcand
              rw [ite_eq_left hs, List.map_nil, List.append_nil, List.mem_map] at hcand
              obtain ⟨⟨d', m', s1', s2'⟩, hdm, heq⟩ := hcand
              injection heq with hd' hrest; injection hrest with hm' _
              subst hd'; subst hm'
              have hs' : h = dep.sender := hs
              set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
              have hrf_mem : ∀ (st0' : AlgState H R ℝ) (now0 : ℝ)
                  (x : H × AlgMsg H R ℝ × ℕ × ℕ),
                  x ∈ (receiveFeedback cfg tp m0.origin st0' now0 fbEp miss stats).2 →
                  x.1 = m0.origin ∧ ∃ entry ∈ st0'.cache,
                    x.2.1 = .audio entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 false
                      (syncInfoFor tp st0' m0.origin now0) := by
                intro st0' now0 x hx
                unfold receiveFeedback at hx; dsimp only at hx
                by_cases hpc : ((assocGet st0'.log (.audioRetx, m0.origin) []).all
                    fun y => AlgScalar.le tp.knobs.retxPace (sSub now0 y.1)) = true
                · rw [ite_eq_left hpc] at hx
                  set st1 : AlgState H R ℝ :=
                    { st0' with
                      curRoundStats := if (fbEp == st0'.epochId) = true then
                          stats.foldl (fun acc y =>
                            if (assocGet acc y.1 (AlgSpeakerStats.empty tp.knobs.latGrid)).total ≤ y.2.total then
                              assocSet acc y.1 y.2 else acc) st0'.curRoundStats
                        else st0'.curRoundStats
                      dstNacks := if (sortDedupNat miss).isEmpty = true then st0'.dstNacks
                        else assocSet st0'.dstNacks m0.origin
                          (assocGet st0'.dstNacks m0.origin 0 + (sortDedupNat miss).length)
                      fecPar := if (sortDedupNat miss).isEmpty = true then st0'.fecPar
                        else assocSet st0'.fecPar m0.origin
                          (max (assocGet st0'.fecPar m0.origin 0)
                            (min tp.fecParities
                              (if max 1 tp.knobs.fecHighNacks
                                  ≤ assocGet st0'.dstNacks m0.origin 0 + (sortDedupNat miss).length then 2 else 1))) }
                  have hinfo_eq : syncInfoFor tp st1 m0.origin now0 = syncInfoFor tp st0' m0.origin now0 := by
                    unfold syncInfoFor; rfl
                  have hacc0 : ∀ y ∈ (([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)),
                      assocGet st0'.lastRetx m0.origin []).1,
                      y.1 = m0.origin ∧ ∃ entry ∈ st0'.cache,
                        y.2.1 = .audio entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 false
                          (syncInfoFor tp st0' m0.origin now0) := fun _ h0 => by cases h0
                  revert hx hinfo_eq
                  generalize syncInfoFor tp st1 m0.origin now0 = info
                  intro hx hinfo_eq
                  revert hx hacc0
                  generalize sortDedupNat miss = qs
                  generalize (([], assocGet st0'.lastRetx m0.origin []) :
                    List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) = acc
                  induction qs generalizing acc with
                  | nil => intro hacc hx; exact hacc x hx
                  | cons q qt ihq =>
                      intro hacc hx
                      refine ihq _ (fun y hy => ?_) hx
                      dsimp only at hy
                      split_ifs at hy
                      · cases hfd : st0'.cache.find? _ with
                        | none => rw [hfd] at hy; exact hacc y hy
                        | some entry =>
                            rw [hfd] at hy; dsimp only at hy
                            rw [List.mem_append, List.mem_singleton] at hy
                            rcases hy with hold | rfl
                            · exact hacc y hold
                            · exact ⟨rfl, entry, List.mem_of_find?_eq_some hfd, by rw [hinfo_eq]⟩
                      · exact hacc y hy
                · rw [ite_eq_right hpc] at hx; dsimp only at hx; cases hx
              have hstS_eq : tightHostStateAt dep lookahead c knobs w la h n = stS := by rw [hs']
              have hclk_eq : (w.clock h).read t_ev = (w.clock dep.sender).read t_ev := by rw [hs']
              rw [hstS_eq, hclk_eq] at hdm
              obtain ⟨h1', entry, hent, hm_eq⟩ := hrf_mem _ _ (d', m', s1', s2') hdm
              refine ⟨hs', h1', entry, hent, hm_eq.trans ?_⟩
              unfold syncInfoFor; rfl
            · rw [ite_eq_right hs, ite_eq_right hs] at hcand; cases hcand
          dsimp only [w, σ, st] at hhist hhc hpres
          refine
            { hist_empty_iff := by rw [hhist, (hpres dep.sender).2.1]; exact ih.hist_empty_iff
              hist_head_zero := by rw [hhist]; exact ih.hist_head_zero
              hist_spaced := by simp only [hhist]; exact ih.hist_spaced
              hist_sw_le := by rw [hhist, hhc]; exact ih.hist_sw_le
              hist_good := by rw [hhist]; exact ih.hist_good
              sender_at_tip := by
                simp only [hhist, (hpres dep.sender).1, (hpres dep.sender).2.1, (hpres dep.sender).2.2.1]
                exact ih.sender_at_tip
              edges_nonempty_levels := by
                simp only [(hpres dep.sender).2.1, (hpres dep.sender).2.2.2.1]; exact ih.edges_nonempty_levels
              host_triple := fun h' => by
                simp only [hhist, (hpres h').1, (hpres h').2.1, (hpres h').2.2.1]; exact ih.host_triple h'
              remote_ready_nonempty := fun h' info hne => by
                simp only [(hpres h').2.1, (hpres h').2.2.2.2.1]; exact ih.remote_ready_nonempty h' info hne
              inFlight_inv := fun m hm => by
                rw [hhist, hhc]; rw [hstep] at hm
                rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs
                    st0 rfl hm with hold | ⟨dst, msg, sym?, hsm, ho, hd, hm1, hm2⟩
                · exact ih.inFlight_inv m (List.mem_of_mem_eraseIdx hold)
                · obtain ⟨hs, rfl, entry, hent, hmsg_eq⟩ := hsends_retx dst msg sym? hsm
                  set info := syncInfoFor tp
                    (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                    m0.origin ((w.clock dep.sender).read t_ev)
                  have hinfo_vt := syncInfoFor_validLevelTriple dep lookahead c knobs hR
                    (ih.host_triple dep.sender) ih.edges_nonempty_levels m0.origin
                    ((w.clock dep.sender).read t_ev)
                  obtain ⟨he1, he2, he3⟩ := ih.cache_capRead entry hent
                  have hmsg' : m.contents.1 = .audio entry.1 entry.2.1 entry.2.2.1 entry.2.2.2
                      false info := hm1.trans hmsg_eq
                  refine ⟨fun _ hi => (by rw [hmsg'] at hi; cases hi),
                    fun seq first capR tgt fr info' ha => ?_,
                    fun _ _ _ hfb => (by rw [hmsg'] at hfb; cases hfb),
                    fun F hF => ?_, fun g i hgi => ?_⟩
                  · rw [hmsg'] at ha
                    injection ha with h1' h2' h3' _ _ h6'
                    subst h1'; subst h2'; subst h3'; subst h6'
                    exact ⟨hinfo_vt.1, fun _ => hinfo_vt.2, fun _ => ⟨he1, he2, he3⟩⟩
                  · rw [hm2] at hF
                    cases sym? with
                    | none => simp [codedSendOf, CodedSend.authorize] at hF; exact hF.symm
                    | some gi =>
                        simp only [codedSendOf, CodedSend.authorize] at hF
                        by_cases hsub : (fecGroup (DerivedParams.fecKPos tp) cfg.capBlock gi.1).needs gi.2
                            ⊆ st0.held h ∪ obs.frames
                        · rw [ite_eq_left hsub] at hF; cases hF
                        · rw [ite_eq_right hsub] at hF; injection hF with heq; exact heq.symm
                  · have hsub : g.needs i ⊆ st0.held h ∪ obs.frames := by
                      have h1' : m.contents.2.needs = g.needs i := by rw [hgi]; rfl
                      rw [← h1', hm2]; exact CodedSend.needs_authorize _ _
                    have hbr : obs.frames = ∅ := by
                      dsimp only [obs, Observation.frames]; unfold CodedState.brought; rw [hm0_raw]
                    rw [hbr, Finset.union_empty] at hsub
                    refine ⟨ho.trans hs, hd ▸ hm0_orig_ne,
                      entry.1, entry.2.1, entry.2.2.1, entry.2.2.2, false, info, hmsg',
                      fun q hq => ?_⟩
                    have hq_mem : q ∈ st.held dep.sender := hs ▸ hsub hq
                    refine ⟨(ih.held_inv dep.sender q hq_mem).1, fun e he _ => ?_⟩
                    rw [syncInfoFor_switchFrame]
                    exact sender_switchFrame_ge_hist dep lookahead c knobs p la ih e he
              symbols_inv := fun h' g i hi q hq => by
                rw [hsym] at hi; simp only [hhist, hhc, (hpres h').2.2.1]; exact ih.symbols_inv h' g i hi q hq
              held_inv := fun h' q hq => by
                rw [hheld] at hq; simp only [hhist, hhc, (hpres h').2.2.1]; exact ih.held_inv h' q hq
              cache_capRead := by simp only [hhc, (hpres dep.sender).2.2.2.2.2.1]; exact ih.cache_capRead
              capRef_exact := fun h' => by simp only [hhc, (hpres h').2.2.2.2.2.2.1]; exact ih.capRef_exact h'
              sender_ready_or_timer := fun he_lv => by
                rw [(hpres dep.sender).2.1] at he_lv
                obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer he_lv
                refine ⟨by rw [(hpres dep.sender).2.2.2.2.2.2.2]; exact hep0, fun htk' => ?_⟩
                by_cases htk : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = true
                · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
                  refine ⟨u, ?_, hu_h, hu_t⟩
                  rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_timers_eq]
                  exact List.mem_append_left _ hu_mem
                · have htk_f : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = false :=
                    Bool.eq_false_iff.mpr htk
                  have hEq : dep.sender = h := by
                    by_contra hne; rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
                  have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
                  have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by simp [State.key, hget, t_ev]
                  have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
                    have h1 : t_ev ≤ w.source.handed st.handedNext :=
                      hkey_eq ▸ earliest_time_le_handed dep lookahead c knobs w la n he
                    rw [hhc0] at h1; exact h1.trans (w.source.handed_mono (Nat.zero_le _))
                  obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
                    t_ev obs st0 rfl (Or.inr htk_f) htev_le
                  exact ⟨u, by rw [hstep, ← hEq]; exact hu_m, hu_h, hu_t⟩ }

/-- **Main deterministic coordinated-epoch invariant (`tightEpochInv_run`):**
holds at EVERY run step `n` and EVERY outcome `p : UnifiedSpace H R` whenever `0 < R` and
`TightKnobsValid knobs`! -/
theorem tightEpochInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) :
    ∀ n : ℕ, TightEpochInv dep lookahead c knobs p la n := by
  intro n
  induction n with
  | zero =>
      have hst0 : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h 0
          = AlgState.init knobs.latGrid := fun h => by
        simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]; rfl
      exact
        { hist_empty_iff := by rw [hst0]; simp [tightEpochHist, AlgState.init]
          hist_head_zero := fun hne => absurd rfl hne
          hist_spaced := fun i hi => by simp [tightEpochHist] at hi
          hist_sw_le := fun _ he => by cases he
          hist_good := fun _ he => by cases he
          sender_at_tip := by rw [hst0]; simp [tightEpochHist, AlgState.init]
          edges_nonempty_levels := fun hne => by rw [hst0] at hne; exact absurd rfl hne
          host_triple := fun h => by rw [hst0]; exact Or.inl ⟨rfl, rfl⟩
          remote_ready_nonempty := fun h _ _ hs => by rw [hst0] at hs; cases hs
          inFlight_inv := fun _ hm => by cases hm
          symbols_inv := fun _ _ _ hi => by cases hi
          held_inv := fun _ _ hq => by cases hq
          cache_capRead := fun _ he => by rw [hst0] at he; cases he
          capRef_exact := fun h _ _ _ hcr => by rw [hst0] at hcr; cases hcr
          sender_ready_or_timer := fun _ => by rw [hst0]; exact ⟨rfl, fun h => by cases h⟩ }
  | succ n ih =>
      set σ := unifiedTightSolution dep lookahead c knobs
      set w := unifiedWorld dep p
      cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
      | none =>
          refine tightEpochInv_of_eq dep lookahead c knobs p la ?_ ?_ ih
          · change (σ.states w la n).step σ w la = _; unfold CodedState.step; rw [he]
          · have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
                (unifiedWorld dep p))
                ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
                = none := he
            simp only [tightEpochHist, he']
      | some ev =>
          cases ev with
          | handed b => exact tightEpochInv_step_handed dep lookahead c hk p la hR n b ih he
          | asked r b => exact tightEpochInv_step_asked dep lookahead c hk p la n r b ih he
          | timer idx => exact tightEpochInv_step_timer dep lookahead c hk p la hR n idx ih he
          | arrival idx => exact tightEpochInv_step_arrival dep lookahead c hk p la hR n idx ih he

end TightEpochCompletion

/-! ## Section 3: Step-Independent Canonical Epoch & Zero-Desync `playTime` Decomposition -/

section CanonicalLevelAndPlayTimeDecomp

open scoped Classical
variable [DecidableEq H]

/-- Step-independent canonical epoch active for frame `n` on world `w`: evaluated at the first
step `m` where `tightEpochHist m ≠ []` and `n < handedNext m * capBlock` (and proved below to be
independent of `m` for ALL steps satisfying those two conditions!). -/
def canonicalEpochAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (w : World H R) (la : ℕ+) (n : ℕ) : Option (TightEpoch R) :=
  if h : ∃ m, tightEpochHist dep lookahead c knobs w la m ≠ []
      ∧ n < ((unifiedTightSolution dep lookahead c knobs).states w la m).handedNext
          * (AlgConfig.ofDeployment dep).capBlock then
    epochListLookupOpt (tightEpochHist dep lookahead c knobs w la (Nat.find h)) n
  else none

/-- One-step monotonicity of `handedNext` and `tightEpochHist`: `handedNext n ≤ handedNext (n+1)`,
and `tightEpochHist (n+1)` is either `tightEpochHist n` or `tightEpochHist n ++ [eNew]` with
`eNew.sw = handedNext n * capBlock` whenever `tightEpochHist n ≠ []`. -/
private theorem tightEpochHist_step_cases (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) (n : ℕ) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    (σ.states w la n).handedNext ≤ (σ.states w la (n + 1)).handedNext
    ∧ (tightEpochHist dep lookahead c knobs w la (n + 1) = tightEpochHist dep lookahead c knobs w la n
        ∨ ∃ eNew, tightEpochHist dep lookahead c knobs w la (n + 1)
              = tightEpochHist dep lookahead c knobs w la n ++ [eNew]
            ∧ (tightEpochHist dep lookahead c knobs w la n ≠ [] →
                eNew.sw = (σ.states w la n).handedNext * cfg.capBlock)) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
  set hist := tightEpochHist dep lookahead c knobs w la n
  have hinv := tightEpochInv_run dep lookahead c hk p la hR n
  have hcap_eq : stS.capCount = st.handedNext :=
    (tightDevRings_exact_run dep lookahead c knobs p la n).1
  have hne_imp : hist ≠ [] → stS.levels.isEmpty = false := fun hne =>
    Bool.eq_false_iff.mpr fun h => hne (hinv.hist_empty_iff.mpr h)
  have hstep_hist : ∀ edges tgt rounds,
      stepEpochHist cfg tp stS edges tgt rounds hist = hist
      ∨ ∃ eNew, stepEpochHist cfg tp stS edges tgt rounds hist = hist ++ [eNew]
          ∧ (hist ≠ [] → eNew.sw = st.handedNext * cfg.capBlock) := by
    intro edges tgt rounds
    unfold stepEpochHist; dsimp only
    by_cases h1 : stS.levels.isEmpty = true
    · simp only [h1, ↓reduceIte]
      exact Or.inr ⟨_, rfl, fun hne => by have := hne_imp hne; rw [h1] at this; cases this⟩
    · have h1f : stS.levels.isEmpty = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact Or.inr ⟨_, rfl, fun _ => by dsimp only [stS, st] at hcap_eq ⊢; rw [hcap_eq]⟩
      · exact Or.inl rfl
  have hhc_le : st.handedNext ≤ (σ.states w la (n + 1)).handedNext := by
    change st.handedNext ≤ (st.step σ w la).handedNext
    unfold CodedState.step
    cases he : earliest (st.toState.key w) st.toState.due with
    | none => exact le_rfl
    | some ev =>
        cases ev with
        | handed b =>
            have hbn : st.handedNext = b := by
              have hmem := (earliest_spec _ _ _ he).1
              simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
              rcases hmem with ((h1 | ⟨_, _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
              · cases h1; rfl
              · cases h2
              · cases h3
              · cases h4
            dsimp only; rw [hbn]; exact Nat.le_succ b
        | asked r b =>
            dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; exact le_rfl
        | arrival idx =>
            dsimp only
            cases hget : st.inFlight[idx]? with
            | none => exact le_rfl
            | some m => dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; exact le_rfl
        | timer idx =>
            dsimp only
            cases hget : st.timers[idx]? with
            | none => exact le_rfl
            | some u => dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; exact le_rfl
  refine ⟨hhc_le, ?_⟩
  dsimp only [w, σ, st] at hstep_hist ⊢
  cases he : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
      (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due with
  | none =>
      simp only [tightEpochHist, he]; exact Or.inl trivial
  | some ev =>
      cases ev with
      | handed b =>
          simp only [tightEpochHist, he]
          split_ifs
          · exact hstep_hist _ _ _
          · exact Or.inl rfl
      | asked _ _ =>
          simp only [tightEpochHist, he]; exact Or.inl trivial
      | timer idx =>
          cases hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).timers[idx]? with
          | none => simp only [tightEpochHist, he, hget]; exact Or.inl trivial
          | some tm =>
              simp only [tightEpochHist, he, hget]
              split_ifs
              · exact hstep_hist _ _ _
              · exact Or.inl rfl
              · exact Or.inl rfl
      | arrival idx =>
          cases hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight[idx]? with
          | none => simp only [tightEpochHist, he, hget]; exact Or.inl trivial
          | some m0 =>
              cases hmsg : m0.contents.1 with
              | pong t1 t2 t3 =>
                  simp only [tightEpochHist, he, hget, hmsg]
                  split_ifs
                  · cases (updatePeerSync (tightParamsOfDeployment dep lookahead c knobs).knobs
                        (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap
                        (((unifiedWorld dep p).clock dep.sender).read m0.arrival) t1 t2 t3
                        (((unifiedWorld dep p).clock dep.sender).read m0.reached)
                        (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).peerSync
                          m0.origin PeerSyncState.empty)).2 with
                    | none => exact Or.inl rfl
                    | some e => exact hstep_hist _ _ _
                  · cases (updatePeerSync (tightParamsOfDeployment dep lookahead c knobs).knobs
                        (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap
                        (((unifiedWorld dep p).clock dep.sender).read m0.arrival) t1 t2 t3
                        (((unifiedWorld dep p).clock dep.sender).read m0.reached)
                        (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).peerSync
                          m0.origin PeerSyncState.empty)).2 <;> exact Or.inl rfl
                  · exact Or.inl rfl
              | ping _ => simp only [tightEpochHist, he, hget, hmsg]; split_ifs <;> exact Or.inl rfl
              | sync _ => simp only [tightEpochHist, he, hget, hmsg]; split_ifs <;> exact Or.inl rfl
              | audio _ _ _ _ _ _ => simp only [tightEpochHist, he, hget, hmsg]; split_ifs <;> exact Or.inl rfl
              | feedback _ _ _ => simp only [tightEpochHist, he, hget, hmsg]; split_ifs <;> exact Or.inl rfl

/-- Once `tightEpochHist m₁ ≠ []` and `n < handedNext m₁ * capBlock`, the lookup at frame `n` is
invariant for ALL later steps `m₂ ≥ m₁`! -/
theorem tightEpochHist_lookup_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) {m₁ m₂ n : ℕ} (hle : m₁ ≤ m₂)
    (hne : tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m₁ ≠ [])
    (hlt : n < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la m₁).handedNext
      * (AlgConfig.ofDeployment dep).capBlock) :
    tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m₂ ≠ []
    ∧ n < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la m₂).handedNext
        * (AlgConfig.ofDeployment dep).capBlock
    ∧ epochListLookupOpt (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m₂) n
        = epochListLookupOpt (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m₁) n := by
  induction m₂, hle using Nat.le_induction with
  | base => exact ⟨hne, hlt, rfl⟩
  | succ m hm ih =>
      obtain ⟨ih_ne, ih_lt, ih_eq⟩ := ih
      obtain ⟨hhc, hstep⟩ := tightEpochHist_step_cases dep lookahead c hk p la hR m
      have hlt' : n < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la (m + 1)).handedNext
          * (AlgConfig.ofDeployment dep).capBlock :=
        lt_of_lt_of_le ih_lt (Nat.mul_le_mul_right _ hhc)
      rcases hstep with hsame | ⟨eNew, happ, hsw⟩
      · exact ⟨by rw [hsame]; exact ih_ne, hlt', by rw [hsame]; exact ih_eq⟩
      · refine ⟨by rw [happ]; simp, hlt', ?_⟩
        rw [happ, epochListLookupOpt_append_of_lt (by rw [hsw ih_ne]; exact ih_lt)]
        exact ih_eq

/-- **Step-independence of `canonicalEpochAt`:** for ANY step `m` with `tightEpochHist m ≠ []` and
`n < handedNext m * capBlock`, `canonicalEpochAt ... n = epochListLookupOpt (tightEpochHist m) n`! -/
theorem canonicalEpochAt_eq_of_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) {m n : ℕ}
    (hne : tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m ≠ [])
    (hlt : n < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la m).handedNext
      * (AlgConfig.ofDeployment dep).capBlock) :
    canonicalEpochAt dep lookahead c knobs (unifiedWorld dep p) la n
      = epochListLookupOpt (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m) n := by
  unfold canonicalEpochAt
  have hex : ∃ m', tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la m' ≠ []
      ∧ n < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la m').handedNext
          * (AlgConfig.ofDeployment dep).capBlock := ⟨m, hne, hlt⟩
  rw [dite_eq_left hex]
  set m₀ := Nat.find hex
  have hm₀_le : m₀ ≤ m := Nat.find_min' hex ⟨hne, hlt⟩
  have hm₀_spec := Nat.find_spec hex
  exact (tightEpochHist_lookup_mono dep lookahead c hk p la hR hm₀_le hm₀_spec.1 hm₀_spec.2).2.2.symm

/-- Every remote speaker's host has non-empty `levels` whenever `unifiedTightSolution` plays a
sample (zero startup transient for remote speakers!). -/
theorem unifiedTightSolution_remote_levels_nonempty_of_plays (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (hR : 0 < R) (r : Fin R) (hrem : dep.host r ≠ dep.sender)
    {b m : ℕ}
    (hfresh : syncIsFresh (AlgConfig.ofDeployment dep) knobs (dep.host r)
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead (dep.host r) m)
      (((unifiedWorld dep p).clock (dep.host r)).read (((unifiedWorld dep p).speaker r).asked b))
      = true) :
    (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead
      (dep.host r) m).levels.isEmpty = false := by
  unfold syncIsFresh at hfresh
  have hne_cfg : dep.host r ≠ (AlgConfig.ofDeployment dep).sender := hrem
  rw [ite_eq_right hne_cfg] at hfresh
  cases hsy : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead
      (dep.host r) m).sync with
  | none => rw [hsy] at hfresh; cases hfresh
  | some info =>
      rw [hsy] at hfresh
      simp only [Bool.and_eq_true] at hfresh
      exact (tightEpochInv_run dep lookahead c hk p lookahead hR m).remote_ready_nonempty
        (dep.host r) info hrem hsy hfresh.1.1

/-- Helper: if `st.handedNext > b` at step `m`, then `w.source.handed b ≤ σ.eventTime w la m`. -/
private theorem handed_le_eventTime_of_lt_handedNext (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) {m b : ℕ}
    (hlt : b < ((unifiedTightSolution dep lookahead c knobs).states w la m).handedNext) :
    w.source.handed b ≤ (unifiedTightSolution dep lookahead c knobs).eventTime w la m := by
  set σ := unifiedTightSolution dep lookahead c knobs
  have hex : ∃ m' < m, (σ.states w la m').handedNext = b ∧
      earliest ((σ.states w la m').toState.key w) (σ.states w la m').toState.due = some (.handed b) := by
    induction m with
    | zero => simp [CodedSolution.states, CodedState.start, State.start] at hlt
    | succ m ih =>
        set st := σ.states w la m
        cases he : earliest (st.toState.key w) st.toState.due with
        | none =>
            have hsame : (σ.states w la (m + 1)).handedNext = st.handedNext := by
              change (st.step σ w la).handedNext = _; unfold CodedState.step; rw [he]
            rw [hsame] at hlt
            obtain ⟨m', hm', h1, h2⟩ := ih hlt
            exact ⟨m', Nat.lt_succ_of_lt hm', h1, h2⟩
        | some ev =>
            cases ev with
            | handed b' =>
                have hbn : st.handedNext = b' := by
                  have hmem := (earliest_spec _ _ _ he).1
                  simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
                  rcases hmem with ((h1 | ⟨_, _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
                  · cases h1; rfl
                  · cases h2
                  · cases h3
                  · cases h4
                have hnext : (σ.states w la (m + 1)).handedNext = b' + 1 := by
                  change (st.step σ w la).handedNext = _; unfold CodedState.step; rw [he]
                rw [hnext] at hlt
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                · exact ⟨m, Nat.lt_succ_self m, hbn, he⟩
                · obtain ⟨m', hm', h1, h2⟩ := ih (hbn.symm ▸ hlt')
                  exact ⟨m', Nat.lt_succ_of_lt hm', h1, h2⟩
            | asked r' b' =>
                have hsame : (σ.states w la (m + 1)).handedNext = st.handedNext := by
                  change (st.step σ w la).handedNext = _; unfold CodedState.step; rw [he]
                  dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
                rw [hsame] at hlt
                obtain ⟨m', hm', h1, h2⟩ := ih hlt
                exact ⟨m', Nat.lt_succ_of_lt hm', h1, h2⟩
            | arrival idx =>
                have hsame : (σ.states w la (m + 1)).handedNext = st.handedNext := by
                  change (st.step σ w la).handedNext = _; unfold CodedState.step; rw [he]; dsimp only
                  cases hget : st.inFlight[idx]? with
                  | none => rfl
                  | some _ => dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
                rw [hsame] at hlt
                obtain ⟨m', hm', h1, h2⟩ := ih hlt
                exact ⟨m', Nat.lt_succ_of_lt hm', h1, h2⟩
            | timer idx =>
                have hsame : (σ.states w la (m + 1)).handedNext = st.handedNext := by
                  change (st.step σ w la).handedNext = _; unfold CodedState.step; rw [he]; dsimp only
                  cases hget : st.timers[idx]? with
                  | none => rfl
                  | some _ => dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
                rw [hsame] at hlt
                obtain ⟨m', hm', h1, h2⟩ := ih hlt
                exact ⟨m', Nat.lt_succ_of_lt hm', h1, h2⟩
  obtain ⟨m', hm', _, he'⟩ := hex
  have hev_eq : σ.eventTime w la m' = w.source.handed b := by
    unfold CodedSolution.eventTime; rw [he']; rfl
  rw [← hev_eq]
  exact CodedSolution.eventTime_mono σ w la hm'.le

/-- Every local speaker on `dep.sender` has non-empty `levels` at any played sample `x` whose
capture time exceeds `w.source.handed (tightInitRoundBlocks dep knobs) + exp κ * tp.tick`. -/
theorem unifiedTightSolution_local_levels_nonempty_of_plays (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (hR : 0 < R) (r : Fin R)
    {b m : ℕ} {x : ℝ}
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) lookahead m).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) lookahead m).toState.due
      = some (.asked r b))
    (hheld : ⌊x⌋₊ ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p)
      lookahead m).held (dep.host r))
    (hgt : (unifiedWorld dep p).source.handed (tightInitRoundBlocks dep knobs)
        + Real.exp maxClockLogRate * (tightParamsOfDeployment dep lookahead c knobs).tick
      < (unifiedWorld dep p).source.capture ⌊x⌋₊) :
    (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead
      dep.sender m).levels.isEmpty = false := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w lookahead m
  have hinv := tightEpochInv_run dep lookahead c hk p lookahead hR m
  have hfl_lt : ⌊x⌋₊ < st.handedNext * cfg.capBlock := (hinv.held_inv (dep.host r) ⌊x⌋₊ hheld).1
  have hcb_pos : 0 < cfg.capBlock := by rw [capBlock_eq dep]; exact dep.devBlockSize_pos none
  set bx := ⌊x⌋₊ / cfg.capBlock
  have hbx_lt : bx < st.handedNext := (Nat.div_lt_iff_lt_mul hcb_pos).mpr hfl_lt
  have hfl_le_last : ⌊x⌋₊ ≤ (bx + 1) * cfg.capBlock - 1 := by
    have hdiv : ⌊x⌋₊ < (bx + 1) * cfg.capBlock := by
      have := Nat.lt_div_mul_add (a := ⌊x⌋₊) hcb_pos
      rw [add_mul, one_mul]; omega
    omega
  have hcap_le_handed : w.source.capture ⌊x⌋₊ ≤ w.source.handed bx := by
    have h1 := w.source.capture_strictMono.monotone hfl_le_last
    have h2 := w.source.handed_after bx
    have hfirst : w.source.first (bx + 1) = (bx + 1) * cfg.capBlock := by
      rw [capBlock_eq dep]; rfl
    rw [hfirst] at h2
    exact h1.trans h2
  have hhanded_le_ev : w.source.handed bx ≤ σ.eventTime w lookahead m :=
    handed_le_eventTime_of_lt_handedNext dep lookahead c knobs w lookahead hbx_lt
  by_contra hne_f
  have he_lv : (tightHostStateAt dep lookahead c knobs w lookahead dep.sender m).levels.isEmpty = true := by
    cases h : (tightHostStateAt dep lookahead c knobs w lookahead dep.sender m).levels.isEmpty
    · exact absurd h hne_f
    · rfl
  have htk : (tightHostStateAt dep lookahead c knobs w lookahead dep.sender m).ticking = true := by
    cases h : (tightHostStateAt dep lookahead c knobs w lookahead dep.sender m).ticking with
    | true => rfl
    | false =>
        have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p lookahead m h
        change st.handedNext = 0 at hhc0
        rw [hhc0] at hbx_lt
        exact absurd hbx_lt (Nat.not_lt_zero _)
  obtain ⟨u, hu_mem, _, hu_t⟩ := (hinv.sender_ready_or_timer he_lv).2 htk
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hu_mem
  have hdue : Due.timer idx ∈ st.toState.due := by
    simp only [State.due, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨idx, hidx_lt, rfl⟩
  have hle_ev := (earliest_spec _ _ _ he).2 (.timer idx) hdue
  have hkey_tm : (st.toState.key w (.timer idx)).1 = u.time := by
    change idx < st.timers.length at hidx_lt
    change st.timers[idx] = u at hidx_eq
    simp only [State.key, List.getElem?_eq_getElem hidx_lt, hidx_eq]; rfl
  have hkey_ev : (st.toState.key w (.asked r b)).1 = σ.eventTime w lookahead m := by
    unfold CodedSolution.eventTime; rw [he]
  have hle_t : σ.eventTime w lookahead m ≤ u.time := by
    rw [← hkey_ev, ← hkey_tm]; exact hle_ev
  linarith

/-- **Per-sample canonical level identity (`unifiedTightSolution_played_lvlX_eq_canonical`):**
for any played sample `(k, x)` where the speaker host has non-empty `levels` at its asked step `m`,
its guard level `lvlX(x)` equals `e.lv r` for `canonicalEpochAt ... ⌊x⌋₊ = some e` with
`GoodEpoch dep lookahead c knobs p e`! -/
theorem unifiedTightSolution_played_lvlX_eq_canonical (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (hR : 0 < R) (r : Fin R) {m : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x)
    (hheld : ⌊x⌋₊ ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p)
      lookahead m).held (dep.host r))
    (hlv_ne : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead
      (dep.host r) m).levels.isEmpty = false)
    (hcool : ((tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead
        (dep.host r) m).switchFrame : ℝ)
      ≤ x + (levelSwitchCooldown (AlgConfig.ofDeployment dep) knobs : ℝ)) :
    let w := unifiedWorld dep p
    let stH := tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m
    let lvlX := if x < (stH.switchFrame : ℝ) then levelListFn knobs.maxLat stH.prevLevels r
      else levelListFn knobs.maxLat stH.levels r
    ∃ e : TightEpoch R,
      canonicalEpochAt dep lookahead c knobs w lookahead ⌊x⌋₊ = some e
      ∧ GoodEpoch dep lookahead c knobs p e
      ∧ lvlX = e.lv r := by
  intro w stH lvlX
  have hinv := tightEpochInv_run dep lookahead c hk p lookahead hR m
  have hhc := three_le_levelSwitchCooldown dep knobs
  obtain ⟨hfl_lt, hfl_sw⟩ := hinv.held_inv (dep.host r) ⌊x⌋₊ hheld
  obtain ⟨e, hlk, heq⟩ := (hinv.host_triple (dep.host r)).lvlX_eq_epochListLookupOpt
    (by omega) hinv.hist_head_zero hinv.hist_spaced hlv_ne hx0 hcool hfl_sw r
  have hhist_ne : tightEpochHist dep lookahead c knobs w lookahead m ≠ [] := by
    intro hnil
    rw [hnil] at hlk; simp [epochListLookupOpt] at hlk
  refine ⟨e, ?_, hinv.hist_good e (epochListLookupOpt_mem hlk), heq⟩
  rw [canonicalEpochAt_eq_of_step dep lookahead c hk p lookahead hR hhist_ne hfl_lt]
  exact hlk

/-- Helper: `playable la held (some x) = some x` implies `0 ≤ x` and `⌊x⌋₊ ∈ held`. -/
private theorem floor_mem_held_of_playable {la : ℕ+} {held : Finset ℕ} {x : ℝ}
    (hp : playable la held (some x) = some x) :
    0 ≤ x ∧ ⌊x⌋₊ ∈ held := by
  unfold playable at hp; dsimp only at hp
  by_cases h : 0 ≤ x ∧ ∀ n : ℕ, |(n : ℝ) - x| < (la : ℕ) → n ∈ held
  · refine ⟨h.1, h.2 ⌊x⌋₊ ?_⟩
    have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le h.1
    have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h3 : |(⌊x⌋₊ : ℝ) - x| < 1 := by rw [abs_lt]; constructor <;> linarith
    have h4 : (1 : ℝ) ≤ (la : ℕ) := by exact_mod_cast la.pos
    linarith
  · rw [ite_eq_right h] at hp; cases hp

/-- Helper: extract `0 ≤ x` and `⌊x⌋₊ ∈ (σ.states w la m).held (dep.host r)` directly from
`plays r k = some x` at its asked step `m`. -/
private theorem unifiedTightSolution_plays_floor_mem_held (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (hwh : w.host = dep.host) (r : Fin R)
    {k b m : ℕ} {x : ℝ}
    (hk_blk : k ∈ (w.speaker r).block b)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states w lookahead m).toState.key w)
      ((unifiedTightSolution dep lookahead c knobs).states w lookahead m).toState.due
      = some (.asked r b))
    (hx : (unifiedTightSolution dep lookahead c knobs).plays w lookahead r k = some x) :
    0 ≤ x ∧ ⌊x⌋₊ ∈ ((unifiedTightSolution dep lookahead c knobs).states w lookahead m).held (dep.host r) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  have hbn : (σ.states w lookahead m).askedNext r = b := by
    have hmem := (earliest_spec _ _ _ he).1
    simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
    rcases hmem with ((h1 | ⟨r', _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
    · cases h1
    · cases h2; rfl
    · cases h3
    · cases h4
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  set s := Nat.find hex
  have hs : k < (w.speaker r).first ((σ.states w lookahead s).askedNext r) := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs
    simp [CodedSolution.states, CodedState.start, State.start, (w.speaker r).first_zero] at hs
  set m' := s - 1
  have hsm' : s = m' + 1 := by omega
  have hprev : ¬ k < (w.speaker r).first ((σ.states w lookahead m').askedNext r) :=
    Nat.find_min hex (by omega)
  rcases askedNext_succ σ w lookahead m' r with heq | ⟨he', hinc⟩
  · rw [hsm', heq] at hs; exact absurd hs hprev
  · set b' := (σ.states w lookahead m').askedNext r
    have hmem' : k ∈ (w.speaker r).block b' := by
      unfold PlaybackDevice.block; rw [List.mem_range'_1]; rw [hsm', hinc] at hs
      have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b'); omega
    have hb'_eq : b' = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := (List.mem_range'_1.mp hmem').2
        have h2 := (List.mem_range'_1.mp hk_blk).1
        have h3 := (w.speaker r).first_strictMono.monotone (Nat.add_one_le_of_lt hlt)
        have hlt_sub : (w.speaker r).first b' ≤ (w.speaker r).first (b' + 1) :=
          (w.speaker r).first_strictMono.monotone (Nat.le_succ b')
        omega
      · have h1 := (List.mem_range'_1.mp hk_blk).2
        have h2 := (List.mem_range'_1.mp hmem').1
        have h3 := (w.speaker r).first_strictMono.monotone (Nat.add_one_le_of_lt hgt)
        have hlt_sub : (w.speaker r).first b ≤ (w.speaker r).first (b + 1) :=
          (w.speaker r).first_strictMono.monotone (Nat.le_succ b)
        omega
    have hm'_eq : m' = m := asked_step_eq σ w lookahead (hb'_eq ▸ rfl) (hb'_eq ▸ he') hbn he
    rw [hm'_eq] at hsm'
    have hsend_plays : ∀ (h0 : H) (t0 : Time) (hd0 : Finset ℕ) (sends : List (H × AlgMsg H R ℝ × CodedSend))
        (st0 : CodedState H R (AlgMsg H R ℝ)),
        (st0.sendAll w h0 t0 hd0 sends).plays = st0.plays := by
      intro h0 t0 hd0 sends
      induction sends with
      | nil => intro st0; rfl
      | cons a rest ih => intro st0; exact ih _
    rw [hsm'] at hx
    change ((σ.states w lookahead m).step σ w lookahead).plays r k = some x at hx
    unfold CodedState.step at hx; rw [he] at hx
    dsimp only [CodedState.handle] at hx
    rw [hsend_plays] at hx
    rw [ite_eq_left ⟨rfl, hk_blk⟩] at hx
    by_cases hlt : (w.speaker r).asked b < (w.speaker r).out k
    · rw [ite_eq_left hlt] at hx
      have hheld_eq : (σ.states w lookahead m).held (w.host r)
          ∪ (Observation.asked (H := H) (R := R) (Msg := AlgMsg H R ℝ × CodedSend) r
              ((w.speaker r).block b) ((w.speaker r).reported b)).frames
          = (σ.states w lookahead m).held (dep.host r) := by
        rw [hwh]; simp [Observation.frames]
      rw [hheld_eq] at hx
      cases hact : (σ (w.host r) _).plays k with
      | none => rw [hact] at hx; simp [playable] at hx
      | some y =>
          rw [hact] at hx
          have hyx : y = x := by
            unfold playable at hx; dsimp only at hx
            by_cases hp : 0 ≤ y ∧ ∀ n : ℕ, |(n : ℝ) - y| < (lookahead : ℕ) →
                n ∈ (σ.states w lookahead m).held (dep.host r)
            · rw [ite_eq_left hp] at hx; injection hx
            · rw [ite_eq_right hp] at hx; cases hx
          subst hyx
          exact floor_mem_held_of_playable hx
    · rw [ite_eq_right hlt] at hx; cases hx

/-- **Crown-jewel zero-desync `playTime` decomposition (`unifiedTightSolution_playTime_sub_canonical_le`):**
for EVERY frame `n : ℕ` (with `w.source.handed B_round + exp κ * tp.tick < w.source.capture (n - 2)`
if `r` is local on `dep.sender`, and UNCONDITIONALLY for every remote speaker `r`) where speaker `r`
plays frame `n` (`playTime r n = some t`):
1. `canonicalEpochAt dep lookahead c knobs w lookahead n = some e` (the EXACT SAME `e : TightEpoch R`
   shared across ALL speakers `r : Fin R`, with `GoodEpoch dep lookahead c knobs p e`!),
2. There is an endpoint `(k, b, m, x)` covering `n` (`|(n : ℝ) - x| < 2`) with `capRef` matching
   `capReadExact dep p knobs b_c`, whose synced latency tracks `e.lv r` within
   `knobs.lqrGateFrac * tp.syncErrGate`, AND
3. Any endpoint clock/device bounds `(eSync, eDevR, eDevS)` directly bound
   `|t - (w.source.capture n + e.lv r)| ≤ exp κ * (eSync + eDevR + eDevS + lqrGateFrac * syncErrGate
     + (exp κ - 1) * e.lv r) + exp κ / dep.rate`! -/
theorem unifiedTightSolution_playTime_sub_canonical_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (hR : 0 < R) (r : Fin R) {n : ℕ} {t : Time}
    (hpt : (unifiedWorld dep p).playTime
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n
      = some t)
    (hready : dep.host r ≠ dep.sender
      ∨ (unifiedWorld dep p).source.handed (tightInitRoundBlocks dep knobs)
          + Real.exp maxClockLogRate * (tightParamsOfDeployment dep lookahead c knobs).tick
        < (unifiedWorld dep p).source.capture (n - 2)) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    ∃ (e : TightEpoch R) (k0 k b m b_c : ℕ) (x tgtLat : ℝ),
      canonicalEpochAt dep lookahead c knobs w lookahead n = some e
      ∧ GoodEpoch dep lookahead c knobs p e
      ∧ 0 ≤ e.lv r ∧ e.lv r ≤ knobs.maxLat
      ∧ Covers (σ.plays w lookahead r) k0 n
      ∧ (∀ j < k0, ¬ Covers (σ.plays w lookahead r) j n)
      ∧ (k = k0 ∨ k = k0 + 1)
      ∧ |t - (w.speaker r).out k| ≤ Real.exp maxClockLogRate / dep.rate
      ∧ σ.plays w lookahead r k = some x
      ∧ k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead m).askedNext r = b
      ∧ (w.speaker r).asked b < (w.speaker r).out k
      ∧ 0 ≤ x ∧ |(n : ℝ) - x| < 2
      ∧ b_c < (σ.states w lookahead m).handedNext
      ∧ let h := dep.host r
        let now := (w.clock h).read ((w.speaker r).asked b)
        let stH := tightHostStateAt dep lookahead c knobs w lookahead h m
        let orig1 := stepAskedOrig1 cfg tp stH now r ((w.speaker r).block b) ((w.speaker r).reported b)
        let sp := stepAskedSyncPair cfg h stH orig1
        let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
        let capTimeX := sAdd (capReadExact dep p knobs b_c)
          (sMul (sSub x (AlgScalar.ofNat (b_c * cfg.capBlock))) (sDiv s1 cfg.rate))
        stH.capRef = some (b_c * cfg.capBlock, capReadExact dep p knobs b_c, tgtLat)
        ∧ syncIsFresh cfg knobs h stH now = true
        ∧ |((b_c * cfg.capBlock : ℕ) : ℝ) - x|
            ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate
        ∧ |(syncedOut - capTimeX) - e.lv r| ≤ knobs.lqrGateFrac * tp.syncErrGate
        ∧ ∀ eSync eDevR eDevS eLqr : ℝ,
            |syncedOut - (w.clock dep.sender).read ((w.speaker r).out k)| ≤ eSync + eDevR →
            |capTimeX - (w.clock dep.sender).read (w.source.capture n)| ≤ eDevS →
            |(syncedOut - capTimeX) - e.lv r| ≤ eLqr →
            |t - (w.source.capture n + e.lv r)|
              ≤ Real.exp maxClockLogRate
                  * (eSync + eDevR + eDevS + eLqr
                    + (Real.exp maxClockLogRate - 1) * e.lv r)
                + Real.exp maxClockLogRate / dep.rate := by
  intro σ w cfg tp
  unfold World.playTime Spec.playTime at hpt
  by_cases hcov : ∃ k, Covers (σ.plays w lookahead r) k n
  · rw [dite_eq_left hcov] at hpt
    set k0 := Nat.find hcov
    obtain ⟨x0, y0, hxk0, hyk0, hxy, hlt2, hxn, hny⟩ := Nat.find_spec hcov
    rw [hxk0, hyk0] at hpt
    injection hpt with ht_eq
    -- Extract guard data at both `k0` and `k0 + 1`
    obtain ⟨b0, m0, he0, hk0_blk, hnext0, hfresh0, ref0, refRead0, tgt0, hcr0, _, hguard0⟩ :=
      unifiedTightSolution_plays_guard dep lookahead c knobs (w := w) rfl r hxk0
    obtain ⟨b1, m1, he1, hk1_blk, hnext1, hfresh1, ref1, refRead1, tgt1, hcr1, _, hguard1⟩ :=
      unifiedTightSolution_plays_guard dep lookahead c knobs (w := w) rfl r hyk0
    obtain ⟨hx0_nn, hflx_held⟩ :=
      unifiedTightSolution_plays_floor_mem_held dep lookahead c knobs w rfl r hk0_blk he0 hxk0
    obtain ⟨hy0_nn, hfly_held⟩ :=
      unifiedTightSolution_plays_floor_mem_held dep lookahead c knobs w rfl r hk1_blk he1 hyk0
    -- Both `m0` and `m1` have non-empty `levels` at `dep.host r`
    have hlv_ne_at : ∀ {k' b' m' : ℕ} {x' : ℝ},
        (n - 2 : ℕ) ≤ ⌊x'⌋₊ →
        earliest ((σ.states w lookahead m').toState.key w) (σ.states w lookahead m').toState.due
          = some (.asked r b') →
        ⌊x'⌋₊ ∈ (σ.states w lookahead m').held (dep.host r) →
        syncIsFresh cfg knobs (dep.host r)
          (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
          ((w.clock (dep.host r)).read ((w.speaker r).asked b')) = true →
        (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').levels.isEmpty = false := by
      intro k' b' m' x' hge he' hh' hfr'
      rcases hready with hrem | hgt
      · exact unifiedTightSolution_remote_levels_nonempty_of_plays dep lookahead c hk p hR r hrem hfr'
      · by_cases hrem : dep.host r ≠ dep.sender
        · exact unifiedTightSolution_remote_levels_nonempty_of_plays dep lookahead c hk p hR r hrem hfr'
        · push Not at hrem; rw [hrem]
          exact unifiedTightSolution_local_levels_nonempty_of_plays dep lookahead c hk p hR r he' hh'
            (lt_of_lt_of_le hgt (w.source.capture_strictMono.monotone hge))
    have hflx_ge : n - 2 ≤ ⌊x0⌋₊ := by
      by_cases hn2 : n < 2
      · have : n - 2 = 0 := by omega
        rw [this]; exact Nat.zero_le _
      · have hlt_x : ((n - 2 : ℕ) : ℝ) < x0 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; linarith
        exact Nat.le_floor hlt_x.le
    have hfly_ge : n - 2 ≤ ⌊y0⌋₊ := hflx_ge.trans (Nat.floor_mono hxy.le)
    have hlv_ne0 : (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m0).levels.isEmpty
        = false := hlv_ne_at (k' := k0) hflx_ge he0 hflx_held hfresh0
    have hlv_ne1 : (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m1).levels.isEmpty
        = false := hlv_ne_at (k' := k0 + 1) hfly_ge he1 hfly_held hfresh1
    -- Extract `lvlX = canonicalEpochAt` at both endpoints
    have hcool_of : ∀ {b' m' : ℕ} {x' : ℝ} {ref' : ℕ} {refRead' : ℝ} {k' : ℕ},
        stepAskedGuard cfg tp (dep.host r)
          (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m') r
          (stepAskedOrig1 cfg tp
            (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
            ((w.clock (dep.host r)).read ((w.speaker r).asked b')) r
            ((w.speaker r).block b') ((w.speaker r).reported b'))
          ref' refRead' k' x' = true →
        ((tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').switchFrame : ℝ)
          ≤ x' + (levelSwitchCooldown cfg knobs : ℝ) := by
      intro b' m' x' ref' refRead' k' hg
      unfold stepAskedGuard at hg; simp only [Bool.and_eq_true] at hg
      exact of_decide_eq_true hg.2.2
    obtain ⟨ex, hcan_x, _, hlvl_x⟩ := unifiedTightSolution_played_lvlX_eq_canonical dep lookahead c hk
      p hR r hx0_nn hflx_held hlv_ne0 (hcool_of hguard0)
    obtain ⟨ey, hcan_y, _, hlvl_y⟩ := unifiedTightSolution_played_lvlX_eq_canonical dep lookahead c hk
      p hR r hy0_nn hfly_held hlv_ne1 (hcool_of hguard1)
    -- Work at `mMax := max m0 m1` so `hist mMax` is non-empty and covers `⌊x0⌋₊ ≤ n ≤ ⌊y0⌋₊`!
    set mMax := max m0 m1
    have hinv1 := tightEpochInv_run dep lookahead c hk p lookahead hR m1
    have hfly_lt1 : ⌊y0⌋₊ < (σ.states w lookahead m1).handedNext * cfg.capBlock :=
      (hinv1.held_inv (dep.host r) ⌊y0⌋₊ hfly_held).1
    have hhist1_ne : tightEpochHist dep lookahead c knobs w lookahead m1 ≠ [] := by
      rcases hinv1.host_triple (dep.host r) with ⟨he', _⟩ | ⟨j, hj, _⟩
      · rw [he'] at hlv_ne1; cases hlv_ne1
      · exact List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
    have hinvM := tightEpochInv_run dep lookahead c hk p lookahead hR mMax
    have hmono1 := tightEpochHist_lookup_mono dep lookahead c hk p lookahead hR (le_max_right m0 m1)
      hhist1_ne hfly_lt1
    have hhistM_ne : tightEpochHist dep lookahead c knobs w lookahead mMax ≠ [] := hmono1.1
    have hfly_ltM : ⌊y0⌋₊ < (σ.states w lookahead mMax).handedNext * cfg.capBlock := hmono1.2.1
    have hn_ltM : n < (σ.states w lookahead mMax).handedNext * cfg.capBlock :=
      lt_of_le_of_lt (Nat.le_floor hny) hfly_ltM
    have hflx_ltM : ⌊x0⌋₊ < (σ.states w lookahead mMax).handedNext * cfg.capBlock :=
      lt_of_le_of_lt (Nat.floor_le_of_le hxn) hn_ltM
    -- Apply zero-exception covering endpoint lemma `epochListLookupOpt_cover_eq`!
    obtain ⟨e, he_n, he_or⟩ := epochListLookupOpt_cover_eq (three_le_levelSwitchCooldown dep knobs)
      hhistM_ne (hinvM.hist_head_zero hhistM_ne) hinvM.hist_spaced hx0_nn hxn hny hlt2
    have hcan_n : canonicalEpochAt dep lookahead c knobs w lookahead n = some e := by
      rw [canonicalEpochAt_eq_of_step dep lookahead c hk p lookahead hR hhistM_ne hn_ltM]; exact he_n
    have hgood_e : GoodEpoch dep lookahead c knobs p e := hinvM.hist_good e (epochListLookupOpt_mem he_n)
    -- Bounds `0 ≤ e.lv r ≤ knobs.maxLat` from `GoodEpoch`
    have helv_bounds : 0 ≤ e.lv r ∧ e.lv r ≤ knobs.maxLat := by
      obtain ⟨edges, winStats, prevLv, _, hlv_eq⟩ := hgood_e
      rw [hlv_eq]
      obtain ⟨jCh, hjCh⟩ := chooseLevelsHyst_grid_mem cfg tp edges e.tgtLat winStats prevLv c.sync.coe_nonneg
      obtain ⟨hval, hjle⟩ := hjCh r
      rw [hval]
      set gN := max 1 knobs.latGrid
      have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
      have hfrac_nn : 0 ≤ (jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hgN_pos.le
      have hfrac_le1 : (jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hgN_pos]; exact Nat.cast_le.mpr (hjle.trans (le_max_right 1 gN))
      unfold gridPoint
      change 0 ≤ knobs.maxLat * (((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))
          * ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ)))
        ∧ knobs.maxLat * (((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))
          * ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))) ≤ knobs.maxLat
      have hsq : ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))
          * ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ)) ≤ 1 := by nlinarith
      exact ⟨mul_nonneg hk.maxLat_pos.le (mul_nonneg hfrac_nn hfrac_nn), by nlinarith [hk.maxLat_pos]⟩
    -- Convexity helper for `t = out k0 + α * (out (k0+1) - out k0)`
    have hout_gap : (w.speaker r).out (k0 + 1) - (w.speaker r).out k0
        ≤ Real.exp maxClockLogRate / dep.rate := by
      have h := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k0)).2
      have hdiff : ((k0 + 1 : ℕ) : ℝ) - (k0 : ℝ) = 1 := by push_cast; ring
      rw [hdiff] at h
      have hrew : Real.exp maxClockLogRate * (1 / dep.rate) = Real.exp maxClockLogRate / dep.rate := by ring
      change (w.speaker r).out (k0 + 1) - (w.speaker r).out k0 ≤ _ at h
      linarith
    have hout_pos : 0 ≤ (w.speaker r).out (k0 + 1) - (w.speaker r).out k0 :=
      sub_nonneg.mpr ((w.speaker r).out_strictMono.monotone (Nat.le_succ k0))
    have ht_close_k0 : |t - (w.speaker r).out k0| ≤ Real.exp maxClockLogRate / dep.rate := by
      rw [← ht_eq]
      set α : ℝ := ((n : ℝ) - x0) / (y0 - x0)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hrew : (w.speaker r).out k0 + α * ((w.speaker r).out (k0 + 1) - (w.speaker r).out k0)
          - (w.speaker r).out k0 = α * ((w.speaker r).out (k0 + 1) - (w.speaker r).out k0) := by ring
      rw [hrew, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hout_pos]
      exact (mul_le_of_le_one_left hout_pos hα1).trans hout_gap
    have ht_close_k1 : |t - (w.speaker r).out (k0 + 1)| ≤ Real.exp maxClockLogRate / dep.rate := by
      rw [← ht_eq]
      set α : ℝ := ((n : ℝ) - x0) / (y0 - x0)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hrew : (w.speaker r).out k0 + α * ((w.speaker r).out (k0 + 1) - (w.speaker r).out k0)
          - (w.speaker r).out (k0 + 1) = -((1 - α) * ((w.speaker r).out (k0 + 1) - (w.speaker r).out k0)) := by
        ring
      rw [hrew, abs_neg, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hout_pos]
      exact (mul_le_of_le_one_left hout_pos (by linarith)).trans hout_gap
    -- Helper packaging either endpoint `k0` or `k0 + 1`
    have hpack : ∀ {k' b' m' ref' : ℕ} {x' refRead' tgt' : ℝ}
        (hpk' : σ.plays w lookahead r k' = some x')
        (hk'_blk : k' ∈ (w.speaker r).block b')
        (hnext' : (σ.states w lookahead m').askedNext r = b')
        (hx'_nn : 0 ≤ x') (hdist' : |(n : ℝ) - x'| < 2)
        (hcr' : (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').capRef
          = some (ref', refRead', tgt'))
        (hfr' : syncIsFresh cfg knobs (dep.host r)
          (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
          ((w.clock (dep.host r)).read ((w.speaker r).asked b')) = true)
        (hgd' : stepAskedGuard cfg tp (dep.host r)
          (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m') r
          (stepAskedOrig1 cfg tp
            (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
            ((w.clock (dep.host r)).read ((w.speaker r).asked b')) r
            ((w.speaker r).block b') ((w.speaker r).reported b'))
          ref' refRead' k' x' = true)
        (hlvl' : (if x' < ((tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').switchFrame : ℝ)
            then levelListFn knobs.maxLat (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').prevLevels r
            else levelListFn knobs.maxLat (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').levels r)
          = e.lv r)
        (ht_cl : |t - (w.speaker r).out k'| ≤ Real.exp maxClockLogRate / dep.rate)
        (hk'_or : k' = k0 ∨ k' = k0 + 1),
        ∃ (e' : TightEpoch R) (k0' k b m b_c : ℕ) (x tgtLat : ℝ),
          canonicalEpochAt dep lookahead c knobs w lookahead n = some e'
          ∧ GoodEpoch dep lookahead c knobs p e'
          ∧ 0 ≤ e'.lv r ∧ e'.lv r ≤ knobs.maxLat
          ∧ Covers (σ.plays w lookahead r) k0' n
          ∧ (∀ j < k0', ¬ Covers (σ.plays w lookahead r) j n)
          ∧ (k = k0' ∨ k = k0' + 1)
          ∧ |t - (w.speaker r).out k| ≤ Real.exp maxClockLogRate / dep.rate
          ∧ σ.plays w lookahead r k = some x
          ∧ k ∈ (w.speaker r).block b
          ∧ (σ.states w lookahead m).askedNext r = b
          ∧ (w.speaker r).asked b < (w.speaker r).out k
          ∧ 0 ≤ x ∧ |(n : ℝ) - x| < 2
          ∧ b_c < (σ.states w lookahead m).handedNext
          ∧ let h := dep.host r
            let now := (w.clock h).read ((w.speaker r).asked b)
            let stH := tightHostStateAt dep lookahead c knobs w lookahead h m
            let orig1 := stepAskedOrig1 cfg tp stH now r ((w.speaker r).block b) ((w.speaker r).reported b)
            let sp := stepAskedSyncPair cfg h stH orig1
            let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
            let capTimeX := sAdd (capReadExact dep p knobs b_c)
              (sMul (sSub x (AlgScalar.ofNat (b_c * cfg.capBlock))) (sDiv s1 cfg.rate))
            stH.capRef = some (b_c * cfg.capBlock, capReadExact dep p knobs b_c, tgtLat)
            ∧ syncIsFresh cfg knobs h stH now = true
            ∧ |((b_c * cfg.capBlock : ℕ) : ℝ) - x|
                ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate
            ∧ |(syncedOut - capTimeX) - e'.lv r| ≤ knobs.lqrGateFrac * tp.syncErrGate
            ∧ ∀ eSync eDevR eDevS eLqr : ℝ,
                |syncedOut - (w.clock dep.sender).read ((w.speaker r).out k)| ≤ eSync + eDevR →
                |capTimeX - (w.clock dep.sender).read (w.source.capture n)| ≤ eDevS →
                |(syncedOut - capTimeX) - e'.lv r| ≤ eLqr →
                |t - (w.source.capture n + e'.lv r)|
                  ≤ Real.exp maxClockLogRate
                      * (eSync + eDevR + eDevS + eLqr
                        + (Real.exp maxClockLogRate - 1) * e'.lv r)
                    + Real.exp maxClockLogRate / dep.rate := by
      intro k' b' m' ref' x' refRead' tgt' hpk' hk'_blk hnext' hx'_nn hdist' hcr' hfr' hgd' hlvl' ht_cl hk'_or
      have halt' : (w.speaker r).asked b' < (w.speaker r).out k' :=
        (σ.toUncoded lookahead).asked_lt_out_of_plays w lookahead hk'_blk
          (by rw [σ.toUncoded_plays_eq]; exact hpk')
      obtain ⟨bc, hbc_lt, href_eq, hread_eq⟩ :=
        (tightEpochInv_run dep lookahead c hk p lookahead hR m').capRef_exact (dep.host r)
          ref' refRead' tgt' hcr'
      subst href_eq; subst hread_eq
      unfold stepAskedGuard at hgd'; simp only [Bool.and_eq_true] at hgd'
      have hdepth : |((bc * cfg.capBlock : ℕ) : ℝ) - x'|
          ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate :=
        of_decide_eq_true hgd'.2.1.2
      have hlqr_raw := of_decide_eq_true hgd'.2.1.1.2
      have hlqr : |((sAdd (stepAskedSyncPair cfg (dep.host r)
            (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
            (stepAskedOrig1 cfg tp (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
              ((w.clock (dep.host r)).read ((w.speaker r).asked b')) r
              ((w.speaker r).block b') ((w.speaker r).reported b'))).1
            (sMul (stepAskedSyncPair cfg (dep.host r)
              (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
              (stepAskedOrig1 cfg tp (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m')
                ((w.clock (dep.host r)).read ((w.speaker r).asked b')) r
                ((w.speaker r).block b') ((w.speaker r).reported b'))).2
              (sMul (AlgScalar.ofNat k') (sDiv s1 cfg.rate))))
          - (sAdd (capReadExact dep p knobs bc)
              (sMul (sSub x' (AlgScalar.ofNat (bc * cfg.capBlock))) (sDiv s1 cfg.rate))))
          - e.lv r| ≤ knobs.lqrGateFrac * tp.syncErrGate := by
        rw [← hlvl']
        by_cases hlt' : x' < ((tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').switchFrame : ℝ)
        · have hd' : AlgScalar.lt x'
              (AlgScalar.ofNat (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').switchFrame)
              = true := decide_eq_true hlt'
          rw [ite_eq_left hlt']; rw [ite_eq_left hd'] at hlqr_raw; exact hlqr_raw
        · have hd' : AlgScalar.lt x'
              (AlgScalar.ofNat (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) m').switchFrame)
              = false := decide_eq_false hlt'
          rw [ite_eq_right hlt']; simp only [hd', Bool.false_eq_true, ↓reduceIte] at hlqr_raw; exact hlqr_raw
      refine ⟨e, k0, k', b', m', bc, x', tgt', hcan_n, hgood_e, helv_bounds.1, helv_bounds.2,
        Nat.find_spec hcov, fun j hj => Nat.find_min hcov hj, hk'_or, ht_cl,
        hpk', hk'_blk, hnext', halt', hx'_nn, hdist', hbc_lt, hcr', hfr', hdepth, hlqr,
        fun eSync eDevR eDevS eLqr hsy hcp hlq => ?_⟩
      have hend := synced_endpoint_sub_capture_le (κ := maxClockLogRate) (by unfold maxClockLogRate; norm_num)
        (fun a b hab => (unifiedWorld_clock_sub_bounds dep p dep.sender hab).1)
        (fun a b hab => (unifiedWorld_clock_sub_bounds dep p dep.sender hab).2)
        hsy hcp hlq
      rw [abs_of_nonneg helv_bounds.1] at hend
      have htri : |t - (w.source.capture n + e.lv r)|
          ≤ |(w.speaker r).out k' - (w.source.capture n + e.lv r)| + |t - (w.speaker r).out k'| := by
        have hrew : t - (w.source.capture n + e.lv r)
            = ((w.speaker r).out k' - (w.source.capture n + e.lv r)) + (t - (w.speaker r).out k') := by
          ring
        rw [hrew]; exact abs_add_le _ _
      exact htri.trans (add_le_add hend ht_cl)
    rcases he_or with hex_eq | hey_eq
    · have hex_e : ex = e := by
        have h1 : canonicalEpochAt dep lookahead c knobs w lookahead ⌊x0⌋₊ = some e := by
          rw [canonicalEpochAt_eq_of_step dep lookahead c hk p lookahead hR hhistM_ne hflx_ltM]
          exact hex_eq
        rw [hcan_x] at h1; injection h1
      subst hex_e
      exact hpack hxk0 hk0_blk hnext0 hx0_nn (by rw [abs_lt]; constructor <;> linarith)
        hcr0 hfresh0 hguard0 hlvl_x ht_close_k0 (Or.inl rfl)
    · have hey_e : ey = e := by
        have h1 : canonicalEpochAt dep lookahead c knobs w lookahead ⌊y0⌋₊ = some e := by
          rw [canonicalEpochAt_eq_of_step dep lookahead c hk p lookahead hR hhistM_ne hfly_ltM]
          exact hey_eq
        rw [hcan_y] at h1; injection h1
      subst hey_e
      exact hpack hyk0 hk1_blk hnext1 hy0_nn (by rw [abs_lt]; constructor <;> linarith)
        hcr1 hfresh1 hguard1 hlvl_y ht_close_k1 (Or.inr rfl)
  · rw [dite_eq_right hcov] at hpt; cases hpt

end CanonicalLevelAndPlayTimeDecomp

end Unisono.Solutions.Tight
