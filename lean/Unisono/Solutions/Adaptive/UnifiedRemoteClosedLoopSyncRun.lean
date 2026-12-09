module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopSync

/-!
# Run-Level Causal Sync Invariant, Exact Probe No-Eviction & `capRef` Witness

Completes the run-level deterministic sync/device engine started in `UnifiedRemoteClosedLoopDev`
and `UnifiedRemoteClosedLoopSync`:
1. **`causal_step_timer`** & **`unifiedHostStateAt_causal_run_inv`**: closes the induction over all
   `CodedState.step` events (`.handed`, `.asked`, `.arrival`, `.timer`), proving `CausalSyncRunInv`
   unconditionally for every step `n : ℕ` on arbitrary finite topologies `Deployment H R`.
2. **`unifiedHostStateAt_probes_mem_of_pong`**: exact probe no-eviction via
   `unified_kept_probes_length_le_probeCap` — every delivered `.pong` from `orig` to `h` with
   `ch h t_n - P.adaptTime ≤ t1` survives in `(unifiedHostStateAt ... h n).probes orig`.
3. **`unifiedHostStateAt_sync_offset_err_le`**: combines `CausalSyncRunInv`,
   `unifiedSyncOffsetErr_of_witness`, `unifiedHostStateAt_antisymmEdges`,
   `unifiedHostStateAt_edges_nodup`, and `causalIndirectEdge_offset_err_le` to bound
   `unifiedOffsetFromSender` error on any remote host `h ≠ dep.sender` with `info.ready = true`.
4. **`unifiedHostStateAt_capRef_witness`**: proves every remote `st.capRef = some (ref, refRead,
   tgtLat)` came from a kept capture block `b_ref` whose clamped capture timestamp `refRead`
   matches `unifiedCapRead_err_of_window` directly.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open Unisono.Solutions.Optimal.ExactLaplacian

variable {H : Type} {R : ℕ}

section SyncRunInduction

variable [DecidableEq H]

/-! ## Section 1: Timer step helper (`causal_step_timer`) -/

/-- Helper: `filterMap (sendPongTime h)` over a list of `(dst, msg)` pairs whose sends are
bounded by `o.ctrl` in `unifiedStepTimer` is a sublist of `[now]`. -/
private theorem timer_pongs_sublist_singleton {cfg : UnifiedConfig H R ℝ}
    {h₀ h : H} {pend : H → Option (ℝ × ℝ)} {now : ℝ}
    {pre : List (H × Msg H R ℝ)}
    (hpre : ∀ y ∈ pre, ∀ t1 t2 t3, y.2 ≠ .pong t1 t2 t3) :
    let pongs := (cfg.peers h₀).filterMap fun d =>
      (pend d).map fun x => (d, Msg.pong x.1 x.2 now)
    ((pre ++ pongs).filterMap fun y : H × Msg H R ℝ =>
      if y.1 = h then match y.2 with | .pong _ _ t3 => some t3 | _ => none else none).Sublist
      [now] := by
  intro pongs
  set f : H × Msg H R ℝ → Option ℝ := fun y =>
    if y.1 = h then match y.2 with | .pong _ _ t3 => some t3 | _ => none else none
  rw [List.filterMap_append]
  have hpre_nil : pre.filterMap f = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun y hy => ?_
    dsimp only [f]; split_ifs
    · cases hm : y.2 with
      | pong t1 t2 t3 => exact absurd hm (hpre y hy t1 t2 t3)
      | _ => rfl
    · rfl
  rw [hpre_nil, List.nil_append]
  have hnd : (cfg.peers h₀).Nodup := (cfg_peers_nodup_ne cfg h₀).1
  suffices ∀ l : List H, l.Nodup →
      ((l.filterMap fun d => (pend d).map fun x => (d, Msg.pong x.1 x.2 now)).filterMap f).Sublist
        [now] from this (cfg.peers h₀) hnd
  intro l; induction l with
  | nil => intro _; exact List.nil_sublist _
  | cons d ds ih =>
      intro hnd_c
      obtain ⟨hd_not, hds_nd⟩ := List.nodup_cons.mp hnd_c
      rw [List.filterMap_cons]
      cases hpd : pend d with
      | none => exact ih hds_nd
      | some x =>
          dsimp only [Option.map_some]; rw [List.filterMap_cons]
          by_cases hdh : d = h
          · subst hdh
            have hf1 : f (d, Msg.pong x.1 x.2 now) = some now := by
              dsimp only [f]; rw [ite_eq_left rfl]
            rw [hf1]
            have hrest : ((ds.filterMap fun d' =>
                (pend d').map fun x' => (d', Msg.pong x'.1 x'.2 now)).filterMap f) = [] := by
              refine List.filterMap_eq_nil_iff.mpr fun y hy => ?_
              obtain ⟨d', hd'_mem, hd'_eq⟩ := List.mem_filterMap.mp hy
              cases hp' : pend d' with
              | none => rw [hp'] at hd'_eq; cases hd'_eq
              | some x' =>
                  rw [hp'] at hd'_eq; simp only [Option.map_some, Option.some.injEq] at hd'_eq
                  subst hd'_eq; dsimp only [f]
                  have hne : d' ≠ d := fun heq => hd_not (heq ▸ hd'_mem)
                  rw [ite_eq_right hne]
            rw [hrest]
          · have hf0 : f (d, Msg.pong x.1 x.2 now) = none := by
              dsimp only [f]; rw [ite_eq_right hdh]
            rw [hf0]; exact ih hds_nd

/-- Helper: every send emitted by `unifiedStepTimer` produces a causal `InFlight` packet. -/
private theorem timer_sends_causal (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {k : ℕ} (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    {h₀ : H} {t : Time} {held : Finset ℕ}
    (htk : t = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    (hstep_edg : h₀ = dep.sender →
      (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la dep.sender (k + 1)).edges
        = freshEdges (paramsOfDeployment dep lookahead c u knobs).base.adaptTime
            (((unifiedWorld dep p).clock h₀).read t)
            (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h₀ k).edges)
    {x : H × Msg H R ℝ × CodedSend}
    (hx : (x.1, x.2.1) ∈ (unifiedStepTimer (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u knobs) h₀
      (if (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h₀ k).ticking
        then unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h₀ k
        else { unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h₀ k with
          epochStart := ((unifiedWorld dep p).clock h₀).read t })
      (((unifiedWorld dep p).clock h₀).read t)).ctrl)
    {q' : ℕ} {tArr : Time} {F : Finset ℕ}
    (_hd : (unifiedWorld dep p).network.deliver h₀ x.1 t q' = some tArr) :
    InFlightCausal dep lookahead c u knobs p la (k + 1)
      { arrival := tArr, reached := (unifiedWorld dep p).network.reach h₀ x.1 t q'
        origin := h₀, destination := x.1
        contents := (x.2.1, x.2.2.authorize held), frames := F } := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set st := unifiedHostStateAt dep lookahead c u knobs w la h₀ k
  set now := (w.clock h₀).read t
  have hst0 := st0_causal_fields st now
  have hreach_ge : ∀ d, t + trueMinOneWay (extractHyper p.1) (extractDyn p.2) h₀ d
      ≤ w.network.reach h₀ d t q' := fun d =>
    unifiedWorld_reaches_ge_min (extractHyper p.1) (extractDyn p.2) dep h₀ d t q'
  have hreach_gt : ∀ d, t < w.network.reach h₀ d t q' := fun d => by
    have hpos := trueMinOneWay_pos (extractHyper p.1) (extractDyn p.2) h₀ d
    linarith [hreach_ge d]
  have hping_ok : (x.1, x.2.1) ∈ (cfg.peers h₀).map (fun d => (d, Msg.ping now)) →
      InFlightCausal dep lookahead c u knobs p la (k + 1)
        { arrival := tArr, reached := w.network.reach h₀ x.1 t q'
          origin := h₀, destination := x.1, contents := (x.2.1, x.2.2.authorize held)
          frames := F } := fun hp => by
    obtain ⟨d, hd_mem, hd_eq⟩ := List.mem_map.mp hp
    simp only [Prod.mk.injEq] at hd_eq
    have hx1 : x.1 = d := hd_eq.1.symm; have hx2 : x.2.1 = .ping now := hd_eq.2.symm
    refine ⟨by rw [hx1]; exact ((cfg_peers_nodup_ne cfg h₀).2 d hd_mem).symm, ?_⟩
    rw [hx2]; exact ⟨t, hreach_ge x.1, hreach_gt x.1, rfl⟩
  have hpong_ok : (x.1, x.2.1) ∈ ((cfg.peers h₀).filterMap fun d =>
      (st.pend d).map fun y => (d, Msg.pong y.1 y.2 now)) →
      InFlightCausal dep lookahead c u knobs p la (k + 1)
        { arrival := tArr, reached := w.network.reach h₀ x.1 t q'
          origin := h₀, destination := x.1, contents := (x.2.1, x.2.2.authorize held)
          frames := F } := fun hp => by
    obtain ⟨d, hd_mem, hd_eq⟩ := List.mem_filterMap.mp hp
    cases hpd : st.pend d with
    | none => rw [hpd] at hd_eq; cases hd_eq
    | some y =>
        rw [hpd] at hd_eq; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd_eq
        have hx1 : x.1 = d := hd_eq.1.symm; have hx2 : x.2.1 = .pong y.1 y.2 now := hd_eq.2.symm
        obtain ⟨hne_dh, t₁, t₂, h12, hlt12, ht2_le, hr1, hr2⟩ :=
          ih.base.pend_causal h₀ d y.1 y.2 hpd
        refine ⟨by rw [hx1]; exact hne_dh.symm, ?_⟩
        rw [hx2]
        exact ⟨t₁, t₂, t, by rw [hx1]; exact h12, hlt12, htk ▸ ht2_le, hreach_ge x.1,
          hreach_gt x.1, by rw [hx1]; exact hr1, hr2, rfl⟩
  unfold unifiedStepTimer at hx; dsimp only at hx
  rw [hst0.1, hst0.2.1, hst0.2.2.1] at hx
  by_cases hh : h₀ = cfg.sender
  · rw [ite_eq_left hh] at hx
    rcases List.mem_append.mp hx with h12 | hpong
    · rcases List.mem_append.mp h12 with hping | hsync
      · exact hping_ok hping
      · obtain ⟨d, hd_mem, hd_eq⟩ := List.mem_map.mp hsync
        simp only [Prod.mk.injEq] at hd_eq
        have hx1 : x.1 = d := hd_eq.1.symm
        have hne_ds : d ≠ dep.sender := (cfg_remotes_nodup_ne cfg).2 d hd_mem
        refine ⟨by rw [hx1, hh]; exact hne_ds.symm, ?_⟩
        rw [← hd_eq.2]; refine ⟨hh, fun hri => ?_⟩
        rw [hx1]
        have hedg_eq := hstep_edg hh
        exact readySyncWitness_of_sender_blue dep lookahead c u knobs p la rfl
          (fun _ => ⟨k, Nat.lt_succ_self k, by dsimp only [now]; rw [hh, htk]; rfl,
            hedg_eq.symm⟩) hri
    · exact hpong_ok hpong
  · rw [ite_eq_right hh] at hx
    have hif_true : ∀ (b : Bool) (l : List (H × Msg H R ℝ)),
        (x.1, x.2.1) ∈ (if b = true then l else []) → (x.1, x.2.1) ∈ l := fun b l h => by
      cases b <;> simp at h; exact h
    have hif_false : ∀ (Q : Prop) [Decidable Q] (l : List (H × Msg H R ℝ)),
        (x.1, x.2.1) ∈ (if Q then [] else l) → (x.1, x.2.1) ∈ l := fun Q _ l h => by
      by_cases hq : Q
      · rw [ite_eq_left hq] at h; exact absurd h List.not_mem_nil
      · rwa [ite_eq_right hq] at h
    rcases List.mem_append.mp hx with h123 | hpong
    · rcases List.mem_append.mp h123 with h12 | hfb
      · rcases List.mem_append.mp h12 with hping | hrep
        · exact hping_ok hping
        · have hrep' := hif_true _ _ hrep
          obtain ⟨d, hd_mem, hd_eq⟩ := List.mem_filterMap.mp hrep'
          by_cases hds : d = cfg.sender
          · rw [ite_eq_left hds] at hd_eq; cases hd_eq
          · rw [ite_eq_right hds] at hd_eq
            cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base now (st.probes d) with
            | none => rw [hpe] at hd_eq; cases hd_eq
            | some e =>
                rw [hpe] at hd_eq
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd_eq
                have hx1 : x.1 = cfg.sender := hd_eq.1.symm
                have hx2 : x.2.1 = .edgeReport d e := hd_eq.2.symm
                refine ⟨by rw [hx1]; exact hh, ?_⟩
                rw [hx2]; refine ⟨hh, hx1, ?_⟩
                have hne_hd : h₀ ≠ d := ((cfg_peers_nodup_ne cfg h₀).2 d hd_mem).symm
                have hpe_c := unifiedPeerEdge_causal (extractHyper p.1) (extractDyn p.2)
                  (extractRegular p.1 p.2) hne_hd hk.adaptTime_pos.le hk.maxReplyLag_pos.le
                  hk.rttFloor_pos (fun y hy => htk ▸ (ih.base.probes_causal h₀ d y hy).2) hpe
                have hle : t ≤ tArr :=
                  le_of_lt (lt_of_lt_of_le (w.network.reach_mem h₀ x.1 t q' tArr _hd).1
                    (w.network.reach_mem h₀ x.1 t q' tArr _hd).2)
                exact hpe_c.1.mono (extractRegular p.1 p.2) hle
      · have hfb' := hif_false _ _ hfb
        simp only [List.mem_singleton, Prod.mk.injEq] at hfb'
        refine ⟨by rw [hfb'.1]; exact hh, ?_⟩; rw [hfb'.2]; trivial
    · exact hpong_ok hpong

/-- Step helper for `.timer q`. -/
private theorem causal_step_timer (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {k q : ℕ} (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).timers.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let tm := cs.timers[q]
      σ.states w la (k + 1) = ({ cs with timers := cs.timers.eraseIdx q }).handle σ w la
        tm.host tm.time .timer)
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).timers[q].time
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set cs := σ.states w la k; set tm := cs.timers[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with timers := cs.timers.eraseIdx q }
  set evH : HostEvent H R ℝ := toHostEvent ⟨(w.clock tm.host).read tm.time, .timer⟩
  have hmono_t := σ.eventTime_mono w la (Nat.le_succ k)
  have hmono_clk : ∀ h', (w.clock h').read (σ.eventTime w la k)
      ≤ (w.clock h').read (σ.eventTime w la (k + 1)) := fun h' =>
    (w.clock h').strictMono.monotone hmono_t
  have htick_pos : 0 < P.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt cfg lookahead
      (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  have hf_h := handle_fields_sync σ w la csBase tm.host tm.time .timer
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views tm.host
          (cs.views tm.host ++ [⟨(w.clock tm.host).read tm.time, .timer⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hst_other : ∀ h', h' ≠ tm.host →
      unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' hh => by
    unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
  have hst_dst : unifiedHostStateAt dep lookahead c u knobs w la tm.host (k + 1)
      = (unifiedStepHost Nat.floor Int.floor cfg up tm.host
          (unifiedHostStateAt dep lookahead c u knobs w la tm.host k) evH).1 := by
    unfold unifiedHostStateAt; rw [hviews tm.host, Function.update_self,
      List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfields := unifiedStepHost_state_fields cfg up tm.host
    (unifiedHostStateAt dep lookahead c u knobs w la tm.host k) evH
  set st := unifiedHostStateAt dep lookahead c u knobs w la tm.host k
  have hst0 := st0_causal_fields st ((w.clock tm.host).read tm.time)
  have hq' : q < cs.timers.length := hq
  have hgrid := unified_timer_grid_run dep lookahead c u hk p la tm.host k
  have hv_ne : cs.views tm.host ≠ [] := by
    intro hnil
    have hc0 : cs.timers.countP (fun v => decide (v.host = tm.host)) = 0 := hgrid.nil_no_timer hnil
    have hpos : 0 < cs.timers.countP (fun v => decide (v.host = tm.host)) :=
      List.countP_pos_iff.mpr ⟨tm, List.getElem_mem hq', by simp⟩
    omega
  have huniq := hgrid.nonnil_unique hv_ne
  obtain ⟨z_tm, hz_tm⟩ := (huniq.2 tm (List.getElem_mem hq') rfl).1
  have hbase_no_tm : ∀ tm' ∈ csBase.timers, tm'.host ≠ tm.host := by
    intro tm' htm' hsame
    have hce := countP_eraseIdx (fun v : Timer H => decide (v.host = tm.host))
      (List.getElem?_eq_getElem hq')
    rw [ite_eq_left (by simp [tm])] at hce
    have hpos : 0 < (cs.timers.eraseIdx q).countP (fun v => decide (v.host = tm.host)) :=
      List.countP_pos_iff.mpr ⟨tm', htm', by simpa using hsame⟩
    have hc1 : cs.timers.countP (fun v => decide (v.host = tm.host)) = 1 := huniq.1
    omega
  have hnext_tm : ∀ tm' ∈ (σ.states w la (k + 1)).timers,
      (tm' ∈ cs.timers ∧ tm'.host ≠ tm.host)
        ∨ (tm'.host = tm.host
            ∧ (w.clock tm.host).read tm.time < (w.clock tm.host).read tm'.time) := by
    intro tm' htm'; rw [hstep] at htm'
    rcases handle_new_timers_gt σ w la csBase tm.host tm.time .timer htm' with hold | hnew
    · exact Or.inl ⟨List.mem_of_mem_eraseIdx hold, hbase_no_tm tm' hold⟩
    · exact Or.inr hnew
  have hst_unchg : ∀ h',
      let s1 := unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
      let s0 := unifiedHostStateAt dep lookahead c u knobs w la h' k
      s1.pend = s0.pend ∧ s1.probes = s0.probes ∧ s1.sync = s0.sync
        ∧ (s0.ticking = true → s1.ticking = true) := by
    intro h'; by_cases hh : h' = tm.host
    · subst hh; rw [hst_dst]
      have ho : let st0 := if st.ticking then st else { st with epochStart := evH.reading }
          let o := unifiedStepOutcomeCore cfg up tm.host st0 evH.reading evH.obs
          o.state.pend = st0.pend ∧ o.state.probes = st0.probes ∧ o.state.sync = st0.sync := by
        dsimp only [unifiedStepOutcomeCore, evH, toHostEvent, toObs]
        unfold unifiedStepTimer; dsimp only
        by_cases hs : tm.host = cfg.sender
        · rw [ite_eq_left hs]; exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right hs]; exact ⟨rfl, rfl, rfl⟩
      exact ⟨hfields.2.2.2.2.2.2.1.trans (ho.1.trans hst0.1),
        hfields.1.trans (ho.2.1.trans hst0.2.1),
        hfields.2.2.2.2.1.trans (ho.2.2.trans hst0.2.2.2.2.2.1),
        fun _ => hfields.2.2.2.2.2.2.2⟩
    · rw [hst_other h' hh]; exact ⟨rfl, rfl, rfl, id⟩
  have hsender_upd :
      let stS1 := unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
      let stS0 := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
      (tm.host ≠ dep.sender ∧ stS1.edges = stS0.edges ∧ stS1.blue = stS0.blue
          ∧ stS1.blueRef = stS0.blueRef)
      ∨ (tm.host = dep.sender
          ∧ stS1.edges = freshEdges P.adaptTime ((w.clock dep.sender).read tm.time) stS0.edges
          ∧ stS1.blue = blindBlueSolve cfg P stS1.edges ((w.clock dep.sender).read tm.time)
          ∧ stS1.blueRef = (w.clock dep.sender).read tm.time) := by
    by_cases hs : tm.host = dep.sender
    · right
      have hstS1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
          = (unifiedStepHost Nat.floor Int.floor cfg up tm.host st evH).1 := by
        rw [← hs, hst_dst]
      have hstS0 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender k = st := by
        dsimp only [st]; rw [hs]
      rw [hstS1, hstS0, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1]
      dsimp only [unifiedStepOutcomeCore, evH, toHostEvent, toObs]
      unfold unifiedStepTimer; dsimp only
      have hs_cfg : tm.host = cfg.sender := hs
      rw [ite_eq_left hs_cfg, hst0.2.2.1, hs]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · left; rw [hst_other dep.sender (Ne.symm hs)]; exact ⟨hs, rfl, rfl, rfl⟩
  have htm_sender_le : tm.host = dep.sender →
      ∀ tm' ∈ (σ.states w la (k + 1)).timers, tm'.host = dep.sender →
        (w.clock dep.sender).read tm'.time ≤ (w.clock dep.sender).read tm.time + P.tick := by
    intro hs tm' htm' htmh'
    rw [hstep, hf_h.2.2] at htm'
    rcases List.mem_append.mp htm' with hold | hnew
    · exact absurd (htmh'.trans hs.symm) (hbase_no_tm tm' hold)
    · obtain ⟨c0, hc0, hmap⟩ := List.mem_filterMap.mp hnew
      split_ifs at hmap with hlt
      obtain ⟨t0, hta, heq⟩ := Option.map_eq_some_iff.mp hmap
      subst heq; dsimp only; rw [hs] at hta; rw [Clock.read_timeAt hta]
      have hc0_eq : c0 = nextTimer Int.floor P.tick ((w.clock dep.sender).read tm.time) := by
        dsimp only [σ, unifiedSolution] at hc0
        rw [List.map_append, List.map_singleton] at hc0
        unfold runUnifiedHostStep at hc0
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hc0
        change c0 ∈ [nextTimer Int.floor P.tick ((w.clock tm.host).read tm.time)] at hc0
        simp only [List.mem_singleton] at hc0
        rw [hc0, hs]
      rw [hc0_eq]; unfold nextTimer
      have hfl_le : ((⌊(w.clock dep.sender).read tm.time / P.tick⌋ : ℤ) : ℝ)
          ≤ (w.clock dep.sender).read tm.time / P.tick := Int.floor_le _
      have hm1 := mul_le_mul_of_nonneg_right hfl_le htick_pos.le
      rw [div_mul_cancel₀ _ htick_pos.ne'] at hm1
      push_cast; rw [add_mul, one_mul]; linarith
  have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs tm.host
    (csBase.views tm.host) ⟨(w.clock tm.host).read tm.time, .timer⟩
  have ho_audio_nil : (unifiedStepTimer cfg up tm.host
      (if st.ticking then st else { st with epochStart := (w.clock tm.host).read tm.time })
      ((w.clock tm.host).read tm.time)).audio = [] := by
    unfold unifiedStepTimer; dsimp only; split_ifs <;> rfl
  have hsends_ctrl : ((σ tm.host (csBase.views tm.host
      ++ [⟨(w.clock tm.host).read tm.time, .timer⟩])).sends.map fun x => (x.1, x.2.1)).Sublist
      (unifiedStepTimer cfg up tm.host
        (if st.ticking then st else { st with epochStart := (w.clock tm.host).read tm.time })
        ((w.clock tm.host).read tm.time)).ctrl := by
    dsimp only [unifiedStepOutcomeCore, toHostEvent, toObs] at hsends_sub
    have ha_nil : (if tm.host = cfg.sender then
        List.map (fun a : H × Msg H R ℝ × ℕ × ℕ => (a.1, a.2.1))
          (unifiedStepTimer cfg up tm.host
            (if st.ticking then st else { st with epochStart := (w.clock tm.host).read tm.time })
            ((w.clock tm.host).read tm.time)).audio
        else []) = [] := by
      rw [ho_audio_nil]; split_ifs <;> rfl
    change ((σ tm.host _).sends.map _).Sublist
      ((if tm.host = cfg.sender then
          List.map (fun a : H × Msg H R ℝ × ℕ × ℕ => (a.1, a.2.1))
            (unifiedStepTimer cfg up tm.host
              (if st.ticking then st else { st with epochStart := (w.clock tm.host).read tm.time })
              ((w.clock tm.host).read tm.time)).audio
        else []) ++ _) at hsends_sub
    rwa [ha_nil, List.nil_append] at hsends_sub
  have hsa := sendAll_inFlight_and_pongs dep lookahead c u knobs p la (n := k + 1)
    (csBase.observe w tm.host tm.time .timer) tm.host tm.time
    (csBase.held tm.host ∪
      (Observation.timer (H := H) (R := R) (Msg := Msg H R ℝ × CodedSend)).frames)
    (σ tm.host (csBase.views tm.host ++ [⟨(w.clock tm.host).read tm.time, .timer⟩])).sends
    (fun m' hm' => (ih.base.inFlight_causal m' hm').mono (Nat.le_succ k))
    (fun x hx q' tArr F hd => timer_sends_causal dep lookahead c u hk p la ih htk
      (fun hs => by
        rcases hsender_upd with ⟨hne, _⟩ | ⟨_, hed, _, _⟩
        · exact absurd hs hne
        · rw [hed, hs])
      (hsends_ctrl.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)) hd)
  have hfl_pongs_sub : ∀ orig h, ∃ extra : List ℝ,
      inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
        = inFlightPongTimes orig h cs.inFlight ++ extra
      ∧ extra.Sublist (if orig = tm.host then [(w.clock tm.host).read tm.time] else []) := by
    intro orig h; rw [hstep, hf_h.1]
    obtain ⟨ex, hex_eq, hex_sub⟩ := hsa.2 orig h
    refine ⟨ex, hex_eq, hex_sub.trans ?_⟩
    by_cases horig : orig = tm.host
    · subst horig; rw [ite_eq_left rfl, ite_eq_left rfl]
      set f2 : H × Msg H R ℝ → Option ℝ := fun y =>
        if y.1 = h then match y.2 with | .pong _ _ t3 => some t3 | _ => none else none
      have hfm_eq : ((σ tm.host (csBase.views tm.host
          ++ [⟨(w.clock tm.host).read tm.time, .timer⟩])).sends.filterMap (sendPongTime h))
          = ((σ tm.host (csBase.views tm.host
              ++ [⟨(w.clock tm.host).read tm.time, .timer⟩])).sends.map
                fun x => (x.1, x.2.1)).filterMap f2 := by
        rw [List.filterMap_map]; rfl
      rw [hfm_eq]
      refine (hsends_ctrl.filterMap f2).trans ?_
      unfold unifiedStepTimer; dsimp only; rw [hst0.1, hst0.2.1]
      by_cases hs : tm.host = cfg.sender
      · rw [ite_eq_left hs]
        refine timer_pongs_sublist_singleton (cfg := cfg) (h₀ := tm.host) (h := h)
          (pend := st.pend) (now := (w.clock tm.host).read tm.time) fun y hy t1 t2 t3 hp => ?_
        rcases List.mem_append.mp hy with h1 | h2
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1
          rw [← congrArg Prod.snd heq] at hp; cases hp
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
          rw [← congrArg Prod.snd heq] at hp; cases hp
      · rw [ite_eq_right hs]
        refine timer_pongs_sublist_singleton (cfg := cfg) (h₀ := tm.host) (h := h)
          (pend := st.pend) (now := (w.clock tm.host).read tm.time) fun y hy t1 t2 t3 hp => ?_
        have hif_true : ∀ (b : Bool) (l : List (H × Msg H R ℝ)),
            y ∈ (if b = true then l else []) → y ∈ l := fun b l h => by
          cases b <;> simp at h; exact h
        have hif_false : ∀ (Q : Prop) [Decidable Q] (l : List (H × Msg H R ℝ)),
            y ∈ (if Q then [] else l) → y ∈ l := fun Q _ l h => by
          by_cases hq : Q
          · rw [ite_eq_left hq] at h; exact absurd h List.not_mem_nil
          · rwa [ite_eq_right hq] at h
        rcases List.mem_append.mp hy with h12 | hfb
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1
            rw [← congrArg Prod.snd heq] at hp; cases hp
          · have h2' := hif_true _ _ h2
            obtain ⟨d, _, hd_eq⟩ := List.mem_filterMap.mp h2'
            by_cases hds : d = cfg.sender
            · rw [ite_eq_left hds] at hd_eq; cases hd_eq
            · rw [ite_eq_right hds] at hd_eq
              cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                  up.knobs.slopePenFrac up.base ((w.clock tm.host).read tm.time) (st.probes d) with
              | none => rw [hpe] at hd_eq; cases hd_eq
              | some e =>
                  rw [hpe] at hd_eq
                  simp only [Option.map_some, Option.some.injEq] at hd_eq
                  rw [← congrArg Prod.snd hd_eq] at hp; cases hp
        · have hfb' := hif_false _ _ hfb
          simp only [List.mem_singleton] at hfb'
          rw [congrArg Prod.snd hfb'] at hp; cases hp
    · rw [ite_eq_right horig, ite_eq_right horig]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only; intro h orig t1' t2' hp; rw [(hst_unchg h).1] at hp
    obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1' t2' hp
    exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig y hy; rw [(hst_unchg h).2.1] at hy
    obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig y hy; exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m' hm'; rw [hstep, hf_h.1] at hm'; exact hsa.1 m' hm'
  · dsimp only; intro u' v' e he
    rcases hsender_upd with ⟨hne_s, hed, _, _⟩ | ⟨hs, hed, _, _⟩
    · rw [hed] at he
      rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm_old⟩ | hind
      · refine Or.inl ⟨hu', hdir.mono (Nat.le_succ k), fun tm' htm' htmh' => ?_⟩
        rcases hnext_tm tm' htm' with ⟨hold, _⟩ | ⟨heq, _⟩
        · exact htm_old tm' hold htmh'
        · exact absurd (heq.symm.trans htmh') hne_s
      · exact Or.inr (hind.mono (Nat.le_succ k))
    · rw [hed] at he; unfold freshEdges at he
      obtain ⟨he_mem, he_fr⟩ := List.mem_filter.mp he
      simp only [decide_eq_true_eq] at he_fr
      rcases ih.base.sender_edges_causal u' v' e he_mem with ⟨hu', hdir, _⟩ | hind
      · refine Or.inl ⟨hu', hdir.mono (Nat.le_succ k), fun tm' htm' htmh' => ?_⟩
        have hle := htm_sender_le hs tm' htm' htmh'; linarith
      · exact Or.inr (hind.mono (Nat.le_succ k))
  · dsimp only
    rcases hsender_upd with ⟨hne_s, hed, hbl, hbr⟩ | ⟨hs, hed, hbl, hbr⟩
    · rw [hed, hbl, hbr]
      refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
      obtain ⟨j, hj, href, hedg, htm_old⟩ := ih.base.sender_blue_eq.2 hne
      refine ⟨j, Nat.lt_succ_of_lt hj, href, hedg, fun tm' htm' htmh' => ?_⟩
      rcases hnext_tm tm' htm' with ⟨hold, _⟩ | ⟨heq, _⟩
      · exact htm_old tm' hold htmh'
      · exact absurd (heq.symm.trans htmh') hne_s
    · refine ⟨by rw [hbl, hbr], fun _ => ?_⟩
      refine ⟨k, Nat.lt_succ_self k, by rw [hbr, htk], rfl, fun tm' htm' htmh' => ?_⟩
      have hle := htm_sender_le hs tm' htm' htmh'; rw [hbr]; linarith
  · dsimp only; intro h info' hh hs hr; rw [(hst_unchg h).2.2.1] at hs
    exact (ih.base.sync_ready h info' hh hs hr).mono (Nat.le_succ k)
  · dsimp only; intro h orig
    obtain ⟨ex, hex_eq, hex_sub⟩ := hfl_pongs_sub orig h
    rw [hex_eq, (hst_unchg h).2.1]
    have hih := ih.base.pong_grid_nodup h orig
    by_cases horig : orig = tm.host
    · subst horig; rw [ite_eq_left rfl] at hex_sub
      rcases List.sublist_singleton.mp hex_sub with rfl | rfl
      · rw [List.append_nil]
        refine ⟨hih.1, fun r hr => ⟨(hih.2 r hr).1, fun tm' htm' htmh' => ?_⟩⟩
        rcases hnext_tm tm' htm' with ⟨_, hne⟩ | ⟨_, hlt⟩
        · exact absurd htmh' hne
        · exact lt_trans ((hih.2 r hr).2 tm (List.getElem_mem hq) rfl) hlt
      · set old := inFlightPongTimes tm.host h cs.inFlight
          ++ ((unifiedHostStateAt dep lookahead c u knobs w la h k).probes tm.host).map
              EdgeObs.replySendTime
        have hperm : (inFlightPongTimes tm.host h cs.inFlight
            ++ [(w.clock tm.host).read tm.time]
            ++ ((unifiedHostStateAt dep lookahead c u knobs w la h k).probes tm.host).map
                EdgeObs.replySendTime).Perm
            ((w.clock tm.host).read tm.time :: old) := by
          dsimp only [old]; rw [List.append_assoc]
          have hp1 := (List.perm_append_comm (l₁ := inFlightPongTimes tm.host h cs.inFlight)
            (l₂ := [(w.clock tm.host).read tm.time])).append_right
              (((unifiedHostStateAt dep lookahead c u knobs w la h k).probes tm.host).map
                EdgeObs.replySendTime)
          simp
        have hnot_mem : (w.clock tm.host).read tm.time ∉ old := fun hmem => by
          dsimp only [old] at hmem
          exact lt_irrefl _ ((hih.2 _ hmem).2 tm (List.getElem_mem hq') rfl)
        have hnd_old : old.Nodup := by dsimp only [old]; exact hih.1
        refine ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot_mem, hnd_old⟩), fun r hr => ?_⟩
        rcases List.mem_cons.mp (hperm.subset hr) with rfl | hold_r
        · refine ⟨⟨z_tm, hz_tm⟩, fun tm' htm' htmh' => ?_⟩
          rcases hnext_tm tm' htm' with ⟨_, hne⟩ | ⟨_, hlt⟩
          · exact absurd htmh' hne
          · exact hlt
        · dsimp only [old] at hold_r
          refine ⟨(hih.2 r hold_r).1, fun tm' htm' htmh' => ?_⟩
          rcases hnext_tm tm' htm' with ⟨_, hne⟩ | ⟨_, hlt⟩
          · exact absurd htmh' hne
          · exact lt_trans ((hih.2 r hold_r).2 tm (List.getElem_mem hq') rfl) hlt
    · rw [ite_eq_right horig] at hex_sub
      have hex_nil : ex = [] := List.eq_nil_of_sublist_nil hex_sub
      rw [hex_nil, List.append_nil]
      refine ⟨hih.1, fun r hr => ⟨(hih.2 r hr).1, fun tm' htm' htmh' => ?_⟩⟩
      rcases hnext_tm tm' htm' with ⟨hold, _⟩ | ⟨heq, _⟩
      · exact (hih.2 r hr).2 tm' hold htmh'
      · exact absurd (htmh'.symm.trans heq) horig
  · intro m' hm'; rw [hstep, hf_h.1] at hm'
    exact sendAll_reached_le_arrival w tm.host tm.time _ _
      (csBase.observe w tm.host tm.time .timer)
      (fun m'' hm'' => ih.reached_le_arrival m'' hm'') m' hm'
  · dsimp only; intro h orig r hr
    obtain ⟨ex, hex_eq, hex_sub⟩ := hfl_pongs_sub orig h
    rw [hex_eq, (hst_unchg h).2.1] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact (ih.pong_le_now h orig r (List.mem_append_left _ h1a)).trans (hmono_clk orig)
      · have hmem_rhs := hex_sub.subset h1b
        by_cases horig : orig = tm.host
        · subst horig; rw [ite_eq_left rfl, List.mem_singleton] at hmem_rhs
          rw [hmem_rhs, htk]; exact hmono_clk tm.host
        · rw [ite_eq_right horig] at hmem_rhs; exact absurd hmem_rhs List.not_mem_nil
    · exact (ih.pong_le_now h orig r (List.mem_append_right _ h2)).trans (hmono_clk orig)
  · dsimp only; intro hne
    by_cases hs : tm.host = dep.sender
    · rw [← hs, hst_dst]; exact hfields.2.2.2.2.2.2.2
    · rw [hst_other dep.sender (Ne.symm hs)] at hne ⊢
      exact ih.sender_ticking_of_edges hne

/-! ## Section 2: Full induction `unifiedHostStateAt_causal_run_inv` -/

/-- Helper: every audio send emitted by `unifiedStepHanded` is a `.audio` message to a remote host
carrying `unifiedSyncFor cfg P st dst`. -/
private theorem unifiedStepHanded_sends_mem (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (reported : ℝ)
    {a : H × Msg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (unifiedStepHanded cfg up h st now frames reported).audio) :
    a.1 ∈ cfg.remotes ∧ ∃ s f cr tl fr,
      a.2.1 = Msg.audio s f cr tl fr (unifiedSyncFor cfg up.base st a.1) := by
  unfold unifiedStepHanded at ha; dsimp only at ha
  obtain ⟨dst, hdst, ha_in⟩ := List.mem_flatMap.mp ha
  split at ha_in
  · exact absurd ha_in List.not_mem_nil
  · rcases List.mem_cons.mp ha_in with rfl | hpar
    · exact ⟨hdst, _, _, _, _, _, rfl⟩
    · cases hpi : pacedParityIdx (up.base.fecK : ℕ) (min up.base.fecParities (st.fecPar dst))
          st.capCount with
      | none => rw [hpi] at hpar; exact absurd hpar List.not_mem_nil
      | some j =>
          rw [hpi] at hpar
          have hif_t : ∀ (b : Bool) (l : List (H × Msg H R ℝ × ℕ × ℕ)),
              a ∈ (if b = true then l else []) → a ∈ l := fun b l h => by
            cases b <;> simp at h; exact h
          have hpar' := hif_t _ _ hpar
          simp only [List.mem_singleton] at hpar'; subst hpar'
          exact ⟨hdst, _, _, _, _, _, rfl⟩

/-- **Unconditional run-level causal sync invariant (`unifiedHostStateAt_causal_run_inv`):**
at every step `n : ℕ` along `unifiedSolution.states` on `UnifiedWorld`, `CausalSyncRunInv` holds
for all hosts `h : H` and all in-flight packets, pending pings, probes, edges, Graph-BLUE solves,
and ready `SyncInfo` records. -/
theorem unifiedHostStateAt_causal_run_inv_ext (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    CausalSyncRunInvExt dep lookahead c u knobs p la n := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base
  induction n with
  | zero =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · dsimp only; intro _ _ _ _ h; cases h
      · dsimp only; intro _ _ _ h; cases h
      · dsimp only; intro _ h; cases h
      · dsimp only; intro _ _ _ h; cases h
      · dsimp only; refine ⟨?_, fun h => absurd rfl h⟩
        change (fun _ => (0, 0)) = blindBlueSolve cfg P [] 0
        exact (blindBlueSolve_nil cfg P 0).symm
      · dsimp only; intro _ _ _ h; cases h
      · dsimp only; intro _ _; exact ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
      · intro _ h; cases h
      · dsimp only; intro _ _ _ h; cases h
      · dsimp only; intro h; exact absurd rfl h
  | succ k ih =>
      set cs := σ.states w la k
      have hstep_eq : σ.states w la (k + 1) = cs.step σ w la := rfl
      cases he : earliest (cs.toState.key w) cs.toState.due with
      | none =>
          have hst_eq : σ.states w la (k + 1) = cs := by
            rw [hstep_eq]; unfold CodedState.step; rw [he]
          have hmono := σ.eventTime_mono w la (Nat.le_succ k)
          have hmono_clk : ∀ h', (w.clock h').read (σ.eventTime w la k)
              ≤ (w.clock h').read (σ.eventTime w la (k + 1)) := fun h' =>
            (w.clock h').strictMono.monotone hmono
          have hhs : ∀ h', unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
              = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' => by
            unfold unifiedHostStateAt; rw [hst_eq]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
          · dsimp only; intro h orig t1 t2 hp; rw [hhs h] at hp
            obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1 t2 hp
            exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono, h4, h5⟩
          · dsimp only; intro h orig y hy; rw [hhs h] at hy
            obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig y hy; exact ⟨hne, hcp.mono hmono⟩
          · dsimp only; intro m hm; rw [hst_eq] at hm
            exact (ih.base.inFlight_causal m hm).mono (Nat.le_succ k)
          · dsimp only; intro u' v' e he'; rw [hhs dep.sender] at he'
            rcases ih.base.sender_edges_causal u' v' e he' with ⟨hu', hd, ht⟩ | hi
            · exact Or.inl ⟨hu', hd.mono (Nat.le_succ k), fun tm hm =>
                ht tm (congrArg (fun s : CodedState H R (Msg H R ℝ) => s.timers) hst_eq ▸ hm)⟩
            · exact Or.inr (hi.mono (Nat.le_succ k))
          · dsimp only; rw [hhs dep.sender]
            refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
            obtain ⟨j, hj, hr, hed, ht⟩ := ih.base.sender_blue_eq.2 hne
            exact ⟨j, Nat.lt_succ_of_lt hj, hr, hed, fun tm hm =>
              ht tm (congrArg (fun s : CodedState H R (Msg H R ℝ) => s.timers) hst_eq ▸ hm)⟩
          · dsimp only; intro h info hh hs hr; rw [hhs h] at hs
            exact (ih.base.sync_ready h info hh hs hr).mono (Nat.le_succ k)
          · dsimp only; intro h orig; rw [hst_eq, hhs h]; exact ih.base.pong_grid_nodup h orig
          · intro m hm; rw [hst_eq] at hm; exact ih.reached_le_arrival m hm
          · dsimp only; intro h orig r hr; rw [hst_eq, hhs h] at hr
            exact (ih.pong_le_now h orig r hr).trans (hmono_clk orig)
          · dsimp only; intro hne; rw [hhs dep.sender] at hne ⊢
            exact ih.sender_ticking_of_edges hne
      | some ev =>
          have htk_ev : (cs.toState.key w ev).1 = σ.eventTime w la k := by
            unfold CodedSolution.eventTime; rw [he]
          cases ev with
          | handed b =>
              have htk_h : w.source.handed b = σ.eventTime w la k := htk_ev
              set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                .handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b)
              have hnext : σ.states w la (k + 1) = { cs.handle σ w la dep.sender
                  (w.source.handed b) obs with handedNext := b + 1 } := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; rfl
              have hf := handle_fields_sync σ w la cs dep.sender (w.source.handed b) obs
              refine causal_step_pure_host dep lookahead c u p la ih (obs := obs) (csBase := cs)
                rfl htk_h
                (by dsimp only [obs, toHostEvent, toObs]; intro h; cases h)
                (fun h' => by rw [hnext]; exact congrFun hf.2.1 h')
                (by rw [hnext]; exact hf.1) (fun _ h => h) (fun _ _ => rfl) rfl
                (by rw [hnext]) rfl
                (by dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]
                    unfold unifiedStepHanded; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
              dsimp only; intro x hx
              have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs dep.sender
                (cs.views dep.sender) ⟨(w.clock dep.sender).read (w.source.handed b), obs⟩
              have hmem := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
              dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem
              have hsc : dep.sender = (UnifiedConfig.ofDeployment dep).sender := rfl
              rw [ite_eq_left hsc, show (unifiedStepHanded _ _ _ _ _ _ _).ctrl = [] from rfl,
                List.append_nil] at hmem
              obtain ⟨a, ha_mem, ha_eq⟩ := List.mem_map.mp hmem
              obtain ⟨hdst_rem, s, f, cr, tl, fr, hmsg⟩ :=
                unifiedStepHanded_sends_mem _ _ _ _ _ _ _ ha_mem
              simp only [Prod.mk.injEq] at ha_eq
              have hst_eq : (runUnifiedHostStep Nat.floor Int.floor
                  (UnifiedConfig.ofDeployment dep)
                  (paramsOfDeployment dep lookahead c u knobs) dep.sender
                  ((cs.views dep.sender).map toHostEvent)).1
                  = unifiedHostStateAt dep lookahead c u knobs w la dep.sender k := rfl
              rw [hst_eq] at hmsg
              have hx1 : x.1 = a.1 := ha_eq.1.symm
              have hx2 : x.2.1 = Msg.audio s f cr tl fr
                  (unifiedSyncFor (UnifiedConfig.ofDeployment dep) P _ a.1) :=
                ha_eq.2.symm.trans hmsg
              have hne_dst : dep.sender ≠ a.1 := ((cfg_remotes_nodup_ne cfg).2 a.1 hdst_rem).symm
              refine ⟨fun _ _ _ hp => (by rw [hx2] at hp; cases hp), fun _ _ _ _ => ?_⟩
              refine ⟨by rw [hx1]; exact hne_dst, ?_⟩
              rw [hx2]; refine ⟨rfl, fun hri => ?_⟩
              rw [hx1]
              have hst0 := st0_causal_fields
                (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
                ((w.clock dep.sender).read (w.source.handed b))
              have hinv_b := ih.base.sender_blue_eq
              exact readySyncWitness_of_sender_blue dep lookahead c u knobs p la
                (hst0.2.2.2.1.trans (hinv_b.1.trans (by rw [hst0.2.2.1, hst0.2.2.2.2.1])))
                (fun hne => by
                  rw [hst0.2.2.1] at hne
                  obtain ⟨j, hj, hbr, hed, _⟩ := hinv_b.2 hne
                  exact ⟨j, Nat.lt_succ_of_lt hj, hst0.2.2.2.2.1.trans hbr,
                    hst0.2.2.1.trans hed⟩) hri
          | asked r b =>
              have htk_a : (w.speaker r).asked b = σ.eventTime w la k := htk_ev
              set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
              have hnext : σ.states w la (k + 1) = { cs.handle σ w la (dep.host r)
                  ((w.speaker r).asked b) obs with
                  askedNext := Function.update cs.askedNext r (b + 1) } := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; rfl
              have hf := handle_fields_sync σ w la cs (dep.host r) ((w.speaker r).asked b) obs
              refine causal_step_pure_host dep lookahead c u p la ih (obs := obs) (csBase := cs)
                rfl htk_a
                (by dsimp only [obs, toHostEvent, toObs]; intro h; cases h)
                (fun h' => by rw [hnext]; exact congrFun hf.2.1 h')
                (by rw [hnext]; exact hf.1) (fun _ h => h) (fun _ _ => rfl) rfl
                (by rw [hnext]) rfl
                (by dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]
                    unfold unifiedStepAsked; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
              dsimp only; intro x hx
              have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs (dep.host r)
                (cs.views (dep.host r)) ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), obs⟩
              have hmem := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
              dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem
              unfold unifiedStepAsked at hmem; dsimp only at hmem
              split_ifs at hmem <;> exact absurd hmem List.not_mem_nil
          | arrival q =>
              have hq : q < cs.inFlight.length := by
                have hmem := (earliest_spec _ _ _ he).1
                rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨q', hq', h⟩ | ⟨_, _, h⟩ <;>
                  cases h
                exact hq'
              have hstep_a : σ.states w la (k + 1)
                  = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
                      cs.inFlight[q].destination cs.inFlight[q].arrival
                      (.received cs.inFlight[q].origin cs.inFlight[q].contents
                        (cs.brought cs.inFlight[q])
                        ((w.clock cs.inFlight[q].destination).read cs.inFlight[q].reached)) := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]
                dsimp only; rw [List.getElem?_eq_getElem hq]
              have htk_a : cs.inFlight[q].arrival = σ.eventTime w la k := by
                rw [← htk_ev]; unfold CodedState.toState State.key
                dsimp only; rw [List.getElem?_eq_getElem hq]; rfl
              exact causal_step_arrival dep lookahead c u hk p la ih hq hstep_a htk_a
          | timer q =>
              have hq : q < cs.timers.length := by
                have hmem := (earliest_spec _ _ _ he).1
                rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨q', hq', h⟩ <;>
                  cases h
                exact hq'
              have hstep_t : σ.states w la (k + 1)
                  = ({ cs with timers := cs.timers.eraseIdx q }).handle σ w la
                      cs.timers[q].host cs.timers[q].time .timer := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]
                dsimp only; rw [List.getElem?_eq_getElem hq]
              have htk_t : cs.timers[q].time = σ.eventTime w la k := by
                rw [← htk_ev]; unfold CodedState.toState State.key
                dsimp only; rw [List.getElem?_eq_getElem hq]; rfl
              exact causal_step_timer dep lookahead c u hk p la ih hq hstep_t htk_t

theorem unifiedHostStateAt_causal_run_inv (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    CausalSyncRunInv dep lookahead c u knobs p la n :=
  (unifiedHostStateAt_causal_run_inv_ext dep lookahead c u hk p la n).base

/-! ## Section 3: Exact probe no-eviction & run-level Graph-BLUE sync error -/

/-- Helper: `unifiedStepOutcomeCore` preserves `probes` on every non-`.pong` event. -/
private theorem unifiedStepOutcomeCore_probes_eq_of_nonpong (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (obs : Obs H R ℝ)
    (hnp : ∀ mo mc mb ms, obs = .received mo mc mb ms → ∀ t1 t2 t3, mc ≠ .pong t1 t2 t3) :
    (unifiedStepOutcomeCore cfg up h st now obs).state.probes = st.probes := by
  unfold unifiedStepOutcomeCore
  cases obs with
  | handed _ _ => unfold unifiedStepHanded; rfl
  | asked _ _ _ => unfold unifiedStepAsked; rfl
  | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> rfl
  | received mo mc mb ms =>
      unfold unifiedStepReceived
      cases mc with
      | pong t1 t2 t3 => exact absurd rfl (hnp mo (.pong t1 t2 t3) mb ms rfl t1 t2 t3)
      | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> rfl
      | sync _ =>
          dsimp only; by_cases hs : h = cfg.sender
          · rw [ite_eq_left hs]
          · rw [ite_eq_right hs]; unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
      | audio _ _ _ _ _ _ =>
          dsimp only; by_cases hsk : h = cfg.sender ∨ mo ≠ cfg.sender
          · rw [ite_eq_left hsk]
          · rw [ite_eq_right hsk]; unfold unifiedReceiveAudio unifiedApplySync; dsimp only
            split_ifs <;> rfl
      | feedback _ _ _ =>
          dsimp only; by_cases hs : h = cfg.sender
          · rw [ite_eq_left hs]; unfold unifiedReceiveFeedback; dsimp only
          · rw [ite_eq_right hs]

/-- Helper: single-step probe retention at `h` for any probe `x` with `ch h t_{k+1} - P.adaptTime ≤
x.sendTime`, using `unified_kept_probes_length_le_probeCap` to prove ZERO probe eviction! -/
private theorem probes_mem_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {h orig : H} {k : ℕ} {x : EdgeObs ℝ}
    (hx_mem : x ∈ (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h k).probes
      orig)
    (hx_rec : ((unifiedWorld dep p).clock h).read
      ((unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
      - (paramsOfDeployment dep lookahead c u knobs).base.adaptTime ≤ x.sendTime) :
    x ∈ (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h (k + 1)).probes
      orig := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set cs := σ.states w la k
  have hinv_k := unifiedHostStateAt_causal_run_inv_ext dep lookahead c u hk p la k
  cases he : earliest (cs.toState.key w) cs.toState.due with
  | none =>
      have hst : σ.states w la (k + 1) = cs := by
        change cs.step σ w la = cs; unfold CodedState.step; rw [he]
      unfold unifiedHostStateAt; rw [hst]; exact hx_mem
  | some ev =>
      have htk_ev : (cs.toState.key w ev).1 = σ.eventTime w la k := by
        unfold CodedSolution.eventTime; rw [he]
      have hnon_pong : ∀ (h₀ : H) (t : Time) (obs : Observation H R (Msg H R ℝ × CodedSend)),
          (∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views h₀ (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩]) h') →
          (∀ m_o m_c m_b m_s, obs = .received m_o m_c m_b m_s →
            ∀ t1 t2 t3, m_c.1 ≠ .pong t1 t2 t3) →
          x ∈ (unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)).probes orig := by
        intro h₀ t obs hviews hnp
        by_cases hh : h = h₀
        · subst hh
          have hst1 : unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)
              = (unifiedStepHost Nat.floor Int.floor cfg up h
                  (unifiedHostStateAt dep lookahead c u knobs w la h k)
                  (toHostEvent ⟨(w.clock h).read t, obs⟩)).1 := by
            unfold unifiedHostStateAt; rw [hviews h, Function.update_self,
              List.map_append, List.map_singleton]
            unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hst1, (unifiedStepHost_state_fields cfg up h _ _).1]
          have hst0 := st0_causal_fields (unifiedHostStateAt dep lookahead c u knobs w la h k)
            ((w.clock h).read t)
          rw [unifiedStepOutcomeCore_probes_eq_of_nonpong]
          · dsimp only [toHostEvent]; rw [hst0.2.1]; exact hx_mem
          · intro mo mc mb ms heq t1 t2 t3 hm1
            cases obs with
            | handed _ _ | asked _ _ _ | timer => cases heq
            | received mo' mc' mb' ms' =>
                dsimp only [toHostEvent, toObs] at heq; cases heq
                exact hnp _ _ _ _ rfl t1 t2 t3 hm1
        · have heq : unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)
              = unifiedHostStateAt dep lookahead c u knobs w la h k := by
            unfold unifiedHostStateAt; rw [hviews h, Function.update_of_ne hh]
          rw [heq]; exact hx_mem
      cases ev with
      | handed b =>
          set obs : Observation H R (Msg H R ℝ × CodedSend) :=
            .handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b)
          have hnext : σ.states w la (k + 1) = { cs.handle σ w la dep.sender
              (w.source.handed b) obs with handedNext := b + 1 } := by
            change cs.step σ w la = _; unfold CodedState.step; rw [he]; rfl
          exact hnon_pong dep.sender (w.source.handed b) obs
            (fun h' => by rw [hnext]; exact congrFun (handle_fields_sync σ w la cs _ _ _).2.1 h')
            (fun _ _ _ _ h => by dsimp only [obs] at h; cases h)
      | asked r b =>
          set obs : Observation H R (Msg H R ℝ × CodedSend) :=
            .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
          have hnext : σ.states w la (k + 1) = { cs.handle σ w la (dep.host r)
              ((w.speaker r).asked b) obs with
              askedNext := Function.update cs.askedNext r (b + 1) } := by
            change cs.step σ w la = _; unfold CodedState.step; rw [he]; rfl
          exact hnon_pong (dep.host r) ((w.speaker r).asked b) obs
            (fun h' => by rw [hnext]; exact congrFun (handle_fields_sync σ w la cs _ _ _).2.1 h')
            (fun _ _ _ _ h => by dsimp only [obs] at h; cases h)
      | timer q =>
          have hq : q < cs.timers.length := by
            have hmem := (earliest_spec _ _ _ he).1
            rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨q', hq', h⟩ <;> cases h
            exact hq'
          have hnext : σ.states w la (k + 1)
              = ({ cs with timers := cs.timers.eraseIdx q }).handle σ w la
                  cs.timers[q].host cs.timers[q].time .timer := by
            change cs.step σ w la = _; unfold CodedState.step; rw [he]
            dsimp only; rw [List.getElem?_eq_getElem hq]
          exact hnon_pong cs.timers[q].host cs.timers[q].time .timer
            (fun h' => by rw [hnext]; exact congrFun (handle_fields_sync σ w la _ _ _ _).2.1 h')
            (fun _ _ _ _ h => by cases h)
      | arrival q =>
          have hq : q < cs.inFlight.length := by
            have hmem := (earliest_spec _ _ _ he).1
            rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨q', hq', h⟩ | ⟨_, _, h⟩ <;> cases h
            exact hq'
          set m := cs.inFlight[q]
          set obs : Observation H R (Msg H R ℝ × CodedSend) :=
            .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
          have hnext : σ.states w la (k + 1)
              = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
                  m.destination m.arrival obs := by
            change cs.step σ w la = _; unfold CodedState.step; rw [he]
            dsimp only; rw [List.getElem?_eq_getElem hq]
          have hviews : ∀ h', (σ.states w la (k + 1)).views h'
              = Function.update cs.views m.destination
                  (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' :=
            fun h' => by rw [hnext]; exact congrFun (handle_fields_sync σ w la _ _ _ _).2.1 h'
          cases hmc : m.contents.1 with
          | ping _ | edgeReport _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
              exact hnon_pong m.destination m.arrival obs hviews
                (fun _ _ _ _ heq t1 t2 t3 hp => by
                  dsimp only [obs] at heq; cases heq; rw [hmc] at hp; cases hp)
          | pong t1 t2 t3 =>
              by_cases hpair : h = m.destination ∧ orig = m.origin
              · obtain ⟨rfl, rfl⟩ := hpair
                have htk : m.arrival = σ.eventTime w la k := by
                  rw [← htk_ev]; unfold CodedState.toState State.key
                  dsimp only; rw [List.getElem?_eq_getElem hq]; rfl
                set st := unifiedHostStateAt dep lookahead c u knobs w la m.destination k
                set x_new : EdgeObs ℝ := ⟨t1, t2, t3, (w.clock m.destination).read m.reached⟩
                set kept := (st.probes m.origin ++ [x_new]).filter fun y =>
                  decide ((w.clock m.destination).read m.arrival - P.adaptTime ≤ y.sendTime)
                have hprb_eq : (unifiedHostStateAt dep lookahead c u knobs w la m.destination
                    (k + 1)).probes m.origin = kept.drop (kept.length - P.probeCap) := by
                  have hst1 : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
                      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination st
                          (toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩)).1 := by
                    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
                      List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                    rfl
                  have hst0 := st0_causal_fields st ((w.clock m.destination).read m.arrival)
                  rw [hst1, (unifiedStepHost_state_fields cfg up m.destination st _).1]
                  dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]; rw [hmc]
                  unfold unifiedStepReceived unifiedReceivePong; dsimp only; rw [hst0.2.1]
                  by_cases hs : m.destination = cfg.sender
                  · rw [ite_eq_left hs]
                    cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                      up.knobs.slopePenFrac up.base ((w.clock m.destination).read m.arrival) _ <;>
                      (dsimp only; exact Function.update_self ..)
                  · rw [ite_eq_right hs]; split_ifs <;> (dsimp only; exact Function.update_self ..)
                have hkept_len : kept.length ≤ P.probeCap := by
                  have hih_nd := hinv_k.base.pong_grid_nodup m.destination m.origin
                  have hm_caus := hinv_k.base.inFlight_causal m (List.getElem_mem hq)
                  have hm_rl := hinv_k.reached_le_arrival m (List.getElem_mem hq)
                  have hx_new_caus : CausalProbe (extractHyper p.1) (extractDyn p.2)
                      m.destination m.origin x_new m.arrival := by
                    have hm2 := hm_caus.2; rw [hmc] at hm2
                    obtain ⟨t₁, t₂, t₃, hf, h12, h23, hb, h34, hr1, hr2, hr3⟩ := hm2
                    exact ⟨⟨t₁, t₂, t₃, m.reached, hr1.symm, hr2.symm, hr3.symm, rfl, hf, hb⟩,
                      h12, h23, h34, hm_rl⟩
                  have ht3_inF : t3 ∈ inFlightPongTimes m.origin m.destination cs.inFlight := by
                    unfold inFlightPongTimes
                    refine List.mem_filterMap.mpr ⟨m, List.getElem_mem hq, ?_⟩
                    simp [hmc]
                  have ht3_not_prb : t3 ∉ (st.probes m.origin).map EdgeObs.replySendTime := by
                    have hdisj := List.nodup_append.mp hih_nd.1
                    exact fun hmem => hdisj.2.2 t3 ht3_inF t3 hmem rfl
                  have hnd_all : ((st.probes m.origin ++ [x_new]).map EdgeObs.replySendTime).Nodup
                      := by
                    rw [List.map_append, List.map_singleton]
                    exact List.nodup_append.mpr ⟨(List.nodup_append.mp hih_nd.1).2.1,
                      List.nodup_singleton _, fun a ha b hb => by
                        simp only [List.mem_singleton] at hb; subst hb
                        intro heq; exact ht3_not_prb (heq ▸ ha)⟩
                  have hnd_kept : (kept.map EdgeObs.replySendTime).Nodup :=
                    hnd_all.sublist (List.filter_sublist.map _)
                  refine unified_kept_probes_length_le_probeCap dep lookahead c u hk p
                    (h := m.destination) (orig := m.origin) (t_now := m.arrival) hnd_kept
                    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
                  · rcases List.mem_append.mp (List.mem_filter.mp hy).1 with hold | hnew
                    · exact htk ▸ (hinv_k.base.probes_causal m.destination m.origin y hold).2
                    · simp only [List.mem_singleton] at hnew; subst hnew; exact hx_new_caus
                  · have hf := (List.mem_filter.mp hy).2
                    simp only [decide_eq_true_eq] at hf; exact hf
                  · rcases List.mem_append.mp (List.mem_filter.mp hy).1 with hold | hnew
                    · exact (hih_nd.2 y.replySendTime (List.mem_append_right _
                        (List.mem_map.mpr ⟨y, hold, rfl⟩))).1
                    · simp only [List.mem_singleton] at hnew; subst hnew
                      exact (hih_nd.2 t3 (List.mem_append_left _ ht3_inF)).1
                rw [hprb_eq, Nat.sub_eq_zero_of_le hkept_len, List.drop_zero]
                exact List.mem_filter.mpr ⟨List.mem_append_left _ hx_mem,
                  by simp only [decide_eq_true_eq]; rw [htk]; exact hx_rec⟩
              · by_cases hh : h = m.destination
                · subst hh
                  have ho : orig ≠ m.origin := fun heq => hpair ⟨rfl, heq⟩
                  have hst1 : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
                      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
                          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k)
                          (toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩)).1 := by
                    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
                      List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                  have hst0 := st0_causal_fields
                    (unifiedHostStateAt dep lookahead c u knobs w la m.destination k)
                    ((w.clock m.destination).read m.arrival)
                  rw [hst1, (unifiedStepHost_state_fields cfg up m.destination _ _).1]
                  dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]; rw [hmc]
                  unfold unifiedStepReceived unifiedReceivePong; dsimp only; rw [hst0.2.1]
                  by_cases hs : m.destination = cfg.sender
                  · rw [ite_eq_left hs]
                    cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                      up.knobs.slopePenFrac up.base ((w.clock m.destination).read m.arrival) _ <;>
                      (dsimp only; rw [Function.update_of_ne ho]; exact hx_mem)
                  · rw [ite_eq_right hs]
                    split_ifs <;> (dsimp only; rw [Function.update_of_ne ho]; exact hx_mem)
                · have heq : unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)
                      = unifiedHostStateAt dep lookahead c u knobs w la h k := by
                    unfold unifiedHostStateAt; rw [hviews h, Function.update_of_ne hh]
                  rw [heq]; exact hx_mem

/-- **Exact probe no-eviction (`unifiedHostStateAt_probes_mem_of_pong`):**
if a probe `x` is in `(unifiedHostStateAt ... h k).probes orig` and stays within the `P.adaptTime`
recency window up to step `n ≥ k` (`ch h t_n - P.adaptTime ≤ x.sendTime`), then `x` is NEVER
evicted and remains in `(unifiedHostStateAt ... h n).probes orig`! -/
theorem unifiedHostStateAt_probes_mem_of_recent (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) {h orig : H} {k n : ℕ} {x : EdgeObs ℝ}
    (hkn : k ≤ n)
    (hx_mem : x ∈ (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h k).probes
      orig)
    (hx_rec : ((unifiedWorld dep p).clock h).read
      ((unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la n)
      - (paramsOfDeployment dep lookahead c u knobs).base.adaptTime ≤ x.sendTime) :
    x ∈ (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h n).probes orig := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  induction n, hkn using Nat.le_induction with
  | base => exact hx_mem
  | succ m hkm ih =>
      have hmono_m : (w.clock h).read (σ.eventTime w la m)
          ≤ (w.clock h).read (σ.eventTime w la (m + 1)) :=
        (w.clock h).strictMono.monotone (σ.eventTime_mono w la (Nat.le_succ m))
      exact probes_mem_step dep lookahead c u hk p la (ih (by linarith)) (by linarith)

/-- **Run-level Graph-BLUE & `unifiedOffsetFromSender` error theorem
(`unifiedHostStateAt_sync_offset_err_le`):**
for ANY remote host `h ≠ dep.sender` at step `n` with `stR.sync = some info` and
`info.ready = true`, given the sync witness time `t_k = σ.eventTime w la k_w` (`k_w < n`):
- if every direct edge `(dep.sender, v)` (`v ≠ dep.sender`) in `stS(k_w + 1).edges` is fresh (or
  connected from `dep.sender`),
- if the direct `(dep.sender, h)` edge has `e_sh.minRtt ≤ R_sh`,
- and if every direct edge `eo` computed by `dep.sender` with `eo.refTime ≥ cs t_k - 2 * adaptTime
  - tick` has `eo.minRtt ≤ max P.rttFloor R_all`,
then for ANY play time `t_play` with `|cs t_play - cs t_k| ≤ Δ_sync`,
`|A_aff| ≤ unifiedSyncAffErr P R_sh R_all Δ_sync` and `unifiedOffsetFromSender` is Lipschitz in
`outRead` with constant `2 * maxRelSkew / (1 - 2 * maxRelSkew)`! -/
theorem unifiedHostStateAt_sync_offset_err_le [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) {n : ℕ} {h : H} (hh : h ≠ dep.sender)
    {info : SyncInfo R ℝ} {t_play : Time} {R_sh R_all Δ_sync : ℝ}
    (hsync : (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h n).sync
      = some info)
    (hready : info.ready = true)
    (hwit_ok : ∀ (k_w : ℕ), k_w < n →
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let P := (paramsOfDeployment dep lookahead c u knobs).base
      let t_k := σ.eventTime w la k_w
      let edges_k := (unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k_w + 1)).edges
      let act := freshEdges P.adaptTime ((w.clock dep.sender).read t_k) edges_k
      info.refTime = (w.clock dep.sender).read t_k →
      (∀ v : H, Relation.ReflTransGen
          (fun u v => u ≠ v ∧ (edgeLookup act u v).isSome) dep.sender v)
        ∧ (∃ e_sh, edgeLookup act dep.sender h = some e_sh ∧ e_sh.minRtt ≤ R_sh)
        ∧ (∀ (v : H) (m : ℕ) (eo : EdgeEst ℝ), v ≠ dep.sender → m < k_w + 1 →
            unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac P
              ((w.clock dep.sender).read (σ.eventTime w la m))
              ((unifiedHostStateAt dep lookahead c u knobs w la dep.sender (m + 1)).probes v)
              = some eo →
            (w.clock dep.sender).read t_k - 2 * P.adaptTime - P.tick ≤ eo.refTime →
            eo.minRtt ≤ max P.rttFloor R_all)
        ∧ |(w.clock dep.sender).read t_play - (w.clock dep.sender).read t_k| ≤ Δ_sync) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    let stR := unifiedHostStateAt dep lookahead c u knobs w la h n
    let cs := (w.clock dep.sender).read
    let ch := (w.clock h).read
    let A_aff := unifiedOffsetFromSender cfg h stR (ch t_play) - (ch t_play - cs t_play)
    |A_aff| ≤ unifiedSyncAffErr (H := H) P R_sh R_all Δ_sync
      ∧ ∀ outRead : ℝ,
          |unifiedOffsetFromSender cfg h stR outRead - (ch t_play - cs t_play + A_aff)|
            ≤ (2 * maxRelSkew / (1 - 2 * maxRelSkew)) * |outRead - ch t_play| := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set θ := extractHyper p.1; set ω := extractDyn p.2
  set hreg := extractRegular p.1 p.2
  have hinv_n := unifiedHostStateAt_causal_run_inv dep lookahead c u hk p la n
  obtain ⟨k_w, hkw_lt, href, hoff⟩ := hinv_n.sync_ready h info hh hsync hready
  set t_k := σ.eventTime w la k_w
  set edges_k := (unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k_w + 1)).edges
  obtain ⟨hconn, hdir_sh, heo_all, hspan⟩ := hwit_ok k_w hkw_lt href
  have hinv_kw := unifiedHostStateAt_causal_run_inv dep lookahead c u hk p la (k_w + 1)
  have htick0 : 0 ≤ P.tick :=
    (deriveUnifiedParams_tick_pos Nat.floor Real.sqrt cfg lookahead
      (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos).le
  have hres := unifiedSyncOffsetErr_of_witness dep P θ ω hreg hh
    (t_k := t_k) (t_play := t_play) (edges_k := edges_k) (info := info)
    (stR := unifiedHostStateAt dep lookahead c u knobs w la h n)
    (R_sh := R_sh) (R_all := R_all) (Δ_sync := Δ_sync)
    hk.rttFloor_pos hk.adaptTime_pos.le htick0 hk.maxReplyLag_pos.le
    (unifiedHostStateAt_antisymmEdges dep lookahead c u knobs w la dep.sender (k_w + 1))
    (unifiedHostStateAt_edges_nodup dep lookahead c u knobs w la dep.sender (k_w + 1))
    hsync href hoff.1 hconn ?_ hdir_sh hspan
  · exact ⟨hres.2.1, hres.2.2⟩
  · intro u' v' e he_fr hne_uv
    obtain ⟨he_mem, he_rec⟩ := List.mem_filter.mp he_fr
    simp only [decide_eq_true_eq] at he_rec
    change PathSample.hostReading θ ω dep.sender t_k - e.refTime ≤ P.adaptTime at he_rec
    rcases hinv_kw.sender_edges_causal u' v' e he_mem with ⟨rfl, hdir, _⟩ | hind
    · obtain ⟨hcpe, k_e, hke_lt, _, _, href_le_ke⟩ := hdir
      have hke_le : k_e ≤ k_w := Nat.lt_succ_iff.mp hke_lt
      have hclk_le : PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_e)
          ≤ PathSample.hostReading θ ω dep.sender t_k :=
        (w.clock dep.sender).strictMono.monotone (σ.eventTime_mono w la hke_le)
      change e.refTime ≤ PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_e) at href_le_ke
      have hage : |PathSample.hostReading θ ω dep.sender t_k - e.refTime| ≤ P.adaptTime := by
        rw [abs_le]; constructor <;> linarith
      have herr := hcpe.2.2.2.2 t_k P.adaptTime hk.adaptTime_pos.le hage
      have hadd := directEdge_addErr_le_indirect P (R_all := R_all) hk.adaptTime_pos.le htick0
        hk.maxReplyLag_pos.le hk.rttFloor_pos.le
      have hmax : (Real.exp (2 * maxClockLogRate) / 2) * e.minRtt
          ≤ (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor e.minRtt :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have h2A : P.adaptTime + P.adaptTime + P.maxReplyLag / 2
          = 2 * P.adaptTime + P.maxReplyLag / 2 := by ring
      rw [h2A] at herr; linarith
    · obtain ⟨hu_ne, hv_ne, huv_ne, k_rx, hkrx_lt, e_raw, eo, hraw, hdir_eo, heo_fr, he_eq⟩ := hind
      have hkrx_le : k_rx ≤ k_w := Nat.lt_succ_iff.mp hkrx_lt
      have hrx_le : σ.eventTime w la k_rx ≤ t_k := σ.eventTime_mono w la hkrx_le
      obtain ⟨hpe_eo, k_eo, hkeo_lt, hpe_eq, _, _⟩ := hdir_eo
      have hrx_rec : PathSample.hostReading θ ω dep.sender t_k - P.adaptTime
          ≤ PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx) := by
        have h1 : e.refTime ≤ PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx) := by
          rw [he_eq]; exact min_le_left _ _
        linarith
      change PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx) - P.adaptTime - P.tick
        ≤ eo.refTime at heo_fr
      have heo_rtt : eo.minRtt ≤ max P.rttFloor R_all :=
        heo_all u' k_eo eo hu_ne (lt_trans hkeo_lt hkrx_lt) hpe_eq (by
          change PathSample.hostReading θ ω dep.sender t_k - 2 * P.adaptTime - P.tick ≤ eo.refTime
          linarith)
      have he_rec' : PathSample.hostReading θ ω dep.sender t_k - P.adaptTime
          ≤ min (PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx))
              (e_raw.refTime - eo.offsetAt
                (PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx))) := by
        rw [he_eq] at he_rec; dsimp only at he_rec
        change PathSample.hostReading θ ω dep.sender t_k
          - min (PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx))
              (e_raw.refTime - eo.offsetAt
                (PathSample.hostReading θ ω dep.sender (σ.eventTime w la k_rx)))
          ≤ P.adaptTime at he_rec
        linarith
      have hres_i := causalIndirectEdge_offset_err_le θ ω hreg dep P hk.adaptTime_pos.le htick0
        hrx_le hraw hpe_eo heo_fr heo_rtt he_rec'
      rw [he_eq]; exact hres_i

/-! ## Section 4: Remote `capRef` witness (`unifiedHostStateAt_capRef_witness`) -/

/-- Exact provenance predicate for a capture reference tuple `(ref, refRead, tgtLat)`:
it was produced at some kept capture block `b_ref` (handled at step `k_ref < n`) with
`ref = b_ref * dep.devBlockSize none`, `tgtLat = w.target ref`, `w.source.handed b_ref ≤ t_n`,
and `refRead = max (now - 2 * capBufDur) (min now rawCapRead)` where `rawCapRead` comes from
`deviceFilterWithSlow` on the exact `deviceRing` at block `b_ref`! -/
def CapRefWitness (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (ref : ℕ) (refRead tgtLat : ℝ) : Prop :=
  let w := unifiedWorld dep p
  let cfg := UnifiedConfig.ofDeployment dep
  let up := paramsOfDeployment dep lookahead c u knobs
  let σ := unifiedSolution dep lookahead c u knobs
  ∃ (b_ref : ℕ) (slowRing : List (ℕ × ℝ)) (prevEst : Option (DevEst ℝ)),
    w.source.kept b_ref = true
      ∧ ref = b_ref * dep.devBlockSize none
      ∧ tgtLat = w.target ref
      ∧ w.source.handed b_ref ≤ σ.eventTime w la n
      ∧ let now := (w.clock dep.sender).read (w.source.handed b_ref)
        let ring := deviceRing (2 * up.base.devWin)
          (fun i => (w.clock dep.sender).read (w.source.handed i))
          (unifiedCapSafeRep dep knobs w) b_ref
        let est? := (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors up.base.devWin
          up.capSlowStride (gateTol physRateBound up.base.devWin cfg.blockDur) cfg.blockDur
          ring slowRing).1.or prevEst
        let rawCapRead := match est? with
          | some e => e.readAt cfg.rate cfg.blockDur ref
          | none => (ref : ℝ) / cfg.rate
        refRead = max (now - 2 * cfg.capBufDur) (min now rawCapRead)

theorem CapRefWitness.mono {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {knobs : UnifiedKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {n₁ n₂ : ℕ}
    {ref : ℕ} {refRead tgtLat : ℝ}
    (h : CapRefWitness dep lookahead c u knobs p la n₁ ref refRead tgtLat) (hle : n₁ ≤ n₂) :
    CapRefWitness dep lookahead c u knobs p la n₂ ref refRead tgtLat := by
  obtain ⟨b, sr, pe, h1, h2, h3, h4, h5⟩ := h
  exact ⟨b, sr, pe, h1, h2, h3, h4.trans ((unifiedSolution dep lookahead c u knobs).eventTime_mono
    (unifiedWorld dep p) la hle), h5⟩

/-- Joint provenance invariant across `stS.cache`, in-flight `.audio` messages, and remote
`stR.capRef` records. -/
private structure CapRefRunInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  cache_ok :
    ∀ e ∈ (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la dep.sender n).cache,
      CapRefWitness dep lookahead c u knobs p la n e.2.1 e.2.2.1 e.2.2.2
  inFlight_ok :
    ∀ m ∈ ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la n).inFlight,
      ∀ seq first capRead tgtLat fr info,
        m.contents.1 = .audio seq first capRead tgtLat fr info →
        CapRefWitness dep lookahead c u knobs p la n first capRead tgtLat
  capRef_ok :
    ∀ h ref refRead tgtLat,
      (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h n).capRef
        = some (ref, refRead, tgtLat) →
      CapRefWitness dep lookahead c u knobs p la n ref refRead tgtLat

/-- Helper: `unifiedStepHanded` produces a `CapRefWitness` whenever `frames ≠ []`. -/
private theorem capRefWitness_of_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {k : ℕ}
    (_hb : (unifiedHostStateAt dep lookahead c u knobs
        (unifiedWorld dep p) la dep.sender k).capCount
      = ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la k).handedNext)
    (htk : (unifiedWorld dep p).source.handed
      ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la k).handedNext
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    (hkept : (unifiedWorld dep p).source.kept
      ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la k).handedNext
      = true) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let cs := (unifiedSolution dep lookahead c u knobs).states w la k
    let b := cs.handedNext
    let st := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
    let frames := (w.source.brings b).map fun n => (n, w.target n)
    let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
    let tgtLat := (frames.head?.map Prod.snd).getD st.lastTarget
    let now := (w.clock dep.sender).read (w.source.handed b)
    let safeReported := devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur)
      now (w.source.reported b)
    let safeRep := safeReported - ((first : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / cfg.rate
    let ring := pushBounded (2 * up.base.devWin) (b, now, safeRep) st.capRing
    let est? := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors up.base.devWin
      up.capSlowStride (gateTol physRateBound up.base.devWin cfg.blockDur) cfg.blockDur
      ring st.capSlowRing).1.or st.lastCapEst
    let rawCapRead := match est? with
      | some e => e.readAt cfg.rate cfg.blockDur first
      | none => (first : ℝ) / cfg.rate
    let capRead := max (now - 2 * cfg.capBufDur) (min now rawCapRead)
    CapRefWitness dep lookahead c u knobs p la (k + 1) first capRead tgtLat := by
  intro w cfg up cs b st frames first tgtLat now safeReported safeRep ring est? rawCapRead capRead
  have hBpos : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
  have hbrings : w.source.brings b
      = List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) := by
    rw [CaptureDevice.brings_of_kept hkept]; unfold CaptureDevice.block
    have hf : ∀ n, w.source.first n = n * dep.devBlockSize none := fun _ => rfl
    rw [hf, hf, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hhead : frames.head? = some (b * dep.devBlockSize none, w.target (b * dep.devBlockSize none))
      := by
    dsimp only [frames]; rw [hbrings]
    cases hB : dep.devBlockSize none with
    | zero => omega
    | succ B' => simp [List.range']
  have hfirst : first = b * dep.devBlockSize none := by dsimp only [first]; rw [hhead]; rfl
  have htgt : tgtLat = w.target first := by dsimp only [tgtLat]; rw [hhead, hfirst]; rfl
  have hsafe : safeRep = unifiedCapSafeRep dep knobs w b := by
    dsimp only [safeRep, safeReported]; rw [hfirst]
    have hcb : cfg.capBlock = dep.devBlockSize none :=
      Nat.max_eq_right (dep.devBlockSize_pos none)
    have hbd : cfg.blockDur = (dep.devBlockSize none : ℝ) / dep.rate := by
      unfold UnifiedConfig.blockDur; rw [hcb]; rfl
    rw [hcb, sub_self, zero_div, sub_zero, hbd]; rfl
  have hring : ring = deviceRing (2 * up.base.devWin)
      (fun i => (w.clock dep.sender).read (w.source.handed i))
      (unifiedCapSafeRep dep knobs w) b := by
    have hdr := (unifiedHostStateAt_devRings_exact dep lookahead c u knobs p la k).2.1
    dsimp only [ring]; rw [hsafe, hdr]
    by_cases hb0 : b = 0
    · have hb0' : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la
          k).handedNext = 0 := hb0
      dsimp only [now]; rw [hb0, hb0', ite_eq_left rfl]
      have hcap : 1 ≤ 2 * up.base.devWin := by
        have : 1 ≤ up.base.devWin := by
          dsimp only [up, paramsOfDeployment, deriveUnifiedParams]; omega
        omega
      exact pushBounded_deviceRing_zero hcap
        (fun i => (w.clock dep.sender).read (w.source.handed i))
        (unifiedCapSafeRep dep knobs w)
    · have hb0' : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la
          k).handedNext ≠ 0 := hb0
      rw [ite_eq_right hb0']
      have hsub : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
      have hstep_dr := pushBounded_deviceRing (2 * up.base.devWin)
        (fun i => (w.clock dep.sender).read (w.source.handed i))
        (unifiedCapSafeRep dep knobs w) (b - 1)
      rwa [hsub] at hstep_dr
  refine ⟨b, st.capSlowRing, st.lastCapEst, hkept, hfirst, htgt,
    htk.le.trans ((unifiedSolution dep lookahead c u knobs).eventTime_mono w la
      (Nat.le_succ k)), ?_⟩
  dsimp only [capRead, rawCapRead, est?]; rw [hring, hfirst]; rfl

/-- Helper: `unifiedStepHost` state fields for `cache` and `capRef`. -/
private theorem unifiedStepHost_cache_capRef (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1
    let st0 := if st.ticking then st else { st with epochStart := ev.reading }
    let o := unifiedStepOutcomeCore cfg up h st0 ev.reading ev.obs
    st'.cache = o.state.cache ∧ st'.capRef = o.state.capRef := by
  unfold unifiedStepHost unifiedStepOutcomeCore
  cases ev with | mk _ obs => cases obs <;> exact ⟨rfl, rfl⟩

/-- Helper: `unifiedStepReceived` leaves `cache` unchanged for every message kind. -/
private theorem unifiedStepReceived_cache_eq (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (orig : H) (contents : Msg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) :
    (unifiedStepReceived cfg up h st now orig contents brought stamp).state.cache = st.cache := by
  unfold unifiedStepReceived
  cases contents with
  | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> rfl
  | pong _ _ _ =>
      dsimp only [unifiedReceivePong]; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]
        cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
          up.base now _ <;> rfl
      · rw [ite_eq_right hs]; split_ifs <;> rfl
  | sync _ =>
      dsimp only; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs]; unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
  | audio _ _ _ _ _ _ =>
      dsimp only; by_cases hsk : h = cfg.sender ∨ orig ≠ cfg.sender
      · rw [ite_eq_left hsk]
      · rw [ite_eq_right hsk]; unfold unifiedReceiveAudio unifiedApplySync; dsimp only
        split_ifs <;> rfl
  | feedback _ _ _ =>
      dsimp only; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; unfold unifiedReceiveFeedback; dsimp only
      · rw [ite_eq_right hs]

/-- Helper: `unifiedStepReceived` preserves `capRef` unless receiving `.audio` at a non-sender,
in which case `capRef` is either unchanged or set to `some (first, capRead, tgtLat)`. -/
private theorem unifiedStepReceived_capRef_mem (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (orig : H) (contents : Msg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) {ref : ℕ} {cr tl : ℝ}
    (hcr : (unifiedStepReceived cfg up h st now orig contents brought stamp).state.capRef
      = some (ref, cr, tl)) :
    st.capRef = some (ref, cr, tl)
      ∨ ∃ seq fr info, contents = .audio seq ref cr tl fr info := by
  unfold unifiedStepReceived at hcr
  cases contents with
  | ping _ | edgeReport _ _ =>
      dsimp only at hcr; split_ifs at hcr <;> exact Or.inl hcr
  | pong _ _ _ =>
      dsimp only [unifiedReceivePong] at hcr; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs] at hcr
        cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
          up.base now _ with
        | none => rw [hpe] at hcr; exact Or.inl hcr
        | some e => rw [hpe] at hcr; exact Or.inl hcr
      · rw [ite_eq_right hs] at hcr; split_ifs at hcr <;> exact Or.inl hcr
  | sync _ =>
      dsimp only at hcr; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs] at hcr; exact Or.inl hcr
      · rw [ite_eq_right hs] at hcr; unfold unifiedApplySync at hcr; dsimp only at hcr
        split_ifs at hcr <;> exact Or.inl hcr
  | feedback _ _ _ =>
      dsimp only at hcr; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs] at hcr; unfold unifiedReceiveFeedback at hcr
        dsimp only at hcr; exact Or.inl hcr
      · rw [ite_eq_right hs] at hcr; exact Or.inl hcr
  | audio seq first capRead tgtLat fr info =>
      dsimp only at hcr; by_cases hsk : h = cfg.sender ∨ orig ≠ cfg.sender
      · rw [ite_eq_left hsk] at hcr; exact Or.inl hcr
      · rw [ite_eq_right hsk] at hcr; unfold unifiedReceiveAudio at hcr; dsimp only at hcr
        have hif_cr : ∀ (b : Bool) (s : UnifiedState H R ℝ),
            (if b = true then some (first, capRead, tgtLat) else s.capRef) = some (ref, cr, tl) →
            (first = ref ∧ capRead = cr ∧ tgtLat = tl) ∨ s.capRef = some (ref, cr, tl) := by
          intro b s h; cases b with
          | true =>
              rw [ite_eq_left rfl] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              exact Or.inl ⟨h.1, h.2.1, h.2.2⟩
          | false => rw [ite_eq_right (by decide)] at h; exact Or.inr h
        rcases hif_cr _ _ hcr with ⟨rfl, rfl, rfl⟩ | hold
        · exact Or.inr ⟨seq, fr, info, rfl⟩
        · unfold unifiedApplySync at hold; dsimp only at hold
          split_ifs at hold <;> exact Or.inl hold

/-- Helper: any `.audio` send emitted by `unifiedStepReceived` comes from a `.feedback` message
at `cfg.sender` and carries `(first, capRead, tgtLat)` from some entry `e ∈ st.cache`. -/
private theorem unifiedStepReceived_audio_send_mem (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (orig : H) (contents : Msg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) {dst : H} {seq first : ℕ} {cr tl : ℝ} {fr : Bool}
    {info : SyncInfo R ℝ}
    (hm : (dst, Msg.audio seq first cr tl fr info)
      ∈ (if h = cfg.sender then
          (unifiedStepReceived cfg up h st now orig contents brought stamp).audio.map
            fun a => (a.1, a.2.1)
        else [])
        ++ (unifiedStepReceived cfg up h st now orig contents brought stamp).ctrl) :
    h = cfg.sender ∧ ∃ e ∈ st.cache, e.2.1 = first ∧ e.2.2.1 = cr ∧ e.2.2.2 = tl := by
  unfold unifiedStepReceived at hm
  cases contents with
  | ping _ | sync _ =>
      dsimp only at hm; split_ifs at hm <;> exact absurd hm List.not_mem_nil
  | edgeReport _ _ =>
      dsimp only at hm
      have hnil : ∀ (b : Prop) [Decidable b] (s1 s2 : UnifiedState H R ℝ),
          ((if h = cfg.sender then
              (if b then (⟨s1, [], [], []⟩ : UnifiedOutcome H R ℝ) else ⟨s2, [], [], []⟩).audio.map
                fun a => (a.1, a.2.1)
            else [])
            ++ (if b then (⟨s1, [], [], []⟩ : UnifiedOutcome H R ℝ) else ⟨s2, [], [], []⟩).ctrl)
            = [] := fun b _ s1 s2 => by split_ifs <;> rfl
      rw [hnil] at hm; exact absurd hm List.not_mem_nil
  | pong _ _ _ =>
      dsimp only [unifiedReceivePong] at hm; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs, ite_eq_left hs, List.map_nil, List.nil_append] at hm
        cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
          up.base now _ with
        | none => rw [hpe] at hm; exact absurd hm List.not_mem_nil
        | some e =>
            rw [hpe] at hm; dsimp only at hm; split at hm
            · simp only [List.mem_singleton, Prod.mk.injEq] at hm; cases hm.2
            · exact absurd hm List.not_mem_nil
      · rw [ite_eq_right hs, ite_eq_right hs, List.nil_append] at hm
        exact absurd hm List.not_mem_nil
  | audio s1 f1 c1 t1 r1 i1 =>
      dsimp only at hm; by_cases hsk : h = cfg.sender ∨ orig ≠ cfg.sender
      · rw [ite_eq_left hsk] at hm; split_ifs at hm <;> exact absurd hm List.not_mem_nil
      · rw [ite_eq_right hsk] at hm
        have hne : h ≠ cfg.sender := fun heq => hsk (Or.inl heq)
        rw [ite_eq_right hne, List.nil_append] at hm
        unfold unifiedReceiveAudio at hm; dsimp only at hm; split at hm
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm; cases hm.2
        · exact absurd hm List.not_mem_nil
  | feedback fbEpoch missing stats =>
      dsimp only at hm; by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs, ite_eq_left hs, List.append_nil] at hm
        obtain ⟨a, ha_mem, ha_eq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at ha_eq
        refine ⟨hs, ?_⟩
        have hfold : ∀ (step : (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) → ℕ →
            (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))),
            (∀ acc s z, z ∈ (step acc s).1 → z ∈ acc.1
              ∨ (∀ s' f' c' t' r' i', z.2.1 = .audio s' f' c' t' r' i' →
                  ∃ e ∈ st.cache, e.2.1 = f' ∧ e.2.2.1 = c' ∧ e.2.2.2 = t')) →
            ∀ (qs : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
              (∀ z ∈ acc.1, ∀ s' f' c' t' r' i', z.2.1 = .audio s' f' c' t' r' i' →
                ∃ e ∈ st.cache, e.2.1 = f' ∧ e.2.2.1 = c' ∧ e.2.2.2 = t') →
              ∀ z ∈ (qs.foldl step acc).1,
                ∀ s' f' c' t' r' i', z.2.1 = .audio s' f' c' t' r' i' →
                  ∃ e ∈ st.cache, e.2.1 = f' ∧ e.2.2.1 = c' ∧ e.2.2.2 = t' := by
          intro step hst_s qs; induction qs with
          | nil => intro acc hacc; exact hacc
          | cons s0 ss ihs =>
              intro acc hacc; rw [List.foldl_cons]
              refine ihs _ fun z hz => ?_
              rcases hst_s acc s0 z hz with h1 | h2
              · exact hacc z h1
              · exact h2
        unfold unifiedReceiveFeedback at ha_mem; dsimp only at ha_mem
        split at ha_mem
        · exact hfold _ (fun acc s z hz => by
            split at hz
            · cases hfd : st.cache.find? _ with
              | none => rw [hfd] at hz; exact Or.inl hz
              | some e =>
                  rw [hfd] at hz; rcases List.mem_append.mp hz with h1 | h2
                  · exact Or.inl h1
                  · simp only [List.mem_singleton] at h2; subst h2
                    right; intro s' f' c' t' r' i' heq
                    simp only [Msg.audio.injEq] at heq
                    exact ⟨e, List.mem_of_find?_eq_some hfd, heq.2.1, heq.2.2.1, heq.2.2.2.1⟩
            · exact Or.inl hz) _ ([], _) (fun _ h => absurd h List.not_mem_nil)
              a ha_mem _ _ _ _ _ _ ha_eq.2
        · dsimp only at ha_mem; exact absurd ha_mem List.not_mem_nil
      · rw [ite_eq_right hs, ite_eq_right hs, List.append_nil] at hm
        exact absurd hm List.not_mem_nil

/-- Helper: `unifiedStepTimer` never emits a `.audio` message. -/
private theorem unifiedStepTimer_no_audio (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (now : ℝ) {dst : H} {seq first : ℕ} {cr tl : ℝ}
    {fr : Bool} {info : SyncInfo R ℝ}
    (hm : (dst, Msg.audio seq first cr tl fr info)
      ∈ (if h = cfg.sender then
          (unifiedStepTimer cfg up h st now).audio.map fun a => (a.1, a.2.1)
        else [])
        ++ (unifiedStepTimer cfg up h st now).ctrl) : False := by
  unfold unifiedStepTimer at hm; dsimp only at hm
  have hif_true : ∀ (b : Bool) (l : List (H × Msg H R ℝ)),
      (dst, Msg.audio seq first cr tl fr info) ∈ (if b = true then l else []) →
      (dst, Msg.audio seq first cr tl fr info) ∈ l := fun b l h => by cases b <;> simp at h; exact h
  have hif_false : ∀ (Q : Prop) [Decidable Q] (l : List (H × Msg H R ℝ)),
      (dst, Msg.audio seq first cr tl fr info) ∈ (if Q then [] else l) →
      (dst, Msg.audio seq first cr tl fr info) ∈ l := fun Q _ l h => by
    by_cases hq : Q
    · rw [ite_eq_left hq] at h; exact absurd h List.not_mem_nil
    · rwa [ite_eq_right hq] at h
  have hpong_no : ((dst, Msg.audio seq first cr tl fr info) : H × Msg H R ℝ)
      ∉ (cfg.peers h).filterMap (fun d => (st.pend d).map fun y => (d, Msg.pong y.1 y.2 now)) := by
    intro hp; obtain ⟨d, _, hd_eq⟩ := List.mem_filterMap.mp hp
    cases hpd : st.pend d with
    | none => rw [hpd] at hd_eq; cases hd_eq
    | some y =>
        rw [hpd] at hd_eq; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd_eq
        cases hd_eq.2
  by_cases hs : h = cfg.sender
  · rw [ite_eq_left hs, ite_eq_left hs, List.map_nil, List.nil_append] at hm
    rcases List.mem_append.mp hm with h12 | hpong
    · rcases List.mem_append.mp h12 with h1' | h2'
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1'; simp only [Prod.mk.injEq] at heq; cases heq.2
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2'; simp only [Prod.mk.injEq] at heq; cases heq.2
    · exact hpong_no hpong
  · rw [ite_eq_right hs, ite_eq_right hs, List.nil_append] at hm
    rcases List.mem_append.mp hm with h123 | hpong
    · rcases List.mem_append.mp h123 with h12 | hfb
      · rcases List.mem_append.mp h12 with h1' | h2'
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1'; simp only [Prod.mk.injEq] at heq; cases heq.2
        · have h2'' := hif_true _ _ h2'
          obtain ⟨d, _, hd_eq⟩ := List.mem_filterMap.mp h2''
          by_cases hds : d = cfg.sender
          · rw [ite_eq_left hds] at hd_eq; cases hd_eq
          · rw [ite_eq_right hds] at hd_eq
            cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base now (st.probes d) with
            | none => rw [hpe] at hd_eq; cases hd_eq
            | some e =>
                rw [hpe] at hd_eq
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd_eq
                cases hd_eq.2
      · have hfb' := hif_false _ _ hfb
        simp only [List.mem_singleton, Prod.mk.injEq] at hfb'; cases hfb'.2
    · exact hpong_no hpong

/-- Helper: `CapRefRunInv` holds unconditionally at every step `n : ℕ`. -/
private theorem unifiedHostStateAt_capRef_run_inv (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    CapRefRunInv dep lookahead c u knobs p la n := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  have hsendAll_ok : ∀ (s : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time) (held : Finset ℕ)
      (l : List (H × Msg H R ℝ × CodedSend)) (k' : ℕ),
      (∀ m ∈ s.inFlight, ∀ seq first capRead tgtLat fr info,
        m.contents.1 = .audio seq first capRead tgtLat fr info →
        CapRefWitness dep lookahead c u knobs p la k' first capRead tgtLat) →
      (∀ x ∈ l, ∀ seq first capRead tgtLat fr info,
        x.2.1 = .audio seq first capRead tgtLat fr info →
        CapRefWitness dep lookahead c u knobs p la k' first capRead tgtLat) →
      ∀ m ∈ (s.sendAll w h₀ t held l).inFlight, ∀ seq first capRead tgtLat fr info,
        m.contents.1 = .audio seq first capRead tgtLat fr info →
        CapRefWitness dep lookahead c u knobs p la k' first capRead tgtLat := by
    intro s h₀ t held l k' hs hl
    unfold CodedState.sendAll
    induction l generalizing s with
    | nil => exact hs
    | cons a tl ih =>
        rw [List.foldl_cons]
        refine ih _ (fun m hm seq first cr tl' fr info hm1 => ?_)
          (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        unfold CodedState.send at hm
        cases hd : w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) with
        | none => rw [hd] at hm; exact hs m hm seq first cr tl' fr info hm1
        | some tArr =>
            rw [hd] at hm; simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with h1 | rfl
            · exact hs m h1 seq first cr tl' fr info hm1
            · exact hl a List.mem_cons_self seq first cr tl' fr info hm1
  induction n with
  | zero =>
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun _ _ _ _ h => (by cases h)⟩
  | succ k ih =>
      set cs := σ.states w la k
      have hstep_eq : σ.states w la (k + 1) = cs.step σ w la := rfl
      cases he : earliest (cs.toState.key w) cs.toState.due with
      | none =>
          have hst_eq : σ.states w la (k + 1) = cs := by
            rw [hstep_eq]; unfold CodedState.step; rw [he]
          have hhs : ∀ h', unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
              = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' => by
            unfold unifiedHostStateAt; rw [hst_eq]
          exact ⟨fun e he' => (ih.cache_ok e (by rwa [← hhs dep.sender])).mono (Nat.le_succ k),
            fun m hm s f cr tl fr info hm1 =>
              (ih.inFlight_ok m
                (congrArg (fun s : CodedState H R (Msg H R ℝ) => s.inFlight) hst_eq ▸ hm)
                s f cr tl fr info hm1).mono (Nat.le_succ k),
            fun h r cr tl hr => (ih.capRef_ok h r cr tl (by rwa [← hhs h])).mono (Nat.le_succ k)⟩
      | some ev =>
          have htk_ev : (cs.toState.key w ev).1 = σ.eventTime w la k := by
            unfold CodedSolution.eventTime; rw [he]
          cases ev with
          | handed b =>
              have hb_eq : b = cs.handedNext := by
                have hmem := (earliest_spec _ _ _ he).1
                rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
                rfl
              subst hb_eq
              set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                .handed ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
                  (w.source.reported cs.handedNext)
              have hnext : σ.states w la (k + 1) = { cs.handle σ w la dep.sender
                  (w.source.handed cs.handedNext) obs with handedNext := cs.handedNext + 1 } := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; rfl
              have hf := handle_fields_sync σ w la cs dep.sender (w.source.handed cs.handedNext) obs
              have hviews : ∀ h', (σ.states w la (k + 1)).views h'
                  = Function.update cs.views dep.sender (cs.views dep.sender
                      ++ [⟨(w.clock dep.sender).read (w.source.handed cs.handedNext), obs⟩]) h' :=
                fun h' => by rw [hnext]; exact congrFun hf.2.1 h'
              have hcc : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).capCount
                  = cs.handedNext :=
                (unifiedHostStateAt_devRings_exact dep lookahead c u knobs p la k).1
              have hst_s : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
                  = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                      (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
                      (toHostEvent ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext),
                        obs⟩)).1 := by
                unfold unifiedHostStateAt; rw [hviews dep.sender, Function.update_self,
                  List.map_append, List.map_singleton]
                unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              have hst0_eq : ∀ (st : UnifiedState H R ℝ) (now : ℝ),
                  let st0 := if st.ticking then st else { st with epochStart := now }
                  st0.cache = st.cache ∧ st0.capRef = st.capRef ∧ st0.capCount = st.capCount
                    ∧ st0.capRing = st.capRing ∧ st0.capSlowRing = st.capSlowRing
                    ∧ st0.lastCapEst = st.lastCapEst ∧ st0.lastTarget = st.lastTarget :=
                fun st now => by split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hkept_of_ne : ((w.source.brings cs.handedNext).map
                  fun n => (n, w.target n)).isEmpty = false →
                  w.source.kept cs.handedNext = true := fun hne => by
                by_contra hnk
                have hkf : w.source.kept cs.handedNext = false := Bool.eq_false_iff.mpr hnk
                have hbr : w.source.brings cs.handedNext = [] := by
                  change (if w.source.kept cs.handedNext = true then _ else _) = []
                  rw [ite_eq_right (by rw [hkf]; decide)]
                rw [hbr] at hne; cases hne
              refine ⟨?_, ?_, ?_⟩
              · intro e he_mem
                rw [hst_s, (unifiedStepHost_cache_capRef cfg up dep.sender _ _).1] at he_mem
                dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at he_mem
                unfold unifiedStepHanded at he_mem; dsimp only at he_mem
                have h0 := hst0_eq (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
                  ((w.clock dep.sender).read (w.source.handed cs.handedNext))
                rw [h0.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
                  hcc] at he_mem
                cases hne : ((w.source.brings cs.handedNext).map
                    fun n => (n, w.target n)).isEmpty with
                | true =>
                    rw [hne, ite_eq_left rfl] at he_mem
                    exact (ih.cache_ok e he_mem).mono (Nat.le_succ k)
                | false =>
                    rw [hne, ite_eq_right (by decide)] at he_mem
                    have hmem_pb : ∀ {α : Type} (cap : ℕ) (x : α) (xs : List α) (z : α),
                        z ∈ pushBounded cap x xs → z ∈ xs ∨ z = x := by
                      intro α cap x xs z hz; unfold pushBounded at hz
                      rcases List.mem_append.mp (List.mem_of_mem_drop hz) with h1 | h2
                      · exact Or.inl h1
                      · exact Or.inr (List.mem_singleton.mp h2)
                    rcases hmem_pb _ _ _ e he_mem with hold | rfl
                    · exact (ih.cache_ok e hold).mono (Nat.le_succ k)
                    · dsimp only
                      convert capRefWitness_of_handed dep lookahead c u knobs p la hcc htk_ev
                        (hkept_of_ne hne)
                      dsimp only [w, σ, cfg, up, cs]
                      split <;> (rename_i h_est; rw [h_est])
              · intro m hm seq first cr tl fr info hm1
                rw [hnext] at hm; dsimp only at hm; rw [hf.1] at hm
                refine hsendAll_ok (cs.observe w dep.sender (w.source.handed cs.handedNext) obs)
                  dep.sender (w.source.handed cs.handedNext) (cs.held dep.sender ∪ obs.frames)
                  _ (k + 1)
                  (fun m' hm' s' f' cr' tl' fr' i' h1 =>
                    (ih.inFlight_ok m' hm' s' f' cr' tl' fr' i' h1).mono (Nat.le_succ k))
                  (fun x hx s' f' cr' tl' fr' i' h1 => ?_) m hm seq first cr tl fr info hm1
                have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs dep.sender
                  (cs.views dep.sender)
                  ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext), obs⟩
                have hmem := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
                dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem
                have hsc : dep.sender = (UnifiedConfig.ofDeployment dep).sender := rfl
                rw [ite_eq_left hsc, show (unifiedStepHanded _ _ _ _ _ _ _).ctrl = [] from rfl,
                  List.append_nil] at hmem
                obtain ⟨a, ha_mem, ha_eq⟩ := List.mem_map.mp hmem
                simp only [Prod.mk.injEq] at ha_eq
                have ha2 : a.2.1 = .audio s' f' cr' tl' fr' i' := ha_eq.2.trans h1
                have hst_eq : (runUnifiedHostStep Nat.floor Int.floor
                    (UnifiedConfig.ofDeployment dep)
                    (paramsOfDeployment dep lookahead c u knobs) dep.sender
                    ((cs.views dep.sender).map toHostEvent)).1
                    = unifiedHostStateAt dep lookahead c u knobs w la dep.sender k := rfl
                rw [hst_eq] at ha_mem
                unfold unifiedStepHanded at ha_mem; dsimp only at ha_mem
                have h0 := hst0_eq (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
                  ((w.clock dep.sender).read (w.source.handed cs.handedNext))
                rw [h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
                  hcc] at ha_mem
                obtain ⟨dst, _, ha_in⟩ := List.mem_flatMap.mp ha_mem
                cases hne : ((w.source.brings cs.handedNext).map
                    fun n => (n, w.target n)).isEmpty with
                | true => rw [hne, ite_eq_left rfl] at ha_in; exact absurd ha_in List.not_mem_nil
                | false =>
                    rw [hne, ite_eq_right (by decide)] at ha_in
                    have hopt_mem : ∀ (opt : Option ℕ) (g : ℕ → List (H × Msg H R ℝ × ℕ × ℕ)),
                        a ∈ (match opt with | some j => g j | none => []) → ∃ j, a ∈ g j := by
                      intro opt g h; cases opt with
                      | none => exact absurd h List.not_mem_nil
                      | some j => exact ⟨j, h⟩
                    have hif_t : ∀ (b : Bool) (l : List (H × Msg H R ℝ × ℕ × ℕ)),
                        a ∈ (if b = true then l else []) → a ∈ l :=
                      fun b l h => by cases b <;> simp at h; exact h
                    rcases List.mem_cons.mp ha_in with rfl | hpar
                    · simp only [Msg.audio.injEq] at ha2
                      obtain ⟨-, rfl, rfl, rfl, -, -⟩ := ha2
                      convert capRefWitness_of_handed dep lookahead c u knobs p la hcc htk_ev
                        (hkept_of_ne hne)
                      dsimp only [w, σ, cfg, up, cs]
                      split <;> (rename_i h_est; rw [h_est])
                    · obtain ⟨j, hj⟩ := hopt_mem _ _ hpar
                      have hpar' := hif_t _ _ hj
                      simp only [List.mem_singleton] at hpar'; subst hpar'
                      simp only [Msg.audio.injEq] at ha2
                      obtain ⟨-, rfl, rfl, rfl, -, -⟩ := ha2
                      convert capRefWitness_of_handed dep lookahead c u knobs p la hcc htk_ev
                        (hkept_of_ne hne)
                      dsimp only [w, σ, cfg, up, cs]
                      split <;> (rename_i h_est; rw [h_est])
              · intro h ref cr tl hcr
                by_cases hh : h = dep.sender
                · subst hh
                  rw [hst_s, (unifiedStepHost_cache_capRef cfg up dep.sender _ _).2] at hcr
                  dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hcr
                  unfold unifiedStepHanded at hcr; dsimp only at hcr
                  have h0 := hst0_eq (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
                    ((w.clock dep.sender).read (w.source.handed cs.handedNext))
                  rw [h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
                    hcc] at hcr
                  cases hne : ((w.source.brings cs.handedNext).map
                      fun n => (n, w.target n)).isEmpty with
                  | true =>
                      rw [hne, ite_eq_left rfl] at hcr
                      exact (ih.capRef_ok dep.sender ref cr tl hcr).mono (Nat.le_succ k)
                  | false =>
                      rw [hne, ite_eq_right (by decide)] at hcr
                      simp only [Option.some.injEq, Prod.mk.injEq] at hcr
                      obtain ⟨rfl, rfl, rfl⟩ := hcr
                      convert capRefWitness_of_handed dep lookahead c u knobs p la hcc htk_ev
                        (hkept_of_ne hne)
                      dsimp only [w, σ, cfg, up, cs]
                      split <;> (rename_i h_est; rw [h_est])
                · have heq : unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)
                      = unifiedHostStateAt dep lookahead c u knobs w la h k := by
                    unfold unifiedHostStateAt; rw [hviews h, Function.update_of_ne hh]
                  rw [heq] at hcr
                  exact (ih.capRef_ok h ref cr tl hcr).mono (Nat.le_succ k)
          | asked r b =>
              set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
              have hnext : σ.states w la (k + 1) = { cs.handle σ w la (dep.host r)
                  ((w.speaker r).asked b) obs with
                  askedNext := Function.update cs.askedNext r (b + 1) } := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; rfl
              have hf := handle_fields_sync σ w la cs (dep.host r) ((w.speaker r).asked b) obs
              have hviews : ∀ h', (σ.states w la (k + 1)).views h'
                  = Function.update cs.views (dep.host r) (cs.views (dep.host r)
                      ++ [⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), obs⟩]) h' :=
                fun h' => by rw [hnext]; exact congrFun hf.2.1 h'
              have hkeep : ∀ h',
                  (unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)).cache
                    = (unifiedHostStateAt dep lookahead c u knobs w la h' k).cache
                  ∧ (unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)).capRef
                      = (unifiedHostStateAt dep lookahead c u knobs w la h' k).capRef := by
                intro h'; by_cases hh : h' = dep.host r
                · subst hh
                  have hst1 : unifiedHostStateAt dep lookahead c u knobs w la (dep.host r) (k + 1)
                      = (unifiedStepHost Nat.floor Int.floor cfg up (dep.host r)
                          (unifiedHostStateAt dep lookahead c u knobs w la (dep.host r) k)
                          (toHostEvent ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
                            obs⟩)).1 := by
                    unfold unifiedHostStateAt; rw [hviews (dep.host r), Function.update_self,
                      List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                  rw [hst1, (unifiedStepHost_cache_capRef cfg up _ _ _).1,
                    (unifiedStepHost_cache_capRef cfg up _ _ _).2]
                  dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]
                  unfold unifiedStepAsked; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
                · unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
                  exact ⟨rfl, rfl⟩
              refine ⟨fun e he' => (ih.cache_ok e ((hkeep dep.sender).1 ▸ he')).mono
                  (Nat.le_succ k),
                ?_, fun h ref cr tl hr => (ih.capRef_ok h ref cr tl ((hkeep h).2 ▸ hr)).mono
                  (Nat.le_succ k)⟩
              intro m hm s f cr tl fr info hm1
              rw [hnext] at hm; dsimp only at hm; rw [hf.1] at hm
              refine hsendAll_ok (cs.observe w (dep.host r) ((w.speaker r).asked b) obs)
                (dep.host r) ((w.speaker r).asked b) (cs.held (dep.host r) ∪ obs.frames) _ (k + 1)
                (fun m' hm' s' f' cr' tl' fr' i' h1 =>
                  (ih.inFlight_ok m' hm' s' f' cr' tl' fr' i' h1).mono (Nat.le_succ k))
                (fun x hx => ?_) m hm s f cr tl fr info hm1
              have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs (dep.host r)
                (cs.views (dep.host r)) ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), obs⟩
              have hmem := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
              dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem
              unfold unifiedStepAsked at hmem; dsimp only at hmem
              split_ifs at hmem <;> exact absurd hmem List.not_mem_nil
          | timer q =>
              have hq : q < cs.timers.length := by
                have hmem := (earliest_spec _ _ _ he).1
                rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨q', hq', h⟩ <;>
                  cases h
                exact hq'
              set tm := cs.timers[q]
              have hnext : σ.states w la (k + 1)
                  = ({ cs with timers := cs.timers.eraseIdx q }).handle σ w la
                      tm.host tm.time .timer := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]
                dsimp only; rw [List.getElem?_eq_getElem hq]
              have hf := handle_fields_sync σ w la { cs with timers := cs.timers.eraseIdx q }
                tm.host tm.time .timer
              have hviews : ∀ h', (σ.states w la (k + 1)).views h'
                  = Function.update cs.views tm.host
                      (cs.views tm.host ++ [⟨(w.clock tm.host).read tm.time, .timer⟩]) h' :=
                fun h' => by rw [hnext]; exact congrFun hf.2.1 h'
              have hkeep : ∀ h',
                  (unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)).cache
                    = (unifiedHostStateAt dep lookahead c u knobs w la h' k).cache
                  ∧ (unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)).capRef
                      = (unifiedHostStateAt dep lookahead c u knobs w la h' k).capRef := by
                intro h'; by_cases hh : h' = tm.host
                · subst hh
                  have hst1 : unifiedHostStateAt dep lookahead c u knobs w la tm.host (k + 1)
                      = (unifiedStepHost Nat.floor Int.floor cfg up tm.host
                          (unifiedHostStateAt dep lookahead c u knobs w la tm.host k)
                          (toHostEvent ⟨(w.clock tm.host).read tm.time, .timer⟩)).1 := by
                    unfold unifiedHostStateAt; rw [hviews tm.host, Function.update_self,
                      List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                  rw [hst1, (unifiedStepHost_cache_capRef cfg up _ _ _).1,
                    (unifiedStepHost_cache_capRef cfg up _ _ _).2]
                  dsimp only [unifiedStepOutcomeCore, toHostEvent, toObs]
                  unfold unifiedStepTimer; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
                · unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
                  exact ⟨rfl, rfl⟩
              refine ⟨fun e he' => (ih.cache_ok e ((hkeep dep.sender).1 ▸ he')).mono
                  (Nat.le_succ k),
                ?_, fun h ref cr tl hr => (ih.capRef_ok h ref cr tl ((hkeep h).2 ▸ hr)).mono
                  (Nat.le_succ k)⟩
              intro m hm s f cr tl fr info hm1
              rw [hnext, hf.1] at hm
              refine hsendAll_ok (({ cs with timers := cs.timers.eraseIdx q }).observe w
                  tm.host tm.time .timer) tm.host tm.time
                (cs.held tm.host ∪
                  (Observation.timer (H := H) (R := R) (Msg := Msg H R ℝ × CodedSend)).frames)
                _ (k + 1)
                (fun m' hm' s' f' cr' tl' fr' i' h1 =>
                  (ih.inFlight_ok m' hm' s' f' cr' tl' fr' i' h1).mono (Nat.le_succ k))
                (fun x hx s' f' cr' tl' fr' i' h1 => ?_) m hm s f cr tl fr info hm1
              have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs tm.host
                (cs.views tm.host) ⟨(w.clock tm.host).read tm.time, .timer⟩
              have hmem := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
              dsimp only [unifiedStepOutcomeCore, toHostEvent, toObs] at hmem
              rw [h1] at hmem
              exact (unifiedStepTimer_no_audio _ _ _ _ _ hmem).elim
          | arrival q =>
              have hq : q < cs.inFlight.length := by
                have hmem := (earliest_spec _ _ _ he).1
                rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨q', hq', h⟩ | ⟨_, _, h⟩ <;>
                  cases h
                exact hq'
              set m := cs.inFlight[q]
              set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                .received m.origin m.contents (cs.brought m)
                  ((w.clock m.destination).read m.reached)
              have hnext : σ.states w la (k + 1)
                  = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
                      m.destination m.arrival obs := by
                rw [hstep_eq]; unfold CodedState.step; rw [he]
                dsimp only; rw [List.getElem?_eq_getElem hq]
              have hf := handle_fields_sync σ w la { cs with inFlight := cs.inFlight.eraseIdx q }
                m.destination m.arrival obs
              have hviews : ∀ h', (σ.states w la (k + 1)).views h'
                  = Function.update cs.views m.destination (cs.views m.destination
                      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' :=
                fun h' => by rw [hnext]; exact congrFun hf.2.1 h'
              have h0_cr : ∀ (s : UnifiedState H R ℝ) (now : ℝ),
                  (if s.ticking then s else { s with epochStart := now }).cache = s.cache
                  ∧ (if s.ticking then s else { s with epochStart := now }).capRef = s.capRef :=
                fun s now => by split_ifs <;> exact ⟨rfl, rfl⟩
              have hcache_eq : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender
                  (k + 1)).cache
                  = (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).cache := by
                by_cases hs : dep.sender = m.destination
                · have hst1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
                      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
                          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k)
                          (toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩)).1 := by
                    unfold unifiedHostStateAt; rw [hs, hviews m.destination, Function.update_self,
                      List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                  rw [hst1, (unifiedStepHost_cache_capRef cfg up _ _ _).1, hs]
                  dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]
                  rw [unifiedStepReceived_cache_eq, (h0_cr _ _).1]
                · unfold unifiedHostStateAt; rw [hviews dep.sender, Function.update_of_ne hs]
              refine ⟨fun e he' => (ih.cache_ok e (hcache_eq ▸ he')).mono (Nat.le_succ k), ?_, ?_⟩
              · intro m' hm' s' f' cr' tl' fr' i' h1
                rw [hnext, hf.1] at hm'
                refine hsendAll_ok (({ cs with inFlight := cs.inFlight.eraseIdx q }).observe w
                    m.destination m.arrival obs) m.destination m.arrival
                  (cs.held m.destination ∪ obs.frames) _ (k + 1)
                  (fun m'' hm'' s0 f0 c0 t0 r0 i0 h0 =>
                    (ih.inFlight_ok m'' (List.mem_of_mem_eraseIdx hm'') s0 f0 c0 t0 r0 i0 h0).mono
                      (Nat.le_succ k))
                  (fun x hx s0 f0 c0 t0 r0 i0 h0 => ?_) m' hm' s' f' cr' tl' fr' i' h1
                have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs
                  m.destination (cs.views m.destination)
                  ⟨(w.clock m.destination).read m.arrival, obs⟩
                have hmem := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
                dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem
                rw [h0] at hmem
                obtain ⟨hs_cfg, e, he_in, hf0, hc0, ht0⟩ :=
                  unifiedStepReceived_audio_send_mem _ _ _ _ _ _ _ _ _ hmem
                rw [(h0_cr _ _).1] at he_in
                have hs_d : m.destination = dep.sender := hs_cfg
                have hst_eq : (runUnifiedHostStep Nat.floor Int.floor
                    (UnifiedConfig.ofDeployment dep)
                    (paramsOfDeployment dep lookahead c u knobs) m.destination
                    ((cs.views m.destination).map toHostEvent)).1
                    = unifiedHostStateAt dep lookahead c u knobs w la dep.sender k := by
                  unfold unifiedHostStateAt; rw [hs_d]
                rw [hst_eq] at he_in
                rw [← hf0, ← hc0, ← ht0]
                exact (ih.cache_ok e he_in).mono (Nat.le_succ k)
              · intro h ref cr tl hcr
                by_cases hh : h = m.destination
                · subst hh
                  have hst1 : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
                      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
                          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k)
                          (toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩)).1 := by
                    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
                      List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                  rw [hst1, (unifiedStepHost_cache_capRef cfg up _ _ _).2] at hcr
                  dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hcr
                  rcases unifiedStepReceived_capRef_mem _ _ _ _ _ _ _ _ _ hcr with
                    hold | ⟨seq, fr, info, hmc⟩
                  · rw [(h0_cr _ _).2] at hold
                    exact (ih.capRef_ok m.destination ref cr tl hold).mono (Nat.le_succ k)
                  · exact (ih.inFlight_ok m (List.getElem_mem hq) seq ref cr tl fr info hmc).mono
                      (Nat.le_succ k)
                · have heq : unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)
                      = unifiedHostStateAt dep lookahead c u knobs w la h k := by
                    unfold unifiedHostStateAt; rw [hviews h, Function.update_of_ne hh]
                  rw [heq] at hcr
                  exact (ih.capRef_ok h ref cr tl hcr).mono (Nat.le_succ k)

/-- **Run-level `capRef` provenance theorem (`unifiedHostStateAt_capRef_witness`):**
every remote `stR.capRef = some (ref, refRead, tgtLat)` came from a kept capture block `b_ref`
whose clamped capture timestamp `refRead` matches `unifiedCapRead_err_of_window` directly! -/
theorem unifiedHostStateAt_capRef_witness (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (h : H) (n : ℕ)
    {ref : ℕ} {refRead tgtLat : ℝ}
    (hcr : (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h n).capRef
      = some (ref, refRead, tgtLat)) :
    CapRefWitness dep lookahead c u knobs p la n ref refRead tgtLat :=
  (unifiedHostStateAt_capRef_run_inv dep lookahead c u knobs p la n).capRef_ok h ref refRead tgtLat
    hcr

end SyncRunInduction

end Unisono.Solutions.Adaptive.Unified
