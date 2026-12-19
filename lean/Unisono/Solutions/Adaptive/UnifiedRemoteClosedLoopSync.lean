/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDev
public import Unisono.Solutions.Adaptive.UnifiedTailBound

/-!
# Run-Level Causal Probe, Edge, Graph-BLUE & Sync Step Helpers (`UnifiedRemoteClosedLoopSync`)

Establishes the run-level causal invariants along every `UnifiedWorld` execution of
`unifiedSolution` for arbitrary finite topologies `[Fintype H] [DecidableEq H]`, arbitrary `R : ℕ`,
and fully symbolic `(dep, lookahead, c, u, knobs)`:

1. **`unifiedHostStateAt_causal_run_inv`**: proves `CausalSyncRunInv` at every step `n : ℕ`:
   - every probe in `st.probes` is a `CausalProbe`,
   - every direct/indirect edge in `stS.edges` carries exact `CausalDirectEdge`/`CausalIndirectEdge`
     and freshness witnesses,
   - `stS.blue = blindBlueSolve cfg P stS.edges stS.blueRef`,
   - every ready `stR.sync = some info` carries `ReadySyncWitness`,
   - all in-flight and stored `.pong` `replySendTime`s are pairwise distinct grid multiples
     (`pong_grid_nodup`), guaranteeing zero probe eviction (`kept.length ≤ P.probeCap`).
2. **`unifiedHostStateAt_probes_mem_of_pong`**: exact no-eviction of recent pongs in `st.probes`.
3. **`unifiedHostStateAt_sync_offset_err_le`**: combines `CausalSyncRunInv` with
   `unifiedSyncOffsetErr_of_witness` and `driftCompOneWayEst_minRtt_le_of_mem_recent` to give
   the symbolic `unifiedSyncAffErr` bound on any ready remote host `h ≠ dep.sender`.
4. **`unifiedHostStateAt_capRef_witness`**: proves every `st.capRef = some (ref, refRead, tgtLat)`
   originated from a kept capture block `b_ref` with exact `ref = b_ref * capBlock`,
   `tgtLat = w.target ref`, and clamped `refRead` from `unifiedStepHanded`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.ExactLaplacian
open Unisono.Solutions.Optimal.V2

variable {H : Type} {R : ℕ}

section CausalRunProof

variable [DecidableEq H]

/-- Helper: `cfg.peers h` is duplicate-free and never contains `h`. -/
theorem cfg_peers_nodup_ne (cfg : UnifiedConfig H R ℝ) (h : H) :
    (cfg.peers h).Nodup ∧ ∀ d ∈ cfg.peers h, d ≠ h := by
  unfold UnifiedConfig.peers
  refine ⟨(List.nodup_dedup _).filter _, fun d hd => ?_⟩
  exact of_decide_eq_true (List.mem_filter.mp hd).2

/-- Helper: `cfg.remotes` is duplicate-free and never contains `cfg.sender`. -/
theorem cfg_remotes_nodup_ne (cfg : UnifiedConfig H R ℝ) :
    cfg.remotes.Nodup ∧ ∀ d ∈ cfg.remotes, d ≠ cfg.sender := by
  unfold UnifiedConfig.remotes
  refine ⟨(List.nodup_dedup _).filter _, fun d hd => ?_⟩
  exact of_decide_eq_true (List.mem_filter.mp hd).2

/-- Helper: `UnifiedState.init` has `blue = blindBlueSolve cfg P [] 0`. -/
theorem blindBlueSolve_nil (cfg : UnifiedConfig H R ℝ) (P : ProtocolParams ℝ)
    (now : ℝ) : blindBlueSolve cfg P [] now = fun _ => (0, 0) := by
  funext h; unfold blindBlueSolve exactGraphBlue freshEdges
  have hzero : ∀ (a : H → H → ℝ),
      liftVec cfg.remotes cfg.sender
        (gaussSolve (groundedLapMatrix cfg.remotes cfg.sender (fun u v => if u = v then 0 else 0))
          (groundedLapRhs cfg.remotes cfg.sender (fun u v => if u = v then 0 else 0) a)) h = 0 := by
    intro a
    have hw : (fun u v : H => if u = v then (0 : ℝ) else 0) = fun _ _ => 0 := by
      funext u v; split_ifs <;> rfl
    rw [hw]
    have hM0 : groundedLapMatrix cfg.remotes cfg.sender (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
      funext i j; unfold groundedLapMatrix; split_ifs
      · induction (cfg.sender :: cfg.remotes) with
        | nil => rfl
        | cons x xs _ => simp
      · simp
    have hr0 : groundedLapRhs cfg.remotes cfg.sender (fun _ _ => (0 : ℝ)) a = fun _ => 0 := by
      funext i; unfold groundedLapRhs
      induction (cfg.sender :: cfg.remotes) with
      | nil => rfl
      | cons x xs _ => simp
    rw [hM0, hr0]
    have hgs0 : ∀ (n : ℕ), gaussSolve (n := n) (fun _ _ => (0 : ℝ)) (fun _ => 0) = fun _ => 0 := by
      intro n
      have hback : ∀ (m : ℕ), backSubAux (n := n) (fun _ _ => (0 : ℝ)) (fun _ => 0) m (fun _ => 0)
          = fun _ => 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ih =>
            unfold backSubAux; split_ifs
            · have hstep : backSubStep (fun _ _ => (0 : ℝ)) (fun _ => 0) ⟨k, by assumption⟩
                  (fun _ => 0) = fun _ => 0 := by
                funext i; unfold backSubStep; split_ifs <;> simp
              rw [hstep]; exact ih
            · exact ih
      have helim : ∀ (m : ℕ),
          fwdElimAux (n := n) m (fun _ _ => (0 : ℝ)) (fun _ => 0)
            = (fun _ _ => 0, fun _ => 0) := by
        intro m; induction m with
        | zero => rfl
        | succ k ih =>
            unfold fwdElimAux; dsimp only; rw [ih]; split_ifs
            · unfold elimStep elimCol swapRows; dsimp only
              ext i j <;> simp
            · rfl
      unfold gaussSolve backSub; rw [helim n]; exact hback n
    rw [hgs0]
    unfold liftVec; dsimp only; split_ifs
    · rfl
    · cases List.find? _ _ <;> rfl
  simp only [List.filter_nil, edgeLookup, List.find?_nil, Option.map_none, Option.getD_none,
    hzero]

/-- Reply send time carried by a send entry if it is a `.pong` addressed to `h`. -/
def sendPongTime (h : H) (x : H × Msg H R ℝ × CodedSend) : Option ℝ :=
  if x.1 = h then match x.2.1 with | .pong _ _ t3 => some t3 | _ => none else none

/-- Helper: `CodedState.sendAll` preserves `InFlightCausal` and controls `inFlightPongTimes`! -/
theorem sendAll_inFlight_and_pongs (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n : ℕ}
    (s : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time) (held : Finset ℕ)
    (l : List (H × Msg H R ℝ × CodedSend))
    (hs : ∀ m ∈ s.inFlight, InFlightCausal dep lookahead c u knobs p la n m)
    (hl : ∀ x ∈ l, ∀ (q : ℕ) (tArr : Time) (F : Finset ℕ),
      (unifiedWorld dep p).network.deliver h₀ x.1 t q = some tArr →
      InFlightCausal dep lookahead c u knobs p la n
        { arrival := tArr, reached := (unifiedWorld dep p).network.reach h₀ x.1 t q
          origin := h₀, destination := x.1, contents := (x.2.1, x.2.2.authorize held)
          frames := F }) :
    let w := unifiedWorld dep p
    let s' := s.sendAll w h₀ t held l
    (∀ m ∈ s'.inFlight, InFlightCausal dep lookahead c u knobs p la n m)
      ∧ (∀ orig h,
          ∃ extra : List ℝ,
            inFlightPongTimes orig h s'.inFlight = inFlightPongTimes orig h s.inFlight ++ extra
              ∧ extra.Sublist (if orig = h₀ then l.filterMap (sendPongTime h) else [])) := by
  intro w
  unfold CodedState.sendAll
  induction l generalizing s with
  | nil =>
      refine ⟨hs, fun orig h => ⟨[], (List.append_nil _).symm, List.nil_sublist _⟩⟩
  | cons a tl ih =>
      rw [List.foldl_cons]
      set s1 := s.send w h₀ t a.1 a.2.1 (a.2.2.authorize held)
      have hs1 : ∀ m ∈ s1.inFlight, InFlightCausal dep lookahead c u knobs p la n m := by
        intro m hm
        dsimp only [s1] at hm; unfold CodedState.send at hm
        cases hd : w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) with
        | none => rw [hd] at hm; exact hs m hm
        | some tArr =>
            rw [hd] at hm; simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with h1 | rfl
            · exact hs m h1
            · exact hl a List.mem_cons_self _ tArr _ hd
      obtain ⟨hfin, hextra⟩ := ih s1 hs1 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      refine ⟨hfin, fun orig h => ?_⟩
      obtain ⟨ex1, heq1, hsub1⟩ := hextra orig h
      have hs1_eq : ∃ e0 : List ℝ,
          inFlightPongTimes orig h s1.inFlight = inFlightPongTimes orig h s.inFlight ++ e0
            ∧ e0.Sublist (if orig = h₀ then
                (if a.1 = h then match a.2.1 with | .pong _ _ t3 => [t3] | _ => [] else [])
              else []) := by
        dsimp only [s1]; unfold CodedState.send
        cases hd : w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) with
        | none => exact ⟨[], (List.append_nil _).symm, List.nil_sublist _⟩
        | some tArr =>
            unfold inFlightPongTimes; rw [List.filterMap_append]
            by_cases horig : orig = h₀
            · subst horig
              by_cases hdst : a.1 = h
              · subst hdst
                cases ha : a.2.1 with
                | pong t1 t2 t3 =>
                    refine ⟨[t3], ?_, by simp⟩
                    simp
                | ping _ | edgeReport _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
                    refine ⟨[], ?_, by simp⟩
                    simp
              · refine ⟨[], ?_, List.nil_sublist _⟩
                simp [hdst]
            · refine ⟨[], ?_, List.nil_sublist _⟩
              simp [Ne.symm horig]
      obtain ⟨e0, heq0, hsub0⟩ := hs1_eq
      refine ⟨e0 ++ ex1, ?_, ?_⟩
      · rw [heq1, heq0, List.append_assoc]
      · by_cases horig : orig = h₀
        · subst horig; simp only [↓reduceIte] at hsub0 hsub1 ⊢
          rw [List.filterMap_cons]; unfold sendPongTime
          by_cases hdst : a.1 = h
          · subst hdst; simp only [↓reduceIte] at hsub0 ⊢
            cases ha : a.2.1 with
            | pong t1 t2 t3 =>
                simp only [ha] at hsub0 ⊢
                exact (hsub0.append hsub1 : (e0 ++ ex1).Sublist ([t3] ++ _))
            | ping _ | edgeReport _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
                simp only [ha] at hsub0 ⊢
                have he0 : e0 = [] := List.eq_nil_of_sublist_nil hsub0
                rw [he0, List.nil_append]; exact hsub1
          · simp only [hdst, ↓reduceIte] at hsub0 ⊢
            have he0 : e0 = [] := List.eq_nil_of_sublist_nil hsub0
            rw [he0, List.nil_append]; exact hsub1
        · simp only [horig, ↓reduceIte] at hsub0 hsub1 ⊢
          have he0 : e0 = [] := List.eq_nil_of_sublist_nil hsub0
          have hex : ex1 = [] := List.eq_nil_of_sublist_nil hsub1
          rw [he0, hex]; exact List.Sublist.refl []

/-- Helper: `CodedState.handle` updates `inFlight` via `sendAll`, `timers` by appending filtered
timers, and `views` on `h₀` only. -/
theorem handle_fields_sync (σ : CodedSolution H R (Msg H R ℝ)) (w : World H R) (la : ℕ+)
    (cs : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) :
    let act := σ h₀ (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])
    let held := cs.held h₀ ∪ obs.frames
    let cs' := cs.handle σ w la h₀ t obs
    cs'.inFlight = ((cs.observe w h₀ t obs).sendAll w h₀ t held act.sends).inFlight
      ∧ cs'.views = Function.update cs.views h₀ (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])
      ∧ cs'.timers = cs.timers ++ act.timers.filterMap fun c =>
          if (w.clock h₀).read t < c then ((w.clock h₀).timeAt c).map fun u => ⟨u, h₀⟩ else none
    := by
  intro act held cs'
  have hfl : ∀ (l : List (H × Msg H R ℝ × CodedSend)) (s : CodedState H R (Msg H R ℝ)),
      (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).views = s.views
        ∧ (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).timers
            = s.timers := by
    intro l; induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a tl ih =>
        intro s; rw [List.foldl_cons]
        have h1 := ih (s.send w h₀ t a.1 a.2.1 (a.2.2.authorize held))
        have h2 : (s.send w h₀ t a.1 a.2.1 (a.2.2.authorize held)).views = s.views
            ∧ (s.send w h₀ t a.1 a.2.1 (a.2.2.authorize held)).timers = s.timers := by
          unfold CodedState.send; cases w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) <;>
            exact ⟨rfl, rfl⟩
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  refine ⟨rfl, ?_, ?_⟩
  · change ((cs.observe w h₀ t obs).sendAll w h₀ t held act.sends).views = _
    unfold CodedState.sendAll
    have hfl' := hfl act.sends (cs.observe w h₀ t obs)
    exact hfl'.1
  · change ((cs.observe w h₀ t obs).sendAll w h₀ t held act.sends).timers ++ _ = _
    unfold CodedState.sendAll
    rw [(hfl act.sends (cs.observe w h₀ t obs)).2]; rfl

/-- Helper: sends produced by `unifiedSolution h₀ (vs ++ [ev])` are a sublist of the `o.audio`
(when `h₀ = cfg.sender`) + `o.ctrl` candidates of `unifiedStepOutcomeCore`. -/
theorem unifiedSolution_sends_sublist (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (h₀ : H)
    (vs : List (Event H R (Msg H R ℝ × CodedSend))) (ev : Event H R (Msg H R ℝ × CodedSend)) :
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := (runUnifiedHostStep Nat.floor Int.floor cfg up h₀ (vs.map toHostEvent)).1
    let evH := toHostEvent ev
    let st0 := if st.ticking then st else { st with epochStart := evH.reading }
    let o := unifiedStepOutcomeCore cfg up h₀ st0 evH.reading evH.obs
    let act := unifiedSolution dep lookahead c u knobs h₀ (vs ++ [ev])
    (act.sends.map fun x => (x.1, x.2.1)).Sublist
      ((if h₀ = cfg.sender then o.audio.map fun a => (a.1, a.2.1) else []) ++ o.ctrl) := by
  intro cfg up st evH st0 o act
  have hact_sends : act.sends.map (fun x => (x.1, x.2.1))
      = ((unifiedStepHost Nat.floor Int.floor cfg up h₀ st evH).2.sends).map
          fun x => (x.1, x.2.1) := by
    dsimp only [act, unifiedSolution]
    rw [List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold HostAction.toCodedAction; dsimp only
    rw [List.map_map]; rfl
  rw [hact_sends]
  have hsub := (gateSends_sublist (H := H) (R := R) (K := ℝ)
    (budget := unifiedLaneBudget up.base)
    (cost := fun s => if s.isSome then cfg.capBlock else 0)
    (window := physRateBound) (now := evH.reading) (log := o.state.log)
    ((if h₀ = cfg.sender then o.audio else []).map
        (fun a : H × Msg H R ℝ × ℕ × ℕ => (a.1, a.2.1, some a.2.2))
      ++ o.ctrl.map fun c : H × Msg H R ℝ => (c.1, c.2, none))).map
        (fun x : H × Msg H R ℝ × Option (ℕ × ℕ) => (x.1, x.2.1))
  have hmap_eq : (((if h₀ = cfg.sender then o.audio else []).map
        (fun a : H × Msg H R ℝ × ℕ × ℕ => (a.1, a.2.1, some a.2.2))
        ++ o.ctrl.map fun c : H × Msg H R ℝ => (c.1, c.2, none)).map
        fun x : H × Msg H R ℝ × Option (ℕ × ℕ) => (x.1, x.2.1))
      = (if h₀ = cfg.sender then o.audio.map fun a => (a.1, a.2.1) else []) ++ o.ctrl := by
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · by_cases hh : h₀ = cfg.sender
      · simp only [hh, ↓reduceIte]; rfl
      · simp only [hh, ↓reduceIte, List.map_nil]
    · exact List.map_id _
  rw [hmap_eq] at hsub
  have heq_sends : (unifiedStepHost Nat.floor Int.floor cfg up h₀ st evH).2.sends
      = (gateSends (unifiedLaneBudget up.base)
          (fun s => if s.isSome then cfg.capBlock else 0) physRateBound evH.reading o.state.log
          ((if h₀ = cfg.sender then o.audio else []).map
              (fun a : H × Msg H R ℝ × ℕ × ℕ => (a.1, a.2.1, some a.2.2))
            ++ o.ctrl.map fun c : H × Msg H R ℝ => (c.1, c.2, none))).2 := by
    dsimp only [o, st0]; unfold unifiedStepHost unifiedStepOutcomeCore
    cases evH with
    | mk now obs => cases obs <;> rfl
  rw [heq_sends]; exact hsub

/-- Helper: timers added by `CodedState.handle` at time `t` on `h₀` satisfy
`ch h₀ t < ch h₀ tm.time`. -/
theorem handle_new_timers_gt (σ : CodedSolution H R (Msg H R ℝ)) (w : World H R) (la : ℕ+)
    (cs : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) {tm : Timer H}
    (htm : tm ∈ (cs.handle σ w la h₀ t obs).timers) :
    tm ∈ cs.timers ∨ (tm.host = h₀ ∧ (w.clock h₀).read t < (w.clock h₀).read tm.time) := by
  rw [(handle_fields_sync σ w la cs h₀ t obs).2.2] at htm
  rcases List.mem_append.mp htm with h1 | h2
  · exact Or.inl h1
  · right
    obtain ⟨c0, _, hmap⟩ := List.mem_filterMap.mp h2
    split_ifs at hmap with hlt
    obtain ⟨t0, hta, heq⟩ := Option.map_eq_some_iff.mp hmap
    subst heq; exact ⟨rfl, (Clock.read_timeAt hta).symm ▸ hlt⟩

/-- Helper: `inFlightPongTimes` after `eraseIdx q` on `cs.inFlight` when
`cs.inFlight[q]? = some m`. -/
private theorem inFlightPongTimes_eraseIdx (orig h : H)
    (fl : List (InFlight H (Msg H R ℝ × CodedSend))) {q : ℕ} (hq : q < fl.length) :
    let m := fl[q]
    let p_m : List ℝ := if m.origin = orig ∧ m.destination = h then
        match m.contents.1 with | .pong _ _ t3 => [t3] | _ => [] else []
    List.Perm (inFlightPongTimes orig h fl) (p_m ++ inFlightPongTimes orig h (fl.eraseIdx q)) := by
  intro m p_m
  have hsplit : fl = fl.take q ++ m :: fl.drop (q + 1) := by
    have h1 := List.take_append_drop q fl
    have h2 : fl.drop q = m :: fl.drop (q + 1) := List.drop_eq_getElem_cons hq
    rw [h2] at h1; exact h1.symm
  have herase : fl.eraseIdx q = fl.take q ++ fl.drop (q + 1) := List.eraseIdx_eq_take_drop_succ fl q
  set f : InFlight H (Msg H R ℝ × CodedSend) → Option ℝ := fun x =>
    if x.origin = orig ∧ x.destination = h then
      match x.contents.1 with | .pong _ _ t3 => some t3 | _ => none
    else none
  have hcons : f m = p_m.head? ∧ (∀ b, f m = some b → p_m = [b]) ∧ (f m = none → p_m = []) := by
    dsimp only [f, p_m]
    by_cases hc : m.origin = orig ∧ m.destination = h
    · simp only [hc, and_self, ↓reduceIte]
      cases m.contents.1 <;> simp
    · simp [hc]
  conv_lhs => rw [hsplit]
  rw [herase]
  change ((fl.take q ++ m :: fl.drop (q + 1)).filterMap f).Perm
    (p_m ++ ((fl.take q ++ fl.drop (q + 1)).filterMap f))
  rw [List.filterMap_append, List.filterMap_cons, List.filterMap_append]
  have hperm_mid : ∀ (a b c : List ℝ), List.Perm (a ++ (b ++ c)) (b ++ (a ++ c)) := fun a b c => by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right c
  cases hfm : f m with
  | none =>
      rw [hcons.2.2 hfm, List.nil_append]
  | some b =>
      rw [hcons.2.1 b hfm]
      exact hperm_mid _ [b] _

/-- Helper: `unifiedSyncFor cfg P st dst` produces a `ReadySyncWitness` when
`sender_blue_eq` holds. -/
theorem readySyncWitness_of_sender_blue (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n : ℕ}
    {dst : H} {st : UnifiedState H R ℝ}
    (hblue : st.blue = blindBlueSolve (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u knobs).base st.edges st.blueRef)
    (hex : st.edges ≠ [] → ∃ k < n,
      st.blueRef = ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
      ∧ st.edges = (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la
          dep.sender (k + 1)).edges)
    (hready : (unifiedSyncFor (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u knobs).base st dst).ready = true) :
    ReadySyncWitness dep lookahead c u knobs p la n dst
      (unifiedSyncFor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u knobs).base st dst) := by
  have hne : st.edges ≠ [] := by
    intro hnil
    unfold unifiedSyncFor at hready; dsimp only at hready
    rw [hnil] at hready; simp [freshEdges, edgeLookup] at hready
  obtain ⟨k, hk, href, hedges⟩ := hex hne
  refine ⟨k, hk, href, ?_, ?_, ?_⟩
  · unfold unifiedSyncFor; dsimp only; rw [hblue, href, hedges]
  · unfold unifiedSyncFor; dsimp only; rw [hblue, href, hedges]
  · unfold unifiedSyncFor at hready; dsimp only at hready; rwa [href, hedges] at hready

omit [DecidableEq H] in
/-- Helper: `st0 := if st.ticking then st else { st with epochStart := now }` shares all causal
fields with `st`. -/
theorem st0_causal_fields (st : UnifiedState H R ℝ) (now : ℝ) :
    let st0 := if st.ticking then st else { st with epochStart := now }
    st0.pend = st.pend ∧ st0.probes = st.probes ∧ st0.edges = st.edges ∧ st0.blue = st.blue
      ∧ st0.blueRef = st.blueRef ∧ st0.sync = st.sync ∧ st0.ready = st.ready := by
  dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: `edgeLookup edges u v = some e` implies
`(u, v, e) ∈ edges ∨ ∃ e', (v, u, e') ∈ edges`. -/
theorem edgeLookup_mem_sync {edges : List (H × H × EdgeEst ℝ)} {u v : H} {e : EdgeEst ℝ}
    (hlk : edgeLookup edges u v = some e) :
    (u, v, e) ∈ edges ∨ ∃ e', (v, u, e') ∈ edges ∧ e = e'.reverse := by
  unfold edgeLookup at hlk
  cases h1 : edges.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
  | some x =>
      rw [h1] at hlk; simp only [Option.some.injEq] at hlk
      have hmem := List.mem_of_find?_eq_some h1
      have hpred := List.find?_some h1; simp only [decide_eq_true_eq] at hpred
      rcases x with ⟨x1, x2, x3⟩; dsimp only at hpred hlk; rcases hpred with ⟨rfl, rfl⟩
      subst hlk; exact Or.inl hmem
  | none =>
      rw [h1] at hlk
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hlk
      have hmem := List.mem_of_find?_eq_some hx
      have hpred := List.find?_some hx; simp only [decide_eq_true_eq] at hpred
      rcases x with ⟨x1, x2, x3⟩; dsimp only at hpred heq; rcases hpred with ⟨rfl, rfl⟩
      exact Or.inr ⟨x3, hmem, heq.symm⟩

/-- Helper: if `CausalSyncRunInv n` holds, then `stS.edges` contains no reverse direct edge
`(orig, dep.sender, _)`, so `edgeLookup stS.edges dep.sender orig = some eo` implies
`(dep.sender, orig, eo) ∈ stS.edges`. -/
theorem edgeLookup_sender_mem_direct (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n : ℕ}
    (hinv : CausalSyncRunInv dep lookahead c u knobs p la n) {orig : H} {eo : EdgeEst ℝ}
    (hlk : edgeLookup (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la
      dep.sender n).edges dep.sender orig = some eo) :
    (dep.sender, orig, eo) ∈ (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la
      dep.sender n).edges := by
  rcases edgeLookup_mem_sync hlk with hm | ⟨e', hm, _⟩
  · exact hm
  · exfalso
    rcases hinv.sender_edges_causal orig dep.sender e' hm with ⟨rfl, hdir, _⟩ | hind
    · exact hdir.1.1 rfl
    · exact hind.2.1 rfl

omit [DecidableEq H] in
/-- Helper: a `UnifiedState` whose `sync` is updated by `unifiedApplySync` preserves
`sync_ready`. -/
private theorem unifiedApplySync_sync_ready {latGrid : ℕ+} {st : UnifiedState H R ℝ}
    {info : SyncInfo R ℝ} {P : SyncInfo R ℝ → Prop}
    (hst : ∀ prev, st.sync = some prev → prev.ready = true → P prev)
    (hinfo : info.ready = true → P info) :
    ∀ s', (unifiedApplySync latGrid st info).sync = some s' → s'.ready = true → P s' := by
  intro s' hs' hr'
  have hsync_eq : ∀ (b : Bool) (st1 st2 : UnifiedState H R ℝ),
      (if b = true then st1 else st2).sync = some s' →
      st1.sync = some info → st2.sync = st.sync →
      s' = info ∨ st.sync = some s' := fun b st1 st2 h h1 h2 => by
    cases b with
    | true => rw [ite_eq_left rfl, h1] at h; exact Or.inl (Option.some.inj h).symm
    | false => rw [ite_eq_right (by decide), h2] at h; exact Or.inr h
  unfold unifiedApplySync at hs'; dsimp only at hs'
  rcases hsync_eq _ _ _ hs' rfl rfl with rfl | hprev
  · exact hinfo hr'
  · exact hst s' hprev hr'

/-- Helper: `unified_timer_grid_run` guarantees that whenever `stS.edges ≠ []` at step `n`,
there exists a pending timer for `dep.sender` at step `n` with `t_n ≤ tm.time`. -/
theorem exists_sender_timer_of_edges_nonempty (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (hne : (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la dep.sender n).edges
      ≠ []) :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u knobs
    ∃ tm ∈ (σ.states w la n).timers, tm.host = dep.sender ∧ σ.eventTime w la n ≤ tm.time := by
  intro w σ
  have hv_ne : ((σ.states w la n).views dep.sender) ≠ [] := by
    intro hnil
    apply hne
    unfold unifiedHostStateAt; rw [hnil]; rfl
  have hgrid := (unified_timer_grid_run dep lookahead c u hk p la dep.sender n).nonnil_unique hv_ne
  have hpos : 0 < ((σ.states w la n).timers).countP (fun v => decide (v.host = dep.sender)) := by
    rw [hgrid.1]; omega
  obtain ⟨tm, htm, htmh⟩ := List.countP_pos_iff.mp hpos
  have hhost : tm.host = dep.sender := of_decide_eq_true htmh
  refine ⟨tm, htm, hhost, ?_⟩
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp htm
  set cs := σ.states w la n
  have hdue : Due.timer q ∈ cs.toState.due := by
    unfold State.due CodedState.toState
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq_lt, rfl⟩)
  obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
  have hle := (earliest_spec _ _ _ he₀).2 (Due.timer q) hdue
  have hev : σ.eventTime w la n = (cs.toState.key w e₀).1 := by
    unfold CodedSolution.eventTime
    change (match earliest (cs.toState.key w) cs.toState.due with
      | some e => (cs.toState.key w e).1 | none => 0) = _
    rw [he₀]
  have hkey_q : (cs.toState.key w (Due.timer q)).1 = tm.time := by
    unfold State.key CodedState.toState; dsimp only
    rw [List.getElem?_eq_getElem hq_lt, hq_eq]; rfl
  rw [hev, ← hkey_q]
  exact hle

/-- Strengthened run invariant carrying three small inductive bookkeeping facts alongside
`CausalSyncRunInv`. -/
structure CausalSyncRunInvExt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  base : CausalSyncRunInv dep lookahead c u knobs p la n
  reached_le_arrival :
    ∀ m ∈ ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la n).inFlight,
      m.reached ≤ m.arrival
  pong_le_now :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    ∀ h orig r,
      r ∈ inFlightPongTimes orig h (σ.states w la n).inFlight
            ++ ((unifiedHostStateAt dep lookahead c u knobs w la h n).probes orig).map
                EdgeObs.replySendTime →
      r ≤ (w.clock orig).read (σ.eventTime w la n)
  sender_ticking_of_edges :
    let w := unifiedWorld dep p
    (unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).edges ≠ [] →
      (unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).ticking = true

/-- Helper: `st.ticking = true` implies a non-timer event emits zero new timers. -/
theorem handle_timers_eq_of_ticking (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (cs : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend))
    (hnt : (toHostEvent ⟨(w.clock h₀).read t, obs⟩).obs ≠ .timer)
    (htick : (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u knobs) h₀ ((cs.views h₀).map toHostEvent)).1.ticking
      = true) :
    (cs.handle (unifiedSolution dep lookahead c u knobs) w la h₀ t obs).timers = cs.timers := by
  rw [(handle_fields_sync (unifiedSolution dep lookahead c u knobs) w la cs h₀ t obs).2.2]
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  set st := (runUnifiedHostStep Nat.floor Int.floor cfg up h₀ ((cs.views h₀).map toHostEvent)).1
  set evH := toHostEvent ⟨(w.clock h₀).read t, obs⟩
  have hact_tm : ((unifiedSolution dep lookahead c u knobs) h₀
      (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])).timers = [] := by
    unfold unifiedSolution; rw [List.map_append, List.map_singleton]
    change ((runUnifiedHostStep Nat.floor Int.floor cfg up h₀
      ((cs.views h₀).map toHostEvent ++ [evH])).2.toCodedAction up.base.fecK cfg.capBlock).timers
      = []
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (unifiedStepHost Nat.floor Int.floor cfg up h₀ st evH).2.timers = []
    have htick_o :
        (unifiedStepOutcomeCore cfg up h₀ st evH.reading evH.obs).state.ticking = true := by
      cases hev : evH.obs with
      | handed _ _ => exact htick
      | asked _ _ _ => exact htick
      | timer => exact absurd hev hnt
      | received orig contents brought stamp =>
          dsimp only [unifiedStepOutcomeCore]; unfold unifiedStepReceived
          cases contents with
          | ping _ => dsimp only; split_ifs <;> exact htick
          | pong _ _ _ =>
              dsimp only [unifiedReceivePong]
              by_cases hh : h₀ = cfg.sender
              · simp only [hh, ↓reduceIte]
                cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                  up.knobs.slopePenFrac up.base evH.reading _ <;> exact htick
              · simp only [hh, ↓reduceIte]; split_ifs <;> exact htick
          | edgeReport _ _ => dsimp only; split_ifs <;> exact htick
          | sync info =>
              dsimp only; by_cases hh : h₀ = cfg.sender
              · simp only [hh, ↓reduceIte]; exact htick
              · simp only [hh, ↓reduceIte]; unfold unifiedApplySync; dsimp only
                split_ifs <;> exact htick
          | audio _ _ _ _ _ info =>
              dsimp only; by_cases hh : h₀ = cfg.sender ∨ orig ≠ cfg.sender
              · simp only [hh, ↓reduceIte]; exact htick
              · simp only [hh, ↓reduceIte]
                have happ : ∀ s : UnifiedState H R ℝ,
                    (unifiedApplySync up.knobs.latGrid s info).ticking = s.ticking := fun s => by
                  unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
                change (unifiedApplySync up.knobs.latGrid _ info).ticking = true
                rw [happ]; exact htick
          | feedback _ _ _ =>
              dsimp only; by_cases hh : h₀ = cfg.sender
              · simp only [hh, ↓reduceIte]; exact htick
              · simp only [hh, ↓reduceIte]; exact htick
    have hfalse : ((match evH.obs with | .timer => true | _ => false)
        || !(unifiedStepOutcomeCore cfg up h₀
              (if st.ticking then st else { st with epochStart := evH.reading })
              evH.reading evH.obs).state.ticking) = false := by
      have h1 : (match evH.obs with | .timer => true | _ => false) = false := by
        cases hev : evH.obs with | timer => exact absurd hev hnt | _ => rfl
      rw [h1, Bool.false_or, ite_eq_left htick, htick_o]; rfl
    have heq : (unifiedStepHost Nat.floor Int.floor cfg up h₀ st evH).2.timers
        = if ((match evH.obs with | .timer => true | _ => false)
            || !(unifiedStepOutcomeCore cfg up h₀
                  (if st.ticking then st else { st with epochStart := evH.reading })
                  evH.reading evH.obs).state.ticking) = true
          then [nextTimer Int.floor up.base.tick evH.reading] else [] := by
      unfold unifiedStepHost unifiedStepOutcomeCore
      cases evH with | mk now ob => cases ob <;> rfl
    rw [heq, hfalse]; rfl
  rw [hact_tm, List.filterMap_nil, List.append_nil]

/-- Helper: `CodedState.sendAll` preserves `m.reached ≤ m.arrival`. -/
theorem sendAll_reached_le_arrival (w : World H R) (h₀ : H) (t : Time) (held : Finset ℕ)
    (l : List (H × Msg H R ℝ × CodedSend)) (s : CodedState H R (Msg H R ℝ))
    (hs : ∀ m ∈ s.inFlight, m.reached ≤ m.arrival) :
    ∀ m ∈ (s.sendAll w h₀ t held l).inFlight, m.reached ≤ m.arrival := by
  unfold CodedState.sendAll
  induction l generalizing s with
  | nil => exact hs
  | cons a tl ih =>
      rw [List.foldl_cons]
      refine ih _ fun m hm => ?_
      unfold CodedState.send at hm
      cases hd : w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) with
      | none => rw [hd] at hm; exact hs m hm
      | some tArr =>
          rw [hd] at hm; simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with h1 | rfl
          · exact hs m h1
          · exact (w.network.reach_mem h₀ a.1 t (s.sentCount h₀ a.1) tArr hd).2

/-- Helper: `Nodup` and upper-bound preservation when `inFlightPongTimes` has `extra = []` and
`probes` is unchanged on all hosts. -/
theorem pong_grid_nodup_of_unchanged (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {k : ℕ}
    (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    {h₀ : H} {t : Time}
    {csBase csNext : CodedState H R (Msg H R ℝ)}
    (htk : t = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    (hnext_fl : ∀ orig h, inFlightPongTimes orig h csNext.inFlight
      = inFlightPongTimes orig h csBase.inFlight)
    (hbase_fl : ∀ orig h, inFlightPongTimes orig h csBase.inFlight
      = inFlightPongTimes orig h ((unifiedSolution dep lookahead c u knobs).states
          (unifiedWorld dep p) la k).inFlight)
    (hnext_tm : ∀ tm ∈ csNext.timers,
      tm ∈ ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la k).timers
        ∨ (tm.host = h₀ ∧ ((unifiedWorld dep p).clock h₀).read t
            < ((unifiedWorld dep p).clock h₀).read tm.time))
    (hprb : ∀ h orig,
      (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h (k + 1)).probes orig
        = (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) la h k).probes orig)
    (hcs_eq : csNext
      = (unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la (k + 1)) :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    (∀ h orig,
      let inF := inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
      let prb := ((unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)).probes orig).map
        EdgeObs.replySendTime
      (inF ++ prb).Nodup ∧ ∀ r ∈ inF ++ prb,
        (∃ z : ℤ, r = (z : ℝ) * P.tick)
          ∧ ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = orig → r < (w.clock orig).read tm.time)
    ∧ (∀ h orig r,
        r ∈ inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
              ++ ((unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)).probes orig).map
                  EdgeObs.replySendTime →
        r ≤ (w.clock orig).read (σ.eventTime w la (k + 1))) := by
  intro w σ P
  have hmono : ∀ h', (w.clock h').read (σ.eventTime w la k)
      ≤ (w.clock h').read (σ.eventTime w la (k + 1)) := fun h' =>
    (w.clock h').strictMono.monotone (σ.eventTime_mono w la (Nat.le_succ k))
  have heq_list : ∀ h orig,
      inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
        ++ ((unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)).probes orig).map
            EdgeObs.replySendTime
      = inFlightPongTimes orig h (σ.states w la k).inFlight
        ++ ((unifiedHostStateAt dep lookahead c u knobs w la h k).probes orig).map
            EdgeObs.replySendTime := fun h orig => by
    rw [← hcs_eq, hnext_fl, hbase_fl, hprb]
  refine ⟨fun h orig => ?_, fun h orig r hr => ?_⟩
  · dsimp only; rw [heq_list]
    have hih := ih.base.pong_grid_nodup h orig
    refine ⟨hih.1, fun r hr => ⟨(hih.2 r hr).1, fun tm htm htmh => ?_⟩⟩
    rw [← hcs_eq] at htm
    rcases hnext_tm tm htm with hold | ⟨heqh, hlt⟩
    · exact (hih.2 r hr).2 tm hold htmh
    · subst htmh; subst heqh
      have hle := ih.pong_le_now h tm.host r hr
      rw [htk] at hlt; linarith
  · rw [heq_list] at hr
    exact (ih.pong_le_now h orig r hr).trans (hmono orig)

/-- Helper: when a step modifies host `h₀` via `obs` with NO changes to `pend`, `probes`, `edges`,
`blue`, `blueRef`, `sync`, and NO `.pong` sends (covers `.handed` and `.asked` and `.feedback`!). -/
theorem causal_step_pure_host (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+) {k : ℕ}
    (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    {h₀ : H} {t : Time} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    {csBase csNext : CodedState H R (Msg H R ℝ)}
    (hcs_eq : csNext
      = (unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la (k + 1))
    (htk : t = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    (hnt : (toHostEvent ⟨((unifiedWorld dep p).clock h₀).read t, obs⟩).obs ≠ .timer)
    (hviews : ∀ h', csNext.views h'
      = Function.update ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
          la k).views
          h₀ (((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) la k).views h₀
            ++ [⟨((unifiedWorld dep p).clock h₀).read t, obs⟩]) h')
    (hfl_eq : csNext.inFlight = ((csBase.observe (unifiedWorld dep p) h₀ t obs).sendAll
      (unifiedWorld dep p) h₀ t (csBase.held h₀ ∪ obs.frames)
      ((unifiedSolution dep lookahead c u knobs) h₀
        (csBase.views h₀ ++ [⟨((unifiedWorld dep p).clock h₀).read t, obs⟩])).sends).inFlight)
    (hbase_fl : ∀ m ∈ csBase.inFlight, m ∈ ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la k).inFlight)
    (hbase_pong : ∀ orig h, inFlightPongTimes orig h csBase.inFlight
      = inFlightPongTimes orig h ((unifiedSolution dep lookahead c u knobs).states
          (unifiedWorld dep p) la k).inFlight)
    (hbase_views : csBase.views h₀ = ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la k).views h₀)
    (htm_eq : csNext.timers = (csBase.handle (unifiedSolution dep lookahead c u knobs)
      (unifiedWorld dep p) la h₀ t obs).timers)
    (hbase_tm : csBase.timers = ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la k).timers)
    (hunchg :
      let w := unifiedWorld dep p; let cfg := UnifiedConfig.ofDeployment dep
      let up := paramsOfDeployment dep lookahead c u knobs
      let st := unifiedHostStateAt dep lookahead c u knobs w la h₀ k
      let evH := toHostEvent ⟨(w.clock h₀).read t, obs⟩
      let st0 := if st.ticking then st else { st with epochStart := evH.reading }
      let o := unifiedStepOutcomeCore cfg up h₀ st0 evH.reading evH.obs
      o.state.pend = st0.pend ∧ o.state.probes = st0.probes ∧ o.state.edges = st0.edges
        ∧ o.state.blue = st0.blue ∧ o.state.blueRef = st0.blueRef ∧ o.state.sync = st0.sync)
    (hsends_ok :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let act := σ h₀ (csBase.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])
      (∀ x ∈ act.sends, (∀ t1 t2 t3, x.2.1 ≠ .pong t1 t2 t3) ∧
        ∀ (q : ℕ) (tArr : Time) (F : Finset ℕ), w.network.deliver h₀ x.1 t q = some tArr →
          InFlightCausal dep lookahead c u knobs p la (k + 1)
            { arrival := tArr, reached := w.network.reach h₀ x.1 t q, origin := h₀
              destination := x.1, contents := (x.2.1, x.2.2.authorize (csBase.held h₀ ∪ obs.frames))
              frames := F })) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set cs := σ.states w la k
  have hmono_t : σ.eventTime w la k ≤ σ.eventTime w la (k + 1) :=
    σ.eventTime_mono w la (Nat.le_succ k)
  have hst_upd : ∀ h',
      let s1 := unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
      let s0 := unifiedHostStateAt dep lookahead c u knobs w la h' k
      s1.pend = s0.pend ∧ s1.probes = s0.probes ∧ s1.edges = s0.edges ∧ s1.blue = s0.blue
        ∧ s1.blueRef = s0.blueRef ∧ s1.sync = s0.sync
        ∧ (s0.ticking = true → s1.ticking = true) := by
    intro h'
    by_cases hh : h' = h₀
    · subst hh
      have hst1 : unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
          = (unifiedStepHost Nat.floor Int.floor cfg up h'
              (unifiedHostStateAt dep lookahead c u knobs w la h' k)
              (toHostEvent ⟨(w.clock h').read t, obs⟩)).1 := by
        unfold unifiedHostStateAt; rw [← hcs_eq, hviews h', Function.update_self,
          List.map_append, List.map_singleton]
        unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hst1]
      have hf := unifiedStepHost_state_fields cfg up h'
        (unifiedHostStateAt dep lookahead c u knobs w la h' k)
        (toHostEvent ⟨(w.clock h').read t, obs⟩)
      have h0 := st0_causal_fields (unifiedHostStateAt dep lookahead c u knobs w la h' k)
        (toHostEvent ⟨(w.clock h').read t, obs⟩).reading
      refine ⟨hf.2.2.2.2.2.2.1.trans (hunchg.1.trans h0.1),
        hf.1.trans (hunchg.2.1.trans h0.2.1),
        hf.2.1.trans (hunchg.2.2.1.trans h0.2.2.1),
        hf.2.2.1.trans (hunchg.2.2.2.1.trans h0.2.2.2.1),
        hf.2.2.2.1.trans (hunchg.2.2.2.2.1.trans h0.2.2.2.2.1),
        hf.2.2.2.2.1.trans (hunchg.2.2.2.2.2.trans h0.2.2.2.2.2.1),
        fun _ => hf.2.2.2.2.2.2.2⟩
    · have heq : unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
          = unifiedHostStateAt dep lookahead c u knobs w la h' k := by
        unfold unifiedHostStateAt; rw [← hcs_eq, hviews h', Function.update_of_ne hh]
      rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  have hsa := sendAll_inFlight_and_pongs dep lookahead c u knobs p la (n := k + 1)
    (csBase.observe w h₀ t obs) h₀ t (csBase.held h₀ ∪ obs.frames)
    (σ h₀ (csBase.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])).sends
    (fun m hm => (ih.base.inFlight_causal m (hbase_fl m hm)).mono (Nat.le_succ k))
    (fun x hx q tArr F hd => (hsends_ok x hx).2 q tArr F hd)
  have hfl_pongs : ∀ orig h,
      inFlightPongTimes orig h csNext.inFlight = inFlightPongTimes orig h csBase.inFlight := by
    intro orig h
    rw [hfl_eq]
    obtain ⟨ex, hex_eq, hex_sub⟩ := hsa.2 orig h
    have hnil : (if orig = h₀ then
        (σ h₀ (csBase.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])).sends.filterMap (sendPongTime h)
        else []) = [] := by
      split_ifs
      · refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
        unfold sendPongTime; split_ifs
        · cases hmsg : x.2.1 with
          | pong t1 t2 t3 => exact absurd hmsg ((hsends_ok x hx).1 t1 t2 t3)
          | _ => rfl
        · rfl
      · rfl
    rw [hnil] at hex_sub
    have he0 : ex = [] := List.eq_nil_of_sublist_nil hex_sub
    rw [hex_eq, he0, List.append_nil]; rfl
  have hnext_tm : ∀ tm ∈ csNext.timers,
      tm ∈ cs.timers ∨ (tm.host = h₀ ∧ (w.clock h₀).read t < (w.clock h₀).read tm.time) := by
    intro tm htm; rw [htm_eq] at htm
    rcases handle_new_timers_gt σ w la csBase h₀ t obs htm with h1 | h2
    · exact Or.inl (hbase_tm ▸ h1)
    · exact Or.inr h2
  have htm_sender : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] →
      ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender → tm ∈ cs.timers := by
    intro hne tm htm htmh
    rw [← hcs_eq] at htm
    by_cases hh0 : h₀ = dep.sender
    · subst hh0
      have htick : (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
          ((csBase.views dep.sender).map toHostEvent)).1.ticking = true := by
        rw [hbase_views]; exact ih.sender_ticking_of_edges hne
      have hteq := handle_timers_eq_of_ticking dep lookahead c u knobs w la csBase dep.sender
        t obs hnt htick
      rw [htm_eq, hteq, hbase_tm] at htm; exact htm
    · rcases hnext_tm tm htm with hold | ⟨heq, _⟩
      · exact hold
      · exact absurd (heq.symm.trans htmh) hh0
  have hpong := pong_grid_nodup_of_unchanged dep lookahead c u knobs p la ih htk
    hfl_pongs hbase_pong hnext_tm (fun h orig => congrFun (hst_upd h).2.1 orig) hcs_eq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hpong.1⟩, ?_, hpong.2, ?_⟩
  · dsimp only; intro h orig t1 t2 hp
    rw [(hst_upd h).1] at hp
    obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1 t2 hp
    exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig x hx
    rw [(hst_upd h).2.1] at hx
    obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig x hx
    exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m hm; rw [← hcs_eq, hfl_eq] at hm; exact hsa.1 m hm
  · dsimp only; intro u' v' e he
    rw [(hst_upd dep.sender).2.2.1] at he
    have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
      List.ne_nil_of_mem he
    rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm⟩ | hind
    · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
        fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
    · exact Or.inr (hind.mono (Nat.le_succ k))
  · dsimp only
    have hu := hst_upd dep.sender
    rw [hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1]
    refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
    obtain ⟨j, hj, href, hedg, htm⟩ := ih.base.sender_blue_eq.2 hne
    exact ⟨j, Nat.lt_succ_of_lt hj, href, hedg,
      fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
  · dsimp only; intro h info hh hs hr
    rw [(hst_upd h).2.2.2.2.2.1] at hs
    exact (ih.base.sync_ready h info hh hs hr).mono (Nat.le_succ k)
  · intro m hm; rw [← hcs_eq, hfl_eq] at hm
    exact sendAll_reached_le_arrival w h₀ t _ _ (csBase.observe w h₀ t obs)
      (fun m' hm' => ih.reached_le_arrival m' (hbase_fl m' hm')) m hm
  · dsimp only; intro hne; rw [(hst_upd dep.sender).2.2.1] at hne
    exact (hst_upd dep.sender).2.2.2.2.2.2 (ih.sender_ticking_of_edges hne)

/-- Helper: every audio send produced by `unifiedReceiveFeedback` is `Msg.audio` to `origin`
carrying `unifiedSyncFor cfg p st1 origin` where `st1` shares `edges`/`blue`/`blueRef` with `st`. -/
private theorem unifiedReceiveFeedback_sends_mem (cfg : UnifiedConfig H R ℝ)
    (knobs : UnifiedKnobs ℝ) (p : ProtocolParams ℝ) (orig : H) (st : UnifiedState H R ℝ)
    (now : ℝ) (fbEpoch : ℕ) (missing : List ℕ) (stats : List (Fin R × SpeakerStats))
    {a : H × Msg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (unifiedReceiveFeedback cfg knobs p orig st now fbEpoch missing stats).2) :
    a.1 = orig ∧ ∃ (s1 : UnifiedState H R ℝ), ∃ s f cr tl fr,
      s1.edges = st.edges ∧ s1.blue = st.blue ∧ s1.blueRef = st.blueRef
        ∧ a.2.1 = Msg.audio s f cr tl fr (unifiedSyncFor cfg p s1 orig) := by
  have hfold : ∀ (step : (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) → ℕ →
      (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) (info : SyncInfo R ℝ),
      (∀ acc s z, z ∈ (step acc s).1 → z ∈ acc.1
        ∨ (z.1 = orig ∧ ∃ s' f cr tl fr, z.2.1 = Msg.audio s' f cr tl fr info)) →
      ∀ (qs : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        (∀ z ∈ acc.1, z.1 = orig ∧ ∃ s' f cr tl fr, z.2.1 = Msg.audio s' f cr tl fr info) →
        ∀ z ∈ (qs.foldl step acc).1,
          z.1 = orig ∧ ∃ s' f cr tl fr, z.2.1 = Msg.audio s' f cr tl fr info := by
    intro step info hstep qs; induction qs with
    | nil => intro acc hacc; exact hacc
    | cons s0 ss ih =>
        intro acc hacc; rw [List.foldl_cons]
        refine ih _ fun z hz => ?_
        rcases hstep acc s0 z hz with hold | hnew
        · exact hacc z hold
        · exact hnew
  unfold unifiedReceiveFeedback at ha; dsimp only at ha
  split at ha
  · obtain ⟨h1, s, f, cr, tl, fr, h2⟩ := hfold _ _ (fun acc s z hz => by
      split at hz
      · cases hf : st.cache.find? _ with
        | none => rw [hf] at hz; exact Or.inl hz
        | some e =>
            rw [hf] at hz; rcases List.mem_append.mp hz with h1 | h2
            · exact Or.inl h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact Or.inr ⟨rfl, _, _, _, _, _, rfl⟩
      · exact Or.inl hz) _ ([], _) (fun _ h => absurd h List.not_mem_nil) a ha
    exact ⟨h1, _, s, f, cr, tl, fr, rfl, rfl, rfl, h2⟩
  · dsimp only at ha; exact absurd ha List.not_mem_nil

/-- Helper: every control send produced by `unifiedReceiveAudio` is a `.feedback` to
`cfg.sender`. -/
private theorem unifiedReceiveAudio_sends_mem (cfg : UnifiedConfig H R ℝ)
    (knobs : UnifiedKnobs ℝ) (p : ProtocolParams ℝ) (h : H) (st : UnifiedState H R ℝ)
    (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    {z : H × Msg H R ℝ}
    (hz : z ∈ (unifiedReceiveAudio cfg knobs p h st now seq first capRead tgtLat brought).2) :
    z.1 = cfg.sender ∧ ∃ ep ms stt, z.2 = Msg.feedback ep ms stt := by
  unfold unifiedReceiveAudio at hz; dsimp only at hz
  split at hz
  · simp only [List.mem_singleton] at hz; subst hz
    exact ⟨rfl, _, _, _, rfl⟩
  · cases hz

/-- Helper: `inFlightPongTimes` is unchanged by `eraseIdx q` when `fl[q]` is not a `.pong`. -/
private theorem inFlightPongTimes_eraseIdx_nonpong (orig h : H)
    (fl : List (InFlight H (Msg H R ℝ × CodedSend))) {q : ℕ} (hq : q < fl.length)
    (hnp : ∀ t1 t2 t3, fl[q].contents.1 ≠ .pong t1 t2 t3) :
    inFlightPongTimes orig h (fl.eraseIdx q) = inFlightPongTimes orig h fl := by
  have hsplit : fl = fl.take q ++ fl[q] :: fl.drop (q + 1) := by
    have h1 := List.take_append_drop q fl
    have h2 : fl.drop q = fl[q] :: fl.drop (q + 1) := List.drop_eq_getElem_cons hq
    rw [h2] at h1; exact h1.symm
  have her : fl.eraseIdx q = fl.take q ++ fl.drop (q + 1) := List.eraseIdx_eq_take_drop_succ fl q
  set f : InFlight H (Msg H R ℝ × CodedSend) → Option ℝ := fun x =>
    if x.origin = orig ∧ x.destination = h then
      match x.contents.1 with | .pong _ _ t3 => some t3 | _ => none
    else none
  have hnone : f fl[q] = none := by
    dsimp only [f]; split_ifs
    · cases hm1 : fl[q].contents.1 with
      | pong t1 t2 t3 => exact absurd hm1 (hnp t1 t2 t3)
      | _ => rfl
    · rfl
  change (fl.eraseIdx q).filterMap f = fl.filterMap f
  rw [her]; conv_rhs => rw [hsplit]
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, hnone]

/-- Arrival helper 1: `.feedback`. -/
private theorem causal_step_arrival_feedback (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+) {k q : ℕ}
    (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    {fbEpoch : ℕ} {missing : List ℕ} {stats : List (Fin R × SpeakerStats)}
    (hmc : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].contents.1
      = .feedback fbEpoch missing stats) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set cs := σ.states w la k; set m := cs.inFlight[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
  have hm_caus := ih.base.inFlight_causal m (List.getElem_mem hq)
  have hf_h := handle_fields_sync σ w la csBase m.destination m.arrival obs
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views m.destination
          (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs m.destination
    (csBase.views m.destination) ⟨(w.clock m.destination).read m.arrival, obs⟩
  refine causal_step_pure_host dep lookahead c u p la ih (csBase := csBase) rfl htk
    (by intro h; cases h) hviews
    (by rw [hstep, hf_h.1]) (fun _ hm' => List.mem_of_mem_eraseIdx hm')
    (fun orig h => inFlightPongTimes_eraseIdx_nonpong orig h cs.inFlight hq
      (fun _ _ _ hp => by rw [hmc] at hp; cases hp))
    rfl (by rw [hstep]) rfl ?_ ?_
  · dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs]; rw [hmc]
    unfold unifiedStepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only; intro x hx
    have hmem_cand := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
    dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem_cand
    rw [hmc] at hmem_cand; unfold unifiedStepReceived at hmem_cand; dsimp only at hmem_cand
    by_cases hh : m.destination = (UnifiedConfig.ofDeployment dep).sender
    · rw [ite_eq_left hh, ite_eq_left hh, List.append_nil] at hmem_cand
      obtain ⟨a, ha_mem, ha_eq⟩ := List.mem_map.mp hmem_cand
      obtain ⟨hdst, s1, s, f, cr, tl, fr, he, hb, hr, hmsg⟩ :=
        unifiedReceiveFeedback_sends_mem _ _ _ _ _ _ _ _ _ ha_mem
      have hst0 := st0_causal_fields (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
        ((w.clock m.destination).read m.arrival)
      have hst_eq : (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) m.destination
          ((csBase.views m.destination).map toHostEvent)).1
          = unifiedHostStateAt dep lookahead c u knobs w la dep.sender k := by
        unfold unifiedHostStateAt; rw [hh]; rfl
      dsimp only at he hb hr
      rw [hst_eq] at he hb hr
      have he' : s1.edges = (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges :=
        he.trans hst0.2.2.1
      have hb' : s1.blue = (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).blue :=
        hb.trans hst0.2.2.2.1
      have hr' : s1.blueRef
          = (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).blueRef :=
        hr.trans hst0.2.2.2.2.1
      simp only [Prod.mk.injEq] at ha_eq
      have hx1 : x.1 = m.origin := ha_eq.1.symm.trans hdst
      have hx2 : x.2.1 = Msg.audio s f cr tl fr (unifiedSyncFor cfg P s1 m.origin) :=
        ha_eq.2.symm.trans hmsg
      refine ⟨fun _ _ _ hp => (by rw [hx2] at hp; cases hp), fun _ _ _ _ => ?_⟩
      refine ⟨by rw [hx1]; exact hm_caus.1.symm, ?_⟩
      rw [hx2]; refine ⟨hh, fun hre => ?_⟩
      rw [hx1]
      have hinv_b := ih.base.sender_blue_eq
      exact readySyncWitness_of_sender_blue dep lookahead c u knobs p la
        (hb'.trans (hinv_b.1.trans (by rw [he', hr'])))
        (fun hne => by
          rw [he'] at hne
          obtain ⟨j, hj, hbr, hed, _⟩ := hinv_b.2 hne
          exact ⟨j, Nat.lt_succ_of_lt hj, hr'.trans hbr, he'.trans hed⟩) hre
    · rw [ite_eq_right hh, ite_eq_right hh, List.append_nil] at hmem_cand; cases hmem_cand

/-- Arrival helper 2: `.ping`. -/
private theorem causal_step_arrival_ping (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+) {k q : ℕ}
    (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    {t1 : ℝ}
    (hmc : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].contents.1
      = .ping t1) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set cs := σ.states w la k; set m := cs.inFlight[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
  set evH : HostEvent H R ℝ := toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩
  have hm_caus := ih.base.inFlight_causal m (List.getElem_mem hq)
  have hm_reach_le := ih.reached_le_arrival m (List.getElem_mem hq)
  have hmono_t := σ.eventTime_mono w la (Nat.le_succ k)
  have hf_h := handle_fields_sync σ w la csBase m.destination m.arrival obs
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views m.destination
          (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hst_other : ∀ h', h' ≠ m.destination →
      unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' hh => by
    unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
  have hst_dst : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH).1 := by
    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
      List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfields := unifiedStepHost_state_fields cfg up m.destination
    (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH
  set st := unifiedHostStateAt dep lookahead c u knobs w la m.destination k
  have hst0 := st0_causal_fields st ((w.clock m.destination).read m.arrival)
  have hzero_sends : (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends = [] := by
    have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs m.destination
      (csBase.views m.destination) ⟨(w.clock m.destination).read m.arrival, obs⟩
    dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hsends_sub
    rw [hmc] at hsends_sub; unfold unifiedStepReceived at hsends_sub; dsimp only at hsends_sub
    have hnil : ((if m.destination = cfg.sender then List.map (fun a : H × Msg H R ℝ × ℕ × ℕ =>
        (a.1, a.2.1)) [] else []) ++ []) = [] := by split_ifs <;> rfl
    rw [hnil] at hsends_sub
    exact List.map_eq_nil_iff.mp (List.eq_nil_of_sublist_nil hsends_sub)
  have hfl_eq : (σ.states w la (k + 1)).inFlight = csBase.inFlight := by
    rw [hstep, hf_h.1, hzero_sends]; rfl
  have hnext_tm : ∀ tm ∈ (σ.states w la (k + 1)).timers,
      tm ∈ cs.timers ∨ (tm.host = m.destination
        ∧ (w.clock m.destination).read m.arrival < (w.clock m.destination).read tm.time) := by
    intro tm htm; rw [hstep] at htm
    exact handle_new_timers_gt σ w la csBase m.destination m.arrival obs htm
  have htm_sender : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] →
      ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender → tm ∈ cs.timers := by
    intro hne tm htm htmh
    by_cases hh0 : m.destination = dep.sender
    · have htick : (runUnifiedHostStep Nat.floor Int.floor cfg up m.destination
          ((csBase.views m.destination).map toHostEvent)).1.ticking = true := by
        rw [hh0]; exact ih.sender_ticking_of_edges hne
      have hteq := handle_timers_eq_of_ticking dep lookahead c u knobs w la csBase
        m.destination m.arrival obs (by intro h; cases h) htick
      rw [hstep, hteq] at htm; exact htm
    · rcases hnext_tm tm htm with hold | ⟨heq, _⟩
      · exact hold
      · exact absurd (heq.symm.trans htmh) hh0
  have hst_unchg : ∀ h',
      let s1 := unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
      let s0 := unifiedHostStateAt dep lookahead c u knobs w la h' k
      s1.probes = s0.probes ∧ s1.edges = s0.edges ∧ s1.blue = s0.blue
        ∧ s1.blueRef = s0.blueRef ∧ s1.sync = s0.sync
        ∧ (s0.ticking = true → s1.ticking = true) := by
    intro h'; by_cases hh : h' = m.destination
    · subst hh; rw [hst_dst]
      have ho : let st0 := if st.ticking then st else { st with epochStart := evH.reading }
          let o := unifiedStepOutcomeCore cfg up m.destination st0 evH.reading evH.obs
          o.state.probes = st0.probes ∧ o.state.edges = st0.edges ∧ o.state.blue = st0.blue
          ∧ o.state.blueRef = st0.blueRef ∧ o.state.sync = st0.sync := by
        dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
        unfold unifiedStepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hfields.1.trans (ho.1.trans hst0.2.1),
        hfields.2.1.trans (ho.2.1.trans hst0.2.2.1),
        hfields.2.2.1.trans (ho.2.2.1.trans hst0.2.2.2.1),
        hfields.2.2.2.1.trans (ho.2.2.2.1.trans hst0.2.2.2.2.1),
        hfields.2.2.2.2.1.trans (ho.2.2.2.2.trans hst0.2.2.2.2.2.1),
        fun _ => hfields.2.2.2.2.2.2.2⟩
    · rw [hst_other h' hh]; exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  have hpong := pong_grid_nodup_of_unchanged dep lookahead c u knobs p la ih (csBase := csBase) htk
    (fun orig h => by rw [hfl_eq])
    (fun orig h => inFlightPongTimes_eraseIdx_nonpong orig h cs.inFlight hq
      (fun _ _ _ hp => by rw [hmc] at hp; cases hp))
    hnext_tm (fun h orig => congrFun (hst_unchg h).1 orig) rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hpong.1⟩, ?_, hpong.2, ?_⟩
  · dsimp only; intro h orig t1' t2' hp
    by_cases hh : h = m.destination
    · subst hh; rw [hst_dst, hfields.2.2.2.2.2.2.1] at hp
      dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs] at hp; rw [hmc] at hp
      unfold unifiedStepReceived at hp; dsimp only at hp
      have hpend_upd : ∀ (b : Bool) (s0 : UnifiedState H R ℝ),
          (if b = true then { s0 with pend := (Function.update s0.pend m.origin
              (some (t1, (w.clock m.destination).read m.reached))) } else s0).pend orig
            = some (t1', t2') →
          (orig = m.origin ∧ t1' = t1 ∧ t2' = (w.clock m.destination).read m.reached)
            ∨ s0.pend orig = some (t1', t2') := fun b s0 h => by
        cases b with
        | true =>
            rw [ite_eq_left rfl] at h; dsimp only at h
            by_cases ho : orig = m.origin
            · subst ho; rw [Function.update_self] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
            · rw [Function.update_of_ne ho] at h; exact Or.inr h
        | false => rw [ite_eq_right (by decide)] at h; exact Or.inr h
      rcases hpend_upd _ _ hp with ⟨rfl, rfl, rfl⟩ | hold
      · have hm2 := hm_caus.2; rw [hmc] at hm2
        obtain ⟨t₁, h1, h2, h3⟩ := hm2
        exact ⟨hm_caus.1, t₁, m.reached, h1, h2, hm_reach_le.trans (htk ▸ hmono_t), h3, rfl⟩
      · dsimp only at hold; rw [hst0.1] at hold
        obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal _ orig t1' t2' hold
        exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
    · rw [hst_other h hh] at hp
      obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1' t2' hp
      exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig x hx; rw [(hst_unchg h).1] at hx
    obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig x hx; exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m' hm'; rw [hfl_eq] at hm'
    exact (ih.base.inFlight_causal m' (List.mem_of_mem_eraseIdx hm')).mono (Nat.le_succ k)
  · dsimp only; intro u' v' e he; rw [(hst_unchg dep.sender).2.1] at he
    have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
      List.ne_nil_of_mem he
    rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm⟩ | hind
    · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
        fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
    · exact Or.inr (hind.mono (Nat.le_succ k))
  · dsimp only; have hu := hst_unchg dep.sender
    rw [hu.2.1, hu.2.2.1, hu.2.2.2.1]
    refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
    obtain ⟨j, hj, href, hedg, htm⟩ := ih.base.sender_blue_eq.2 hne
    exact ⟨j, Nat.lt_succ_of_lt hj, href, hedg,
      fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
  · dsimp only; intro h info hh hs hr; rw [(hst_unchg h).2.2.2.2.1] at hs
    exact (ih.base.sync_ready h info hh hs hr).mono (Nat.le_succ k)
  · intro m' hm'; rw [hfl_eq] at hm'
    exact ih.reached_le_arrival m' (List.mem_of_mem_eraseIdx hm')
  · dsimp only; intro hne; rw [(hst_unchg dep.sender).2.1] at hne
    exact (hst_unchg dep.sender).2.2.2.2.2 (ih.sender_ticking_of_edges hne)

/-- Arrival helper 3: `.sync`. -/
private theorem causal_step_arrival_sync (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+) {k q : ℕ}
    (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    {info : SyncInfo R ℝ}
    (hmc : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].contents.1
      = .sync info) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set cs := σ.states w la k; set m := cs.inFlight[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
  set evH : HostEvent H R ℝ := toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩
  have hm_caus := ih.base.inFlight_causal m (List.getElem_mem hq)
  have hmono_t := σ.eventTime_mono w la (Nat.le_succ k)
  have hf_h := handle_fields_sync σ w la csBase m.destination m.arrival obs
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views m.destination
          (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hst_other : ∀ h', h' ≠ m.destination →
      unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' hh => by
    unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
  have hst_dst : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH).1 := by
    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
      List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfields := unifiedStepHost_state_fields cfg up m.destination
    (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH
  set st := unifiedHostStateAt dep lookahead c u knobs w la m.destination k
  have hst0 := st0_causal_fields st ((w.clock m.destination).read m.arrival)
  have hzero_sends : (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends = [] := by
    have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs m.destination
      (csBase.views m.destination) ⟨(w.clock m.destination).read m.arrival, obs⟩
    dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hsends_sub
    rw [hmc] at hsends_sub; unfold unifiedStepReceived at hsends_sub; dsimp only at hsends_sub
    have hnil : ((if m.destination = cfg.sender then List.map (fun a : H × Msg H R ℝ × ℕ × ℕ =>
        (a.1, a.2.1)) [] else []) ++ []) = [] := by split_ifs <;> rfl
    rw [hnil] at hsends_sub
    exact List.map_eq_nil_iff.mp (List.eq_nil_of_sublist_nil hsends_sub)
  have hfl_eq : (σ.states w la (k + 1)).inFlight = csBase.inFlight := by
    rw [hstep, hf_h.1, hzero_sends]; rfl
  have hnext_tm : ∀ tm ∈ (σ.states w la (k + 1)).timers,
      tm ∈ cs.timers ∨ (tm.host = m.destination
        ∧ (w.clock m.destination).read m.arrival < (w.clock m.destination).read tm.time) := by
    intro tm htm; rw [hstep] at htm
    exact handle_new_timers_gt σ w la csBase m.destination m.arrival obs htm
  have htm_sender : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] →
      ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender → tm ∈ cs.timers := by
    intro hne tm htm htmh
    by_cases hh0 : m.destination = dep.sender
    · have htick : (runUnifiedHostStep Nat.floor Int.floor cfg up m.destination
          ((csBase.views m.destination).map toHostEvent)).1.ticking = true := by
        rw [hh0]; exact ih.sender_ticking_of_edges hne
      have hteq := handle_timers_eq_of_ticking dep lookahead c u knobs w la csBase
        m.destination m.arrival obs (by intro h; cases h) htick
      rw [hstep, hteq] at htm; exact htm
    · rcases hnext_tm tm htm with hold | ⟨heq, _⟩
      · exact hold
      · exact absurd (heq.symm.trans htmh) hh0
  have happ_keep : ∀ s : UnifiedState H R ℝ,
      (unifiedApplySync up.knobs.latGrid s info).pend = s.pend
      ∧ (unifiedApplySync up.knobs.latGrid s info).probes = s.probes
      ∧ (unifiedApplySync up.knobs.latGrid s info).edges = s.edges
      ∧ (unifiedApplySync up.knobs.latGrid s info).blue = s.blue
      ∧ (unifiedApplySync up.knobs.latGrid s info).blueRef = s.blueRef := fun s => by
    unfold unifiedApplySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hst_unchg : ∀ h',
      let s1 := unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
      let s0 := unifiedHostStateAt dep lookahead c u knobs w la h' k
      s1.pend = s0.pend ∧ s1.probes = s0.probes ∧ s1.edges = s0.edges ∧ s1.blue = s0.blue
        ∧ s1.blueRef = s0.blueRef ∧ (s0.ticking = true → s1.ticking = true) := by
    intro h'; by_cases hh : h' = m.destination
    · subst hh; rw [hst_dst]
      have ho : let st0 := if st.ticking then st else { st with epochStart := evH.reading }
          let o := unifiedStepOutcomeCore cfg up m.destination st0 evH.reading evH.obs
          o.state.pend = st0.pend ∧ o.state.probes = st0.probes ∧ o.state.edges = st0.edges
          ∧ o.state.blue = st0.blue ∧ o.state.blueRef = st0.blueRef := by
        dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
        unfold unifiedStepReceived; dsimp only
        by_cases hs : m.destination = cfg.sender
        · rw [ite_eq_left hs]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hs]; exact happ_keep _
      exact ⟨hfields.2.2.2.2.2.2.1.trans (ho.1.trans hst0.1),
        hfields.1.trans (ho.2.1.trans hst0.2.1),
        hfields.2.1.trans (ho.2.2.1.trans hst0.2.2.1),
        hfields.2.2.1.trans (ho.2.2.2.1.trans hst0.2.2.2.1),
        hfields.2.2.2.1.trans (ho.2.2.2.2.trans hst0.2.2.2.2.1),
        fun _ => hfields.2.2.2.2.2.2.2⟩
    · rw [hst_other h' hh]; exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  have hpong := pong_grid_nodup_of_unchanged dep lookahead c u knobs p la ih (csBase := csBase) htk
    (fun orig h => by rw [hfl_eq])
    (fun orig h => inFlightPongTimes_eraseIdx_nonpong orig h cs.inFlight hq
      (fun _ _ _ hp => by rw [hmc] at hp; cases hp))
    hnext_tm (fun h orig => congrFun (hst_unchg h).2.1 orig) rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hpong.1⟩, ?_, hpong.2, ?_⟩
  · dsimp only; intro h orig t1' t2' hp; rw [(hst_unchg h).1] at hp
    obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1' t2' hp
    exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig x hx; rw [(hst_unchg h).2.1] at hx
    obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig x hx; exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m' hm'; rw [hfl_eq] at hm'
    exact (ih.base.inFlight_causal m' (List.mem_of_mem_eraseIdx hm')).mono (Nat.le_succ k)
  · dsimp only; intro u' v' e he; rw [(hst_unchg dep.sender).2.2.1] at he
    have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
      List.ne_nil_of_mem he
    rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm⟩ | hind
    · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
        fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
    · exact Or.inr (hind.mono (Nat.le_succ k))
  · dsimp only; have hu := hst_unchg dep.sender
    rw [hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1]
    refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
    obtain ⟨j, hj, href, hedg, htm⟩ := ih.base.sender_blue_eq.2 hne
    exact ⟨j, Nat.lt_succ_of_lt hj, href, hedg,
      fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
  · dsimp only; intro h info' hh hs hr
    by_cases hhd : h = m.destination
    · subst hhd; rw [hst_dst, hfields.2.2.2.2.1] at hs
      dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs] at hs; rw [hmc] at hs
      unfold unifiedStepReceived at hs; dsimp only at hs
      have hne_cfg : m.destination ≠ cfg.sender := hh
      rw [ite_eq_right hne_cfg] at hs
      have hm2 := hm_caus.2; rw [hmc] at hm2
      exact unifiedApplySync_sync_ready
        (fun prev hp hpr => by
          dsimp only at hp
          exact (ih.base.sync_ready m.destination prev hh
            (hst0.2.2.2.2.2.1 ▸ hp) hpr).mono (Nat.le_succ k))
        (fun hri => (hm2.2 hri).mono (Nat.le_succ k)) info' hs hr
    · rw [hst_other h hhd] at hs
      exact (ih.base.sync_ready h info' hh hs hr).mono (Nat.le_succ k)
  · intro m' hm'; rw [hfl_eq] at hm'
    exact ih.reached_le_arrival m' (List.mem_of_mem_eraseIdx hm')
  · dsimp only; intro hne; rw [(hst_unchg dep.sender).2.2.1] at hne
    exact (hst_unchg dep.sender).2.2.2.2.2 (ih.sender_ticking_of_edges hne)

/-- Arrival helper 4: `.audio`. -/
private theorem causal_step_arrival_audio (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+) {k q : ℕ}
    (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    {seq first : ℕ} {capRead tgtLat : ℝ} {fresh : Bool} {info : SyncInfo R ℝ}
    (hmc : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].contents.1
      = .audio seq first capRead tgtLat fresh info) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set cs := σ.states w la k; set m := cs.inFlight[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
  set evH : HostEvent H R ℝ := toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩
  have hm_caus := ih.base.inFlight_causal m (List.getElem_mem hq)
  have hmono_t := σ.eventTime_mono w la (Nat.le_succ k)
  have hf_h := handle_fields_sync σ w la csBase m.destination m.arrival obs
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views m.destination
          (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hst_other : ∀ h', h' ≠ m.destination →
      unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' hh => by
    unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
  have hst_dst : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH).1 := by
    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
      List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfields := unifiedStepHost_state_fields cfg up m.destination
    (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH
  set st := unifiedHostStateAt dep lookahead c u knobs w la m.destination k
  have hst0 := st0_causal_fields st ((w.clock m.destination).read m.arrival)
  have hsends_fb : ∀ x ∈ (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends,
      (∀ t1 t2 t3, x.2.1 ≠ .pong t1 t2 t3)
      ∧ ∀ (q' : ℕ) (tArr : Time) (F : Finset ℕ),
          w.network.deliver m.destination x.1 m.arrival q' = some tArr →
          InFlightCausal dep lookahead c u knobs p la (k + 1)
            { arrival := tArr, reached := w.network.reach m.destination x.1 m.arrival q'
              origin := m.destination, destination := x.1
              contents := (x.2.1, x.2.2.authorize (csBase.held m.destination ∪ obs.frames))
              frames := F } := by
    intro x hx
    have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs m.destination
      (csBase.views m.destination) ⟨(w.clock m.destination).read m.arrival, obs⟩
    have hmem_cand := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
    dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem_cand
    rw [hmc] at hmem_cand; unfold unifiedStepReceived at hmem_cand; dsimp only at hmem_cand
    by_cases hskip : m.destination = (UnifiedConfig.ofDeployment dep).sender
        ∨ m.origin ≠ (UnifiedConfig.ofDeployment dep).sender
    · rw [ite_eq_left hskip] at hmem_cand
      by_cases hs : m.destination = (UnifiedConfig.ofDeployment dep).sender
      · rw [ite_eq_left hs] at hmem_cand; cases hmem_cand
      · rw [ite_eq_right hs] at hmem_cand; cases hmem_cand
    · rw [ite_eq_right hskip] at hmem_cand
      have hne_s : m.destination ≠ (UnifiedConfig.ofDeployment dep).sender :=
        fun h => hskip (Or.inl h)
      rw [ite_eq_right hne_s, List.nil_append] at hmem_cand
      obtain ⟨hx1, ep, ms, stt, hx2⟩ :=
        unifiedReceiveAudio_sends_mem (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs).knobs
          (paramsOfDeployment dep lookahead c u knobs).base
          m.destination _ ((w.clock m.destination).read m.arrival)
          seq first capRead tgtLat _ hmem_cand
      dsimp only at hx1 hx2
      refine ⟨fun _ _ _ hp => (by rw [hx2] at hp; cases hp), fun _ _ _ _ => ?_⟩
      refine ⟨by rw [hx1]; exact hne_s, ?_⟩; rw [hx2]; trivial
  have hsa := sendAll_inFlight_and_pongs dep lookahead c u knobs p la (n := k + 1)
    (csBase.observe w m.destination m.arrival obs) m.destination m.arrival
    (csBase.held m.destination ∪ obs.frames)
    (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends
    (fun m' hm' => (ih.base.inFlight_causal m' (List.mem_of_mem_eraseIdx hm')).mono (Nat.le_succ k))
    (fun x hx q' tArr F hd => (hsends_fb x hx).2 q' tArr F hd)
  have hfl_pongs : ∀ orig h,
      inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
        = inFlightPongTimes orig h csBase.inFlight := by
    intro orig h; rw [hstep, hf_h.1]
    obtain ⟨ex, hex_eq, hex_sub⟩ := hsa.2 orig h
    have hnil : (if orig = m.destination then
        (σ m.destination (csBase.views m.destination
          ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends.filterMap (sendPongTime h)
        else []) = [] := by
      split_ifs
      · refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
        unfold sendPongTime; split_ifs
        · cases h1 : x.2.1 with
          | pong t1 t2 t3 => exact absurd h1 ((hsends_fb x hx).1 t1 t2 t3)
          | _ => rfl
        · rfl
      · rfl
    rw [hnil] at hex_sub
    rw [hex_eq, List.eq_nil_of_sublist_nil hex_sub, List.append_nil]; rfl
  have hnext_tm : ∀ tm ∈ (σ.states w la (k + 1)).timers,
      tm ∈ cs.timers ∨ (tm.host = m.destination
        ∧ (w.clock m.destination).read m.arrival < (w.clock m.destination).read tm.time) := by
    intro tm htm; rw [hstep] at htm
    exact handle_new_timers_gt σ w la csBase m.destination m.arrival obs htm
  have htm_sender : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] →
      ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender → tm ∈ cs.timers := by
    intro hne tm htm htmh
    by_cases hh0 : m.destination = dep.sender
    · have htick : (runUnifiedHostStep Nat.floor Int.floor cfg up m.destination
          ((csBase.views m.destination).map toHostEvent)).1.ticking = true := by
        rw [hh0]; exact ih.sender_ticking_of_edges hne
      have hteq := handle_timers_eq_of_ticking dep lookahead c u knobs w la csBase
        m.destination m.arrival obs (by intro h; cases h) htick
      rw [hstep, hteq] at htm; exact htm
    · rcases hnext_tm tm htm with hold | ⟨heq, _⟩
      · exact hold
      · exact absurd (heq.symm.trans htmh) hh0
  have happ_keep : ∀ s : UnifiedState H R ℝ,
      (unifiedApplySync up.knobs.latGrid s info).pend = s.pend
      ∧ (unifiedApplySync up.knobs.latGrid s info).probes = s.probes
      ∧ (unifiedApplySync up.knobs.latGrid s info).edges = s.edges
      ∧ (unifiedApplySync up.knobs.latGrid s info).blue = s.blue
      ∧ (unifiedApplySync up.knobs.latGrid s info).blueRef = s.blueRef := fun s => by
    unfold unifiedApplySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hst_unchg : ∀ h',
      let s1 := unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
      let s0 := unifiedHostStateAt dep lookahead c u knobs w la h' k
      s1.pend = s0.pend ∧ s1.probes = s0.probes ∧ s1.edges = s0.edges ∧ s1.blue = s0.blue
        ∧ s1.blueRef = s0.blueRef ∧ (s0.ticking = true → s1.ticking = true) := by
    intro h'; by_cases hh : h' = m.destination
    · subst hh; rw [hst_dst]
      have ho : let st0 := if st.ticking then st else { st with epochStart := evH.reading }
          let o := unifiedStepOutcomeCore cfg up m.destination st0 evH.reading evH.obs
          o.state.pend = st0.pend ∧ o.state.probes = st0.probes ∧ o.state.edges = st0.edges
          ∧ o.state.blue = st0.blue ∧ o.state.blueRef = st0.blueRef := by
        dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
        unfold unifiedStepReceived; dsimp only
        by_cases hskip : m.destination = cfg.sender ∨ m.origin ≠ cfg.sender
        · rw [ite_eq_left hskip]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hskip]; unfold unifiedReceiveAudio; dsimp only; exact happ_keep _
      exact ⟨hfields.2.2.2.2.2.2.1.trans (ho.1.trans hst0.1),
        hfields.1.trans (ho.2.1.trans hst0.2.1),
        hfields.2.1.trans (ho.2.2.1.trans hst0.2.2.1),
        hfields.2.2.1.trans (ho.2.2.2.1.trans hst0.2.2.2.1),
        hfields.2.2.2.1.trans (ho.2.2.2.2.trans hst0.2.2.2.2.1),
        fun _ => hfields.2.2.2.2.2.2.2⟩
    · rw [hst_other h' hh]; exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  have hpong := pong_grid_nodup_of_unchanged dep lookahead c u knobs p la ih (csBase := csBase) htk
    hfl_pongs
    (fun orig h => inFlightPongTimes_eraseIdx_nonpong orig h cs.inFlight hq
      (fun _ _ _ hp => by rw [hmc] at hp; cases hp))
    hnext_tm (fun h orig => congrFun (hst_unchg h).2.1 orig) rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hpong.1⟩, ?_, hpong.2, ?_⟩
  · dsimp only; intro h orig t1' t2' hp; rw [(hst_unchg h).1] at hp
    obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1' t2' hp
    exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig x hx; rw [(hst_unchg h).2.1] at hx
    obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig x hx; exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m' hm'; rw [hstep, hf_h.1] at hm'; exact hsa.1 m' hm'
  · dsimp only; intro u' v' e he; rw [(hst_unchg dep.sender).2.2.1] at he
    have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
      List.ne_nil_of_mem he
    rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm⟩ | hind
    · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
        fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
    · exact Or.inr (hind.mono (Nat.le_succ k))
  · dsimp only; have hu := hst_unchg dep.sender
    rw [hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1]
    refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
    obtain ⟨j, hj, href, hedg, htm⟩ := ih.base.sender_blue_eq.2 hne
    exact ⟨j, Nat.lt_succ_of_lt hj, href, hedg,
      fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
  · dsimp only; intro h info' hh hs hr
    by_cases hhd : h = m.destination
    · subst hhd; rw [hst_dst, hfields.2.2.2.2.1] at hs
      dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs] at hs; rw [hmc] at hs
      unfold unifiedStepReceived at hs; dsimp only at hs
      by_cases hskip : m.destination = cfg.sender ∨ m.origin ≠ cfg.sender
      · rw [ite_eq_left hskip] at hs
        exact (ih.base.sync_ready m.destination info' hh (hst0.2.2.2.2.2.1 ▸ hs) hr).mono
          (Nat.le_succ k)
      · rw [ite_eq_right hskip] at hs
        unfold unifiedReceiveAudio at hs; dsimp only at hs
        have hm2 := hm_caus.2; rw [hmc] at hm2
        exact unifiedApplySync_sync_ready
          (fun prev hp hpr => by
            dsimp only at hp
            exact (ih.base.sync_ready m.destination prev hh
              (hst0.2.2.2.2.2.1 ▸ hp) hpr).mono (Nat.le_succ k))
          (fun hri => (hm2.2 hri).mono (Nat.le_succ k)) info' hs hr
    · rw [hst_other h hhd] at hs
      exact (ih.base.sync_ready h info' hh hs hr).mono (Nat.le_succ k)
  · intro m' hm'; rw [hstep, hf_h.1] at hm'
    exact sendAll_reached_le_arrival w m.destination m.arrival _ _
      (csBase.observe w m.destination m.arrival obs)
      (fun m'' hm'' => ih.reached_le_arrival m'' (List.mem_of_mem_eraseIdx hm'')) m' hm'
  · dsimp only; intro hne; rw [(hst_unchg dep.sender).2.2.1] at hne
    exact (hst_unchg dep.sender).2.2.2.2.2 (ih.sender_ticking_of_edges hne)

/-- Arrival helper 5: `.edgeReport`. -/
private theorem causal_step_arrival_edgeReport (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {k q : ℕ} (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    {peer : H} {e_raw : EdgeEst ℝ}
    (hmc : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].contents.1
      = .edgeReport peer e_raw) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set cs := σ.states w la k; set m := cs.inFlight[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
  set evH : HostEvent H R ℝ := toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩
  have hm_caus := ih.base.inFlight_causal m (List.getElem_mem hq)
  have hm2 := hm_caus.2; rw [hmc] at hm2
  have hdst_s : m.destination = dep.sender := hm2.2.1
  have hmono_t := σ.eventTime_mono w la (Nat.le_succ k)
  have hf_h := handle_fields_sync σ w la csBase m.destination m.arrival obs
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views m.destination
          (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hst_other : ∀ h', h' ≠ m.destination →
      unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' hh => by
    unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
  have hst_dst : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH).1 := by
    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
      List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfields := unifiedStepHost_state_fields cfg up m.destination
    (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH
  set st := unifiedHostStateAt dep lookahead c u knobs w la m.destination k
  have hst0 := st0_causal_fields st ((w.clock m.destination).read m.arrival)
  have hst_eq_s : st = unifiedHostStateAt dep lookahead c u knobs w la dep.sender k := by
    dsimp only [st]; rw [hdst_s]
  have hzero_sends : (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends = [] := by
    have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs m.destination
      (csBase.views m.destination) ⟨(w.clock m.destination).read m.arrival, obs⟩
    dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hsends_sub
    rw [hmc] at hsends_sub; unfold unifiedStepReceived at hsends_sub; dsimp only at hsends_sub
    have hnil : ∀ (b : Prop) [Decidable b] (s1 s2 : UnifiedState H R ℝ),
        ((if m.destination = cfg.sender then List.map (fun a : H × Msg H R ℝ × ℕ × ℕ =>
            (a.1, a.2.1))
            (if b then (⟨s1, [], [], []⟩ : UnifiedOutcome H R ℝ) else ⟨s2, [], [], []⟩).audio
          else [])
          ++ (if b then (⟨s1, [], [], []⟩ : UnifiedOutcome H R ℝ) else ⟨s2, [], [], []⟩).ctrl)
          = [] := by
      intro b _ s1 s2; split_ifs <;> rfl
    rw [hnil] at hsends_sub
    exact List.map_eq_nil_iff.mp (List.eq_nil_of_sublist_nil hsends_sub)
  have hfl_eq : (σ.states w la (k + 1)).inFlight = csBase.inFlight := by
    rw [hstep, hf_h.1, hzero_sends]; rfl
  have hnext_tm : ∀ tm ∈ (σ.states w la (k + 1)).timers,
      tm ∈ cs.timers ∨ (tm.host = m.destination
        ∧ (w.clock m.destination).read m.arrival < (w.clock m.destination).read tm.time) := by
    intro tm htm; rw [hstep] at htm
    exact handle_new_timers_gt σ w la csBase m.destination m.arrival obs htm
  have htm_sender : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] →
      ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender → tm ∈ cs.timers := by
    intro hne tm htm htmh
    have htick : (runUnifiedHostStep Nat.floor Int.floor cfg up m.destination
        ((csBase.views m.destination).map toHostEvent)).1.ticking = true := by
      rw [hdst_s]; exact ih.sender_ticking_of_edges hne
    have hteq := handle_timers_eq_of_ticking dep lookahead c u knobs w la csBase
      m.destination m.arrival obs (by intro h; cases h) htick
    rw [hstep, hteq] at htm; exact htm
  have hst_unchg : ∀ h',
      let s1 := unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
      let s0 := unifiedHostStateAt dep lookahead c u knobs w la h' k
      s1.pend = s0.pend ∧ s1.probes = s0.probes ∧ s1.sync = s0.sync := by
    intro h'; by_cases hh : h' = m.destination
    · subst hh; rw [hst_dst]
      have ho : let st0 := if st.ticking then st else { st with epochStart := evH.reading }
          let o := unifiedStepOutcomeCore cfg up m.destination st0 evH.reading evH.obs
          o.state.pend = st0.pend ∧ o.state.probes = st0.probes ∧ o.state.sync = st0.sync := by
        dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
        unfold unifiedStepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨hfields.2.2.2.2.2.2.1.trans (ho.1.trans hst0.1),
        hfields.1.trans (ho.2.1.trans hst0.2.1),
        hfields.2.2.2.2.1.trans (ho.2.2.trans hst0.2.2.2.2.2.1)⟩
    · rw [hst_other h' hh]; exact ⟨rfl, rfl, rfl⟩
  set now_rx := (w.clock dep.sender).read m.arrival
  set ref := min now_rx (e_raw.refTime
    - ((edgeLookup st.edges dep.sender m.origin).map fun eo => eo.offsetAt now_rx).getD 0)
  have hcond_eq :
      let stS := unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
      (stS.edges = st.edges ∧ stS.blue = st.blue ∧ stS.blueRef = st.blueRef)
      ∨ (m.origin ≠ peer ∧ peer ≠ dep.sender ∧ 0 < e_raw.minRtt
          ∧ (edgeLookup st.edges dep.sender m.origin).isSome = true
          ∧ stS.edges = setEdge st.edges m.origin peer ⟨e_raw.off, e_raw.slope, ref, e_raw.minRtt⟩
          ∧ stS.blue = blindBlueSolve cfg P stS.edges now_rx
          ∧ stS.blueRef = now_rx) := by
    have hstS_eq : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
        = (unifiedStepHost Nat.floor Int.floor cfg up m.destination st evH).1 := by
      rw [← hdst_s, hst_dst]
    dsimp only; rw [hstS_eq, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1]
    dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
    unfold unifiedStepReceived; dsimp only
    rw [hst0.2.2.1, hst0.2.2.2.1, hst0.2.2.2.2.1]
    set ref_m := min ((w.clock m.destination).read m.arrival) (e_raw.refTime
      - ((edgeLookup st.edges cfg.sender m.origin).map
          fun eo => eo.offsetAt ((w.clock m.destination).read m.arrival)).getD 0)
    by_cases hgd : m.destination = cfg.sender ∧ m.origin ≠ peer ∧ peer ≠ cfg.sender
        ∧ 0 < e_raw.minRtt ∧ (edgeLookup st.edges cfg.sender m.origin).isSome = true
        ∧ ((edgeLookup st.edges m.origin peer).all fun old => decide (old.refTime ≤ ref_m)) = true
    · right; rw [ite_eq_left hgd]
      refine ⟨hgd.2.1, hgd.2.2.1, hgd.2.2.2.1, hgd.2.2.2.2.1, ?_, ?_, ?_⟩
      · dsimp only [ref_m, ref, now_rx]; rw [hdst_s]; rfl
      · dsimp only [ref_m, ref, now_rx]; rw [hdst_s]
      · dsimp only [now_rx]; rw [hdst_s]
    · left; rw [ite_eq_right hgd]; exact ⟨rfl, rfl, rfl⟩
  have hpong := pong_grid_nodup_of_unchanged dep lookahead c u knobs p la ih (csBase := csBase) htk
    (fun orig h => by rw [hfl_eq])
    (fun orig h => inFlightPongTimes_eraseIdx_nonpong orig h cs.inFlight hq
      (fun _ _ _ hp => by rw [hmc] at hp; cases hp))
    hnext_tm (fun h orig => congrFun (hst_unchg h).2.1 orig) rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hpong.1⟩, ?_, hpong.2, ?_⟩
  · dsimp only; intro h orig t1' t2' hp; rw [(hst_unchg h).1] at hp
    obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1' t2' hp
    exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig x hx; rw [(hst_unchg h).2.1] at hx
    obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig x hx; exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m' hm'; rw [hfl_eq] at hm'
    exact (ih.base.inFlight_causal m' (List.mem_of_mem_eraseIdx hm')).mono (Nat.le_succ k)
  · dsimp only; intro u' v' e he
    rcases hcond_eq with ⟨hed, _, _⟩ | ⟨hne_op, hne_ps, _, hsome, hed, _, _⟩
    · rw [hed, hst_eq_s] at he
      have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
        List.ne_nil_of_mem he
      rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm⟩ | hind
      · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
          fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
      · exact Or.inr (hind.mono (Nat.le_succ k))
    · rw [hed] at he; unfold setEdge at he
      rcases List.mem_append.mp he with hold | hnew
      · have hmem0 := (List.mem_filter.mp hold).1
        rw [hst_eq_s] at hmem0
        have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
          List.ne_nil_of_mem hmem0
        rcases ih.base.sender_edges_causal u' v' e hmem0 with ⟨hu', hdir, htm⟩ | hind
        · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
            fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
        · exact Or.inr (hind.mono (Nat.le_succ k))
      · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
        obtain ⟨rfl, rfl, rfl⟩ := hnew; right
        obtain ⟨eo, heo⟩ := Option.isSome_iff_exists.mp hsome
        have heo_mem : (dep.sender, m.origin, eo)
            ∈ (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges :=
          edgeLookup_sender_mem_direct dep lookahead c u knobs p la ih.base (hst_eq_s ▸ heo)
        have hne0 : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
          List.ne_nil_of_mem heo_mem
        rcases ih.base.sender_edges_causal dep.sender m.origin eo heo_mem with
          ⟨_, hdir_eo, htm_eo⟩ | hind_eo
        · obtain ⟨tm, htm, htmh, htm_ge⟩ :=
            exists_sender_timer_of_edges_nonempty dep lookahead c u hk p la k hne0
          have hclk_le : (w.clock dep.sender).read (σ.eventTime w la k)
              ≤ (w.clock dep.sender).read tm.time :=
            (w.clock dep.sender).strictMono.monotone htm_ge
          have heo_fr : (w.clock dep.sender).read (σ.eventTime w la k) - P.adaptTime - P.tick
              ≤ eo.refTime := by linarith [htm_eo tm htm htmh]
          refine ⟨hm2.1, hne_ps, hne_op, k, Nat.lt_succ_self k, e_raw, eo,
            htk ▸ hm2.2.2, hdir_eo, heo_fr, ?_⟩
          dsimp only [ref, now_rx]; rw [heo, Option.map_some, Option.getD_some, htk]
        · exact absurd rfl hind_eo.1
  · dsimp only
    rcases hcond_eq with ⟨hed, hbl, hbr⟩ | ⟨_, _, _, hsome, hed, hbl, hbr⟩
    · rw [hed, hbl, hbr, hst_eq_s]
      refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
      obtain ⟨j, hj, href, hedg, htm⟩ := ih.base.sender_blue_eq.2 hne
      exact ⟨j, Nat.lt_succ_of_lt hj, href, hedg,
        fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
    · refine ⟨by rw [hbl, hbr], fun _ => ?_⟩
      refine ⟨k, Nat.lt_succ_self k, by rw [hbr]; dsimp only [now_rx]; rw [htk], rfl,
        fun tm hm hmh => ?_⟩
      have hne0 : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] := by
        intro hnil; rw [hst_eq_s, hnil] at hsome; simp [edgeLookup] at hsome
      have htm_old := htm_sender hne0 tm hm hmh
      have htm_le_k := unified_timer_time_le_now_add_tick dep lookahead c u hk p la k tm htm_old
      rw [hmh] at htm_le_k; rw [hbr]; dsimp only [now_rx]; rw [htk]; linarith
  · dsimp only; intro h info' hh hs hr; rw [(hst_unchg h).2.2] at hs
    exact (ih.base.sync_ready h info' hh hs hr).mono (Nat.le_succ k)
  · intro m' hm'; rw [hfl_eq] at hm'
    exact ih.reached_le_arrival m' (List.mem_of_mem_eraseIdx hm')
  · dsimp only; intro _; rw [← hdst_s, hst_dst]; exact hfields.2.2.2.2.2.2.2

/-- Arrival helper 6: `.pong`. -/
private theorem causal_step_arrival_pong (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {k q : ℕ} (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k)
    {t1 t2 t3 : ℝ}
    (hmc : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].contents.1
      = .pong t1 t2 t3) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep; set up := paramsOfDeployment dep lookahead c u knobs
  set P := up.base; set cs := σ.states w la k; set m := cs.inFlight[q]
  set csBase : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)
  set evH : HostEvent H R ℝ := toHostEvent ⟨(w.clock m.destination).read m.arrival, obs⟩
  have hm_caus := ih.base.inFlight_causal m (List.getElem_mem hq)
  have hm_reach_le := ih.reached_le_arrival m (List.getElem_mem hq)
  have hmono_t := σ.eventTime_mono w la (Nat.le_succ k)
  have htick_pos : 0 < P.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt cfg lookahead
      (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  have hf_h := handle_fields_sync σ w la csBase m.destination m.arrival obs
  have hviews : ∀ h', (σ.states w la (k + 1)).views h'
      = Function.update cs.views m.destination
          (cs.views m.destination ++ [⟨(w.clock m.destination).read m.arrival, obs⟩]) h' := by
    intro h'; rw [hstep, hf_h.2.1]
  have hst_other : ∀ h', h' ≠ m.destination →
      unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h' k := fun h' hh => by
    unfold unifiedHostStateAt; rw [hviews h', Function.update_of_ne hh]
  have hst_dst : unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)
      = (unifiedStepHost Nat.floor Int.floor cfg up m.destination
          (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH).1 := by
    unfold unifiedHostStateAt; rw [hviews m.destination, Function.update_self,
      List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfields := unifiedStepHost_state_fields cfg up m.destination
    (unifiedHostStateAt dep lookahead c u knobs w la m.destination k) evH
  set st := unifiedHostStateAt dep lookahead c u knobs w la m.destination k
  have hst0 := st0_causal_fields st ((w.clock m.destination).read m.arrival)
  have hnext_tm : ∀ tm ∈ (σ.states w la (k + 1)).timers,
      tm ∈ cs.timers ∨ (tm.host = m.destination
        ∧ (w.clock m.destination).read m.arrival < (w.clock m.destination).read tm.time) := by
    intro tm htm; rw [hstep] at htm
    exact handle_new_timers_gt σ w la csBase m.destination m.arrival obs htm
  have htm_sender : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] →
      ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender → tm ∈ cs.timers := by
    intro hne tm htm htmh
    by_cases hh0 : m.destination = dep.sender
    · have htick : (runUnifiedHostStep Nat.floor Int.floor cfg up m.destination
          ((csBase.views m.destination).map toHostEvent)).1.ticking = true := by
        rw [hh0]; exact ih.sender_ticking_of_edges hne
      have hteq := handle_timers_eq_of_ticking dep lookahead c u knobs w la csBase
        m.destination m.arrival obs (by intro h; cases h) htick
      rw [hstep, hteq] at htm; exact htm
    · rcases hnext_tm tm htm with hold | ⟨heq, _⟩
      · exact hold
      · exact absurd (heq.symm.trans htmh) hh0
  set x_new : EdgeObs ℝ := ⟨t1, t2, t3, (w.clock m.destination).read m.reached⟩
  have hx_caus : CausalProbe (extractHyper p.1) (extractDyn p.2)
      m.destination m.origin x_new (σ.eventTime w la k) := by
    have hm2 := hm_caus.2; rw [hmc] at hm2
    obtain ⟨t₁, t₂, t₃, hf, h12, h23, hb, h34, hr1, hr2, hr3⟩ := hm2
    exact ⟨⟨t₁, t₂, t₃, m.reached, hr1.symm, hr2.symm, hr3.symm, rfl, hf, hb⟩,
      h12, h23, h34, hm_reach_le.trans htk.le⟩
  set kept := (st.probes m.origin ++ [x_new]).filter fun y =>
    decide ((w.clock m.destination).read m.arrival - P.adaptTime ≤ y.sendTime)
  have hprb_dst : (unifiedHostStateAt dep lookahead c u knobs w la m.destination (k + 1)).probes
      = Function.update st.probes m.origin (kept.drop (kept.length - P.probeCap)) := by
    rw [hst_dst, hfields.1]
    dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
    unfold unifiedStepReceived unifiedReceivePong; dsimp only; rw [hst0.2.1]
    by_cases hh : m.destination = cfg.sender
    · rw [ite_eq_left hh]
      cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
        up.knobs.slopePenFrac P ((w.clock m.destination).read m.arrival) _ <;> rfl
    · rw [ite_eq_right hh]; split_ifs <;> rfl
  have hprb_all : ∀ orig y, y ∈ (unifiedHostStateAt dep lookahead c u knobs w la
      m.destination (k + 1)).probes orig →
      orig ≠ m.destination ∧ CausalProbe (extractHyper p.1) (extractDyn p.2)
        m.destination orig y (σ.eventTime w la k) := by
    intro orig y hy; rw [hprb_dst] at hy
    by_cases ho : orig = m.origin
    · subst ho; rw [Function.update_self] at hy
      have h1 := (List.mem_filter.mp (List.mem_of_mem_drop hy)).1
      rcases List.mem_append.mp h1 with hold | hnew
      · exact ih.base.probes_causal m.destination m.origin y hold
      · simp only [List.mem_singleton] at hnew; subst hnew; exact ⟨hm_caus.1, hx_caus⟩
    · rw [Function.update_of_ne ho] at hy; exact ih.base.probes_causal m.destination orig y hy
  have hpend_sync : ∀ h',
      (unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)).pend
        = (unifiedHostStateAt dep lookahead c u knobs w la h' k).pend
      ∧ (unifiedHostStateAt dep lookahead c u knobs w la h' (k + 1)).sync
          = (unifiedHostStateAt dep lookahead c u knobs w la h' k).sync := by
    intro h'; by_cases hh : h' = m.destination
    · subst hh; rw [hst_dst, hfields.2.2.2.2.2.2.1, hfields.2.2.2.2.1]
      dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
      unfold unifiedStepReceived unifiedReceivePong; dsimp only
      rw [hst0.1, hst0.2.2.2.2.2.1]
      by_cases hs : m.destination = cfg.sender
      · rw [ite_eq_left hs]
        cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
          up.knobs.slopePenFrac P ((w.clock m.destination).read m.arrival) _ <;> exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hs]; split_ifs <;> exact ⟨rfl, rfl⟩
    · rw [hst_other h' hh]; exact ⟨rfl, rfl⟩
  have hsender_upd :
      let stS1 := unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
      let stS0 := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
      (stS1.edges = stS0.edges ∧ stS1.blue = stS0.blue ∧ stS1.blueRef = stS0.blueRef)
      ∨ (m.destination = dep.sender ∧ ∃ e : EdgeEst ℝ,
          unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac P
            ((w.clock dep.sender).read m.arrival) (stS1.probes m.origin) = some e
          ∧ stS1.edges = setEdge stS0.edges dep.sender m.origin e
          ∧ stS1.blue = blindBlueSolve cfg P stS1.edges ((w.clock dep.sender).read m.arrival)
          ∧ stS1.blueRef = (w.clock dep.sender).read m.arrival) := by
    by_cases hds : m.destination = dep.sender
    · have hstS1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
          = (unifiedStepHost Nat.floor Int.floor cfg up m.destination st evH).1 := by
        rw [← hds, hst_dst]
      have hstS0 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender k = st := by
        dsimp only [st]; rw [hds]
      dsimp only; rw [hstS1, hstS0, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1]
      dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
      unfold unifiedStepReceived unifiedReceivePong; dsimp only
      have hds_cfg : m.destination = cfg.sender := hds
      rw [ite_eq_left hds_cfg, hst0.2.1, hst0.2.2.1, hst0.2.2.2.1, hst0.2.2.2.2.1]
      cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
          up.base ((w.clock m.destination).read m.arrival)
          (Function.update st.probes m.origin (kept.drop (kept.length - P.probeCap)) m.origin) with
      | none => left; exact ⟨rfl, rfl, rfl⟩
      | some e =>
          right; refine ⟨hds, e, ?_, ?_, ?_, ?_⟩
          · have hst_dst' := hst_dst
            dsimp only [evH, obs, toHostEvent, toObs] at hst_dst'; rw [hmc] at hst_dst'
            rw [← hst_dst', hprb_dst, ← hds]; exact hpe
          · rw [hds]
          · rw [hds]
          · rw [hds]
    · left; rw [hst_other dep.sender (Ne.symm hds)]; exact ⟨rfl, rfl, rfl⟩
  have hblue_next :
      let stS1 := unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
      stS1.blue = blindBlueSolve cfg P stS1.edges stS1.blueRef
        ∧ (stS1.edges ≠ [] → ∃ j < k + 1,
            stS1.blueRef = (w.clock dep.sender).read (σ.eventTime w la j)
              ∧ stS1.edges = (unifiedHostStateAt dep lookahead c u knobs w la
                  dep.sender (j + 1)).edges
              ∧ ∀ tm ∈ (σ.states w la (k + 1)).timers, tm.host = dep.sender →
                  (w.clock dep.sender).read tm.time - P.tick ≤ stS1.blueRef) := by
    dsimp only
    rcases hsender_upd with ⟨hed, hbl, hbr⟩ | ⟨hds, e, _, hed, hbl, hbr⟩
    · rw [hed, hbl, hbr]
      refine ⟨ih.base.sender_blue_eq.1, fun hne => ?_⟩
      obtain ⟨j, hj, href, hedg, htm⟩ := ih.base.sender_blue_eq.2 hne
      exact ⟨j, Nat.lt_succ_of_lt hj, href, hedg,
        fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
    · refine ⟨by rw [hbl, hbr], fun _ => ?_⟩
      refine ⟨k, Nat.lt_succ_self k, by rw [hbr, htk], rfl, fun tm hm hmh => ?_⟩
      have htm_le : (w.clock dep.sender).read tm.time
          ≤ (w.clock dep.sender).read (σ.eventTime w la k) + P.tick := by
        rw [hstep, hf_h.2.2] at hm
        rcases List.mem_append.mp hm with h1 | h2
        · have h1' := unified_timer_time_le_now_add_tick dep lookahead c u hk p la k tm h1
          rwa [hmh] at h1'
        · obtain ⟨c0, hc0, hmap⟩ := List.mem_filterMap.mp h2
          split_ifs at hmap with hlt
          obtain ⟨t0, hta, heq⟩ := Option.map_eq_some_iff.mp hmap
          subst heq; dsimp only; rw [hds] at hta; rw [Clock.read_timeAt hta]
          have hc0_eq : c0 = nextTimer Int.floor P.tick ((w.clock dep.sender).read m.arrival) := by
            dsimp only [σ, unifiedSolution] at hc0
            rw [List.map_append, List.map_singleton] at hc0
            unfold runUnifiedHostStep at hc0
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hc0
            have hif : ∀ (b : Bool) (x : ℝ), c0 ∈ (if b = true then [x] else []) → c0 = x := by
              intro b x h; cases b <;> simp at h; exact h
            exact (hif _ _ hc0).trans (by rw [hds]; rfl)
          rw [hc0_eq]; unfold nextTimer
          have hfl_le : ((⌊(w.clock dep.sender).read m.arrival / P.tick⌋ : ℤ) : ℝ)
              ≤ (w.clock dep.sender).read m.arrival / P.tick := Int.floor_le _
          have hm1 := mul_le_mul_of_nonneg_right hfl_le htick_pos.le
          rw [div_mul_cancel₀ _ htick_pos.ne'] at hm1
          push_cast; rw [add_mul, one_mul]; rw [htk] at hm1 ⊢; linarith
      rw [hbr, htk]; linarith
  have hsends_sync : ∀ x ∈ (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends,
      (∀ t1' t2' t3', x.2.1 ≠ .pong t1' t2' t3')
      ∧ ∀ (q' : ℕ) (tArr : Time) (F : Finset ℕ),
          w.network.deliver m.destination x.1 m.arrival q' = some tArr →
          InFlightCausal dep lookahead c u knobs p la (k + 1)
            { arrival := tArr, reached := w.network.reach m.destination x.1 m.arrival q'
              origin := m.destination, destination := x.1
              contents := (x.2.1, x.2.2.authorize (csBase.held m.destination ∪ obs.frames))
              frames := F } := by
    intro x hx
    have hsends_sub := unifiedSolution_sends_sublist dep lookahead c u knobs m.destination
      (csBase.views m.destination) ⟨(w.clock m.destination).read m.arrival, obs⟩
    have hmem_cand := hsends_sub.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
    dsimp only [unifiedStepOutcomeCore, obs, toHostEvent, toObs] at hmem_cand
    rw [hmc] at hmem_cand; unfold unifiedStepReceived unifiedReceivePong at hmem_cand
    dsimp only at hmem_cand
    by_cases hh : m.destination = (UnifiedConfig.ofDeployment dep).sender
    · rw [ite_eq_left hh, ite_eq_left hh, List.map_nil, List.nil_append] at hmem_cand
      have hst_eq : (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) m.destination
          ((csBase.views m.destination).map toHostEvent)).1 = st := rfl
      have hknobs : (paramsOfDeployment dep lookahead c u knobs).knobs = knobs := rfl
      have hbase : (paramsOfDeployment dep lookahead c u knobs).base = P := rfl
      rw [hst_eq, hst0.2.1, hst0.2.2.1, hst0.2.2.2.1, hst0.2.2.2.2.1, hknobs, hbase] at hmem_cand
      cases hpe : unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac P
          ((w.clock m.destination).read m.arrival)
          (Function.update st.probes m.origin (kept.drop (kept.length - P.probeCap)) m.origin) with
      | none => rw [hpe] at hmem_cand; cases hmem_cand
      | some e =>
          rw [hpe] at hmem_cand; dsimp only at hmem_cand
          split at hmem_cand
          · simp only [List.mem_singleton, Prod.mk.injEq] at hmem_cand
            obtain ⟨hx1, hx2⟩ := hmem_cand
            refine ⟨fun _ _ _ hp => (by rw [hx2] at hp; cases hp), fun _ _ _ _ => ?_⟩
            refine ⟨by rw [hx1]; exact hm_caus.1.symm, ?_⟩
            rw [hx2]; refine ⟨hh, fun hri => ?_⟩
            rw [hx1]
            have hstS1_edg : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender
                (k + 1)).edges
                = setEdge st.edges m.destination m.origin e := by
              have hh_d : m.destination = dep.sender := hh
              have h1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
                  = (unifiedStepHost Nat.floor Int.floor cfg up m.destination st evH).1 := by
                rw [← hh_d, hst_dst]
              rw [h1, hfields.2.1]
              dsimp only [unifiedStepOutcomeCore, obs, evH, toHostEvent, toObs]; rw [hmc]
              unfold unifiedStepReceived unifiedReceivePong; dsimp only
              have hh_cfg : m.destination = cfg.sender := hh
              have hknobs' : up.knobs = knobs := rfl
              have hbase' : up.base = P := rfl
              rw [ite_eq_left hh_cfg, hst0.2.1, hst0.2.2.1, hknobs', hbase', hpe]
            refine readySyncWitness_of_sender_blue dep lookahead c u knobs p la rfl
              (fun _ => ⟨k, Nat.lt_succ_self k, by dsimp only; rw [hh, htk]; rfl,
                hstS1_edg.symm⟩) hri
          · exact absurd hmem_cand List.not_mem_nil
    · rw [ite_eq_right hh, ite_eq_right hh, List.nil_append] at hmem_cand; cases hmem_cand
  have hsa := sendAll_inFlight_and_pongs dep lookahead c u knobs p la (n := k + 1)
    (csBase.observe w m.destination m.arrival obs) m.destination m.arrival
    (csBase.held m.destination ∪ obs.frames)
    (σ m.destination (csBase.views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends
    (fun m' hm' => (ih.base.inFlight_causal m' (List.mem_of_mem_eraseIdx hm')).mono (Nat.le_succ k))
    (fun x hx q' tArr F hd => (hsends_sync x hx).2 q' tArr F hd)
  have hfl_pongs : ∀ orig h,
      inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
        = inFlightPongTimes orig h csBase.inFlight := by
    intro orig h; rw [hstep, hf_h.1]
    obtain ⟨ex, hex_eq, hex_sub⟩ := hsa.2 orig h
    have hnil : (if orig = m.destination then
        (σ m.destination (csBase.views m.destination
          ++ [⟨(w.clock m.destination).read m.arrival, obs⟩])).sends.filterMap (sendPongTime h)
        else []) = [] := by
      split_ifs
      · refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
        unfold sendPongTime; split_ifs
        · cases h1 : x.2.1 with
          | pong t1' t2' t3' => exact absurd h1 ((hsends_sync x hx).1 t1' t2' t3')
          | _ => rfl
        · rfl
      · rfl
    rw [hnil] at hex_sub
    rw [hex_eq, List.eq_nil_of_sublist_nil hex_sub, List.append_nil]; rfl
  have hpong_sub : ∀ h orig,
      ∃ perm_sup : List ℝ,
        List.Perm (inFlightPongTimes orig h cs.inFlight
            ++ ((unifiedHostStateAt dep lookahead c u knobs w la h k).probes orig).map
                EdgeObs.replySendTime)
          perm_sup
        ∧ (inFlightPongTimes orig h (σ.states w la (k + 1)).inFlight
            ++ ((unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)).probes orig).map
                EdgeObs.replySendTime).Sublist perm_sup := by
    intro h orig; rw [hfl_pongs]
    have hperm_er := inFlightPongTimes_eraseIdx orig h cs.inFlight hq
    dsimp only at hperm_er
    by_cases hpair : orig = m.origin ∧ h = m.destination
    · obtain ⟨rfl, rfl⟩ := hpair
      have hpm : (if m.origin = m.origin ∧ m.destination = m.destination then
          match m.contents.1 with | .pong _ _ t3' => [t3'] | _ => [] else []) = [t3] := by
        simp [hmc]
      rw [hpm] at hperm_er
      have hprb_sub : (((unifiedHostStateAt dep lookahead c u knobs w la m.destination
            (k + 1)).probes
            m.origin).map EdgeObs.replySendTime).Sublist
          ((st.probes m.origin).map EdgeObs.replySendTime ++ [t3]) := by
        rw [hprb_dst, Function.update_self]
        have h1 : (kept.drop (kept.length - P.probeCap)).Sublist (st.probes m.origin ++ [x_new]) :=
          (List.drop_sublist _ _).trans List.filter_sublist
        simpa [x_new] using h1.map EdgeObs.replySendTime
      refine ⟨inFlightPongTimes m.origin m.destination csBase.inFlight
          ++ ((st.probes m.origin).map EdgeObs.replySendTime ++ [t3]), ?_, ?_⟩
      · have hp1 := hperm_er.append_right ((st.probes m.origin).map EdgeObs.replySendTime)
        have hp2 : ([t3] ++ inFlightPongTimes m.origin m.destination csBase.inFlight
            ++ (st.probes m.origin).map EdgeObs.replySendTime).Perm
            (inFlightPongTimes m.origin m.destination csBase.inFlight
              ++ ((st.probes m.origin).map EdgeObs.replySendTime ++ [t3])) := by
          rw [List.append_assoc, ← List.append_assoc [t3], List.append_assoc]
          exact List.perm_append_comm.trans (by rw [List.append_assoc])
        exact hp1.trans hp2
      · exact (List.Sublist.refl _).append hprb_sub
    · have hpm : (if m.origin = orig ∧ m.destination = h then
          match m.contents.1 with | .pong _ _ t3' => [t3'] | _ => [] else []) = [] := by
        have hne : ¬ (m.origin = orig ∧ m.destination = h) := fun ⟨a, b⟩ => hpair ⟨a.symm, b.symm⟩
        simp [hne]
      rw [hpm, List.nil_append] at hperm_er
      have hprb_eq : (unifiedHostStateAt dep lookahead c u knobs w la h (k + 1)).probes orig
          = (unifiedHostStateAt dep lookahead c u knobs w la h k).probes orig := by
        by_cases hh : h = m.destination
        · subst hh; rw [hprb_dst]
          have ho : orig ≠ m.origin := fun heq => hpair ⟨heq, rfl⟩
          rw [Function.update_of_ne ho]
        · rw [hst_other h hh]
      rw [hprb_eq]
      exact ⟨_, hperm_er.append_right _, List.Sublist.refl _⟩
  have hmono_clk : ∀ h', (w.clock h').read (σ.eventTime w la k)
      ≤ (w.clock h').read (σ.eventTime w la (k + 1)) := fun h' =>
    (w.clock h').strictMono.monotone hmono_t
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only; intro h orig t1' t2' hp; rw [(hpend_sync h).1] at hp
    obtain ⟨hne, t₁, t₂, h1, h2, h3, h4, h5⟩ := ih.base.pend_causal h orig t1' t2' hp
    exact ⟨hne, t₁, t₂, h1, h2, h3.trans hmono_t, h4, h5⟩
  · dsimp only; intro h orig y hy
    by_cases hh : h = m.destination
    · subst hh; obtain ⟨hne, hcp⟩ := hprb_all orig y hy; exact ⟨hne, hcp.mono hmono_t⟩
    · rw [hst_other h hh] at hy
      obtain ⟨hne, hcp⟩ := ih.base.probes_causal h orig y hy; exact ⟨hne, hcp.mono hmono_t⟩
  · dsimp only; intro m' hm'; rw [hstep, hf_h.1] at hm'; exact hsa.1 m' hm'
  · dsimp only; intro u' v' e he
    rcases hsender_upd with ⟨hed, _, _⟩ | ⟨hds, e_new, hpe, hed, _, hbr⟩
    · rw [hed] at he
      have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
        List.ne_nil_of_mem he
      rcases ih.base.sender_edges_causal u' v' e he with ⟨hu', hdir, htm⟩ | hind
      · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
          fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
      · exact Or.inr (hind.mono (Nat.le_succ k))
    · rw [hed] at he; unfold setEdge at he
      rcases List.mem_append.mp he with hold | hnew
      · have hmem0 := (List.mem_filter.mp hold).1
        have hne : (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k).edges ≠ [] :=
          List.ne_nil_of_mem hmem0
        rcases ih.base.sender_edges_causal u' v' e hmem0 with ⟨hu', hdir, htm⟩ | hind
        · exact Or.inl ⟨hu', hdir.mono (Nat.le_succ k),
            fun tm hm hmh => htm tm (htm_sender hne tm hm hmh) hmh⟩
        · exact Or.inr (hind.mono (Nat.le_succ k))
      · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
        obtain ⟨rfl, rfl, rfl⟩ := hnew; left
        have hprb_s : ∀ y ∈ (unifiedHostStateAt dep lookahead c u knobs w la dep.sender
            (k + 1)).probes m.origin,
            CausalProbe (extractHyper p.1) (extractDyn p.2) dep.sender m.origin y m.arrival
            ∧ (w.clock dep.sender).read m.arrival - P.adaptTime ≤ y.sendTime := by
          intro y hy
          have h1 := (hprb_all m.origin y (hds ▸ hy)).2
          rw [← htk] at h1
          refine ⟨hds ▸ h1, ?_⟩
          rw [← hds, hprb_dst, Function.update_self] at hy
          have h2 := (List.mem_filter.mp (List.mem_of_mem_drop hy)).2
          simp only [decide_eq_true_eq] at h2; exact hds ▸ h2
        have hpe_c := unifiedPeerEdge_causal (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) (hds ▸ hm_caus.1.symm) hk.adaptTime_pos.le
          hk.maxReplyLag_pos.le hk.rttFloor_pos (fun y hy => (hprb_s y hy).1) hpe
        have href_lo : (w.clock dep.sender).read m.arrival - P.adaptTime ≤ e.refTime :=
          hpe_c.2 fun y hy => (hprb_s y hy).2
        have hdir_new : CausalDirectEdge dep lookahead c u knobs p la (k + 1) m.origin e :=
          ⟨hpe_c.1.mono (extractRegular p.1 p.2) (htk.le.trans hmono_t),
            k, Nat.lt_succ_self k, htk ▸ hpe, htk ▸ href_lo, htk ▸ hpe_c.1.2.2.2.1⟩
        refine ⟨rfl, hdir_new, fun tm hm hmh => ?_⟩
        obtain ⟨_, _, _, _, htm_br⟩ := hblue_next.2 (by rw [hed]; simp [setEdge])
        have hbr_le := htm_br tm hm hmh; rw [hbr] at hbr_le; linarith
  · exact hblue_next
  · dsimp only; intro h info' hh hs hr; rw [(hpend_sync h).2] at hs
    exact (ih.base.sync_ready h info' hh hs hr).mono (Nat.le_succ k)
  · dsimp only; intro h orig
    obtain ⟨sup, hperm, hsub⟩ := hpong_sub h orig
    have hih := ih.base.pong_grid_nodup h orig
    refine ⟨(hperm.nodup_iff.mp hih.1).sublist hsub, fun r hr => ?_⟩
    have hr0 := hperm.symm.subset (hsub.subset hr)
    refine ⟨(hih.2 r hr0).1, fun tm htm htmh => ?_⟩
    rcases hnext_tm tm htm with hold | ⟨heqh, hlt⟩
    · exact (hih.2 r hr0).2 tm hold htmh
    · have horig : orig = m.destination := htmh.symm.trans heqh
      rw [horig] at hr0 ⊢
      have hle := ih.pong_le_now h m.destination r hr0; rw [htk] at hlt; linarith
  · intro m' hm'; rw [hstep, hf_h.1] at hm'
    exact sendAll_reached_le_arrival w m.destination m.arrival _ _
      (csBase.observe w m.destination m.arrival obs)
      (fun m'' hm'' => ih.reached_le_arrival m'' (List.mem_of_mem_eraseIdx hm'')) m' hm'
  · dsimp only; intro h orig r hr
    obtain ⟨sup, hperm, hsub⟩ := hpong_sub h orig
    exact (ih.pong_le_now h orig r (hperm.symm.subset (hsub.subset hr))).trans (hmono_clk orig)
  · dsimp only; intro hne
    by_cases hds : m.destination = dep.sender
    · rw [← hds, hst_dst]; exact hfields.2.2.2.2.2.2.2
    · rw [hst_other dep.sender (Ne.symm hds)] at hne ⊢
      exact ih.sender_ticking_of_edges hne

/-- Step helper for `.arrival q` dispatching to the six focused message-kind helpers. -/
theorem causal_step_arrival (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {k q : ℕ} (ih : CausalSyncRunInvExt dep lookahead c u knobs p la k)
    (hq : q < ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight.length)
    (hstep :
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let cs := σ.states w la k; let m := cs.inFlight[q]
      σ.states w la (k + 1) = ({ cs with inFlight := cs.inFlight.eraseIdx q }).handle σ w la
        m.destination m.arrival
        (.received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)))
    (htk : ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p)
      la k).inFlight[q].arrival
      = (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) la k) :
    CausalSyncRunInvExt dep lookahead c u knobs p la (k + 1) := by
  cases hmc : ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la k).inFlight[q].contents.1 with
  | ping _ => exact causal_step_arrival_ping dep lookahead c u p la ih hq hstep htk hmc
  | pong _ _ _ => exact causal_step_arrival_pong dep lookahead c u hk p la ih hq hstep htk hmc
  | edgeReport _ _ =>
      exact causal_step_arrival_edgeReport dep lookahead c u hk p la ih hq hstep htk hmc
  | sync _ => exact causal_step_arrival_sync dep lookahead c u p la ih hq hstep htk hmc
  | audio _ _ _ _ _ _ =>
      exact causal_step_arrival_audio dep lookahead c u p la ih hq hstep htk hmc
  | feedback _ _ _ =>
      exact causal_step_arrival_feedback dep lookahead c u p la ih hq hstep htk hmc

end CausalRunProof

end Unisono.Solutions.Adaptive.Unified
