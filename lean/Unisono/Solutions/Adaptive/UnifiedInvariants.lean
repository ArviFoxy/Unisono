/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedAlgorithm
public import Unisono.Solutions.Adaptive.AlgorithmInvariants

/-!
# Run-level invariants of `unifiedSolution` on `UnifiedWorld`

Proves deterministically (for **every** outcome `p : UnifiedSpace H R` of `UnifiedWorld`, with zero
exceptional null set) that the zero-leakage unified adaptive coded algorithm `unifiedSolution`
satisfies every structural requirement of `UnifiedCompared` and never stalls:

* **`unifiedSolution_withinStep`:** adjacent played samples satisfy `|y - x - 1| ≤ u` whenever
  `0 ≤ u`.
* **`unifiedSolution_withinBudget`:** every link carries at most `(dep.messages, dep.frames)` per
  true-time second on every outcome of `UnifiedWorld` (using `unifiedWorld_clock_sub_le` and the
  universal physical `physRateBound = 10006 / 10000 > exp maxClockLogRate`).
* **`unifiedSolution_nonZeno`:** the run passes every true time `T` on every outcome of
  `UnifiedWorld` whenever `0 < adaptTime`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ} [DecidableEq H]

/-! ## Basic step-preservation helpers for `UnifiedState` -/

private def runUnifiedHost {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (view : List (HostEvent H R K)) : UnifiedState H R K :=
  (runUnifiedHostStep toNat floorInt cfg up h view).1

private theorem runUnifiedHost_concat {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (view : List (HostEvent H R K)) (e : HostEvent H R K) :
    runUnifiedHost toNat floorInt cfg up h (view ++ [e])
      = (unifiedStepHost toNat floorInt cfg up h
          (runUnifiedHost toNat floorInt cfg up h view) e).1 := by
  simp [runUnifiedHost, runUnifiedHostStep]

private theorem unifiedSolution_append (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (h : H)
    (view : List (Event H R (Msg H R ℝ × CodedSend))) (e : Event H R (Msg H R ℝ × CodedSend)) :
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    unifiedSolution dep lookahead c u adaptTime ermWindow h (view ++ [e])
      = (unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHost Nat.floor Int.floor cfg up h (view.map toHostEvent))
          (toHostEvent e)).2.toCodedAction up.base.fecK cfg.capBlock := by
  simp [unifiedSolution, runUnifiedHost, runUnifiedHostStep]

private theorem unifiedStepReceived_keeps {K : Type} [Field K] [LinearOrder K]
    (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H) (s : UnifiedState H R K)
    (now : K) (origin : H) (contents : Msg H R K) (brought : List ℕ) (stamp : K) :
    (unifiedStepReceived cfg up h s now origin contents brought stamp).state.lastPlayed
        = s.lastPlayed
      ∧ (unifiedStepReceived cfg up h s now origin contents brought stamp).state.ticking = s.ticking
      ∧ (unifiedStepReceived cfg up h s now origin contents brought stamp).state.log = s.log := by
  cases contents with
  | ping t1 =>
      simp only [unifiedStepReceived]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | pong t1 t2 t3 =>
      simp only [unifiedStepReceived, unifiedReceivePong]
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]
        cases unifiedPeerEdge up.base now _ <;> exact ⟨rfl, rfl, rfl⟩
      · simp only [hh, ↓reduceIte]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | edgeReport peer e =>
      simp only [unifiedStepReceived]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | sync info =>
      simp only [unifiedStepReceived, unifiedApplySync]
      split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | audio seq first capRead tgtLat fresh info =>
      simp only [unifiedStepReceived, unifiedReceiveAudio, unifiedApplySync]
      split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | feedback fbEpoch missing stats =>
      simp only [unifiedStepReceived, unifiedReceiveFeedback]
      split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem unifiedStepHost_lastPlayed {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (e : HostEvent H R K) (r : Fin R)
    (hr : ∀ outs rep, e.obs ≠ .asked r outs rep) :
    (unifiedStepHost toNat floorInt cfg up h st e).1.lastPlayed r = st.lastPlayed r := by
  rcases e with ⟨now, obs⟩
  unfold unifiedStepHost
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : st0.lastPlayed = st.lastPlayed := by dsimp only [st0]; split_ifs <;> rfl
  cases obs with
  | handed frames rep => simp [unifiedStepHanded, hst0]
  | asked r' outs rep =>
      have hne : r ≠ r' := fun hEq => hr outs rep (by rw [hEq])
      simp [unifiedStepAsked, Function.update_of_ne hne, hst0]
  | received origin contents brought stamp =>
      rw [(unifiedStepReceived_keeps cfg up h st0 now origin contents brought stamp).1, hst0]
  | timer =>
      simp only [unifiedStepTimer]; split_ifs <;> simp [hst0]

private theorem unifiedStepHost_ticking {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (e : HostEvent H R K) :
    (unifiedStepHost toNat floorInt cfg up h st e).1.ticking = true := rfl

private theorem unifiedStepHost_timers_eq {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (e : HostEvent H R K) :
    (unifiedStepHost toNat floorInt cfg up h st e).2.timers
      = if (match e.obs with | .timer => true | _ => false) || !st.ticking
        then [nextTimer floorInt up.base.tick e.reading] else [] := by
  rcases e with ⟨now, obs⟩
  unfold unifiedStepHost
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : st0.ticking = st.ticking := by dsimp only [st0]; split_ifs with ht <;> simp [ht]
  cases obs with
  | handed frames rep => simp [unifiedStepHanded, hst0]
  | asked r' outs rep => simp [unifiedStepAsked, hst0]
  | received origin contents brought stamp =>
      simp [(unifiedStepReceived_keeps cfg up h st0 now origin contents brought stamp).2.1, hst0]
  | timer => rfl

private theorem unifiedStepHost_gate {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (e : HostEvent H R K) :
    ∃ cands,
      (unifiedStepHost toNat floorInt cfg up h st e).1.log
        = (gateSends (unifiedLaneBudget up.base) (fun s => if s.isSome then cfg.capBlock else 0)
            physRateBound e.reading st.log cands).1
      ∧ (unifiedStepHost toNat floorInt cfg up h st e).2.sends
        = (gateSends (unifiedLaneBudget up.base) (fun s => if s.isSome then cfg.capBlock else 0)
            physRateBound e.reading st.log cands).2 := by
  rcases e with ⟨now, obs⟩
  unfold unifiedStepHost
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : st0.log = st.log := by dsimp only [st0]; split_ifs <;> rfl
  set o : UnifiedOutcome H R K := match obs with
    | .handed frames reported => unifiedStepHanded cfg up h st0 now frames reported
    | .asked r outputs reported => unifiedStepAsked toNat cfg up h st0 now r outputs reported
    | .received origin contents brought stamp =>
        unifiedStepReceived cfg up h st0 now origin contents brought stamp
    | .timer => unifiedStepTimer cfg up h st0 now
  have hlog : o.state.log = st.log := by
    dsimp only [o]
    cases obs with
    | handed frames rep => simp [unifiedStepHanded, hst0]
    | asked r' outs rep => simp [unifiedStepAsked, hst0]
    | received origin contents brought stamp =>
        rw [(unifiedStepReceived_keeps cfg up h st0 now origin contents brought stamp).2.2, hst0]
    | timer =>
        simp only [unifiedStepTimer]; split_ifs <;> simp [hst0]
  refine ⟨(if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none), ?_, ?_⟩
  · change (gateSends _ _ _ _ o.state.log _).1 = _; rw [hlog]
    rfl
  · change (gateSends _ _ _ _ o.state.log _).2 = _; rw [hlog]
    rfl

private theorem unifiedStepHost_asked_playout {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (now : K) (r : Fin R) (outputs : List ℕ) (reported : K) :
    ∃ (g : K → Bool) (tg : ℕ → K),
      (unifiedStepHost toNat floorInt cfg up h st ⟨now, .asked r outputs reported⟩).1.lastPlayed r
        = (playBlock up.base g tg (st.lastPlayed r) (st.lqr r) outputs).1
      ∧ (unifiedStepHost toNat floorInt cfg up h st ⟨now, .asked r outputs reported⟩).2.plays
        = (playBlock up.base g tg (st.lastPlayed r) (st.lqr r) outputs).2.2 := by
  unfold unifiedStepHost
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hlp : st0.lastPlayed r = st.lastPlayed r := by dsimp only [st0]; split_ifs <;> rfl
  have hlqr : st0.lqr r = st.lqr r := by dsimp only [st0]; split_ifs <;> rfl
  unfold unifiedStepAsked
  dsimp only
  rw [Function.update_self, hlp, hlqr]
  exact ⟨_, _, rfl, rfl⟩

/-! ## Speed bound (`WithinStep`) -/

private def uLastAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) (n : ℕ) : Option (ℕ × ℝ) :=
  (runUnifiedHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
    (paramsOfDeployment dep lookahead c u adaptTime ermWindow) (w.host r)
    ((((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).views (w.host r)).map
      toHostEvent)).lastPlayed r

private theorem uLastAt_succ_of_ne (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) (n : ℕ)
    (hne : earliest
      (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.key w)
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.due
        ≠ some (.asked r
          (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).askedNext r))) :
    uLastAt dep lookahead c u adaptTime ermWindow w la r (n + 1)
      = uLastAt dep lookahead c u adaptTime ermWindow w la r n := by
  obtain ⟨h, obs, hv, -, hobs⟩ :=
    states_succ_cases (unifiedSolution dep lookahead c u adaptTime ermWindow) w la n
  unfold uLastAt
  rw [hv]
  by_cases hh : h = w.host r
  · subst hh
    rw [Function.update_self, List.map_append, List.map_singleton, runUnifiedHost_concat]
    refine unifiedStepHost_lastPlayed Nat.floor Int.floor _ _ _ _ _ r fun outs rep hEq => ?_
    cases obs with
    | handed _ _ => simp [toHostEvent, toObs] at hEq
    | received _ _ _ _ => simp [toHostEvent, toObs] at hEq
    | timer => simp [toHostEvent, toObs] at hEq
    | asked r' outs' rep' =>
        simp only [toHostEvent, toObs, Obs.asked.injEq] at hEq
        obtain ⟨rfl, -, -⟩ := hEq
        exact hne (hobs r' outs' rep' rfl).2
  · rw [Function.update_of_ne (Ne.symm hh)]

private theorem uLastAt_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) {r : Fin R} {b n : ℕ}
    (he : earliest
      (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.key w)
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.due
        = some (.asked r b)) :
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    ∃ g tg q, uLastAt dep lookahead c u adaptTime ermWindow w la r (n + 1)
        = (playBlock up.base g tg (uLastAt dep lookahead c u adaptTime ermWindow w la r n)
            q ((w.speaker r).block b)).1
      ∧ ∀ k, (σ (w.host r) ((σ.states w la n).views (w.host r)
            ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
        = playAt (playBlock up.base g tg (uLastAt dep lookahead c u adaptTime ermWindow w la r n)
            q ((w.speaker r).block b)).2.2 k := by
  intro up σ
  set cfg := UnifiedConfig.ofDeployment dep
  set st := runUnifiedHost Nat.floor Int.floor cfg up (w.host r)
    (((σ.states w la n).views (w.host r)).map toHostEvent)
  obtain ⟨g, tg, h1, h2⟩ := unifiedStepHost_asked_playout Nat.floor Int.floor cfg up (w.host r) st
    ((w.clock (w.host r)).read ((w.speaker r).asked b)) r ((w.speaker r).block b)
    ((w.speaker r).reported b)
  refine ⟨g, tg, st.lqr r, ?_, fun k => ?_⟩
  · unfold uLastAt
    rw [asked_step_views (unifiedSolution dep lookahead c u adaptTime ermWindow) w la he,
      Function.update_self, List.map_append, List.map_singleton, runUnifiedHost_concat]
    exact h1
  · dsimp only [σ]
    rw [unifiedSolution_append]
    exact congrArg (fun l => playAt l k) h2

private theorem uLastAt_eq_of_no_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂)
    (hno : ∀ n, n₁ ≤ n → n < n₂ →
      earliest
        (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.key w)
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.due
        ≠ some (.asked r
          (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).askedNext r))) :
    uLastAt dep lookahead c u adaptTime ermWindow w la r n₂
      = uLastAt dep lookahead c u adaptTime ermWindow w la r n₁ := by
  induction n₂, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [uLastAt_succ_of_ne dep lookahead c u adaptTime ermWindow w la r n
          (hno n hn (Nat.lt_succ_self n)),
        ih fun j hj hjn => hno j hj (by omega)]

/-- **Deterministic speed bound (`unifiedSolution_withinStep`):** on every world `w` (and hence
every outcome of `UnifiedWorld`), adjacent played samples of every speaker satisfy
`|y - x - 1| ≤ u`. -/
theorem unifiedSolution_withinStep (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).WithinStep w la u := by
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  have hsp : up.base.speedBound = u := rfl
  have hsp0 : 0 ≤ up.base.speedBound := by rwa [hsp]
  intro r k x y hx hy _ _
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ :=
    exists_asked_step_of_plays (unifiedSolution dep lookahead c u adaptTime ermWindow) w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ :=
    exists_asked_step_of_plays (unifiedSolution dep lookahead c u adaptTime ermWindow) w la hy
  obtain ⟨g, tg, q, hl, hp⟩ := uLastAt_asked dep lookahead c u adaptTime ermWindow w la he₁
  rw [hp] at hx'
  rw [← hsp]
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq (unifiedSolution dep lookahead c u adaptTime ermWindow) w la
      hb₁ he₁ hb₂ he₂
    rw [hp] at hy'
    exact fold_emit_step hsp0 g tg
      (acc := (uLastAt dep lookahead c u adaptTime ermWindow w la r n₁, q, [])) rfl
      (playAt_mem hx') (playAt_mem hy')
  · have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_add_one b₁)
    have hk : k = (w.speaker r).first b₁
        + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
    have hx'' := playAt_mem hx'
    rw [hk] at hx''
    have hlast : uLastAt dep lookahead c u adaptTime ermWindow w la r (n₁ + 1) = some (k, x) := by
      rw [hl, hk]
      exact fold_emit_last up.base g tg (by omega)
        (acc := (uLastAt dep lookahead c u adaptTime ermWindow w la r n₁, q, [])) rfl hx''
    have hn := asked_step_lt (unifiedSolution dep lookahead c u adaptTime ermWindow) w la
      hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hsame : uLastAt dep lookahead c u adaptTime ermWindow w la r n₂
        = uLastAt dep lookahead c u adaptTime ermWindow w la r (n₁ + 1) :=
      uLastAt_eq_of_no_asked dep lookahead c u adaptTime ermWindow w la r hn fun n h1 h2 he => by
        have ha1 := askedNext_monotone (unifiedSolution dep lookahead c u adaptTime ermWindow)
          w la r h1
        have ha2 := askedNext_monotone (unifiedSolution dep lookahead c u adaptTime ermWindow)
          w la r h2.le
        simp only [askedNext_succ_of_asked (unifiedSolution dep lookahead c u adaptTime ermWindow)
          w la he₁] at ha1 ha2
        have hbn : ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).askedNext
            r = b₁ + 1 := by omega
        rw [hbn] at he
        exact absurd (asked_step_eq (unifiedSolution dep lookahead c u adaptTime ermWindow) w la
          hbn he hb₂ he₂) (by omega)
    obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ := uLastAt_asked dep lookahead c u adaptTime ermWindow w la he₂
    rw [hp₂] at hy'
    have hy'' := playAt_mem hy'
    rw [hsame, hlast] at hy''
    unfold playBlock PlaybackDevice.block at hy''
    rw [hfirst] at hy''
    exact fold_emit_first hsp0 g₂ tg₂ hy''

/-! ## Deterministic network budget (`WithinBudget`) on every outcome of `UnifiedWorld` -/

private def uSendCost (cfg : UnifiedConfig H R ℝ) (o : Option (ℕ × ℕ)) : ℕ :=
  if o.isSome then cfg.capBlock else 0

private def uRunSendsStep (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (acc : UnifiedState H R ℝ × List (ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)))
    (e : HostEvent H R ℝ) :
    UnifiedState H R ℝ × List (ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) :=
  let r := unifiedStepHost Nat.floor Int.floor cfg up h acc.1 e
  (r.1, acc.2 ++ r.2.sends.map (Prod.mk e.reading))

private def uRunSends (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (view : List (HostEvent H R ℝ)) : List (ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) :=
  (view.foldl (uRunSendsStep cfg up h) (UnifiedState.init, [])).2

private theorem uRunSends_fst (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (view : List (HostEvent H R ℝ)) :
    (view.foldl (uRunSendsStep cfg up h) (UnifiedState.init, [])).1
      = runUnifiedHost Nat.floor Int.floor cfg up h view := by
  have key : ∀ (v : List (HostEvent H R ℝ))
      (acc : UnifiedState H R ℝ × List (ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)))
      (act : HostAction H R ℝ),
      (v.foldl (uRunSendsStep cfg up h) acc).1
        = (v.foldl (fun a e => unifiedStepHost Nat.floor Int.floor cfg up h a.1 e)
            (acc.1, act)).1 := by
    intro v
    induction v with
    | nil => intro acc act; rfl
    | cons e rest ih => intro acc act; exact ih _ _
  exact key view (UnifiedState.init, []) ⟨[], [], []⟩

private theorem uRunSends_append (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (view : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    uRunSends cfg up h (view ++ [e]) = uRunSends cfg up h view
      ++ (unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHost Nat.floor Int.floor cfg up h view) e).2.sends.map
          (Prod.mk e.reading) := by
  simp only [uRunSends, List.foldl_append, List.foldl_cons, List.foldl_nil, uRunSendsStep,
    uRunSends_fst]

private theorem uRunSends_fits (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) :
    ∀ {view : List (HostEvent H R ℝ)}, view.Pairwise (fun a b => a.reading ≤ b.reading) →
      (∀ c, (∀ e ∈ view, e.reading ≤ c) →
        GateInvariant (unifiedLaneBudget up.base) (uSendCost cfg) physRateBound c
          (runUnifiedHost Nat.floor Int.floor cfg up h view).log (uRunSends cfg up h view))
      ∧ ∀ c l d, FitsBudget (unifiedLaneBudget up.base l)
        ((laneSends (uSendCost cfg) l d (uRunSends cfg up h view)).filter
          fun x => decide (x.1 ≤ c ∧ c - x.1 ≤ physRateBound)) := by
  intro view
  induction view using List.reverseRecOn with
  | nil =>
      intro _
      exact ⟨fun _ _ _ _ _ _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩,
        fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | append_singleton v e ih =>
      intro hv
      rw [List.pairwise_append] at hv
      obtain ⟨hv, -, hle⟩ := hv
      obtain ⟨ih1, ih2⟩ := ih hv
      have hle' : ∀ a ∈ v, a.reading ≤ e.reading :=
        fun a ha => hle a ha e (List.mem_singleton_self e)
      obtain ⟨cands, hlog, hsends⟩ :=
        unifiedStepHost_gate Nat.floor Int.floor cfg up h
          (runUnifiedHost Nat.floor Int.floor cfg up h v) e
      change _ = (gateSends (unifiedLaneBudget up.base) (uSendCost cfg) physRateBound e.reading _
        cands).1 at hlog
      change _ = (gateSends (unifiedLaneBudget up.base) (uSendCost cfg) physRateBound e.reading _
        cands).2 at hsends
      have hinv := gateSends_invariant (uRunSends cfg up h v) cands
        ((runUnifiedHost Nat.floor Int.floor cfg up h v).log, [])
        (by rw [List.map_nil, List.append_nil]; exact ih1 e.reading hle')
      change GateInvariant _ _ _ _
        (gateSends (unifiedLaneBudget up.base) (uSendCost cfg) physRateBound e.reading _ cands).1
        (uRunSends cfg up h v ++ (gateSends (unifiedLaneBudget up.base) (uSendCost cfg)
          physRateBound e.reading _ cands).2.map (Prod.mk e.reading)) at hinv
      rw [← hlog, ← hsends, ← uRunSends_append, ← runUnifiedHost_concat] at hinv
      refine ⟨fun c hc c' hc' => hinv c'
        ((hc e (List.mem_append_right _ (List.mem_singleton_self e))).trans hc'), fun c l d => ?_⟩
      rcases lt_or_ge c e.reading with hlt | hge
      · have hnil : (laneSends (uSendCost cfg) l d
            ((unifiedStepHost Nat.floor Int.floor cfg up h
              (runUnifiedHost Nat.floor Int.floor cfg up h v) e).2.sends.map
              (Prod.mk e.reading))).filter
            (fun x => decide (x.1 ≤ c ∧ c - x.1 ≤ physRateBound)) = [] := by
          refine List.filter_eq_nil_iff.2 fun x hx => ?_
          obtain ⟨y, hy, hyx⟩ := mem_laneSends hx
          obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
          simp only [decide_eq_true_eq, not_and, not_le]
          intro hxc
          exact absurd hxc (by rw [← hyx]; exact not_le.2 hlt)
        rw [uRunSends_append, laneSends_append, List.filter_append, hnil, List.append_nil]
        exact ih2 c l d
      · refine (hinv c hge l d).2.of_sublist (List.monotone_filter_right _ fun x hx => ?_)
        simp only [decide_eq_true_eq] at hx ⊢
        exact hx.2

private theorem uSent_forall₂_runSends (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (i : H) (n : ℕ) :
    List.Forall₂ (fun (s : Sent H) (x : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) =>
        (w.clock i).read s.time = x.1 ∧ s.destination = x.2.1
          ∧ s.frames ≤ uSendCost (UnifiedConfig.ofDeployment dep) x.2.2.2)
      (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).sent.filter
        fun s => s.origin = i)
      (uRunSends (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) i
        ((((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).views i).map
          toHostEvent)) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih =>
      obtain ⟨h, obs, hv, hs, -⟩ :=
        states_succ_cases (unifiedSolution dep lookahead c u adaptTime ermWindow) w la n
      rw [hv, hs, List.filter_append]
      by_cases hh : h = i
      · subst hh
        rw [Function.update_self, List.map_append, List.map_singleton, uRunSends_append,
          unifiedSolution_append]
        refine List.rel_append ih ?_
        rw [List.filter_eq_self.2 fun s hs => ?_]
        · simp only [HostAction.toCodedAction, List.map_map]
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          exact fun x _ =>
            ⟨rfl, rfl, codedSendOf_cost_le (UnifiedConfig.ofDeployment dep).toNeutralTold _ _ _⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
          simp
      · rw [Function.update_of_ne (Ne.symm hh),
          (List.filter_eq_nil_iff (l := List.map _ _)).2 fun s hs => ?_, List.append_nil]
        · exact ih
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
          simpa using hh

/-- **Deterministic per-link network budget (`unifiedSolution_withinBudget`):** on **every** outcome
`p : UnifiedSpace H R` of `UnifiedWorld`, every link carries at most `dep.messages` messages and
`dep.frames` frames in every true-time second. -/
theorem unifiedSolution_withinBudget (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R) (la : ℕ+) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).WithinBudget
      (unifiedWorld dep p) la dep.messages dep.frames := by
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set w := unifiedWorld dep p
  have hlanes : up.base.pingMsgs + up.base.pongMsgs + up.base.reportMsgs + up.base.fbMsgs
      + up.base.freshMsgs + up.base.retxMsgs = dep.messages
      ∧ up.base.freshFrames + up.base.retxFrames = dep.frames :=
    deriveProtocolParams_lanes Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep).toNeutralTold
      lookahead (ObjectiveWeights.ofWeights c) u adaptTime
  have hclock : ∀ i t, (w.clock i).read (t + 1) - (w.clock i).read t ≤ physRateBound :=
    fun i t => by
    have h1 := unifiedWorld_clock_sub_le dep p i (le_add_of_nonneg_right zero_le_one : t ≤ t + 1)
    rwa [add_sub_cancel_left, mul_one] at h1
  intro n i j t
  dsimp only
  set st := (unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n
  set G := uRunSends (UnifiedConfig.ofDeployment dep) up i ((st.views i).map toHostEvent) with hG
  set q : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ) → Bool := fun x =>
    decide (x.2.1 = j ∧ (w.clock i).read t ≤ x.1 ∧ x.1 < (w.clock i).read (t + 1)) with hq
  have hmono := (w.clock i).strictMono
  have hF := List.rel_filter
    (p := fun s : Sent H => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1)) (q := q)
    (fun s x hsx => by
      obtain ⟨h1, h2, -⟩ := hsx
      simp only [hq, decide_eq_true_eq]
      rw [← h1, ← h2, hmono.le_iff_le, hmono.lt_iff_lt])
    (uSent_forall₂_runSends dep lookahead c u adaptTime ermWindow w la i n)
  have hwin : (st.sent.filter fun s => s.origin = i ∧ s.destination = j ∧ t ≤ s.time
      ∧ s.time < t + 1) = (st.sent.filter fun s => s.origin = i).filter
        fun s => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1) := by
    rw [List.filter_filter]
    refine List.filter_congr fun s _ => ?_
    by_cases ho : s.origin = i <;> simp [ho]
  have hfits := (uRunSends_fits (UnifiedConfig.ofDeployment dep) up i
    ((List.pairwise_map (f := toHostEvent)).2
      (views_reading_sorted (unifiedSolution dep lookahead c u adaptTime ermWindow)
        w la i n).1)).2 ((w.clock i).read t + physRateBound)
  have hlane : ∀ l, (G.filter fun x => q x && decide (x.2.2.1.lane = l)).length
        ≤ (unifiedLaneBudget up.base l).1
      ∧ ((G.filter fun x => q x && decide (x.2.2.1.lane = l)).map
        fun x => uSendCost (UnifiedConfig.ofDeployment dep) x.2.2.2).sum
          ≤ (unifiedLaneBudget up.base l).2 := by
    intro l
    have hsub : ((G.filter fun x => q x && decide (x.2.2.1.lane = l)).map
        fun x => (x.1, uSendCost (UnifiedConfig.ofDeployment dep) x.2.2.2)).Sublist
        ((laneSends (uSendCost (UnifiedConfig.ofDeployment dep)) l j G).filter fun x =>
          decide (x.1 ≤ (w.clock i).read t + physRateBound
            ∧ (w.clock i).read t + physRateBound - x.1 ≤ physRateBound)) := by
      rw [laneSends, List.filter_map, List.filter_filter]
      refine (List.monotone_filter_right _ fun x hx => ?_).map _
      simp only [hq, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply] at hx ⊢
      obtain ⟨⟨hj, h1, h2⟩, hl⟩ := hx
      exact ⟨⟨by linarith only [h2, hclock i t], by linarith only [h1]⟩, hl, hj⟩
    obtain ⟨h1, h2⟩ := (hfits l j).of_sublist hsub
    rw [List.length_map] at h1
    rw [List.map_map] at h2
    exact ⟨h1, h2⟩
  rw [hwin]
  refine ⟨?_, (forall₂_sum_le (fun s x hsx => hsx.2.2) hF).trans ?_⟩
  · rw [hF.length_eq, ← sum_map_one, sum_filter_lanes (fun x => x.2.2.1.lane) _ q G,
      sum_map_one, sum_map_one, sum_map_one, sum_map_one, sum_map_one, sum_map_one, ← hlanes.1]
    have h1 := (hlane .ping).1; have h2 := (hlane .pong).1; have h3 := (hlane .report).1
    have h4 := (hlane .timerFeedback).1; have h5 := (hlane .audioFresh).1
    have h6 := (hlane .audioRetx).1
    simp only [unifiedLaneBudget] at h1 h2 h3 h4 h5 h6
    omega
  · rw [sum_filter_lanes (fun x => x.2.2.1.lane) _ q G, ← hlanes.2]
    have h1 := (hlane .ping).2; have h2 := (hlane .pong).2; have h3 := (hlane .report).2
    have h4 := (hlane .timerFeedback).2; have h5 := (hlane .audioFresh).2
    have h6 := (hlane .audioRetx).2
    simp only [unifiedLaneBudget] at h1 h2 h3 h4 h5 h6
    omega

/-! ## Deterministic non-Zeno progress on every outcome of `UnifiedWorld` -/

private theorem unifiedWorld_capture_unbounded (dep : Deployment H R) (p : UnifiedSpace H R)
    (T : Time) : ∃ b, T < (unifiedWorld dep p).source.handed b := by
  have hreg := extractRegular p.1 p.2
  have hcont := PathSample.continuous_devLogRateAt _ _ hreg dep none
  have hbdd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
  have hsurj := clockAdvance_surjective hcont
    (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
    (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  obtain ⟨b, hb⟩ := exists_nat_gt
    ((clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) T + 1)
      * dep.rate)
  refine ⟨b, ?_⟩
  have hcap : T < (unifiedWorld dep p).source.capture ((b + 1) * dep.devBlockSize none - 1) := by
    change T < PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((b + 1) * dep.devBlockSize none - 1)
    unfold PathSample.captureAt PathSample.devTimeOf
    have hca0 : clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none)
        0 = 0 := by simp [clockAdvance]
    rw [hca0, zero_add]
    have hpos : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
    have hbn : b ≤ (b + 1) * dep.devBlockSize none - 1 := by
      have : b + 1 ≤ (b + 1) * dep.devBlockSize none := Nat.le_mul_of_pos_right _ hpos
      omega
    have h1 : clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) T
        < (((b + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ) / dep.rate := by
      have hcast : (b : ℝ) ≤ (((b + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ) := by
        exact_mod_cast hbn
      have hdiv : clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2)
          dep none) T + 1 < (b : ℝ) / dep.rate := (lt_div_iff₀ dep.rate_pos).mpr hb
      have hdiv2 : (b : ℝ) / dep.rate
          ≤ (((b + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right hcast dep.rate_pos.le
      linarith
    have hsm := clockAdvanceTime_strictMono hcont hsurj h1
    rwa [clockAdvanceTime_clockAdvance hcont T] at hsm
  have hafter := (unifiedWorld dep p).source.handed_after b
  have hfirst : (unifiedWorld dep p).source.first (b + 1) - 1
      = (b + 1) * dep.devBlockSize none - 1 := rfl
  rw [hfirst] at hafter
  exact lt_of_lt_of_le hcap hafter

private theorem unifiedWorld_asked_unbounded (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (T : Time) : ∃ b, T < ((unifiedWorld dep p).speaker r).asked b := by
  have hreg := extractRegular p.1 p.2
  have hcont := PathSample.continuous_devLogRateAt _ _ hreg dep (some (dep.device r))
  have hbdd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep
    (some (dep.device r))
  have hsurj := clockAdvance_surjective hcont
    (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
    (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  set t0 := PathSample.devStartTime ω (dep.device r)
  set aT := clockAdvance (PathSample.devLogRateAt θ ω dep (some (dep.device r))) T
    - clockAdvance (PathSample.devLogRateAt θ ω dep (some (dep.device r))) t0
    + dep.speakerLead r + 1
  obtain ⟨b, hb⟩ := exists_nat_gt (aT * dep.rate)
  refine ⟨b, ?_⟩
  have hreq : T < PathSample.requestAt θ ω dep r b := by
    unfold PathSample.requestAt PathSample.devTimeOf
    have hpos : 0 < dep.devBlockSize (some (dep.device r)) := dep.devBlockSize_pos _
    have hbn : b ≤ b * dep.devBlockSize (some (dep.device r)) := Nat.le_mul_of_pos_right _ hpos
    have hcast : (b : ℝ) ≤ ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) := by
      exact_mod_cast hbn
    have hdiv : aT < (b : ℝ) / dep.rate := (lt_div_iff₀ dep.rate_pos).mpr hb
    have hdiv2 : (b : ℝ) / dep.rate
        ≤ ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right hcast dep.rate_pos.le
    have h1 : clockAdvance (PathSample.devLogRateAt θ ω dep (some (dep.device r))) T
        < clockAdvance (PathSample.devLogRateAt θ ω dep (some (dep.device r))) t0
          + (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate
              - dep.speakerLead r) := by
      dsimp only [aT] at hdiv; linarith
    have hsm := clockAdvanceTime_strictMono hcont hsurj h1
    rwa [clockAdvanceTime_clockAdvance hcont T] at hsm
  have hpre : PathSample.requestAt θ ω dep r b ≤ PathSample.speakerPrePause θ ω dep r b := by
    unfold PathSample.speakerPrePause
    refine le_trans ?_ (StreamingWorld.le_fifoMax _ b)
    exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)
  have hhand : PathSample.speakerPrePause θ ω dep r b ≤ ((unifiedWorld dep p).speaker r).asked b :=
    GenerativeWorld.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
  exact lt_of_lt_of_le hreq (hpre.trans hhand)

private theorem uTimerSpacing_handle (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (hT : 0 < adaptTime) (ermWindow : ℕ) (w : World H R) (la : ℕ+)
    {h h' : H} {ρ₀ : ℝ} {st st₁ : CodedState H R (Msg H R ℝ)} {t : Time}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hinv : TimerSpacing w h ρ₀ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.tick
      st.timers st.views)
    (hv : st₁.views = st.views) (hsub : st₁.timers.Sublist st.timers) (hρ : ρ₀ ≤ (w.clock h).read t)
    (hfire : isTimerEvent (⟨(w.clock h').read t, obs⟩ : Event H R (Msg H R ℝ × CodedSend)) = true →
      h' = h → ∃ tm ∈ st.timers, tm.host = h ∧ tm.time = t
        ∧ st₁.timers.countP (fun v => v.host = h) + 1 = st.timers.countP (fun v => v.host = h)) :
    TimerSpacing w h ρ₀ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.tick
      (st₁.handle (unifiedSolution dep lookahead c u adaptTime ermWindow) w la h' t obs).timers
      (st₁.handle (unifiedSolution dep lookahead c u adaptTime ermWindow) w la h' t obs).views := by
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  have htick : 0 < up.base.tick :=
    deriveProtocolParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep).toNeutralTold
      lookahead (ObjectiveWeights.ofWeights c) u adaptTime
      (show (0 : ℝ) < physRateBound by unfold physRateBound; norm_num) hT
  have htimers : ∀ view e,
      (unifiedSolution dep lookahead c u adaptTime ermWindow h' (view ++ [e])).timers = []
        ∨ ((unifiedSolution dep lookahead c u adaptTime ermWindow h' (view ++ [e])).timers
              = [nextTimer Int.floor up.base.tick e.reading]
          ∧ (isTimerEvent e = true ∨ view = [])) := by
    intro view e
    rw [unifiedSolution_append]
    simp only [HostAction.toCodedAction, unifiedStepHost_timers_eq]
    rcases List.eq_nil_or_concat view with rfl | ⟨v, e', rfl⟩
    · exact Or.inr ⟨by simp [runUnifiedHost, runUnifiedHostStep, UnifiedState.init, toHostEvent,
        up], Or.inr rfl⟩
    · rw [List.concat_eq_append, List.map_append, List.map_singleton, runUnifiedHost_concat,
        unifiedStepHost_ticking]
      rcases e with ⟨ρ, obs'⟩
      cases obs' <;> simp [toHostEvent, toObs, isTimerEvent, up]
  obtain ⟨ha, hb⟩ := hinv
  rw [handle_timers_eq, handle_views_eq, hv]
  set ev : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h').read t, obs⟩
  set newT := (unifiedSolution dep lookahead c u adaptTime ermWindow h'
    (st.views h' ++ [ev])).timers.filterMap fun c =>
    if (w.clock h').read t < c then ((w.clock h').timeAt c).map fun tm => (⟨tm, h'⟩ : Timer H)
    else none
  have hkeep : ∀ v ∈ st₁.timers, v.host = h →
      Function.update st.views h' (st.views h' ++ [ev]) h ≠ []
      ∧ (∃ m : ℤ, (w.clock h).read v.time = (m : ℝ) * up.base.tick)
      ∧ ρ₀ + ((Function.update st.views h' (st.views h' ++ [ev]) h).countP isTimerEvent : ℝ)
          * up.base.tick < (w.clock h).read v.time := by
    intro v hv₁ hvh
    obtain ⟨hvn, hm, hgt⟩ := ha v (hsub.subset hv₁) hvh
    by_cases hh : h' = h
    · subst hh
      have hnotT : isTimerEvent ev = false := by
        by_contra hT'
        have hT'' : isTimerEvent ev = true := Bool.eq_true_of_not_eq_false hT'
        obtain ⟨tm, _, huh, _, hcnt⟩ := hfire hT'' rfl
        have h1 : 1 ≤ st₁.timers.countP (fun x => x.host = h') :=
          List.countP_pos_iff.2 ⟨v, hv₁, by simpa using hvh⟩
        omega
      refine ⟨by simp, hm, ?_⟩
      rw [Function.update_self, List.countP_append, List.countP_singleton, hnotT]
      simpa using hgt
    · rw [Function.update_of_ne (Ne.symm hh)]
      exact ⟨hvn, hm, hgt⟩
  have hnew : newT = [] ∨ ∃ v, newT = [v] ∧ v.host = h'
      ∧ (w.clock h').read v.time = nextTimer Int.floor up.base.tick ((w.clock h').read t)
      ∧ (isTimerEvent ev = true ∨ st.views h' = []) := by
    rcases htimers (st.views h') ev with h0 | ⟨h1, hc⟩
    · exact Or.inl (by simp only [newT, h0, List.filterMap_nil])
    · simp only [newT, h1, List.filterMap_cons, List.filterMap_nil]
      by_cases hlt : (w.clock h').read t < nextTimer Int.floor up.base.tick ((w.clock h').read t)
      · rcases hu : (w.clock h').timeAt (nextTimer Int.floor up.base.tick ((w.clock h').read t))
          with _ | tm
        · exact Or.inl (by simp [ev, hlt])
        · exact Or.inr ⟨⟨tm, h'⟩, by simp [ev, hlt], rfl, Clock.read_timeAt hu, hc⟩
      · exact Or.inl (by simp [ev, hlt])
  rcases hnew with h0 | ⟨v, hv1, hvh, hread, hcond⟩
  · rw [h0, List.append_nil]
    exact ⟨hkeep, hsub.countP_le.trans hb⟩
  · rw [hv1]
    by_cases hh : h' = h
    · subst hh
      have hfirst : isTimerEvent ev = false → st.views h' = []
          ∧ st₁.timers.countP (fun x => x.host = h') = 0 := by
        intro hF
        have hnil : st.views h' = [] := hcond.resolve_left (by simp [hF])
        refine ⟨hnil, List.countP_eq_zero.2 fun tm htm => ?_⟩
        simp only [decide_eq_true_eq]
        intro huh
        exact (ha tm (hsub.subset htm) huh).1 hnil
      have hfire' : isTimerEvent ev = true →
          (∃ tm ∈ st.timers, tm.host = h' ∧ tm.time = t)
          ∧ st₁.timers.countP (fun x => x.host = h') = 0 := by
        intro hT'
        obtain ⟨tm, htm, huh, hut, hcnt⟩ := hfire hT' rfl
        exact ⟨⟨tm, htm, huh, hut⟩, by omega⟩
      refine ⟨fun tm htm' huh' => ?_, ?_⟩
      · rcases List.mem_append.1 htm' with htm' | htm'
        · exact hkeep tm htm' huh'
        · rw [List.mem_singleton.1 htm']
          refine ⟨by simp, ⟨Int.floor ((w.clock h').read t / up.base.tick) + 1, by
            rw [hread]; unfold nextTimer; push_cast; rfl⟩, ?_⟩
          rw [Function.update_self, List.countP_append, List.countP_singleton, hread]
          have hnext : (w.clock h').read t
              < nextTimer Int.floor up.base.tick ((w.clock h').read t) := by
            unfold nextTimer
            have := Int.lt_floor_add_one ((w.clock h').read t / up.base.tick)
            have h2 := mul_lt_mul_of_pos_right this htick
            rw [div_mul_cancel₀ _ htick.ne'] at h2
            push_cast; exact h2
          cases hT' : isTimerEvent ev
          · obtain ⟨hnil, _⟩ := hfirst hT'
            rw [hnil]; simp only [List.countP_nil, Bool.false_eq_true, ↓reduceIte, add_zero,
              Nat.cast_zero, zero_mul, add_zero]
            linarith only [hρ, hnext]
          · obtain ⟨⟨u₀, hu₀, hu₀h, hu₀t⟩, _⟩ := hfire' hT'
            obtain ⟨-, ⟨m, hm⟩, hgt⟩ := ha u₀ hu₀ hu₀h
            rw [hu₀t] at hm
            have hfl : nextTimer Int.floor up.base.tick ((w.clock h').read t)
                = (w.clock h').read t + up.base.tick := by
              unfold nextTimer
              rw [hm, mul_div_cancel_right₀ _ htick.ne', Int.floor_intCast]
              push_cast; ring
            rw [hfl]
            simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
            rw [hu₀t] at hgt
            linarith only [hgt]
      · rw [List.countP_append, List.countP_singleton]
        have h0 : st₁.timers.countP (fun x => x.host = h') = 0 := by
          cases hT' : isTimerEvent ev
          · exact (hfirst hT').2
          · exact (hfire' hT').2
        rw [h0]; split <;> omega
    · refine ⟨fun tm htm' huh' => ?_, ?_⟩
      · rcases List.mem_append.1 htm' with htm' | htm'
        · exact hkeep tm htm' huh'
        · exact absurd (hvh ▸ (List.mem_singleton.1 htm' ▸ huh')) hh
      · rw [List.countP_append, List.countP_singleton]
        simp only [hvh, hh, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hsub.countP_le.trans hb

private theorem uTimerSpacing_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (hT : 0 < adaptTime) (ermWindow : ℕ) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) :
    TimerSpacing w h
      ((w.clock h).read ((unifiedSolution dep lookahead c u adaptTime ermWindow).eventTime w la 0))
      (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.tick
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).timers
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).views := by
  induction n with
  | zero => exact ⟨fun v hv => absurd hv List.not_mem_nil, Nat.zero_le _⟩
  | succ n ih =>
      have hρ := (w.clock h).strictMono.monotone
        (CodedSolution.eventTime_mono (unifiedSolution dep lookahead c u adaptTime ermWindow)
          w la (Nat.zero_le n))
      obtain ⟨h', obs, hcase⟩ :=
        step_eq_cases (unifiedSolution dep lookahead c u adaptTime ermWindow) w la n
      rcases hcase with ⟨-, hev, -, hs⟩ | ⟨r, -, hev, -, -, -, hs⟩ | ⟨q, -, hev, -, hs⟩
        | ⟨q, tm, htm, huh, hut, rfl, hs⟩ <;> rw [hs]
      · exact uTimerSpacing_handle dep lookahead c u hT ermWindow w la ih rfl (List.Sublist.refl _)
          hρ fun hT' => absurd (hev.symm.trans hT') Bool.false_ne_true
      · exact uTimerSpacing_handle dep lookahead c u hT ermWindow w la ih rfl (List.Sublist.refl _)
          hρ fun hT' => absurd (hev.symm.trans hT') Bool.false_ne_true
      · exact uTimerSpacing_handle dep lookahead c u hT ermWindow w la ih rfl (List.Sublist.refl _)
          hρ fun hT' => absurd (hev.symm.trans hT') Bool.false_ne_true
      · refine uTimerSpacing_handle dep lookahead c u hT ermWindow w la ih rfl
          (List.eraseIdx_sublist _ _) hρ
          fun _ hh => ⟨tm, List.mem_of_getElem? htm, huh.trans hh, hut, ?_⟩
        have := countP_eraseIdx (fun v : Timer H => decide (v.host = h)) htm
        rwa [ite_eq_left (by simpa using huh.trans hh)] at this

/-- **Deterministic non-Zeno progress (`unifiedSolution_nonZeno`):** for any finite host set `H`,
positive `adaptTime`, and **every** outcome `p : UnifiedSpace H R` of `UnifiedWorld`, the run of
`unifiedSolution` passes every true time `T`. -/
theorem unifiedSolution_nonZeno [Fintype H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (hT : 0 < adaptTime) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (la : ℕ+) (T : Time) :
    ∃ n, T < (unifiedSolution dep lookahead c u adaptTime ermWindow).eventTime
      (unifiedWorld dep p) la n := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set w := unifiedWorld dep p
  have htick : 0 < up.base.tick :=
    deriveProtocolParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep).toNeutralTold
      lookahead (ObjectiveWeights.ofWeights c) u adaptTime
      (show (0 : ℝ) < physRateBound by unfold physRateBound; norm_num) hT
  have hbud := unifiedSolution_withinBudget dep lookahead c u adaptTime ermWindow p la
  by_contra hall
  simp only [not_exists, not_lt] at hall
  obtain ⟨Bh, hBh⟩ := unifiedWorld_capture_unbounded dep p T
  choose Ba hBa using fun r => unifiedWorld_asked_unbounded dep p r T
  have ht₀ : ∀ k, σ.eventTime w la 0 ≤ σ.eventTime w la k :=
    fun k => CodedSolution.eventTime_mono σ w la (Nat.zero_le k)
  obtain ⟨S, hS⟩ : ∃ S, ∀ m, (σ.states w la m).sent.length ≤ S := by
    refine ⟨∑ _b ∈ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range
      (⌊T - σ.eventTime w la 0⌋₊ + 1), dep.messages,
        fun m => (length_le_sum_fibers (fun s : Sent H => (s.origin, s.destination,
          ⌊s.time - σ.eventTime w la 0⌋₊)) _ _ fun s hs => ?_).trans
            (Finset.sum_le_sum fun b _ => ?_)⟩
    · obtain ⟨k, -, hk⟩ := sent_time σ w la m s hs
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by rw [hk]; linarith only [hall k]))
    · obtain ⟨i, j, k⟩ := b
      refine le_trans ?_ (hbud m i j (σ.eventTime w la 0 + k)).1
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun s hs hsk => ?_
      obtain ⟨m', -, hm'⟩ := sent_time σ w la m s hs
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hsk ⊢
      obtain ⟨rfl, rfl, hk⟩ := hsk
      have h0 : 0 ≤ s.time - σ.eventTime w la 0 := by
        rw [hm']; linarith only [ht₀ m']
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one (s.time - σ.eventTime w la 0)
      rw [hk] at h1 h2
      exact ⟨rfl, rfl, by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨C, hC⟩ : ∃ C : H → ℕ, ∀ m (q : ℕ) (tm : Timer H),
      (σ.states w la m).timers[q]? = some tm → tm.time ≤ T →
        ((σ.states w la m).views tm.host).countP isTimerEvent < C tm.host := by
    refine ⟨fun h => ⌊((w.clock h).read T - (w.clock h).read (σ.eventTime w la 0))
      / up.base.tick⌋₊ + 1, fun m q tm htm hut => ?_⟩
    have h1 := ((uTimerSpacing_run dep lookahead c u hT ermWindow w la tm.host m).1 tm
      (List.mem_of_getElem? htm) rfl).2.2
    have h2 := (w.clock tm.host).strictMono.monotone hut
    refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    rw [le_div_iff₀ htick]
    linarith only [h1, h2]
  have hdec : ∀ m, remaining Bh S Ba C (σ.states w la m) + m
      ≤ remaining Bh S Ba C (σ.states w la 0) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
        have := remaining_step σ w la hBh hBa m (hall m) (hS (m + 1)) (hC m)
        omega
  have := hdec (remaining Bh S Ba C (σ.states w la 0) + 1)
  omega

end Unisono.Solutions.Adaptive.Unified
