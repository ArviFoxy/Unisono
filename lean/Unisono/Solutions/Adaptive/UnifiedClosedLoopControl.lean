/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopRoom
public import Unisono.Solutions.Adaptive.UnifiedTailSplit

/-!
# Zero-Hypothesis Closed-Loop Control, Discontinuity, Pathwise Cox, and Remote Mute Bounds

Provides the deterministic closed-loop control theorems that turn the unconditional transport and
ring invariants of `UnifiedClosedLoopInvariants` and `UnifiedClosedLoopRoom` into zero-hypothesis
sample-path bounds over `UnifiedWorld` (valid for every outcome `p : UnifiedSpace H R`, with zero
assumed-performance hypotheses):

1. **Unconditional block-discontinuity, roughness, and fresh-`capRef` latency bounds (Section 1):**
   - `unifiedSolution_block_discontinuityAt_le`: using `BlockAlignedHeld B_c` and the clamped
     target slope bound, every playback block `b` suffers at most `4` discontinuities (when
     `B_out ≤ B_c` and `Fintype.card H ≤ 3`), yielding unconditional long-run discontinuity and
     roughness bounds independent of the mute rate.
   - `unifiedSolution_sampleLag_le_of_fresh_capRef`: whenever `st.capRef` at the covering
     playback block satisfies `t_asked - w.source.capture ref ≤ L_ref`, the played sample's true
     lag is bounded by `L_ref + exp κ * (maxLat + 1) + depMaxLeadBlock`.
2. **Pathwise Cox busy-time and even/odd round-max theorems (`Section 2`):**
   - `pathwise_grid_backlog_pos_card_le`: pure telescoping bound on the number of grid times with
     `backlog X t_j > 0` in terms of `backlog X t_0 + X t_N - X t_0` and interval jump counts.
   - `pathwise_sum_round_max_le`: pure telescoping even/odd disjointness bound on
     `∑_{m < M} min H_cap (backlog X t_m)` (`≤ 2 * (backlog X 0 + X ((M + 1) * T_r) - X 0)`).
3. **Zero-hypothesis control-plane liveness (`Section 3`).**
4. **Zero-hypothesis remote muted-sample count (`Section 4`).**
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (IsBacklog backlog isBacklog_backlog)
open Unisono.Spec.StreamingWorld (backlog_nonneg)
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.ExactLaplacian (EdgeObs exactGraphBlue groundedLapMatrix
  groundedLapRhs gaussSolve gaussSolve_unique matMulVec liftVec measuredEdgeWeight)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Slope invariants, unconditional 4-per-block discontinuities, and fresh-`capRef` -/

section SlopeAndBlockDiscontinuities

private theorem runUnifiedHostStep_append_ctrl [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (evs : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    runUnifiedHostStep Nat.floor Int.floor cfg up h (evs ++ [e])
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1 e := by
  have haux : ∀ (l : List (HostEvent H R ℝ)) (st : UnifiedState H R ℝ) (act : HostAction H R ℝ),
      (l ++ [e]).foldl
        (fun acc ev => unifiedStepHost Nat.floor Int.floor cfg up h acc.1 ev) (st, act)
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (l.foldl (fun acc ev => unifiedStepHost Nat.floor Int.floor cfg up h acc.1 ev)
            (st, act)).1 e := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons a tl ih => intro st act; simp only [List.cons_append, List.foldl_cons]; exact ih _ _
  exact haux evs (UnifiedState.init up.knobs.latGrid) ⟨[], [], []⟩

private theorem handle_views_eq_ctrl [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (cs : CodedState H R Msg) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (cs.handle σ w la h₀ t obs).views
      = Function.update cs.views h₀ (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩]) := by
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

private theorem handle_askedNext_eq_ctrl [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (cs : CodedState H R Msg) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (cs.handle σ w la h₀ t obs).askedNext = cs.askedNext := by
  unfold CodedState.handle CodedState.sendAll
  have hfl : ∀ (held : Finset ℕ) (l : List (H × (Msg × CodedSend))) (s : CodedState H R Msg),
      (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).askedNext
        = s.askedNext := by
    intro held l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro s; rw [List.foldl_cons, ih]; unfold CodedState.send
        cases w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) <;> rfl
  rw [hfl]; rfl

private theorem handle_inFlight_prop_ctrl [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (P : Msg → Prop) (cs : CodedState H R Msg) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend))
    (hfl0 : ∀ m ∈ cs.inFlight, P m.contents.1)
    (hsends : ∀ x ∈ (σ h₀ (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩])).sends, P x.2.1) :
    ∀ m ∈ (cs.handle σ w la h₀ t obs).inFlight, P m.contents.1 := by
  unfold CodedState.handle CodedState.sendAll
  have hfl : ∀ (held : Finset ℕ) (l : List (H × (Msg × CodedSend))) (s : CodedState H R Msg),
      (∀ m ∈ s.inFlight, P m.contents.1) →
      (∀ x ∈ l, P x.2.1) →
      ∀ m ∈ (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).inFlight,
        P m.contents.1 := by
    intro held l; induction l with
    | nil => intro s hs _; exact hs
    | cons a tl ih =>
        intro s hs hl m hm
        refine ih _ (fun m' hm' => ?_) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hm
        unfold CodedState.send at hm'; dsimp only at hm'
        cases hd : w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) with
        | none => rw [hd] at hm'; exact hs m' hm'
        | some tArr =>
            rw [hd] at hm'; simp only [List.mem_append, List.mem_singleton] at hm'
            exact hm'.elim (hs m') (fun heq => heq ▸ hl a List.mem_cons_self)
  exact hfl _ _ _ hfl0 hsends

private theorem unifiedHostStateAt_succ_cases_ctrl [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) :
    unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)
      = unifiedHostStateAt dep lookahead c u knobs w la h n
    ∨ ∃ ev : HostEvent H R ℝ,
        unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)
          = (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
              (paramsOfDeployment dep lookahead c u knobs) h
              (unifiedHostStateAt dep lookahead c u knobs w la h n) ev).1 := by
  set σ := unifiedSolution dep lookahead c u knobs
  set cs := σ.states w la n
  have hv_step : (σ.states w la (n + 1)).views h = cs.views h
      ∨ ∃ ev : Event H R (Msg H R ℝ × CodedSend),
          (σ.states w la (n + 1)).views h = cs.views h ++ [ev] := by
    have hcase : ∀ (cs0 : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
        (obs : Observation H R (Msg H R ℝ × CodedSend)),
        cs0.views = cs.views →
        (cs0.handle σ w la h₀ t obs).views h = cs.views h
          ∨ ∃ ev, (cs0.handle σ w la h₀ t obs).views h = cs.views h ++ [ev] := by
      intro cs0 h₀ t obs hv0
      have hv := congrFun (handle_views_eq_ctrl σ w la cs0 h₀ t obs) h
      rw [hv, hv0]
      by_cases hh : h = h₀
      · subst hh; right; exact ⟨⟨(w.clock h).read t, obs⟩, Function.update_self ..⟩
      · left; exact Function.update_of_ne hh ..
    change (cs.step σ w la).views h = cs.views h
      ∨ ∃ ev, (cs.step σ w la).views h = cs.views h ++ [ev]
    unfold CodedState.step
    cases earliest (cs.toState.key w) cs.toState.due with
    | none => exact Or.inl rfl
    | some ev0 =>
        cases ev0 with
        | handed b =>
            dsimp only
            exact hcase cs w.sender (w.source.handed b) _ rfl
        | asked r b =>
            dsimp only
            exact hcase cs (w.host r) ((w.speaker r).asked b) _ rfl
        | timer q =>
            dsimp only
            cases htm : cs.timers[q]? with
            | none => exact Or.inl rfl
            | some tm =>
                exact hcase { cs with timers := cs.timers.eraseIdx q } tm.host tm.time .timer rfl
        | arrival q =>
            dsimp only
            cases hq : cs.inFlight[q]? with
            | none => exact Or.inl rfl
            | some m =>
                exact hcase { cs with inFlight := cs.inFlight.eraseIdx q } m.destination m.arrival
                  (.received m.origin m.contents (cs.brought m)
                    ((w.clock m.destination).read m.reached)) rfl
  rcases hv_step with hsame | ⟨ev, happ⟩
  · left; unfold unifiedHostStateAt; rw [hsame]
  · right; refine ⟨toHostEvent ev, ?_⟩
    unfold unifiedHostStateAt
    rw [happ, List.map_append, List.map_singleton, runUnifiedHostStep_append_ctrl]

private theorem clampSkew_abs_le (s : ℝ) : |clampSkew s| ≤ 1 / 1000 := by
  unfold clampSkew maxRelSkew
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem mem_sortList_iff {α : Type} [LinearOrder α] (l : List α) (x : α) :
    x ∈ sortList l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons a tl ih =>
      simp only [sortList]
      have hins : ∀ (ys : List α), x ∈ insertSorted a ys ↔ x = a ∨ x ∈ ys := by
        intro ys; induction ys with
        | nil => simp [insertSorted]
        | cons b bs ihb =>
            unfold insertSorted; split_ifs
            · simp
            · simp only [List.mem_cons, ihb]; tauto
      rw [hins, ih, List.mem_cons]

private theorem medianOf_abs_le {l : List ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ x ∈ l, |x| ≤ B) : |medianOf l| ≤ B := by
  unfold medianOf
  set s := sortList l
  by_cases hlt : l.length / 2 < s.length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact hl _ ((mem_sortList_iff l _).mp (List.getElem_mem hlt))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), abs_zero]; exact hB

private theorem halfWindowSlopes_abs_le (D : ℝ) (acc : List (ℕ × ℝ)) (x : ℝ)
    (hx : x ∈ halfWindowSlopes D acc) : |x| ≤ 1 / 1000 := by
  unfold halfWindowSlopes at hx
  rw [List.mem_filterMap] at hx
  obtain ⟨⟨⟨b₁, r₁⟩, ⟨b₂, r₂⟩⟩, _, hsome⟩ := hx
  dsimp only at hsome
  split_ifs at hsome with hlt
  simp only [Option.some.injEq] at hsome
  rw [← hsome]; exact clampSkew_abs_le _

private theorem devFilterWithSlow_slope_abs_le (slowCap minAnchors : ℕ+) (win stride : ℕ)
    (tol D : ℝ) (ring : List (ℕ × ℝ × ℝ)) (slowRing : List (ℕ × ℝ)) {e : DevEst ℝ}
    (he : (deviceFilterWithSlow slowCap minAnchors win stride tol D ring slowRing).1 = some e) :
    |e.devSlope| ≤ 1 / 1000 := by
  unfold deviceFilterWithSlow at he
  dsimp only at he
  generalize hlast : (List.map (fun b => (b, ringValue D Prod.snd ring b - (b : ℝ) * D))
    (List.filter (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
      (List.map Prod.fst (ring.drop (ring.length - win))))).getLast? = accLast at he
  cases accLast with
  | none => cases he
  | some pRef =>
      simp only [Option.some.injEq] at he
      rw [← he]; dsimp only
      set src : List (ℕ × ℝ) :=
        if (minAnchors : ℕ) ≤ (updateSlowRing slowCap stride slowRing _).length
        then updateSlowRing slowCap stride slowRing _ else _
      by_cases hemp : (halfWindowSlopes D src).isEmpty = true
      · rw [ite_eq_left hemp, abs_zero]; norm_num
      · rw [ite_eq_right hemp]
        exact medianOf_abs_le (by norm_num) (halfWindowSlopes_abs_le D src)

private theorem unifiedStepHost_lastSpkEst_slope_le [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ)
    (ev : HostEvent H R ℝ) (r : Fin R)
    (hst : ∀ e, st.lastSpkEst r = some e → |e.devSlope| ≤ 1 / 1000) :
    ∀ e, (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1.lastSpkEst r = some e →
      |e.devSlope| ≤ 1 / 1000 := by
  rcases ev with ⟨now, obs⟩
  intro e he
  unfold unifiedStepHost at he; dsimp only at he
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : st0.lastSpkEst r = st.lastSpkEst r := by dsimp only [st0]; split_ifs <;> rfl
  cases obs with
  | handed frames reported =>
      simp only [unifiedStepHanded] at he; rw [hst0] at he; exact hst e he
  | asked r' outs rep =>
      simp only [unifiedStepAsked] at he
      by_cases hrr : r = r'
      · subst hrr; rw [Function.update_self] at he
        set spk? := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors
          up.base.devWin (devSlowStride Nat.floor up.knobs.slowStrideDur (cfg.outBlockDur r))
          (gateTol physRateBound up.base.devWin (cfg.outBlockDur r)) (cfg.outBlockDur r)
          (pushBounded (2 * up.base.devWin)
            (st0.outCount r, now,
              devSafeReport up.knobs.cbJitterTol
                (devBiasTol up.knobs.biasTolFloor (cfg.outBlockDur r) (cfg.speakerLead r))
                (cfg.speakerLead r) now rep
              - (((outs.head?.getD 0 : ℕ) : ℝ) - ((st0.outCount r * cfg.outBlock r : ℕ) : ℝ))
                / cfg.rate)
            (st0.outRing r))
          (st0.outSlowRing r)).1
        cases hsp : spk? with
        | some e' =>
            have h1 : spk?.or (st0.lastSpkEst r) = some e := he
            rw [hsp] at h1; simp only [Option.or, Option.some.injEq] at h1
            subst h1; exact devFilterWithSlow_slope_abs_le _ _ _ _ _ _ _ _ hsp
        | none =>
            have h1 : spk?.or (st0.lastSpkEst r) = some e := he
            rw [hsp] at h1; simp only [Option.or] at h1; rw [hst0] at h1; exact hst e h1
      · rw [Function.update_of_ne hrr] at he; rw [hst0] at he; exact hst e he
  | timer =>
      have hsame : (unifiedStepTimer cfg up h st0 now).state.lastSpkEst r = st0.lastSpkEst r := by
        unfold unifiedStepTimer; dsimp only; split_ifs <;> rfl
      have he' : (unifiedStepTimer cfg up h st0 now).state.lastSpkEst r = some e := he
      rw [hsame, hst0] at he'; exact hst e he'
  | received orig msg brought stamp =>
      have hsame : (unifiedStepReceived cfg up h st0 now orig msg brought stamp).state.lastSpkEst r
          = st0.lastSpkEst r := by
        unfold unifiedStepReceived
        cases msg with
        | ping _ => dsimp only; split_ifs <;> rfl
        | pong t1 t2 t3 =>
            dsimp only; unfold unifiedReceivePong; dsimp only
            by_cases hh : h = cfg.sender
            · simp only [hh, ↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base now
              cases pe _ <;> rfl
            · simp only [hh, ↓reduceIte]; split_ifs <;> rfl
        | edgeReport _ _ => dsimp only; split_ifs <;> rfl
        | sync _ =>
            dsimp only; split_ifs
            · rfl
            · unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
        | audio _ _ _ _ _ info =>
            dsimp only; split_ifs
            · rfl
            · unfold unifiedReceiveAudio; dsimp only
              unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
        | feedback _ _ _ =>
            dsimp only; split_ifs
            · unfold unifiedReceiveFeedback; rfl
            · rfl
      have he' : (unifiedStepReceived cfg up h st0 now orig msg brought stamp).state.lastSpkEst r
          = some e := he
      rw [hsame, hst0] at he'; exact hst e he'

private theorem unifiedHostStateAt_lastSpkEst_slope_le [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) (r : Fin R) (e : DevEst ℝ)
    (he : (unifiedHostStateAt dep lookahead c u knobs w la h n).lastSpkEst r
      = some e) :
    |e.devSlope| ≤ 1 / 1000 := by
  revert e he
  induction n with
  | zero =>
      intro e he
      simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init, CodedSolution.states,
        CodedState.start, State.start] at he
  | succ m ih =>
      intro e he
      rcases unifiedHostStateAt_succ_cases_ctrl dep lookahead c u knobs w la h m with
        heq | ⟨ev, heq⟩
      · rw [heq] at he; exact ih e he
      · rw [heq] at he; exact unifiedStepHost_lastSpkEst_slope_le _ _ _ _ _ _ ih e he

private theorem bestSlopeCandPen_mem {pen : ℝ} {cands : List (ℝ × ℝ × ℝ)} {x : ℝ × ℝ × ℝ}
    (hx : bestSlopeCandPen pen cands = some x) : x ∈ cands := by
  cases cands with
  | nil => cases hx
  | cons a tl =>
      simp only [bestSlopeCandPen, Option.some.injEq] at hx
      have hfold : ∀ (l : List (ℝ × ℝ × ℝ)) (acc : ℝ × ℝ × ℝ),
          l.foldl (fun best cur =>
            if slopeCandScore pen best < slopeCandScore pen cur then cur else best) acc = acc
          ∨ l.foldl (fun best cur =>
            if slopeCandScore pen best < slopeCandScore pen cur then cur else best) acc ∈ l := by
        intro l; induction l with
        | nil => intro acc; exact Or.inl rfl
        | cons b bs ih =>
            intro acc; simp only [List.foldl_cons]
            split_ifs
            · rcases ih b with h1 | h2
              · exact Or.inr (h1.symm ▸ List.mem_cons_self)
              · exact Or.inr (List.mem_cons_of_mem _ h2)
            · rcases ih acc with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem _ h2)
      rw [← hx]
      rcases hfold tl a with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h2

private theorem driftCompOneWayEst_slope_abs_le {slopeGridHalf knotEnds : ℕ+}
    {slopePenFrac maxReplyLag rttFloor now tCut : ℝ}
    {xs : List (EdgeObs ℝ)} {e : EdgeEst ℝ}
    (he : driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor now tCut xs
      = some e) :
    |e.slope| ≤ 1 / 1000 := by
  unfold driftCompOneWayEst at he; dsimp only at he
  cases hmin : (validExchanges maxReplyLag xs).argmin EdgeObs.rtt with
  | none => rw [hmin] at he; cases he
  | some best =>
      rw [hmin] at he; dsimp only at he
      set recent := (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime)
      cases hrec : recent with
      | nil =>
          rw [hrec] at he; simp only [Option.some.injEq] at he
          rw [← he]; dsimp only; rw [abs_zero]; norm_num
      | cons a tl =>
          cases tl with
          | nil =>
              rw [hrec] at he; simp only [Option.some.injEq] at he
              rw [← he]; dsimp only; rw [abs_zero]; norm_num
          | cons b tl2 =>
              rw [hrec] at he; dsimp only at he
              cases hbest : bestSlopeCandPen (slopePenFrac * max 0 (now - tCut))
                  ((slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds (a :: b :: tl2)).filterMap
                    (evalSlopeCand now (a :: b :: tl2))) with
              | none =>
                  rw [hbest] at he; simp only [Option.some.injEq] at he
                  rw [← he]; dsimp only; rw [abs_zero]; norm_num
              | some res =>
                  rw [hbest] at he; simp only [Option.some.injEq] at he
                  have hmem := bestSlopeCandPen_mem hbest
                  rw [List.mem_filterMap] at hmem
                  obtain ⟨s, hs_in, hse⟩ := hmem
                  unfold evalSlopeCand at hse
                  cases hf : (a :: b :: tl2).argmin (compFwdDelay now s) <;>
                    cases hb : (a :: b :: tl2).argmin (compBwdDelay now s) <;>
                    simp only [hf, hb] at hse
                  · cases hse
                  · cases hse
                  · cases hse
                  · split_ifs at hse
                    simp only [Option.some.injEq] at hse
                    have hs_eq : e.slope = s := by rw [← he, ← hse]
                    rw [hs_eq]
                    rcases List.mem_append.mp hs_in with hgrid | hknot
                    · have hsg : ∀ x ∈ (slopeGrid slopeGridHalf : List ℝ), |x| ≤ 1 / 1000 := by
                        intro x hx; unfold slopeGrid at hx; rw [List.mem_map] at hx
                        obtain ⟨i, hi, rfl⟩ := hx
                        have hi' : ∃ j : ℕ, j < 2 * (slopeGridHalf : ℕ) + 1 ∧ i = (j : ℤ) := by
                          simpa [List.mem_range] using hi
                        obtain ⟨j, hj, rfl⟩ := hi'
                        have hH : (0 : ℝ) < ((slopeGridHalf : ℕ) : ℝ) :=
                          Nat.cast_pos.mpr slopeGridHalf.pos
                        have hir : (j : ℝ) ≤ 2 * ((slopeGridHalf : ℕ) : ℝ) := by
                          exact_mod_cast (show j ≤ 2 * (slopeGridHalf : ℕ) by omega)
                        have hi0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
                        have hnum : |((((j : ℤ) - ((slopeGridHalf : ℕ) : ℤ) : ℤ) : ℝ))|
                            ≤ ((slopeGridHalf : ℕ) : ℝ) := by
                          rw [abs_le]; push_cast; constructor <;> linarith
                        have hmrs : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
                        rw [abs_div, abs_mul, abs_of_nonneg hmrs, abs_of_pos hH,
                          div_le_iff₀ hH]
                        calc maxRelSkew * |((((j : ℤ) - ((slopeGridHalf : ℕ) : ℤ) : ℤ) : ℝ))|
                            ≤ maxRelSkew * ((slopeGridHalf : ℕ) : ℝ) :=
                              mul_le_mul_of_nonneg_left hnum hmrs
                          _ = (1 / 1000 : ℝ) * ((slopeGridHalf : ℕ) : ℝ) := by
                              unfold maxRelSkew; rfl
                      exact hsg s hgrid
                    · unfold pairSlopeKnots at hknot; rw [List.mem_flatMap] at hknot
                      obtain ⟨x, _, hknot⟩ := hknot; rw [List.mem_flatMap] at hknot
                      obtain ⟨y, _, hknot⟩ := hknot
                      rcases List.mem_append.mp hknot with h1 | h2
                      · split_ifs at h1
                        · simp only [List.mem_singleton] at h1; rw [h1]; exact clampSkew_abs_le _
                        · cases h1
                      · split_ifs at h2
                        · simp only [List.mem_singleton] at h2; rw [h2]; exact clampSkew_abs_le _
                        · cases h2

private theorem gaussSolve_one_eval (a b : ℝ) :
    gaussSolve (fun (_ _ : Fin 1) => a) (fun (_ : Fin 1) => b) 0
      = if a = 0 then 0 else b / a := by
  have h1 : Unisono.Solutions.Optimal.ExactLaplacian.selectPivot
      (fun (_ _ : Fin 1) => a) 0 = 0 := Subsingleton.elim _ _
  have hswA : Unisono.Solutions.Optimal.ExactLaplacian.swapRows 0 0
      (fun (_ _ : Fin 1) => a) = fun _ _ => a := by
    funext i j; fin_cases i; fin_cases j; rfl
  have hswb : Unisono.Solutions.Optimal.ExactLaplacian.swapRows 0 0
      (fun (_ : Fin 1) => b) = fun _ => b := by
    funext i; fin_cases i; rfl
  have helim : Unisono.Solutions.Optimal.ExactLaplacian.elimCol 0
      (fun (_ _ : Fin 1) => a) (fun (_ : Fin 1) => b)
      = (fun _ _ => a, fun _ => b) := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimCol
    split_ifs
    · rfl
    · refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)
      · fin_cases i; simp
      · fin_cases i; simp
  have hfwd : Unisono.Solutions.Optimal.ExactLaplacian.fwdElimAux 1
      (fun (_ _ : Fin 1) => a) (fun (_ : Fin 1) => b)
      = (fun _ _ => a, fun _ => b) := by
    change Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0
      (fun _ _ => a) (fun _ => b) = _
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimStep; dsimp only
    rw [h1, hswA, hswb, helim]
  unfold gaussSolve; rw [hfwd]
  change Unisono.Solutions.Optimal.ExactLaplacian.backSubStep
      (fun (_ _ : Fin 1) => a) (fun (_ : Fin 1) => b) 0 (fun (_ : Fin 1) => (0 : ℝ)) 0 = _
  unfold Unisono.Solutions.Optimal.ExactLaplacian.backSubStep
  simp

private theorem gaussSolve_one_bound {a d M : ℝ} (hM : 0 ≤ M) (hd : |d| ≤ M) :
    ∀ i : Fin 1, |gaussSolve (fun (_ _ : Fin 1) => a) (fun (_ : Fin 1) => a * d) i| ≤ M := by
  intro i; fin_cases i
  change |gaussSolve (fun (_ _ : Fin 1) => a) (fun (_ : Fin 1) => a * d) 0| ≤ M
  rw [gaussSolve_one_eval]
  split_ifs with ha0
  · rw [abs_zero]; exact hM
  · rw [mul_div_cancel_left₀ _ ha0]; exact hd

private theorem swapRows_self_eq {n : ℕ} {α : Type*} (k : Fin n) (f : Fin n → α) :
    Unisono.Solutions.Optimal.ExactLaplacian.swapRows k k f = f := by
  funext i; unfold Unisono.Solutions.Optimal.ExactLaplacian.swapRows; split_ifs with h
  · rw [h]
  · rfl

private theorem gaussSolve_two_diag_eval (a b r0 r1 : ℝ) :
    let A : Fin 2 → Fin 2 → ℝ := fun i j =>
      if i = 0 then (if j = 0 then a else 0) else (if j = 0 then 0 else b)
    let rhs : Fin 2 → ℝ := fun i => if i = 0 then r0 else r1
    gaussSolve A rhs 0 = (if a = 0 then 0 else r0 / a)
      ∧ gaussSolve A rhs 1 = (if b = 0 then 0 else r1 / b) := by
  intro A rhs
  have habs_nn : 0 ≤ Unisono.Solutions.Optimal.ExactLaplacian.absK a := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.absK; split_ifs <;> linarith
  have hp0 : Unisono.Solutions.Optimal.ExactLaplacian.selectPivot A 0 = 0 := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.selectPivot
    change (List.foldl _ 0 ([0, 1] : List (Fin 2))) = 0
    simp only [List.foldl_cons, List.foldl_nil, A, ↓reduceIte, Fin.isValue, one_ne_zero,
      le_refl, true_and, lt_self_iff_false]
    have h0 : Unisono.Solutions.Optimal.ExactLaplacian.absK (0 : ℝ) = 0 := by
      unfold Unisono.Solutions.Optimal.ExactLaplacian.absK; simp
    rw [h0, ite_eq_right (fun h => not_lt.mpr habs_nn h.2)]
  have he0 : Unisono.Solutions.Optimal.ExactLaplacian.elimCol 0 A rhs = (A, rhs) := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimCol
    split_ifs with h0
    · rfl
    · refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)
      · fin_cases i <;> fin_cases j <;> simp [A]
      · fin_cases i <;> simp [A, rhs]
  have hp1 : Unisono.Solutions.Optimal.ExactLaplacian.selectPivot A 1 = 1 := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.selectPivot
    change (List.foldl _ 1 ([0, 1] : List (Fin 2))) = 1
    simp [Fin.isValue]
  have he1 : Unisono.Solutions.Optimal.ExactLaplacian.elimCol 1 A rhs = (A, rhs) := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimCol
    split_ifs with h0
    · rfl
    · refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)
      · fin_cases i <;> fin_cases j <;> simp [A]
      · fin_cases i <;> simp
  have hstep0 : Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0 A rhs = (A, rhs) := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimStep; dsimp only
    rw [hp0, swapRows_self_eq, swapRows_self_eq, he0]
  have hstep1 : Unisono.Solutions.Optimal.ExactLaplacian.elimStep 1 A rhs = (A, rhs) := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimStep; dsimp only
    rw [hp1, swapRows_self_eq, swapRows_self_eq, he1]
  have hfwd : Unisono.Solutions.Optimal.ExactLaplacian.fwdElimAux 2 A rhs = (A, rhs) := by
    change Unisono.Solutions.Optimal.ExactLaplacian.elimStep 1
      (Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0 A rhs).1
      (Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0 A rhs).2 = (A, rhs)
    rw [hstep0, hstep1]
  unfold gaussSolve; rw [hfwd]
  change Unisono.Solutions.Optimal.ExactLaplacian.backSubStep A rhs 0
      (Unisono.Solutions.Optimal.ExactLaplacian.backSubStep A rhs 1 (fun _ => 0)) 0 = _
    ∧ Unisono.Solutions.Optimal.ExactLaplacian.backSubStep A rhs 0
      (Unisono.Solutions.Optimal.ExactLaplacian.backSubStep A rhs 1 (fun _ => 0)) 1 = _
  unfold Unisono.Solutions.Optimal.ExactLaplacian.backSubStep
  constructor
  · simp [A, rhs, Fin.sum_univ_two]
  · simp [A, rhs]

private theorem gaussSolve_two_singular_c_eval {c d12 : ℝ} (hc : 0 < c) :
    let A : Fin 2 → Fin 2 → ℝ := fun i j =>
      if i = 0 then (if j = 0 then c else -c) else (if j = 0 then -c else c)
    let rhs : Fin 2 → ℝ := fun i => if i = 0 then c * d12 else -(c * d12)
    gaussSolve A rhs 0 = d12 ∧ gaussSolve A rhs 1 = 0 := by
  intro A rhs
  have hnc : Unisono.Solutions.Optimal.ExactLaplacian.absK (-c) = c := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.absK; rw [ite_eq_left (by linarith)]; ring
  have hpc : Unisono.Solutions.Optimal.ExactLaplacian.absK c = c := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.absK; rw [ite_eq_right (not_lt.mpr hc.le)]
  have hp0 : Unisono.Solutions.Optimal.ExactLaplacian.selectPivot A 0 = 0 := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.selectPivot
    change (List.foldl _ 0 ([0, 1] : List (Fin 2))) = 0
    simp [A, hnc, hpc]
  set U : Fin 2 → Fin 2 → ℝ := fun i j =>
    if i = 0 then (if j = 0 then c else -c) else 0
  set r' : Fin 2 → ℝ := fun i => if i = 0 then c * d12 else 0
  have he0 : Unisono.Solutions.Optimal.ExactLaplacian.elimCol 0 A rhs = (U, r') := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimCol
    rw [show A 0 0 = c from rfl, ite_eq_right hc.ne']
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)
    · fin_cases i <;> fin_cases j <;> simp [A, U, neg_div, div_self hc.ne']
    · fin_cases i <;> simp [A, rhs, r', neg_div, div_self hc.ne']
  have hp1 : Unisono.Solutions.Optimal.ExactLaplacian.selectPivot U 1 = 1 := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.selectPivot
    change (List.foldl _ 1 ([0, 1] : List (Fin 2))) = 1
    simp
  have he1 : Unisono.Solutions.Optimal.ExactLaplacian.elimCol 1 U r' = (U, r') := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimCol
    rw [show U 1 1 = 0 from rfl, ite_eq_left rfl]
  have hstep0 : Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0 A rhs = (U, r') := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimStep; dsimp only
    rw [hp0, swapRows_self_eq, swapRows_self_eq, he0]
  have hstep1 : Unisono.Solutions.Optimal.ExactLaplacian.elimStep 1 U r' = (U, r') := by
    unfold Unisono.Solutions.Optimal.ExactLaplacian.elimStep; dsimp only
    rw [hp1, swapRows_self_eq, swapRows_self_eq, he1]
  have hfwd : Unisono.Solutions.Optimal.ExactLaplacian.fwdElimAux 2 A rhs = (U, r') := by
    change Unisono.Solutions.Optimal.ExactLaplacian.elimStep 1
      (Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0 A rhs).1
      (Unisono.Solutions.Optimal.ExactLaplacian.elimStep 0 A rhs).2 = (U, r')
    rw [hstep0, hstep1]
  unfold gaussSolve; rw [hfwd]
  change Unisono.Solutions.Optimal.ExactLaplacian.backSubStep U r' 0
      (Unisono.Solutions.Optimal.ExactLaplacian.backSubStep U r' 1 (fun _ => 0)) 0 = d12
    ∧ Unisono.Solutions.Optimal.ExactLaplacian.backSubStep U r' 0
      (Unisono.Solutions.Optimal.ExactLaplacian.backSubStep U r' 1 (fun _ => 0)) 1 = 0
  unfold Unisono.Solutions.Optimal.ExactLaplacian.backSubStep
  constructor
  · simp [U, r', hc.ne', mul_div_cancel_left₀]
  · simp [U]

private theorem gaussSolve_two_bound {a b c d1 d2 d12 M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (h1 : |d1| ≤ M) (h2 : |d2| ≤ M) (h12 : |d12| ≤ M) :
    let A : Fin 2 → Fin 2 → ℝ := fun i j =>
      if i = 0 then (if j = 0 then a + c else -c) else (if j = 0 then -c else b + c)
    let rhs : Fin 2 → ℝ := fun i =>
      if i = 0 then a * d1 + c * d12 else b * d2 - c * d12
    ∀ i : Fin 2, |gaussSolve A rhs i| ≤ 2 * M := by
  intro A rhs
  have hd1 := abs_le.mp h1; have hd2 := abs_le.mp h2; have hd12 := abs_le.mp h12
  by_cases hdet : (a + c) * (b + c) - c * c = 0
  · have hab0 : a * b + a * c + b * c = 0 := by linarith
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hA : A = fun i j =>
          if i = 0 then (if j = 0 then a else 0) else (if j = 0 then 0 else b) := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [A]
      have hr : rhs = fun i => if i = 0 then a * d1 else b * d2 := by
        funext i; fin_cases i <;> simp [rhs]
      rw [hA, hr]
      obtain ⟨hg0, hg1⟩ := gaussSolve_two_diag_eval a b (a * d1) (b * d2)
      intro i; fin_cases i
      · change |gaussSolve _ _ 0| ≤ 2 * M; rw [hg0]; split_ifs with ha0
        · rw [abs_zero]; linarith
        · rw [mul_div_cancel_left₀ _ ha0]; linarith
      · change |gaussSolve _ _ 1| ≤ 2 * M; rw [hg1]; split_ifs with hb0
        · rw [abs_zero]; linarith
        · rw [mul_div_cancel_left₀ _ hb0]; linarith
    · have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      subst ha0; subst hb0
      have hA : A = fun i j =>
          if i = 0 then (if j = 0 then c else -c) else (if j = 0 then -c else c) := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [A]
      have hr : rhs = fun i => if i = 0 then c * d12 else -(c * d12) := by
        funext i; fin_cases i <;> simp [rhs]
      rw [hA, hr]
      obtain ⟨hg0, hg1⟩ := gaussSolve_two_singular_c_eval (d12 := d12) hc_pos
      intro i; fin_cases i
      · change |gaussSolve _ _ 0| ≤ 2 * M; rw [hg0]; linarith
      · change |gaussSolve _ _ 1| ≤ 2 * M; rw [hg1, abs_zero]; linarith
  · have hdet_pos : 0 < (a + c) * (b + c) - c * c := by
      have hnn : 0 ≤ a * b + a * c + b * c := by positivity
      have heq : (a + c) * (b + c) - c * c = a * b + a * c + b * c := by ring
      exact lt_of_le_of_ne (heq ▸ hnn) (Ne.symm hdet)
    set D := (a + c) * (b + c) - c * c
    let x : Fin 2 → ℝ := fun i =>
      if i = 0 then ((b + c) * (a * d1 + c * d12) + c * (b * d2 - c * d12)) / D
      else (c * (a * d1 + c * d12) + (a + c) * (b * d2 - c * d12)) / D
    have hsol : matMulVec A x = rhs := by
      funext i; fin_cases i
      · simp [matMulVec, Fin.sum_univ_two, A, rhs, x]
        field_simp [hdet_pos.ne']; dsimp only [D]; ring
      · simp [matMulVec, Fin.sum_univ_two, A, rhs, x]
        field_simp [hdet_pos.ne']; dsimp only [D]; ring
    have hinj : ∀ y : Fin 2 → ℝ, matMulVec A y = 0 → y = 0 := by
      intro y hy
      have h0 : (a + c) * y 0 + (-c) * y 1 = 0 := by
        have := congrFun hy 0; simpa [matMulVec, Fin.sum_univ_two, A] using this
      have h1' : (-c) * y 0 + (b + c) * y 1 = 0 := by
        have := congrFun hy 1; simpa [matMulVec, Fin.sum_univ_two, A] using this
      have hy0 : D * y 0 = 0 := by dsimp only [D]; linear_combination (b + c) * h0 + c * h1'
      have hy1 : D * y 1 = 0 := by dsimp only [D]; linear_combination c * h0 + (a + c) * h1'
      funext i; fin_cases i
      · exact (mul_eq_zero.mp hy0).resolve_left hdet_pos.ne'
      · exact (mul_eq_zero.mp hy1).resolve_left hdet_pos.ne'
    have hgx : gaussSolve A rhs = x := gaussSolve_unique hinj hsol
    intro i; rw [hgx]
    have hD_eq : D = a * b + a * c + b * c := by dsimp only [D]; ring
    fin_cases i
    · change |((b + c) * (a * d1 + c * d12) + c * (b * d2 - c * d12)) / D| ≤ 2 * M
      rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
      have hnum : (b + c) * (a * d1 + c * d12) + c * (b * d2 - c * d12)
          = a * (b + c) * d1 + b * c * d2 + b * c * d12 := by ring
      rw [hnum, abs_le]
      have h1' : a * (b + c) * (-M) ≤ a * (b + c) * d1 ∧ a * (b + c) * d1 ≤ a * (b + c) * M :=
        ⟨mul_le_mul_of_nonneg_left hd1.1 (by positivity),
         mul_le_mul_of_nonneg_left hd1.2 (by positivity)⟩
      have h2' : b * c * (-M) ≤ b * c * d2 ∧ b * c * d2 ≤ b * c * M :=
        ⟨mul_le_mul_of_nonneg_left hd2.1 (by positivity),
         mul_le_mul_of_nonneg_left hd2.2 (by positivity)⟩
      have h3' : b * c * (-M) ≤ b * c * d12 ∧ b * c * d12 ≤ b * c * M :=
        ⟨mul_le_mul_of_nonneg_left hd12.1 (by positivity),
         mul_le_mul_of_nonneg_left hd12.2 (by positivity)⟩
      constructor <;> nlinarith
    · change |(c * (a * d1 + c * d12) + (a + c) * (b * d2 - c * d12)) / D| ≤ 2 * M
      rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
      have hnum : c * (a * d1 + c * d12) + (a + c) * (b * d2 - c * d12)
          = a * c * d1 + b * (a + c) * d2 - a * c * d12 := by ring
      rw [hnum, abs_le]
      have h1' : a * c * (-M) ≤ a * c * d1 ∧ a * c * d1 ≤ a * c * M :=
        ⟨mul_le_mul_of_nonneg_left hd1.1 (by positivity),
         mul_le_mul_of_nonneg_left hd1.2 (by positivity)⟩
      have h2' : b * (a + c) * (-M) ≤ b * (a + c) * d2 ∧ b * (a + c) * d2 ≤ b * (a + c) * M :=
        ⟨mul_le_mul_of_nonneg_left hd2.1 (by positivity),
         mul_le_mul_of_nonneg_left hd2.2 (by positivity)⟩
      have h3' : a * c * (-M) ≤ a * c * d12 ∧ a * c * d12 ≤ a * c * M :=
        ⟨mul_le_mul_of_nonneg_left hd12.1 (by positivity),
         mul_le_mul_of_nonneg_left hd12.2 (by positivity)⟩
      constructor <;> nlinarith

private theorem liftVec_abs_le [DecidableEq H] (nonSender : List H) (sender : H)
    (x : Fin nonSender.length → ℝ) {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (h : H) :
    |liftVec nonSender sender x h| ≤ B := by
  unfold liftVec
  split_ifs
  · rw [abs_zero]; exact hB
  · cases (List.finRange nonSender.length).find? fun i => decide (nonSender[i] = h) with
    | none => rw [abs_zero]; exact hB
    | some i => exact hx i

/-- For any finite deployment with `Fintype.card H ≤ 3`, if every edge in `edges` has
`|e.slope| ≤ M` (`0 ≤ M`), then `blindBlueSolve` produces a slope bounded by `2 * M`. -/
theorem blindBlueSolve_slope_abs_le_of_card_le_three [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hsl : ∀ u v e, (u, v, e) ∈ edges → |e.slope| ≤ M) (hcard : Fintype.card H ≤ 3) (h : H) :
    |(blindBlueSolve (UnifiedConfig.ofDeployment dep) p edges now h).2| ≤ 2 * M := by
  set cfg := UnifiedConfig.ofDeployment dep
  set active := freshEdges p.adaptTime now edges
  have hsl_a : ∀ u v e, (u, v, e) ∈ active → |e.slope| ≤ M := fun u v e hm =>
    hsl u v e (List.mem_of_mem_filter hm)
  set w : H → H → ℝ := fun u v =>
    if u = v then 0 else ((edgeLookup active u v).map fun e =>
      measuredEdgeWeight p.rttFloor e.minRtt).getD 0
  set a : H → H → ℝ := fun u v => ((edgeLookup active u v).map EdgeEst.slope).getD 0
  have hw_nn : ∀ u v, 0 ≤ w u v := fun u v => by
    dsimp only [w]; split_ifs
    · exact le_rfl
    · cases hl : edgeLookup active u v with
      | none => simp
      | some e =>
          simp only [Option.map_some, Option.getD_some]
          unfold measuredEdgeWeight
          exact div_nonneg zero_le_one (mul_self_nonneg _)
  have ha_le : ∀ u v, |a u v| ≤ M := fun u v => by
    dsimp only [a]; unfold edgeLookup
    cases hl1 : active.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
    | some x =>
        change |x.2.2.slope| ≤ M
        exact hsl_a x.1 x.2.1 x.2.2 (List.mem_of_find?_eq_some hl1)
    | none =>
        cases hl2 : active.find? (fun x => decide (x.1 = v ∧ x.2.1 = u)) with
        | some x =>
            change |x.2.2.reverse.slope| ≤ M
            have hrev : x.2.2.reverse.slope = -x.2.2.slope := rfl
            rw [hrev, abs_neg]
            exact hsl_a x.1 x.2.1 x.2.2 (List.mem_of_find?_eq_some hl2)
        | none => change |(0 : ℝ)| ≤ M; rw [abs_zero]; exact hM
  have hcov := coversNonSender_of_deployment dep
  have hlen_le : cfg.remotes.length ≤ 2 := by
    have hnd : (cfg.sender :: cfg.remotes).Nodup :=
      List.nodup_cons.mpr ⟨hcov.sender_not_mem, hcov.nodup⟩
    have hsub : (cfg.sender :: cfg.remotes).length ≤ Fintype.card H := hnd.length_le_card
    simp only [List.length_cons] at hsub; omega
  set W : H → H → ℝ := fun u v => w u v + w v u
  set d : H → H → ℝ := fun u v =>
    if W u v = 0 then 0 else (w u v * a u v - w v u * a v u) / W u v
  have hW_nn : ∀ u v, 0 ≤ W u v := fun u v => add_nonneg (hw_nn u v) (hw_nn v u)
  have hW_sym : ∀ u v, W u v = W v u := fun u v => add_comm _ _
  have hd_abs : ∀ u v, |d u v| ≤ M := fun u v => by
    dsimp only [d]; split_ifs with h0
    · rw [abs_zero]; exact hM
    · have hWp : 0 < W u v := lt_of_le_of_ne (hW_nn u v) (Ne.symm h0)
      rw [abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
      have h1 : |w u v * a u v - w v u * a v u| ≤ w u v * |a u v| + w v u * |a v u| := by
        calc |w u v * a u v - w v u * a v u|
            ≤ |w u v * a u v| + |w v u * a v u| := abs_sub _ _
          _ = w u v * |a u v| + w v u * |a v u| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn u v), abs_of_nonneg (hw_nn v u)]
      have h2 := mul_le_mul_of_nonneg_left (ha_le u v) (hw_nn u v)
      have h3 := mul_le_mul_of_nonneg_left (ha_le v u) (hw_nn v u)
      dsimp only [W]; linarith
  have hWd : ∀ u v, W u v * d u v = w u v * a u v - w v u * a v u := fun u v => by
    dsimp only [d]; split_ifs with h0
    · have h1 : w u v = 0 := by linarith [hw_nn u v, hw_nn v u]
      have h2 : w v u = 0 := by linarith [hw_nn u v, hw_nn v u]
      simp [h1, h2]
    · exact mul_div_cancel₀ _ h0
  have hd_anti : ∀ u v, d v u = -d u v := fun u v => by
    dsimp only [d]; rw [hW_sym v u]; split_ifs with h0
    · simp
    · ring
  change |exactGraphBlue cfg.remotes cfg.sender w a h| ≤ 2 * M
  unfold exactGraphBlue
  refine liftVec_abs_le cfg.remotes cfg.sender _ (by linarith) (fun i => ?_) h
  generalize hl : cfg.remotes = rem at hlen_le hcov i ⊢
  match rem, hlen_le, hcov, i with
  | [], _, _, i => exact Fin.elim0 i
  | [v0], _, hcov, i =>
      have hne0 : cfg.sender ≠ v0 := fun heq =>
        hcov.sender_not_mem (heq ▸ List.mem_singleton_self _)
      have hM_eq : groundedLapMatrix [v0] cfg.sender w = fun _ _ => W cfg.sender v0 := by
        funext j k; fin_cases j; fin_cases k
        change ((cfg.sender :: [v0]).map fun u => if u = v0 then 0 else w u v0 + w v0 u).sum
          = W cfg.sender v0
        simp [hne0, W]
      have hr_eq : groundedLapRhs [v0] cfg.sender w a
          = fun _ => W cfg.sender v0 * d cfg.sender v0 := by
        funext j; fin_cases j
        change ((cfg.sender :: [v0]).map fun u => w u v0 * a u v0 - w v0 u * a v0 u).sum
          = W cfg.sender v0 * d cfg.sender v0
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sub_self,
          add_zero, hWd]
      rw [hM_eq, hr_eq]
      exact (gaussSolve_one_bound hM (hd_abs cfg.sender v0) i).trans (by linarith)
  | [v0, v1], _, hcov, i =>
      have hne0 : cfg.sender ≠ v0 := fun heq => hcov.sender_not_mem (heq ▸ List.mem_cons_self)
      have hne1 : cfg.sender ≠ v1 := fun heq =>
        hcov.sender_not_mem (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hne01 : v0 ≠ v1 := by
        have := List.nodup_cons.mp hcov.nodup
        exact fun heq => this.1 (heq ▸ List.mem_singleton_self _)
      have hne10 : v1 ≠ v0 := Ne.symm hne01
      have hM_eq : groundedLapMatrix [v0, v1] cfg.sender w
          = fun j k : Fin 2 =>
              if j = 0 then (if k = 0 then W cfg.sender v0 + W v0 v1 else -W v0 v1)
              else (if k = 0 then -W v0 v1 else W cfg.sender v1 + W v0 v1) := by
        funext j k; fin_cases j <;> fin_cases k <;>
          simp [groundedLapMatrix, hne0, hne1, hne01, hne10, W, add_comm]
      have hr_eq : groundedLapRhs [v0, v1] cfg.sender w a
          = fun j : Fin 2 =>
              if j = 0 then W cfg.sender v0 * d cfg.sender v0 + W v0 v1 * d v1 v0
              else W cfg.sender v1 * d cfg.sender v1 - W v0 v1 * d v1 v0 := by
        funext j; fin_cases j
        · change ((cfg.sender :: [v0, v1]).map fun u =>
              w u v0 * a u v0 - w v0 u * a v0 u).sum
            = W cfg.sender v0 * d cfg.sender v0 + W v0 v1 * d v1 v0
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h1 := hWd cfg.sender v0; have h2 := hWd v1 v0; rw [hW_sym v1 v0] at h2
          have h0 : w v0 v0 * a v0 v0 - w v0 v0 * a v0 v0 = 0 := sub_self _
          linarith
        · change ((cfg.sender :: [v0, v1]).map fun u =>
              w u v1 * a u v1 - w v1 u * a v1 u).sum
            = W cfg.sender v1 * d cfg.sender v1 - W v0 v1 * d v1 v0
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h1 := hWd cfg.sender v1; have h2 := hWd v0 v1
          have h3 : d v1 v0 = -d v0 v1 := hd_anti v0 v1
          have h4 : W v0 v1 * d v1 v0 = -(W v0 v1 * d v0 v1) := by rw [h3]; ring
          have h0 : w v1 v1 * a v1 v1 - w v1 v1 * a v1 v1 = 0 := sub_self _
          linarith
      rw [hM_eq, hr_eq]
      exact gaussSolve_two_bound (hW_nn cfg.sender v0) (hW_nn cfg.sender v1) (hW_nn v0 v1) hM
        (hd_abs cfg.sender v0) (hd_abs cfg.sender v1) (hd_abs v1 v0) i
  | _ :: _ :: _ :: _, hlen, _, _ => simp at hlen

/-- Every edge stored in any host's `edges` table or sent in an `.edgeReport` message has
`|e.slope| ≤ 1 / 1000`, and when `Fintype.card H ≤ 3`, every `SyncInfo` ever stored in `st.sync`
or sent in a `.sync` or `.audio` message has `|info.slope| ≤ 2 / 1000`. -/
theorem unifiedHostStateAt_sync_slope_abs_le [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (hcard : Fintype.card H ≤ 3) (h : H) (n : ℕ) :
    ∀ info, (unifiedHostStateAt dep lookahead c u knobs w la h n).sync = some info →
      |info.slope| ≤ 2 / 1000 := by
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  let MsgSlopeOk : Msg H R ℝ → Prop
    | .edgeReport _ e => |e.slope| ≤ 1 / 1000
    | .sync info => |info.slope| ≤ 2 / 1000
    | .audio _ _ _ _ _ info => |info.slope| ≤ 2 / 1000
    | _ => True
  let StSlopeOk (st : UnifiedState H R ℝ) : Prop :=
    (∀ u' v' e, (u', v', e) ∈ st.edges → |e.slope| ≤ 1 / 1000)
      ∧ (∀ h', |(st.blue h').2| ≤ 2 / 1000)
      ∧ (∀ info, st.sync = some info → |info.slope| ≤ 2 / 1000)
  have hstep_ok : ∀ (h₀ : H) (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ),
      StSlopeOk st →
      (∀ orig msg br stp, ev.obs = .received orig msg br stp → MsgSlopeOk msg) →
      StSlopeOk (unifiedStepHost Nat.floor Int.floor cfg up h₀ st ev).1
        ∧ (∀ dst msg sym,
            (dst, msg, sym) ∈ (unifiedStepHost Nat.floor Int.floor cfg up h₀ st ev).2.sends →
            MsgSlopeOk msg) := by
    intro h₀ st ⟨now, obs⟩ ⟨hedg, hblue, hsync⟩ hmsg
    set st0 := if st.ticking then st else { st with epochStart := now }
    have hedg0 : ∀ u' v' e, (u', v', e) ∈ st0.edges → |e.slope| ≤ 1 / 1000 := by
      dsimp only [st0]; split_ifs <;> exact hedg
    have hblue0 : ∀ h', |(st0.blue h').2| ≤ 2 / 1000 := by
      dsimp only [st0]; split_ifs <;> exact hblue
    have hsync0 : ∀ info, st0.sync = some info → |info.slope| ≤ 2 / 1000 := by
      dsimp only [st0]; split_ifs <;> exact hsync
    have hset_edg : ∀ (es : List (H × H × EdgeEst ℝ)) (u' v' : H) (e : EdgeEst ℝ),
        (∀ a b e', (a, b, e') ∈ es → |e'.slope| ≤ 1 / 1000) → |e.slope| ≤ 1 / 1000 →
        ∀ a b e', (a, b, e') ∈ setEdge es u' v' e → |e'.slope| ≤ 1 / 1000 := by
      intro es u' v' e hes he a b e' hm
      unfold setEdge at hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hes a b e' (List.mem_of_mem_filter h1)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rw [h2.2.2]; exact he
    have hfrom_out : ∀ (o : UnifiedOutcome H R ℝ),
        (∀ x ∈ o.ctrl, MsgSlopeOk x.2) →
        (∀ x ∈ o.audio, MsgSlopeOk x.2.1) →
        StSlopeOk o.state →
        let audio := if h₀ = cfg.sender then o.audio else []
        let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun c => (c.1, c.2, none)
        let gated := gateSends (unifiedLaneBudget up.base)
          (fun s => if s.isSome then cfg.capBlock else 0) physRateBound now o.state.log cands
        StSlopeOk { o.state with log := gated.1, ticking := true }
          ∧ ∀ dst msg sym, (dst, msg, sym) ∈ gated.2 → MsgSlopeOk msg := fun o hc ha hs => by
      refine ⟨hs, fun dst msg sym hm => ?_⟩
      have h1 := gateSends_mem hm
      rcases List.mem_append.mp h1 with h2 | h2
      · rw [List.mem_map] at h2; obtain ⟨x, hx, hxe⟩ := h2
        simp only [Prod.mk.injEq] at hxe; rw [← hxe.2.1]
        split_ifs at hx
        · exact ha x hx
        · cases hx
      · rw [List.mem_map] at h2; obtain ⟨x, hx, hxe⟩ := h2
        simp only [Prod.mk.injEq] at hxe; rw [← hxe.2.1]; exact hc x hx
    cases obs with
    | handed frames reported =>
        unfold unifiedStepHost; dsimp only
        refine hfrom_out (unifiedStepHanded cfg up h₀ st0 now frames reported)
          (fun _ h => by cases h) (fun x hx => ?_) ⟨hedg0, hblue0, hsync0⟩
        unfold unifiedStepHanded at hx; dsimp only at hx
        rw [List.mem_flatMap] at hx; obtain ⟨d, _, hx⟩ := hx
        by_cases hemp : frames.isEmpty = true
        · rw [ite_eq_left hemp] at hx; cases hx
        · rw [ite_eq_right hemp] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hblue0 d
          · cases hpar : pacedParityIdx up.base.fecK
                (min up.base.fecParities (st0.fecPar d)) st0.capCount with
            | none => rw [hpar] at hx; cases hx
            | some j =>
                rw [hpar] at hx; split_ifs at hx
                · simp only [List.mem_singleton] at hx; rw [hx]; exact hblue0 d
                · cases hx
    | asked r' outs rep =>
        unfold unifiedStepHost; dsimp only
        exact hfrom_out (unifiedStepAsked Nat.floor cfg up h₀ st0 now r' outs rep)
          (fun _ h => by cases h) (fun _ h => by cases h) ⟨hedg0, hblue0, hsync0⟩
    | timer =>
        unfold unifiedStepHost; dsimp only
        by_cases hh : h₀ = cfg.sender
        · have hedg' : ∀ u' v' e, (u', v', e) ∈ freshEdges up.base.adaptTime now st0.edges →
              |e.slope| ≤ 1 / 1000 := fun u' v' e hm => hedg0 u' v' e (List.mem_of_mem_filter hm)
          have hblue' : ∀ h', |(blindBlueSolve cfg up.base
              (freshEdges up.base.adaptTime now st0.edges) now h').2| ≤ 2 / 1000 := fun h' =>
            (blindBlueSolve_slope_abs_le_of_card_le_three dep up.base _ now
              (by norm_num : (0 : ℝ) ≤ 1 / 1000) hedg' hcard h').trans (by norm_num)
          refine hfrom_out (unifiedStepTimer cfg up h₀ st0 now) (fun x hx => ?_)
            (fun x hx => by unfold unifiedStepTimer at hx; simp [hh] at hx) ?_
          · unfold unifiedStepTimer at hx; simp only [hh, ↓reduceIte] at hx
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; trivial
              · rw [List.mem_map] at hx; obtain ⟨d, _, rfl⟩ := hx; exact hblue' d
            · rw [List.mem_filterMap] at hx; obtain ⟨d, _, hsome⟩ := hx
              cases hpd : st0.pend d with
              | none => rw [hpd] at hsome; cases hsome
              | some _ => rw [hpd] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                          rw [← hsome]; trivial
          · unfold unifiedStepTimer; simp only [hh, ↓reduceIte]
            exact ⟨hedg', hblue', hsync0⟩
        · refine hfrom_out (unifiedStepTimer cfg up h₀ st0 now) (fun x hx => ?_)
            (fun x hx => by unfold unifiedStepTimer at hx; simp [hh] at hx) ?_
          · unfold unifiedStepTimer at hx; simp only [hh, ↓reduceIte] at hx
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; trivial
                · by_cases hr : st0.ready = true
                  · simp only [hr, ↓reduceIte, List.mem_filterMap] at hx
                    obtain ⟨d, _, hsome⟩ := hx
                    by_cases hds : d = cfg.sender
                    · simp [hds] at hsome
                    · simp only [hds, ↓reduceIte] at hsome
                      cases he : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                        up.knobs.slopePenFrac up.base now (st0.probes d) with
                      | none => rw [he] at hsome; cases hsome
                      | some e =>
                          rw [he] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                          rw [← hsome]; exact driftCompOneWayEst_slope_abs_le he
                  · simp [hr] at hx
              · split_ifs at hx
                · cases hx
                · simp only [List.mem_singleton] at hx; rw [hx]; trivial
            · rw [List.mem_filterMap] at hx; obtain ⟨d, _, hsome⟩ := hx
              cases hpd : st0.pend d with
              | none => rw [hpd] at hsome; cases hsome
              | some _ => rw [hpd] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                          rw [← hsome]; trivial
          · unfold unifiedStepTimer; simp only [hh, ↓reduceIte]; exact ⟨hedg0, hblue0, hsync0⟩
    | received orig msg brought stamp =>
        have hmsg_ok : MsgSlopeOk msg := hmsg orig msg brought stamp rfl
        unfold unifiedStepHost; dsimp only
        refine hfrom_out (unifiedStepReceived cfg up h₀ st0 now orig msg brought stamp) ?_ ?_ ?_
        · intro x hx; unfold unifiedStepReceived at hx
          cases msg with
          | ping _ => cases hx
          | pong t1 t2 t3 =>
              dsimp only at hx; unfold unifiedReceivePong at hx; dsimp only at hx
              by_cases hh : h₀ = cfg.sender
              · subst hh
                simp only [↓reduceIte] at hx
                cases he : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                  up.knobs.slopePenFrac up.base now _ with
                | none => rw [he] at hx; cases hx
                | some e =>
                    rw [he] at hx; dsimp only at hx
                    by_cases hw : (!(edgeLookup (freshEdges up.base.adaptTime st0.blueRef st0.edges)
                        cfg.sender orig).isSome) = true
                    · rw [ite_eq_left hw] at hx
                      simp only [List.mem_singleton] at hx; rw [hx]
                      have he_sl := driftCompOneWayEst_slope_abs_le he
                      have hedg' := hset_edg st0.edges cfg.sender orig e hedg0 he_sl
                      exact (blindBlueSolve_slope_abs_le_of_card_le_three dep up.base _ now
                        (by norm_num : (0 : ℝ) ≤ 1 / 1000) hedg' hcard orig).trans (by norm_num)
                    · rw [ite_eq_right hw] at hx; cases hx
              · simp [hh] at hx
          | edgeReport peer e => dsimp only at hx; split_ifs at hx <;> cases hx
          | sync info => cases hx
          | audio seq first capRead tgtLat fresh info =>
              dsimp only at hx; split_ifs at hx
              · cases hx
              · have haud_c : ∀ (st' : UnifiedState H R ℝ) (y : H × Msg H R ℝ),
                    y ∈ (unifiedReceiveAudio cfg up.knobs up.base h₀ st' now seq first
                      capRead tgtLat brought).2 → MsgSlopeOk y.2 := by
                  intro st' y hy
                  unfold unifiedReceiveAudio at hy; dsimp only at hy
                  split_ifs at hy <;>
                    first | (simp only [List.mem_singleton] at hy; rw [hy]; trivial) | cases hy
                exact haud_c _ x hx
          | feedback fbEpoch missing stats => dsimp only at hx; split_ifs at hx <;> cases hx
        · intro x hx; unfold unifiedStepReceived at hx
          cases msg with
          | ping _ => cases hx
          | pong _ _ _ => cases hx
          | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> cases hx
          | sync _ => cases hx
          | audio _ _ _ _ _ _ => dsimp only at hx; split_ifs at hx <;> cases hx
          | feedback fbEpoch missing stats =>
              dsimp only at hx; split_ifs at hx
              · have hfb_a : ∀ (st' : UnifiedState H R ℝ), |(st'.blue orig).2| ≤ 2 / 1000 →
                    ∀ y ∈ (unifiedReceiveFeedback cfg up.knobs up.base orig st' now fbEpoch
                      missing stats).2,
                      MsgSlopeOk y.2.1 := by
                  intro st' hbo y hy
                  unfold unifiedReceiveFeedback at hy; dsimp only at hy
                  have hfold_gen : ∀ (step : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) → ℕ →
                        List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                      (∀ acc s, (∀ z ∈ acc.1, MsgSlopeOk z.2.1) →
                        ∀ z ∈ (step acc s).1, MsgSlopeOk z.2.1) →
                      ∀ (qAll : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                        (∀ z ∈ acc.1, MsgSlopeOk z.2.1) →
                        ∀ z ∈ (qAll.foldl step acc).1, MsgSlopeOk z.2.1 := by
                    intro step hstep qAll; induction qAll with
                    | nil => intro acc hacc; exact hacc
                    | cons b bs ihb => intro acc hacc; exact ihb _ (hstep acc b hacc)
                  by_cases hpaced : ((st'.log .audioRetx orig).all fun z =>
                      decide (up.knobs.retxPace ≤ now - z.1)) = true
                  · rw [ite_eq_left hpaced] at hy
                    refine hfold_gen _ (fun acc s hacc z hz => ?_) _ _ (fun _ h => by cases h) y hy
                    by_cases hcond : acc.1.length < up.base.arqBatchCap
                        ∧ (!onRetxCooldown up.base.retxCooldown acc.2 now s) = true
                    · rw [ite_eq_left hcond] at hz
                      cases hfd : st'.cache.find? fun e =>
                          decide (e.1 = s ∧ now - e.2.2.1 ≤ up.base.maxLat) with
                      | none => rw [hfd] at hz; exact hacc z hz
                      | some v =>
                          rw [hfd] at hz; rcases List.mem_append.mp hz with h1 | h2
                          · exact hacc z h1
                          · simp only [List.mem_singleton] at h2; rw [h2]; exact hbo
                    · rw [ite_eq_right hcond] at hz; exact hacc z hz
                  · rw [ite_eq_right hpaced] at hy; cases hy
                exact hfb_a _ (hblue0 orig) x hx
              · cases hx
        · unfold unifiedStepReceived
          have hsync_app : ∀ (st' : UnifiedState H R ℝ) (info : SyncInfo R ℝ),
              StSlopeOk st' → |info.slope| ≤ 2 / 1000 →
              StSlopeOk (unifiedApplySync up.knobs.latGrid st' info) := by
            intro st' info ⟨h1, h2, h3⟩ hinfo
            unfold unifiedApplySync; dsimp only
            split_ifs <;> first
              | exact ⟨h1, h2, h3⟩
              | exact ⟨h1, h2, fun i' hi' => by
                  simp only [Option.some.injEq] at hi'; rw [← hi']; exact hinfo⟩
          cases msg with
          | ping _ => dsimp only; split_ifs <;> exact ⟨hedg0, hblue0, hsync0⟩
          | pong t1 t2 t3 =>
              dsimp only; unfold unifiedReceivePong; dsimp only
              by_cases hh : h₀ = cfg.sender
              · subst hh; simp only [↓reduceIte]
                cases he : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                  up.knobs.slopePenFrac up.base now _ with
                | none => exact ⟨hedg0, hblue0, hsync0⟩
                | some e =>
                    have he_sl := driftCompOneWayEst_slope_abs_le he
                    have hedg' := hset_edg st0.edges cfg.sender orig e hedg0 he_sl
                    refine ⟨hedg', fun h' => ?_, hsync0⟩
                    exact (blindBlueSolve_slope_abs_le_of_card_le_three dep up.base _ now
                      (by norm_num : (0 : ℝ) ≤ 1 / 1000) hedg' hcard h').trans (by norm_num)
              · simp only [hh, ↓reduceIte]
                split_ifs <;> exact ⟨hedg0, hblue0, hsync0⟩
          | edgeReport peer e =>
              have he_sl : |e.slope| ≤ 1 / 1000 := hmsg_ok
              dsimp only; split_ifs
              · have hedg' := hset_edg st0.edges orig peer
                  ⟨e.off, e.slope, min now (e.refTime - ((edgeLookup st0.edges cfg.sender orig).map
                    fun eo => eo.offsetAt now).getD 0), e.minRtt⟩ hedg0 he_sl
                refine ⟨hedg', fun h' => ?_, hsync0⟩
                exact (blindBlueSolve_slope_abs_le_of_card_le_three dep up.base _ now
                  (by norm_num : (0 : ℝ) ≤ 1 / 1000) hedg' hcard h').trans (by norm_num)
              · exact ⟨hedg0, hblue0, hsync0⟩
          | sync info =>
              dsimp only
              by_cases hh : h₀ = cfg.sender
              · simp only [hh, ↓reduceIte]; exact ⟨hedg0, hblue0, hsync0⟩
              · simp only [hh, ↓reduceIte]; exact hsync_app _ info ⟨hedg0, hblue0, hsync0⟩ hmsg_ok
          | audio seq first capRead tgtLat fresh info =>
              dsimp only; split_ifs
              · exact ⟨hedg0, hblue0, hsync0⟩
              · exact hsync_app _ info ⟨hedg0, hblue0, hsync0⟩ hmsg_ok
          | feedback fbEpoch missing stats =>
              dsimp only; split_ifs
              · unfold unifiedReceiveFeedback; dsimp only; exact ⟨hedg0, hblue0, hsync0⟩
              · exact ⟨hedg0, hblue0, hsync0⟩
  have hhandle : ∀ (cs cs0 : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg H R ℝ × CodedSend)),
      cs0.views = cs.views →
      (∀ h', StSlopeOk (runUnifiedHostStep Nat.floor Int.floor cfg up h'
        ((cs.views h').map toHostEvent)).1) →
      (∀ m ∈ cs0.inFlight, MsgSlopeOk m.contents.1) →
      (∀ orig msg br stp, obs = .received orig msg br stp → MsgSlopeOk msg.1) →
      (∀ h', StSlopeOk (runUnifiedHostStep Nat.floor Int.floor cfg up h'
        (((cs0.handle σ w la h₀ t obs).views h').map toHostEvent)).1)
        ∧ (∀ m ∈ (cs0.handle σ w la h₀ t obs).inFlight, MsgSlopeOk m.contents.1) := by
    intro cs cs0 h₀ t obs hv0 ihSt hfl0 hobs
    set now := (w.clock h₀).read t
    set ev : HostEvent H R ℝ := toHostEvent ⟨now, obs⟩
    have hev_msg : ∀ orig msg br stp, ev.obs = .received orig msg br stp → MsgSlopeOk msg := by
      intro orig msg br stp hrec
      dsimp only [ev] at hrec
      cases hobs_eq : obs with
      | received o' m' b' s' =>
          rw [hobs_eq] at hrec; simp only [toHostEvent, toObs, Obs.received.injEq] at hrec
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hrec
          exact hobs _ _ _ _ hobs_eq
      | handed _ _ => rw [hobs_eq] at hrec; simp [toHostEvent, toObs] at hrec
      | asked _ _ _ => rw [hobs_eq] at hrec; simp [toHostEvent, toObs] at hrec
      | timer => rw [hobs_eq] at hrec; simp [toHostEvent, toObs] at hrec
    have hst_res := hstep_ok h₀ _ ev (ihSt h₀) hev_msg
    have hv_eq := handle_views_eq_ctrl σ w la cs0 h₀ t obs
    refine ⟨fun h' => ?_,
      handle_inFlight_prop_ctrl σ w la MsgSlopeOk cs0 h₀ t obs hfl0 fun x hx => ?_⟩
    · rw [congrFun hv_eq h', hv0]
      by_cases hh : h' = h₀
      · subst hh; rw [Function.update_self, List.map_append, List.map_singleton,
          runUnifiedHostStep_append_ctrl]
        exact hst_res.1
      · rw [Function.update_of_ne hh]; exact ihSt h'
    · rw [hv0] at hx
      change x ∈ ((runUnifiedHostStep Nat.floor Int.floor cfg up h₀
        ((cs.views h₀ ++ [Event.mk now obs]).map toHostEvent)).2.toCodedAction up.base.fecK
        cfg.capBlock).sends at hx
      rw [List.map_append, List.map_singleton, runUnifiedHostStep_append_ctrl] at hx
      simp only [HostAction.toCodedAction, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hst_res.2 y.1 y.2.1 y.2.2 hy
  have hall : ∀ k, (∀ h', StSlopeOk (unifiedHostStateAt dep lookahead c u knobs
        w la h' k))
      ∧ (∀ m ∈ (σ.states w la k).inFlight, MsgSlopeOk m.contents.1) := by
    intro k; induction k with
    | zero =>
        refine ⟨fun h' => ⟨fun _ _ _ hm => by
          simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init, CodedSolution.states,
            CodedState.start, State.start] at hm,
          fun _ => by
            simp only [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init,
              CodedSolution.states, CodedState.start, State.start, List.map_nil, List.foldl_nil,
              abs_zero]; norm_num,
          fun _ hi => by
            simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init, CodedSolution.states,
              CodedState.start, State.start] at hi⟩,
          fun m hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm⟩
    | succ k ih =>
        set cs := σ.states w la k
        change (∀ h', StSlopeOk (runUnifiedHostStep Nat.floor Int.floor cfg up h'
            (((cs.step σ w la).views h').map toHostEvent)).1)
          ∧ (∀ m ∈ (cs.step σ w la).inFlight, MsgSlopeOk m.contents.1)
        unfold CodedState.step
        cases he : earliest (cs.toState.key w) cs.toState.due with
        | none => exact ih
        | some ev0 =>
            cases ev0 with
            | handed b =>
                dsimp only
                exact hhandle cs cs w.sender (w.source.handed b) _ rfl ih.1 ih.2
                  (fun _ _ _ _ h => by cases h)
            | asked r' b =>
                dsimp only
                exact hhandle cs cs (w.host r') ((w.speaker r').asked b) _ rfl ih.1 ih.2
                  (fun _ _ _ _ h => by cases h)
            | timer q =>
                dsimp only
                cases htm : cs.timers[q]? with
                | none => exact ih
                | some tm =>
                    exact hhandle cs { cs with timers := cs.timers.eraseIdx q } tm.host tm.time
                      .timer rfl ih.1 ih.2 (fun _ _ _ _ h => by cases h)
            | arrival q =>
                dsimp only
                cases hq : cs.inFlight[q]? with
                | none => exact ih
                | some m =>
                    have hm_in : m ∈ cs.inFlight := List.mem_of_getElem? hq
                    exact hhandle cs { cs with inFlight := cs.inFlight.eraseIdx q } m.destination
                      m.arrival (.received m.origin m.contents (cs.brought m)
                        ((w.clock m.destination).read m.reached))
                      rfl ih.1 (fun m' hm' => ih.2 m' (List.mem_of_mem_eraseIdx hm'))
                      (fun _ _ _ _ heq => by cases heq; exact ih.2 m hm_in)
  exact (hall n).1 h |>.2.2

/-- Whenever `|e.devSlope| ≤ 1 / 1000` and `|info.slope| ≤ 1 / 4`, the clamped playout target
`unifiedAskedTarget` advances by at most `2` capture frames per output sample. -/
theorem unifiedAskedTarget_step_le [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ)
    (r : Fin R) (outs : List ℕ) (rep : ℝ)
    (hsl_spk : ∀ e, st.lastSpkEst r = some e → |e.devSlope| ≤ 1 / 1000)
    (hsl_sync : ∀ info, st.sync = some info → |info.slope| ≤ 1 / 4) (j : ℕ) :
    unifiedAskedTarget dep lookahead c u knobs h st now r outs rep (j + 1)
      - unifiedAskedTarget dep lookahead c u knobs h st now r outs rep j ≤ 2 := by
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  set p := up.base
  have hrate : 0 < dep.rate := dep.rate_pos
  have hclamp_lip : ∀ (a a' b b' cap : ℝ), a' - a ≤ 2 → b' - b ≤ 2 →
      max (a' - cap) (min (a' + cap) b') - max (a - cap) (min (a + cap) b) ≤ 2 := by
    intro a a' b b' cap ha hb
    have h1 : a' - cap ≤ (a - cap) + 2 := by linarith
    have h2 : a' + cap ≤ (a + cap) + 2 := by linarith
    have h3 : b' ≤ b + 2 := by linarith
    have h4 : min (a' + cap) b' ≤ min (a + cap) b + 2 := by
      rw [min_le_iff]; by_cases hm : a + cap ≤ b
      · left; rw [min_eq_left hm]; linarith
      · right; rw [min_eq_right (le_of_not_ge hm)]; linarith
    have h5 : max (a' - cap) (min (a' + cap) b') ≤ max (a - cap) (min (a + cap) b) + 2 :=
      max_le (h1.trans (by linarith [le_max_left (a - cap) (min (a + cap) b)]))
        (h4.trans (by linarith [le_max_right (a - cap) (min (a + cap) b)]))
    linarith
  unfold unifiedAskedTarget unifiedAskedTargetK unifiedClampBlockTarget; dsimp only
  refine hclamp_lip _ _ _ _ _ (by push_cast; linarith) ?_
  cases href : st.capRef with
  | none => simp
  | some refT =>
      rcases refT with ⟨ref, refRead, tgtLat⟩; dsimp only
      set nextSpk := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin
        (devSlowStride Nat.floor up.knobs.slowStrideDur (cfg.outBlockDur r))
        (gateTol physRateBound p.devWin (cfg.outBlockDur r)) (cfg.outBlockDur r)
        (pushBounded (2 * p.devWin)
          (st.outCount r, now,
            devSafeReport up.knobs.cbJitterTol
              (devBiasTol up.knobs.biasTolFloor (cfg.outBlockDur r) (cfg.speakerLead r))
              (cfg.speakerLead r) now rep
            - (((outs.head?.getD 0 : ℕ) : ℝ) - ((st.outCount r * cfg.outBlock r : ℕ) : ℝ))
              / cfg.rate)
          (st.outRing r))
        (st.outSlowRing r)).1.or (st.lastSpkEst r)
      let outRead : ℕ → ℝ := fun idx => match nextSpk with
        | some e => e.readAt cfg.rate (cfg.outBlockDur r) idx
        | none => (idx : ℝ) / cfg.rate
      have hds : ∀ e, nextSpk = some e → |e.devSlope| ≤ 1 / 1000 := fun e he => by
        dsimp only [nextSpk] at he
        cases hsp : (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin
          (devSlowStride Nat.floor up.knobs.slowStrideDur (cfg.outBlockDur r))
          (gateTol physRateBound p.devWin (cfg.outBlockDur r)) (cfg.outBlockDur r) _ _).1 with
        | some e' =>
            rw [hsp] at he; simp only [Option.or, Option.some.injEq] at he
            subst he; exact devFilterWithSlow_slope_abs_le _ _ _ _ _ _ _ _ hsp
        | none =>
            rw [hsp] at he; simp only [Option.or] at he; exact hsl_spk e he
      have hdout : 0 ≤ outRead (j + 1) - outRead j
          ∧ outRead (j + 1) - outRead j ≤ (1001 / 1000 : ℝ) / dep.rate := by
        have haux : ∀ spk : Option (DevEst ℝ), (∀ e, spk = some e → |e.devSlope| ≤ 1 / 1000) →
            let f : ℕ → ℝ := fun idx => match spk with
              | some e => e.readAt cfg.rate (cfg.outBlockDur r) idx
              | none => (idx : ℝ) / cfg.rate
            0 ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ (1001 / 1000 : ℝ) / dep.rate := by
          intro spk hspk
          cases spk with
          | none =>
              change 0 ≤ ((j + 1 : ℕ) : ℝ) / dep.rate - (j : ℝ) / dep.rate
                ∧ ((j + 1 : ℕ) : ℝ) / dep.rate - (j : ℝ) / dep.rate ≤ (1001 / 1000 : ℝ) / dep.rate
              have hdiff : ((j + 1 : ℕ) : ℝ) / dep.rate - (j : ℝ) / dep.rate = 1 / dep.rate := by
                push_cast; ring
              rw [hdiff]; exact ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) hrate.le⟩
          | some e =>
              have hsl := abs_le.mp (hspk e rfl)
              have hdiff : e.readAt cfg.rate (cfg.outBlockDur r) (j + 1)
                  - e.readAt cfg.rate (cfg.outBlockDur r) j
                  = (1 + e.devSlope) / dep.rate := by
                unfold DevEst.readAt
                have : cfg.rate = dep.rate := rfl
                rw [this]; push_cast; ring
              change 0 ≤ e.readAt cfg.rate (cfg.outBlockDur r) (j + 1)
                  - e.readAt cfg.rate (cfg.outBlockDur r) j
                ∧ e.readAt cfg.rate (cfg.outBlockDur r) (j + 1)
                  - e.readAt cfg.rate (cfg.outBlockDur r) j ≤ (1001 / 1000 : ℝ) / dep.rate
              rw [hdiff]
              exact ⟨div_nonneg (by linarith) hrate.le,
                div_le_div_of_nonneg_right (by linarith) hrate.le⟩
        exact haux nextSpk hds
      have hoff_diff : (outRead (j + 1) - unifiedOffsetFromSender cfg h st (outRead (j + 1)))
          - (outRead j - unifiedOffsetFromSender cfg h st (outRead j))
          ≤ (4 / 3 : ℝ) * (outRead (j + 1) - outRead j) := by
        unfold unifiedOffsetFromSender
        split_ifs with hh
        · linarith [hdout.1]
        · cases hsy : st.sync with
          | none => linarith [hdout.1]
          | some info =>
              have hsl := abs_le.mp (hsl_sync info hsy)
              have hden_pos : 0 < 1 + info.slope := by linarith
              dsimp only
              simp only [hden_pos.ne', ↓reduceIte]
              have halg : (outRead (j + 1) - (info.off + info.slope * (outRead (j + 1) - info.off
                    - info.refTime) / (1 + info.slope)))
                  - (outRead j - (info.off + info.slope * (outRead j - info.off
                    - info.refTime) / (1 + info.slope)))
                  = (outRead (j + 1) - outRead j) / (1 + info.slope) := by
                field_simp [hden_pos.ne']; ring
              rw [halg, div_le_iff₀ hden_pos]
              nlinarith [hdout.1]
      have h1 : ((outRead (j + 1) - unifiedOffsetFromSender cfg h st (outRead (j + 1)))
            - (outRead j - unifiedOffsetFromSender cfg h st (outRead j))) * dep.rate
          ≤ (4 / 3 : ℝ) * (1001 / 1000 : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_right hoff_diff hrate.le
        have hm2 := mul_le_mul_of_nonneg_left hdout.2 (by norm_num : (0 : ℝ) ≤ 4 / 3)
        have hm3 := mul_le_mul_of_nonneg_right hm2 hrate.le
        have hc : (4 / 3 : ℝ) * ((1001 / 1000 : ℝ) / dep.rate) * dep.rate
            = (4 / 3 : ℝ) * (1001 / 1000 : ℝ) := by field_simp [hrate.ne']
        linarith
      have hgoal : ((ref : ℝ) + (outRead (j + 1)
            - unifiedOffsetFromSender cfg h st (outRead (j + 1))
            - refRead - max 0 (min (unifiedBaseTarget p tgtLat + st.excess r) p.maxLat)) * cfg.rate)
        - ((ref : ℝ) + (outRead j - unifiedOffsetFromSender cfg h st (outRead j)
            - refRead - max 0 (min (unifiedBaseTarget p tgtLat + st.excess r) p.maxLat)) * cfg.rate)
        ≤ 2 := by
          have hcr : cfg.rate = dep.rate := rfl; rw [hcr]; linarith
      dsimp only [outRead, cfg, up, p] at hgoal
      convert hgoal <;> (cases nextSpk <;> rfl)

private theorem candPlayable_false_gap_of_blockAligned {B : ℕ} (hB : 0 < B)
    (lookahead : ℕ+) {held : List (ℕ × ℕ)} (hal : BlockAlignedHeld B held)
    {x y x' : ℝ} (hxy : x < y) (hyx' : y ≤ x')
    (hx : candPlayable Nat.floor lookahead held x = true)
    (hy : candPlayable Nat.floor lookahead held y = false)
    (hx' : candPlayable Nat.floor lookahead held x' = true) :
    (B : ℝ) < x' - x := by
  have hx_iff := (candPlayable_eq_true_iff lookahead held x).mp hx
  have hx'_iff := (candPlayable_eq_true_iff lookahead held x').mp hx'
  have hy0 : 0 ≤ y := le_trans hx_iff.1 hxy.le
  have hy_not : ¬ ∀ j : ℕ, |(j : ℝ) - y| < (lookahead : ℕ) → InHeld held j := fun hall => by
    have := (candPlayable_eq_true_iff lookahead held y).mpr ⟨hy0, hall⟩
    rw [this] at hy; cases hy
  push Not at hy_not
  obtain ⟨m, hm_dist, hm_not⟩ := hy_not
  set s := m / B
  have hblk_not : ∀ j : ℕ, s * B ≤ j → j < (s + 1) * B → ¬ InHeld held j :=
    fun j hj1 hj2 hj_in => by
    obtain ⟨iv, hiv, h1, h2⟩ := hj_in
    obtain ⟨h12, ⟨a, ha⟩, ⟨b1, hb1⟩⟩ := hal.1 iv hiv
    have ha_le : a ≤ s := by
      have : a * B < (s + 1) * B := by rw [← Nat.mul_comm B a, ← ha]; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
    have hs_lt_b1 : s < b1 := by
      have : s * B < b1 * B := by rw [← Nat.mul_comm B b1, ← hb1]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hm1 : iv.1 ≤ m := by
      rw [ha, Nat.mul_comm B a]
      exact le_trans (Nat.mul_le_mul_right B ha_le) (Nat.div_mul_le_self m B)
    have hm2 : m ≤ iv.2 := by
      have hdiv_lt : m < (s + 1) * B := by
        have := Nat.lt_div_mul_add hB (a := m); dsimp only [s]; rw [Nat.succ_mul]; omega
      have : (s + 1) * B ≤ iv.2 + 1 := by
        rw [hb1, Nat.mul_comm B b1]; exact Nat.mul_le_mul_right B hs_lt_b1
      omega
    exact hm_not ⟨iv, hiv, hm1, hm2⟩
  have hla : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by exact_mod_cast lookahead.pos
  have hx_lt_sB : x < (s * B : ℕ) := by
    by_contra hge; push Not at hge
    by_cases hlt : x < ((s + 1) * B : ℕ)
    · have hfl_ge : s * B ≤ Nat.floor x := Nat.le_floor hge
      have hfl_lt : Nat.floor x < (s + 1) * B := by
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le hx_iff.1) hlt
      have hdist : |((Nat.floor x : ℕ) : ℝ) - x| < (lookahead : ℕ) := by
        rw [abs_lt]; constructor <;> linarith [Nat.floor_le hx_iff.1, Nat.lt_floor_add_one x]
      exact hblk_not (Nat.floor x) hfl_ge hfl_lt (hx_iff.2 _ hdist)
    · push Not at hlt
      have hm_lt : (m : ℝ) < ((s + 1) * B : ℕ) := by
        exact_mod_cast (show m < (s + 1) * B by
          have := Nat.lt_div_mul_add hB (a := m); dsimp only [s]; rw [Nat.succ_mul]; omega)
      have hdist_y := abs_lt.mp hm_dist
      have hdist_x : |(m : ℝ) - x| < (lookahead : ℕ) := by
        rw [abs_lt]; constructor <;> linarith
      exact hm_not (hx_iff.2 m hdist_x)
  have hs1B_le_x' : (((s + 1) * B : ℕ) : ℝ) ≤ x' := by
    by_contra hlt; push Not at hlt
    by_cases hge : ((s * B : ℕ) : ℝ) ≤ x'
    · have hfl_ge : s * B ≤ Nat.floor x' := Nat.le_floor hge
      have hfl_lt : Nat.floor x' < (s + 1) * B := by
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le hx'_iff.1) hlt
      have hdist : |((Nat.floor x' : ℕ) : ℝ) - x'| < (lookahead : ℕ) := by
        rw [abs_lt]; constructor <;> linarith [Nat.floor_le hx'_iff.1, Nat.lt_floor_add_one x']
      exact hblk_not (Nat.floor x') hfl_ge hfl_lt (hx'_iff.2 _ hdist)
    · push Not at hge
      have hdist_y := abs_lt.mp hm_dist
      have hsB_le_m : ((s * B : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m B
      have hdist_sB : |((s * B : ℕ) : ℝ) - x'| < (lookahead : ℕ) := by
        rw [abs_lt]; constructor <;> linarith
      exact hblk_not (s * B) le_rfl (by rw [Nat.succ_mul]; omega) (hx'_iff.2 (s * B) hdist_sB)
  have hcast : (((s + 1) * B : ℕ) : ℝ) - ((s * B : ℕ) : ℝ) = (B : ℝ) := by push_cast; ring
  linarith

private theorem playStep_withinStep_ctrl (gE g : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (y : ℝ)
    (s : ℝ × ℝ) : |(Optimal.V2.playStep gE g u y s).1 - s.1 - 1| ≤ u := by
  unfold Optimal.V2.playStep Optimal.V2.clampPace
  rw [show s.1 + 1 + max (-u) (min u (s.2 + (gE * (y - s.1) - g * s.2))) - s.1 - 1
    = max (-u) (min u (s.2 + (gE * (y - s.1) - g * s.2))) by ring, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem ageBounded_between (rate : ℝ) (B_c la : ℕ) (maxLat ageSlack : ℝ)
    (capRef : Option (ℕ × ℝ × ℝ)) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : unifiedAgeBounded rate B_c la maxLat ageSlack capRef x = true)
    (hz : unifiedAgeBounded rate B_c la maxLat ageSlack capRef z = true) :
    unifiedAgeBounded rate B_c la maxLat ageSlack capRef y = true := by
  unfold unifiedAgeBounded at hx hz ⊢
  cases capRef with
  | none => cases hx
  | some t =>
      rcases t with ⟨ref, refRead, tgtLat⟩
      simp only [decide_eq_true_eq] at hx hz ⊢
      exact ⟨by linarith, by linarith⟩

private theorem playBlock_preState_step (p : ProtocolParams ℝ) (guard : ℝ → Bool)
    (target : ℕ → ℝ) (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) {s k : ℕ} (hsk : s ≤ k) :
    playBlockPreState p guard target last lqr s (k + 1)
      = playSample p guard (target k) k (playBlockPreState p guard target last lqr s k) := by
  unfold playBlockPreState
  rw [show k + 1 - s = (k - s) + 1 by omega, List.range'_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, one_mul, show s + (k - s) = k by omega]

private theorem playBlock_preState_last_lt (p : ProtocolParams ℝ) (guard : ℝ → Bool)
    (target : ℕ → ℝ) (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (s : ℕ)
    (hlast_lt : ∀ k' x, last = some (k', x) → k' < s) :
    ∀ k, s ≤ k → ∀ k' x, (playBlockPreState p guard target last lqr s k).1 = some (k', x) →
      k' < k := by
  intro k hsk
  induction k, hsk using Nat.le_induction with
  | base =>
      intro k' x h1; unfold playBlockPreState at h1
      simp only [Nat.sub_self, List.range'_zero, List.foldl_nil] at h1
      exact hlast_lt k' x h1
  | succ m hm ih =>
      intro k' x h1
      rw [playBlock_preState_step p guard target last lqr hm, playSample_eq_ite] at h1
      split_ifs at h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1; omega
      · exact Nat.lt_succ_of_lt (ih k' x h1)

/-- **Pure deterministic interior discontinuity bound for `playBlock`:**
over any contiguous block `[first, first + B_out)` with a `BlockAlignedHeld B_c` cache,
speed bound `0 ≤ u < 1`, target step bound `target (j + 1) - target j ≤ L_tgt`, and
`max (1 + u) L_tgt * B_out ≤ q * B_c`, at most `q + 1` interior indices
`k ∈ [first, first + B_out - 1)` can play `some x` while `k + 1` mutes (`none`). -/
theorem playBlock_interior_disc_card_le (p : ProtocolParams ℝ) (hu0 : 0 ≤ p.speedBound)
    (hu1 : p.speedBound < 1) {B_c B_out q : ℕ} (hBc : 0 < B_c)
    {held : List (ℕ × ℕ)} (hal : BlockAlignedHeld B_c held)
    (flag : Bool) (rate maxLat ageSlack : ℝ) (capRef : Option (ℕ × ℝ × ℝ))
    (target : ℕ → ℝ) {L_tgt : ℝ}
    (htgt : ∀ j, target (j + 1) - target j ≤ L_tgt)
    (hM_le : max (1 + p.speedBound) L_tgt * (B_out : ℝ) ≤ (q : ℝ) * (B_c : ℝ))
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (first : ℕ)
    (hlast_lt : ∀ k' x, last = some (k', x) → k' < first) :
    let guard : ℝ → Bool := fun x =>
      flag && candPlayable Nat.floor p.lookahead held x
        && unifiedAgeBounded rate B_c p.lookahead maxLat ageSlack capRef x
    let pl := fun k => playAt (playBlock p guard target last lqr (List.range' first B_out)).2.2 k
    ((Finset.Ico first (first + B_out - 1)).filter fun k =>
      (pl k).isSome ∧ pl (k + 1) = none).card ≤ q + 1 := by
  intro guard pl
  set M : ℝ := max (1 + p.speedBound) L_tgt
  have hM_u : 1 + p.speedBound ≤ M := le_max_left _ _
  have hM_t : L_tgt ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := by linarith
  set pre := fun k => playBlockPreState p guard target last lqr first k
  set cand := fun k => playSampleCand p (target k) k (pre k)
  have hpl_eq : ∀ k, first ≤ k → k < first + B_out →
      pl k = if guard (cand k).1 then some (cand k).1 else none := fun k h1 h2 =>
    playBlock_playAt_eq_of_guard p guard target last lqr h1 h2
  have hpre_of_some : ∀ k x, first ≤ k → k < first + B_out → pl k = some x →
      (pre (k + 1)).1 = some (k, x) ∧ guard x = true ∧ (cand k).1 = x := fun k x h1 h2 hpl => by
    rw [hpl_eq k h1 h2] at hpl
    split_ifs at hpl with hg
    simp only [Option.some.injEq] at hpl; subst hpl
    refine ⟨?_, hg, rfl⟩
    have hst : pre (k + 1) = playSample p guard (target k) k (pre k) :=
      playBlock_preState_step p guard target last lqr h1
    rw [hst, playSample_eq_ite]
    change (if guard (cand k).1 = true then
      (some (k, (cand k).1), cand k, (pre k).2.2 ++ [(k, (cand k).1)]) else pre k).1 = _
    rw [ite_eq_left hg]
  have hpre_mono : ∀ k x, first ≤ k → k < first + B_out → pl k = some x →
      ∀ j, k + 1 ≤ j → j ≤ first + B_out →
        ∃ k' x', (pre j).1 = some (k', x') ∧ k ≤ k' ∧ k' < j ∧ x ≤ x'
          ∧ (pl (k + 1) = none → k < k' → x + 1 + p.speedBound ≤ x') := by
    intro k x hk1 hk2 hpl j hj1 hj2
    induction j, hj1 using Nat.le_induction with
    | base =>
        exact ⟨k, x, (hpre_of_some k x hk1 hk2 hpl).1, le_rfl, Nat.lt_succ_self k, le_rfl,
          fun _ hlt => absurd hlt (lt_irrefl k)⟩
    | succ m hm ih =>
        obtain ⟨k', x', hpm, hkk', hk'm, hxx', hgap⟩ := ih (Nat.le_of_succ_le hj2)
        have hstep : pre (m + 1) = playSample p guard (target m) m (pre m) :=
          playBlock_preState_step p guard target last lqr (show first ≤ m by omega)
        by_cases hgm : guard (cand m).1 = true
        · refine ⟨m, (cand m).1, ?_, by omega, Nat.lt_succ_self m, ?_, ?_⟩
          · rw [hstep, playSample_eq_ite]
            change (if guard (cand m).1 = true then
              (some (m, (cand m).1), cand m, (pre m).2.2 ++ [(m, (cand m).1)]) else pre m).1 = _
            rw [ite_eq_left hgm]
          · have hcand_m : (cand m).1 = (playSampleCand p (target m) m (pre m)).1 := rfl
            unfold playSampleCand at hcand_m; rw [hpm] at hcand_m; dsimp only at hcand_m
            by_cases hcm : m = k' + 1
            · rw [ite_eq_left hcm] at hcand_m
              have hst := playStep_withinStep_ctrl p.gainE p.gain hu0 (target m) (x', (pre m).2.1.2)
              have hlo := (abs_le.mp hst).1
              rw [hcand_m]; linarith
            · rw [ite_eq_right hcm] at hcand_m
              rw [hcand_m]; exact le_trans hxx' (le_trans (by linarith) (le_max_left _ _))
          · intro hnone _
            have hcand_m : (cand m).1 = (playSampleCand p (target m) m (pre m)).1 := rfl
            unfold playSampleCand at hcand_m; rw [hpm] at hcand_m; dsimp only at hcand_m
            by_cases hkeq : k' = k
            · subst hkeq
              have hne : m ≠ k' + 1 := by
                intro hmeq; subst hmeq
                have hplm := hpl_eq (k' + 1) (by omega) (by omega)
                rw [hnone, ite_eq_left hgm] at hplm; cases hplm
              rw [ite_eq_right hne] at hcand_m; rw [hcand_m]
              exact le_trans (by linarith) (le_max_left _ _)
            · have hlt : k < k' := lt_of_le_of_ne hkk' (Ne.symm hkeq)
              have hgx := hgap hnone hlt
              by_cases hcm : m = k' + 1
              · rw [ite_eq_left hcm] at hcand_m
                have hst := playStep_withinStep_ctrl p.gainE p.gain hu0 (target m)
                  (x', (pre m).2.1.2)
                have hlo := (abs_le.mp hst).1; rw [hcand_m]; linarith
              · rw [ite_eq_right hcm] at hcand_m
                rw [hcand_m]; exact le_trans hgx (le_trans (by linarith) (le_max_left _ _))
        · refine ⟨k', x', ?_, hkk', Nat.lt_succ_of_lt hk'm, hxx', hgap⟩
          rw [hstep, playSample_eq_ite]
          change (if guard (cand m).1 = true then
            (some (m, (cand m).1), cand m, (pre m).2.2 ++ [(m, (cand m).1)]) else pre m).1 = _
          rw [ite_eq_right hgm]; exact hpm
  have hresume_upper : ∀ r z, first < r → r < first + B_out → pl (r - 1) = none →
      pl r = some z → target r ≤ z ∧ ∀ j, r ≤ j → j ≤ first + B_out →
        ∀ k' x', (pre j).1 = some (k', x') → r ≤ k' → x' ≤ z + M * ((k' - r : ℕ) : ℝ) := by
    intro r z hr1 hr2 hprev hzr
    have hpre_r : ∀ k' x', (pre r).1 = some (k', x') → r ≠ k' + 1 := by
      intro k' x' hpr heq
      have hk' : k' = r - 1 := by omega
      subst hk'
      have hstep := playBlock_preState_step p guard target last lqr (show first ≤ r - 1 by omega)
      rw [show r - 1 + 1 = r by omega] at hstep
      have hpl_prev := hpl_eq (r - 1) (by omega) (by omega)
      rw [hprev] at hpl_prev
      have hgf : guard (cand (r - 1)).1 = false := by
        cases hgc : guard (cand (r - 1)).1 with
        | false => rfl
        | true => rw [ite_eq_left hgc] at hpl_prev; cases hpl_prev
      have heq_pre : pre r = pre (r - 1) := by
        change playBlockPreState p guard target last lqr first r = _
        rw [hstep, playSample_eq_ite]
        change (if guard (cand (r - 1)).1 = true then _ else pre (r - 1)) = _
        rw [hgf]; rfl
      rw [heq_pre] at hpr
      have hlt := playBlock_preState_last_lt p guard target last lqr first hlast_lt (r - 1)
        (by omega) (r - 1) x' hpr
      omega
    have htgt_le_z : target r ≤ z := by
      have hcz := (hpre_of_some r z (by omega) hr2 hzr).2.2
      dsimp only [cand] at hcz; unfold playSampleCand at hcz
      cases hpr : (pre r).1 with
      | none => rw [hpr] at hcz; dsimp only at hcz; rw [← hcz]; exact le_max_right _ _
      | some pr =>
          rcases pr with ⟨k', x'⟩
          rw [hpr] at hcz; dsimp only at hcz
          rw [ite_eq_right (hpre_r k' x' hpr)] at hcz
          rw [← hcz]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨htgt_le_z, fun j hj1 hj2 => ?_⟩
    induction j, hj1 using Nat.le_induction with
    | base =>
        intro k' x' hpr hge
        have hlt := playBlock_preState_last_lt p guard target last lqr first hlast_lt r
          (by omega) k' x' hpr
        omega
    | succ m hm ih =>
        intro k' x' hpm1 hrk'
        have hstep := playBlock_preState_step p guard target last lqr (show first ≤ m by omega)
        change (playBlockPreState p guard target last lqr first (m + 1)).1 = some (k', x') at hpm1
        rw [hstep, playSample_eq_ite] at hpm1
        split_ifs at hpm1 with hgm
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpm1
          rcases hpm1 with ⟨rfl, rfl⟩
          rcases eq_or_lt_of_le hm with rfl | hrm
          · have hcz := (hpre_of_some r z (by omega) hr2 hzr).2.2
            change (cand r).1 ≤ z + M * ((r - r : ℕ) : ℝ)
            rw [hcz, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
          · obtain ⟨k0, x0, hpm0, hrk0, hk0m, _, _⟩ := hpre_mono r z (by omega) hr2 hzr m
              (by omega) (Nat.le_of_succ_le hj2)
            have hx0_le := ih (Nat.le_of_succ_le hj2) k0 x0 hpm0 hrk0
            have htg_m : target m ≤ target r + L_tgt * ((m - r : ℕ) : ℝ) := by
              have hlin : ∀ n, target (r + n) ≤ target r + L_tgt * (n : ℝ) := by
                intro n; induction n with
                | zero => simp
                | succ d ihd =>
                    have h1 := htgt (r + d); rw [Nat.add_succ] at h1 ⊢
                    push_cast; linarith
              have := hlin (m - r); rwa [Nat.add_sub_cancel' (by omega)] at this
            change (playSampleCand p (target m) m (pre m)).1 ≤ z + M * ((m - r : ℕ) : ℝ)
            unfold playSampleCand; rw [hpm0]; dsimp only
            have hcast1 : ((k0 - r : ℕ) : ℝ) + 1 ≤ ((m - r : ℕ) : ℝ) := by
              exact_mod_cast (show k0 - r + 1 ≤ m - r by omega)
            by_cases hmk0 : m = k0 + 1
            · rw [ite_eq_left hmk0]
              have hst := playStep_withinStep_ctrl p.gainE p.gain hu0 (target m) (x0, (pre m).2.1.2)
              have hhi := (abs_le.mp hst).2; nlinarith
            · rw [ite_eq_right hmk0]
              refine max_le (by nlinarith) (max_le ?_ ?_)
              · have hz0 : 0 ≤ z := by
                  have hgz := (hpre_of_some r z (by omega) hr2 hzr).2.1
                  have hcp : candPlayable Nat.floor p.lookahead held z = true := by
                    dsimp only [guard] at hgz; simp only [Bool.and_eq_true] at hgz; exact hgz.1.2
                  exact ((candPlayable_eq_true_iff p.lookahead held z).mp hcp).1
                have : 0 ≤ M * ((m - r : ℕ) : ℝ) := mul_nonneg hM_nn (Nat.cast_nonneg _)
                linarith
              · have : L_tgt * ((m - r : ℕ) : ℝ) ≤ M * ((m - r : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hM_t (Nat.cast_nonneg _)
                linarith
        · exact ih (Nat.le_of_succ_le hj2) k' x' hpm1 hrk'
  set S := (Finset.Ico first (first + B_out - 1)).filter fun k =>
    (pl k).isSome ∧ pl (k + 1) = none
  by_contra hgt
  push Not at hgt
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hle_card : q + 2 ≤ S.card := hgt
  let idx : Fin (q + 2) → ℕ := fun i => (e ⟨i.val, by omega⟩).val
  have hidx_mem : ∀ i : Fin (q + 2), idx i ∈ S := fun i => (e ⟨i.val, by omega⟩).property
  have hidx_strict : ∀ i j : Fin (q + 2), i < j → idx i < idx j := fun i j hij =>
    e.strictMono (show (⟨i.val, by omega⟩ : Fin S.card) < ⟨j.val, by omega⟩ from hij)
  have hidx_spec : ∀ i : Fin (q + 2), first ≤ idx i ∧ idx i + 1 < first + B_out
      ∧ (pl (idx i)).isSome ∧ pl (idx i + 1) = none := fun i => by
    have hm := Finset.mem_filter.mp (hidx_mem i)
    have hico := Finset.mem_Ico.mp hm.1
    exact ⟨hico.1, by omega, hm.2.1, hm.2.2⟩
  have hxi : ∀ i : Fin (q + 2), ∃ x, pl (idx i) = some x := fun i =>
    Option.isSome_iff_exists.mp (hidx_spec i).2.2.1
  choose x hx using hxi
  have h01 : idx ⟨0, by omega⟩ + 1 < idx ⟨1, by omega⟩ := by
    have hlt := hidx_strict ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hne : idx ⟨1, by omega⟩ ≠ idx ⟨0, by omega⟩ + 1 := fun heq => by
      have h1 := hx ⟨1, by omega⟩; rw [heq, (hidx_spec ⟨0, by omega⟩).2.2.2] at h1; cases h1
    omega
  have hex_r1 : ∃ r, idx ⟨0, by omega⟩ + 1 < r ∧ (pl r).isSome :=
    ⟨idx ⟨1, by omega⟩, h01, (hidx_spec ⟨1, by omega⟩).2.2.1⟩
  classical
  set r1 := Nat.find hex_r1
  have hr1_spec : idx ⟨0, by omega⟩ + 1 < r1 ∧ (pl r1).isSome = true := Nat.find_spec hex_r1
  have hr1_le : r1 ≤ idx ⟨1, by omega⟩ :=
    Nat.find_min' hex_r1 ⟨h01, (hidx_spec ⟨1, by omega⟩).2.2.1⟩
  have hr1_prev : pl (r1 - 1) = none := by
    by_cases heq : r1 - 1 = idx ⟨0, by omega⟩ + 1
    · rw [heq]; exact (hidx_spec ⟨0, by omega⟩).2.2.2
    · have hnot := Nat.find_min hex_r1 (show r1 - 1 < r1 by omega)
      push Not at hnot
      have hns := hnot (by omega)
      cases h : pl (r1 - 1) with
      | none => rfl
      | some _ => simp [h] at hns
  obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp hr1_spec.2
  have hfirst_lt_r1 : first < r1 := by
    have := (hidx_spec ⟨0, by omega⟩).1; omega
  have hr1_lt_end : r1 < first + B_out := by
    have := (hidx_spec ⟨1, by omega⟩).2.1; omega
  have hres1 := hresume_upper r1 z1 hfirst_lt_r1 hr1_lt_end hr1_prev hz1
  have hz1_le_x1 : z1 ≤ x ⟨1, by omega⟩ := by
    rcases eq_or_lt_of_le hr1_le with heq | hlt
    · have h1 := hx ⟨1, by omega⟩; rw [← heq, hz1] at h1; cases h1; exact le_rfl
    · obtain ⟨k', x', hpm, _, _, hzx', _⟩ := hpre_mono r1 z1 (by omega) hr1_lt_end hz1
        (idx ⟨1, by omega⟩ + 1) (by omega) (by linarith [(hidx_spec ⟨1, by omega⟩).2.1])
      have h1 := (hpre_of_some (idx ⟨1, by omega⟩) (x ⟨1, by omega⟩)
        (hidx_spec ⟨1, by omega⟩).1 (by linarith [(hidx_spec ⟨1, by omega⟩).2.1])
        (hx ⟨1, by omega⟩)).1
      rw [h1] at hpm; simp only [Option.some.injEq, Prod.mk.injEq] at hpm
      rw [hpm.2]; exact hzx'
  have hxq1_le : x ⟨q + 1, by omega⟩ < z1 + M * (B_out : ℝ) := by
    have hsp := hidx_spec ⟨q + 1, by omega⟩
    have h1 := (hpre_of_some (idx ⟨q + 1, by omega⟩) (x ⟨q + 1, by omega⟩) hsp.1
      (by omega) (hx ⟨q + 1, by omega⟩)).1
    have h1q : idx ⟨1, by omega⟩ ≤ idx ⟨q + 1, by omega⟩ := by
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · exact le_rfl
      · exact (hidx_strict ⟨1, by omega⟩ ⟨q + 1, by omega⟩ (by show 1 < q + 1; omega)).le
    have hle := hres1.2 (idx ⟨q + 1, by omega⟩ + 1) (by omega) (by omega)
      (idx ⟨q + 1, by omega⟩) (x ⟨q + 1, by omega⟩) h1 (by omega)
    have hlen_lt : ((idx ⟨q + 1, by omega⟩ - r1 : ℕ) : ℝ) < (B_out : ℝ) := by
      have hsp1 := hsp.2.1
      exact_mod_cast (show idx ⟨q + 1, by omega⟩ - r1 < B_out by omega)
    have hM_pos : 0 < M := by linarith
    have hm := mul_lt_mul_of_pos_left hlen_lt hM_pos
    linarith
  have hgap_step : ∀ (i : ℕ) (hi : i + 1 < q + 2),
      (B_c : ℝ) < x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ := by
    intro i hi
    set a := idx ⟨i, by omega⟩
    set b := idx ⟨i + 1, hi⟩
    have ha_sp := hidx_spec ⟨i, by omega⟩
    have hb_sp := hidx_spec ⟨i + 1, hi⟩
    have hab : a + 1 < b := by
      have hlt := hidx_strict ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by show i < i + 1; omega)
      have hne : b ≠ a + 1 := fun heq => by
        have h1 := hx ⟨i + 1, hi⟩; change pl b = some _ at h1
        rw [heq, ha_sp.2.2.2] at h1; cases h1
      omega
    have hga := (hpre_of_some a (x ⟨i, by omega⟩) ha_sp.1 (by omega) (hx ⟨i, by omega⟩)).2.1
    have hgb := (hpre_of_some b (x ⟨i + 1, hi⟩) hb_sp.1 (by omega) (hx ⟨i + 1, hi⟩)).2.1
    have hpa1 := (hpre_of_some a (x ⟨i, by omega⟩) ha_sp.1 (by omega) (hx ⟨i, by omega⟩)).1
    set y := (cand (a + 1)).1
    have hy_bounds : x ⟨i, by omega⟩ < y ∧ y ≤ x ⟨i, by omega⟩ + 1 + p.speedBound := by
      have hc : y = (playSampleCand p (target (a + 1)) (a + 1) (pre (a + 1))).1 := rfl
      unfold playSampleCand at hc; rw [hpa1] at hc; simp only [↓reduceIte] at hc
      have hst := playStep_withinStep_ctrl p.gainE p.gain hu0 (target (a + 1))
        (x ⟨i, by omega⟩, (pre (a + 1)).2.1.2)
      have h := abs_le.mp hst; rw [hc]; exact ⟨by linarith, by linarith⟩
    have hgy_f : guard y = false := by
      have h1 := hpl_eq (a + 1) (by omega) ha_sp.2.1
      rw [ha_sp.2.2.2] at h1
      cases hgc : guard y with
      | false => rfl
      | true => rw [ite_eq_left hgc] at h1; cases h1
    have hxa_xb : x ⟨i, by omega⟩ + 1 + p.speedBound ≤ x ⟨i + 1, hi⟩ := by
      obtain ⟨k', x', hpm, _, _, _, hgap⟩ := hpre_mono a (x ⟨i, by omega⟩) ha_sp.1 (by omega)
        (hx ⟨i, by omega⟩) (b + 1) (by omega) (by omega)
      have hb1 := (hpre_of_some b (x ⟨i + 1, hi⟩) hb_sp.1 (by omega) (hx ⟨i + 1, hi⟩)).1
      rw [hb1] at hpm; simp only [Option.some.injEq, Prod.mk.injEq] at hpm
      rw [hpm.2]; exact hgap ha_sp.2.2.2 (by omega)
    have hy_le_xb : y ≤ x ⟨i + 1, hi⟩ := le_trans hy_bounds.2 hxa_xb
    dsimp only [guard] at hga hgb hgy_f
    simp only [Bool.and_eq_true] at hga hgb
    have hage_a : unifiedAgeBounded rate B_c p.lookahead maxLat ageSlack capRef
        (x ⟨i, by omega⟩) = true := hga.2
    have hage_b : unifiedAgeBounded rate B_c p.lookahead maxLat ageSlack capRef
        (x ⟨i + 1, hi⟩) = true := hgb.2
    have hage_y : unifiedAgeBounded rate B_c p.lookahead maxLat ageSlack capRef y = true :=
      ageBounded_between rate B_c p.lookahead maxLat ageSlack capRef hy_bounds.1.le hy_le_xb
        hage_a hage_b
    have hcp_y : candPlayable Nat.floor p.lookahead held y = false := by
      rw [hga.1.1, hage_y] at hgy_f; simpa using hgy_f
    exact candPlayable_false_gap_of_blockAligned hBc p.lookahead hal hy_bounds.1 hy_le_xb
      hga.1.2 hcp_y hgb.1.2
  have htel : ∀ k (hk : k ≤ q), (k : ℝ) * (B_c : ℝ)
      ≤ x ⟨k + 1, by omega⟩ - x ⟨1, by omega⟩ := by
    intro k hk; induction k with
    | zero => simp
    | succ d ihd =>
        have h1 := ihd (by omega)
        have h2 := hgap_step (d + 1) (by omega)
        push_cast; linarith
  have hlo : (q : ℝ) * (B_c : ℝ) ≤ x ⟨q + 1, by omega⟩ - x ⟨1, by omega⟩ := htel q le_rfl
  linarith

/-- **Unconditional 4-per-block discontinuity bound for `unifiedSolution`:**
for any deployment with `Fintype.card H ≤ 3`, `0 ≤ u < 1`, `0 < adaptTime`, and
`dep.devBlockSize (some (dep.device r)) ≤ dep.devBlockSize none`, every playback block `b` of
speaker `r` has at most `4` discontinuities (`discontinuityAt (plays r) k = 1`) on EVERY outcome
`p : UnifiedSpace H R`. -/
theorem unifiedSolution_block_discontinuityAt_le [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (hcard : Fintype.card H ≤ 3)
    (p : UnifiedSpace H R) (r : Fin R)
    (hBout_le : dep.devBlockSize (some (dep.device r)) ≤ dep.devBlockSize none) (b : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
    let Bs := dep.devBlockSize (some (dep.device r))
    (∑ k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs), discontinuityAt (plays r) k) ≤ 4 := by
  intro w plays Bs
  set σ := unifiedSolution dep lookahead c u knobs
  set up := paramsOfDeployment dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set Bc := dep.devBlockSize none
  have hBs_pos : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hBc_pos : 0 < Bc := dep.devBlockSize_pos none
  obtain ⟨n, hb_eq, he_eq⟩ :=
    unifiedSolution_exists_asked_step dep lookahead c u hk p r b
  set st := unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) n
  set now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  set blk := (w.speaker r).block b
  set guard := unifiedAskedGuard dep lookahead c u knobs (w.host r) st now
  set tg := unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r blk
    ((w.speaker r).reported b)
  set pl := fun k => playAt (playBlock up.base guard tg (st.lastPlayed r) (st.lqr r)
    (List.range' (b * Bs) Bs)).2.2 k
  have hblk_eq : blk = List.range' (b * Bs) Bs := by
    change List.range' ((w.speaker r).first b) ((w.speaker r).first (b + 1) - (w.speaker r).first b)
      = List.range' (b * Bs) Bs
    have hf1 : (w.speaker r).first b = b * Bs := rfl
    have hf2 : (w.speaker r).first (b + 1) = (b + 1) * Bs := rfl
    rw [hf1, hf2, Nat.succ_mul, Nat.add_sub_cancel_left]
  have hlast_lt : ∀ k' x, st.lastPlayed r = some (k', x) → k' < b * Bs := by
    intro k' x hlp
    have hinv : ∀ m, ∀ k0 x0,
        (unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) m
          ).lastPlayed r
          = some (k0, x0) →
        k0 < (σ.states w lookahead m).askedNext r * Bs := by
      intro m; induction m with
      | zero =>
          intro k0 x0 h0
          simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init, CodedSolution.states,
            CodedState.start, State.start] at h0
      | succ m ihm =>
          intro k0 x0 h0
          set cs := σ.states w lookahead m
          change (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
            (((cs.step σ w lookahead).views (w.host r)).map toHostEvent)).1.lastPlayed r
              = some (k0, x0) at h0
          change k0 < (cs.step σ w lookahead).askedNext r * Bs
          unfold CodedState.step at h0 ⊢
          cases he' : earliest (cs.toState.key w) cs.due with
          | none =>
              rw [he'] at h0; exact ihm k0 x0 h0
          | some ev0 =>
              rw [he'] at h0
              cases ev0 with
              | handed b' =>
                  dsimp only at h0 ⊢
                  rw [handle_askedNext_eq_ctrl]
                  rw [congrFun (handle_views_eq_ctrl σ w lookahead cs w.sender
                    (w.source.handed b') _) (w.host r)] at h0
                  by_cases hh : w.host r = w.sender
                  · rw [hh, Function.update_self, List.map_append, List.map_singleton,
                      runUnifiedHostStep_append_ctrl] at h0
                    simp only [toHostEvent, toObs, unifiedStepHost, unifiedStepHanded] at h0
                    split_ifs at h0 <;> (rw [← hh] at h0; exact ihm k0 x0 h0)
                  · rw [Function.update_of_ne hh] at h0; exact ihm k0 x0 h0
              | asked r' b' =>
                  dsimp only at h0 ⊢
                  rw [congrFun (handle_views_eq_ctrl σ w lookahead cs (w.host r')
                    ((w.speaker r').asked b') _) (w.host r)] at h0
                  by_cases hrr : r = r'
                  · subst hrr
                    rw [Function.update_self]
                    rw [Function.update_self, List.map_append, List.map_singleton,
                      runUnifiedHostStep_append_ctrl] at h0
                    have hpb_lt : ∀ (l : List ℕ) (g0 : ℝ → Bool) (tg0 : ℕ → ℝ)
                        (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)),
                        (∀ j0 y0, acc.1 = some (j0, y0) → j0 < (b' + 1) * Bs) →
                        (∀ j ∈ l, j < (b' + 1) * Bs) →
                        ∀ j0 y0, (l.foldl (fun a j => playSample up.base g0 (tg0 j) j a) acc).1
                          = some (j0, y0) → j0 < (b' + 1) * Bs := by
                      intro l g0 tg0; induction l with
                      | nil => intro acc hacc _; exact hacc
                      | cons a tl iht =>
                          intro acc hacc hl j0 y0 hj0
                          refine iht _ (fun j1 y1 hj1 => ?_)
                            (fun j hj => hl j (List.mem_cons_of_mem _ hj)) j0 y0 hj0
                          dsimp only at hj1; rw [playSample_eq_ite] at hj1
                          split_ifs at hj1
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hj1
                            rw [← hj1.1]; exact hl a List.mem_cons_self
                          · exact hacc j1 y1 hj1
                    have hblk_lt : ∀ j ∈ (w.speaker r).block b', j < (b' + 1) * Bs := fun j hj => by
                      have hmem := (mem_block_iff (w.speaker r) b' j).mp hj
                      exact hmem.2
                    have hb'_eq : b' = cs.askedNext r := by
                      have hmem := (earliest_spec (cs.toState.key w) cs.due (.asked r b') he').1
                      unfold State.due at hmem
                      simp only [List.mem_append, List.mem_cons, List.mem_map,
                        List.mem_finRange, true_and, reduceCtorEq, false_or, and_false,
                        exists_false, or_false] at hmem
                      obtain ⟨r0, h1⟩ := hmem
                      simp only [Due.asked.injEq] at h1
                      rcases h1 with ⟨rfl, h2⟩; exact h2.symm
                    simp only [toHostEvent, toObs, unifiedStepHost, unifiedStepAsked] at h0
                    split_ifs at h0 <;> (
                      rw [Function.update_self] at h0
                      exact hpb_lt _ _ _ _ (fun j1 y1 hj1 =>
                        lt_of_lt_of_le (ihm j1 y1 hj1)
                          (Nat.mul_le_mul_right Bs (by omega))) hblk_lt k0 x0 h0)
                  · rw [Function.update_of_ne hrr]
                    by_cases hh : w.host r = w.host r'
                    · rw [hh, Function.update_self, List.map_append, List.map_singleton,
                        runUnifiedHostStep_append_ctrl] at h0
                      simp only [toHostEvent, toObs, unifiedStepHost, unifiedStepAsked] at h0
                      split_ifs at h0 <;> (
                        rw [Function.update_of_ne hrr, ← hh] at h0; exact ihm k0 x0 h0)
                    · rw [Function.update_of_ne hh] at h0; exact ihm k0 x0 h0
              | timer q =>
                  dsimp only at h0 ⊢
                  cases htm : cs.timers[q]? with
                  | none => rw [htm] at h0; exact ihm k0 x0 h0
                  | some tm =>
                      rw [htm] at h0
                      rw [handle_askedNext_eq_ctrl]
                      rw [congrFun (handle_views_eq_ctrl σ w lookahead _ tm.host tm.time .timer)
                        (w.host r)] at h0
                      by_cases hh : w.host r = tm.host
                      · rw [hh, Function.update_self, List.map_append, List.map_singleton,
                          runUnifiedHostStep_append_ctrl] at h0
                        have hsame_t : ∀ st' : UnifiedState H R ℝ,
                            (unifiedStepTimer cfg up tm.host st'
                              ((w.clock tm.host).read tm.time)).state.lastPlayed r
                            = st'.lastPlayed r := fun st' => by
                          unfold unifiedStepTimer; dsimp only; split_ifs <;> rfl
                        simp only [toHostEvent, toObs, unifiedStepHost] at h0
                        rw [hsame_t] at h0
                        split_ifs at h0 <;> (rw [← hh] at h0; exact ihm k0 x0 h0)
                      · rw [Function.update_of_ne hh] at h0; exact ihm k0 x0 h0
              | arrival q =>
                  dsimp only at h0 ⊢
                  cases hq : cs.inFlight[q]? with
                  | none => rw [hq] at h0; exact ihm k0 x0 h0
                  | some m =>
                      rw [hq] at h0
                      rw [handle_askedNext_eq_ctrl]
                      rw [congrFun (handle_views_eq_ctrl σ w lookahead _ m.destination m.arrival _)
                        (w.host r)] at h0
                      by_cases hh : w.host r = m.destination
                      · rw [hh, Function.update_self, List.map_append, List.map_singleton,
                          runUnifiedHostStep_append_ctrl] at h0
                        have hsame : ∀ st' : UnifiedState H R ℝ,
                            (unifiedStepReceived cfg up m.destination st'
                              ((w.clock m.destination).read m.arrival) m.origin m.contents.1
                              ((cs.brought m).sort (· ≤ ·))
                              ((w.clock m.destination).read m.reached)).state.lastPlayed r
                            = st'.lastPlayed r := fun st' => by
                          unfold unifiedStepReceived
                          cases m.contents.1 with
                          | ping _ => dsimp only; split_ifs <;> rfl
                          | pong _ _ _ =>
                              dsimp only; unfold unifiedReceivePong; dsimp only
                              by_cases hm : m.destination = cfg.sender
                              · simp only [hm, ↓reduceIte]
                                set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                                  up.knobs.slopePenFrac up.base
                                cases pe _ _ <;> rfl
                              · simp only [hm, ↓reduceIte]; split_ifs <;> rfl
                          | edgeReport _ _ => dsimp only; split_ifs <;> rfl
                          | sync _ =>
                              dsimp only; split_ifs
                              · rfl
                              · unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
                          | audio _ _ _ _ _ info =>
                              dsimp only; split_ifs
                              · rfl
                              · unfold unifiedReceiveAudio; dsimp only
                                unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
                          | feedback _ _ _ =>
                              dsimp only; split_ifs
                              · unfold unifiedReceiveFeedback; rfl
                              · rfl
                        simp only [toHostEvent, toObs, unifiedStepHost] at h0
                        rw [hsame] at h0
                        split_ifs at h0 <;> (rw [← hh] at h0; exact ihm k0 x0 h0)
                      · rw [Function.update_of_ne hh] at h0; exact ihm k0 x0 h0
    have := hinv n k' x hlp; rwa [hb_eq] at this
  have hplays_eq_pl : ∀ k, b * Bs ≤ k → k < (b + 1) * Bs →
      plays r k = if (w.speaker r).asked b < (w.speaker r).out k then pl k else none := by
    intro k hk1 hk2
    have hmem : k ∈ blk := (mem_block_iff (w.speaker r) b k).mpr ⟨hk1, hk2⟩
    dsimp only [plays]; rw [plays_eq_at_asked_step σ w lookahead hmem hb_eq he_eq]
    split_ifs with hask
    · have hact : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
          ++ [⟨now, .asked r blk ((w.speaker r).reported b)⟩])).plays k = pl k := by
        change playAt (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
          (((σ.states w lookahead n).views (w.host r)
            ++ [Event.mk now (.asked r blk ((w.speaker r).reported b))]).map toHostEvent)).2.plays k
          = pl k
        rw [List.map_append, List.map_singleton, runUnifiedHostStep_append_ctrl]
        have hstep_pl : (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
            ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays
            = (playBlock up.base guard tg (st.lastPlayed r) (st.lqr r) blk).2.2 := by
          unfold unifiedStepHost; dsimp only; cases st.ticking <;>
            simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked, guard,
              tg, unifiedAskedTarget,
              show ∀ t, unifiedOffsetFromSender cfg (w.host r)
                { st with ticking := false, epochStart := now } t
                = unifiedOffsetFromSender cfg (w.host r) st t from fun _ => rfl] <;>
            (apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2); congr 1)
        change playAt (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
          ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays k = pl k
        rw [hstep_pl, hblk_eq]
      rw [hact]
      cases hpl : pl k with
      | none => rfl
      | some x =>
          unfold playable; dsimp only
          have hpl' : pl k = if guard (playSampleCand up.base (tg k) k
              (playBlockPreState up.base guard tg (st.lastPlayed r) (st.lqr r) (b * Bs) k)).1
              then some (playSampleCand up.base (tg k) k
                (playBlockPreState up.base guard tg (st.lastPlayed r) (st.lqr r) (b * Bs) k)).1
              else none := playBlock_playAt_eq_of_guard up.base guard tg (st.lastPlayed r)
                (st.lqr r) hk1 (by rw [Nat.succ_mul] at hk2; omega)
          rw [hpl'] at hpl
          split_ifs at hpl with hg
          simp only [Option.some.injEq] at hpl; subst hpl
          dsimp only [guard, unifiedAskedGuard] at hg
          simp only [Bool.and_eq_true] at hg
          have hcp := (candPlayable_eq_true_iff lookahead st.held _).mp hg.1.1.2
          have hheld_ok : 0 ≤ (playSampleCand up.base (tg k) k
                (playBlockPreState up.base guard tg (st.lastPlayed r) (st.lqr r) (b * Bs) k)).1
              ∧ ∀ j : ℕ, |(j : ℝ) - (playSampleCand up.base (tg k) k
                  (playBlockPreState up.base guard tg (st.lastPlayed r) (st.lqr r) (b * Bs) k)).1|
                < (lookahead : ℕ) →
              j ∈ (σ.states w lookahead n).held (w.host r) :=
            ⟨hcp.1, fun j hj =>
              (unifiedHostStateAt_held_subset dep lookahead c u knobs w lookahead
                (w.host r) n).2 j (hcp.2 j hj)⟩
          rw [ite_eq_left hheld_ok]
    · rfl
  have hal : BlockAlignedHeld Bc st.held :=
    (unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs p lookahead n).1
      (w.host r)
  have htgt_step : ∀ j, tg (j + 1) - tg j ≤ 2 := fun j =>
    unifiedAskedTarget_step_le dep lookahead c u knobs (w.host r) st now r blk
      ((w.speaker r).reported b)
      (fun e he => unifiedHostStateAt_lastSpkEst_slope_le dep lookahead c u knobs
        w lookahead (w.host r) n r e he)
      (fun info hi => (unifiedHostStateAt_sync_slope_abs_le dep lookahead c u knobs
        w lookahead hcard (w.host r) n info hi).trans (by norm_num))
      j
  have hM_le : max (1 + up.base.speedBound) (2 : ℝ) * (Bs : ℝ) ≤ (2 : ℕ) * (Bc : ℝ) := by
    have hsb : up.base.speedBound = u := rfl
    rw [hsb, max_eq_right (by linarith : 1 + u ≤ 2)]
    have hle_r : (Bs : ℝ) ≤ (Bc : ℝ) := by exact_mod_cast hBout_le
    push_cast; linarith
  have hint_card := playBlock_interior_disc_card_le up.base hu0 hu1 hBc_pos hal
    ((decide (w.host r = cfg.sender) || st.ready)
      && decide (now - st.capRefRx ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound))
    cfg.rate up.base.maxLat knobs.ageSlack st.capRef tg htgt_step hM_le (st.lastPlayed r)
    (st.lqr r) (b * Bs)
    hlast_lt
  have hguard_eq : guard = fun x =>
      ((decide (w.host r = cfg.sender) || st.ready)
        && decide (now - st.capRefRx ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound))
      && candPlayable Nat.floor up.base.lookahead st.held x
      && unifiedAgeBounded cfg.rate Bc up.base.lookahead up.base.maxLat knobs.ageSlack
          st.capRef x := by
    funext x; unfold guard unifiedAskedGuard; dsimp only
    have hcb : (UnifiedConfig.ofDeployment dep).capBlock = Bc := Nat.max_eq_right hBc_pos
    have hka : (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack = knobs.ageSlack := rfl
    rw [hcb, hka]; cases (decide (w.host r = cfg.sender) || st.ready) <;>
      cases candPlayable Nat.floor up.base.lookahead st.held x <;>
      cases unifiedAgeBounded cfg.rate Bc up.base.lookahead up.base.maxLat knobs.ageSlack
          st.capRef x <;>
      cases decide (now - st.capRefRx ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound) <;> rfl
  have hsplit : Finset.Ico (b * Bs) ((b + 1) * Bs)
      = insert ((b + 1) * Bs - 1) (Finset.Ico (b * Bs) ((b + 1) * Bs - 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; rw [Nat.succ_mul]; omega
  have hnot_mem : (b + 1) * Bs - 1 ∉ Finset.Ico (b * Bs) ((b + 1) * Bs - 1) := by
    simp [Finset.mem_Ico]
  rw [hsplit, Finset.sum_insert hnot_mem]
  have hlast_le : discontinuityAt (plays r) ((b + 1) * Bs - 1) ≤ 1 := by
    unfold discontinuityAt; split_ifs <;> omega
  have hint_le :
      (∑ k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs - 1), discontinuityAt (plays r) k) ≤ 3 := by
    classical
    have hsum_card : (∑ k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs - 1), discontinuityAt (plays r) k)
        = ((Finset.Ico (b * Bs) ((b + 1) * Bs - 1)).filter fun k =>
            (plays r k).isSome ∧ ¬ PlaysContinuously (plays r) k).card := by
      unfold discontinuityAt; rw [Finset.sum_boole]; simp
    rw [hsum_card]
    have hsub : ((Finset.Ico (b * Bs) ((b + 1) * Bs - 1)).filter fun k =>
          (plays r k).isSome ∧ ¬ PlaysContinuously (plays r) k)
        ⊆ ((Finset.Ico (b * Bs) (b * Bs + Bs - 1)).filter fun k =>
            (pl k).isSome ∧ pl (k + 1) = none) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      refine ⟨⟨hk.1.1, by rw [Nat.succ_mul] at hk; omega⟩, ?_⟩
      have hk1 : b * Bs ≤ k := hk.1.1
      have hk2 : k + 1 < (b + 1) * Bs := by omega
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk.2.1
      have hp_k := hplays_eq_pl k hk1 (by omega)
      rw [hx] at hp_k
      have hask : (w.speaker r).asked b < (w.speaker r).out k := by
        by_contra hno; rw [ite_eq_right hno] at hp_k; cases hp_k
      have hask1 : (w.speaker r).asked b < (w.speaker r).out (k + 1) :=
        lt_trans hask ((w.speaker r).out_strictMono (Nat.lt_succ_self k))
      have hplk : pl k = some x := by rw [ite_eq_left hask] at hp_k; exact hp_k.symm
      have hp_k1 := hplays_eq_pl (k + 1) (by omega) hk2
      rw [ite_eq_left hask1] at hp_k1
      have hnone : plays r (k + 1) = none := by
        cases h1 : plays r (k + 1) with
        | none => rfl
        | some y =>
            exfalso; apply hk.2.2
            have hst := unifiedSolution_adj_step dep lookahead c hu0 knobs w
              lookahead r hx h1
            have habs := abs_le.mp hst
            exact ⟨x, y, hx, h1, by linarith, by linarith⟩
      rw [hnone] at hp_k1
      exact ⟨by simp [hplk], hp_k1.symm⟩
    refine (Finset.card_le_card hsub).trans ?_
    simpa only [pl, hguard_eq] using hint_card
  omega

/-- **Unconditional accrued discontinuity bound (`≤ 4 / B_min` per output sample):**
on every outcome `p : UnifiedSpace H R` and every `T ≥ 0`, whenever `Fintype.card H ≤ 3` and every
speaker has `B_min ≤ B_out r ≤ B_c` (`0 < B_min`), the accrued discontinuity count is at most
`(4 / B_min) * accruedOutputs 1 T + 4`. -/
theorem unifiedSolution_accruedOutputs_disc_le_per_block [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (hcard : Fintype.card H ≤ 3)
    {B_min : ℕ} (hBmin_pos : 0 < B_min)
    (hBmin_le : ∀ r : Fin R, B_min ≤ dep.devBlockSize (some (dep.device r)))
    (hBout_le : ∀ r : Fin R, dep.devBlockSize (some (dep.device r)) ≤ dep.devBlockSize none)
    (p : UnifiedSpace H R) {T : Time} (_hT : 0 ≤ T) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
    w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (4 / (B_min : ℝ)) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 4 := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
  have hBmin_r : (0 : ℝ) < (B_min : ℝ) := Nat.cast_pos.mpr hBmin_pos
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hper_r : ∀ r : Fin R,
        (∑' k : ℕ, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        ≤ ENNReal.ofReal (4 / (B_min : ℝ))
            * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) + 4 := by
      intro r
      set Bs := dep.devBlockSize (some (dep.device r))
      have hBs_pos : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
      by_cases hex : ∃ k : ℕ, (w.speaker r).out k < T
      · set B0 : ℝ := dep.rate * Real.exp maxClockLogRate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
        set K0 : ℕ := ⌈B0⌉₊
        have hB_ge : ∀ k : ℕ, (w.speaker r).out k < T → k < K0 := fun k hk => by
          have hbd := unifiedWorld_out_lt_bound dep p r hk
          have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
              ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
            linarith [le_max_right (0 : ℝ)
              (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
          have h2 : dep.rate * Real.exp maxClockLogRate
                * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B0 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
          exact_mod_cast lt_of_lt_of_le hbd (h2.trans (Nat.le_ceil B0))
        set S := (Finset.range K0).filter fun k => (w.speaker r).out k < T
        have hS_ne : S.Nonempty := by
          obtain ⟨k, hk⟩ := hex
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩⟩
        set K : ℕ := S.max' hS_ne + 1
        have hiff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
          constructor
          · intro hk
            exact Nat.lt_succ_of_le (Finset.le_max' S k
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩))
          · intro hk
            have hM : (w.speaker r).out (S.max' hS_ne) < T :=
              (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
            exact lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone (by omega)) hM
        have hsum_eq : ∀ f : ℕ → ℝ≥0∞,
            (∑' k : ℕ, if (w.speaker r).out k < T then f k else 0)
              = ∑ k ∈ Finset.range K, f k := fun f => by
          rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [ite_eq_right (fun h => hk ((hiff k).mp h))])]
          exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hiff k).mpr (Finset.mem_range.mp hk))
        rw [hsum_eq, hsum_eq]
        have hcov : Finset.range K
            ⊆ (Finset.range (K / Bs + 1)).biUnion fun b => Finset.Ico (b * Bs) ((b + 1) * Bs) := by
          intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_biUnion]
          refine ⟨k / Bs, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk.le)), ?_⟩
          rw [Finset.mem_Ico]
          exact ⟨Nat.div_mul_le_self k Bs, by
            have := Nat.lt_div_mul_add hBs_pos (a := k); rw [Nat.succ_mul]; omega⟩
        have hnat : (∑ k ∈ Finset.range K, discontinuityAt (plays r) k) ≤ 4 * (K / Bs + 1) := by
          have hdisj : Set.PairwiseDisjoint ↑(Finset.range (K / Bs + 1))
              (fun b => Finset.Ico (b * Bs) ((b + 1) * Bs)) := fun b₁ _ b₂ _ hne => by
            change Disjoint (Finset.Ico (b₁ * Bs) ((b₁ + 1) * Bs))
              (Finset.Ico (b₂ * Bs) ((b₂ + 1) * Bs))
            rw [Finset.disjoint_left]; intro k hk1 hk2
            rw [Finset.mem_Ico] at hk1 hk2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (b₁ + 1) * Bs ≤ b₂ * Bs := Nat.mul_le_mul_right Bs hlt
              omega
            · have : (b₂ + 1) * Bs ≤ b₁ * Bs := Nat.mul_le_mul_right Bs hgt
              omega
          calc ∑ k ∈ Finset.range K, discontinuityAt (plays r) k
              ≤ ∑ k ∈ (Finset.range (K / Bs + 1)).biUnion
                  (fun b => Finset.Ico (b * Bs) ((b + 1) * Bs)),
                  discontinuityAt (plays r) k := Finset.sum_le_sum_of_subset hcov
            _ = ∑ b ∈ Finset.range (K / Bs + 1),
                  ∑ k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs), discontinuityAt (plays r) k :=
                Finset.sum_biUnion hdisj
            _ ≤ ∑ _b ∈ Finset.range (K / Bs + 1), 4 :=
                Finset.sum_le_sum fun b _ =>
                  unifiedSolution_block_discontinuityAt_le dep lookahead c hu0 hu1 hk
                    hcard p r (hBout_le r) b
            _ = 4 * (K / Bs + 1) := by simp [mul_comm]
        have hreal : ((∑ k ∈ Finset.range K, discontinuityAt (plays r) k : ℕ) : ℝ)
            ≤ (4 / (B_min : ℝ)) * (K : ℝ) + 4 := by
          have h1 : ((∑ k ∈ Finset.range K, discontinuityAt (plays r) k : ℕ) : ℝ)
              ≤ 4 * ((K / Bs : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
          have h2 : ((K / Bs : ℕ) : ℝ) * (B_min : ℝ) ≤ (K : ℝ) := by
            have h2n : (K / Bs) * B_min ≤ K :=
              le_trans (Nat.mul_le_mul_left _ (hBmin_le r)) (Nat.div_mul_le_self K Bs)
            exact_mod_cast h2n
          have h3 : ((K / Bs : ℕ) : ℝ) ≤ (K : ℝ) / (B_min : ℝ) :=
            (le_div_iff₀ hBmin_r).mpr h2
          linarith [show (4 / (B_min : ℝ)) * (K : ℝ) = 4 * ((K : ℝ) / (B_min : ℝ)) by ring]
        have hlhs : (∑ k ∈ Finset.range K, (discontinuityAt (plays r) k : ℝ≥0∞))
            = ENNReal.ofReal ((∑ k ∈ Finset.range K, discontinuityAt (plays r) k : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast, Nat.cast_sum]
        have hrhs : ENNReal.ofReal (4 / (B_min : ℝ)) * (∑ _k ∈ Finset.range K, (1 : ℝ≥0∞)) + 4
            = ENNReal.ofReal ((4 / (B_min : ℝ)) * (K : ℝ) + 4) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (by positivity),
            show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        rw [hlhs, hrhs]; exact ENNReal.ofReal_le_ofReal hreal
      · push Not at hex
        have hzero : (∑' k : ℕ, if (w.speaker r).out k < T
            then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) = 0 :=
          tsum_eq_zero_iff.mpr fun k => ite_eq_right (not_lt.mpr (hex k))
        rw [hzero]; exact zero_le
    unfold World.accruedOutputs
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (∑' k : ℕ, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (ENNReal.ofReal (4 / (B_min : ℝ))
              * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) + 4) := by
          gcongr with r _; exact hper_r r
      _ = ENNReal.ofReal (4 / (B_min : ℝ))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) + 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_add]
          congr 1
          · ring
          · rw [← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

private theorem gOut_lintegral_nat_le (dep : Deployment H R) (N : ℕ) :
    let rOut := dep.rate * Real.exp maxClockLogRate
    let gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
    ∫⁻ ω : DynSpace H R, gOut ((N : ℝ) + 1) ω ∂dynMeasure
      ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
  intro rOut gOut
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  by_cases hR : R = 0
  · subst hR; simp [gOut]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    dsimp only [gOut]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
      lintegral_finsetSum _ fun r _ => by
        change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
          + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
        fun_prop]
    have hper : ∀ r : Fin R,
        ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
          + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
        ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
      rw [max_eq_right hT_nn]
      have hrew : ∀ ω : DynSpace H R,
          ENNReal.ofReal (rOut * (((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
          = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
            + ENNReal.ofReal rOut * ENNReal.ofReal
              (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
        have h1 : rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
            = rOut * (N : ℝ) + (rOut + 1)
              + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
        rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
          ENNReal.ofReal_add (by positivity) (by linarith),
          ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
      simp_rw [hrew]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
            + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
              (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
          ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
            + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
              gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                ← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 2; ring
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, _ ∂dynMeasure
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
            (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
            gcongr with r _; exact hper r
      _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

/-- **Unconditional long-run discontinuity bound (`unifiedSolution_disc_longRun_le_uncond`):**
for `Fintype.card H ≤ 3`, `0 ≤ u < 1`, `0 < adaptTime`, and `B_min ≤ B_out r ≤ B_c`,
the unconditional expected long-run discontinuity rate over `unifiedMeasure` is at most
`(4 / B_min) * dep.rate * exp maxClockLogRate` (`≈ 800.4` on 48 kHz / 240-sample blocks). -/
theorem unifiedSolution_disc_longRun_le_uncond [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (hcard : Fintype.card H ≤ 3)
    {B_min : ℕ} (hBmin_pos : 0 < B_min)
    (hBmin_le : ∀ r : Fin R, B_min ≤ dep.devBlockSize (some (dep.device r)))
    (hBout_le : ∀ r : Fin R, dep.devBlockSize (some (dep.device r)) ≤ dep.devBlockSize none) :
    let σ := unifiedSolution dep lookahead c u knobs
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal ((4 / (B_min : ℝ)) * (dep.rate * Real.exp maxClockLogRate)) := by
  intro σ
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hBmin_r : (0 : ℝ) < (B_min : ℝ) := Nat.cast_pos.mpr hBmin_pos
  have h4B_nn : 0 ≤ 4 / (B_min : ℝ) := by positivity
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have hgOut_m : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hgOut_ge : ∀ T, 0 ≤ T → ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut T p.2 := fun T hT p => by
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs, gOut]
    · unfold World.accruedOutputs; dsimp only [gOut]; gcongr with r _
      simpa [max_eq_right hT] using unifiedWorld_outCount_le dep p r hT
  set fMaj : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (4 / (B_min : ℝ)) * (∫⁻ ω : DynSpace H R, gOut T ω ∂dynMeasure) + 4
  have hfMaj_mono : Monotone fMaj := fun T₁ T₂ h12 => by
    dsimp only [fMaj]; gcongr; dsimp only [gOut]; gcongr with r _
  have hpt_int : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          ∂unifiedMeasure
        ≤ fMaj T := fun T hT => by
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
            (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          ≤ ENNReal.ofReal (4 / (B_min : ℝ)) * gOut T p.2 + 4 := fun p =>
      (unifiedSolution_accruedOutputs_disc_le_per_block dep lookahead c hu0 hu1 hk
        hcard hBmin_pos hBmin_le hBout_le p hT).trans (by gcongr; exact hgOut_ge T hT p)
    calc _ ≤ ∫⁻ p : UnifiedSpace H R, (ENNReal.ofReal (4 / (B_min : ℝ)) * gOut T p.2 + 4)
              ∂unifiedMeasure := lintegral_mono hpt
      _ = ENNReal.ofReal (4 / (B_min : ℝ)) * (∫⁻ p : UnifiedSpace H R, gOut T p.2 ∂unifiedMeasure)
            + 4 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = fMaj T := by
          dsimp only [fMaj]; unfold unifiedMeasure
          have hprod : (∫⁻ p : UnifiedSpace H R, gOut T p.2 ∂hyperMeasure.prod dynMeasure)
              = ∫⁻ ω : DynSpace H R, gOut T ω ∂dynMeasure := by
            rw [MeasureTheory.lintegral_prod (fun p : UnifiedSpace H R => gOut T p.2)
              ((hgOut_m T).comp measurable_snd).aemeasurable]
            dsimp only
            rw [lintegral_const, measure_univ, mul_one]
          rw [hprod]
  have hlr_le : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
        ∂unifiedMeasure) ≤ longRun fMaj := by
    unfold longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hpt_int T hT) _
  refine hlr_le.trans (longRun_le_of_nat_bound hfMaj_mono
    (C := ENNReal.ofReal (4 / (B_min : ℝ)) * ENNReal.ofReal (11 * rOut + 1) + 4)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      by norm_num⟩) fun N => ?_)
  dsimp only [fMaj]
  calc ENNReal.ofReal (4 / (B_min : ℝ)) * (∫⁻ ω, gOut ((N : ℝ) + 1) ω ∂dynMeasure) + 4
      ≤ ENNReal.ofReal (4 / (B_min : ℝ))
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) + 4 := by
        gcongr; exact gOut_lintegral_nat_le dep N
    _ = ENNReal.ofReal ((4 / (B_min : ℝ)) * rOut) * (N : ℝ≥0∞)
          + (ENNReal.ofReal (4 / (B_min : ℝ)) * ENNReal.ofReal (11 * rOut + 1) + 4) := by
        rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul h4B_nn, add_assoc]

/-- **Unconditional long-run roughness bound (`unifiedSolution_roughness_longRun_le_uncond`):**
independent of mute rate, using the unconditional `4 / B_min` block-discontinuity bound! -/
theorem unifiedSolution_roughness_longRun_le_uncond [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (hcard : Fintype.card H ≤ 3)
    {B_min : ℕ} (hBmin_pos : 0 < B_min)
    (hBmin_le : ∀ r : Fin R, B_min ≤ dep.devBlockSize (some (dep.device r)))
    (hBout_le : ∀ r : Fin R, dep.devBlockSize (some (dep.device r)) ≤ dep.devBlockSize none) :
    let σ := unifiedSolution dep lookahead c u knobs
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u knobs
          (4 / (B_min : ℝ))) := by
  intro σ
  set rOut := dep.rate * Real.exp maxClockLogRate
  set cp := unifiedContPaceCap dep lookahead c u knobs
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hBmin_r : (0 : ℝ) < (B_min : ℝ) := Nat.cast_pos.mpr hBmin_pos
  have h4B_nn : 0 ≤ 4 / (B_min : ℝ) := by positivity
  set c1 : ℝ := 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
  set c2 : ℝ := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  set cJ : ℝ := unifiedJumpRoughCap dep u
  have hc1_nn : 0 ≤ c1 := by have hrp := dep.rate_pos; dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by have hrp := dep.rate_pos; dsimp only [c2]; positivity
  have hcJ_nn : 0 ≤ cJ := unifiedJumpRoughCap_nonneg dep u
  have hcont_of_some : ∀ (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) (x y : ℝ),
      σ.plays (unifiedWorld dep p) lookahead r k = some x →
      σ.plays (unifiedWorld dep p) lookahead r (k + 1) = some y →
      x < y ∧ y < x + 2 := fun p r k x y hx hy => by
    have h := abs_le.mp (unifiedSolution_adj_step dep lookahead c hu0 knobs
      (unifiedWorld dep p) lookahead r hx hy)
    exact ⟨by linarith, by linarith⟩
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have hgOut_m : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hgOut_ge : ∀ T, 0 ≤ T → ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut T p.2 := fun T hT p => by
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs, gOut]
    · unfold World.accruedOutputs; dsimp only [gOut]; gcongr with r _
      simpa [max_eq_right hT] using unifiedWorld_outCount_le dep p r hT
  have hlip_m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
    unfold maxDevWanderLipSq devWanderLip hostWanderLip ownDevWanderLip
      PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ => ?_)
    have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.hostWanderTimeG h k)) := fun h =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.devWanderTimeG x k)) := fun x =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    exact (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2
  set cA : ℝ := c1 + cJ * (4 / (B_min : ℝ))
  have hcA_nn : 0 ≤ cA := add_nonneg hc1_nn (mul_nonneg hcJ_nn h4B_nn)
  set fMaj : Time → ℝ≥0∞ := fun T =>
    (∫⁻ p : UnifiedSpace H R,
      (ENNReal.ofReal cA + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2 ∂unifiedMeasure)
      + ENNReal.ofReal (5 * cJ)
  have hfMaj_mono : Monotone fMaj := fun T₁ T₂ h12 => by
    dsimp only [fMaj]; gcongr with p; dsimp only [gOut]; gcongr with r _
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ∂unifiedMeasure ≤ fMaj T := fun T hT => by
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
            ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ≤ (ENNReal.ofReal cA + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal (5 * cJ) := fun p => by
      set w := unifiedWorld dep p; set plays := σ.plays w lookahead
      have hsplit := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
        (unifiedSolution_withinStep dep lookahead c hu0 knobs w lookahead)
        (hcont_of_some p) (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
      have hpc_le : w.accruedOutputs (paceChangeSq plays) T
          ≤ ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (cp ^ 2)), mul_assoc]
        gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k => ?_
        split_ifs
        · rw [mul_one]; unfold paceChangeSq
          cases hx : plays r k with
          | none => exact zero_le
          | some x =>
              cases hy : plays r (k + 1) with
              | none => exact zero_le
              | some y =>
                  cases hz : plays r (k + 2) with
                  | none => exact zero_le
                  | some z =>
                      refine ENNReal.ofReal_le_ofReal ?_
                      rw [← sq_abs ((z - y) - (y - x))]
                      exact pow_le_pow_left₀ (abs_nonneg _)
                        (unifiedSolution_cont_paceChange_le dep lookahead c hu0 hk p r
                          hx hy hz) 2
        · simp
      have hdisc := unifiedSolution_accruedOutputs_disc_le_per_block dep lookahead c hu0 hu1 hk
        hcard hBmin_pos hBmin_le hBout_le p hT
      have h1 : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
            * w.accruedOutputs (paceChangeSq plays) T
          ≤ ENNReal.ofReal c1 * gOut T p.2 := by
        calc _ ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * (ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) := by gcongr
          _ = ENNReal.ofReal c1 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
              have hrp := dep.rate_pos
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal c1 * gOut T p.2 := by gcongr; exact hgOut_ge T hT p
      have h2 : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          ≤ ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * gOut T p.2 := by
        have heq : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate
            = c2 * maxDevWanderLipSq dep (extractHyper p.1) := by dsimp only [c2]; ring
        rw [heq, ENNReal.ofReal_mul hc2_nn]
        gcongr; exact hgOut_ge T hT p
      have h3 : ENNReal.ofReal cJ
            * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1)
          ≤ ENNReal.ofReal (cJ * (4 / (B_min : ℝ))) * gOut T p.2 + ENNReal.ofReal (5 * cJ) := by
        have hstep : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1
            ≤ ENNReal.ofReal (4 / (B_min : ℝ)) * gOut T p.2 + 5 := by
          calc _ ≤ (ENNReal.ofReal (4 / (B_min : ℝ)) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                + 4) + 1 := add_le_add hdisc le_rfl
            _ ≤ (ENNReal.ofReal (4 / (B_min : ℝ)) * gOut T p.2 + 4) + 1 := by
                gcongr; exact hgOut_ge T hT p
            _ = ENNReal.ofReal (4 / (B_min : ℝ)) * gOut T p.2 + 5 := by rw [add_assoc]; norm_num
        calc _ ≤ ENNReal.ofReal cJ
              * (ENNReal.ofReal (4 / (B_min : ℝ)) * gOut T p.2 + 5) := by gcongr
          _ = ENNReal.ofReal (cJ * (4 / (B_min : ℝ))) * gOut T p.2 + ENNReal.ofReal (5 * cJ) := by
              rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hcJ_nn,
                show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul hcJ_nn,
                mul_comm cJ 5]
      refine hsplit.trans ?_
      have hcomb : ENNReal.ofReal c1 * gOut T p.2
            + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1)) * gOut T p.2
            + (ENNReal.ofReal (cJ * (4 / (B_min : ℝ))) * gOut T p.2 + ENNReal.ofReal (5 * cJ))
          = (ENNReal.ofReal cA + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal (5 * cJ) := by
        rw [show ENNReal.ofReal cA = ENNReal.ofReal c1
            + ENNReal.ofReal (cJ * (4 / (B_min : ℝ))) from
          ENNReal.ofReal_add hc1_nn (mul_nonneg hcJ_nn h4B_nn)]
        ring
      rw [← hcomb]; gcongr
    calc _ ≤ ∫⁻ p, ((ENNReal.ofReal cA + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal (5 * cJ)) ∂unifiedMeasure := lintegral_mono hpt
      _ = fMaj T := by
          dsimp only [fMaj]; rw [lintegral_add_right _ measurable_const, lintegral_const,
            measure_univ, mul_one]
  have hlr_le : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
        ∂unifiedMeasure) ≤ longRun fMaj := by
    unfold longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  set C12A : ℝ := cA + c2 * ((R : ℝ) / 10 ^ 10)
  have hC12A_nn : 0 ≤ C12A := add_nonneg hcA_nn (mul_nonneg hc2_nn (by positivity))
  have hrate_eq : C12A * rOut = unifiedTightRoughRate dep lookahead c u knobs
      (4 / (B_min : ℝ)) := by
    unfold unifiedTightRoughRate; dsimp only [C12A, cA, c1, c2, cJ, cp, rOut]; ring
  rw [← hrate_eq]
  refine hlr_le.trans (longRun_le_of_nat_bound hfMaj_mono
    (C := ENNReal.ofReal C12A * ENNReal.ofReal (11 * rOut + 1) + ENNReal.ofReal (5 * cJ))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) fun N => ?_)
  dsimp only [fMaj]; unfold unifiedMeasure
  have hm_p : Measurable fun p : UnifiedSpace H R =>
      (ENNReal.ofReal cA + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut ((N : ℝ) + 1) p.2 :=
    (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
      ((hgOut_m _).comp measurable_snd)
  rw [MeasureTheory.lintegral_prod _ hm_p.aemeasurable]
  have hθ_int : ∫⁻ θ : HyperSpace H R,
        (ENNReal.ofReal cA + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure
      ≤ ENNReal.ofReal C12A := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal cA + ENNReal.ofReal c2
            * ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure
        ≤ ENNReal.ofReal cA + ENNReal.ofReal c2 * ENNReal.ofReal ((R : ℝ) / 10 ^ 10) := by
            gcongr; exact lintegral_maxDevWanderLipSq_le dep
      _ = ENNReal.ofReal C12A := by
            rw [← ENNReal.ofReal_mul hc2_nn, ← ENNReal.ofReal_add hcA_nn (by positivity)]
  have hfac : ∀ θ : HyperSpace H R,
      ∫⁻ ω : DynSpace H R,
          (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
          * gOut ((N : ℝ) + 1) ω ∂dynMeasure
        ≤ (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := fun θ => by
    rw [lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)]
    gcongr; exact gOut_lintegral_nat_le dep N
  have hfac_int : (∫⁻ θ : HyperSpace H R, ∫⁻ ω : DynSpace H R,
        (ENNReal.ofReal cA + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) * gOut ((N : ℝ) + 1) ω
        ∂dynMeasure ∂hyperMeasure)
      ≤ ∫⁻ θ : HyperSpace H R, (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂hyperMeasure :=
    lintegral_mono hfac
  have hmul_c : (∫⁻ θ : HyperSpace H R, (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂hyperMeasure)
      = (∫⁻ θ : HyperSpace H R, (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure)
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
    lintegral_mul_const _ (measurable_const.add (measurable_const.mul hlip_m))
  calc (∫⁻ θ, ∫⁻ ω, _ ∂dynMeasure ∂hyperMeasure) + ENNReal.ofReal (5 * cJ)
      ≤ (∫⁻ θ, (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂hyperMeasure)
        + ENNReal.ofReal (5 * cJ) := add_le_add hfac_int le_rfl
    _ = (∫⁻ θ, (ENNReal.ofReal cA + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure)
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
        + ENNReal.ofReal (5 * cJ) := by rw [hmul_c]
    _ ≤ ENNReal.ofReal C12A
          * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
        + ENNReal.ofReal (5 * cJ) := by gcongr
    _ = ENNReal.ofReal (C12A * rOut) * (N : ℝ≥0∞)
          + (ENNReal.ofReal C12A * ENNReal.ofReal (11 * rOut + 1) + ENNReal.ofReal (5 * cJ)) := by
        rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul hC12A_nn, add_assoc]

private theorem unifiedWorld_out_sub_asked_le_ctrl [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (r : Fin R) (b k : ℕ)
    (hkb : k ∈ ((unifiedWorld dep p).speaker r).block b) :
    ((unifiedWorld dep p).speaker r).out k - ((unifiedWorld dep p).speaker r).asked b
      ≤ depMaxLeadBlock dep := by
  set w := unifiedWorld dep p
  have hmem := (mem_block_iff (w.speaker r) b k).1 hkb
  have hfirst_b : (w.speaker r).first b = b * dep.devBlockSize (some (dep.device r)) := rfl
  have hfirst_b1 :
      (w.speaker r).first (b + 1) = (b + 1) * dep.devBlockSize (some (dep.device r)) := rfl
  have hle_b : b * dep.devBlockSize (some (dep.device r)) ≤ k := by rw [hfirst_b] at hmem; omega
  have hsub_out := (unifiedWorld_out_sub_bounds dep p r hle_b).2
  have hdiff_le : ((k : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
      ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
    refine div_le_div_of_nonneg_right ?_ dep.rate_pos.le
    have hnat : k - b * dep.devBlockSize (some (dep.device r))
        ≤ dep.devBlockSize (some (dep.device r)) := by
      rw [hfirst_b1] at hmem; rw [Nat.succ_mul] at hmem; omega
    rw [← Nat.cast_sub hle_b]; exact_mod_cast hnat
  have hasked_ge : (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
      - Real.exp maxClockLogRate * dep.speakerLead r ≤ (w.speaker r).asked b := by
    have h1 : PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b
        ≤ (w.speaker r).asked b :=
      GenerativeWorld.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
    have h2 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
        ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b := by
      unfold PathSample.speakerPrePause
      exact le_trans (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
        (StreamingWorld.le_fifoMax
          (fun b' =>
            let req := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
            req + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
              (some (dep.device r)) b' req) b)
    have h3 : (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
        ≤ Real.exp maxClockLogRate * dep.speakerLead r := by
      set ℓ := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep
        (some (dep.device r))
      have hcont : Continuous ℓ :=
        PathSample.continuous_devLogRateAt _ _ (extractRegular p.1 p.2) dep (some (dep.device r))
      have hbdd : ∀ t, |ℓ t| ≤ maxClockLogRate :=
        PathSample.abs_devLogRateAt_le _ _ dep (some (dep.device r))
      have hsurj := clockAdvance_surjective hcont
        (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
        (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
      set t₁ := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
      set t₂ := (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
      have hca₁ : clockAdvance ℓ t₁
          = clockAdvance ℓ (PathSample.devStartTime (extractDyn p.2) (dep.device r))
            + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate
              - dep.speakerLead r) := clockAdvance_clockAdvanceTime hsurj _
      have hca₂ : clockAdvance ℓ t₂
          = clockAdvance ℓ (PathSample.devStartTime (extractDyn p.2) (dep.device r))
            + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate) :=
        clockAdvance_clockAdvanceTime hsurj _
      have h12 : t₁ ≤ t₂ :=
        (clockAdvanceTime_strictMono hcont hsurj).monotone (by linarith [dep.speakerLead_pos r])
      have hlo := (StreamingWorld.clockAdvance_sub_bounds hcont hbdd h12).1
      have hdiff : clockAdvance ℓ t₂ - clockAdvance ℓ t₁ = dep.speakerLead r := by
        rw [hca₁, hca₂]; ring
      rw [hdiff] at hlo
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
      have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos maxClockLogRate).le
  have hlead := speaker_lead_block_le_depMaxLeadBlock dep r
  linarith

/-- **Fresh-`capRef` sample-lag bound (`unifiedSolution_sampleLag_le_of_fresh_capRef`):**
whenever speaker `r` plays output sample `k` (`plays r k = some x`) inside playback block `b`
handled at step `n`, and `st.capRef = some (ref, refRead, tgtLat)` satisfies
`(w.speaker r).asked b - w.source.capture ref ≤ L_ref`, the sample playout lag satisfies
`(w.speaker r).out k - w.captured x ≤ L_ref + exp κ * (maxLat + 1) + depMaxLeadBlock dep`. -/
theorem unifiedSolution_sampleLag_le_of_fresh_capRef [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (_hu0 : 0 ≤ u)
    {knobs : UnifiedKnobs ℝ} (hkv : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    {r : Fin R} {b n k ref : ℕ} {refRead tgtLat x L_ref : ℝ} :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u knobs
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) n
    k ∈ (w.speaker r).block b → (σ.states w lookahead n).askedNext r = b →
      earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b) →
      σ.plays w lookahead r k = some x →
      st.capRef = some (ref, refRead, tgtLat) →
      (w.speaker r).asked b - w.source.capture ref ≤ L_ref →
      (w.speaker r).out k - w.captured x
        ≤ L_ref + Real.exp maxClockLogRate * (up.base.maxLat + knobs.ageSlack)
          + depMaxLeadBlock dep := by
  intro w σ up st hk hb he hplay href hfresh
  set cfg := UnifiedConfig.ofDeployment dep
  set now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  set blk := (w.speaker r).block b
  set guard := unifiedAskedGuard dep lookahead c u knobs (w.host r) st now
  set tg := unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r blk
    ((w.speaker r).reported b)
  rw [plays_eq_at_asked_step σ w lookahead hk hb he] at hplay
  split_ifs at hplay with hask
  have hmem := (mem_block_iff (w.speaker r) b k).mp hk
  have hact : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
      ++ [Event.mk now (.asked r blk ((w.speaker r).reported b))])).plays k
      = playAt (playBlock up.base guard tg (st.lastPlayed r) (st.lqr r) blk).2.2 k := by
    change playAt (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
      (((σ.states w lookahead n).views (w.host r)
        ++ [Event.mk now (.asked r blk ((w.speaker r).reported b))]).map toHostEvent)).2.plays k = _
    rw [List.map_append, List.map_singleton, runUnifiedHostStep_append_ctrl]
    have hstep_pl : (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
        ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays
        = (playBlock up.base guard tg (st.lastPlayed r) (st.lqr r) blk).2.2 := by
      unfold unifiedStepHost; dsimp only; cases st.ticking <;>
        simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked, guard,
          tg, unifiedAskedTarget,
          show ∀ t, unifiedOffsetFromSender cfg (w.host r)
            { st with ticking := false, epochStart := now } t
            = unifiedOffsetFromSender cfg (w.host r) st t from fun _ => rfl] <;>
        (apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2); congr 1)
    change playAt (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
      ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays k = _
    rw [hstep_pl]
  rw [hact] at hplay
  have hpb := playBlock_playAt_eq_of_guard up.base guard tg (st.lastPlayed r) (st.lqr r)
    (s := (w.speaker r).first b) (m := (w.speaker r).first (b + 1) - (w.speaker r).first b)
    hmem.1 (by omega)
  change playable lookahead ((σ.states w lookahead n).held (w.host r))
    (playAt (playBlock up.base guard tg (st.lastPlayed r) (st.lqr r)
      (List.range' ((w.speaker r).first b) ((w.speaker r).first (b + 1)
        - (w.speaker r).first b))).2.2 k) = some x at hplay
  rw [hpb] at hplay
  split_ifs at hplay with hg
  · unfold playable at hplay
    dsimp only at hplay
    split_ifs at hplay with hpl
    simp only [Option.some.injEq] at hplay; subst hplay
    set x0 := (playSampleCand up.base (tg k) k (playBlockPreState up.base guard tg
        (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k)).1
    have hx0 : 0 ≤ x0 := hpl.1
    have hage : (ref : ℝ) ≤ x0 + (up.base.maxLat + knobs.ageSlack) * dep.rate := by
      dsimp only [guard, unifiedAskedGuard] at hg
      simp only [Bool.and_eq_true] at hg
      have ha := hg.1.2
      unfold unifiedAgeBounded at ha; rw [href] at ha
      simp only [decide_eq_true_eq] at ha; exact ha.1
    have hcap_diff : w.source.capture ref - w.captured x0
        ≤ Real.exp maxClockLogRate * (up.base.maxLat + knobs.ageSlack) := by
      have hcap_ref : w.captured (ref : ℝ) = w.source.capture ref := by
        unfold World.captured; simp
      rw [← hcap_ref]
      by_cases hxr : x0 ≤ (ref : ℝ)
      · have hb := (unifiedWorld_captured_sub_bounds dep p hx0 hxr).2
        have h1 : ((ref : ℝ) - x0) / dep.rate ≤ up.base.maxLat + knobs.ageSlack :=
          (div_le_iff₀ dep.rate_pos).mpr (by linarith)
        exact hb.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      · push Not at hxr
        have hb := (unifiedWorld_captured_sub_bounds dep p (Nat.cast_nonneg ref) hxr.le).1
        have hnn1 : 0 ≤ Real.exp (-maxClockLogRate) * ((x0 - (ref : ℝ)) / dep.rate) :=
          mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) dep.rate_pos.le)
        have hnn2 : 0 ≤ Real.exp maxClockLogRate * (up.base.maxLat + knobs.ageSlack) := by
          have hm_nn : 0 ≤ up.base.maxLat := hkv.maxLat_nonneg
          have has_nn : 0 ≤ knobs.ageSlack := hkv.ageSlack_nonneg
          positivity
        linarith
    have hout_ask : (w.speaker r).out k - (w.speaker r).asked b ≤ depMaxLeadBlock dep :=
      unifiedWorld_out_sub_asked_le_ctrl dep p r b k hk
    linarith
  · cases hplay

/-- **Fresh-`capRef` frame-latency bound (`unifiedSolution_frame_latency_le_of_fresh_capRef`):**
whenever speaker `r` plays frame `n` with latency `l`, and at the asked step `nBlk` of the covering
block `b = k / B_out` the host has `st.capRef = some (ref, refRead, tgtLat)` with
`(w.speaker r).asked b - w.source.capture ref ≤ L_ref`, we have
`l ≤ L_ref + exp κ * (maxLat + 1) + depMaxLeadBlock dep + 3 * exp κ / dep.rate`. -/
theorem unifiedSolution_frame_latency_le_of_fresh_capRef [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (n : ℕ) {l L_ref : ℝ} :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u knobs
    let up := paramsOfDeployment dep lookahead c u knobs
    w.latency (σ.plays w lookahead) r n = some l →
      (∀ b k, k ∈ (w.speaker r).block b → Covers (σ.plays w lookahead r) k n →
        ∀ nBlk, (σ.states w lookahead nBlk).askedNext r = b →
          earliest ((σ.states w lookahead nBlk).toState.key w)
            ((σ.states w lookahead nBlk).toState.due) = some (.asked r b) →
          ∃ ref refRead tgtLat,
            (unifiedHostStateAt dep lookahead c u knobs w lookahead
              (w.host r) nBlk).capRef = some (ref, refRead, tgtLat)
            ∧ (w.speaker r).asked b - w.source.capture ref ≤ L_ref) →
      l ≤ L_ref + Real.exp maxClockLogRate * (up.base.maxLat + knobs.ageSlack) + depMaxLeadBlock dep
          + 3 * Real.exp maxClockLogRate / dep.rate := by
  intro w σ up hl hfresh
  set Bs := dep.devBlockSize (some (dep.device r))
  obtain ⟨k, x, hcov, hx, hdiff⟩ := unifiedWorld_latency_sub_sampleLag_le dep p
    (fun r' k' x' h' => codedSolution_plays_nonneg σ w lookahead r' k' h') r n hl
  set b := k / Bs
  have hBs_pos : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hkb : k ∈ (w.speaker r).block b := by
    rw [mem_block_iff]
    change b * Bs ≤ k ∧ k < (b + 1) * Bs
    exact ⟨Nat.div_mul_le_self k Bs, by
      have := Nat.lt_div_mul_add hBs_pos (a := k); rw [Nat.succ_mul]; omega⟩
  obtain ⟨nBlk, hb, he⟩ := unifiedSolution_exists_asked_step dep lookahead c u hk p r b
  obtain ⟨ref, refRead, tgtLat, href, hfr⟩ := hfresh b k hkb hcov nBlk hb he
  have hlag := unifiedSolution_sampleLag_le_of_fresh_capRef dep lookahead c hu0 hk p
    hkb hb he hx href hfr
  linarith [(abs_le.mp hdiff).2]

/-- Every playback block `b` of speaker `r` covers at most `2 * B_out` source frames `n`! -/
theorem block_covered_frames_card_le (plays : ℕ → Option ℝ) (Bs b : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ∃ k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs), Covers plays k n) :
    S.card ≤ 2 * Bs := by
  have hcov : S ⊆ (Finset.Ico (b * Bs) ((b + 1) * Bs)).biUnion fun k =>
      match plays k with
      | some x => {⌈x⌉₊, ⌈x⌉₊ + 1}
      | none => ∅ := by
    intro n hn
    obtain ⟨k, hk, ⟨x, y, hx, _, _, hy2, hxn, hny⟩⟩ := hS n hn
    rw [Finset.mem_biUnion]; refine ⟨k, hk, ?_⟩
    rw [hx]; dsimp only
    have hlo : ⌈x⌉₊ ≤ n := Nat.ceil_le.mpr hxn
    have hlt_x : (n : ℝ) < x + 2 := lt_of_le_of_lt hny hy2
    have hhi : n < ⌈x⌉₊ + 2 := by
      have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have : (n : ℝ) < ((⌈x⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  calc S.card ≤ ((Finset.Ico (b * Bs) ((b + 1) * Bs)).biUnion fun k =>
          match plays k with | some x => {⌈x⌉₊, ⌈x⌉₊ + 1} | none => ∅).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs),
          (match plays k with | some x => ({⌈x⌉₊, ⌈x⌉₊ + 1} : Finset ℕ) | none => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Ico (b * Bs) ((b + 1) * Bs), 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        cases plays k with
        | none => simp
        | some x => exact Finset.card_le_two
    _ = 2 * Bs := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.succ_mul, Nat.add_sub_cancel_left,
          mul_comm]

end SlopeAndBlockDiscontinuities

/-! ## Section 2: Pathwise Cox Busy-Time & Even/Odd Round-Max Theorems -/

section PathwiseCox

/-- For any monotone function `X : ℝ → ℝ` with `IsBacklog X s (backlog X s)` and
`IsBacklog X t (backlog X t)` (`s ≤ t`), `backlog X t ≤ backlog X s + (X t - X s)`. -/
theorem backlog_le_add_inc {X : ℝ → ℝ} (hmono : Monotone X) {s t : ℝ} (hst : s ≤ t)
    (hs : IsBacklog X s (backlog X s)) (ht : IsBacklog X t (backlog X t)) :
    backlog X t ≤ backlog X s + (X t - X s) := by
  have hs_nn : 0 ≤ backlog X s := by
    have h0 : X s - X s - (s - s) ∈ {x | ∃ u ≤ s, x = X s - X u - (s - u)} := ⟨s, le_rfl, rfl⟩
    have := hs.1 h0; linarith
  refine ht.2 ?_
  rintro x ⟨u, hut, rfl⟩
  by_cases hus : u ≤ s
  · have hu_le : X s - X u - (s - u) ≤ backlog X s := hs.1 ⟨u, hus, rfl⟩
    linarith
  · push Not at hus
    have hXu : X s ≤ X u := hmono hus.le
    linarith

/-- Whenever `s ≤ t` and `t - s ≤ backlog X s`, the backlog drains by at least `t - s`:
`backlog X t ≤ backlog X s + (X t - X s) - (t - s)`. -/
theorem backlog_le_drain_of_le_backlog {X : ℝ → ℝ} (hmono : Monotone X) {s t : ℝ} (_hst : s ≤ t)
    (hdrain : t - s ≤ backlog X s)
    (hs : IsBacklog X s (backlog X s)) (ht : IsBacklog X t (backlog X t)) :
    backlog X t ≤ backlog X s + (X t - X s) - (t - s) := by
  refine ht.2 ?_
  rintro x ⟨u, hut, rfl⟩
  by_cases hus : u ≤ s
  · have hu_le : X s - X u - (s - u) ≤ backlog X s := hs.1 ⟨u, hus, rfl⟩
    linarith
  · push Not at hus
    have hXu : X s ≤ X u := hmono hus.le
    linarith

/-- Whenever `s ≤ t`, `X t = X s` (no jump in `(s, t]`), and `0 < backlog X t`, the backlog
strictly drains across `[s, t]`: `backlog X t ≤ backlog X s - (t - s)`. -/
theorem backlog_le_sub_of_eq_of_pos {X : ℝ → ℝ} (hmono : Monotone X) {s t : ℝ} (_hst : s ≤ t)
    (hXeq : X t = X s) (hpos : 0 < backlog X t)
    (hs : IsBacklog X s (backlog X s)) (ht : IsBacklog X t (backlog X t)) :
    backlog X t ≤ backlog X s - (t - s) := by
  by_contra hlt; push Not at hlt
  have hmem_gt : ∃ u ≤ t, backlog X s - (t - s) < X t - X u - (t - u)
      ∧ 0 < X t - X u - (t - u) := by
    set thr := max 0 (backlog X s - (t - s))
    have hthr_lt : thr < backlog X t := max_lt hpos hlt
    by_contra hnone; push Not at hnone
    have hub : backlog X t ≤ thr := ht.2 fun x hx => by
      rcases hx with ⟨u, hut, rfl⟩
      by_contra hgt; push Not at hgt
      have h1 : 0 < X t - X u - (t - u) := lt_of_le_of_lt (le_max_left _ _) hgt
      have h2 : backlog X s - (t - s) < X t - X u - (t - u) :=
        lt_of_le_of_lt (le_max_right _ _) hgt
      exact absurd h1 (not_lt.mpr (hnone u hut h2))
    linarith
  obtain ⟨u, hut, hgt1, hgt0⟩ := hmem_gt
  by_cases hus : u ≤ s
  · have hu_le : X s - X u - (s - u) ≤ backlog X s := hs.1 ⟨u, hus, rfl⟩
    linarith
  · push Not at hus
    have hXu : X t ≤ X u := hXeq ▸ hmono hus.le
    linarith

/-- **Pathwise grid busy-time theorem (`pathwise_grid_backlog_pos_card_le`):**
for ANY monotone function `X : ℝ → ℝ` with `IsBacklog X (t j) (backlog X (t j))` along a sequence
`t : ℕ → ℝ` spaced by at least `Δt > 0` (`t j + Δt ≤ t (j + 1)`), the number of indices
`j ≤ N` with `0 < backlog X (t j)` is bounded by
`1 + (backlog X (t 0) + (X (t N) - X (t 0))) / Δt + #{j < N | X (t j) < X (t (j + 1))}`! -/
theorem pathwise_grid_backlog_pos_card_le {X : ℝ → ℝ} (hmono : Monotone X)
    {t : ℕ → ℝ} {Δt : ℝ} (hΔ : 0 < Δt) (ht_step : ∀ j, t j + Δt ≤ t (j + 1))
    (hbl : ∀ j, IsBacklog X (t j) (backlog X (t j))) (N : ℕ) :
    (((Finset.range (N + 1)).filter fun j => 0 < backlog X (t j)).card : ℝ)
      ≤ 1 + (backlog X (t 0) + (X (t N) - X (t 0))) / Δt
        + (((Finset.range N).filter fun j => X (t j) < X (t (j + 1))).card : ℝ) := by
  have hbl_nn : ∀ j, 0 ≤ backlog X (t j) := fun j => by
    have h0 := (hbl j).1 ⟨t j, le_rfl, rfl⟩; linarith
  have ht_le : ∀ j, t j ≤ t (j + 1) := fun j => by linarith [ht_step j]
  set QuietPos := (Finset.range N).filter fun j =>
    0 < backlog X (t (j + 1)) ∧ X (t (j + 1)) = X (t j)
  set Jumped := (Finset.range N).filter fun j => X (t j) < X (t (j + 1))
  have htel_step : ∀ j ∈ Finset.range N,
      backlog X (t (j + 1)) - backlog X (t j)
        + (if j ∈ QuietPos then Δt else 0) ≤ X (t (j + 1)) - X (t j) := fun j hj => by
    by_cases hq : j ∈ QuietPos
    · rw [ite_eq_left hq]
      have hqp := (Finset.mem_filter.mp hq).2
      have hdr := backlog_le_sub_of_eq_of_pos hmono (ht_le j) hqp.2 hqp.1 (hbl j) (hbl (j + 1))
      linarith [ht_step j]
    · rw [ite_eq_right hq, add_zero]
      have hinc := backlog_le_add_inc hmono (ht_le j) (hbl j) (hbl (j + 1))
      linarith
  have hsum := Finset.sum_le_sum htel_step
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j => backlog X (t j)),
    Finset.sum_range_sub (fun j => X (t j)), Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul] at hsum
  have hqp_le : (QuietPos.card : ℝ) ≤ (backlog X (t 0) + (X (t N) - X (t 0))) / Δt := by
    rw [le_div_iff₀ hΔ]; linarith [hbl_nn N]
  have hcov : ((Finset.range (N + 1)).filter fun j => 0 < backlog X (t j))
      ⊆ ({0} : Finset ℕ) ∪ (QuietPos.image Nat.succ ∪ Jumped.image Nat.succ) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    cases j with
    | zero => exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
    | succ k =>
        refine Finset.mem_union_right _ ?_
        have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rcases eq_or_lt_of_le (hmono (ht_le k)) with heq | hlt
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkN, hj.2, heq.symm⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkN, hlt⟩, rfl⟩)
  have hcard_nat : ((Finset.range (N + 1)).filter fun j => 0 < backlog X (t j)).card
      ≤ 1 + QuietPos.card + Jumped.card := by
    calc ((Finset.range (N + 1)).filter fun j => 0 < backlog X (t j)).card
        ≤ (({0} : Finset ℕ) ∪ (QuietPos.image Nat.succ ∪ Jumped.image Nat.succ)).card :=
          Finset.card_le_card hcov
      _ ≤ ({0} : Finset ℕ).card + (QuietPos.image Nat.succ ∪ Jumped.image Nat.succ).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + ((QuietPos.image Nat.succ).card + (Jumped.image Nat.succ).card) := by
          simp only [Finset.card_singleton]; gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + (QuietPos.card + Jumped.card) :=
          add_le_add le_rfl (add_le_add Finset.card_image_le Finset.card_image_le)
      _ = 1 + QuietPos.card + Jumped.card := by omega
  have hcard_r : (((Finset.range (N + 1)).filter fun j => 0 < backlog X (t j)).card : ℝ)
      ≤ 1 + (QuietPos.card : ℝ) + (Jumped.card : ℝ) := by exact_mod_cast hcard_nat
  linarith

/-- **Pathwise disjoint busy-interval sum theorem (`pathwise_disjoint_busy_sum_le`):**
if `a k ≤ b k ≤ a (k + 1)` lie in `[t0, U]` and each interval satisfies
`b k - a k ≤ backlog X (a k)`, then `∑ k < K, (b k - a k) ≤ backlog X t0 + (X U - X t0)`. -/
theorem pathwise_disjoint_busy_sum_le {X : ℝ → ℝ} (hmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t)) {t0 U : ℝ} (ht0U : t0 ≤ U)
    {K : ℕ} {a b : ℕ → ℝ}
    (hab : ∀ k < K, a k ≤ b k)
    (hlo : ∀ k < K, t0 ≤ a k)
    (hhi : ∀ k < K, b k ≤ U)
    (hsep : ∀ k, k + 1 < K → b k ≤ a (k + 1))
    (hbusy : ∀ k < K, b k - a k ≤ backlog X (a k)) :
    (∑ k ∈ Finset.range K, (b k - a k)) ≤ backlog X t0 + (X U - X t0) := by
  have hbl_nn : ∀ t, 0 ≤ backlog X t := fun t => by
    have h0 := (hbl t).1 ⟨t, le_rfl, rfl⟩; linarith
  cases K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith [hbl_nn t0, hmono ht0U]
  | succ m =>
      have haux : ∀ n (hn : n ≤ m),
          (∑ k ∈ Finset.range (n + 1), (b k - a k)) + backlog X (b n)
            ≤ backlog X t0 + (X (b n) - X t0) := by
        intro n hn; induction n with
        | zero =>
            simp only [zero_add, Finset.range_one, Finset.sum_singleton]
            have h1 := backlog_le_add_inc hmono (hlo 0 (by omega)) (hbl t0) (hbl (a 0))
            have h2 := backlog_le_drain_of_le_backlog hmono (hab 0 (by omega)) (hbusy 0 (by omega))
              (hbl (a 0)) (hbl (b 0))
            linarith
        | succ d ihd =>
            rw [Finset.sum_range_succ]
            have hih := ihd (by omega)
            have hgap := backlog_le_add_inc hmono (hsep d (by omega)) (hbl (b d)) (hbl (a (d + 1)))
            have hdr := backlog_le_drain_of_le_backlog hmono (hab (d + 1) (by omega))
              (hbusy (d + 1) (by omega)) (hbl (a (d + 1))) (hbl (b (d + 1)))
            linarith
      have hm := haux m le_rfl
      have hX_le : X (b m) ≤ X U := hmono (hhi m (by omega))
      linarith [hbl_nn (b m)]

/-- **Pathwise even/odd round-max theorem (`pathwise_sum_round_max_le`):**
for ANY monotone function `X : ℝ → ℝ` with `IsBacklog X t (backlog X t)`, any round length
`T_r > 0`, any cap `0 ≤ H_cap ≤ T_r`, and any choice of sample points
`t_m ∈ [m * T_r, (m + 1) * T_r]`,
`∑ m < M, min H_cap (backlog X (t_m)) ≤ 2 * (backlog X 0 + (X ((M + 1) * T_r) - X 0))`! -/
theorem pathwise_sum_round_max_le {X : ℝ → ℝ} (hmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t)) {T_r H_cap : ℝ} (hTr : 0 < T_r)
    (hH0 : 0 ≤ H_cap) (hH_le : H_cap ≤ T_r) {M : ℕ} {t : ℕ → ℝ}
    (ht_lo : ∀ m < M, (m : ℝ) * T_r ≤ t m)
    (ht_hi : ∀ m < M, t m ≤ ((m + 1 : ℕ) : ℝ) * T_r) :
    (∑ m ∈ Finset.range M, min H_cap (backlog X (t m)))
      ≤ 2 * (backlog X 0 + (X (((M + 1 : ℕ) : ℝ) * T_r) - X 0)) := by
  have hbl_nn : ∀ u, 0 ≤ backlog X u := fun u => by
    have h0 := (hbl u).1 ⟨u, le_rfl, rfl⟩; linarith
  set U : ℝ := ((M + 1 : ℕ) : ℝ) * T_r
  have h0U : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) hTr.le
  have hparity : ∀ p : ℕ, p ≤ 1 →
      let Kp := (M + 1 - p) / 2
      (∑ k ∈ Finset.range Kp, min H_cap (backlog X (t (2 * k + p))))
        ≤ backlog X 0 + (X U - X 0) := fun p hp => by
    dsimp only
    let a : ℕ → ℝ := fun k => t (2 * k + p)
    let b : ℕ → ℝ := fun k => t (2 * k + p) + min H_cap (backlog X (t (2 * k + p)))
    have heq : (∑ k ∈ Finset.range ((M + 1 - p) / 2), min H_cap (backlog X (t (2 * k + p))))
        = ∑ k ∈ Finset.range ((M + 1 - p) / 2), (b k - a k) :=
      Finset.sum_congr rfl fun k _ => by dsimp only [a, b]; ring
    rw [heq]
    refine pathwise_disjoint_busy_sum_le hmono hbl h0U
      (fun k hk => by
        dsimp only [a, b]
        linarith [le_min hH0 (hbl_nn (t (2 * k + p)))])
      (fun k hk => by
        dsimp only [a]
        have hlt : 2 * k + p < M := by omega
        exact le_trans (mul_nonneg (Nat.cast_nonneg _) hTr.le) (ht_lo _ hlt))
      (fun k hk => by
        dsimp only [b, U]
        have hlt : 2 * k + p < M := by omega
        have h1 := ht_hi (2 * k + p) hlt
        have h2 : min H_cap (backlog X (t (2 * k + p))) ≤ T_r := le_trans (min_le_left _ _) hH_le
        have h3 : (((2 * k + p + 1 : ℕ) : ℝ) + 1) ≤ ((M + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * k + p + 2 ≤ M + 1 by omega)
        nlinarith)
      (fun k hk => by
        dsimp only [a, b]
        have hlt1 : 2 * k + p < M := by omega
        have hlt2 : 2 * (k + 1) + p < M := by omega
        have h1 := ht_hi (2 * k + p) hlt1
        have h2 := ht_lo (2 * (k + 1) + p) hlt2
        have h3 : min H_cap (backlog X (t (2 * k + p))) ≤ T_r := le_trans (min_le_left _ _) hH_le
        have h4 : (((2 * k + p + 1 : ℕ) : ℝ) + 1) = ((2 * (k + 1) + p : ℕ) : ℝ) := by
          push_cast; ring
        nlinarith)
      (fun k hk => by
        dsimp only [a, b]; linarith [min_le_right H_cap (backlog X (t (2 * k + p)))])
  have heven := hparity 0 (by omega)
  have hodd := hparity 1 (by omega)
  have hsplit_sum : ∀ (f : ℕ → ℝ) (n : ℕ),
      (∑ m ∈ Finset.range n, f m)
        = (∑ k ∈ Finset.range ((n + 1) / 2), f (2 * k))
          + (∑ k ∈ Finset.range (n / 2), f (2 * k + 1)) := by
    intro f n; induction n with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show (r + r + 1 + 1) / 2 = r + 1 by omega, show (r + r + 1) / 2 = r by omega,
            show (r + r) / 2 = r by omega, Finset.sum_range_succ, show 2 * r = r + r by omega]
          ring
        · rw [show (2 * r + 1 + 1 + 1) / 2 = r + 1 by omega,
            show (2 * r + 1 + 1) / 2 = r + 1 by omega,
            show (2 * r + 1) / 2 = r by omega]
          rw [Finset.sum_range_succ (fun k => f (2 * k + 1)) r]
          ring
  have hsum_eq := hsplit_sum (fun m => min H_cap (backlog X (t m))) M
  simp only [Nat.sub_zero, add_zero] at heven
  simp only [Nat.add_sub_cancel] at hodd
  linarith

end PathwiseCox

end Unisono.Solutions.Adaptive.Unified
