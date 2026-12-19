/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedGapRunBridge
public import Unisono.Solutions.Adaptive.LaneRoom
public import Unisono.Solutions.Adaptive.AlgorithmDeviceFilter

/-!
# Unconditional Run-Level Invariants for Closed-Loop Multi-Host `unifiedSolution`

Establishes the deterministic, host-agnostic run-level invariants along `unifiedSolution.states`
on ANY finite deployment `dep : Deployment H R` (local, remote, multi-host, or hybrid) with ZERO
environment-parameter leakage:

1. **Timer-grid cadence & unconditional lane-budget room (`Section 1`):**
   - `unifiedWorld_clock_timeAt_some`: every host clock reading on `UnifiedWorld` has an exact
     preimage `Clock.timeAt`.
   - `unified_timer_grid_run`: at every step `n` and host `h`, every `.timer` event in `views h`
     lies on strictly increasing integer multiples `m * p.tick`, and once `views h ≠ []`, there
     is a unique pending timer for `h` at `m_next * p.tick` strictly above all past timers.
   - `unified_exists_timer_step_in_window`: once host `h` handles any event, a `.timer` event
     fires on `h` in every `[t, t + p.tick * exp κ]` window.
   - `unifiedHostStateAt_timer_lane_room`: unconditional budget-room theorem under
     `RealisticDeployContract` proving `.ping`, `.pong`, and non-sender `.report` (for
     `|peers h| ≤ 2`) NEVER drop a packet to rate gating!
2. **Unconditional `BlockAlignedHeld` & local-in-time `InHeld` no-eviction (`Section 2`):**
   - `BlockAlignedHeld B ranges`: every held interval is strictly sorted and block-aligned
     (`B ∣ iv.1 ∧ B ∣ (iv.2 + 1)`).
   - `insertHeld_strictlySorted`, `insertHeld_hi_lt`, `blockAligned_tail_length_le`,
     `inHeld_drop_of_blockAligned`, `foldl_insertHeld_block_aligned`, `blockAlignedHeld_drop`:
     local-in-time no-eviction primitives ensuring any recent block survives `addHeld` trim.
3. **Host-agnostic device rings & deterministic ERM bounds (`Section 3`):**
   - `unifiedHostStateAt_devRings_exact`: exact `capCount`, `capRing`, `outCount r`, `outRing r`
     on ANY host `dep.host r` (local OR remote!).
   - `chooseWindowExcess_eq_zero_of_all_zero`: deterministic zero-excess ERM guarantee.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld
  (clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd)
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-! ## Section 1: Timer-grid cadence & unconditional lane-budget room -/

section TimerGridAndLaneRoom

variable [DecidableEq H]

/-- Every host clock on `UnifiedWorld` is surjective, so `Clock.timeAt c` is always `some t`. -/
theorem unifiedWorld_clock_timeAt_some (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    (c : ℝ) : ∃ t : Time, ((unifiedWorld dep p).clock h).timeAt c = some t
      ∧ ((unifiedWorld dep p).clock h).read t = c := by
  have hreg := extractRegular p.1 p.2
  have hcont := PathSample.continuous_hostLogRateAt (extractHyper p.1) (extractDyn p.2) hreg h
  have hbdd := PathSample.abs_hostLogRateAt_le (extractHyper p.1) (extractDyn p.2) h
  have hsurj := clockAdvance_surjective hcont (clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
    (clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  set off := PathSample.hostOffsetScale (extractHyper p.1) h * (extractDyn p.2) (.hostOffsetG h)
  obtain ⟨t, ht⟩ := hsurj (c - off)
  have hread : ((unifiedWorld dep p).clock h).read t = c := by
    change off + clockAdvance _ t = c
    rw [ht]; ring
  have hex : ∃ s, ((unifiedWorld dep p).clock h).read s = c := ⟨t, hread⟩
  classical
  have hta : ((unifiedWorld dep p).clock h).timeAt c = some (Classical.choose hex) := by
    unfold Clock.timeAt; rw [dite_eq_left hex]
  exact ⟨Classical.choose hex, hta, Classical.choose_spec hex⟩

/-- Structural timer-grid invariant for host `h` at state `(timers, views)`. -/
structure UnifiedTimerGrid (w : World H R) (h : H) (tick : ℝ)
    (timers : List (Timer H)) (views : H → List (Event H R (Msg H R ℝ × CodedSend))) : Prop where
  view_mult : ∀ e ∈ views h, isTimerEvent e = true → ∃ m : ℤ, e.reading = (m : ℝ) * tick
  view_strict : ((views h).filter isTimerEvent).Pairwise (fun a b => a.reading < b.reading)
  nil_no_timer : views h = [] → timers.countP (fun v => decide (v.host = h)) = 0
  nonnil_unique : views h ≠ [] →
    timers.countP (fun v => decide (v.host = h)) = 1
      ∧ ∀ tm ∈ timers, tm.host = h →
          (∃ m : ℤ, (w.clock h).read tm.time = (m : ℝ) * tick)
            ∧ ∀ e ∈ views h, isTimerEvent e = true → e.reading < (w.clock h).read tm.time

private theorem nextTimer_gt_real {tick x : ℝ} (htick : 0 < tick) :
    x < nextTimer Int.floor tick x := by
  unfold nextTimer
  have h1 := Int.lt_floor_add_one (x / tick)
  have h2 := mul_lt_mul_of_pos_right h1 htick
  rw [div_mul_cancel₀ _ htick.ne'] at h2
  push_cast; exact h2

private theorem nextTimer_le_add_tick {tick x : ℝ} (htick : 0 < tick) :
    nextTimer Int.floor tick x ≤ x + tick := by
  unfold nextTimer
  have h1 := Int.floor_le (x / tick)
  have h2 := mul_le_mul_of_nonneg_right h1 htick.le
  rw [div_mul_cancel₀ _ htick.ne'] at h2
  push_cast; linarith

private theorem unifiedStepHost_preserves_ticking_pre (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    let st0 := if st.ticking then st else { st with epochStart := e.reading }
    (match e.obs with
      | .handed frames rep => unifiedStepHanded cfg up h st0 e.reading frames rep
      | .asked r outs rep => unifiedStepAsked Nat.floor cfg up h st0 e.reading r outs rep
      | .received o m b s => unifiedStepReceived cfg up h st0 e.reading o m b s
      | .timer => unifiedStepTimer cfg up h st0 e.reading).state.ticking = st.ticking := by
  intro st0
  have h0 : st0.ticking = st.ticking := by dsimp only [st0]; split_ifs <;> rfl
  cases e.obs with
  | handed _ _ => simpa [unifiedStepHanded] using h0
  | asked _ _ _ => simpa [unifiedStepAsked] using h0
  | timer => dsimp only; unfold unifiedStepTimer; dsimp only; split_ifs <;> exact h0
  | received _ m _ _ =>
      dsimp only; unfold unifiedStepReceived; dsimp only; cases m with
      | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact h0
      | pong _ _ _ =>
          dsimp only; unfold unifiedReceivePong; dsimp only
          by_cases hh : h = cfg.sender
          · simp only [hh, ↓reduceIte]
            cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base _ _ <;> exact h0
          · simp only [hh, ↓reduceIte]; split_ifs <;> exact h0
      | sync _ =>
          dsimp only; split_ifs; · exact h0
          · unfold unifiedApplySync; dsimp only; split_ifs <;> exact h0
      | audio _ _ _ _ _ _ =>
          dsimp only; split_ifs; · exact h0
          · unfold unifiedReceiveAudio unifiedApplySync; dsimp only; split_ifs <;> exact h0
      | feedback _ _ _ =>
          dsimp only; split_ifs
          · unfold unifiedReceiveFeedback; exact h0
          · exact h0

private theorem unifiedStepHost_timers_eq (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    (unifiedStepHost Nat.floor Int.floor cfg up h st e).2.timers
      = if ((match e.obs with | .timer => true | _ => false) || !st.ticking)
        then [nextTimer Int.floor up.base.tick e.reading] else [] := by
  have htick := unifiedStepHost_preserves_ticking_pre cfg up h st e
  unfold unifiedStepHost
  dsimp +zetaHave only
  cases hobs : e.obs with
  | handed f r => rw [hobs] at htick; dsimp only at htick; rw [htick]
  | asked r o rep => rw [hobs] at htick; dsimp only at htick; rw [htick]
  | received orig m b s => rw [hobs] at htick; dsimp only at htick; rw [htick]
  | timer => rw [hobs] at htick; dsimp only at htick; rw [htick]

private theorem unifiedSolution_timers_at_append (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (h : H)
    (view : List (Event H R (Msg H R ℝ × CodedSend)))
    (e : Event H R (Msg H R ℝ × CodedSend)) :
    let σ := unifiedSolution dep lookahead c u knobs
    let up := paramsOfDeployment dep lookahead c u knobs
    (σ h (view ++ [e])).timers
      = if isTimerEvent e = true ∨ view = []
        then [nextTimer Int.floor up.base.tick e.reading] else [] := by
  intro σ up
  set cfg := UnifiedConfig.ofDeployment dep
  change (runUnifiedHostStep Nat.floor Int.floor cfg up h
    ((view ++ [e]).map toHostEvent)).2.timers = _
  rw [List.map_append, List.map_singleton]
  unfold runUnifiedHostStep
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set stv : UnifiedState H R ℝ :=
    (List.foldl (fun acc x => unifiedStepHost Nat.floor Int.floor cfg up h acc.1 x)
      (UnifiedState.init up.knobs.latGrid, ⟨[], [], []⟩) (view.map toHostEvent)).1
  have htick_eq : stv.ticking = !view.isEmpty := by
    dsimp only [stv]
    induction view using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x _ =>
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        unfold unifiedStepHost; simp
  have hobs_tm : (match (toHostEvent e).obs with | .timer => true | _ => false)
      = isTimerEvent e := by
    rcases e with ⟨_, obs⟩; cases obs <;> rfl
  rw [unifiedStepHost_timers_eq, hobs_tm, htick_eq]
  cases view with
  | nil => simp [toHostEvent]
  | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.not_false, Bool.not_true, Bool.or_false,
        List.cons_ne_nil, or_false]
      cases isTimerEvent e <;> simp [toHostEvent]

private theorem pairwise_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {x : α}
    (hl : l.Pairwise R) (hx : ∀ y ∈ l, R y x) : (l ++ [x]).Pairwise R :=
  List.pairwise_append.mpr ⟨hl, List.pairwise_singleton R x, fun y hy _ hz => by
    rw [List.mem_singleton.mp hz]; exact hx y hy⟩

private theorem unified_timer_grid_handle (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (h h' : H) (t : Time) (obs : Observation H R (Msg H R ℝ × CodedSend))
    {cs cs₁ : CodedState H R (Msg H R ℝ)}
    (ih : UnifiedTimerGrid (unifiedWorld dep p) h
      (paramsOfDeployment dep lookahead c u knobs).base.tick cs.timers cs.views)
    (hv : cs₁.views = cs.views) (hsub : cs₁.timers.Sublist cs.timers)
    (hfire : isTimerEvent ⟨((unifiedWorld dep p).clock h').read t, obs⟩ = true → h' = h →
      ∃ tm ∈ cs.timers, tm.host = h ∧ tm.time = t
        ∧ cs₁.timers.countP (fun v => decide (v.host = h)) + 1
            = cs.timers.countP (fun v => decide (v.host = h)))
    (hkeepCnt : isTimerEvent ⟨((unifiedWorld dep p).clock h').read t, obs⟩ = false ∨ h' ≠ h →
      cs₁.timers.countP (fun v => decide (v.host = h))
        = cs.timers.countP (fun v => decide (v.host = h))) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u knobs
    UnifiedTimerGrid w h up.base.tick
      (cs₁.handle σ w la h' t obs).timers (cs₁.handle σ w la h' t obs).views := by
  intro σ w up
  have htick : 0 < up.base.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep)
      lookahead (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  rw [handle_timers_eq, handle_views_eq, hv]
  set ev : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h').read t, obs⟩
  have htm_act := unifiedSolution_timers_at_append dep lookahead c u knobs h'
    (cs.views h') ev
  set newT := (σ h' (cs.views h' ++ [ev])).timers.filterMap fun r =>
    if (w.clock h').read t < r then ((w.clock h').timeAt r).map fun u => (⟨u, h'⟩ : Timer H)
    else none
  by_cases hh : h' = h
  · subst hh
    obtain ⟨tNew, htNew_at, htNew_read⟩ := unifiedWorld_clock_timeAt_some dep p h'
      (nextTimer Int.floor up.base.tick ((w.clock h').read t))
    set tmNew : Timer H := ⟨tNew, h'⟩
    have hnt_eq : newT = if isTimerEvent ev = true ∨ cs.views h' = [] then [tmNew] else [] := by
      dsimp only [newT]; rw [htm_act]
      split_ifs with hc
      · simp only [List.filterMap_cons, List.filterMap_nil, ev]
        rw [ite_eq_left (nextTimer_gt_real htick)]
        change Option.toList (((w.clock h').timeAt
          (nextTimer Int.floor up.base.tick ((w.clock h').read t))).map
          fun u => (⟨u, h'⟩ : Timer H)) = [tmNew]
        rw [htNew_at]; rfl
      · rfl
    have htmNew_mult : ∃ m : ℤ, (w.clock h').read tmNew.time = (m : ℝ) * up.base.tick :=
      ⟨Int.floor ((w.clock h').read t / up.base.tick) + 1, by
        change (w.clock h').read tNew = _; rw [htNew_read]; unfold nextTimer; push_cast; rfl⟩
    by_cases hT' : isTimerEvent ev = true
    · obtain ⟨tm0, htm0, htm0h, htm0t, hcnt1⟩ := hfire hT' rfl
      have hne_old : cs.views h' ≠ [] := fun hnil => by
        have h0 := ih.nil_no_timer hnil
        have hpos : 0 < cs.timers.countP (fun v => decide (v.host = h')) :=
          List.countP_pos_iff.mpr ⟨tm0, htm0, by simpa using htm0h⟩
        omega
      obtain ⟨hcnt_old, htm_old⟩ := ih.nonnil_unique hne_old
      have hcs1_zero : cs₁.timers.countP (fun v => decide (v.host = h')) = 0 := by omega
      obtain ⟨htm0_mult, htm0_gt⟩ := htm_old tm0 htm0 htm0h
      rw [htm0t] at htm0_mult htm0_gt
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he hte; rw [Function.update_self] at he
        rcases List.mem_append.mp he with he1 | he2
        · exact ih.view_mult e he1 hte
        · rw [List.mem_singleton.mp he2]; exact htm0_mult
      · rw [Function.update_self, List.filter_append, List.filter_cons_of_pos hT', List.filter_nil]
        exact pairwise_append_singleton ih.view_strict fun y hy => by
          obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy; exact htm0_gt y hy1 hy2
      · rw [Function.update_self]; intro hnil; simp at hnil
      · intro _
        rw [hnt_eq, ite_eq_left (Or.inl hT'), List.countP_append, List.countP_singleton, hcs1_zero]
        refine ⟨by simp [tmNew], fun tm htm htmh => ?_⟩
        rcases List.mem_append.mp htm with h1 | h2
        · exfalso
          have : 0 < cs₁.timers.countP (fun v => decide (v.host = h')) :=
            List.countP_pos_iff.mpr ⟨tm, h1, by simpa using htmh⟩
          omega
        · rw [List.mem_singleton.mp h2]
          refine ⟨htmNew_mult, fun e he hte => ?_⟩
          rw [Function.update_self] at he
          rcases List.mem_append.mp he with he1 | he2
          · exact (htm0_gt e he1 hte).trans (htNew_read.symm ▸ nextTimer_gt_real htick)
          · rw [List.mem_singleton.mp he2]; exact htNew_read.symm ▸ nextTimer_gt_real htick
    · have hTf : isTimerEvent ev = false := Bool.eq_false_iff.mpr hT'
      have hcnt_same := hkeepCnt (Or.inl hTf)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he hte; rw [Function.update_self] at he
        rcases List.mem_append.mp he with he1 | he2
        · exact ih.view_mult e he1 hte
        · rw [List.mem_singleton.mp he2] at hte; simp [hTf] at hte
      · rw [Function.update_self, List.filter_append, List.filter_cons_of_neg hT',
          List.filter_nil, List.append_nil]; exact ih.view_strict
      · rw [Function.update_self]; intro hnil; simp at hnil
      · intro _
        by_cases hnil : cs.views h' = []
        · have h0 := ih.nil_no_timer hnil
          rw [hnt_eq, ite_eq_left (Or.inr hnil), List.countP_append, List.countP_singleton,
            hcnt_same, h0]
          refine ⟨by simp [tmNew], fun tm htm htmh => ?_⟩
          rcases List.mem_append.mp htm with h1 | h2
          · exfalso
            have : 0 < cs₁.timers.countP (fun v => decide (v.host = h')) :=
              List.countP_pos_iff.mpr ⟨tm, h1, by simpa using htmh⟩
            omega
          · rw [List.mem_singleton.mp h2]
            refine ⟨htmNew_mult, fun e he hte => ?_⟩
            rw [Function.update_self, hnil, List.nil_append, List.mem_singleton] at he
            rw [he] at hte; simp [hTf] at hte
        · obtain ⟨hcnt1, htm1⟩ := ih.nonnil_unique hnil
          rw [hnt_eq, ite_eq_right (by simp [hTf, hnil]), List.append_nil, hcnt_same, hcnt1]
          refine ⟨rfl, fun tm htm htmh => ?_⟩
          obtain ⟨hmult, hgt⟩ := htm1 tm (hsub.subset htm) htmh
          refine ⟨hmult, fun e he hte => ?_⟩
          rw [Function.update_self] at he
          rcases List.mem_append.mp he with he1 | he2
          · exact hgt e he1 hte
          · rw [List.mem_singleton.mp he2] at hte; simp [hTf] at hte
  · have hcnt_same := hkeepCnt (Or.inr hh)
    have hnt_cnt : newT.countP (fun v => decide (v.host = h)) = 0 :=
      List.countP_eq_zero.mpr fun v hv => by
        obtain ⟨_, -, hmap⟩ := List.mem_filterMap.mp hv
        split_ifs at hmap
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hmap
        simp [hh]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he; rw [Function.update_of_ne (Ne.symm hh)] at he; exact ih.view_mult e he
    · rw [Function.update_of_ne (Ne.symm hh)]; exact ih.view_strict
    · intro hnil; rw [Function.update_of_ne (Ne.symm hh)] at hnil
      rw [List.countP_append, hnt_cnt, Nat.add_zero, hcnt_same]; exact ih.nil_no_timer hnil
    · intro hne; rw [Function.update_of_ne (Ne.symm hh)] at hne
      obtain ⟨hc1, htm1⟩ := ih.nonnil_unique hne
      rw [List.countP_append, hnt_cnt, Nat.add_zero, hcnt_same]
      refine ⟨hc1, fun tm htm htmh => ?_⟩
      rcases List.mem_append.mp htm with h1 | h2
      · obtain ⟨hmult, hgt⟩ := htm1 tm (hsub.subset h1) htmh
        exact ⟨hmult, fun e he => by rw [Function.update_of_ne (Ne.symm hh)] at he; exact hgt e he⟩
      · exfalso
        have : 0 < newT.countP (fun v => decide (v.host = h)) :=
          List.countP_pos_iff.mpr ⟨tm, h2, by simpa using htmh⟩
        omega

/-- **Exact timer-grid invariant along every `UnifiedWorld` run of `unifiedSolution`**
(`unified_timer_grid_run`): holds at every step `n : ℕ` and every host `h : H`. -/
theorem unified_timer_grid_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (h : H) (n : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u knobs
    UnifiedTimerGrid w h up.base.tick (σ.states w la n).timers (σ.states w la n).views := by
  intro σ w up
  induction n with
  | zero =>
      exact ⟨fun _ hm => (List.not_mem_nil hm).elim, List.Pairwise.nil, fun _ => rfl,
        fun hne => absurd rfl hne⟩
  | succ k ih =>
      set cs := σ.states w la k
      obtain ⟨h', obs, hcase⟩ := step_eq_cases σ w la k
      rcases hcase with ⟨-, hev, -, hs⟩ | ⟨r, -, hev, -, -, -, hs⟩ | ⟨q, -, hev, -, hs⟩
        | ⟨q, tm, htm, huh, hut, hobs, hs⟩
      · rw [hs]
        exact unified_timer_grid_handle dep lookahead c u hk p la h h' _ obs ih rfl
          (List.Sublist.refl _) (fun hT' _ => absurd (hev.symm.trans hT') Bool.false_ne_true)
          (fun _ => rfl)
      · rw [hs]
        exact unified_timer_grid_handle dep lookahead c u hk p la h h' _ obs ih rfl
          (List.Sublist.refl _) (fun hT' _ => absurd (hev.symm.trans hT') Bool.false_ne_true)
          (fun _ => rfl)
      · rw [hs]
        exact unified_timer_grid_handle dep lookahead c u hk p la h h' _ obs ih rfl
          (List.Sublist.refl _) (fun hT' _ => absurd (hev.symm.trans hT') Bool.false_ne_true)
          (fun _ => rfl)
      · subst hobs; rw [hs]
        refine unified_timer_grid_handle dep lookahead c u hk p la h h' _ .timer ih rfl
          (List.eraseIdx_sublist _ _)
          (fun _ hh => ⟨tm, List.mem_of_getElem? htm, huh.trans hh, hut, ?_⟩)
          (fun hor => ?_)
        · have hce := countP_eraseIdx (fun v : Timer H => decide (v.host = h)) htm
          rwa [ite_eq_left (by simpa using huh.trans hh)] at hce
        · have hne : h' ≠ h := hor.resolve_left (by simp [isTimerEvent])
          have hce := countP_eraseIdx (fun v : Timer H => decide (v.host = h)) htm
          rw [ite_eq_right (by simpa [huh] using hne)] at hce; omega

private theorem views_ne_nil_mono {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (h : H) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (hne : (σ.states w la n₁).views h ≠ []) :
    (σ.states w la n₂).views h ≠ [] := by
  induction n₂, hle using Nat.le_induction with
  | base => exact hne
  | succ k _ ih =>
      obtain ⟨h₀, _, hv, -, -⟩ := states_succ_cases σ w la k
      rw [hv]; by_cases hh : h = h₀
      · subst hh; simp
      · rw [Function.update_of_ne hh]; exact ih

private theorem timer_time_ge_eventTime {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (m : ℕ) {tm : Timer H} (htm : tm ∈ (σ.states w la m).timers) :
    σ.eventTime w la m ≤ tm.time := by
  obtain ⟨q, hq, hqm⟩ := List.getElem_of_mem htm; set st := σ.states w la m
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  unfold CodedSolution.eventTime; rw [he]
  exact ((earliest_spec _ _ e he).2 (.timer q) (by
    unfold State.due; simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨q, hq, rfl⟩)).trans_eq (by
      unfold State.key; simp only [List.getElem?_eq_getElem hq, Option.map_some, Option.getD_some]
      exact congrArg Timer.time hqm)

private theorem pending_timer_read_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (h : H) (m : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u knobs
    ∀ tm ∈ (σ.states w la m).timers, tm.host = h →
      (w.clock h).read tm.time ≤ (w.clock h).read (σ.eventTime w la m) + up.base.tick := by
  intro σ w up
  have htick : 0 < up.base.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep)
      lookahead (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  induction m with
  | zero => intro _ hm; cases hm
  | succ j ihj =>
      have hmono := (w.clock h).strictMono.monotone (σ.eventTime_mono w la (Nat.le_succ j))
      obtain ⟨h', obs, hcase⟩ := step_eq_cases σ w la j
      have hstep : ∀ (cs₁ : CodedState H R (Msg H R ℝ)),
          cs₁.views = (σ.states w la j).views →
          cs₁.timers.Sublist (σ.states w la j).timers →
          ∀ tm ∈ (cs₁.handle σ w la h' (σ.eventTime w la j) obs).timers, tm.host = h →
            (w.clock h).read tm.time
              ≤ (w.clock h).read (σ.eventTime w la (j + 1)) + up.base.tick := by
        intro cs₁ hv hsub tm htm htmh
        rw [handle_timers_eq] at htm
        rcases List.mem_append.mp htm with h1 | h2
        · exact (ihj tm (hsub.subset h1) htmh).trans (by linarith)
        · obtain ⟨r, hr, hmap⟩ := List.mem_filterMap.mp h2
          split_ifs at hmap
          obtain ⟨u', hu', htu⟩ := Option.map_eq_some_iff.mp hmap
          cases htu; dsimp only at htmh; subst htmh
          rw [hv] at hr
          have hrt := unifiedSolution_timers_at_append dep lookahead c u knobs
            h' ((σ.states w la j).views h') ⟨(w.clock h').read (σ.eventTime w la j), obs⟩
          rw [hrt] at hr
          split_ifs at hr
          · rw [List.mem_singleton.mp hr] at hu'
            rw [Clock.read_timeAt hu']
            exact (nextTimer_le_add_tick htick).trans (by linarith)
          · cases hr
      rcases hcase with ⟨-, -, -, hs⟩ | ⟨_, -, -, -, -, -, hs⟩ | ⟨_, -, -, -, hs⟩
        | ⟨_, _, _, _, _, rfl, hs⟩ <;> rw [hs]
      · exact hstep _ rfl (List.Sublist.refl _)
      · exact hstep _ rfl (List.Sublist.refl _)
      · exact hstep _ rfl (List.Sublist.refl _)
      · exact hstep _ rfl (List.eraseIdx_sublist _ _)

/-- **Timer liveness in every `tick` window (`unified_exists_timer_step_in_window`):**
once host `h` has handled any event by step `n₀`, for every true time `t ≥ σ.eventTime w la n₀`
there exists a `.timer` step `n ≥ n₀` on host `h` with
`(w.clock h).read t < (w.clock h).read (σ.eventTime w la n) ≤ (w.clock h).read t + p.tick`. -/
theorem unified_exists_timer_step_in_window [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) {h : H} {n₀ : ℕ}
    (hne : ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la n₀).views h ≠ []) {t : Time}
    (ht : (unifiedSolution dep lookahead c u knobs).eventTime
      (unifiedWorld dep p) la n₀ ≤ t) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u knobs
    ∃ n ≥ n₀, ∃ q,
      earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.timer q)
      ∧ ∃ tm, (σ.states w la n).timers[q]? = some tm ∧ tm.host = h
      ∧ (w.clock h).read t < (w.clock h).read tm.time
      ∧ (w.clock h).read tm.time ≤ (w.clock h).read t + up.base.tick := by
  classical
  intro σ w up
  have htick : 0 < up.base.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep)
      lookahead (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  have hnonZeno := unifiedSolution_nonZeno dep lookahead c u hk.adaptTime_pos p la
  have hex_step : ∃ k ≥ n₀, ∃ tm ∈ (σ.states w la k).timers,
      tm.host = h ∧ (w.clock h).read t < (w.clock h).read tm.time := by
    obtain ⟨N, hN⟩ := hnonZeno t
    have hN_ge : n₀ ≤ N := by
      by_contra hlt
      exact (not_lt.mpr ((σ.eventTime_mono w la (Nat.le_of_not_ge hlt)).trans ht) hN).elim
    have hneN := views_ne_nil_mono σ w la h hN_ge hne
    obtain ⟨hc1, _⟩ :=
      (unified_timer_grid_run dep lookahead c u hk p la h N).nonnil_unique hneN
    have hc1_pos : 0 < ((σ.states w la N).timers.countP fun v => decide (v.host = h)) := by
      rw [hc1]; exact Nat.zero_lt_one
    obtain ⟨tm, htm, htmh⟩ := List.countP_pos_iff.mp hc1_pos
    have htmh' : tm.host = h := of_decide_eq_true htmh
    exact ⟨N, hN_ge, tm, htm, htmh',
      (w.clock h).strictMono (hN.trans_le (timer_time_ge_eventTime σ w la N htm))⟩
  set k₀ := Nat.find hex_step with hk₀
  obtain ⟨hk₀_ge, tm₀, htm₀, htm₀h, htm₀_gt⟩ := Nat.find_spec hex_step
  rw [← hk₀] at hk₀_ge htm₀
  have htm₀_le : (w.clock h).read tm₀.time ≤ (w.clock h).read t + up.base.tick := by
    by_cases heq : k₀ = n₀
    · rw [heq] at htm₀
      exact (pending_timer_read_le dep lookahead c u hk p la h n₀ tm₀ htm₀ htm₀h).trans
        (by linarith [(w.clock h).strictMono.monotone ht])
    · have hgt : n₀ < k₀ := lt_of_le_of_ne hk₀_ge (Ne.symm heq)
      set j := k₀ - 1
      have hnot_j : ∀ tm ∈ (σ.states w la j).timers, tm.host = h →
          (w.clock h).read tm.time ≤ (w.clock h).read t := fun tm htm htmh => by
        by_contra hlt
        exact Nat.find_min hex_step (by omega : j < k₀) ⟨by omega, tm, htm, htmh, not_le.mp hlt⟩
      have htm₀_in_succ : tm₀ ∈ (σ.states w la (j + 1)).timers := by
        rwa [show j + 1 = k₀ by omega]
      obtain ⟨h', obs, hcase⟩ := step_eq_cases σ w la j
      have hstep_new : ∀ (cs₁ : CodedState H R (Msg H R ℝ)),
          cs₁.views = (σ.states w la j).views →
          cs₁.timers.Sublist (σ.states w la j).timers →
          tm₀ ∈ (cs₁.handle σ w la h' (σ.eventTime w la j) obs).timers →
          (w.clock h).read tm₀.time ≤ (w.clock h).read t + up.base.tick := by
        intro cs₁ hv hsub hmem
        rw [handle_timers_eq] at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · linarith [hnot_j tm₀ (hsub.subset h1) htm₀h]
        · obtain ⟨r, hr, hmap⟩ := List.mem_filterMap.mp h2
          split_ifs at hmap
          obtain ⟨u', hu', htu⟩ := Option.map_eq_some_iff.mp hmap
          cases htu; dsimp only at htm₀h; subst htm₀h
          rw [hv] at hr
          have hrt := unifiedSolution_timers_at_append dep lookahead c u knobs
            h' ((σ.states w la j).views h') ⟨(w.clock h').read (σ.eventTime w la j), obs⟩
          rw [hrt] at hr
          split_ifs at hr
          · rw [List.mem_singleton.mp hr] at hu'
            rw [Clock.read_timeAt hu']
            have hne_j := views_ne_nil_mono σ w la h' (by omega : n₀ ≤ j) hne
            obtain ⟨hc1, _⟩ :=
              (unified_timer_grid_run dep lookahead c u hk p la h' j).nonnil_unique hne_j
            have hc1_pos : 0 < ((σ.states w la j).timers.countP fun v => decide (v.host = h')) := by
              rw [hc1]; exact Nat.zero_lt_one
            obtain ⟨tm1, htm1, htm1h⟩ := List.countP_pos_iff.mp hc1_pos
            have hev_le_t := ((w.clock h').strictMono.monotone
              (timer_time_ge_eventTime σ w la j htm1)).trans
              (hnot_j tm1 htm1 (of_decide_eq_true htm1h))
            exact (nextTimer_le_add_tick htick).trans (by linarith)
          · cases hr
      rcases hcase with ⟨-, -, -, hs⟩ | ⟨_, -, -, -, -, -, hs⟩ | ⟨q', -, -, -, hs⟩
        | ⟨q', _, _, _, _, rfl, hs⟩ <;> rw [hs] at htm₀_in_succ
      · exact hstep_new _ rfl (List.Sublist.refl _) htm₀_in_succ
      · exact hstep_new _ rfl (List.Sublist.refl _) htm₀_in_succ
      · exact hstep_new
          { (σ.states w la j) with inFlight := (σ.states w la j).inFlight.eraseIdx q' }
          rfl (List.Sublist.refl _) htm₀_in_succ
      · exact hstep_new { (σ.states w la j) with timers := (σ.states w la j).timers.eraseIdx q' }
          rfl (List.eraseIdx_sublist _ _) htm₀_in_succ
  obtain ⟨N, hN⟩ := hnonZeno tm₀.time
  have hex_gone : ∃ m ≥ k₀, tm₀ ∉ (σ.states w la m).timers :=
    ⟨N, by by_contra hlt; linarith [σ.eventTime_mono w la (Nat.le_of_not_ge hlt),
        timer_time_ge_eventTime σ w la k₀ htm₀],
      fun h => not_le.mpr hN (timer_time_ge_eventTime σ w la N h)⟩
  set m₀ := Nat.find hex_gone with hm₀
  obtain ⟨hm₀_ge, hm₀_not⟩ := Nat.find_spec hex_gone
  rw [← hm₀] at hm₀_ge hm₀_not
  have hm₀_gt : k₀ < m₀ := lt_of_le_of_ne hm₀_ge fun h => hm₀_not (h ▸ htm₀)
  set n := m₀ - 1
  have hn_mem : tm₀ ∈ (σ.states w la n).timers := by
    by_contra hnot; exact Nat.find_min hex_gone (show n < m₀ by omega) ⟨by omega, hnot⟩
  have hn_not : tm₀ ∉ ((σ.states w la n).step σ w la).timers := by
    change tm₀ ∉ (σ.states w la (n + 1)).timers; rw [show n + 1 = m₀ by omega]; exact hm₀_not
  have hkeep_tm : ∀ (cs0 : CodedState H R (Msg H R ℝ)) h₀ t₀ obs₀, tm₀ ∈ cs0.timers →
      tm₀ ∈ (cs0.handle σ w la h₀ t₀ obs₀).timers := fun cs0 h₀ t₀ obs₀ hm => by
    rw [handle_timers_eq]; exact List.mem_append_left _ hm
  unfold CodedState.step at hn_not
  cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
  | none => rw [he] at hn_not; exact (hn_not hn_mem).elim
  | some due =>
      rw [he] at hn_not; cases due with
      | handed _ | asked _ _ => exact (hn_not (hkeep_tm _ _ _ _ hn_mem)).elim
      | arrival q =>
          dsimp only at hn_not; cases hq : (σ.states w la n).inFlight[q]? with
          | none => rw [hq] at hn_not; exact (hn_not hn_mem).elim
          | some _ => rw [hq] at hn_not; exact (hn_not (hkeep_tm _ _ _ _ hn_mem)).elim
      | timer q =>
          dsimp only at hn_not; cases hq : (σ.states w la n).timers[q]? with
          | none => rw [hq] at hn_not; exact (hn_not hn_mem).elim
          | some tm' =>
              rw [hq] at hn_not; dsimp only at hn_not
              by_cases heq : tm' = tm₀
              · subst heq; exact ⟨n, by omega, q, he, tm', hq, htm₀h, htm₀_gt, htm₀_le⟩
              · exfalso; refine hn_not (hkeep_tm _ _ _ _ ?_)
                show tm₀ ∈ (σ.states w la n).timers.eraseIdx q
                obtain ⟨i, hi, him⟩ := List.getElem_of_mem hn_mem
                have hqi : i ≠ q := fun h => by
                  subst h; rw [List.getElem?_eq_getElem hi] at hq
                  exact heq ((Option.some.inj hq).symm.trans him)
                have hqlt := (List.getElem?_eq_some_iff.mp hq).1
                rcases lt_or_gt_of_ne hqi with hlt | hgt
                · have hl : i < ((σ.states w la n).timers.eraseIdx q).length := by
                    rw [List.length_eraseIdx_of_lt hqlt]; omega
                  simpa only [List.getElem_eraseIdx_of_lt hl hlt, him] using List.getElem_mem hl
                · have hl : i - 1 < ((σ.states w la n).timers.eraseIdx q).length := by
                    rw [List.length_eraseIdx_of_lt hqlt]; omega
                  simpa only [List.getElem_eraseIdx_of_ge hl (by omega : q ≤ i - 1),
                    show i - 1 + 1 = i by omega, him] using List.getElem_mem hl

private theorem pairwise_lt_int_card_le :
    ∀ (l : List ℤ) (a b : ℤ), l.Pairwise (· < ·) → (∀ x ∈ l, a ≤ x ∧ x < b) →
      l.length ≤ (b - a).toNat
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, a, b, hpw, hmem => by
      obtain ⟨hx_lt, hxs_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hax, hxb⟩ := hmem x List.mem_cons_self
      have hxs_mem : ∀ y ∈ xs, x + 1 ≤ y ∧ y < b := fun y hy =>
        ⟨by linarith [hx_lt y hy], (hmem y (List.mem_cons_of_mem _ hy)).2⟩
      have ih := pairwise_lt_int_card_le xs (x + 1) b hxs_pw hxs_mem
      simp only [List.length_cons]; omega

/-- Counting bound for strictly increasing integer multiples of `tick > 0` in `[now - W, now)`
when `now = m * tick`: at most `Nat.floor (W / tick)` elements. -/
theorem timer_count_strict_lt_le {tick W : ℝ} (htick : 0 < tick) {m : ℤ} {l : List ℝ}
    (hmult : ∀ x ∈ l, ∃ k : ℤ, x = (k : ℝ) * tick) (hpw : l.Pairwise (· < ·))
    (hmem : ∀ x ∈ l, (m : ℝ) * tick - W ≤ x ∧ x < (m : ℝ) * tick) :
    l.length ≤ Nat.floor (W / tick) := by
  let ks : List ℤ := l.map fun x => Int.floor (x / tick)
  have hks_eq : ∀ x ∈ l, (Int.floor (x / tick) : ℝ) * tick = x := fun x hx => by
    obtain ⟨k, rfl⟩ := hmult x hx
    rw [mul_div_cancel_right₀ _ htick.ne', Int.floor_intCast]
  have hks_pw : ks.Pairwise (· < ·) := by
    refine List.pairwise_map.mpr (hpw.imp_of_mem fun {a b} ha hb hab => ?_)
    have ha' := hks_eq a ha; have hb' := hks_eq b hb
    by_contra hge; push Not at hge
    have : (Int.floor (b / tick) : ℝ) * tick ≤ (Int.floor (a / tick) : ℝ) * tick :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hge) htick.le
    linarith
  have hks_mem : ∀ k ∈ ks, m - (Nat.floor (W / tick) : ℤ) ≤ k ∧ k < m := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hlo, hhi⟩ := hmem x hx
    have hxeq := hks_eq x hx
    have hlt : Int.floor (x / tick) < m := by
      by_contra hge; push Not at hge
      have : (m : ℝ) * tick ≤ (Int.floor (x / tick) : ℝ) * tick :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge) htick.le
      linarith
    have hge : m - (Nat.floor (W / tick) : ℤ) ≤ Int.floor (x / tick) := by
      have hdiff : ((m - Int.floor (x / tick) : ℤ) : ℝ) * tick ≤ W := by
        push_cast; linarith
      have hdiv : ((m - Int.floor (x / tick) : ℤ) : ℝ) ≤ W / tick :=
        (le_div_iff₀ htick).mpr hdiff
      have hnn : 0 ≤ m - Int.floor (x / tick) := by omega
      have hcast : (((m - Int.floor (x / tick)).toNat : ℕ) : ℝ) ≤ W / tick := by
        have hEq : ((m - Int.floor (x / tick)).toNat : ℤ) = m - Int.floor (x / tick) :=
          Int.toNat_of_nonneg hnn
        have hEqR : (((m - Int.floor (x / tick)).toNat : ℕ) : ℝ)
            = ((m - Int.floor (x / tick) : ℤ) : ℝ) := by exact_mod_cast hEq
        rwa [hEqR]
      have hnat : (m - Int.floor (x / tick)).toNat ≤ Nat.floor (W / tick) := Nat.le_floor hcast
      omega
    exact ⟨hge, hlt⟩
  have hlen := pairwise_lt_int_card_le ks (m - (Nat.floor (W / tick) : ℤ)) m hks_pw hks_mem
  rw [List.length_map] at hlen
  have : (m - (m - (Nat.floor (W / tick) : ℤ))).toNat = Nat.floor (W / tick) := by omega
  omega

/-- Audio candidates in `unifiedStepHost` only belong to `.audioFresh` or `.audioRetx`. -/
private theorem unifiedStepHost_audio_lane (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st0 : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    let o : UnifiedOutcome H R ℝ := match e.obs with
      | .handed frames rep => unifiedStepHanded cfg up h st0 e.reading frames rep
      | .asked r outs rep => unifiedStepAsked Nat.floor cfg up h st0 e.reading r outs rep
      | .received orig m b s => unifiedStepReceived cfg up h st0 e.reading orig m b s
      | .timer => unifiedStepTimer cfg up h st0 e.reading
    ∀ a ∈ o.audio, a.2.1.lane = .audioFresh ∨ a.2.1.lane = .audioRetx := by
  intro o a ha
  dsimp only [o] at ha
  cases hobs : e.obs with
  | asked _ _ _ => rw [hobs] at ha; cases ha
  | timer =>
      rw [hobs] at ha; unfold unifiedStepTimer at ha; dsimp only at ha
      split_ifs at ha <;> cases ha
  | handed frames rep =>
      rw [hobs] at ha; unfold unifiedStepHanded at ha; dsimp only at ha
      obtain ⟨dst, -, hm⟩ := List.mem_flatMap.mp ha
      by_cases hlost : frames.isEmpty = true
      · rw [ite_eq_left hlost] at hm; cases hm
      · rw [ite_eq_right hlost] at hm
        rcases List.mem_cons.mp hm with rfl | hp
        · exact Or.inl rfl
        · cases hpi : pacedParityIdx up.base.fecK (min up.base.fecParities (st0.fecPar dst))
              st0.capCount with
          | none => rw [hpi] at hp; cases hp
          | some j =>
              rw [hpi] at hp; dsimp only at hp
              by_cases hgc : groupCached (st0.cache.map Prod.fst)
                  ((st0.capCount / up.base.fecK - 1) * up.base.fecK + up.base.fecK)
                  up.base.fecK = true
              · rw [ite_eq_left hgc] at hp; rw [List.mem_singleton.mp hp]; exact Or.inl rfl
              · rw [ite_eq_right hgc] at hp; cases hp
  | received origin m brought stamp =>
      rw [hobs] at ha; unfold unifiedStepReceived at ha; dsimp only at ha
      cases m with
      | ping _ => dsimp only at ha; cases ha
      | pong _ _ _ => dsimp only at ha; cases ha
      | sync _ => dsimp only at ha; cases ha
      | audio _ _ _ _ _ _ => dsimp only at ha; split_ifs at ha <;> cases ha
      | edgeReport _ _ => dsimp only at ha; split_ifs at ha <;> cases ha
      | feedback fbEpoch missing stats =>
          dsimp only at ha
          by_cases hh : h = cfg.sender
          · rw [ite_eq_left hh] at ha; dsimp only at ha
            unfold unifiedReceiveFeedback at ha; dsimp only at ha
            set st1 := { st0 with held := addHeld up.base.cacheCap st0.held brought }
            by_cases hpaced : (st1.log .audioRetx origin).all
                (fun x => decide (up.knobs.retxPace ≤ e.reading - x.1)) = true
            · rw [ite_eq_left hpaced] at ha
              have hfold_gen : ∀ {β : Type}
                  (step : List (H × Msg H R ℝ × ℕ × ℕ) × β → ℕ →
                    List (H × Msg H R ℝ × ℕ × ℕ) × β)
                  (qs : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × β),
                  (∀ acc' s, (∀ x ∈ acc'.1, x.2.1.lane = .audioRetx) →
                    ∀ x ∈ (step acc' s).1, x.2.1.lane = .audioRetx) →
                  (∀ x ∈ acc.1, x.2.1.lane = .audioRetx) →
                  ∀ x ∈ (qs.foldl step acc).1, x.2.1.lane = .audioRetx := by
                intro β step qs; induction qs with
                | nil => intro acc _ hacc; exact hacc
                | cons s qs ih => intro acc hstep hacc; exact ih _ hstep (hstep acc s hacc)
              refine Or.inr (hfold_gen _ (sortNat missing.dedup) ([], st0.lastRetx origin)
                (fun acc' s hacc' => ?_) (fun _ hx => nomatch hx) a ha)
              by_cases hc : acc'.1.length < up.base.arqBatchCap
                  ∧ (!onRetxCooldown up.base.retxCooldown acc'.2 e.reading s) = true
              · rw [ite_eq_left hc]
                cases st0.cache.find? _ with
                | none => exact hacc'
                | some c =>
                    intro x hx; rcases List.mem_append.mp hx with h1 | h2
                    · exact hacc' x h1
                    · rw [List.mem_singleton.mp h2]; rfl
              · rw [ite_eq_right hc]; exact hacc'
            · rw [ite_eq_right hpaced] at ha; cases ha
          · rw [ite_eq_right hh] at ha; cases ha

/-- Helper: count of candidates emitted on a strictly timer-only lane (`.ping`, `.pong`, or
non-sender `.report` with `|peers h| ≤ 2`) in `unifiedStepHost`: `0` on non-timer events and `≤ 1`
(with `0` frame cost) on `.timer` events. -/
private theorem unifiedStepHost_timerLane_log_sublist (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ)
    (l : Lane) (dst : H)
    (hl : l = .ping ∨ l = .pong ∨ (h ≠ cfg.sender ∧ l = .report ∧ (cfg.peers h).length ≤ 2)) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st e).1
    (st'.log l dst).Sublist
      (st.log l dst ++
        if (match e.obs with | .timer => true | _ => false) then [(e.reading, 0)] else []) := by
  intro st'
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  set o : UnifiedOutcome H R ℝ := match e.obs with
    | .handed frames rep => unifiedStepHanded cfg up h st0 e.reading frames rep
    | .asked r outs rep => unifiedStepAsked Nat.floor cfg up h st0 e.reading r outs rep
    | .received orig m b s => unifiedStepReceived cfg up h st0 e.reading orig m b s
    | .timer => unifiedStepTimer cfg up h st0 e.reading
  set cands := (if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)
  have ho_log : o.state.log = st.log := by
    have h0 : st0.log = st.log := by dsimp only [st0]; split_ifs <;> rfl
    dsimp only [o]; cases e.obs with
    | handed _ _ => simpa [unifiedStepHanded] using h0
    | asked _ _ _ => simpa [unifiedStepAsked] using h0
    | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> exact h0
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact h0
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            by_cases hh : h = cfg.sender
            · simp only [hh, ↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base
              cases pe _ _ <;> exact h0
            · simp only [hh, ↓reduceIte]; split_ifs <;> exact h0
        | sync _ =>
            dsimp only; split_ifs; · exact h0
            · unfold unifiedApplySync; dsimp only; split_ifs <;> exact h0
        | audio _ _ _ _ _ _ =>
            dsimp only; split_ifs; · exact h0
            · unfold unifiedReceiveAudio unifiedApplySync; dsimp only; split_ifs <;> exact h0
        | feedback _ _ _ =>
            dsimp only; split_ifs
            · unfold unifiedReceiveFeedback; exact h0
            · exact h0
  have hsub := gate_log_sublist_of_cands (unifiedLaneBudget up.base)
    (fun s => if s.isSome then cfg.capBlock else 0) physRateBound e.reading l dst cands
    (o.state.log, [])
  have hst'_log : st'.log l dst = (cands.foldl (gateStep (unifiedLaneBudget up.base)
      (fun s => if s.isSome then cfg.capBlock else 0) physRateBound e.reading)
      (o.state.log, [])).1 l dst := by
    dsimp +zetaHave only [st', unifiedStepHost, gateSends, o, cands, st0]
    cases e.obs <;> rfl
  rw [← hst'_log] at hsub
  dsimp only at hsub
  rw [ho_log] at hsub
  refine hsub.trans (List.Sublist.append (List.Sublist.refl _) ?_)
  have hl_na : l ≠ .audioFresh ∧ l ≠ .audioRetx := by
    rcases hl with rfl | rfl | ⟨_, rfl, _⟩ <;> exact ⟨by decide, by decide⟩
  have hfilt_eq : cands.filter (fun c => decide (c.2.1.lane = l ∧ c.1 = dst))
      = (o.ctrl.map fun c => (c.1, c.2, none)).filter
          (fun c => decide (c.2.1.lane = l ∧ c.1 = dst)) := by
    dsimp only [cands]; rw [List.filter_append]
    have hnil : ((if h = cfg.sender then o.audio else []).map
        (fun a => (a.1, a.2.1, some a.2.2))).filter
        (fun c => decide (c.2.1.lane = l ∧ c.1 = dst)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        have ha' : a ∈ o.audio := by
          by_cases hhs : h = cfg.sender
          · rwa [ite_eq_left hhs] at ha
          · rw [ite_eq_right hhs] at ha; cases ha
        rcases unifiedStepHost_audio_lane cfg up h st0 e a ha' with h1 | h2
        · simp [h1, hl_na.1.symm]
        · simp [h2, hl_na.2.symm]
    rw [hnil, List.nil_append]
  rw [hfilt_eq]
  set mlist := ((o.ctrl.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
    fun c => decide (c.2.1.lane = l ∧ c.1 = dst)).map
      fun c => (e.reading, if c.2.2.isSome then cfg.capBlock else 0)
  have hmem_eq : ∀ x ∈ mlist, x = (e.reading, 0) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hc)
    rfl
  by_cases htm : e.obs = .timer
  · have htmB : (match e.obs with | .timer => true | _ => false) = true := by rw [htm]
    rw [ite_eq_left htmB]
    have hlen : mlist.length ≤ 1 := by
      dsimp only [mlist]; rw [List.length_map]
      have hmap_len : ∀ xs : List (H × Msg H R ℝ),
          ((xs.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun c => decide (c.2.1.lane = l ∧ c.1 = dst)).length
          = (xs.filter fun c => decide (c.2.lane = l ∧ c.1 = dst)).length := fun xs => by
        rw [List.filter_map, List.length_map]; rfl
      rw [hmap_len]; dsimp only [o]; rw [htm]
      have hndP : (cfg.peers h).Nodup := (List.nodup_dedup _).filter _
      have hnd_filt : ∀ {ps : List H}, ps.Nodup → ∀ (f : H → Option (H × Msg H R ℝ)),
          (∀ d x, f d = some x → x.1 = d) →
          ((ps.filterMap f).filter fun c => decide (c.2.lane = l ∧ c.1 = dst)).length ≤ 1 := by
        intro ps hnd f hf
        have haux : ∀ qs : List H,
            ((qs.filterMap f).filter fun c => decide (c.2.lane = l ∧ c.1 = dst)).length
              ≤ (qs.filter fun d => decide (d = dst)).length := fun qs => by
          induction qs with | nil => simp | cons a tl ih =>
            rw [List.filterMap_cons, List.filter_cons]
            cases hfa : f a with
            | none => split_ifs <;> simp only [List.length_cons] <;> omega
            | some x =>
                have hx1 := hf a x hfa; rw [List.filter_cons]
                by_cases ha : a = dst
                · subst ha; simp only [decide_true, ↓reduceIte, List.length_cons]
                  split_ifs <;> (try simp only [List.length_cons]) <;> omega
                · have hf1 : decide (x.2.lane = l ∧ x.1 = dst) = false :=
                    decide_eq_false (by intro hc; exact ha (hx1 ▸ hc.2))
                  have hf2 : decide (a = dst) = false := decide_eq_false ha
                  simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]; exact ih
        have h1 : ∀ {qs : List H}, qs.Nodup → (qs.filter fun d => decide (d = dst)).length ≤ 1 := by
          intro qs hq; induction qs with | nil => simp | cons a tl ih =>
            obtain ⟨ha, htl⟩ := List.nodup_cons.mp hq; rw [List.filter_cons]
            by_cases h' : a = dst
            · subst h'; rw [List.filter_eq_nil_iff.mpr fun y hy => by
                simp [show y ≠ a from fun he => ha (he ▸ hy)]]; simp
            · simp [h', ih htl]
        exact (haux ps).trans (h1 hnd)
      unfold unifiedStepTimer
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte, List.filter_append, List.length_append]
        rcases hl with rfl | rfl | ⟨hns, _, _⟩
        · have h2 : ∀ (s1 : UnifiedState H R ℝ), (cfg.remotes.map fun d =>
              (d, Msg.sync (H := H) (unifiedSyncFor cfg up.base s1 d))).filter
              (fun c => decide (c.2.lane = .ping ∧ c.1 = dst)) = [] := fun _ =>
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; simp [Msg.lane]
          have h3 : ((cfg.peers cfg.sender).filterMap fun d => (st0.pend d).map fun x =>
              (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading)).filter
              (fun c => decide (c.2.lane = .ping ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, hm⟩ := List.mem_filterMap.mp hx
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
          have h1 : (((cfg.peers cfg.sender).map fun d =>
                (d, Msg.ping (H := H) (R := R) e.reading)).filter
              fun c => decide (c.2.lane = .ping ∧ c.1 = dst)).length ≤ 1 := by
            have hmf : ∀ qs : List H,
                (qs.map fun d => (d, Msg.ping (H := H) (R := R) e.reading))
                  = qs.filterMap fun d => some (d, Msg.ping (H := H) (R := R) e.reading) := by
              intro qs; induction qs with | nil => rfl | cons a tl ih =>
                simp only [List.map_cons, List.filterMap_cons, ih]
            rw [hmf]
            exact hnd_filt (hh ▸ hndP) _ fun _ _ hx => (congrArg Prod.fst (Option.some.inj hx)).symm
          rw [h2, h3]; simp; omega
        · have h1 : ((cfg.peers cfg.sender).map fun d =>
              (d, Msg.ping (H := H) (R := R) e.reading)).filter
              (fun c => decide (c.2.lane = .pong ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; simp [Msg.lane]
          have h2 : ∀ (s1 : UnifiedState H R ℝ), (cfg.remotes.map fun d =>
              (d, Msg.sync (H := H) (unifiedSyncFor cfg up.base s1 d))).filter
              (fun c => decide (c.2.lane = .pong ∧ c.1 = dst)) = [] := fun _ =>
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; simp [Msg.lane]
          have h3 := hnd_filt (hh ▸ hndP) (fun d => (st0.pend d).map fun x =>
            (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading)) fun _ _ hx => by
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hx; rfl
          rw [h1, h2]; simp; omega
        · exact absurd hh hns
      · simp only [hh, ↓reduceIte, List.filter_append, List.length_append]
        have hfb_nil : ∀ {l' : Lane}, l' ≠ .timerFeedback →
            ((if !((cfg.speakersOn h).any fun r => 0 < (st0.curRoundStats r).total)
                ∧ st0.missing.isEmpty then []
              else [(cfg.sender, Msg.feedback (H := H) (K := ℝ) st0.epochId st0.missing
                ((cfg.speakersOn h).map fun r => (r, st0.curRoundStats r)))]).filter
              fun c => decide (c.2.lane = l' ∧ c.1 = dst)) = [] := fun hne =>
          List.filter_eq_nil_iff.mpr fun x hx => by
            split_ifs at hx
            · cases hx
            · rw [List.mem_singleton.mp hx]; simp [Msg.lane, hne.symm]
        rcases hl with rfl | rfl | ⟨_, rfl, hplen⟩
        · have h2 : ((if st0.ready then (cfg.peers h).filterMap fun d =>
              if d = cfg.sender then none
              else (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                    up.knobs.slopePenFrac up.base e.reading (st0.probes d)).map
                fun er => (cfg.sender, Msg.edgeReport (H := H) (R := R) d er) else []).filter
              fun c => decide (c.2.lane = .ping ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              by_cases hr : st0.ready = true
              · rw [ite_eq_left hr] at hx
                obtain ⟨d, -, hm⟩ := List.mem_filterMap.mp hx
                by_cases hd : d = cfg.sender
                · rw [ite_eq_left hd] at hm; cases hm
                · rw [ite_eq_right hd] at hm
                  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
              · rw [ite_eq_right hr] at hx; cases hx
          have h4 : ((cfg.peers h).filterMap fun d => (st0.pend d).map fun x =>
              (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading)).filter
              (fun c => decide (c.2.lane = .ping ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, hm⟩ := List.mem_filterMap.mp hx
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
          have h1 : (((cfg.peers h).map fun d => (d, Msg.ping (H := H) (R := R) e.reading)).filter
              fun c => decide (c.2.lane = .ping ∧ c.1 = dst)).length ≤ 1 := by
            have hmf : ∀ qs : List H,
                (qs.map fun d => (d, Msg.ping (H := H) (R := R) e.reading))
                  = qs.filterMap fun d => some (d, Msg.ping (H := H) (R := R) e.reading) := by
              intro qs; induction qs with | nil => rfl | cons a tl ih =>
                simp only [List.map_cons, List.filterMap_cons, ih]
            rw [hmf]
            exact hnd_filt hndP _ fun _ _ hx => (congrArg Prod.fst (Option.some.inj hx)).symm
          rw [h2, hfb_nil (by decide), h4]; simp; omega
        · have h1 : ((cfg.peers h).map fun d => (d, Msg.ping (H := H) (R := R) e.reading)).filter
              (fun c => decide (c.2.lane = .pong ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; simp [Msg.lane]
          have h2 : ((if st0.ready then (cfg.peers h).filterMap fun d =>
              if d = cfg.sender then none
              else (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                    up.knobs.slopePenFrac up.base e.reading (st0.probes d)).map
                fun er => (cfg.sender, Msg.edgeReport (H := H) (R := R) d er) else []).filter
              fun c => decide (c.2.lane = .pong ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              by_cases hr : st0.ready = true
              · rw [ite_eq_left hr] at hx
                obtain ⟨d, -, hm⟩ := List.mem_filterMap.mp hx
                by_cases hd : d = cfg.sender
                · rw [ite_eq_left hd] at hm; cases hm
                · rw [ite_eq_right hd] at hm
                  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
              · rw [ite_eq_right hr] at hx; cases hx
          have h4 := hnd_filt hndP (fun d => (st0.pend d).map fun x =>
            (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading)) fun _ _ hx => by
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hx; rfl
          rw [h1, h2, hfb_nil (by decide)]; simp; omega
        · have h1 : ((cfg.peers h).map fun d => (d, Msg.ping (H := H) (R := R) e.reading)).filter
              (fun c => decide (c.2.lane = .report ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; simp [Msg.lane]
          have h4 : ((cfg.peers h).filterMap fun d => (st0.pend d).map fun x =>
              (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading)).filter
              (fun c => decide (c.2.lane = .report ∧ c.1 = dst)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              obtain ⟨_, -, hm⟩ := List.mem_filterMap.mp hx
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
          have h2 : ((if st0.ready then (cfg.peers h).filterMap fun d =>
                if d = cfg.sender then none
                else (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                    up.knobs.slopePenFrac up.base e.reading (st0.probes d)).map
                  fun er => (cfg.sender, Msg.edgeReport (H := H) (R := R) d er) else []).filter
              fun c => decide (c.2.lane = .report ∧ c.1 = dst)).length ≤ 1 := by
            split_ifs
            · refine (List.length_filter_le _ _).trans ?_
              have hfm : ∀ qs : List H,
                  (qs.filterMap fun d => if d = cfg.sender then none
                    else (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                    up.knobs.slopePenFrac up.base e.reading (st0.probes d)).map
                      fun er => (cfg.sender, Msg.edgeReport (R := R) d er)).length
                  ≤ (qs.filter fun d => !decide (d = cfg.sender)).length := fun qs => by
                induction qs with | nil => simp | cons a tl ih =>
                  rw [List.filterMap_cons, List.filter_cons]
                  by_cases ha : a = cfg.sender
                  · simp [ha]; exact ih
                  · simp only [ha, ↓reduceIte, decide_false, Bool.not_false]
                    set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                      up.knobs.slopePenFrac up.base e.reading (st0.probes a)
                    cases pe <;> simp <;> omega
              have hmem_s : cfg.sender ∈ cfg.peers h :=
                List.mem_filter.mpr ⟨List.mem_dedup.mpr List.mem_cons_self, by simp [Ne.symm hh]⟩
              have hpart : ∀ qs : List H,
                  (qs.filter fun d => !decide (d = cfg.sender)).length
                    + (qs.filter fun d => decide (d = cfg.sender)).length = qs.length := by
                intro qs; induction qs with | nil => rfl | cons a tl ih =>
                  by_cases ha : a = cfg.sender <;> simp [ha] <;> omega
              have hpos : 0 < ((cfg.peers h).filter fun d => decide (d = cfg.sender)).length :=
                List.length_pos_iff.mpr fun he => by
                  have := List.filter_eq_nil_iff.mp he cfg.sender hmem_s; simp at this
              have := hpart (cfg.peers h)
              exact (hfm (cfg.peers h)).trans (by omega)
            · simp
          rw [h1, hfb_nil (by decide), h4]; simp; omega
    cases hm : mlist with
    | nil => exact List.nil_sublist _
    | cons a tl =>
        rw [hm] at hlen hmem_eq
        have htl : tl = [] :=
          List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
        subst htl
        rw [hmem_eq a List.mem_cons_self]
  · have htmB : (match e.obs with | .timer => true | _ => false) = false := by
      cases hobs : e.obs
      · rfl
      · rfl
      · rfl
      · exact (htm hobs).elim
    rw [ite_eq_right (by rw [htmB]; exact Bool.false_ne_true)]
    have hnil : mlist = [] := by
      dsimp only [mlist]; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      dsimp only [o] at hx
      cases hobs : e.obs with
      | timer => exact absurd hobs htm
      | handed _ _ => rw [hobs] at hx; cases hx
      | asked _ _ _ => rw [hobs] at hx; cases hx
      | received origin m brought _ =>
          rw [hobs] at hx; unfold unifiedStepReceived at hx; dsimp only at hx
          cases m with
          | ping _ => dsimp only at hx; cases hx
          | sync _ => dsimp only at hx; cases hx
          | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> cases hx
          | feedback _ _ _ => dsimp only at hx; split_ifs at hx <;> cases hx
          | pong _ _ _ =>
              dsimp only at hx; unfold unifiedReceivePong at hx; dsimp only at hx
              by_cases hh : h = cfg.sender
              · simp only [hh, ↓reduceIte] at hx
                cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                    up.knobs.slopePenFrac up.base _ _ with
                | none => rw [hpe] at hx; cases hx
                | some _ =>
                    rw [hpe] at hx; dsimp only at hx; split_ifs at hx
                    · rw [List.mem_singleton.mp hx]
                      rcases hl with rfl | rfl | ⟨hns, _, _⟩
                      · simp [Msg.lane]
                      · simp [Msg.lane]
                      · exact absurd hh hns
                    · cases hx
              · simp only [hh, ↓reduceIte] at hx; cases hx
          | audio seq first capRead tgtLat _ info =>
              dsimp only at hx
              by_cases hcond : h = cfg.sender ∨ origin ≠ cfg.sender
              · rw [ite_eq_left hcond] at hx; cases hx
              · rw [ite_eq_right hcond] at hx; dsimp only at hx
                have hfb : ∀ (stA : UnifiedState H R ℝ),
                    x ∈ (unifiedReceiveAudio cfg up.knobs up.base h stA e.reading seq first
                      capRead tgtLat brought).2 → x.2.lane = .timerFeedback := fun stA hx' => by
                  unfold unifiedReceiveAudio at hx'; dsimp only at hx'
                  split_ifs at hx' <;>
                    first | (rw [List.mem_singleton.mp hx']; rfl) | cases hx'
                have hxl := hfb _ hx
                rcases hl with rfl | rfl | ⟨_, rfl, _⟩ <;> simp [hxl]
    rw [hnil]

/-- **Unconditional timer-lane budget room (`unifiedHostStateAt_timer_lane_room`):**
under `RealisticDeployContract` (`0 < adaptTime`, `4 ≤ pingMsgs`), at EVERY `.timer` step `n`
on ANY host `h`, the strictly timer-only control lanes (`.ping`, `.pong`, and non-sender `.report`
when `|peers h| ≤ 2`) ALWAYS have full budget room (`laneRecentLen + 1 ≤ budget ∧ laneRecentFrames
= 0`) — ZERO packets are EVER dropped to rate gating! -/
theorem unifiedHostStateAt_timer_lane_room (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hC : RealisticDeployContract dep lookahead u)
    (hctrl_lo : 4 ≤ (knobs.ctrlMsgsCap : ℕ)) {h : H} {n q : ℕ} {tm : Timer H}
    (_he :
      let σ := unifiedSolution dep lookahead c u knobs
      let w := unifiedWorld dep p
      earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.timer q))
    (htm : ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la n).timers[q]? = some tm) (htmh : tm.host = h) (l : Lane) (dst : H)
    (hl : l = .ping ∨ l = .pong
      ∨ (h ≠ dep.sender ∧ l = .report ∧ ((UnifiedConfig.ofDeployment dep).peers h).length ≤ 2)) :
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w la h n
    let now := (w.clock h).read tm.time
    laneRecentLen st.log l dst now + 1 ≤ (unifiedLaneBudget up.base l).1
      ∧ laneRecentFrames st.log l dst now = 0 := by
  intro w up st now
  set cfg := UnifiedConfig.ofDeployment dep
  -- Step 1: `st.log l dst` is a sublist of timer-event readings mapped to `(reading, 0)`.
  have hsub_views : ∀ vs : List (Event H R (Msg H R ℝ × CodedSend)),
      ((runUnifiedHostStep Nat.floor Int.floor cfg up h (vs.map toHostEvent)).1.log l dst).Sublist
        ((vs.filter isTimerEvent).map fun e => (e.reading, 0)) := by
    intro vs
    induction vs using List.reverseRecOn with
    | nil => exact List.Sublist.refl _
    | append_singleton xs x ih =>
        rw [List.map_append, List.map_singleton]
        unfold runUnifiedHostStep
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hstep := unifiedStepHost_timerLane_log_sublist cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h (xs.map toHostEvent)).1
          (toHostEvent x) l dst hl
        have hobs_tm : (match (toHostEvent x).obs with | .timer => true | _ => false)
            = isTimerEvent x := by
          rcases x with ⟨_, obs⟩; cases obs <;> rfl
        refine hstep.trans ?_
        rw [List.filter_append, List.map_append, hobs_tm]
        refine List.Sublist.append ih ?_
        by_cases hx : isTimerEvent x = true
        · rw [ite_eq_left hx, List.filter_cons_of_pos hx]; simp [toHostEvent]
        · rw [ite_eq_right hx, List.filter_cons_of_neg hx]; simp
  have hlog_sub := hsub_views (((unifiedSolution dep lookahead c u knobs).states
    w la n).views h)
  -- Step 2: every entry in `st.log l dst` has frame cost `0`, so `laneRecentFrames = 0`.
  have hfr0 : laneRecentFrames st.log l dst now = 0 := by
    unfold laneRecentFrames
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    have hmem := hlog_sub.subset (List.mem_of_mem_filter he')
    obtain ⟨_, -, hEq⟩ := List.mem_map.mp hmem
    rw [← hEq]
  -- Step 3: by `unified_timer_grid_run`, `now = m * tick` and prior timer events in `views h`
  -- are strictly increasing multiples of `tick` strictly below `now`, so at most
  -- `⌊physRateBound / tick⌋` lie in `[now - physRateBound, now)`.
  have hgrid := unified_timer_grid_run dep lookahead c u hk p la h n
  have hne :
      ((unifiedSolution dep lookahead c u knobs).states w la n).views h ≠ [] := by
    intro hnil
    have h0 : ((unifiedSolution dep lookahead c u knobs).states w la n).timers.countP
        (fun v => decide (v.host = h)) = 0 := hgrid.nil_no_timer hnil
    have hpos : 0 < List.countP (fun v => decide (v.host = h))
        ((unifiedSolution dep lookahead c u knobs).states w la n).timers :=
      List.countP_pos_iff.mpr ⟨tm, List.mem_of_getElem? htm, by simpa using htmh⟩
    omega
  obtain ⟨_, htm_spec⟩ := hgrid.nonnil_unique hne
  obtain ⟨⟨m, hm_eq⟩, htm_gt⟩ := htm_spec tm (List.mem_of_getElem? htm) htmh
  have htick : 0 < up.base.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt cfg lookahead (ObjectiveWeights.ofWeights c)
      u knobs hk.adaptTime_pos
  have hfilt_sub : ((st.log l dst).filter fun e => decide (now - e.1 ≤ physRateBound)).length
      ≤ ((((unifiedSolution dep lookahead c u knobs).states w la n).views h).filter
          fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound)).length := by
    have h1 := (hlog_sub.filter (fun e : ℝ × ℕ => decide (now - e.1 ≤ physRateBound))).length_le
    refine h1.trans_eq ?_
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply congrArg (fun f => List.filter f _)
    funext e; exact Bool.and_comm _ _
  set ts :=
    ((((unifiedSolution dep lookahead c u knobs).states w la n).views h).filter
      fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound)).map Event.reading
  have hts_len : ts.length ≤ Nat.floor (physRateBound / up.base.tick) := by
    refine timer_count_strict_lt_le htick (m := m) (l := ts) ?_ ?_ ?_
    · intro x hx; obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
      obtain ⟨he_v, he_p⟩ := List.mem_filter.mp he'
      exact hgrid.view_mult e he_v (Bool.and_eq_true_iff.mp he_p).1
    · refine List.pairwise_map.mpr ?_
      have hsub_t : ((((unifiedSolution dep lookahead c u knobs).states w la n).views
          h).filter fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound)).Sublist
          ((((unifiedSolution dep lookahead c u knobs).states w la n).views h).filter
            isTimerEvent) := by
        have hswap : ((((unifiedSolution dep lookahead c u knobs).states w la n).views
            h).filter fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound))
            = ((((unifiedSolution dep lookahead c u knobs).states w la n).views
              h).filter isTimerEvent).filter fun e => decide (now - e.reading ≤ physRateBound) := by
          rw [List.filter_filter]
          apply congrArg (fun f => List.filter f _)
          funext e; exact Bool.and_comm _ _
        rw [hswap]; exact List.filter_sublist
      exact hgrid.view_strict.sublist hsub_t
    · intro x hx; obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
      obtain ⟨he_v, he_p⟩ := List.mem_filter.mp he'
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp he_p
      have hle := of_decide_eq_true h2
      have hlt := htm_gt e he_v h1
      change now = (m : ℝ) * up.base.tick at hm_eq
      exact ⟨by linarith, by linarith⟩
  -- Step 4: under `RealisticDeployContract`, `pingMsgs = pongMsgs = reportMsgs ≥ 4` and
  -- `tick = physRateBound / (pingMsgs - 2)`, so `⌊physRateBound / tick⌋ + 1 ≤ pingMsgs`.
  have hpm_eq : 4 ≤ up.base.pingMsgs ∧ up.base.pongMsgs = up.base.pingMsgs
      ∧ up.base.reportMsgs = up.base.pingMsgs
      ∧ up.base.tick = physRateBound / ((up.base.pingMsgs - 2 : ℕ) : ℝ) := by
    have hmsg := hC.messages_ge
    have hbuf := hC.capBuf_ge_two
    have hpm4 : 4 ≤ up.base.pingMsgs := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams, cfg, UnifiedConfig.ofDeployment,
        UnifiedConfig.capBlock]
      rw [Nat.max_eq_right (dep.devBlockSize_pos none)]
      exact le_min hctrl_lo (by omega)
    refine ⟨hpm4, rfl, rfl, ?_⟩
    dsimp only [up, paramsOfDeployment, deriveUnifiedParams, cfg, UnifiedConfig.ofDeployment,
      UnifiedConfig.capBlock] at hpm4 ⊢
    exact ite_eq_left (by omega)
  have hfl_eq : Nat.floor (physRateBound / up.base.tick) = up.base.pingMsgs - 2 := by
    rw [hpm_eq.2.2.2]
    have hpr : (0 : ℝ) < physRateBound := by unfold physRateBound; norm_num
    have hden : (0 : ℝ) < ((up.base.pingMsgs - 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    rw [div_div_cancel₀ hpr.ne', Nat.floor_natCast]
  have hbud_eq : (unifiedLaneBudget up.base l).1 = up.base.pingMsgs := by
    rcases hl with rfl | rfl | ⟨_, rfl, _⟩
    · rfl
    · exact hpm_eq.2.1
    · exact hpm_eq.2.2.1
  refine ⟨?_, hfr0⟩
  unfold laneRecentLen
  rw [hbud_eq]; rw [List.length_map] at hts_len; omega

end TimerGridAndLaneRoom

/-! ## Section 2: Unconditional `BlockAlignedHeld` & local-in-time `InHeld` no-eviction -/

section BlockAlignedHeldSection

variable [DecidableEq H]

/-- Strictly sorted, non-adjacent interval list (`iv₁.2 + 1 < iv₂.1`) where every interval is
non-empty and aligned to capture block size `B` (`B ∣ iv.1 ∧ B ∣ (iv.2 + 1)`). -/
def BlockAlignedHeld (B : ℕ) (ranges : List (ℕ × ℕ)) : Prop :=
  (∀ iv ∈ ranges, iv.1 ≤ iv.2 ∧ B ∣ iv.1 ∧ B ∣ (iv.2 + 1))
    ∧ ranges.Pairwise (fun a b => a.2 + 1 < b.1)

/-- Strictly sorted non-adjacent interval list without alignment constraint. -/
def StrictlySortedHeld (ranges : List (ℕ × ℕ)) : Prop :=
  (∀ iv ∈ ranges, iv.1 ≤ iv.2) ∧ ranges.Pairwise (fun a b => a.2 + 1 < b.1)

private theorem insertHeld_mem_gt_gen {lo' : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (n : ℕ), (∀ x ∈ l, lo' < x.1) → lo' < n →
      ∀ y ∈ insertHeld l n, lo' < y.1
  | [], n, _, hn, y, hy => by simp [insertHeld] at hy; subst hy; exact hn
  | (lo, hi) :: tl, n, hl, hn, y, hy => by
      have ha : lo' < lo := hl (lo, hi) List.mem_cons_self
      have htl : ∀ x ∈ tl, lo' < x.1 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      unfold insertHeld at hy; split_ifs at hy
      · rcases List.mem_cons.mp hy with rfl | hy'; exact hn; exact hl y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'; exact hn; exact htl y hy'
      · exact hl y hy
      · cases tl with
        | nil => simp at hy; subst hy; exact ha
        | cons _ _ =>
            dsimp only at hy; split_ifs at hy
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact ha
              · exact htl y (List.mem_cons_of_mem _ hy')
            · rcases List.mem_cons.mp hy with rfl | hy'; exact ha; exact htl y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact insertHeld_mem_gt_gen tl n htl hn y hy'

/-- `insertHeld` preserves `StrictlySortedHeld` for **arbitrary** (possibly out-of-order) `n`. -/
theorem insertHeld_strictlySorted :
    ∀ (ranges : List (ℕ × ℕ)) (n : ℕ), StrictlySortedHeld ranges →
      StrictlySortedHeld (insertHeld ranges n)
  | [], n, _ => ⟨fun iv hiv => by simp [insertHeld] at hiv; subst hiv; omega, by simp [insertHeld]⟩
  | (lo, hi) :: tl, n, hs => by
      have hhd := hs.1 (lo, hi) List.mem_cons_self
      have hpw := List.pairwise_cons.mp hs.2
      have htl : StrictlySortedHeld tl :=
        ⟨fun iv hiv => hs.1 iv (List.mem_cons_of_mem _ hiv), hpw.2⟩
      unfold insertHeld; split_ifs with h1 h2 h3 h4
      · refine ⟨fun iv hiv => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, hs.2⟩⟩
        · rcases List.mem_cons.mp hiv with rfl | hiv'; omega; exact hs.1 iv hiv'
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact h1
          · have := hpw.1 b hb'; omega
      · refine ⟨fun iv hiv => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw.2⟩⟩
        · rcases List.mem_cons.mp hiv with rfl | hiv'
          · dsimp only; omega
          · exact htl.1 iv hiv'
        · exact hpw.1 b hb
      · exact hs
      · cases tl with
        | nil =>
            exact ⟨fun iv hiv => by simp at hiv; subst hiv; omega, by simp⟩
        | cons b tl2 =>
            rcases b with ⟨lo2, hi2⟩
            have hb_le := htl.1 (lo2, hi2) List.mem_cons_self
            have hpw2 := List.pairwise_cons.mp hpw.2
            have hlo_lt := hpw.1 (lo2, hi2) List.mem_cons_self
            dsimp only; split_ifs with hm
            · refine ⟨fun iv hiv => ?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, hpw2.2⟩⟩
              · rcases List.mem_cons.mp hiv with rfl | hiv'
                · omega
                · exact htl.1 iv (List.mem_cons_of_mem _ hiv')
              · exact hpw2.1 c hc
            · refine ⟨fun iv hiv => ?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, hpw.2⟩⟩
              · rcases List.mem_cons.mp hiv with rfl | hiv'
                · omega
                · exact htl.1 iv hiv'
              · rcases List.mem_cons.mp hc with rfl | hc'
                · dsimp only at hlo_lt ⊢; omega
                · have := hpw2.1 c hc'; dsimp only at hlo_lt ⊢; omega
      · have ih := insertHeld_strictlySorted tl n htl
        refine ⟨fun iv hiv => ?_, List.pairwise_cons.mpr
          ⟨insertHeld_mem_gt_gen tl n hpw.1 (by omega), ih.2⟩⟩
        rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact hhd
        · exact ih.1 iv hiv'

/-- Upper bound preservation of `insertHeld`: if all existing intervals have `iv.2 < M` and
`n < M`, then all intervals in `insertHeld ranges n` have `iv.2 < M`. -/
theorem insertHeld_hi_lt {M : ℕ} :
    ∀ (ranges : List (ℕ × ℕ)) (n : ℕ), (∀ iv ∈ ranges, iv.2 < M) → n < M →
      ∀ iv ∈ insertHeld ranges n, iv.2 < M
  | [], n, _, hn, iv, hiv => by simp [insertHeld] at hiv; subst hiv; exact hn
  | (lo, hi) :: tl, n, hlt, hn, iv, hiv => by
      have ha : hi < M := hlt (lo, hi) List.mem_cons_self
      have htl : ∀ x ∈ tl, x.2 < M := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      unfold insertHeld at hiv; split_ifs at hiv
      · rcases List.mem_cons.mp hiv with rfl | hiv'; exact hn; exact hlt iv hiv'
      · rcases List.mem_cons.mp hiv with rfl | hiv'; exact ha; exact htl iv hiv'
      · exact hlt iv hiv
      · cases tl with
        | nil => simp at hiv; subst hiv; exact hn
        | cons b tl2 =>
            dsimp only at hiv; split_ifs at hiv
            · rcases List.mem_cons.mp hiv with rfl | hiv'
              · exact htl b List.mem_cons_self
              · exact htl iv (List.mem_cons_of_mem _ hiv')
            · rcases List.mem_cons.mp hiv with rfl | hiv'; exact hn; exact htl iv hiv'
      · rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact ha
        · exact insertHeld_hi_lt tl n htl hn iv hiv'

/-- If `StrictlySortedHeld ranges` and every interval in `ranges` has length `≥ 1` and is
block-aligned (`B ∣ iv.1 ∧ B ∣ (iv.2 + 1)`) with `iv.2 < (bMax + 1) * B` (`0 < B`), then any
tail of `ranges` whose elements all have `lo > j` has length at most `bMax - j / B`! -/
theorem blockAligned_tail_length_le {B : ℕ} (hB : 0 < B) {bMax j : ℕ} :
    ∀ (l : List (ℕ × ℕ)), BlockAlignedHeld B l →
      (∀ iv ∈ l, j < iv.1 ∧ iv.2 < (bMax + 1) * B) → l.length ≤ bMax - j / B
  | [], _, _ => Nat.zero_le _
  | iv :: tl, hal, hmem => by
      obtain ⟨h1, h2⟩ := hmem iv List.mem_cons_self
      obtain ⟨hle, hdiv1, hdiv2⟩ := hal.1 iv List.mem_cons_self
      have hpw := List.pairwise_cons.mp hal.2
      have htl_al : BlockAlignedHeld B tl :=
        ⟨fun x hx => hal.1 x (List.mem_cons_of_mem _ hx), hpw.2⟩
      have hq_gt : j / B < iv.1 / B := by
        obtain ⟨k, hk⟩ := hdiv1; rw [hk, Nat.mul_div_cancel_left _ hB]
        exact Nat.div_lt_of_lt_mul (by omega)
      have hq_le : iv.1 / B ≤ iv.2 / B := Nat.div_le_div_right hle
      have hq2_le : iv.2 / B ≤ bMax := by
        have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : iv.2 < B * (bMax + 1)); omega
      have htl_mem : ∀ x ∈ tl, iv.2 < x.1 ∧ x.2 < (bMax + 1) * B := fun x hx =>
        ⟨by have := hpw.1 x hx; omega, (hmem x (List.mem_cons_of_mem _ hx)).2⟩
      have ih := blockAligned_tail_length_le hB (bMax := bMax) (j := iv.2) tl htl_al htl_mem
      simp only [List.length_cons]; omega

/-- **Local-in-time `addHeld` no-eviction lemma (`inHeld_drop_of_blockAligned`):**
for ANY block-aligned `merged : List (ℕ × ℕ)` with `InHeld merged j` and every interval bounded by
`(bMax + 1) * B`, if `bMax - j / B < cap`, then `InHeld (merged.drop (merged.length - cap)) j` —
completely independent of how many intervals lie below `j`! -/
theorem inHeld_drop_of_blockAligned {B cap bMax j : ℕ} (hB : 0 < B) {merged : List (ℕ × ℕ)}
    (hal : BlockAlignedHeld B merged) (hlt : ∀ iv ∈ merged, iv.2 < (bMax + 1) * B)
    (hin : InHeld merged j) (hrecent : bMax - j / B < cap) :
    InHeld (merged.drop (merged.length - cap)) j := by
  obtain ⟨iv, hiv, h1, h2⟩ := hin
  obtain ⟨i, hi, hiv_eq⟩ := List.getElem_of_mem hiv
  -- Every interval at index `i' > i` in `merged` has `lo > j`, giving `≤ bMax - j / B` of them.
  have htail_al : BlockAlignedHeld B (merged.drop (i + 1)) :=
    ⟨fun x hx => hal.1 x (List.mem_of_mem_drop hx), hal.2.sublist (List.drop_sublist _ _)⟩
  have htail_mem : ∀ x ∈ merged.drop (i + 1), j < x.1 ∧ x.2 < (bMax + 1) * B := fun x hx => by
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop] at hxk
    have hlt_pw := (List.pairwise_iff_getElem.mp hal.2) i (i + 1 + k) hi
      (by rw [List.length_drop] at hk; omega) (by omega)
    rw [hiv_eq, hxk] at hlt_pw
    exact ⟨by omega, hlt x (List.mem_of_mem_drop hx)⟩
  have htail_len := blockAligned_tail_length_le hB (bMax := bMax) (j := j) _ htail_al htail_mem
  rw [List.length_drop] at htail_len
  have hi_ge : merged.length - cap ≤ i := by omega
  refine ⟨iv, ?_, h1, h2⟩
  have hidx : i - (merged.length - cap) < (merged.drop (merged.length - cap)).length := by
    rw [List.length_drop]; omega
  have hget : (merged.drop (merged.length - cap))[i - (merged.length - cap)]'hidx = iv := by
    rw [List.getElem_drop]
    have heq : merged.length - cap + (i - (merged.length - cap)) = i := by omega
    simpa [heq] using hiv_eq
  rw [← hget]; exact List.getElem_mem hidx

private theorem inHeld_insertHeld_imp {a x : ℕ} :
    ∀ (l : List (ℕ × ℕ)), WellFormedHeld l → InHeld (insertHeld l a) x → x = a ∨ InHeld l x
  | [], _, ⟨z, hz, a1, a2⟩ => by simp [insertHeld] at hz; subst hz; exact Or.inl (by omega)
  | (lo, hi) :: rest, hwl, hin => by
      have hlo := hwl (lo, hi) List.mem_cons_self
      have hrest : WellFormedHeld rest := fun z hz => hwl z (List.mem_cons_of_mem _ hz)
      unfold insertHeld at hin; split_ifs at hin
      · obtain ⟨z, hz, a1, a2⟩ := hin
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (by omega)
        · exact Or.inr ⟨z, hz', a1, a2⟩
      · obtain ⟨z, hz, a1, a2⟩ := hin
        rcases List.mem_cons.mp hz with rfl | hz'
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨(lo, hi), List.mem_cons_self, by omega, a2⟩
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz', a1, a2⟩
      · exact Or.inr hin
      · cases rest with
        | nil =>
            obtain ⟨z, hz, a1, a2⟩ := hin; simp at hz; subst hz
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, by omega⟩
        | cons v rest2 =>
            rcases v with ⟨lo2, hi2⟩; dsimp only at hin
            have hlo2 := hrest (lo2, hi2) List.mem_cons_self
            split_ifs at hin
            · obtain ⟨z, hz, a1, a2⟩ := hin
              rcases List.mem_cons.mp hz with rfl | hz'
              · by_cases hxa : x = a
                · exact Or.inl hxa
                · by_cases hxh : x ≤ hi
                  · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, hxh⟩
                  · exact Or.inr
                      ⟨(lo2, hi2), List.mem_cons_of_mem _ List.mem_cons_self, by omega, a2⟩
              · exact Or.inr
                  ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'), a1, a2⟩
            · obtain ⟨z, hz, a1, a2⟩ := hin
              rcases List.mem_cons.mp hz with rfl | hz'
              · by_cases hxa : x = a
                · exact Or.inl hxa
                · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, by omega⟩
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz', a1, a2⟩
      · obtain ⟨z, hz, a1, a2⟩ := hin
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, a2⟩
        · exact (inHeld_insertHeld_imp rest hrest ⟨z, hz', a1, a2⟩).imp_right
            fun ⟨z', hz'', b1, b2⟩ => ⟨z', List.mem_cons_of_mem _ hz'', b1, b2⟩

private theorem inHeld_foldl_insertHeld_iff :
    ∀ (fs : List ℕ) (rs : List (ℕ × ℕ)), WellFormedHeld rs →
      ∀ x, InHeld (fs.foldl insertHeld rs) x ↔ InHeld rs x ∨ x ∈ fs
  | [], _, _, _ => by simp
  | a :: tl, rs, hrs, x => by
      rw [List.foldl_cons, inHeld_foldl_insertHeld_iff tl _ (wellFormedHeld_insertHeld hrs a)]
      constructor
      · rintro (h1 | h2)
        · rcases inHeld_insertHeld_imp rs hrs h1 with rfl | hr
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hr
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rintro (hr | hmem)
        · exact Or.inl (inHeld_insertHeld_of_inHeld hrs hr a)
        · rcases List.mem_cons.mp hmem with rfl | htl'
          · exact Or.inl (inHeld_insertHeld_self hrs x)
          · exact Or.inr htl'

/-- Inserting a whole capture block `[b * B, (b + 1) * B)` into a `BlockAlignedHeld B` list
preserves `BlockAlignedHeld B`! -/
theorem foldl_insertHeld_block_aligned {B : ℕ} (_hB : 0 < B) (b : ℕ) {ranges : List (ℕ × ℕ)}
    (hal : BlockAlignedHeld B ranges) :
    BlockAlignedHeld B ((List.range' (b * B) B).foldl insertHeld ranges) := by
  have hss : StrictlySortedHeld ((List.range' (b * B) B).foldl insertHeld ranges) := by
    have hstep : ∀ (fs : List ℕ) (rs : List (ℕ × ℕ)), StrictlySortedHeld rs →
        StrictlySortedHeld (fs.foldl insertHeld rs) := fun fs => by
      induction fs with
      | nil => intro _ h; exact h
      | cons a tl ih => intro rs hrs; exact ih _ (insertHeld_strictlySorted rs a hrs)
    exact hstep _ _ ⟨fun iv hiv => (hal.1 iv hiv).1, hal.2⟩
  have hiff : ∀ x, InHeld ((List.range' (b * B) B).foldl insertHeld ranges) x ↔
      InHeld ranges x ∨ x ∈ List.range' (b * B) B :=
    inHeld_foldl_insertHeld_iff _ _ fun x hx => (hal.1 x hx).1
  refine ⟨fun iv hiv => ⟨hss.1 iv hiv, ?_, ?_⟩, hss.2⟩
  · have hin_lo : InHeld ((List.range' (b * B) B).foldl insertHeld ranges) iv.1 :=
      ⟨iv, hiv, le_rfl, hss.1 iv hiv⟩
    by_cases h0 : iv.1 = 0
    · rw [h0]; exact dvd_zero B
    · have hnot_pred : ¬ InHeld ((List.range' (b * B) B).foldl insertHeld ranges) (iv.1 - 1) := by
        rintro ⟨iv', hiv', h1, h2⟩
        obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hiv
        obtain ⟨i', hi', hi'eq⟩ := List.getElem_of_mem hiv'
        rcases lt_trichotomy i' i with hlt | rfl | hgt
        · have hgap := (List.pairwise_iff_getElem.mp hss.2) i' i hi' hi hlt
          rw [hi'eq, hieq] at hgap; omega
        · have heq := hi'eq.symm.trans hieq; subst heq; omega
        · have hgap := (List.pairwise_iff_getElem.mp hss.2) i i' hi hi' hgt
          have hle1 := hss.1 iv hiv; have hle2 := hss.1 iv' hiv'
          rw [hi'eq, hieq] at hgap; omega
      rcases (hiff iv.1).mp hin_lo with ⟨ivR, hivR, hR1, hR2⟩ | hblk
      · have hnotR : ¬ InHeld ranges (iv.1 - 1) := fun h => hnot_pred ((hiff _).mpr (Or.inl h))
        have heq_lo : iv.1 = ivR.1 := by
          by_contra hne
          exact hnotR ⟨ivR, hivR, by omega, by omega⟩
        rw [heq_lo]; exact (hal.1 ivR hivR).2.1
      · have hnotB : iv.1 - 1 ∉ List.range' (b * B) B :=
          fun h => hnot_pred ((hiff _).mpr (Or.inr h))
        rw [List.mem_range'_1] at hblk hnotB
        have heq_lo : iv.1 = b * B := by omega
        rw [heq_lo]; exact dvd_mul_left B b
  · have hin_hi : InHeld ((List.range' (b * B) B).foldl insertHeld ranges) iv.2 :=
      ⟨iv, hiv, hss.1 iv hiv, le_rfl⟩
    have hnot_succ : ¬ InHeld ((List.range' (b * B) B).foldl insertHeld ranges) (iv.2 + 1) := by
      rintro ⟨iv', hiv', h1, h2⟩
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hiv
      obtain ⟨i', hi', hi'eq⟩ := List.getElem_of_mem hiv'
      rcases lt_trichotomy i' i with hlt | rfl | hgt
      · have hgap := (List.pairwise_iff_getElem.mp hss.2) i' i hi' hi hlt
        have hle1 := hss.1 iv hiv; have hle2 := hss.1 iv' hiv'
        rw [hi'eq, hieq] at hgap; omega
      · have heq := hi'eq.symm.trans hieq; subst heq; omega
      · have hgap := (List.pairwise_iff_getElem.mp hss.2) i i' hi hi' hgt
        rw [hi'eq, hieq] at hgap; omega
    rcases (hiff iv.2).mp hin_hi with ⟨ivR, hivR, hR1, hR2⟩ | hblk
    · have hnotR : ¬ InHeld ranges (iv.2 + 1) := fun h => hnot_succ ((hiff _).mpr (Or.inl h))
      have heq_hi : iv.2 = ivR.2 := by
        by_contra hne
        exact hnotR ⟨ivR, hivR, by omega, by omega⟩
      rw [heq_hi]; exact (hal.1 ivR hivR).2.2
    · have hnotB : iv.2 + 1 ∉ List.range' (b * B) B :=
        fun h => hnot_succ ((hiff _).mpr (Or.inr h))
      rw [List.mem_range'_1] at hblk hnotB
      have heq_hi : iv.2 + 1 = (b + 1) * B := by rw [Nat.add_mul, one_mul]; omega
      rw [heq_hi]; exact dvd_mul_left B (b + 1)

/-- Dropping a prefix preserves `BlockAlignedHeld B`. -/
theorem blockAlignedHeld_drop {B : ℕ} {ranges : List (ℕ × ℕ)} (hal : BlockAlignedHeld B ranges)
    (k : ℕ) : BlockAlignedHeld B (ranges.drop k) :=
  ⟨fun iv hiv => hal.1 iv (List.mem_of_mem_drop hiv), hal.2.sublist (List.drop_sublist k ranges)⟩

end BlockAlignedHeldSection

/-! ## Section 3: Host-agnostic device rings & deterministic ERM bounds -/

section DeviceRingsAndErm

variable [DecidableEq H]

/-- Host-agnostic cross-checked capture device report stored in `capRing`. -/
def unifiedCapSafeRep (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (w : World H R) (b : ℕ) :
    ℝ :=
  let Dc := (dep.devBlockSize none : ℝ) / dep.rate
  devSafeReport knobs.cbJitterTol (devBiasTol knobs.biasTolFloor Dc (-Dc)) (-Dc)
    ((w.clock dep.sender).read (w.source.handed b)) (w.source.reported b)

/-- Host-agnostic cross-checked speaker device report stored in `outRing r` (works for BOTH local
and remote speakers!). -/
def unifiedOutSafeRep (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (w : World H R)
    (r : Fin R) (b : ℕ) : ℝ :=
  let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
  devSafeReport knobs.cbJitterTol (devBiasTol knobs.biasTolFloor Ds (dep.speakerLead r))
    (dep.speakerLead r)
    ((w.clock (dep.host r)).read ((w.speaker r).asked b)) ((w.speaker r).reported b)

private theorem pushBounded_deviceRing_step_gen (cap : ℕ) (tcb rep : ℕ → ℝ) (b : ℕ) :
    pushBounded cap (b, tcb b, rep b) (if b = 0 then [] else deviceRing cap tcb rep (b - 1))
      = deviceRing cap tcb rep b := by
  have hrc : ∀ s n : ℕ, List.range' s (n + 1) = List.range' s n ++ [s + n] := fun s n => by
    induction n generalizing s with
    | zero => simp [List.range'_succ]
    | succ m ih => rw [List.range'_succ, ih (s + 1), List.range'_succ, List.cons_append]; ac_rfl
  unfold deviceRing lastBlocks pushBounded
  cases b with
  | zero =>
      simp only [↓reduceIte, List.nil_append, List.length_nil, Nat.zero_add]
      by_cases hcap : cap = 0
      · subst hcap; simp
      · rw [show 1 - cap = 0 by omega, List.drop_zero]; simp
  | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.length_map,
        List.length_range']
      by_cases hlt : k + 1 < cap
      · have h1 : k + 1 - cap = 0 := by omega
        have h2 : k + 1 + 1 - cap = 0 := by omega
        rw [h1, h2]
        simp only [Nat.sub_zero, show k + 1 + 1 - cap = 0 by omega, List.drop_zero]
        rw [hrc 0 (k + 1), List.map_append]; simp
      · by_cases hcap0 : cap = 0
        · subst hcap0; simp
        · have hge : cap ≤ k + 1 := Nat.le_of_not_lt hlt
          have hdrop : k + 1 - (k + 1 - cap) + 1 - cap = 1 := by omega
          rw [hdrop, List.drop_append]
          have h1le : 1 ≤ ((List.range' (k + 1 - cap) (k + 1 - (k + 1 - cap))).map
                fun i => (i, tcb i, rep i)).length := by simp; omega
          rw [show 1 - ((List.range' (k + 1 - cap) (k + 1 - (k + 1 - cap))).map
              fun i => (i, tcb i, rep i)).length = 0 by omega, List.drop_zero, ← List.map_drop,
            List.drop_range']
          have hlo : k + 1 - cap + 1 = k + 1 + 1 - cap := by omega
          have hcnt : k + 1 - (k + 1 - cap) - 1 = k + 1 - (k + 1 + 1 - cap) := by omega
          rw [hlo, hcnt, show k + 1 + 1 - (k + 1 + 1 - cap) = (k + 1 - (k + 1 + 1 - cap)) + 1 by
            omega, hrc, List.map_append]
          simp [show k + 1 + 1 - cap + (k + 1 - (k + 1 + 1 - cap)) = k + 1 by omega]

private theorem unifiedStepHost_devRings_other (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h₀ : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    ((∀ frames rep, e.obs ≠ .handed frames rep) →
      (unifiedStepHost Nat.floor Int.floor cfg up h₀ st e).1.capCount = st.capCount
        ∧ (unifiedStepHost Nat.floor Int.floor cfg up h₀ st e).1.capRing = st.capRing)
    ∧ (∀ r : Fin R, (∀ outs rep, e.obs ≠ .asked r outs rep) →
      (unifiedStepHost Nat.floor Int.floor cfg up h₀ st e).1.outCount r = st.outCount r
        ∧ (unifiedStepHost Nat.floor Int.floor cfg up h₀ st e).1.outRing r = st.outRing r) := by
  unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  have h0 : st0.capCount = st.capCount ∧ st0.capRing = st.capRing
      ∧ st0.outCount = st.outCount ∧ st0.outRing = st.outRing := by
    dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · intro hne; cases hobs : e.obs with
    | handed f r => exact (hne f r hobs).elim
    | asked _ _ _ => exact ⟨h0.1, h0.2.1⟩
    | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> exact ⟨h0.1, h0.2.1⟩
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact ⟨h0.1, h0.2.1⟩
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            by_cases hh : h₀ = cfg.sender
            · simp only [hh, ↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base
              cases pe _ _ <;> exact ⟨h0.1, h0.2.1⟩
            · simp only [hh, ↓reduceIte]; split_ifs <;> exact ⟨h0.1, h0.2.1⟩
        | sync _ =>
            dsimp only; split_ifs; · exact ⟨h0.1, h0.2.1⟩
            · unfold unifiedApplySync; dsimp only; split_ifs <;> exact ⟨h0.1, h0.2.1⟩
        | audio _ _ _ _ _ _ =>
            dsimp only; split_ifs; · exact ⟨h0.1, h0.2.1⟩
            · unfold unifiedReceiveAudio unifiedApplySync; dsimp only
              split_ifs <;> exact ⟨h0.1, h0.2.1⟩
        | feedback _ _ _ =>
            dsimp only; split_ifs
            · unfold unifiedReceiveFeedback; exact ⟨h0.1, h0.2.1⟩
            · exact ⟨h0.1, h0.2.1⟩
  · intro r hne; cases hobs : e.obs with
    | handed _ _ => dsimp only [unifiedStepHanded]; exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
    | asked r' o' rep' =>
        have hrr : r' ≠ r := fun heq => hne o' rep' (by rw [hobs, heq])
        simp [unifiedStepAsked, Function.update_of_ne (Ne.symm hrr), h0.2.2.1, h0.2.2.2]
    | timer =>
        unfold unifiedStepTimer; dsimp only
        split_ifs <;> exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ =>
            dsimp only; split_ifs <;> exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            by_cases hh : h₀ = cfg.sender
            · simp only [hh, ↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base
              cases pe _ _ <;> exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
            · simp only [hh, ↓reduceIte]
              split_ifs <;> exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
        | sync _ =>
            dsimp only; split_ifs; · exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
            · unfold unifiedApplySync; dsimp only
              split_ifs <;> exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
        | audio _ _ _ _ _ _ =>
            dsimp only; split_ifs; · exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
            · unfold unifiedReceiveAudio unifiedApplySync; dsimp only
              split_ifs <;> exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
        | feedback _ _ _ =>
            dsimp only; split_ifs
            · unfold unifiedReceiveFeedback; exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩
            · exact ⟨by rw [h0.2.2.1], by rw [h0.2.2.2]⟩

private theorem unifiedStepHost_handed_devRing (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h₀ : H) (st : UnifiedState H R ℝ) (now rep : ℝ) (frames : List (ℕ × ℝ)) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h₀ st ⟨now, .handed frames rep⟩).1
    let b := st.capCount
    let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
    let safeReported := devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur) now rep
    let safeRep := safeReported - ((first : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / cfg.rate
    st'.capCount = b + 1
      ∧ st'.capRing = pushBounded (2 * up.base.devWin) (b, now, safeRep) st.capRing := by
  unfold unifiedStepHost; dsimp only [unifiedStepHanded]
  by_cases ht : st.ticking = true
  · simp [ht]
  · simp [ht]

private theorem unifiedStepHost_asked_devRing (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h₀ : H) (st : UnifiedState H R ℝ) (now rep : ℝ) (r : Fin R) (outs : List ℕ) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h₀ st ⟨now, .asked r outs rep⟩).1
    let b := st.outCount r
    let first := outs.head?.getD 0
    let outD := cfg.outBlockDur r
    let safeReported := devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now rep
    let safeRep := safeReported - ((first : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
    st'.outCount r = b + 1
      ∧ st'.outRing r = pushBounded (2 * up.base.devWin) (b, now, safeRep) (st.outRing r) := by
  unfold unifiedStepHost; dsimp only [unifiedStepAsked]
  by_cases ht : st.ticking = true
  · simp [ht]
  · simp [ht]

private theorem runUnifiedHostStep_append_one (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h₀ : H) (vs : List (Event H R (Msg H R ℝ × CodedSend)))
    (ev : Event H R (Msg H R ℝ × CodedSend)) :
    (runUnifiedHostStep Nat.floor Int.floor cfg up h₀ ((vs ++ [ev]).map toHostEvent)).1
      = (unifiedStepHost Nat.floor Int.floor cfg up h₀
          (runUnifiedHostStep Nat.floor Int.floor cfg up h₀ (vs.map toHostEvent)).1
          (toHostEvent ev)).1 := by
  rw [List.map_append, List.map_singleton]; unfold runUnifiedHostStep
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem handle_handedNext_askedNext {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).handedNext = st.handedNext
      ∧ (st.handle σ w la h t obs).askedNext = st.askedNext := by
  have hf := CodedState.sendAll_fields w h t (st.held h ∪ obs.frames)
    (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends (st.observe w h t obs)
  exact ⟨hf.2.2.1, hf.2.2.2.1⟩

private theorem unifiedHostStateAt_of_views (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ)
    {vs : List (Event H R (Msg H R ℝ × CodedSend))}
    (hv : ((unifiedSolution dep lookahead c u knobs).states w la n).views h = vs) :
    unifiedHostStateAt dep lookahead c u knobs w la h n
      = (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h (vs.map toHostEvent)).1 := by
  unfold unifiedHostStateAt; rw [hv]

/-- **Host-agnostic `capCount` / `capRing` / `outCount` / `outRing` invariant** along every
`UnifiedWorld` run of `unifiedSolution` (valid for ALL hosts — local AND remote!):
at every step `n`, `dep.sender` has `capCount = handedNext` and exact `capRing`, and EVERY
speaker `r : Fin R` (local OR remote!) has `outCount r = askedNext r` and exact `outRing r` on
`dep.host r`! -/
theorem unifiedHostStateAt_devRings_exact (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let cs := σ.states w la n
    let stS := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    let devCap := 2 * (2 * (knobs.devWinHalf : ℕ) + 1)
    stS.capCount = cs.handedNext
      ∧ stS.capRing = (if cs.handedNext = 0 then []
          else deviceRing devCap (fun b => (w.clock dep.sender).read (w.source.handed b))
            (unifiedCapSafeRep dep knobs w) (cs.handedNext - 1))
      ∧ (∀ r : Fin R,
          let stR := unifiedHostStateAt dep lookahead c u knobs w la (dep.host r) n
          stR.outCount r = cs.askedNext r
            ∧ stR.outRing r = (if cs.askedNext r = 0 then []
                else deviceRing devCap
                  (fun b => (w.clock (dep.host r)).read ((w.speaker r).asked b))
                  (unifiedOutSafeRep dep knobs w r) (cs.askedNext r - 1))) := by
  intro σ w
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  set devCap := 2 * (2 * (knobs.devWinHalf : ℕ) + 1)
  have hdevW : 2 * up.base.devWin = devCap := rfl
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
      obtain ⟨ihCC, ihCR, ihOut⟩ := ih
      set cs := σ.states w la k
      obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
      have hmem := (earliest_spec _ _ _ he₀).1
      have hstep_eq : σ.states w la (k + 1) = cs.step σ w la := rfl
      rcases cs.toState.mem_due hmem with rfl | ⟨r₀, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · -- Case 1: `.handed cs.handedNext` on `w.sender = dep.sender`
        have hnext : σ.states w la (k + 1) =
            { cs.handle σ w la dep.sender (w.source.handed cs.handedNext)
                (.handed ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
                  (w.source.reported cs.handedNext)) with handedNext := cs.handedNext + 1 } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext),
            .handed ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
              (w.source.reported cs.handedNext)⟩
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views dep.sender (cs.views dep.sender ++ [ev]) h' := fun h' => by
          rw [hnext]; exact congrFun (handle_views_eq σ w la cs dep.sender _ _) h'
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext + 1 := by rw [hnext]
        have han : (σ.states w la (k + 1)).askedNext = cs.askedNext := by
          rw [hnext]; exact (handle_handedNext_askedNext σ w la cs dep.sender _ _).2
        have hstS : unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
            = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
                (toHostEvent ev)).1 := by
          rw [unifiedHostStateAt_of_views dep lookahead c u knobs w la dep.sender
            (k + 1) (hv_eq dep.sender), Function.update_self, runUnifiedHostStep_append_one]; rfl
        have hstS_upd := unifiedStepHost_handed_devRing cfg up dep.sender
          (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
          ((w.clock dep.sender).read (w.source.handed cs.handedNext))
          (w.source.reported cs.handedNext)
          ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
        refine ⟨?_, ?_, fun r => ?_⟩
        · rw [hstS, hhn]; exact hstS_upd.1.trans (congrArg (· + 1) ihCC)
        · rw [hstS, hhn]; refine hstS_upd.2.trans ?_
          rw [ihCC, ihCR, hdevW]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hfirst : (((w.source.brings cs.handedNext).map fun n => (n, w.target n)).head?.map
              Prod.fst).getD (cs.handedNext * cfg.capBlock) = cs.handedNext * cfg.capBlock := by
            change (((if w.source.kept cs.handedNext then w.source.block cs.handedNext else []).map
              _).head?.map Prod.fst).getD _ = _
            by_cases hk : w.source.kept cs.handedNext = true
            · rw [ite_eq_left hk]
              have hblk : w.source.block cs.handedNext
                  = List.range' (cs.handedNext * dep.devBlockSize none)
                      (dep.devBlockSize none) := by
                change List.range' (cs.handedNext * dep.devBlockSize none)
                  ((cs.handedNext + 1) * dep.devBlockSize none
                    - cs.handedNext * dep.devBlockSize none) = _
                rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
              rw [hblk]
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (dep.devBlockSize_pos none).ne'
              rw [hm, List.range'_succ]; simp only [List.map_cons, List.head?_cons,
                Option.map_some, Option.getD_some, cfg, UnifiedConfig.ofDeployment,
                UnifiedConfig.capBlock, Nat.max_eq_right (dep.devBlockSize_pos none)]
              rw [hm]
            · rw [ite_eq_right hk]; rfl
          rw [hfirst]; simp only [sub_self, zero_div, sub_zero]
          have hdur : cfg.blockDur = (dep.devBlockSize none : ℝ) / dep.rate := by
            unfold UnifiedConfig.blockDur UnifiedConfig.capBlock
            simp [cfg, UnifiedConfig.ofDeployment, Nat.max_eq_right (dep.devBlockSize_pos none)]
          rw [hdur]
          exact pushBounded_deviceRing_step_gen devCap
            (fun b => (w.clock dep.sender).read (w.source.handed b))
            (unifiedCapSafeRep dep knobs w) cs.handedNext
        · rw [han]
          rw [unifiedHostStateAt_of_views dep lookahead c u knobs w la (dep.host r)
            (k + 1) (hv_eq (dep.host r))]
          by_cases hh : dep.host r = dep.sender
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up dep.sender
              (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
                ((cs.views dep.sender).map toHostEvent)).1 (toHostEvent ev)).2 r
              (fun _ _ h => by cases h)
            have hi := ihOut r; rw [hh] at hi
            exact ⟨hstep.1.trans hi.1, hstep.2.trans hi.2⟩
          · rw [Function.update_of_ne hh]; exact ihOut r
      · -- Case 2: `.asked r₀ (cs.askedNext r₀)` on `w.host r₀ = dep.host r₀`
        have hnext : σ.states w la (k + 1) =
            { cs.handle σ w la (dep.host r₀) ((w.speaker r₀).asked (cs.askedNext r₀))
                (.asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
                  ((w.speaker r₀).reported (cs.askedNext r₀))) with
              askedNext := Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock (dep.host r₀)).read ((w.speaker r₀).asked (cs.askedNext r₀)),
            .asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
              ((w.speaker r₀).reported (cs.askedNext r₀))⟩
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views (dep.host r₀) (cs.views (dep.host r₀) ++ [ev]) h' := by
          intro h'; rw [hnext]; exact congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) h'
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by
          rw [hnext]; exact (handle_handedNext_askedNext σ w la cs (dep.host r₀) _ _).1
        have han : (σ.states w la (k + 1)).askedNext
            = Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) := by rw [hnext]
        refine ⟨?_, ?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            dep.sender (k + 1) (hv_eq dep.sender)]
          by_cases hh : dep.sender = dep.host r₀
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up (dep.host r₀)
              (runUnifiedHostStep Nat.floor Int.floor cfg up (dep.host r₀)
                ((cs.views (dep.host r₀)).map toHostEvent)).1 (toHostEvent ev)).1
              (fun _ _ h => by cases h)
            have hi := ihCC; rw [hh] at hi; exact hstep.1.trans hi
          · rw [Function.update_of_ne hh]; exact ihCC
        · rw [hhn, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            dep.sender (k + 1) (hv_eq dep.sender)]
          by_cases hh : dep.sender = dep.host r₀
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up (dep.host r₀)
              (runUnifiedHostStep Nat.floor Int.floor cfg up (dep.host r₀)
                ((cs.views (dep.host r₀)).map toHostEvent)).1 (toHostEvent ev)).1
              (fun _ _ h => by cases h)
            have hi := ihCR; rw [hh] at hi; exact hstep.2.trans hi
          · rw [Function.update_of_ne hh]; exact ihCR
        · rw [han, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hr : r = r₀
          · subst hr
            rw [Function.update_self, Function.update_self, runUnifiedHostStep_append_one]
            have hs := unifiedStepHost_asked_devRing cfg up (dep.host r)
              (unifiedHostStateAt dep lookahead c u knobs w la (dep.host r) k)
              ((w.clock (dep.host r)).read ((w.speaker r).asked (cs.askedNext r)))
              ((w.speaker r).reported (cs.askedNext r)) r ((w.speaker r).block (cs.askedNext r))
            refine ⟨hs.1.trans (congrArg (· + 1) (ihOut r).1), hs.2.trans ?_⟩
            rw [(ihOut r).1, (ihOut r).2, hdevW]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hfirst : ((w.speaker r).block (cs.askedNext r)).head?.getD 0
                = cs.askedNext r * cfg.outBlock r := by
              have hblk : (w.speaker r).block (cs.askedNext r)
                  = List.range' (cs.askedNext r * dep.devBlockSize (some (dep.device r)))
                      (dep.devBlockSize (some (dep.device r))) := by
                change List.range' (cs.askedNext r * dep.devBlockSize (some (dep.device r)))
                  ((cs.askedNext r + 1) * dep.devBlockSize (some (dep.device r))
                    - cs.askedNext r * dep.devBlockSize (some (dep.device r))) = _
                rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
              rw [hblk]
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
                (dep.devBlockSize_pos (some (dep.device r))).ne'
              rw [hm, List.range'_succ]; simp only [List.head?_cons, Option.getD_some, cfg,
                UnifiedConfig.ofDeployment, UnifiedConfig.outBlock,
                Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))]
              rw [hm]
            rw [hfirst]; simp only [sub_self, zero_div, sub_zero]
            have hdur : cfg.outBlockDur r
                = (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
              unfold UnifiedConfig.outBlockDur UnifiedConfig.outBlock
              simp [cfg, UnifiedConfig.ofDeployment,
                Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))]
            rw [hdur]
            exact pushBounded_deviceRing_step_gen devCap
              (fun b => (w.clock (dep.host r)).read ((w.speaker r).asked b))
              (unifiedOutSafeRep dep knobs w r) (cs.askedNext r)
          · rw [Function.update_of_ne hr]
            by_cases hh : dep.host r = dep.host r₀
            · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
              have hstep := (unifiedStepHost_devRings_other cfg up (dep.host r₀)
                (runUnifiedHostStep Nat.floor Int.floor cfg up (dep.host r₀)
                  ((cs.views (dep.host r₀)).map toHostEvent)).1 (toHostEvent ev)).2 r
                (fun _ _ h => by cases h; exact hr rfl)
              have hi := ihOut r; rw [hh] at hi
              exact ⟨hstep.1.trans hi.1, hstep.2.trans hi.2⟩
            · rw [Function.update_of_ne hh]; exact ihOut r
      · -- Case 3: `.arrival q`
        set cs₁ : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock cs.inFlight[q].destination).read cs.inFlight[q].arrival,
            .received cs.inFlight[q].origin cs.inFlight[q].contents (cs.brought cs.inFlight[q])
              ((w.clock cs.inFlight[q].destination).read cs.inFlight[q].reached)⟩
        have hnext : σ.states w la (k + 1) = cs₁.handle σ w la cs.inFlight[q].destination
            cs.inFlight[q].arrival ev.observation := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views cs.inFlight[q].destination
                (cs.views cs.inFlight[q].destination ++ [ev]) h' := fun h' => by
          rw [hnext]; exact congrFun (handle_views_eq σ w la cs₁ _ _ _) h'
        have hha := handle_handedNext_askedNext σ w la cs₁ cs.inFlight[q].destination
          cs.inFlight[q].arrival ev.observation
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by rw [hnext]; exact hha.1
        have han : (σ.states w la (k + 1)).askedNext = cs.askedNext := by rw [hnext]; exact hha.2
        refine ⟨?_, ?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            dep.sender (k + 1) (hv_eq dep.sender)]
          by_cases hh : dep.sender = cs.inFlight[q].destination
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up cs.inFlight[q].destination
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.inFlight[q].destination
                ((cs.views cs.inFlight[q].destination).map toHostEvent)).1 (toHostEvent ev)).1
              (fun _ _ h => by cases h)
            have hi := ihCC; rw [hh] at hi; exact hstep.1.trans hi
          · rw [Function.update_of_ne hh]; exact ihCC
        · rw [hhn, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            dep.sender (k + 1) (hv_eq dep.sender)]
          by_cases hh : dep.sender = cs.inFlight[q].destination
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up cs.inFlight[q].destination
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.inFlight[q].destination
                ((cs.views cs.inFlight[q].destination).map toHostEvent)).1 (toHostEvent ev)).1
              (fun _ _ h => by cases h)
            have hi := ihCR; rw [hh] at hi; exact hstep.2.trans hi
          · rw [Function.update_of_ne hh]; exact ihCR
        · rw [han, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hh : dep.host r = cs.inFlight[q].destination
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up cs.inFlight[q].destination
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.inFlight[q].destination
                ((cs.views cs.inFlight[q].destination).map toHostEvent)).1 (toHostEvent ev)).2 r
              (fun _ _ h => by cases h)
            have hi := ihOut r; rw [hh] at hi
            exact ⟨hstep.1.trans hi.1, hstep.2.trans hi.2⟩
          · rw [Function.update_of_ne hh]; exact ihOut r
      · -- Case 4: `.timer q`
        set cs₁ : CodedState H R (Msg H R ℝ) := { cs with timers := cs.timers.eraseIdx q }
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock cs.timers[q].host).read cs.timers[q].time, .timer⟩
        have hnext : σ.states w la (k + 1) = cs₁.handle σ w la cs.timers[q].host
            cs.timers[q].time .timer := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views cs.timers[q].host
                (cs.views cs.timers[q].host ++ [ev]) h' := fun h' => by
          rw [hnext]; exact congrFun (handle_views_eq σ w la cs₁ _ _ _) h'
        have hha :=
          handle_handedNext_askedNext σ w la cs₁ cs.timers[q].host cs.timers[q].time .timer
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by rw [hnext]; exact hha.1
        have han : (σ.states w la (k + 1)).askedNext = cs.askedNext := by rw [hnext]; exact hha.2
        refine ⟨?_, ?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            dep.sender (k + 1) (hv_eq dep.sender)]
          by_cases hh : dep.sender = cs.timers[q].host
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up cs.timers[q].host
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.timers[q].host
                ((cs.views cs.timers[q].host).map toHostEvent)).1 (toHostEvent ev)).1
              (fun _ _ h => by cases h)
            have hi := ihCC; rw [hh] at hi; exact hstep.1.trans hi
          · rw [Function.update_of_ne hh]; exact ihCC
        · rw [hhn, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            dep.sender (k + 1) (hv_eq dep.sender)]
          by_cases hh : dep.sender = cs.timers[q].host
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up cs.timers[q].host
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.timers[q].host
                ((cs.views cs.timers[q].host).map toHostEvent)).1 (toHostEvent ev)).1
              (fun _ _ h => by cases h)
            have hi := ihCR; rw [hh] at hi; exact hstep.2.trans hi
          · rw [Function.update_of_ne hh]; exact ihCR
        · rw [han, unifiedHostStateAt_of_views dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hh : dep.host r = cs.timers[q].host
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one]
            have hstep := (unifiedStepHost_devRings_other cfg up cs.timers[q].host
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.timers[q].host
                ((cs.views cs.timers[q].host).map toHostEvent)).1 (toHostEvent ev)).2 r
              (fun _ _ h => by cases h)
            have hi := ihOut r; rw [hh] at hi
            exact ⟨hstep.1.trans hi.1, hstep.2.trans hi.2⟩
          · rw [Function.update_of_ne hh]; exact ihOut r

/-- **Deterministic ERM zero-excess lemma (`chooseWindowExcess_eq_zero_of_all_zero`):**
if every speaker `r` has zero unrecovered blocks and zero counts strictly above bucket `0`
(so every recorded block had `excD = 0`), and `0 < linW ∨ 0 < c.tracking`, then
`chooseWindowExcess p tgtLat winStats r = 0` for EVERY speaker `r`! -/
theorem chooseWindowExcess_eq_zero_of_all_zero (latGrid : ℕ+) (p : ProtocolParams ℝ)
    (hM : 0 ≤ p.maxLat)
    (htrk : 0 ≤ p.weights.tracking) (hlat : 0 ≤ p.weights.latency) (hsync : 0 ≤ p.weights.sync)
    (hmis : 0 ≤ p.weights.missed) (hdisc : 0 ≤ p.weights.discontinuities) (tgtLat : ℝ)
    (hposW : 0 < unifiedExcessLinearWeight p tgtLat ∨ 0 < p.weights.tracking)
    (winStats : Fin R → SpeakerStats)
    (hzero : ∀ r : Fin R, (winStats r).unrecovered = 0
      ∧ ∀ j : Fin (latGrid + 1), (suffixStrictSums (winStats r).counts).getD j.val 0 = 0) :
    ∀ r : Fin R, chooseWindowExcess latGrid p tgtLat winStats r = 0 := by
  intro r
  set G := unifiedLatencyGrid latGrid p.maxLat
  set aboveTab := fun r' => suffixStrictSums (winStats r').counts
  set cost := excessLevelCostFromTab latGrid p tgtLat winStats aboveTab
  have hG0 : G 0 = 0 := unifiedLatencyGrid_zero latGrid p.maxLat
  have hG_nn : ∀ j, 0 ≤ G j := unifiedLatencyGrid_nonneg latGrid hM
  have hcost0 : ∀ r', cost r' 0 0 = 0 := fun r' => by
    unfold cost excessLevelCostFromTab; dsimp only
    rw [unifiedLatencyGrid_zero latGrid p.maxLat, (hzero r').1, (hzero r').2 0]; simp
  have hcost_nn : ∀ r' m j, 0 ≤ cost r' m j := fun r' m j => by
    unfold cost excessLevelCostFromTab; dsimp only
    have hlin : 0 ≤ unifiedExcessLinearWeight p tgtLat := by
      unfold unifiedExcessLinearWeight; split_ifs; exact hlat; exact le_max_left _ _
    have hr_nn : 0 ≤ if (winStats r').total = 0 then (0 : ℝ)
        else (((winStats r').unrecovered + (aboveTab r').getD j.val 0 : ℕ) : ℝ)
          / ((winStats r').total : ℝ) := by split_ifs <;> positivity
    have h1 : 0 ≤ p.weights.sync * (G j - G m) ^ 2 := mul_nonneg hsync (sq_nonneg _)
    have h2 : 0 ≤ unifiedExcessLinearWeight p tgtLat * G j + p.weights.tracking * (G j) ^ 2 :=
      add_nonneg (mul_nonneg hlin (hG_nn j)) (mul_nonneg htrk (sq_nonneg _))
    have h3 : 0 ≤ (p.weights.missed + p.weights.discontinuities) * _ :=
      mul_nonneg (add_nonneg hmis hdisc) hr_nn
    linarith
  have hG_pos_cost : ∀ r' m j, 0 < G j → 0 < cost r' m j := fun r' m j hGj => by
    unfold cost excessLevelCostFromTab; dsimp only
    have hlin : 0 ≤ unifiedExcessLinearWeight p tgtLat := by
      unfold unifiedExcessLinearWeight; split_ifs; exact hlat; exact le_max_left _ _
    have h1 : 0 ≤ p.weights.sync * (G j - G m) ^ 2 := mul_nonneg hsync (sq_nonneg _)
    have h3 : 0 ≤ (p.weights.missed + p.weights.discontinuities) *
        (if (winStats r').total = 0 then (0 : ℝ)
          else (((winStats r').unrecovered + (aboveTab r').getD j.val 0 : ℕ) : ℝ)
            / ((winStats r').total : ℝ)) :=
      mul_nonneg (add_nonneg hmis hdisc) (by split_ifs <;> positivity)
    rcases hposW with hL | hT
    · have := mul_pos hL hGj; have := mul_nonneg htrk (sq_nonneg (G j)); linarith
    · have := mul_pos hT (sq_pos_of_pos hGj); have := mul_nonneg hlin hGj.le; linarith
  unfold chooseWindowExcess
  split_ifs with hsync0
  · have hmin := argminFin_le (cost r 0) 0
    rw [hcost0 r] at hmin
    by_contra hne
    have hpos : 0 < G (argminFin (cost r 0)) :=
      lt_of_le_of_ne (hG_nn _) (Ne.symm hne)
    linarith [hG_pos_cost r 0 _ hpos]
  · -- Coupled case: total cost at `(m = 0, j = fun _ => 0)` is `0`, so the chosen `(m*, j*)` must
    -- achieve total cost `≤ 0`, hence every speaker has `cost r m* (j* r) ≤ 0`, so `G (j* r) = 0`!
    set fM : Fin (latGrid + 1) → ℝ := fun m => ∑ r' : Fin R, cost r' m (argminFin (cost r' m))
    set mStar := argminFin fM
    have hsum_le : fM mStar ≤ fM 0 := argminFin_le fM 0
    have hsum0 : fM 0 ≤ 0 := by
      calc fM 0 ≤ ∑ r' : Fin R, cost r' 0 0 := Finset.sum_le_sum fun r' _ => argminFin_le _ 0
        _ = 0 := by simp [hcost0]
    have hterm_le : cost r mStar (argminFin (cost r mStar)) ≤ 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun r' => cost r' mStar (argminFin (cost r' mStar)))
        (fun r' _ => hcost_nn r' mStar _) (Finset.mem_univ r)
      linarith
    change G (coupledIdx cost r) = 0
    unfold coupledIdx
    by_contra hne
    have hpos : 0 < G (argminFin (cost r mStar)) := lt_of_le_of_ne (hG_nn _) (Ne.symm hne)
    linarith [hG_pos_cost r mStar _ hpos]

end DeviceRingsAndErm

end Unisono.Solutions.Adaptive.Unified
