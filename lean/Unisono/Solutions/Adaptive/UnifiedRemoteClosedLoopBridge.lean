/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopSyncRun
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopControl

/-!
# Deterministic Multi-Host Closed-Loop Play Bridge (`UnifiedRemoteClosedLoopBridge`)

Wires the live playback of `unifiedSolution` on **any** speaker `r : Fin R` (both local
`dep.host r = dep.sender` and remote `dep.host r ≠ dep.sender`) on **any** finite topology
`Deployment H R` directly into `gapRun_clamped_mute_count_sample_exit_le`
(`UnifiedRemoteClosedLoopDet`):

1. **Section 1 (`DisjointGoodWinExits`):** pathwise telescoping busy-run exit count
   `disjoint_goodWin_exit_card_le` (for `∃ j ∈ [b - m, b], backlog X (t j) ≤ P`), window-exit
   injection `allWin_exits_le`, conjunction split `and_exits_le`, `handledAt_sub_le_of_pre_le`,
   and causal `CodedState` bounds (`codedState_handedNext_le_eventTime`,
   `codedState_held_capture_le_eventTime`).
2. **Section 2 (`BridgeTrajectoryAndJumps`):** defines the gauge-absorbing clamped reference
   trajectory `unifiedBridgeX`, proves unconditional intra-block step smoothness
   `unifiedBridgeX_intra_block_step`, bounds `Njump`, `sumJumpDown`, `sumJumpUp` explicitly in
   terms of `epochId`, `targetRegime` switches, `maxLat`, and `E_aff`, and discharges `hBadHi`
   and `hFirstLo` deterministically (no `asked < out` assumption needed!).
3. **Section 3 (`BridgeTargetAndClamp`):** combines `unifiedHostStateAt_devRings_exact`,
   `unifiedOutRead_err_of_window`, `unifiedHostStateAt_capRef_witness`,
   `unifiedCapRead_err_of_window`, `unifiedHostStateAt_sync_offset_err_le`,
   `unifiedRawTarget_err_le_linearX`, and `unifiedClampBlockTarget_bounds` to discharge all four
   clamped-target hypotheses (`hEst_none`, `hEst_upper`, `hEst_unclamp`, `hEst_mid`).
4. **Section 4 (`BridgeAsymTube`):** proves asymmetric tube sufficiency
   `unifiedAskedGuard_true_of_asym_tube` on `[X - R_lo, X + R_hi]` and deterministic factor-of-2
   no-eviction `unifiedBridge_handedNext_bound`.
5. **Section 5 (`MasterDeterministicMuteTheorem`):** proves
   `unifiedSolution_multihost_clamped_mute_count_le` — the master symbolic deterministic
   multi-host mute-count theorem for `unifiedSolution`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld
open Unisono.Spec.StreamingWorld
  (clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd clockAdvance_sub_bounds)
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open Unisono.Solutions.Optimal.ExactLaplacian

variable {H : Type} {R : ℕ}

/-! ## Section 1: Disjoint-window busy-run exits & causal `CodedState` bounds -/

section DisjointGoodWinExits

/-- One-step backlog recursion upper bound for any monotone cumulative arrival process `X`. -/
theorem backlog_step_le_max {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s)) {s t : Time} (_hst : s ≤ t) :
    backlog X t ≤ max (backlog X s + (X t - X s) - (t - s)) (X t - X s) := by
  refine (hbl t).2 ?_
  rintro y ⟨u, hut, rfl⟩
  by_cases hus : u ≤ s
  · have h1 : X s - X u - (s - u) ≤ backlog X s := (hbl s).1 ⟨u, hus, rfl⟩
    have h2 : X t - X u - (t - u) = (X s - X u - (s - u)) + (X t - X s) - (t - s) := by ring
    exact le_trans (by linarith) (le_max_left _ _)
  · push Not at hus
    have hmono : X s ≤ X u := hXmono hus.le
    exact le_trans (by linarith) (le_max_right _ _)

open Classical in
/-- **Pathwise disjoint-window busy-run exit count (`disjoint_goodWin_exit_card_le`):**
for `GoodWin b := ∃ j ∈ [b - m, b], backlog X (t j) ≤ P` (`0 < m`, `0 < P`) on a monotone grid
`t : ℕ → Time` with spacing `D_min ≤ t (j + 1) - t j`, every exit `m + 1 ≤ b ∧ ¬ GoodWin (b - 1) ∧
GoodWin b` satisfies `backlog X (t b) ≤ P` and `∀ j ∈ [b - 1 - m, b - 1], P < backlog X (t j)`,
so consecutive exits are disjoint and their count satisfies
`Exits.card * (m * min D_min P) ≤ backlog X T_lo + (X T_hi - X T_lo)`. -/
theorem disjoint_goodWin_exit_card_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s))
    {t : ℕ → Time} (htmono : Monotone t) {D_min P T_lo T_hi : ℝ}
    (hD0 : 0 ≤ D_min) (hP : 0 < P) (hT : T_lo ≤ T_hi) {m : ℕ} (hm : 0 < m)
    (hstep : ∀ j, D_min ≤ t (j + 1) - t j) (K : ℕ)
    (hlo : ∀ b ≤ K, m + 1 ≤ b → T_lo ≤ t (b - 1 - m))
    (hhi : ∀ b ≤ K, m + 1 ≤ b → t (b - 1) ≤ T_hi) :
    let GoodWin := fun b => ∃ j, b - m ≤ j ∧ j ≤ b ∧ backlog X (t j) ≤ P
    let Exits := (Finset.range (K + 1)).filter fun b =>
      m + 1 ≤ b ∧ ¬ GoodWin (b - 1) ∧ GoodWin b
    (Exits.card : ℝ) * ((m : ℝ) * min D_min P) ≤ backlog X T_lo + (X T_hi - X T_lo) := by
  intro GoodWin Exits
  have h1step : ∀ s t', s ≤ t' → P < backlog X s → P < backlog X t' →
      min (t' - s) P ≤ (X t' - X s) + (backlog X s - backlog X t') := fun s t' hle hs ht' => by
    rcases le_max_iff.mp (backlog_step_le_max hXmono hbl hle) with h1 | h2
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  have hwin_sum : ∀ b0, (∀ j, b0 ≤ j → j ≤ b0 + m → P < backlog X (t j)) →
      (m : ℝ) * min D_min P + P
        ≤ (X (t (b0 + m)) - X (t b0)) + backlog X (t b0) := fun b0 hall => by
    have hsum : ∀ d ≤ m, (d : ℝ) * min D_min P
        ≤ (X (t (b0 + d)) - X (t b0)) + (backlog X (t b0) - backlog X (t (b0 + d))) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hd
          have hih := ih (by omega)
          have hst := h1step (t (b0 + d)) (t (b0 + d + 1)) (htmono (by omega))
            (hall (b0 + d) (by omega) (by omega)) (hall (b0 + d + 1) (by omega) (by omega))
          have hmin : min D_min P ≤ min (t (b0 + d + 1) - t (b0 + d)) P :=
            min_le_min_right P (hstep (b0 + d))
          rw [← Nat.add_assoc]; push_cast; linarith
    have hm_sum := hsum m le_rfl
    have hPm := hall (b0 + m) (by omega) le_rfl
    linarith
  have hexit_props : ∀ b ∈ Exits,
      (∀ j, b - 1 - m ≤ j → j ≤ b - 1 → P < backlog X (t j)) ∧ backlog X (t b) ≤ P := by
    intro b hb
    obtain ⟨_, hm1, hnot, j, hj1, hj2, hjb⟩ := Finset.mem_filter.mp hb
    have hall : ∀ j', b - 1 - m ≤ j' → j' ≤ b - 1 → P < backlog X (t j') := fun j' h1 h2 => by
      by_contra hle; push Not at hle; exact hnot ⟨j', h1, h2, hle⟩
    have hjeq : j = b := by
      by_contra hne
      exact absurd hjb (not_le_of_gt (hall j (by omega) (by omega)))
    exact ⟨hall, hjeq ▸ hjb⟩
  have hexit_sep : ∀ b₁ ∈ Exits, ∀ b₂ ∈ Exits, b₁ < b₂ → b₁ < b₂ - 1 - m := by
    intro b₁ hb₁ b₂ hb₂ hlt
    have h1 := (hexit_props b₁ hb₁).2
    have h2 := (hexit_props b₂ hb₂).1
    by_contra hge; push Not at hge
    exact absurd h1 (not_le_of_gt (h2 b₁ hge (by omega)))
  let emb := Exits.orderEmbOfFin rfl
  let bAt : ℕ → ℕ := fun k => if hk : k < Exits.card then (emb ⟨k, hk⟩ : ℕ) else 0
  have hb_mem : ∀ k (hk : k < Exits.card), bAt k ∈ Exits := fun k hk => by
    dsimp only [bAt]; rw [dite_eq_left hk]; exact Finset.orderEmbOfFin_mem Exits rfl ⟨k, hk⟩
  have hprefix : ∀ n ≤ Exits.card,
      (n : ℝ) * ((m : ℝ) * min D_min P)
        ≤ if hn : n = 0 then 0 else backlog X T_lo + (X (t (bAt (n - 1) - 1)) - X T_lo) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        rw [dite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
        have hm_mem := hb_mem n (by omega)
        have hbn_le : bAt n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp hm_mem).1)
        have hbn_ge : m + 1 ≤ bAt n := (Finset.mem_filter.mp hm_mem).2.1
        have hsub_add : bAt n - 1 - m + m = bAt n - 1 := by omega
        have hw := hwin_sum (bAt n - 1 - m) fun j hj1 hj2 =>
          (hexit_props (bAt n) hm_mem).1 j hj1 (by omega)
        rw [hsub_add] at hw
        cases n with
        | zero =>
            simp only [Nat.zero_add, Nat.cast_one, one_mul]
            have hbl0 := backlog_le_add_inc hXmono (hlo (bAt 0) hbn_le hbn_ge)
              (hbl T_lo) (hbl (t (bAt 0 - 1 - m)))
            linarith
        | succ n' =>
            have hih := ih (by omega)
            rw [dite_eq_right (Nat.succ_ne_zero n'), Nat.add_sub_cancel] at hih
            have hprev_mem := hb_mem n' (by omega)
            have hlt_b : bAt n' < bAt (n' + 1) := by
              dsimp only [bAt]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
              exact emb.strictMono (by simp)
            have hsep_b := hexit_sep (bAt n') hprev_mem (bAt (n' + 1)) hm_mem hlt_b
            have ht1 : t (bAt n' - 1) ≤ t (bAt n') := htmono (by omega)
            have ht2 : t (bAt n') ≤ t (bAt (n' + 1) - 1 - m) := htmono (by omega)
            have hbl_k := backlog_le_add_inc hXmono ht2 (hbl (t (bAt n')))
              (hbl (t (bAt (n' + 1) - 1 - m)))
            have hbl_prev := (hexit_props (bAt n') hprev_mem).2
            have hX_mono_1 : X (t (bAt n' - 1)) ≤ X (t (bAt n')) := hXmono ht1
            push_cast at hih ⊢; linarith
  have hfin := hprefix Exits.card le_rfl
  by_cases hc0 : Exits.card = 0
  · rw [hc0, Nat.cast_zero, zero_mul]
    have hbl_nn : 0 ≤ backlog X T_lo := by
      have h0 := (hbl T_lo).1 ⟨T_lo, le_rfl, (show (0 : ℝ) = X T_lo - X T_lo - (T_lo - T_lo) by
        ring)⟩
      exact h0
    have hX_nn : 0 ≤ X T_hi - X T_lo := sub_nonneg.mpr (hXmono hT)
    linarith
  · rw [dite_eq_right hc0] at hfin
    have hlast_mem := hb_mem (Exits.card - 1) (by omega)
    have hlast_le : bAt (Exits.card - 1) ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp hlast_mem).1)
    have hlast_ge : m + 1 ≤ bAt (Exits.card - 1) := (Finset.mem_filter.mp hlast_mem).2.1
    have hX_hi : X (t (bAt (Exits.card - 1) - 1)) ≤ X T_hi :=
      hXmono (hhi _ hlast_le hlast_ge)
    have hnn_min : 0 ≤ (m : ℝ) * min D_min P := mul_nonneg (Nat.cast_nonneg _) (le_min hD0 hP.le)
    linarith

open Classical in
/-- Sliding-window conjunction `∀ j ∈ [b - m₁, b], P j` has no more exits than `P` itself. -/
theorem allWin_exits_le (P : ℕ → Prop) (m₁ K : ℕ) :
    let AllP := fun b => ∀ j, b - m₁ ≤ j → j ≤ b → P j
    ((Finset.range (K + 1)).filter fun b => m₁ + 1 ≤ b ∧ ¬ AllP (b - 1) ∧ AllP b).card
      ≤ ((Finset.range (K + 1)).filter fun b => 0 < b ∧ ¬ P (b - 1) ∧ P b).card := by
  intro AllP
  refine Finset.card_le_card_of_injOn (fun b => b - m₁) (fun b hb => ?_)
    (fun b₁ hb₁ b₂ hb₂ heq => ?_)
  · obtain ⟨hbr, hge, hnot, hok⟩ := Finset.mem_filter.mp hb
    have hbK := Finset.mem_range.mp hbr
    have hex : ∃ j, b - 1 - m₁ ≤ j ∧ j ≤ b - 1 ∧ ¬ P j := by
      by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨j, hj1, hj2, hnj⟩ := hex
    have hjeq : j = b - m₁ - 1 := by
      by_contra hne; exact hnj (hok j (by omega) (by omega))
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hltK : b - m₁ < K + 1 := by omega
    have hpos : 0 < b - m₁ := by omega
    exact ⟨hltK, hpos, hjeq ▸ hnj, hok (b - m₁) le_rfl (by omega)⟩
  · have h1 := (Finset.mem_filter.mp hb₁).2.1; have h2 := (Finset.mem_filter.mp hb₂).2.1
    dsimp only at heq; omega

open Classical in
/-- Conjunction exit-splitting: exits of `P ∧ Q` are bounded by exits of `P` plus exits of `Q`. -/
theorem and_exits_le (P Q : ℕ → Prop) (K : ℕ) :
    ((Finset.range (K + 1)).filter fun b =>
        0 < b ∧ ¬ (P (b - 1) ∧ Q (b - 1)) ∧ (P b ∧ Q b)).card
      ≤ ((Finset.range (K + 1)).filter fun b => 0 < b ∧ ¬ P (b - 1) ∧ P b).card
        + ((Finset.range (K + 1)).filter fun b => 0 < b ∧ ¬ Q (b - 1) ∧ Q b).card := by
  have hsub : ((Finset.range (K + 1)).filter fun b =>
        0 < b ∧ ¬ (P (b - 1) ∧ Q (b - 1)) ∧ (P b ∧ Q b))
      ⊆ ((Finset.range (K + 1)).filter fun b => 0 < b ∧ ¬ P (b - 1) ∧ P b)
        ∪ ((Finset.range (K + 1)).filter fun b => 0 < b ∧ ¬ Q (b - 1) ∧ Q b) := by
    intro b hb
    obtain ⟨hbr, hpos, hnot, hp, hq⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hp0 : P (b - 1)
    · exact Or.inr ⟨hbr, hpos, fun hq0 => hnot ⟨hp0, hq0⟩, hq⟩
    · exact Or.inl ⟨hbr, hpos, hp0, hp⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- One-line monotonicity bound: if `q ≤ t0 + δ`, then
`handledAt X q - t0 ≤ δ + backlog X (t0 + δ)`. -/
theorem handledAt_sub_le_of_pre_le {X : Time → ℝ} (htame : GenerativeWorld.Tame X)
    (hmono : Monotone X) {q t0 δ : Time} (hq : q ≤ t0 + δ) :
    GenerativeWorld.handledAt X q - t0 ≤ δ + backlog X (t0 + δ) := by
  have h1 : GenerativeWorld.handledAt X q ≤ GenerativeWorld.handledAt X (t0 + δ) :=
    GenerativeWorld.handledAt_mono htame hmono hq
  have h2 : GenerativeWorld.handledAt X (t0 + δ) = t0 + δ + backlog X (t0 + δ) := rfl
  linarith

/-- Every capture block `b' < (σ.states w la n).handedNext` was already handed by
`σ.eventTime w la n`. -/
theorem codedState_handedNext_le_eventTime [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) :
    ∀ (n b' : ℕ), b' < (σ.states w la n).handedNext →
      w.source.handed b' ≤ σ.eventTime w la n := by
  intro n; induction n with
  | zero => intro b' h; simp [CodedSolution.states, CodedState.start, State.start] at h
  | succ k ih =>
      intro b' hb'
      set cs := σ.states w la k
      have hstep_eq : σ.states w la (k + 1) = cs.step σ w la := rfl
      have hmono := σ.eventTime_mono w la (Nat.le_succ k)
      have hhn_handle : ∀ (cs' : CodedState H R Msg) h t obs,
          (cs'.handle σ w la h t obs).handedNext = cs'.handedNext := fun cs' h t obs => by
        unfold CodedState.handle
        have hsa : ∀ (l : List (H × Msg × CodedSend)) (s : CodedState H R Msg) (held : Finset ℕ),
            (s.sendAll w h t held l).handedNext = s.handedNext := by
          intro l; induction l with
          | nil => intro s _; rfl
          | cons a tl ihl =>
              intro s held; unfold CodedState.sendAll
              rw [List.foldl_cons]
              exact (ihl _ held).trans (by unfold CodedState.send; rfl)
        exact hsa _ _ _
      by_cases hold : b' < cs.handedNext
      · exact (ih b' hold).trans hmono
      · rw [hstep_eq] at hb'; unfold CodedState.step at hb'
        cases he : earliest (cs.toState.key w) cs.toState.due with
        | none => rw [he] at hb'; exact absurd hb' hold
        | some ev =>
            rw [he] at hb'
            cases ev with
            | handed bh =>
                dsimp only at hb'
                have hbh : bh = cs.handedNext := by
                  have hmem := (earliest_spec _ _ _ he).1
                  rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
                    cases h
                  rfl
                have hbeq : b' = bh := by omega
                have htk : w.source.handed bh = σ.eventTime w la k := by
                  unfold CodedSolution.eventTime; rw [he]; rfl
                rw [hbeq, htk]; exact hmono
            | asked r ba =>
                dsimp only at hb'
                rw [hhn_handle] at hb'; exact absurd hb' hold
            | arrival q =>
                dsimp only at hb'
                cases hq : cs.inFlight[q]? with
                | none => rw [hq] at hb'; exact absurd hb' hold
                | some m =>
                    rw [hq] at hb'; dsimp only at hb'
                    rw [hhn_handle] at hb'; exact absurd hb' hold
            | timer q =>
                dsimp only at hb'
                cases hq : cs.timers[q]? with
                | none => rw [hq] at hb'; exact absurd hb' hold
                | some tm =>
                    rw [hq] at hb'; dsimp only at hb'
                    rw [hhn_handle] at hb'; exact absurd hb' hold

/-- Causality of `CodedState.held`: every frame `j ∈ (σ.states w la n).held h` was captured at or
before `σ.eventTime w la n`. -/
theorem codedState_held_capture_le_eventTime [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {n j : ℕ} {h : H}
    (hj : j ∈ (σ.states w la n).held h) :
    w.source.capture j ≤ σ.eventTime w la n := by
  obtain ⟨b, hjb, k, hk, hch⟩ := coded_held_implies_causal_arrival σ w la hj
  have h1 : w.source.capture j ≤ w.source.handed b := by
    unfold CaptureDevice.block at hjb
    obtain ⟨i, hi, heq⟩ := List.mem_range'.mp hjb
    have hlt := w.source.first_strictMono (Nat.lt_succ_self b)
    have hle : j ≤ w.source.first (b + 1) - 1 := by omega
    exact (w.source.capture_strictMono.monotone hle).trans (w.source.handed_after b)
  exact h1.trans (hch.le.trans (σ.eventTime_mono w la hk.le))

end DisjointGoodWinExits

/-! ## Section 2: Reference trajectory `unifiedBridgeX`, jumps, `hBadHi`, & `hFirstLo` -/

section BridgeTrajectoryAndJumps

variable [Fintype H] [DecidableEq H]

/-- Step index handling `.asked r b` for speaker `r` on `UnifiedWorld`. -/
def unifiedAskedStep (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) : ℕ :=
  (unifiedSolution_exists_asked_step dep lookahead c u hk p r b).choose

theorem unifiedAskedStep_spec (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let n := unifiedAskedStep dep lookahead c u hk p r b
    (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w)
          ((σ.states w lookahead n).toState.due) = some (.asked r b) :=
  (unifiedSolution_exists_asked_step dep lookahead c u hk p r b).choose_spec

theorem unifiedAskedStep_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) :
    Monotone (unifiedAskedStep dep lookahead c u hk p r) := by
  intro b₁ b₂ hle
  by_contra hgt; push Not at hgt
  have h1 := (unifiedAskedStep_spec dep lookahead c u hk p r b₁).1
  have h2 := unifiedAskedStep_spec dep lookahead c u hk p r b₂
  have hsucc := askedNext_succ_of_asked (unifiedSolution dep lookahead c u knobs)
    (unifiedWorld dep p) lookahead h2.2
  have hmono := askedNext_monotone (unifiedSolution dep lookahead c u knobs)
    (unifiedWorld dep p) lookahead r (show unifiedAskedStep dep lookahead c u hk p r b₂ + 1
      ≤ unifiedAskedStep dep lookahead c u hk p r b₁ by omega)
  have h2a := h2.1
  dsimp only at h1 h2a hsucc hmono; omega

theorem unifiedAskedStep_eventTime (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) :
    (unifiedSolution dep lookahead c u knobs).eventTime (unifiedWorld dep p) lookahead
        (unifiedAskedStep dep lookahead c u hk p r b)
      = ((unifiedWorld dep p).speaker r).asked b := by
  have he := (unifiedAskedStep_spec dep lookahead c u hk p r b).2
  unfold CodedSolution.eventTime; rw [he]; rfl

theorem unifiedAskedStep_sample_req (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R) :
    ∀ k,
      let σ := unifiedSolution dep lookahead c u knobs
      let w := unifiedWorld dep p
      let B := unifiedSampleBlock dep r
      let n := fun k => unifiedAskedStep dep lookahead c u hk p r (B k)
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)) := fun k =>
  ⟨mem_unifiedSampleBlock dep p r k,
    (unifiedAskedStep_spec dep lookahead c u hk p r _).1,
    (unifiedAskedStep_spec dep lookahead c u hk p r _).2⟩

/-- World-time target latency level used in `unifiedBridgeX` at playback block `b`. -/
def unifiedBridgeLvlX (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) : ℝ :=
  let P := (paramsOfDeployment dep lookahead c u knobs).base
  let B_r := dep.devBlockSize (some (dep.device r))
  let st := unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead
    (dep.host r) (unifiedAskedStep dep lookahead c u hk p r b)
  let tgt := PathSample.targetLatencyAt (extractHyper p.1)
    (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * B_r))
  max 0 (min (unifiedBaseTarget P tgt + st.excess r) P.maxLat)

/-- Clamped ready-gated affine sync offset absorbed into `unifiedBridgeX` at playback block `b`. -/
def unifiedBridgeAffX (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (E_aff : ℝ) (b : ℕ) (t : Time) : ℝ :=
  let cfg := UnifiedConfig.ofDeployment dep
  let st := unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead
    (dep.host r) (unifiedAskedStep dep lookahead c u hk p r b)
  let ch := PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (dep.host r)
  let cs := PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
  if st.ready = true then
    max (-E_aff) (min E_aff (unifiedOffsetFromSender cfg (dep.host r) st (ch t) - (ch t - cs t)))
  else 0

/-- Gauge-absorbing linear reference capture-frame trajectory `X k` for speaker `r`. -/
def unifiedBridgeX (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (E_aff : ℝ) (k : ℕ) : ℝ :=
  let b := unifiedSampleBlock dep r k
  let t := PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k
  dep.rate * (PathSample.devReading (extractHyper p.1) (extractDyn p.2) dep none t
    - unifiedBridgeLvlX dep lookahead c u hk p r b
    - unifiedBridgeAffX dep lookahead c u hk p r E_aff b t)

/-- Unconditional intra-block step smoothness constant (`≈ 0.0040`). -/
def unifiedBridgeDeltaX : ℝ :=
  (Real.exp (2 * maxClockLogRate) - 1)
    + (Real.exp (2 * maxClockLogRate) / (1 - 2 * maxRelSkew) - 1)

theorem unifiedBridgeDeltaX_bounds : 0 ≤ unifiedBridgeDeltaX ∧ unifiedBridgeDeltaX < 1 := by
  unfold unifiedBridgeDeltaX
  have h1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have h2 : Real.exp (2 * maxClockLogRate) - 1 ≤ 2 * (maxRelSkew (K := ℝ)) := by
    have hps := exp_two_kappa_sub_one_le_physSlope
    unfold physRateBound at hps; norm_num at hps; unfold maxRelSkew; linarith
  have hden : (0 : ℝ) < 1 - 2 * (maxRelSkew (K := ℝ)) := by unfold maxRelSkew; norm_num
  have hden1 : 1 - 2 * (maxRelSkew (K := ℝ)) ≤ 1 := by unfold maxRelSkew; norm_num
  have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) / (1 - 2 * (maxRelSkew (K := ℝ))) := by
    rw [le_div_iff₀ hden]; linarith
  have h2' : Real.exp (2 * maxClockLogRate) ≤ 1002 / 1000 := by unfold maxRelSkew at h2; linarith
  have hlt2 : Real.exp (2 * maxClockLogRate) / (1 - 2 * (maxRelSkew (K := ℝ))) < 102 / 100 := by
    rw [div_lt_iff₀ hden]; unfold maxRelSkew at *; linarith
  exact ⟨by linarith, by linarith⟩

theorem unifiedBridgeLvlX_bounds (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) :
    0 ≤ unifiedBridgeLvlX dep lookahead c u hk p r b
      ∧ unifiedBridgeLvlX dep lookahead c u hk p r b
          ≤ (paramsOfDeployment dep lookahead c u knobs).base.maxLat := by
  unfold unifiedBridgeLvlX
  have hM : 0 ≤ (paramsOfDeployment dep lookahead c u knobs).base.maxLat := hk.maxLat_nonneg
  exact ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩

theorem unifiedBridgeAffX_abs_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) {E_aff : ℝ} (hE : 0 ≤ E_aff) (b : ℕ) (t : Time) :
    |unifiedBridgeAffX dep lookahead c u hk p r E_aff b t| ≤ E_aff := by
  unfold unifiedBridgeAffX; dsimp only
  split_ifs
  · rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [abs_zero]; exact hE

/-- Helper: clamping to `[-E, E]` is `1`-Lipschitz. -/
private theorem clamp_symm_lipschitz {E y z : ℝ} (_hE : 0 ≤ E) :
    |max (-E) (min E y) - max (-E) (min E z)| ≤ |y - z| := by
  have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
    rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c => by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [max_eq_left ha, max_eq_right hb, abs_le]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax _ _ _).trans (hmin _ _ _)

/-- **Unconditional intra-block step smoothness (`unifiedBridgeX_intra_block_step`):**
holding block index `b` fixed, consecutive output samples `k` and `k + 1` satisfy
`|X_b (k + 1) - X_b k - 1| ≤ unifiedBridgeDeltaX` for EVERY speaker `r` (local or remote),
whether `ready` is true or false and regardless of sync accuracy. -/
theorem unifiedBridgeX_intra_block_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) {E_aff : ℝ} (hE : 0 ≤ E_aff) (b k : ℕ) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    let t0 := PathSample.outAt θ ω dep r k
    let t1 := PathSample.outAt θ ω dep r (k + 1)
    let lvl := unifiedBridgeLvlX dep lookahead c u hk p r b
    let aff := unifiedBridgeAffX dep lookahead c u hk p r E_aff b
    let X0 := dep.rate * (PathSample.devReading θ ω dep none t0 - lvl - aff t0)
    let X1 := dep.rate * (PathSample.devReading θ ω dep none t1 - lvl - aff t1)
    |X1 - X0 - 1| ≤ unifiedBridgeDeltaX := by
  intro θ ω t0 t1 lvl aff X0 X1
  set hreg := extractRegular p.1 p.2; set κ := maxClockLogRate
  have hrate : 0 < dep.rate := dep.rate_pos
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
  -- Bound `|dep.rate * (devReading none t1 - devReading none t0) - 1| ≤ exp(2κ) - 1`.
  have hsb_cap := clockAdvance_sub_bounds (PathSample.continuous_devLogRateAt θ ω hreg dep none)
    (PathSample.abs_devLogRateAt_le θ ω dep none) ht01
  have hdev_diff_abs : |dep.rate * (PathSample.devReading θ ω dep none t1
        - PathSample.devReading θ ω dep none t0) - 1| ≤ Real.exp (2 * κ) - 1 := by
    have hlo_e : Real.exp (-κ) * (Real.exp (-κ) / dep.rate) = Real.exp (-(2 * κ)) / dep.rate := by
      rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    have hhi_e : Real.exp κ * (Real.exp κ / dep.rate) = Real.exp (2 * κ) / dep.rate := by
      rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    have hlo1 : Real.exp (-(2 * κ)) ≤ dep.rate * (PathSample.devReading θ ω dep none t1
        - PathSample.devReading θ ω dep none t0) := by
      have h1 : Real.exp (-(2 * κ)) / dep.rate
          ≤ PathSample.devReading θ ω dep none t1 - PathSample.devReading θ ω dep none t0 := by
        unfold PathSample.devReading
        calc Real.exp (-(2 * κ)) / dep.rate = Real.exp (-κ) * (Real.exp (-κ) / dep.rate) :=
              hlo_e.symm
          _ ≤ Real.exp (-κ) * (t1 - t0) := mul_le_mul_of_nonneg_left ht_lo (Real.exp_pos _).le
          _ ≤ _ := hsb_cap.1
      rw [div_le_iff₀ hrate] at h1; linarith
    have hhi1 : dep.rate * (PathSample.devReading θ ω dep none t1
        - PathSample.devReading θ ω dep none t0) ≤ Real.exp (2 * κ) := by
      have h1 : PathSample.devReading θ ω dep none t1 - PathSample.devReading θ ω dep none t0
          ≤ Real.exp (2 * κ) / dep.rate := by
        unfold PathSample.devReading
        calc _ ≤ Real.exp κ * (t1 - t0) := hsb_cap.2
          _ ≤ Real.exp κ * (Real.exp κ / dep.rate) :=
              mul_le_mul_of_nonneg_left ht_hi (Real.exp_pos _).le
          _ = Real.exp (2 * κ) / dep.rate := hhi_e
      rw [le_div_iff₀ hrate] at h1; linarith
    have hsym : 1 - Real.exp (-(2 * κ)) ≤ Real.exp (2 * κ) - 1 := by
      linarith [Real.add_one_le_exp (-(2 * κ)), Real.add_one_le_exp (2 * κ)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Bound `dep.rate * |aff t1 - aff t0| ≤ exp(2κ) / (1 - 2 * maxRelSkew) - 1`.
  have haff_diff : dep.rate * |aff t1 - aff t0|
      ≤ Real.exp (2 * κ) / (1 - 2 * maxRelSkew) - 1 := by
    have hden_pos : (0 : ℝ) < 1 - 2 * (maxRelSkew (K := ℝ)) := by unfold maxRelSkew; norm_num
    have hge0_rhs : 0 ≤ Real.exp (2 * κ) / (1 - 2 * (maxRelSkew (K := ℝ))) - 1 := by
      have h1 : 1 ≤ Real.exp (2 * κ) := Real.one_le_exp (by unfold κ maxClockLogRate; norm_num)
      have h2 : 1 - 2 * (maxRelSkew (K := ℝ)) ≤ 1 := by unfold maxRelSkew; norm_num
      have : 1 ≤ Real.exp (2 * κ) / (1 - 2 * (maxRelSkew (K := ℝ))) := by
        rw [le_div_iff₀ hden_pos]; linarith
      linarith
    dsimp only [aff]; unfold unifiedBridgeAffX; dsimp only
    split_ifs with hready
    · set cfg := UnifiedConfig.ofDeployment dep
      set st := unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead
        (dep.host r) (unifiedAskedStep dep lookahead c u hk p r b)
      set ch := PathSample.hostReading θ ω (dep.host r)
      set cs := PathSample.hostReading θ ω dep.sender
      have hlip := clamp_symm_lipschitz (E := E_aff) hE
        (y := unifiedOffsetFromSender cfg (dep.host r) st (ch t1) - (ch t1 - cs t1))
        (z := unifiedOffsetFromSender cfg (dep.host r) st (ch t0) - (ch t0 - cs t0))
      have hraw : ∃ s : ℝ, |s| ≤ 2 * maxRelSkew ∧
          (unifiedOffsetFromSender cfg (dep.host r) st (ch t1) - (ch t1 - cs t1))
            - (unifiedOffsetFromSender cfg (dep.host r) st (ch t0) - (ch t0 - cs t0))
            = (cs t1 - cs t0) - (ch t1 - ch t0) / (1 + s) := by
        unfold unifiedOffsetFromSender
        by_cases hhs : dep.host r = cfg.sender
        · rw [ite_eq_left hhs, ite_eq_left hhs]
          have hch_eq : ch = cs := by dsimp only [ch, cs]; rw [hhs]; rfl
          refine ⟨0, by unfold maxRelSkew; norm_num, ?_⟩
          rw [hch_eq]; ring
        · rw [ite_eq_right hhs, ite_eq_right hhs]
          cases hs : st.sync with
          | none =>
              refine ⟨0, by unfold maxRelSkew; norm_num, ?_⟩; ring
          | some info =>
              dsimp only
              set s := max (-(2 * (maxRelSkew (K := ℝ))))
                (min (2 * (maxRelSkew (K := ℝ))) info.slope)
              have hs_abs : |s| ≤ 2 * (maxRelSkew (K := ℝ)) := by
                dsimp only [s]; rw [abs_le]
                have hm : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
                exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
              have h1s : (0 : ℝ) < 1 + s := by linarith [(abs_le.mp hs_abs).1, hden_pos]
              refine ⟨s, hs_abs, ?_⟩
              field_simp [h1s.ne']; ring
      obtain ⟨s, hs_abs, hraw_eq⟩ := hraw
      have h1s_lo : 1 - 2 * maxRelSkew ≤ 1 + s := by linarith [(abs_le.mp hs_abs).1]
      have h1s_hi : 1 + s ≤ 1 + 2 * maxRelSkew := by linarith [(abs_le.mp hs_abs).2]
      have h1s_pos : 0 < 1 + s := lt_of_lt_of_le hden_pos h1s_lo
      have hcs_sb := clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
        (PathSample.abs_hostLogRateAt_le θ ω dep.sender) ht01
      have hch_sb := clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt θ ω hreg (dep.host r))
        (PathSample.abs_hostLogRateAt_le θ ω (dep.host r)) ht01
      have hcs_eq : cs t1 - cs t0 = clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t1
          - clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t0 := by
        dsimp only [cs]; unfold PathSample.hostReading; ring
      have hch_eq : ch t1 - ch t0 = clockAdvance (PathSample.hostLogRateAt θ ω (dep.host r)) t1
          - clockAdvance (PathSample.hostLogRateAt θ ω (dep.host r)) t0 := by
        dsimp only [ch]; unfold PathSample.hostReading; ring
      have hdt_nn : 0 ≤ t1 - t0 := sub_nonneg.mpr ht01
      have hcs_lo : Real.exp (-κ) * (t1 - t0) ≤ cs t1 - cs t0 := hcs_eq ▸ hcs_sb.1
      have hcs_hi : cs t1 - cs t0 ≤ Real.exp κ * (t1 - t0) := hcs_eq ▸ hcs_sb.2
      have hch_lo : Real.exp (-κ) * (t1 - t0) ≤ ch t1 - ch t0 := hch_eq ▸ hch_sb.1
      have hch_hi : ch t1 - ch t0 ≤ Real.exp κ * (t1 - t0) := hch_eq ▸ hch_sb.2
      have hch_div_hi : (ch t1 - ch t0) / (1 + s)
          ≤ (Real.exp κ / (1 - 2 * maxRelSkew)) * (t1 - t0) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div₀ (mul_nonneg (Real.exp_pos _).le hdt_nn) hch_hi hden_pos h1s_lo
      have hch_div_lo : (Real.exp (-κ) / (1 + 2 * (maxRelSkew (K := ℝ)))) * (t1 - t0)
          ≤ (ch t1 - ch t0) / (1 + s) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div₀ (le_trans (mul_nonneg (Real.exp_pos _).le hdt_nn) hch_lo)
          hch_lo h1s_pos h1s_hi
      have hraw_abs : |(cs t1 - cs t0) - (ch t1 - ch t0) / (1 + s)|
          ≤ (Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) - Real.exp (-κ)) * (t1 - t0) := by
        have h1 : Real.exp (-κ) / (1 + 2 * (maxRelSkew (K := ℝ)))
            ≥ Real.exp (-κ) - (Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) - Real.exp κ) := by
          have h1p : (0 : ℝ) < 1 + 2 * (maxRelSkew (K := ℝ)) := by unfold maxRelSkew; norm_num
          have hlo1 : Real.exp (-κ) ≤ Real.exp κ :=
            Real.exp_le_exp.mpr (by unfold κ maxClockLogRate; norm_num)
          have hfrac : 1 - 1 / (1 + 2 * (maxRelSkew (K := ℝ)))
              ≤ 1 / (1 - 2 * (maxRelSkew (K := ℝ))) - 1 := by
            unfold maxRelSkew; norm_num
          have hmul := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos (-κ)).le
          have hmul2 : Real.exp (-κ) * (1 / (1 - 2 * (maxRelSkew (K := ℝ))) - 1)
              ≤ Real.exp κ * (1 / (1 - 2 * (maxRelSkew (K := ℝ))) - 1) :=
            mul_le_mul_of_nonneg_right hlo1 (by unfold maxRelSkew; norm_num)
          linarith [show Real.exp (-κ) * (1 - 1 / (1 + 2 * (maxRelSkew (K := ℝ))))
              = Real.exp (-κ) - Real.exp (-κ) / (1 + 2 * (maxRelSkew (K := ℝ))) by ring,
            show Real.exp κ * (1 / (1 - 2 * (maxRelSkew (K := ℝ))) - 1)
              = Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) - Real.exp κ by ring]
        rw [abs_le]; constructor <;> nlinarith
      have hmul_rate : dep.rate * |(cs t1 - cs t0) - (ch t1 - ch t0) / (1 + s)|
          ≤ Real.exp (2 * κ) / (1 - 2 * (maxRelSkew (K := ℝ))) - 1 := by
        have hc_nn : 0 ≤ Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) - Real.exp (-κ) := by
          have : Real.exp (-κ) ≤ Real.exp κ :=
            Real.exp_le_exp.mpr (by unfold κ maxClockLogRate; norm_num)
          have : Real.exp κ ≤ Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) := by
            rw [le_div_iff₀ hden_pos]; unfold maxRelSkew; nlinarith [Real.exp_pos κ]
          linarith
        calc dep.rate * |(cs t1 - cs t0) - (ch t1 - ch t0) / (1 + s)|
            ≤ dep.rate * ((Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) - Real.exp (-κ))
                * (t1 - t0)) :=
              mul_le_mul_of_nonneg_left hraw_abs hrate.le
          _ ≤ dep.rate * ((Real.exp κ / (1 - 2 * (maxRelSkew (K := ℝ))) - Real.exp (-κ))
                * (Real.exp κ / dep.rate)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_hi hc_nn) hrate.le
          _ = Real.exp (2 * κ) / (1 - 2 * (maxRelSkew (K := ℝ))) - 1 := by
              have he1 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by
                rw [← Real.exp_add]; congr 1; ring
              have he2 : Real.exp (-κ) * Real.exp κ = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              field_simp [hrate.ne', hden_pos.ne']
              have hfac : Real.exp κ *
                    (Real.exp κ - (1 - 2 * (maxRelSkew (K := ℝ))) * Real.exp (-κ))
                  = Real.exp κ * Real.exp κ
                    - (1 - 2 * (maxRelSkew (K := ℝ))) * (Real.exp (-κ) * Real.exp κ) := by ring
              rw [hfac, he1, he2]; ring
      exact (mul_le_mul_of_nonneg_left (hlip.trans_eq (by rw [hraw_eq])) hrate.le).trans hmul_rate
    · rw [sub_self, abs_zero, mul_zero]; exact hge0_rhs
  have heq : X1 - X0 - 1
      = (dep.rate * (PathSample.devReading θ ω dep none t1
          - PathSample.devReading θ ω dep none t0) - 1)
        - dep.rate * (aff t1 - aff t0) := by
    dsimp only [X1, X0]; ring
  rw [heq]
  have htri := abs_sub (dep.rate * (PathSample.devReading θ ω dep none t1
      - PathSample.devReading θ ω dep none t0) - 1) (dep.rate * (aff t1 - aff t0))
  rw [abs_mul, abs_of_pos hrate] at htri
  unfold unifiedBridgeDeltaX; linarith

open Classical in
/-- **Bridge jump & variation decomposition (`unifiedBridgeX_jump_decomp`):**
bounds `Njump`, `sumJumpDown`, and `sumJumpUp` of `unifiedBridgeX` explicitly via
`N_ep := (st B_top).epochId`, `N_tgt` (the number of `targetRegime` switches across playback block
boundaries), `P.maxLat`, and `E_aff`. -/
theorem unifiedBridgeX_jump_decomp (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R)
    {E_aff : ℝ} (hE : 0 ≤ E_aff) (K : ℕ) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    let B_r := dep.devBlockSize (some (dep.device r))
    let B_top := (K + B_r) / B_r + 1
    let st := fun b => unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead
      (dep.host r) (unifiedAskedStep dep lookahead c u hk p r b)
    let X := unifiedBridgeX dep lookahead c u hk p r E_aff
    let δ_X := unifiedBridgeDeltaX
    let N_ep := (st B_top).epochId
    let N_tgt := ((Finset.range B_top).filter fun b =>
      PathSample.targetRegime θ (PathSample.outAt θ ω dep r (b * B_r))
        ≠ PathSample.targetRegime θ (PathSample.outAt θ ω dep r ((b + 1) * B_r))).card
    ((Finset.range (K + B_r)).filter fun k => δ_X < |X (k + 1) - X k - 1|).card
        ≤ 2 * N_ep + 1 + N_tgt
      ∧ (∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k)))
          ≤ dep.rate * ((P.maxLat / 2) * (((N_ep + N_tgt : ℕ) : ℝ) + 1)
              + (2 * E_aff) * ((N_ep + 1 : ℕ) : ℝ))
      ∧ (∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X)))
          ≤ dep.rate * ((P.maxLat / 2) * (((N_ep + N_tgt : ℕ) : ℝ) + 1)
              + (2 * E_aff) * ((N_ep + 1 : ℕ) : ℝ)) := by
  intro θ ω P B_r B_top st X δ_X N_ep N_tgt
  have hBr : 0 < B_r := dep.devBlockSize_pos (some (dep.device r))
  have hM0 : 0 ≤ P.maxLat := hk.maxLat_nonneg
  have hmono_st := unifiedAskedStep_mono dep lookahead c u hk p r
  have hep_mono := (unifiedHostStateAt_epochId_mono_and_excess_const dep lookahead c u knobs
    (unifiedWorld dep p) lookahead (dep.host r)).1
  have hex_const := (unifiedHostStateAt_epochId_mono_and_excess_const dep lookahead c u knobs
    (unifiedWorld dep p) lookahead (dep.host r)).2
  have hready_mono : ∀ b₁ b₂, b₁ ≤ b₂ → (st b₁).ready = true → (st b₂).ready = true := by
    have hstep_r : ∀ (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h' : H)
        (s : UnifiedState H R ℝ) (ev : HostEvent H R ℝ),
        s.ready = true → (unifiedStepHost Nat.floor Int.floor cfg up h' s ev).1.ready = true := by
      intro cfg up h' s ⟨now, obs⟩ hr
      have happly : ∀ (s0 : UnifiedState H R ℝ) (info : SyncInfo R ℝ),
          s0.ready = true → (unifiedApplySync up.knobs.latGrid s0 info).ready = true := by
        intro s0 info h0; unfold unifiedApplySync; dsimp only
        split_ifs <;> simp [h0]
      unfold unifiedStepHost; dsimp only
      set stInit : UnifiedState H R ℝ := if s.ticking then s else { s with epochStart := now }
      have h0 : stInit.ready = true := by dsimp only [stInit]; split_ifs <;> exact hr
      cases obs with
      | handed _ _ => unfold unifiedStepHanded; dsimp only; exact h0
      | asked _ _ _ => unfold unifiedStepAsked; dsimp only; exact h0
      | timer =>
          unfold unifiedStepTimer; dsimp only
          by_cases hs : h' = cfg.sender
          · rw [ite_eq_left hs]; exact h0
          · rw [ite_eq_right hs]; exact h0
      | received orig msg br stp =>
          unfold unifiedStepReceived; dsimp only
          cases msg with
          | ping _ =>
              dsimp only; split_ifs <;> exact h0
          | edgeReport _ _ =>
              dsimp only; split_ifs <;> exact h0
          | pong _ _ _ =>
              dsimp only [unifiedReceivePong]
              by_cases hs : h' = cfg.sender
              · rw [ite_eq_left hs]
                cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                  up.knobs.slopePenFrac up.base now _ <;> exact h0
              · rw [ite_eq_right hs]; dsimp only; split_ifs <;> exact h0
          | sync info =>
              dsimp only; by_cases hs : h' = cfg.sender
              · rw [ite_eq_left hs]; exact h0
              · rw [ite_eq_right hs]; exact happly _ info h0
          | audio _ _ _ _ _ info =>
              dsimp only; by_cases hsk : h' = cfg.sender ∨ orig ≠ cfg.sender
              · rw [ite_eq_left hsk]; exact h0
              · rw [ite_eq_right hsk]; unfold unifiedReceiveAudio; dsimp only
                exact happly _ info h0
          | feedback _ _ _ =>
              dsimp only; by_cases hs : h' = cfg.sender
              · rw [ite_eq_left hs]; unfold unifiedReceiveFeedback; dsimp only; exact h0
              · rw [ite_eq_right hs]; exact h0
    have hviews_step : ∀ m : ℕ,
        (((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) lookahead
          (m + 1)).views (dep.host r)
            = ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) lookahead
                m).views (dep.host r))
        ∨ ∃ ev, ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) lookahead
            (m + 1)).views (dep.host r)
            = ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) lookahead
                m).views (dep.host r) ++ [ev] := by
      intro m
      set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u knobs
      set cs := σ.states w lookahead m
      have hhd : ∀ (cs0 : CodedState H R (Msg H R ℝ)) (h0 : H) (t0 : Time) (obs : _),
          cs0.views = cs.views →
          (cs0.handle σ w lookahead h0 t0 obs).views (dep.host r) = cs.views (dep.host r)
          ∨ ∃ ev, (cs0.handle σ w lookahead h0 t0 obs).views (dep.host r)
              = cs.views (dep.host r) ++ [ev] := by
        intro cs0 h0 t0 obs hv
        have hf := handle_fields_sync σ w lookahead cs0 h0 t0 obs
        rw [congrFun hf.2.1 (dep.host r)]
        by_cases hh : dep.host r = h0
        · right; rw [hh, Function.update_self, hv]; exact ⟨_, rfl⟩
        · left; rw [Function.update_of_ne hh, hv]
      change (cs.step σ w lookahead).views (dep.host r) = cs.views (dep.host r)
          ∨ ∃ ev, (cs.step σ w lookahead).views (dep.host r) = cs.views (dep.host r) ++ [ev]
      unfold CodedState.step
      cases earliest (cs.toState.key w) cs.toState.due with
      | none => left; rfl
      | some ev =>
          cases ev with
          | handed bh =>
              dsimp only; exact hhd cs w.sender (w.source.handed bh) _ rfl
          | asked r' ba =>
              dsimp only; exact hhd cs (w.host r') ((w.speaker r').asked ba) _ rfl
          | arrival q =>
              dsimp only
              cases cs.inFlight[q]? with
              | none => left; rfl
              | some m' => dsimp only; exact hhd _ m'.destination m'.arrival _ rfl
          | timer q =>
              dsimp only
              cases cs.timers[q]? with
              | none => left; rfl
              | some tm => dsimp only; exact hhd _ tm.host tm.time _ rfl
    have hrun_r : ∀ n₁ n₂, n₁ ≤ n₂ →
        (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead (dep.host r)
          n₁).ready = true →
        (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead (dep.host r)
          n₂).ready = true := by
      intro n₁ n₂ hle hr1
      induction n₂, hle using Nat.le_induction with
      | base => exact hr1
      | succ m _ ih =>
          rcases hviews_step m with hs | ⟨ev, ha⟩
          · unfold unifiedHostStateAt at ih ⊢; rwa [hs]
          · unfold unifiedHostStateAt; rw [ha, List.map_append, List.map_singleton]
            unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact hstep_r _ _ _ _ _ ih
    intro b₁ b₂ hle hr1; exact hrun_r _ _ (hmono_st hle) hr1
  -- Count `epochId` increases on `Finset.range B_top`: at most `N_ep`.
  have hN_ep_chg : ((Finset.range B_top).filter fun b => (st b).epochId ≠ (st (b + 1)).epochId).card
      ≤ N_ep := by
    have hstep_sum : ∀ m, ((Finset.range m).filter fun b =>
        (st b).epochId ≠ (st (b + 1)).epochId).card ≤ (st m).epochId - (st 0).epochId := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.range_add_one, Finset.filter_insert]
          have hm1 : (st m).epochId ≤ (st (m + 1)).epochId :=
            hep_mono _ _ (hmono_st (Nat.le_succ m))
          have hm0 : (st 0).epochId ≤ (st m).epochId := hep_mono _ _ (hmono_st (Nat.zero_le m))
          split_ifs with hne
          · rw [Finset.card_insert_of_notMem (by simp)]; omega
          · omega
    exact (hstep_sum B_top).trans (Nat.sub_le _ _)
  -- Count `aff`-relevant changes on `Finset.range B_top`: at most `N_ep + 1`.
  let affChg : ℕ → Prop := fun b =>
    (st b).ready ≠ (st (b + 1)).ready ∨ ((st b).ready = true ∧ (st (b + 1)).sync ≠ (st b).sync)
  have hN_aff_chg : ((Finset.range B_top).filter affChg).card ≤ N_ep + 1 := by
    have hsub : (Finset.range B_top).filter affChg
        ⊆ ((Finset.range B_top).filter fun b => (st b).ready ≠ (st (b + 1)).ready)
          ∪ ((Finset.range B_top).filter fun b =>
              (st b).ready = true ∧ (st (b + 1)).sync ≠ (st b).sync) := by
      intro b hb; obtain ⟨hbr, h1 | h2⟩ := Finset.mem_filter.mp hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbr, h2⟩)
    have hr_le1 : ((Finset.range B_top).filter fun b => (st b).ready ≠ (st (b + 1)).ready).card
        ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have hflip : ∀ i, (st i).ready ≠ (st (i + 1)).ready →
          (st i).ready = false ∧ (st (i + 1)).ready = true := fun i hi => by
        cases h1 : (st i).ready
        · cases h2 : (st (i + 1)).ready
          · exact absurd (h1.trans h2.symm) hi
          · exact ⟨rfl, rfl⟩
        · exact absurd (hready_mono i (i + 1) (Nat.le_succ i) h1) (by rw [h1] at hi; exact hi.symm)
      have hfa := hflip a ha'; have hfb := hflip b hb'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hready_mono (a + 1) b (by omega) hfa.2; rw [hfb.1] at this; cases this
      · have := hready_mono (b + 1) a (by omega) hfb.2; rw [hfa.1] at this; cases this
    have hs_le := unifiedHostStateAt_sync_changes_le dep lookahead c u knobs
      (unifiedWorld dep p) lookahead (dep.host r) hmono_st B_top
    dsimp only at hs_le
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      dsimp only [st, N_ep] at hr_le1 hs_le ⊢; omega))
  -- Count `lvlX` changes on `Finset.range B_top`: at most `N_ep + N_tgt`.
  let lvl := unifiedBridgeLvlX dep lookahead c u hk p r
  let aff := unifiedBridgeAffX dep lookahead c u hk p r E_aff
  have hlvl_chg_sub : ((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b)
      ⊆ ((Finset.range B_top).filter fun b => (st b).epochId ≠ (st (b + 1)).epochId)
        ∪ ((Finset.range B_top).filter fun b =>
            PathSample.targetRegime θ (PathSample.outAt θ ω dep r (b * B_r))
              ≠ PathSample.targetRegime θ (PathSample.outAt θ ω dep r ((b + 1) * B_r))) := by
    intro b hb; obtain ⟨hbr, hne⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hep : (st b).epochId = (st (b + 1)).epochId
    · right; refine ⟨hbr, fun htr => hne ?_⟩
      have hex := hex_const _ _ (hmono_st (Nat.le_succ b)) hep
      dsimp only [lvl]; unfold unifiedBridgeLvlX
      have htgt : PathSample.targetLatencyAt θ (PathSample.outAt θ ω dep r ((b + 1) * B_r))
          = PathSample.targetLatencyAt θ (PathSample.outAt θ ω dep r (b * B_r)) := by
        unfold PathSample.targetLatencyAt; rw [htr]
      dsimp only; rw [htgt]; change max 0 (min (_ + (st (b + 1)).excess r) _) = _; rw [← hex]
    · exact Or.inl ⟨hbr, hep⟩
  have hN_lvl_chg : ((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b).card
      ≤ N_ep + N_tgt :=
    (Finset.card_le_card hlvl_chg_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  -- Helper: if `¬ affChg b`, then `aff (b + 1) t = aff b t`.
  have haff_eq : ∀ b t, ¬ affChg b → aff (b + 1) t = aff b t := fun b t hna => by
    have h1 : (st b).ready = (st (b + 1)).ready := by
      by_contra hne; exact hna (Or.inl hne)
    dsimp only [aff]; unfold unifiedBridgeAffX
    by_cases hr : (st b).ready = true
    · have h2 : (st (b + 1)).sync = (st b).sync := by
        by_contra hne; exact hna (Or.inr ⟨hr, hne⟩)
      have hr1 : (st (b + 1)).ready = true := h1.symm.trans hr
      change (if (st (b + 1)).ready = true then _ else 0)
        = (if (st b).ready = true then _ else 0)
      rw [ite_eq_left hr1, ite_eq_left hr]
      unfold unifiedOffsetFromSender; rw [h2]
    · have hr1 : ¬ (st (b + 1)).ready = true := by rw [← h1]; exact hr
      change (if (st (b + 1)).ready = true then _ else 0)
        = (if (st b).ready = true then _ else 0)
      rw [ite_eq_right hr1, ite_eq_right hr]
  -- Helper: at `k` with `k / B_r = (k + 1) / B_r`, `|X (k + 1) - X k - 1| ≤ δ_X`.
  have hsame_step : ∀ k, unifiedSampleBlock dep r (k + 1) = unifiedSampleBlock dep r k →
      |X (k + 1) - X k - 1| ≤ δ_X := fun k hsame => by
    have := unifiedBridgeX_intra_block_step dep lookahead c u hk p r hE
      (unifiedSampleBlock dep r k) k
    dsimp only [X, unifiedBridgeX, δ_X]; rwa [hsame]
  -- Helper: `unifiedSampleBlock dep r (k + 1)` is `b` or `b + 1` (at `k = (b + 1) * B_r - 1`).
  have hblk_step : ∀ k,
      unifiedSampleBlock dep r (k + 1) = unifiedSampleBlock dep r k
        ∨ (unifiedSampleBlock dep r (k + 1) = unifiedSampleBlock dep r k + 1
            ∧ k = (unifiedSampleBlock dep r k + 1) * B_r - 1) := fun k => by
    unfold unifiedSampleBlock
    have h1 := Nat.div_add_mod k B_r; have h2 := Nat.mod_lt k hBr
    dsimp only [B_r] at h1 h2 hBr ⊢
    by_cases hlast : k % dep.devBlockSize (some (dep.device r)) + 1
        = dep.devBlockSize (some (dep.device r))
    · right
      have hk1 : k + 1 = (k / dep.devBlockSize (some (dep.device r)) + 1)
          * dep.devBlockSize (some (dep.device r)) := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (k / dep.devBlockSize (some (dep.device r)))]; omega
      refine ⟨by rw [hk1, Nat.mul_div_cancel _ hBr], by omega⟩
    · left
      have hk1 : k + 1 = (k % dep.devBlockSize (some (dep.device r)) + 1)
          + dep.devBlockSize (some (dep.device r))
            * (k / dep.devBlockSize (some (dep.device r))) := by omega
      rw [hk1, Nat.add_mul_div_left _ _ hBr, Nat.div_eq_of_lt (by omega), zero_add]
  -- Part 1: `Njump ≤ 2 * N_ep + 1 + N_tgt`.
  have hNjump : ((Finset.range (K + B_r)).filter fun k => δ_X < |X (k + 1) - X k - 1|).card
      ≤ 2 * N_ep + 1 + N_tgt := by
    have hinj : ((Finset.range (K + B_r)).filter fun k => δ_X < |X (k + 1) - X k - 1|).card
        ≤ ((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b ∨ affChg b).card := by
      refine Finset.card_le_card_of_injOn (unifiedSampleBlock dep r) (fun k hk_mem => ?_)
        (fun k₁ hk₁ k₂ hk₂ heq => ?_)
      · obtain ⟨hkr, hgt⟩ := Finset.mem_filter.mp hk_mem
        have hlt := Finset.mem_range.mp hkr
        rcases hblk_step k with hsame | ⟨hsucc, _⟩
        · exact absurd (hsame_step k hsame) (not_le_of_gt hgt)
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le), ?_⟩
          by_contra hboth; push Not at hboth
          have hstep_b := unifiedBridgeX_intra_block_step dep lookahead c u hk p r hE
            (unifiedSampleBlock dep r k) k
          have hX_eq : X (k + 1) - X k - 1
              = dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r (k + 1))
                  - lvl (unifiedSampleBlock dep r k)
                  - aff (unifiedSampleBlock dep r k) (PathSample.outAt θ ω dep r (k + 1)))
                - dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
                  - lvl (unifiedSampleBlock dep r k)
                  - aff (unifiedSampleBlock dep r k) (PathSample.outAt θ ω dep r k)) - 1 := by
            change dep.rate * (PathSample.devReading θ ω dep none
                (PathSample.outAt θ ω dep r (k + 1))
                - lvl (unifiedSampleBlock dep r (k + 1))
                - aff (unifiedSampleBlock dep r (k + 1)) (PathSample.outAt θ ω dep r (k + 1)))
              - dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
                - lvl (unifiedSampleBlock dep r k)
                - aff (unifiedSampleBlock dep r k) (PathSample.outAt θ ω dep r k)) - 1 = _
            rw [hsucc, hboth.1, haff_eq _ _ hboth.2]
          rw [hX_eq] at hgt
          exact absurd hstep_b (not_le_of_gt hgt)
      · have hgt₁ := (Finset.mem_filter.mp hk₁).2; have hgt₂ := (Finset.mem_filter.mp hk₂).2
        rcases hblk_step k₁ with hs₁ | ⟨_, hk1_eq⟩
        · exact absurd (hsame_step k₁ hs₁) (not_le_of_gt hgt₁)
        · rcases hblk_step k₂ with hs₂ | ⟨_, hk2_eq⟩
          · exact absurd (hsame_step k₂ hs₂) (not_le_of_gt hgt₂)
          · rw [hk1_eq, hk2_eq, heq]
    have hsub : ((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b ∨ affChg b)
        ⊆ ((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b)
          ∪ ((Finset.range B_top).filter affChg) := by
      intro b hb; obtain ⟨hbr, h1 | h2⟩ := Finset.mem_filter.mp hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbr, h2⟩)
    exact hinj.trans ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (by omega)))
  -- Parts 2 & 3: `sumJumpDown` & `sumJumpUp`.
  have hsum_dir : ∀ (sign : ℝ), sign = 1 ∨ sign = -1 →
      (∑ k ∈ Finset.range K, max 0 (sign * ((X (k + 1) - X k) - 1) - δ_X))
        ≤ dep.rate * ((P.maxLat / 2) * (((N_ep + N_tgt : ℕ) : ℝ) + 1)
            + (2 * E_aff) * ((N_ep + 1 : ℕ) : ℝ)) := fun sign hsign => by
    have hpt : ∀ k ∈ Finset.range K,
        max 0 (sign * ((X (k + 1) - X k) - 1) - δ_X)
          ≤ if k = (unifiedSampleBlock dep r k + 1) * B_r - 1 then
              dep.rate * max 0 ((-sign) * (lvl (unifiedSampleBlock dep r k + 1)
                  - lvl (unifiedSampleBlock dep r k)))
                + dep.rate * (if affChg (unifiedSampleBlock dep r k) then 2 * E_aff else 0)
            else 0 := by
      intro k _
      rcases hblk_step k with hsame | ⟨hsucc, hkeq⟩
      · have hle := hsame_step k hsame
        have hzero : max 0 (sign * ((X (k + 1) - X k) - 1) - δ_X) = 0 := by
          apply max_eq_left
          rcases hsign with rfl | rfl <;> linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
        rw [hzero]
        by_cases hk_eq : k = (unifiedSampleBlock dep r k + 1) * B_r - 1
        · rw [ite_eq_left hk_eq]
          refine add_nonneg (mul_nonneg dep.rate_pos.le (le_max_left _ _))
            (mul_nonneg dep.rate_pos.le ?_)
          split_ifs <;> linarith
        · rw [ite_eq_right hk_eq]
      · rw [ite_eq_left hkeq]
        set b := unifiedSampleBlock dep r k
        set t1 := PathSample.outAt θ ω dep r (k + 1)
        have hstep_b := unifiedBridgeX_intra_block_step dep lookahead c u hk p r hE b k
        have hstep_b' : |dep.rate * (PathSample.devReading θ ω dep none t1 - lvl b - aff b t1)
            - X k - 1| ≤ δ_X := by
          dsimp only [X, unifiedBridgeX, lvl, aff, t1, b, δ_X]; exact hstep_b
        have hdecomp : X (k + 1) - X k - 1
            = (dep.rate * (PathSample.devReading θ ω dep none t1 - lvl b - aff b t1) - X k - 1)
              - dep.rate * (lvl (b + 1) - lvl b) - dep.rate * (aff (b + 1) t1 - aff b t1) := by
          dsimp only [X, unifiedBridgeX, t1]; rw [hsucc]; ring
        have haff_bd : |aff (b + 1) t1 - aff b t1| ≤ if affChg b then 2 * E_aff else 0 := by
          by_cases hc : affChg b
          · rw [ite_eq_left hc]
            have h1 := unifiedBridgeAffX_abs_le dep lookahead c u hk p r hE (b + 1) t1
            have h2 := unifiedBridgeAffX_abs_le dep lookahead c u hk p r hE b t1
            linarith [abs_sub (aff (b + 1) t1) (aff b t1)]
          · rw [ite_eq_right hc, haff_eq b t1 hc, sub_self, abs_zero]
        have hnonneg_rhs : 0 ≤ dep.rate * max 0 ((-sign) * (lvl (b + 1) - lvl b))
            + dep.rate * (if affChg b then 2 * E_aff else 0) :=
          add_nonneg (mul_nonneg dep.rate_pos.le (le_max_left _ _))
            (mul_nonneg dep.rate_pos.le (by split_ifs <;> linarith))
        refine max_le hnonneg_rhs ?_
        have h1 : sign * (dep.rate * (PathSample.devReading θ ω dep none t1 - lvl b - aff b t1)
            - X k - 1) ≤ δ_X := by
          rcases hsign with rfl | rfl <;> linarith [(abs_le.mp hstep_b').1, (abs_le.mp hstep_b').2]
        have h2 : (-sign) * (dep.rate * (lvl (b + 1) - lvl b))
            ≤ dep.rate * max 0 ((-sign) * (lvl (b + 1) - lvl b)) := by
          have := le_max_right (0 : ℝ) ((-sign) * (lvl (b + 1) - lvl b))
          have hmul := mul_le_mul_of_nonneg_left this dep.rate_pos.le
          linarith
        have h3 : (-sign) * (dep.rate * (aff (b + 1) t1 - aff b t1))
            ≤ dep.rate * (if affChg b then 2 * E_aff else 0) := by
          have ha : (-sign) * (aff (b + 1) t1 - aff b t1) ≤ |aff (b + 1) t1 - aff b t1| := by
            rcases hsign with rfl | rfl <;> linarith [neg_abs_le (aff (b + 1) t1 - aff b t1),
              le_abs_self (aff (b + 1) t1 - aff b t1)]
          have hmul := mul_le_mul_of_nonneg_left (ha.trans haff_bd) dep.rate_pos.le
          linarith
        rw [hdecomp]; linarith
    have hsum1 := Finset.sum_le_sum hpt
    -- Inject the boundary indices `k = (b + 1) * B_r - 1` into `Finset.range B_top`.
    let g : ℕ → ℝ := fun b =>
      dep.rate * max 0 ((-sign) * (lvl (b + 1) - lvl b))
        + dep.rate * (if affChg b then 2 * E_aff else 0)
    have hg_nn : ∀ b, 0 ≤ g b := fun b =>
      add_nonneg (mul_nonneg dep.rate_pos.le (le_max_left _ _))
        (mul_nonneg dep.rate_pos.le (by split_ifs <;> linarith))
    have hsum2 : (∑ k ∈ Finset.range K,
          if k = (unifiedSampleBlock dep r k + 1) * B_r - 1 then g (unifiedSampleBlock dep r k)
          else 0)
        ≤ ∑ b ∈ Finset.range B_top, g b := by
      rw [← Finset.sum_filter]
      set S := (Finset.range K).filter fun k => k = (unifiedSampleBlock dep r k + 1) * B_r - 1
      have hinj_S : Set.InjOn (unifiedSampleBlock dep r) S := fun k₁ hk₁ k₂ hk₂ heq => by
        have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
        rw [h1, h2, heq]
      rw [← Finset.sum_image (f := g) (g := unifiedSampleBlock dep r) hinj_S]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b _ _ => hg_nn b)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    have hlvl_var : (∑ b ∈ Finset.range B_top, max 0 ((-sign) * (lvl (b + 1) - lvl b)))
        ≤ (P.maxLat / 2) * (((N_ep + N_tgt : ℕ) : ℝ) + 1) := by
      rcases hsign with rfl | rfl
      · -- `E b := P.maxLat - lvl b` so `E (b + 1) - E b = -(lvl (b + 1) - lvl b)`.
        have hhs := sum_pos_diff_le_half_span (E := fun b => P.maxLat - lvl b) hM0
          (fun b => by
            have hb := unifiedBridgeLvlX_bounds dep lookahead c u hk p r b
            exact ⟨by linarith, by linarith⟩) B_top
        have heq_sum : (∑ b ∈ Finset.range B_top, max 0 ((-1 : ℝ) * (lvl (b + 1) - lvl b)))
            = ∑ b ∈ Finset.range B_top, max 0 ((P.maxLat - lvl (b + 1)) - (P.maxLat - lvl b)) := by
          refine Finset.sum_congr rfl fun b _ => by congr 1; ring
        have hchg_eq : ((Finset.range B_top).filter fun b =>
              P.maxLat - lvl (b + 1) ≠ P.maxLat - lvl b).card
            = ((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b).card := by
          congr 1; ext b; simp [sub_right_inj]
        rw [heq_sum]
        refine hhs.trans ?_
        rw [hchg_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have hle_r : (((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b).card : ℝ)
            ≤ ((N_ep + N_tgt : ℕ) : ℝ) := by exact_mod_cast hN_lvl_chg
        linarith
      · have hhs := sum_pos_diff_le_half_span (E := lvl) hM0
          (fun b => unifiedBridgeLvlX_bounds dep lookahead c u hk p r b) B_top
        have heq_sum : (∑ b ∈ Finset.range B_top, max 0 ((-(-1 : ℝ)) * (lvl (b + 1) - lvl b)))
            = ∑ b ∈ Finset.range B_top, max 0 (lvl (b + 1) - lvl b) := by
          refine Finset.sum_congr rfl fun b _ => by congr 1; ring
        rw [heq_sum]
        refine hhs.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have hle_r : (((Finset.range B_top).filter fun b => lvl (b + 1) ≠ lvl b).card : ℝ)
            ≤ ((N_ep + N_tgt : ℕ) : ℝ) := by exact_mod_cast hN_lvl_chg
        linarith
    have haff_var : (∑ b ∈ Finset.range B_top, if affChg b then 2 * E_aff else 0)
        ≤ (2 * E_aff) * ((N_ep + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN_aff_chg) (by linarith)
    have hsum_g : ∑ b ∈ Finset.range B_top, g b
        = dep.rate * (∑ b ∈ Finset.range B_top, max 0 ((-sign) * (lvl (b + 1) - lvl b)))
          + dep.rate * (∑ b ∈ Finset.range B_top, if affChg b then 2 * E_aff else 0) := by
      dsimp only [g]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hfin := (hsum1.trans hsum2).trans_eq hsum_g
    nlinarith only [hfin, hlvl_var, haff_var, dep.rate_pos]
  refine ⟨hNjump, ?_, ?_⟩
  · have h := hsum_dir (-1) (Or.inr rfl)
    refine (Finset.sum_le_sum fun k _ => le_of_eq (by congr 1; ring)).trans h
  · have h := hsum_dir 1 (Or.inl rfl)
    refine (Finset.sum_le_sum fun k _ => le_of_eq (by congr 1; ring)).trans h

/-- **Deterministic `hBadHi` bound (`unifiedBridge_hBadHi`):**
whenever `((unifiedWorld dep p).speaker r).asked (k / B_r) ≤ outAt k + Δ_ask` (`0 ≤ Δ_ask`),
the playout state `A k` satisfies `(match (A k).1 with | none => X k | some (_, x) => x) + (1 + u)
- (X k + R_hi) ≤ max 0 (dep.rate * (exp κ * Δ_ask + P.maxLat + E_aff) + 2 + u - R_hi)`. -/
theorem unifiedBridge_hBadHi (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (r : Fin R) {E_aff R_hi Δ_ask : ℝ}
    (hE : 0 ≤ E_aff) (hΔ : 0 ≤ Δ_ask) (k : ℕ)
    (hask : ((unifiedWorld dep p).speaker r).asked (unifiedSampleBlock dep r k)
      ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k + Δ_ask) :
    let w := unifiedWorld dep p
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    let B := unifiedSampleBlock dep r
    let n := fun j => unifiedAskedStep dep lookahead c u hk p r (B j)
    let A := fun j => unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n j) (B j) j
    let X := unifiedBridgeX dep lookahead c u hk p r E_aff
    (match (A k).1 with | none => X k | some (_, x) => x) + (1 + u) - (X k + R_hi)
      ≤ max 0 (dep.rate * (Real.exp maxClockLogRate * Δ_ask + P.maxLat + E_aff)
          + 2 + u - R_hi) := by
  intro w P B n A X
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u knobs w lookahead r
    (unifiedAskedStep_sample_req dep lookahead c u hk p r)
  have hM0 : 0 ≤ P.maxLat := hk.maxLat_nonneg
  cases hAk : (A k).1 with
  | none =>
      refine le_trans ?_ (le_max_right _ _)
      have : 0 ≤ dep.rate * (Real.exp maxClockLogRate * Δ_ask + P.maxLat + E_aff) :=
        mul_nonneg dep.rate_pos.le (by positivity)
      linarith
  | some px =>
      rcases px with ⟨k', x⟩
      -- By `GapRun`, `k' ≤ k` and `(A k').1 = some (k', x)`, so `unifiedAskedGuard` accepted `x`.
      have hplay_k' : k' ≤ k ∧ (A k').1 = some (k', x) := by
        have haux : ∀ m, (A m).1 = some (k', x) → k' ≤ m ∧ (A k').1 = some (k', x) := by
          intro m; induction m with
          | zero =>
              intro h0
              rcases hrun.zero with ⟨r0, hz⟩
              have hz' : A 0 = gapStep _ _ _ _ _ 0 (none, r0) := hz
              rw [hz'] at h0; unfold gapStep at h0; split_ifs at h0 with hg
              · simp only [Option.some.injEq, Prod.mk.injEq] at h0
                rcases h0 with ⟨rfl, rfl⟩
                exact ⟨le_rfl, by rw [hz']; unfold gapStep; rw [ite_eq_left hg]⟩
          | succ m ih =>
              intro hm1
              have hs : A (m + 1) = gapStep _ _ _ _ _ (m + 1) (A m) := hrun.succ m
              rw [hs] at hm1; unfold gapStep at hm1
              split_ifs at hm1 with hg
              · simp only [Option.some.injEq, Prod.mk.injEq] at hm1
                rcases hm1 with ⟨rfl, rfl⟩
                exact ⟨le_rfl, by rw [hs]; unfold gapStep; rw [ite_eq_left hg]⟩
              · obtain ⟨hle, heq⟩ := ih hm1; exact ⟨Nat.le_succ_of_le hle, heq⟩
        exact haux k hAk
      have hguard : unifiedAskedGuard dep lookahead c u knobs (w.host r)
          (unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) (n k'))
          ((w.clock (w.host r)).read ((w.speaker r).asked (B k'))) x = true := by
        have hiff := (unifiedStepAskedPost_fst_eq_iff dep lookahead c hu0 knobs w lookahead
          (unifiedAskedStep_sample_req dep lookahead c u hk p r) (k := k') (x := x)).1 hplay_k'.2
        rw [← hiff.2]; exact hiff.1
      have hcp : candPlayable Nat.floor P.lookahead
          (unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) (n k')).held x
          = true := by
        unfold unifiedAskedGuard at hguard; simp only [Bool.and_eq_true] at hguard
        exact hguard.1.1.2
      obtain ⟨hx0, hheld⟩ := (candPlayable_eq_true_iff P.lookahead _ x).1 hcp
      have hfl_in : InHeld (unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r)
          (n k')).held ⌊x⌋₊ := by
        refine hheld ⌊x⌋₊ ?_
        have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hla1 : (1 : ℝ) ≤ (P.lookahead : ℕ) := by exact_mod_cast P.lookahead.pos
        rw [abs_lt]; constructor <;> linarith
      have hfl_cs : ⌊x⌋₊ ∈ ((unifiedSolution dep lookahead c u knobs).states w lookahead
          (n k')).held (w.host r) :=
        (unifiedHostStateAt_held_subset dep lookahead c u knobs w lookahead (w.host r)
          (n k')).2 ⌊x⌋₊ hfl_in
      have hcap_le_et := codedState_held_capture_le_eventTime
        (unifiedSolution dep lookahead c u knobs) w lookahead hfl_cs
      rw [unifiedAskedStep_eventTime dep lookahead c u hk p r (B k')] at hcap_le_et
      have hB_le : B k' ≤ B k := Nat.div_le_div_right hplay_k'.1
      have hcap_le_out : PathSample.captureAt θ ω dep ⌊x⌋₊
          ≤ PathSample.outAt θ ω dep r k + Δ_ask :=
        hcap_le_et.trans (((w.speaker r).asked_mono hB_le).trans hask)
      -- Convert `captureAt ⌊x⌋₊ ≤ outAt k + Δ_ask` into `⌊x⌋₊ / dep.rate ≤ devReading + ...`.
      have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
      have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
      have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
        clockAdvance_surjective hcd
          (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
          (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
      have hdev_fl : PathSample.devReading θ ω dep none (PathSample.captureAt θ ω dep ⌊x⌋₊)
          = (⌊x⌋₊ : ℝ) / dep.rate := by
        unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
        rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
      have hdev_mono : PathSample.devReading θ ω dep none (PathSample.captureAt θ ω dep ⌊x⌋₊)
          ≤ PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k + Δ_ask) := by
        unfold PathSample.devReading
        have := (clockAdvance_sub_bounds hcd hbd hcap_le_out).1
        nlinarith [Real.exp_pos (-maxClockLogRate)]
      have hdev_step : PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k + Δ_ask)
          - PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
          ≤ Real.exp maxClockLogRate * Δ_ask := by
        unfold PathSample.devReading
        have := (clockAdvance_sub_bounds hcd hbd (show PathSample.outAt θ ω dep r k
          ≤ PathSample.outAt θ ω dep r k + Δ_ask by linarith)).2
        linarith
      have hx_le : x ≤ dep.rate * (PathSample.devReading θ ω dep none
          (PathSample.outAt θ ω dep r k) + Real.exp maxClockLogRate * Δ_ask) + 1 := by
        have hfl_div : (⌊x⌋₊ : ℝ) / dep.rate ≤ PathSample.devReading θ ω dep none
            (PathSample.outAt θ ω dep r k) + Real.exp maxClockLogRate * Δ_ask := by
          linarith [hdev_fl, hdev_mono, hdev_step]
        have hfl_mul : (⌊x⌋₊ : ℝ) ≤ dep.rate * (PathSample.devReading θ ω dep none
            (PathSample.outAt θ ω dep r k) + Real.exp maxClockLogRate * Δ_ask) := by
          rwa [div_le_iff₀ dep.rate_pos, mul_comm] at hfl_div
        linarith [Nat.lt_floor_add_one x]
      have hX_ge : dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
          - P.maxLat - E_aff) ≤ X k := by
        dsimp only [X, unifiedBridgeX]
        have hl := (unifiedBridgeLvlX_bounds dep lookahead c u hk p r (B k)).2
        have ha := (abs_le.mp (unifiedBridgeAffX_abs_le dep lookahead c u hk p r hE (B k)
          (PathSample.outAt θ ω dep r k))).2
        nlinarith [dep.rate_pos]
      refine le_trans ?_ (le_max_right _ _)
      linarith

/-- **Deterministic `hFirstLo` bound (`unifiedBridge_hFirstLo`):**
whenever `(A m).1 = some (m, x)` (NO `EstBlk` and NO `asked < out` needed!), `X m - x` is bounded
deterministically by `dep.rate * (exp κ * unifiedHostHardLatencyCap ... + E_aff)`. -/
theorem unifiedBridge_hFirstLo (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (r : Fin R) {E_aff : ℝ} (hE : 0 ≤ E_aff) {m : ℕ} {x : ℝ}
    (hm : (unifiedStepAskedPost dep lookahead c u knobs (unifiedWorld dep p) lookahead r
        (unifiedAskedStep dep lookahead c u hk p r (unifiedSampleBlock dep r m))
        (unifiedSampleBlock dep r m) m).1 = some (m, x)) :
    unifiedBridgeX dep lookahead c u hk p r E_aff m - x
      ≤ dep.rate * (Real.exp maxClockLogRate
          * unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r) + E_aff) := by
  set w := unifiedWorld dep p; set θ := extractHyper p.1; set ω := extractDyn p.2
  set hreg := extractRegular p.1 p.2; set up := paramsOfDeployment dep lookahead c u knobs
  set b := unifiedSampleBlock dep r m; set nb := unifiedAskedStep dep lookahead c u hk p r b
  set st := unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) nb
  set now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  have hiff := (unifiedStepAskedPost_fst_eq_iff dep lookahead c hu0 knobs w lookahead
    (unifiedAskedStep_sample_req dep lookahead c u hk p r) (k := m) (x := x)).1 hm
  have hg_true : unifiedAskedGuard dep lookahead c u knobs (w.host r) st now x = true := by
    rw [← hiff.2]; exact hiff.1
  have hx0 : 0 ≤ x := by
    have hcp : candPlayable Nat.floor up.base.lookahead st.held x = true := by
      unfold unifiedAskedGuard at hg_true; simp only [Bool.and_eq_true] at hg_true
      exact hg_true.1.1.2
    exact ((candPlayable_eq_true_iff up.base.lookahead st.held x).1 hcp).1
  -- Repeat the exact 25-line `unifiedAskedGuard_ageBounded` + `unifiedHostStateAt_capRef_good`.
  obtain ⟨ref, refRead, tgtLat, hcr, href_le, _, hfresh⟩ :=
    unifiedAskedGuard_ageBounded dep lookahead c u knobs (w.host r) st hg_true
  obtain ⟨t_rx, ht_rx_read, hlag_rx⟩ :=
    unifiedHostStateAt_capRef_good dep lookahead c u hk p lookahead nb (w.host r) hcr
  have hM_nn : (0 : ℝ) ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound := by
    have hM : (0 : ℝ) ≤ up.base.maxLat := hk.maxLat_nonneg
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    nlinarith [hk.ageSlack_nonneg]
  have hdt_ask_rx : (w.speaker r).asked b - t_rx
      ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound * Real.exp maxClockLogRate := by
    by_cases hle : t_rx ≤ (w.speaker r).asked b
    · have hch := clockAdvance_sub_bounds (PathSample.continuous_hostLogRateAt θ ω hreg (w.host r))
        (PathSample.abs_hostLogRateAt_le θ ω (w.host r)) hle
      have hsub : (w.clock (w.host r)).read ((w.speaker r).asked b) - (w.clock (w.host r)).read t_rx
          = clockAdvance (PathSample.hostLogRateAt θ ω (w.host r)) ((w.speaker r).asked b)
            - clockAdvance (PathSample.hostLogRateAt θ ω (w.host r)) t_rx := by
        change PathSample.hostReading θ ω (w.host r) _ - PathSample.hostReading θ ω (w.host r) _ = _
        unfold PathSample.hostReading; ring
      have h1 : Real.exp (-maxClockLogRate) * ((w.speaker r).asked b - t_rx)
          ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound := by
        rw [← ht_rx_read] at hfresh; linarith [hch.1]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos maxClockLogRate).le
      have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    · push Not at hle
      exact le_trans (by linarith) (mul_nonneg hM_nn (Real.exp_pos _).le)
  have hkb := mem_unifiedSampleBlock dep p r m
  have hdt_out_ask : (w.speaker r).out (m + 1) - (w.speaker r).asked b ≤ depMaxLeadBlock dep := by
    have hmem := (mem_block_iff (w.speaker r) b m).1 hkb
    have hB := dep.devBlockSize (some (dep.device r))
    have hf1 : (w.speaker r).first b = b * dep.devBlockSize (some (dep.device r)) := rfl
    have hf2 : (w.speaker r).first (b + 1) = (b + 1) * dep.devBlockSize (some (dep.device r)) := rfl
    have hm1_le : m + 1 ≤ (b + 1) * dep.devBlockSize (some (dep.device r)) := by
      rw [hf2] at hmem; omega
    have hle_b : b * dep.devBlockSize (some (dep.device r)) ≤ m + 1 := by rw [hf1] at hmem; omega
    have hsub_out := (unifiedWorld_out_sub_bounds dep p r hle_b).2
    have hdiff_le : (((m + 1 : ℕ) : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ))
          / dep.rate ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
      refine div_le_div_of_nonneg_right ?_ dep.rate_pos.le
      rw [← Nat.cast_sub hle_b]; exact_mod_cast (show m + 1 - b * dep.devBlockSize
        (some (dep.device r)) ≤ dep.devBlockSize (some (dep.device r)) by
          rw [Nat.add_mul, one_mul] at hm1_le; omega)
    have hasked_ge : (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
        - Real.exp maxClockLogRate * dep.speakerLead r ≤ (w.speaker r).asked b := by
      have h1 : PathSample.speakerPrePause θ ω dep r b ≤ (w.speaker r).asked b :=
        GenerativeWorld.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
      have h2 : PathSample.requestAt θ ω dep r b ≤ PathSample.speakerPrePause θ ω dep r b :=
        le_trans (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
          (StreamingWorld.le_fifoMax (fun b' => PathSample.requestAt θ ω dep r b'
            + PathSample.devCbJitter θ ω dep (some (dep.device r)) b'
                (PathSample.requestAt θ ω dep r b')) b)
      have h3 : (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
          - PathSample.requestAt θ ω dep r b ≤ Real.exp maxClockLogRate * dep.speakerLead r := by
        set ℓ := PathSample.devLogRateAt θ ω dep (some (dep.device r))
        have hc := PathSample.continuous_devLogRateAt θ ω hreg dep (some (dep.device r))
        have hb' := PathSample.abs_devLogRateAt_le θ ω dep (some (dep.device r))
        have hsurj := clockAdvance_surjective hc
          (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hc hb')
          (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hc hb')
        have hca1 : clockAdvance ℓ (PathSample.requestAt θ ω dep r b)
            = clockAdvance ℓ (PathSample.devStartTime ω (dep.device r))
              + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate
                - dep.speakerLead r) := clockAdvance_clockAdvanceTime hsurj _
        have hca2 : clockAdvance ℓ ((w.speaker r).out (b * dep.devBlockSize (some (dep.device r))))
            = clockAdvance ℓ (PathSample.devStartTime ω (dep.device r))
              + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate) :=
          clockAdvance_clockAdvanceTime hsurj _
        have h12 : PathSample.requestAt θ ω dep r b
            ≤ (w.speaker r).out (b * dep.devBlockSize (some (dep.device r))) :=
          (clockAdvanceTime_strictMono hc hsurj).monotone (by linarith [dep.speakerLead_pos r])
        have hlo := (StreamingWorld.clockAdvance_sub_bounds hc hb' h12).1
        have hdiff : clockAdvance ℓ ((w.speaker r).out
            (b * dep.devBlockSize (some (dep.device r))))
            - clockAdvance ℓ (PathSample.requestAt θ ω dep r b) = dep.speakerLead r := by
          rw [hca1, hca2]; ring
        rw [hdiff] at hlo
        have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
        have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos maxClockLogRate).le
    have hlead := speaker_lead_block_le_depMaxLeadBlock dep r
    linarith
  have hdt_ref_fl : w.source.capture ref - w.source.capture ⌊x⌋₊
      ≤ Real.exp maxClockLogRate * (up.base.maxLat + knobs.ageSlack)
        + Real.exp maxClockLogRate / dep.rate := by
    rcases le_total ref ⌊x⌋₊ with hle | hle
    · have hmono := w.source.capture_strictMono.monotone hle
      have hM : (0 : ℝ) ≤ up.base.maxLat + knobs.ageSlack :=
        add_nonneg hk.maxLat_nonneg hk.ageSlack_nonneg
      nlinarith [Real.exp_pos maxClockLogRate, div_nonneg (Real.exp_pos maxClockLogRate).le
        dep.rate_pos.le]
    · have hsub := (unifiedWorld_capture_sub_bounds dep p hle).2
      have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hdiff : ((ref : ℝ) - (⌊x⌋₊ : ℝ)) / dep.rate
          ≤ (up.base.maxLat + knobs.ageSlack) + 1 / dep.rate := by
        have h1 : (ref : ℝ) - (⌊x⌋₊ : ℝ) ≤ (up.base.maxLat + knobs.ageSlack) * dep.rate + 1 := by
          linarith
        have hdiv := div_le_div_of_nonneg_right h1 dep.rate_pos.le
        rwa [add_div, mul_div_cancel_right₀ _ dep.rate_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos maxClockLogRate).le
      rw [mul_add, mul_one_div] at hmul; exact hsub.trans hmul
  have hout_le : (w.speaker r).out m - w.source.capture ⌊x⌋₊
      ≤ unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r) := by
    have hout_m := ((w.speaker r).out_strictMono (Nat.lt_succ_self m)).le
    have hw_host : w.host r = dep.host r := rfl
    rw [hw_host] at hlag_rx
    unfold unifiedHostHardLatencyCap; linarith
  have hL_nn : 0 ≤ unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r) := by
    unfold unifiedHostHardLatencyCap unifiedHostCapRefLagCap
    by_cases hhs : dep.host r = dep.sender
    · rw [ite_eq_left hhs]
      have h1 : 0 ≤ (paramsOfDeployment dep lookahead c u knobs).base.maxLat := hk.maxLat_nonneg
      have h2 : 0 ≤ knobs.ageSlack := hk.ageSlack_nonneg
      have h3 : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
      have h4 : 0 ≤ depMaxLeadBlock dep :=
        le_trans (mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
          (div_nonneg (Nat.cast_nonneg (dep.devBlockSize (some (dep.device r)))) dep.rate_pos.le)))
          (speaker_lead_block_le_depMaxLeadBlock dep r)
      have h5 : 0 ≤ (UnifiedConfig.ofDeployment dep).capBufDur := by
        unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
      have h6 : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      have h7 : 0 ≤ Real.exp maxClockLogRate *
          (((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)
            * physRateBound
          + ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)) :=
        mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (by linarith) h3) (by linarith))
      have h8 : 0 ≤ Real.exp maxClockLogRate * (UnifiedConfig.ofDeployment dep).capBufDur :=
        mul_nonneg (Real.exp_pos _).le h5
      linarith
    · rw [ite_eq_right hhs]
      exact (unifiedHardLatencyCap_pos dep lookahead c u hk).le
  -- Convert `out m - capture ⌊x⌋₊ ≤ L_hard` into `devReading (out m) - x / rate ≤ exp κ * L_hard`.
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
    clockAdvance_surjective hcd
      (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  have hdev_fl : PathSample.devReading θ ω dep none (w.source.capture ⌊x⌋₊)
      = (⌊x⌋₊ : ℝ) / dep.rate := by
    change PathSample.devReading θ ω dep none (PathSample.captureAt θ ω dep ⌊x⌋₊) = _
    unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
  have hdev_diff : PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r m)
      - (⌊x⌋₊ : ℝ) / dep.rate ≤ Real.exp maxClockLogRate
        * unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r) := by
    rw [← hdev_fl]
    rcases le_total (w.source.capture ⌊x⌋₊) ((w.speaker r).out m) with hle | hle
    · have hhi := (clockAdvance_sub_bounds hcd hbd hle).2
      have heq : PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r m)
            - PathSample.devReading θ ω dep none (w.source.capture ⌊x⌋₊)
          = clockAdvance (PathSample.devLogRateAt θ ω dep none) ((w.speaker r).out m)
            - clockAdvance (PathSample.devLogRateAt θ ω dep none) (w.source.capture ⌊x⌋₊) := rfl
      rw [heq]; exact hhi.trans (mul_le_mul_of_nonneg_left hout_le (Real.exp_pos _).le)
    · have hlo := (clockAdvance_sub_bounds hcd hbd hle).1
      have hneg : PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r m)
          - PathSample.devReading θ ω dep none (w.source.capture ⌊x⌋₊) ≤ 0 := by
        change clockAdvance (PathSample.devLogRateAt θ ω dep none) ((w.speaker r).out m)
          - clockAdvance (PathSample.devLogRateAt θ ω dep none) (w.source.capture ⌊x⌋₊) ≤ 0
        nlinarith [Real.exp_pos (-maxClockLogRate)]
      exact hneg.trans (mul_nonneg (Real.exp_pos _).le hL_nn)
  have hX_le : unifiedBridgeX dep lookahead c u hk p r E_aff m
      ≤ dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r m) + E_aff) := by
    unfold unifiedBridgeX
    have hl := (unifiedBridgeLvlX_bounds dep lookahead c u hk p r b).1
    have ha := (abs_le.mp (unifiedBridgeAffX_abs_le dep lookahead c u hk p r hE b
      (PathSample.outAt θ ω dep r m))).1
    nlinarith [dep.rate_pos]
  have hfl_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hmul_d : dep.rate * PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r m)
      - (⌊x⌋₊ : ℝ) ≤ dep.rate * (Real.exp maxClockLogRate
        * unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r)) := by
    have hm' := mul_le_mul_of_nonneg_left hdev_diff dep.rate_pos.le
    rw [mul_sub, mul_div_cancel₀ _ dep.rate_pos.ne'] at hm'; exact hm'
  linarith

end BridgeTrajectoryAndJumps

/-! ## Section 3: Exact raw-target error & `unifiedClampBlockTarget` discharge -/

section BridgeTargetAndClamp

variable [Fintype H] [DecidableEq H]

/-- Exact speaker `deviceRing` equality inside `unifiedAskedTarget` at block `b`. -/
private theorem unifiedAskedTarget_outRing_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) :
    let w := unifiedWorld dep p; let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let nb := unifiedAskedStep dep lookahead c u hk p r b
    let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb
    let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
    let first := (((w.speaker r).block b).head?.getD 0)
    let outD := cfg.outBlockDur r
    let safeReported := devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now
      ((w.speaker r).reported b)
    let safeRep := safeReported
      - ((first : ℝ) - ((st.outCount r * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
    pushBounded (2 * up.base.devWin) (st.outCount r, now, safeRep) (st.outRing r)
      = deviceRing (2 * up.base.devWin)
          (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
          (unifiedOutSafeRep dep knobs w r) b := by
  intro w cfg up nb st now first outD safeReported safeRep
  have hdr := unifiedHostStateAt_devRings_exact dep lookahead c u knobs p lookahead nb
  have hask_b : ((unifiedSolution dep lookahead c u knobs).states w lookahead nb).askedNext r = b :=
    (unifiedAskedStep_spec dep lookahead c u hk p r b).1
  have hoc : st.outCount r = b := (hdr.2.2 r).1.trans hask_b
  have hBr_pos : 0 < dep.devBlockSize (some (dep.device r)) :=
    dep.devBlockSize_pos (some (dep.device r))
  have hfirst : first = b * dep.devBlockSize (some (dep.device r)) := by
    dsimp only [first]; unfold PlaybackDevice.block
    have hf1 : (w.speaker r).first b = b * dep.devBlockSize (some (dep.device r)) := rfl
    have hf2 : (w.speaker r).first (b + 1) = (b + 1) * dep.devBlockSize (some (dep.device r)) := rfl
    rw [hf1, hf2, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    cases hB : dep.devBlockSize (some (dep.device r)) with
    | zero => omega
    | succ B' => simp [List.range']
  have hob : cfg.outBlock r = dep.devBlockSize (some (dep.device r)) :=
    Nat.max_eq_right hBr_pos
  have hsafe : safeRep = unifiedOutSafeRep dep knobs w r b := by
    dsimp only [safeRep, safeReported]; rw [hoc, hfirst, hob, sub_self, zero_div, sub_zero]
    have hod : outD = (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
      dsimp only [outD]; unfold UnifiedConfig.outBlockDur; rw [hob]; rfl
    rw [hod]; rfl
  rw [hoc, hsafe, (hdr.2.2 r).2]
  by_cases hb0 : b = 0
  · rw [hask_b, hb0, ite_eq_left rfl]
    have hcap : 1 ≤ 2 * up.base.devWin := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams]; omega
    dsimp only [now]; rw [hb0]
    exact pushBounded_deviceRing_zero hcap
      (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
      (unifiedOutSafeRep dep knobs w r)
  · rw [hask_b, ite_eq_right hb0]
    have hsub : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
    have hstep_dr := pushBounded_deviceRing (2 * up.base.devWin)
      (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
      (unifiedOutSafeRep dep knobs w r) (b - 1)
    rw [hsub] at hstep_dr
    change pushBounded (2 * up.base.devWin) (b, now, unifiedOutSafeRep dep knobs w r b)
      (deviceRing (2 * up.base.devWin)
        (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
        (unifiedOutSafeRep dep knobs w r) (b - 1)) = _
    exact hstep_dr

omit [DecidableEq H] in
/-- Nonnegativity of `unifiedSyncAffErr` whenever `0 ≤ Δ_sync` and `UnifiedKnobsValid knobs`. -/
theorem unifiedSyncAffErr_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) {R_sh R_all Δ_sync : ℝ}
    (hΔ : 0 ≤ Δ_sync) :
    0 ≤ unifiedSyncAffErr (H := H) (paramsOfDeployment dep lookahead c u knobs).base
      R_sh R_all Δ_sync := by
  set P := (paramsOfDeployment dep lookahead c u knobs).base
  have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hγ0 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by linarith
  have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  have hden0 : (0 : ℝ) < 1 - 2 * maxRelSkew := by unfold maxRelSkew; norm_num
  have htick0 : 0 ≤ P.tick :=
    (deriveUnifiedParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep) lookahead
      (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos).le
  have hA0 : 0 ≤ P.adaptTime := hk.adaptTime_pos.le
  have hrl0 : 0 ≤ P.maxReplyLag := hk.maxReplyLag_pos.le
  have hrtt0 : 0 ≤ P.rttFloor := hk.rttFloor_pos.le
  have hdir0 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
      * (2 * P.adaptTime + P.maxReplyLag / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hind0 : 0 ≤ unifiedIndirectEdgeAddErr P R_all :=
    hdir0.trans (directEdge_addErr_le_indirect P hA0 htick0 hrl0 hrtt0)
  have hmax0 : 0 ≤ max P.rttFloor R_sh := le_trans hrtt0 (le_max_left _ _)
  have hblue0 : 0 ≤ unifiedBlueOffsetErr (H := H) P R_sh R_all := by
    unfold unifiedBlueOffsetErr
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hmax0)
      (mul_nonneg (Nat.cast_nonneg _) hind0)
  unfold unifiedSyncAffErr
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one hden0.le) hblue0)
    (mul_nonneg (div_nonneg (by linarith) hden0.le) hΔ)

/-- **Raw-target accuracy theorem (`unifiedBridge_rawTarget_err_le`):**
for ANY speaker `r : Fin R` (local OR remote!) on block `b`, whenever:
1. the speaker device window `b` satisfies the `unifiedOutRead_err_of_window` hypotheses (`Δ_out`),
2. `st.capRef = some (ref, refRead, tgtLat)` with `CapRefWitness` block `b_ref` satisfying the
   `unifiedCapRead_err_of_window` hypotheses (`Δ_cap`),
3. if `dep.host r ≠ dep.sender`, `st.sync = some info` (`info.ready = true`) satisfies the
   `unifiedHostStateAt_sync_offset_err_le` witness hypotheses with `(R_sh, R_all, Δ_sync)` (and
   `E_aff = unifiedSyncAffErr P R_sh R_all Δ_sync`), and `st.ready = true`,
4. `targetRegime` is constant between `captureAt ref` and `outAt (b * B_r)`, and
   `|outAt k - captureAt ref| ≤ L_ref` for all `k` in block `b`,
then the raw target inside `unifiedAskedTarget` matches `unifiedBridgeX` within
`E_est := dep.rate * ((1 / (1 - 2 * maxRelSkew)) * ε_spk + ε_cap + 2 * (exp κ - 1) * L_ref)`! -/
theorem unifiedBridge_rawTarget_err_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) {b : ℕ} {Δ_out Δ_cap R_sh R_all Δ_sync L_ref : ℝ}
    (hΔ_sync0 : 0 ≤ Δ_sync)
    {ref : ℕ} {refRead tgtLat : ℝ}
    (hready : (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead
      (dep.host r) (unifiedAskedStep dep lookahead c u hk p r b)).ready = true)
    (hcapRef : (unifiedHostStateAt dep lookahead c u knobs (unifiedWorld dep p) lookahead
      (dep.host r) (unifiedAskedStep dep lookahead c u hk p r b)).capRef
        = some (ref, refRead, tgtLat))
    (hout_win :
      let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D_r := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      2 * win ≤ b + 1
        ∧ (∃ j₀, b + 1 - win ≤ j₀ ∧ j₀ ≤ b ∧
            (w.speaker r).asked j₀ - PathSample.requestAt θ ω dep r j₀
              ≤ (D_r / 2) * Real.exp (-maxClockLogRate))
        ∧ (∀ j, b + 1 - win ≤ j → j ≤ b →
            ∃ i, j - win ≤ i ∧ i ≤ j ∧
              (w.speaker r).asked i - PathSample.requestAt θ ω dep r i ≤ Δ_out))
    (hcap_win :
      let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let B_c := dep.devBlockSize none; let D_c := (B_c : ℝ) / dep.rate
      let b_ref := ref / B_c
      2 * win ≤ b_ref + 1
        ∧ (∃ j₀, b_ref + 1 - win ≤ j₀ ∧ j₀ ≤ b_ref ∧
            w.source.handed j₀ - PathSample.captureAt θ ω dep ((j₀ + 1) * B_c - 1)
              ≤ (D_c / 2) * Real.exp (-maxClockLogRate))
        ∧ (∀ j, b_ref + 1 - win ≤ j → j ≤ b_ref →
            ∃ i, j - win ≤ i ∧ i ≤ j ∧
              w.source.handed i - PathSample.captureAt θ ω dep ((i + 1) * B_c - 1) ≤ Δ_cap))
    (hsync_ok : dep.host r ≠ dep.sender →
      let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
      let P := (paramsOfDeployment dep lookahead c u knobs).base
      let nb := unifiedAskedStep dep lookahead c u hk p r b
      let B_r := dep.devBlockSize (some (dep.device r))
      ∃ info, (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb).sync
          = some info
        ∧ info.ready = true
        ∧ ∀ (k_w : ℕ), k_w < nb →
            let t_k := σ.eventTime w lookahead k_w
            let edges_k := (unifiedHostStateAt dep lookahead c u knobs w lookahead dep.sender
              (k_w + 1)).edges
            let act := freshEdges P.adaptTime ((w.clock dep.sender).read t_k) edges_k
            info.refTime = (w.clock dep.sender).read t_k →
            (∀ v : H, Relation.ReflTransGen
                (fun u v => u ≠ v ∧ (edgeLookup act u v).isSome) dep.sender v)
              ∧ (∃ e_sh, edgeLookup act dep.sender (dep.host r) = some e_sh ∧ e_sh.minRtt ≤ R_sh)
              ∧ (∀ (v : H) (m : ℕ) (eo : EdgeEst ℝ), v ≠ dep.sender → m < k_w + 1 →
                  unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac P
                    ((w.clock dep.sender).read (σ.eventTime w lookahead m))
                    ((unifiedHostStateAt dep lookahead c u knobs w lookahead dep.sender
                      (m + 1)).probes v) = some eo →
                  (w.clock dep.sender).read t_k - 2 * P.adaptTime - P.tick ≤ eo.refTime →
                  eo.minRtt ≤ max P.rttFloor R_all)
              ∧ (∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
                  |(w.clock dep.sender).read ((w.speaker r).out k)
                    - (w.clock dep.sender).read t_k| ≤ Δ_sync))
    (htgt_same :
      let θ := extractHyper p.1; let ω := extractDyn p.2
      let B_r := dep.devBlockSize (some (dep.device r))
      PathSample.targetRegime θ (PathSample.captureAt θ ω dep ref)
        = PathSample.targetRegime θ (PathSample.outAt θ ω dep r (b * B_r)))
    (hL_ref :
      let θ := extractHyper p.1; let ω := extractDyn p.2
      let B_r := dep.devBlockSize (some (dep.device r))
      ∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
        |PathSample.outAt θ ω dep r k - PathSample.captureAt θ ω dep ref| ≤ L_ref) :
    let w := unifiedWorld dep p; let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs; let P := up.base
    let nb := unifiedAskedStep dep lookahead c u hk p r b
    let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb
    let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
    let B_r := dep.devBlockSize (some (dep.device r)); let D_r := (B_r : ℝ) / dep.rate
    let D_c := (dep.devBlockSize none : ℝ) / dep.rate
    let ε_spk := unifiedDevReadErr knobs D_r (dep.speakerLead r) Δ_out
    let ε_cap := unifiedDevReadErr knobs D_c (-D_c) Δ_cap + 1 / dep.rate
    let E_aff := unifiedSyncAffErr (H := H) P R_sh R_all Δ_sync
    let E_est := dep.rate * ((1 / (1 - 2 * maxRelSkew)) * ε_spk + ε_cap
      + 2 * (Real.exp maxClockLogRate - 1) * L_ref)
    let outD := cfg.outBlockDur r
    let first := ((w.speaker r).block b).head?.getD 0
    let safeReported := devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now
      ((w.speaker r).reported b)
    let safeRep := safeReported
      - ((first : ℝ) - ((st.outCount r * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
    let ring := pushBounded (2 * P.devWin) (st.outCount r, now, safeRep) (st.outRing r)
    let outStride := devSlowStride Nat.floor up.knobs.slowStrideDur outD
    let nextSpkEst := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors P.devWin
      outStride (gateTol physRateBound P.devWin outD) outD ring (st.outSlowRing r)).1.or
        (st.lastSpkEst r)
    let rawTgt : ℕ → ℝ := fun j =>
      match st.capRef with
      | none => 0
      | some (ref', refRead', tgtLat') =>
          let outRead := match nextSpkEst with
            | some e => e.readAt cfg.rate outD j
            | none => (j : ℝ) / cfg.rate
          let lvl := max 0 (min (unifiedBaseTarget P tgtLat' + st.excess r) P.maxLat)
          (ref' : ℝ) + (outRead - unifiedOffsetFromSender cfg (dep.host r) st outRead
            - refRead' - lvl) * cfg.rate
    ∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
      |rawTgt k - unifiedBridgeX dep lookahead c u hk p r E_aff k| ≤ E_est := by
  intro w cfg up P nb st now B_r D_r D_c ε_spk ε_cap E_aff E_est
    outD first safeReported safeRep ring outStride nextSpkEst rawTgt k hk1 hk2
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  have hBr_pos : 0 < B_r := dep.devBlockSize_pos (some (dep.device r))
  have hBc_pos : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
  have hblk_k : unifiedSampleBlock dep r k = b := by
    unfold unifiedSampleBlock; dsimp only [B_r] at hk1 hk2
    have h1 : b ≤ k / dep.devBlockSize (some (dep.device r)) :=
      (Nat.le_div_iff_mul_le hBr_pos).mpr hk1
    have h2 : k / dep.devBlockSize (some (dep.device r)) < b + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk2)
    omega
  -- 1. Speaker device filter `outRead` bound.
  have hring := unifiedAskedTarget_outRing_eq dep lookahead c u hk p r b
  have houtD_eq : outD = D_r := by
    dsimp only [outD, D_r]; unfold UnifiedConfig.outBlockDur
    have hob : cfg.outBlock r = dep.devBlockSize (some (dep.device r)) := Nat.max_eq_right hBr_pos
    rw [hob]; rfl
  obtain ⟨e_out, he_out_eq, he_out_err⟩ := unifiedOutRead_err_of_window dep hk p r
    (stride := outStride) (b := b) (Δ_base := Δ_out) hout_win.1 hout_win.2.1 hout_win.2.2
    (st.outSlowRing r)
  have hdevWin : P.devWin = 2 * (knobs.devWinHalf : ℕ) + 1 := rfl
  have hnext_spk : nextSpkEst = some e_out := by
    dsimp only [nextSpkEst]
    have h1 : ring = deviceRing (2 * P.devWin)
        (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
        (unifiedOutSafeRep dep knobs w r) b := hring
    rw [h1, houtD_eq]
    have he_out_eq' : (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors P.devWin
        outStride (gateTol physRateBound P.devWin D_r) D_r
        (deviceRing (2 * P.devWin)
          (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
          (unifiedOutSafeRep dep knobs w r) b) (st.outSlowRing r)).1 = some e_out := he_out_eq
    rw [he_out_eq']; rfl
  have hspk : |e_out.readAt dep.rate D_r k
      - PathSample.hostReading θ ω (dep.host r) (PathSample.outAt θ ω dep r k)| ≤ ε_spk :=
    he_out_err k hk1 hk2
  -- 2. Capture reference witness & `refRead` bound.
  obtain ⟨b_ref, slowRing_c, prevEst_c, hkept_c, href_eq, htgt_eq, _, hrefRead_eq⟩ :=
    unifiedHostStateAt_capRef_witness dep lookahead c u knobs p lookahead (dep.host r) nb hcapRef
  have hbref_div : ref / dep.devBlockSize none = b_ref := by
    rw [href_eq, Nat.mul_div_cancel _ hBc_pos]
  dsimp only at hcap_win; rw [hbref_div] at hcap_win
  obtain ⟨e_cap, he_cap_eq, _, hcap_clamped⟩ := unifiedCapRead_err_of_window dep hk p
    (stride := up.capSlowStride) (b := b_ref) (Δ_base := Δ_cap) hcap_win.1 hcap_win.2.1
    hcap_win.2.2 slowRing_c
  have hcap_err : |refRead
      - PathSample.hostReading θ ω dep.sender (PathSample.captureAt θ ω dep ref)| ≤ ε_cap := by
    have hcb : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right hBc_pos
    have hbd : cfg.blockDur = D_c := by unfold UnifiedConfig.blockDur; rw [hcb]; rfl
    have he_c' : (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors P.devWin
        up.capSlowStride (gateTol physRateBound P.devWin cfg.blockDur) cfg.blockDur
        (deviceRing (2 * P.devWin) (fun i => (w.clock dep.sender).read (w.source.handed i))
          (unifiedCapSafeRep dep knobs w) b_ref) slowRing_c).1 = some e_cap := by
      rw [hdevWin, hbd]; exact he_cap_eq
    have hrefRead_sim : refRead = max ((w.clock dep.sender).read (w.source.handed b_ref)
          - 2 * cfg.capBufDur)
        (min ((w.clock dep.sender).read (w.source.handed b_ref))
          (e_cap.readAt dep.rate D_c (b_ref * dep.devBlockSize none))) := by
      rw [hrefRead_eq, he_c']; rw [Option.some_or]; rw [hbd, href_eq]; rfl
    rw [hrefRead_sim, href_eq]; exact hcap_clamped hkept_c
  -- 3. Sync offset error & `unifiedBridgeAffX = A_b`.
  set t_out := PathSample.outAt θ ω dep r k
  set outRead := e_out.readAt dep.rate D_r k
  have hsync_part :
      let A_b := unifiedBridgeAffX dep lookahead c u hk p r E_aff b t_out
      |unifiedOffsetFromSender cfg (dep.host r) st outRead
        - (PathSample.hostReading θ ω (dep.host r) t_out
            - PathSample.hostReading θ ω dep.sender t_out + A_b)|
        ≤ (2 * maxRelSkew / (1 - 2 * maxRelSkew)) * ε_spk := by
    by_cases hhs : dep.host r = dep.sender
    · have hA0 : unifiedBridgeAffX dep lookahead c u hk p r E_aff b t_out = 0 := by
        unfold unifiedBridgeAffX
        rw [ite_eq_left hready]; unfold unifiedOffsetFromSender
        have hhs' : dep.host r = cfg.sender := hhs
        rw [ite_eq_left hhs', hhs, sub_self, sub_zero]
        have hE_nn : 0 ≤ E_aff :=
          unifiedSyncAffErr_nonneg dep lookahead c u hk hΔ_sync0
        rw [min_eq_right hE_nn, max_eq_right (by linarith)]
      dsimp only; rw [hA0]; unfold unifiedOffsetFromSender
      have hhs' : dep.host r = cfg.sender := hhs
      rw [ite_eq_left hhs', hhs, sub_self, add_zero, sub_zero, abs_zero]
      have hm : (0 : ℝ) ≤ 2 * maxRelSkew / (1 - 2 * maxRelSkew) := by unfold maxRelSkew; norm_num
      exact mul_nonneg hm (le_trans (abs_nonneg _) hspk)
    · obtain ⟨info, hsy, hir, hwit⟩ := hsync_ok hhs
      have hres := unifiedHostStateAt_sync_offset_err_le dep lookahead c u hk p lookahead hhs
        (t_play := t_out) (R_sh := R_sh) (R_all := R_all) (Δ_sync := Δ_sync) hsy hir
        (fun k_w hkw href_k =>
          let h := hwit k_w hkw href_k
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 k hk1 hk2⟩)
      have hA_eq : unifiedBridgeAffX dep lookahead c u hk p r E_aff b t_out
          = unifiedOffsetFromSender cfg (dep.host r) st
              (PathSample.hostReading θ ω (dep.host r) t_out)
            - (PathSample.hostReading θ ω (dep.host r) t_out
                - PathSample.hostReading θ ω dep.sender t_out) := by
        unfold unifiedBridgeAffX; rw [ite_eq_left hready]
        have hres1 : |unifiedOffsetFromSender cfg (dep.host r) st
            (PathSample.hostReading θ ω (dep.host r) t_out)
            - (PathSample.hostReading θ ω (dep.host r) t_out
                - PathSample.hostReading θ ω dep.sender t_out)| ≤ E_aff := hres.1
        have habs := abs_le.mp hres1
        rw [min_eq_right habs.2, max_eq_right habs.1]
      dsimp only; rw [hA_eq]
      have hm : (0 : ℝ) ≤ 2 * maxRelSkew / (1 - 2 * maxRelSkew) := by unfold maxRelSkew; norm_num
      exact (hres.2 outRead).trans (mul_le_mul_of_nonneg_left hspk hm)
  -- 4. Level equality `lvl_alg = unifiedBridgeLvlX ... b`.
  have hlvl_eq : max 0 (min (unifiedBaseTarget P tgtLat + st.excess r) P.maxLat)
      = unifiedBridgeLvlX dep lookahead c u hk p r b := by
    unfold unifiedBridgeLvlX
    have ht1 : tgtLat = PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref) := htgt_eq
    have ht2 : PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
        = PathSample.targetLatencyAt θ (PathSample.outAt θ ω dep r (b * B_r)) := by
      unfold PathSample.targetLatencyAt; rw [htgt_same]
    rw [ht1, ht2]
  -- 5. Apply `unifiedRawTarget_err_le_linearX`!
  have hlin := unifiedRawTarget_err_le_linearX θ ω hreg dep r ref t_out outRead
    (unifiedOffsetFromSender cfg (dep.host r) st outRead) refRead
    (max 0 (min (unifiedBaseTarget P tgtLat + st.excess r) P.maxLat))
    (unifiedBridgeLvlX dep lookahead c u hk p r b)
    (unifiedBridgeAffX dep lookahead c u hk p r E_aff b t_out)
    hspk hsync_part hcap_err
  rw [hlvl_eq, sub_self, abs_zero, add_zero] at hlin
  have hraw_eq : rawTgt k = (ref : ℝ) + (outRead
      - unifiedOffsetFromSender cfg (dep.host r) st outRead - refRead
      - unifiedBridgeLvlX dep lookahead c u hk p r b) * dep.rate := by
    dsimp only [rawTgt]
    rw [hcapRef]; dsimp only
    rw [hnext_spk]; dsimp only
    rw [houtD_eq, hlvl_eq]; rfl
  have hX_eq : unifiedBridgeX dep lookahead c u hk p r E_aff k
      = dep.rate * (PathSample.devReading θ ω dep none t_out
          - unifiedBridgeLvlX dep lookahead c u hk p r b
          - unifiedBridgeAffX dep lookahead c u hk p r E_aff b t_out) := by
    unfold unifiedBridgeX; rw [hblk_k]
  rw [hraw_eq, hX_eq]
  have hlin_mul := mul_le_mul_of_nonneg_left hlin dep.rate_pos.le
  rw [mul_div_cancel₀ _ dep.rate_pos.ne'] at hlin_mul
  have h1m : 1 + 2 * (maxRelSkew (K := ℝ)) / (1 - 2 * (maxRelSkew (K := ℝ)))
      = 1 / (1 - 2 * (maxRelSkew (K := ℝ))) := by
    unfold maxRelSkew; norm_num
  have hγ0 : 0 ≤ Real.exp maxClockLogRate - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
  have hLr := mul_le_mul_of_nonneg_left (hL_ref k hk1 hk2)
    (by linarith : (0 : ℝ) ≤ 2 * (Real.exp maxClockLogRate - 1))
  dsimp only [E_est]
  refine hlin_mul.trans (mul_le_mul_of_nonneg_left ?_ dep.rate_pos.le)
  have halg : ε_spk + (2 * (maxRelSkew (K := ℝ)) / (1 - 2 * (maxRelSkew (K := ℝ)))) * ε_spk
      = (1 / (1 - 2 * (maxRelSkew (K := ℝ)))) * ε_spk := by rw [← h1m]; ring
  linarith

/-- Helper: in any `GapRun`, `(A j).1.isSome` is monotone and the played position `x` is
monotone non-decreasing whenever `0 ≤ u`. -/
private theorem gapRun_some_mono {h g u : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr : GapRun h g u G tgt A) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
      ((A j₂).1 = none → (A j₁).1 = none)
        ∧ (∀ k₁ x₁ k₂ x₂, (A j₁).1 = some (k₁, x₁) → (A j₂).1 = some (k₂, x₂) → x₁ ≤ x₂) := by
  intro j₁ j₂ hle
  induction j₂, hle using Nat.le_induction with
  | base =>
      exact ⟨id, fun k₁ x₁ k₂ x₂ h1 h2 => by rw [h1] at h2; cases h2; exact le_rfl⟩
  | succ m hm ih =>
      have hstep := hr.succ m
      constructor
      · intro hnone; apply ih.1
        rw [hstep] at hnone; unfold gapStep at hnone
        by_cases hg : G (m + 1) (gapCand h g u (tgt (m + 1)) (m + 1) (A m)).1 = true
        · rw [ite_eq_left hg] at hnone; cases hnone
        · rwa [ite_eq_right hg] at hnone
      · intro k₁ x₁ k₂ x₂ h1 h2
        rw [hstep] at h2; unfold gapStep at h2
        by_cases hg : G (m + 1) (gapCand h g u (tgt (m + 1)) (m + 1) (A m)).1 = true
        · rw [ite_eq_left hg] at h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, hx2⟩
          cases hAm : (A m).1 with
          | none => exact absurd (ih.1 hAm) (by rw [h1]; simp)
          | some p0 =>
              rcases p0 with ⟨k0, x0⟩
              have hx10 := ih.2 k₁ x₁ k0 x0 h1 hAm
              have hx02 : x0 ≤ (gapCand h g u (tgt (m + 1)) (m + 1) (A m)).1 := by
                unfold gapCand; rw [hAm]; dsimp only
                by_cases hcont : m + 1 = k0 + 1
                · rw [ite_eq_left hcont]
                  unfold playStep clampPace; dsimp only
                  have hge : -u ≤ max (-u) (min u ((A m).2.2
                    + (h * (tgt (m + 1) - x0) - g * (A m).2.2))) := le_max_left _ _
                  linarith
                · rw [ite_eq_right hcont]
                  exact le_trans (by linarith) (le_max_left _ _)
              linarith
        · rw [ite_eq_right hg] at h2; exact ih.2 k₁ x₁ k₂ x₂ h1 h2

/-- Helper: in any `GapRun`, if `(A m).1 = some (k', x')` then `k' ≤ m`, and if `k' = m` then
`x' = (A m).2.1`. -/
private theorem gapRun_played_idx_le_and_val {h g u : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u G tgt A) :
    ∀ m k' x', (A m).1 = some (k', x') → k' ≤ m ∧ (k' = m → x' = (A m).2.1) := by
  intro m; induction m with
  | zero =>
      intro k' x' h0
      rcases hr.zero with ⟨r0, hz⟩
      rw [hz] at h0 ⊢; unfold gapStep at h0 ⊢
      split_ifs at h0 ⊢ with hg
      · simp only [Option.some.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩; exact ⟨le_rfl, fun _ => rfl⟩
  | succ m ih =>
      intro k' x' hs
      have hst := hr.succ m
      rw [hst] at hs ⊢; unfold gapStep at hs ⊢
      split_ifs at hs ⊢ with hg
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact ⟨le_rfl, fun _ => rfl⟩
      · have hle := (ih k' x' hs).1
        exact ⟨Nat.le_succ_of_le hle, fun heq => by omega⟩

/-- Helper: for `0 < b`, `(st b).lastPlayed r = (A (b * B_r - 1)).1`, and at `b = 0`,
`(st 0).lastPlayed r = none`. -/
private theorem unifiedBridge_lastPlayed_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) :
    let w := unifiedWorld dep p; let B_r := dep.devBlockSize (some (dep.device r))
    let B := unifiedSampleBlock dep r
    let n := fun j => unifiedAskedStep dep lookahead c u hk p r (B j)
    let A := fun j => unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n j) (B j) j
    let st := fun b => unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
      (unifiedAskedStep dep lookahead c u hk p r b)
    (st 0).lastPlayed r = none
      ∧ ∀ b, 0 < b → (st b).lastPlayed r = (A (b * B_r - 1)).1 := by
  intro w B_r B n A st
  have hBr : 0 < B_r := dep.devBlockSize_pos (some (dep.device r))
  constructor
  · have hno : ∀ j < unifiedAskedStep dep lookahead c u hk p r 0,
        earliest (((unifiedSolution dep lookahead c u knobs).states w lookahead j).toState.key w)
          (((unifiedSolution dep lookahead c u knobs).states w lookahead j).toState.due)
          ≠ some (.asked r
            (((unifiedSolution dep lookahead c u knobs).states w lookahead j).askedNext r)) := by
      intro j hj he
      have ha1 := askedNext_succ_of_asked (unifiedSolution dep lookahead c u knobs) w lookahead he
      have ha2 := askedNext_monotone (unifiedSolution dep lookahead c u knobs) w lookahead r
        (show j + 1 ≤ unifiedAskedStep dep lookahead c u hk p r 0 by omega)
      have ha0 := (unifiedAskedStep_spec dep lookahead c u hk p r 0).1
      change ((unifiedSolution dep lookahead c u knobs).states w lookahead
        (unifiedAskedStep dep lookahead c u hk p r 0)).askedNext r = 0 at ha0
      change ((unifiedSolution dep lookahead c u knobs).states w lookahead (j + 1)).askedNext r
        ≤ ((unifiedSolution dep lookahead c u knobs).states w lookahead
          (unifiedAskedStep dep lookahead c u hk p r 0)).askedNext r at ha2
      omega
    have hinv : ∀ m ≤ unifiedAskedStep dep lookahead c u hk p r 0,
        (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) m).lastPlayed r
          = none := by
      intro m; induction m with
      | zero =>
          intro _
          simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init, CodedSolution.states,
            CodedState.start, State.start]
      | succ m ihm =>
          intro hm
          have hih := ihm (by omega)
          have hne_a := hno m (by omega)
          -- Use `unifiedStepAskedPre` at `b = 0` or step invariance of `lastPlayed r`!
          set cs := (unifiedSolution dep lookahead c u knobs).states w lookahead m
          have hstep : (unifiedSolution dep lookahead c u knobs).states w lookahead (m + 1)
              = cs.step (unifiedSolution dep lookahead c u knobs) w lookahead := rfl
          have hviews_ne : ∀ (_h' : H) (ev : HostEvent H R ℝ),
              (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
                (paramsOfDeployment dep lookahead c u knobs) (dep.host r)
                (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) m)
                ev).1.lastPlayed r
              = (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) m).lastPlayed r
              ∨ ∃ outs rep, ev.obs = .asked r outs rep := by
            intro _ ⟨now, obs⟩
            unfold unifiedStepHost; dsimp only
            set s := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) m
            set stInit : UnifiedState H R ℝ := if s.ticking then s else { s with epochStart := now }
            have hlp0 : stInit.lastPlayed r = s.lastPlayed r := by
              dsimp only [stInit]; split_ifs <;> rfl
            cases obs with
            | handed _ _ => left; unfold unifiedStepHanded; dsimp only; exact hlp0
            | timer =>
                left; unfold unifiedStepTimer; dsimp only
                by_cases hs : dep.host r = (UnifiedConfig.ofDeployment dep).sender
                · rw [ite_eq_left hs]; exact hlp0
                · rw [ite_eq_right hs]; exact hlp0
            | received _ msg _ _ =>
                left
                unfold unifiedStepReceived; dsimp only
                cases msg with
                | ping _ => dsimp only; split_ifs <;> exact hlp0
                | edgeReport _ _ => dsimp only; split_ifs <;> exact hlp0
                | pong _ _ _ =>
                    dsimp only [unifiedReceivePong]
                    by_cases hs : dep.host r = (UnifiedConfig.ofDeployment dep).sender
                    · rw [ite_eq_left hs]
                      cases unifiedPeerEdge
                        (paramsOfDeployment dep lookahead c u knobs).knobs.slopeGridHalf
                        (paramsOfDeployment dep lookahead c u knobs).knobs.knotEnds
                        (paramsOfDeployment dep lookahead c u knobs).knobs.slopePenFrac
                        (paramsOfDeployment dep lookahead c u knobs).base now _ <;> exact hlp0
                    · rw [ite_eq_right hs]; dsimp only; split_ifs <;> exact hlp0
                | sync _ =>
                    dsimp only; by_cases hs : dep.host r = (UnifiedConfig.ofDeployment dep).sender
                    · rw [ite_eq_left hs]; exact hlp0
                    · rw [ite_eq_right hs]; unfold unifiedApplySync; dsimp only
                      split_ifs <;> exact hlp0
                | audio _ _ _ _ _ _ =>
                    dsimp only; split_ifs
                    · exact hlp0
                    · unfold unifiedReceiveAudio unifiedApplySync; dsimp only
                      split_ifs <;> exact hlp0
                | feedback _ _ _ =>
                    dsimp only; split_ifs
                    · unfold unifiedReceiveFeedback; dsimp only; exact hlp0
                    · exact hlp0
            | asked r' outs rep =>
                by_cases hrr : r' = r
                · right; subst r'; exact ⟨outs, rep, rfl⟩
                · left; unfold unifiedStepAsked; dsimp only
                  have hne' : r ≠ r' := Ne.symm hrr
                  rw [Function.update_of_ne hne']; exact hlp0
          change (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
            (m + 1)).lastPlayed r = none
          have hst_step : (unifiedSolution dep lookahead c u knobs).states w lookahead (m + 1)
              = cs.step (unifiedSolution dep lookahead c u knobs) w lookahead := rfl
          unfold CodedState.step at hst_step
          cases he' : earliest (cs.toState.key w) cs.toState.due with
          | none =>
              rw [he'] at hst_step
              unfold unifiedHostStateAt; rw [hst_step]; exact hih
          | some ev =>
              rw [he'] at hst_step
              cases ev with
              | handed bh =>
                  dsimp only at hst_step
                  have hf := handle_fields_sync (unifiedSolution dep lookahead c u knobs) w
                    lookahead cs w.sender (w.source.handed bh)
                    (.handed (List.map (fun n => (n, w.target n)) (w.source.brings bh))
                      (w.source.reported bh))
                  by_cases hh : dep.host r = w.sender
                  · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r), hh,
                      Function.update_self, List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hh]
                    rcases hviews_ne (dep.host r)
                        (toHostEvent ⟨(w.clock (dep.host r)).read (w.source.handed bh),
                          .handed (List.map (fun n => (n, w.target n)) (w.source.brings bh))
                            (w.source.reported bh)⟩)
                      with hkeep | ⟨_, _, hc⟩
                    · exact hkeep.trans hih
                    · cases hc
                  · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r),
                      Function.update_of_ne hh]; exact hih
              | asked r' ba =>
                  dsimp only at hst_step
                  have hrr : r' ≠ r := by
                    intro hEq; subst r'
                    have hba : ba = cs.askedNext r := by
                      have hmem := (earliest_spec _ _ _ he').1
                      rcases cs.toState.mem_due hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
                        cases h
                      rfl
                    exact hne_a (hba ▸ he')
                  have hf := handle_fields_sync (unifiedSolution dep lookahead c u knobs) w
                    lookahead cs (w.host r') ((w.speaker r').asked ba)
                    (.asked r' ((w.speaker r').block ba) ((w.speaker r').reported ba))
                  by_cases hh : dep.host r = w.host r'
                  · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r), hh,
                      Function.update_self, List.map_append, List.map_singleton]
                    unfold runUnifiedHostStep
                    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hh]
                    rcases hviews_ne (dep.host r)
                        (toHostEvent ⟨(w.clock (dep.host r)).read ((w.speaker r').asked ba),
                          .asked r' ((w.speaker r').block ba) ((w.speaker r').reported ba)⟩)
                      with hkeep | ⟨_, _, hc⟩
                    · exact hkeep.trans hih
                    · cases hc; exact absurd rfl hrr
                  · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r),
                      Function.update_of_ne hh]; exact hih
              | arrival q =>
                  dsimp only at hst_step
                  cases hq : cs.inFlight[q]? with
                  | none =>
                      rw [hq] at hst_step; unfold unifiedHostStateAt; rw [hst_step]; exact hih
                  | some m =>
                      rw [hq] at hst_step; dsimp only at hst_step
                      have hf := handle_fields_sync (unifiedSolution dep lookahead c u knobs) w
                        lookahead { cs with inFlight := cs.inFlight.eraseIdx q } m.destination
                        m.arrival (.received m.origin m.contents (cs.brought m)
                          ((w.clock m.destination).read m.reached))
                      by_cases hh : dep.host r = m.destination
                      · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r), hh,
                          Function.update_self, List.map_append, List.map_singleton]
                        unfold runUnifiedHostStep
                        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hh]
                        rcases hviews_ne (dep.host r)
                            (toHostEvent ⟨(w.clock (dep.host r)).read m.arrival,
                              .received m.origin m.contents (cs.brought m)
                                ((w.clock (dep.host r)).read m.reached)⟩)
                          with hkeep | ⟨_, _, hc⟩
                        · exact hkeep.trans hih
                        · cases hc
                      · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r),
                          Function.update_of_ne hh]; exact hih
              | timer q =>
                  dsimp only at hst_step
                  cases hq : cs.timers[q]? with
                  | none =>
                      rw [hq] at hst_step; unfold unifiedHostStateAt; rw [hst_step]; exact hih
                  | some tm =>
                      rw [hq] at hst_step; dsimp only at hst_step
                      have hf := handle_fields_sync (unifiedSolution dep lookahead c u knobs) w
                        lookahead { cs with timers := cs.timers.eraseIdx q } tm.host tm.time .timer
                      by_cases hh : dep.host r = tm.host
                      · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r), hh,
                          Function.update_self, List.map_append, List.map_singleton]
                        unfold runUnifiedHostStep
                        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hh]
                        rcases hviews_ne (dep.host r)
                            (toHostEvent ⟨(w.clock (dep.host r)).read tm.time, .timer⟩)
                          with hkeep | ⟨_, _, hc⟩
                        · exact hkeep.trans hih
                        · cases hc
                      · unfold unifiedHostStateAt; rw [hst_step, congrFun hf.2.1 (dep.host r),
                          Function.update_of_ne hh]; exact hih
    exact hinv _ le_rfl
  · intro b hb
    have hpos : 0 < b * B_r := Nat.mul_pos hb hBr
    have hsub1 : b * B_r - 1 + 1 = b * B_r := Nat.sub_add_cancel hpos
    have hreq := unifiedAskedStep_sample_req dep lookahead c u hk p r
    have hpre := unifiedStepAskedPre_succ dep lookahead c u knobs w lookahead
      (hreq (b * B_r - 1)).1 (hreq (b * B_r - 1)).2.1 (hreq (b * B_r - 1)).2.2
      (hsub1 ▸ (hreq (b * B_r)).1) (hreq (b * B_r)).2.1 (hreq (b * B_r)).2.2
    have hBb : B (b * B_r) = b := Nat.mul_div_cancel b hBr
    have hpre_eq : (unifiedStepAskedPre dep lookahead c u knobs w lookahead r
        (n (b * B_r)) (B (b * B_r)) (b * B_r)).1 = (st b).lastPlayed r := by
      unfold unifiedStepAskedPre; dsimp only [n, st]; rw [hBb]
      have hf : (w.speaker r).first b = b * B_r := rfl
      rw [hf]; unfold playBlockPreState; rw [Nat.sub_self]; rfl
    rw [hsub1] at hpre
    rw [← hpre_eq]; exact congrArg Prod.fst hpre

/-- **Clamped block-target discharge (`unifiedBridge_clamp_bounds`):**
given raw-target accuracy `|rawTgt k - X k| ≤ E_est` and nonnegativity `0 ≤ X k - E_est` across
block `b` (plus `D_r ≤ clampDur` and `2 * E_est + B_r * δ_X ≤ clampDur * rate`), discharges all
four `Est` hypotheses (`hEst_none`, `hEst_upper`, `hEst_unclamp`, `hEst_mid`) of
`gapRun_clamped_mute_count_sample_exit_le` for EVERY sample `k` in block `b`! -/
theorem unifiedBridge_clamp_bounds (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (r : Fin R) {E_aff E_est : ℝ} (hE0 : 0 ≤ E_est) {b : ℕ}
    (hcap_Bs : (dep.devBlockSize (some (dep.device r)) : ℝ) ≤ knobs.clampDur * dep.rate)
    (hcap_E : 2 * E_est + (dep.devBlockSize (some (dep.device r)) : ℝ) * unifiedBridgeDeltaX
      ≤ knobs.clampDur * dep.rate)
    (hraw_ok :
      let w := unifiedWorld dep p; let cfg := UnifiedConfig.ofDeployment dep
      let up := paramsOfDeployment dep lookahead c u knobs; let P := up.base
      let nb := unifiedAskedStep dep lookahead c u hk p r b
      let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb
      let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
      let B_r := dep.devBlockSize (some (dep.device r))
      let outD := cfg.outBlockDur r; let first := ((w.speaker r).block b).head?.getD 0
      let safeReported := devSafeReport up.knobs.cbJitterTol
        (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now
        ((w.speaker r).reported b)
      let safeRep := safeReported
        - ((first : ℝ) - ((st.outCount r * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
      let ring := pushBounded (2 * P.devWin) (st.outCount r, now, safeRep) (st.outRing r)
      let outStride := devSlowStride Nat.floor up.knobs.slowStrideDur outD
      let nextSpkEst := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors P.devWin
        outStride (gateTol physRateBound P.devWin outD) outD ring (st.outSlowRing r)).1.or
          (st.lastSpkEst r)
      let rawTgt : ℕ → ℝ := fun j =>
        match st.capRef with
        | none => 0
        | some (ref', refRead', tgtLat') =>
            let outRead := match nextSpkEst with
              | some e => e.readAt cfg.rate outD j
              | none => (j : ℝ) / cfg.rate
            let lvl := max 0 (min (unifiedBaseTarget P tgtLat' + st.excess r) P.maxLat)
            (ref' : ℝ) + (outRead - unifiedOffsetFromSender cfg (dep.host r) st outRead
              - refRead' - lvl) * cfg.rate
      ∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
        0 ≤ unifiedBridgeX dep lookahead c u hk p r E_aff k - E_est
          ∧ |rawTgt k - unifiedBridgeX dep lookahead c u hk p r E_aff k| ≤ E_est)
    (hE_aff0 : 0 ≤ E_aff) :
    let w := unifiedWorld dep p; let B_r := dep.devBlockSize (some (dep.device r))
    let B := unifiedSampleBlock dep r
    let n := fun j => unifiedAskedStep dep lookahead c u hk p r (B j)
    let A := fun j => unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n j) (B j) j
    let tgt := fun j => unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n j) (B j) j
    let X := unifiedBridgeX dep lookahead c u hk p r E_aff
    let cap := knobs.clampDur * dep.rate
    ∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
      0 ≤ X k + E_est
      ∧ ((A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
      ∧ (∀ k' x', (A (k - 1)).1 = some (k', x') → tgt k ≤ max (x' + 1 + u) (X k + E_est))
      ∧ ((b = 0 ∨ (A (b * B_r - 1)).1 ≠ some (b * B_r - 1, (A (b * B_r - 1)).2.1)) →
          X k - E_est ≤ tgt k)
      ∧ (0 < b → (A (b * B_r - 1)).1 = some (b * B_r - 1, (A (b * B_r - 1)).2.1) →
          min ((A (b * B_r - 1)).2.1 + 1 + ((k - b * B_r : ℕ) : ℝ) + cap) (X k - E_est)
            ≤ tgt k) := by
  intro w B_r B n A tgt X cap k hk1 hk2
  have hBr : 0 < B_r := dep.devBlockSize_pos (some (dep.device r))
  have hBk : B k = b := by
    unfold B unifiedSampleBlock; dsimp only [B_r] at hk1 hk2
    have h1 : b ≤ k / dep.devBlockSize (some (dep.device r)) :=
      (Nat.le_div_iff_mul_le hBr).mpr hk1
    have h2 : k / dep.devBlockSize (some (dep.device r)) < b + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk2)
    omega
  have hfirst_eq : ((w.speaker r).block b).head?.getD 0 = b * B_r := by
    unfold PlaybackDevice.block
    have hf1 : (w.speaker r).first b = b * B_r := rfl
    have hf2 : (w.speaker r).first (b + 1) = (b + 1) * B_r := rfl
    rw [hf1, hf2, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    cases hB : B_r with
    | zero => omega
    | succ B' => simp [List.range']
  have hX_span : |X k - X (b * B_r) - ((k - b * B_r : ℕ) : ℝ)|
      ≤ ((k - b * B_r : ℕ) : ℝ) * unifiedBridgeDeltaX := by
    have haux : ∀ d, b * B_r + d < (b + 1) * B_r →
        |X (b * B_r + d) - X (b * B_r) - (d : ℝ)| ≤ (d : ℝ) * unifiedBridgeDeltaX := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hd
          have hih := ih (by omega)
          have hB1 : B (b * B_r + d) = b := by
            unfold B unifiedSampleBlock; dsimp only [B_r] at hBr hd ⊢
            have h1 : b ≤ (b * dep.devBlockSize (some (dep.device r)) + d)
                / dep.devBlockSize (some (dep.device r)) :=
              (Nat.le_div_iff_mul_le hBr).mpr (Nat.le_add_right _ _)
            have hd' : b * dep.devBlockSize (some (dep.device r)) + d
                < dep.devBlockSize (some (dep.device r)) * (b + 1) := by
              rw [Nat.mul_comm (dep.devBlockSize (some (dep.device r)))]; exact Nat.lt_of_succ_lt hd
            have h2 : (b * dep.devBlockSize (some (dep.device r)) + d)
                / dep.devBlockSize (some (dep.device r)) < b + 1 :=
              Nat.div_lt_of_lt_mul hd'
            omega
          have hB2 : B (b * B_r + d + 1) = b := by
            unfold B unifiedSampleBlock; dsimp only [B_r] at hBr hd ⊢
            have h1 : b ≤ (b * dep.devBlockSize (some (dep.device r)) + d + 1)
                / dep.devBlockSize (some (dep.device r)) :=
              (Nat.le_div_iff_mul_le hBr).mpr (by omega)
            have hd' : b * dep.devBlockSize (some (dep.device r)) + d + 1
                < dep.devBlockSize (some (dep.device r)) * (b + 1) := by
              rw [Nat.mul_comm (dep.devBlockSize (some (dep.device r)))]; omega
            have h2 : (b * dep.devBlockSize (some (dep.device r)) + d + 1)
                / dep.devBlockSize (some (dep.device r)) < b + 1 :=
              Nat.div_lt_of_lt_mul hd'
            omega
          have hst := unifiedBridgeX_intra_block_step dep lookahead c u hk p r hE_aff0 b
            (b * B_r + d)
          have hst' : |X (b * B_r + d + 1) - X (b * B_r + d) - 1| ≤ unifiedBridgeDeltaX := by
            dsimp only [X, unifiedBridgeX]; rw [show unifiedSampleBlock dep r (b * B_r + d + 1) = b
              from hB2, show unifiedSampleBlock dep r (b * B_r + d) = b from hB1]; exact hst
          have hsum_eq : X (b * B_r + (d + 1)) - X (b * B_r) - ((d + 1 : ℕ) : ℝ)
              = (X (b * B_r + d) - X (b * B_r) - (d : ℝ))
                + (X (b * B_r + d + 1) - X (b * B_r + d) - 1) := by
            push_cast; rw [Nat.add_assoc]; ring
          rw [hsum_eq]
          calc _ ≤ |X (b * B_r + d) - X (b * B_r) - (d : ℝ)|
                + |X (b * B_r + d + 1) - X (b * B_r + d) - 1| := abs_add_le _ _
            _ ≤ (d : ℝ) * unifiedBridgeDeltaX + unifiedBridgeDeltaX := add_le_add hih hst'
            _ = ((d + 1 : ℕ) : ℝ) * unifiedBridgeDeltaX := by push_cast; ring
    have hkd : b * B_r + (k - b * B_r) = k := Nat.add_sub_cancel' hk1
    have h := haux (k - b * B_r) (by omega)
    rwa [hkd] at h
  let cfg := UnifiedConfig.ofDeployment dep
  let up := paramsOfDeployment dep lookahead c u knobs
  let P := up.base
  let nb := unifiedAskedStep dep lookahead c u hk p r b
  let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb
  let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
  let outD := cfg.outBlockDur r
  let first := ((w.speaker r).block b).head?.getD 0
  let safeReported := devSafeReport up.knobs.cbJitterTol
    (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now
    ((w.speaker r).reported b)
  let safeRep := safeReported
    - ((first : ℝ) - ((st.outCount r * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
  let ring := pushBounded (2 * P.devWin) (st.outCount r, now, safeRep) (st.outRing r)
  let outStride := devSlowStride Nat.floor up.knobs.slowStrideDur outD
  let nextSpkEst := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors P.devWin
    outStride (gateTol physRateBound P.devWin outD) outD ring (st.outSlowRing r)).1.or
      (st.lastSpkEst r)
  let rawTgt : ℕ → ℝ := fun j =>
    match st.capRef with
    | none => 0
    | some (ref', refRead', tgtLat') =>
        let outRead := match nextSpkEst with
          | some e => e.readAt cfg.rate outD j
          | none => (j : ℝ) / cfg.rate
        let lvl := max 0 (min (unifiedBaseTarget P tgtLat' + st.excess r) P.maxLat)
        (ref' : ℝ) + (outRead - unifiedOffsetFromSender cfg (dep.host r) st outRead
          - refRead' - lvl) * cfg.rate
  have hraw_f : 0 ≤ X (b * B_r) - E_est ∧ |rawTgt (b * B_r) - X (b * B_r)| ≤ E_est :=
    hraw_ok (b * B_r) le_rfl (show b * B_r < (b + 1) * B_r by rw [Nat.add_mul, one_mul]; omega)
  have hraw_k : 0 ≤ X k - E_est ∧ |rawTgt k - X k| ≤ E_est := hraw_ok k hk1 hk2
  have hraw_f_nn : 0 ≤ rawTgt (b * B_r) := by linarith [(abs_le.mp hraw_f.2).1, hraw_f.1]
  have hraw_k_nn : 0 ≤ rawTgt k := by linarith [(abs_le.mp hraw_k.2).1, hraw_k.1]
  have hcb := unifiedClampBlockTarget_bounds
    (rate := dep.rate) (u := u) (maxLat := P.maxLat) (ageSlack := knobs.ageSlack)
    (clampDur := knobs.clampDur) (E_est := E_est) (δ_X := unifiedBridgeDeltaX) (B_s := B_r)
    (first := b * B_r) (k := k) (capRef := st.capRef) (last := st.lastPlayed r)
    (rawTgt := rawTgt) hu0 unifiedBridgeDeltaX_bounds.1 hk1 (by
      have hlt' : k < b * B_r + B_r := by rwa [Nat.add_mul, one_mul] at hk2
      omega)
    hcap_Bs hcap_E ⟨hraw_f_nn, hraw_f.2⟩ ⟨hraw_k_nn, hraw_k.2⟩ hX_span
  have htgt_eq : tgt k = unifiedClampBlockTarget dep.rate u P.maxLat knobs.ageSlack knobs.clampDur
      st.capRef (st.lastPlayed r) (b * B_r) rawTgt k := by
    have hdef : tgt k = unifiedClampBlockTarget dep.rate u P.maxLat knobs.ageSlack knobs.clampDur
        st.capRef (st.lastPlayed r) first rawTgt k := by
      dsimp only [tgt, n]; rw [hBk]
      unfold unifiedStepAskedTargetAt unifiedAskedTarget unifiedAskedTargetK
      have hwh : w.host r = dep.host r := rfl
      have hrate' : (UnifiedConfig.ofDeployment dep).rate = dep.rate := rfl
      have hu' : (paramsOfDeployment dep lookahead c u knobs).base.speedBound = u := rfl
      have hk1' : (paramsOfDeployment dep lookahead c u knobs).knobs = knobs := rfl
      dsimp only [cfg, up, P, nb, st, now, outD, first, safeReported, safeRep, ring, outStride,
        nextSpkEst]
      simp only [hwh, hu', hk1', hrate']
      refine congrArg (fun f => unifiedClampBlockTarget dep.rate u
        (paramsOfDeployment dep lookahead c u knobs).base.maxLat knobs.ageSlack
        knobs.clampDur
        (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
          (unifiedAskedStep dep lookahead c u hk p r b)).capRef
        ((unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
          (unifiedAskedStep dep lookahead c u hk p r b)).lastPlayed r)
        (((w.speaker r).block b).head?.getD 0) f k) ?_
      funext j
      cases hcr : (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
          (unifiedAskedStep dep lookahead c u hk p r b)).capRef with
      | none => dsimp only [rawTgt]; rw [hcr]
      | some p0 =>
          rcases p0 with ⟨ref', refRead', tgtLat'⟩
          dsimp only [rawTgt]; rw [hcr]
          cases hne : (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors
              (paramsOfDeployment dep lookahead c u knobs).base.devWin
              (devSlowStride Nat.floor knobs.slowStrideDur
                ((UnifiedConfig.ofDeployment dep).outBlockDur r))
              (gateTol physRateBound (paramsOfDeployment dep lookahead c u knobs).base.devWin
                ((UnifiedConfig.ofDeployment dep).outBlockDur r))
              ((UnifiedConfig.ofDeployment dep).outBlockDur r)
              (pushBounded (2 * (paramsOfDeployment dep lookahead c u knobs).base.devWin)
                ((unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
                    (unifiedAskedStep dep lookahead c u hk p r b)).outCount r,
                  (w.clock (dep.host r)).read ((w.speaker r).asked b),
                  devSafeReport knobs.cbJitterTol
                    (devBiasTol knobs.biasTolFloor
                      ((UnifiedConfig.ofDeployment dep).outBlockDur r)
                      ((UnifiedConfig.ofDeployment dep).speakerLead r))
                    ((UnifiedConfig.ofDeployment dep).speakerLead r)
                    ((w.clock (dep.host r)).read ((w.speaker r).asked b))
                    ((w.speaker r).reported b)
                    - ((((w.speaker r).block b).head?.getD 0 : ℝ)
                      - (((unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
                            (unifiedAskedStep dep lookahead c u hk p r b)).outCount r
                          * (UnifiedConfig.ofDeployment dep).outBlock r : ℕ) : ℝ))
                      / dep.rate)
                ((unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
                    (unifiedAskedStep dep lookahead c u hk p r b)).outRing r))
              ((unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
                  (unifiedAskedStep dep lookahead c u hk p r b)).outSlowRing r)).1.or
              ((unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
                  (unifiedAskedStep dep lookahead c u hk p r b)).lastSpkEst r) <;>
            simp only [hne, cfg, up, P, nb, st, now, outD, first, safeReported, safeRep, ring,
              outStride, nextSpkEst, hrate', hk1']
    rw [hdef]; exact congrArg (fun f => unifiedClampBlockTarget dep.rate u P.maxLat knobs.ageSlack
      knobs.clampDur st.capRef (st.lastPlayed r) f rawTgt k) hfirst_eq
  have hlp := unifiedBridge_lastPlayed_eq dep lookahead c u hk p r
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u knobs w lookahead r
    (unifiedAskedStep_sample_req dep lookahead c u hk p r)
  have hu_base : (paramsOfDeployment dep lookahead c u knobs).base.speedBound = u := rfl
  refine ⟨by linarith [hraw_k.1], ?_, ?_, ?_, ?_⟩
  · intro hnone
    have hlast_none : st.lastPlayed r = none := by
      by_cases hb0 : b = 0
      · dsimp only [st, nb]; rw [hb0]; exact hlp.1
      · change (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
          (unifiedAskedStep dep lookahead c u hk p r b)).lastPlayed r = none
        rw [hlp.2 b (Nat.pos_of_ne_zero hb0)]
        exact (gapRun_some_mono (hu_base ▸ hu0) (hu_base ▸ hu1) hrun
          (show b * B_r - 1 ≤ k - 1 by omega)).1 hnone
    rw [htgt_eq, hcb.1 hlast_none]; exact ⟨hraw_k_nn, hraw_k.2⟩
  · intro k' x' hsome
    rw [htgt_eq]
    cases hlast : st.lastPlayed r with
    | none =>
        rw [← hlast, hcb.1 hlast]
        exact le_trans (by linarith [(abs_le.mp hraw_k.2).2]) (le_max_right _ _)
    | some pLast =>
        rcases pLast with ⟨kLast, xLast⟩
        have hbpos : 0 < b := by
          by_contra h0; have hb0 : b = 0 := by omega
          have h0' : st.lastPlayed r = none := by dsimp only [st, nb]; rw [hb0]; exact hlp.1
          rw [h0'] at hlast; cases hlast
        have hAprev : (A (b * B_r - 1)).1 = some (kLast, xLast) := by
          rw [← hlp.2 b hbpos]; exact hlast
        have hxle := (gapRun_some_mono (hu_base ▸ hu0) (hu_base ▸ hu1) hrun
          (show b * B_r - 1 ≤ k - 1 by omega)).2 kLast xLast k' x' hAprev hsome
        rw [← hlast]; exact hcb.2.1 kLast xLast x' hlast hxle
  · intro hor
    rw [htgt_eq]
    rcases hor with rfl | hmut
    · have h0' : st.lastPlayed r = none := hlp.1
      rw [hcb.1 h0']; linarith [(abs_le.mp hraw_k.2).1]
    · by_cases hb0 : b = 0
      · have h0' : st.lastPlayed r = none := by dsimp only [st, nb]; rw [hb0]; exact hlp.1
        rw [hcb.1 h0']; linarith [(abs_le.mp hraw_k.2).1]
      · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        cases hlast : st.lastPlayed r with
        | none => rw [← hlast, hcb.1 hlast]; linarith [(abs_le.mp hraw_k.2).1]
        | some pLast =>
            rcases pLast with ⟨kLast, xLast⟩
            have hAprev : (A (b * B_r - 1)).1 = some (kLast, xLast) := by
              rw [← hlp.2 b hbpos]; exact hlast
            have hne_idx : b * B_r ≠ kLast + 1 := by
              intro heq
              have hkL : kLast = b * B_r - 1 := by omega
              subst hkL
              have hval := (gapRun_played_idx_le_and_val hrun (b * B_r - 1) (b * B_r - 1)
                xLast hAprev).2 rfl
              exact hmut (by rw [hAprev, hval])
            rw [← hlast]; exact hcb.2.2.1 kLast xLast hlast hne_idx
  · intro hbpos hprev
    rw [htgt_eq]
    have hlast : st.lastPlayed r = some (b * B_r - 1, (A (b * B_r - 1)).2.1) := by
      change (unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
        (unifiedAskedStep dep lookahead c u hk p r b)).lastPlayed r = _
      rw [hlp.2 b hbpos]; exact hprev
    exact hcb.2.2.2 (b * B_r - 1) (A (b * B_r - 1)).2.1 hlast
      (Nat.sub_add_cancel (Nat.mul_pos hbpos hBr)).symm

end BridgeTargetAndClamp

/-! ## Section 4: Asymmetric `TubeOk` & factor-of-2 deterministic no-eviction -/

section BridgeAsymTube

variable [Fintype H] [DecidableEq H]

omit [Fintype H] in
/-- **Asymmetric `TubeOk` sufficiency (`unifiedAskedGuard_true_of_asym_tube`):**
proves `∀ x, X - R_lo ≤ x ∧ x ≤ X + R_hi → unifiedAskedGuard ... st now x = true` from
`st.ready`, fresh `capRef`, age bounds, and `InHeld` across `(X - R_lo - lookahead,
X + R_hi + lookahead)`. -/
theorem unifiedAskedGuard_true_of_asym_tube (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (h : H) (st : UnifiedState H R ℝ) {now X R_lo R_hi : ℝ}
    {ref : ℕ} {refRead tgtLat : ℝ}
    (hready : st.ready = true)
    (hcapRef : st.capRef = some (ref, refRead, tgtLat))
    (hfresh : now - st.capRefRx
      ≤ ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack) * physRateBound)
    (hnn : 0 ≤ X - R_lo)
    (hage_lo : (ref : ℝ)
      ≤ (X - R_lo) + ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)
          * dep.rate)
    (hage_hi : X + R_hi ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ))
    (hheld : ∀ j : ℕ, X - R_lo - (lookahead : ℕ) < (j : ℝ) →
      (j : ℝ) < X + R_hi + (lookahead : ℕ) → InHeld st.held j) :
    ∀ x : ℝ, X - R_lo ≤ x ∧ x ≤ X + R_hi →
      unifiedAskedGuard dep lookahead c u knobs h st now x = true := by
  intro x ⟨hx_lo, hx_hi⟩
  have hcp : candPlayable Nat.floor (paramsOfDeployment dep lookahead c u knobs).base.lookahead
      st.held x = true := by
    refine (candPlayable_eq_true_iff lookahead st.held x).mpr ⟨le_trans hnn hx_lo, fun j hj => ?_⟩
    exact hheld j (by linarith [(abs_lt.mp hj).1]) (by linarith [(abs_lt.mp hj).2])
  have hage : unifiedAgeBounded (UnifiedConfig.ofDeployment dep).rate
      (UnifiedConfig.ofDeployment dep).capBlock
      (paramsOfDeployment dep lookahead c u knobs).base.lookahead
      (paramsOfDeployment dep lookahead c u knobs).base.maxLat
      (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack st.capRef x = true := by
    unfold unifiedAgeBounded
    rw [hcapRef, show (UnifiedConfig.ofDeployment dep).capBlock = dep.devBlockSize none from
      Nat.max_eq_right (dep.devBlockSize_pos none)]
    change decide ((ref : ℝ) ≤ x + ((paramsOfDeployment dep lookahead c u knobs).base.maxLat
      + knobs.ageSlack) * dep.rate
      ∧ x ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ)) = true
    exact decide_eq_true ⟨by linarith, by linarith⟩
  have hfr' : decide (now - st.capRefRx
      ≤ ((paramsOfDeployment dep lookahead c u knobs).base.maxLat
        + (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack) * physRateBound) = true :=
    decide_eq_true hfresh
  unfold unifiedAskedGuard
  simp only [hready, Bool.or_true, hcp, hage, hfr', Bool.and_true]

/-- **Deterministic factor-of-2 no-eviction (`unifiedBridge_handedNext_bound`):**
at step `nBlk b`, for any capture block `b_c` intersecting `(X k - R_lo - lookahead, ∞)`,
`(σ.states w lookahead (nBlk b)).handedNext ≤ b_c + 2 * up.base.cacheCap` holds deterministically
whenever `asked b ≤ outAt k + Δ_ask` and `P.maxLat + E_aff + exp κ * Δ_ask + (R_lo + lookahead)
/ dep.rate + 2 * D_c ≤ 2 * P.cacheCap * D_c`! -/
theorem unifiedBridge_handedNext_bound (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) {E_aff R_lo Δ_ask : ℝ} (hE : 0 ≤ E_aff) (hΔ : 0 ≤ Δ_ask) {k b_c : ℕ}
    (hask : ((unifiedWorld dep p).speaker r).asked (unifiedSampleBlock dep r k)
      ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k + Δ_ask)
    (hbc_lo : unifiedBridgeX dep lookahead c u hk p r E_aff k - R_lo - (lookahead : ℕ)
      < (((b_c + 1) * dep.devBlockSize none : ℕ) : ℝ))
    (hmargin :
      let P := (paramsOfDeployment dep lookahead c u knobs).base
      let D_c := (dep.devBlockSize none : ℝ) / dep.rate
      P.maxLat + E_aff + Real.exp maxClockLogRate * Δ_ask
        + (R_lo + (lookahead : ℕ)) / dep.rate + 2 * D_c
        ≤ (2 * P.cacheCap : ℝ) * D_c) :
    ((unifiedSolution dep lookahead c u knobs).states (unifiedWorld dep p) lookahead
        (unifiedAskedStep dep lookahead c u hk p r (unifiedSampleBlock dep r k))).handedNext
      ≤ b_c + 2 * (paramsOfDeployment dep lookahead c u knobs).base.cacheCap := by
  set w := unifiedWorld dep p; set θ := extractHyper p.1; set ω := extractDyn p.2
  set hreg := extractRegular p.1 p.2; set P := (paramsOfDeployment dep lookahead c u knobs).base
  set B_c := dep.devBlockSize none; set D_c := (B_c : ℝ) / dep.rate
  set nb := unifiedAskedStep dep lookahead c u hk p r (unifiedSampleBlock dep r k)
  set hn := ((unifiedSolution dep lookahead c u knobs).states w lookahead nb).handedNext
  have hBc_pos : 0 < B_c := dep.devBlockSize_pos none
  by_cases hhn0 : hn = 0
  · omega
  · have hlt_hn : hn - 1 < hn := by omega
    have hhand_le := codedState_handedNext_le_eventTime
      (unifiedSolution dep lookahead c u knobs) w lookahead nb (hn - 1) hlt_hn
    rw [unifiedAskedStep_eventTime dep lookahead c u hk p r
      (unifiedSampleBlock dep r k)] at hhand_le
    have hcap_le : PathSample.captureAt θ ω dep ((hn - 1) * B_c)
        ≤ PathSample.outAt θ ω dep r k + Δ_ask := by
      have h1 : PathSample.captureAt θ ω dep ((hn - 1) * B_c)
          ≤ PathSample.captureAt θ ω dep ((hn - 1 + 1) * B_c - 1) :=
        (PathSample.captureAt_strictMono θ ω hreg dep).monotone
          (show (hn - 1) * B_c ≤ (hn - 1 + 1) * B_c - 1 by
            have hmul : (hn - 1 + 1) * B_c = (hn - 1) * B_c + B_c := by rw [Nat.add_mul, one_mul]
            omega)
      have h2 : PathSample.captureAt θ ω dep ((hn - 1 + 1) * B_c - 1) ≤ w.source.handed (hn - 1) :=
        w.source.handed_after (hn - 1)
      exact h1.trans (h2.trans (hhand_le.trans hask))
    have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
    have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
    have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
      clockAdvance_surjective hcd
        (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
        (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
    have hdev_hn : PathSample.devReading θ ω dep none
          (PathSample.captureAt θ ω dep ((hn - 1) * B_c))
        = (((hn - 1) * B_c : ℕ) : ℝ) / dep.rate := by
      unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
      rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
    have hdev_mono : PathSample.devReading θ ω dep none
          (PathSample.captureAt θ ω dep ((hn - 1) * B_c))
        ≤ PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k + Δ_ask) := by
      unfold PathSample.devReading
      have := (clockAdvance_sub_bounds hcd hbd hcap_le).1
      nlinarith [Real.exp_pos (-maxClockLogRate)]
    have hdev_step : PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k + Δ_ask)
        - PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
        ≤ Real.exp maxClockLogRate * Δ_ask := by
      unfold PathSample.devReading
      have := (clockAdvance_sub_bounds hcd hbd (show PathSample.outAt θ ω dep r k
        ≤ PathSample.outAt θ ω dep r k + Δ_ask by linarith)).2
      linarith
    have hX_ge : dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
        - P.maxLat - E_aff) ≤ unifiedBridgeX dep lookahead c u hk p r E_aff k := by
      unfold unifiedBridgeX
      have hl := (unifiedBridgeLvlX_bounds dep lookahead c u hk p r (unifiedSampleBlock dep r k)).2
      have ha := (abs_le.mp (unifiedBridgeAffX_abs_le dep lookahead c u hk p r hE
        (unifiedSampleBlock dep r k) (PathSample.outAt θ ω dep r k))).2
      nlinarith [dep.rate_pos]
    have hbc_div : PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
        - P.maxLat - E_aff - (R_lo + (lookahead : ℕ)) / dep.rate
        < ((b_c + 1 : ℕ) : ℝ) * D_c := by
      have hdiv := (div_lt_div_iff_of_pos_right dep.rate_pos).mpr (lt_of_le_of_lt
        (show dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
          - P.maxLat - E_aff) - R_lo - (lookahead : ℕ)
            ≤ unifiedBridgeX dep lookahead c u hk p r E_aff k - R_lo - (lookahead : ℕ) by
          linarith) hbc_lo)
      have hlhs : (dep.rate * (PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
            - P.maxLat - E_aff) - R_lo - (lookahead : ℕ)) / dep.rate
          = PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
            - P.maxLat - E_aff - (R_lo + (lookahead : ℕ)) / dep.rate := by
        field_simp [dep.rate_pos.ne']; ring
      have hrhs : (((b_c + 1) * B_c : ℕ) : ℝ) / dep.rate = ((b_c + 1 : ℕ) : ℝ) * D_c := by
        push_cast; dsimp only [D_c]; ring
      rw [hlhs, hrhs] at hdiv; exact hdiv
    have hhn_div : ((hn - 1 : ℕ) : ℝ) * D_c
        ≤ PathSample.devReading θ ω dep none (PathSample.outAt θ ω dep r k)
          + Real.exp maxClockLogRate * Δ_ask := by
      have hcast : (((hn - 1) * B_c : ℕ) : ℝ) / dep.rate = ((hn - 1 : ℕ) : ℝ) * D_c := by
        push_cast; dsimp only [D_c]; ring
      rw [← hcast, ← hdev_hn]; linarith
    have hDc_pos : 0 < D_c := div_pos (Nat.cast_pos.mpr hBc_pos) dep.rate_pos
    have hlt_r : ((hn : ℕ) : ℝ) * D_c < ((b_c + 2 * P.cacheCap + 1 : ℕ) : ℝ) * D_c := by
      have h1 : ((hn : ℕ) : ℝ) = ((hn - 1 : ℕ) : ℝ) + 1 := by
        have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hhn0); exact_mod_cast this.symm
      have h2 : ((b_c + 2 * P.cacheCap + 1 : ℕ) : ℝ) = ((b_c + 1 : ℕ) : ℝ) + (2 * P.cacheCap : ℝ) :=
        by push_cast; ring
      rw [h1, h2]; nlinarith
    have hlt_nat : hn < b_c + 2 * P.cacheCap + 1 := by
      have := lt_of_mul_lt_mul_right hlt_r hDc_pos.le
      exact_mod_cast this
    omega

end BridgeAsymTube

/-! ## Section 5: Master deterministic multi-host closed-loop mute-count theorem -/

section MasterDeterministicMuteTheorem

variable [Fintype H] [DecidableEq H]

open Classical in
/-- **Master deterministic multi-host closed-loop mute-count theorem
(`unifiedSolution_multihost_clamped_mute_count_le`):**
for ANY finite deployment `Deployment H R`, ANY speaker `r : Fin R` (local OR remote!), and ANY
symbolic tolerance parameters `(E_aff, E_est, R_lo, R_hi, Δ_ask, α, β)`, wires `unifiedSolution`
directly into `gapRun_clamped_mute_count_sample_exit_le` with `hEst_none`, `hEst_upper`,
`hEst_unclamp`, `hEst_mid`, `hBadHi`, `hFirstLo`, `Njump`, `sumJumpDown`, and `sumJumpUp` ALL
discharged deterministically! -/
theorem unifiedSolution_multihost_clamped_mute_count_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (r : Fin R) {u E_aff E_est R_lo R_hi Δ_ask α β : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hE_aff0 : 0 ≤ E_aff) (hE0 : 0 ≤ E_est) (hΔ_ask0 : 0 ≤ Δ_ask)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ1 : α + β < 1)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (hR_hi : E_est + 1 + u ≤ R_hi)
    (hR_lo : E_est + 2 * (1 + u) + unifiedBridgeDeltaX < R_lo)
    (hR_ge : 1 + unifiedBridgeDeltaX ≤ α * (R_lo - E_est - 1 - u))
    (hcap_Bs : (dep.devBlockSize (some (dep.device r)) : ℝ) ≤ knobs.clampDur * dep.rate)
    (hcap_E : 2 * E_est + (dep.devBlockSize (some (dep.device r)) : ℝ) * unifiedBridgeDeltaX
      ≤ knobs.clampDur * dep.rate)
    (hcap_pos : 0 < knobs.clampDur * dep.rate - 2 * E_est
      - (dep.devBlockSize (some (dep.device r)) : ℝ) * (1 + u + unifiedBridgeDeltaX))
    (hcap_ge : (dep.devBlockSize (some (dep.device r)) : ℝ) * (1 + unifiedBridgeDeltaX)
      ≤ β * (knobs.clampDur * dep.rate - 2 * E_est
        - (dep.devBlockSize (some (dep.device r)) : ℝ) * (1 + u + unifiedBridgeDeltaX)))
    (p : UnifiedSpace H R) (EstBlk TubeBlk : ℕ → Prop)
    (hEst_raw : ∀ b, EstBlk b →
      let w := unifiedWorld dep p; let cfg := UnifiedConfig.ofDeployment dep
      let up := paramsOfDeployment dep lookahead c u knobs; let P := up.base
      let nb := unifiedAskedStep dep lookahead c u hk p r b
      let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb
      let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
      let B_r := dep.devBlockSize (some (dep.device r))
      let outD := cfg.outBlockDur r; let first := ((w.speaker r).block b).head?.getD 0
      let safeReported := devSafeReport up.knobs.cbJitterTol
        (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now
        ((w.speaker r).reported b)
      let safeRep := safeReported
        - ((first : ℝ) - ((st.outCount r * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
      let ring := pushBounded (2 * P.devWin) (st.outCount r, now, safeRep) (st.outRing r)
      let outStride := devSlowStride Nat.floor up.knobs.slowStrideDur outD
      let nextSpkEst := (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors P.devWin
        outStride (gateTol physRateBound P.devWin outD) outD ring (st.outSlowRing r)).1.or
          (st.lastSpkEst r)
      let rawTgt : ℕ → ℝ := fun j =>
        match st.capRef with
        | none => 0
        | some (ref', refRead', tgtLat') =>
            let outRead := match nextSpkEst with
              | some e => e.readAt cfg.rate outD j
              | none => (j : ℝ) / cfg.rate
            let lvl := max 0 (min (unifiedBaseTarget P tgtLat' + st.excess r) P.maxLat)
            (ref' : ℝ) + (outRead - unifiedOffsetFromSender cfg (dep.host r) st outRead
              - refRead' - lvl) * cfg.rate
      ∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
        (w.speaker r).asked b ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k + Δ_ask
          ∧ 0 ≤ unifiedBridgeX dep lookahead c u hk p r E_aff k - E_est
          ∧ |rawTgt k - unifiedBridgeX dep lookahead c u hk p r E_aff k| ≤ E_est)
    (hTube : ∀ b, TubeBlk b →
      let w := unifiedWorld dep p; let B_r := dep.devBlockSize (some (dep.device r))
      let nb := unifiedAskedStep dep lookahead c u hk p r b
      let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) nb
      let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
      let X := unifiedBridgeX dep lookahead c u hk p r E_aff
      ∀ k, b * B_r ≤ k → k < (b + 1) * B_r →
        ∀ x, X k - R_lo ≤ x ∧ x ≤ X k + R_hi →
          unifiedAskedGuard dep lookahead c u knobs (dep.host r) st now x = true)
    (K : ℕ) :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    let B_r := dep.devBlockSize (some (dep.device r))
    let B_top := (K + B_r) / B_r + 1
    let δ_X := unifiedBridgeDeltaX
    let st := fun b => unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r)
      (unifiedAskedStep dep lookahead c u hk p r b)
    let N_ep := (st B_top).epochId
    let N_tgt := ((Finset.range B_top).filter fun b =>
      PathSample.targetRegime (extractHyper p.1)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * B_r))
        ≠ PathSample.targetRegime (extractHyper p.1)
          (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r ((b + 1) * B_r))).card
    let Nxrun := ((Finset.range K).filter fun k =>
      ¬ ((w.speaker r).asked (unifiedSampleBlock dep r k) < (w.speaker r).out k)).card
    let NbadBlk := ((Finset.range (K / B_r + 1)).filter fun b => ¬ (EstBlk b ∧ TubeBlk b)).card
    let NbadEstBlk := ((Finset.range (K / B_r + 1)).filter fun b => ¬ EstBlk b).card
    let NbadEstExit := ((Finset.range (K / B_r + 1)).filter fun b =>
      0 < b ∧ ¬ EstBlk (b - 1) ∧ EstBlk b).card
    let M_bad_hi := max 0 (dep.rate * (Real.exp maxClockLogRate * Δ_ask + P.maxLat + E_aff)
      + 2 + u - R_hi)
    let M_first_lo := dep.rate * (Real.exp maxClockLogRate
      * unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r) + E_aff)
    let sumJumpBd := dep.rate * ((P.maxLat / 2) * (((N_ep + N_tgt : ℕ) : ℝ) + 1)
      + (2 * E_aff) * ((N_ep + 1 : ℕ) : ℝ))
    let D0 := M_bad_hi
    let L0 := max 0 (unifiedBridgeX dep lookahead c u hk p r E_aff 0) + M_first_lo
    (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
      ≤ (Nxrun : ℝ)
        + (1 / (1 - (α + β)))
          * ((((B_r + 1 : ℕ) : ℝ) * (NbadBlk : ℝ))
            + (((4 * B_r + 2 : ℕ) : ℝ)) * ((2 * N_ep + 1 + N_tgt : ℕ) : ℝ)
            + (B_r : ℝ) * (NbadEstBlk : ℝ) + (B_r : ℝ) + 2 + α + β
            + (D0 + (u + δ_X) * (K : ℝ) + sumJumpBd
                + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ)) / (1 - δ_X)
            + (α + β) * (L0 + (u + δ_X) * (K : ℝ) + sumJumpBd + M_first_lo)) := by
  intro w σ P B_r B_top δ_X st N_ep N_tgt Nxrun NbadBlk NbadEstBlk NbadEstExit
    M_bad_hi M_first_lo sumJumpBd D0 L0
  have hBr : 0 < B_r := dep.devBlockSize_pos (some (dep.device r))
  set B := unifiedSampleBlock dep r
  set n := fun k => unifiedAskedStep dep lookahead c u hk p r (B k)
  set A := fun k => unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n k) (B k) k
  set X := unifiedBridgeX dep lookahead c u hk p r E_aff
  have hreq := unifiedAskedStep_sample_req dep lookahead c u hk p r
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u knobs w lookahead r hreq
  have hMlo_nn : 0 ≤ M_first_lo := by
    dsimp only [M_first_lo]
    have hL_nn : 0 ≤ unifiedHostHardLatencyCap dep lookahead c u knobs (dep.host r) := by
      unfold unifiedHostHardLatencyCap unifiedHostCapRefLagCap
      by_cases hhs : dep.host r = dep.sender
      · rw [ite_eq_left hhs]
        have h1 : 0 ≤ (paramsOfDeployment dep lookahead c u knobs).base.maxLat := hk.maxLat_nonneg
        have h2 : 0 ≤ knobs.ageSlack := hk.ageSlack_nonneg
        have h3 : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
        have h4 : 0 ≤ depMaxLeadBlock dep :=
          le_trans (mul_nonneg (Real.exp_pos _).le (add_nonneg (dep.speakerLead_pos r).le
            (div_nonneg (Nat.cast_nonneg (dep.devBlockSize (some (dep.device r))))
              dep.rate_pos.le)))
            (speaker_lead_block_le_depMaxLeadBlock dep r)
        have h5 : 0 ≤ (UnifiedConfig.ofDeployment dep).capBufDur := by
          unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
          exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
        have h6 : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
          div_nonneg (Real.exp_pos _).le dep.rate_pos.le
        have h7 : 0 ≤ Real.exp maxClockLogRate *
            (((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)
              * physRateBound
            + ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)) :=
          mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (by linarith) h3) (by linarith))
        have h8 : 0 ≤ Real.exp maxClockLogRate * (UnifiedConfig.ofDeployment dep).capBufDur :=
          mul_nonneg (Real.exp_pos _).le h5
        linarith
      · rw [ite_eq_right hhs]
        exact (unifiedHardLatencyCap_pos dep lookahead c u hk).le
    exact mul_nonneg dep.rate_pos.le (add_nonneg (mul_nonneg (Real.exp_pos _).le hL_nn) hE_aff0)
  -- Partition `plays = none` into `Nxrun` + `GapRun` muted samples.
  have hsub : (Finset.range K).filter (fun k => σ.plays w lookahead r k = none)
      ⊆ ((Finset.range K).filter fun k => ¬ ((w.speaker r).asked (B k) < (w.speaker r).out k))
        ∪ ((Finset.range K).filter fun k => (A k).1 ≠ some (k, (A k).2.1)) := by
    intro k hk_f
    obtain ⟨hkr, hnone⟩ := Finset.mem_filter.mp hk_f
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases htime : (w.speaker r).asked (B k) < (w.speaker r).out k
    · right; refine ⟨hkr, fun hnm => ?_⟩
      have hiff := (unifiedStepAskedPost_fst_eq_iff dep lookahead c hu0 knobs w lookahead
        hreq (k := k) (x := (A k).2.1)).1 hnm
      rw [unifiedSolution_plays_eq_of_asked dep lookahead c u knobs w
        (hreq k).1 (hreq k).2.1 (hreq k).2.2, ite_eq_left ⟨htime, hiff.1⟩] at hnone
      cases hnone
    · exact Or.inl ⟨hkr, htime⟩
  have hcard_r : (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
      ≤ (Nxrun : ℝ) + (((Finset.range K).filter fun k => (A k).1 ≠ some (k, (A k).2.1)).card : ℝ)
      := by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Helper: `k ∈ [b * B_r, (b + 1) * B_r)` for `b = k / B_r`.
  have hk_bounds : ∀ k, (k / B_r) * B_r ≤ k ∧ k < (k / B_r + 1) * B_r := fun k => by
    refine ⟨Nat.div_mul_le_self k B_r, ?_⟩
    have h1 := Nat.div_add_mod k B_r; have h2 := Nat.mod_lt k hBr
    rw [Nat.add_mul, one_mul, Nat.mul_comm (k / B_r)]; omega
  -- Discharge the clamp hypotheses for every `k` with `EstBlk (k / B_r)`.
  have hcb_k : ∀ k, EstBlk (k / B_r) →
      0 ≤ X k + E_est
      ∧ ((A (k - 1)).1 = none →
          0 ≤ unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n k) (B k) k
          ∧ |unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n k) (B k) k - X k|
              ≤ E_est)
      ∧ (∀ k' x', (A (k - 1)).1 = some (k', x') →
          unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n k) (B k) k
            ≤ max (x' + 1 + u) (X k + E_est))
      ∧ ((k / B_r = 0 ∨ (A ((k / B_r) * B_r - 1)).1
            ≠ some ((k / B_r) * B_r - 1, (A ((k / B_r) * B_r - 1)).2.1)) →
          X k - E_est
            ≤ unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n k) (B k) k)
      ∧ (0 < k / B_r →
          (A ((k / B_r) * B_r - 1)).1 = some ((k / B_r) * B_r - 1, (A ((k / B_r) * B_r - 1)).2.1) →
          min ((A ((k / B_r) * B_r - 1)).2.1 + 1 + ((k - (k / B_r) * B_r : ℕ) : ℝ)
              + knobs.clampDur * dep.rate) (X k - E_est)
            ≤ unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n k) (B k) k) :=
    fun k hest =>
      unifiedBridge_clamp_bounds dep lookahead c hu0 hu1 hk p r hE0 hcap_Bs hcap_E
        (fun j hj1 hj2 => ⟨(hEst_raw (k / B_r) hest j hj1 hj2).2.1,
          (hEst_raw (k / B_r) hest j hj1 hj2).2.2⟩) hE_aff0 k (hk_bounds k).1 (hk_bounds k).2
  -- Apply `gapRun_clamped_mute_count_sample_exit_le`.
  have hgr := gapRun_clamped_mute_count_sample_exit_le
    (h := P.gainE) (g := P.gain) (u := u) (E_est := E_est) (R_lo := R_lo) (R_hi := R_hi)
    (δ_X := δ_X) (M_bad_hi := M_bad_hi) (M_first_lo := M_first_lo)
    (cap := knobs.clampDur * dep.rate) (α := α) (β := β) (B_s := B_r)
    hBr hu0 hE0 unifiedBridgeDeltaX_bounds.1 unifiedBridgeDeltaX_bounds.2 (le_max_left _ _) hMlo_nn
    hα0 hβ0 hαβ1 hR_hi hR_lo hR_ge hcap_pos hcap_ge hrun EstBlk TubeBlk
    (fun k hest => (hcb_k k hest).1)
    (fun k hest hnone => (hcb_k k hest).2.1 hnone)
    (fun k hest k' x' hs => (hcb_k k hest).2.2.1 k' x' hs)
    (fun k hest _ hor => (hcb_k k hest).2.2.2.1 hor)
    (fun k hest _ hpos hp => (hcb_k k hest).2.2.2.2 hpos hp)
    (fun k htb x hx => hTube (k / B_r) htb k (hk_bounds k).1 (hk_bounds k).2 x hx)
    (fun k hest => unifiedBridge_hBadHi dep lookahead c hu0 hk p r hE_aff0 hΔ_ask0 k
      (hEst_raw (k / B_r) hest k (hk_bounds k).1 (hk_bounds k).2).1)
    (fun k x _ hm1 => unifiedBridge_hFirstLo dep lookahead c hu0 hk p r hE_aff0 hm1) K
  -- Substitute `unifiedBridgeX_jump_decomp` and `D0` / `L0` upper bounds!
  have hjmp := unifiedBridgeX_jump_decomp dep lookahead c u hk p r hE_aff0 K
  have hD0_le : (if EstBlk 0 then max 0 ((match (A 0).1 with | none => X 0 | some (_, x) => x)
      + (1 + u) - (X 0 + R_hi)) else 0) ≤ D0 := by
    split_ifs with he0
    · exact max_le (le_max_left _ _)
        (unifiedBridge_hBadHi dep lookahead c hu0 hk p r hE_aff0 hΔ_ask0 0
          (by
            have h0 := (hEst_raw 0 he0 0 (by simp) (by simpa [one_mul] using hBr)).1
            have hz : unifiedSampleBlock dep r 0 = 0 := Nat.zero_div _
            rwa [hz]))
    · exact le_max_left _ _
  have hL0_le : max 0 (X 0 - match (A 0).1 with | none => X 0 | some (_, x) => x) ≤ L0 := by
    cases hA0 : (A 0).1 with
    | none =>
        rw [sub_self, max_self]; dsimp only [L0]; linarith [le_max_left (0 : ℝ) (X 0)]
    | some px =>
        rcases px with ⟨k0, x0⟩
        have hk0 : k0 = 0 := by
          rcases hrun.zero with ⟨r0, hz⟩
          have hz' : A 0 = gapStep _ _ _ _ _ 0 (none, r0) := hz
          rw [hz'] at hA0; unfold gapStep at hA0
          split_ifs at hA0
          · simp only [Option.some.injEq, Prod.mk.injEq] at hA0; exact hA0.1.symm
        subst hk0
        have hfl0 := unifiedBridge_hFirstLo dep lookahead c hu0 hk p r hE_aff0 hA0
        dsimp only [L0]; refine max_le (by linarith [le_max_left (0 : ℝ) (X 0)]) ?_
        linarith [le_max_left (0 : ℝ) (X 0)]
  have h1mαβ : 0 < 1 - (α + β) := by linarith
  have h1mδ : 0 < 1 - δ_X := by linarith [unifiedBridgeDeltaX_bounds.2]
  have hNjump_r : (((Finset.range (K + B_r)).filter fun k => δ_X < |X (k + 1) - X k - 1|).card : ℝ)
      ≤ ((2 * N_ep + 1 + N_tgt : ℕ) : ℝ) := by exact_mod_cast hjmp.1
  have hcomb : (((Finset.range K).filter fun k => (A k).1 ≠ some (k, (A k).2.1)).card : ℝ)
      ≤ (1 / (1 - (α + β)))
        * ((((B_r + 1 : ℕ) : ℝ) * (NbadBlk : ℝ))
          + (((4 * B_r + 2 : ℕ) : ℝ)) * ((2 * N_ep + 1 + N_tgt : ℕ) : ℝ)
          + (B_r : ℝ) * (NbadEstBlk : ℝ) + (B_r : ℝ) + 2 + α + β
          + (D0 + (u + δ_X) * (K : ℝ) + sumJumpBd
              + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ)) / (1 - δ_X)
          + (α + β) * (L0 + (u + δ_X) * (K : ℝ) + sumJumpBd + M_first_lo)) := by
    dsimp only at hgr
    refine hgr.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one h1mαβ.le))
    have h1 : (((4 * B_r + 2 : ℕ) : ℝ)) * (((Finset.range (K + B_r)).filter fun k =>
          δ_X < |X (k + 1) - X k - 1|).card : ℝ)
        ≤ (((4 * B_r + 2 : ℕ) : ℝ)) * ((2 * N_ep + 1 + N_tgt : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hNjump_r (Nat.cast_nonneg _)
    have h2 : ((if EstBlk 0 then max 0 ((match (A 0).1 with | none => X 0 | some (_, x) => x)
            + (1 + u) - (X 0 + R_hi)) else 0) + (u + δ_X) * (K : ℝ)
            + (∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k)))
            + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ)) / (1 - δ_X)
        ≤ (D0 + (u + δ_X) * (K : ℝ) + sumJumpBd
            + (M_bad_hi + (1 - δ_X)) * (NbadEstExit : ℝ)) / (1 - δ_X) := by
      refine div_le_div_of_nonneg_right ?_ h1mδ.le
      have hj1 := hjmp.2.1; dsimp only [sumJumpBd, X, δ_X] at hj1 ⊢; linarith
    have h3 : (α + β) * (max 0 (X 0 - match (A 0).1 with | none => X 0 | some (_, x) => x)
            + (u + δ_X) * (K : ℝ)
            + (∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))) + M_first_lo)
        ≤ (α + β) * (L0 + (u + δ_X) * (K : ℝ) + sumJumpBd + M_first_lo) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hj2 := hjmp.2.2; dsimp only [sumJumpBd, X, δ_X] at hj2 ⊢; linarith
    dsimp only [NbadBlk, NbadEstBlk, NbadEstExit, A, B, n] at h1 h2 h3 ⊢
    cases hA0 : (unifiedStepAskedPost dep lookahead c u knobs w lookahead r
        (unifiedAskedStep dep lookahead c u hk p r (unifiedSampleBlock dep r 0))
        (unifiedSampleBlock dep r 0) 0).1 <;>
      (rw [hA0] at h2 h3; dsimp only at h2 h3 ⊢; linarith only [h1, h2, h3])
  linarith

end MasterDeterministicMuteTheorem

end Unisono.Solutions.Adaptive.Unified
