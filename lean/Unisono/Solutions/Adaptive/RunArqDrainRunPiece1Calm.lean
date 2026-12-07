/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece1Pre

/-!
# Piece-1 Pre-`0` Pacing Extraction, Disjoint Block Selectors & `GoodPiece1Calm`

Completes the deterministic pre-`0` step and calm-event setup for Piece 1:

* **Section 1 — Pre-`0` Pacing Extraction & Unified `qLoss_one_step_all`:**
  - `cleanPre_emits_paced_or_revPos`: extracts a paced feedback arrival `m_k` at every clean
    pre-`0` tick with `0 < (QAlive(k+1) ∩ QAlive(k)).card`, or else `EvRevPos` in `Ico (k - 3) k`.
  - `qLoss_one_step_all`: unified real-Lindley 1-step bound at every tick `k ∈ [-K_start, 0)`.
* **Section 2 — Pairwise-Disjoint `clockSplitParts`-Determined Block Selectors:**
  - `slotBlockOpt`, `slotBlock`: unique block `< b` in `(k, q)`, pairwise disjoint for all draws.
  - `postTrigOpt`, `postTrigKt`: strictly increasing post-`0` (plus `k = -2, -1`) trigger selector.
* **Section 3 — `hpjWindowTail`, `GoodPiece1Calm` & Incremental Complement Bound:**
  - `measure_backlogM_interval_gt_clockSplit_le`: `twoPhasePoisTail` staircase bound on intervals.
  - `GoodPiece1Calm`, `goodPiece1CalmExtraProb`, `measure_not_goodPiece1Calm_le`: strictly
    incremental bound beyond `GoodPiece0Jit` with zero double-counting.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Pre-`0` Pacing Extraction & Unified `qLoss_one_step_all` -/

section PrePacingAndStep

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem slack_adj_fb_sep_p1 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (htick : 0 < p.tick) {la : ℕ+} {b : ℕ} {k : ℤ}
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (hhp0 : ∀ t, pl.gridTime b k d - t34 m p ≤ t → t ≤ pl.gridTime b k d + pl.D_rev →
      backlogM (d.hostPaused m.sender) t = 0)
    (nrdiff : ¬ EvRevDiff pl la b (k - 1) d)
    (hfb_p : fbSent pl la b (k - 1) d)
    (hrev_k : RevEpFree f j d (pl.gridTime b k d))
    (hrev_p : RevEpFree f j d (pl.gridTime b (k - 1) d))
    (hobs_p_le : d.observed f j m.sender (pl.gridTime b (k - 1) d) (fbNum pl la b (k - 1) d)
      ≤ pl.gridTime b (k - 1) d + pl.D_rev)
    (hobs_p_in_hi : d.observed f j m.sender (pl.gridTime b (k - 1) d) (fbNum pl la b (k - 1) d)
      ≤ pl.gridTime b k d + pl.D_rev) :
    t34 m p < d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
      - d.observed f j m.sender (pl.gridTime b (k - 1) d) (fbNum pl la b (k - 1) d) := by
  set uk := pl.gridTime b k d
  set up := pl.gridTime b (k - 1) d
  set qk := fbNum pl la b k d
  set qp := fbNum pl la b (k - 1) d
  have hstep_lo : pl.tickLo ≤ uk - up := by
    have h1 := (pl.gridTime_diff_bounds htick hd b (k₁ := k - 1) (k₂ := k) (by omega)).1
    have hsub : ((k - (k - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul] at h1; exact h1
  have hobs_k_ge : uk + d.txJitter j uk + d.split j m.sender * f.roundTrip j m.sender
      + d.jitter j m.sender uk ≤ d.observed f j m.sender uk qk := by
    have hlv : d.leaves j uk = uk := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hrev_k.1,
        add_zero]
    have hrel : d.released j m.sender uk = uk := by
      unfold Draw.released
      rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender), hrev_k.2.1, add_zero]
    have hsb : GenerativeWorld.backlog (d.mediumStorm j) (d.leaves j uk) = 0 := by
      rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j),
        hrev_k.2.2.1]
    have hch : GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk) = 0 := by
      unfold Draw.channelTime
      rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
        hrev_k.2.2.2.2]
    have harr_eq : d.arrivesAtRx f j m.sender uk qk
        = uk + d.txJitter j uk + d.split j m.sender * f.roundTrip j m.sender
          + d.jitter j m.sender uk + d.pktJitter j m.sender qk := by
      dsimp only [Draw.arrivesAtRx]; rw [hsb, hch, hrel, hlv]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
    have hpkt := hd.pktJitter_nonneg j m.sender qk
    have hrx : 0 ≤ d.rxJitter m.sender (d.arrivesAtRx f j m.sender uk qk) := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    have hhp := backlog_nonneg (d.hostPaused m.sender) (d.reaches f j m.sender uk qk)
    have h1 : d.arrivesAtRx f j m.sender uk qk ≤ d.reaches f j m.sender uk qk := by
      unfold Draw.reaches; linarith
    have h2 : d.reaches f j m.sender uk qk ≤ d.observed f j m.sender uk qk := by
      unfold Draw.observed; linarith
    linarith
  have hlv_p : d.leaves j up = up := by
    unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hrev_p.1,
      add_zero]
  have hrel_p : d.released j m.sender up = up := by
    unfold Draw.released
    rw [hlv_p, backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
      (hsh.linkPaused_right j m.sender), hrev_p.2.1, add_zero]
  have hsb_p : GenerativeWorld.backlog (d.mediumStorm j) (d.leaves j up) = 0 := by
    rw [hlv_p, backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j),
      hrev_p.2.2.1]
  have hch_p : GenerativeWorld.backlog d.channelStorm (d.channelTime f j up) = 0 := by
    unfold Draw.channelTime
    rw [hlv_p, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
      hrev_p.2.2.2.2]
  set arr_p := d.arrivesAtRx f j m.sender up qp
  set rch_p := d.reaches f j m.sender up qp
  have harr_p_eq : arr_p = up + d.txJitter j up + d.split j m.sender * f.roundTrip j m.sender
      + d.jitter j m.sender up + d.pktJitter j m.sender qp := by
    dsimp only [arr_p, Draw.arrivesAtRx]; rw [hsb_p, hch_p, hrel_p, hlv_p]
    simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
  have harr_p_ge : up ≤ arr_p := by
    have htx : 0 ≤ d.txJitter j up := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hown : 0 ≤ d.jitter j m.sender up := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hpkt := hd.pktJitter_nonneg j m.sender qp
    have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    linarith
  have harr_p_le : arr_p ≤ up + pl.D_rev := by
    have hrx : 0 ≤ d.rxJitter m.sender arr_p := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    have hhp := backlog_nonneg (d.hostPaused m.sender) rch_p
    have h1 : arr_p ≤ rch_p := by dsimp only [rch_p, Draw.reaches]; linarith
    have h2 : rch_p ≤ d.observed f j m.sender up qp := by unfold Draw.observed; linarith
    linarith
  have hdiff_lt : (d.txJitter j up - d.txJitter j uk) + (d.jitter j m.sender up
      - d.jitter j m.sender uk) + d.rxJitter m.sender arr_p + d.pktJitter j m.sender qp
      < pl.tickLo - t34 m p := by
    by_contra hge; push Not at hge
    exact nrdiff ⟨hfb_p, arr_p, harr_p_ge, harr_p_le, by
      have hk1 : k - 1 + 1 = k := by ring
      simpa only [hk1] using hge⟩
  by_cases hrch_lo : uk - t34 m p ≤ rch_p
  · have hrch_le_hi : rch_p ≤ uk + pl.D_rev := by
      have hhp := backlog_nonneg (d.hostPaused m.sender) rch_p
      have : rch_p ≤ d.observed f j m.sender up qp := by unfold Draw.observed; linarith
      linarith
    have hobs_p_eq : d.observed f j m.sender up qp = arr_p + d.rxJitter m.sender arr_p := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
        hhp0 rch_p hrch_lo hrch_le_hi, add_zero]
      rfl
    linarith
  · push Not at hrch_lo
    by_cases hobs_lt : d.observed f j m.sender up qp ≤ uk - t34 m p
    · have htx : 0 ≤ d.txJitter j uk := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
      have hown : 0 ≤ d.jitter j m.sender uk := by
        unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
      have hsp := mul_pos (hd.split_mem j m.sender).1 (f.roundTrip_pos j m.sender)
      linarith
    · push Not at hobs_lt
      have hobs_eq : d.observed f j m.sender up qp = rch_p + backlogM (d.hostPaused m.sender) rch_p
          := by
        unfold Draw.observed
        rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      have ht34_nn : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos m.clockTolerance).le (by linarith)
      obtain ⟨x, hx1, hx2, hpos⟩ := exists_backlogM_pos_in_Icc_of_add_gt
        (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
        (hd.hostPaused_tame m.sender) (L_cut := uk - t34 m p) (R_cut := uk + pl.D_rev)
        (by linarith [pl.hD_rev]) (by linarith [pl.hD_rev]) (by linarith [pl.hD_rev])
        (by linarith [hobs_eq])
      linarith [hhp0 x hx1 hx2]

private theorem cleanPre_trigger_and_fb [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl)
    (cp : WifiConsParams pl) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+}
    {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    {k : ℤ}
    (hQ_pos : 0 < (QAlive pl w la b d (pl.z0 b d + k + 1)
      ∩ QAlive pl w la b d (pl.z0 b d + k)).card)
    (hclean : IsCleanTickPreSlack sp cp la b k d) :
    let cfg := ToldConfig.ofTold m
    RevEpFree f j d (pl.gridTime b k d)
      ∧ ∃ n_fb l_fb m_z ep stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
        ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l_fb]?
            = some (m.sender, Msg.feedback ep (hostAt cfg p w la n_fb j).missing stats, .raw ∅)
        ∧ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
            = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d
        ∧ CanSend cfg p w la j (pl.sTrig b k d)
        ∧ ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
              (handoverNumber f p la j (pl.sTrig b k d) d)
        ∧ d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
              (handoverNumber f p la j (pl.sTrig b k d) d) < pl.gridTime b k d
        ∧ w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
              (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
            = some ((adaptiveCodedSolution cfg p).eventTime w la m_z)
        ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_z m.sender
              (.received j (.feedback ep (hostAt cfg p w la n_fb j).missing stats, cs) br stp)
        ∧ (adaptiveCodedSolution cfg p).eventTime w la m_z
            = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
        ∧ pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la m_z
        ∧ (adaptiveCodedSolution cfg p).eventTime w la m_z
            ≤ pl.gridTime b k d + d.split j m.sender * f.roundTrip j m.sender + sp.D_rev_jit_pre
        ∧ (adaptiveCodedSolution cfg p).eventTime w la m_z ≤ pl.gridTime b k d + pl.D_rev := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  obtain ⟨hfwd, hrev3, houtR, hhpj, ntdev, ntjit, nrdrop, nrpos, -, nrjit⟩ := hclean
  set uk := pl.gridTime b k d
  have hW_pre_nn : 0 ≤ W_pre_lo sp :=
    le_trans sp.hW_cut_nn (le_trans (le_max_right _ _) (le_max_left _ _))
  have ht34_nn : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])
  have hBst_nn : 0 ≤ cp.B_st := cp.B_st_nonneg
  -- 1. `RevEpFree f j d uk`, `¬ d.lost`, and `uk ≤ obs ≤ uk + split*rtt + D_rev_jit_pre`.
  have hrev_free : RevEpFree f j d uk := by
    have hΔ_le : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h1 : backlogM (d.hostPaused j) uk = 0 :=
      hhpj uk (by linarith [pl.hΔ_pos]) (by linarith [pl.hD_rev, pl.hD_fwd])
    have hr3_le : t34 m p + cp.B_st
        ≤ max (W_pre_lo sp + f.roundTrip m.sender j) (t34 m p + cp.B_st) := le_max_right _ _
    have h3 : backlogM (X_rev3 f j d) uk = 0 :=
      hrev3 uk (by linarith) (by linarith [pl.hD_rev, (f.roundTrip_pos m.sender m.sender).le])
    have hsum := sum_rev3_backlogM_le hsh su.hj uk (htame3.bddAbove (X_rev3_mono hsh) uk)
    have h2 : backlogM (d.linkPaused j m.sender) uk = 0 :=
      le_antisymm (by linarith [backlogM_nonneg (hsh.mediumStorm_right j) uk,
        backlogM_nonneg hsh.channelStorm_right (uk + d.split j m.sender * f.roundTrip j m.sender)])
        (backlogM_nonneg (hsh.linkPaused_right j m.sender) uk)
    have h4 : backlogM (d.mediumStorm j) uk = 0 :=
      le_antisymm (by linarith [backlogM_nonneg (hsh.linkPaused_right j m.sender) uk,
        backlogM_nonneg hsh.channelStorm_right (uk + d.split j m.sender * f.roundTrip j m.sender)])
        (backlogM_nonneg (hsh.mediumStorm_right j) uk)
    have h5 : backlogM d.channelStorm (uk + d.split j m.sender * f.roundTrip j m.sender) = 0 :=
      le_antisymm (by linarith [backlogM_nonneg (hsh.linkPaused_right j m.sender) uk,
        backlogM_nonneg (hsh.mediumStorm_right j) uk])
        (backlogM_nonneg hsh.channelStorm_right _)
    exact ⟨h1, h2, h4, houtR, h5⟩
  have hlv_r : d.leaves j uk = uk := by
    unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hrev_free.1,
      add_zero]
  have hrel_r : d.released j m.sender uk = uk := by
    unfold Draw.released
    rw [hlv_r, backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
      (hsh.linkPaused_right j m.sender), hrev_free.2.1, add_zero]
  have hsb_r : GenerativeWorld.backlog (d.mediumStorm j) (d.leaves j uk) = 0 := by
    rw [hlv_r, backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j),
      hrev_free.2.2.1]
  have hch_r : GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk) = 0 := by
    unfold Draw.channelTime
    rw [hlv_r, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
      hrev_free.2.2.2.2]
  have hout_r : GenerativeWorld.backlog (d.outage j m.sender) uk = 0 := by
    rw [backlog_eq_backlogM (hsh.outage_monotone j m.sender) (hsh.outage_right j m.sender),
      hrev_free.2.2.2.1]
  have hnlost_fb : fbSent pl la b k d →
      ¬ d.lost f j m.sender uk (fbNum pl la b k d) := fun hfb => by
    unfold Draw.lost
    have hnd : d.dropped j m.sender (fbNum pl la b k d) = false :=
      Bool.eq_false_iff.2 fun hd => nrdrop ⟨hfb, hd⟩
    rw [hsb_r, hch_r, hrel_r, hout_r]
    simp only [hnd, lt_self_iff_false, false_and, or_false, Bool.false_eq_true, not_false_eq_true]
  -- 2. Trigger `sTrig b k d` arrives cleanly before `uk`.
  obtain ⟨s_a, hs_aI⟩ := Finset.card_pos.1 hQ_pos
  obtain ⟨hs_a1, hs_a0⟩ := Finset.mem_inter.1 hs_aI
  have hs_a_lt_tr : s_a < pl.sTrig b k d := by
    have := (Finset.mem_filter.1 hs_a0).2.1
    rwa [show pl.z0 b d + k - pl.z0 b d = k by ring] at this
  have hbc_pos : 1 ≤ blockCountAtM f d (uk - pl.D_trig) := by
    unfold WifiArqPlan.sTrig at hs_a_lt_tr; dsimp only [uk]; omega
  obtain ⟨hcap_le, hcap_ge⟩ := blockCountAtM_pred_bounds hd hbc_pos
  change d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1) ≤ uk - pl.D_trig at hcap_le
  change uk - pl.D_trig - d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1)
    ≤ blkHi1 m at hcap_ge
  have hτ_le_trig : pl.τ_can ≤ pl.D_trig := by
    have hnot_r : ¬ (pl.D_trig - pl.τ_can - f.roundTrip m.sender j
        ≤ d.txJitter m.sender uk + d.jitter m.sender j uk
          + d.rxJitter j uk + d.pktJitter m.sender j (handoverNumber f p la j (pl.sTrig b k d) d))
        := fun hge => ntjit (Or.inr ⟨uk, uk, uk, by
          have hnn : 0 ≤ pl.D_trig + blkHi1 m := add_nonneg pl.hD_trig
            (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
          linarith, le_rfl, by
          have hnn : 0 ≤ pl.D_trig + blkHi1 m := add_nonneg pl.hD_trig
            (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
          linarith, le_rfl, by
          have hnn : 0 ≤ pl.D_trig + blkHi1 m := add_nonneg pl.hD_trig
            (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
          linarith, le_rfl, hge⟩)
    have htx : 0 ≤ d.txJitter m.sender uk := by
      unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
    have hown : 0 ≤ d.jitter m.sender j uk := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    have hrx : 0 ≤ d.rxJitter j uk := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
    have hpkt := hd.pktJitter_nonneg m.sender j (handoverNumber f p la j (pl.sTrig b k d) d)
    linarith [f.roundTrip_pos m.sender j]
  have htrig_ok : CanSend cfg p w la j (pl.sTrig b k d)
      ∧ ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
          (handoverNumber f p la j (pl.sTrig b k d) d)
      ∧ d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
          (handoverNumber f p la j (pl.sTrig b k d) d) < uk := by
    by_contra hfail
    have hfail' : ¬ CanSend cfg p w la j (pl.sTrig b k d)
        ∨ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
            (handoverNumber f p la j (pl.sTrig b k d) d)
        ∨ uk ≤ d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
            (handoverNumber f p la j (pl.sTrig b k d) d) := by
      by_cases h1 : CanSend cfg p w la j (pl.sTrig b k d)
      · by_cases h2 : d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
            (handoverNumber f p la j (pl.sTrig b k d) d)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (not_lt.1 fun hlt => hfail ⟨h1, h2, hlt⟩))
      · exact Or.inl h1
    rcases block_fail_cases cp hB su.hex su.hnodup hR su.hmsg_fr su.hfr_fr su.hN_fr
        (t_lo := uk - pl.D_trig - blkHi1 m) (t_dead := uk) (by linarith)
        (by linarith) hfail' with h1 | h2 | h3 | h4
    · exact ntdev h1
    · have hlo_f : uk - W_pre_lo sp ≤ readyAtM f (pl.sTrig b k d) d := by
        have h1 : pl.D_trig + blkHi1 m ≤ W_pre_lo sp :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        unfold blkHi1 at *; linarith [h2.1]
      exact h2.2.2 (hfwd (readyAtM f (pl.sTrig b k d) d) hlo_f (by linarith [h2.2.1, pl.hD_rev]))
    · obtain ⟨t, ht1, ht2, hpos⟩ := h3
      have h0 := hhpj t (by
        have : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        linarith) (by linarith [pl.hD_rev, pl.hD_fwd])
      linarith
    · rcases h4 with hdrop | ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, hjit⟩
      · exact ntjit (Or.inl hdrop)
      · have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
          have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
            (f.roundTrip_pos m.sender j).le
          linarith
        exact ntjit (Or.inr ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, by linarith⟩)
  -- 3. Trigger arrival gives timer `n_fb` at `uk`, `s_a ∈ missing`, and feedback arrival `m_z`.
  obtain ⟨n_s, l_s, first, cr, tgt, info, -, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem htrig_ok.1
  have hdel_s : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
          (handoverNumber f p la j (pl.sTrig b k d) d)) := by
    rw [ht_s, hR.deliver]
    have hnum_eq : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j (pl.sTrig b k d) d := hnum_s.symm
    rw [hnum_eq]; unfold Draw.delivery; simp only [htrig_ok.2.1, ↓reduceIte]
  obtain ⟨msg_s, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_s hdel_s
  have hauth_s : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ)))
      (pl.sTrig b k d % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ)))
          (pl.sTrig b k d % (p.fecK : ℕ)) := by
    have hneeds : (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ))).needs
        (pl.sTrig b k d % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget_s)
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth_s] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  obtain ⟨br_a, stp_a, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest, hmsg_cont] at hat_a
  have hread_lt : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_a)
      < ((pl.z0 b d + k : ℤ) : ℝ) * p.tick := by
    have hlt_t : (adaptiveCodedSolution cfg p).eventTime w la n_a
        < d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) := by
      have : uk = d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) := Draw.timeOfM_eq hd j _
      linarith [htrig_ok.2.2]
    have h1 := (w.clock j).strictMono hlt_t
    conv_rhs at h1 => rw [hR.clock, hd.reading_timeOf]
    exact h1
  obtain ⟨n_fb, hat_fb, hread_fb⟩ :=
    timer_on_grid cfg p su.htick w la (hsurj j) hR.passes hat_a (z := pl.z0 b d + k) hread_lt
  have ht_fb : (adaptiveCodedSolution cfg p).eventTime w la n_fb = uk := by
    refine (w.clock j).strictMono.injective ?_
    rw [hread_fb, hR.clock]; dsimp only [uk]; unfold WifiArqPlan.gridTime
    rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
  have hna_lt_fb : n_a < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith [htrig_ok.2.2]
  have hst_br : pl.sTrig b k d * cfg.capBlock ∈ br_a :=
    hbr_a p.fecK cfg.capBlock (pl.sTrig b k d) hcb_pos (by rw [hmsg_cont])
  obtain ⟨M_fb, hM_fb, hM_ge⟩ :=
    (receiver_not_missing_of_brought cfg p w la su.hj hcb_pos hat_a hst_br n_fb hna_lt_fb).1
  set uk1 := pl.gridTime b (k + 1) d
  have hfb_lt_uk1 : (adaptiveCodedSolution cfg p).eventTime w la n_fb < uk1 := by
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 1) (by omega)).1
    have h1 : ((k + 1 - k : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [h1, one_mul] at hstep
    have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick
    rw [ht_fb]; linarith
  have huk1_eq : d.timeOfM f j (((pl.z0 b d + k + 1 : ℤ) : ℝ) * p.tick) = uk1 := by
    dsimp only [uk1, WifiArqPlan.gridTime]; congr 1; push_cast; ring
  have hsa_miss : s_a ∈ (hostAt cfg p w la n_fb j).missing := by
    obtain ⟨-, -, hnh1, hrx1, -⟩ := Finset.mem_filter.1 hs_a1
    have hM_lt : M_fb < s_a + (p.cacheCap - 1) :=
      hrx1 n_fb (by rw [huk1_eq]; exact hfb_lt_uk1) M_fb hM_fb
    have hnh_fb : ¬ Finset.Ico (s_a * cfg.capBlock) ((s_a + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := fun hsub => by
      refine hnh1 fun x hx => ⟨n_fb, by rw [huk1_eq]; exact hfb_lt_uk1, ?_⟩
      exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j
        (Nat.le_succ n_fb) (hsub hx)
    exact mem_missing_of_not_held cfg p w la n_fb su.hj (Nat.sub_le _ _)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) hM_fb (by omega) hM_lt hnh_fb
  have hroom_fb := always_hasRoom_timerFeedback hsurj su.htick su.hj su.hfb_room hat_fb
  obtain ⟨ep, stats, hmem_fb⟩ := timer_feedback_sent su.hj hsa_miss hroom_fb
  obtain ⟨l_fb, hget_fb⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat_fb hmem_fb)
  dsimp only [codedSendOf] at hget_fb
  obtain ⟨hfat_fb, hnum_fb⟩ := gridFbRule_firstAt hR su.htick su.hj
    ((pl.measurable_z0 b).add_const k) (fun c' d' => by simp [pl.z0_maskDraw]) hget_fb hread_fb
  have hfb_sent : fbSent pl la b k d := ⟨toLex (n_fb, l_fb), hfat_fb⟩
  set arr_r := d.arrivesAtRx f j m.sender uk (fbNum pl la b k d)
  set rch_r := d.reaches f j m.sender uk (fbNum pl la b k d)
  have harr_r_eq : arr_r = uk + d.txJitter j uk + d.split j m.sender * f.roundTrip j m.sender
      + d.jitter j m.sender uk + d.pktJitter j m.sender (fbNum pl la b k d) := by
    dsimp only [arr_r, Draw.arrivesAtRx]; rw [hsb_r, hch_r, hrel_r, hlv_r]
    simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
  have hsp_r_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip j m.sender := by
    have := mul_le_mul_of_nonneg_right (hd.split_mem j m.sender).2.le
      (f.roundTrip_pos j m.sender).le
    linarith
  have hpos_uk : d.txJitter j uk + d.jitter j m.sender uk
      + d.pktJitter j m.sender (fbNum pl la b k d) + d.rxJitter m.sender uk ≤ cp.B_rev_pos :=
    not_lt.1 fun hgt => nrpos ⟨hfb_sent, uk, le_rfl, by linarith [pl.hD_rev], hgt⟩
  have harr_r_ge : uk ≤ arr_r := by
    have htx : 0 ≤ d.txJitter j uk := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hown : 0 ≤ d.jitter j m.sender uk := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hpkt := hd.pktJitter_nonneg j m.sender (fbNum pl la b k d)
    have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    linarith
  have harr_r_le : arr_r ≤ uk + pl.D_rev := by
    have hrx0 : 0 ≤ d.rxJitter m.sender uk := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    linarith [cp.hD_rev_eq]
  have hpos_arr : d.txJitter j uk + d.jitter j m.sender uk
      + d.pktJitter j m.sender (fbNum pl la b k d) + d.rxJitter m.sender arr_r ≤ cp.B_rev_pos :=
    not_lt.1 fun hgt => nrpos ⟨hfb_sent, arr_r, harr_r_ge, harr_r_le, hgt⟩
  have hjit_arr : d.txJitter j uk + d.jitter j m.sender uk
      + d.pktJitter j m.sender (fbNum pl la b k d) + d.rxJitter m.sender arr_r
      ≤ sp.D_rev_jit_pre :=
    not_lt.1 fun hgt => nrjit ⟨hfb_sent, arr_r, harr_r_ge, harr_r_le, hgt⟩
  have hrch_r_ge : uk ≤ rch_r := by
    have hrx : 0 ≤ d.rxJitter m.sender arr_r := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    change uk ≤ arr_r + d.rxJitter m.sender arr_r; linarith
  have hrch_r_le : rch_r ≤ uk + pl.D_rev := by
    change arr_r + d.rxJitter m.sender arr_r ≤ uk + pl.D_rev; linarith [cp.hD_rev_eq]
  have hrch_r_jit : rch_r ≤ uk + d.split j m.sender * f.roundTrip j m.sender + sp.D_rev_jit_pre
      := by
    change arr_r + d.rxJitter m.sender arr_r ≤ _; linarith
  have hhp0_r : backlogM (d.hostPaused m.sender) rch_r = 0 :=
    (hfwd rch_r (by linarith) hrch_r_le).1
  have hobs_r_eq : d.observed f j m.sender uk (fbNum pl la b k d) = rch_r := by
    unfold Draw.observed
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
      hhp0_r, add_zero]
  have hdel_fb : w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
      (((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender)
      = some (d.observed f j m.sender uk (fbNum pl la b k d)) := by
    rw [ht_fb, hR.deliver]
    have hnum_eq : ((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender
        = fbNum pl la b k d := hnum_fb.symm
    rw [hnum_eq]; unfold Draw.delivery; simp only [hnlost_fb hfb_sent, ↓reduceIte]
  obtain ⟨msg_fb, hmsg_fb_in, hmsg_fb_arr, hmsg_fb_orig, hmsg_fb_dest, hmsg_fb_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_fb hdel_fb
  obtain ⟨m_z, q_z, -, he_z, hq_z, ht_z⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_fb_in
  obtain ⟨br_z, stp_z, hat_z, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_z hq_z
  rw [hmsg_fb_dest, hmsg_fb_orig, hmsg_fb_cont] at hat_z
  have hobs_z : (adaptiveCodedSolution cfg p).eventTime w la m_z
      = d.observed f j m.sender uk (fbNum pl la b k d) := by rw [ht_z, hmsg_fb_arr]
  have hdel_fb_mz : w.network.deliver j m.sender
      ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
      (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
      = some ((adaptiveCodedSolution cfg p).eventTime w la m_z) := by
    rw [hobs_z]; exact hdel_fb
  exact ⟨hrev_free, n_fb, l_fb, m_z, ep, stats,
    CodedSend.authorize (((adaptiveCodedSolution cfg p).states w la (n_fb + 1)).held j) (.raw ∅),
    br_z, stp_z, hat_fb, hget_fb, hread_fb, ht_fb, htrig_ok.1, htrig_ok.2.1, htrig_ok.2.2,
    hdel_fb_mz, hat_z, hobs_z, by rw [hobs_z, hobs_r_eq]; exact hrch_r_ge,
    by rw [hobs_z, hobs_r_eq]; exact hrch_r_jit, by rw [hobs_z, hobs_r_eq]; exact hrch_r_le⟩

/-- **Pre-`0` clean-tick paced-feedback extractor (`cleanPre_emits_paced_or_revPos`):**
at any clean pre-`0` tick `k ∈ [-K_start, 0)` with `0 < (QAlive(k+1) ∩ QAlive(k)).card`, either
there is some `k' ∈ Ico (k - 3) k` satisfying `EvRevPos cp la b k' d`, OR there exists a paced
feedback arrival `m_k` at `m.sender` within `[u_k, u_k + split(j→0)*rtt + sp.D_rev_jit_pre]`
carrying the exact missing list of timer `n_fb` at `u_k` (after trigger `pl.sTrig b k d` arrives
`< u_k`). -/
theorem cleanPre_emits_paced_or_revPos [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl)
    (cp : WifiConsParams pl) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+}
    {b K_start K_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (ht34_le_cd : 3 * p.tick / 4 ≤ p.retxCooldown)
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(K_start : ℤ) - (K_prev : ℤ)) d)
      (pl.tCap b d + L) d)
    (hpkt : GoodRevPkt cp la b (-(K_start : ℤ) - (K_prev : ℤ)) (pl.K_L : ℤ) d)
    (hno_anc : NoAncientRev pl la b K_start K_prev d)
    {k : ℤ} (hk_lo : -(K_start : ℤ) ≤ k) (hk_lt0 : k < 0)
    (hQ_pos : 0 < (QAlive pl w la b d (pl.z0 b d + k + 1)
      ∩ QAlive pl w la b d (pl.z0 b d + k)).card)
    (hclean : IsCleanTickPreSlack sp cp la b k d) :
    let cfg := ToldConfig.ofTold m
    (∃ k' ∈ Finset.Ico (k - 3) k, EvRevPos cp la b k' d)
      ∨ ∃ n_fb m_k ep miss stats cs br stp,
          (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d
        ∧ miss = (hostAt cfg p w la n_fb j).missing
        ∧ CanSend cfg p w la j (pl.sTrig b k d)
        ∧ ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
              (handoverNumber f p la j (pl.sTrig b k d) d)
        ∧ d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
              (handoverNumber f p la j (pl.sTrig b k d) d) < pl.gridTime b k d
        ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_k m.sender
              (.received j (.feedback ep miss stats, cs) br stp)
        ∧ pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la m_k
        ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k
              ≤ pl.gridTime b k d + d.split j m.sender * f.roundTrip j m.sender + sp.D_rev_jit_pre
        ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k ≤ pl.gridTime b k d + pl.D_rev
        ∧ arqPaced p (hostAt cfg p w la m_k m.sender) j
              ((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k))
              = true := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  obtain ⟨hrev_free, n_fb, l_fb, m_z, ep, stats, cs, br_z, stp_z, hat_fb, hget_fb, hread_fb, ht_fb,
    hcan_tr, hnlost_tr, harr_tr, hdel_fb_mz, hat_z, hobs_z, hlo_z, hjit_z, hhi_z⟩ :=
    cleanPre_trigger_and_fb sp cp su hB hR htame3 hQ_pos hclean
  obtain ⟨hfwd, hrev3, -, hhpj, -, -, -, -, nrdiff, -⟩ := hclean
  set uk := pl.gridTime b k d
  have hmono_r : ∀ n' ≤ m_z,
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
        ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_z) :=
    fun n' hn' => (w.clock cfg.sender).strictMono.monotone
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn')
  rcases exists_paced_retx_in_window cfg p w la j m_z hmono_r with hpaced_mz |
    ⟨n_b, hnb_lt, ep', miss', stats', cs', br', stp', hat_nb, hwin, -, hpaced_nb⟩
  · exact Or.inr ⟨n_fb, m_z, ep, (hostAt cfg p w la n_fb j).missing, stats, cs, br_z, stp_z,
      ht_fb, rfl, hcan_tr, hnlost_tr, harr_tr, hat_z, hlo_z, hjit_z, hhi_z, hpaced_mz⟩
  · by_cases hsame : miss' = (hostAt cfg p w la n_fb j).missing
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b
            = (adaptiveCodedSolution cfg p).eventTime w la m_z
    · exact Or.inr ⟨n_fb, n_b, ep', miss', stats', cs', br', stp', ht_fb, hsame.1,
        hcan_tr, hnlost_tr, harr_tr, hat_nb, hsame.2 ▸ hlo_z, hsame.2 ▸ hjit_z,
        hsame.2 ▸ hhi_z, hpaced_nb⟩
    · left
      obtain ⟨n_fb', -, l_fb', hat_fb', hget_fb', hmiss_fb', hdel_fb'⟩ :=
        feedback_received_imp_timer_sent cfg p w la su.hj hat_nb
      obtain ⟨z', hz'_read⟩ := timer_reading_grid hsurj su.htick hat_fb'
      let k' : ℤ := z' - pl.z0 b d
      have hz'_eq : pl.z0 b d + k' = z' := by dsimp only [k']; ring
      have ht_fb' : (adaptiveCodedSolution cfg p).eventTime w la n_fb' = pl.gridTime b k' d := by
        refine (w.clock j).strictMono.injective ?_
        rw [hz'_read, hR.clock]; unfold WifiArqPlan.gridTime
        rw [Draw.timeOfM_eq hd, hd.reading_timeOf, hz'_eq]
      have hread_k' : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb')
          = ((pl.z0 b d + k' : ℤ) : ℝ) * p.tick := by rw [hz'_read, hz'_eq]
      obtain ⟨hfat_fb', hnum_fb'⟩ := gridFbRule_firstAt hR su.htick su.hj
        ((pl.measurable_z0 b).add_const k') (fun c' d' => by simp [pl.z0_maskDraw]) hget_fb'
        hread_k'
      change fbNum pl la b k' d = _ at hnum_fb'
      have hfb_sent' : fbSent pl la b k' d := ⟨toLex (n_fb', l_fb'), hfat_fb'⟩
      have hnlost_k' : ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b
              = d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d) := by
        have hdel' : w.network.deliver j m.sender
            ((adaptiveCodedSolution cfg p).eventTime w la n_fb')
            (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb' l_fb')
            = some ((adaptiveCodedSolution cfg p).eventTime w la n_b) := hdel_fb'
        rw [ht_fb', ← hnum_fb', hR.deliver] at hdel'
        unfold Draw.delivery at hdel'
        by_cases hl : d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
        · simp only [hl, ↓reduceIte] at hdel'; cases hdel'
        · simp only [hl, ↓reduceIte] at hdel'; exact ⟨hl, (Option.some.inj hdel').symm⟩
      have hwin_m : (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_z)
            - 3 * p.tick / 4
          < (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b) := hwin
      have hdt_nb : (adaptiveCodedSolution cfg p).eventTime w la m_z
          - (adaptiveCodedSolution cfg p).eventTime w la n_b < t34 m p := by
        have ht := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_lt.le
        have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht).1
        rw [← hR.clock, ← hR.clock] at hclk
        have h1 := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
        have h2 := mul_lt_mul_of_pos_left (show (w.clock m.sender).read
              ((adaptiveCodedSolution cfg p).eventTime w la m_z)
            - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
            < 3 * p.tick / 4 by linarith only [hwin_m]) (Real.exp_pos m.clockTolerance)
        unfold t34; linarith only [h1, h2]
      have hnb_lo : uk - t34 m p < (adaptiveCodedSolution cfg p).eventTime w la n_b := by
        linarith only [hlo_z, hdt_nb]
      have hnb_hi : (adaptiveCodedSolution cfg p).eventTime w la n_b ≤ uk + pl.D_rev :=
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_lt.le).trans hhi_z
      have hk'_ne : k' ≠ k := by
        intro heq
        have hpartner := clean_fb_partner_eq pl su.htick su.hj hR (b := b)
          (z := pl.z0 b d + k) (z' := pl.z0 b d + k) hat_fb hget_fb hread_fb hdel_fb_mz
          hat_fb' hget_fb' (by rw [hz'_read, ← hz'_eq, heq]) hdel_fb' hnb_lt.le hwin_m
          ((Draw.timeOfM_eq hd j _).symm ▸ hlo_z) ((Draw.timeOfM_eq hd j _).symm ▸ hhi_z)
          (by
            rw [← Draw.timeOfM_eq hd j _]
            change uk ≤ (adaptiveCodedSolution cfg p).eventTime w la n_b
            rw [hnlost_k'.2, heq]
            have hobs_ge := observed_ge_split hd j m.sender uk (fbNum pl la b k d)
            have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
            linarith)
          ((Draw.timeOfM_eq hd j _).symm ▸ hnb_hi) (by omega)
        exact hsame ⟨hpartner.2.1 ▸ hmiss_fb', hpartner.2.2.2⟩
      have hk'_lt : k' < k := by
        by_contra hge
        have hgt : k < k' := lt_of_le_of_ne (not_lt.1 hge) hk'_ne.symm
        have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k') hgt.le).1
        have h1 : (1 : ℝ) ≤ ((k' - k : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k' - k)
        have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
        have hobs_ge := observed_ge_split hd j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
        have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
        have hrev := pl.hrev_lt_tick
        unfold WifiArqPlan.tickLo at hstep htk
        nlinarith only [hstep, h1, htk, hobs_ge, hsp, hrev, hnb_hi, hnlost_k'.2]
      have hhp0_k : ∀ t, uk - t34 m p ≤ t → t ≤ uk + pl.D_rev →
          backlogM (d.hostPaused m.sender) t = 0 := fun t ht1 ht2 => by
        have ht34_le : t34 m p ≤ W_pre_lo sp := by
          have h1 : t34 m p ≤ W_cd_pre m p := by
            unfold t34 W_cd_pre
            exact mul_le_mul_of_nonneg_left ht34_le_cd (Real.exp_pos _).le
          exact h1.trans (le_max_right _ _)
        exact (hfwd t (by linarith) ht2).1
      have hbad_k' : ¬ (RevEpFree f j d (pl.gridTime b k' d)
          ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
              ≤ pl.gridTime b k' d + pl.D_rev) := by
        rintro ⟨hrev_p, hobs_p_le⟩
        by_cases hadj : k' = k - 1
        · rw [hadj] at hrev_p hobs_p_le hnlost_k' hfb_sent'
          have hsep_a := slack_adj_fb_sep_p1 su.htick hd hsh hhp0_k nrdiff hfb_sent' hrev_free
            hrev_p hobs_p_le (hnlost_k'.2 ▸ hnb_hi)
          rw [← hobs_z, ← hnlost_k'.2] at hsep_a; linarith only [hsep_a, hdt_nb]
        · have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k') (k₂ := k) (by omega)).1
          have h2 : (2 : ℝ) ≤ ((k - k' : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (2 : ℤ) ≤ k - k')
          have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
          have hrev := pl.hrev_lt_tick
          have h34 := pl.h34_lt_tick
          unfold WifiArqPlan.tickLo at hstep; unfold t34 at hnb_lo
          rw [hnlost_k'.2] at hnb_lo; nlinarith
      have hk'_lo : -(K_start : ℤ) - (K_prev : ℤ) ≤ k' := by
        by_contra hlt; push Not at hlt
        have hanc := hno_anc k' hlt hnlost_k'.1
        have hu_le : pl.gridTime b (-(K_start : ℤ)) d ≤ uk := by
          have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -(K_start : ℤ)) (k₂ := k)
            hk_lo).1
          have hnn : 0 ≤ ((k - -(K_start : ℤ) : ℤ) : ℝ) * pl.tickLo :=
            mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - -(K_start : ℤ)))
              (mul_pos (Real.exp_pos _) su.htick).le
          linarith
        linarith [hnlost_k'.2]
      let kb' : ℕ := (-k).toNat
      let kp' : ℕ := K_prev + (K_start - kb')
      have hkb_eq : -(kb' : ℤ) = k := by dsimp only [kb']; omega
      have hsum_eq : -(kb' : ℤ) - (kp' : ℤ) = -(K_start : ℤ) - (K_prev : ℤ) := by
        dsimp only [kb', kp']; omega
      have hfit := gridTime_post_fit pl su.htick (b := b) hd (k := k) (by omega)
      have hu_end : uk + pl.D_rev ≤ pl.tCap b d + L := by
        linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
      have hz'_sub : z' - pl.z0 b d = k' := rfl
      have huz'_eq : d.timeOf f j ((z' : ℝ) * p.tick) = pl.gridTime b k' d := by
        unfold WifiArqPlan.gridTime; rw [hz'_eq]; exact (Draw.timeOfM_eq hd j _).symm
      rcases rev_kill_cases_w1 cp su.htick su.hj hd hsh htame3
          (k_busy := kb') (K_prev := kp')
          (by rw [hsum_eq]; exact hstorm) (by rw [hsum_eq]; exact hpkt)
          (by omega : -(kb' : ℤ) ≤ k) (by omega : k < (pl.K_L : ℤ)) hu_end
          (z' := z') (by omega) (by omega)
          (by rw [huz'_eq, hz'_sub]; exact hnlost_k'.1)
          (by rw [huz'_eq, hz'_sub]; exact hnlost_k'.2 ▸ hnb_lo)
          (by rw [huz'_eq, hz'_sub]; exact hnlost_k'.2 ▸ hnb_hi)
          (by rw [huz'_eq, hz'_sub]; exact hbad_k') with c1 | c2 | c3 | c4
      · obtain ⟨t, ht1, ht2, hpos⟩ := c1; linarith [hhp0_k t ht1 ht2]
      · obtain ⟨t, ht1, ht2, hpos⟩ := c2
        have h0 := hrev3 t
          (by linarith [le_max_right (W_pre_lo sp + f.roundTrip m.sender j) (t34 m p + cp.B_st)])
          (by linarith [(f.roundTrip_pos m.sender m.sender).le])
        linarith
      · obtain ⟨t, ht1, ht2, hpos⟩ := c3
        have h0 := hhpj t
          (by linarith [le_max_right (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st)])
          (by linarith [pl.hD_rev, pl.hD_fwd])
        linarith
      · obtain ⟨hlo3, -, -, hpos_ev⟩ := c4
        refine ⟨k', Finset.mem_Ico.2 ⟨by omega, hk'_lt⟩, ?_⟩
        rw [huz'_eq, hz'_sub] at hpos_ev; exact ⟨hfb_sent', hpos_ev⟩

private theorem card_sdiff_eq_of_inter_zero {A B : Finset ℕ} (h : (A ∩ B).card = 0) :
    A.card = (A \ B).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  rw [h, add_zero] at h1; exact h1.symm

open Classical in
/-- **Unified 1-step real-Lindley bound on `QLoss` (`qLoss_one_step_all`):**
combines `qLoss_dirty_step`, `cleanPre_emits_paced_or_revPos`, and `qLoss_lindley_step` into a
single real-Lindley inequality valid at EVERY tick `k ∈ [-K_start, 0)` (clean or dirty, empty or
nonempty). -/
theorem qLoss_one_step_all [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b K_start K_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (ht34_le_cd : 3 * p.tick / 4 ≤ p.retxCooldown)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(K_start : ℤ) - (K_prev : ℤ)) d)
      (pl.tCap b d + L) d)
    (hpkt : GoodRevPkt cp la b (-(K_start : ℤ) - (K_prev : ℤ)) (pl.K_L : ℤ) d)
    (hno_anc : NoAncientRev pl la b K_start K_prev d)
    {k : ℤ} (hk_lo : -(K_start : ℤ) ≤ k) (hk_lt0 : k < 0) :
    let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let W_k := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
        (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
          ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
        ((Finset.range p.arqBatchCap).filter fun l => EvWJitPre sp la b q l d).card
    (Qk1.card : ℝ) ≤ max 0 ((Qk.card : ℝ) - (p.arqBatchCap : ℝ))
      + ((Qk1 \ Qk).card : ℝ)
      + (W_k : ℝ)
      + (if IsCleanTickPreSlack sp cp la b k d
            ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d
          then (0 : ℝ) else (p.arqBatchCap : ℝ)) := by
  intro Qk Qk1 W_k
  by_cases hgood : IsCleanTickPreSlack sp cp la b k d
      ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d
  · rw [ite_eq_left hgood, add_zero]
    by_cases hinter : 0 < (QAlive pl w la b d (pl.z0 b d + k + 1)
        ∩ QAlive pl w la b d (pl.z0 b d + k)).card
    · rcases cleanPre_emits_paced_or_revPos sp cp su hB hR htame3 ht34_le_cd hstorm hpkt hno_anc
          hk_lo hk_lt0 hinter hgood.1 with ⟨k', hk', hpos⟩ |
        ⟨n_fb, m_k, ep, miss, stats, cs, br, stp, hfb, hmiss, hcan, hnlost, harr, hat, hlo, hhi,
          hhi_rev, hpaced⟩
      · exact absurd hpos (hgood.2 k' hk')
      · have hstep := qLoss_lindley_step sp cp su hB hR htame_ms0 htame_cs hcms hcch
          hblk_trig hτ_trig hjit hk_lt0 hgood.1 hfb hmiss hcan hnlost harr hat hlo hhi hhi_rev
          hpaced
        have hsub_le : ((Qk.card - p.arqBatchCap : ℕ) : ℝ)
            ≤ max 0 ((Qk.card : ℝ) - (p.arqBatchCap : ℝ)) := by
          by_cases hle : p.arqBatchCap ≤ Qk.card
          · rw [Nat.cast_sub hle]; exact le_max_right _ _
          · have h0 : Qk.card - p.arqBatchCap = 0 := Nat.sub_eq_zero_of_le (not_le.1 hle).le
            rw [h0, Nat.cast_zero]; exact le_max_left _ _
        have hstep_r : (Qk1.card : ℝ) ≤ ((Qk.card - p.arqBatchCap : ℕ) : ℝ)
            + ((Qk1 \ Qk).card : ℝ) + (W_k : ℝ) := by
          exact_mod_cast hstep
        linarith only [hstep_r, hsub_le]
    · have h0 : (QAlive pl w la b d (pl.z0 b d + k + 1)
          ∩ QAlive pl w la b d (pl.z0 b d + k)).card = 0 := Nat.eq_zero_of_not_pos hinter
      have hz1 : pl.z0 b d + (k + 1) = pl.z0 b d + k + 1 := by ring
      have hQi : (Qk1 ∩ Qk).card = 0 := by
        have hsub : Qk1 ∩ Qk ⊆ QAlive pl w la b d (pl.z0 b d + k + 1)
            ∩ QAlive pl w la b d (pl.z0 b d + k) := fun s hs => by
          obtain ⟨h1, h0'⟩ := Finset.mem_inter.1 hs
          have h1' : s ∈ QAlive pl w la b d (pl.z0 b d + (k + 1)) := (Finset.mem_filter.1 h1).1
          rw [hz1] at h1'
          exact Finset.mem_inter.2 ⟨h1', (Finset.mem_filter.1 h0').1⟩
        exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans h0.le)
      have hcard_eq : Qk1.card = (Qk1 \ Qk).card := card_sdiff_eq_of_inter_zero hQi
      have hle_r : (Qk1.card : ℝ) ≤ ((Qk1 \ Qk).card : ℝ) := by exact_mod_cast hcard_eq.le
      have hmx : (0 : ℝ) ≤ max 0 ((Qk.card : ℝ) - (p.arqBatchCap : ℝ)) := le_max_left _ _
      have hW0 : (0 : ℝ) ≤ (W_k : ℝ) := Nat.cast_nonneg _
      linarith only [hle_r, hmx, hW0]
  · rw [ite_eq_right hgood]
    have hdirty : (Qk1.card : ℝ) ≤ (Qk.card : ℝ) + ((Qk1 \ Qk).card : ℝ) := by
      exact_mod_cast (qLoss_dirty_step pl su.htick hR.regular k).1
    have hmx : (Qk.card : ℝ) - (p.arqBatchCap : ℝ) ≤ max 0 ((Qk.card : ℝ) - (p.arqBatchCap : ℝ))
        := le_max_right _ _
    have hW0 : (0 : ℝ) ≤ (W_k : ℝ) := Nat.cast_nonneg _
    linarith only [hdirty, hmx, hW0]

end PrePacingAndStep

/-! ## Section 2 — Pairwise-Disjoint `clockSplitParts` Block Selectors -/

section DisjointSelectors

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Measurability of `pl.nextGrid s`. -/
theorem measurable_nextGrid {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (s : ℕ) : Measurable (pl.nextGrid s) := by
  unfold WifiArqPlan.nextGrid
  have hm_t : Measurable fun d : Draw H R =>
      d.captureAtM f ((s + 2) * m.devBlockSize none - 1)
        + splitPart d m.sender j * f.roundTrip m.sender j :=
    (measurable_captureAtM f _).add ((measurable_splitPart m.sender j).mul_const _)
  exact Int.measurable_ceil.comp ((measurable_readingAtM f j hm_t).div_const p.tick)

/-- Measurability of `pl.slotOf s`. -/
theorem measurable_slotOf {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (s : ℕ) : Measurable (pl.slotOf s) := by
  unfold WifiArqPlan.slotOf
  have hm_u : Measurable fun d : Draw H R =>
      d.timeOfM f j ((pl.nextGrid s d : ℝ) * p.tick) :=
    measurable_timeOfM f j ((measurable_from_top.comp (measurable_nextGrid pl s)).mul_const _)
  have hm_t : Measurable fun d : Draw H R =>
      d.captureAtM f ((s + 2) * m.devBlockSize none - 1)
        + splitPart d m.sender j * f.roundTrip m.sender j :=
    (measurable_captureAtM f _).add ((measurable_splitPart m.sender j).mul_const _)
  exact Nat.measurable_floor.comp ((hm_u.sub hm_t).div_const pl.blkLo)

/-- Unique `clockSplitParts`-determined block `s < b` in slot `(k, q)` (`none` if empty).
Because `pl.nextGrid s d` and `pl.slotOf s d` are functions of `(s, d)`, distinct `(k, q)` NEVER
select the same `s` for ANY draw `d : Draw H R`. -/
def slotBlockOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) (d : Draw H R) : Option ℕ :=
  (List.range b).find? fun s => decide (pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1)

/-- Concrete `ℕ` version of `slotBlockOpt` (defaulting to `b` when empty). -/
def slotBlock {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) (d : Draw H R) : ℕ :=
  (slotBlockOpt pl b k q d).getD b

theorem slotBlockOpt_some_props {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {k : ℤ} {q : Fin 5} {d : Draw H R} {s : ℕ}
    (hs : slotBlockOpt pl b k q d = some s) :
    s < b ∧ pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1 := by
  unfold slotBlockOpt at hs
  have hmem := List.mem_of_find?_eq_some hs
  have hpred := of_decide_eq_true
    (List.find?_some (p := fun s => decide (pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1))
      hs)
  exact ⟨List.mem_range.1 hmem, hpred.1, hpred.2⟩

theorem slotBlockOpt_disjoint_of_ne {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {k₁ k₂ : ℤ} {q₁ q₂ : Fin 5} {d : Draw H R}
    {s : ℕ} (h1 : slotBlockOpt pl b k₁ q₁ d = some s) (h2 : slotBlockOpt pl b k₂ q₂ d = some s) :
    k₁ = k₂ ∧ q₁ = q₂ := by
  obtain ⟨-, hn1, hq1⟩ := slotBlockOpt_some_props pl h1
  obtain ⟨-, hn2, hq2⟩ := slotBlockOpt_some_props pl h2
  exact ⟨by omega, Fin.ext (by omega)⟩

theorem slotBlockOpt_eq_some_of_regular {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    {b : ℕ} {k : ℤ} {q : Fin 5} {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    {s : ℕ} (hs_lt : s < b) (hng : pl.nextGrid s d = pl.z0 b d + k) (hsl : pl.slotOf s d = q.1) :
    slotBlockOpt pl b k q d = some s := by
  have hpred_s : decide (pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1) = true :=
    decide_eq_true ⟨hng, hsl⟩
  have hne : (slotBlockOpt pl b k q d).isSome := by
    rw [slotBlockOpt, List.find?_isSome]
    exact ⟨s, List.mem_range.2 hs_lt, hpred_s⟩
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hne
  obtain ⟨-, hng', hsl'⟩ := slotBlockOpt_some_props pl hs'
  have heq : s' = s := by
    by_contra hne_s
    obtain ⟨-, hinj, -⟩ := pl.slotOf_props htick hj hd hsh
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · have := hinj s' s hlt (by omega); omega
    · have := hinj s s' hgt (by omega); omega
  rwa [heq] at hs'

theorem slotBlockOpt_keepDraw_clockSplit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) (d : Draw H R) :
    slotBlockOpt pl b k q (keepDraw (clockSplitParts H R) d) = slotBlockOpt pl b k q d := by
  unfold slotBlockOpt
  congr 1; funext s
  rw [pl.nextGrid_keepDraw_clockSplit, pl.z0_keepDraw_clockSplit, pl.slotOf_keepDraw_clockSplit]

theorem slotBlock_keepDraw_clockSplit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) (d : Draw H R) :
    slotBlock pl b k q (keepDraw (clockSplitParts H R) d) = slotBlock pl b k q d := by
  unfold slotBlock; rw [slotBlockOpt_keepDraw_clockSplit]

theorem slotBlockOpt_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5)
    (c : H × H → ℕ) (d : Draw H R) :
    slotBlockOpt pl b k q (maskDraw c d) = slotBlockOpt pl b k q d := by
  rw [← slotBlockOpt_keepDraw_clockSplit pl b k q (maskDraw c d),
    keepDraw_clockSplit_maskDraw, slotBlockOpt_keepDraw_clockSplit]

private theorem measurable_list_find_pred {α : Type*} [MeasurableSpace α]
    (P : ℕ → α → Prop) [∀ s a, Decidable (P s a)]
    (hP : ∀ s, MeasurableSet {a | P s a}) :
    ∀ L : List ℕ, Measurable (fun a => L.find? fun s => decide (P s a))
  | [] => measurable_const
  | x :: xs => by
    have ih := measurable_list_find_pred P hP xs
    have heq : (fun a => (x :: xs).find? fun s => decide (P s a))
        = fun a => if P x a then some x else xs.find? fun s => decide (P s a) := by
      funext a; by_cases h : P x a <;> simp [h]
    rw [heq]
    exact Measurable.ite (hP x) measurable_const ih

private theorem measurable_list_find_getD {α : Type*} [MeasurableSpace α]
    (P : ℕ → α → Prop) [∀ s a, Decidable (P s a)]
    (hP : ∀ s, MeasurableSet {a | P s a}) (dflt : ℕ) :
    ∀ L : List ℕ, Measurable (fun a => (L.find? fun s => decide (P s a)).getD dflt)
  | [] => measurable_const
  | x :: xs => by
    have ih := measurable_list_find_getD P hP dflt xs
    have heq : (fun a => ((x :: xs).find? fun s => decide (P s a)).getD dflt)
        = fun a => if P x a then x else (xs.find? fun s => decide (P s a)).getD dflt := by
      funext a; by_cases h : P x a <;> simp [h]
    rw [heq]
    exact Measurable.ite (hP x) measurable_const ih

theorem measurable_slotBlockOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) :
    Measurable (slotBlockOpt pl b k q) := by
  refine measurable_list_find_pred
    (fun s d => pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1) (fun s => ?_) _
  have hm1 : MeasurableSet {d | pl.nextGrid s d = pl.z0 b d + k} :=
    measurableSet_eq_fun (measurable_nextGrid pl s) ((pl.measurable_z0 b).add_const k)
  have hm2 : MeasurableSet {d | pl.slotOf s d = q.1} :=
    measurableSet_eq_fun (measurable_slotOf pl s) measurable_const
  exact hm1.inter hm2

theorem measurable_slotBlock {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) :
    Measurable (slotBlock pl b k q) := by
  refine measurable_list_find_getD
    (fun s d => pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1) (fun s => ?_) b _
  have hm1 : MeasurableSet {d | pl.nextGrid s d = pl.z0 b d + k} :=
    measurableSet_eq_fun (measurable_nextGrid pl s) ((pl.measurable_z0 b).add_const k)
  have hm2 : MeasurableSet {d | pl.slotOf s d = q.1} :=
    measurableSet_eq_fun (measurable_slotOf pl s) measurable_const
  exact hm1.inter hm2

/-- Post-`0` (plus `k = -1`) tick offsets `k = -1, 0, ..., K_L - 1`. -/
def postTrigKt (K_L : ℕ) : Fin (K_L + 1) → ℤ := fun t => (t.1 : ℤ) - 1

/-- Post-`0` (plus `k = -2, -1`) trigger selector `postTrigOpt pl b i d : Option ℕ`:
- `i = 0` (`k = -2`): `some (sTrig (-2))` if `b < sTrig (-2) < sTrig (-1)`, else `none`;
- `i = n + 1` (`k = n - 1`, `n = 0..K_L`): `some (rTrig pl b (postTrigKt K_L) n d)`.
Every returned block is strictly `> b` and strictly increasing in `i` for ALL draws `d`. -/
def postTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (i : Fin (pl.K_L + 2)) (d : Draw H R) : Option ℕ :=
  match i.1 with
  | 0 => if b < pl.sTrig b (-2) d ∧ pl.sTrig b (-2) d < pl.sTrig b (-1) d
         then some (pl.sTrig b (-2) d) else none
  | n + 1 => some (rTrig pl b (postTrigKt pl.K_L) n d)

omit [DecidableEq H] in
theorem postTrigOpt_gt_b {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {b : ℕ} {i : Fin (pl.K_L + 2)} {d : Draw H R} {s : ℕ}
    (hs : postTrigOpt pl b i d = some s) : b < s := by
  rcases i with ⟨v, hv⟩; cases v with
  | zero =>
    unfold postTrigOpt at hs; dsimp only at hs
    split_ifs at hs with h
    · cases hs; exact h.1
  | succ n =>
    unfold postTrigOpt at hs; dsimp only at hs; cases hs
    exact rTrig_gt_b pl b (postTrigKt pl.K_L) n d

omit [DecidableEq H] in
theorem postTrigOpt_lt_of_lt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {b : ℕ} {i₁ i₂ : Fin (pl.K_L + 2)} (hlt : i₁ < i₂)
    {d : Draw H R} {s₁ s₂ : ℕ}
    (h1 : postTrigOpt pl b i₁ d = some s₁) (h2 : postTrigOpt pl b i₂ d = some s₂) :
    s₁ < s₂ := by
  rcases i₁ with ⟨v₁, hv₁⟩; rcases i₂ with ⟨v₂, hv₂⟩
  cases v₁ with
  | zero =>
    cases v₂ with
    | zero => exact absurd hlt (lt_irrefl _)
    | succ n₂ =>
      unfold postTrigOpt at h1 h2; dsimp only at h1 h2
      split_ifs at h1 with h
      · cases h1; cases h2
        have hle0 : pl.sTrig b (-1) d ≤ rTrig pl b (postTrigKt pl.K_L) 0 d := by
          unfold rTrig postTrigKt; simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.cast_zero,
            zero_sub]; exact le_max_right _ _
        cases n₂ with
        | zero => exact lt_of_lt_of_le h.2 hle0
        | succ m₂ =>
          exact lt_trans (lt_of_lt_of_le h.2 hle0)
            (rTrig_strictMono pl b (postTrigKt pl.K_L) (Nat.zero_lt_succ m₂) d)
  | succ n₁ =>
    cases v₂ with
    | zero => exact absurd hlt (by simp)
    | succ n₂ =>
      unfold postTrigOpt at h1 h2; dsimp only at h1 h2; cases h1; cases h2
      exact rTrig_strictMono pl b (postTrigKt pl.K_L) (by simp at hlt; omega) d

theorem postTrigOpt_keepDraw_clockSplit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (i : Fin (pl.K_L + 2)) (d : Draw H R) :
    postTrigOpt pl b i (keepDraw (clockSplitParts H R) d) = postTrigOpt pl b i d := by
  rcases i with ⟨v, hv⟩; cases v with
  | zero =>
    unfold postTrigOpt; dsimp only
    rw [pl.sTrig_keepDraw_clockSplit, pl.sTrig_keepDraw_clockSplit]
  | succ n =>
    unfold postTrigOpt; dsimp only; rw [rTrig_keepDraw_clockSplit]

theorem postTrigOpt_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (i : Fin (pl.K_L + 2))
    (c : H × H → ℕ) (d : Draw H R) :
    postTrigOpt pl b i (maskDraw c d) = postTrigOpt pl b i d := by
  rw [← postTrigOpt_keepDraw_clockSplit pl b i (maskDraw c d), keepDraw_clockSplit_maskDraw,
    postTrigOpt_keepDraw_clockSplit]

omit [DecidableEq H] in
theorem measurable_postTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (i : Fin (pl.K_L + 2)) :
    Measurable (postTrigOpt pl b i) := by
  rcases i with ⟨v, hv⟩; cases v with
  | zero =>
    unfold postTrigOpt; dsimp only
    have hm1 : MeasurableSet {d | b < pl.sTrig b (-2) d} :=
      measurableSet_lt measurable_const (pl.measurable_sTrig b (-2))
    have hm2 : MeasurableSet {d | pl.sTrig b (-2) d < pl.sTrig b (-1) d} :=
      measurableSet_lt (pl.measurable_sTrig b (-2)) (pl.measurable_sTrig b (-1))
    exact Measurable.ite (hm1.inter hm2)
      (measurable_from_top.comp (pl.measurable_sTrig b (-2))) measurable_const
  | succ n =>
    unfold postTrigOpt; dsimp only
    exact measurable_from_top.comp (measurable_rTrig pl b (postTrigKt pl.K_L) n)

end DisjointSelectors

/-! ## Section 3 — `hpjWindowTail`, `GoodPiece1Calm` & Complement Bound -/

section Piece1Calm

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Exact `twoPhasePoisTail` staircase bound on `P(∃ t ∈ [τ, τ + W], y < backlogM X t)`. -/
def hpjWindowTail (e : TwoPhaseEpisodes) (m N_ab kmax : ℕ) (W y : ℝ) : ℝ :=
  staircaseStep m (fun z => min e.load (e.longer (fun u => Real.exp (-u)) z))
    (fun z => twoPhasePoisTail e W z N_ab kmax) y

theorem hpjWindowTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (m N_ab kmax : ℕ)
    (W : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ hpjWindowTail e m N_ab kmax W y :=
  staircaseStep_nonneg hy
    (fun _ hz => le_min hv.load_nonneg (hv.longer_nonneg (fun _ _ => le_rfl) hz))
    (fun _ _ => twoPhasePoisTail_nonneg hv N_ab kmax)

/-- For monotone right-continuous tame `X` and `a ≤ t ≤ b`,
`backlogM X t ≤ backlogM X a + (X b - X a)`. -/
theorem backlogM_le_add_inc {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) (htame : GenerativeWorld.Tame X)
    {a t b : Time} (hat : a ≤ t) (htb : t ≤ b) :
    backlogM X t ≤ backlogM X a + (X b - X a) := by
  rw [← backlog_eq_backlogM hmono hrc t, ← backlog_eq_backlogM hmono hrc a]
  have hbt := GenerativeWorld.isBacklog_backlog htame hmono t
  have hba := GenerativeWorld.isBacklog_backlog htame hmono a
  refine hbt.2 ?_
  rintro _ ⟨u, hut, rfl⟩
  by_cases hua : u ≤ a
  · have h1 := hba.1 ⟨u, hua, rfl⟩
    have h2 : X t ≤ X b := hmono htb
    linarith
  · push Not at hua
    have h1 : 0 ≤ GenerativeWorld.backlog X a := backlog_nonneg X a
    have h2 : X a ≤ X u := hmono hua.le
    have h3 : X t ≤ X b := hmono htb
    linarith

/-- Unconditional probability bound on `∃ t ∈ [τ, τ + W], y < backlogM X t` for an
`EpisodeProcess` independent of `clockSplitParts`-determined `τ`. -/
theorem measure_backlogM_interval_gt_clockSplit_le [Fintype H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {pt : Part H R} (hpt_cs : pt ∉ clockSplitParts H R)
    {X : Draw H R → Time → ℝ} (hXm : Measurable X)
    (hX_ep : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_pt : ∀ d, X (keepDraw {pt} d) = X d)
    (hX_tame : ∀ᵐ ω ∂P, GenerativeWorld.Tame (X (D ω)))
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d)
    {W y : ℝ} (hW : 0 ≤ W) (hy : 0 ≤ y) {m_grid N_ab : ℕ} (hm : 0 < m_grid)
    (hN : 1 ≤ N_ab) (kmax : ℕ) :
    P {ω | ∃ t, τ (D ω) ≤ t ∧ t ≤ τ (D ω) + W ∧ y < backlogM (X (D ω)) t}
      ≤ ENNReal.ofReal (hpjWindowTail e m_grid N_ab kmax W y) := by
  have _ := hD.prob
  have hcov : {ω | ∃ t, τ (D ω) ≤ t ∧ t ≤ τ (D ω) + W ∧ y < backlogM (X (D ω)) t}
      ≤ᵐ[P] {ω | epIntervalHit (τ (D ω)) (τ (D ω) + W) y (X (D ω))} := by
    filter_upwards [hX_tame] with ω htame ⟨t, ht1, ht2, hgt⟩
    exact exists_imp_epIntervalHit (hX_ep.monotone ω) (hX_ep.rightContinuous ω) htame
      ⟨t, ⟨ht1, ht2⟩, hgt⟩
  refine (measure_mono_ae hcov).trans ?_
  have hind := indepFun_clockSplit_part hD hpt_cs hτ hτ_cs hXm hX_pt
  have hSm : MeasurableSet {q : Time × (Time → ℝ) | epIntervalHit q.1 (q.1 + W) y q.2} :=
    measurableSet_epIntervalHit measurable_fst (measurable_fst.add_const W) measurable_const
      measurable_snd
  refine measure_mem_le_of_indepFun (hτ.comp_aemeasurable hD.aemeasurable)
    (hXm.comp_aemeasurable hD.aemeasurable) hind hSm fun t₀ => ?_
  have hcov_t : {ω | epIntervalHit t₀ (t₀ + W) y (X (D ω))}
      ≤ᵐ[P] {ω | y < backlogM (X (D ω)) t₀ + (X (D ω) (t₀ + W) - X (D ω) t₀)} := by
    filter_upwards [hX_tame] with ω htame hhit
    obtain ⟨t, ⟨ht1, ht2⟩, hgt⟩ := epIntervalHit_imp_exists (by linarith) hhit
    exact lt_of_lt_of_le hgt
      (backlogM_le_add_inc (hX_ep.monotone ω) (hX_ep.rightContinuous ω) htame ht1 ht2)
  refine (measure_mono_ae hcov_t).trans ?_
  have hlast := uniformGridPts_last hm y
  have hinc_le : ∀ z, P {ω | z < X (D ω) (t₀ + W) - X (D ω) t₀}
      ≤ ENNReal.ofReal (twoPhasePoisTail e W z N_ab kmax) := fun z => by
    have hlaw := hX_ep.law t₀ (t₀ + W) (by linarith)
    have hsub_eq : t₀ + W - t₀ = W := by ring
    rw [hsub_eq] at hlaw
    have hmap := hlaw.map_eq
    have hpre : P {ω | z < X (D ω) (t₀ + W) - X (D ω) t₀}
        = (P.map (fun ω => X (D ω) (t₀ + W) - X (D ω) t₀)) (Set.Ioi z) :=
      (Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi).symm
    rw [hpre, hmap]
    exact pauseLaw_twoPhase_Ioi_le hv hW z hN kmax
  have hstep := measure_add_gt_le_staircase (P := P) (m := m_grid)
    (U := fun ω => backlogM (X (D ω)) t₀) (V := fun ω => X (D ω) (t₀ + W) - X (D ω) t₀)
    (tU := fun z => min e.load (e.longer (fun u => Real.exp (-u)) z))
    (tV := fun z => twoPhasePoisTail e W z N_ab kmax)
    (a := uniformGridPts m_grid y) (uniformGridPts_zero m_grid y) (uniformGridPts_mono hy)
    (fun _ hz => le_min hv.load_nonneg (hv.longer_nonneg (fun _ _ => le_rfl) hz))
    (fun _ _ => twoPhasePoisTail_nonneg hv N_ab kmax)
    (fun z hz => by
      rw [ENNReal.ofReal_min]
      refine le_min ?_ (hv.measure_gt_le (fun _ _ => le_rfl) hX_ep t₀ hz)
      exact (measure_mono fun ω hω => lt_of_le_of_lt hz hω).trans (hv.measure_pos_le hX_ep t₀))
    (fun z _ => hinc_le z)
    (fun k => by
      have hind_inc := indepFun_backlogM_later_increment hX_ep (t := t₀) (u := t₀) le_rfl hW
      change P (((fun ω => backlogM (X (D ω)) t₀) ⁻¹' Set.Ioi _)
          ∩ ((fun ω => X (D ω) (t₀ + W) - X (D ω) t₀) ⁻¹' Set.Ioi _)) ≤ _
      rw [hind_inc.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
      exact mul_le_mul' le_rfl (hinc_le _))
  simpa only [hlast, hpjWindowTail, staircaseStep] using hstep

private theorem redrawn_cs_exp_p1 [Fintype H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ptC ptL : Part H R} (hC_cs : ptC ∉ clockSplitParts H R) (hL_cs : ptL ∉ clockSplitParts H R)
    (hne : ptC ≠ ptL) {r W : ℝ} (hr : 0 ≤ r) (hW : 0 ≤ W) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ex : ExpTailSpec μ)
    {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable L)
    (hC_pt : ∀ d, C (keepDraw {ptC} d) = C d) (hL_pt : ∀ d, L (keepDraw {ptL} d) = L d)
    (hC_pair : ∀ d, C (keepDraw {ptC, ptL} d) = C d)
    (hL_pair : ∀ d, L (keepDraw {ptC, ptL} d) = L d)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) (fun ω => C (D ω)) P)
    (hL_law : HasLaw (fun ω => L (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W), B < redrawn (C (D ω)) (L (D ω)) t}
      ≤ ENNReal.ofReal ((1 + r * W) * ex.C * Real.exp (-ex.θ * B)) := by
  refine (measure_redrawn_clockSplit_gt_le hD hC_cs hL_cs hne hW hCm hLm hC_pt hL_pt
    hC_pair hL_pair hC_ep hL_law hτ hτ_cs B).trans ?_
  refine (mul_le_mul' le_rfl (ex.bound B hB)).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hr hW),
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private theorem redrawn_cs_exp_ge_p1 [Fintype H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ptC ptL : Part H R} (hC_cs : ptC ∉ clockSplitParts H R) (hL_cs : ptL ∉ clockSplitParts H R)
    (hne : ptC ≠ ptL) {r W : ℝ} (hr : 0 ≤ r) (hW : 0 ≤ W) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ex : ExpTailSpec μ)
    {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable L)
    (hC_pt : ∀ d, C (keepDraw {ptC} d) = C d) (hL_pt : ∀ d, L (keepDraw {ptL} d) = L d)
    (hC_pair : ∀ d, C (keepDraw {ptC, ptL} d) = C d)
    (hL_pair : ∀ d, L (keepDraw {ptC, ptL} d) = L d)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) (fun ω => C (D ω)) P)
    (hL_law : HasLaw (fun ω => L (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d) {B : ℝ} (hB : 0 < B) :
    P {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W), B ≤ redrawn (C (D ω)) (L (D ω)) t}
      ≤ ENNReal.ofReal ((1 + r * W) * ex.C * Real.exp (-ex.θ * B)) := by
  let bseq : ℕ → ℝ := fun n => max 0 (B - 1 / ((n : ℝ) + 1))
  have hb_lt : ∀ n, bseq n < B := fun n =>
    max_lt hB (sub_lt_self B (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hle_n : ∀ n, P {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W),
        B ≤ redrawn (C (D ω)) (L (D ω)) t}
      ≤ ENNReal.ofReal ((1 + r * W) * ex.C * Real.exp (-ex.θ * bseq n)) := fun n => by
    have hsub : {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W), B ≤ redrawn (C (D ω)) (L (D ω)) t}
        ⊆ {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W), bseq n < redrawn (C (D ω)) (L (D ω)) t} :=
      fun ω ⟨t, ht, hge⟩ => ⟨t, ht, lt_of_lt_of_le (hb_lt n) hge⟩
    exact (measure_mono hsub).trans
      (redrawn_cs_exp_p1 hD hC_cs hL_cs hne hr hW ex hCm hLm hC_pt hL_pt hC_pair hL_pair
        hC_ep hL_law hτ hτ_cs (le_max_left 0 _))
  have hlim_b : Tendsto bseq atTop (𝓝 B) := by
    have h1 : Tendsto (fun n : ℕ => B - 1 / ((n : ℝ) + 1)) atTop (𝓝 (B - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max h1
    simpa [bseq, max_eq_right hB.le] using hmax
  have hlim_e : Tendsto (fun n => ENNReal.ofReal ((1 + r * W) * ex.C * Real.exp (-ex.θ * bseq n)))
      atTop (𝓝 (ENNReal.ofReal ((1 + r * W) * ex.C * Real.exp (-ex.θ * B)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hlim_b))))
  exact ge_of_tendsto hlim_e (Eventually.of_forall hle_n)

/-- Piece-1 incremental calm event beyond `GoodPiece0Jit` (zero double-counting):
adds `GoodBusyJit`, extended `GoodRevStorm`/`GoodRevPkt` on `[-K_start - K_prev, -K_prev)`,
`NoAncientRev` at `K_start`, `GoodHpjB`, pre-`0` `EvTrigDev`/`EvUSlotDev`, and post-`0` `rTrig`
readiness. -/
def GoodPiece1Calm {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp esp)
    (la : ℕ+) (b K_start M_trig : ℕ) (d : Draw H R) : Prop :=
  GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d
    ∧ GoodRevStorm cp (pl.gridTime b (-(K_start : ℤ) - (ps.K_prev : ℤ)) d)
        (pl.gridTime b (-(ps.K_prev : ℤ)) d) d
    ∧ GoodRevPkt cp la b (-(K_start : ℤ) - (ps.K_prev : ℤ)) (-(ps.K_prev : ℤ)) d
    ∧ NoAncientRev pl la b K_start ps.K_prev d
    ∧ GoodHpjB pl b d
    ∧ (∀ k ∈ Finset.Ico (-(K_start : ℤ)) 0, ¬ EvTrigDev pl b k d)
    ∧ (∀ k ∈ Finset.Ico (-(K_start : ℤ) - (M_trig : ℤ) - 1) 0, ∀ q : Fin 5,
        ¬ EvUSlotDev pl b k q d)
    ∧ (∀ i : Fin (pl.K_L + 1),
        readyAtM f (rTrig pl b (postTrigKt pl.K_L) i.1 d) d
          ≤ d.captureAtM f ((rTrig pl b (postTrigKt pl.K_L) i.1 d + 1) * m.devBlockSize none - 1)
              + pl.τ_can)

/-- Closed-form probability upper bound on `¬ GoodPiece1Calm` (strictly incremental beyond
`GoodPiece0Jit`). -/
def goodPiece1CalmExtraProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp esp) (K_start M_trig m_hpj : ℕ) : ℝ :=
  let W_busy := ((K_start + pl.K_L : ℕ) : ℝ) * pl.tickHi + (pl.tickHi + pl.D_trig + blkHi1 m)
  let W_rev := (K_start : ℝ) * pl.tickHi
  (1 + f.rxJitterRate j * W_busy) * esp.rxj_exp.C * Real.exp (-esp.rxj_exp.θ * sp.W_rx)
    + (1 + f.jitterRate m.sender j * W_busy) * esp.ownF_exp.C
        * Real.exp (-esp.ownF_exp.θ * sp.W_own_lp)
    + (1 + f.txJitterRate j * W_rev) * esp.txR_exp.C * Real.exp (-esp.txR_exp.θ * cp.D_tx_st)
    + (1 + f.jitterRate j m.sender * W_rev) * esp.ownR_exp.C
        * Real.exp (-esp.ownR_exp.θ * cp.D_own_st)
    + (1 + f.rxJitterRate m.sender * W_rev) * esp.rx0_exp.C
        * Real.exp (-esp.rx0_exp.θ * cp.D_rx_st)
    + (K_start : ℝ) * (2 * esp.pktR_exp.C * Real.exp (-esp.pktR_exp.θ * cp.D_pkt_st))
    + noAncientRevProb pl esp ps.K_prev
    + hpjWindowTail esp.hp1 m_hpj ps.N_ab ps.kmax L pl.D_hpj_b
    + ((K_start + 5 * (K_start + M_trig + 1) + (pl.K_L + 1) : ℕ) : ℝ)
        * readyAtTail m esp.θd esp.Md pl.τ_can

omit [DecidableEq H] in
theorem noAncientRevProb_nonneg_of_p0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp esp) (htick : 0 < p.tick) :
    0 ≤ noAncientRevProb pl esp ps.K_prev := by
  unfold noAncientRevProb; dsimp only
  have hδ : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
  set D₀ := ((ps.K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p
  have hD₀ : 0 < D₀ := ps.hK_prev_pos
  have ha1 := epLongerGeomSum_nonneg esp.hhp1 (s_lin := 1 / 20) (shift := 0) (D₀ := D₀)
    (by norm_num) hδ
  have ha2 := epLongerGeomSum_nonneg esp.hlpR (s_lin := 1 / 5) (shift := 0) (D₀ := D₀)
    (by norm_num) hδ
  have ha3 : 0 ≤ if 0 < f.stormCoupling j m.sender then
      epLongerGeomSum esp.ms1 (1 / (5 * f.stormCoupling j m.sender) - 1 / 20) 0 D₀ pl.tickLo
    else 0 := by
    split_ifs with hc
    · exact epLongerGeomSum_nonneg esp.hms1 (by
        rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]
        linarith [ps.hcms_lt]) hδ
    · exact le_rfl
  have ha4 : 0 ≤ if 0 < f.channelCoupling j m.sender then
      epLongerGeomSum esp.cs (1 / (5 * f.channelCoupling j m.sender) - 1 / 20)
        (f.roundTrip j m.sender) D₀ pl.tickLo
    else 0 := by
    split_ifs with hc
    · exact epLongerGeomSum_nonneg esp.hcs (by
        rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]
        linarith [ps.hccs_lt]) hδ
    · exact le_rfl
  have ha5 := redrawnGeomSum_nonneg (f.txJitterRate_nonneg j) (w_lin := 1 / 20) (by norm_num)
    esp.txR_exp.hC esp.txR_exp.hθ (s_lin := 1 / 20) (by norm_num)
    (shift := f.roundTrip j m.sender / 3) hD₀.le hδ
  have hJ : 0 < 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender := by
    linarith [f.stormJitterFactor_nonneg j m.sender, f.channelJitterFactor_nonneg j m.sender]
  have ha6 := redrawnGeomSum_nonneg (f.jitterRate_pos j m.sender).le (w_lin := 13 / 20)
    (by norm_num) esp.ownR_exp.hC esp.ownR_exp.hθ
    (s_lin := 1 / (20 * (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender)))
    (by positivity)
    (shift := f.roundTrip j m.sender
      / (3 * (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender))) hD₀.le hδ
  have ha7 : 0 ≤ 2 * esp.pktR_exp.C * Real.exp (esp.pktR_exp.θ * f.roundTrip j m.sender / 3)
      * Real.exp (-(esp.pktR_exp.θ / 20) * D₀)
      / (1 - Real.exp (-(esp.pktR_exp.θ / 20) * pl.tickLo)) := by
    have hq : 0 < 1 - Real.exp (-(esp.pktR_exp.θ / 20) * pl.tickLo) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by
        have : 0 < esp.pktR_exp.θ / 20 * pl.tickLo :=
          mul_pos (div_pos esp.pktR_exp.hθ (by norm_num)) hδ
        linarith))
    have := esp.pktR_exp.hC; positivity
  have ha8 := redrawnGeomSum_nonneg (f.rxJitterRate_nonneg m.sender) (w_lin := 4 / 5)
    (by norm_num) esp.rx0_exp.hC esp.rx0_exp.hθ (s_lin := 1 / 10) (by norm_num) (shift := 0)
    hD₀.le hδ
  have ha9 := epLongerGeomSum_nonneg esp.hhp0 (s_lin := 1 / 10) (shift := 0) (D₀ := D₀)
    (by norm_num) hδ
  linarith

omit [DecidableEq H] in
theorem goodPiece1CalmExtraProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp esp) (htick : 0 < p.tick)
    (K_start M_trig m_hpj : ℕ) :
    0 ≤ goodPiece1CalmExtraProb sp ps K_start M_trig m_hpj := by
  have htk : 0 < pl.tickHi := mul_pos (Real.exp_pos _) htick
  have hbh1 : 0 ≤ blkHi1 m :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
  have hW_busy : 0 ≤ ((K_start + pl.K_L : ℕ) : ℝ) * pl.tickHi
      + (pl.tickHi + pl.D_trig + blkHi1 m) := by
    have := pl.hD_trig; positivity
  have hW_rev : 0 ≤ (K_start : ℝ) * pl.tickHi := mul_nonneg (Nat.cast_nonneg _) htk.le
  unfold goodPiece1CalmExtraProb; dsimp only
  have h1 : 0 ≤ (1 + f.rxJitterRate j
      * (((K_start + pl.K_L : ℕ) : ℝ) * pl.tickHi + (pl.tickHi + pl.D_trig + blkHi1 m)))
      * esp.rxj_exp.C * Real.exp (-esp.rxj_exp.θ * sp.W_rx) := by
    have := f.rxJitterRate_nonneg j; have := esp.rxj_exp.hC; positivity
  have h2 : 0 ≤ (1 + f.jitterRate m.sender j
      * (((K_start + pl.K_L : ℕ) : ℝ) * pl.tickHi + (pl.tickHi + pl.D_trig + blkHi1 m)))
      * esp.ownF_exp.C * Real.exp (-esp.ownF_exp.θ * sp.W_own_lp) := by
    have := (f.jitterRate_pos m.sender j).le; have := esp.ownF_exp.hC; positivity
  have h3 : 0 ≤ (1 + f.txJitterRate j * ((K_start : ℝ) * pl.tickHi))
      * esp.txR_exp.C * Real.exp (-esp.txR_exp.θ * cp.D_tx_st) := by
    have := f.txJitterRate_nonneg j; have := esp.txR_exp.hC; positivity
  have h4 : 0 ≤ (1 + f.jitterRate j m.sender * ((K_start : ℝ) * pl.tickHi))
      * esp.ownR_exp.C * Real.exp (-esp.ownR_exp.θ * cp.D_own_st) := by
    have := (f.jitterRate_pos j m.sender).le; have := esp.ownR_exp.hC; positivity
  have h5 : 0 ≤ (1 + f.rxJitterRate m.sender * ((K_start : ℝ) * pl.tickHi))
      * esp.rx0_exp.C * Real.exp (-esp.rx0_exp.θ * cp.D_rx_st) := by
    have := f.rxJitterRate_nonneg m.sender; have := esp.rx0_exp.hC; positivity
  have h6 : 0 ≤ (K_start : ℝ)
      * (2 * esp.pktR_exp.C * Real.exp (-esp.pktR_exp.θ * cp.D_pkt_st)) := by
    have := esp.pktR_exp.hC; positivity
  have h7 := noAncientRevProb_nonneg_of_p0 ps htick
  have h8 := hpjWindowTail_nonneg esp.hhp1 m_hpj ps.N_ab ps.kmax L pl.hD_hpj_b
  have h9 : 0 ≤ ((K_start + 5 * (K_start + M_trig + 1) + (pl.K_L + 1) : ℕ) : ℝ)
      * readyAtTail m esp.θd esp.Md pl.τ_can :=
    mul_nonneg (Nat.cast_nonneg _) (readyAtTail_nonneg m esp.hsubD.θ_pos
      (by linarith [esp.hsubD.one_le_M]))
  linarith

/-- Combining `GoodPiece0Jit` and `GoodPiece1Calm` recovers full `GoodRevStorm` and `GoodRevPkt`
at zero extra cost. -/
theorem goodRevStorm_of_p0_p1 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {w : World H R} {la : ℕ+}
    {b K_start M_trig : ℕ} {d : Draw H R}
    (h0 : GoodPiece0Jit ps w la b d) (h1 : GoodPiece1Calm sp ps la b K_start M_trig d) :
    GoodRevStorm cp (pl.gridTime b (-(K_start : ℤ) - (ps.K_prev : ℤ)) d) (pl.tCap b d + L) d
      ∧ GoodRevPkt cp la b (-(K_start : ℤ) - (ps.K_prev : ℤ)) (pl.K_L : ℤ) d := by
  refine ⟨⟨fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩, fun k hk1 hk2 => ?_⟩
  · by_cases hle : t ≤ pl.gridTime b (-(ps.K_prev : ℤ)) d
    · exact h1.2.1.1 t ht1 hle
    · exact h0.2.2.2.2.1.1 t (le_of_not_ge hle) ht2
  · by_cases hle : t ≤ pl.gridTime b (-(ps.K_prev : ℤ)) d
    · exact h1.2.1.2.1 t ht1 hle
    · exact h0.2.2.2.2.1.2.1 t (le_of_not_ge hle) ht2
  · by_cases hle : t ≤ pl.gridTime b (-(ps.K_prev : ℤ)) d
    · exact h1.2.1.2.2 t ht1 hle
    · exact h0.2.2.2.2.1.2.2 t (le_of_not_ge hle) ht2
  · by_cases hlt : k < -(ps.K_prev : ℤ)
    · exact h1.2.2.1 k hk1 hlt
    · exact h0.2.2.2.2.2.2.1 k (not_lt.1 hlt) hk2

theorem goodRedBSlack_of_goodPiece0Jit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {w : World H R} {la : ℕ+}
    {b : ℕ} {d : Draw H R} (h0 : GoodPiece0Jit ps w la b d)
    (hfit : ps.D_txF
      + (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * ps.D_ownF
      + ps.D_rxj + cp.D_pkt_b ≤ pl.D_red_b) :
    GoodRedBSlack cp b d := fun t₁ t₂ t₃ h1a h1b h2a h2b h3a h3b => by
  have h1 := (h0.2.2.2.1 t₁ h1a h1b).1
  have h2 := (h0.2.2.2.1 t₂ h2a h2b).2.1
  have h3 := (h0.2.2.2.1 t₃ h3a h3b).2.2
  have hjsc : 0 ≤ 1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j := by
    linarith [f.stormJitterFactor_nonneg m.sender j, f.channelJitterFactor_nonneg m.sender j]
  nlinarith

/-- **Unconditional probability bound on `¬ GoodPiece1Calm` (`measure_not_goodPiece1Calm_le`):**
strictly incremental beyond `GoodPiece0Jit`, using `measure_redrawn_clockSplit_gt_le`,
`measure_pktJitter_fbNum_gt_le`, `measure_not_noAncientRev_le`,
`measure_backlogM_interval_gt_clockSplit_le`, and `measure_readyAtM_clockSplit_gt_le`. -/
theorem measure_not_goodPiece1Calm_le [Fintype H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl)
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp esp)
    (htick : 0 < p.tick) (hj : j ≠ m.sender) (hL_nn : 0 ≤ L)
    (hW_rx_pos : 0 < sp.W_rx) (hW_own_pos : 0 < sp.W_own_lp)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (la : ℕ+) (b K_start M_trig : ℕ) {m_hpj : ℕ} (hm_hpj : 0 < m_hpj) :
    P {ω | ¬ GoodPiece1Calm sp ps la b K_start M_trig (D ω)}
      ≤ ENNReal.ofReal (goodPiece1CalmExtraProb sp ps K_start M_trig m_hpj) := by
  have _ := hD.prob
  have _ := f.rxJitterLaw_prob j; have _ := f.jitterLaw_prob m.sender j
  have _ := f.txJitterLaw_prob j; have _ := f.jitterLaw_prob j m.sender
  have _ := f.rxJitterLaw_prob m.sender; have _ := f.pktJitterLaw_prob j m.sender
  have htk_pos : 0 < pl.tickHi := mul_pos (Real.exp_pos _) htick
  have hbh1_nn : 0 ≤ blkHi1 m :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
  set W_busy := ((K_start + pl.K_L : ℕ) : ℝ) * pl.tickHi + (pl.tickHi + pl.D_trig + blkHi1 m)
  set W_rev := (K_start : ℝ) * pl.tickHi
  have hW_busy : 0 ≤ W_busy := by dsimp only [W_busy]; have := pl.hD_trig; positivity
  have hW_rev : 0 ≤ W_rev := mul_nonneg (Nat.cast_nonneg _) htk_pos.le
  -- 1. `GoodBusyJit` (`rx_j` and `own_F` on `[u_{-K_start} - (tickHi + D_trig + blkHi1), u_{K_L}]`)
  let τ_busy : Draw H R → Time :=
    fun d => pl.gridTime b (-(K_start : ℤ)) d - (pl.tickHi + pl.D_trig + blkHi1 m)
  have hτ_busy_m : Measurable τ_busy := (pl.measurable_gridTime b _).sub measurable_const
  have hτ_busy_cs : ∀ d, τ_busy (keepDraw (clockSplitParts H R) d) = τ_busy d := fun d => by
    simp [τ_busy, pl.gridTime_keepDraw_clockSplit]
  let E_rxF : Set Ω := {ω | ∃ t ∈ Set.Icc (τ_busy (D ω)) (τ_busy (D ω) + W_busy),
    sp.W_rx ≤ (D ω).rxJitter j t}
  let E_ownF : Set Ω := {ω | ∃ t ∈ Set.Icc (τ_busy (D ω)) (τ_busy (D ω) + W_busy),
    sp.W_own_lp ≤ (D ω).jitter m.sender j t}
  have hP_rxF : P E_rxF ≤ ENNReal.ofReal ((1 + f.rxJitterRate j * W_busy) * esp.rxj_exp.C
      * Real.exp (-esp.rxj_exp.θ * sp.W_rx)) :=
    redrawn_cs_exp_ge_p1 hD (ptC := .rxJitterCount j) (ptL := .rxJitterLevel j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.rxJitterRate_nonneg j) hW_busy esp.rxj_exp
      ((measurable_pi_apply j).comp measurable_draw_rxJitterCount)
      ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j))
      (hD.rxJitterLevel_law j) hτ_busy_m hτ_busy_cs hW_rx_pos
  have hP_ownF : P E_ownF ≤ ENNReal.ofReal ((1 + f.jitterRate m.sender j * W_busy) * esp.ownF_exp.C
      * Real.exp (-esp.ownF_exp.θ * sp.W_own_lp)) :=
    redrawn_cs_exp_ge_p1 hD (ptC := .jitterCount m.sender j) (ptL := .jitterLevel m.sender j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.jitterRate_pos m.sender j).le hW_busy esp.ownF_exp
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount))
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel))
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.jitterRate_pos m.sender j).le
        (hD.jitterCount_law m.sender j))
      (hD.jitterLevel_law m.sender j) hτ_busy_m hτ_busy_cs hW_own_pos
  -- 2. Extended `GoodRevStorm` on `[u_{-K_start - K_prev}, u_{-K_prev}]`
  let τ_rev : Draw H R → Time := fun d => pl.gridTime b (-(K_start : ℤ) - (ps.K_prev : ℤ)) d
  have hτ_rev_m : Measurable τ_rev := pl.measurable_gridTime b _
  have hτ_rev_cs : ∀ d, τ_rev (keepDraw (clockSplitParts H R) d) = τ_rev d := fun d =>
    pl.gridTime_keepDraw_clockSplit b _ d
  let E_txR : Set Ω := {ω | ∃ t ∈ Set.Icc (τ_rev (D ω)) (τ_rev (D ω) + W_rev),
    cp.D_tx_st < (D ω).txJitter j t}
  let E_ownR : Set Ω := {ω | ∃ t ∈ Set.Icc (τ_rev (D ω)) (τ_rev (D ω) + W_rev),
    cp.D_own_st < (D ω).jitter j m.sender t}
  let E_rx0 : Set Ω := {ω | ∃ t ∈ Set.Icc (τ_rev (D ω)) (τ_rev (D ω) + W_rev),
    cp.D_rx_st < (D ω).rxJitter m.sender t}
  have hP_txR : P E_txR ≤ ENNReal.ofReal ((1 + f.txJitterRate j * W_rev) * esp.txR_exp.C
      * Real.exp (-esp.txR_exp.θ * cp.D_tx_st)) :=
    redrawn_cs_exp_p1 hD (ptC := .txJitterCount j) (ptL := .txJitterLevel j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.txJitterRate_nonneg j) hW_rev esp.txR_exp
      ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
      ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
      (hD.txJitterLevel_law j) hτ_rev_m hτ_rev_cs cp.hD_tx_st
  have hP_ownR : P E_ownR ≤ ENNReal.ofReal ((1 + f.jitterRate j m.sender * W_rev) * esp.ownR_exp.C
      * Real.exp (-esp.ownR_exp.θ * cp.D_own_st)) :=
    redrawn_cs_exp_p1 hD (ptC := .jitterCount j m.sender) (ptL := .jitterLevel j m.sender)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.jitterRate_pos j m.sender).le hW_rev esp.ownR_exp
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount))
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
        (hD.jitterCount_law j m.sender))
      (hD.jitterLevel_law j m.sender) hτ_rev_m hτ_rev_cs cp.hD_own_st
  have hP_rx0 : P E_rx0 ≤ ENNReal.ofReal ((1 + f.rxJitterRate m.sender * W_rev) * esp.rx0_exp.C
      * Real.exp (-esp.rx0_exp.θ * cp.D_rx_st)) :=
    redrawn_cs_exp_p1 hD (ptC := .rxJitterCount m.sender) (ptL := .rxJitterLevel m.sender)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.rxJitterRate_nonneg m.sender) hW_rev esp.rx0_exp
      ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
      ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg m.sender)
        (hD.rxJitterCount_law m.sender))
      (hD.rxJitterLevel_law m.sender) hτ_rev_m hτ_rev_cs cp.hD_rx_st
  -- 3. Extended `GoodRevPkt` on `Ico (-K_start - K_prev) (-K_prev)`
  let S_pkt : Finset ℤ := Finset.Ico (-(K_start : ℤ) - (ps.K_prev : ℤ)) (-(ps.K_prev : ℤ))
  let E_pkt : Set Ω := ⋃ k ∈ S_pkt, {ω | cp.D_pkt_st < (D ω).pktJitter j m.sender
    (fbNum pl la b k (D ω))}
  have hP_pkt : P E_pkt ≤ ENNReal.ofReal ((K_start : ℝ)
      * (2 * esp.pktR_exp.C * Real.exp (-esp.pktR_exp.θ * cp.D_pkt_st))) := by
    refine (measure_biUnion_finset_le S_pkt _).trans ?_
    have h1 : ∀ k ∈ S_pkt, P {ω | cp.D_pkt_st < (D ω).pktJitter j m.sender (fbNum pl la b k (D ω))}
        ≤ ENNReal.ofReal (2 * esp.pktR_exp.C * Real.exp (-esp.pktR_exp.θ * cp.D_pkt_st)) := by
      intro k _
      refine (measure_pktJitter_fbNum_gt_le hD pl la b k cp.D_pkt_st).trans ?_
      refine (mul_le_mul' le_rfl (esp.pktR_exp.bound cp.D_pkt_st cp.hD_pkt_st)).trans ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : S_pkt.card = K_start := by dsimp only [S_pkt]; rw [Int.card_Ico]; omega
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- 4. `NoAncientRev` at `K_start`
  let E_anc : Set Ω := {ω | ¬ NoAncientRev pl la b K_start ps.K_prev (D ω)}
  have hP_anc : P E_anc ≤ ENNReal.ofReal (noAncientRevProb pl esp ps.K_prev) :=
    measure_not_noAncientRev_le hD pl esp htick la b K_start ps.K_prev
      ps.hK_prev_pos ps.hcms_lt ps.hccs_lt ps.hrtt_cs_anc ps.hrtt_jit_anc
  -- 5. `GoodHpjB` (`hp1` on `[tCap b, tCap b + L]`)
  let E_hpj : Set Ω := {ω | ∃ t, pl.tCap b (D ω) ≤ t ∧ t ≤ pl.tCap b (D ω) + L
    ∧ pl.D_hpj_b < backlogM ((D ω).hostPaused j) t}
  have hP_hpj : P E_hpj ≤ ENNReal.ofReal (hpjWindowTail esp.hp1 m_hpj ps.N_ab ps.kmax L
      pl.D_hpj_b) :=
    measure_backlogM_interval_gt_clockSplit_le hD esp.hhp1 (pt := .hostPaused j)
      (by simp [clockSplitParts]) ((measurable_pi_apply j).comp measurable_draw_hostPaused)
      (by rw [esp.hhp1_r, esp.hhp1_l]; exact episodeProcess_hostPaused hD j)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (hD.ae_regular.mono fun ω hd => hd.hostPaused_tame j)
      (measurable_captureAtM f _) (pl.tCap_keepDraw_clockSplit b)
      hL_nn pl.hD_hpj_b hm_hpj ps.hN_ab ps.kmax
  -- 6. Device readiness: pre-`0` `sTrig`, `slotBlock`, and post-`0` `rTrig`
  let S_tr : Finset ℤ := Finset.Ico (-(K_start : ℤ)) 0
  let S_sl : Finset ℤ := Finset.Ico (-(K_start : ℤ) - (M_trig : ℤ) - 1) 0
  let E_rd1 : Set Ω := ⋃ k ∈ S_tr, {ω |
    (D ω).captureAtM f ((pl.sTrig b k (D ω) + 1) * m.devBlockSize none - 1) + pl.τ_can
      < readyAtM f (pl.sTrig b k (D ω)) (D ω)}
  let E_rd2 : Set Ω := ⋃ k ∈ S_sl, ⋃ q : Fin 5, {ω |
    (D ω).captureAtM f ((slotBlock pl b k q (D ω) + 1) * m.devBlockSize none - 1) + pl.τ_can
      < readyAtM f (slotBlock pl b k q (D ω)) (D ω)}
  let E_rd3 : Set Ω := ⋃ i : Fin (pl.K_L + 1), {ω |
    (D ω).captureAtM f ((rTrig pl b (postTrigKt pl.K_L) i.1 (D ω) + 1) * m.devBlockSize none - 1)
        + pl.τ_can
      < readyAtM f (rTrig pl b (postTrigKt pl.K_L) i.1 (D ω)) (D ω)}
  have hrt_nn : 0 ≤ readyAtTail m esp.θd esp.Md pl.τ_can :=
    readyAtTail_nonneg m esp.hsubD.θ_pos (by linarith [esp.hsubD.one_le_M])
  have hP_rd : P (E_rd1 ∪ E_rd2 ∪ E_rd3)
      ≤ ENNReal.ofReal (((K_start + 5 * (K_start + M_trig + 1) + (pl.K_L + 1) : ℕ) : ℝ)
        * readyAtTail m esp.θd esp.Md pl.τ_can) := by
    have h1 : P E_rd1 ≤ ENNReal.ofReal ((K_start : ℝ) * readyAtTail m esp.θd esp.Md pl.τ_can) := by
      refine (measure_biUnion_finset_le S_tr _).trans ?_
      refine (Finset.sum_le_sum fun k _ => measure_readyAtM_clockSplit_gt_le hD esp.hsubD
        (pl.measurable_sTrig b k) (pl.sTrig_keepDraw_clockSplit b k) pl.τ_can).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, show S_tr.card = K_start by
        dsimp only [S_tr]; rw [Int.card_Ico]; omega,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h2 : P E_rd2 ≤ ENNReal.ofReal (((5 * (K_start + M_trig + 1) : ℕ) : ℝ)
        * readyAtTail m esp.θd esp.Md pl.τ_can) := by
      refine (measure_biUnion_finset_le S_sl _).trans ?_
      have hi : ∀ k ∈ S_sl, P (⋃ q : Fin 5, {ω |
          (D ω).captureAtM f ((slotBlock pl b k q (D ω) + 1) * m.devBlockSize none - 1) + pl.τ_can
            < readyAtM f (slotBlock pl b k q (D ω)) (D ω)})
          ≤ ENNReal.ofReal ((5 : ℝ) * readyAtTail m esp.θd esp.Md pl.τ_can) := fun k _ => by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        refine (Finset.sum_le_sum fun q _ => measure_readyAtM_clockSplit_gt_le hD esp.hsubD
          (measurable_slotBlock pl b k q) (slotBlock_keepDraw_clockSplit pl b k q)
          pl.τ_can).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast 5, ← ENNReal.ofReal_mul (by norm_num)]
        exact le_of_eq (congrArg ENNReal.ofReal (by norm_num))
      refine (Finset.sum_le_sum hi).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, show S_sl.card = K_start + M_trig + 1 by
        dsimp only [S_sl]; rw [Int.card_Ico]; omega,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact le_of_eq (congrArg ENNReal.ofReal (by push_cast; ring))
    have h3 : P E_rd3 ≤ ENNReal.ofReal (((pl.K_L + 1 : ℕ) : ℝ)
        * readyAtTail m esp.θd esp.Md pl.τ_can) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => measure_readyAtM_clockSplit_gt_le hD esp.hsubD
        (measurable_rTrig pl b (postTrigKt pl.K_L) i.1)
        (rTrig_keepDraw_clockSplit pl b (postTrigKt pl.K_L) i.1) pl.τ_can).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hrt_nn)
          (mul_nonneg (Nat.cast_nonneg _) hrt_nn),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hrt_nn)
          (mul_nonneg (Nat.cast_nonneg _) hrt_nn)) (mul_nonneg (Nat.cast_nonneg _) hrt_nn)]
    exact le_of_eq (congrArg ENNReal.ofReal (by push_cast; ring))
  -- 7. Coverage a.e. under `hD.ae_regular` and `hD.shaped`
  have hcov : {ω | ¬ GoodPiece1Calm sp ps la b K_start M_trig (D ω)}
      ≤ᵐ[P] E_rxF ∪ E_ownF ∪ E_txR ∪ E_ownR ∪ E_rx0 ∪ E_pkt ∪ E_anc ∪ E_hpj
        ∪ (E_rd1 ∪ E_rd2 ∪ E_rd3) := by
    filter_upwards [hD.ae_regular] with ω hd hnot
    have hsh : (D ω).Shaped f := hD.shaped ω
    by_contra hall
    simp only [Set.mem_union, not_or] at hall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn_rxF, hn_ownF⟩, hn_txR⟩, hn_ownR⟩, hn_rx0⟩, hn_pkt⟩, hn_anc⟩, hn_hpj⟩,
      ⟨hn_rd1, hn_rd2⟩, hn_rd3⟩ := hall
    apply hnot
    have hstep_busy : pl.gridTime b (pl.K_L : ℤ) (D ω) ≤ τ_busy (D ω) + W_busy := by
      have h1 := (pl.gridTime_diff_bounds htick hd b
        (k₁ := -(K_start : ℤ)) (k₂ := (pl.K_L : ℤ)) (by omega)).2
      have hsub : (((pl.K_L : ℤ) - -(K_start : ℤ) : ℤ) : ℝ) = ((K_start + pl.K_L : ℕ) : ℝ) := by
        push_cast; ring
      rw [hsub] at h1; dsimp only [τ_busy, W_busy]; linarith
    have hstep_rev : pl.gridTime b (-(ps.K_prev : ℤ)) (D ω) ≤ τ_rev (D ω) + W_rev := by
      have h1 := (pl.gridTime_diff_bounds htick hd b
        (k₁ := -(K_start : ℤ) - (ps.K_prev : ℤ)) (k₂ := -(ps.K_prev : ℤ)) (by omega)).2
      have hsub : ((-(ps.K_prev : ℤ) - (-(K_start : ℤ) - (ps.K_prev : ℤ)) : ℤ) : ℝ)
          = (K_start : ℝ) := by push_cast; ring
      rw [hsub] at h1; dsimp only [τ_rev, W_rev]; linarith
    refine ⟨fun t ht1 ht2 => ⟨not_le.1 fun hge => hn_rxF ⟨t, ⟨ht1, ht2.trans hstep_busy⟩, hge⟩,
        not_le.1 fun hge => hn_ownF ⟨t, ⟨ht1, ht2.trans hstep_busy⟩, hge⟩⟩,
      ⟨fun t ht1 ht2 => not_lt.1 fun hgt => hn_txR ⟨t, ⟨ht1, ht2.trans hstep_rev⟩, hgt⟩,
        fun t ht1 ht2 => not_lt.1 fun hgt => hn_ownR ⟨t, ⟨ht1, ht2.trans hstep_rev⟩, hgt⟩,
        fun t ht1 ht2 => not_lt.1 fun hgt => hn_rx0 ⟨t, ⟨ht1, ht2.trans hstep_rev⟩, hgt⟩⟩,
      fun k hk1 hk2 => not_lt.1 fun hgt =>
        hn_pkt (Set.mem_biUnion (Finset.mem_Ico.2 ⟨hk1, hk2⟩) hgt),
      by_contra hn_anc,
      fun t ht1 ht2 => not_lt.1 fun hgt => hn_hpj ⟨t, ht1, ht2, hgt⟩,
      fun k hk hdev => hn_rd1 (Set.mem_biUnion hk (by
        change (D ω).captureAtM f ((pl.sTrig b k (D ω) + 1) * m.devBlockSize none - 1) + pl.τ_can
          < readyAtM f (pl.sTrig b k (D ω)) (D ω)
        rw [Draw.captureAtM_eq hd]; exact hdev)),
      fun k hk q ⟨s, hs_lt, hng, hsl, hdev⟩ => by
        have hsb : slotBlock pl b k q (D ω) = s := by
          unfold slotBlock
          rw [slotBlockOpt_eq_some_of_regular pl htick hj hd hsh hs_lt hng hsl]; rfl
        exact hn_rd2 (Set.mem_biUnion hk (Set.mem_iUnion.2 ⟨q, by
          change (D ω).captureAtM f ((slotBlock pl b k q (D ω) + 1) * m.devBlockSize none - 1)
              + pl.τ_can < readyAtM f (slotBlock pl b k q (D ω)) (D ω)
          rw [hsb, Draw.captureAtM_eq hd]; exact hdev⟩)),
      fun i => not_lt.1 fun hgt => hn_rd3 (Set.mem_iUnion.2 ⟨i, hgt⟩)⟩
  -- 8. Union-bound all 9 pieces into `ENNReal.ofReal (goodPiece1CalmExtraProb ...)`.
  have hu : P {ω | ¬ GoodPiece1Calm sp ps la b K_start M_trig (D ω)}
      ≤ P E_rxF + P E_ownF + P E_txR + P E_ownR + P E_rx0 + P E_pkt + P E_anc + P E_hpj
        + P (E_rd1 ∪ E_rd2 ∪ E_rd3) := by
    refine (measure_mono_ae hcov).trans ?_
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add
                ((measure_union_le _ _).trans (add_le_add
                  (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl))
          le_rfl)) le_rfl)
  refine hu.trans ?_
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add hP_rxF hP_ownF) hP_txR) hP_ownR) hP_rx0) hP_pkt) hP_anc) hP_hpj) hP_rd
  refine hsum.trans ?_
  have hn1 : 0 ≤ (1 + f.rxJitterRate j * W_busy) * esp.rxj_exp.C
      * Real.exp (-esp.rxj_exp.θ * sp.W_rx) := by
    have := f.rxJitterRate_nonneg j; have := esp.rxj_exp.hC; positivity
  have hn2 : 0 ≤ (1 + f.jitterRate m.sender j * W_busy) * esp.ownF_exp.C
      * Real.exp (-esp.ownF_exp.θ * sp.W_own_lp) := by
    have := (f.jitterRate_pos m.sender j).le; have := esp.ownF_exp.hC; positivity
  have hn3 : 0 ≤ (1 + f.txJitterRate j * W_rev) * esp.txR_exp.C
      * Real.exp (-esp.txR_exp.θ * cp.D_tx_st) := by
    have := f.txJitterRate_nonneg j; have := esp.txR_exp.hC; positivity
  have hn4 : 0 ≤ (1 + f.jitterRate j m.sender * W_rev) * esp.ownR_exp.C
      * Real.exp (-esp.ownR_exp.θ * cp.D_own_st) := by
    have := (f.jitterRate_pos j m.sender).le; have := esp.ownR_exp.hC; positivity
  have hn5 : 0 ≤ (1 + f.rxJitterRate m.sender * W_rev) * esp.rx0_exp.C
      * Real.exp (-esp.rx0_exp.θ * cp.D_rx_st) := by
    have := f.rxJitterRate_nonneg m.sender; have := esp.rx0_exp.hC; positivity
  have hn6 : 0 ≤ (K_start : ℝ)
      * (2 * esp.pktR_exp.C * Real.exp (-esp.pktR_exp.θ * cp.D_pkt_st)) := by
    have := esp.pktR_exp.hC; positivity
  have hn7 := noAncientRevProb_nonneg_of_p0 ps htick
  have hn8 := hpjWindowTail_nonneg esp.hhp1 m_hpj ps.N_ab ps.kmax L pl.hD_hpj_b
  have hn9 : 0 ≤ ((K_start + 5 * (K_start + M_trig + 1) + (pl.K_L + 1) : ℕ) : ℝ)
      * readyAtTail m esp.θd esp.Md pl.τ_can := mul_nonneg (Nat.cast_nonneg _) hrt_nn
  unfold goodPiece1CalmExtraProb; dsimp only [W_busy, W_rev] at *
  rw [← ENNReal.ofReal_add hn1 hn2,
    ← ENNReal.ofReal_add (by linarith) hn3,
    ← ENNReal.ofReal_add (by linarith) hn4,
    ← ENNReal.ofReal_add (by linarith) hn5,
    ← ENNReal.ofReal_add (by linarith) hn6,
    ← ENNReal.ofReal_add (by linarith) hn7,
    ← ENNReal.ofReal_add (by linarith) hn8,
    ← ENNReal.ofReal_add (by linarith) hn9]

end Piece1Calm

end Unisono.Solutions.Adaptive
