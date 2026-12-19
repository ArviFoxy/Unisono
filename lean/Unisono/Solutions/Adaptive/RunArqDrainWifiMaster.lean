/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWifiBound
public import Unisono.Solutions.Adaptive.ProbeSlot

/-!
# Master Deterministic Wi-Fi / Hybrid / Asymmetric ARQ Conservation Theorems

Assembles the deterministic busy-period conservation inequalities directly on runs of
`adaptiveCodedSolution` from `RunArqDrainWifiBound` and `RunArqDrainCons.arq_backFwd_conservation`:

* **`wifi_arq_core_conservation`:** packages `U`, `W_older`, `E_b`, and `C_bad ⊆ T_clean` (with an
  injective reverse-origin offset map `k'Of : ℤ → ℤ` satisfying `k'Of k < k` and failing clean
  reverse delivery).
* **`wifi_arq_conservation_w1`:** under `GoodRevStorm ∧ GoodRevPkt ∧ NoAncientRev` (used for
  `0 ≤ k_busy < K_max`), applies `rev_kill_cases_w1` to collapse `C_bad` purely onto `EvRevPos`
  with exact **weight 1** on every episode process across `T_pre` and `T_post`.
* **`wifi_arq_conservation_w2`:** without `GoodRevStorm` / `GoodRevPkt` / `NoAncientRev` (used for
  `k_busy ≥ K_max`), splits `C_bad` at `-k_busy` against a single ancient reverse flight
  `k' < -k_busy - M_prev`, giving exact **weight 2** on `T_all \ T_clean`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

section WifiMasterConservation

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- No ancient reverse feedback from strictly before `z_0 - k_busy - K_prev` lands strictly after
`u_{-k_busy} - t34`. -/
def NoAncientRev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b k_busy K_prev : ℕ) (d : Draw H R) : Prop :=
  ∀ k' : ℤ, k' < -(k_busy : ℤ) - (K_prev : ℤ) →
    ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d) →
    d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
      ≤ pl.gridTime b (-(k_busy : ℤ)) d - t34 m p

/-- Helper: under `¬ EvHp0 pl b k d` and `¬ EvRevDiff pl la b (k - 1) d`, a clean tick `k`'s
arrival time `obs(u_k, fbNum k)` lies strictly more than `t34 m p` after any clean arrival from
tick `k - 1` (whenever `obs(u_{k-1}, fbNum (k-1)) > u_k - t34` and `≤ u_k + D_rev`). -/
private theorem adj_clean_fb_sep {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (htick : 0 < p.tick) (hcd_pos : 0 < p.retxCooldown)
    {la : ℕ+} {b : ℕ} {k : ℤ}
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (nhp0 : ¬ EvHp0 pl b k d) (nrdiff : ¬ EvRevDiff pl la b (k - 1) d)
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
  -- Lower bound `obs_k ≥ uk + tx(uk) + split * rtt + own(uk)`.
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
  -- If `obs_p ≤ uk - t34`, done immediately since `uk ≤ obs_k`!
  have huk_le_obs : uk ≤ d.observed f j m.sender uk qk := by
    have htx : 0 ≤ d.txJitter j uk := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hown : 0 ≤ d.jitter j m.sender uk := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    linarith
  by_cases hp_small : d.observed f j m.sender up qp < uk - t34 m p
  · linarith
  · push Not at hp_small
    -- Exact formula for `obs_p` using `hrev_p` and `¬ EvHp0 k`.
    have hlv : d.leaves j up = up := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hrev_p.1,
        add_zero]
    have hrel : d.released j m.sender up = up := by
      unfold Draw.released
      rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender), hrev_p.2.1, add_zero]
    have hsb : GenerativeWorld.backlog (d.mediumStorm j) (d.leaves j up) = 0 := by
      rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j),
        hrev_p.2.2.1]
    have hch : GenerativeWorld.backlog d.channelStorm (d.channelTime f j up) = 0 := by
      unfold Draw.channelTime
      rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
        hrev_p.2.2.2.2]
    set arr_p := d.arrivesAtRx f j m.sender up qp
    set rch_p := d.reaches f j m.sender up qp
    have harr_p_eq : arr_p = up + d.txJitter j up + d.split j m.sender * f.roundTrip j m.sender
        + d.jitter j m.sender up + d.pktJitter j m.sender qp := by
      dsimp only [arr_p, Draw.arrivesAtRx]; rw [hsb, hch, hrel, hlv]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
    have hobs_p_eq : d.observed f j m.sender up qp
        = rch_p + backlogM (d.hostPaused m.sender) rch_p := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    have hhp0_p : backlogM (d.hostPaused m.sender) rch_p = 0 := by
      by_contra hne
      have hpos : 0 < backlogM (d.hostPaused m.sender) rch_p :=
        lt_of_le_of_ne (backlogM_nonneg (hsh.hostPaused_right m.sender) rch_p) (Ne.symm hne)
      have hrch_le : rch_p ≤ uk + pl.D_rev := by linarith
      have ht34_lt : t34 m p < W_fwd_lo pl := by
        have h1 : t34 m p < W_cd m p := by
          unfold t34 W_cd; nlinarith [Real.exp_pos m.clockTolerance]
        exact lt_of_lt_of_le h1 (le_max_right _ _)
      have ht34_nn : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos _).le (by linarith [htick])
      exact nhp0 (exists_backlogM_pos_in_Icc_of_add_gt (hsh.hostPaused_monotone m.sender)
        (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) hpos
        (by linarith [pl.hD_rev]) hrch_le (by linarith))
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
      have h1 : arr_p ≤ rch_p := by change arr_p ≤ arr_p + d.rxJitter m.sender arr_p; linarith
      linarith
    have hdiff_lt : (d.txJitter j up - d.txJitter j uk)
        + (d.jitter j m.sender up - d.jitter j m.sender uk)
        + d.rxJitter m.sender arr_p + d.pktJitter j m.sender qp < pl.tickLo - t34 m p := by
      refine not_le.1 fun hge => nrdiff ⟨hfb_p, arr_p, harr_p_ge, harr_p_le, ?_⟩
      have hk1 : (k - 1) + 1 = k := by ring
      simpa [uk, up, qp, hk1] using hge
    have hrch_p_eq : rch_p = arr_p + d.rxJitter m.sender arr_p := rfl
    linarith

/-- Helper: given an `.audioRetx` send of block `s` at step `n` whose delivery is not lost and
arrives within `pl.D_fwd`, produces the arrival step `n_arr` bringing `s * cfg.capBlock`. -/
private theorem core_hclean_arr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {n l s : ℕ} {msg : Msg H R ℝ}
    (hget : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))))
    (hlane : msg.lane = .audioRetx)
    (hnlost : ¬ d.lost f m.sender j
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l))
    (hobs : d.observed f m.sender j
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l)
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n + pl.D_fwd) :
    let cfg := ToldConfig.ofTold m
    ∃ n_arr orig seq first capRead tgtLat fresh info cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
        (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
      ∧ s * cfg.capBlock ∈ br
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_arr
          ≤ (adaptiveCodedSolution cfg p).eventTime w la n + pl.D_fwd := by
  classical
  let cfg := ToldConfig.ofTold m
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hdel : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
      (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j)
      = some (d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)) := by
    rw [hR.deliver]; unfold Draw.delivery
    change (if d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l) then none else some _) = _
    rw [ite_eq_right hnlost]; rfl
  obtain ⟨msg_in, hmsg_in, hmsg_arr, hmsg_orig, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
  have hneeds : (fecGroup p.fecK (ToldConfig.ofTold m).capBlock (s / (p.fecK : ℕ))).needs
        (s % (p.fecK : ℕ))
      ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender :=
    symbol_needs_held cfg p w la hR.sender hR.first n (List.mem_of_getElem? hget)
  have hauth : (CodedSend.fec (fecGroup p.fecK (ToldConfig.ofTold m).capBlock (s / (p.fecK : ℕ)))
      (s % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender)
      = .fec (fecGroup p.fecK (ToldConfig.ofTold m).capBlock (s / (p.fecK : ℕ)))
          (s % (p.fecK : ℕ)) := by
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  dsimp only at hmsg_cont; dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
  obtain ⟨n_arr, q_arr, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  obtain ⟨br_a, stp_a, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  obtain ⟨-, -, ⟨first, cr, tl, info, hmsg_eq⟩, -⟩ :=
    retx_send_imp_feedback cfg p w la hR.sender hR.passes (List.mem_of_getElem? hget) hlane
  dsimp only at hmsg_eq
  rw [hmsg_dest, hmsg_cont, hmsg_eq] at hat_a
  have hs_br : s * cfg.capBlock ∈ br_a :=
    hbr_a p.fecK cfg.capBlock s hcb_pos (congrArg Prod.snd hmsg_cont)
  exact ⟨n_arr, msg_in.origin, s, first, cr, tl, false, info, _, br_a, stp_a, hat_a, hs_br,
    by linarith⟩

/-- Helper: traces a non-partner paced feedback step `n_b ≤ m_k` back to its receiver timer grid
offset `k' < k`, showing `¬ d.lost`, `u_k - t34 < obs_{k'} ≤ u_k + D_rev`, and failure of clean
reverse delivery at `k'`. -/
private theorem core_bad_tick_spec [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {k : ℤ} {n_fb m_k n_b l_z : ℕ}
    {ep_k ep : ℕ} {miss_k miss : List ℕ} {st_k stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hclean_k : IsCleanTick cp la b k d) (hrev_k : RevEpFree f j d (pl.gridTime b k d))
    (hat_mfb : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j .timer)
    (hget_mfb : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j)[l_z]?
      = some (m.sender, Msg.feedback ep_k miss_k st_k, .raw ∅))
    (hread_mfb : (w.clock j).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
      = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick)
    (hdel_mfb : w.network.deliver j m.sender
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la j m.sender n_fb l_z)
      = some ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
    (hobs_k : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d))
    (hlo_k : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)
    (hhi_k : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + pl.D_rev)
    (hnb_le : n_b ≤ m_k)
    (hwin : (w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k) - 3 * p.tick / 4
        < (w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_b))
    (hat_nb : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_b m.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hnot_same : ¬ (miss = (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_b
          = (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)) :
    ∃ k' : ℤ,
      k' < k
      ∧ fbSent pl la b k' d
      ∧ ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_b
          = d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
      ∧ pl.gridTime b k d - t34 m p
          < d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
      ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ≤ pl.gridTime b k d + pl.D_rev
      ∧ ¬ (RevEpFree f j d (pl.gridTime b k' d)
          ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
              ≤ pl.gridTime b k' d + pl.D_rev) := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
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
    ((pl.measurable_z0 b).add_const k') (fun c' d' => by simp [pl.z0_maskDraw]) hget_fb' hread_k'
  change fbNum pl la b k' d = _ at hnum_fb'
  have hfb_sent' : fbSent pl la b k' d := ⟨toLex (n_fb', l_fb'), hfat_fb'⟩
  have hnlost_k' : ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b
          = d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d) := by
    have hdel' : w.network.deliver j m.sender
        ((adaptiveCodedSolution cfg p).eventTime w la n_fb')
        (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb' l_fb')
        = some ((adaptiveCodedSolution cfg p).eventTime w la n_b) := hdel_fb'
    rw [ht_fb', hR.deliver, ← hnum_fb'] at hdel'
    unfold Draw.delivery at hdel'
    by_cases hl : d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
    · simp only [hl, ↓reduceIte] at hdel'; cases hdel'
    · simp only [hl, ↓reduceIte] at hdel'
      exact ⟨hl, (Option.some.inj hdel').symm⟩
  have hdt_nb : (adaptiveCodedSolution cfg p).eventTime w la m_k
      - (adaptiveCodedSolution cfg p).eventTime w la n_b < t34 m p := by
    have ht := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_le
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht).1
    rw [← hR.clock, ← hR.clock] at hclk
    have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, hexp, one_mul] at h1
    have h2 := mul_lt_mul_of_pos_left (show (w.clock m.sender).read
          ((adaptiveCodedSolution cfg p).eventTime w la m_k)
        - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
        < 3 * p.tick / 4 by linarith) (Real.exp_pos m.clockTolerance)
    unfold t34; linarith
  have hnb_lo : pl.gridTime b k d - t34 m p
      < (adaptiveCodedSolution cfg p).eventTime w la n_b := by linarith
  have hnb_hi : (adaptiveCodedSolution cfg p).eventTime w la n_b ≤ pl.gridTime b k d + pl.D_rev :=
    (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_le).trans hhi_k
  have hk'_ne : k' ≠ k := by
    intro heq
    have hpartner := clean_fb_partner_eq pl su.htick su.hj hR (b := b)
      (z := pl.z0 b d + k) (z' := pl.z0 b d + k) hat_mfb hget_mfb hread_mfb hdel_mfb
      hat_fb' hget_fb' (by rw [hz'_read, ← hz'_eq, heq]) hdel_fb' hnb_le hwin
      ((Draw.timeOfM_eq hd j _).symm ▸ hlo_k) ((Draw.timeOfM_eq hd j _).symm ▸ hhi_k)
      (by
        rw [← Draw.timeOfM_eq hd j _]
        change pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la n_b
        rw [hnlost_k'.2, heq]
        have hobs_ge := observed_ge_split hd j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
        have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
        linarith)
      ((Draw.timeOfM_eq hd j _).symm ▸ hnb_hi) (by omega)
    exact hnot_same ⟨hpartner.2.1 ▸ hmiss_fb', hpartner.2.2.2⟩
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
  have hbad_k' : ¬ (RevEpFree f j d (pl.gridTime b k' d)
      ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ≤ pl.gridTime b k' d + pl.D_rev) := by
    rintro ⟨hrev_p, hobs_p_le⟩
    by_cases hadj : k' = k - 1
    · rw [hadj] at hrev_p hobs_p_le hnlost_k' hfb_sent'
      have hsep_a := adj_clean_fb_sep su.htick su.hcd_pos hd hsh hclean_k.1
        hclean_k.2.2.2.2.2.2.2.2.2.2.2 hfb_sent' hrev_k hrev_p hobs_p_le (hnlost_k'.2 ▸ hnb_hi)
      rw [← hobs_k, ← hnlost_k'.2] at hsep_a; linarith only [hsep_a, hdt_nb]
    · have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k') (k₂ := k) (by omega)).1
      have h2 : (2 : ℝ) ≤ ((k - k' : ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ k - k')
      have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
      have hrev := pl.hrev_lt_tick
      have h34 := pl.h34_lt_tick
      unfold WifiArqPlan.tickLo at hstep; unfold t34 at hnb_lo
      rw [hnlost_k'.2] at hnb_lo; nlinarith
  exact ⟨k', hk'_lt, hfb_sent', hnlost_k'.1, hnlost_k'.2, hnlost_k'.2 ▸ hnb_lo,
    hnlost_k'.2 ▸ hnb_hi, hbad_k'⟩

open Classical in
/-- **Master core Wi-Fi / hybrid / asymmetric ARQ conservation (`wifi_arq_core_conservation`):**
on any run of `adaptiveCodedSolution` where block `b` is not held by `j` at `tCap b + L`,
assuming `readyAtM f b d ≤ capAt(b) + τ_can`, `brings b ≠ []`, `CaptureOrigin`, `GoodRedB`,
`GoodHpjB`, and busy-period bounds `halive_lt` / `halive_ge` for `k_busy`, produces `T_bad ⊆
T_clean` and an injective reverse-origin offset map `k'Of : ℤ → ℤ` (with `k'Of k < k` and failing
clean reverse delivery) such that the exact `arq_backFwd_conservation` inequality holds with `U`,
`W_older`, and `E_b` replaced by their clock-determined event counts. -/
theorem wifi_arq_core_conservation [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hready_b : readyAtM f b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hkept_b : w.source.brings b ≠ [])
    (horig_b : CaptureOrigin m w p.devWin pl.e_orig b)
    (hgood_red : GoodRedB cp b d) (hgood_hpj : GoodHpjB pl b d)
    (halive_lt : (AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)).card < pl.Q_th)
    (halive_ge : ∀ z : ℤ, pl.z0 b d - (k_busy : ℤ) ≤ z → z < pl.z0 b d →
      pl.Q_th ≤ (AliveAt pl w la b d z).card) :
    let T_all := Finset.Ico (-(k_busy : ℤ)) (pl.K_L : ℤ)
    let T_pre := Finset.Ico (-(k_busy : ℤ)) 0
    let T_clean := T_all.filter fun k => IsCleanTick cp la b k d
    let U_ep_norm := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d ∧ EvBlockFwdEp pl s d
    let U_ep_po := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d ∧ EvParityFwdEp pl s d
    let T_hpj_U := T_pre.filter fun k => EvHpjU pl b k d
    let U_jit_sum := ∑ k ∈ T_pre,
      ((Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card
        + if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0)
    let U_dev_sum := ∑ k ∈ T_pre,
      (Finset.univ.filter fun q : Fin 5 => EvUSlotDev pl b k q d).card
    let W_jit_sum := ∑ q ∈ Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJit pl la b q l d).card
    let Eb_jit_card := ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
    ∃ T_bad ⊆ T_clean, ∃ k'Of : ℤ → ℤ,
      Set.InjOn k'Of T_bad
      ∧ (∀ k ∈ T_bad,
          let k' := k'Of k
          k' < k
          ∧ fbSent pl la b k' d
          ∧ ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ∧ pl.gridTime b k d - t34 m p
              < d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
              ≤ pl.gridTime b k d + pl.D_rev
          ∧ ¬ (RevEpFree f j d (pl.gridTime b k' d)
              ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
                  ≤ pl.gridTime b k' d + pl.D_rev))
      ∧ p.arqBatchCap * T_clean.card
          ≤ (pl.Q_th + m.captureBuffer + N_trig_init pl)
            + U_ep_norm.card + U_ep_po.card + 6 * T_hpj_U.card + U_jit_sum + 2 * U_dev_sum
            + W_jit_sum + p.arqBatchCap * T_bad.card
            + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap
                * Eb_jit_card := by
  intro T_all T_pre T_clean U_ep_norm U_ep_po T_hpj_U U_jit_sum U_dev_sum W_jit_sum Eb_jit_card
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  -- 1. Extract the clean feedback witness for every `k ∈ T_clean`.
  have hcl_ex : ∀ k ∈ T_clean,
      RevEpFree f j d (pl.gridTime b k d)
      ∧ ∃ n_fb l_fb m_z ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
          ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l_fb]?
              = some (m.sender, Msg.feedback ep miss stats, .raw ∅)
          ∧ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
              = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d
          ∧ fbNum pl la b k d = numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb
          ∧ w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
              (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
              = some ((adaptiveCodedSolution cfg p).eventTime w la m_z)
          ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_z m.sender
              (.received j (.feedback ep miss stats, cs) br stp)
          ∧ (adaptiveCodedSolution cfg p).eventTime w la m_z
              = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
          ∧ pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la m_z
          ∧ (adaptiveCodedSolution cfg p).eventTime w la m_z ≤ pl.gridTime b k d + pl.D_rev
          ∧ miss = (hostAt cfg p w la n_fb j).missing
          ∧ (0 ≤ k → b ∈ miss)
          ∧ (k < 0 → ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k), s ∈ miss) := fun k hk => by
    have hk_all := (Finset.mem_filter.1 hk).1
    exact cleanTick_clean_trigger_and_fb cp su hB hR htame3 hnot_held halive_ge
      (Finset.mem_Ico.1 hk_all).1 (Finset.mem_Ico.1 hk_all).2 (Finset.mem_filter.1 hk).2
  let nfbOf : ℤ → ℕ := fun k => if h : k ∈ T_clean then (hcl_ex k h).2.choose else 0
  let lfbOf : ℤ → ℕ := fun k => if h : k ∈ T_clean then (hcl_ex k h).2.choose_spec.choose else 0
  let mOf : ℤ → ℕ := fun k =>
    if h : k ∈ T_clean then (hcl_ex k h).2.choose_spec.choose_spec.choose else 0
  have hmOf_spec : ∀ k ∈ T_clean,
      RevEpFree f j d (pl.gridTime b k d)
      ∧ ∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la (nfbOf k) j .timer
          ∧ (sendsAt (adaptiveCodedSolution cfg p) w la (nfbOf k) j)[lfbOf k]?
              = some (m.sender, Msg.feedback ep miss stats, .raw ∅)
          ∧ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la (nfbOf k))
              = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick
          ∧ (adaptiveCodedSolution cfg p).eventTime w la (nfbOf k) = pl.gridTime b k d
          ∧ fbNum pl la b k d
              = numberAt (adaptiveCodedSolution cfg p) w la j m.sender (nfbOf k) (lfbOf k)
          ∧ w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la (nfbOf k))
              (numberAt (adaptiveCodedSolution cfg p) w la j m.sender (nfbOf k) (lfbOf k))
              = some ((adaptiveCodedSolution cfg p).eventTime w la (mOf k))
          ∧ HandlesAt (adaptiveCodedSolution cfg p) w la (mOf k) m.sender
              (.received j (.feedback ep miss stats, cs) br stp)
          ∧ (adaptiveCodedSolution cfg p).eventTime w la (mOf k)
              = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
          ∧ pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la (mOf k)
          ∧ (adaptiveCodedSolution cfg p).eventTime w la (mOf k) ≤ pl.gridTime b k d + pl.D_rev
          ∧ miss = (hostAt cfg p w la (nfbOf k) j).missing
          ∧ (0 ≤ k → b ∈ miss)
          ∧ (k < 0 → ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k), s ∈ miss) := fun k hk => by
    refine ⟨(hcl_ex k hk).1, ?_⟩
    dsimp only [nfbOf, lfbOf, mOf]; rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]
    exact (hcl_ex k hk).2.choose_spec.choose_spec.choose_spec
  -- 2. Strict separation `k₁ < k₂ → read_0(mOf k₂) - read_0(mOf k₁) > 3 * tick / 4`.
  have hsep_k : ∀ k₁ ∈ T_clean, ∀ k₂ ∈ T_clean, k₁ < k₂ →
      3 * p.tick / 4
        < (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k₂))
          - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k₁)) := by
    intro k₁ hk₁ k₂ hk₂ hlt
    obtain ⟨hrev1, _, _, _, _, _, _, _, hget1, hread1, _, _, _, _, hobs1, hlo1, hhi1, -⟩ :=
      hmOf_spec k₁ hk₁
    obtain ⟨hrev2, _, _, _, _, _, _, _, _, _, _, _, _, _, hobs2, hlo2, hhi2, -⟩ := hmOf_spec k₂ hk₂
    have hdt : t34 m p < (adaptiveCodedSolution cfg p).eventTime w la (mOf k₂)
        - (adaptiveCodedSolution cfg p).eventTime w la (mOf k₁) := by
      by_cases hadj : k₂ = k₁ + 1
      · have hk1_eq : k₁ = k₂ - 1 := by omega
        subst hk1_eq
        have hclean2 := (Finset.mem_filter.1 hk₂).2
        have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k₂ - 1) (k₂ := k₂)
          (by omega)).1
        have hsub : ((k₂ - (k₂ - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
        rw [hsub, one_mul] at hstep
        have htk_nn : 0 ≤ pl.tickLo := (mul_pos (Real.exp_pos _) su.htick).le
        have hfb1 : fbSent pl la b (k₂ - 1) d :=
          ⟨toLex (nfbOf (k₂ - 1), lfbOf (k₂ - 1)), (gridFbRule_firstAt hR su.htick su.hj
            ((pl.measurable_z0 b).add_const (k₂ - 1)) (fun c' d' => by simp [pl.z0_maskDraw])
            hget1 hread1).1⟩
        have hsep_a := adj_clean_fb_sep su.htick su.hcd_pos hd hsh hclean2.1
          hclean2.2.2.2.2.2.2.2.2.2.2.2 hfb1 hrev2 hrev1 (hobs1 ▸ hhi1) (by linarith)
        rw [hobs2, hobs1]; exact hsep_a
      · have hge2 : (2 : ℝ) * pl.tickLo ≤ pl.gridTime b k₂ d - pl.gridTime b k₁ d := by
          have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k₁) (k₂ := k₂) (by omega)).1
          have h2 : (2 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (2 : ℤ) ≤ k₂ - k₁)
          have htk_nn : 0 ≤ pl.tickLo := (mul_pos (Real.exp_pos _) su.htick).le
          nlinarith
        have hrev_lt := pl.hrev_lt_tick
        have h34_lt := pl.h34_lt_tick
        unfold WifiArqPlan.tickLo at hge2; unfold t34; linarith
    have ht34_pos : 0 < t34 m p := mul_pos (Real.exp_pos _) (by linarith [su.htick])
    have hle_t : (adaptiveCodedSolution cfg p).eventTime w la (mOf k₁)
        ≤ (adaptiveCodedSolution cfg p).eventTime w la (mOf k₂) := by linarith
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).1
    rw [← hR.clock, ← hR.clock] at hclk
    have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsc := mul_lt_mul_of_pos_left hdt (Real.exp_pos (-m.clockTolerance))
    unfold t34 at hsc; rw [← mul_assoc, hexp, one_mul] at hsc; linarith
  have hmOf_strictMono : ∀ k₁ ∈ T_clean, ∀ k₂ ∈ T_clean, k₁ < k₂ → mOf k₁ < mOf k₂ := by
    intro k₁ hk₁ k₂ hk₂ hlt
    have hsep := hsep_k k₁ hk₁ k₂ hk₂ hlt
    by_contra hge
    have hm := (w.clock m.sender).strictMono.monotone
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge))
    linarith [su.htick]
  have hmOf_inj : Set.InjOn mOf T_clean := fun k₁ hk₁ k₂ hk₂ heq => by
    rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
    · exact absurd heq (ne_of_lt (hmOf_strictMono k₁ hk₁ k₂ hk₂ hlt))
    · exact h
    · exact absurd heq.symm (ne_of_lt (hmOf_strictMono k₂ hk₂ k₁ hk₁ hgt))
  -- 3. Build `C_clean`, `CleanPartner`, `P_rev`, `U`, `W_older`, `E_b`.
  let C_clean : Finset ℕ := T_clean.image mOf
  have hC_card : C_clean.card = T_clean.card := Finset.card_image_of_injOn hmOf_inj
  have hC_fb : ∀ m' ∈ C_clean, ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la m' cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp) := fun m' hm' => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm'
    obtain ⟨-, ep, miss, stats, cs, br, stp, -, -, -, -, -, -, hat, -⟩ := hmOf_spec k hk
    exact ⟨ep, miss, stats, cs, br, stp, hat⟩
  have hC_sep : ∀ m₁ ∈ C_clean, ∀ m₂ ∈ C_clean, m₁ < m₂ →
      3 * p.tick / 4 < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₁) := by
    intro m₁ hm₁ m₂ hm₂ hlt
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hm₁
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.1 hm₂
    have hk_lt : k₁ < k₂ := by
      rcases lt_trichotomy k₁ k₂ with h | rfl | h
      · exact h
      · omega
      · exact absurd (hmOf_strictMono k₂ hk₂ k₁ hk₁ h) (by omega)
    exact hsep_k k₁ hk₁ k₂ hk₂ hk_lt
  let CleanPartner : ℕ → ℕ → Prop := fun m' n =>
    ∃ k ∈ T_clean, mOf k = m'
      ∧ ∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp)
          ∧ miss = (hostAt cfg p w la (nfbOf k) j).missing
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n
              = (adaptiveCodedSolution cfg p).eventTime w la (mOf k)
          ∧ (0 ≤ k → b ∈ miss)
          ∧ (k < 0 → ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k), s ∈ miss)
  let P_rev : ℕ → ℕ → Prop := fun m' n => ¬ CleanPartner m' n
  let m_max : ℕ := C_clean.sup id
  have hm_le_max : ∀ m' ∈ C_clean, m' ≤ m_max := fun m' hm' => Finset.le_sup (f := id) hm'
  let U : Finset ℕ := (Finset.range b).filter fun s =>
    ∃ k ∈ T_clean, ∃ n ≤ mOf k,
      CleanPartner (mOf k) n
      ∧ s ∈ (hostAt cfg p w la (nfbOf k) j).missing
      ∧ ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s
          ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
              - e.2.2.1 ≤ p.maxLat
  let E_b : Finset ℕ := (Finset.range (m_max + 1)).filter fun n_b =>
    ∃ m' ∈ C_clean, ∃ n ≤ m',
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m') - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      ∧ n_b ≤ n
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown
      ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n_b cfg.sender
          ∧ msg.lane = .audioRetx
  let W_older : Finset (ℕ × ℕ) := ((Finset.range (m_max + 1)) ×ˢ (Finset.range b)).filter fun x =>
    let n := x.1; let s := x.2
    (∃ m' ∈ C_clean, n ≤ m' ∧
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m') - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n))
    ∧ ∃ l msg,
        (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∧ msg.lane = .audioRetx
        ∧ (d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)
            ∨ (adaptiveCodedSolution cfg p).eventTime w la n + pl.D_fwd
                < d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
                    (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l))
  -- Clock-reading-to-real-time upper bound helper.
  have hdt_of_read : ∀ n₁ n₂, n₁ ≤ n₂ → ∀ D : ℝ,
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁) ≤ D →
      (adaptiveCodedSolution cfg p).eventTime w la n₂
        - (adaptiveCodedSolution cfg p).eventTime w la n₁ ≤ Real.exp m.clockTolerance * D := by
    intro n₁ n₂ hle D hr
    have ht := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hle
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht).1
    rw [← hR.clock, ← hR.clock] at hclk
    have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, hexp, one_mul] at h1
    have hr' : (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)
        - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁) ≤ D := hr
    have h2 := mul_le_mul_of_nonneg_left hr' (Real.exp_pos m.clockTolerance).le
    linarith
  -- 4. Prove `hPaced_info`, `hEb_cover`, `hclean` for `arq_backFwd_conservation`.
  have hPaced_info : ∀ m' ∈ C_clean, ∀ n ≤ m',
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      arqPaced p (hostAt cfg p w la n cfg.sender) j
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true →
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m') - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) →
      ¬ P_rev m' n →
      ∃ ep miss stats cs br stp n_fb,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
        ∧ miss = (hostAt cfg p w la n_fb j).missing
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n
            - (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ pl.D_rev
        ∧ (∀ s ∈ miss, s < b →
            (∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s
              ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                  - e.2.2.1 ≤ p.maxLat) → s ∈ U)
        ∧ ((b ∈ miss ∧ ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b
              ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                  - e.2.2.1 ≤ p.maxLat)
          ∨ (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap + p.arqBatchCap
              ≤ (miss.toFinset.filter fun s => s < b ∧
                  ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s ∧
                    (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                      - e.2.2.1 ≤ p.maxLat).card) := by
    intro m' hm' n hn_le _ _ _ hnotP
    have hcp : CleanPartner m' n := by
      dsimp only [P_rev] at hnotP; exact not_not.1 hnotP
    have hcp_keep := hcp
    obtain ⟨k, hk, hmk, ep, miss, stats, cs, br, stp, hat_n, hmiss_eq, htn_eq, hpost_b, hpre_a⟩ :=
      hcp
    obtain ⟨-, _, _, _, _, _, _, -, -, -, htnfb, -, -, -, -, hlo_m, hhi_m, -⟩ := hmOf_spec k hk
    have hk_all := (Finset.mem_filter.1 hk).1
    have hclean_k := (Finset.mem_filter.1 hk).2
    refine ⟨ep, miss, stats, cs, br, stp, nfbOf k, hat_n, hmiss_eq, by linarith, ?_, ?_⟩
    · intro s hs_m hs_b hs_c
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_b, k, hk, n, hmk ▸ hn_le,
        hmk ▸ hcp_keep, hmiss_eq ▸ hs_m, hs_c⟩
    · by_cases hk0 : 0 ≤ k
      · left
        refine ⟨hpost_b hk0, ?_⟩
        -- Show `w.source.handed b < eventTime n ≤ pl.tCap b d + L` via `hready_b` + `¬ EvHp0 k`.
        have hfit := gridTime_post_fit pl su.htick (b := b) hd (Finset.mem_Ico.1 hk_all).2
        have htn_hi : (adaptiveCodedSolution cfg p).eventTime w la n ≤ pl.tCap b d + L := by
          linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
        -- `readyAtM f b d < pl.gridTime b k d` (via `capAt((b+2)*bs) < u_{-1} < u_k`).
        have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
          have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
          linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
        have hcap_b2 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.blkLo
            ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
          have hbs := m.devBlockSize_pos none
          have h1 : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
            have : (b + 2) * m.devBlockSize none
                = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
            omega
          have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
            (div_le_div_of_nonneg_right (Nat.cast_le.2 h1) m.rate_pos.le)).1
          have hgap : (m.devBlockSize none : ℝ) / m.rate
              ≤ (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
                - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
            rw [← sub_div, ← Nat.cast_sub h1]
            refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
            have : (b + 2) * m.devBlockSize none
                = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
            omega
          have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
          unfold WifiArqPlan.blkLo Draw.captureAt at *; linarith
        have hum1_gt : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
            < pl.gridTime b (-1) d := by
          unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
          refine hsm_j.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]
          unfold WifiArqPlan.z0; rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
          have hfl := Int.lt_floor_add_one
            (d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick)
          have hlt := (div_lt_iff₀ su.htick).1 hfl
          push_cast; linarith
        have hstep_m1 : pl.tickLo ≤ pl.gridTime b k d - pl.gridTime b (-1) d := by
          have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -1) (k₂ := k) (by omega)).1
          have hge : (1 : ℝ) ≤ ((k - -1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k - -1)
          have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
          nlinarith
        have hrd_lt : readyAtM f b d < pl.gridTime b k d := by
          have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
          linarith [cp.hτ_le_blkLo, pl.hD_trig]
        have hhand_lt : w.source.handed b < (adaptiveCodedSolution cfg p).eventTime w la n := by
          rw [handed_eq_handedAtM hB su.hex hd hsh b]
          change readyAtM f b d + backlogM (d.hostPaused m.sender) (readyAtM f b d)
            < (adaptiveCodedSolution cfg p).eventTime w la n
          by_contra hge; push Not at hge
          have hpos : 0 < backlogM (d.hostPaused m.sender) (readyAtM f b d) := by linarith
          have hsub := backlogM_sub_le (hsh.hostPaused_monotone m.sender)
            (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) hrd_lt.le
          have hpos_uk : 0 < backlogM (d.hostPaused m.sender) (pl.gridTime b k d) := by
            by_cases hgt : pl.gridTime b k d < readyAtM f b d
                + backlogM (d.hostPaused m.sender) (readyAtM f b d)
            · linarith
            · have ht34_pos : 0 < t34 m p :=
                mul_pos (Real.exp_pos m.clockTolerance) (by linarith [su.htick])
              have hrd_lt_34 : readyAtM f b d < pl.gridTime b k d - t34 m p := by
                have h34 := pl.h34_lt_tick
                unfold WifiArqPlan.tickLo at hstep_m1; unfold t34
                linarith [cp.hτ_le_blkLo, pl.hD_trig]
              have hsub2 := backlogM_sub_le (hsh.hostPaused_monotone m.sender)
                (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) hrd_lt_34.le
              have ht34_le : t34 m p ≤ W_fwd_lo pl := by
                have h1 : t34 m p ≤ W_cd m p := by
                  unfold t34 W_cd
                  nlinarith [Real.exp_pos m.clockTolerance, su.hcd_pos]
                exact h1.trans (le_max_right _ _)
              have hpos34 : 0 < backlogM (d.hostPaused m.sender) (pl.gridTime b k d - t34 m p) := by
                linarith
              have hev : EvHp0 pl b k d :=
                ⟨pl.gridTime b k d - t34 m p, by linarith, by linarith [pl.hD_rev], hpos34⟩
              exact absurd hev hclean_k.1
          have hnn_wf : 0 ≤ W_fwd_lo pl := le_trans (add_nonneg pl.hD_trig
            (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)))
            (le_max_left _ _)
          exact hclean_k.1 ⟨pl.gridTime b k d, by linarith, by linarith [pl.hD_rev], hpos_uk⟩
        exact b_mem_cache_fresh_at pl su.hcap hB hR hkept_b horig_b hhand_lt htn_hi
      · right
        have hk_neg : k < 0 := not_le.1 hk0
        have hge := halive_ge (pl.z0 b d + k) (by have := (Finset.mem_Ico.1 hk_all).1; omega)
          (by omega)
        have hsub : AliveAt pl w la b d (pl.z0 b d + k)
            ⊆ miss.toFinset.filter fun s => s < b ∧
                ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s ∧
                  (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                    - e.2.2.1 ≤ p.maxLat := by
          intro s hs
          have hs_miss := hpre_a hk_neg s hs
          simp only [AliveAt, Finset.mem_filter, Finset.mem_range] at hs
          refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs_miss, hs.1, ?_⟩
          have huz_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = pl.gridTime b k d :=
            rfl
          rw [huz_eq] at hs
          exact hs.2.2.2.2.2 n (by linarith) (by linarith)
        exact hge.trans (Finset.card_le_card hsub)
  have hEb_cover : ∀ n,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      (onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
        ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      (∃ m' ∈ C_clean, n ≤ m' ∧
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m') - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) →
      ∃ n_b ∈ E_b,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown := by
    intro n hfb hbc ⟨m', hm', hn_le, hwin⟩
    rcases hbc with hcd | ⟨msg, hsend⟩
    · obtain ⟨n_b, hnb_lt, msg, hsend, hlane, hdt⟩ := onRetxCooldown_imp_retx_sent su hcd
      have hnb_rng : n_b < m_max + 1 := by have := hm_le_max m' hm'; omega
      refine ⟨n_b, Finset.mem_filter.2 ⟨Finset.mem_range.2 hnb_rng, m', hm', n, hn_le, hwin,
        hnb_lt.le, hdt, msg, hsend, hlane⟩, ?_, hdt⟩
      exact (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_lt.le)
    · obtain ⟨ep, miss, stats, cs, br, stp, hat⟩ := hfb
      have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
      have hn_rng : n < m_max + 1 := by have := hm_le_max m' hm'; omega
      refine ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn_rng, m', hm', n, hn_le, hwin,
        le_rfl, by linarith [su.hcd_pos], msg, hsend, hlane⟩, le_rfl, by linarith [su.hcd_pos]⟩
  have hclean : ∀ n, ∀ s ∈ U, (n, s) ∉ W_older →
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      (∃ m' ∈ C_clean, n ≤ m' ∧
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m') - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) →
      (∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      ∃ n_arr orig seq first capRead tgtLat fresh info cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
          (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
        ∧ s * cfg.capBlock ∈ br
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_arr
            ≤ (adaptiveCodedSolution cfg p).eventTime w la n + pl.D_fwd := by
    intro n s hsU hnotW ⟨ep, miss, stats, cs, br, stp, hat⟩ ⟨m', hm', hn_le, hwin⟩ ⟨msg, hsend⟩
    have hs_lt : s < b := Finset.mem_range.1 (Finset.mem_filter.1 hsU).1
    have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
    obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
    have hn_rng : n < m_max + 1 := by have := hm_le_max m' hm'; omega
    have hok : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)
        ∧ d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)
          ≤ (adaptiveCodedSolution cfg p).eventTime w la n + pl.D_fwd := by
      by_contra hbad
      have hbad' : d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)
          ∨ (adaptiveCodedSolution cfg p).eventTime w la n + pl.D_fwd
              < d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l) := by
        by_cases h1 : d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)
        · exact Or.inl h1
        · exact Or.inr (not_le.1 fun h2 => hbad ⟨h1, h2⟩)
      exact hnotW (Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 hn_rng, Finset.mem_range.2 hs_lt⟩,
        ⟨m', hm', hn_le, hwin⟩, l, msg, hget, hlane, hbad'⟩)
    exact core_hclean_arr pl hR hget hlane hok.1 hok.2
  -- 5. Invoke `arq_backFwd_conservation`!
  have hclk_hi : ∀ t₁ t₂, t₁ ≤ t₂ → (w.clock cfg.sender).read t₂ - (w.clock cfg.sender).read t₁
      ≤ Real.exp m.clockTolerance * (t₂ - t₁) := fun t₁ t₂ hle => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle).2
    rw [← hR.clock, ← hR.clock] at this; exact this
  obtain ⟨C_bad, hCbad_sub, hCbad_spec, hcons⟩ := arq_backFwd_conservation cfg p su.htick
    su.hpace_win hcb_pos w la su.hj su.hmsg_retx su.hfr_retx su.hcap_big
    (Real.exp_pos m.clockTolerance).le hclk_hi pl.hcd_cover hC_fb hC_sep hPaced_info hEb_cover
    hclean
  -- 6. Bound `U.card`, `W_older.card`, and `E_b.card` via `core_U/W/Eb_card_bound`!
  have hU_le : U.card ≤ (pl.Q_th + m.captureBuffer + N_trig_init pl)
      + U_ep_norm.card + U_ep_po.card + 6 * T_hpj_U.card + U_jit_sum + 2 * U_dev_sum := by
    refine core_U_card_bound cp su hB hR halive_lt (Finset.filter_subset _ _)
      (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨-, k, -, n, -, -, -, e, he, he1, -⟩ := Finset.mem_filter.1 hs
      exact he1 ▸ mem_sender_cache_imp_kept cfg p w la hR.sender n e he
    · obtain ⟨hs_rng, k, hk, n, -, hcp, hs_miss, hs_cache⟩ := Finset.mem_filter.1 hs
      obtain ⟨k', hk', hmk', _, _, _, _, _, _, _, _, htn_eq, -⟩ := hcp
      have hk_eq : k' = k := hmOf_inj hk' hk hmk'
      subst k'
      obtain ⟨-, _, _, _, _, _, _, -, -, -, htnfb, -, -, -, -, hlo_m, -, -⟩ := hmOf_spec k hk
      have hfb_time : (adaptiveCodedSolution cfg p).eventTime w la (nfbOf k)
          = d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) :=
        htnfb.trans (Draw.timeOfM_eq hd j _)
      have hz'_ge : pl.z0 b d - (k_busy : ℤ) ≤ pl.z0 b d + k := by
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).1; omega
      exact mem_U_cases pl su.htick su.hj su.hj_rem hR hz'_ge hfb_time
        (by rw [htn_eq]; exact (Draw.timeOfM_eq hd j _).symm ▸ hlo_m)
        (Finset.mem_range.1 hs_rng) hs_miss hs_cache
  have hW_le : W_older.card ≤ W_jit_sum := by
    refine core_W_card_bound pl su hR fun x hx => ?_
    obtain ⟨hx_prod, ⟨m', hm', hn_le, hwin⟩, hrest⟩ := Finset.mem_filter.1 hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm'
    obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hlo_m, hhi_m, -⟩ := hmOf_spec k hk
    have hk_all := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1
    have hclean_k := (Finset.mem_filter.1 hk).2
    have hdt_n := hdt_of_read x.1 (mOf k) hn_le (3 * p.tick / 4) (by linarith)
    have htn_lo_k : pl.gridTime b k d - t34 m p
        ≤ (adaptiveCodedSolution cfg p).eventTime w la x.1 := by unfold t34; linarith
    have htn_hi_k : (adaptiveCodedSolution cfg p).eventTime w la x.1
        ≤ pl.gridTime b k d + pl.D_rev :=
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn_le).trans hhi_m
    have huk_lo : pl.gridTime b (-(k_busy : ℤ)) d ≤ pl.gridTime b k d := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -(k_busy : ℤ)) (k₂ := k)
        hk_all.1).1
      have hnn : 0 ≤ ((k - -(k_busy : ℤ) : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - -(k_busy : ℤ)))
          (mul_pos (Real.exp_pos _) su.htick).le
      linarith
    have huk_hi : pl.gridTime b k d ≤ pl.gridTime b ((pl.K_L : ℤ) - 1) d := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := (pl.K_L : ℤ) - 1)
        (by omega)).1
      have hnn : 0 ≤ (((pl.K_L : ℤ) - 1 - k : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (pl.K_L : ℤ) - 1 - k))
          (mul_pos (Real.exp_pos _) su.htick).le
      linarith
    have ht34_le_wf : t34 m p ≤ W_fwd_lo pl := by
      have h1 : t34 m p ≤ W_cd m p := by
        unfold t34 W_cd; nlinarith [Real.exp_pos m.clockTolerance, su.hcd_pos]
      exact h1.trans (le_max_right _ _)
    have hfep_n : FwdEpFree f j d ((adaptiveCodedSolution cfg p).eventTime w la x.1) := by
      by_contra hnf
      rcases not_fwdEpFree_imp_ev cp su.hj hd hsh htame3 (by linarith) htn_hi_k hnf with
        e1 | e2 | e3 | e4 | e5
      · exact hclean_k.1 e1
      · exact hclean_k.2.1 e2
      · exact hclean_k.2.2.1 e3
      · exact hclean_k.2.2.2.1 e4
      · exact hclean_k.2.2.2.2.1 e5
    have hhpj_n : ∀ t, (adaptiveCodedSolution cfg p).eventTime w la x.1 ≤ t →
        t ≤ (adaptiveCodedSolution cfg p).eventTime w la x.1 + pl.D_fwd →
        backlogM (d.hostPaused j) t = 0 := fun t ht1 ht2 =>
      le_antisymm (not_lt.1 fun hpos => hclean_k.2.2.2.2.2.2.1 ⟨t, by
        have : t34 m p ≤ W_hpj_lo cp := le_trans (by linarith [cp.B_st_nonneg]) (le_max_right _ _)
        linarith, by linarith, hpos⟩) (backlogM_nonneg (hsh.hostPaused_right j) t)
    exact ⟨Finset.mem_range.1 (Finset.mem_product.1 hx_prod).2, by linarith, by linarith, hfep_n,
      hhpj_n, hrest⟩
  have hEb_le : E_b.card ≤ Eb_jit_card := by
    refine core_Eb_card_bound cp su hR hnot_held hgood_red hgood_hpj fun n_b hnb => ?_
    obtain ⟨-, m', hm', n, hn_le, hwin, hnb_le, hcd_dt, msg, hsend, hlane⟩ :=
      Finset.mem_filter.1 hnb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm'
    obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hlo_m, hhi_m, -⟩ := hmOf_spec k hk
    have hk_all := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1
    have hclean_k := (Finset.mem_filter.1 hk).2
    have hhand_le := (retx_send_imp_feedback cfg p w la hR.sender hR.passes hsend hlane).2.1
    have htcap_le : pl.tCap b d ≤ (adaptiveCodedSolution cfg p).eventTime w la n_b := by
      have h1 : pl.tCap b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) := by
        unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
        have hsm_d : StrictMono (d.deviceReading f none) :=
          clockAdvance_strictMono (hd.device_continuous none)
        refine hsm_d.le_iff_le.1 ?_; rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
        have hidx : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
          have hbs := m.devBlockSize_pos none
          have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
            ring
          omega
        linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
      have h2 := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rw [sub_self, mul_zero, add_zero] at h2
      have h3 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ w.source.handed b := by
        rw [hR.handed b]; exact h2.trans (readyAtM_le hsh b)
      linarith
    have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_all.2
    have hnb_hi : (adaptiveCodedSolution cfg p).eventTime w la n_b ≤ pl.gridTime b k d + pl.D_rev :=
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (hnb_le.trans hn_le)).trans
        hhi_m
    have hdt_nb := hdt_of_read n_b (mOf k) (hnb_le.trans hn_le) (p.retxCooldown + 3 * p.tick / 4)
      (by linarith)
    have hfep_nb : FwdEpFree f j d ((adaptiveCodedSolution cfg p).eventTime w la n_b) := by
      by_contra hnf
      have hwcd_le : W_cd m p ≤ W_fwd_lo pl := le_max_right _ _
      rcases not_fwdEpFree_imp_ev cp su.hj hd hsh htame3 (by unfold W_cd at *; linarith) hnb_hi
          hnf with e1 | e2 | e3 | e4 | e5
      · exact hclean_k.1 e1
      · exact hclean_k.2.1 e2
      · exact hclean_k.2.2.1 e3
      · exact hclean_k.2.2.2.1 e4
      · exact hclean_k.2.2.2.2.1 e5
    exact ⟨htcap_le, by linarith, hfep_nb, msg, hsend, hlane⟩
  -- 7. Pull `C_bad ⊆ C_clean` back to `T_bad ⊆ T_clean` and build injective `k'Of : ℤ → ℤ`.
  let T_bad : Finset ℤ := T_clean.filter fun k => mOf k ∈ C_bad
  have hTbad_sub : T_bad ⊆ T_clean := Finset.filter_subset _ _
  have hTbad_card : T_bad.card = C_bad.card := by
    have heq_img : T_bad.image mOf = C_bad := by
      ext m'; simp only [Finset.mem_image, T_bad, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨-, hkm⟩, rfl⟩; exact hkm
      · intro hm'
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hCbad_sub hm')
        exact ⟨k, ⟨hk, hm'⟩, rfl⟩
    rw [← heq_img]
    exact (Finset.card_image_of_injOn (hmOf_inj.mono hTbad_sub)).symm
  have hbad_ex : ∀ k ∈ T_bad, ∃ n_b ≤ mOf k,
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k))
          - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
      ∧ ∃ k' : ℤ,
          k' < k
          ∧ fbSent pl la b k' d
          ∧ ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b
              = d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ∧ pl.gridTime b k d - t34 m p
              < d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
              ≤ pl.gridTime b k d + pl.D_rev
          ∧ ¬ (RevEpFree f j d (pl.gridTime b k' d)
              ∧ d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
                  ≤ pl.gridTime b k' d + pl.D_rev) := by
    intro k hk_bad
    have hk := (Finset.mem_filter.1 hk_bad).1
    have hmk_bad := (Finset.mem_filter.1 hk_bad).2
    obtain ⟨n_b, hnb_le, hwin, ⟨ep, miss, stats, cs, br, stp, hat_nb⟩, -, hnot_cp⟩ :=
      hCbad_spec (mOf k) hmk_bad
    obtain ⟨hrev_k, ep_k, miss_k, st_k, cs_k, br_k, stp_k, hat_mfb, hget_mfb, hread_mfb, htmfb, -,
      hdel_mfb, -, hobs_k, hlo_k, hhi_k, hmiss_k, hpost_k, hpre_k⟩ := hmOf_spec k hk
    have hclean_k := (Finset.mem_filter.1 hk).2
    have hnot_same : ¬ (miss = (hostAt cfg p w la (nfbOf k) j).missing
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b
            = (adaptiveCodedSolution cfg p).eventTime w la (mOf k)) := by
      rintro ⟨hmiss_eq', ht_eq'⟩
      exact hnot_cp ⟨k, hk, rfl, ep, miss, stats, cs, br, stp, hat_nb, hmiss_eq', ht_eq',
        fun h0 => by rw [hmiss_eq', ← hmiss_k]; exact hpost_k h0,
        fun hlt s hs => by rw [hmiss_eq', ← hmiss_k]; exact hpre_k hlt s hs⟩
    exact ⟨n_b, hnb_le, hwin, core_bad_tick_spec cp su hR hclean_k hrev_k hat_mfb hget_mfb
      hread_mfb hdel_mfb hobs_k hlo_k hhi_k hnb_le hwin hat_nb hnot_same⟩
  let nBad : ℤ → ℕ := fun k => if h : k ∈ T_bad then (hbad_ex k h).choose else 0
  let k'Of : ℤ → ℤ := fun k =>
    if h : k ∈ T_bad then (hbad_ex k h).choose_spec.2.2.choose else 0
  have hk'_spec : ∀ k ∈ T_bad,
      nBad k ≤ mOf k
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k))
          - 3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nBad k))
      ∧ k'Of k < k
      ∧ fbSent pl la b (k'Of k) d
      ∧ ¬ d.lost f j m.sender (pl.gridTime b (k'Of k) d) (fbNum pl la b (k'Of k) d)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la (nBad k)
          = d.observed f j m.sender (pl.gridTime b (k'Of k) d) (fbNum pl la b (k'Of k) d)
      ∧ pl.gridTime b k d - t34 m p
          < d.observed f j m.sender (pl.gridTime b (k'Of k) d) (fbNum pl la b (k'Of k) d)
      ∧ d.observed f j m.sender (pl.gridTime b (k'Of k) d) (fbNum pl la b (k'Of k) d)
          ≤ pl.gridTime b k d + pl.D_rev
      ∧ ¬ (RevEpFree f j d (pl.gridTime b (k'Of k) d)
          ∧ d.observed f j m.sender (pl.gridTime b (k'Of k) d) (fbNum pl la b (k'Of k) d)
              ≤ pl.gridTime b (k'Of k) d + pl.D_rev) := fun k hk => by
    dsimp only [nBad, k'Of]; rw [dite_eq_left hk, dite_eq_left hk]
    obtain ⟨h1, h2, hrest⟩ := (hbad_ex k hk).choose_spec
    exact ⟨h1, h2, hrest.choose_spec⟩
  -- `k'Of` is injective on `T_bad`: `k₁ < k₂` implies `eventTime (nBad k₁) < eventTime (nBad k₂)`.
  have hk'_inj : Set.InjOn k'Of T_bad := fun k₁ hk₁ k₂ hk₂ heq => by
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ hk₂ k₁ hk₁ heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hsep := hsep_k k₁ (hTbad_sub hk₁) k₂ (hTbad_sub hk₂) hlt
    have hs1 := hk'_spec k₁ hk₁
    have hs2 := hk'_spec k₂ hk₂
    have hr1 : (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nBad k₁))
        ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k₁)) :=
      (w.clock m.sender).strictMono.monotone
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hs1.1)
    have hr_lt : (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nBad k₁))
        < (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nBad k₂)) := by
      have hwin2 : (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k₂))
            - 3 * p.tick / 4
          < (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nBad k₂)) :=
        hs2.2.1
      linarith only [hsep, hr1, hwin2]
    have ht_lt : (adaptiveCodedSolution cfg p).eventTime w la (nBad k₁)
        < (adaptiveCodedSolution cfg p).eventTime w la (nBad k₂) :=
      (w.clock m.sender).strictMono.lt_iff_lt.1 hr_lt
    rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1, heq] at ht_lt
    exact lt_irrefl _ ht_lt
  refine ⟨T_bad, hTbad_sub, k'Of, hk'_inj, fun k hk => ?_, ?_⟩
  · obtain ⟨-, -, h1, hfb, h2, -, h3, h4, h5⟩ := hk'_spec k hk
    exact ⟨h1, hfb, h2, h3, h4, h5⟩
  · rw [hC_card, ← hTbad_card] at hcons
    have hEb_mul := Nat.mul_le_mul_left
      ((Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap) hEb_le
    omega

open Classical in
/-- **Weight-1 Wi-Fi / hybrid / asymmetric conservation (`wifi_arq_conservation_w1`):**
used for `0 ≤ k_busy < K_max` under `GoodRevStorm`, `GoodRevPkt`, and `NoAncientRev`.
Applies `rev_kill_cases_w1` to collapse `T_bad` purely onto `EvRevPos` (with at most 3 boundary
ticks), achieving **exact weight 1** on every episode process across `T_pre` and `T_post`. -/
theorem wifi_arq_conservation_w1 [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy K_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hready_b : readyAtM f b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hkept_b : w.source.brings b ≠ [])
    (horig_b : CaptureOrigin m w p.devWin pl.e_orig b)
    (hgood_red : GoodRedB cp b d) (hgood_hpj : GoodHpjB pl b d)
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(k_busy : ℤ) - (K_prev : ℤ)) d) (pl.tCap b d + L) d)
    (hpkt : GoodRevPkt cp la b (-(k_busy : ℤ) - (K_prev : ℤ)) (pl.K_L : ℤ) d)
    (hno_anc : NoAncientRev pl la b k_busy K_prev d)
    (halive_lt : (AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)).card < pl.Q_th)
    (halive_ge : ∀ z : ℤ, pl.z0 b d - (k_busy : ℤ) ≤ z → z < pl.z0 b d →
      pl.Q_th ≤ (AliveAt pl w la b d z).card) :
    let T_all := Finset.Ico (-(k_busy : ℤ)) (pl.K_L : ℤ)
    let T_pre := Finset.Ico (-(k_busy : ℤ)) 0
    let U_ep_norm := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d ∧ EvBlockFwdEp pl s d
    let U_ep_po := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d ∧ EvParityFwdEp pl s d
    let T_hpj_U := T_pre.filter fun k => EvHpjU pl b k d
    let U_jit_sum := ∑ k ∈ T_pre,
      ((Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card
        + if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0)
    let U_dev_sum := ∑ k ∈ T_pre,
      (Finset.univ.filter fun q : Fin 5 => EvUSlotDev pl b k q d).card
    let W_jit_sum := ∑ q ∈ Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJit pl la b q l d).card
    let Eb_jit_card := ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
    p.arqBatchCap * (k_busy + pl.K_L)
      ≤ (pl.Q_th + m.captureBuffer + N_trig_init pl + 3 * p.arqBatchCap)
        + U_ep_norm.card + U_ep_po.card + 6 * T_hpj_U.card + U_jit_sum + 2 * U_dev_sum
        + W_jit_sum
        + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap * Eb_jit_card
        + p.arqBatchCap * (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card
        + p.arqBatchCap * (T_all.filter fun k => EvRevPos cp la b k d).card := by
  intro T_all T_pre U_ep_norm U_ep_po T_hpj_U U_jit_sum U_dev_sum W_jit_sum Eb_jit_card
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨T_bad, hTbad_sub, k'Of, hk'_inj, hk'_spec, hcons⟩ := wifi_arq_core_conservation cp su hB
    hR htame3 hnot_held hready_b hkept_b horig_b hgood_red hgood_hpj halive_lt halive_ge
  -- Every `k ∈ T_bad` has `k'Of k ∈ [-(k_busy : ℤ) - 3, pl.K_L)` and `EvRevPos cp la b (k'Of k) d`.
  have hsub_pos : T_bad.image k'Of ⊆ Finset.Ico (-(k_busy : ℤ) - 3) (-(k_busy : ℤ))
      ∪ T_all.filter fun k' => EvRevPos cp la b k' d := by
    intro k' hk'
    obtain ⟨k, hk_bad, rfl⟩ := Finset.mem_image.1 hk'
    have hk_cl := hTbad_sub hk_bad
    have hk_all := Finset.mem_Ico.1 (Finset.mem_filter.1 hk_cl).1
    have hclean_k := (Finset.mem_filter.1 hk_cl).2
    obtain ⟨hk'_lt, hfb_sent', hnlost, hobs_gt, hobs_le, hbad⟩ := hk'_spec k hk_bad
    have hk'_lo : -(k_busy : ℤ) - (K_prev : ℤ) ≤ k'Of k := by
      by_contra hlt; push Not at hlt
      have hanc := hno_anc (k'Of k) hlt hnlost
      have huk_ge : pl.gridTime b (-(k_busy : ℤ)) d ≤ pl.gridTime b k d := by
        have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -(k_busy : ℤ)) (k₂ := k)
          hk_all.1).1
        have hnn : 0 ≤ ((k - -(k_busy : ℤ) : ℤ) : ℝ) * pl.tickLo :=
          mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - -(k_busy : ℤ)))
            (mul_pos (Real.exp_pos _) su.htick).le
        linarith
      linarith
    have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_all.2
    have hu_end : pl.gridTime b k d + pl.D_rev ≤ pl.tCap b d + L := by
      linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    set z' : ℤ := pl.z0 b d + k'Of k
    have hz'_sub : z' - pl.z0 b d = k'Of k := by dsimp only [z']; ring
    have huz'_eq : d.timeOf f j ((z' : ℝ) * p.tick) = pl.gridTime b (k'Of k) d := by
      unfold WifiArqPlan.gridTime; exact (Draw.timeOfM_eq hd j _).symm
    rcases rev_kill_cases_w1 cp su.htick su.hj hd hsh htame3 hstorm hpkt hk_all.1 hk_all.2 hu_end
        (z' := z') (by omega) (by omega) (by rw [huz'_eq, hz'_sub]; exact hnlost)
        (by rw [huz'_eq, hz'_sub]; exact hobs_gt) (by rw [huz'_eq, hz'_sub]; exact hobs_le)
        (by rw [huz'_eq, hz'_sub]; exact hbad) with c1 | c2 | c3 | c4
    · obtain ⟨t, ht1, ht2, hpos⟩ := c1
      have ht34_le : t34 m p ≤ W_fwd_lo pl := by
        have h1 : t34 m p ≤ W_cd m p := by
          unfold t34 W_cd; nlinarith [Real.exp_pos m.clockTolerance, su.hcd_pos]
        exact h1.trans (le_max_right _ _)
      exact absurd ⟨t, by linarith, ht2, hpos⟩ hclean_k.1
    · obtain ⟨t, ht1, ht2, hpos⟩ := c2
      have h1 : t34 m p + cp.B_st ≤ W_rev3_lo cp := le_max_right _ _
      exact absurd ⟨t, by linarith, by linarith [(f.roundTrip_pos m.sender m.sender).le], hpos⟩
        hclean_k.2.2.2.2.1
    · obtain ⟨t, ht1, ht2, hpos⟩ := c3
      have h1 : t34 m p + cp.B_st ≤ W_hpj_lo cp := le_max_right _ _
      exact absurd ⟨t, by linarith, by linarith [pl.hD_rev, pl.hD_fwd], hpos⟩
        hclean_k.2.2.2.2.2.2.1
    · obtain ⟨hlo3, hhi3, -, hpos_ev⟩ := c4
      by_cases hge0 : -(k_busy : ℤ) ≤ k'Of k
      · refine Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hge0, by omega⟩, ?_⟩)
        rw [huz'_eq, hz'_sub] at hpos_ev; exact ⟨hfb_sent', hpos_ev⟩
      · exact Finset.mem_union_left _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  have hTbad_le : T_bad.card ≤ 3 + (T_all.filter fun k => EvRevPos cp la b k d).card := by
    rw [← Finset.card_image_of_injOn hk'_inj]
    have h1 := (Finset.card_le_card hsub_pos).trans (Finset.card_union_le _ _)
    have h2 : (Finset.Ico (-(k_busy : ℤ) - 3) (-(k_busy : ℤ))).card = 3 := by
      rw [Int.card_Ico]; omega
    omega
  have hTall_card : T_all.card = k_busy + pl.K_L := by
    dsimp only [T_all]; rw [Int.card_Ico]; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := T_all)
    (p := fun k => IsCleanTick cp la b k d)
  have hmul_bad := Nat.mul_le_mul_left p.arqBatchCap hTbad_le
  rw [mul_add] at hmul_bad
  rw [hTall_card] at hsplit
  have hmul_sp := congrArg (p.arqBatchCap * ·) hsplit
  rw [mul_add] at hmul_sp
  dsimp only [T_all, T_pre, U_ep_norm, U_ep_po, T_hpj_U, U_jit_sum, U_dev_sum, W_jit_sum,
    Eb_jit_card] at *
  omega

open Classical in
/-- **Weight-2 Wi-Fi / hybrid / asymmetric conservation (`wifi_arq_conservation_w2`):**
used for `k_busy ≥ K_max` with **zero** `GoodRevStorm`, `GoodRevPkt`, or `NoAncientRev`
hypotheses! For any ancient-count threshold `M_prev : ℕ`, EITHER a single ancient reverse flight
from `k' < -k_busy - M_prev` lands strictly after `u_{-k_busy} - t34`, OR the exact **weight-2**
conservation inequality holds. -/
theorem wifi_arq_conservation_w2 [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy M_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hready_b : readyAtM f b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hkept_b : w.source.brings b ≠ [])
    (horig_b : CaptureOrigin m w p.devWin pl.e_orig b)
    (hgood_red : GoodRedB cp b d) (hgood_hpj : GoodHpjB pl b d)
    (halive_lt : (AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)).card < pl.Q_th)
    (halive_ge : ∀ z : ℤ, pl.z0 b d - (k_busy : ℤ) ≤ z → z < pl.z0 b d →
      pl.Q_th ≤ (AliveAt pl w la b d z).card) :
    let T_all := Finset.Ico (-(k_busy : ℤ)) (pl.K_L : ℤ)
    let T_pre := Finset.Ico (-(k_busy : ℤ)) 0
    let U_ep_norm := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d ∧ EvBlockFwdEp pl s d
    let U_ep_po := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d ∧ EvParityFwdEp pl s d
    let T_hpj_U := T_pre.filter fun k => EvHpjU pl b k d
    let U_jit_sum := ∑ k ∈ T_pre,
      ((Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card
        + if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0)
    let U_dev_sum := ∑ k ∈ T_pre,
      (Finset.univ.filter fun q : Fin 5 => EvUSlotDev pl b k q d).card
    let W_jit_sum := ∑ q ∈ Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJit pl la b q l d).card
    let Eb_jit_card := ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
    (∃ k' : ℤ, k' < -(k_busy : ℤ) - (M_prev : ℤ)
        ∧ ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
        ∧ pl.gridTime b (-(k_busy : ℤ)) d - t34 m p
            < d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d))
      ∨ p.arqBatchCap * (k_busy + pl.K_L)
          ≤ (pl.Q_th + m.captureBuffer + N_trig_init pl + p.arqBatchCap * M_prev)
            + U_ep_norm.card + U_ep_po.card + 6 * T_hpj_U.card + U_jit_sum + 2 * U_dev_sum
            + W_jit_sum
            + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap * Eb_jit_card
            + 2 * p.arqBatchCap * (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card := by
  intro T_all T_pre U_ep_norm U_ep_po T_hpj_U U_jit_sum U_dev_sum W_jit_sum Eb_jit_card
  have hd := hR.regular
  obtain ⟨T_bad, hTbad_sub, k'Of, hk'_inj, hk'_spec, hcons⟩ := wifi_arq_core_conservation cp su hB
    hR htame3 hnot_held hready_b hkept_b horig_b hgood_red hgood_hpj halive_lt halive_ge
  let T_bad_in := T_bad.filter fun k => -(k_busy : ℤ) ≤ k'Of k
  let T_bad_prev := T_bad.filter fun k => ¬ (-(k_busy : ℤ) ≤ k'Of k)
  by_cases hanc : ∃ k ∈ T_bad_prev, k'Of k < -(k_busy : ℤ) - (M_prev : ℤ)
  · left
    obtain ⟨k, hk_prev, hk'_lt⟩ := hanc
    have hk_bad := (Finset.mem_filter.1 hk_prev).1
    have hk_all := Finset.mem_Ico.1 (Finset.mem_filter.1 (hTbad_sub hk_bad)).1
    obtain ⟨-, -, hnlost, hobs_gt, -⟩ := hk'_spec k hk_bad
    have huk_ge : pl.gridTime b (-(k_busy : ℤ)) d ≤ pl.gridTime b k d := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -(k_busy : ℤ)) (k₂ := k)
        hk_all.1).1
      have hnn : 0 ≤ ((k - -(k_busy : ℤ) : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - -(k_busy : ℤ)))
          (mul_pos (Real.exp_pos _) su.htick).le
      linarith
    exact ⟨k'Of k, hk'_lt, hnlost, by linarith⟩
  · right
    push Not at hanc
    -- 1. `T_bad_prev.card ≤ M_prev` by injection into `Ico (-k_busy - M_prev) (-k_busy)`.
    have hprev_le : T_bad_prev.card ≤ M_prev := by
      rw [← Finset.card_image_of_injOn (hk'_inj.mono (Finset.filter_subset _ _))]
      have hsub : T_bad_prev.image k'Of
          ⊆ Finset.Ico (-(k_busy : ℤ) - (M_prev : ℤ)) (-(k_busy : ℤ)) := by
        intro k' hk'; obtain ⟨k, hkp, rfl⟩ := Finset.mem_image.1 hk'
        exact Finset.mem_Ico.2 ⟨hanc k hkp, not_le.1 (Finset.mem_filter.1 hkp).2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
    -- 2. `T_bad_in.card ≤ (T_all.filter (¬ IsCleanTick)).card`: any clean `k' ∈ T_all`
    --    satisfies `RevEpFree u_{k'} ∧ obs_{k'} ≤ u_{k'} + D_rev`, contradicting `hbad`.
    have hin_le : T_bad_in.card ≤ (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card := by
      rw [← Finset.card_image_of_injOn (hk'_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun k' hk' => ?_
      obtain ⟨k, hki, rfl⟩ := Finset.mem_image.1 hk'
      have hk_bad := (Finset.mem_filter.1 hki).1
      have hk'_ge := (Finset.mem_filter.1 hki).2
      have hk_all := Finset.mem_Ico.1 (Finset.mem_filter.1 (hTbad_sub hk_bad)).1
      obtain ⟨hk'_lt, -, -, -, -, hbad⟩ := hk'_spec k hk_bad
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hk'_ge, by omega⟩, fun hcl' => ?_⟩
      obtain ⟨hrev', _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hobs_eq', -, hhi', -⟩ :=
        cleanTick_clean_trigger_and_fb cp su hB hR htame3 hnot_held halive_ge hk'_ge (by omega) hcl'
      exact hbad ⟨hrev', hobs_eq' ▸ hhi'⟩
    have hTbad_sp : T_bad_in.card + T_bad_prev.card = T_bad.card :=
      Finset.card_filter_add_card_filter_not (s := T_bad) (p := fun k => -(k_busy : ℤ) ≤ k'Of k)
    have hTall_card : T_all.card = k_busy + pl.K_L := by
      dsimp only [T_all]; rw [Int.card_Ico]; omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := T_all)
      (p := fun k => IsCleanTick cp la b k d)
    rw [hTall_card] at hsplit
    have hmul_sp := congrArg (p.arqBatchCap * ·) hsplit
    rw [mul_add] at hmul_sp
    have hmul_bad : p.arqBatchCap * T_bad.card
        ≤ p.arqBatchCap * (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card
          + p.arqBatchCap * M_prev := by
      calc p.arqBatchCap * T_bad.card
          = p.arqBatchCap * (T_bad_in.card + T_bad_prev.card) := by rw [hTbad_sp]
        _ = p.arqBatchCap * T_bad_in.card + p.arqBatchCap * T_bad_prev.card := mul_add _ _ _
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hin_le) (Nat.mul_le_mul_left _ hprev_le)
    have h2eq : 2 * p.arqBatchCap * (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card
        = p.arqBatchCap * (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card
          + p.arqBatchCap * (T_all.filter fun k => ¬ IsCleanTick cp la b k d).card := by ring
    dsimp only [T_all, T_pre, U_ep_norm, U_ep_po, T_hpj_U, U_jit_sum, U_dev_sum, W_jit_sum,
      Eb_jit_card] at *
    omega

end WifiMasterConservation

end Unisono.Solutions.Adaptive
