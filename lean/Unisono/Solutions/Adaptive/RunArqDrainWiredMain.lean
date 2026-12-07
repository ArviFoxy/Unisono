/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWiredBudget

/-!
# Unconditional 1-Tier & 2-Tier Wired ARQ Delivery Bounds on `adaptiveCodedSolutionOfTold`

Closes the end-to-end wired delivery probability bound directly on the unmodified executable
algorithm `adaptiveCodedSolutionOfTold`:

* **Section 1 — Deterministic Good-Draw Assembly (`wiredArqGood_of_not_bad`):**
  - Shows that on any regular shaped draw with `Builds`, `RunOfDraw`, `WiredPairClean`,
    `orig_b`, `can_b`, `d ∉ wiredArqNonOutBad`, and the three forward-outage good conditions
    (`¬ O_jump`, `¬ O_trig`, `¬ O_old`), `WiredArqGood pl w la b d` holds.
  - Also shows that under `can_b`, `can_trig`, and `¬ O_jump`, `O_trig` forces
    `Δ_trig(pl) < backlogM (d.outage m.sender j) (readyAtM f b d)` via `backlogM_gt_of_no_jump`.
* **Section 2 — Fresh-Path Decomposition, Outage Bounds & 1-Tier / 2-Tier Master Theorems:**
  - `WiredFreshParams`: fresh-path and capture-origin tuning bundle.
  - `measure_wired_out0Dirty_le`, `measure_wiredArqTrig_inter_outJump_le`,
    `measure_wiredArqTrig_inter_outOld_le`.
  - `streaming_algo_block_not_held_wired_1tier_uncond_le`: unconditional 1-tier wired delivery
    bound for arbitrary `N_t ≥ 1, k_trig ≥ 1`.
  - `streaming_algo_block_not_held_wired_2tier_uncond_le`: unconditional 2-tier wired delivery
    bound intersecting two plans `pl₁, pl₂` across the forward-outage cross-term via
    `measure_outage_gt_inter_past_active_le`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Deterministic Implication `wiredArqGood_of_not_bad` -/

section DetImplication

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Forward trigger outage-duration gap `Δ_trig(pl) = exp(-tol) * (k_trig * bs / rate) - τ`. -/
def WiredArqPlan.deltaTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) : ℝ :=
  Real.exp (-m.clockTolerance) * (((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate) - pl.τ

/-- From `d ∉ canSendSoonBad f pl.τ bud.Bp_can s`, deduce `CanSendSoon` at block `s`. -/
private theorem canSendSoon_of_not_bad {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hsh : d.Shaped f) (hnodup : (ToldConfig.ofTold m).remotes.Nodup)
    (la : ℕ+) {s : ℕ} (hnot : d ∉ canSendSoonBad f pl.τ bud.Bp_can s) :
    CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d s := by
  simp only [canSendSoonBad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
  obtain ⟨hreadyM, hpM⟩ := hnot
  rw [Draw.captureAtM_eq hd] at hreadyM hpM
  rw [valueAfter_eq (hsh.hostPaused_right m.sender _),
    valueAfter_eq (hsh.hostPaused_right m.sender _)] at hpM
  have hge : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d := by
    have := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rwa [sub_self, mul_zero, add_zero] at this
  have hbk_le := backlog_le_window_of_mem (hsh.hostPaused_monotone m.sender) hge hreadyM
  rw [← backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    at hpM
  exact canSendSoon_of_good hB hex hd hsh p hnodup la j bud.hmsg_can bud.hfr_can bud.hkeep_fit
    bud.hN_can hreadyM (hbk_le.trans hpM)

/-- Deterministic reverse-delay closure for `prev_rev_ok m'` from `¬ wiredBadPrevRev0` and
`¬ wiredBadPrevRevSucc`. -/
private theorem wired_prevRev_ok_of_not_bad [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hsh : d.Shaped f) (hclean : WiredPairClean f j d)
    (hnot0 : d ∉ wiredBadPrevRev0 pl sp bud la b)
    (hnotS : d ∉ wiredBadPrevRevSucc pl sp bud la b) :
    ∀ m' : ℕ,
      let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' - ((m' + 1 : ℕ) : ℤ))
      let q := r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d
      let um := pl.gridTime b (-((m' + 1 : ℕ) : ℤ)) d
      (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
      d.observed f j m.sender um q - um - d.split j m.sender * f.roundTrip j m.sender
        ≤ pl.prevRevSlack m' := by
  intro m'
  set cfg := ToldConfig.ofTold m
  have hsp_nn := (hsh.split_mem j m.sender).1.le
  have hsp_le := (hsh.split_mem j m.sender).2.le
  have hrtt := (f.roundTrip_pos j m.sender).le
  cases m' with
  | zero =>
    intro r q u0 hfat
    have hr_eq : r = gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-1)) := rfl
    have hu0_eq : u0 = pl.gridTime b (-1) d := by simp [u0]
    unfold wiredBadPrevRev0 at hnot0
    simp only [Set.mem_union, not_or] at hnot0
    obtain ⟨⟨⟨⟨⟨⟨⟨h_hpj, h_lpR⟩, h_outR⟩, h_hp0⟩, h_hp0_i⟩, h_tx⟩, h_op⟩, h_rx⟩ := hnot0
    have hhpj0 : GenerativeWorld.backlog (d.hostPaused j) u0 = 0 := by
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hu0_eq]
      exact le_antisymm (not_lt.1 fun h => h_hpj h)
        (backlogM_nonneg (hsh.hostPaused_right j) _)
    have hlpR0 : GenerativeWorld.backlog (d.linkPaused j m.sender) u0 = 0 := by
      rw [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender), hu0_eq]
      exact le_antisymm (not_lt.1 fun h => h_lpR h)
        (backlogM_nonneg (hsh.linkPaused_right j m.sender) _)
    have houtR0 : GenerativeWorld.backlog (d.outage j m.sender) u0 = 0 := by
      rw [backlog_eq_backlogM (hsh.outage_monotone j m.sender)
        (hsh.outage_right j m.sender), hu0_eq]
      exact le_antisymm (not_lt.1 fun h => h_outR h)
        (backlogM_nonneg (hsh.outage_right j m.sender) _)
    have hhp00 : GenerativeWorld.backlog (d.hostPaused m.sender) u0 = 0 := by
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
        hu0_eq]
      exact le_antisymm (not_lt.1 fun h => h_hp0 h)
        (backlogM_nonneg (hsh.hostPaused_right m.sender) _)
    have hhp0_flat : d.hostPaused m.sender (u0 + (f.roundTrip j m.sender + pl.prevRevSlack 0))
        = d.hostPaused m.sender u0 := by
      have hle : d.hostPaused m.sender (u0 + (f.roundTrip j m.sender + pl.prevRevSlack 0))
          - d.hostPaused m.sender u0 ≤ 0 := by
        have h' : valueAfter (d.hostPaused m.sender)
              (pl.gridTime b (-1) d + (f.roundTrip j m.sender + pl.prevRevSlack 0))
            - valueAfter (d.hostPaused m.sender) (pl.gridTime b (-1) d) ≤ 0 :=
          not_lt.1 fun h => h_hp0_i h
        rw [← hu0_eq, valueAfter_eq (hsh.hostPaused_right m.sender _),
          valueAfter_eq (hsh.hostPaused_right m.sender _)] at h'
        exact h'
      have hD0 : 0 ≤ pl.prevRevSlack 0 := by
        linarith [bud.hb_tx_p0, bud.hb_op_p0, bud.hb_rx_p0, bud.hsum_p0]
      linarith [hsh.hostPaused_monotone m.sender (show u0 ≤ u0 + (f.roundTrip j m.sender
        + pl.prevRevSlack 0) by linarith)]
    have htx_le : d.txJitter j u0 ≤ bud.b_tx_p0 := by
      by_contra hgt; push Not at hgt
      rw [hu0_eq] at hgt
      exact h_tx ((mem_redrawnSupSet_iff le_rfl (hsh.txJitterCount_monotone j)
        (hsh.txJitterCount_right j)).2 ⟨pl.gridTime b (-1) d, ⟨le_rfl, by linarith⟩, hgt⟩)
    have hop_le : d.jitter j m.sender u0 + d.pktJitter j m.sender q ≤ bud.b_op_p0 := by
      by_contra hgt; push Not at hgt
      rw [hu0_eq] at hgt
      exact h_op ⟨by rwa [← hr_eq], by rwa [← hr_eq]⟩
    have hlv : d.leaves j u0 = u0 := by unfold Draw.leaves; rw [hhpj0, add_zero]
    have hrel : d.released j m.sender u0 = u0 := by unfold Draw.released; rw [hlv, hlpR0, add_zero]
    have harr_eq : d.arrivesAtRx f j m.sender u0 q
        = u0 + d.split j m.sender * f.roundTrip j m.sender
        + d.txJitter j u0 + d.jitter j m.sender u0 + d.pktJitter j m.sender q := by
      unfold Draw.arrivesAtRx; dsimp only
      rw [hlv, hrel, hclean.scR, hclean.ccR, hclean.sjfR, hclean.cjfR]
      simp only [zero_mul, ite_self, add_zero, one_mul]; ring
    have harr_ge : u0 ≤ d.arrivesAtRx f j m.sender u0 q := by
      rw [harr_eq]; nlinarith only [hsp_nn, hrtt, hclean.txj_nn u0, hclean.ownR_nn u0,
        hclean.pktR_nn q]
    have harr_le : d.arrivesAtRx f j m.sender u0 q
        ≤ u0 + (f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0) := by
      rw [harr_eq]; nlinarith only [hsp_le, hrtt, htx_le, hop_le]
    have hrx_le : d.rxJitter m.sender (d.arrivesAtRx f j m.sender u0 q) ≤ bud.b_rx_p0 := by
      by_contra hgt; push Not at hgt
      have hW : 0 ≤ f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0 := by
        linarith [bud.hb_tx_p0, bud.hb_op_p0]
      exact h_rx ((mem_redrawnSupSet_iff hW (hsh.rxJitterCount_monotone m.sender)
        (hsh.rxJitterCount_right m.sender)).2 ⟨_, ⟨hu0_eq ▸ harr_ge, hu0_eq ▸ harr_le⟩, hgt⟩)
    have hrch_eq : d.reaches f j m.sender u0 q
        = u0 + d.split j m.sender * f.roundTrip j m.sender
          + d.txJitter j u0 + d.jitter j m.sender u0 + d.pktJitter j m.sender q
          + d.rxJitter m.sender (d.arrivesAtRx f j m.sender u0 q) :=
      congrArg (· + d.rxJitter m.sender _) harr_eq
    have hrch_ge : u0 ≤ d.reaches f j m.sender u0 q := by
      unfold Draw.reaches; linarith [harr_ge, hclean.rx0_nn (d.arrivesAtRx f j m.sender u0 q)]
    have hrch_le : d.reaches f j m.sender u0 q
        ≤ u0 + (f.roundTrip j m.sender + pl.prevRevSlack 0) := by
      rw [hrch_eq]; nlinarith only [hsp_le, hrtt, htx_le, hop_le, hrx_le, bud.hsum_p0]
    have hhp0_r := backlog_zero_on_Icc (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) hrch_ge hrch_le hhp00 hhp0_flat
    unfold Draw.observed; rw [hhp0_r, add_zero, hrch_eq]
    linarith only [htx_le, hop_le, hrx_le, bud.hsum_p0]
  | succ n =>
    intro r q un hfat
    set D1 := pl.prevRevSlack 1
    set tk := Real.exp (-m.clockTolerance) * p.tick
    set Dn := D1 + tk * (n : ℝ)
    have hDn_eq : pl.prevRevSlack (n + 1) = Dn := by
      dsimp only [Dn, D1, tk, WiredArqPlan.prevRevSlack]; push_cast; ring
    have hDn_nn : 0 ≤ Dn := add_nonneg bud.hD1_nn (mul_nonneg bud.htk_pos.le (Nat.cast_nonneg n))
    have hnot_n : d ∉ _ := fun h => hnotS (Set.mem_iUnion.2 ⟨n, h⟩)
    simp only [Set.mem_union, not_or] at hnot_n
    obtain ⟨⟨⟨⟨⟨⟨⟨h_hpj, ⟨h_lp1, h_lp2⟩⟩, ⟨_, _⟩⟩, ⟨h_hp01, h_hp02⟩⟩,
      h_tx⟩, h_own⟩, h_pkt⟩, h_rx⟩ := hnot_n
    have hhpj_le : GenerativeWorld.backlog (d.hostPaused j) un ≤ bud.c_hpj * Dn := by
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      exact not_lt.1 fun h => h_hpj h
    have hlv_ge : un ≤ d.leaves j un := by
      unfold Draw.leaves; linarith [backlog_nonneg (d.hostPaused j) un]
    have hlv_le : d.leaves j un ≤ un + bud.c_hpj * Dn := by unfold Draw.leaves; linarith
    have hlp_le : GenerativeWorld.backlog (d.linkPaused j m.sender) (d.leaves j un)
        ≤ bud.c_lp * Dn := by
      have hb := backlog_le_window_of_mem (hsh.linkPaused_monotone j m.sender) hlv_ge hlv_le
      have h1 : GenerativeWorld.backlog (d.linkPaused j m.sender) un ≤ bud.c_lp / 2 * Dn := by
        rw [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
          (hsh.linkPaused_right j m.sender)]
        exact not_lt.1 fun h => h_lp1 h
      have h2 : valueAfter (d.linkPaused j m.sender) (un + bud.c_hpj * Dn)
          - valueAfter (d.linkPaused j m.sender) un ≤ bud.c_lp / 2 * Dn :=
        not_lt.1 fun h => h_lp2 h
      rw [valueAfter_eq (hsh.linkPaused_right j m.sender _),
        valueAfter_eq (hsh.linkPaused_right j m.sender _)] at h2
      linarith
    have hrel_ge : un ≤ d.released j m.sender un := by
      unfold Draw.released
      linarith [hlv_ge, backlog_nonneg (d.linkPaused j m.sender) (d.leaves j un)]
    have hrel_le : d.released j m.sender un ≤ un + (bud.c_hpj + bud.c_lp) * Dn := by
      unfold Draw.released; linarith
    have htx_le : d.txJitter j (d.leaves j un) ≤ bud.c_tx * Dn := by
      by_contra hgt; push Not at hgt
      exact h_tx ((mem_redrawnSupSet_iff (mul_nonneg bud.hc_hpj.le hDn_nn)
        (hsh.txJitterCount_monotone j) (hsh.txJitterCount_right j)).2
        ⟨d.leaves j un, ⟨hlv_ge, hlv_le⟩, hgt⟩)
    have hown_le : d.jitter j m.sender (d.released j m.sender un) ≤ bud.c_own * Dn := by
      by_contra hgt; push Not at hgt
      exact h_own ((mem_redrawnSupSet_iff (mul_nonneg (by linarith [bud.hc_hpj, bud.hc_lp]) hDn_nn)
        (hsh.jitterCount_monotone j m.sender) (hsh.jitterCount_right j m.sender)).2
        ⟨d.released j m.sender un, ⟨hrel_ge, hrel_le⟩, hgt⟩)
    have hpkt_le : d.pktJitter j m.sender q ≤ bud.c_pkt * Dn := by
      by_contra hgt; push Not at hgt
      obtain ⟨t, ht⟩ := hfat
      have hfn : (fun d' => pl.z0 b d' - ((n + 1 + 1 : ℕ) : ℤ))
          = (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ))) := by
        funext d'; push_cast; ring
      have ht' : d ∈ (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ)))).firstAt
          (adaptiveCodedSolution cfg p) m f la t := by
        simpa only [r, hfn] using ht
      apply h_pkt
      refine ⟨t, Set.mem_univ _, ht', ?_⟩
      change bud.c_pkt * Dn < d.pktJitter j m.sender
        (sentBefore (adaptiveCodedSolution cfg p) m f la t d (j, m.sender))
      have hnq := SendRule.number_eq ht
      have hq_eq : q = sentBefore (adaptiveCodedSolution cfg p) m f la t d (j, m.sender) := hnq
      rwa [← hq_eq]
    have harr_eq : d.arrivesAtRx f j m.sender un q = d.released j m.sender un
        + d.txJitter j (d.leaves j un) + d.split j m.sender * f.roundTrip j m.sender
        + d.jitter j m.sender (d.released j m.sender un) + d.pktJitter j m.sender q := by
      unfold Draw.arrivesAtRx; dsimp only
      rw [hclean.scR, hclean.ccR, hclean.sjfR, hclean.cjfR]
      simp only [zero_mul, ite_self, add_zero, one_mul]
    have harr_ge : un ≤ d.arrivesAtRx f j m.sender un q := by
      rw [harr_eq]
      nlinarith only [hrel_ge, hsp_nn, hrtt, hclean.txj_nn (d.leaves j un),
        hclean.ownR_nn (d.released j m.sender un), hclean.pktR_nn q]
    have hcout_nn : 0 ≤ bud.c_out * Dn := mul_nonneg bud.hc_out.le hDn_nn
    have harr_le : d.arrivesAtRx f j m.sender un q
        ≤ un + (f.roundTrip j m.sender
            + (bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt) * Dn) := by
      rw [harr_eq]; nlinarith only [hrel_le, hcout_nn, htx_le, hsp_le, hrtt, hown_le, hpkt_le]
    have hrx_le : d.rxJitter m.sender (d.arrivesAtRx f j m.sender un q) ≤ bud.c_rx * Dn := by
      by_contra hgt; push Not at hgt
      have hW : 0 ≤ f.roundTrip j m.sender
          + (bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt) * Dn :=
        add_nonneg hrtt (mul_nonneg (by linarith [bud.hc_hpj, bud.hc_lp, bud.hc_out, bud.hc_tx,
          bud.hc_own, bud.hc_pkt]) hDn_nn)
      exact h_rx ((mem_redrawnSupSet_iff hW (hsh.rxJitterCount_monotone m.sender)
        (hsh.rxJitterCount_right m.sender)).2 ⟨_, ⟨harr_ge, harr_le⟩, hgt⟩)
    have hrch_ge : un ≤ d.reaches f j m.sender un q := by
      unfold Draw.reaches; linarith [harr_ge, hclean.rx0_nn (d.arrivesAtRx f j m.sender un q)]
    have hrch_le : d.reaches f j m.sender un q
        ≤ un + (f.roundTrip j m.sender
            + (bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt + bud.c_rx)
              * Dn) := by
      unfold Draw.reaches; nlinarith only [harr_le, hrx_le]
    have hhp0_le : GenerativeWorld.backlog (d.hostPaused m.sender) (d.reaches f j m.sender un q)
        ≤ bud.c_hp0 * Dn := by
      have hb := backlog_le_window_of_mem (hsh.hostPaused_monotone m.sender) hrch_ge hrch_le
      have h1 : GenerativeWorld.backlog (d.hostPaused m.sender) un ≤ bud.c_hp0 / 2 * Dn := by
        rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender)
          (hsh.hostPaused_right m.sender)]
        exact not_lt.1 fun h => h_hp01 h
      have h2 : valueAfter (d.hostPaused m.sender) (un + (f.roundTrip j m.sender
            + (bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt + bud.c_rx)
              * Dn)) - valueAfter (d.hostPaused m.sender) un ≤ bud.c_hp0 / 2 * Dn :=
        not_lt.1 fun h => h_hp02 h
      rw [valueAfter_eq (hsh.hostPaused_right m.sender _),
        valueAfter_eq (hsh.hostPaused_right m.sender _)] at h2
      linarith
    rw [hDn_eq]
    unfold Draw.observed
    have hsum_Dn : (bud.c_hpj + bud.c_lp) * Dn + bud.c_out * Dn + bud.c_tx * Dn
        + bud.c_own * Dn + bud.c_pkt * Dn + bud.c_rx * Dn + bud.c_hp0 * Dn ≤ Dn := by
      nlinarith only [bud.hc_sum, hDn_nn]
    have hrch_bd : d.reaches f j m.sender un q
        ≤ un + d.split j m.sender * f.roundTrip j m.sender
          + (bud.c_hpj + bud.c_lp) * Dn + bud.c_out * Dn + bud.c_tx * Dn
          + bud.c_own * Dn + bud.c_pkt * Dn + bud.c_rx * Dn := by
      unfold Draw.reaches
      have := congrArg (· + d.rxJitter m.sender (d.arrivesAtRx f j m.sender un q)) harr_eq
      linarith only [this, hrel_le, hcout_nn, htx_le, hown_le, hpkt_le, hrx_le]
    linarith only [hrch_bd, hhp0_le, hsum_Dn]

/-- Deterministic closure for `old_ok` from `¬ wiredBadOldNonOut` and zero past forward outage. -/
private theorem wired_old_ok_of_not_bad [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (hbatch_pos : 0 < p.arqBatchCap)
    (hclean : WiredPairClean f j d)
    (hcan_b : CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d b)
    (hnot_old : d ∉ wiredBadOldNonOut pl sp bud la b)
    (hout_old : pl.M_abs < b →
      ∀ t ∈ Set.Icc (readyAtM f b d - pl.gHiOld) (readyAtM f b d - pl.gLoOld),
        GenerativeWorld.backlog (d.outage m.sender j) t = 0) :
    pl.M_abs < b →
      GenerativeWorld.backlog (d.hostPaused m.sender) (pl.oldCut b d) = 0
      ∧ GenerativeWorld.backlog (d.linkPaused m.sender j) (pl.oldCut b d) = 0
      ∧ (∀ t ∈ Set.Icc (readyAtM f b d - pl.gHiOld) (readyAtM f b d - pl.gLoOld),
          GenerativeWorld.backlog (d.outage m.sender j) t = 0)
      ∧ ∀ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
          CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d s
          ∧ ((∃ t, d ∈ (handoverRule f p j s).firstAt
                (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) →
            d.dropped m.sender j (handoverNumber f p la j s d) = false
            ∧ d.txJitter m.sender (d.leaves m.sender (w.source.handed s))
              + d.jitter m.sender j (d.released m.sender j (w.source.handed s))
              + d.pktJitter m.sender j (handoverNumber f p la j s d)
              + d.rxJitter j (d.arrivesAtRx f m.sender j (w.source.handed s)
                  (handoverNumber f p la j s d)) ≤ pl.B_old_jit) := by
  intro hM
  have hd := hR.regular; have hsh := hR.shaped
  have hgHi_nn : 0 ≤ pl.gHiOld := by
    unfold WiredArqPlan.gHiOld
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
      pl.hτ
  unfold wiredBadOldNonOut at hnot_old
  simp only [hM, ↓reduceIte, Set.mem_union, not_or] at hnot_old
  obtain ⟨⟨⟨⟨⟨h_hp, h_lp⟩, h_s⟩, h_tx⟩, h_own⟩, h_rx⟩ := hnot_old
  have hhp0 : GenerativeWorld.backlog (d.hostPaused m.sender) (pl.oldCut b d) = 0 := by
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    exact le_antisymm (not_lt.1 h_hp) (backlogM_nonneg (hsh.hostPaused_right m.sender) _)
  have hlp0 : GenerativeWorld.backlog (d.linkPaused m.sender j) (pl.oldCut b d) = 0 := by
    rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
      (hsh.linkPaused_right m.sender j)]
    exact le_antisymm (not_lt.1 h_lp) (backlogM_nonneg (hsh.linkPaused_right m.sender j) _)
  refine ⟨hhp0, hlp0, hout_old hM, fun s hs => ?_⟩
  have hnot_si : d ∉ canSendSoonBad f pl.τ bud.Bp_can s
      ∪ ((handoverRule f p j s).message
          (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
          m f la (handoverRule_decided f p j s)).sentIn Set.univ
            {z : ℝ × Bool | z.2 = true ∨ bud.b_pkt_old < z.1} :=
    fun h => h_s (Set.mem_iUnion₂.2 ⟨s, hs, h⟩)
  simp only [Set.mem_union, not_or] at hnot_si
  have hcan_s := canSendSoon_of_not_bad bud hB hex hd hsh hnodup la hnot_si.1
  refine ⟨hcan_s, fun ⟨t, ht⟩ => ?_⟩
  have hdrop_pkt : d.dropped m.sender j (handoverNumber f p la j s d) = false
      ∧ d.pktJitter m.sender j (handoverNumber f p la j s d) ≤ bud.b_pkt_old := by
    have hn_sent : ¬ (d.dropped m.sender j (handoverNumber f p la j s d) = true
        ∨ bud.b_pkt_old < d.pktJitter m.sender j (handoverNumber f p la j s d)) := by
      intro hor; apply hnot_si.2
      refine ⟨t, Set.mem_univ _, ht, ?_⟩
      change d.dropped m.sender j (sentBefore _ m f la t d (m.sender, j)) = true
        ∨ bud.b_pkt_old < d.pktJitter m.sender j (sentBefore _ m f la t d (m.sender, j))
      rwa [← handoverNumber_eq ht]
    push Not at hn_sent
    exact ⟨Bool.eq_false_iff.2 hn_sent.1, hn_sent.2⟩
  -- Locate `leaves s`, `released s`, and `arrivesAtRx s` inside `[t0 - gHiOld, t0]`.
  obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.1 hs
  have hbs := m.devBlockSize_pos none
  have hready_s_le : readyAtM f s d ≤ pl.oldCut b d := by
    have hle_i : (s + 1) * m.devBlockSize none - 1 ≤ (b - pl.M_abs) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).1
    have hpos : 0 ≤ Real.exp (-m.clockTolerance)
        * ((((b - pl.M_abs) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right
        (Nat.cast_le.2 hle_i) m.rate_pos.le))
    have hcs1 := hcan_s.1
    unfold WiredArqPlan.oldCut; rw [Draw.captureAtM_eq hd]; unfold Draw.captureAt at *
    linarith
  have hhand_s : w.source.handed s = d.leaves m.sender (readyAtM f s d) := by
    rw [hR.handed s]; unfold Draw.handedAtM Draw.leaves readyAtM; dsimp only
    rw [GenerativeWorld.backlogM_eq (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) (GenerativeWorld.isBacklog_backlog
        (hd.hostPaused_tame m.sender) (hsh.hostPaused_monotone m.sender) _)]
  have hlv_s_le : d.leaves m.sender (w.source.handed s) ≤ pl.oldCut b d := by
    have hlv_cut : d.leaves m.sender (pl.oldCut b d) = pl.oldCut b d := by
      unfold Draw.leaves; rw [hhp0, add_zero]
    rw [hhand_s]
    exact (leaves_mono hsh m.sender
      ((leaves_mono hsh m.sender hready_s_le).trans_eq hlv_cut)).trans_eq hlv_cut
  have hrel_s_le : d.released m.sender j (w.source.handed s) ≤ pl.oldCut b d := by
    have hrel_cut : d.released m.sender j (pl.oldCut b d) = pl.oldCut b d := by
      unfold Draw.released Draw.leaves; rw [hhp0, add_zero, hlp0, add_zero]
    rw [hhand_s]
    exact (released_mono hsh m.sender j ((leaves_mono hsh m.sender hready_s_le).trans_eq
      (by unfold Draw.leaves; rw [hhp0, add_zero]))).trans_eq hrel_cut
  have hcut_le : pl.oldCut b d ≤ readyAtM f b d - pl.gLoOld := by
    have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hle_i : (b - pl.M_abs) * m.devBlockSize none - 1 ≤ (b + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).1
    have hsub : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - (((b - pl.M_abs) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        = (((pl.M_abs + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
      have hp1 : 1 ≤ (b - pl.M_abs) * m.devBlockSize none := Nat.mul_pos (by omega) hbs
      have hm : (b + 1) * m.devBlockSize none
          = (b - pl.M_abs) * m.devBlockSize none + (pl.M_abs + 1) * m.devBlockSize none := by
        rw [← add_mul]; congr 1; omega
      omega
    rw [hsub] at hdev
    unfold WiredArqPlan.oldCut WiredArqPlan.gLoOld; rw [Draw.captureAtM_eq hd]
    unfold Draw.captureAt at *; linarith
  have hready_s_ge : readyAtM f b d - pl.gHiOld ≤ readyAtM f s d := by
    have h1 : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d := by
      have := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hle_i : (s + 1) * m.devBlockSize none - 1 ≤ (b + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
    have hdiff_le : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        ≤ (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hp1 : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hbs
      have hmul_le : (b - s) * m.devBlockSize none ≤ (p.cacheCap - 1) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have hadd : (b + 1) * m.devBlockSize none
          = (s + 1) * m.devBlockSize none + (b - s) * m.devBlockSize none := by
        rw [← add_mul]; congr 1; omega
      omega
    have hsc := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos m.clockTolerance).le
    have hcb1 := hcan_b.1
    unfold WiredArqPlan.gHiOld; unfold Draw.captureAt at *; linarith
  have hlv_s_ge : readyAtM f b d - pl.gHiOld ≤ d.leaves m.sender (w.source.handed s) := by
    have h1 : readyAtM f s d ≤ w.source.handed s := by
      rw [hhand_s]; unfold Draw.leaves
      linarith [backlog_nonneg (d.hostPaused m.sender) (readyAtM f s d)]
    have h2 : w.source.handed s ≤ d.leaves m.sender (w.source.handed s) := by
      unfold Draw.leaves
      linarith [backlog_nonneg (d.hostPaused m.sender) (w.source.handed s)]
    linarith
  have hrel_s_ge : readyAtM f b d - pl.gHiOld ≤ d.released m.sender j (w.source.handed s) := by
    have h2 : d.leaves m.sender (w.source.handed s)
        ≤ d.released m.sender j (w.source.handed s) := by
      unfold Draw.released
      linarith [backlog_nonneg (d.linkPaused m.sender j) (d.leaves m.sender (w.source.handed s))]
    linarith
  have hgLo_nn : 0 ≤ pl.gLoOld := by
    have hM_eq : pl.M_abs + 1 = pl.N_t * p.arqBatchCap := by
      unfold WiredArqPlan.M_abs; have := Nat.mul_pos pl.hNt hbatch_pos; omega
    have hfit := pl.hOld_fit
    unfold WiredArqPlan.gLoOld; rw [hM_eq]
    linarith [(f.roundTrip_pos m.sender j).le, pl.hB_old]
  have htx_le : d.txJitter m.sender (d.leaves m.sender (w.source.handed s)) ≤ bud.b_tx_old := by
    by_contra hgt; push Not at hgt
    exact h_tx ((mem_redrawnSupSet_iff hgHi_nn (hsh.txJitterCount_monotone m.sender)
      (hsh.txJitterCount_right m.sender)).2 ⟨_, ⟨hlv_s_ge, by linarith⟩, hgt⟩)
  have hown_le : d.jitter m.sender j (d.released m.sender j (w.source.handed s))
      ≤ bud.b_own_old := by
    by_contra hgt; push Not at hgt
    exact h_own ((mem_redrawnSupSet_iff hgHi_nn (hsh.jitterCount_monotone m.sender j)
      (hsh.jitterCount_right m.sender j)).2 ⟨_, ⟨hrel_s_ge, by linarith⟩, hgt⟩)
  have hout_s : GenerativeWorld.backlog (d.outage m.sender j)
      (d.released m.sender j (w.source.handed s)) = 0 :=
    hout_old hM _ ⟨hrel_s_ge, hrel_s_le.trans hcut_le⟩
  have harr_eq : d.arrivesAtRx f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
      = d.released m.sender j (w.source.handed s)
        + d.txJitter m.sender (d.leaves m.sender (w.source.handed s))
        + d.split m.sender j * f.roundTrip m.sender j
        + d.jitter m.sender j (d.released m.sender j (w.source.handed s))
        + d.pktJitter m.sender j (handoverNumber f p la j s d) := by
    unfold Draw.arrivesAtRx; dsimp only
    rw [hclean.scF, hclean.ccF, hclean.sjfF, hclean.cjfF]
    simp only [zero_mul, ite_self, add_zero, one_mul]
  have hsp1 := (hsh.split_mem m.sender j).1.le; have hsp2 := (hsh.split_mem m.sender j).2.le
  have hrtt := (f.roundTrip_pos m.sender j).le
  have harr_ge : readyAtM f b d - pl.gHiOld
      ≤ d.arrivesAtRx f m.sender j (w.source.handed s) (handoverNumber f p la j s d) := by
    rw [harr_eq]
    nlinarith only [hrel_s_ge, hsp1, hrtt, hclean.tx0_nn (d.leaves m.sender (w.source.handed s)),
      hclean.ownF_nn (d.released m.sender j (w.source.handed s)),
      hclean.pktF_nn (handoverNumber f p la j s d)]
  have harr_le : d.arrivesAtRx f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
      ≤ readyAtM f b d := by
    have hM_eq : pl.M_abs + 1 = pl.N_t * p.arqBatchCap := by
      unfold WiredArqPlan.M_abs; have := Nat.mul_pos pl.hNt hbatch_pos; omega
    have hfit := pl.hOld_fit
    unfold WiredArqPlan.gLoOld at hcut_le; rw [hM_eq] at hcut_le
    rw [harr_eq]
    nlinarith only [hrel_s_le, hcut_le, htx_le, hown_le, hdrop_pkt.2, bud.hsum_old, bud.hb_rx_old,
      hfit, hsp2, hrtt]
  have hrx_le : d.rxJitter j (d.arrivesAtRx f m.sender j (w.source.handed s)
      (handoverNumber f p la j s d)) ≤ bud.b_rx_old := by
    by_contra hgt; push Not at hgt
    exact h_rx ((mem_redrawnSupSet_iff hgHi_nn (hsh.rxJitterCount_monotone j)
      (hsh.rxJitterCount_right j)).2 ⟨_, ⟨harr_ge, by linarith⟩, hgt⟩)
  exact ⟨hdrop_pkt.1, by linarith only [htx_le, hown_le, hdrop_pkt.2, hrx_le, bud.hsum_old]⟩

/-- **Deterministic assembly (`wiredArqGood_of_not_bad`):** on a clean regular draw with `orig_b`,
`can_b`, `d ∉ wiredArqNonOutBad`, and the three forward-outage good conditions (`out_no_jump`,
`out_trig`, `out_old`), `WiredArqGood pl w la b d` holds. -/
theorem wiredArqGood_of_not_bad [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (htick : 0 < p.tick)
    (hbatch_pos : 0 < p.arqBatchCap) (hclean : WiredPairClean f j d)
    (horig : CaptureOrigin m w p.devWin pl.e_cap b)
    (hcan_b : CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d b)
    (hnot_nonOut : d ∉ wiredArqNonOutBad pl sp bud la b)
    (hno_jump : d.outage m.sender j (readyAtM f b d + L) = d.outage m.sender j (readyAtM f b d))
    (hout_trig : GenerativeWorld.backlog (d.outage m.sender j) (readyAtM f (b + pl.k_trig) d) = 0)
    (hout_old : pl.M_abs < b →
      ∀ t ∈ Set.Icc (readyAtM f b d - pl.gHiOld) (readyAtM f b d - pl.gLoOld),
        GenerativeWorld.backlog (d.outage m.sender j) t = 0) :
    WiredArqGood pl w la b d := by
  have hd := hR.regular; have hsh := hR.shaped
  set cfg := ToldConfig.ofTold m
  unfold wiredArqNonOutBad at hnot_nonOut
  simp only [Set.mem_union, not_or] at hnot_nonOut
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h_dropB, h_canTr⟩, h_ep⟩, h_trig⟩, h_retx⟩, h_rev⟩, h_p0⟩, h_pS⟩, h_old⟩ :=
    hnot_nonOut
  have hcan_trig := canSendSoon_of_not_bad bud hB hex hd hsh hnodup la h_canTr
  -- Unpack `h_dropB` and `h_ep`
  simp only [wiredBadDropBacklog, Set.mem_ofPred_eq, not_or, not_lt] at h_dropB
  unfold wiredBadEpClauses at h_ep; simp only [Set.mem_union, not_or] at h_ep
  obtain ⟨⟨⟨h_hp0i, h_lp0i⟩, ⟨h_hpj0, h_hpji⟩⟩, h_revlp⟩ := h_ep
  have hcap_b_le_t0 : d.captureAt f (b * m.devBlockSize none) ≤ readyAtM f b d := by
    have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hbs := m.devBlockSize_pos none
    have hle_i : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have h2 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).1
    have hpos : 0 ≤ Real.exp (-m.clockTolerance)
        * ((((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right
        (Nat.cast_le.2 hle_i) m.rate_pos.le))
    unfold Draw.captureAt at h1 ⊢; linarith
  have hhp0_0 : GenerativeWorld.backlog (d.hostPaused m.sender) (readyAtM f b d) = 0 := by
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    exact le_antisymm h_dropB.1 (backlogM_nonneg (hsh.hostPaused_right m.sender) _)
  have hhp0_f : d.hostPaused m.sender (readyAtM f b d + pl.t_retx_hi_off)
      = d.hostPaused m.sender (readyAtM f b d) := by
    have h' : valueAfter (d.hostPaused m.sender) (readyAtM f b d + pl.t_retx_hi_off)
        - valueAfter (d.hostPaused m.sender) (readyAtM f b d) ≤ 0 :=
      not_lt.1 (by simpa using h_hp0i)
    rw [valueAfter_eq (hsh.hostPaused_right m.sender _),
      valueAfter_eq (hsh.hostPaused_right m.sender _)] at h'
    linarith [hsh.hostPaused_monotone m.sender (show readyAtM f b d
      ≤ readyAtM f b d + pl.t_retx_hi_off by linarith [bud.ht_retx_nn])]
  have hlp0_0 : GenerativeWorld.backlog (d.linkPaused m.sender j) (readyAtM f b d) = 0 := by
    rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j)]
    exact le_antisymm h_dropB.2 (backlogM_nonneg (hsh.linkPaused_right m.sender j) _)
  have hlp0_f : d.linkPaused m.sender j (readyAtM f b d + pl.t_retx_hi_off)
      = d.linkPaused m.sender j (readyAtM f b d) := by
    have h' : valueAfter (d.linkPaused m.sender j) (readyAtM f b d + pl.t_retx_hi_off)
        - valueAfter (d.linkPaused m.sender j) (readyAtM f b d) ≤ 0 :=
      not_lt.1 (by simpa using h_lp0i)
    rw [valueAfter_eq (hsh.linkPaused_right m.sender j _),
      valueAfter_eq (hsh.linkPaused_right m.sender j _)] at h'
    linarith [hsh.linkPaused_monotone m.sender j (show readyAtM f b d
      ≤ readyAtM f b d + pl.t_retx_hi_off by linarith [bud.ht_retx_nn])]
  have hhpj_0 : GenerativeWorld.backlog (d.hostPaused j) (readyAtM f b d) = 0 := by
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
    exact le_antisymm (not_lt.1 fun h => h_hpj0 h)
      (backlogM_nonneg (hsh.hostPaused_right j) _)
  have hhpj_fL : d.hostPaused j (readyAtM f b d + L) = d.hostPaused j (readyAtM f b d) := by
    have h' : valueAfter (d.hostPaused j) (readyAtM f b d + L)
        - valueAfter (d.hostPaused j) (readyAtM f b d) ≤ 0 :=
      not_lt.1 (by simpa using h_hpji)
    rw [valueAfter_eq (hsh.hostPaused_right j _), valueAfter_eq (hsh.hostPaused_right j _)] at h'
    linarith [hsh.hostPaused_monotone j (show readyAtM f b d ≤ readyAtM f b d + L
      by linarith [bud.hL_nn])]
  have hcap_gap_b : readyAtM f b d - d.captureAt f (b * m.devBlockSize none)
      ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) + pl.τ := by
    have hbs := m.devBlockSize_pos none
    have hle_i : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
    have hsub : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
        = ((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have hcb1 := hcan_b.1; rw [hsub] at hdev; unfold Draw.captureAt at *; linarith
  have hhi_le_dead : readyAtM f b d + pl.t_retx_hi_off + f.roundTrip m.sender j + pl.B_retx_jit
      ≤ d.captureAt f (b * m.devBlockSize none) + L := by linarith [hcap_gap_b, pl.hL_fit]
  have ht0_le_dead : readyAtM f b d ≤ d.captureAt f (b * m.devBlockSize none) + L := by
    linarith [hhi_le_dead, bud.ht_retx_nn, (f.roundTrip_pos m.sender j).le, pl.hB_retx]
  have hhpj_f : d.hostPaused j (d.captureAt f (b * m.devBlockSize none) + L)
      = d.hostPaused j (readyAtM f b d) := by
    have h1 := hsh.hostPaused_monotone j ht0_le_dead
    have h2 := hsh.hostPaused_monotone j (show d.captureAt f (b * m.devBlockSize none) + L
      ≤ readyAtM f b d + L by linarith [hcap_b_le_t0])
    linarith [hhpj_fL]
  have hout_f : d.outage m.sender j (d.captureAt f (b * m.devBlockSize none) + L)
      = d.outage m.sender j (readyAtM f b d) := by
    have h1 := hsh.outage_monotone m.sender j ht0_le_dead
    have h2 := hsh.outage_monotone m.sender j (show d.captureAt f (b * m.devBlockSize none) + L
      ≤ readyAtM f b d + L by linarith [hcap_b_le_t0])
    linarith [hno_jump]
  have hrev_lp_out : ∀ k : Fin pl.N_t,
      GenerativeWorld.backlog (d.linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) d) = 0
      ∧ GenerativeWorld.backlog (d.outage j m.sender) (pl.gridTime b (k.val : ℤ) d) = 0 :=
    fun k => by
    have hnk : d ∉ _ := fun h => h_revlp (Set.mem_iUnion.2 ⟨k, h⟩)
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnk
    constructor
    · rw [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender)]
      exact le_antisymm hnk.1 (backlogM_nonneg (hsh.linkPaused_right j m.sender) _)
    · rw [backlog_eq_backlogM (hsh.outage_monotone j m.sender) (hsh.outage_right j m.sender)]
      exact le_antisymm hnk.2 (backlogM_nonneg (hsh.outage_right j m.sender) _)
  -- Trigger timing: `readyAtM f b d ≤ readyAtM f (b + k_trig) d ≤ readyAtM f b d + t_retx_hi_off`
  have ht0_le_trig : readyAtM f b d ≤ readyAtM f (b + pl.k_trig) d := by
    unfold readyAtM fifoMax
    refine Finset.sup'_le _ _ fun k hk =>
      Finset.le_sup' (f := fun b' =>
          Draw.captureAtM f d ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b')
        (Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
  have htrig_sub : readyAtM f (b + pl.k_trig) d - readyAtM f b d
      ≤ Real.exp m.clockTolerance * (((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate)
        + pl.τ := by
    have h2 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hbs := m.devBlockSize_pos none
    have hle_i : (b + 1) * m.devBlockSize none - 1
        ≤ (b + pl.k_trig + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
    have hsub : (((b + pl.k_trig + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        = ((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
      have hp1 : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hbs
      have hm : (b + pl.k_trig + 1) * m.devBlockSize none
          = (b + 1) * m.devBlockSize none + pl.k_trig * m.devBlockSize none := by ring
      omega
    have hct1 := hcan_trig.1; rw [hsub] at hdev; unfold Draw.captureAt at *; linarith
  have htrig_le_hi : readyAtM f (b + pl.k_trig) d ≤ readyAtM f b d + pl.t_retx_hi_off := by
    have h1 := pl.ht_retx_hi
    have hpos1 : 0 ≤ (pl.N_t : ℝ) * (Real.exp m.clockTolerance * p.tick) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le htick.le)
    linarith [htrig_sub, (f.roundTrip_pos m.sender j).le, pl.hB_trig,
      (f.roundTrip_pos j m.sender).le, pl.hB_rev]
  -- `trig_ok`
  have htrig_ok : (∃ t, d ∈ (handoverRule f p j (b + pl.k_trig)).firstAt
        (adaptiveCodedSolution cfg p) m f la t) →
      d.dropped m.sender j (handoverNumber f p la j (b + pl.k_trig) d) = false
      ∧ d.txJitter m.sender (readyAtM f (b + pl.k_trig) d)
        + d.jitter m.sender j (readyAtM f (b + pl.k_trig) d)
        + d.pktJitter m.sender j (handoverNumber f p la j (b + pl.k_trig) d)
        + d.rxJitter j (d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d)
            (handoverNumber f p la j (b + pl.k_trig) d)) ≤ pl.B_trig_jit := by
    rintro ⟨t, ht⟩
    unfold wiredBadTrigOk at h_trig; simp only [Set.mem_union, not_or] at h_trig
    obtain ⟨⟨⟨h_tdr, h_ttx⟩, h_top⟩, h_trx⟩ := h_trig
    have hdrop : d.dropped m.sender j (handoverNumber f p la j (b + pl.k_trig) d) = false := by
      refine Bool.eq_false_iff.2 fun htr => h_tdr ⟨t, Set.mem_univ _, ht, ?_⟩
      change d.dropped m.sender j (sentBefore _ m f la t d (m.sender, j)) = true
      rwa [← handoverNumber_eq ht]
    have htx : d.txJitter m.sender (readyAtM f (b + pl.k_trig) d) ≤ bud.b_tx_tr := by
      by_contra hgt; push Not at hgt
      exact h_ttx ((mem_redrawnSupSet_iff le_rfl (hsh.txJitterCount_monotone m.sender)
        (hsh.txJitterCount_right m.sender)).2 ⟨_, ⟨le_rfl, by linarith⟩, hgt⟩)
    have hop : d.jitter m.sender j (readyAtM f (b + pl.k_trig) d)
        + d.pktJitter m.sender j (handoverNumber f p la j (b + pl.k_trig) d) ≤ bud.b_op_tr := by
      by_contra hgt; push Not at hgt
      exact h_top ⟨⟨t, ht⟩, hgt⟩
    have hhp_tr := backlog_zero_on_Icc (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) ht0_le_trig htrig_le_hi hhp0_0 hhp0_f
    have hlp_tr := backlog_zero_on_Icc (hsh.linkPaused_monotone m.sender j)
      (hsh.linkPaused_right m.sender j) ht0_le_trig htrig_le_hi hlp0_0 hlp0_f
    have hlv : d.leaves m.sender (readyAtM f (b + pl.k_trig) d) = readyAtM f (b + pl.k_trig) d := by
      unfold Draw.leaves; rw [hhp_tr, add_zero]
    have hrel : d.released m.sender j (readyAtM f (b + pl.k_trig) d)
        = readyAtM f (b + pl.k_trig) d := by
      unfold Draw.released; rw [hlv, hlp_tr, add_zero]
    have harr_eq : d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d)
          (handoverNumber f p la j (b + pl.k_trig) d)
        = readyAtM f (b + pl.k_trig) d + d.split m.sender j * f.roundTrip m.sender j
          + d.txJitter m.sender (readyAtM f (b + pl.k_trig) d)
          + d.jitter m.sender j (readyAtM f (b + pl.k_trig) d)
          + d.pktJitter m.sender j (handoverNumber f p la j (b + pl.k_trig) d) := by
      unfold Draw.arrivesAtRx; dsimp only
      rw [hlv, hrel, hclean.scF, hclean.ccF, hclean.sjfF, hclean.cjfF]
      simp only [zero_mul, ite_self, add_zero, one_mul]; ring
    have hsp1 := (hsh.split_mem m.sender j).1.le; have hsp2 := (hsh.split_mem m.sender j).2.le
    have hrtt := (f.roundTrip_pos m.sender j).le
    have harr_ge : readyAtM f (b + pl.k_trig) d
        ≤ d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d)
            (handoverNumber f p la j (b + pl.k_trig) d) := by
      rw [harr_eq]; nlinarith only [hsp1, hrtt, hclean.tx0_nn (readyAtM f (b + pl.k_trig) d),
        hclean.ownF_nn (readyAtM f (b + pl.k_trig) d),
        hclean.pktF_nn (handoverNumber f p la j (b + pl.k_trig) d)]
    have harr_le : d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d)
          (handoverNumber f p la j (b + pl.k_trig) d)
        ≤ readyAtM f (b + pl.k_trig) d + (f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr) := by
      rw [harr_eq]; nlinarith only [hsp2, hrtt, htx, hop]
    have hrx : d.rxJitter j (d.arrivesAtRx f m.sender j (readyAtM f (b + pl.k_trig) d)
        (handoverNumber f p la j (b + pl.k_trig) d)) ≤ bud.b_rx_tr := by
      by_contra hgt; push Not at hgt
      have hW : 0 ≤ f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr := by
        linarith [bud.hb_tx_tr, bud.hb_op_tr]
      exact h_trx ((mem_redrawnSupSet_iff hW (hsh.rxJitterCount_monotone j)
        (hsh.rxJitterCount_right j)).2 ⟨_, ⟨harr_ge, harr_le⟩, hgt⟩)
    exact ⟨hdrop, by linarith only [htx, hop, hrx, bud.hsum_tr]⟩
  -- `retx_b_ok` and `retx_mid_ok`
  unfold wiredBadRetxOk at h_retx; simp only [Set.mem_union, not_or] at h_retx
  obtain ⟨⟨⟨⟨h_rb, h_rmid⟩, h_rtx⟩, h_rown⟩, h_rrx⟩ := h_retx
  have hretx_jit : ∀ t ∈ Set.Icc (readyAtM f b d) (readyAtM f b d + pl.t_retx_hi_off),
      ∀ t_arr ∈ Set.Icc (readyAtM f b d) (d.captureAt f (b * m.devBlockSize none) + L),
        d.txJitter m.sender t ≤ bud.b_tx_rx ∧ d.jitter m.sender j t ≤ bud.b_own_rx
          ∧ d.rxJitter j t_arr ≤ bud.b_rx_rx := fun t ht t_arr ha => by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      exact h_rtx ((mem_redrawnSupSet_iff bud.ht_retx_nn (hsh.txJitterCount_monotone m.sender)
        (hsh.txJitterCount_right m.sender)).2 ⟨t, ht, hgt⟩)
    · by_contra hgt; push Not at hgt
      exact h_rown ((mem_redrawnSupSet_iff bud.ht_retx_nn (hsh.jitterCount_monotone m.sender j)
        (hsh.jitterCount_right m.sender j)).2 ⟨t, ht, hgt⟩)
    · by_contra hgt; push Not at hgt
      exact h_rrx ((mem_redrawnSupSet_iff bud.hL_nn (hsh.rxJitterCount_monotone j)
        (hsh.rxJitterCount_right j)).2 ⟨t_arr, ⟨ha.1, by linarith [ha.2, hcap_b_le_t0]⟩, hgt⟩)
  have hretx_b_ok :
      let r := wiredRetxBRule pl b
      (∃ t, d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la t) →
      d.dropped m.sender j (r.number (adaptiveCodedSolution cfg p) m f la d) = false
      ∧ ∀ t ∈ Set.Icc (readyAtM f b d) (readyAtM f b d + pl.t_retx_hi_off),
        ∀ t_arr ∈ Set.Icc (readyAtM f b d) (d.captureAt f (b * m.devBlockSize none) + L),
          d.txJitter m.sender t + d.jitter m.sender j t
            + d.pktJitter m.sender j (r.number (adaptiveCodedSolution cfg p) m f la d)
            + d.rxJitter j t_arr ≤ pl.B_retx_jit := by
    intro r ⟨t, ht⟩
    have hdp : ¬ (d.dropped m.sender j (r.number (adaptiveCodedSolution cfg p) m f la d) = true
        ∨ bud.b_pkt_rx < d.pktJitter m.sender j
            (r.number (adaptiveCodedSolution cfg p) m f la d)) := by
      intro hor; apply h_rb
      refine ⟨t, Set.mem_univ _, ht, ?_⟩
      change d.dropped m.sender j (sentBefore _ m f la t d (m.sender, j)) = true
        ∨ bud.b_pkt_rx < d.pktJitter m.sender j (sentBefore _ m f la t d (m.sender, j))
      have hnq := SendRule.number_eq ht
      dsimp only [r, wiredRetxBRule, retxBlockRule] at hnq
      rwa [← hnq]
    push Not at hdp
    exact ⟨Bool.eq_false_iff.2 hdp.1, fun t' ht' t_arr ha => by
      obtain ⟨h1, h2, h3⟩ := hretx_jit t' ht' t_arr ha
      linarith only [h1, h2, hdp.2, h3, bud.hsum_rx]⟩
  have hretx_mid_ok : 3 ≤ pl.N_t → ∀ s ∈ Finset.Ico (b - pl.M_abs) b,
      let r := wiredRetxMidRule pl b s
      (∃ t, d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la t) →
      d.dropped m.sender j (r.number (adaptiveCodedSolution cfg p) m f la d) = false
      ∧ ∀ t ∈ Set.Icc (readyAtM f b d) (readyAtM f b d + pl.t_retx_hi_off),
        ∀ t_arr ∈ Set.Icc (readyAtM f b d) (d.captureAt f (b * m.devBlockSize none) + L),
          d.txJitter m.sender t + d.jitter m.sender j t
            + d.pktJitter m.sender j (r.number (adaptiveCodedSolution cfg p) m f la d)
            + d.rxJitter j t_arr ≤ pl.B_retx_jit := by
    intro h3 s hs r ⟨t, ht⟩
    simp only [h3, ↓reduceIte] at h_rmid
    have hdp : ¬ (d.dropped m.sender j (r.number (adaptiveCodedSolution cfg p) m f la d) = true
        ∨ bud.b_pkt_rx < d.pktJitter m.sender j
            (r.number (adaptiveCodedSolution cfg p) m f la d)) := by
      intro hor; apply h_rmid
      refine Set.mem_iUnion₂.2 ⟨s, hs, t, Set.mem_univ _, ht, ?_⟩
      change d.dropped m.sender j (sentBefore _ m f la t d (m.sender, j)) = true
        ∨ bud.b_pkt_rx < d.pktJitter m.sender j (sentBefore _ m f la t d (m.sender, j))
      have hnq := SendRule.number_eq ht
      dsimp only [r, wiredRetxMidRule, retxBlockRule] at hnq
      rwa [← hnq]
    push Not at hdp
    exact ⟨Bool.eq_false_iff.2 hdp.1, fun t' ht' t_arr ha => by
      obtain ⟨h1, h2, h3⟩ := hretx_jit t' ht' t_arr ha
      linarith only [h1, h2, hdp.2, h3, bud.hsum_rx]⟩
  -- `rev_ok`
  have hrev_ok : ∀ k : Fin pl.N_t,
      let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))
      let q := r.number (adaptiveCodedSolution cfg p) m f la d
      let uk := pl.gridTime b (k.val : ℤ) d
      (∃ t, d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la t) →
      d.dropped j m.sender q = false
      ∧ d.txJitter j uk + d.jitter j m.sender uk + d.pktJitter j m.sender q
        + d.rxJitter m.sender (d.arrivesAtRx f j m.sender uk q) ≤ pl.B_rev_jit := by
    intro k r q uk ⟨t, ht⟩
    have hnk : d ∉ _ := fun h => h_rev (Set.mem_iUnion.2 ⟨k, h⟩)
    simp only [Set.mem_union, not_or] at hnk
    obtain ⟨⟨⟨h_dr, h_tx⟩, h_op⟩, h_rx⟩ := hnk
    have hdrop : d.dropped j m.sender q = false := by
      refine Bool.eq_false_iff.2 fun htr => h_dr ⟨t, Set.mem_univ _, ht, ?_⟩
      change d.dropped j m.sender (sentBefore _ m f la t d (j, m.sender)) = true
      have hnq : q = sentBefore (adaptiveCodedSolution cfg p) m f la t d (j, m.sender) :=
        SendRule.number_eq ht
      rwa [← hnq]
    have htx : d.txJitter j uk ≤ bud.b_tx_rev := by
      by_contra hgt; push Not at hgt
      exact h_tx ((mem_redrawnSupSet_iff le_rfl (hsh.txJitterCount_monotone j)
        (hsh.txJitterCount_right j)).2 ⟨uk, ⟨le_rfl, by linarith⟩, hgt⟩)
    have hop : d.jitter j m.sender uk + d.pktJitter j m.sender q ≤ bud.b_op_rev := by
      by_contra hgt; push Not at hgt; exact h_op ⟨⟨t, ht⟩, hgt⟩
    -- Bound `uk ∈ [readyAtM f b d, cap_b + L]` to get `hp_j(uk) = 0`.
    have hclk_j : ∀ {s₁ s₂ : Time}, s₁ ≤ s₂ →
        Real.exp (-m.clockTolerance) * (s₂ - s₁) ≤ (w.clock j).read s₂ - (w.clock j).read s₁
        ∧ (w.clock j).read s₂ - (w.clock j).read s₁ ≤ Real.exp m.clockTolerance * (s₂ - s₁) := by
      intro s₁ s₂ hle
      rw [hR.clock, hR.clock, Draw.reading_eq, Draw.reading_eq]
      simpa [add_sub_add_left_eq_sub] using
        clockAdvance_sub_bounds (hd.clock_continuous j) (hd.abs_logRateAt_le j) hle
    have hgrid_read : ∀ z : ℤ, (w.clock j).read (pl.gridTime b z d)
        = ((pl.z0 b d + z : ℤ) : ℝ) * p.tick := fun z => by
      unfold WiredArqPlan.gridTime; rw [Draw.timeOfM_eq hd, hR.clock, hd.reading_timeOf]
    have hu0_gt : readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit
        < pl.gridTime b 0 d := by
      refine ((w.clock j).strictMono.lt_iff_lt).1 ?_
      rw [hgrid_read 0, add_zero, hR.clock, ← Draw.readingAtM_eq hd]
      have hfl := Int.lt_floor_add_one (d.readingAtM f j
        (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) / p.tick)
      have hmul := mul_lt_mul_of_pos_right hfl htick
      rw [div_mul_cancel₀ _ htick.ne'] at hmul
      unfold WiredArqPlan.z0; push_cast at hmul ⊢; exact hmul
    have hu0_le : pl.gridTime b 0 d
        ≤ readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit
          + Real.exp m.clockTolerance * p.tick := by
      have h1 := (hclk_j hu0_gt.le).1
      rw [hgrid_read 0, add_zero, hR.clock, ← Draw.readingAtM_eq hd] at h1
      have hfl := Int.floor_le (d.readingAtM f j
        (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit) / p.tick)
      have hmul := mul_le_mul_of_nonneg_right hfl htick.le
      rw [div_mul_cancel₀ _ htick.ne'] at hmul
      have hdiff : ((pl.z0 b d : ℤ) : ℝ) * p.tick
          - d.readingAtM f j (readyAtM f (b + pl.k_trig) d + f.roundTrip m.sender j + pl.B_trig_jit)
          ≤ p.tick := by unfold WiredArqPlan.z0; push_cast; linarith
      have hsc := mul_le_mul_of_nonneg_left (h1.trans hdiff) (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsc; linarith
    have huk_ge_u0 : pl.gridTime b 0 d ≤ uk := by
      refine ((w.clock j).strictMono.le_iff_le).1 ?_
      rw [hgrid_read 0, hgrid_read (k.val : ℤ)]
      exact mul_le_mul_of_nonneg_right
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k.val]) htick.le
    have huk_sub : uk - pl.gridTime b 0 d
        ≤ (k.val : ℝ) * (Real.exp m.clockTolerance * p.tick) := by
      have h1 := (hclk_j huk_ge_u0).1
      rw [hgrid_read 0, hgrid_read (k.val : ℤ)] at h1
      have hdiff : ((pl.z0 b d + (k.val : ℤ) : ℤ) : ℝ) * p.tick - ((pl.z0 b d + 0 : ℤ) : ℝ) * p.tick
          = (k.val : ℝ) * p.tick := by push_cast; ring
      rw [hdiff] at h1
      have hsc := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsc
      linarith
    have huk_ge_t0 : readyAtM f b d ≤ uk := by
      linarith [ht0_le_trig, hu0_gt, huk_ge_u0, (f.roundTrip_pos m.sender j).le, pl.hB_trig]
    have huk_le_dead : uk ≤ d.captureAt f (b * m.devBlockSize none) + L := by
      have hk1 : (k.val : ℝ) + 1 ≤ (pl.N_t : ℝ) := by exact_mod_cast k.isLt
      have htk_nn : 0 ≤ Real.exp m.clockTolerance * p.tick :=
        mul_nonneg (Real.exp_pos _).le htick.le
      nlinarith only [hu0_le, huk_sub, htrig_sub, pl.ht_retx_hi, hhi_le_dead, hk1, htk_nn,
        (f.roundTrip_pos m.sender j).le, pl.hB_retx, (f.roundTrip_pos j m.sender).le, pl.hB_rev]
    have hhpj_uk := backlog_zero_on_Icc (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
      huk_ge_t0 huk_le_dead hhpj_0 hhpj_f
    have hlv : d.leaves j uk = uk := by unfold Draw.leaves; rw [hhpj_uk, add_zero]
    have hrel : d.released j m.sender uk = uk := by
      unfold Draw.released; rw [hlv, (hrev_lp_out k).1, add_zero]
    have harr_eq : d.arrivesAtRx f j m.sender uk q
        = uk + d.split j m.sender * f.roundTrip j m.sender
        + d.txJitter j uk + d.jitter j m.sender uk + d.pktJitter j m.sender q := by
      unfold Draw.arrivesAtRx; dsimp only
      rw [hlv, hrel, hclean.scR, hclean.ccR, hclean.sjfR, hclean.cjfR]
      simp only [zero_mul, ite_self, add_zero, one_mul]; ring
    have hsp1 := (hsh.split_mem j m.sender).1.le; have hsp2 := (hsh.split_mem j m.sender).2.le
    have hrtt := (f.roundTrip_pos j m.sender).le
    have harr_ge : uk ≤ d.arrivesAtRx f j m.sender uk q := by
      rw [harr_eq]
      nlinarith only [hsp1, hrtt, hclean.txj_nn uk, hclean.ownR_nn uk, hclean.pktR_nn q]
    have harr_le : d.arrivesAtRx f j m.sender uk q
        ≤ uk + (f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev) := by
      rw [harr_eq]; nlinarith only [hsp2, hrtt, htx, hop]
    have hrx : d.rxJitter m.sender (d.arrivesAtRx f j m.sender uk q) ≤ bud.b_rx_rev := by
      by_contra hgt; push Not at hgt
      have hW : 0 ≤ f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev := by
        linarith [bud.hb_tx_rev, bud.hb_op_rev]
      exact h_rx ((mem_redrawnSupSet_iff hW (hsh.rxJitterCount_monotone m.sender)
        (hsh.rxJitterCount_right m.sender)).2 ⟨_, ⟨harr_ge, harr_le⟩, hgt⟩)
    exact ⟨hdrop, by linarith only [htx, hop, hrx, bud.hsum_rev]⟩
  exact ⟨horig, hcan_b, hcan_trig, ⟨hhp0_0, hhp0_f⟩, ⟨hlp0_0, hlp0_f⟩, ⟨hhpj_0, hhpj_f⟩,
    hrev_lp_out, hout_trig, hout_f, htrig_ok, hretx_b_ok, hretx_mid_ok, hrev_ok,
    wired_prevRev_ok_of_not_bad bud hsh hclean h_p0 h_pS,
    wired_old_ok_of_not_bad bud hB hR hex hnodup hbatch_pos hclean hcan_b h_old hout_old⟩

/-- Under `can_b`, `can_trig`, and zero outage jump on `[t₀, t₀ + L]`, an active forward outage
at `readyAtM f (b + pl.k_trig) d` implies `pl.deltaTrig < backlogM (d.outage m.sender j) t₀`. -/
theorem deltaTrig_lt_backlogM_of_outTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) (htick : 0 < p.tick)
    (hcan_b : CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d b)
    (hcan_trig : CanSendSoon f (ToldConfig.ofTold m) p w la j pl.τ d (b + pl.k_trig))
    (hno_jump : d.outage m.sender j (readyAtM f b d + L) = d.outage m.sender j (readyAtM f b d))
    (hpos : 0 < GenerativeWorld.backlog (d.outage m.sender j) (readyAtM f (b + pl.k_trig) d)) :
    pl.deltaTrig < backlogM (d.outage m.sender j) (readyAtM f b d) := by
  have hbs := m.devBlockSize_pos none
  have hcap_tr_le : d.captureAt f ((b + pl.k_trig + 1) * m.devBlockSize none - 1)
      ≤ readyAtM f (b + pl.k_trig) d := by
    have := captureAt_add_le_readyAtM hd hsh (b := b + pl.k_trig) le_rfl
    rwa [sub_self, mul_zero, add_zero] at this
  have hle_i : (b + 1) * m.devBlockSize none - 1 ≤ (b + pl.k_trig + 1) * m.devBlockSize none - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
  have hdev := hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)
  have hsub : (((b + pl.k_trig + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
      - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
      = ((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
    rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
    have hp1 : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hbs
    have hm : (b + pl.k_trig + 1) * m.devBlockSize none
        = (b + 1) * m.devBlockSize none + pl.k_trig * m.devBlockSize none := by ring
    omega
  rw [hsub] at hdev
  have hgap_lo : readyAtM f b d + pl.deltaTrig ≤ readyAtM f (b + pl.k_trig) d := by
    have hcb1 := hcan_b.1
    unfold WiredArqPlan.deltaTrig Draw.captureAt at *; linarith [hdev.1]
  have hcap_b_le_t0 : d.captureAt f (b * m.devBlockSize none) ≤ readyAtM f b d := by
    have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hle0 : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have h2 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle0) m.rate_pos.le)).1
    have hpos0 : 0 ≤ Real.exp (-m.clockTolerance)
        * ((((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right
        (Nat.cast_le.2 hle0) m.rate_pos.le))
    unfold Draw.captureAt at h1 ⊢; linarith
  have htrig_le_t0L : readyAtM f (b + pl.k_trig) d ≤ readyAtM f b d + L := by
    have h1 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hpos1 : 0 ≤ (pl.N_t : ℝ) * (Real.exp m.clockTolerance * p.tick) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le htick.le)
    have hpos2 : 0 ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
    have hct1 := hcan_trig.1
    unfold Draw.captureAt at *; linarith [hdev.2, pl.ht_retx_hi, pl.hL_fit,
      (f.roundTrip_pos m.sender j).le, pl.hB_trig, (f.roundTrip_pos j m.sender).le, pl.hB_rev,
      pl.hB_retx, pl.hτ]
  have hΔ_nn : 0 ≤ pl.deltaTrig := bud.hΔ_trig_nn
  have hno_tr : d.outage m.sender j (readyAtM f (b + pl.k_trig) d)
      = d.outage m.sender j (readyAtM f b d) := by
    have h1 := hsh.outage_monotone m.sender j (show readyAtM f b d ≤ readyAtM f (b + pl.k_trig) d
      by linarith [hgap_lo, hΔ_nn])
    have h2 := hsh.outage_monotone m.sender j htrig_le_t0L
    linarith [hno_jump]
  rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)] at hpos
  have hgt := backlogM_gt_of_no_jump (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)
    (show readyAtM f b d ≤ readyAtM f (b + pl.k_trig) d by linarith [hgap_lo, hΔ_nn])
    hno_tr hpos
  linarith

end DetImplication

/-! ## Section 2 — Fresh-Path Decomposition, Outage Bounds & 1-Tier / 2-Tier Master Theorems -/

section WiredMasterBounds

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H] [MeasurableSpace H]
  [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- Bundled fresh-path and capture-origin tuning parameters for a wired delivery bound at
block deadline `L` and handover jitter slack `τ`, origin tolerance `e_cap`. -/
structure WiredFreshParams (m : Told H R) (f : Member m) (p : ProtocolParams ℝ) (j : H)
    (sp : WiredArqSpecs m f j) (L τ e_cap : ℝ) where
  -- Fresh-path delay staircase parameters (`wiredFreshDelayBound`)
  m₁ : ℕ
  g₁ : ℕ
  m₂ : ℕ
  g₂ : ℕ
  m_op : ℕ
  hm₁ : 0 < m₁
  hg₁ : 0 < g₁
  hm₂ : 0 < m₂
  hg₂ : 0 < g₂
  hm_op : 0 < m_op
  B_ep : ℝ
  b_tx : ℝ
  b_op : ℝ
  b_rx : ℝ
  L_net : ℝ
  hB_ep : 0 ≤ B_ep
  hb_tx : 0 ≤ b_tx
  hb_op : 0 ≤ b_op
  hb_rx : 0 ≤ b_rx
  hsum_fresh : B_ep + b_tx + f.roundTrip m.sender j + b_op + b_rx ≤ L_net
  hL_net_fit :
    Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) + τ + L_net ≤ L
  hEp_tx : ∀ s, 0 ≤ s → s ≤ B_ep →
    Real.exp (sp.epF.hostTx.rate * s * (sp.epF.hostTx.mgf - 1))
      ≤ sp.Ep (sp.epF.hostTx.rate * s * (sp.epF.hostTx.mgf - 1))
  hEp_rx : Real.exp (sp.epF.hostRx.rate
      * (b_tx + f.roundTrip m.sender j + b_op + b_rx) * (sp.epF.hostRx.mgf - 1))
    ≤ sp.Ep (sp.epF.hostRx.rate
      * (b_tx + f.roundTrip m.sender j + b_op + b_rx) * (sp.epF.hostRx.mgf - 1))
  -- Capture-origin `CalmBudget` parameters
  hκ : Real.exp m.clockTolerance - 1 < 1
  θh : ℝ
  Mh : ℝ
  hsubH : MemberSubExp f θh Mh
  hstH : MemberStable f θh Mh
  h_calm : ℕ
  hh_calm : 1 ≤ h_calm
  bud_cap : CalmBudget m none p.devWin h_calm
  E_cap : ℝ
  B_cap : ℝ
  hE_cap : 0 ≤ E_cap
  hB_cap : bud_cap.backlogBound ≤ B_cap
  he_cap_fit : deviceErr m f none p.devWin E_cap B_cap ≤ e_cap

/-- Closed-form real-valued fresh-path failure probability (excluding `bud_cap.originFail`, which is
added in `ℝ≥0∞`). -/
def wiredFreshFailProb {p : ProtocolParams ℝ} {j : H} {sp : WiredArqSpecs m f j}
    {L τ e_cap : ℝ} (fp : WiredFreshParams m f p j sp L τ e_cap) (Bp_can : ℝ) : ℝ :=
  (readyAtTail m sp.θd sp.Md τ + canPauseTail sp.epF.hostTx sp.E sp.Ep τ Bp_can)
  + wiredFreshDelayBound f sp.epF sp.jbF sp.E sp.Ep fp.m₁ fp.g₁ fp.m₂ fp.g₂ fp.m_op
      fp.B_ep fp.b_tx fp.b_op fp.b_rx
  + (sp.epF.hostTx.load + sp.epF.linkPause.load) * sp.outF.load

omit [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem wiredFreshDelayBound_nonneg {p : ProtocolParams ℝ} {j : H}
    {sp : WiredArqSpecs m f j} {L τ e_cap : ℝ}
    (fp : WiredFreshParams m f p j sp L τ e_cap) :
    0 ≤ wiredFreshDelayBound f sp.epF sp.jbF sp.E sp.Ep fp.m₁ fp.g₁ fp.m₂ fp.g₂ fp.m_op
      fp.B_ep fp.b_tx fp.b_op fp.b_rx := by
  unfold wiredFreshDelayBound
  have hCj0 : 0 ≤ fp.b_tx + f.roundTrip m.sender j + fp.b_op + fp.b_rx := by
    linarith [(f.roundTrip_pos m.sender j).le, fp.hb_tx, fp.hb_op, fp.hb_rx]
  have hWrx0 : 0 ≤ fp.B_ep + fp.b_tx + f.roundTrip m.sender j + fp.b_op := by
    linarith [(f.roundTrip_pos m.sender j).le, fp.hB_ep, fp.hb_tx, fp.hb_op]
  have hst_main : 0 ≤ staircaseStep fp.g₂
      (staircaseStep fp.g₁ (doubleLeavesTail sp.epF.hostTx sp.E sp.Ep fp.m₁)
        (scaledLonger 1 sp.epF.linkPause sp.E))
      (windowTail sp.epF.hostRx sp.E sp.Ep fp.m₂
        (fp.b_tx + f.roundTrip m.sender j + fp.b_op + fp.b_rx)) fp.B_ep := by
    have hst1' : ∀ y, 0 ≤ y → y ≤ fp.B_ep → 0 ≤ staircaseStep fp.g₁
        (doubleLeavesTail sp.epF.hostTx sp.E sp.Ep fp.m₁)
        (scaledLonger 1 sp.epF.linkPause sp.E) y := fun y hy hyB => by
      unfold staircaseStep staircaseSumBound
      have hle_pt : ∀ k : Fin (fp.g₁ + 1), uniformGridPts fp.g₁ y k ≤ fp.B_ep := fun k =>
        ((uniformGridPts_mono hy (Fin.le_last k)).trans_eq
          (uniformGridPts_last fp.hg₁ y)).trans hyB
      have h0_pt : ∀ k : Fin (fp.g₁ + 1), 0 ≤ uniformGridPts fp.g₁ y k := fun k =>
        uniformGridPts_zero fp.g₁ y ▸ uniformGridPts_mono hy (Fin.zero_le k)
      exact add_nonneg (add_nonneg
        (doubleLeavesTail_nonneg sp.epF.hostTx_valid sp.hE fp.m₁ (h0_pt _)
          (fun s hs1 hs2 => fp.hEp_tx s hs1 (hs2.trans (hle_pt _))))
        (scaledLonger_nonneg sp.epF.linkPause_valid sp.hE (h0_pt _)))
        (Finset.sum_nonneg fun k _ => mul_nonneg
          (doubleLeavesTail_nonneg sp.epF.hostTx_valid sp.hE fp.m₁ (h0_pt _)
            (fun s hs1 hs2 => fp.hEp_tx s hs1 (hs2.trans (hle_pt _))))
          (scaledLonger_nonneg sp.epF.linkPause_valid sp.hE
            (sub_nonneg.2 (uniformGridPts_mono hy (Fin.le_last _)))))
    unfold staircaseStep staircaseSumBound
    have hle2 : ∀ k : Fin (fp.g₂ + 1), uniformGridPts fp.g₂ fp.B_ep k ≤ fp.B_ep := fun k =>
      (uniformGridPts_mono fp.hB_ep (Fin.le_last k)).trans_eq (uniformGridPts_last fp.hg₂ fp.B_ep)
    have h02 : ∀ k : Fin (fp.g₂ + 1), 0 ≤ uniformGridPts fp.g₂ fp.B_ep k := fun k =>
      uniformGridPts_zero fp.g₂ fp.B_ep ▸ uniformGridPts_mono fp.hB_ep (Fin.zero_le k)
    exact add_nonneg (add_nonneg (hst1' _ (h02 _) (hle2 _))
      (windowTail_nonneg sp.epF.hostRx_valid sp.hE fp.m₂ hCj0 (h02 _) fp.hEp_rx))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hst1' _ (h02 _) (hle2 _))
        (windowTail_nonneg sp.epF.hostRx_valid sp.hE fp.m₂ hCj0
          (sub_nonneg.2 (uniformGridPts_mono fp.hB_ep (Fin.le_last _))) fp.hEp_rx))
  have hst_op := staircaseStep_nonneg (m := fp.m_op) fp.hb_op
    (fun _ hx => sp.jbF.own_nonneg _ hx) (fun _ hy => sp.jbF.pkt_nonneg _ hy)
  have htx0 := sp.jbF.tx_nonneg _ fp.hb_tx
  have hrx0 : 0 ≤ (1 + f.rxJitterRate j * (fp.B_ep + fp.b_tx + f.roundTrip m.sender j + fp.b_op))
      * sp.jbF.rxTail fp.b_rx :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg j) hWrx0))
      (sp.jbF.rx_nonneg _ fp.hb_rx)
  linarith

omit [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
/-- `wiredFreshFailProb fp Bp_can` is nonnegative. -/
theorem wiredFreshFailProb_nonneg {p : ProtocolParams ℝ} {j : H} {sp : WiredArqSpecs m f j}
    {L τ e_cap Bp_can : ℝ} (fp : WiredFreshParams m f p j sp L τ e_cap)
    (hτ : 0 ≤ τ) (hBp : 0 ≤ Bp_can)
    (hEp_can : Real.exp (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))
      ≤ sp.Ep (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))) :
    0 ≤ wiredFreshFailProb fp Bp_can := by
  unfold wiredFreshFailProb
  exact add_nonneg (add_nonneg
    (add_nonneg (readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M]))
      (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE hτ hBp hEp_can))
    (wiredFreshDelayBound_nonneg fp))
    (mul_nonneg (add_nonneg sp.epF.hostTx_valid.load_nonneg sp.epF.linkPause_valid.load_nonneg)
      sp.houtF.load_nonneg)

omit [MeasurableSpace H] [DiscreteMeasurableSpace H] in
/-- Dirty-outage event: `hp_0(t₀) > 0 ∨ lp_{0j}(t₀) > 0` AND `out_{0j}` active at
`t₀ + W1 + W2`. Probability is at most `(hostTx.load + linkPause.load) * outF.load`. -/
private theorem measure_wired_out0Dirty_le (hD : Prior m f P D) {j : H} (b : ℕ)
    (sp : WiredArqSpecs m f j) :
    P {ω | (0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω))
            ∨ 0 < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b (D ω)))
        ∧ 0 < backlogM ((D ω).outage m.sender j)
            (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))}
      ≤ ENNReal.ofReal ((sp.epF.hostTx.load + sp.epF.linkPause.load) * sp.outF.load) := by
  have _ := hD.prob
  let S_pre : Set (Part H R) :=
    clockDevParts H R ∪ {Part.hostPaused m.sender, Part.linkPaused m.sender j}
  have hdis : Disjoint S_pre ({Part.outage m.sender j} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]
    simp [S_pre, clockDevParts]
  let hm_hp0 : Measurable fun d : Draw H R => d.hostPaused m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
  let hm_lp0 : Measurable fun d : Draw H R => d.linkPaused m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
  let hm_out : Measurable fun d : Draw H R => d.outage m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
  let hm_t0 := measurable_readyAtM f b
  let hm_W1 : Measurable (wiredW1Of f b) :=
    (measurable_backlogM_comp hm_hp0 hm_t0).add
      (measurable_backlogM_comp hm_hp0 (hm_t0.add (measurable_backlogM_comp hm_hp0 hm_t0)))
  let hm_W2 : Measurable (wiredW2Of f j b) :=
    measurable_backlogM_comp hm_lp0 (hm_t0.add hm_W1)
  let Z : Draw H R → (ℝ × ℝ) × Time := fun d =>
    ((backlogM (d.hostPaused m.sender) (readyAtM f b d),
      backlogM (d.linkPaused m.sender j) (readyAtM f b d)),
     readyAtM f b d + (wiredW1Of f b d + wiredW2Of f j b d))
  have hZm : Measurable Z :=
    ((measurable_backlogM_comp hm_hp0 hm_t0).prodMk (measurable_backlogM_comp hm_lp0 hm_t0)).prodMk
      (hm_t0.add (hm_W1.add hm_W2))
  have hZ_keep : ∀ d, Z (keepDraw S_pre d) = Z d := fun d => by
    have hcd : keepDraw (clockDevParts H R) (keepDraw S_pre d)
        = keepDraw (clockDevParts H R) d := by
      unfold keepDraw; congr 1; funext pt
      by_cases hpt : pt ∈ clockDevParts H R
      · have hptS : pt ∈ S_pre := Or.inl hpt
        cases pt <;> simp [clockDevParts] at hpt
        all_goals simp [keepParts, hptS, clockDevParts, Draw.ofParts, Draw.part]
      · simp [keepParts, hpt]
    have ht0 : readyAtM f b (keepDraw S_pre d) = readyAtM f b d := by
      rw [← keepDraw_clockDev_readyAtM f b (keepDraw S_pre d), hcd, keepDraw_clockDev_readyAtM]
    have hhp : (keepDraw S_pre d).hostPaused m.sender = d.hostPaused m.sender := by
      have hm : Part.hostPaused (R := R) m.sender ∈ S_pre := Or.inr (Or.inl rfl)
      classical simp [keepDraw, keepParts, hm, Draw.ofParts, Draw.part]
    have hlp : (keepDraw S_pre d).linkPaused m.sender j = d.linkPaused m.sender j := by
      have hm : Part.linkPaused (R := R) m.sender j ∈ S_pre := Or.inr (Or.inr rfl)
      classical simp [keepDraw, keepParts, hm, Draw.ofParts, Draw.part]
    simp only [Z, wiredW1Of, wiredW2Of, ht0, hhp, hlp]
  have hind : IndepFun (fun ω => Z (D ω)) (fun ω => (D ω).outage m.sender j) P :=
    ((indepFun_keepDraw_of_disjoint hD hdis).comp hZm hm_out).congr
      (ae_of_all _ fun ω => hZ_keep (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  have hSm : MeasurableSet {q : ((ℝ × ℝ) × Time) × (Time → ℝ) |
      (0 < q.1.1.1 ∨ 0 < q.1.1.2) ∧ 0 < backlogM q.2 q.1.2} :=
    ((measurableSet_Ioi.preimage (measurable_fst.comp (measurable_fst.comp measurable_fst))).union
      (measurableSet_Ioi.preimage (measurable_snd.comp (measurable_fst.comp measurable_fst)))).inter
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd
        (measurable_snd.comp measurable_fst)))
  -- Disintegrate over `Z (D ω)` using the product measure `P.map Z ⊗ P.map outage`.
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hZm.comp_aemeasurable hD.aemeasurable)
    (hm_out.comp_aemeasurable hD.aemeasurable)).1 hind
  have hX_out := episodeProcess_outage hD m.sender j
  rw [← sp.houtF_r, ← sp.houtF_l] at hX_out
  have hpre : P {ω | (0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω))
          ∨ 0 < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b (D ω)))
      ∧ 0 < backlogM ((D ω).outage m.sender j)
          (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))}
      = (P.map (Z ∘ D)).prod (P.map ((fun d => d.outage m.sender j) ∘ D))
          {q | (0 < q.1.1.1 ∨ 0 < q.1.1.2) ∧ 0 < backlogM q.2 q.1.2} := by
    rw [← hmap, Measure.map_apply_of_aemeasurable
      ((hZm.comp_aemeasurable hD.aemeasurable).prodMk (hm_out.comp_aemeasurable hD.aemeasurable))
      hSm]
    rfl
  rw [hpre, Measure.prod_apply hSm]
  have hsec : ∀ z : (ℝ × ℝ) × Time,
      (P.map ((fun d => d.outage m.sender j) ∘ D))
        (Prod.mk z ⁻¹' {q | (0 < q.1.1.1 ∨ 0 < q.1.1.2) ∧ 0 < backlogM q.2 q.1.2})
      ≤ (if 0 < z.1.1 ∨ 0 < z.1.2 then ENNReal.ofReal sp.outF.load else 0) := fun z => by
    by_cases hz : 0 < z.1.1 ∨ 0 < z.1.2
    · simp only [hz, ↓reduceIte]
      have hset : Prod.mk z ⁻¹' {q : ((ℝ × ℝ) × Time) × (Time → ℝ) |
            (0 < q.1.1.1 ∨ 0 < q.1.1.2) ∧ 0 < backlogM q.2 q.1.2}
          = (fun x : Time → ℝ => backlogM (id x) z.2) ⁻¹' Set.Ioi 0 := by ext x; simp [hz]
      rw [hset, Measure.map_apply_of_aemeasurable (hm_out.comp_aemeasurable hD.aemeasurable)
        (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_id measurable_const))]
      exact sp.houtF.measure_pos_le hX_out z.2
    · simp only [hz, ↓reduceIte]
      have hset : Prod.mk z ⁻¹' {q : ((ℝ × ℝ) × Time) × (Time → ℝ) |
            (0 < q.1.1.1 ∨ 0 < q.1.1.2) ∧ 0 < backlogM q.2 q.1.2} = ∅ := by ext x; simp [hz]
      rw [hset, measure_empty]
  have hAz : MeasurableSet {z : (ℝ × ℝ) × Time | 0 < z.1.1 ∨ 0 < z.1.2} :=
    (measurableSet_Ioi.preimage (measurable_fst.comp measurable_fst)).union
      (measurableSet_Ioi.preimage (measurable_snd.comp measurable_fst))
  refine (lintegral_mono hsec).trans ?_
  have hind_eq : (fun z : (ℝ × ℝ) × Time =>
      if 0 < z.1.1 ∨ 0 < z.1.2 then ENNReal.ofReal sp.outF.load else 0)
      = Set.indicator {z : (ℝ × ℝ) × Time | 0 < z.1.1 ∨ 0 < z.1.2}
          (fun _ => ENNReal.ofReal sp.outF.load) := by
    ext z; simp [Set.indicator]
  rw [hind_eq, lintegral_indicator_const hAz,
    Measure.map_apply_of_aemeasurable (hZm.comp_aemeasurable hD.aemeasurable) hAz,
    mul_comm, ENNReal.ofReal_mul (add_nonneg sp.epF.hostTx_valid.load_nonneg
      sp.epF.linkPause_valid.load_nonneg)]
  refine mul_le_mul' ?_ le_rfl
  have hhp : P {ω | 0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω))}
      ≤ ENNReal.ofReal sp.epF.hostTx.load := by
    have hX := episodeProcess_hostPaused hD m.sender
    rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX
    exact measure_mem_le_of_indepFun (hm_t0.comp_aemeasurable hD.aemeasurable)
      (hm_hp0.comp_aemeasurable hD.aemeasurable)
      (indepFun_clockDev_hostPaused hD m.sender hm_t0 (keepDraw_clockDev_readyAtM f b))
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst))
      fun t => sp.epF.hostTx_valid.measure_pos_le hX t
  have hlp : P {ω | 0 < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b (D ω))}
      ≤ ENNReal.ofReal sp.epF.linkPause.load := by
    have hX := episodeProcess_linkPaused hD m.sender j
    rw [← sp.epF.linkPause_rate, ← sp.epF.linkPause_law] at hX
    exact measure_mem_le_of_indepFun (hm_t0.comp_aemeasurable hD.aemeasurable)
      (hm_lp0.comp_aemeasurable hD.aemeasurable)
      (indepFun_clockDev_linkPaused hD m.sender j hm_t0 (keepDraw_clockDev_readyAtM f b))
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst))
      fun t => sp.epF.linkPause_valid.measure_pos_le hX t
  rw [ENNReal.ofReal_add sp.epF.hostTx_valid.load_nonneg sp.epF.linkPause_valid.load_nonneg]
  exact (measure_union_le _ _).trans (add_le_add hhp hlp)

/-- Probability that `wiredArqTrig` holds AND `outage m.sender j` jumps on `[t₀, t₀ + L]`:
at most `(sp.outF.load + loss) * (sp.outF.rate * L)`. -/
private theorem measure_wiredArqTrig_inter_outJump_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j) {L : ℝ} (hL : 0 ≤ L) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ 0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω) + L)
            - valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω))}
      ≤ ENNReal.ofReal ((sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L)) := by
  have _ := hD.prob
  have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
  have hX := episodeProcess_outage hD m.sender j
  rw [← sp.houtF_r, ← sp.houtF_l] at hX
  let hm_out : Measurable fun d : Draw H R => d.outage m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
  let hm_t0 := measurable_readyAtM f b
  have hind := indepFun_clockDev_outage hD m.sender j hm_t0 (keepDraw_clockDev_readyAtM f b)
  let E_j : Set (Draw H R) := {d | 0 < valueAfter (d.outage m.sender j) (readyAtM f b d + L)
    - valueAfter (d.outage m.sender j) (readyAtM f b d)}
  have hEj_m : MaskInvariant E_j := by
    refine ⟨measurableSet_Ioi.preimage ((measurable_valueAfter_comp hm_out (hm_t0.add_const L)).sub
      (measurable_valueAfter_comp hm_out hm_t0)), fun c d => ?_⟩
    have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
      rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
        keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
    simp only [E_j, Set.mem_ofPred_eq, hr, maskDraw_outage]
  have hcov : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ E_j}
      ⊆ {ω | 0 < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω)) ∧ D ω ∈ E_j}
        ∪ {ω | D ω ∈ E_j ∧ D ω ∈ wiredDrop0 f p la j b} := by
    rintro ω ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1.2.2, h2⟩
    · exact Or.inr ⟨h2, h1⟩
  have ht1 : P {ω | 0 < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω)) ∧ D ω ∈ E_j}
      ≤ ENNReal.ofReal (sp.outF.load * (sp.outF.rate * L)) := by
    have hSm : MeasurableSet {q : Time × (Time → ℝ) | 0 < backlogM q.2 q.1
        ∧ 0 < valueAfter q.2 (q.1 + L) - valueAfter q.2 q.1} :=
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)).inter
        (measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
          (measurable_fst.add_const L)).sub
            (measurable_valueAfter_comp measurable_snd measurable_fst)))
    refine measure_mem_le_of_indepFun (hm_t0.comp_aemeasurable hD.aemeasurable)
      (hm_out.comp_aemeasurable hD.aemeasurable) hind hSm fun t => ?_
    have hEq : {ω | 0 < backlogM ((D ω).outage m.sender j) t
          ∧ 0 < valueAfter ((D ω).outage m.sender j) (t + L)
              - valueAfter ((D ω).outage m.sender j) t}
        = {ω | 0 < backlogM ((D ω).outage m.sender j) t}
          ∩ {ω | 0 < (D ω).outage m.sender j (t + L) - (D ω).outage m.sender j t} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
    change P {ω | 0 < backlogM ((D ω).outage m.sender j) t
        ∧ 0 < valueAfter ((D ω).outage m.sender j) (t + L)
            - valueAfter ((D ω).outage m.sender j) t} ≤ _
    rw [hEq]
    have hind' := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hL
    have hmul : P ({ω | 0 < backlogM ((D ω).outage m.sender j) t}
          ∩ {ω | 0 < (D ω).outage m.sender j (t + L) - (D ω).outage m.sender j t})
        = P {ω | 0 < backlogM ((D ω).outage m.sender j) t}
          * P {ω | 0 < (D ω).outage m.sender j (t + L) - (D ω).outage m.sender j t} :=
      hind'.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Ioi 0)
        measurableSet_Ioi measurableSet_Ioi
    rw [hmul, ENNReal.ofReal_mul sp.houtF.load_nonneg]
    refine mul_le_mul' (sp.houtF.measure_pos_le hX t)
      ((measure_increment_pos_le hX t hL).trans (ENNReal.ofReal_le_ofReal ?_))
    linarith [Real.add_one_le_exp (-(sp.outF.rate * L))]
  have ht2 : P {ω | D ω ∈ E_j ∧ D ω ∈ wiredDrop0 f p la j b}
      ≤ ENNReal.ofReal (f.lossProbability m.sender j * (sp.outF.rate * L)) := by
    let hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
    let x₀ := (handoverRule f p j b).message hσ m f la (handoverRule_decided f p j b)
    have h1 := measure_chosen_one_upper_le (S := Set.univ) hD (knownAt_sentBefore _ m f la)
      (measurable_sentBefore hσ) x₀ ((measurableSet_singleton true).preimage measurable_snd)
      (drawLaw_dropped f x₀.link).le hEj_m.1
      (fun t _ => hEj_m.knownAt (knownAt_sentBefore _ m f la t))
    have hEj_le : P {ω | D ω ∈ E_j} ≤ ENNReal.ofReal (sp.outF.rate * L) := by
      have hSm : MeasurableSet {q : Time × (Time → ℝ) |
          0 < valueAfter q.2 (q.1 + L) - valueAfter q.2 q.1} :=
        measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
          (measurable_fst.add_const L)).sub
            (measurable_valueAfter_comp measurable_snd measurable_fst))
      refine measure_mem_le_of_indepFun (hm_t0.comp_aemeasurable hD.aemeasurable)
        (hm_out.comp_aemeasurable hD.aemeasurable) hind hSm fun t => ?_
      have hEq : {ω | 0 < valueAfter ((D ω).outage m.sender j) (t + L)
            - valueAfter ((D ω).outage m.sender j) t}
          = {ω | 0 < (D ω).outage m.sender j (t + L) - (D ω).outage m.sender j t} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
      change P {ω | 0 < valueAfter ((D ω).outage m.sender j) (t + L)
          - valueAfter ((D ω).outage m.sender j) t} ≤ _
      rw [hEq]
      refine (measure_increment_pos_le hX t hL).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [Real.add_one_le_exp (-(sp.outF.rate * L))]
    refine h1.trans ((mul_le_mul' hEj_le le_rfl).trans_eq ?_)
    dsimp only [x₀, SendRule.message, handoverRule, freshOwnRule]
    rw [mul_comm, ← ENNReal.ofReal_mul (f.lossProbability_nonneg m.sender j)]
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ((add_le_add ht1 ht2).trans_eq ?_))
  rw [← ENNReal.ofReal_add (mul_nonneg sp.houtF.load_nonneg (mul_nonneg sp.houtF.rate_nonneg hL))
    (mul_nonneg (f.lossProbability_nonneg m.sender j) (mul_nonneg sp.houtF.rate_nonneg hL))]
  congr 1; ring

/-- Probability that `wiredArqTrig` holds AND `outage m.sender j` is active somewhere on
`[t₀ - gHi, t₀ - gLo]`. -/
private theorem measure_wiredArqTrig_inter_outOld_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j) {gLo gHi : ℝ}
    (hgLo : 0 ≤ gLo) (hgh : gLo ≤ gHi) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ ∃ s ∈ Set.Icc (readyAtM f b (D ω) - gHi) (readyAtM f b (D ω) - gLo),
            0 < backlogM ((D ω).outage m.sender j) s}
      ≤ ENNReal.ofReal (epTwiceElem sp.outF sp.E gLo
          + (sp.outF.load + f.lossProbability m.sender j)
              * (sp.outF.load + sp.outF.rate * (gHi - gLo))) := by
  have _ := hD.prob
  have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
  have hX := episodeProcess_outage hD m.sender j
  rw [← sp.houtF_r, ← sp.houtF_l] at hX
  let hm_out : Measurable fun d : Draw H R => d.outage m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
  let hm_t0 := measurable_readyAtM f b
  have hind := indepFun_clockDev_outage hD m.sender j hm_t0 (keepDraw_clockDev_readyAtM f b)
  let E_past : Set (Draw H R) := {d | 0 < backlogM (d.outage m.sender j) (readyAtM f b d - gHi)
    ∨ 0 < valueAfter (d.outage m.sender j) (readyAtM f b d - gLo)
        - valueAfter (d.outage m.sender j) (readyAtM f b d - gHi)}
  have hEp_m : MaskInvariant E_past := by
    refine ⟨(measurableSet_Ioi.preimage
        (measurable_backlogM_comp hm_out (hm_t0.sub_const gHi))).union
      (measurableSet_Ioi.preimage ((measurable_valueAfter_comp hm_out (hm_t0.sub_const gLo)).sub
        (measurable_valueAfter_comp hm_out (hm_t0.sub_const gHi)))), fun c d => ?_⟩
    have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
      rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
        keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
    simp only [E_past, Set.mem_ofPred_eq, hr, maskDraw_outage]
  have hcov : {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ ∃ s ∈ Set.Icc (readyAtM f b (D ω) - gHi) (readyAtM f b (D ω) - gLo),
            0 < backlogM ((D ω).outage m.sender j) s}
      ⊆ {ω | 0 < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω))
          ∧ ∃ s ∈ Set.Icc (readyAtM f b (D ω) - gHi) (readyAtM f b (D ω) - gLo),
              0 < backlogM ((D ω).outage m.sender j) s}
        ∪ {ω | D ω ∈ E_past ∧ D ω ∈ wiredDrop0 f p la j b} := by
    rintro ω ⟨h1 | h1, s, ⟨hs1, hs2⟩, hspos⟩
    · exact Or.inl ⟨h1.2.2, s, ⟨hs1, hs2⟩, hspos⟩
    · right; refine ⟨?_, h1⟩
      by_contra hnot; simp only [E_past, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hsh := hD.shaped ω
      have hhi0 : GenerativeWorld.backlog ((D ω).outage m.sender j)
          (readyAtM f b (D ω) - gHi) = 0 := by
        rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)]
        exact le_antisymm hnot.1 (backlogM_nonneg (hsh.outage_right m.sender j) _)
      have hflat : (D ω).outage m.sender j (readyAtM f b (D ω) - gLo)
          = (D ω).outage m.sender j (readyAtM f b (D ω) - gHi) := by
        have h2 := hnot.2
        rw [valueAfter_eq (hsh.outage_right m.sender j _),
          valueAfter_eq (hsh.outage_right m.sender j _)] at h2
        linarith [hsh.outage_monotone m.sender j (show readyAtM f b (D ω) - gHi
          ≤ readyAtM f b (D ω) - gLo by linarith)]
      have hs0 := backlog_zero_on_Icc (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)
        hs1 hs2 hhi0 hflat
      rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)] at hs0
      linarith
  have ht1 := measure_outage0_inter_past_active_le sp.houtF sp.hE hX
    (hm_out.comp_aemeasurable hD.aemeasurable) (hm_t0.comp_aemeasurable hD.aemeasurable) hind
    hgLo hgh
  have ht2 : P {ω | D ω ∈ E_past ∧ D ω ∈ wiredDrop0 f p la j b}
      ≤ ENNReal.ofReal (f.lossProbability m.sender j
          * (sp.outF.load + sp.outF.rate * (gHi - gLo))) := by
    let hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
    let x₀ := (handoverRule f p j b).message hσ m f la (handoverRule_decided f p j b)
    have h1 := measure_chosen_one_upper_le (S := Set.univ) hD (knownAt_sentBefore _ m f la)
      (measurable_sentBefore hσ) x₀ ((measurableSet_singleton true).preimage measurable_snd)
      (drawLaw_dropped f x₀.link).le hEp_m.1
      (fun t _ => hEp_m.knownAt (knownAt_sentBefore _ m f la t))
    have hW : 0 ≤ gHi - gLo := sub_nonneg.2 hgh
    have hEp_le : P {ω | D ω ∈ E_past}
        ≤ ENNReal.ofReal (sp.outF.load + sp.outF.rate * (gHi - gLo)) := by
      have hSm : MeasurableSet {q : Time × (Time → ℝ) | 0 < backlogM q.2 (q.1 - gHi)
          ∨ 0 < valueAfter q.2 (q.1 - gLo) - valueAfter q.2 (q.1 - gHi)} :=
        (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd
          (measurable_fst.sub_const gHi))).union
          (measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
            (measurable_fst.sub_const gLo)).sub (measurable_valueAfter_comp measurable_snd
              (measurable_fst.sub_const gHi))))
      refine measure_mem_le_of_indepFun (hm_t0.comp_aemeasurable hD.aemeasurable)
        (hm_out.comp_aemeasurable hD.aemeasurable) hind hSm fun t => ?_
      have hEq : {ω | 0 < backlogM ((D ω).outage m.sender j) (t - gHi)
            ∨ 0 < valueAfter ((D ω).outage m.sender j) (t - gLo)
                - valueAfter ((D ω).outage m.sender j) (t - gHi)}
          = {ω | 0 < backlogM ((D ω).outage m.sender j) (t - gHi)}
            ∪ {ω | 0 < (D ω).outage m.sender j ((t - gHi) + (gHi - gLo))
                - (D ω).outage m.sender j (t - gHi)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union,
          show t - gHi + (gHi - gLo) = t - gLo by ring]
        rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
      change P {ω | 0 < backlogM ((D ω).outage m.sender j) (t - gHi)
          ∨ 0 < valueAfter ((D ω).outage m.sender j) (t - gLo)
              - valueAfter ((D ω).outage m.sender j) (t - gHi)} ≤ _
      rw [hEq, ENNReal.ofReal_add sp.houtF.load_nonneg (mul_nonneg sp.houtF.rate_nonneg hW)]
      refine (measure_union_le _ _).trans (add_le_add (sp.houtF.measure_pos_le hX (t - gHi)) ?_)
      refine (measure_increment_pos_le hX (t - gHi) hW).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [Real.add_one_le_exp (-(sp.outF.rate * (gHi - gLo)))]
    refine h1.trans ((mul_le_mul' hEp_le le_rfl).trans_eq ?_)
    dsimp only [x₀, SendRule.message, handoverRule, freshOwnRule]
    rw [mul_comm, ← ENNReal.ofReal_mul (f.lossProbability_nonneg m.sender j)]
  have htw_nn : 0 ≤ epTwiceElem sp.outF sp.E gLo := by
    unfold epTwiceElem
    have := sp.houtF.load_nonneg; have := sp.houtF.rate_nonneg
    have := sp.houtF.longer_nonneg sp.hE hgLo
    exact le_min ‹0 ≤ sp.outF.load› (by positivity)
  have hW : 0 ≤ gHi - gLo := sub_nonneg.2 hgh
  have hp_nn : 0 ≤ sp.outF.load + sp.outF.rate * (gHi - gLo) :=
    add_nonneg sp.houtF.load_nonneg (mul_nonneg sp.houtF.rate_nonneg hW)
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ((add_le_add ht1 ht2).trans_eq ?_))
  rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg sp.houtF.load_nonneg hp_nn)
    (mul_nonneg (f.lossProbability_nonneg m.sender j) hp_nn),
    ← ENNReal.ofReal_add htw_nn (add_nonneg (mul_nonneg sp.houtF.load_nonneg hp_nn)
      (mul_nonneg (f.lossProbability_nonneg m.sender j) hp_nn))]
  congr 1; ring

/-- Shared fresh-path decomposition: any block `b` not held at `cap_b + L` falls into either
capture-origin failure, `canSendSoonBad`, fresh delay `> L_net`, dirty outage, OR
`wiredArqTrig ∧ orig_b ∧ can_b ∧ ¬ held`. -/
private theorem measure_wired_not_held_fresh_split (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} {L τ e_cap Bp_can : ℝ} (sp : WiredArqSpecs m f (m.host r))
    (fp : WiredFreshParams m f (paramsOfTold m lookahead c u adaptTime) (m.host r) sp L τ e_cap)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (b : ℕ)
    (hb_orig : 2 * (paramsOfTold m lookahead c u adaptTime).devWin + fp.bud_cap.spill ≤ b)
    (hτ : 0 ≤ τ) (hBp_can : 0 ≤ Bp_can) (N_can : ℕ)
    (hmsg_can : (m.captureBuffer + N_can)
      + (paramsOfTold m lookahead c u adaptTime).fecParities
          * ((m.captureBuffer + N_can) / ((paramsOfTold m lookahead c u adaptTime).fecK : ℕ) + 1)
      + ((paramsOfTold m lookahead c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m lookahead c u adaptTime).freshMsgs)
    (hfr_can : (paramsOfTold m lookahead c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m lookahead c u adaptTime).freshFrames)
    (hkeep_fit : τ + Bp_can < Real.exp (-m.clockTolerance)
      * ((((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate))
    (hN_can : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N_can + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    (hEp_can : Real.exp (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))
      ≤ sp.Ep (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))) :
    let p := paramsOfTold m lookahead c u adaptTime
    let j := m.host r
    P {ω | ¬ (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
            ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
          ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la j
              ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ fp.bud_cap.originFail f m.sender fp.E_cap fp.θh fp.Mh
        + ENNReal.ofReal (wiredFreshFailProb fp Bp_can)
        + P {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ CaptureOrigin m (world ω) p.devWin e_cap b
            ∧ CanSendSoon f (ToldConfig.ofTold m) p (world ω) la j τ (D ω) b
            ∧ ¬ (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
                  ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
                ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la j
                    ((D ω).captureAt f (b * m.devBlockSize none) + L)} := by
  intro p j
  set cfg := ToldConfig.ofTold m
  have hae_run := ae_runOfDraw hD hB hex lookahead c u hadapt la
  have hae_clean := ae_wiredPairClean hD sp.hscF sp.hccF sp.hsjfF sp.hcjfF sp.hsrF
    sp.hscR sp.hccR sp.hsjfR sp.hcjfR sp.hsrR
  let E_orig : Set Ω := {ω | 2 * p.devWin + fp.bud_cap.spill ≤ b
    ∧ ¬ CaptureOrigin m (world ω) p.devWin (deviceErr m f none p.devWin fp.E_cap fp.B_cap) b}
  let E_can : Set Ω := {ω | D ω ∈ canSendSoonBad f τ Bp_can b}
  let E_del : Set Ω := {ω | CanSend cfg p (world ω) la j b
    ∧ readyAtM f b (D ω) + fp.L_net
        < (D ω).observed f m.sender j ((world ω).source.handed b) (handoverNumber f p la j b (D ω))}
  let E_dir : Set Ω := {ω | (0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω))
        ∨ 0 < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b (D ω)))
    ∧ 0 < backlogM ((D ω).outage m.sender j)
        (readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)))}
  let E_arq : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ CaptureOrigin m (world ω) p.devWin e_cap b
    ∧ CanSendSoon f cfg p (world ω) la j τ (D ω) b
    ∧ ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j
            ((D ω).captureAt f (b * m.devBlockSize none) + L)}
  have hcov : {ω | ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
          ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j
              ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ᵐ[P] (E_orig ∪ ((E_can ∪ E_del) ∪ E_dir)) ∪ E_arq := by
    filter_upwards [hae_run, hae_clean] with ω hR hclean hmiss
    by_cases horig : CaptureOrigin m (world ω) p.devWin
        (deviceErr m f none p.devWin fp.E_cap fp.B_cap) b
    · have horig_e : CaptureOrigin m (world ω) p.devWin e_cap b := by
        obtain ⟨o, ho1, ho2⟩ := horig; exact ⟨o, ho1, ho2.trans fp.he_cap_fit⟩
      by_cases hcan_bad : D ω ∈ canSendSoonBad f τ Bp_can b
      · exact Or.inl (Or.inr (Or.inl (Or.inl hcan_bad)))
      · have hcan_b : CanSendSoon f cfg p (world ω) la j τ (D ω) b := by
          simp only [canSendSoonBad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcan_bad
          obtain ⟨hreadyM, hpM⟩ := hcan_bad
          rw [Draw.captureAtM_eq hR.regular] at hreadyM hpM
          rw [valueAfter_eq (hR.shaped.hostPaused_right m.sender _),
            valueAfter_eq (hR.shaped.hostPaused_right m.sender _)] at hpM
          have hge : (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1)
              ≤ readyAtM f b (D ω) := by
            have := captureAt_add_le_readyAtM hR.regular hR.shaped (b := b) le_rfl
            rwa [sub_self, mul_zero, add_zero] at this
          have hbk := backlog_le_window_of_mem (hR.shaped.hostPaused_monotone m.sender) hge hreadyM
          rw [← backlog_eq_backlogM (hR.shaped.hostPaused_monotone m.sender)
            (hR.shaped.hostPaused_right m.sender)] at hpM
          exact canSendSoon_of_good (hB ω) hex hR.regular hR.shaped p hnodup la j hmsg_can hfr_can
            hkeep_fit hN_can hreadyM (hbk.trans hpM)
        obtain ⟨n, l, first, cr, tgt, info, hfat, hget, ht_eq, hnum_eq⟩ :=
          handoverNumber_spec_cs hR (host_mem_remotes sp.hne) hcan_b.2
        have hbad := own_symbol_held_or_bad hR.sender hR.first hR.deliver hR.passes hget
          rfl rfl hmiss
        have hbad' : EpisodeLossAt f (D ω) m.sender j ((world ω).source.handed b)
            ∨ (D ω).dropped m.sender j (handoverNumber f p la j b (D ω)) = true
            ∨ (D ω).captureAt f (b * m.devBlockSize none) + L
                < (D ω).observed f m.sender j ((world ω).source.handed b)
                    (handoverNumber f p la j b (D ω)) := by
          dsimp only at hbad
          change EpisodeLossAt f (D ω) m.sender j
              ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime (world ω) la n)
            ∨ (D ω).dropped m.sender j
                (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
                  m.sender j n l) = true
            ∨ (D ω).captureAt f (b * m.devBlockSize none) + L
                < (D ω).observed f m.sender j
                    ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime (world ω) la n)
                    (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
                      m.sender j n l) at hbad
          rwa [ht_eq, ← hnum_eq] at hbad
        rcases hbad' with hep | hdrop | hobs
        · -- `EpisodeLossAt` on a clean wired link forces `0 < backlog outage` at release.
          have hout_rel : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j)
              ((D ω).released m.sender j ((world ω).source.handed b)) := by
            unfold EpisodeLossAt at hep
            rcases hep with h | ⟨-, h⟩
            · exact h
            · rw [hclean.slF] at h; exact absurd h (lt_irrefl 0)
          have hrel_eq : (D ω).released m.sender j ((world ω).source.handed b)
              = readyAtM f b (D ω) + (wiredW1Of f b (D ω) + wiredW2Of f j b (D ω)) := by
            have hhand : (world ω).source.handed b
                = (D ω).leaves m.sender (readyAtM f b (D ω)) := by
              rw [hR.handed b]; unfold Draw.handedAtM Draw.leaves readyAtM; dsimp only
              rw [GenerativeWorld.backlogM_eq (hR.shaped.hostPaused_monotone m.sender)
                (hR.shaped.hostPaused_right m.sender) (GenerativeWorld.isBacklog_backlog
                  (hR.regular.hostPaused_tame m.sender) (hR.shaped.hostPaused_monotone m.sender) _)]
            have hlv : (D ω).leaves m.sender ((world ω).source.handed b)
                = readyAtM f b (D ω) + wiredW1Of f b (D ω) := by
              rw [hhand]; unfold Draw.leaves wiredW1Of; dsimp only
              rw [backlog_eq_backlogM (hR.shaped.hostPaused_monotone m.sender)
                  (hR.shaped.hostPaused_right m.sender),
                backlog_eq_backlogM (hR.shaped.hostPaused_monotone m.sender)
                  (hR.shaped.hostPaused_right m.sender)]
              ring
            unfold Draw.released wiredW2Of
            rw [hlv, backlog_eq_backlogM (hR.shaped.linkPaused_monotone m.sender j)
              (hR.shaped.linkPaused_right m.sender j)]
            ring
          rw [backlog_eq_backlogM (hR.shaped.outage_monotone m.sender j)
            (hR.shaped.outage_right m.sender j), hrel_eq] at hout_rel
          by_cases hclean0 : backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω)) = 0
              ∧ backlogM ((D ω).linkPaused m.sender j) (readyAtM f b (D ω)) = 0
          · have hW10 : wiredW1Of f b (D ω) = 0 := by
              unfold wiredW1Of; dsimp only; rw [hclean0.1, add_zero, hclean0.1, add_zero]
            have hW20 : wiredW2Of f j b (D ω) = 0 := by
              unfold wiredW2Of; rw [hW10, add_zero, hclean0.2]
            rw [hW10, hW20, add_zero, add_zero] at hout_rel
            exact Or.inr ⟨Or.inl ⟨hclean0.1, hclean0.2, hout_rel⟩, horig_e, hcan_b, hmiss⟩
          · push Not at hclean0
            refine Or.inl (Or.inr (Or.inr ⟨?_, hout_rel⟩))
            by_cases hh : 0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω))
            · exact Or.inl hh
            · have hh0 : backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω)) = 0 :=
                le_antisymm (not_lt.1 hh) (backlogM_nonneg (hR.shaped.hostPaused_right m.sender) _)
              exact Or.inr (lt_of_le_of_ne
                (backlogM_nonneg (hR.shaped.linkPaused_right m.sender j) _)
                (Ne.symm (hclean0 hh0)))
        · -- `d.dropped = true` → `D ω ∈ wiredDrop0`!
          have hdrop0 : D ω ∈ wiredDrop0 f p la j b := by
            refine ⟨toLex (n, l), Set.mem_univ _, hfat, ?_⟩
            change (D ω).dropped m.sender j (sentBefore _ m f la (toLex (n, l)) (D ω) (m.sender, j))
              = true
            rwa [← handoverNumber_eq hfat]
          exact Or.inr ⟨Or.inr hdrop0, horig_e, hcan_b, hmiss⟩
        · -- Late fresh arrival → `E_del`!
          have hcap_gap : readyAtM f b (D ω) - (D ω).captureAt f (b * m.devBlockSize none)
              ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) + τ := by
            have hbs := m.devBlockSize_pos none
            have hle_i : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
              have : (b + 1) * m.devBlockSize none
                  = b * m.devBlockSize none + m.devBlockSize none := by ring
              omega
            have hdev := (hR.regular.deviceTime_sub_bounds none
              ((D ω).timeOf f m.sender f.captureStart)
              (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le)).2
            have hsub : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
                - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
                = ((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
              rw [← sub_div, ← Nat.cast_sub hle_i]; congr 2
              have : (b + 1) * m.devBlockSize none
                  = b * m.devBlockSize none + m.devBlockSize none := by ring
              omega
            have hcb1 := hcan_b.1; rw [hsub] at hdev; unfold Draw.captureAt at *; linarith
          exact Or.inl (Or.inr (Or.inl (Or.inr
            ⟨hcan_b.2, by linarith [hobs, hcap_gap, fp.hL_net_fit]⟩)))
    · exact Or.inl (Or.inl ⟨hb_orig, horig⟩)
  have hP_orig : P E_orig ≤ fp.bud_cap.originFail f m.sender fp.E_cap fp.θh fp.Mh :=
    streaming_captureOrigin_index_fail_le hD (fun ω => (hB ω).toDevices) fp.hκ fp.hsubH fp.hstH
      fp.hh_calm fp.bud_cap (idx := fun _ => b) measurable_const (fun _ => rfl) fp.hE_cap fp.hB_cap
  have hP_can := measure_canSendSoonBad_le hD sp hτ hBp_can hEp_can b
  have hP_del := measure_chosen_freshOwn_delay_wired_le hD hB hex lookahead c u hadapt la sp.hne b
    sp.hscF sp.hccF sp.hsjfF sp.hcjfF sp.epF sp.jbF sp.hE fp.hm₁ fp.hg₁ fp.hm₂ fp.hg₂ fp.hm_op
    fp.hB_ep fp.hb_tx fp.hb_op fp.hb_rx fp.hsum_fresh fp.hEp_tx fp.hEp_rx
  have hP_dir := measure_wired_out0Dirty_le hD b sp
  refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  refine (measure_union_le _ _).trans (add_le_add hP_orig ?_)
  refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add hP_can hP_del)) hP_dir)).trans_eq ?_
  have hn1 : 0 ≤ readyAtTail m sp.θd sp.Md τ + canPauseTail sp.epF.hostTx sp.E sp.Ep τ Bp_can :=
    add_nonneg (readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M]))
      (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE hτ hBp_can hEp_can)
  have hn2 : 0 ≤ wiredFreshDelayBound f sp.epF sp.jbF sp.E sp.Ep fp.m₁ fp.g₁ fp.m₂ fp.g₂ fp.m_op
      fp.B_ep fp.b_tx fp.b_op fp.b_rx := wiredFreshDelayBound_nonneg fp
  have hn3 : 0 ≤ (sp.epF.hostTx.load + sp.epF.linkPause.load) * sp.outF.load :=
    mul_nonneg (add_nonneg sp.epF.hostTx_valid.load_nonneg sp.epF.linkPause_valid.load_nonneg)
      sp.houtF.load_nonneg
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3]
  rfl

/-- Closed-form 1-tier wired per-block miss probability (excluding `bud_cap.originFail`). -/
def wired1TierFailProb {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (fp : WiredFreshParams m f p j sp L pl.τ pl.e_cap) (bud : WiredArqProbBudget pl sp) : ℝ :=
  wiredFreshFailProb fp bud.Bp_can
  + wiredArqNonOutProb bud
  + (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L)
  + sp.outF.longer sp.E pl.deltaTrig
  + (epTwiceElem sp.outF sp.E pl.gLoOld
    + (sp.outF.load + f.lossProbability m.sender j)
        * (sp.outF.load + sp.outF.rate * (pl.gHiOld - pl.gLoOld)))

/-- Closed-form 2-tier wired per-block miss probability (excluding `bud_cap.originFail`) combining
two plans `pl₁, pl₂` sharing `(L, τ, e_cap)` with `pl₁.k_trig ≤ pl₂.k_trig` and
`pl₂.gLoOld ≤ pl₁.gLoOld`. -/
def wired2TierFailProb {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl₁ pl₂ : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (fp : WiredFreshParams m f p j sp L pl₁.τ pl₁.e_cap)
    (bud₁ : WiredArqProbBudget pl₁ sp) (bud₂ : WiredArqProbBudget pl₂ sp) : ℝ :=
  wiredFreshFailProb fp bud₁.Bp_can
  + wiredArqNonOutProb bud₁ + wiredArqNonOutProb bud₂
  + (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L)
  + sp.outF.longer sp.E pl₂.deltaTrig
  + (sp.outF.longer sp.E (pl₂.gLoOld + pl₁.deltaTrig)
    + sp.outF.load * (sp.outF.rate * pl₂.gLoOld)
    + (sp.outF.load + sp.outF.rate * (pl₂.gHiOld - pl₂.gLoOld))
        * sp.outF.longer sp.E pl₁.deltaTrig)
  + (epTwiceElem sp.outF sp.E pl₁.gLoOld
    + (sp.outF.load + f.lossProbability m.sender j)
        * (sp.outF.load + sp.outF.rate * (pl₁.gHiOld - pl₁.gLoOld)))

omit [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem wiredPlan_gLo_le_gHi {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) (hbatch_pos : 0 < p.arqBatchCap) :
    0 ≤ pl.gLoOld ∧ pl.gLoOld ≤ pl.gHiOld := by
  have hM_eq : pl.M_abs + 1 = pl.N_t * p.arqBatchCap := by
    unfold WiredArqPlan.M_abs; have := Nat.mul_pos pl.hNt hbatch_pos; omega
  have hgLo : 0 ≤ pl.gLoOld := by
    have hfit := pl.hOld_fit; unfold WiredArqPlan.gLoOld; rw [hM_eq]
    linarith [(f.roundTrip_pos m.sender j).le, pl.hB_old]
  have hle : pl.gLoOld ≤ pl.gHiOld := by
    unfold WiredArqPlan.gLoOld WiredArqPlan.gHiOld
    have hexp : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
      Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
    have hnum : (((pl.M_abs + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        ≤ (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ bud.hM_lt_cache))
        m.rate_pos.le
    have hmul := mul_le_mul hexp hnum (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
      (Real.exp_pos _).le
    linarith [pl.hτ]
  exact ⟨hgLo, hle⟩

/-- **Unconditional 1-tier wired ARQ delivery theorem**
(`streaming_algo_block_not_held_wired_1tier_uncond_le`): bounds the per-block miss probability at
deadline `captureAt (b * bs) + L` directly on `adaptiveCodedSolutionOfTold` with zero conditional
run hypotheses. -/
theorem streaming_algo_block_not_held_wired_1tier_uncond_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} {L : ℝ} (sp : WiredArqSpecs m f (m.host r))
    (pl : WiredArqPlan m f (paramsOfTold m lookahead c u adaptTime) (m.host r) L)
    (fp : WiredFreshParams m f (paramsOfTold m lookahead c u adaptTime)
      (m.host r) sp L pl.τ pl.e_cap)
    (bud : WiredArqProbBudget pl sp)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup)
    (htick : 0 < (paramsOfTold m lookahead c u adaptTime).tick)
    (hpace_win : 3 * (paramsOfTold m lookahead c u adaptTime).tick / 4
      ≤ (ToldConfig.ofTold m).rateBound)
    (hmsg_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound
        / (3 * (paramsOfTold m lookahead c u adaptTime).tick / 4)) + 1)
      * (paramsOfTold m lookahead c u adaptTime).arqBatchCap
      ≤ (paramsOfTold m lookahead c u adaptTime).retxMsgs)
    (hfr_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound
        / (3 * (paramsOfTold m lookahead c u adaptTime).tick / 4)) + 1)
      * (paramsOfTold m lookahead c u adaptTime).arqBatchCap * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m lookahead c u adaptTime).retxFrames)
    (hcap_big : (Nat.floor ((paramsOfTold m lookahead c u adaptTime).retxCooldown
        / (3 * (paramsOfTold m lookahead c u adaptTime).tick / 4)) + 2)
      * (paramsOfTold m lookahead c u adaptTime).arqBatchCap
      ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap)
    (hbatch_pos : 0 < (paramsOfTold m lookahead c u adaptTime).arqBatchCap)
    (hfb_room : ⌊(ToldConfig.ofTold m).rateBound
        / (paramsOfTold m lookahead c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m lookahead c u adaptTime).fbMsgs)
    (hcap_ge2 : 2 ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap)
    (b : ℕ) (hb_orig : 2 * (paramsOfTold m lookahead c u adaptTime).devWin + fp.bud_cap.spill ≤ b) :
    let p := paramsOfTold m lookahead c u adaptTime
    P {ω | ¬ (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
            ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
          ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la (m.host r)
              ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ fp.bud_cap.originFail f m.sender fp.E_cap fp.θh fp.Mh
        + ENNReal.ofReal (wired1TierFailProb fp bud) := by
  intro p
  let j := m.host r
  set cfg := ToldConfig.ofTold m
  have hsplit := measure_wired_not_held_fresh_split hD hB hex lookahead c u hadapt la sp fp hnodup
    b hb_orig pl.hτ bud.hBp_can bud.N_can bud.hmsg_can bud.hfr_can bud.hkeep_fit bud.hN_can
    bud.hEp_can
  have hae_run := ae_runOfDraw hD hB hex lookahead c u hadapt la
  have hae_clean := ae_wiredPairClean hD sp.hscF sp.hccF sp.hsjfF sp.hcjfF sp.hsrF
    sp.hscR sp.hccR sp.hsjfR sp.hcjfR sp.hsrR
  let S_arq : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ CaptureOrigin m (world ω) p.devWin pl.e_cap b
    ∧ CanSendSoon f cfg p (world ω) la j pl.τ (D ω) b
    ∧ ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j
            ((D ω).captureAt f (b * m.devBlockSize none) + L)}
  let E_nonOut : Set Ω :=
    {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredArqNonOutBad pl sp bud la b}
  let E_jump : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ 0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω) + L)
        - valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω))}
  let E_trig : Set Ω := {ω | pl.deltaTrig < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω))}
  let E_old : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ ∃ s ∈ Set.Icc (readyAtM f b (D ω) - pl.gHiOld) (readyAtM f b (D ω) - pl.gLoOld),
        0 < backlogM ((D ω).outage m.sender j) s}
  have hcov : S_arq ≤ᵐ[P] (E_nonOut ∪ E_jump) ∪ (E_trig ∪ E_old) := by
    filter_upwards [hae_run, hae_clean] with ω hR hclean ⟨htrig, horig, hcan_b, hmiss⟩
    by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hn_no, hn_j⟩, ⟨hn_tr, hn_old⟩⟩ := hnot
    have hnot_no : D ω ∉ wiredArqNonOutBad pl sp bud la b := fun h => hn_no ⟨htrig, h⟩
    have hno_jump : (D ω).outage m.sender j (readyAtM f b (D ω) + L)
        = (D ω).outage m.sender j (readyAtM f b (D ω)) := by
      have hle : ¬ (0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω) + L)
          - valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω))) := fun h => hn_j ⟨htrig, h⟩
      rw [valueAfter_eq (hR.shaped.outage_right m.sender j _),
        valueAfter_eq (hR.shaped.outage_right m.sender j _)] at hle
      linarith [not_lt.1 hle, hR.shaped.outage_monotone m.sender j
        (show readyAtM f b (D ω) ≤ readyAtM f b (D ω) + L by linarith [bud.hL_nn])]
    have hcan_tr : CanSendSoon f cfg p (world ω) la j pl.τ (D ω) (b + pl.k_trig) := by
      apply canSendSoon_of_not_bad bud (hB ω) hex hR.regular hR.shaped hnodup la
      intro h; apply hnot_no; unfold wiredArqNonOutBad
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    have hout_tr : GenerativeWorld.backlog ((D ω).outage m.sender j)
        (readyAtM f (b + pl.k_trig) (D ω)) = 0 := by
      by_contra hne
      have hpos : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j)
          (readyAtM f (b + pl.k_trig) (D ω)) :=
        lt_of_le_of_ne (backlog_nonneg _ _) (Ne.symm hne)
      exact hn_tr (deltaTrig_lt_backlogM_of_outTrig pl bud hR.regular hR.shaped htick hcan_b
        hcan_tr hno_jump hpos)
    have hout_old : pl.M_abs < b →
        ∀ t ∈ Set.Icc (readyAtM f b (D ω) - pl.gHiOld) (readyAtM f b (D ω) - pl.gLoOld),
          GenerativeWorld.backlog ((D ω).outage m.sender j) t = 0 := fun _ t ht => by
      by_contra hne
      have hpos : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j) t :=
        lt_of_le_of_ne (backlog_nonneg _ _) (Ne.symm hne)
      rw [backlog_eq_backlogM (hR.shaped.outage_monotone m.sender j)
        (hR.shaped.outage_right m.sender j)] at hpos
      exact hn_old ⟨htrig, t, ht, hpos⟩
    have hgood := wiredArqGood_of_not_bad pl sp bud (hB ω) hR hex hnodup htick hbatch_pos hclean
      horig hcan_b hnot_no hno_jump hout_tr hout_old
    exact hmiss (wired_Nt_tick_held_of_draw (hB ω) hR htick sp.hne hclean hpace_win hmsg_retx
      hfr_retx hcap_big hbatch_pos hfb_room hcap_ge2 pl hgood)
  have hP_no := measure_wiredArqTrig_inter_nonOut_le hD p la b pl sp bud
  have hP_j := measure_wiredArqTrig_inter_outJump_le hD p la b sp bud.hL_nn
  have hP_tr : P E_trig ≤ ENNReal.ofReal (sp.outF.longer sp.E pl.deltaTrig) := by
    have _ := hD.prob
    have hX := episodeProcess_outage hD m.sender j
    rw [← sp.houtF_r, ← sp.houtF_l] at hX
    have hm_out : Measurable fun d : Draw H R => d.outage m.sender j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
    exact measure_mem_le_of_indepFun ((measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable)
      (hm_out.comp_aemeasurable hD.aemeasurable)
      (indepFun_clockDev_outage hD m.sender j (measurable_readyAtM f b)
        (keepDraw_clockDev_readyAtM f b))
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst))
      fun t => sp.houtF.measure_gt_le sp.hE hX t bud.hΔ_trig_nn
  obtain ⟨hgLo, hgh⟩ := wiredPlan_gLo_le_gHi pl bud hbatch_pos
  have hP_old := measure_wiredArqTrig_inter_outOld_le hD p la b sp hgLo hgh
  have hΔ_nn : 0 ≤ pl.deltaTrig := bud.hΔ_trig_nn
  have hP_arq : P S_arq
      ≤ ENNReal.ofReal (wiredArqNonOutProb bud
          + (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L)
          + sp.outF.longer sp.E pl.deltaTrig
          + (epTwiceElem sp.outF sp.E pl.gLoOld
            + (sp.outF.load + f.lossProbability m.sender j)
                * (sp.outF.load + sp.outF.rate * (pl.gHiOld - pl.gLoOld)))) := by
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add hP_no hP_j))
        ((measure_union_le _ _).trans (add_le_add hP_tr hP_old))).trans_eq ?_))
    have hn_no : 0 ≤ wiredArqNonOutProb bud := wiredArqNonOutProb_nonneg bud
    have hn_j : 0 ≤ (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L) :=
      mul_nonneg (add_nonneg sp.houtF.load_nonneg (f.lossProbability_nonneg m.sender j))
        (mul_nonneg sp.houtF.rate_nonneg bud.hL_nn)
    have hn_tr : 0 ≤ sp.outF.longer sp.E pl.deltaTrig := sp.houtF.longer_nonneg sp.hE hΔ_nn
    have hn_old : 0 ≤ epTwiceElem sp.outF sp.E pl.gLoOld
        + (sp.outF.load + f.lossProbability m.sender j)
            * (sp.outF.load + sp.outF.rate * (pl.gHiOld - pl.gLoOld)) := by
      have := sp.houtF.load_nonneg; have := sp.houtF.rate_nonneg
      have := f.lossProbability_nonneg m.sender j
      have := sp.houtF.longer_nonneg sp.hE hgLo; have := sub_nonneg.2 hgh
      have htw : 0 ≤ epTwiceElem sp.outF sp.E pl.gLoOld :=
        le_min ‹0 ≤ sp.outF.load› (by positivity)
      positivity
    rw [← ENNReal.ofReal_add hn_no hn_j, ← ENNReal.ofReal_add hn_tr hn_old,
      ← ENNReal.ofReal_add (add_nonneg hn_no hn_j) (add_nonneg hn_tr hn_old)]
    congr 1; ring
  have hn_fr := wiredFreshFailProb_nonneg fp pl.hτ bud.hBp_can bud.hEp_can
  have hn_arq : 0 ≤ wiredArqNonOutProb bud
      + (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L)
      + sp.outF.longer sp.E pl.deltaTrig
      + (epTwiceElem sp.outF sp.E pl.gLoOld
        + (sp.outF.load + f.lossProbability m.sender j)
            * (sp.outF.load + sp.outF.rate * (pl.gHiOld - pl.gLoOld))) := by
    have := wiredArqNonOutProb_nonneg bud
    have := sp.houtF.load_nonneg; have := sp.houtF.rate_nonneg
    have := f.lossProbability_nonneg m.sender j; have := bud.hL_nn
    have hlt := sp.houtF.longer_nonneg sp.hE hΔ_nn
    have hlg := sp.houtF.longer_nonneg sp.hE hgLo; have := sub_nonneg.2 hgh
    have htw : 0 ≤ epTwiceElem sp.outF sp.E pl.gLoOld :=
      le_min ‹0 ≤ sp.outF.load› (by positivity)
    positivity
  refine hsplit.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine (add_le_add le_rfl hP_arq).trans_eq ?_
  rw [← ENNReal.ofReal_add hn_fr hn_arq]
  unfold wired1TierFailProb; congr 1; ring

/-- **Unconditional 2-tier wired ARQ delivery theorem**
(`streaming_algo_block_not_held_wired_2tier_uncond_le`): combines two ARQ plans `pl₁, pl₂` sharing
`(L, τ, e_cap)` so a block misses ONLY if BOTH plans fail, suppressing the outage-tail bottleneck
by intersecting `pl₁`'s short-trigger outage survival with `pl₂`'s past-window outage activity. -/
theorem streaming_algo_block_not_held_wired_2tier_uncond_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} {L : ℝ} (sp : WiredArqSpecs m f (m.host r))
    (pl₁ pl₂ : WiredArqPlan m f (paramsOfTold m lookahead c u adaptTime) (m.host r) L)
    (hτ_eq : pl₂.τ = pl₁.τ) (he_eq : pl₂.e_cap = pl₁.e_cap)
    (fp : WiredFreshParams m f (paramsOfTold m lookahead c u adaptTime)
      (m.host r) sp L pl₁.τ pl₁.e_cap)
    (bud₁ : WiredArqProbBudget pl₁ sp) (bud₂ : WiredArqProbBudget pl₂ sp)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup)
    (htick : 0 < (paramsOfTold m lookahead c u adaptTime).tick)
    (hpace_win : 3 * (paramsOfTold m lookahead c u adaptTime).tick / 4
      ≤ (ToldConfig.ofTold m).rateBound)
    (hmsg_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound
        / (3 * (paramsOfTold m lookahead c u adaptTime).tick / 4)) + 1)
      * (paramsOfTold m lookahead c u adaptTime).arqBatchCap
      ≤ (paramsOfTold m lookahead c u adaptTime).retxMsgs)
    (hfr_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound
        / (3 * (paramsOfTold m lookahead c u adaptTime).tick / 4)) + 1)
      * (paramsOfTold m lookahead c u adaptTime).arqBatchCap * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m lookahead c u adaptTime).retxFrames)
    (hcap_big : (Nat.floor ((paramsOfTold m lookahead c u adaptTime).retxCooldown
        / (3 * (paramsOfTold m lookahead c u adaptTime).tick / 4)) + 2)
      * (paramsOfTold m lookahead c u adaptTime).arqBatchCap
      ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap)
    (hbatch_pos : 0 < (paramsOfTold m lookahead c u adaptTime).arqBatchCap)
    (hfb_room : ⌊(ToldConfig.ofTold m).rateBound
        / (paramsOfTold m lookahead c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m lookahead c u adaptTime).fbMsgs)
    (hcap_ge2 : 2 ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap)
    (b : ℕ) (hb_orig : 2 * (paramsOfTold m lookahead c u adaptTime).devWin + fp.bud_cap.spill ≤ b) :
    let p := paramsOfTold m lookahead c u adaptTime
    P {ω | ¬ (Finset.Ico (b * (ToldConfig.ofTold m).capBlock)
            ((b + 1) * (ToldConfig.ofTold m).capBlock) : Set ℕ)
          ⊆ heldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la (m.host r)
              ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ fp.bud_cap.originFail f m.sender fp.E_cap fp.θh fp.Mh
        + ENNReal.ofReal (wired2TierFailProb fp bud₁ bud₂) := by
  intro p
  let j := m.host r
  set cfg := ToldConfig.ofTold m
  have hsplit := measure_wired_not_held_fresh_split hD hB hex lookahead c u hadapt la sp fp hnodup
    b hb_orig pl₁.hτ bud₁.hBp_can bud₁.N_can bud₁.hmsg_can bud₁.hfr_can bud₁.hkeep_fit bud₁.hN_can
    bud₁.hEp_can
  have hae_run := ae_runOfDraw hD hB hex lookahead c u hadapt la
  have hae_clean := ae_wiredPairClean hD sp.hscF sp.hccF sp.hsjfF sp.hcjfF sp.hsrF
    sp.hscR sp.hccR sp.hsjfR sp.hcjfR sp.hsrR
  let S_arq : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ CaptureOrigin m (world ω) p.devWin pl₁.e_cap b
    ∧ CanSendSoon f cfg p (world ω) la j pl₁.τ (D ω) b
    ∧ ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j
            ((D ω).captureAt f (b * m.devBlockSize none) + L)}
  let E_no1 : Set Ω :=
    {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredArqNonOutBad pl₁ sp bud₁ la b}
  let E_no2 : Set Ω :=
    {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredArqNonOutBad pl₂ sp bud₂ la b}
  let E_jump : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ 0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω) + L)
        - valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω))}
  let E_tr2 : Set Ω :=
    {ω | pl₂.deltaTrig < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω))}
  let E_mix : Set Ω :=
    {ω | pl₁.deltaTrig < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω))
      ∧ ∃ s ∈ Set.Icc (readyAtM f b (D ω) - pl₂.gHiOld) (readyAtM f b (D ω) - pl₂.gLoOld),
          0 < backlogM ((D ω).outage m.sender j) s}
  let E_old1 : Set Ω := {ω | D ω ∈ wiredArqTrig f p la j b
    ∧ ∃ s ∈ Set.Icc (readyAtM f b (D ω) - pl₁.gHiOld) (readyAtM f b (D ω) - pl₁.gLoOld),
        0 < backlogM ((D ω).outage m.sender j) s}
  have hcov : S_arq ≤ᵐ[P] ((E_no1 ∪ E_no2) ∪ E_jump) ∪ (E_tr2 ∪ (E_mix ∪ E_old1)) := by
    filter_upwards [hae_run, hae_clean] with ω hR hclean ⟨htrig, horig1, hcan_b1, hmiss⟩
    by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hn_no1, hn_no2⟩, hn_j⟩, ⟨hn_tr2, ⟨hn_mix, hn_old1⟩⟩⟩ := hnot
    have hnot_no1 : D ω ∉ wiredArqNonOutBad pl₁ sp bud₁ la b := fun h => hn_no1 ⟨htrig, h⟩
    have hnot_no2 : D ω ∉ wiredArqNonOutBad pl₂ sp bud₂ la b := fun h => hn_no2 ⟨htrig, h⟩
    have hno_jump : (D ω).outage m.sender j (readyAtM f b (D ω) + L)
        = (D ω).outage m.sender j (readyAtM f b (D ω)) := by
      have hle : ¬ (0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω) + L)
          - valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω))) := fun h => hn_j ⟨htrig, h⟩
      rw [valueAfter_eq (hR.shaped.outage_right m.sender j _),
        valueAfter_eq (hR.shaped.outage_right m.sender j _)] at hle
      linarith [not_lt.1 hle, hR.shaped.outage_monotone m.sender j
        (show readyAtM f b (D ω) ≤ readyAtM f b (D ω) + L by linarith [bud₁.hL_nn])]
    -- First deduce `pl₁.deltaTrig < backlogM outage t₀` (otherwise `pl₁` succeeds).
    have hcan_tr1 : CanSendSoon f cfg p (world ω) la j pl₁.τ (D ω) (b + pl₁.k_trig) := by
      apply canSendSoon_of_not_bad bud₁ (hB ω) hex hR.regular hR.shaped hnodup la
      intro h; apply hnot_no1; unfold wiredArqNonOutBad
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    have hout_old1 : pl₁.M_abs < b →
        ∀ t ∈ Set.Icc (readyAtM f b (D ω) - pl₁.gHiOld) (readyAtM f b (D ω) - pl₁.gLoOld),
          GenerativeWorld.backlog ((D ω).outage m.sender j) t = 0 := fun _ t ht => by
      by_contra hne
      have hpos : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j) t :=
        lt_of_le_of_ne (backlog_nonneg _ _) (Ne.symm hne)
      rw [backlog_eq_backlogM (hR.shaped.outage_monotone m.sender j)
        (hR.shaped.outage_right m.sender j)] at hpos
      exact hn_old1 ⟨htrig, t, ht, hpos⟩
    have hdelta1 : pl₁.deltaTrig < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω)) := by
      have hne : GenerativeWorld.backlog ((D ω).outage m.sender j)
          (readyAtM f (b + pl₁.k_trig) (D ω)) ≠ 0 := by
        intro hz
        have hgood1 := wiredArqGood_of_not_bad pl₁ sp bud₁ (hB ω) hR hex hnodup htick hbatch_pos
          hclean horig1 hcan_b1 hnot_no1 hno_jump hz hout_old1
        exact hmiss (wired_Nt_tick_held_of_draw (hB ω) hR htick sp.hne hclean hpace_win hmsg_retx
          hfr_retx hcap_big hbatch_pos hfb_room hcap_ge2 pl₁ hgood1)
      have hpos : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j)
          (readyAtM f (b + pl₁.k_trig) (D ω)) :=
        lt_of_le_of_ne (backlog_nonneg _ _) (Ne.symm hne)
      exact deltaTrig_lt_backlogM_of_outTrig pl₁ bud₁ hR.regular hR.shaped htick hcan_b1 hcan_tr1
        hno_jump hpos
    -- Now `pl₂` succeeds since both `E_tr2` and `E_mix` fail!
    have horig2 : CaptureOrigin m (world ω) p.devWin pl₂.e_cap b := he_eq.symm ▸ horig1
    have hcan_b2 : CanSendSoon f cfg p (world ω) la j pl₂.τ (D ω) b := hτ_eq.symm ▸ hcan_b1
    have hcan_tr2 : CanSendSoon f cfg p (world ω) la j pl₂.τ (D ω) (b + pl₂.k_trig) := by
      apply canSendSoon_of_not_bad bud₂ (hB ω) hex hR.regular hR.shaped hnodup la
      intro h; apply hnot_no2; unfold wiredArqNonOutBad
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    have hout_tr2 : GenerativeWorld.backlog ((D ω).outage m.sender j)
        (readyAtM f (b + pl₂.k_trig) (D ω)) = 0 := by
      by_contra hne
      have hpos : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j)
          (readyAtM f (b + pl₂.k_trig) (D ω)) :=
        lt_of_le_of_ne (backlog_nonneg _ _) (Ne.symm hne)
      exact hn_tr2 (deltaTrig_lt_backlogM_of_outTrig pl₂ bud₂ hR.regular hR.shaped htick hcan_b2
        hcan_tr2 hno_jump hpos)
    have hout_old2 : pl₂.M_abs < b →
        ∀ t ∈ Set.Icc (readyAtM f b (D ω) - pl₂.gHiOld) (readyAtM f b (D ω) - pl₂.gLoOld),
          GenerativeWorld.backlog ((D ω).outage m.sender j) t = 0 := fun _ t ht => by
      by_contra hne
      have hpos : 0 < GenerativeWorld.backlog ((D ω).outage m.sender j) t :=
        lt_of_le_of_ne (backlog_nonneg _ _) (Ne.symm hne)
      rw [backlog_eq_backlogM (hR.shaped.outage_monotone m.sender j)
        (hR.shaped.outage_right m.sender j)] at hpos
      exact hn_mix ⟨hdelta1, t, ht, hpos⟩
    have hgood2 := wiredArqGood_of_not_bad pl₂ sp bud₂ (hB ω) hR hex hnodup htick hbatch_pos hclean
      horig2 hcan_b2 hnot_no2 hno_jump hout_tr2 hout_old2
    exact hmiss (wired_Nt_tick_held_of_draw (hB ω) hR htick sp.hne hclean hpace_win hmsg_retx
      hfr_retx hcap_big hbatch_pos hfb_room hcap_ge2 pl₂ hgood2)
  have _ := hD.prob
  have hX := episodeProcess_outage hD m.sender j
  rw [← sp.houtF_r, ← sp.houtF_l] at hX
  have hm_out : Measurable fun d : Draw H R => d.outage m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
  have hind := indepFun_clockDev_outage hD m.sender j (measurable_readyAtM f b)
    (keepDraw_clockDev_readyAtM f b)
  have hP_no1 := measure_wiredArqTrig_inter_nonOut_le hD p la b pl₁ sp bud₁
  have hP_no2 := measure_wiredArqTrig_inter_nonOut_le hD p la b pl₂ sp bud₂
  have hP_j := measure_wiredArqTrig_inter_outJump_le hD p la b sp bud₁.hL_nn
  have hP_tr2 : P E_tr2 ≤ ENNReal.ofReal (sp.outF.longer sp.E pl₂.deltaTrig) :=
    measure_mem_le_of_indepFun ((measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable)
      (hm_out.comp_aemeasurable hD.aemeasurable) hind
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst))
      fun t => sp.houtF.measure_gt_le sp.hE hX t bud₂.hΔ_trig_nn
  obtain ⟨hgLo1, hgh1⟩ := wiredPlan_gLo_le_gHi pl₁ bud₁ hbatch_pos
  obtain ⟨hgLo2, hgh2⟩ := wiredPlan_gLo_le_gHi pl₂ bud₂ hbatch_pos
  have hΔ1_nn : 0 ≤ pl₁.deltaTrig := bud₁.hΔ_trig_nn
  have hΔ2_nn : 0 ≤ pl₂.deltaTrig := bud₂.hΔ_trig_nn
  have hP_mix : P E_mix
      ≤ ENNReal.ofReal (sp.outF.longer sp.E (pl₂.gLoOld + pl₁.deltaTrig)
          + sp.outF.load * (sp.outF.rate * pl₂.gLoOld)
          + (sp.outF.load + sp.outF.rate * (pl₂.gHiOld - pl₂.gLoOld))
              * sp.outF.longer sp.E pl₁.deltaTrig) := by
    refine (measure_outage_gt_inter_past_active_le sp.houtF sp.hE hX
      (hm_out.comp_aemeasurable hD.aemeasurable)
      ((measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable) hind
      hΔ1_nn hgLo2 hgh2).trans_eq ?_
    have hm1 := sp.houtF.longer_nonneg sp.hE (add_nonneg hgLo2 hΔ1_nn)
    have hm2 : 0 ≤ sp.outF.load * (sp.outF.rate * pl₂.gLoOld) :=
      mul_nonneg sp.houtF.load_nonneg (mul_nonneg sp.houtF.rate_nonneg hgLo2)
    have hm3 : 0 ≤ (sp.outF.load + sp.outF.rate * (pl₂.gHiOld - pl₂.gLoOld))
        * sp.outF.longer sp.E pl₁.deltaTrig :=
      mul_nonneg (add_nonneg sp.houtF.load_nonneg (mul_nonneg sp.houtF.rate_nonneg
        (sub_nonneg.2 hgh2))) (sp.houtF.longer_nonneg sp.hE hΔ1_nn)
    rw [← ENNReal.ofReal_add hm1 hm2, ← ENNReal.ofReal_add (add_nonneg hm1 hm2) hm3]
  have hP_old1 := measure_wiredArqTrig_inter_outOld_le hD p la b sp hgLo1 hgh1
  have hn_no1 := wiredArqNonOutProb_nonneg bud₁
  have hn_no2 := wiredArqNonOutProb_nonneg bud₂
  have hn_j : 0 ≤ (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L) :=
    mul_nonneg (add_nonneg sp.houtF.load_nonneg (f.lossProbability_nonneg m.sender j))
      (mul_nonneg sp.houtF.rate_nonneg bud₁.hL_nn)
  have hn_tr2 : 0 ≤ sp.outF.longer sp.E pl₂.deltaTrig := sp.houtF.longer_nonneg sp.hE hΔ2_nn
  have hn_mix : 0 ≤ sp.outF.longer sp.E (pl₂.gLoOld + pl₁.deltaTrig)
      + sp.outF.load * (sp.outF.rate * pl₂.gLoOld)
      + (sp.outF.load + sp.outF.rate * (pl₂.gHiOld - pl₂.gLoOld))
          * sp.outF.longer sp.E pl₁.deltaTrig := by
    have h1 := sp.houtF.longer_nonneg sp.hE (add_nonneg hgLo2 hΔ1_nn)
    have h2 := sp.houtF.longer_nonneg sp.hE hΔ1_nn
    have := sp.houtF.load_nonneg; have := sp.houtF.rate_nonneg; have := sub_nonneg.2 hgh2
    positivity
  have hn_old1 : 0 ≤ epTwiceElem sp.outF sp.E pl₁.gLoOld
      + (sp.outF.load + f.lossProbability m.sender j)
          * (sp.outF.load + sp.outF.rate * (pl₁.gHiOld - pl₁.gLoOld)) := by
    have := sp.houtF.longer_nonneg sp.hE hgLo1; have := sp.houtF.load_nonneg
    have := sp.houtF.rate_nonneg; have := f.lossProbability_nonneg m.sender j
    have := sub_nonneg.2 hgh1
    have htw : 0 ≤ epTwiceElem sp.outF sp.E pl₁.gLoOld :=
      le_min ‹0 ≤ sp.outF.load› (by positivity)
    positivity
  have hP_arq : P S_arq
      ≤ ENNReal.ofReal ((wiredArqNonOutProb bud₁ + wiredArqNonOutProb bud₂)
          + (sp.outF.load + f.lossProbability m.sender j) * (sp.outF.rate * L)
          + sp.outF.longer sp.E pl₂.deltaTrig
          + (sp.outF.longer sp.E (pl₂.gLoOld + pl₁.deltaTrig)
            + sp.outF.load * (sp.outF.rate * pl₂.gLoOld)
            + (sp.outF.load + sp.outF.rate * (pl₂.gHiOld - pl₂.gLoOld))
                * sp.outF.longer sp.E pl₁.deltaTrig)
          + (epTwiceElem sp.outF sp.E pl₁.gLoOld
            + (sp.outF.load + f.lossProbability m.sender j)
                * (sp.outF.load + sp.outF.rate * (pl₁.gHiOld - pl₁.gLoOld)))) := by
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hP_no1 hP_no2)) hP_j))
      ((measure_union_le _ _).trans (add_le_add hP_tr2
        ((measure_union_le _ _).trans (add_le_add hP_mix hP_old1))))).trans_eq ?_))
    rw [← ENNReal.ofReal_add hn_no1 hn_no2,
      ← ENNReal.ofReal_add (add_nonneg hn_no1 hn_no2) hn_j,
      ← ENNReal.ofReal_add hn_mix hn_old1,
      ← ENNReal.ofReal_add hn_tr2 (add_nonneg hn_mix hn_old1),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn_no1 hn_no2) hn_j)
        (add_nonneg hn_tr2 (add_nonneg hn_mix hn_old1))]
    congr 1; ring
  have hn_fr := wiredFreshFailProb_nonneg fp pl₁.hτ bud₁.hBp_can bud₁.hEp_can
  refine hsplit.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine (add_le_add le_rfl hP_arq).trans_eq ?_
  rw [← ENNReal.ofReal_add hn_fr (by linarith)]
  unfold wired2TierFailProb; congr 1; ring

end WiredMasterBounds

end Unisono.Solutions.Adaptive
