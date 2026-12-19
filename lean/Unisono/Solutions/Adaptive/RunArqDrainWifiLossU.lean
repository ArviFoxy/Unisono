/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWifiBound

/-!
# Loss-Only `U` Decomposition and Off-Cooldown Batch Emission

Refines the deterministic `U` cardinality decomposition of `RunArqDrainWifiBound` so that pure
delay-only forward link pauses (`linkPaused`), medium storms (`mediumStorm`), and shared-channel
storms (`channelStorm`) are removed from `U` whenever they do not drop packets (`outage`,
storm-gated `stormLoss`) and do not overlap simultaneously:

* **Section 1 — Loss-only predicates and algebraic delay-base bounds:**
  `jScaleSingle`, `EvBlockFwdLoss`, `EvUSlotStormJit`, `GoodBusyJit`, `postDelayEnd`,
  `backlogM_add_mono`, and `lossOnly_delivery_props`.
* **Section 2 — Loss-only `U` failure classification & cardinality bound:**
  `block_lossOnly_at_clean_tick` and `core_U_card_bound_lossOnly`, bounding `U.card` without
  pure-delay `lpF`, `ms0`, or `cs` and with zero parity-overtake episode contribution
  (`U_ep_po = 0`).
* **Section 3 — Off-cooldown batch emission (`retx_batch_add_onCooldown_ge`):**
  shows that at any paced feedback handling step where at least `B` older blocks are missing and
  fresh in cache, the emitted older batch plus the on-cooldown subset of those blocks has total
  size at least `B` (enabling `Q_th = p.arqBatchCap` on `T_pre`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Loss-Only Forward Predicates & Delay-Base Monotonicity -/

section LossOnlyDefs

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
/-- Monotonicity of the episode release time `t ↦ t + backlogM X t` for tame right-continuous
monotone `X`. -/
theorem backlogM_add_mono {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {u v : Time} (hle : u ≤ v) :
    u + backlogM X u ≤ v + backlogM X v := by
  linarith [backlogM_sub_le hmono hright htame hle]

omit [DecidableEq H] in
/-- Maximal single-storm jitter scale `1 + max (stormJitterFactor) (channelJitterFactor)` on link
`(m.sender, j)` when `mediumStorm m.sender` and `channelStorm` do not overlap. -/
def jScaleSingle {m : Told H R} (f : Member m) (j : H) : ℝ :=
  1 + max (f.stormJitterFactor m.sender j) (f.channelJitterFactor m.sender j)

omit [DecidableEq H] in
/-- Loss-only forward episode predicate on block `s` within `[capAt(s), capAt(s) + τ_can]`:
fires on sender host pauses (`hp0`), forward outages (`outF`), storm-gated burst losses
(`(ms0 ∨ cs) ∧ slF`), `lpF` ending inside `outF`, or pairwise overlaps among `{lpF, ms0, cs}`.
Pure single-episode delay (`lpF`, `ms0`, or `cs` alone with no loss) is excluded. -/
def EvBlockFwdLoss {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (s : ℕ) (d : Draw H R) : Prop :=
  ∃ t, d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ t
    ∧ t ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
    ∧ (0 < backlogM (d.hostPaused m.sender) t
        ∨ 0 < backlogM (d.outage m.sender j) t
        ∨ ((0 < backlogM (d.mediumStorm m.sender) t
            ∨ 0 < backlogM d.channelStorm
                (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender))
          ∧ 0 < backlogM (d.stormLoss m.sender j) t)
        ∨ (0 < backlogM (d.linkPaused m.sender j) t
            ∧ (0 < backlogM (d.outage m.sender j) (t + backlogM (d.linkPaused m.sender j) t)
              ∨ 0 < backlogM (d.mediumStorm m.sender) t
              ∨ 0 < backlogM d.channelStorm
                  (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender)))
        ∨ (0 < backlogM (d.mediumStorm m.sender) t
            ∧ 0 < backlogM d.channelStorm
                (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender)))

/-- Per-tick, per-slot huge forward jitter excess within `[u_k - W_U, u_k]` (either storm-scaled
`tx + jScaleSingle * own + pkt ≥ W_cut - W_rx - rtt_f`, or `tx + pkt ≥ W_cut - W_rx - W_own_lp
- rtt_f` when `lpF` shifts `own` to a later release time under `GoodBusyJit`), or `d.dropped`. -/
def EvUSlotStormJit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (W_cut W_rx W_own_lp : ℝ) (b : ℕ) (k : ℤ) (q : Fin 5)
    (d : Draw H R) : Prop :=
  ∃ s < b, pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1
    ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
        ∨ (∃ t_tx t_own,
            pl.gridTime b k d - W_U pl ≤ t_tx ∧ t_tx ≤ pl.gridTime b k d
            ∧ pl.gridTime b k d - W_U pl ≤ t_own ∧ t_own ≤ pl.gridTime b k d
            ∧ W_cut - W_rx - f.roundTrip m.sender j
                ≤ d.txJitter m.sender t_tx
                  + jScaleSingle f j * d.jitter m.sender j t_own
                  + d.pktJitter m.sender j (handoverNumber f p la j s d))
        ∨ (∃ t_tx,
            pl.gridTime b k d - W_U pl ≤ t_tx ∧ t_tx ≤ pl.gridTime b k d
            ∧ W_cut - W_rx - W_own_lp - f.roundTrip m.sender j
                ≤ d.txJitter m.sender t_tx
                  + d.pktJitter m.sender j (handoverNumber f p la j s d)))

/-- Uniform receiver-side `rxJitter` and link-`jitter` cap across the busy-period horizon
`[u_{-k_busy} - pad, u_{K_L}]`, used to decouple `rxJitter j (arr_s)` and `jitter m.sender j
(rel_s)` from episode lengths on `k_busy ≤ K_cut`. -/
def GoodBusyJit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (W_rx W_own_lp : ℝ) (b k_busy : ℕ) (d : Draw H R) : Prop :=
  ∀ t, pl.gridTime b (-(k_busy : ℤ)) d - (pl.tickHi + pl.D_trig + blkHi1 m) ≤ t →
    t ≤ pl.gridTime b (pl.K_L : ℤ) d →
    d.rxJitter j t < W_rx ∧ d.jitter m.sender j t < W_own_lp

omit [DecidableEq H] in
/-- Maximum end time of any pure forward delay episode (`lpF`, `ms0`, `cs`) active at or before
`capAt(b) + τ_can`: every pre-`b` block without `EvBlockFwdLoss` has its delay base bounded by
`postDelayEnd pl b d`. -/
def postDelayEnd {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (d : Draw H R) : Time :=
  let tb := d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
  let c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
  max (tb + backlogM (d.linkPaused m.sender j) tb)
    (max (tb + backlogM (d.mediumStorm m.sender) tb) (tb + backlogM d.channelStorm (tb + c0)))

omit [DecidableEq H] in
/-- Under `¬ EvBlockFwdLoss` at `t` (`capAt(s) ≤ t ≤ capAt(s) + τ_can`), `hp0(t) = 0`,
`¬ d.lost ↔ d.dropped = false`, and the arrival time splits cleanly between `lpF(t) = 0`
(with `rel = t` and scale `≤ jScaleSingle`) and `0 < lpF(t)` (with `ms0 = cs = 0` and scale `1`). -/
theorem lossOnly_delivery_props {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    {s : ℕ} {t a : Time} (ht_lo : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ t)
    (ht_hi : t ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hnloss : ¬ EvBlockFwdLoss pl s d) (q : ℕ)
    (hlp_le : t + backlogM (d.linkPaused m.sender j) t ≤ a)
    (hms_le : t + backlogM (d.mediumStorm m.sender) t ≤ a)
    (hcs_le : t + backlogM d.channelStorm
      (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) ≤ a) :
    backlogM (d.hostPaused m.sender) t = 0
      ∧ d.leaves m.sender t = t
      ∧ (d.lost f m.sender j t q ↔ d.dropped m.sender j q = true)
      ∧ ((d.released m.sender j t = t
            ∧ d.arrivesAtRx f m.sender j t q
                ≤ a + d.txJitter m.sender t + f.roundTrip m.sender j
                  + jScaleSingle f j * d.jitter m.sender j t + d.pktJitter m.sender j q)
          ∨ (t ≤ d.released m.sender j t ∧ d.released m.sender j t ≤ a
            ∧ d.arrivesAtRx f m.sender j t q
                ≤ a + d.txJitter m.sender t + f.roundTrip m.sender j
                  + d.jitter m.sender j (d.released m.sender j t) + d.pktJitter m.sender j q)) := by
  have hnot_at : ¬ (0 < backlogM (d.hostPaused m.sender) t
      ∨ 0 < backlogM (d.outage m.sender j) t
      ∨ ((0 < backlogM (d.mediumStorm m.sender) t
          ∨ 0 < backlogM d.channelStorm
              (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender))
        ∧ 0 < backlogM (d.stormLoss m.sender j) t)
      ∨ (0 < backlogM (d.linkPaused m.sender j) t
          ∧ (0 < backlogM (d.outage m.sender j) (t + backlogM (d.linkPaused m.sender j) t)
            ∨ 0 < backlogM (d.mediumStorm m.sender) t
            ∨ 0 < backlogM d.channelStorm
                (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender)))
      ∨ (0 < backlogM (d.mediumStorm m.sender) t
          ∧ 0 < backlogM d.channelStorm
              (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender))) :=
    fun h => hnloss ⟨t, ht_lo, ht_hi, h⟩
  push Not at hnot_at
  obtain ⟨nhp0, nout0, nsl, nlp_ov, nmscs⟩ := hnot_at
  have hhp0 : backlogM (d.hostPaused m.sender) t = 0 :=
    le_antisymm nhp0 (backlogM_nonneg (hsh.hostPaused_right m.sender) t)
  have hlv : d.leaves m.sender t = t := by
    unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
      hhp0, add_zero]
  have hrel_eq : d.released m.sender j t = t + backlogM (d.linkPaused m.sender j) t := by
    unfold Draw.released
    rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
      (hsh.linkPaused_right m.sender j)]
  have hct_eq : d.channelTime f m.sender t
      = t + d.split m.sender m.sender * f.roundTrip m.sender m.sender := by
    unfold Draw.channelTime; rw [hlv]
  have hsb_eq : GenerativeWorld.backlog (d.mediumStorm m.sender) (d.leaves m.sender t)
      = backlogM (d.mediumStorm m.sender) t := by
    rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender)
      (hsh.mediumStorm_right m.sender)]
  have hch_eq : GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender t)
      = backlogM d.channelStorm
          (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) := by
    rw [hct_eq, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right]
  have hout_rel : backlogM (d.outage m.sender j) (d.released m.sender j t) = 0 := by
    rw [hrel_eq]
    by_cases hlp : 0 < backlogM (d.linkPaused m.sender j) t
    · exact le_antisymm (nlp_ov hlp).1 (backlogM_nonneg (hsh.outage_right m.sender j) _)
    · have hlp0 : backlogM (d.linkPaused m.sender j) t = 0 :=
        le_antisymm (not_lt.1 hlp) (backlogM_nonneg (hsh.linkPaused_right m.sender j) t)
      rw [hlp0, add_zero]
      exact le_antisymm nout0 (backlogM_nonneg (hsh.outage_right m.sender j) t)
  have hlost_iff : d.lost f m.sender j t q ↔ d.dropped m.sender j q = true := by
    unfold Draw.lost
    rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j),
      hout_rel, hsb_eq, hch_eq, hlv,
      backlog_eq_backlogM (hsh.stormLoss_monotone m.sender j) (hsh.stormLoss_right m.sender j)]
    simp only [lt_self_iff_false, false_or]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · exact absurd h2 (not_lt.2 (nsl h1))
    · exact Or.inl
  have hlp_nn := backlogM_nonneg (hsh.linkPaused_right m.sender j) t
  have hms_nn := backlogM_nonneg (hsh.mediumStorm_right m.sender) t
  have hcs_nn := backlogM_nonneg hsh.channelStorm_right
    (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender)
  have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
    have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
      (f.roundTrip_pos m.sender j).le
    linarith
  refine ⟨hhp0, hlv, hlost_iff, ?_⟩
  by_cases hlp : 0 < backlogM (d.linkPaused m.sender j) t
  · right
    have hms0 : backlogM (d.mediumStorm m.sender) t = 0 := le_antisymm (nlp_ov hlp).2.1 hms_nn
    have hcs0 : backlogM d.channelStorm
        (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 :=
      le_antisymm (nlp_ov hlp).2.2 hcs_nn
    refine ⟨by linarith, by linarith, ?_⟩
    unfold Draw.arrivesAtRx; dsimp only
    rw [hsb_eq, hch_eq, hlv, hms0, hcs0]
    simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
    linarith
  · left
    have hlp0 : backlogM (d.linkPaused m.sender j) t = 0 := le_antisymm (not_lt.1 hlp) hlp_nn
    have hrel_t : d.released m.sender j t = t := by rw [hrel_eq, hlp0, add_zero]
    have hbase_le : t + f.stormCoupling m.sender j * backlogM (d.mediumStorm m.sender) t
        + f.channelCoupling m.sender j
            * backlogM d.channelStorm
                (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) ≤ a := by
      by_cases hms : 0 < backlogM (d.mediumStorm m.sender) t
      · have hcs0 : backlogM d.channelStorm
            (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 :=
          le_antisymm (nmscs hms) hcs_nn
        rw [hcs0, mul_zero, add_zero]
        linarith [mul_le_mul_of_nonneg_right hcms hms_nn]
      · have hms0 : backlogM (d.mediumStorm m.sender) t = 0 := le_antisymm (not_lt.1 hms) hms_nn
        rw [hms0, mul_zero, add_zero]
        linarith [mul_le_mul_of_nonneg_right hcch hcs_nn]
    have hjsc_le : (1 + (if 0 < backlogM (d.mediumStorm m.sender) t
          then f.stormJitterFactor m.sender j else 0)
        + (if 0 < backlogM d.channelStorm
            (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender)
          then f.channelJitterFactor m.sender j else 0)) ≤ jScaleSingle f j := by
      unfold jScaleSingle
      have hsf_nn := f.stormJitterFactor_nonneg m.sender j
      have hcf_nn := f.channelJitterFactor_nonneg m.sender j
      by_cases hms : 0 < backlogM (d.mediumStorm m.sender) t
      · have hcs0 : ¬ 0 < backlogM d.channelStorm
            (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) :=
          not_lt.2 (nmscs hms)
        simp only [hms, hcs0, ↓reduceIte, add_zero]
        linarith [le_max_left (f.stormJitterFactor m.sender j) (f.channelJitterFactor m.sender j)]
      · simp only [hms, ↓reduceIte, add_zero]
        split_ifs
        · linarith [le_max_right (f.stormJitterFactor m.sender j)
            (f.channelJitterFactor m.sender j)]
        · linarith [le_max_left (f.stormJitterFactor m.sender j)
            (f.channelJitterFactor m.sender j)]
    have hown_nn : 0 ≤ d.jitter m.sender j t := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    refine ⟨hrel_t, ?_⟩
    unfold Draw.arrivesAtRx; dsimp only
    rw [hsb_eq, hch_eq, hlv, hrel_t]
    have hjm := mul_le_mul_of_nonneg_right hjsc_le hown_nn
    linarith

end LossOnlyDefs

/-! ## Section 2 — Loss-Only `U` Failure Classification & Cardinality Bound -/

section LossOnlyU

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
/-- Helper: lower bound on `readyAtM f s d` when `s` is not in `AliveAt(z_* - 1)` and `hp0 = 0`. -/
private theorem readyAtM_ge_busy_lo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {w : World H R} {b k_busy s : ℕ}
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (hhand_eq : w.source.handed s = readyAtM f s d)
    (hs_hold : pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
      ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s) :
    pl.gridTime b (-(k_busy : ℤ)) d - (pl.tickHi + pl.D_trig + blkHi1 m) ≤ readyAtM f s d := by
  set cap := d.captureAt f ((s + 1) * m.devBlockSize none - 1)
  have hcap_le_rd : cap ≤ readyAtM f s d := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hstep := (pl.gridTime_diff_bounds htick hd b
    (k₁ := -(k_busy : ℤ) - 1) (k₂ := -(k_busy : ℤ)) (by omega)).2
  have h1z : ((-(k_busy : ℤ) - (-(k_busy : ℤ) - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [h1z, one_mul] at hstep
  rcases hs_hold with hstrig | hhand_lo
  · by_cases hbc : 1 ≤ blockCountAtM f d (pl.gridTime b (-(k_busy : ℤ) - 1) d - pl.D_trig)
    · have hpred := (blockCountAtM_pred_bounds hd hbc).2
      have hcap_mono : d.captureAt f ((pl.sTrig b (-(k_busy : ℤ) - 1) d + 1)
            * m.devBlockSize none - 1) ≤ cap := by
        have hsm_d : StrictMono (d.deviceReading f none) :=
          clockAdvance_strictMono (hd.device_continuous none)
        refine hsm_d.le_iff_le.1 ?_
        rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
        have hidx : (pl.sTrig b (-(k_busy : ℤ) - 1) d + 1) * m.devBlockSize none - 1
            ≤ (s + 1) * m.devBlockSize none - 1 :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
        linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
      unfold blkHi1 WifiArqPlan.sTrig at *; linarith
    · have hbc0 : blockCountAtM f d (pl.gridTime b (-(k_busy : ℤ) - 1) d - pl.D_trig) = 0 := by
        omega
      have hcap0_le : d.captureAt f 0 ≤ cap := by
        have hsm_d : StrictMono (d.deviceReading f none) :=
          clockAdvance_strictMono (hd.device_continuous none)
        refine hsm_d.le_iff_le.1 ?_
        rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
        simp only [Nat.cast_zero, zero_div, add_zero]
        linarith [div_nonneg (Nat.cast_nonneg ((s + 1) * m.devBlockSize none - 1)) m.rate_pos.le]
      have hlt_bs : pl.gridTime b (-(k_busy : ℤ) - 1) d - pl.D_trig
          < d.captureAt f (m.devBlockSize none) := by
        have hsm_d : StrictMono (d.deviceReading f none) :=
          clockAdvance_strictMono (hd.device_continuous none)
        refine hsm_d.lt_iff_lt.1 ?_
        rw [deviceReading_captureAt hd]
        unfold blockCountAtM at hbc0
        rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd,
          Draw.deviceReadingAtM_eq hd] at hbc0
        have hfl_lt := Nat.floor_eq_zero.1 hbc0
        have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by
          exact_mod_cast m.devBlockSize_pos none
        have h1 := (div_lt_one hbs).1 hfl_lt
        have h2 := (lt_div_iff₀ m.rate_pos).2 h1
        linarith
      have hdiff0 : d.captureAt f (m.devBlockSize none) - d.captureAt f 0 ≤ blkHi1 m := by
        have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
          (div_nonneg (Nat.cast_nonneg (m.devBlockSize none)) m.rate_pos.le)).2
        have hgap : ((m.devBlockSize none : ℕ) : ℝ) / m.rate
            ≤ (((m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) m.rate_pos.le
        have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
        unfold blkHi1 Draw.captureAt at *
        simp only [sub_zero] at hdev
        simp only [Nat.cast_zero, zero_div] at hcap0_le ⊢
        linarith
      linarith
  · rw [hhand_eq] at hhand_lo
    have hnn : 0 ≤ pl.D_trig + blkHi1 m := add_nonneg pl.hD_trig
      (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
    linarith

/-- Helper: systematic arrival step for any `CanSend` block `u` with `¬ d.lost`. -/
private theorem sys_arrival_of_not_lost [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} (hj_rem : j ∈ (ToldConfig.ofTold m).remotes)
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {u : ℕ}
    (hcan_u : CanSend (ToldConfig.ofTold m) p w la j u)
    (hnlost_u : ¬ d.lost f m.sender j (w.source.handed u) (handoverNumber f p la j u d)) :
    let cfg := ToldConfig.ofTold m
    ∃ n_a q_a msg_a,
      earliest (((adaptiveCodedSolution cfg p).states w la n_a).toState.key w)
        ((adaptiveCodedSolution cfg p).states w la n_a).toState.due = some (.arrival q_a)
      ∧ ((adaptiveCodedSolution cfg p).states w la n_a).inFlight[q_a]? = some msg_a
      ∧ msg_a.destination = j
      ∧ msg_a.contents.2
          = .fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))) (u % (p.fecK : ℕ))
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_a
          = d.observed f m.sender j (w.source.handed u) (handoverNumber f p la j u d) := by
  let cfg := ToldConfig.ofTold m
  obtain ⟨n_u, l_u, first, cr, tgt, info, -, hget_u, ht_u, hnum_u⟩ :=
    handoverNumber_spec_cs hR hj_rem hcan_u
  have hdel_u : w.network.deliver m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_u)
      (((adaptiveCodedSolution cfg p).states w la n_u).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_u m.sender) l_u j)
      = some (d.observed f m.sender j (w.source.handed u) (handoverNumber f p la j u d)) := by
    rw [ht_u, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_u).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_u m.sender) l_u j
        = handoverNumber f p la j u d := hnum_u.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_u, ↓reduceIte]
  obtain ⟨msg_u, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_u hdel_u
  have hneeds : (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))).needs (u % (p.fecK : ℕ))
      ⊆ ((adaptiveCodedSolution cfg p).states w la (n_u + 1)).held m.sender :=
    symbol_needs_held cfg p w la hR.sender hR.first n_u (List.mem_of_getElem? hget_u)
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ)))
      (u % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_u + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))) (u % (p.fecK : ℕ)) := by
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  exact ⟨n_a, q_a, msg_u, he_a, hq_a, hmsg_dest, congrArg Prod.snd hmsg_cont,
    ht_a.trans hmsg_arr⟩

/-- Helper: deduce `EvUSlotStormJit` from delay-base cuts `≤ uk - W_cut` and `GoodBusyJit`. -/
private theorem evUSlotStormJit_of_cut {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    {w : World H R} {la : ℕ+} {b k_busy s : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    {W_cut W_rx W_own_lp : ℝ} (hWrx_nn : 0 ≤ W_rx)
    (hjit_busy : GoodBusyJit pl W_rx W_own_lp b k_busy d)
    {k : ℤ} (hk_hi : k < (pl.K_L : ℤ))
    (hs_lt : s < b)
    (hlo_s : pl.gridTime b (pl.nextGrid s d - pl.z0 b d) d - W_U pl
      ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1))
    (hdead_s : d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ≤ pl.gridTime b (pl.nextGrid s d - pl.z0 b d) d)
    (hdev : readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hnloss : ¬ EvBlockFwdLoss pl s d) (hhand_eq : w.source.handed s = readyAtM f s d)
    (hs_hold : pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
      ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s)
    (huk_le_rch : pl.gridTime b k d
      ≤ d.reaches f m.sender j (readyAtM f s d) (handoverNumber f p la j s d))
    (hlp_c : readyAtM f s d + backlogM (d.linkPaused m.sender j) (readyAtM f s d)
      ≤ pl.gridTime b k d - W_cut)
    (hms_c : readyAtM f s d + backlogM (d.mediumStorm m.sender) (readyAtM f s d)
      ≤ pl.gridTime b k d - W_cut)
    (hcs_c : readyAtM f s d + backlogM d.channelStorm
      (readyAtM f s d + d.split m.sender m.sender * f.roundTrip m.sender m.sender)
      ≤ pl.gridTime b k d - W_cut)
    (hcut_le_KL : pl.gridTime b k d - W_cut ≤ pl.gridTime b (pl.K_L : ℤ) d) :
    EvUSlotStormJit pl la W_cut W_rx W_own_lp b (pl.nextGrid s d - pl.z0 b d)
      ⟨pl.slotOf s d, (pl.slotOf_props htick hj hd hsh).1 s⟩ d := by
  set rd := readyAtM f s d
  set q_s := handoverNumber f p la j s d
  set uk := pl.gridTime b k d
  set arr := d.arrivesAtRx f m.sender j rd q_s
  have hcap_le_rd : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ rd := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  obtain ⟨-, hlv_rd, -, harr_cases⟩ :=
    lossOnly_delivery_props pl hd hsh hcms hcch hcap_le_rd hdev hnloss q_s hlp_c hms_c hcs_c
  have hrd_ge_lo := readyAtM_ge_busy_lo pl htick hd hsh hhand_eq hs_hold
  have huk_le_KL : uk ≤ pl.gridTime b (pl.K_L : ℤ) d := by
    have hstep := (pl.gridTime_diff_bounds htick hd b hk_hi.le).1
    have hnn : 0 ≤ (((pl.K_L : ℤ) - k : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (pl.K_L : ℤ) - k))
        (mul_pos (Real.exp_pos _) htick).le
    linarith
  have hrd_le_arr : rd ≤ arr := by
    have h1 : rd ≤ d.released m.sender j rd := by
      unfold Draw.released; rw [hlv_rd]; linarith [backlog_nonneg (d.linkPaused m.sender j) rd]
    have h2 : d.released m.sender j rd ≤ arr := by
      dsimp only [arr, Draw.arrivesAtRx]
      have hsb_nn := backlog_nonneg (d.mediumStorm m.sender) (d.leaves m.sender rd)
      have hch_nn := backlog_nonneg d.channelStorm (d.channelTime f m.sender rd)
      have htx_nn : 0 ≤ d.txJitter m.sender (d.leaves m.sender rd) := by
        unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
      have hsp_nn := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have hown_nn : 0 ≤ d.jitter m.sender j (d.released m.sender j rd) := by
        unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
      have hpkt_nn := hd.pktJitter_nonneg m.sender j q_s
      have hjsc_nn : 0 ≤ 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender)
          (d.leaves m.sender rd) then f.stormJitterFactor m.sender j else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender rd)
          then f.channelJitterFactor m.sender j else 0) := by
        have := f.stormJitterFactor_nonneg m.sender j
        have := f.channelJitterFactor_nonneg m.sender j
        split_ifs <;> linarith
      nlinarith [f.stormCoupling_nonneg m.sender j, f.channelCoupling_nonneg m.sender j]
    linarith
  have hrx_bound : uk - W_rx ≤ arr := by
    by_cases harr_gt : uk < arr
    · linarith
    push Not at harr_gt
    have hrx_lt := (hjit_busy arr (hrd_ge_lo.trans hrd_le_arr) (harr_gt.trans huk_le_KL)).1
    have hrch_eq : d.reaches f m.sender j rd q_s = arr + d.rxJitter j arr := rfl
    linarith
  refine ⟨s, hs_lt, by ring, rfl, ?_⟩
  rcases harr_cases with ⟨-, harr_le⟩ | ⟨hrel_ge, hrel_le, harr_le⟩
  · exact Or.inr (Or.inl ⟨rd, rd, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  · have hown_lt :=
      (hjit_busy (d.released m.sender j rd) (hrd_ge_lo.trans hrel_ge) (hrel_le.trans hcut_le_KL)).2
    exact Or.inr (Or.inr ⟨rd, by linarith, by linarith, by linarith⟩)

/-- Helper: parity-overtake block under clean `FwdEpFree` on `[uk - W_cut, uk + D_rev]` triggers
`EvUSlotDev` or `EvUSlotJit` on some predecessor `s - r` (`1 ≤ r < fecK`) with ZERO episode! -/
private theorem po_clean_imp_dev_or_jit [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {W_cut : ℝ} {k : ℤ} {s : ℕ} (hs_lt : s < b)
    (hk_eq : pl.z0 b d + k = pl.nextGrid s d - 1)
    (hhpj_k : ∀ t, pl.gridTime b k d - pl.Δ ≤ t → t ≤ pl.gridTime b k d →
      backlogM (d.hostPaused j) t = 0)
    (hfwd_clean : ∀ t, pl.gridTime b k d - W_cut ≤ t → t ≤ pl.gridTime b k d + pl.D_rev →
      FwdEpFree f j d t)
    (hpo_fit : ((p.fecK : ℕ) : ℝ) * blkHi m + f.roundTrip m.sender j ≤ W_cut)
    (hcap_le : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick))
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < (p.fecK : ℕ)) (hrs : r ≤ s)
    (hfail_r : ¬ CanSend (ToldConfig.ofTold m) p w la j (s - r)
      ∨ d.lost f m.sender j (w.source.handed (s - r)) (handoverNumber f p la j (s - r) d)
      ∨ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
          ≤ d.observed f m.sender j (w.source.handed (s - r))
              (handoverNumber f p la j (s - r) d)) :
    let ks := pl.nextGrid s d - pl.z0 b d
    ∃ q' : Fin 5, EvUSlotDev pl b (ks - 1) q' d ∨ EvUSlotJit pl la b (ks - 1) q' d := by
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨hslot_lt, -, hslot_slack⟩ := pl.slotOf_props su.htick su.hj hd hsh
  have hng_sr : pl.nextGrid (s - r) d = pl.nextGrid s d - 1 :=
    nextGrid_sub_r_eq_pred cp su.htick su.hj hd hsh hr1 hrk hrs hcap_le
  have huk_eq : pl.gridTime b k d = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
    unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd, hk_eq]
  have hlo_sr : pl.gridTime b k d - W_U pl
      ≤ d.captureAt f ((s - r + 1) * m.devBlockSize none - 1) := by
    have hbr := (pl.nextGrid_bracket su.htick su.hj hd hsh (s - r)).1
    rw [hng_sr] at hbr
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k - 1) (k₂ := k) (by omega)).2
    have h1z : ((k - (k - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [h1z, one_mul] at hstep
    have huk1 : pl.gridTime b (k - 1) d
        = d.timeOf f j ((((pl.nextGrid s d - 1) - 1 : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      have : pl.z0 b d + (k - 1) = pl.nextGrid s d - 1 - 1 := by omega
      rw [this]
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s - r) (s₂ := s - r + 1) (by omega)).2
    have hs1 : s - r + 1 - (s - r) = 1 := by omega
    rw [hs1, Nat.cast_one, one_mul] at hcd
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    unfold W_U blkHi at *; linarith
  have hdead_sr : d.captureAt f ((s - r + 1) * m.devBlockSize none - 1) + pl.τ_can
      ≤ pl.gridTime b k d := by
    have hsl := hslot_slack (s - r)
    rw [hng_sr, ← huk_eq] at hsl
    have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have hblk_pos : 0 < pl.blkLo :=
      mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
    have h1le : (1 : ℝ) ≤ ((pl.slotOf (s - r) d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ pl.slotOf (s - r) d + 1)
    nlinarith [cp.hτ_le_blkLo]
  have hcap_sr_lo : pl.gridTime b k d - W_cut
      ≤ d.captureAt f ((s - r + 1) * m.devBlockSize none - 1) := by
    have hbr := (pl.nextGrid_bracket su.htick su.hj hd hsh s).1
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s - r) (s₂ := s + 1) (by omega)).2
    have hsub_sr : s + 1 - (s - r) = r + 1 := by omega
    rw [hsub_sr] at hcd
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ ((p.fecK : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r + 1 ≤ p.fecK)
    have hblk_nn : 0 ≤ blkHi m :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    have hmul : ((r + 1 : ℕ) : ℝ) * blkHi m ≤ ((p.fecK : ℕ) : ℝ) * blkHi m :=
      mul_le_mul_of_nonneg_right hr1_le hblk_nn
    have hcd' : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
        - d.captureAt f ((s - r + 1) * m.devBlockSize none - 1) ≤ ((r + 1 : ℕ) : ℝ) * blkHi m := by
      unfold blkHi; convert hcd using 1; ring
    rw [huk_eq]; linarith
  have hks1 : pl.nextGrid s d - pl.z0 b d - 1 = k := by omega
  let q' : Fin 5 := ⟨pl.slotOf (s - r) d, hslot_lt (s - r)⟩
  refine ⟨q', ?_⟩
  rw [hks1]
  rcases block_fail_cases cp hB su.hex su.hnodup hR su.hmsg_fr su.hfr_fr su.hN_fr hlo_sr hdead_sr
      (huk_eq ▸ hfail_r) with h1 | h2 | h3 | h4
  · exact Or.inl ⟨s - r, by omega, by rw [hng_sr]; omega, rfl, h1⟩
  · exfalso
    exact h2.2.2 (hfwd_clean (readyAtM f (s - r) d) (hcap_sr_lo.trans h2.1)
      (h2.2.1.trans (hdead_sr.trans (by linarith [pl.hD_rev]))))
  · exfalso
    obtain ⟨t, ht1, ht2, hpos⟩ := h3
    linarith [hhpj_k t ht1 ht2]
  · right
    refine ⟨s - r, by omega, by rw [hng_sr]; omega, rfl, ?_⟩
    rcases h4 with hdrop | ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, hjit⟩
    · exact Or.inl hdrop
    · right
      refine ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, ?_⟩
      have hsl := hslot_slack (s - r); rw [hng_sr, ← huk_eq] at hsl; dsimp only [q']; linarith

/-- Every entry `e` in `cfg.sender`'s cache at step `n` was handed over at or before `eventTime n`.
-/
private theorem mem_cache_imp_handed_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender) (n : ℕ) :
    ∀ e ∈ (hostAt cfg p w la n cfg.sender).cache,
      w.source.handed e.1 ≤ (adaptiveCodedSolution cfg p).eventTime w la n := by
  induction n with
  | zero => intro _ h; exact absurd h List.not_mem_nil
  | succ m ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la m
    have hmono := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (Nat.le_succ m)
    have hviews : ((adaptiveCodedSolution cfg p).states w la (m + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la m).views h
          (((adaptiveCodedSolution cfg p).states w la m).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la m), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      rcases hnext with ⟨c, hc_eq, -, hhn0⟩ | ⟨-, hno_hand⟩
      · obtain ⟨-, rfl, ht_c⟩ := hhand c hc_eq
        have hcc : (hostAt cfg p w la m cfg.sender).capCount = c := by
          rw [(hostAt_sender cfg p w la hs m).1, hhn0]
        set st := hostAt cfg p w la m cfg.sender
        set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)
        set fr := (w.source.brings c).map fun k => (k, w.target k)
        set rep := w.source.reported c
        set st0 := if st.ticking then st else { st with epochStart := now }
        have hst0_cache : st0.cache = st.cache := by dsimp only [st0]; split_ifs <;> rfl
        have hst0_cc : st0.capCount = c := by
          have : st0.capCount = st.capCount := by dsimp only [st0]; split_ifs <;> rfl
          exact this.trans hcc
        have hcache_eq : ∃ entry : ℕ × ℕ × ℝ × ℝ, entry.1 = c ∧
            (stepHost Nat.floor Int.floor cfg p cfg.sender st
              ⟨now, toObs (Observation.handed fr rep)⟩).1.cache
            = if fr.isEmpty then st.cache else pushBounded p.cacheCap entry st.cache := by
          have hsh' : (stepHost Nat.floor Int.floor cfg p cfg.sender st
              ⟨now, toObs (Observation.handed fr rep)⟩).1.cache
              = (stepHanded cfg p cfg.sender st0 now fr rep).state.cache := rfl
          rw [hsh']; unfold stepHanded; dsimp only; rw [hst0_cache, hst0_cc]
          exact ⟨_, rfl, rfl⟩
        obtain ⟨entry, hent1, hcache_eq⟩ := hcache_eq
        intro e he
        rw [hcache_eq] at he
        split_ifs at he with hemp
        · exact (ih e he).trans hmono
        · have hsub : (pushBounded p.cacheCap entry st.cache).Sublist (st.cache ++ [entry]) :=
            List.drop_sublist _ _
          rcases List.mem_append.1 (hsub.subset he) with h1 | h1
          · exact (ih e h1).trans hmono
          · rw [List.mem_singleton.1 h1, hent1, ← ht_c]; exact hmono
      · have hcache_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender
            (hostAt cfg p w la m cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m),
              toObs obs⟩).1.cache = (hostAt cfg p w la m cfg.sender).cache := by
          have hsf := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la m cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m), toObs obs⟩
            (fun fr rep hcon => by
              cases obs with
              | handed fr' rep' => exact hno_hand fr' rep' rfl
              | asked _ _ _ | received _ _ _ _ | timer => cases hcon)
          exact congrArg Prod.snd hsf
        intro e he; rw [hcache_eq] at he; exact (ih e he).trans hmono
    · have hnot : ¬ ∃ o, HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender o := by
        rintro ⟨o, ho⟩
        have hlen := congrArg List.length ho
        rw [hviews, Function.update_of_ne (Ne.symm hh), List.length_append,
          List.length_singleton] at hlen
        omega
      intro e he; rw [hostAt_succ_of_not cfg p w la m cfg.sender hnot] at he
      exact (ih e he).trans hmono

/-- **Single-block loss-only classification (`block_lossOnly_at_clean_tick`):**
Suppose kept block `s < b` (with `z_0 - k_busy ≤ nextGrid s`) is in `missing` at timer step `n_fb`
(`eventTime n_fb = u_k`, `k ∈ [-k_busy, K_L)`), `s` is not in `AliveAt (z_0 - k_busy - 1)`,
`s`'s handover is `≤ u_k + D_rev`, `GoodBusyJit` holds, `hpj = 0` on `[u_k - Δ, u_k]`, and either:
* (clean-cut case, used on `T_pre`): `FwdEpFree` on `[u_k - W_cut, u_k + D_rev]` with
  `(p.fecK : ℝ) * blkHi m + rtt_f ≤ W_cut`, OR
* (post-cut case, used on `T_post` after `postDelayEnd + W_cut`): `0 ≤ k` and
  `postDelayEnd pl b d ≤ u_k - W_cut`.

Then `s` triggers `EvUSlotDev`, `EvBlockFwdLoss`, `EvUSlotJit`, `EvUSlotStormJit`, or
clean parity-overtake (`EvUSlotDev ∨ EvUSlotJit` on `s - r` with ZERO episode term!). -/
theorem block_lossOnly_at_clean_tick [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    {W_cut W_rx W_own_lp : ℝ} (hWcut_nn : 0 ≤ W_cut) (hWrx_nn : 0 ≤ W_rx)
    (hjit_busy : GoodBusyJit pl W_rx W_own_lp b k_busy d)
    {k : ℤ} (hk_lo : -(k_busy : ℤ) ≤ k) (hk_hi : k < (pl.K_L : ℤ))
    {n n_fb : ℕ} (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hn_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (hn_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
      ≤ pl.gridTime b k d + pl.D_rev)
    (hhpj_k : ∀ t, pl.gridTime b k d - pl.Δ ≤ t → t ≤ pl.gridTime b k d →
      backlogM (d.hostPaused j) t = 0)
    (hcut : (∀ t, pl.gridTime b k d - W_cut ≤ t → t ≤ pl.gridTime b k d + pl.D_rev →
        FwdEpFree f j d t)
        ∧ ((p.fecK : ℕ) : ℝ) * blkHi m + f.roundTrip m.sender j ≤ W_cut
      ∨ (0 ≤ k ∧ postDelayEnd pl b d ≤ pl.gridTime b k d - W_cut))
    {s : ℕ} (hs_lt : s < b) (hs_kept : w.source.kept s = true)
    (hs_not_alive : s ∉ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1))
    (hs_miss : s ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hs_cache : ∃ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache,
      e.1 = s
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - e.2.2.1 ≤ p.maxLat) :
    let ks := pl.nextGrid s d - pl.z0 b d
    let qs : Fin 5 := ⟨pl.slotOf s d, (pl.slotOf_props su.htick su.hj hR.regular hR.shaped).1 s⟩
    EvUSlotDev pl b ks qs d
      ∨ EvBlockFwdLoss pl s d
      ∨ EvHpjU pl b ks d
      ∨ EvUSlotJit pl la b ks qs d
      ∨ EvUSlotStormJit pl la W_cut W_rx W_own_lp b ks qs d
      ∨ ((s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
          ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
              + d.split m.sender j * f.roundTrip m.sender j
              ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
          ∧ pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d
          ∧ ∃ q' : Fin 5,
              EvUSlotDev pl b (ks - 1) q' d ∨ EvUSlotJit pl la b (ks - 1) q' d)
      ∨ (pl.nextGrid s d = pl.z0 b d - (k_busy : ℤ)
          ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
              + d.split m.sender j * f.roundTrip m.sender j
              ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)) := by
  classical
  intro ks qs
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  obtain ⟨hslot_lt, -, hslot_slack⟩ := pl.slotOf_props su.htick su.hj hd hsh
  set cap := d.captureAt f ((s + 1) * m.devBlockSize none - 1)
  set rd := readyAtM f s d
  set uk := pl.gridTime b k d
  set uks := pl.gridTime b ks d
  set q_s := handoverNumber f p la j s d
  have hfb_eq : (adaptiveCodedSolution cfg p).eventTime w la n_fb
      = d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) :=
    hfb_time.trans (Draw.timeOfM_eq hd j _)
  have hcases := mem_U_cases pl su.htick su.hj su.hj_rem hR (k_busy := k_busy)
    (z' := pl.z0 b d + k) (by omega)
    hfb_eq ((Draw.timeOfM_eq hd j _).symm ▸ hn_lo) hs_lt hs_miss hs_cache
  have hs_hold : pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
      ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s := by
    rcases hcases with ha | ⟨hh, -⟩
    · exact absurd ha hs_not_alive
    · exact hh
  have huks_eq : uks = d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick) := by
    dsimp only [uks]; unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
    have : pl.z0 b d + ks = pl.nextGrid s d := by dsimp only [ks]; ring
    rw [this]
  have hng_hi := nextGrid_le_z0_sub_one cp su.htick su.hj hd hsh hs_lt
  have hlo_s : uks - W_U pl ≤ cap := by
    have hbr := (pl.nextGrid_bracket su.htick su.hj hd hsh s).1
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := ks - 1) (k₂ := ks) (by omega)).2
    have hsub1 : ((ks - (ks - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub1, one_mul] at hstep
    have huk1 : pl.gridTime b (ks - 1) d
        = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      have : pl.z0 b d + (ks - 1) = pl.nextGrid s d - 1 := by dsimp only [ks]; ring
      rw [this]
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
    have hs1 : s + 1 - s = 1 := by omega
    rw [hs1, Nat.cast_one, one_mul] at hcd
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    unfold W_U blkHi at *; linarith
  have hcap_le_rd : cap ≤ rd := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hdead_s : cap + pl.τ_can ≤ uks := by
    have hsl := hslot_slack s
    have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have hblk_pos : 0 < pl.blkLo :=
      mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
    have h1le : (1 : ℝ) ≤ ((pl.slotOf s d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ pl.slotOf s d + 1)
    rw [huks_eq]; nlinarith [cp.hτ_le_blkLo]
  by_cases hdev : cap + pl.τ_can < rd
  · exact Or.inl ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, hdev⟩
  push Not at hdev
  by_cases hloss : EvBlockFwdLoss pl s d
  · exact Or.inr (Or.inl hloss)
  have hhp0_rd : backlogM (d.hostPaused m.sender) rd = 0 :=
    le_antisymm (not_lt.1 fun hpos => hloss ⟨rd, hcap_le_rd, hdev, Or.inl hpos⟩)
      (backlogM_nonneg (hsh.hostPaused_right m.sender) rd)
  have hhand_eq : w.source.handed s = rd := by
    rw [handed_eq_handedAtM hB su.hex hd hsh s]
    change rd + backlogM (d.hostPaused m.sender) rd = rd
    rw [hhp0_rd, add_zero]
  have hcan_s : CanSend cfg p w la j s :=
    canSend_of_kept hB su.hex hd hsh p su.hnodup la j hs_kept su.hmsg_fr su.hfr_fr su.hN_fr
  obtain ⟨-, -, hlost_iff, -⟩ := lossOnly_delivery_props pl hd hsh hcms hcch hcap_le_rd hdev hloss
    q_s (a := max (rd + backlogM (d.linkPaused m.sender j) rd)
      (max (rd + backlogM (d.mediumStorm m.sender) rd)
        (rd + backlogM d.channelStorm
          (rd + d.split m.sender m.sender * f.roundTrip m.sender m.sender))))
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  by_cases hdrop : d.dropped m.sender j q_s = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, Or.inl hdrop⟩)))
  have hnlost_s : ¬ d.lost f m.sender j (w.source.handed s) q_s := by
    rw [hhand_eq, hlost_iff]; exact hdrop
  have hnot_held_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j :=
    mem_missing_imp_not_held_step cfg p w la hR.sender hcb_pos su.hj n_fb hs_miss
  have huk_le_obs : uk ≤ d.observed f m.sender j rd q_s := by
    by_contra hlt; push Not at hlt
    obtain ⟨n_a, q_a, msg_a, he_a, hq_a, hdest_a, hsym_a, ht_a⟩ :=
      sys_arrival_of_not_lost su.hj_rem hR hcan_s hnlost_s
    have hna_lt : n_a < n_fb := by
      by_contra hge
      have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      rw [hfb_time] at h1; rw [hhand_eq] at ht_a; linarith
    have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
      p.fecK cfg.capBlock s n_a q_a msg_a (s % (p.fecK : ℕ)) he_a hq_a hsym_a (Or.inl rfl)
      (N := n_fb) (by omega)
    rw [hdest_a] at hsub; exact hnot_held_fb hsub
  have huk_le_rch : uk ≤ d.reaches f m.sender j rd q_s := by
    by_contra hlt; push Not at hlt
    have hobs_eq : d.observed f m.sender j rd q_s
        = d.reaches f m.sender j rd q_s
          + backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
    have hpos : 0 < backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by linarith
    obtain ⟨t, ht1, ht2, hpt⟩ := exists_backlogM_pos_in_Icc_of_add_gt
      (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
      (L_cut := uk - pl.Δ) (R_cut := uk) hpos
      (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
    linarith [hhpj_k t ht1 ht2]
  have hcut_le_KL : uk - W_cut ≤ pl.gridTime b (pl.K_L : ℤ) d := by
    have hstep := (pl.gridTime_diff_bounds su.htick hd b hk_hi.le).1
    have hnn : 0 ≤ (((pl.K_L : ℤ) - k : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (pl.K_L : ℤ) - k))
        (mul_pos (Real.exp_pos _) su.htick).le
    linarith
  rcases hcut with ⟨hfwd_clean, hpo_fit⟩ | ⟨hk0, hpost_le⟩
  · -- Clean-cut regime (`T_pre`): split on `rd ≤ uk - W_cut` vs `uk - W_cut < rd`.
    by_cases hrd_old : rd ≤ uk - W_cut
    · right; right; right; right; left
      set a := uk - W_cut
      have ha_clean := hfwd_clean a le_rfl (by linarith [pl.hD_rev])
      have hlp_c : rd + backlogM (d.linkPaused m.sender j) rd ≤ a := by
        have := backlogM_add_mono (hsh.linkPaused_monotone m.sender j)
          (hsh.linkPaused_right m.sender j) (hd.linkPaused_tame m.sender j) hrd_old
        rw [ha_clean.2.1, add_zero] at this; exact this
      have hms_c : rd + backlogM (d.mediumStorm m.sender) rd ≤ a := by
        have := backlogM_add_mono (hsh.mediumStorm_monotone m.sender)
          (hsh.mediumStorm_right m.sender) htame_ms0 hrd_old
        rw [ha_clean.2.2.1, add_zero] at this; exact this
      have hcs_c : rd + backlogM d.channelStorm
          (rd + d.split m.sender m.sender * f.roundTrip m.sender m.sender) ≤ a := by
        set c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
        have := backlogM_add_mono hsh.channelStorm_monotone hsh.channelStorm_right htame_cs
          (show rd + c0 ≤ a + c0 by linarith)
        rw [ha_clean.2.2.2.2, add_zero] at this; linarith
      exact evUSlotStormJit_of_cut pl su.htick su.hj hd hsh hcms hcch hWrx_nn hjit_busy hk_hi
        hs_lt hlo_s hdead_s hdev hloss hhand_eq hs_hold huk_le_rch hlp_c hms_c hcs_c hcut_le_KL
    · -- `uk - W_cut < rd`: since `rd ≤ uk + D_rev`, `FwdEpFree f j d rd` holds!
      push Not at hrd_old
      have hrd_hi_k : rd ≤ uk + pl.D_rev := by
        obtain ⟨e, he_mem, he1, -⟩ := hs_cache
        have hhand_le_n : w.source.handed s ≤ (adaptiveCodedSolution cfg p).eventTime w la n :=
          he1 ▸ mem_cache_imp_handed_le cfg p w la hR.sender n e he_mem
        rw [hhand_eq] at hhand_le_n; linarith
      have hfep_rd : FwdEpFree f j d rd := hfwd_clean rd hrd_old.le hrd_hi_k
      -- Split on `nextGrid s ≤ z0 + k` (normal `EvUSlotJit`) vs `z0 + k < nextGrid s` (parity).
      by_cases hng_le_k : pl.nextGrid s d ≤ pl.z0 b d + k
      · right; right; right; left
        have huks_le_uk : uks ≤ uk := by
          have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := ks) (k₂ := k)
            (by dsimp only [ks]; omega)).1
          have hnn : 0 ≤ ((k - ks : ℤ) : ℝ) * pl.tickLo :=
            mul_nonneg (by exact_mod_cast (by dsimp only [ks]; omega : (0 : ℤ) ≤ k - ks))
              (mul_pos (Real.exp_pos _) su.htick).le
          linarith
        have huks_le_rch : uks ≤ d.reaches f m.sender j rd q_s := huks_le_uk.trans huk_le_rch
        obtain ⟨-, -, -, harr_clean, hrch_clean⟩ := fwd_clean_delivery hsh hfep_rd q_s
        refine ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, Or.inr ?_⟩
        have htx0 : 0 ≤ d.txJitter m.sender rd := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown0 : 0 ≤ d.jitter m.sender j rd := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have harr_ge : rd ≤ d.arrivesAtRx f m.sender j rd q_s := by
          rw [harr_clean]
          linarith [mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le,
            hd.pktJitter_nonneg m.sender j q_s]
        have hsl := hslot_slack s; rw [← huks_eq] at hsl
        by_cases harr_le : d.arrivesAtRx f m.sender j rd q_s ≤ uks
        · refine ⟨rd, rd, d.arrivesAtRx f m.sender j rd q_s, by linarith, by linarith,
            by linarith, by linarith, by linarith, harr_le, ?_⟩
          dsimp only [qs]; linarith [harr_clean, hrch_clean]
        · push Not at harr_le
          have hrx0 : 0 ≤ d.rxJitter j uks := by
            unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          refine ⟨rd, rd, uks, by linarith, by linarith, by linarith, by linarith,
            by linarith, le_rfl, ?_⟩
          dsimp only [qs]; linarith [harr_clean]
      · -- Parity overtake: `z0 + k < nextGrid s` ⇒ `z0 + k = nextGrid s - 1` and `s - r` failed!
        push Not at hng_le_k
        rcases hcases with ha | ⟨-, hnorm | hpo⟩
        · exact absurd ha hs_not_alive
        · -- `hnorm`: `uks ≤ observed(rd, q_s)` with `FwdEpFree rd`, so either `EvHpjU` at `ks`
          -- (when `reaches < uks`) or `EvUSlotJit` at `(ks, qs)` (when `uks ≤ reaches`).
          have hobs_uks : uks ≤ d.observed f m.sender j rd q_s := by
            rcases hnorm with hnc | hl | ho
            · exact absurd hcan_s hnc
            · exact absurd hl hnlost_s
            · rwa [huks_eq, ← hhand_eq]
          by_cases huks_le_rch : uks ≤ d.reaches f m.sender j rd q_s
          · right; right; right; left
            obtain ⟨-, -, -, harr_clean, hrch_clean⟩ := fwd_clean_delivery hsh hfep_rd q_s
            refine ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, Or.inr ?_⟩
            have htx0 : 0 ≤ d.txJitter m.sender rd := by
              unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
            have hown0 : 0 ≤ d.jitter m.sender j rd := by
              unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
            have harr_ge : rd ≤ d.arrivesAtRx f m.sender j rd q_s := by
              rw [harr_clean]
              linarith [mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le,
                hd.pktJitter_nonneg m.sender j q_s]
            have hsl := hslot_slack s; rw [← huks_eq] at hsl
            by_cases harr_le : d.arrivesAtRx f m.sender j rd q_s ≤ uks
            · refine ⟨rd, rd, d.arrivesAtRx f m.sender j rd q_s, by linarith, by linarith,
                by linarith, by linarith, by linarith, harr_le, ?_⟩
              dsimp only [qs]; linarith [harr_clean, hrch_clean]
            · push Not at harr_le
              have hrx0 : 0 ≤ d.rxJitter j uks := by
                unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
              refine ⟨rd, rd, uks, by linarith, by linarith, by linarith, by linarith,
                by linarith, le_rfl, ?_⟩
              dsimp only [qs]; linarith [harr_clean]
          · push Not at huks_le_rch
            right; right; left
            have hobs_eq : d.observed f m.sender j rd q_s
                = d.reaches f m.sender j rd q_s
                  + backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by
              unfold Draw.observed
              rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
            have hpos : 0 < backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by linarith
            exact exists_backlogM_pos_in_Icc_of_add_gt
              (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
              (L_cut := uks - pl.Δ) (R_cut := uks) hpos
              (by linarith [pl.hΔ_pos]) huks_le_rch.le (by linarith [pl.hΔ_pos])
        · obtain ⟨hmod, hkle, hcap_po, r, hr1, hrk, hfail_r⟩ := hpo
          by_cases hng_eq : pl.nextGrid s d = pl.z0 b d - (k_busy : ℤ)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hng_eq, hcap_po⟩)))))
          · -- Show `pl.z0 b d + k = pl.nextGrid s d - 1` using `cap_po` and `hhand_eq`!
            have hk_eq_pred : pl.z0 b d + k = pl.nextGrid s d - 1 := by
              -- If `z0 + k < nextGrid s - 1`, then `uk + tickLo ≤ u_{nextGrid s - 1} < ...`
              -- Wait: `s ∈ missing` at `n_fb` (`uk`), so `rxMax(n_fb) = some M` with `s ≤ M`,
              -- hence `cap + split*rtt ≤ uk` (by `mem_U_cases` proof: `M = s` or `M ≥ s+1`!).
              -- If `z0 + k < nextGrid s - 1`, `uk + tickLo ≤ u_{nextGrid s - 1} < cap(s+1) +
              -- split*rtt ≤ cap + blkHi + split*rtt < cap + tickLo + split*rtt`, contradiction!
              by_contra hne
              have hlt2 : pl.z0 b d + k < pl.nextGrid s d - 1 := by omega
              have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k)
                (k₂ := pl.nextGrid s d - 1 - pl.z0 b d) (by omega)).1
              have h1z : (1 : ℝ) ≤ (((pl.nextGrid s d - 1 - pl.z0 b d) - k : ℤ) : ℝ) := by
                exact_mod_cast (by omega : (1 : ℤ) ≤ (pl.nextGrid s d - 1 - pl.z0 b d) - k)
              have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
              have hupred : pl.gridTime b (pl.nextGrid s d - 1 - pl.z0 b d) d
                  = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
                unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
                have : pl.z0 b d + (pl.nextGrid s d - 1 - pl.z0 b d) = pl.nextGrid s d - 1 := by
                  ring
                rw [this]
              have hbr1 := (pl.nextGrid_bracket su.htick su.hj hd hsh s).1
              have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
              have hs1 : s + 1 - s = 1 := by omega
              rw [hs1, Nat.cast_one, one_mul] at hcd
              have h2blk := pl.h2blk_lt_tick
              have hblk_pos : 0 < (m.devBlockSize none : ℝ) / m.rate :=
                div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos
              have hexp_pos : 0 < Real.exp m.clockTolerance := Real.exp_pos _
              obtain ⟨M, hM, hsM, -⟩ := missing_within_nonSender cfg p w la su.hj n_fb s hs_miss
              obtain ⟨n_sM, n_aM, l_M, -, -, h2M, hhand_M, -, -, hdel_M⟩ :=
                rxMax_imp_delivered_from_sender_ge cfg p w la hR.sender hR.passes su.hj n_fb M hM
              have hcap_M : cap ≤ w.source.handed M := by
                have hsm_d : StrictMono (d.deviceReading f none) :=
                  clockAdvance_strictMono (hd.device_continuous none)
                have h1 : cap ≤ d.captureAt f ((M + 1) * m.devBlockSize none - 1) := by
                  refine hsm_d.le_iff_le.1 ?_
                  rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
                  have hidx : (s + 1) * m.devBlockSize none - 1
                      ≤ (M + 1) * m.devBlockSize none - 1 :=
                    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
                  linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
                have h0 := captureAt_add_le_readyAtM hd hsh (b := M) le_rfl
                rw [sub_self, mul_zero, add_zero] at h0
                rw [hR.handed M]; exact (h1.trans h0).trans (readyAtM_le hsh M)
              rw [hR.deliver] at hdel_M; unfold Draw.delivery at hdel_M
              by_cases hlM : d.lost f cfg.sender j
                  ((adaptiveCodedSolution cfg p).eventTime w la n_sM)
                  (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_sM l_M)
              · simp only [hlM, ↓reduceIte] at hdel_M; cases hdel_M
              · simp only [hlM, ↓reduceIte] at hdel_M
                have harr_M := (Option.some.inj hdel_M).symm
                have hobs_M := observed_ge_split hd m.sender j
                  ((adaptiveCodedSolution cfg p).eventTime w la n_sM)
                  (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_sM l_M)
                have hfb_ge : (adaptiveCodedSolution cfg p).eventTime w la n_aM ≤ uk :=
                  hfb_time ▸ CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la h2M.le
                have h1blk :
                    d.captureAt f ((s + 2) * m.devBlockSize none - 1) - cap < pl.tickLo := by
                  have : (s + 1 + 1) = s + 2 := by omega
                  rw [this] at hcd; unfold WifiArqPlan.tickLo; nlinarith
                have harr_M' : (adaptiveCodedSolution cfg p).eventTime w la n_aM
                    = d.observed f m.sender j
                        ((adaptiveCodedSolution cfg p).eventTime w la n_sM)
                        (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_sM l_M) :=
                  harr_M
                have hfb_ge' : (adaptiveCodedSolution cfg p).eventTime w la n_aM
                    ≤ pl.gridTime b k d := hfb_ge
                nlinarith only [hstep, h1z, htk, hupred, hbr1, hhand_M, hcap_M, hobs_M, harr_M',
                  hfb_ge', h1blk]
            right; right; right; right; right; left
            refine ⟨hmod, hkle, hcap_po, by omega,
              po_clean_imp_dev_or_jit cp su hB hR hs_lt hk_eq_pred hhpj_k hfwd_clean
                hpo_fit hcap_po hr1 hrk (by omega) hfail_r⟩
  · -- Post-cut regime (`0 ≤ k ∧ postDelayEnd pl b d ≤ uk - W_cut`):
    right; right; right; right; left
    have hrd_le_tb : rd ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can := by
      have hsm_d : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      have hcap_le_b : cap ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) := by
        refine hsm_d.le_iff_le.1 ?_
        rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
        have hidx : (s + 1) * m.devBlockSize none - 1 ≤ (b + 1) * m.devBlockSize none - 1 :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
        linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
      linarith
    set tb := d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
    set c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
    have hlp_c : rd + backlogM (d.linkPaused m.sender j) rd ≤ uk - W_cut :=
      (backlogM_add_mono (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j)
        (hd.linkPaused_tame m.sender j) hrd_le_tb).trans
        ((le_max_left _ _).trans hpost_le)
    have hms_c : rd + backlogM (d.mediumStorm m.sender) rd ≤ uk - W_cut :=
      (backlogM_add_mono (hsh.mediumStorm_monotone m.sender) (hsh.mediumStorm_right m.sender)
        htame_ms0 hrd_le_tb).trans
        ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hpost_le)
    have hcs_c : rd + backlogM d.channelStorm (rd + c0) ≤ uk - W_cut := by
      have h1 := backlogM_add_mono hsh.channelStorm_monotone hsh.channelStorm_right htame_cs
        (show rd + c0 ≤ tb + c0 by linarith)
      have h2 : tb + backlogM d.channelStorm (tb + c0) ≤ uk - W_cut :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans hpost_le
      linarith
    exact evUSlotStormJit_of_cut pl su.htick su.hj hd hsh hcms hcch hWrx_nn hjit_busy hk_hi
      hs_lt hlo_s hdead_s hdev hloss hhand_eq hs_hold huk_le_rch hlp_c hms_c hcs_c hcut_le_KL

open Classical in
/-- **Loss-only deterministic `U` cardinality bound (`core_U_card_bound_lossOnly`):**
bounds any finset `U ⊆ Finset.range b` of kept blocks satisfying the `block_lossOnly_at_clean_tick`
classification by `Q_cap + captureBuffer + N_trig_init`, `U_loss` (pure-loss forward episodes
only, ZERO pure-delay `lpF`/`ms0`/`cs` and ZERO `U_ep_po`!), `5 * T_hpj_U`, `U_jit_sum`,
`U_storm_jit_sum`, and `2 * U_dev_sum`. -/
theorem core_U_card_bound_lossOnly [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy Q_cap : ℕ}
    {W_cut W_rx W_own_lp : ℝ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hQ_pos : 1 ≤ Q_cap)
    (halive_lt : (AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)).card < Q_cap)
    {U : Finset ℕ} (hU_rng : U ⊆ Finset.range b)
    (hU_kept : ∀ s ∈ U, w.source.kept s = true)
    (hU_loss : ∀ s ∈ U,
      s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
        ∨ ((pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
              ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s)
            ∧ (pl.nextGrid s d ≤ pl.z0 b d - (k_busy : ℤ) - 1
                ∨ (let ks := pl.nextGrid s d - pl.z0 b d
                   let qs : Fin 5 :=
                     ⟨pl.slotOf s d, (pl.slotOf_props su.htick su.hj hR.regular hR.shaped).1 s⟩
                   EvUSlotDev pl b ks qs d
                     ∨ EvBlockFwdLoss pl s d
                     ∨ EvHpjU pl b ks d
                     ∨ EvUSlotJit pl la b ks qs d
                     ∨ EvUSlotStormJit pl la W_cut W_rx W_own_lp b ks qs d
                     ∨ ((s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
                         ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
                             + d.split m.sender j * f.roundTrip m.sender j
                             ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
                         ∧ pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d
                         ∧ ∃ q' : Fin 5,
                             EvUSlotDev pl b (ks - 1) q' d ∨ EvUSlotJit pl la b (ks - 1) q' d)
                     ∨ (pl.nextGrid s d = pl.z0 b d - (k_busy : ℤ)
                         ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
                             + d.split m.sender j * f.roundTrip m.sender j
                             ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)))))) :
    let T_pre := Finset.Ico (-(k_busy : ℤ)) 0
    let U_loss := (Finset.range b).filter fun s =>
      pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d ∧ EvBlockFwdLoss pl s d
    let T_hpj_U := T_pre.filter fun k => EvHpjU pl b k d
    let U_jit_sum := ∑ k ∈ T_pre,
      ((Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card
        + if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0)
    let U_storm_jit_sum := ∑ k ∈ T_pre,
      (Finset.univ.filter fun q : Fin 5 =>
        EvUSlotStormJit pl la W_cut W_rx W_own_lp b k q d).card
    let U_dev_sum := ∑ k ∈ T_pre,
      (Finset.univ.filter fun q : Fin 5 => EvUSlotDev pl b k q d).card
    U.card ≤ (Q_cap + m.captureBuffer + N_trig_init pl)
      + U_loss.card + 5 * T_hpj_U.card + U_jit_sum + U_storm_jit_sum + 2 * U_dev_sum := by
  classical
  intro T_pre U_loss T_hpj_U U_jit_sum U_storm_jit_sum U_dev_sum
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨hslot_lt, hslot_inj, -⟩ := pl.slotOf_props su.htick su.hj hd hsh
  let U_alive := U.filter fun s => s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
  let U_pre := U.filter fun s => s ∉ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
    ∧ pl.nextGrid s d ≤ pl.z0 b d - (k_busy : ℤ) - 1
  let U_po_z0 := U.filter fun s => pl.nextGrid s d = pl.z0 b d - (k_busy : ℤ)
    ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
  let U_in := U.filter fun s => pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d
  let A_loss := U_in.filter fun s => EvBlockFwdLoss pl s d
  let A_hpj := U_in.filter fun s => EvHpjU pl b (pl.nextGrid s d - pl.z0 b d) d
  let A_jit := U_in.filter fun s =>
    EvUSlotJit pl la b (pl.nextGrid s d - pl.z0 b d) ⟨pl.slotOf s d, hslot_lt s⟩ d
  let A_sj := U_in.filter fun s =>
    EvUSlotStormJit pl la W_cut W_rx W_own_lp b (pl.nextGrid s d - pl.z0 b d)
      ⟨pl.slotOf s d, hslot_lt s⟩ d
  let A_dev := U_in.filter fun s =>
    EvUSlotDev pl b (pl.nextGrid s d - pl.z0 b d) ⟨pl.slotOf s d, hslot_lt s⟩ d
  let U_po_in := U.filter fun s => pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d
    ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
    ∧ ∃ q' : Fin 5,
        EvUSlotDev pl b (pl.nextGrid s d - pl.z0 b d - 1) q' d
          ∨ EvUSlotJit pl la b (pl.nextGrid s d - pl.z0 b d - 1) q' d
  have hcov : U ⊆ U_alive ∪ U_pre ∪ U_po_z0 ∪ A_loss ∪ A_hpj ∪ A_jit ∪ A_sj ∪ A_dev ∪ U_po_in := by
    intro s hs
    by_cases ha : s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
    · simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Finset.mem_filter.2 ⟨hs, ha⟩))))))))
    by_cases hpre : pl.nextGrid s d ≤ pl.z0 b d - (k_busy : ℤ) - 1
    · simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Finset.mem_filter.2 ⟨hs, ha, hpre⟩))))))))
    have hng_lo : pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d := by omega
    have hs_in : s ∈ U_in := Finset.mem_filter.2 ⟨hs, hng_lo⟩
    rcases hU_loss s hs with ha' | ⟨-, hpre' | hcls⟩
    · exact absurd ha' ha
    · exact absurd hpre' hpre
    · simp only [Finset.mem_union]
      rcases hcls with hdev | hloss | hhpj | hjit | hsj | hpo | hpoz0
      · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hs_in, hdev⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr (Finset.mem_filter.2 ⟨hs_in, hloss⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hs_in, hhpj⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hs_in, hjit⟩))))
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hs_in, hsj⟩)))
      · exact Or.inr (Finset.mem_filter.2 ⟨hs, hpo.2.2.2.1, hpo.2.2.1, hpo.2.2.2.2⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Finset.mem_filter.2 ⟨hs, hpoz0⟩)))))))
  have h1 : U_alive.card ≤ Q_cap - 1 := by
    have hsub : U_alive ⊆ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1) :=
      fun _ hs => (Finset.mem_filter.1 hs).2
    have := Finset.card_le_card hsub; omega
  have h2 : U_pre.card ≤ N_trig_init pl + (m.captureBuffer - 1) := by
    refine U_pre_boundary_card_le pl su.htick su.hj hB hd hsh (b := b) (k_prev := -(k_busy : ℤ) - 1)
      (fun s hs => hU_kept s (Finset.mem_filter.1 hs).1)
      (fun s hs => by have := (Finset.mem_filter.1 hs).2.2; omega)
      (fun s hs => ?_)
    have hsU := (Finset.mem_filter.1 hs).1
    have hna := (Finset.mem_filter.1 hs).2.1
    rcases hU_loss s hsU with ha | ⟨hhold, -⟩
    · exact absurd ha hna
    · exact hhold
  have h3 : U_po_z0.card ≤ 1 := by
    refine Finset.card_le_one.2 fun s₁ hs₁ s₂ hs₂ => ?_
    have h1' := (Finset.mem_filter.1 hs₁).2
    have h2' := (Finset.mem_filter.1 hs₂).2
    exact parity_unique_per_tick pl su.htick su.hj hd hsh (z := pl.z0 b d - (k_busy : ℤ) - 1)
      (by omega) (by have := h1'.2; rw [h1'.1] at this; exact this)
      (by omega) (by have := h2'.2; rw [h2'.1] at this; exact this)
  let φ_n : ℕ → ℤ × Fin 5 := fun s => (pl.nextGrid s d - pl.z0 b d, ⟨pl.slotOf s d, hslot_lt s⟩)
  have hφ_inj : Set.InjOn φ_n U_in := fun s₁ _ s₂ _ heq => by
    by_contra hne
    have hng : pl.nextGrid s₁ d = pl.nextGrid s₂ d := by
      have := congrArg Prod.fst heq; dsimp only [φ_n] at this; omega
    have hsl : pl.slotOf s₁ d = pl.slotOf s₂ d := congrArg (fun x => x.2.1) heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsl (ne_of_gt (hslot_inj s₁ s₂ hlt hng))
    · exact absurd hsl (ne_of_lt (hslot_inj s₂ s₁ hgt hng.symm))
  have hmem_T : ∀ s ∈ U_in, pl.nextGrid s d - pl.z0 b d ∈ T_pre := fun s hs => by
    have hsb := Finset.mem_range.1 (hU_rng (Finset.mem_filter.1 hs).1)
    have hng_lo := (Finset.mem_filter.1 hs).2
    have hng_hi := nextGrid_le_z0_sub_one cp su.htick su.hj hd hsh hsb
    exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hc_loss : A_loss.card ≤ U_loss.card := Finset.card_le_card fun s hs =>
    Finset.mem_filter.2 ⟨hU_rng (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1,
      (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2, (Finset.mem_filter.1 hs).2⟩
  have hc_hpj : A_hpj.card ≤ 5 * T_hpj_U.card := by
    have hsub_i : A_hpj.image φ_n ⊆ T_hpj_U ×ˢ (Finset.univ : Finset (Fin 5)) := by
      intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨hmem_T s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩, Finset.mem_univ _⟩
    rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
    exact (Finset.card_le_card hsub_i).trans (by simp [mul_comm])
  have hc_jit : A_jit.card
      ≤ ∑ k ∈ T_pre, (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card := by
    let target := T_pre.biUnion fun k =>
      (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).image fun q => (k, q)
    have hsub_t : A_jit.image φ_n ⊆ target := by
      intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_biUnion.2 ⟨pl.nextGrid s d - pl.z0 b d, hmem_T s (Finset.mem_filter.1 hs).1,
        Finset.mem_image.2 ⟨⟨pl.slotOf s d, hslot_lt s⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
    exact (Finset.card_le_card hsub_t).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have hc_sj : A_sj.card ≤ U_storm_jit_sum := by
    let target := T_pre.biUnion fun k =>
      (Finset.univ.filter fun q : Fin 5 =>
        EvUSlotStormJit pl la W_cut W_rx W_own_lp b k q d).image fun q => (k, q)
    have hsub_t : A_sj.image φ_n ⊆ target := by
      intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_biUnion.2 ⟨pl.nextGrid s d - pl.z0 b d, hmem_T s (Finset.mem_filter.1 hs).1,
        Finset.mem_image.2 ⟨⟨pl.slotOf s d, hslot_lt s⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
    exact (Finset.card_le_card hsub_t).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have hc_dev : A_dev.card ≤ U_dev_sum := by
    let target := T_pre.biUnion fun k =>
      (Finset.univ.filter fun q : Fin 5 => EvUSlotDev pl b k q d).image fun q => (k, q)
    have hsub_t : A_dev.image φ_n ⊆ target := by
      intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_biUnion.2 ⟨pl.nextGrid s d - pl.z0 b d, hmem_T s (Finset.mem_filter.1 hs).1,
        Finset.mem_image.2 ⟨⟨pl.slotOf s d, hslot_lt s⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
    exact (Finset.card_le_card hsub_t).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  let ψ_p : ℕ → ℤ := fun s => pl.nextGrid s d - pl.z0 b d - 1
  have hψ_inj : Set.InjOn ψ_p U_po_in := fun s₁ hs₁ s₂ hs₂ heq => by
    have h1' := (Finset.mem_filter.1 hs₁).2
    have h2' := (Finset.mem_filter.1 hs₂).2
    have hng_eq : pl.nextGrid s₁ d = pl.nextGrid s₂ d := by dsimp only [ψ_p] at heq; omega
    exact parity_unique_per_tick pl su.htick su.hj hd hsh
      (z := pl.nextGrid s₁ d - 1) (by omega) h1'.2.1 (by omega) (hng_eq ▸ h2'.2.1)
  have hpo_mem_T : ∀ s ∈ U_po_in, ψ_p s ∈ T_pre := fun s hs => by
    have hsb := Finset.mem_range.1 (hU_rng (Finset.mem_filter.1 hs).1)
    have hng_lo := (Finset.mem_filter.1 hs).2.1
    have hng_hi := nextGrid_le_z0_sub_one cp su.htick su.hj hd hsh hsb
    exact Finset.mem_Ico.2 ⟨by dsimp only [ψ_p]; omega, by dsimp only [ψ_p]; omega⟩
  have hc_po : U_po_in.card
      ≤ (∑ k ∈ T_pre, if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0) + U_dev_sum := by
    let P_jit := U_po_in.filter fun s => ∃ q : Fin 5, EvUSlotJit pl la b (ψ_p s) q d
    let P_dev := U_po_in.filter fun s => ∃ q : Fin 5, EvUSlotDev pl b (ψ_p s) q d
    have hsub_p : U_po_in ⊆ P_jit ∪ P_dev := fun s hs => by
      obtain ⟨q', hq' | hq'⟩ := (Finset.mem_filter.1 hs).2.2.2
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, q', hq'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, q', hq'⟩)
    have hpj : P_jit.card
        ≤ ∑ k ∈ T_pre, if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0 := by
      rw [← Finset.card_image_of_injOn (hψ_inj.mono (Finset.filter_subset _ _))]
      have hsub_t : P_jit.image ψ_p ⊆ T_pre.filter fun k => ∃ q : Fin 5, EvUSlotJit pl la b k q d
          := by
        intro k hk; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_filter.2
          ⟨hpo_mem_T s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
      exact (Finset.card_le_card hsub_t).trans (by rw [Finset.card_filter])
    have hpd : P_dev.card ≤ U_dev_sum := by
      rw [← Finset.card_image_of_injOn (hψ_inj.mono (Finset.filter_subset _ _))]
      have hsub_t : P_dev.image ψ_p ⊆ T_pre.filter fun k => ∃ q : Fin 5, EvUSlotDev pl b k q d := by
        intro k hk; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_filter.2
          ⟨hpo_mem_T s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
      refine (Finset.card_le_card hsub_t).trans ?_
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hex
      · obtain ⟨q, hq⟩ := hex
        exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩
      · exact Nat.zero_le _
    have := (Finset.card_le_card hsub_p).trans (Finset.card_union_le P_jit P_dev)
    omega
  have hsum_jit : U_jit_sum
      = (∑ k ∈ T_pre, (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card)
        + ∑ k ∈ T_pre, if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0 :=
    Finset.sum_add_distrib
  have hcov_c := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le
    (U_alive ∪ U_pre ∪ U_po_z0 ∪ A_loss ∪ A_hpj ∪ A_jit ∪ A_sj ∪ A_dev) U_po_in
  have hu2 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0 ∪ A_loss ∪ A_hpj ∪ A_jit ∪ A_sj) A_dev
  have hu3 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0 ∪ A_loss ∪ A_hpj ∪ A_jit) A_sj
  have hu4 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0 ∪ A_loss ∪ A_hpj) A_jit
  have hu5 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0 ∪ A_loss) A_hpj
  have hu6 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0) A_loss
  have hu7 := Finset.card_union_le (U_alive ∪ U_pre) U_po_z0
  have hu8 := Finset.card_union_le U_alive U_pre
  have hcb := m.captureBuffer_pos
  omega

end LossOnlyU

end Unisono.Solutions.Adaptive
