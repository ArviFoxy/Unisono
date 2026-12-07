/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWifiSlack

/-!
# Post-`0` Slack Wi-Fi ARQ Conservation (`wifi_post_conservation_slack`)

Completes the upgraded deterministic Wi-Fi / hybrid / asymmetric conservation layer on `T_post`:

* **Section 1 — Slack `W_older` and `E_b` cardinality bounds (`core_W_card_bound_slack`,
  `core_Eb_card_bound_slack`):**
  - `core_W_card_bound_slack`: maps post-`0` failed older retransmissions under forward delay slack
    `sp.D_f` on `lpF` and delay-only `ms0` injectively into `EvWJitPost`.
  - `core_Eb_card_bound_slack`: uses `backlogM_add_mono` against `u_k + pl.D_rev` so **zero `W_cd`**
    is required on delay episodes (`lpF`, `ms0`, `cs`, `hp0`), mapping every retx of block `b`
    covering a clean post-`0` tick injectively into `EvEbJit`.
* **Section 2 — Paced post-`0` conservation (`post_paced_conservation`):**
  sharpens `arq_busyPeriod_conservation` so `U` only collects blocks `< b` that are fresh in
  `m.sender`'s cache (directly matching `QAlive pl w la b d (pl.z0 b d)`), achieving coefficient
  `⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1` on `E_b` and zero `t34` lookback on `lpF`/`ms0`.
* **Section 3 — Master post-`0` slack theorem (`wifi_post_conservation_slack`):**
  on `T_post = Ico k_start K_L` given a single post-`b` trigger delivered before `u_{k_start}`
  (zero per-tick `sTrig` checks!), bounds `p.arqBatchCap * (K_L - k_start)` by
  `(QAlive z_0).card`, `W_jit_post`, `c_cd * B * Eb_jit`, `B * |T_post \ T_clean_post|`, and
  `B * |(Ico (k_start - 3) K_L).filter EvRevPos|` (zero `+ 3 * B` boundary slack).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Slack `W_older` and `E_b` Cardinality Bounds -/

section SlackWEbBounds

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
/-- Helper: delivery bound under post-`0` slack conditions (`hp0 = outF = cs = 0`,
`lpF ≤ sp.D_f` with `lpF > 0 → outF(rel) = ms0 = 0`, `ms0 ≤ sp.D_f` with `ms0 > 0 → slF = 0`). -/
private theorem slack_post_delivery {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f)
    (hcms : f.stormCoupling m.sender j ≤ 1) {t : Time} (q : ℕ)
    (hhp0 : backlogM (d.hostPaused m.sender) t = 0)
    (hout_rel : backlogM (d.outage m.sender j) (t + backlogM (d.linkPaused m.sender j) t) = 0)
    (hcs0 : backlogM d.channelStorm
      (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0)
    (hlp_le : backlogM (d.linkPaused m.sender j) t ≤ sp.D_f)
    (hlp_ms : 0 < backlogM (d.linkPaused m.sender j) t → backlogM (d.mediumStorm m.sender) t = 0)
    (hms_le : backlogM (d.mediumStorm m.sender) t ≤ sp.D_f)
    (hms_sl : 0 < backlogM (d.mediumStorm m.sender) t → backlogM (d.stormLoss m.sender j) t = 0) :
    (d.lost f m.sender j t q ↔ d.dropped m.sender j q = true)
      ∧ t ≤ d.released m.sender j t
      ∧ d.released m.sender j t ≤ t + sp.D_f
      ∧ d.arrivesAtRx f m.sender j t q
          ≤ t + sp.D_f + d.txJitter m.sender t + f.roundTrip m.sender j
            + jScaleSingle f j * d.jitter m.sender j (d.released m.sender j t)
            + d.pktJitter m.sender j q := by
  have hlv : d.leaves m.sender t = t := by
    unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
      hhp0, add_zero]
  have hrel_eq : d.released m.sender j t = t + backlogM (d.linkPaused m.sender j) t := by
    unfold Draw.released
    rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
      (hsh.linkPaused_right m.sender j)]
  have hsb_eq : GenerativeWorld.backlog (d.mediumStorm m.sender) (d.leaves m.sender t)
      = backlogM (d.mediumStorm m.sender) t := by
    rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender)
      (hsh.mediumStorm_right m.sender)]
  have hch_eq : GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender t) = 0 := by
    unfold Draw.channelTime
    rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right, hcs0]
  have hout_r : GenerativeWorld.backlog (d.outage m.sender j) (d.released m.sender j t) = 0 := by
    rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j),
      hrel_eq, hout_rel]
  have hlost_iff : d.lost f m.sender j t q ↔ d.dropped m.sender j q = true := by
    unfold Draw.lost
    rw [hout_r, hsb_eq, hch_eq, hlv,
      backlog_eq_backlogM (hsh.stormLoss_monotone m.sender j) (hsh.stormLoss_right m.sender j)]
    simp only [lt_self_iff_false, or_false, false_or]
    constructor
    · rintro (h | ⟨hms, hsl⟩)
      · exact h
      · linarith [hms_sl hms]
    · exact Or.inl
  have hlp_nn := backlogM_nonneg (hsh.linkPaused_right m.sender j) t
  have hms_nn := backlogM_nonneg (hsh.mediumStorm_right m.sender) t
  have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
    have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
      (f.roundTrip_pos m.sender j).le
    linarith
  have hown_nn : 0 ≤ d.jitter m.sender j (d.released m.sender j t) := by
    unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
  have hbase_le : d.released m.sender j t
      + f.stormCoupling m.sender j * backlogM (d.mediumStorm m.sender) t ≤ t + sp.D_f := by
    rw [hrel_eq]
    by_cases hlp : 0 < backlogM (d.linkPaused m.sender j) t
    · rw [hlp_ms hlp, mul_zero, add_zero]; linarith
    · have hlp0 : backlogM (d.linkPaused m.sender j) t = 0 := le_antisymm (not_lt.1 hlp) hlp_nn
      rw [hlp0, add_zero]
      linarith [mul_le_mul_of_nonneg_right hcms hms_nn]
  have hjsc_le : (1 + if 0 < backlogM (d.mediumStorm m.sender) t
        then f.stormJitterFactor m.sender j else 0) ≤ jScaleSingle f j := by
    unfold jScaleSingle
    have hsf_nn := f.stormJitterFactor_nonneg m.sender j
    have hcf_nn := f.channelJitterFactor_nonneg m.sender j
    split_ifs
    · linarith [le_max_left (f.stormJitterFactor m.sender j) (f.channelJitterFactor m.sender j)]
    · linarith [le_max_left (f.stormJitterFactor m.sender j) (f.channelJitterFactor m.sender j)]
  refine ⟨hlost_iff, by linarith, by linarith, ?_⟩
  unfold Draw.arrivesAtRx; dsimp only
  rw [hsb_eq, hch_eq, hlv]
  simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_right hjsc_le hown_nn]

open Classical in
/-- **Slack post-`0` `W_older` cardinality bound (`core_W_card_bound_slack`):**
maps any finset `W` of post-`0` older retx failures under `sp.D_f` slack on `lpF`/`ms0` injectively
into `(q, l)` windows (`q ∈ Ico 0 (qPostCount pl)`) satisfying `EvWJitPost`. -/
theorem core_W_card_bound_slack [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hcms : f.stormCoupling m.sender j ≤ 1)
    {W : Finset (ℕ × ℕ)}
    (hW : ∀ x ∈ W,
      let cfg := ToldConfig.ofTold m
      let tn := (adaptiveCodedSolution cfg p).eventTime w la x.1
      let c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
      x.2 < b
      ∧ pl.gridTime b 0 d ≤ tn
      ∧ tn ≤ pl.gridTime b ((pl.K_L : ℤ) - 1) d + pl.D_rev
      ∧ backlogM (d.hostPaused m.sender) tn = 0
      ∧ backlogM (d.outage m.sender j) tn = 0
      ∧ backlogM (d.outage m.sender j) (tn + backlogM (d.linkPaused m.sender j) tn) = 0
      ∧ backlogM d.channelStorm (tn + c0) = 0
      ∧ backlogM (d.linkPaused m.sender j) tn ≤ sp.D_f
      ∧ (0 < backlogM (d.linkPaused m.sender j) tn → backlogM (d.mediumStorm m.sender) tn = 0)
      ∧ backlogM (d.mediumStorm m.sender) tn ≤ sp.D_f
      ∧ (0 < backlogM (d.mediumStorm m.sender) tn → backlogM (d.stormLoss m.sender j) tn = 0)
      ∧ (∀ t, tn ≤ t → t ≤ tn + pl.D_fwd → backlogM (d.hostPaused j) t = 0)
      ∧ ∃ l msg,
          (sendsAt (adaptiveCodedSolution cfg p) w la x.1 m.sender)[l]?
            = some (j, msg, codedSendOf p.fecK cfg.capBlock
                (some (x.2 / (p.fecK : ℕ), x.2 % (p.fecK : ℕ))))
          ∧ msg.lane = .audioRetx
          ∧ (d.lost f m.sender j tn (numberAt (adaptiveCodedSolution cfg p) w la m.sender j x.1 l)
              ∨ tn + pl.D_fwd < d.observed f m.sender j tn
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j x.1 l))) :
    W.card ≤ ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  set δ : ℝ := 3 * p.tick / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [su.htick]
  let qOf : ℕ → ℤ := fun n =>
    ⌊((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        - d.readingAtM f m.sender (pl.gridTime b 0 d)) / δ⌋
  let lOf : ℕ × ℕ → ℕ := fun x =>
    if h : x ∈ W then (hW x h).2.2.2.2.2.2.2.2.2.2.2.2.choose else 0
  let φ : ℕ × ℕ → ℤ × ℕ := fun x => (qOf x.1, lOf x)
  have hslot_spec : ∀ x (hx : x ∈ W),
      let n := x.1; let s := x.2; let q := qOf n; let l := lOf x
      q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)
      ∧ l < p.arqBatchCap
      ∧ d ∈ (retxOlderRule p cfg.capBlock m.sender j b (wStart pl b q)
          (wStop pl b q)).slotFirstAt l (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ EvWJitPost sp la b q l d := by
    intro x hx n s q l
    obtain ⟨hs_lt, ht_lo, ht_hi, hhp0, hout0, hout_rel, hcs0, hlp_le, hlp_ms, hms_le, hms_sl,
      hhpj, hrest⟩ := hW x hx
    have hl_eq : l = hrest.choose := by dsimp only [l, lOf]; rw [dite_eq_left hx]
    obtain ⟨msg, hget, hlane, hfail⟩ := hrest.choose_spec
    rw [← hl_eq] at hget hfail
    set tn := (adaptiveCodedSolution cfg p).eventTime w la n
    set r_ref := d.readingAtM f m.sender (pl.gridTime b 0 d)
    set r_n := (w.clock m.sender).read tn
    have hr_ref_eq : r_ref = (w.clock m.sender).read (pl.gridTime b 0 d) := by
      dsimp only [r_ref]; rw [hR.clock, Draw.readingAtM_eq hd]
    have hq_lo : wStart pl b q d ≤ r_n := by
      unfold wStart
      have := (le_div_iff₀ hδ_pos).1 (Int.floor_le ((r_n - r_ref) / δ))
      dsimp only [r_ref, r_n, q, qOf, δ] at *; linarith
    have hq_hi : r_n < wStop pl b q d := by
      unfold wStop
      have := (div_lt_iff₀ hδ_pos).1 (Int.lt_floor_add_one ((r_n - r_ref) / δ))
      dsimp only [r_ref, r_n, q, qOf, δ] at *; push_cast; linarith
    have hq_ge : (0 : ℤ) ≤ q := by
      have hge0 : 0 ≤ (r_n - r_ref) / δ := by
        refine div_nonneg (sub_nonneg.2 ?_) hδ_pos.le
        rw [hr_ref_eq]; exact (w.clock m.sender).strictMono.monotone ht_lo
      exact Int.floor_nonneg.2 hge0
    have hq_lt : q < (qPostCount pl : ℤ) := by
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht_lo).2
      rw [← hR.clock, ← hR.clock] at hclk
      have hstep_hi := (pl.gridTime_diff_bounds su.htick hd b
        (k₁ := 0) (k₂ := (pl.K_L : ℤ) - 1) (by have := pl.hKL_pos; omega)).2
      have hsub_le : (((pl.K_L : ℤ) - 1 - 0 : ℤ) : ℝ) ≤ (pl.K_L : ℝ) := by
        push_cast; linarith
      have htk_nn : 0 ≤ pl.tickHi := mul_nonneg (Real.exp_pos _).le su.htick.le
      have hdt_le : tn - pl.gridTime b 0 d ≤ (pl.K_L : ℝ) * pl.tickHi + pl.D_rev := by
        nlinarith [mul_le_mul_of_nonneg_right hsub_le htk_nn]
      have hdr_le : r_n - r_ref ≤ Real.exp m.clockTolerance * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev)
          := by
        rw [hr_ref_eq]
        exact hclk.trans (mul_le_mul_of_nonneg_left hdt_le (Real.exp_pos m.clockTolerance).le)
      have hdiv := div_le_div_of_nonneg_right hdr_le hδ_pos.le
      have hceil := Nat.le_ceil (Real.exp m.clockTolerance * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev)
        / δ)
      have hfl := Int.floor_le ((r_n - r_ref) / δ)
      have hlt_r : (q : ℝ) < (qPostCount pl : ℝ) := by
        unfold qPostCount; dsimp only [q, qOf, δ] at *; push_cast; linarith
      exact_mod_cast hlt_r
    have hwidth : wStop pl b q d - wStart pl b q d ≤ 3 * p.tick / 4 := by
      unfold wStop wStart; push_cast; linarith
    obtain ⟨hl_lt, hfat, hnum⟩ := retxOlderWindow_firstAt hR su.htick su.hpace_win
      (measurable_wStart pl b q) (measurable_wStop pl b q)
      (wStart_maskDraw pl b q) (wStop_maskDraw pl b q) hwidth hs_lt hget hlane hq_lo hq_hi
    have hsm_0 : StrictMono (d.reading f m.sender) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have htn_ge_lo : tWLo pl b q d ≤ tn := by
      unfold tWLo; rw [Draw.timeOfM_eq hd]; refine hsm_0.le_iff_le.1 ?_
      rw [hd.reading_timeOf, ← hR.clock]; exact hq_lo
    have htn_le_hi : tn ≤ tWHi pl b q d := by
      unfold tWHi; rw [Draw.timeOfM_eq hd]; refine hsm_0.le_iff_le.1 ?_
      rw [hd.reading_timeOf, ← hR.clock]; exact hq_hi.le
    refine ⟨Finset.mem_Ico.2 ⟨hq_ge, hq_lt⟩, hl_lt, hfat, ⟨toLex (n, l), hfat⟩, ?_⟩
    set qnum := olderNum pl la b q l d
    have hqnum_eq : qnum = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l := hnum
    rw [← hqnum_eq] at hfail
    obtain ⟨hlost_iff, hrel_ge, hrel_le, harr_le⟩ := slack_post_delivery sp hd hsh hcms qnum
      hhp0 hout_rel hcs0 hlp_le hlp_ms hms_le hms_sl
    by_cases hdrop : d.dropped m.sender j qnum = true
    · exact Or.inl hdrop
    · right
      have hnlost : ¬ d.lost f m.sender j tn qnum := by rw [hlost_iff]; exact hdrop
      have hobs_gt : tn + pl.D_fwd < d.observed f m.sender j tn qnum := hfail.resolve_left hnlost
      set arr := d.arrivesAtRx f m.sender j tn qnum
      have harr_ge : tn ≤ arr := by
        have htx0 : 0 ≤ d.txJitter m.sender (d.leaves m.sender tn) := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown0 : 0 ≤ d.jitter m.sender j (d.released m.sender j tn) := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
        have hpkt := hd.pktJitter_nonneg m.sender j qnum
        have hsc_nn : 0 ≤ 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender)
            (d.leaves m.sender tn) then f.stormJitterFactor m.sender j else 0)
          + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender tn)
            then f.channelJitterFactor m.sender j else 0) := by
          have := f.stormJitterFactor_nonneg m.sender j
          have := f.channelJitterFactor_nonneg m.sender j
          split_ifs <;> linarith
        have hms_nn := backlog_nonneg (d.mediumStorm m.sender) (d.leaves m.sender tn)
        have hcs_nn := backlog_nonneg d.channelStorm (d.channelTime f m.sender tn)
        unfold arr Draw.arrivesAtRx; dsimp only
        nlinarith [f.stormCoupling_nonneg m.sender j, f.channelCoupling_nonneg m.sender j]
      have hrch_gt : tn + pl.D_fwd < d.reaches f m.sender j tn qnum := by
        by_contra hle; push Not at hle
        have hrch_ge : tn ≤ d.reaches f m.sender j tn qnum := by
          have hrx0 : 0 ≤ d.rxJitter j arr := by
            unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          change tn ≤ arr + d.rxJitter j arr; linarith
        have hobs_eq : d.observed f m.sender j tn qnum
            = d.reaches f m.sender j tn qnum
              + backlogM (d.hostPaused j) (d.reaches f m.sender j tn qnum) := by
          unfold Draw.observed
          rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
        linarith [hhpj _ hrch_ge hle]
      by_cases harr_le_d : arr ≤ tn + pl.D_fwd
      · refine ⟨tn, d.released m.sender j tn, arr, htn_ge_lo, htn_le_hi,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        have hrch_eq : d.reaches f m.sender j tn qnum = arr + d.rxJitter j arr := rfl
        linarith
      · push Not at harr_le_d
        have hrx0 : 0 ≤ d.rxJitter j tn := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
        refine ⟨tn, d.released m.sender j tn, tn, htn_ge_lo, htn_le_hi,
          by linarith, by linarith, htn_ge_lo, by linarith [pl.hD_fwd], ?_⟩
        linarith
  have hφ_inj : Set.InjOn φ W := fun x₁ hx₁ x₂ hx₂ heq => by
    have hq_eq : qOf x₁.1 = qOf x₂.1 := congrArg Prod.fst heq
    have hl_eq : lOf x₁ = lOf x₂ := congrArg Prod.snd heq
    obtain ⟨-, -, hfat1, -⟩ := hslot_spec x₁ hx₁
    obtain ⟨-, -, hfat2, -⟩ := hslot_spec x₂ hx₂
    rw [hq_eq, hl_eq] at hfat1
    have hlex : toLex (x₁.1, lOf x₂) = toLex (x₂.1, lOf x₂) := by
      rcases lt_trichotomy (toLex (x₁.1, lOf x₂)) (toLex (x₂.1, lOf x₂)) with hlt | h | hgt
      · exact absurd hfat1.1 (Set.mem_iInter.1 hfat2.2 ⟨_, hlt⟩)
      · exact h
      · exact absurd hfat2.1 (Set.mem_iInter.1 hfat1.2 ⟨_, hgt⟩)
    have hn_eq : x₁.1 = x₂.1 := congrArg (fun z => (ofLex z).1) hlex
    obtain ⟨msg₁, hget1, -⟩ := (hW x₁ hx₁).2.2.2.2.2.2.2.2.2.2.2.2.choose_spec
    obtain ⟨msg₂, hget2, -⟩ := (hW x₂ hx₂).2.2.2.2.2.2.2.2.2.2.2.2.choose_spec
    have hl1 : lOf x₁ = (hW x₁ hx₁).2.2.2.2.2.2.2.2.2.2.2.2.choose := dite_eq_left hx₁
    have hl2 : lOf x₂ = (hW x₂ hx₂).2.2.2.2.2.2.2.2.2.2.2.2.choose := dite_eq_left hx₂
    rw [← hl1, hl_eq, hl2, hn_eq] at hget1
    rw [hget2] at hget1
    have hcs := congrArg (fun z => z.2.2) (Option.some.inj hget1)
    have hgrp : x₁.2 / (p.fecK : ℕ) = x₂.2 / (p.fecK : ℕ)
        ∧ x₁.2 % (p.fecK : ℕ) = x₂.2 % (p.fecK : ℕ) := by
      unfold codedSendOf at hcs
      have h1 := CodedSend.fec.inj hcs
      exact ⟨(congrArg (fun g : FecGroup => g.groupId) h1.1).symm, h1.2.symm⟩
    have hs_eq : x₁.2 = x₂.2 := by
      have h1 := Nat.div_add_mod x₁.2 (p.fecK : ℕ)
      have h2 := Nat.div_add_mod x₂.2 (p.fecK : ℕ)
      rw [← h1, ← h2, hgrp.1, hgrp.2]
    exact Prod.ext hn_eq hs_eq
  let target := (Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).biUnion fun q =>
    ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).image fun l => (q, l)
  have hsub : W.image φ ⊆ target := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hqm, hlt, -, hev⟩ := hslot_spec x hx
    exact Finset.mem_biUnion.2 ⟨qOf x.1, hqm,
      Finset.mem_image.2 ⟨lOf x, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hev⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injOn hφ_inj]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

/-- Helper: derives `backlogM d.channelStorm (t + c0) = 0` at any `t ∈ [uk, uk + pl.D_rev]` from
`X_rev3 = 0` on `[uk - (t34 + B_st), uk + D_rev + rtt(0,0)]` via `sum_rev3_backlogM_le`. -/
private theorem cs_zero_of_X_rev3_zero {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (htick : 0 < p.tick) (hj : j ≠ m.sender) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d)) {uk t : Time} (ht_lo : uk ≤ t)
    (ht_hi : t ≤ uk + pl.D_rev)
    (hx3 : ∀ u, uk - (t34 m p + cp.B_st) ≤ u →
      u ≤ uk + pl.D_rev + f.roundTrip m.sender m.sender → backlogM (X_rev3 f j d) u = 0) :
    backlogM d.channelStorm
      (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 := by
  set c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
  set c_r := d.split j m.sender * f.roundTrip j m.sender
  have hc0_nn : 0 ≤ c0 :=
    mul_nonneg (hd.split_mem m.sender m.sender).1.le (f.roundTrip_pos m.sender m.sender).le
  have hc0_le : c0 ≤ f.roundTrip m.sender m.sender := by
    have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender m.sender).2.le
      (f.roundTrip_pos m.sender m.sender).le
    linarith
  have hcr_nn : 0 ≤ c_r :=
    mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
  have hcr_le : c_r ≤ f.roundTrip m.sender j := by
    have h1 := mul_le_mul_of_nonneg_right (hd.split_mem j m.sender).2.le
      (f.roundTrip_pos j m.sender).le
    linarith [f.roundTrip_symm j m.sender]
  have hexp_le : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
    Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
  have hrtt_lt : f.roundTrip m.sender j < t34 m p := by
    have h1 := mul_le_mul_of_nonneg_right hexp_le (show 0 ≤ 3 * p.tick / 4 by linarith)
    unfold t34; linarith [sp.hpre_rtt_fit, sp.hD_rev_jit_nn, sp.hD_fwd_jit_nn]
  set u := t + c0 - c_r
  have hu_eq : u + c_r = t + c0 := by ring
  have hu_z : backlogM (X_rev3 f j d) u = 0 :=
    hx3 u (by linarith [cp.B_st_nonneg]) (by linarith)
  have hsum := sum_rev3_backlogM_le hsh hj u (htame3.bddAbove (X_rev3_mono hsh) u)
  rw [hu_eq] at hsum
  have h1 := backlogM_nonneg (hsh.linkPaused_right j m.sender) u
  have h2 := backlogM_nonneg (hsh.mediumStorm_right j) u
  have h3 := backlogM_nonneg hsh.channelStorm_right (t + c0)
  linarith

open Classical in
/-- **Slack `E_b` cardinality bound (`core_Eb_card_bound_slack`):**
using `backlogM_add_mono` against `u_k + pl.D_rev` on any clean post-`0` tick `k`, **zero `W_cd`**
is required on delay episodes (`lpF`, `ms0`, `cs`, `hp0`): every retx of block `b` in
`[u_k - W_cd m p, u_k + pl.D_rev]` maps injectively into cooldown windows `c < N_cd pl` satisfying
`EvEbJit`. -/
theorem core_Eb_card_bound_slack [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hgood_red : GoodRedBSlack cp b d) (hgood_hpj : GoodHpjB pl b d)
    {E_b : Finset ℕ}
    (hEb : ∀ n ∈ E_b,
      let cfg := ToldConfig.ofTold m
      let tn := (adaptiveCodedSolution cfg p).eventTime w la n
      pl.tCap b d ≤ tn
      ∧ (∃ k : ℤ, k < (pl.K_L : ℤ)
          ∧ IsCleanTickPostSlack sp cp la b k d
          ∧ pl.gridTime b k d - W_cd m p ≤ tn
          ∧ tn ≤ pl.gridTime b k d + pl.D_rev)
      ∧ ∃ msg,
          (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n m.sender
          ∧ msg.lane = .audioRetx) :
    E_b.card ≤ ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  let cOf : ℕ → ℕ := fun n =>
    Nat.floor (((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      - d.readingAtM f m.sender (pl.tCap b d)) / p.retxCooldown)
  have hfit_slack : ∀ k : ℤ, k < (pl.K_L : ℤ) →
      pl.gridTime b k d + pl.D_rev + sp.D_f + f.roundTrip m.sender j + pl.D_red_b + pl.D_hpj_b
        ≤ pl.tCap b d + L := by
    intro k hk
    have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hum2_le : pl.gridTime b (-2) d
        ≤ d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      refine hsm_j.le_iff_le.1 ?_; rw [hd.reading_timeOf]
      unfold WifiArqPlan.z0; rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
      have hadd : (⌊d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig)
          / p.tick⌋ + 2 + (-2) : ℤ)
        = ⌊d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick⌋ := by
        ring
      rw [hadd]; exact (le_div_iff₀ su.htick).1 (Int.floor_le _)
    have huk_le : pl.gridTime b k d - pl.gridTime b (-2) d
        ≤ ((pl.K_L + 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick) := by
      by_cases hge : (-2 : ℤ) ≤ k
      · have hdb := (pl.gridTime_diff_bounds su.htick hd b hge).2
        have hk1 : ((k - (-2) : ℤ) : ℝ) ≤ ((pl.K_L + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - (-2) ≤ ((pl.K_L + 1 : ℕ) : ℤ))
        have htk_nn : 0 ≤ pl.tickHi := mul_nonneg (Real.exp_pos _).le su.htick.le
        have h1 := mul_le_mul_of_nonneg_right hk1 htk_nn
        unfold WifiArqPlan.tickHi at hdb h1; linarith
      · push Not at hge
        have hdb := (pl.gridTime_diff_bounds su.htick hd b hge.le).1
        have hnn1 : 0 ≤ (((-2 : ℤ) - k : ℤ) : ℝ) * pl.tickLo :=
          mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ -2 - k))
            (mul_nonneg (Real.exp_pos _).le su.htick.le)
        have hnn2 : 0 ≤ ((pl.K_L + 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le su.htick.le)
        linarith
    have hcap_diff : d.captureAt f ((b + 2) * m.devBlockSize none) - pl.tCap b d
        ≤ Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate) := by
      unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
      have hle_n : b * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le)).2
      have hgap : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
          ≤ (((3 : ℕ) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
        rw [← sub_div, ← Nat.cast_sub hle_n]
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
        have : (b + 2) * m.devBlockSize none - b * m.devBlockSize none
            = 2 * m.devBlockSize none := by
          rw [← Nat.sub_mul]; simp
        omega
      have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
      unfold Draw.captureAt at *; linarith
    linarith [sp.hKL_fit_slack]
  have hwin_spec : ∀ n ∈ E_b,
      let c := cOf n
      c < N_cd pl
      ∧ (∃ l, d ∈ (retxBlockRule p cfg.capBlock m.sender j b (cdStart pl b c)
          (cdStop pl b c)).firstAt (adaptiveCodedSolution cfg p) m f la (toLex (n, l)))
      ∧ EvEbJit cp la b c d := by
    intro n hn c
    obtain ⟨ht_lo, ⟨k, hk_hi, hclean, htn_lo, htn_hi⟩, msg, hsend, hlane⟩ := hEb n hn
    set tn := (adaptiveCodedSolution cfg p).eventTime w la n
    set uk := pl.gridTime b k d
    set t_end := uk + pl.D_rev
    have hfit := hfit_slack k hk_hi
    have htn_le_L : tn ≤ pl.tCap b d + L := by
      linarith [sp.hD_f_nn, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    set r0 := d.readingAtM f m.sender (pl.tCap b d)
    set rn := (w.clock m.sender).read tn
    have hr0_eq : r0 = (w.clock m.sender).read (pl.tCap b d) := by
      dsimp only [r0]; rw [hR.clock, Draw.readingAtM_eq hd]
    have hr_ge : r0 ≤ rn := by
      rw [hr0_eq]; exact (w.clock m.sender).strictMono.monotone ht_lo
    have hnn : 0 ≤ (rn - r0) / p.retxCooldown := div_nonneg (sub_nonneg.2 hr_ge) su.hcd_pos.le
    have hc_lo : cdStart pl b c d ≤ rn := by
      unfold cdStart
      have := (le_div_iff₀ su.hcd_pos).1 (Nat.floor_le hnn)
      dsimp only [c, cOf, r0, rn] at *; linarith
    have hc_hi : rn < cdStop pl b c d := by
      unfold cdStop
      have := (div_lt_iff₀ su.hcd_pos).1 (Nat.lt_floor_add_one ((rn - r0) / p.retxCooldown))
      dsimp only [c, cOf, r0, rn] at *; push_cast; linarith
    have hc_lt : c < N_cd pl := by
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht_lo).2
      rw [← hR.clock, ← hR.clock] at hclk
      have hr_diff : rn - r0 ≤ Real.exp m.clockTolerance * L := by
        have := mul_le_mul_of_nonneg_left (show tn - pl.tCap b d ≤ L by linarith)
          (Real.exp_pos m.clockTolerance).le
        linarith
      have hdiv := div_le_div_of_nonneg_right hr_diff su.hcd_pos.le
      have hceil := Nat.le_ceil (Real.exp m.clockTolerance * L / p.retxCooldown)
      have hfl := Nat.floor_le hnn
      have hlt_r : (c : ℝ) < (N_cd pl : ℝ) := by unfold N_cd; push_cast; linarith
      exact_mod_cast hlt_r
    have hwidth : cdStop pl b c d - cdStart pl b c d ≤ p.retxCooldown := by
      unfold cdStop cdStart; push_cast; linarith
    obtain ⟨l, hget, hfat, hnum⟩ := retxBlockWindow_unique_firstAt hR su.htick su.hpace_win
      su.hmsg_retx su.hfr_retx su.hcap_big (measurable_cdStart pl b c) (measurable_cdStop pl b c)
      (cdStart_maskDraw pl b c) (cdStop_maskDraw pl b c) hwidth hsend hlane hc_lo hc_hi
    refine ⟨hc_lt, ⟨l, hfat⟩, ⟨toLex (n, l), hfat⟩, ?_⟩
    by_contra hnot_ev
    push Not at hnot_ev
    obtain ⟨hndrop, hpkt_le⟩ := hnot_ev
    have hndrop_f : d.dropped m.sender j (retxBNum pl la b c d) = false :=
      Bool.eq_false_iff.2 hndrop
    -- Use `backlogM_add_mono` against `t_end = uk + pl.D_rev` (ZERO `W_cd` on delay episodes!).
    have ht34_nn : 0 ≤ t34 m p :=
      mul_nonneg (Real.exp_pos m.clockTolerance).le (by linarith [su.htick])
    have hhp0_end : backlogM (d.hostPaused m.sender) t_end = 0 :=
      hclean.1 t_end (by linarith [pl.hD_rev]) le_rfl
    have hlv_le : d.leaves m.sender tn ≤ t_end := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      have h1 := backlogM_add_mono (hsh.hostPaused_monotone m.sender)
        (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) htn_hi
      rw [hhp0_end, add_zero] at h1; exact h1
    have hlv_ge : tn ≤ d.leaves m.sender tn := by
      unfold Draw.leaves
      linarith [backlog_nonneg (d.hostPaused m.sender) tn]
    set lv := d.leaves m.sender tn
    have hlp_end : backlogM (d.linkPaused m.sender j) t_end ≤ sp.D_f :=
      hclean.2.2.2.2.1 t_end (by linarith [pl.hD_rev]) le_rfl
    have hrel_le : d.released m.sender j tn ≤ t_end + sp.D_f := by
      unfold Draw.released
      rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j)]
      have h1 := backlogM_add_mono (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j) (hd.linkPaused_tame m.sender j) hlv_le
      linarith
    have hrel_ge : lv ≤ d.released m.sender j tn := by
      unfold Draw.released; linarith [backlog_nonneg (d.linkPaused m.sender j) lv]
    have hout_rel : GenerativeWorld.backlog (d.outage m.sender j)
        (d.released m.sender j tn) = 0 := by
      rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)]
      exact hclean.2.1 _ (by linarith) hrel_le
    set c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
    have hct_eq : d.channelTime f m.sender tn = lv + c0 := rfl
    have hsb_eq : GenerativeWorld.backlog (d.mediumStorm m.sender) lv
        = backlogM (d.mediumStorm m.sender) lv :=
      backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender) (hsh.mediumStorm_right m.sender) lv
    have hch_eq : GenerativeWorld.backlog d.channelStorm (lv + c0)
        = backlogM d.channelStorm (lv + c0) :=
      backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right (lv + c0)
    have hnlost : ¬ d.lost f m.sender j tn (retxBNum pl la b c d) := by
      unfold Draw.lost
      rw [hout_rel, hct_eq, hsb_eq, hch_eq,
        backlog_eq_backlogM (hsh.stormLoss_monotone m.sender j) (hsh.stormLoss_right m.sender j)]
      simp only [hndrop_f, lt_self_iff_false, false_or, Bool.false_eq_true]
      rintro ⟨hact, hsl⟩
      linarith [hclean.2.2.1 lv (by linarith) hlv_le hact]
    -- Bound delay base by `t_end + sp.D_f` via `backlogM_add_mono` + pairwise-overlap guard!
    have hms_end : backlogM (d.mediumStorm m.sender) t_end ≤ sp.D_f :=
      hclean.2.2.2.2.2.1 t_end (by linarith [pl.hD_rev]) le_rfl
    have hcs_end : backlogM d.channelStorm (t_end + c0) = 0 :=
      cs_zero_of_X_rev3_zero sp cp su.htick su.hj hd hsh htame3 (by linarith [pl.hD_rev]) le_rfl
        hclean.2.2.2.2.2.2.1
    have hms_bound : lv + backlogM (d.mediumStorm m.sender) lv ≤ t_end + sp.D_f := by
      have h1 := backlogM_add_mono (hsh.mediumStorm_monotone m.sender)
        (hsh.mediumStorm_right m.sender) htame_ms0 hlv_le
      linarith
    have hcs_bound : lv + backlogM d.channelStorm (lv + c0) ≤ t_end := by
      have h1 := backlogM_add_mono hsh.channelStorm_monotone hsh.channelStorm_right htame_cs
        (show lv + c0 ≤ t_end + c0 by linarith)
      rw [hcs_end, add_zero] at h1; linarith
    have hlp_lv_eq : d.released m.sender j tn = lv + backlogM (d.linkPaused m.sender j) lv := by
      unfold Draw.released
      rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j)]
    have hlp_nn := backlogM_nonneg (hsh.linkPaused_right m.sender j) lv
    have hms_nn := backlogM_nonneg (hsh.mediumStorm_right m.sender) lv
    have hcs_nn := backlogM_nonneg hsh.channelStorm_right (lv + c0)
    obtain ⟨hov_lm, hov_lc, hov_mc⟩ := hclean.2.2.2.1 lv (by linarith) hlv_le
    have hbase_le : d.released m.sender j tn
        + f.stormCoupling m.sender j * backlogM (d.mediumStorm m.sender) lv
        + f.channelCoupling m.sender j * backlogM d.channelStorm (lv + c0) ≤ t_end + sp.D_f := by
      by_cases hlp : 0 < backlogM (d.linkPaused m.sender j) lv
      · have hms0 : backlogM (d.mediumStorm m.sender) lv = 0 :=
          le_antisymm (not_lt.1 fun hm => hov_lm ⟨hlp, hm⟩) hms_nn
        have hcs0 : backlogM d.channelStorm (lv + c0) = 0 :=
          le_antisymm (not_lt.1 fun hc => hov_lc ⟨hlp, hc⟩) hcs_nn
        rw [hms0, hcs0, mul_zero, mul_zero, add_zero, add_zero]; exact hrel_le
      · have hlp0 : backlogM (d.linkPaused m.sender j) lv = 0 :=
          le_antisymm (not_lt.1 hlp) hlp_nn
        rw [hlp_lv_eq, hlp0, add_zero]
        by_cases hms : 0 < backlogM (d.mediumStorm m.sender) lv
        · have hcs0 : backlogM d.channelStorm (lv + c0) = 0 :=
            le_antisymm (not_lt.1 fun hc => hov_mc ⟨hms, hc⟩) hcs_nn
          rw [hcs0, mul_zero, add_zero]
          linarith [mul_le_mul_of_nonneg_right hcms hms_nn]
        · have hms0 : backlogM (d.mediumStorm m.sender) lv = 0 :=
            le_antisymm (not_lt.1 hms) hms_nn
          rw [hms0, mul_zero, add_zero]
          linarith [mul_le_mul_of_nonneg_right hcch hcs_nn, sp.hD_f_nn]
    set jsc_max := 1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j
    have hjsc_le : (1 + (if 0 < backlogM (d.mediumStorm m.sender) lv
          then f.stormJitterFactor m.sender j else 0)
        + (if 0 < backlogM d.channelStorm (lv + c0)
          then f.channelJitterFactor m.sender j else 0)) ≤ jsc_max := by
      have hsf := f.stormJitterFactor_nonneg m.sender j
      have hcf := f.channelJitterFactor_nonneg m.sender j
      dsimp only [jsc_max]; split_ifs <;> linarith
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    set arr := d.arrivesAtRx f m.sender j tn (retxBNum pl la b c d)
    set rch := d.reaches f m.sender j tn (retxBNum pl la b c d)
    have hown_nn : 0 ≤ d.jitter m.sender j (d.released m.sender j tn) := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    have harr_bound : arr ≤ t_end + sp.D_f + f.roundTrip m.sender j + d.txJitter m.sender lv
        + jsc_max * d.jitter m.sender j (d.released m.sender j tn)
        + d.pktJitter m.sender j (retxBNum pl la b c d) := by
      dsimp only [arr, Draw.arrivesAtRx]
      rw [hct_eq, hsb_eq, hch_eq]
      nlinarith [mul_le_mul_of_nonneg_right hjsc_le hown_nn]
    have hlv_ge_cap : pl.tCap b d ≤ lv := ht_lo.trans hlv_ge
    have hlv_le_L : lv ≤ pl.tCap b d + L := by
      linarith [sp.hD_f_nn, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    have hrel_ge_cap : pl.tCap b d ≤ d.released m.sender j tn := hlv_ge_cap.trans hrel_ge
    have hrel_le_L : d.released m.sender j tn ≤ pl.tCap b d + L := by
      linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    have hrx_lv : 0 ≤ d.rxJitter j lv := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
    have hred1 := hgood_red lv (d.released m.sender j tn) lv hlv_ge_cap hlv_le_L
      hrel_ge_cap hrel_le_L hlv_ge_cap hlv_le_L
    have harr_le_L : arr ≤ pl.tCap b d + L := by linarith [pl.hD_hpj_b]
    have harr_ge_cap : pl.tCap b d ≤ arr := by
      have htx : 0 ≤ d.txJitter m.sender lv := by
        unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
      have hpkt := hd.pktJitter_nonneg m.sender j (retxBNum pl la b c d)
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have hjsc_nn : 0 ≤ 1 + (if 0 < backlogM (d.mediumStorm m.sender) lv
            then f.stormJitterFactor m.sender j else 0)
          + (if 0 < backlogM d.channelStorm (lv + c0)
            then f.channelJitterFactor m.sender j else 0) := by
        have := f.stormJitterFactor_nonneg m.sender j
        have := f.channelJitterFactor_nonneg m.sender j
        split_ifs <;> linarith
      dsimp only [arr, Draw.arrivesAtRx]; rw [hct_eq, hsb_eq, hch_eq]
      nlinarith [f.stormCoupling_nonneg m.sender j, f.channelCoupling_nonneg m.sender j]
    have hred2 := hgood_red lv (d.released m.sender j tn) arr hlv_ge_cap hlv_le_L
      hrel_ge_cap hrel_le_L harr_ge_cap harr_le_L
    have hrch_le : rch ≤ t_end + sp.D_f + f.roundTrip m.sender j + pl.D_red_b := by
      change arr + d.rxJitter j arr ≤ t_end + sp.D_f + f.roundTrip m.sender j + pl.D_red_b
      linarith
    have hrch_le_L : rch ≤ pl.tCap b d + L := by linarith [pl.hD_hpj_b]
    have hrch_ge_cap : pl.tCap b d ≤ rch := by
      have hrx_a : 0 ≤ d.rxJitter j arr := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
      change pl.tCap b d ≤ arr + d.rxJitter j arr; linarith
    have hhpj_le := hgood_hpj rch hrch_ge_cap hrch_le_L
    have hobs_le : d.observed f m.sender j tn (retxBNum pl la b c d) ≤ pl.tCap b d + L := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      change rch + backlogM (d.hostPaused j) rch ≤ pl.tCap b d + L; linarith
    have hdel : w.network.deliver m.sender j tn
        (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j)
        = some (d.observed f m.sender j tn (retxBNum pl la b c d)) := by
      rw [hR.deliver]
      have : ((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j
          = retxBNum pl la b c d := hnum.symm
      rw [this]; unfold Draw.delivery; simp only [hnlost, ↓reduceIte]
    obtain ⟨msg_in, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
      inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
    have hneeds : (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))).needs (b % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n (List.mem_of_getElem? hget)
    have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
        (b % (p.fecK : ℕ))).authorize
        (((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender)
        = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)) := by
      unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
    dsimp only at hmsg_cont; dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
    obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
      inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
    have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
      p.fecK cfg.capBlock b n_a q_a msg_in (b % (p.fecK : ℕ)) he_a hq_a
      (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
    rw [hmsg_dest] at hsub
    refine hnot_held fun x hx => ⟨n_a, by linarith, ?_⟩
    rw [← capBlock_ofTold m] at hx; exact hsub hx
  have hc_inj : Set.InjOn cOf E_b := fun n₁ hn₁ n₂ hn₂ heq => by
    obtain ⟨-, ⟨l₁, hfat1⟩, -⟩ := hwin_spec n₁ hn₁
    obtain ⟨-, ⟨l₂, hfat2⟩, -⟩ := hwin_spec n₂ hn₂
    rw [heq] at hfat1
    have hlex : toLex (n₁, l₁) = toLex (n₂, l₂) := by
      rcases lt_trichotomy (toLex (n₁, l₁)) (toLex (n₂, l₂)) with hlt | h | hgt
      · exact absurd hfat1.1 (Set.mem_iInter.1 hfat2.2 ⟨_, hlt⟩)
      · exact h
      · exact absurd hfat2.1 (Set.mem_iInter.1 hfat1.2 ⟨_, hgt⟩)
    exact congrArg (fun z => (ofLex z).1) hlex
  rw [← Finset.card_image_of_injOn hc_inj]
  refine Finset.card_le_card fun c hc => ?_
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hlt, -, hev⟩ := hwin_spec n hn
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hev⟩

end SlackWEbBounds

/-! ## Section 2 — Paced Post-`0` Conservation with Cache-Fresh `U` -/

section PostPacedConservation

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Helper: when `q` is strictly increasing and `b ∈ q`, `q.take (q.idxOf b)` equals
`q.filter (fun s => decide (s < b))`. -/
private theorem take_idxOf_eq_filter_lt :
    ∀ {q : List ℕ} {b : ℕ}, q.Pairwise (· < ·) → b ∈ q →
      q.take (q.idxOf b) = q.filter fun s => decide (s < b)
  | [], _, _, hb => absurd hb List.not_mem_nil
  | x :: xs, b, hpw, hb => by
    obtain ⟨hx_lt, hpw'⟩ := List.pairwise_cons.1 hpw
    by_cases hxb : x = b
    · subst hxb
      simp only [List.idxOf_cons_self, List.take_zero, List.filter_cons, lt_self_iff_false,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (List.filter_eq_nil_iff.2 fun y hy => by
        have := hx_lt y hy; simp [show ¬ y < x by omega]).symm
    · have hlt : x < b := hx_lt b ((List.mem_cons.1 hb).resolve_left (Ne.symm hxb))
      have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left (Ne.symm hxb)
      rw [List.idxOf_cons_ne xs hxb, List.take_succ_cons,
        List.filter_cons, decide_eq_true hlt, ite_eq_left rfl]
      exact congrArg (x :: ·) (take_idxOf_eq_filter_lt hpw' hb')

/-- **Paced post-`0` conservation with cache-fresh `U` (`post_paced_conservation`):**
identical to `arq_busyPeriod_conservation` except `U` only needs to contain blocks `s < b` in
`miss` that are fresh in `cfg.sender`'s cache at `n`, giving exact coefficient
`⌊p.retxCooldown / (3 * p.tick / 4)⌋₊ + 1` on `E_b`. -/
theorem post_paced_conservation (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound)
    (hcb : 0 < cfg.capBlock) (w : World H R) (la : ℕ+) {j : H} (hj : j ≠ cfg.sender)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    {rateHi D_fwd D_rev : ℝ} (hrate : 0 ≤ rateHi)
    (hclk : ∀ t₁ t₂, t₁ ≤ t₂ →
      (w.clock cfg.sender).read t₂ - (w.clock cfg.sender).read t₁ ≤ rateHi * (t₂ - t₁))
    (hcd_cover : rateHi * (D_fwd + D_rev) ≤ p.retxCooldown)
    {b : ℕ} {R_clean E_b U : Finset ℕ} {W_older : Finset (ℕ × ℕ)}
    (hR_sep : ∀ n₁ ∈ R_clean, ∀ n₂ ∈ R_clean, n₁ < n₂ →
      3 * p.tick / 4 ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁))
    (hR_fb : ∀ n ∈ R_clean, ∃ ep miss stats cs br stp n_fb,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp)
      ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
      ∧ b ∈ miss
      ∧ (∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b
          ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
              - e.2.2.1 ≤ p.maxLat)
      ∧ miss = (hostAt cfg p w la n_fb j).missing
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n
          - (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ D_rev
      ∧ (∀ s ∈ miss, s < b →
          (∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = s
            ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                - e.2.2.1 ≤ p.maxLat) → s ∈ U))
    (hEb_cover : ∀ n ∈ R_clean,
      (onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
        ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      ∃ n_b ∈ E_b,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown)
    (hclean : ∀ n ∈ R_clean, ∀ s ∈ U, (n, s) ∉ W_older →
      (∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) →
      ∃ n_arr orig seq first capRead tgtLat fresh info cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
          (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
        ∧ s * cfg.capBlock ∈ br
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n_arr
            ≤ (adaptiveCodedSolution cfg p).eventTime w la n + D_fwd) :
    p.arqBatchCap * R_clean.card
      ≤ U.card + W_older.card
        + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap * E_b.card := by
  classical
  have hwin : 0 ≤ cfg.rateBound := by linarith
  set δ : ℝ := 3 * p.tick / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith [htick]
  set c_cd : ℕ := Nat.floor (p.retxCooldown / δ) + 1
  let isBCool : ℕ → Prop := fun n =>
    onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
      ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender
  let R_bc := R_clean.filter isBCool
  let R_old := R_clean.filter fun n => ¬ isBCool n
  have hcard_split : R_clean.card = R_old.card + R_bc.card := by
    have hdisj : Disjoint R_bc R_old := Finset.disjoint_left.2 fun x h1 h2 =>
      (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hunion : R_bc ∪ R_old = R_clean := by
      ext x; simp only [Finset.mem_union, R_bc, R_old, Finset.mem_filter]; tauto
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this; omega
  have hRbc_le : R_bc.card ≤ c_cd * E_b.card := by
    let readAt : ℕ → ℝ := fun n =>
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    have hcov : R_bc ⊆ E_b.biUnion fun n_b =>
        R_clean.filter fun n => readAt n_b ≤ readAt n ∧ readAt n - readAt n_b ≤ p.retxCooldown := by
      intro n hn
      obtain ⟨hR, hbc⟩ := Finset.mem_filter.1 hn
      obtain ⟨n_b, hnb, h1, h2⟩ := hEb_cover n hR hbc
      exact Finset.mem_biUnion.2 ⟨n_b, hnb, Finset.mem_filter.2 ⟨hR, h1, h2⟩⟩
    have hfiber : ∀ n_b ∈ E_b,
        (R_clean.filter fun n => readAt n_b ≤ readAt n
          ∧ readAt n - readAt n_b ≤ p.retxCooldown).card ≤ c_cd := by
      intro n_b _
      let F := R_clean.filter fun n => readAt n_b ≤ readAt n
        ∧ readAt n - readAt n_b ≤ p.retxCooldown
      have hinj : Set.InjOn readAt F := fun n₁ hn₁ n₂ hn₂ heq => by
        by_contra hne
        wlog hlt : n₁ < n₂ generalizing n₁ n₂
        · exact this n₂ hn₂ n₁ hn₁ heq.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
        linarith [hR_sep n₁ (Finset.mem_filter.1 hn₁).1 n₂ (Finset.mem_filter.1 hn₂).1 hlt]
      rw [← Finset.card_image_of_injOn hinj]
      have hD : p.retxCooldown < (c_cd : ℝ) * δ := by
        have h1 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (p.retxCooldown / δ))
        simpa [c_cd, Nat.cast_add, Nat.cast_one] using h1
      refine card_spaced_timestamps_le (lo := readAt n_b) (D := p.retxCooldown) hδ hD
        (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ hlt => ?_)
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hn; exact ⟨h1, by linarith⟩
      · obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.1 ht₁
        obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.1 ht₂
        have hlt_n : n₁ < n₂ := by
          by_contra hge
          have hm : readAt n₂ ≤ readAt n₁ := (w.clock cfg.sender).strictMono.monotone
            (CodedSolution.eventTime_mono _ w la (not_lt.1 hge))
          linarith
        exact hR_sep n₁ (Finset.mem_filter.1 hn₁).1 n₂ (Finset.mem_filter.1 hn₂).1 hlt_n
    calc R_bc.card
        ≤ (E_b.biUnion fun n_b =>
            R_clean.filter fun n => readAt n_b ≤ readAt n
              ∧ readAt n - readAt n_b ≤ p.retxCooldown).card := Finset.card_le_card hcov
      _ ≤ ∑ n_b ∈ E_b, (R_clean.filter fun n => readAt n_b ≤ readAt n
            ∧ readAt n - readAt n_b ≤ p.retxCooldown).card := Finset.card_biUnion_le
      _ ≤ ∑ _n_b ∈ E_b, c_cd := Finset.sum_le_sum hfiber
      _ = c_cd * E_b.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbatch_ex : ∀ n ∈ R_old, ∃ S : Finset ℕ, S.card = p.arqBatchCap ∧ S ⊆ U ∧
      ∀ s ∈ S,
        (∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp)
          ∧ s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
              ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
                .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
          ∧ s ∈ miss
          ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
              ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) s
              = false)
        ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
    intro n hn
    obtain ⟨hR, hnot_bc⟩ := Finset.mem_filter.1 hn
    obtain ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, hb_miss, hb_cache, -, -, hmiss_U⟩ :=
      hR_fb n hR
    set st := hostAt cfg p w la n cfg.sender
    set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    have hcool_b : onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false :=
      Bool.eq_false_iff.2 fun ht => hnot_bc (Or.inl ht)
    have hroom := always_hasRoom_audioRetx cfg p htick hwin w la j n now hpaced le_rfl hmsg hfr
    have hans_ge : p.arqBatchCap ≤ answersBefore cfg p st j now miss b := by
      by_contra hlt; push Not at hlt
      have hroom' : HasRoom cfg p st.log now .audioRetx j
          (answersBefore cfg p st j now miss b + 1)
          ((answersBefore cfg p st j now miss b + 1) * cfg.capBlock) :=
        ⟨(Nat.add_le_add_left hlt _).trans hroom.1,
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt) _).trans hroom.2⟩
      obtain ⟨msg, hsend⟩ := retransmission_sent (brought := br.sort (· ≤ ·)) (stamp := stp)
        hb_miss hb_cache hcool_b hpaced hlt hroom'
      apply hnot_bc; right; refine ⟨msg, ?_⟩
      rw [sendsAt_adaptive cfg p w la hat]; exact List.mem_map.2 ⟨_, hsend, rfl⟩
    -- Use `retx_batch_ge_min_offCooldown` and show `p.arqBatchCap ≤ offElig.card` via `hans_ge`!
    obtain ⟨S, hS_ge, hS_le, hS_spec⟩ :=
      retx_batch_ge_min_offCooldown cfg p htick hpace_win w la hmsg hfr hcap_big (b := b) hat hpaced
    let elig : Finset ℕ := miss.toFinset.filter fun s => s < b ∧
      ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
    let offElig : Finset ℕ := elig.filter fun s =>
      onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
    -- Show `answersBefore ≤ offElig.card`: each item added in `retransmissionStep` is off cooldown!
    have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
    obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
    have hle_now : ∀ x ∈ st.lastRetx j, x.2 + 3 * p.tick / 4 ≤ now := fun x hx => by
      rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy_eq⟩ | hold
      · have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced y hy); linarith
      · have hp' : 3 * p.tick / 4 ≤ cfg.rateBound := hpace_win
        dsimp only [now]; linarith
    have hle_now' : ∀ x ∈ st.lastRetx j, x.2 ≤ now := fun x hx => by linarith [hle_now x hx]
    have hcool_st := card_onCooldown_le_of_paced htick hinv hle_now'
    have hzero_now : ((st.lastRetx j).filter fun e => decide (e.2 = now)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hdec; have := hle_now x hx; have : x.2 = now := of_decide_eq_true hdec; linarith
    set q := retransmissionQueue st j miss
    have hq_pw : q.Pairwise (· < ·) := pairwise_lt_retransmissionQueue st j miss
    have hb_q : b ∈ q := by change b ∈ sortNat miss.dedup; rwa [mem_sortNat, List.mem_dedup]
    set pref := q.filter fun s => decide (s < b)
    have htake_eq : q.take (q.idxOf b) = pref := take_idxOf_eq_filter_lt hq_pw hb_q
    have hpref_nd : pref.Nodup := List.filter_sublist.nodup (nodup_sortNat (List.nodup_dedup miss))
    have hprop := foldl_retransmissionStep_audio_props cfg p st j now hcap_big hcool_st pref
      ([], st.lastRetx j) hpref_nd (Nat.zero_le _) hinv.nodup_keys hinv.mono_time hle_now'
      (fun _ h => Or.inl h) (by rw [hzero_now]; exact Nat.zero_le _)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => h)
    have hans_eq : answersBefore cfg p st j now miss b
        = (pref.foldl (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1.length := by
      unfold answersBefore; rw [← htake_eq]
    have hS_eq_B : S.card = p.arqBatchCap := by
      have hS_ge' : min p.arqBatchCap offElig.card ≤ S.card := hS_ge
      suffices hoff_ge : p.arqBatchCap ≤ offElig.card by omega
      -- Every element in `pref.foldl ...` maps to a distinct element of `offElig`!
      set out := pref.foldl (retransmissionStep cfg p st j now) ([], st.lastRetx j)
      have hnd_out : (out.1.map retxSeqOf).Nodup
          ∧ (∀ s ∈ out.1.map retxSeqOf, s ∈ pref
              ∧ ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) := by
        have haux : ∀ (l : List ℕ), l.Nodup →
            ∀ (a0 : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
              (a0.1.map retxSeqOf).Nodup →
              (∀ x ∈ a0.1, retxSeqOf x ∉ l
                ∧ ∃ e ∈ st.cache, e.1 = retxSeqOf x ∧ now - e.2.2.1 ≤ p.maxLat) →
              let res := l.foldl (retransmissionStep cfg p st j now) a0
              (res.1.map retxSeqOf).Nodup
                ∧ (∀ s ∈ res.1.map retxSeqOf, (s ∈ a0.1.map retxSeqOf ∨ s ∈ l)
                    ∧ ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) := by
          intro l; induction l with
          | nil =>
            intro _ a0 hnd0 hall0
            refine ⟨hnd0, fun s hs => ?_⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
            exact ⟨Or.inl hs, (hall0 x hx).2⟩
          | cons u l ihl =>
            intro hndl a0 hnd0 hall0
            obtain ⟨hul, hndl'⟩ := List.nodup_cons.1 hndl
            rw [List.foldl_cons]
            set a1 := retransmissionStep cfg p st j now a0 u
            have hstep : (a1.1.map retxSeqOf).Nodup
                ∧ (∀ x ∈ a1.1, retxSeqOf x ∉ l
                    ∧ ∃ e ∈ st.cache, e.1 = retxSeqOf x ∧ now - e.2.2.1 ≤ p.maxLat)
                ∧ (∀ s ∈ a1.1.map retxSeqOf, s ∈ a0.1.map retxSeqOf ∨ s = u) := by
              dsimp only [a1, retransmissionStep]; split_ifs
              · cases hfd : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
                | none =>
                  exact ⟨hnd0, fun x hx => ⟨fun hm => (hall0 x hx).1 (List.mem_cons_of_mem u hm),
                    (hall0 x hx).2⟩, fun _ h => Or.inl h⟩
                | some e =>
                  have hdec := List.find?_some hfd
                  obtain ⟨he1, hlat⟩ := of_decide_eq_true hdec
                  have hme := List.mem_of_find?_eq_some hfd
                  have hnot : u ∉ a0.1.map retxSeqOf := fun hm => by
                    obtain ⟨x, hx, hxu⟩ := List.mem_map.1 hm
                    exact (hall0 x hx).1 (hxu ▸ List.mem_cons_self)
                  refine ⟨?_, ?_, ?_⟩
                  · rw [List.map_append, List.map_singleton, retxSeqOf, he1]
                    exact List.nodup_append.2 ⟨hnd0, List.nodup_singleton _, fun v hv w hw heq => by
                      rw [List.mem_singleton.1 hw] at heq; dsimp only [retxSeqOf] at heq
                      exact hnot (heq ▸ hv)⟩
                  · intro x hx
                    rcases List.mem_append.1 hx with h1 | h1
                    · exact ⟨fun hm => (hall0 x h1).1 (List.mem_cons_of_mem u hm), (hall0 x h1).2⟩
                    · rw [List.mem_singleton.1 h1]
                      exact ⟨by simpa [retxSeqOf, he1] using hul, ⟨e, hme, rfl, hlat⟩⟩
                  · intro s hs
                    rw [List.map_append, List.map_singleton, retxSeqOf, he1] at hs
                    rcases List.mem_append.1 hs with h1 | h1
                    · exact Or.inl h1
                    · exact Or.inr (List.mem_singleton.1 h1)
              · exact ⟨hnd0, fun x hx => ⟨fun hm => (hall0 x hx).1 (List.mem_cons_of_mem u hm),
                  (hall0 x hx).2⟩, fun _ h => Or.inl h⟩
            obtain ⟨r1, r2⟩ := ihl hndl' a1 hstep.1 hstep.2.1
            refine ⟨r1, fun s hs => ⟨?_, (r2 s hs).2⟩⟩
            rcases (r2 s hs).1 with h1 | h1
            · rcases hstep.2.2 s h1 with h2 | rfl
              · exact Or.inl h2
              · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem u h1)
        obtain ⟨r1, r2⟩ := haux pref hpref_nd ([], st.lastRetx j) List.nodup_nil
          (fun _ h => absurd h List.not_mem_nil)
        exact ⟨r1, fun s hs => ⟨(r2 s hs).1.resolve_left List.not_mem_nil, (r2 s hs).2⟩⟩
      have hsub_off : (out.1.map retxSeqOf).toFinset ⊆ offElig := by
        intro s hs
        have hsm := List.mem_toFinset.1 hs
        obtain ⟨hsp, hsc⟩ := hnd_out.2 s hsm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hsm
        have hfilt := List.mem_filter.1 hsp
        have hmiss_s : retxSeqOf x ∈ miss := by
          have := hfilt.1; rwa [show q = sortNat miss.dedup from rfl, mem_sortNat,
            List.mem_dedup] at this
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨List.mem_toFinset.2 hmiss_s, of_decide_eq_true hfilt.2, hsc⟩, (hprop x hx).1⟩
      have hlen_le_off : out.1.length ≤ offElig.card := by
        rw [← List.length_map retxSeqOf, ← List.toFinset_card_of_nodup hnd_out.1]
        exact Finset.card_le_card hsub_off
      omega
    refine ⟨S, hS_eq_B, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨hlt, hsm, hsc, -, -, -⟩ := hS_spec s hs
      exact hmiss_U s hsm hlt hsc
    · obtain ⟨-, hsm, -, haud, hcool, msg, hsend⟩ := hS_spec s hs
      exact ⟨⟨ep, miss, stats, cs, br, stp, hat, haud, hsm, hcool⟩, msg, hsend⟩
  let S : ℕ → Finset ℕ := fun n => if h : n ∈ R_old then (hbatch_ex n h).choose else ∅
  have hS_card : ∀ n ∈ R_old, (S n).card = p.arqBatchCap := fun n hn => by
    simp only [S, dite_eq_left hn]; exact (hbatch_ex n hn).choose_spec.1
  have hS_sub : ∀ n ∈ R_old, S n ⊆ U := fun n hn => by
    simp only [S, dite_eq_left hn]; exact (hbatch_ex n hn).choose_spec.2.1
  have hS_spec : ∀ n ∈ R_old, ∀ s ∈ S n,
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
        ∧ s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
              .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
        ∧ s ∈ miss
        ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
            ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) s = false)
      ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := fun n hn s hs => by
    have hs' : s ∈ (hbatch_ex n hn).choose := by simpa [S, dite_eq_left hn] using hs
    exact (hbatch_ex n hn).choose_spec.2.2 s hs'
  have hc_dup : ∀ s ∈ U, (R_old.filter fun n => s ∈ S n ∧ (n, s) ∉ W_older).card ≤ 1 := by
    intro s hsU
    refine retx_clean_card_le_one cfg p htick hpace_win hcb w la hj hmsg hfr hcap_big hrate hclk
      hcd_cover (R_clean := R_old) (S := S) (W := W_older) (s := s) (fun n hn => ?_)
      (fun n hn hsS hnotW => ?_)
    · obtain ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, -, -, hmiss, hrev, -⟩ :=
        hR_fb n (Finset.mem_filter.1 hn).1
      refine ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hpaced, fun hsS => ?_, hmiss, hrev⟩
      obtain ⟨⟨ep', miss', stats', cs', br', stp', hat', haud', hsm', hcool'⟩, -⟩ :=
        hS_spec n hn s hsS
      have hobs_eq := congrArg (fun v => v.observation)
        (List.cons.inj (List.append_cancel_left (hat.symm.trans hat'))).1
      obtain ⟨-, hmsg_eq, hbr_eq, hstp_eq⟩ := Observation.received.inj hobs_eq
      obtain ⟨rfl, rfl, rfl⟩ := Msg.feedback.inj (Prod.mk.inj hmsg_eq).1
      obtain rfl := (Prod.mk.inj hmsg_eq).2
      subst hbr_eq; subst hstp_eq
      exact ⟨haud', hsm', hcool'⟩
    · exact hclean n (Finset.mem_filter.1 hn).1 s hsU hnotW (hS_spec n hn s hsS).2
  have hburst := arq_burst_conservation (R_good := R_old) (U := U) (W := W_older) (S := S)
    (B := p.arqBatchCap) (c_dup := 1) hS_card hS_sub hc_dup
  rw [one_mul] at hburst
  have hmul_bc : p.arqBatchCap * R_bc.card ≤ c_cd * p.arqBatchCap * E_b.card := by
    calc p.arqBatchCap * R_bc.card ≤ p.arqBatchCap * (c_cd * E_b.card) :=
          Nat.mul_le_mul_left _ hRbc_le
      _ = c_cd * p.arqBatchCap * E_b.card := by ring
  have hmul_tot : p.arqBatchCap * R_clean.card
      = p.arqBatchCap * R_old.card + p.arqBatchCap * R_bc.card := by
    rw [hcard_split, Nat.mul_add]
  omega

end PostPacedConservation

/-! ## Section 3 — Master Post-`0` Slack Conservation (`wifi_post_conservation_slack`) -/

section WifiPostMaster

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Helper: adjacent clean feedback separation under `hp0 = 0` on `[u_k - t34, u_k + D_rev]`
and `¬ EvRevDiff (k - 1)` (works identically for `IsCleanTickPreSlack` and `IsCleanTickPostSlack`).
-/
private theorem slack_adj_fb_sep {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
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
  have huk_lt_obs : uk < d.observed f j m.sender uk qk := by
    have htx : 0 ≤ d.txJitter j uk := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hown : 0 ≤ d.jitter j m.sender uk := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hsp := mul_pos (hd.split_mem j m.sender).1 (f.roundTrip_pos j m.sender)
    linarith
  by_cases hp_small : d.observed f j m.sender up qp ≤ uk - t34 m p
  · linarith
  · push Not at hp_small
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
    have harr_p : d.arrivesAtRx f j m.sender up qp
        = up + d.txJitter j up + d.split j m.sender * f.roundTrip j m.sender
          + d.jitter j m.sender up + d.pktJitter j m.sender qp := by
      dsimp only [Draw.arrivesAtRx]; rw [hsb, hch, hrel, hlv]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
    set arr_p := d.arrivesAtRx f j m.sender up qp
    set rch_p := d.reaches f j m.sender up qp
    have htx_p : 0 ≤ d.txJitter j up := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hown_p : 0 ≤ d.jitter j m.sender up := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hrx_p : 0 ≤ d.rxJitter m.sender arr_p := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    have hpkt_p := hd.pktJitter_nonneg j m.sender qp
    have hsp_p := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have hhp_p := backlog_nonneg (d.hostPaused m.sender) rch_p
    have harr_p_ge : up ≤ arr_p := by dsimp only [arr_p]; linarith [harr_p]
    have harr_p_le : arr_p ≤ up + pl.D_rev := by
      have h1 : arr_p ≤ rch_p := by dsimp only [rch_p, Draw.reaches]; linarith
      have h2 : rch_p ≤ d.observed f j m.sender up qp := by unfold Draw.observed; linarith
      linarith
    have hrch_p_le : rch_p ≤ uk + pl.D_rev := by
      have h2 : rch_p ≤ d.observed f j m.sender up qp := by unfold Draw.observed; linarith
      linarith
    have hhp0_rch : backlogM (d.hostPaused m.sender) rch_p = 0 := by
      by_cases hge : uk - t34 m p ≤ rch_p
      · exact hhp0 rch_p hge hrch_p_le
      · push Not at hge
        have hobs_p_eq : d.observed f j m.sender up qp
            = rch_p + backlogM (d.hostPaused m.sender) rch_p := by
          unfold Draw.observed
          rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender)
            (hsh.hostPaused_right m.sender)]
        have hpos : 0 < backlogM (d.hostPaused m.sender) rch_p := by linarith
        have ht34_pos : 0 < t34 m p :=
          mul_pos (Real.exp_pos m.clockTolerance) (by linarith [htick])
        obtain ⟨t, ht1, ht2, hpt⟩ := exists_backlogM_pos_in_Icc_of_add_gt
          (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
          (hd.hostPaused_tame m.sender) (L_cut := uk - t34 m p) (R_cut := uk + pl.D_rev)
          hpos (by linarith [pl.hD_rev]) hrch_p_le (by linarith [pl.hD_rev])
        linarith [hhp0 t ht1 ht2]
    have hobs_p_eq : d.observed f j m.sender up qp = arr_p + d.rxJitter m.sender arr_p := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      change rch_p + backlogM (d.hostPaused m.sender) rch_p = arr_p + d.rxJitter m.sender arr_p
      rw [hhp0_rch, add_zero]; rfl
    have hnd : ¬ (pl.tickLo - t34 m p ≤ (d.txJitter j up - d.txJitter j uk)
        + (d.jitter j m.sender up - d.jitter j m.sender uk)
        + d.rxJitter m.sender arr_p + d.pktJitter j m.sender qp) := fun h => by
      have hk1 : (k - 1) + 1 = k := by ring
      exact nrdiff ⟨hfb_p, arr_p, harr_p_ge, harr_p_le, by rw [hk1]; exact h⟩
    linarith [harr_p]

/-- Helper: traces a non-partner feedback step `n_b < m_k` in `(read(m_k) - 3*tick/4, read(m_k)]`
back to its receiver grid offset `k' < k` failing clean reverse delivery (works for both
`IsCleanTickPreSlack` and `IsCleanTickPostSlack`). -/
private theorem slack_bad_tick_spec [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {k : ℤ} {n_fb m_k n_b l_z : ℕ}
    {ep_k ep : ℕ} {miss_k miss : List ℕ} {st_k stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hhp0 : ∀ t, pl.gridTime b k d - t34 m p ≤ t → t ≤ pl.gridTime b k d + pl.D_rev →
      backlogM (d.hostPaused m.sender) t = 0)
    (nrdiff : ¬ EvRevDiff pl la b (k - 1) d)
    (hrev_k : RevEpFree f j d (pl.gridTime b k d))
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
      have hsep_a := slack_adj_fb_sep su.htick hd hsh hhp0 nrdiff hfb_sent' hrev_k hrev_p hobs_p_le
        (hnlost_k'.2 ▸ hnb_hi)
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

/-- Helper: given a single post-`b` trigger `s_t > b` delivered strictly before `u_{k_start}`,
every clean post-`0` tick `k ∈ [k_start, K_L)` emits a `.feedback` packet at `n_fb` (`u_k`)
with `b ∈ miss` that arrives at step `m_k` within `[u_k, u_k + pl.D_rev]` and `RevEpFree u_k`. -/
private theorem post_clean_emits_feedback [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl)
    (cp : WifiConsParams pl) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+}
    {b s_t : ℕ} {k_start : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hst_gt : b < s_t)
    (hcan_tr : CanSend (ToldConfig.ofTold m) p w la j s_t)
    (hnlost_tr : ¬ d.lost f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d))
    (harr_tr : d.observed f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d)
      < pl.gridTime b (k_start : ℤ) d)
    {k : ℤ} (hk_lo : (k_start : ℤ) ≤ k) (hk_hi : k < (pl.K_L : ℤ))
    (hclean : IsCleanTickPostSlack sp cp la b k d) :
    let cfg := ToldConfig.ofTold m
    RevEpFree f j d (pl.gridTime b k d)
      ∧ ∃ n_fb l_fb m_k ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
          ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l_fb]?
              = some (m.sender, Msg.feedback ep miss stats, .raw ∅)
          ∧ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
              = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d
          ∧ fbNum pl la b k d = numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb
          ∧ w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
              (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
              = some ((adaptiveCodedSolution cfg p).eventTime w la m_k)
          ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_k m.sender
              (.received j (.feedback ep miss stats, cs) br stp)
          ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k
              = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
          ∧ pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la m_k
          ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k ≤ pl.gridTime b k d + pl.D_rev
          ∧ miss = (hostAt cfg p w la n_fb j).missing
          ∧ b ∈ miss := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  set uk := pl.gridTime b k d
  have hks_le_uk : pl.gridTime b (k_start : ℤ) d ≤ uk := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := (k_start : ℤ)) (k₂ := k) hk_lo).1
    have hnn : 0 ≤ ((k - (k_start : ℤ) : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - (k_start : ℤ)))
        (mul_pos (Real.exp_pos _) su.htick).le
    linarith
  have harr_lt_uk : d.observed f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d)
      < uk := lt_of_lt_of_le harr_tr hks_le_uk
  have ht34_nn : 0 ≤ t34 m p :=
    mul_nonneg (Real.exp_pos m.clockTolerance).le (by linarith [su.htick])
  have hrev_free : RevEpFree f j d uk := by
    have h1 : backlogM (d.hostPaused j) uk = 0 :=
      hclean.2.2.2.2.2.2.2.2.1 uk
        (by linarith [pl.hΔ_pos, le_max_left pl.Δ (t34 m p + cp.B_st)])
        (by linarith [pl.hD_rev, pl.hD_fwd])
    have hx3 : backlogM (X_rev3 f j d) uk = 0 :=
      hclean.2.2.2.2.2.2.1 uk (by linarith [cp.B_st_nonneg])
        (by linarith [pl.hD_rev, (f.roundTrip_pos m.sender m.sender).le])
    have hsum3 := sum_rev3_backlogM_le hsh su.hj uk (htame3.bddAbove (X_rev3_mono hsh) uk)
    have hnn2 := backlogM_nonneg (hsh.linkPaused_right j m.sender) uk
    have hnn3 := backlogM_nonneg (hsh.mediumStorm_right j) uk
    have hnn5 := backlogM_nonneg hsh.channelStorm_right
      (uk + d.split j m.sender * f.roundTrip j m.sender)
    have h4 : backlogM (d.outage j m.sender) uk = 0 := hclean.2.2.2.2.2.2.2.1
    exact ⟨h1, by linarith, by linarith, h4, by linarith⟩
  have hnlost_fb : fbSent pl la b k d →
      ¬ d.lost f j m.sender uk (fbNum pl la b k d) := fun hfb => by
    have hndrop : d.dropped j m.sender (fbNum pl la b k d) = false :=
      Bool.eq_false_iff.2 fun hd => hclean.2.2.2.2.2.2.2.2.2.1 ⟨hfb, hd⟩
    have hlv : d.leaves j uk = uk := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hrev_free.1,
        add_zero]
    have hrel : d.released j m.sender uk = uk := by
      unfold Draw.released
      rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender), hrev_free.2.1, add_zero]
    have hsb : GenerativeWorld.backlog (d.mediumStorm j) (d.leaves j uk) = 0 := by
      rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j),
        hrev_free.2.2.1]
    have hch : GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk) = 0 := by
      unfold Draw.channelTime
      rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
        hrev_free.2.2.2.2]
    have hout : GenerativeWorld.backlog (d.outage j m.sender) (d.released j m.sender uk) = 0 := by
      rw [hrel, backlog_eq_backlogM (hsh.outage_monotone j m.sender)
        (hsh.outage_right j m.sender), hrev_free.2.2.2.1]
    unfold Draw.lost; rw [hout, hsb, hch]
    simp only [hndrop, lt_self_iff_false, false_and, or_false, Bool.false_eq_true,
      not_false_eq_true]
  -- Trigger arrival produces timer step `n_fb` at `u_k` with `b ∈ missing`, hence `.feedback` sent!
  obtain ⟨n_s, l_s, first, cr, tgt, info, -, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem hcan_tr
  have hdel_s : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d)) := by
    rw [ht_s, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j s_t d := hnum_s.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_tr, ↓reduceIte]
  obtain ⟨msg_s, hmsg_in, hmsg_arr, -, hmsg_dest, -⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_s hdel_s
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  obtain ⟨br_a, stp_a, hat_a, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest] at hat_a
  have hread_lt : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_a)
      < ((pl.z0 b d + k : ℤ) : ℝ) * p.tick := by
    have hlt_t : (adaptiveCodedSolution cfg p).eventTime w la n_a
        < d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) := by
      have : uk = d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) := Draw.timeOfM_eq hd j _
      linarith
    have h1 := (w.clock j).strictMono hlt_t
    conv_rhs at h1 => rw [hR.clock, hd.reading_timeOf]
    exact h1
  obtain ⟨n_fb, hat_fb, hread_fb⟩ :=
    timer_on_grid cfg p su.htick w la (hsurj j) hR.passes hat_a (z := pl.z0 b d + k) hread_lt
  have ht_fb : (adaptiveCodedSolution cfg p).eventTime w la n_fb = uk := by
    refine (w.clock j).strictMono.injective ?_
    rw [hread_fb, hR.clock]; dsimp only [uk]; unfold WifiArqPlan.gridTime
    rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
  have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_hi
  have hfb_le_dead : (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ pl.tCap b d + L := by
    rw [ht_fb]; linarith [pl.hD_rev, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
  have hb_miss : b ∈ (hostAt cfg p w la n_fb j).missing :=
    trigger_arrived_imp_mem_missing pl su.hj su.hj_rem hR hnot_held hst_gt hfb_le_dead
      hcan_tr hnlost_tr (ht_fb ▸ harr_lt_uk)
  have hroom_fb := always_hasRoom_timerFeedback hsurj su.htick su.hj su.hfb_room hat_fb
  obtain ⟨ep, stats, hmem_fb⟩ := timer_feedback_sent su.hj hb_miss hroom_fb
  obtain ⟨l_fb, hl_fb⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat_fb hmem_fb)
  dsimp only [codedSendOf] at hl_fb
  obtain ⟨hfat_fb, hnum_fb⟩ := gridFbRule_firstAt hR su.htick su.hj
    ((pl.measurable_z0 b).add_const k) (fun c' d' => by simp [pl.z0_maskDraw]) hl_fb hread_fb
  have hfb_sent : fbSent pl la b k d := ⟨toLex (n_fb, l_fb), hfat_fb⟩
  have hdel_fb : w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
      (((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender)
      = some (d.observed f j m.sender uk (fbNum pl la b k d)) := by
    rw [ht_fb, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender
        = fbNum pl la b k d := hnum_fb.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_fb hfb_sent, ↓reduceIte]
  obtain ⟨msg_fb, hmsg_fb_in, hmsg_fb_arr, hmsg_fb_orig, hmsg_fb_dest, hmsg_fb_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hl_fb hdel_fb
  obtain ⟨m_k, q_z, -, he_z, hq_z, ht_z⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_fb_in
  obtain ⟨br_z, stp_z, hat_z, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_z hq_z
  have hauth_fb : (CodedSend.raw ∅).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_fb + 1)).held j) = .raw ∅ := by
    unfold CodedSend.authorize; simp
  rw [hmsg_fb_orig, hmsg_fb_dest, hmsg_fb_cont] at hat_z
  dsimp only at hat_z; rw [hauth_fb] at hat_z
  have hmk_time : (adaptiveCodedSolution cfg p).eventTime w la m_k
      = d.observed f j m.sender uk (fbNum pl la b k d) := ht_z.trans hmsg_fb_arr
  -- Bound `uk ≤ obs_k ≤ uk + pl.D_rev` from `hrev_free`, `hhp0`, and `¬ EvRevPos`.
  have hlo_k : uk ≤ d.observed f j m.sender uk (fbNum pl la b k d) := by
    have := observed_ge_split hd j m.sender uk (fbNum pl la b k d)
    have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    linarith
  have hhi_k : d.observed f j m.sender uk (fbNum pl la b k d) ≤ uk + pl.D_rev := by
    have hlv : d.leaves j uk = uk := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hrev_free.1,
        add_zero]
    have hrel : d.released j m.sender uk = uk := by
      unfold Draw.released
      rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender), hrev_free.2.1, add_zero]
    have hsb : GenerativeWorld.backlog (d.mediumStorm j) (d.leaves j uk) = 0 := by
      rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j),
        hrev_free.2.2.1]
    have hch : GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk) = 0 := by
      unfold Draw.channelTime
      rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
        hrev_free.2.2.2.2]
    set arr := d.arrivesAtRx f j m.sender uk (fbNum pl la b k d)
    have harr_eq : arr = uk + d.txJitter j uk + d.split j m.sender * f.roundTrip j m.sender
        + d.jitter j m.sender uk + d.pktJitter j m.sender (fbNum pl la b k d) := by
      dsimp only [arr, Draw.arrivesAtRx]; rw [hsb, hch, hrel, hlv]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
    have hsp_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip m.sender j := by
      have h1 := mul_le_mul_of_nonneg_right (hd.split_mem j m.sender).2.le
        (f.roundTrip_pos j m.sender).le
      linarith [f.roundTrip_symm j m.sender]
    have htx0 : 0 ≤ d.txJitter j uk := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hown0 : 0 ≤ d.jitter j m.sender uk := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hpkt0 := hd.pktJitter_nonneg j m.sender (fbNum pl la b k d)
    have hsp0 := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have harr_ge : uk ≤ arr := by rw [harr_eq]; linarith
    have hnrpos := hclean.2.2.2.2.2.2.2.2.2.2.1
    have harr_le : arr ≤ uk + pl.D_rev := by
      by_contra hgt; push Not at hgt
      have hrx0 : 0 ≤ d.rxJitter m.sender uk := by
        unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
      have hB_le : cp.B_rev_pos + f.roundTrip m.sender j ≤ pl.D_rev := by
        linarith [cp.hD_rev_eq, f.roundTrip_symm j m.sender]
      exact hnrpos ⟨hfb_sent, uk, le_rfl, by linarith [pl.hD_rev], by linarith⟩
    have hrch_le : d.reaches f j m.sender uk (fbNum pl la b k d) ≤ uk + pl.D_rev := by
      by_contra hgt; push Not at hgt
      have hB_le : cp.B_rev_pos + f.roundTrip m.sender j ≤ pl.D_rev := by
        linarith [cp.hD_rev_eq, f.roundTrip_symm j m.sender]
      have hrch_eq : d.reaches f j m.sender uk (fbNum pl la b k d)
          = arr + d.rxJitter m.sender arr := rfl
      exact hnrpos ⟨hfb_sent, arr, harr_ge, harr_le, by linarith⟩
    have hrch_ge : uk ≤ d.reaches f j m.sender uk (fbNum pl la b k d) := by
      have hrx_a : 0 ≤ d.rxJitter m.sender arr := by
        unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
      change uk ≤ arr + d.rxJitter m.sender arr; linarith
    have hhp0_r : backlogM (d.hostPaused m.sender)
        (d.reaches f j m.sender uk (fbNum pl la b k d)) = 0 :=
      hclean.1 _ (by linarith) hrch_le
    unfold Draw.observed
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
      hhp0_r, add_zero]
    exact hrch_le
  exact ⟨hrev_free, n_fb, l_fb, m_k, ep, (hostAt cfg p w la n_fb j).missing, stats, .raw ∅,
    br_z, stp_z, hat_fb, hl_fb, hread_fb, ht_fb, hnum_fb, hmk_time ▸ hdel_fb, hat_z, hmk_time,
    hmk_time ▸ hlo_k, hmk_time ▸ hhi_k, rfl, hb_miss⟩

/-- Helper: given an `.audioRetx` send of block `s` at step `n` whose delivery is not lost and
arrives within `pl.D_fwd`, produces the arrival step `n_arr` bringing `s * cfg.capBlock`. -/
private theorem slack_hclean_arr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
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

open Classical in
/-- **Master post-`0` slack Wi-Fi ARQ conservation (`wifi_post_conservation_slack`):**
given ANY single post-`b` trigger `s_t > b` delivered strictly before `u_{k_start}`
(`0 ≤ k_start ≤ pl.K_L`), under `GoodRedBSlack`, `GoodHpjB`, `GoodRevStorm`, `GoodRevPkt`, and
`NoAncientRev` (at `k_busy = 0`), bounds `p.arqBatchCap * (pl.K_L - k_start)` directly by
`(QAlive z_0).card`, `W_jit_post` (over `Ico 0 (qPostCount pl)`),
`(⌊retxCooldown / (3 * tick / 4)⌋₊ + 1) * B * Eb_jit_card`,
`B * |T_post \ T_clean_post|`, and `B * |(Ico (-3) K_L).filter EvRevPos|` — with **zero**
`Q_th` offset, **zero** `+ 3 * B` boundary slack, **zero** per-tick `sTrig` checks, and
**zero** `W_cd` on delay episodes (`lpF`, `ms0`, `cs`, `hp0`, `lpR`, `msj`, `hpj`, `outR`). -/
theorem wifi_post_conservation_slack [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl)
    (cp : WifiConsParams pl) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+}
    {b s_t k_start K_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hkept_b : w.source.brings b ≠ [])
    (horig_b : CaptureOrigin m w p.devWin pl.e_orig b)
    (hgood_red : GoodRedBSlack cp b d) (hgood_hpj : GoodHpjB pl b d)
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(K_prev : ℤ)) d) (pl.tCap b d + L) d)
    (hpkt : GoodRevPkt cp la b (-(K_prev : ℤ)) (pl.K_L : ℤ) d)
    (hno_anc : NoAncientRev pl la b 0 K_prev d)
    (hk_start_le : k_start ≤ pl.K_L)
    (hst_gt : b < s_t)
    (hcan_tr : CanSend (ToldConfig.ofTold m) p w la j s_t)
    (hnlost_tr : ¬ d.lost f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d))
    (harr_tr : d.observed f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d)
      < pl.gridTime b (k_start : ℤ) d) :
    let T_post := Finset.Ico (k_start : ℤ) (pl.K_L : ℤ)
    let W_jit_post := ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card
    let Eb_jit_card := ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
    p.arqBatchCap * (pl.K_L - k_start)
      ≤ (QAlive pl w la b d (pl.z0 b d)).card
        + W_jit_post
        + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap * Eb_jit_card
        + p.arqBatchCap * (T_post.filter fun k => ¬ IsCleanTickPostSlack sp cp la b k d).card
        + p.arqBatchCap * ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
            EvRevPos cp la b k d).card := by
  intro T_post W_jit_post Eb_jit_card
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  let T_clean := T_post.filter fun k => IsCleanTickPostSlack sp cp la b k d
  -- 1. Extract feedback send/arrival data `(nfbOf k, lfbOf k, mOf k)` for every `k ∈ T_clean`.
  have hfb_ex : ∀ k ∈ T_clean,
      RevEpFree f j d (pl.gridTime b k d)
        ∧ ∃ n_fb l_fb m_k ep miss stats cs br stp,
            HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
            ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l_fb]?
                = some (m.sender, Msg.feedback ep miss stats, .raw ∅)
            ∧ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
                = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick
            ∧ (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d
            ∧ fbNum pl la b k d = numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb
            ∧ w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
                (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
                = some ((adaptiveCodedSolution cfg p).eventTime w la m_k)
            ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_k m.sender
                (.received j (.feedback ep miss stats, cs) br stp)
            ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k
                = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
            ∧ pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la m_k
            ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k ≤ pl.gridTime b k d + pl.D_rev
            ∧ miss = (hostAt cfg p w la n_fb j).missing
            ∧ b ∈ miss := fun k hk => by
    have hk_post := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1
    exact post_clean_emits_feedback sp cp su hR htame3 hnot_held hst_gt hcan_tr hnlost_tr
      harr_tr hk_post.1 hk_post.2 (Finset.mem_filter.1 hk).2
  let nfbOf : ℤ → ℕ := fun k => if h : k ∈ T_clean then (hfb_ex k h).2.choose else 0
  let lfbOf : ℤ → ℕ := fun k => if h : k ∈ T_clean then (hfb_ex k h).2.choose_spec.choose else 0
  let mOf : ℤ → ℕ := fun k =>
    if h : k ∈ T_clean then (hfb_ex k h).2.choose_spec.choose_spec.choose else 0
  have hmOf_spec : ∀ k (hk : k ∈ T_clean),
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
            ∧ b ∈ miss := fun k hk => by
    dsimp only [nfbOf, lfbOf, mOf]
    rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]
    exact ⟨(hfb_ex k hk).1, (hfb_ex k hk).2.choose_spec.choose_spec.choose_spec⟩
  -- 2. Strict `> 3 * p.tick / 4` sender-clock separation across `T_clean`.
  have hsep_k : ∀ k₁ ∈ T_clean, ∀ k₂ ∈ T_clean, k₁ < k₂ →
      3 * p.tick / 4 < (w.clock m.sender).read
          ((adaptiveCodedSolution cfg p).eventTime w la (mOf k₂))
        - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k₁)) := by
    intro k₁ hk₁ k₂ hk₂ hlt
    obtain ⟨hrev1, _, _, _, _, _, _, -, hget1, hread1, -, -, -, -, hobs1, hlo1, hhi1, -⟩ :=
      hmOf_spec k₁ hk₁
    obtain ⟨hrev2, _, _, _, _, _, _, -, -, -, -, -, -, -, hobs2, hlo2, hhi2, -⟩ := hmOf_spec k₂ hk₂
    have hcl2 := (Finset.mem_filter.1 hk₂).2
    have hdt_gt : t34 m p < (adaptiveCodedSolution cfg p).eventTime w la (mOf k₂)
        - (adaptiveCodedSolution cfg p).eventTime w la (mOf k₁) := by
      by_cases hadj : k₁ = k₂ - 1
      · subst hadj
        have hfb1 : fbSent pl la b (k₂ - 1) d :=
          ⟨toLex (nfbOf (k₂ - 1), lfbOf (k₂ - 1)), (gridFbRule_firstAt hR su.htick su.hj
            ((pl.measurable_z0 b).add_const (k₂ - 1)) (fun c' d' => by simp [pl.z0_maskDraw])
            hget1 hread1).1⟩
        have h1 := slack_adj_fb_sep su.htick hd hsh hcl2.1 hcl2.2.2.2.2.2.2.2.2.2.2.2 hfb1
          hrev2 hrev1 (hobs1 ▸ hhi1) (by
            have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k₂ - 1) (k₂ := k₂)
              (by omega)).1
            have hnn : 0 ≤ ((k₂ - (k₂ - 1) : ℤ) : ℝ) * pl.tickLo :=
              mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k₂ - (k₂ - 1)))
                (mul_pos (Real.exp_pos _) su.htick).le
            linarith)
        rw [← hobs1, ← hobs2] at h1; exact h1
      · have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k₁) (k₂ := k₂) hlt.le).1
        have h2 : (2 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ k₂ - k₁)
        have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
        have hrev := pl.hrev_lt_tick
        have h34 := pl.h34_lt_tick
        unfold WifiArqPlan.tickLo at hstep htk; unfold t34
        nlinarith
    have hle_t : (adaptiveCodedSolution cfg p).eventTime w la (mOf k₁)
        ≤ (adaptiveCodedSolution cfg p).eventTime w la (mOf k₂) := by
      have ht34_nn : 0 ≤ t34 m p :=
        mul_nonneg (Real.exp_pos m.clockTolerance).le (by linarith [su.htick])
      linarith
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).1
    rw [← hR.clock, ← hR.clock] at hclk
    have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 := mul_lt_mul_of_pos_left hdt_gt (Real.exp_pos (-m.clockTolerance))
    unfold t34 at h1; rw [← mul_assoc, hexp, one_mul] at h1; linarith
  -- 3. Split `T_clean` into `T_good` (has a paced partner matching `mOf k`) vs `T_bad`.
  let HasGoodPartner : ℤ → Prop := fun k =>
    ∃ n_p ≤ mOf k, ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n_p m.sender
        (.received j (.feedback ep miss stats, cs) br stp)
      ∧ arqPaced p (hostAt cfg p w la n_p m.sender) j
          ((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_p)) = true
      ∧ miss = (hostAt cfg p w la (nfbOf k) j).missing
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_p
          = (adaptiveCodedSolution cfg p).eventTime w la (mOf k)
  let T_good := T_clean.filter HasGoodPartner
  let T_bad := T_clean.filter fun k => ¬ HasGoodPartner k
  let nOf : ℤ → ℕ := fun k => if h : k ∈ T_good then (Finset.mem_filter.1 h).2.choose else 0
  have hnOf_spec : ∀ k (hk : k ∈ T_good),
      nOf k ≤ mOf k
      ∧ ∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la (nOf k) m.sender
            (.received j (.feedback ep miss stats, cs) br stp)
          ∧ arqPaced p (hostAt cfg p w la (nOf k) m.sender) j
              ((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nOf k)))
                = true
          ∧ miss = (hostAt cfg p w la (nfbOf k) j).missing
          ∧ (adaptiveCodedSolution cfg p).eventTime w la (nOf k)
              = (adaptiveCodedSolution cfg p).eventTime w la (mOf k) := fun k hk => by
    dsimp only [nOf]; rw [dite_eq_left hk]; exact (Finset.mem_filter.1 hk).2.choose_spec
  have hnOf_mono : ∀ k₁ ∈ T_good, ∀ k₂ ∈ T_good, k₁ < k₂ →
      nOf k₁ < nOf k₂
      ∧ 3 * p.tick / 4 < (w.clock m.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la (nOf k₂))
          - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nOf k₁)) := by
    intro k₁ hk₁ k₂ hk₂ hlt
    obtain ⟨-, _, _, _, _, _, _, -, -, -, ht1⟩ := hnOf_spec k₁ hk₁
    obtain ⟨-, _, _, _, _, _, _, -, -, -, ht2⟩ := hnOf_spec k₂ hk₂
    have hsp := hsep_k k₁ (Finset.mem_filter.1 hk₁).1 k₂ (Finset.mem_filter.1 hk₂).1 hlt
    rw [← ht1, ← ht2] at hsp
    have hlt_t : (adaptiveCodedSolution cfg p).eventTime w la (nOf k₁)
        < (adaptiveCodedSolution cfg p).eventTime w la (nOf k₂) :=
      (w.clock m.sender).strictMono.lt_iff_lt.1 (by linarith [su.htick])
    have hlt_n : nOf k₁ < nOf k₂ := by
      by_contra hge
      have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      linarith
    exact ⟨hlt_n, hsp⟩
  have hnOf_inj : Set.InjOn nOf T_good := fun k₁ hk₁ k₂ hk₂ heq => by
    rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
    · exact absurd heq (hnOf_mono k₁ hk₁ k₂ hk₂ hlt).1.ne
    · exact h
    · exact absurd heq.symm (hnOf_mono k₂ hk₂ k₁ hk₁ hgt).1.ne
  -- 4. Apply `post_paced_conservation` to `R_clean = T_good.image nOf` with `U = QAlive z_0`!
  let R_clean : Finset ℕ := T_good.image nOf
  let n_max : ℕ := R_clean.sup id
  have hn_le_max : ∀ n ∈ R_clean, n ≤ n_max := fun n hn => Finset.le_sup (f := id) hn
  let E_b : Finset ℕ := (Finset.range (n_max + 1)).filter fun n_b =>
    ∃ k ∈ T_good,
      n_b ≤ nOf k
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown
      ∧ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n_b cfg.sender
          ∧ msg.lane = .audioRetx
  let W_older : Finset (ℕ × ℕ) := (R_clean ×ˢ (Finset.range b)).filter fun x =>
    ∃ l msg,
      (sendsAt (adaptiveCodedSolution cfg p) w la x.1 m.sender)[l]?
        = some (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (x.2 / (p.fecK : ℕ), x.2 % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la x.1)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j x.1 l)
          ∨ (adaptiveCodedSolution cfg p).eventTime w la x.1 + pl.D_fwd
              < d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la x.1)
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j x.1 l))
  have hb_hand_lt_ks : w.source.handed b < pl.gridTime b (k_start : ℤ) d := by
    have h1 : w.source.handed b ≤ w.source.handed s_t := w.source.handed_mono hst_gt.le
    have h2 : w.source.handed s_t
        ≤ d.observed f m.sender j (w.source.handed s_t) (handoverNumber f p la j s_t d) := by
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have hobs := observed_ge_split hd m.sender j (w.source.handed s_t)
        (handoverNumber f p la j s_t d)
      linarith
    linarith
  have hclk_hi : ∀ t₁ t₂, t₁ ≤ t₂ → (w.clock cfg.sender).read t₂ - (w.clock cfg.sender).read t₁
      ≤ Real.exp m.clockTolerance * (t₂ - t₁) := fun t₁ t₂ hle => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle).2
    rwa [← hR.clock, ← hR.clock] at this
  have hcons := post_paced_conservation cfg p su.htick su.hpace_win hcb_pos w la su.hj
    su.hmsg_retx su.hfr_retx su.hcap_big (rateHi := Real.exp m.clockTolerance)
    (D_fwd := pl.D_fwd) (D_rev := pl.D_rev) (Real.exp_pos _).le hclk_hi pl.hcd_cover
    (b := b) (R_clean := R_clean) (E_b := E_b) (U := QAlive pl w la b d (pl.z0 b d))
    (W_older := W_older)
    (fun n₁ hn₁ n₂ hn₂ hlt_n => by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hn₁
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.1 hn₂
      have hk_lt : k₁ < k₂ := by
        rcases lt_trichotomy k₁ k₂ with h | rfl | h
        · exact h
        · exact absurd rfl hlt_n.ne
        · exact absurd (hnOf_mono k₂ hk₂ k₁ hk₁ h).1 (by omega)
      exact (hnOf_mono k₁ hk₁ k₂ hk₂ hk_lt).2.le)
    (fun n hn => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
      have hk_cl := (Finset.mem_filter.1 hk).1
      have hk_post := Finset.mem_Ico.1 (Finset.mem_filter.1 hk_cl).1
      obtain ⟨-, ep, miss, stats, cs, br, stp, hat, hpaced, hmiss_eq, ht_eq⟩ := hnOf_spec k hk
      obtain ⟨-, _, _, _, _, _, _, -, -, -, htnfb, -, -, -, -, hlo_m, hhi_m, hmiss_m, hb_m⟩ :=
        hmOf_spec k hk_cl
      have hks_le_uk : pl.gridTime b (k_start : ℤ) d ≤ pl.gridTime b k d := by
        have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := (k_start : ℤ)) (k₂ := k)
          hk_post.1).1
        have hnn : 0 ≤ ((k - (k_start : ℤ) : ℤ) : ℝ) * pl.tickLo :=
          mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - (k_start : ℤ)))
            (mul_pos (Real.exp_pos _) su.htick).le
        linarith
      have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_post.2
      have htn_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la (nOf k) := by
        rw [ht_eq]; exact hlo_m
      have htn_hi : (adaptiveCodedSolution cfg p).eventTime w la (nOf k) ≤ pl.tCap b d + L := by
        rw [ht_eq]; linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
      have hb_cache := b_mem_cache_fresh_at pl su.hcap hB hR hkept_b horig_b (n := nOf k)
        (by linarith) htn_hi
      refine ⟨ep, miss, stats, cs, br, stp, nfbOf k, hat, hpaced,
        by rw [hmiss_eq, ← hmiss_m]; exact hb_m, hb_cache, hmiss_eq, by linarith, ?_⟩
      intro s hs_m hs_lt hs_c
      exact mem_QAlive_z0_of_post_elig pl su hR (by omega : (0 : ℤ) ≤ k) htnfb htn_lo hs_lt
        (hmiss_eq ▸ hs_m) hs_c)
    (fun n hn hbc => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨-, ep, miss, stats, cs, br, stp, hat, -, -, -⟩ := hnOf_spec k hk
      rcases hbc with hcd | ⟨msg, hsend⟩
      · obtain ⟨n_b, hnb_lt, msg, hsend, hlane, hdt⟩ := onRetxCooldown_imp_retx_sent su hcd
        have hnb_rng : n_b < n_max + 1 := by have := hn_le_max (nOf k) hn; omega
        refine ⟨n_b, Finset.mem_filter.2 ⟨Finset.mem_range.2 hnb_rng, k, hk, hnb_lt.le, hdt,
          msg, hsend, hlane⟩, ?_, hdt⟩
        exact (w.clock cfg.sender).strictMono.monotone
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_lt.le)
      · have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
        have hn_rng : nOf k < n_max + 1 := by have := hn_le_max (nOf k) hn; omega
        refine ⟨nOf k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn_rng, k, hk, le_rfl,
          by linarith [su.hcd_pos], msg, hsend, hlane⟩, le_rfl, by linarith [su.hcd_pos]⟩)
    (fun n hn s hsU hnotW ⟨msg, hsend⟩ => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨-, ep, miss, stats, cs, br, stp, hat, -, -, -⟩ := hnOf_spec k hk
      have hs_lt : s < b := Finset.mem_range.1 (Finset.mem_filter.1 hsU).1
      have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
      obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
      have hok : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j (nOf k) l)
          ∧ d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j (nOf k) l)
            ≤ (adaptiveCodedSolution cfg p).eventTime w la (nOf k) + pl.D_fwd := by
        by_contra hbad
        have hbad' : d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j (nOf k) l)
            ∨ (adaptiveCodedSolution cfg p).eventTime w la (nOf k) + pl.D_fwd
                < d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
                    (numberAt (adaptiveCodedSolution cfg p) w la m.sender j (nOf k) l) := by
          by_cases h1 : d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j (nOf k) l)
          · exact Or.inl h1
          · exact Or.inr (not_le.1 fun h2 => hbad ⟨h1, h2⟩)
        exact hnotW (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hn, Finset.mem_range.2 hs_lt⟩,
          l, msg, hget, hlane, hbad'⟩)
      exact slack_hclean_arr pl hR hget hlane hok.1 hok.2)
  -- 5. Bound `W_older.card ≤ W_jit_post` and `E_b.card ≤ Eb_jit_card`.
  have hW_le : W_older.card ≤ W_jit_post := by
    refine core_W_card_bound_slack sp su hR hcms fun x hx => ?_
    obtain ⟨hx_prod, hrest⟩ := Finset.mem_filter.1 hx
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (Finset.mem_product.1 hx_prod).1
    have hs_lt : x.2 < b := Finset.mem_range.1 (Finset.mem_product.1 hx_prod).2
    have hk_cl := (Finset.mem_filter.1 hk).1
    have hk_post := Finset.mem_Ico.1 (Finset.mem_filter.1 hk_cl).1
    have hcl := (Finset.mem_filter.1 hk_cl).2
    obtain ⟨-, _, _, _, _, _, _, -, -, -, ht_eq⟩ := hnOf_spec k hk
    obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hlo_m, hhi_m, -⟩ := hmOf_spec k hk_cl
    have htn_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution cfg p).eventTime w la x.1 := by
      rw [← hxk, ht_eq]; exact hlo_m
    have htn_hi : (adaptiveCodedSolution cfg p).eventTime w la x.1
        ≤ pl.gridTime b k d + pl.D_rev := by
      rw [← hxk, ht_eq]; exact hhi_m
    have hu0_le : pl.gridTime b 0 d ≤ pl.gridTime b k d := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := 0) (k₂ := k) (by omega)).1
      have hnn : 0 ≤ ((k - 0 : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 0))
          (mul_pos (Real.exp_pos _) su.htick).le
      linarith
    have huk_le_last : pl.gridTime b k d ≤ pl.gridTime b ((pl.K_L : ℤ) - 1) d := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := (pl.K_L : ℤ) - 1)
        (by omega)).1
      have hnn : 0 ≤ (((pl.K_L : ℤ) - 1 - k : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (pl.K_L : ℤ) - 1 - k))
          (mul_pos (Real.exp_pos _) su.htick).le
      linarith
    have ht34_nn : 0 ≤ t34 m p :=
      mul_nonneg (Real.exp_pos m.clockTolerance).le (by linarith [su.htick])
    have hwcd_nn : 0 ≤ W_cd m p :=
      mul_nonneg (Real.exp_pos m.clockTolerance).le (by linarith [su.hcd_pos, su.htick])
    have hlp_le : backlogM (d.linkPaused m.sender j)
        ((adaptiveCodedSolution cfg p).eventTime w la x.1) ≤ sp.D_f :=
      hcl.2.2.2.2.1 _ htn_lo htn_hi
    have hlp_nn := backlogM_nonneg (hsh.linkPaused_right m.sender j)
      ((adaptiveCodedSolution cfg p).eventTime w la x.1)
    have hcs0 : backlogM d.channelStorm ((adaptiveCodedSolution cfg p).eventTime w la x.1
        + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 :=
      cs_zero_of_X_rev3_zero sp cp su.htick su.hj hd hsh htame3 htn_lo htn_hi hcl.2.2.2.2.2.2.1
    refine ⟨hs_lt, hu0_le.trans htn_lo, by linarith,
      hcl.1 _ (by linarith) htn_hi,
      hcl.2.1 _ (by linarith) (by linarith [sp.hD_f_nn]),
      hcl.2.1 _ (by linarith) (by linarith),
      hcs0, hlp_le,
      fun hlp_pos => le_antisymm (not_lt.1 fun hms_pos =>
        (hcl.2.2.2.1 _ (by linarith) htn_hi).1 ⟨hlp_pos, hms_pos⟩)
        (backlogM_nonneg (hsh.mediumStorm_right m.sender) _),
      hcl.2.2.2.2.2.1 _ htn_lo htn_hi,
      fun hms_pos => hcl.2.2.1 _ (by linarith) htn_hi (Or.inl hms_pos),
      fun t ht1 ht2 => hcl.2.2.2.2.2.2.2.2.1 t
        (by linarith [pl.hΔ_pos, le_max_left pl.Δ (t34 m p + cp.B_st)]) (by linarith),
      hrest⟩
  have hEb_le : E_b.card ≤ Eb_jit_card := by
    refine core_Eb_card_bound_slack sp cp su hR htame3 htame_ms0 htame_cs hcms hcch hnot_held
      hgood_red hgood_hpj fun n_b hnb => ?_
    obtain ⟨-, k, hk, hnb_le, hcd_dt, msg, hsend, hlane⟩ := Finset.mem_filter.1 hnb
    have hk_cl := (Finset.mem_filter.1 hk).1
    have hk_post := Finset.mem_Ico.1 (Finset.mem_filter.1 hk_cl).1
    have hcl := (Finset.mem_filter.1 hk_cl).2
    obtain ⟨-, _, _, _, _, _, _, -, -, -, ht_eq⟩ := hnOf_spec k hk
    obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hlo_m, hhi_m, -⟩ := hmOf_spec k hk_cl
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
    have hdt_nb : (adaptiveCodedSolution cfg p).eventTime w la (nOf k)
        - (adaptiveCodedSolution cfg p).eventTime w la n_b ≤ W_cd m p := by
      have ht := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_le
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht).1
      rw [← hR.clock, ← hR.clock] at hclk
      have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, hexp, one_mul] at h1
      have h2 : Real.exp m.clockTolerance * ((w.clock m.sender).read
              ((adaptiveCodedSolution cfg p).eventTime w la (nOf k))
            - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b))
          ≤ Real.exp m.clockTolerance * p.retxCooldown :=
        mul_le_mul_of_nonneg_left hcd_dt (Real.exp_pos m.clockTolerance).le
      have h3 := mul_le_mul_of_nonneg_left
        (show p.retxCooldown ≤ p.retxCooldown + 3 * p.tick / 4 by linarith [su.htick])
        (Real.exp_pos m.clockTolerance).le
      unfold W_cd; linarith
    have hnb_hi : (adaptiveCodedSolution cfg p).eventTime w la n_b
        ≤ pl.gridTime b k d + pl.D_rev :=
      (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_le).trans
        (ht_eq.trans_le hhi_m)
    have hnb_lo : pl.gridTime b k d - W_cd m p
        ≤ (adaptiveCodedSolution cfg p).eventTime w la n_b := by linarith
    exact ⟨htcap_le, ⟨k, hk_post.2, hcl, hnb_lo, hnb_hi⟩, msg, hsend, hlane⟩
  -- 6. Bound `T_bad.card ≤ |(Ico (-3) K_L).filter EvRevPos|` via `rev_kill_cases_w1`!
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
    have hk_cl := (Finset.mem_filter.1 hk_bad).1
    have hnot_good := (Finset.mem_filter.1 hk_bad).2
    have hcl := (Finset.mem_filter.1 hk_cl).2
    obtain ⟨hrev_k, ep_k, miss_k, st_k, cs_k, br_k, stp_k, hat_mfb, hget_mfb, hread_mfb, -, -,
      hdel_mfb, hat_mk, hobs_k, hlo_k, hhi_k, hmiss_k, -⟩ := hmOf_spec k hk_cl
    have hmono_r : ∀ n' ≤ mOf k,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (mOf k)) :=
      fun n' hn' => (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn')
    rcases exists_paced_retx_in_window cfg p w la j (mOf k) hmono_r with hpaced_mk |
      ⟨n_b, hnb_lt, ep, miss, stats, cs, br, stp, hat_nb, hwin, -, hpaced_nb⟩
    · exact absurd ⟨mOf k, le_rfl, ep_k, miss_k, st_k, cs_k, br_k, stp_k, hat_mk, hpaced_mk,
        hmiss_k, rfl⟩ hnot_good
    · have hnot_same : ¬ (miss = (hostAt cfg p w la (nfbOf k) j).missing
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b
              = (adaptiveCodedSolution cfg p).eventTime w la (mOf k)) := fun ⟨hm, ht⟩ =>
        hnot_good ⟨n_b, hnb_lt.le, ep, miss, stats, cs, br, stp, hat_nb, hpaced_nb, hm, ht⟩
      exact ⟨n_b, hnb_lt.le, hwin, slack_bad_tick_spec pl su hR hcl.1
        hcl.2.2.2.2.2.2.2.2.2.2.2 hrev_k hat_mfb hget_mfb hread_mfb hdel_mfb hobs_k hlo_k
        hhi_k hnb_lt.le hwin hat_nb hnot_same⟩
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
  have hk'_inj : Set.InjOn k'Of T_bad := fun k₁ hk₁ k₂ hk₂ heq => by
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ hk₂ k₁ hk₁ heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hsep := hsep_k k₁ (Finset.mem_filter.1 hk₁).1 k₂ (Finset.mem_filter.1 hk₂).1 hlt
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
  have hsub_pos : T_bad.image k'Of
      ⊆ (Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k' => EvRevPos cp la b k' d := by
    intro k' hk'
    obtain ⟨k, hk_bad, rfl⟩ := Finset.mem_image.1 hk'
    have hk_cl := (Finset.mem_filter.1 hk_bad).1
    have hk_post := Finset.mem_Ico.1 (Finset.mem_filter.1 hk_cl).1
    have hcl := (Finset.mem_filter.1 hk_cl).2
    obtain ⟨-, -, hk'_lt, hfb_sent', hnlost, -, hobs_gt, hobs_le, hbad⟩ := hk'_spec k hk_bad
    have hk'_lo : -(0 : ℕ) - (K_prev : ℤ) ≤ k'Of k := by
      by_contra hlt; push Not at hlt
      have hanc := hno_anc (k'Of k) (by simpa using hlt) hnlost
      have hu0_le : pl.gridTime b 0 d ≤ pl.gridTime b k d := by
        have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := 0) (k₂ := k) (by omega)).1
        have hnn : 0 ≤ ((k - 0 : ℤ) : ℝ) * pl.tickLo :=
          mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 0))
            (mul_pos (Real.exp_pos _) su.htick).le
        linarith
      simp only [Nat.cast_zero, neg_zero] at hanc; linarith
    have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_post.2
    have hu_end : pl.gridTime b k d + pl.D_rev ≤ pl.tCap b d + L := by
      linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    set z' : ℤ := pl.z0 b d + k'Of k
    have hz'_sub : z' - pl.z0 b d = k'Of k := by dsimp only [z']; ring
    have huz'_eq : d.timeOf f j ((z' : ℝ) * p.tick) = pl.gridTime b (k'Of k) d := by
      unfold WifiArqPlan.gridTime; exact (Draw.timeOfM_eq hd j _).symm
    have hstorm0 : GoodRevStorm cp (pl.gridTime b (-(0 : ℕ) - (K_prev : ℤ)) d)
        (pl.tCap b d + L) d := by simpa using hstorm
    have hpkt0 : GoodRevPkt cp la b (-(0 : ℕ) - (K_prev : ℤ)) (pl.K_L : ℤ) d := by
      simpa using hpkt
    rcases rev_kill_cases_w1 cp su.htick su.hj hd hsh htame3 hstorm0 hpkt0
        (by omega : -(0 : ℕ) ≤ k) hk_post.2 hu_end (z' := z') (by omega) (by omega)
        (by rw [huz'_eq, hz'_sub]; exact hnlost) (by rw [huz'_eq, hz'_sub]; exact hobs_gt)
        (by rw [huz'_eq, hz'_sub]; exact hobs_le) (by rw [huz'_eq, hz'_sub]; exact hbad) with
        c1 | c2 | c3 | c4
    · obtain ⟨t, ht1, ht2, hpos⟩ := c1; linarith [hcl.1 t ht1 ht2]
    · obtain ⟨t, ht1, ht2, hpos⟩ := c2
      have h0 := hcl.2.2.2.2.2.2.1 t (by linarith)
        (by linarith [(f.roundTrip_pos m.sender m.sender).le])
      linarith
    · obtain ⟨t, ht1, ht2, hpos⟩ := c3
      linarith [hcl.2.2.2.2.2.2.2.2.1 t
        (by linarith [le_max_right pl.Δ (t34 m p + cp.B_st)]) (by linarith [pl.hD_rev, pl.hD_fwd])]
    · obtain ⟨hlo3, hhi3, -, hpos_ev⟩ := c4
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      rw [huz'_eq, hz'_sub] at hpos_ev; exact ⟨hfb_sent', hpos_ev⟩
  have hTbad_le : T_bad.card
      ≤ ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k' => EvRevPos cp la b k' d).card := by
    rw [← Finset.card_image_of_injOn hk'_inj]; exact Finset.card_le_card hsub_pos
  -- 7. Combine `T_post = T_good ∪ T_bad ∪ (T_post \ T_clean)` and `R_clean.card = T_good.card`!
  have hR_card : R_clean.card = T_good.card := Finset.card_image_of_injOn hnOf_inj
  have hTclean_split : T_clean.card = T_good.card + T_bad.card := by
    have := Finset.card_filter_add_card_filter_not (s := T_clean) (p := HasGoodPartner)
    dsimp only [T_good, T_bad]; omega
  have hTpost_card : T_post.card = pl.K_L - k_start := by
    dsimp only [T_post]; rw [Int.card_Ico]; omega
  have hTpost_split : T_clean.card
      + (T_post.filter fun k => ¬ IsCleanTickPostSlack sp cp la b k d).card = pl.K_L - k_start := by
    have := Finset.card_filter_add_card_filter_not (s := T_post)
      (p := fun k => IsCleanTickPostSlack sp cp la b k d)
    dsimp only [T_clean]; rw [hTpost_card] at this; exact this
  have hmul_tot : p.arqBatchCap * (pl.K_L - k_start)
      = p.arqBatchCap * R_clean.card + p.arqBatchCap * T_bad.card
        + p.arqBatchCap * (T_post.filter fun k => ¬ IsCleanTickPostSlack sp cp la b k d).card := by
    have h1 : pl.K_L - k_start = R_clean.card + T_bad.card
        + (T_post.filter fun k => ¬ IsCleanTickPostSlack sp cp la b k d).card := by omega
    rw [h1, Nat.mul_add, Nat.mul_add]
  have hmul_bad := Nat.mul_le_mul_left p.arqBatchCap hTbad_le
  have hmul_eb := Nat.mul_le_mul_left
    ((Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap) hEb_le
  dsimp only [T_post, W_jit_post, Eb_jit_card] at *
  omega

end WifiPostMaster

end Unisono.Solutions.Adaptive

