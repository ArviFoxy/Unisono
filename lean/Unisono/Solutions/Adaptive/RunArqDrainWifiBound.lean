/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWifiCons

/-!
# Master Deterministic Wi-Fi / Hybrid / Asymmetric ARQ Conservation Theorems

Assembles the deterministic busy-period conservation bounds directly on runs of
`adaptiveCodedSolution` by combining `RunArqDrainCons.arq_backFwd_conservation`,
`RunArqDrainWifiDet` (`exists_busyStart_le`, `clean_fb_partner_eq`, `mem_U_cases`,
`trigger_arrived_imp_mem_missing`, `b_mem_cache_fresh_at`), and `RunArqDrainWifiCons`
(`retxOlderWindow_firstAt`, `retxBlockWindow_unique_firstAt`, `rev_kill_cases_w1`,
`nextGrid_sub_r_eq_pred`, `parity_unique_per_tick`, `U_pre_boundary_card_le`,
`block_fail_cases`):

* **Section 1 — Clock-determined event predicates & core conservation (`WifiRunSetup`,
  `wifi_arq_core_conservation`):** defines all clock-determined episode and jitter/drop event
  predicates and proves the pairwise-disjoint `(T_all \ T_clean, C_clean_ep, k(B_rev))`
  conservation bound.
* **Section 2 — Weight-1 conservation (`wifi_arq_conservation_w1`):** for `0 ≤ k_busy < K_max`
  under `GoodRevStorm ∧ GoodRevPkt ∧ NoAncientRev`, achieves exact weight `1` on all episode
  processes across `T_post` and `T_pre`.
* **Section 3 — Weight-2 conservation (`wifi_arq_conservation_w2`):** for `k_busy ≥ K_max`
  without `GoodRevStorm`, splits `|B_rev_prev| ≤ k_busy / c_prev_div` against a single ancient
  reverse flight `m ≥ k_busy / c_prev_div + 1`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Setup Bundle, Event Predicates & Core Conservation -/

section WifiCoreConservation

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Static protocol and lane-room side conditions for `adaptiveCodedSolution` on link
`(m.sender, j)`. Every field depends only on `(m, f, p, j)` (zero run dependence). -/
structure WifiRunSetup (m : Told H R) (f : Member m) (p : ProtocolParams ℝ) (j : H) where
  hj : j ≠ m.sender
  hj_rem : j ∈ (ToldConfig.ofTold m).remotes
  hnodup : (ToldConfig.ofTold m).remotes.Nodup
  hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h
  htick : 0 < p.tick
  hbatch : 0 < p.arqBatchCap
  hcap : 0 < p.cacheCap
  hcd_pos : 0 < p.retxCooldown
  hpace_win : 3 * p.tick / 4 ≤ (ToldConfig.ofTold m).rateBound
  hmsg_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound / (3 * p.tick / 4)) + 1)
    * p.arqBatchCap ≤ p.retxMsgs
  hfr_retx : (Nat.floor ((ToldConfig.ofTold m).rateBound / (3 * p.tick / 4)) + 1)
    * p.arqBatchCap * (ToldConfig.ofTold m).capBlock ≤ p.retxFrames
  hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap
  hfb_room : Nat.floor ((ToldConfig.ofTold m).rateBound / p.tick) + 1 ≤ p.fbMsgs
  N_fr : ℕ
  hmsg_fr : (m.captureBuffer + N_fr)
    + p.fecParities * ((m.captureBuffer + N_fr) / (p.fecK : ℕ) + 1)
    + (p.fecParities + 1) ≤ p.freshMsgs
  hfr_fr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames
  hN_fr : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
    ≤ Real.exp (-m.clockTolerance) * ((((N_fr + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)

/-- Real-time cooldown + pacing-offset window
`W_cd := exp(tol) * (p.retxCooldown + 3 * p.tick / 4)`. -/
def W_cd (m : Told H R) (p : ProtocolParams ℝ) : ℝ :=
  Real.exp m.clockTolerance * (p.retxCooldown + 3 * p.tick / 4)

/-- Forward episode lookback window around `u_k`: `max (D_trig + blkHi1) W_cd`. -/
def W_fwd_lo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) : ℝ :=
  max (pl.D_trig + blkHi1 m) (W_cd m p)

/-- Combined reverse/channel episode lookback window around `u_k`:
`max (W_fwd_lo + rtt_f) (t34 + B_st)`. -/
def W_rev3_lo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) : ℝ :=
  max (W_fwd_lo pl + f.roundTrip m.sender j) (t34 m p + cp.B_st)

/-- Receiver host-pause lookback window around `u_k`:
`max (max pl.Δ (pl.D_trig + blkHi1 m)) (t34 + B_st)`. -/
def W_hpj_lo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) : ℝ :=
  max (max pl.Δ (pl.D_trig + blkHi1 m)) (t34 m p + cp.B_st)

/-- Forward `U`-block redrawn interval width `W_U := tickHi + blkHi + rtt_f`. -/
def W_U {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) : ℝ :=
  pl.tickHi + blkHi m + f.roundTrip m.sender j

/-- Reverse feedback packet number at grid offset `k : ℤ` from `pl.z0 b d`. -/
def fbNum {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : ℕ :=
  (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + k)).number
    (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d

/-- Sender-clock anchor `r_ref(d) = readingAtM m.sender (u_{z_0})`. -/
def wStart {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) (d : Draw H R) : ℝ :=
  d.readingAtM f m.sender (pl.gridTime b 0 d) + (q : ℝ) * (3 * p.tick / 4)

/-- Upper endpoint of sender-clock pacing window `q`. -/
def wStop {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) (d : Draw H R) : ℝ :=
  d.readingAtM f m.sender (pl.gridTime b 0 d) + ((q + 1 : ℤ) : ℝ) * (3 * p.tick / 4)

/-- Real-time lower endpoint of sender-clock pacing window `q`. -/
def tWLo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) (d : Draw H R) : Time :=
  d.timeOfM f m.sender (wStart pl b q d)

/-- Real-time upper endpoint of sender-clock pacing window `q`. -/
def tWHi {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) (d : Draw H R) : Time :=
  d.timeOfM f m.sender (wStop pl b q d)

/-- Older-retransmission packet number chosen in pacing window `q` at slot `l`. -/
def olderNum {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (q : ℤ) (l : ℕ) (d : Draw H R) : ℕ :=
  (retxOlderRule p (ToldConfig.ofTold m).capBlock m.sender j b (wStart pl b q)
    (wStop pl b q)).slotNumber l (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d

/-- Sender-clock cooldown window `[cdStart c d, cdStop c d)` for block `b` starting at `tCap b`. -/
def cdStart {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (c : ℕ) (d : Draw H R) : ℝ :=
  d.readingAtM f m.sender (pl.tCap b d) + (c : ℝ) * p.retxCooldown

/-- Upper endpoint of cooldown window `c` for block `b`. -/
def cdStop {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (c : ℕ) (d : Draw H R) : ℝ :=
  d.readingAtM f m.sender (pl.tCap b d) + ((c + 1 : ℕ) : ℝ) * p.retxCooldown

/-- Number of cooldown windows covering `[tCap b, tCap b + L]`. -/
def N_cd {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (_pl : WifiArqPlan m f p j L) : ℕ :=
  Nat.ceil (Real.exp m.clockTolerance * L / p.retxCooldown) + 1

/-- Packet number of block `b`'s retransmission in cooldown window `c`. -/
def retxBNum {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (c : ℕ) (d : Draw H R) : ℕ :=
  (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b (cdStart pl b c)
    (cdStop pl b c)).number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d

/-- Feedback message at grid offset `k` was actually emitted by receiver `j`. -/
def fbSent {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, d ∈ (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + k)).firstAt
    (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t

/-- Older-retransmission message in pacing window `q` at slot `l` was actually emitted. -/
def olderSent {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (q : ℤ) (l : ℕ) (d : Draw H R) : Prop :=
  ∃ t, d ∈ (retxOlderRule p (ToldConfig.ofTold m).capBlock m.sender j b (wStart pl b q)
    (wStop pl b q)).slotFirstAt l (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t

/-- Cooldown-window `c` retransmission of block `b` was actually emitted. -/
def retxBSent {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b c : ℕ) (d : Draw H R) : Prop :=
  ∃ t, d ∈ (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b (cdStart pl b c)
    (cdStop pl b c)).firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t

/-- Number of `3 * tick / 4` pacing windows covering `T_pre` (`k_busy` ticks + `t34` before `u_0`).
-/
def qPreCount {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (k_busy : ℕ) : ℕ :=
  Nat.ceil (Real.exp m.clockTolerance * ((k_busy : ℝ) * pl.tickHi + t34 m p)
    / (3 * p.tick / 4)) + 2

/-- Number of `3 * tick / 4` pacing windows covering `T_post` (`K_L` ticks + `D_rev` after `u_0`).
-/
def qPostCount {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) : ℕ :=
  Nat.ceil (Real.exp m.clockTolerance * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev)
    / (3 * p.tick / 4)) + 2

/-- Global forward redrawn-jitter cap on `[tCap b, tCap b + L]` for `E_b_jit`. -/
def GoodRedB {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (b : ℕ) (d : Draw H R) : Prop :=
  ∀ t₁ t₂ t₃, pl.tCap b d ≤ t₁ → t₁ ≤ pl.tCap b d + L →
    pl.tCap b d ≤ t₂ → t₂ ≤ pl.tCap b d + L →
    pl.tCap b d ≤ t₃ → t₃ ≤ pl.tCap b d + L →
    d.txJitter m.sender t₁ + d.jitter m.sender j t₂ + d.rxJitter j t₃ + cp.D_pkt_b ≤ pl.D_red_b

/-- Global receiver host-pause cap on `[tCap b, tCap b + L]` for `E_b_jit`. -/
def GoodHpjB {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (d : Draw H R) : Prop :=
  ∀ t, pl.tCap b d ≤ t → t ≤ pl.tCap b d + L → backlogM (d.hostPaused j) t ≤ pl.D_hpj_b

/-! ### Per-tick, per-window, and per-block clock-determined event predicates -/

def EvHp0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - W_fwd_lo pl ≤ t ∧ t ≤ pl.gridTime b k d + pl.D_rev
    ∧ 0 < backlogM (d.hostPaused m.sender) t

def EvLpF {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - W_fwd_lo pl ≤ t ∧ t ≤ pl.gridTime b k d + pl.D_rev
    ∧ 0 < backlogM (d.linkPaused m.sender j) t

def EvMs0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - W_fwd_lo pl ≤ t ∧ t ≤ pl.gridTime b k d + pl.D_rev
    ∧ 0 < backlogM (d.mediumStorm m.sender) t

def EvOutF {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - W_fwd_lo pl ≤ t ∧ t ≤ pl.gridTime b k d + pl.D_rev
    ∧ 0 < backlogM (d.outage m.sender j) t

def EvRev3 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - W_rev3_lo cp ≤ t
    ∧ t ≤ pl.gridTime b k d + pl.D_rev + f.roundTrip m.sender m.sender
    ∧ 0 < backlogM (X_rev3 f j d) t

def EvOutR {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  0 < backlogM (d.outage j m.sender) (pl.gridTime b k d)

def EvHpj {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - W_hpj_lo cp ≤ t ∧ t ≤ pl.gridTime b k d + pl.D_rev + pl.D_fwd
    ∧ 0 < backlogM (d.hostPaused j) t

def EvHpjU {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t, pl.gridTime b k d - pl.Δ ≤ t ∧ t ≤ pl.gridTime b k d
    ∧ 0 < backlogM (d.hostPaused j) t

def EvRevDrop {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  fbSent pl la b k d ∧ d.dropped j m.sender (fbNum pl la b k d) = true

def EvRevPos {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (la : ℕ+) (b : ℕ) (k : ℤ)
    (d : Draw H R) : Prop :=
  fbSent pl la b k d ∧
  ∃ t_rx, pl.gridTime b k d ≤ t_rx ∧ t_rx ≤ pl.gridTime b k d + pl.D_rev
    ∧ cp.B_rev_pos < d.txJitter j (pl.gridTime b k d) + d.jitter j m.sender (pl.gridTime b k d)
      + d.pktJitter j m.sender (fbNum pl la b k d) + d.rxJitter m.sender t_rx

def EvRevDiff {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  fbSent pl la b k d ∧
  ∃ t_rx, pl.gridTime b k d ≤ t_rx ∧ t_rx ≤ pl.gridTime b k d + pl.D_rev
    ∧ pl.tickLo - t34 m p
        ≤ (d.txJitter j (pl.gridTime b k d) - d.txJitter j (pl.gridTime b (k + 1) d))
          + (d.jitter j m.sender (pl.gridTime b k d)
              - d.jitter j m.sender (pl.gridTime b (k + 1) d))
          + d.rxJitter m.sender t_rx + d.pktJitter j m.sender (fbNum pl la b k d)

def EvTrigDev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1) + pl.τ_can
    < readyAtM f (pl.sTrig b k d) d

def EvTrigJit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  let s := pl.sTrig b k d
  let q := handoverNumber f p la j s d
  let t_lo := pl.gridTime b k d - pl.D_trig - blkHi1 m
  d.dropped m.sender j q = true
    ∨ ∃ t_tx t_own t_rx,
        t_lo ≤ t_tx ∧ t_tx ≤ pl.gridTime b k d
        ∧ t_lo ≤ t_own ∧ t_own ≤ pl.gridTime b k d
        ∧ t_lo ≤ t_rx ∧ t_rx ≤ pl.gridTime b k d
        ∧ pl.D_trig - pl.τ_can - f.roundTrip m.sender j
            ≤ d.txJitter m.sender t_tx + d.jitter m.sender j t_own
              + d.rxJitter j t_rx + d.pktJitter m.sender j q

def EvWJit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (q : ℤ) (l : ℕ) (d : Draw H R) : Prop :=
  let num := olderNum pl la b q l d
  d.dropped m.sender j num = true
    ∨ ∃ t_tx t_own t_rx,
        tWLo pl b q d ≤ t_tx ∧ t_tx ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_own ∧ t_own ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_rx ∧ t_rx ≤ tWHi pl b q d + pl.D_fwd
        ∧ pl.D_fwd - f.roundTrip m.sender j
            < d.txJitter m.sender t_tx + d.jitter m.sender j t_own
              + d.rxJitter j t_rx + d.pktJitter m.sender j num

def EvEbJit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (la : ℕ+) (b c : ℕ)
    (d : Draw H R) : Prop :=
  let num := retxBNum pl la b c d
  retxBSent pl la b c d
    ∧ (d.dropped m.sender j num = true ∨ cp.D_pkt_b < d.pktJitter m.sender j num)

def EvUSlotJit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k : ℤ) (q : Fin 5) (d : Draw H R) : Prop :=
  ∃ s < b, pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1
    ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
        ∨ ∃ t_tx t_own t_rx,
            pl.gridTime b k d - W_U pl ≤ t_tx ∧ t_tx ≤ pl.gridTime b k d
            ∧ pl.gridTime b k d - W_U pl ≤ t_own ∧ t_own ≤ pl.gridTime b k d
            ∧ pl.gridTime b k d - W_U pl ≤ t_rx ∧ t_rx ≤ pl.gridTime b k d
            ∧ ((q.1 + 1 : ℕ) : ℝ) * pl.blkLo - pl.τ_can
                ≤ d.txJitter m.sender t_tx + d.jitter m.sender j t_own
                  + d.rxJitter j t_rx + d.pktJitter m.sender j (handoverNumber f p la j s d))

def EvUSlotDev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (q : Fin 5) (d : Draw H R) : Prop :=
  ∃ s < b, pl.nextGrid s d = pl.z0 b d + k ∧ pl.slotOf s d = q.1
    ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can < readyAtM f s d

/-- Forward episode failure on block `s` within `[capAt(s), capAt(s) + τ_can]`. -/
def EvBlockFwdEp {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (s : ℕ) (d : Draw H R) : Prop :=
  ∃ t, d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ t
    ∧ t ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
    ∧ ¬ FwdEpFree f j d t

/-- Forward episode failure on parity-overtake block `s` (`(s + 1) % fecK = 0`) via some
predecessor `s - r` (`1 ≤ r < fecK`). -/
def EvParityFwdEp {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (s : ℕ) (d : Draw H R) : Prop :=
  (s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
    ∧ ∃ r, 1 ≤ r ∧ r < (p.fecK : ℕ) ∧ EvBlockFwdEp pl (s - r) d

/-! ### Helper lemmas for `AliveAt`, `wStart`/`wStop`, `cdStart`/`cdStop`, and `FwdEpFree` -/

omit [DecidableEq H] in
theorem measurable_wStart {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) : Measurable (wStart pl b q) :=
  (measurable_readingAtM f m.sender (pl.measurable_gridTime b 0)).add measurable_const

omit [DecidableEq H] in
theorem measurable_wStop {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) : Measurable (wStop pl b q) :=
  (measurable_readingAtM f m.sender (pl.measurable_gridTime b 0)).add measurable_const

theorem wStart_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) (c : H × H → ℕ) (d : Draw H R) :
    wStart pl b q (maskDraw c d) = wStart pl b q d := by
  unfold wStart
  have h1 : pl.gridTime b 0 (maskDraw c d) = pl.gridTime b 0 d := by
    rw [← pl.gridTime_keepDraw_clockSplit b 0 (maskDraw c d),
      keepDraw_clockSplit_maskDraw c d, pl.gridTime_keepDraw_clockSplit b 0 d]
  rw [h1, ← keepDraw_clockSplit_readingAtM f (maskDraw c d),
    keepDraw_clockSplit_maskDraw c d, keepDraw_clockSplit_readingAtM f d]

theorem wStop_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (q : ℤ) (c : H × H → ℕ) (d : Draw H R) :
    wStop pl b q (maskDraw c d) = wStop pl b q d := by
  unfold wStop
  have h1 : pl.gridTime b 0 (maskDraw c d) = pl.gridTime b 0 d := by
    rw [← pl.gridTime_keepDraw_clockSplit b 0 (maskDraw c d),
      keepDraw_clockSplit_maskDraw c d, pl.gridTime_keepDraw_clockSplit b 0 d]
  rw [h1, ← keepDraw_clockSplit_readingAtM f (maskDraw c d),
    keepDraw_clockSplit_maskDraw c d, keepDraw_clockSplit_readingAtM f d]

omit [DecidableEq H] in
theorem measurable_cdStart {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b c : ℕ) : Measurable (cdStart pl b c) :=
  (measurable_readingAtM f m.sender
    (measurable_captureAtM f (b * m.devBlockSize none))).add measurable_const

omit [DecidableEq H] in
theorem measurable_cdStop {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b c : ℕ) : Measurable (cdStop pl b c) :=
  (measurable_readingAtM f m.sender
    (measurable_captureAtM f (b * m.devBlockSize none))).add measurable_const

theorem cdStart_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b c : ℕ) (c' : H × H → ℕ) (d : Draw H R) :
    cdStart pl b c (maskDraw c' d) = cdStart pl b c d := by
  unfold cdStart
  have h1 : pl.tCap b (maskDraw c' d) = pl.tCap b d := by
    rw [← pl.tCap_keepDraw_clockSplit b (maskDraw c' d),
      keepDraw_clockSplit_maskDraw c' d, pl.tCap_keepDraw_clockSplit b d]
  rw [h1, ← keepDraw_clockSplit_readingAtM f (maskDraw c' d),
    keepDraw_clockSplit_maskDraw c' d, keepDraw_clockSplit_readingAtM f d]

theorem cdStop_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b c : ℕ) (c' : H × H → ℕ) (d : Draw H R) :
    cdStop pl b c (maskDraw c' d) = cdStop pl b c d := by
  unfold cdStop
  have h1 : pl.tCap b (maskDraw c' d) = pl.tCap b d := by
    rw [← pl.tCap_keepDraw_clockSplit b (maskDraw c' d),
      keepDraw_clockSplit_maskDraw c' d, pl.tCap_keepDraw_clockSplit b d]
  rw [h1, ← keepDraw_clockSplit_readingAtM f (maskDraw c' d),
    keepDraw_clockSplit_maskDraw c' d, keepDraw_clockSplit_readingAtM f d]

/-- Any `¬ FwdEpFree f j d t` at `t ∈ [u_k - W_fwd_lo, u_k + D_rev]` triggers one of the 5
per-tick episode predicates `EvHp0, EvLpF, EvMs0, EvOutF, EvRev3`. -/
theorem not_fwdEpFree_imp_ev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (hj : j ≠ m.sender)
    {b : ℕ} {k : ℤ} {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    {t : Time} (hlo : pl.gridTime b k d - W_fwd_lo pl ≤ t)
    (hhi : t ≤ pl.gridTime b k d + pl.D_rev)
    (hnot : ¬ FwdEpFree f j d t) :
    EvHp0 pl b k d ∨ EvLpF pl b k d ∨ EvMs0 pl b k d ∨ EvOutF pl b k d ∨ EvRev3 cp b k d := by
  by_cases h1 : 0 < backlogM (d.hostPaused m.sender) t
  · exact Or.inl ⟨t, hlo, hhi, h1⟩
  by_cases h2 : 0 < backlogM (d.linkPaused m.sender j) t
  · exact Or.inr (Or.inl ⟨t, hlo, hhi, h2⟩)
  by_cases h3 : 0 < backlogM (d.mediumStorm m.sender) t
  · exact Or.inr (Or.inr (Or.inl ⟨t, hlo, hhi, h3⟩))
  by_cases h4 : 0 < backlogM (d.outage m.sender j) t
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hlo, hhi, h4⟩)))
  right; right; right; right
  have h1z : backlogM (d.hostPaused m.sender) t = 0 :=
    le_antisymm (not_lt.1 h1) (backlogM_nonneg (hsh.hostPaused_right m.sender) t)
  have h2z : backlogM (d.linkPaused m.sender j) t = 0 :=
    le_antisymm (not_lt.1 h2) (backlogM_nonneg (hsh.linkPaused_right m.sender j) t)
  have h3z : backlogM (d.mediumStorm m.sender) t = 0 :=
    le_antisymm (not_lt.1 h3) (backlogM_nonneg (hsh.mediumStorm_right m.sender) t)
  have h4z : backlogM (d.outage m.sender j) t = 0 :=
    le_antisymm (not_lt.1 h4) (backlogM_nonneg (hsh.outage_right m.sender j) t)
  have h5 : 0 < backlogM d.channelStorm
      (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) := by
    have hnn := backlogM_nonneg hsh.channelStorm_right
      (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender)
    by_contra hle
    exact hnot ⟨h1z, h2z, h3z, h4z, le_antisymm (not_lt.1 hle) hnn⟩
  -- Shift `t` to `t' := t + c_0 - c_r` so `t' + c_r = t + c_0`.
  set t' : Time := t + d.split m.sender m.sender * f.roundTrip m.sender m.sender
    - d.split j m.sender * f.roundTrip j m.sender
  have ht'_add : t' + d.split j m.sender * f.roundTrip j m.sender
      = t + d.split m.sender m.sender * f.roundTrip m.sender m.sender := by dsimp only [t']; ring
  have hc0_nn : 0 ≤ d.split m.sender m.sender * f.roundTrip m.sender m.sender :=
    mul_nonneg (hd.split_mem m.sender m.sender).1.le (f.roundTrip_pos m.sender m.sender).le
  have hc0_le : d.split m.sender m.sender * f.roundTrip m.sender m.sender
      ≤ f.roundTrip m.sender m.sender := by
    have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender m.sender).2.le
      (f.roundTrip_pos m.sender m.sender).le
    linarith
  have hcr_nn : 0 ≤ d.split j m.sender * f.roundTrip j m.sender :=
    mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
  have hcr_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip m.sender j := by
    rw [f.roundTrip_symm j m.sender]
    have := mul_le_mul_of_nonneg_right (hd.split_mem j m.sender).2.le
      (f.roundTrip_pos m.sender j).le
    linarith
  have hrev3 := sum_rev3_backlogM_le hsh hj t' (htame3.bddAbove (X_rev3_mono hsh) t')
  have hlp_nn := backlogM_nonneg (hsh.linkPaused_right j m.sender) t'
  have hms_nn := backlogM_nonneg (hsh.mediumStorm_right j) t'
  rw [ht'_add] at hrev3
  refine ⟨t', ?_, ?_, by linarith⟩
  · have : W_fwd_lo pl + f.roundTrip m.sender j ≤ W_rev3_lo cp := le_max_left _ _
    dsimp only [t']; linarith
  · dsimp only [t']; linarith

/-- On `T_pre`, when `sTrig b k d` arrives strictly before timer step `n_fb` (at `eventTime n_fb =
u_k`), every block `s ∈ AliveAt pl w la b d (z_0 + k)` belongs to `(hostAt ... n_fb j).missing`.
-/
theorem aliveAt_subset_missing_of_trigger [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {k : ℤ} {n_fb : ℕ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hcan : CanSend (ToldConfig.ofTold m) p w la j (pl.sTrig b k d))
    (hnlost : ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d))
    (harr : d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d)
      < pl.gridTime b k d) :
    ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k),
      s ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  set s_t := pl.sTrig b k d
  obtain ⟨n_s, l_s, first, cr, tgt, info, -, hget, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem hcan
  have hdel : w.network.deliver m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed s_t)
          (handoverNumber f p la j s_t d)) := by
    rw [ht_s, hR.deliver]
    have hnum_eq : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j s_t d := hnum_s.symm
    rw [hnum_eq]; unfold Draw.delivery; simp only [hnlost, ↓reduceIte]
  obtain ⟨msg, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (s_t / (p.fecK : ℕ)))
      (s_t % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (s_t / (p.fecK : ℕ))) (s_t % (p.fecK : ℕ)) := by
    have hneeds : (fecGroup p.fecK cfg.capBlock (s_t / (p.fecK : ℕ))).needs (s_t % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget)
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hna_lt : n_a < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith
  obtain ⟨br, stp, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest, hmsg_cont] at hat_a
  have hs_br : s_t * cfg.capBlock ∈ br := hbr_a p.fecK cfg.capBlock s_t hcb_pos (by rw [hmsg_cont])
  obtain ⟨M, hM, hMs⟩ :=
    (receiver_not_missing_of_brought cfg p w la su.hj hcb_pos hat_a hs_br n_fb hna_lt).1
  intro s hs_alive
  have hs_props := (Finset.mem_filter.1 hs_alive).2
  have hk_sub : pl.z0 b d + k - pl.z0 b d = k := by ring
  have hs_lt_st : s < s_t := by
    have := hs_props.1; rwa [hk_sub] at this
  have huz_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = pl.gridTime b k d := rfl
  have hM_lt : M < s + (p.cacheCap - 1) :=
    hs_props.2.2.2.1 n_fb (by rw [hfb_time, huz_eq]) M hM
  have hnot_held_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := fun hsub => by
    refine hs_props.2.2.1 fun x hx => ⟨n_fb, by rw [hfb_time, huz_eq], ?_⟩
    rw [← capBlock_ofTold m] at hx
    exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (Nat.le_succ n_fb) (hsub hx)
  exact mem_missing_of_not_held cfg p w la n_fb su.hj (Nat.sub_le _ _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) hM (by omega) hM_lt hnot_held_fb

omit [DecidableEq H] in
/-- Every post-`b` grid time `u_k` (`k < pl.K_L`) fits inside `tCap b + L` with room for
`D_rev + rtt_f + D_red_b + D_hpj_b`. -/
theorem gridTime_post_fit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {d : Draw H R} (hd : d.Regular f)
    {k : ℤ} (hk : k < (pl.K_L : ℤ)) :
    pl.gridTime b k d + pl.D_rev + f.roundTrip m.sender j + pl.D_red_b + pl.D_hpj_b
      ≤ pl.tCap b d + L := by
  have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  -- `u_{-2} ≤ captureAt ((b + 2) * bs) + D_trig` by definition of `z0 = ⌊...⌋ + 2`.
  have hum2_le : pl.gridTime b (-2) d
      ≤ d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
    unfold WifiArqPlan.gridTime
    rw [Draw.timeOfM_eq hd]
    refine hsm_j.le_iff_le.1 ?_
    rw [hd.reading_timeOf]
    unfold WifiArqPlan.z0
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    have hadd : (⌊d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig)
        / p.tick⌋ + 2 + (-2) : ℤ)
      = ⌊d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick⌋ := by
      ring
    rw [hadd]
    exact (le_div_iff₀ htick).1 (Int.floor_le _)
  -- `u_k - u_{-2} ≤ (K_L + 1) * tickHi`.
  have huk_le : pl.gridTime b k d - pl.gridTime b (-2) d
      ≤ ((pl.K_L + 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick) := by
    by_cases hge : (-2 : ℤ) ≤ k
    · have hdb := (pl.gridTime_diff_bounds htick hd b hge).2
      have hk1 : ((k - (-2) : ℤ) : ℝ) ≤ ((pl.K_L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - (-2) ≤ ((pl.K_L + 1 : ℕ) : ℤ))
      have htk_nn : 0 ≤ pl.tickHi := mul_nonneg (Real.exp_pos _).le htick.le
      have h1 := mul_le_mul_of_nonneg_right hk1 htk_nn
      unfold WifiArqPlan.tickHi at hdb h1
      linarith
    · push Not at hge
      have hdb := (pl.gridTime_diff_bounds htick hd b hge.le).1
      have hnn1 : 0 ≤ (((-2 : ℤ) - k : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ -2 - k))
          (mul_nonneg (Real.exp_pos _).le htick.le)
      have hnn2 : 0 ≤ ((pl.K_L + 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le htick.le)
      linarith
  -- `captureAt ((b + 2) * bs) - tCap b ≤ exp(tol) * (3 * bs / rate)`.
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
      have : (b + 2) * m.devBlockSize none - b * m.devBlockSize none = 2 * m.devBlockSize none := by
        rw [← Nat.sub_mul]; simp
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
    unfold Draw.captureAt at *; linarith
  linarith [pl.hKL_fit]

/-- **Clean-tick feedback emission & arrival (`cleanTick_emits_feedback`):**
whenever tick `k ∈ [-k_busy, K_L)` has `sTrig b k d` delivered strictly before `u_k`,
`RevEpFree f j d u_k`, `d.dropped = false`, and `obs ≤ u_k + D_rev`, then host `j` emits a
`.feedback` at timer step `n_fb` (`eventTime n_fb = u_k`, packet number `fbNum pl la b k d`)
that arrives at `m.sender` at step `m_z` (`eventTime m_z = obs`), with `b ∈ miss` (for `k ≥ 0`)
or `AliveAt(z_0 + k) ⊆ miss` (for `k < 0`). -/
theorem cleanTick_emits_feedback [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
        (m.devBlockSize none) j (pl.tCap b d + L) b)
    (halive_ge : ∀ z : ℤ, pl.z0 b d - (k_busy : ℤ) ≤ z → z < pl.z0 b d →
        pl.Q_th ≤ (AliveAt pl w la b d z).card)
    {k : ℤ} (hk_lo : -(k_busy : ℤ) ≤ k) (hk_hi : k < (pl.K_L : ℤ))
    (hcan_tr : CanSend (ToldConfig.ofTold m) p w la j (pl.sTrig b k d))
    (hnlost_tr : ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d))
    (harr_tr : d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d) < pl.gridTime b k d)
    (hnlost_fb : fbSent pl la b k d →
      ¬ d.lost f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)) :
    let cfg := ToldConfig.ofTold m
    ∃ n_fb l_fb m_z ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l_fb]?
          = some (m.sender, Msg.feedback ep miss stats, .raw ∅)
      ∧ (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
          = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d
      ∧ fbSent pl la b k d
      ∧ fbNum pl la b k d = numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb
      ∧ w.network.deliver j m.sender
          ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
          (numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb l_fb)
          = some ((adaptiveCodedSolution cfg p).eventTime w la m_z)
      ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_z m.sender
          (.received j (.feedback ep miss stats, cs) br stp)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la m_z
          = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)
      ∧ miss = (hostAt cfg p w la n_fb j).missing
      ∧ (0 ≤ k → b ∈ miss)
      ∧ (k < 0 → ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k), s ∈ miss) := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  set s_t := pl.sTrig b k d
  obtain ⟨n_s, l_s, first, cr, tgt, info, -, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem hcan_tr
  have hdel_s : w.network.deliver m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed s_t)
          (handoverNumber f p la j s_t d)) := by
    rw [ht_s, hR.deliver]
    have hnum_eq : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j s_t d := hnum_s.symm
    rw [hnum_eq]; unfold Draw.delivery; simp only [hnlost_tr, ↓reduceIte]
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
      have : pl.gridTime b k d = d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) :=
        Draw.timeOfM_eq hd j _
      linarith
    have h1 := (w.clock j).strictMono hlt_t
    conv_rhs at h1 => rw [hR.clock, hd.reading_timeOf]
    exact h1
  obtain ⟨n_fb, hat_fb, hread_fb⟩ :=
    timer_on_grid cfg p su.htick w la (hsurj j) hR.passes hat_a (z := pl.z0 b d + k) hread_lt
  have ht_fb : (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b k d := by
    refine (w.clock j).strictMono.injective ?_
    rw [hread_fb, hR.clock]
    unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
  -- Show `(hostAt ... n_fb j).missing` is nonempty (`b` for `k ≥ 0`, or `AliveAt` for `k < 0`).
  have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_hi
  have hfb_le_dead : (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ pl.tCap b d + L := by
    rw [ht_fb]; linarith [pl.hD_rev, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
  have hpost_miss : 0 ≤ k → b ∈ (hostAt cfg p w la n_fb j).missing := fun hk0 => by
    have hbt := (sTrig_gt_b_of_ge_neg_one pl su.htick (b := b) hd (by omega : -1 ≤ k)).2
    exact trigger_arrived_imp_mem_missing pl su.hj su.hj_rem hR hnot_held hbt hfb_le_dead
      hcan_tr hnlost_tr (ht_fb ▸ harr_tr)
  have hpre_miss : k < 0 → ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k),
      s ∈ (hostAt cfg p w la n_fb j).missing := fun _ =>
    aliveAt_subset_missing_of_trigger pl su hR ht_fb hcan_tr hnlost_tr harr_tr
  have hex_miss : ∃ s_m, s_m ∈ (hostAt cfg p w la n_fb j).missing := by
    by_cases hk0 : 0 ≤ k
    · exact ⟨b, hpost_miss hk0⟩
    · have hge := halive_ge (pl.z0 b d + k) (by omega) (by omega)
      have hQpos : 0 < pl.Q_th := by unfold WifiArqPlan.Q_th; have := su.hbatch; omega
      obtain ⟨s_m, hs_m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hQpos hge)
      exact ⟨s_m, hpre_miss (not_le.1 hk0) s_m hs_m⟩
  obtain ⟨s_m, hs_m⟩ := hex_miss
  have hroom_fb := always_hasRoom_timerFeedback hsurj su.htick su.hj su.hfb_room hat_fb
  obtain ⟨ep, stats, hmem_fb⟩ := timer_feedback_sent su.hj hs_m hroom_fb
  obtain ⟨l_fb, hl_fb⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat_fb hmem_fb)
  dsimp only [codedSendOf] at hl_fb
  obtain ⟨hfat_fb, hnum_fb⟩ := gridFbRule_firstAt hR su.htick su.hj
    ((pl.measurable_z0 b).add_const k) (fun c' d' => by simp [pl.z0_maskDraw]) hl_fb hread_fb
  have hfb_sent : fbSent pl la b k d := ⟨toLex (n_fb, l_fb), hfat_fb⟩
  have hdel_fb : w.network.deliver j m.sender
      ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
      (((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender)
      = some (d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d)) := by
    rw [ht_fb, hR.deliver]
    have hnum_eq : ((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender
        = fbNum pl la b k d := hnum_fb.symm
    rw [hnum_eq]; unfold Draw.delivery; simp only [hnlost_fb hfb_sent, ↓reduceIte]
  obtain ⟨msg_fb, hmsg_fb_in, hmsg_fb_arr, hmsg_fb_orig, hmsg_fb_dest, hmsg_fb_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hl_fb hdel_fb
  obtain ⟨m_z, q_z, -, he_z, hq_z, ht_z⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_fb_in
  obtain ⟨br_z, stp_z, hat_z, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_z hq_z
  have hauth_fb : (CodedSend.raw ∅).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_fb + 1)).held j) = .raw ∅ := by
    unfold CodedSend.authorize; simp
  rw [hmsg_fb_orig, hmsg_fb_dest, hmsg_fb_cont] at hat_z
  dsimp only at hat_z
  rw [hauth_fb] at hat_z
  have hmz_time : (adaptiveCodedSolution cfg p).eventTime w la m_z
      = d.observed f j m.sender (pl.gridTime b k d) (fbNum pl la b k d) :=
    ht_z.trans hmsg_fb_arr
  exact ⟨n_fb, l_fb, m_z, ep, (hostAt cfg p w la n_fb j).missing, stats, .raw ∅, br_z, stp_z,
    hat_fb, hl_fb, hread_fb, ht_fb, hfb_sent, hnum_fb, hmz_time ▸ hdel_fb, hat_z, hmz_time, rfl,
    hpost_miss, hpre_miss⟩

/-- Any block `s` present in `m.sender`'s cache at some step `n` was kept by the capture device
(`w.source.kept s = true`). -/
theorem mem_sender_cache_imp_kept (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender) (n : ℕ) :
    ∀ e ∈ (hostAt cfg p w la n cfg.sender).cache, w.source.kept e.1 = true := by
  induction n with
  | zero => intro _ h; exact absurd h List.not_mem_nil
  | succ m ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la m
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
      · obtain ⟨-, rfl, -⟩ := hhand c hc_eq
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
        · exact ih e he
        · have hne : w.source.brings c ≠ [] := fun h0 => by
            simp [fr, h0] at hemp
          have hkept_c : w.source.kept c = true := kept_of_brings_ne_nil hne
          have hsub : (pushBounded p.cacheCap entry st.cache).Sublist (st.cache ++ [entry]) :=
            List.drop_sublist _ _
          rcases List.mem_append.1 (hsub.subset he) with h1 | h1
          · exact ih e h1
          · rw [List.mem_singleton.1 h1, hent1]; exact hkept_c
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
        intro e he; rw [hcache_eq] at he; exact ih e he
    · have hnot : ¬ ∃ o, HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender o := by
        rintro ⟨o, ho⟩
        have hlen := congrArg List.length ho
        rw [hviews, Function.update_of_ne (Ne.symm hh), List.length_append,
          List.length_singleton] at hlen
        omega
      intro e he; rw [hostAt_succ_of_not cfg p w la m cfg.sender hnot] at he; exact ih e he

open Classical in
/-- **Deterministic `U` cardinality decomposition (`core_U_card_bound`):**
bounds any finset `U ⊆ Finset.range b` of kept blocks satisfying `mem_U_cases` by `U_init_cap`,
`U_ep_norm`, `U_ep_po`, `6 * T_hpj_U`, exact per-tick `∑_q I_q + max_q I_q` for `EvUSlotJit`,
and `2 * U_dev_sum`. -/
theorem core_U_card_bound [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (halive_lt : (AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)).card < pl.Q_th)
    {U : Finset ℕ} (hU_rng : U ⊆ Finset.range b)
    (hU_kept : ∀ s ∈ U, w.source.kept s = true)
    (hU_cases : ∀ s ∈ U,
      s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
        ∨ ((pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
              ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s)
            ∧ ((¬ CanSend (ToldConfig.ofTold m) p w la j s
                  ∨ d.lost f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
                  ∨ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
                      ≤ d.observed f m.sender j (w.source.handed s)
                          (handoverNumber f p la j s d))
                ∨ ((s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
                    ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
                        + d.split m.sender j * f.roundTrip m.sender j
                        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
                    ∧ ∃ r, 1 ≤ r ∧ r < (p.fecK : ℕ)
                        ∧ (¬ CanSend (ToldConfig.ofTold m) p w la j (s - r)
                            ∨ d.lost f m.sender j (w.source.handed (s - r))
                                (handoverNumber f p la j (s - r) d)
                            ∨ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
                                ≤ d.observed f m.sender j (w.source.handed (s - r))
                                    (handoverNumber f p la j (s - r) d)))))) :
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
    U.card ≤ (pl.Q_th + m.captureBuffer + N_trig_init pl)
      + U_ep_norm.card + U_ep_po.card + 6 * T_hpj_U.card + U_jit_sum + 2 * U_dev_sum := by
  classical
  intro T_pre U_ep_norm U_ep_po T_hpj_U U_jit_sum U_dev_sum
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨hslot_lt, hslot_inj, hslot_slack⟩ := pl.slotOf_props su.htick su.hj hd hsh
  -- Helper: any block `s < b` failing delivery before `u_{nextGrid s}` with `z_lo ≤ nextGrid s`
  -- falls into `EvUSlotDev`, `EvBlockFwdEp`, `EvHpjU`, or `EvUSlotJit` at `k = nextGrid s - z0`.
  have hblk_split : ∀ s < b, pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d →
      (¬ CanSend (ToldConfig.ofTold m) p w la j s
        ∨ d.lost f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
        ∨ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
            ≤ d.observed f m.sender j (w.source.handed s) (handoverNumber f p la j s d)) →
      let k := pl.nextGrid s d - pl.z0 b d
      let q : Fin 5 := ⟨pl.slotOf s d, hslot_lt s⟩
      k ∈ T_pre ∧ (EvUSlotDev pl b k q d ∨ EvBlockFwdEp pl s d
        ∨ EvHpjU pl b k d ∨ EvUSlotJit pl la b k q d) := by
    intro s hsb hng_lo hfail k q
    have hng_hi := nextGrid_le_z0_sub_one cp su.htick su.hj hd hsh hsb
    have hk_mem : k ∈ T_pre := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have huk_eq : pl.gridTime b k d = d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      have : pl.z0 b d + k = pl.nextGrid s d := by dsimp only [k]; ring
      rw [this]
    have hlo_s : pl.gridTime b k d - W_U pl
        ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) := by
      have hbr := (pl.nextGrid_bracket su.htick su.hj hd hsh s).1
      have hstep_hi := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k - 1) (k₂ := k)
        (by omega)).2
      have hsub1 : ((k - (k - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [hsub1, one_mul] at hstep_hi
      have huk1 : pl.gridTime b (k - 1) d = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
          := by
        unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
        have : pl.z0 b d + (k - 1) = pl.nextGrid s d - 1 := by dsimp only [k]; ring
        rw [this]
      have hcap_diff := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
      have hsub_s : s + 1 - s = 1 := by omega
      rw [hsub_s, Nat.cast_one, one_mul] at hcap_diff
      have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
        have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
          (f.roundTrip_pos m.sender j).le
        linarith
      unfold W_U blkHi at *; linarith
    have hdead_s : d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
        ≤ pl.gridTime b k d := by
      have hsl := hslot_slack s
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have hblk_pos : 0 < pl.blkLo :=
        mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
      have h1le : (1 : ℝ) ≤ ((pl.slotOf s d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ pl.slotOf s d + 1)
      rw [huk_eq]; nlinarith [cp.hτ_le_blkLo]
    refine ⟨hk_mem, ?_⟩
    rcases block_fail_cases cp hB su.hex su.hnodup hR su.hmsg_fr su.hfr_fr su.hN_fr
        hlo_s hdead_s (huk_eq ▸ hfail) with h1 | h2 | h3 | h4
    · exact Or.inl ⟨s, hsb, by dsimp only [k]; ring, rfl, h1⟩
    · exact Or.inr (Or.inl ⟨readyAtM f s d, h2.1, h2.2.1, h2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right
      refine ⟨s, hsb, by dsimp only [k]; ring, rfl, ?_⟩
      rcases h4 with hdrop | ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, hjit⟩
      · exact Or.inl hdrop
      · right
        refine ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, ?_⟩
        have hsl := hslot_slack s
        rw [← huk_eq] at hsl
        dsimp only [q]
        linarith
  -- Partition `U` into `U_alive`, `U_pre`, `U_po_z0`, `U_norm_in`, and `U_po_in`.
  let U_alive := U.filter fun s => s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
  let U_pre := U.filter fun s => s ∉ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
    ∧ pl.nextGrid s d ≤ pl.z0 b d - (k_busy : ℤ) - 1
  let U_norm_in := U.filter fun s => pl.z0 b d - (k_busy : ℤ) ≤ pl.nextGrid s d
    ∧ (¬ CanSend (ToldConfig.ofTold m) p w la j s
        ∨ d.lost f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
        ∨ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
            ≤ d.observed f m.sender j (w.source.handed s) (handoverNumber f p la j s d))
  let U_po_z0 := U.filter fun s => pl.nextGrid s d = pl.z0 b d - (k_busy : ℤ)
    ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
  let U_po_in := U.filter fun s => pl.z0 b d - (k_busy : ℤ) + 1 ≤ pl.nextGrid s d
    ∧ (s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
    ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
    ∧ ∃ r, 1 ≤ r ∧ r < (p.fecK : ℕ)
        ∧ (¬ CanSend (ToldConfig.ofTold m) p w la j (s - r)
            ∨ d.lost f m.sender j (w.source.handed (s - r))
                (handoverNumber f p la j (s - r) d)
            ∨ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
                ≤ d.observed f m.sender j (w.source.handed (s - r))
                    (handoverNumber f p la j (s - r) d))
  have hcov : U ⊆ U_alive ∪ U_pre ∪ U_po_z0 ∪ U_norm_in ∪ U_po_in := by
    intro s hs
    rcases hU_cases s hs with ha | ⟨_, hnorm | hpo⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, ha⟩))))
    · by_cases ha : s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, ha⟩))))
      by_cases hlt : pl.nextGrid s d ≤ pl.z0 b d - (k_busy : ℤ) - 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, ha, hlt⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hs, by omega, hnorm⟩))
    · by_cases ha : s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, ha⟩))))
      by_cases hlt : pl.nextGrid s d ≤ pl.z0 b d - (k_busy : ℤ) - 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, ha, hlt⟩))))
      by_cases heq : pl.nextGrid s d = pl.z0 b d - (k_busy : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hs, heq, hpo.2.2.1⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, by omega, hpo⟩)
  -- 1. `U_alive.card ≤ Q_th - 1`, `U_pre.card ≤ N_trig_init + captureBuffer - 1`, `U_po_z0 ≤ 1`.
  have h1 : U_alive.card ≤ pl.Q_th - 1 := by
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
    rcases hU_cases s hsU with ha | ⟨hhold, -⟩
    · exact absurd ha hna
    · exact hhold
  have h3 : U_po_z0.card ≤ 1 := by
    refine Finset.card_le_one.2 fun s₁ hs₁ s₂ hs₂ => ?_
    have h1' := (Finset.mem_filter.1 hs₁).2
    have h2' := (Finset.mem_filter.1 hs₂).2
    have heq1 : pl.nextGrid s₁ d = (pl.z0 b d - (k_busy : ℤ) - 1) + 1 := by omega
    have heq2 : pl.nextGrid s₂ d = (pl.z0 b d - (k_busy : ℤ) - 1) + 1 := by omega
    have h1c : d.captureAt f ((s₁ + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.z0 b d - (k_busy : ℤ) - 1 : ℤ) : ℝ) * p.tick) := by
      have := h1'.2; rw [h1'.1] at this; exact this
    have h2c : d.captureAt f ((s₂ + 1) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.z0 b d - (k_busy : ℤ) - 1 : ℤ) : ℝ) * p.tick) := by
      have := h2'.2; rw [h2'.1] at this; exact this
    exact parity_unique_per_tick pl su.htick su.hj hd hsh heq1 h1c heq2 h2c
  -- 2. Bound `U_norm_in` by injecting `(nextGrid s - z0, slotOf s)` into `T_pre × Fin 5`.
  let φ_n : ℕ → ℤ × Fin 5 := fun s => (pl.nextGrid s d - pl.z0 b d, ⟨pl.slotOf s d, hslot_lt s⟩)
  have hφ_inj : Set.InjOn φ_n U_norm_in := fun s₁ _ s₂ _ heq => by
    by_contra hne
    have hng : pl.nextGrid s₁ d = pl.nextGrid s₂ d := by
      have := congrArg Prod.fst heq; dsimp only [φ_n] at this; omega
    have hsl : pl.slotOf s₁ d = pl.slotOf s₂ d :=
      congrArg (fun x => x.2.1) heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsl (ne_of_gt (hslot_inj s₁ s₂ hlt hng))
    · exact absurd hsl (ne_of_lt (hslot_inj s₂ s₁ hgt hng.symm))
  have h4 : U_norm_in.card ≤ U_ep_norm.card + 5 * T_hpj_U.card
      + (∑ k ∈ T_pre, (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card)
      + U_dev_sum := by
    let A_ep := U_norm_in.filter fun s => EvBlockFwdEp pl s d
    let A_hpj := U_norm_in.filter fun s => EvHpjU pl b (pl.nextGrid s d - pl.z0 b d) d
    let A_jit := U_norm_in.filter fun s =>
      EvUSlotJit pl la b (pl.nextGrid s d - pl.z0 b d) ⟨pl.slotOf s d, hslot_lt s⟩ d
    let A_dev := U_norm_in.filter fun s =>
      EvUSlotDev pl b (pl.nextGrid s d - pl.z0 b d) ⟨pl.slotOf s d, hslot_lt s⟩ d
    have hsub : U_norm_in ⊆ A_ep ∪ A_hpj ∪ A_jit ∪ A_dev := fun s hs => by
      have hsU := (Finset.mem_filter.1 hs).1
      have hsb := Finset.mem_range.1 (hU_rng hsU)
      obtain ⟨-, hsp⟩ := hblk_split s hsb (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2
      rcases hsp with hd' | he' | hh' | hj'
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, hd'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hs, he'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hs, hh'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, hj'⟩))
    have hc_ep : A_ep.card ≤ U_ep_norm.card := Finset.card_le_card fun s hs =>
      Finset.mem_filter.2 ⟨hU_rng (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2.1, (Finset.mem_filter.1 hs).2⟩
    have hc_hpj : A_hpj.card ≤ 5 * T_hpj_U.card := by
      have hsub_i : A_hpj.image φ_n ⊆ T_hpj_U ×ˢ (Finset.univ : Finset (Fin 5)) := by
        intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
        have hs1 := (Finset.mem_filter.1 hs).1
        have hsb := Finset.mem_range.1 (hU_rng (Finset.mem_filter.1 hs1).1)
        have hkm := (hblk_split s hsb (Finset.mem_filter.1 hs1).2.1
          (Finset.mem_filter.1 hs1).2.2).1
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hkm, (Finset.mem_filter.1 hs).2⟩,
          Finset.mem_univ _⟩
      rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      exact (Finset.card_le_card hsub_i).trans (by simp [mul_comm])
    have hc_jit : A_jit.card
        ≤ ∑ k ∈ T_pre, (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card := by
      let target := T_pre.biUnion fun k =>
        (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).image fun q => (k, q)
      have hsub_t : A_jit.image φ_n ⊆ target := by
        intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
        have hs1 := (Finset.mem_filter.1 hs).1
        have hsb := Finset.mem_range.1 (hU_rng (Finset.mem_filter.1 hs1).1)
        have hkm := (hblk_split s hsb (Finset.mem_filter.1 hs1).2.1
          (Finset.mem_filter.1 hs1).2.2).1
        exact Finset.mem_biUnion.2 ⟨pl.nextGrid s d - pl.z0 b d, hkm,
          Finset.mem_image.2 ⟨⟨pl.slotOf s d, hslot_lt s⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      refine (Finset.card_le_card hsub_t).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum fun k _ => Finset.card_image_le
    have hc_dev : A_dev.card ≤ U_dev_sum := by
      let target := T_pre.biUnion fun k =>
        (Finset.univ.filter fun q : Fin 5 => EvUSlotDev pl b k q d).image fun q => (k, q)
      have hsub_t : A_dev.image φ_n ⊆ target := by
        intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
        have hs1 := (Finset.mem_filter.1 hs).1
        have hsb := Finset.mem_range.1 (hU_rng (Finset.mem_filter.1 hs1).1)
        have hkm := (hblk_split s hsb (Finset.mem_filter.1 hs1).2.1
          (Finset.mem_filter.1 hs1).2.2).1
        exact Finset.mem_biUnion.2 ⟨pl.nextGrid s d - pl.z0 b d, hkm,
          Finset.mem_image.2 ⟨⟨pl.slotOf s d, hslot_lt s⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      refine (Finset.card_le_card hsub_t).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum fun k _ => Finset.card_image_le
    have hu := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (A_ep ∪ A_hpj ∪ A_jit) A_dev
    have hu2 := Finset.card_union_le (A_ep ∪ A_hpj) A_jit
    have hu3 := Finset.card_union_le A_ep A_hpj
    omega
  -- 3. Bound `U_po_in`: `s ↦ nextGrid s - 1 - z0` is INJECTIVE by `parity_unique_per_tick`!
  let ψ_p : ℕ → ℤ := fun s => pl.nextGrid s d - 1 - pl.z0 b d
  have hψ_inj : Set.InjOn ψ_p U_po_in := fun s₁ hs₁ s₂ hs₂ heq => by
    have h1' := (Finset.mem_filter.1 hs₁).2
    have h2' := (Finset.mem_filter.1 hs₂).2
    have hng_eq : pl.nextGrid s₁ d = pl.nextGrid s₂ d := by dsimp only [ψ_p] at heq; omega
    exact parity_unique_per_tick pl su.htick su.hj hd hsh
      (z := pl.nextGrid s₁ d - 1) (by omega) h1'.2.2.2.1 (by omega) (hng_eq ▸ h2'.2.2.2.1)
  have h5 : U_po_in.card ≤ U_ep_po.card + T_hpj_U.card
      + (∑ k ∈ T_pre, if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0)
      + U_dev_sum := by
    let P_ep := U_po_in.filter fun s => EvParityFwdEp pl s d
    let P_hpj := U_po_in.filter fun s => EvHpjU pl b (ψ_p s) d
    let P_jit := U_po_in.filter fun s => ∃ q : Fin 5, EvUSlotJit pl la b (ψ_p s) q d
    let P_dev := U_po_in.filter fun s => ∃ q : Fin 5, EvUSlotDev pl b (ψ_p s) q d
    have hpo_mem_T : ∀ s ∈ U_po_in, ψ_p s ∈ T_pre := fun s hs => by
      have hsb := Finset.mem_range.1 (hU_rng (Finset.mem_filter.1 hs).1)
      have hng_lo := (Finset.mem_filter.1 hs).2.1
      have hng_hi := nextGrid_le_z0_sub_one cp su.htick su.hj hd hsh hsb
      exact Finset.mem_Ico.2 ⟨by dsimp only [ψ_p]; omega, by dsimp only [ψ_p]; omega⟩
    have hsub : U_po_in ⊆ P_ep ∪ P_hpj ∪ P_jit ∪ P_dev := fun s hs => by
      have hsU := (Finset.mem_filter.1 hs).1
      have hsb := Finset.mem_range.1 (hU_rng hsU)
      obtain ⟨hng_lo, hmod, hkle, hcap_le, r, hr1, hrk, hfail_r⟩ := (Finset.mem_filter.1 hs).2
      have hrs : r ≤ s := by omega
      have hng_sr : pl.nextGrid (s - r) d = pl.nextGrid s d - 1 :=
        nextGrid_sub_r_eq_pred cp su.htick su.hj hd hsh hr1 hrk hrs hcap_le
      have hsr_lt : s - r < b := by omega
      have hfail_sr : ¬ CanSend (ToldConfig.ofTold m) p w la j (s - r)
          ∨ d.lost f m.sender j (w.source.handed (s - r)) (handoverNumber f p la j (s - r) d)
          ∨ d.timeOf f j ((pl.nextGrid (s - r) d : ℝ) * p.tick)
              ≤ d.observed f m.sender j (w.source.handed (s - r))
                  (handoverNumber f p la j (s - r) d) := by
        rwa [hng_sr]
      obtain ⟨-, hsp⟩ := hblk_split (s - r) hsr_lt (by omega) hfail_sr
      have hk_eq : pl.nextGrid (s - r) d - pl.z0 b d = ψ_p s := by dsimp only [ψ_p]; omega
      rw [hk_eq] at hsp
      rcases hsp with hd' | he' | hh' | hj'
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, ⟨_, hd'⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hs, hmod, hkle, r, hr1, hrk, he'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hs, hh'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hs, ⟨_, hj'⟩⟩))
    have hc_ep : P_ep.card ≤ U_ep_po.card := Finset.card_le_card fun s hs =>
      Finset.mem_filter.2 ⟨hU_rng (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2.1, (Finset.mem_filter.1 hs).2⟩
    have hc_hpj : P_hpj.card ≤ T_hpj_U.card := by
      rw [← Finset.card_image_of_injOn (hψ_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_filter.2 ⟨hpo_mem_T s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
    have hc_jit : P_jit.card
        ≤ ∑ k ∈ T_pre, if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0 := by
      rw [← Finset.card_image_of_injOn (hψ_inj.mono (Finset.filter_subset _ _))]
      have hsub_t : P_jit.image ψ_p ⊆ T_pre.filter fun k => ∃ q : Fin 5, EvUSlotJit pl la b k q d
          := by
        intro k hk; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_filter.2
          ⟨hpo_mem_T s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
      exact (Finset.card_le_card hsub_t).trans (by rw [Finset.card_filter])
    have hc_dev : P_dev.card ≤ U_dev_sum := by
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
    have hu := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (P_ep ∪ P_hpj ∪ P_jit) P_dev
    have hu2 := Finset.card_union_le (P_ep ∪ P_hpj) P_jit
    have hu3 := Finset.card_union_le P_ep P_hpj
    omega
  have hsum_jit : U_jit_sum
      = (∑ k ∈ T_pre, (Finset.univ.filter fun q : Fin 5 => EvUSlotJit pl la b k q d).card)
        + ∑ k ∈ T_pre, if ∃ q : Fin 5, EvUSlotJit pl la b k q d then 1 else 0 :=
    Finset.sum_add_distrib
  have hcov_c := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0 ∪ U_norm_in) U_po_in
  have hu2 := Finset.card_union_le (U_alive ∪ U_pre ∪ U_po_z0) U_norm_in
  have hu3 := Finset.card_union_le (U_alive ∪ U_pre) U_po_z0
  have hu4 := Finset.card_union_le U_alive U_pre
  have hQpos : 1 ≤ pl.Q_th := by unfold WifiArqPlan.Q_th; have := su.hbatch; omega
  have hcb := m.captureBuffer_pos
  omega

/-- If block `b` is on retransmission cooldown at step `n`, then some earlier step `n' < n`
within `p.retxCooldown` on `m.sender`'s clock emitted an `.audioRetx` systematic symbol for `b`. -/
theorem onRetxCooldown_imp_retx_sent {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {n b : ℕ}
    (hcd : onRetxCooldown p.retxCooldown
        ((hostAt (ToldConfig.ofTold m) p w la n m.sender).lastRetx j)
        ((w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)) b = true) :
    let cfg := ToldConfig.ofTold m
    ∃ n' < n, ∃ msg,
      (j, msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender
      ∧ msg.lane = .audioRetx
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
          ≤ p.retxCooldown := by
  let cfg := ToldConfig.ofTold m
  have hwin : 0 ≤ cfg.rateBound := by linarith [su.htick, su.hpace_win]
  obtain ⟨e, he_mem, he_dec⟩ := List.any_eq_true.1 hcd
  obtain ⟨he1, hcd_dt⟩ := of_decide_eq_true he_dec
  rcases e with ⟨eb, et⟩; dsimp only at he1 hcd_dt; subst eb
  obtain ⟨n', hn', ep', miss', stats', cs', br', stp', hat', ht', -, A, msg, L', haud, hlen,
    hlane⟩ := mem_lastRetx_imp (cfg := cfg) (p := p) (w := w) (la := la) j b et n he_mem
  have hpaced' : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = true := by
    by_contra hnp
    have hpf : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = false := Bool.eq_false_iff.2 hnp
    have hnil : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
        ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio = [] := by
      unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
      set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then hostAt cfg p w la n' cfg.sender
        else { hostAt cfg p w la n' cfg.sender with epochStart := et }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
      have hp1 : arqPaced p st1 j et = false := by
        have : st1.log .audioRetx j = (hostAt cfg p w la n' cfg.sender).log .audioRetx j := by
          dsimp only [st1, st0]; split_ifs <;> rfl
        unfold arqPaced; rw [this]; exact hpf
      rw [receiveFeedback_audio, hp1]; rfl
    rw [hnil] at haud; exact absurd (congrArg List.length haud) (by simp)
  have hlen_lt : A.length + 1 ≤ p.arqBatchCap := by
    have hspec := foldl_retransmissionStep_spec cfg p (hostAt cfg p w la n' cfg.sender) j et
      (retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss')
      ([], (hostAt cfg p w la n' cfg.sender).lastRetx j) (Nat.zero_le _)
      (fun _ h => absurd h List.not_mem_nil)
    have haud_len : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
        ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio.length
        ≤ p.arqBatchCap := by
      set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then hostAt cfg p w la n' cfg.sender
        else { hostAt cfg p w la n' cfg.sender with epochStart := et }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
      have hp1 : arqPaced p st1 j et = true := by dsimp only [st1, st0]; split_ifs <;> exact hpaced'
      have hlr1 : st1.lastRetx j = (hostAt cfg p w la n' cfg.sender).lastRetx j := by
        dsimp only [st1, st0]; split_ifs <;> rfl
      have hstep1 : retransmissionStep cfg p st1 j et
          = retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et := by
        dsimp only [st1, st0]; split_ifs <;> rfl
      have hq1 : retransmissionQueue st1 j miss'
          = retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss' := by
        dsimp only [st1, st0]; split_ifs <;> rfl
      have heq_a : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
          ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio
          = ((retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss').foldl
              (retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et)
              ([], (hostAt cfg p w la n' cfg.sender).lastRetx j)).1 := by
        unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
        rw [receiveFeedback_audio, hp1, ite_eq_left rfl, hq1, hstep1, hlr1]
      rw [heq_a]; exact hspec.1
    rw [haud] at haud_len; simp only [List.length_append, List.length_singleton] at haud_len; omega
  have hroom_sub : HasRoom cfg p (hostAt cfg p w la n' cfg.sender).log et .audioRetx j
      (answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' b + 1)
      ((answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' b + 1)
        * cfg.capBlock) := by
    rw [← hlen]
    exact always_hasRoom_audioRetx cfg p su.htick hwin w la j n' et hpaced' hlen_lt su.hmsg_retx
      su.hfr_retx
  obtain ⟨msg', hsend_step⟩ := retransmission_sent_of_answer_audio haud hlen hlane hroom_sub
  refine ⟨n', hn', msg', ?_, ?_, by rw [ht']; exact hcd_dt⟩
  · rw [sendsAt_adaptive cfg p w la hat']
    refine List.mem_map.2 ⟨(j, msg', some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))), ?_, rfl⟩
    have hto : toObs (.received (R := R) j (.feedback ep' miss' stats', cs') br' stp')
        = .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp' := rfl
    rwa [ht', hto]
  · -- `msg'` comes from `audio`, where `retransmissionStep` only produces `.audioRetx` messages.
    have hmem_c := mem_handlerCands_of_mem_sends hsend_step
    unfold handlerCands at hmem_c
    have hctrl : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
        ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).ctrl = [] := by
      unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
    rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hmem_c
    obtain ⟨a, ha_aud, ha_eq⟩ := List.mem_map.1 hmem_c
    have hmsg_eq : a.2.1 = msg' := congrArg (fun z => z.2.1) ha_eq
    rw [← hmsg_eq]
    set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then hostAt cfg p w la n' cfg.sender
      else { hostAt cfg p w la n' cfg.sender with epochStart := et }
    set st1 : HostState H R ℝ :=
      { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
    have haud_f : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
        ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio
        = if arqPaced p st1 j et then
            ((retransmissionQueue st1 j miss').foldl
              (retransmissionStep cfg p st1 j et) ([], st1.lastRetx j)).1 else [] := by
      unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
      exact receiveFeedback_audio cfg p j st1 et ep' miss' stats'
    rw [haud_f] at ha_aud
    split_ifs at ha_aud
    · have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
          (∀ x ∈ acc.1, x.2.1.lane = .audioRetx) →
          ∀ x ∈ (q.foldl (retransmissionStep cfg p st1 j et) acc).1, x.2.1.lane = .audioRetx := by
        intro q; induction q with
        | nil => intro _ h; exact h
        | cons u qs ih =>
          intro acc h x hx; rw [List.foldl_cons] at hx; refine ih _ (fun y hy => ?_) x hx
          unfold retransmissionStep at hy; split_ifs at hy
          · cases hfd : st1.cache.find? _ with
            | none => rw [hfd] at hy; exact h y hy
            | some ce =>
              rw [hfd] at hy
              rcases List.mem_append.1 hy with h1 | h1
              · exact h y h1
              · rw [List.mem_singleton.1 h1]; rfl
          · exact h y hy
      exact haux _ _ (fun _ h => absurd h List.not_mem_nil) a ha_aud
    · exact absurd ha_aud List.not_mem_nil

/-- Every message sent by `cfg.sender` while handling a `.feedback` packet has lane `.audioRetx`. -/
theorem feedback_send_imp_audioRetx (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {n ep : ℕ} {orig dst : H} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs cs' : CodedSend} {br : Finset ℕ} {stp : ℝ}
    {msg : Msg H R ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received orig (.feedback ep miss stats, cs) br stp))
    (hsend : (dst, msg, cs') ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender) :
    msg.lane = .audioRetx := by
  rw [sendsAt_adaptive cfg p w la hat] at hsend
  obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.1 hsend
  have hcand := mem_handlerCands_of_mem_sends hc_mem
  set st := hostAt cfg p w la n cfg.sender
  set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  set e : HostEvent H R ℝ := ⟨now, .received orig (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩
  have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
    dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
  dsimp only [toObs] at hcand
  change c ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e) at hcand
  unfold handlerCands at hcand
  rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hcand
  obtain ⟨a, ha_aud, ha_eq⟩ := List.mem_map.1 hcand
  have hmsg_eq : a.2.1 = msg := by have := congrArg (fun z => z.2.1) hc_eq; rwa [← ha_eq] at this
  rw [← hmsg_eq]
  set st0 := if st.ticking then st else { st with epochStart := now }
  set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
  have haud : (handlerOutcome cfg p cfg.sender st e).audio
      = if arqPaced p st1 orig now then
          ((retransmissionQueue st1 orig miss).foldl
            (retransmissionStep cfg p st1 orig now) ([], st1.lastRetx orig)).1 else [] := by
    dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
    exact receiveFeedback_audio cfg p orig st1 now ep miss stats
  rw [haud] at ha_aud; split_ifs at ha_aud
  · have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        (∀ x ∈ acc.1, x.2.1.lane = .audioRetx) →
        ∀ x ∈ (q.foldl (retransmissionStep cfg p st1 orig now) acc).1, x.2.1.lane = .audioRetx := by
      intro q; induction q with
      | nil => intro _ h; exact h
      | cons u qs ih =>
        intro acc h x hx; rw [List.foldl_cons] at hx; refine ih _ (fun y hy => ?_) x hx
        unfold retransmissionStep at hy; split_ifs at hy
        · cases hfd : st1.cache.find? _ with
          | none => rw [hfd] at hy; exact h y hy
          | some ce =>
            rw [hfd] at hy
            rcases List.mem_append.1 hy with h1 | h1
            · exact h y h1
            · rw [List.mem_singleton.1 h1]; rfl
        · exact h y hy
    exact haux _ _ (fun _ h => absurd h List.not_mem_nil) a ha_aud
  · exact absurd ha_aud List.not_mem_nil

open Classical in
/-- **Deterministic `W_older` cardinality bound (`core_W_card_bound`):**
any finset `W` of `(n, s)` pairs whose `.audioRetx` systematic symbol of `s < b` in `[u_{-k_busy} -
t34, u_{K_L - 1} + D_rev]` has `FwdEpFree` and zero `hpj` on `[t_n, t_n + D_fwd]` yet fails
delivery within `D_fwd` maps injectively into `(q, l)` windows satisfying `EvWJit`. -/
theorem core_W_card_bound [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b k_busy : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {W : Finset (ℕ × ℕ)}
    (hW : ∀ x ∈ W,
      let n := x.1; let s := x.2
      s < b
      ∧ pl.gridTime b (-(k_busy : ℤ)) d - t34 m p
          ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
          ≤ pl.gridTime b ((pl.K_L : ℤ) - 1) d + pl.D_rev
      ∧ FwdEpFree f j d ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      ∧ (∀ t, (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n ≤ t →
          t ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n + pl.D_fwd →
          backlogM (d.hostPaused j) t = 0)
      ∧ ∃ l msg,
          (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
            = some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
                (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∧ msg.lane = .audioRetx
          ∧ (d.lost f m.sender j ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
                (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l)
              ∨ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n + pl.D_fwd
                  < d.observed f m.sender j
                      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
                      (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j
                        n l))) :
    W.card ≤ ∑ q ∈ Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJit pl la b q l d).card := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  set δ : ℝ := 3 * p.tick / 4 with hδ_def
  have hδ_pos : 0 < δ := by linarith [su.htick]
  let qOf : ℕ → ℤ := fun n =>
    ⌊((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        - d.readingAtM f m.sender (pl.gridTime b 0 d)) / δ⌋
  let lOf : ℕ × ℕ → ℕ := fun x => if h : x ∈ W then (hW x h).2.2.2.2.2.choose else 0
  let φ : ℕ × ℕ → ℤ × ℕ := fun x => (qOf x.1, lOf x)
  have hslot_spec : ∀ x (hx : x ∈ W),
      let n := x.1; let s := x.2; let q := qOf n; let l := lOf x
      q ∈ Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ)
      ∧ l < p.arqBatchCap
      ∧ d ∈ (retxOlderRule p cfg.capBlock m.sender j b (wStart pl b q)
          (wStop pl b q)).slotFirstAt l (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ (∃ msg, (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))))
      ∧ EvWJit pl la b q l d := by
    intro x hx n s q l
    obtain ⟨hs_lt, ht_lo, ht_hi, hfep, hhpj, hrest⟩ := hW x hx
    have hspec := hrest.choose_spec
    have hl_eq : l = hrest.choose := by dsimp only [l, lOf]; rw [dite_eq_left hx]
    obtain ⟨msg, hget, hlane, hfail⟩ := hspec
    rw [← hl_eq] at hget hfail
    set tn := (adaptiveCodedSolution cfg p).eventTime w la n
    set r_ref := d.readingAtM f m.sender (pl.gridTime b 0 d)
    set r_n := (w.clock m.sender).read tn
    have hr_ref_eq : r_ref = (w.clock m.sender).read (pl.gridTime b 0 d) := by
      dsimp only [r_ref]; rw [hR.clock, Draw.readingAtM_eq hd]
    have hq_lo : wStart pl b q d ≤ r_n := by
      unfold wStart
      have hfl := Int.floor_le ((r_n - r_ref) / δ)
      have := (le_div_iff₀ hδ_pos).1 hfl
      dsimp only [r_ref, r_n, q, qOf, δ] at *; linarith
    have hq_hi : r_n < wStop pl b q d := by
      unfold wStop
      have hfl := Int.lt_floor_add_one ((r_n - r_ref) / δ)
      have := (div_lt_iff₀ hδ_pos).1 hfl
      dsimp only [r_ref, r_n, q, qOf, δ] at *; push_cast; linarith
    have hq_mem : q ∈ Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ) := by
      refine Finset.mem_Ico.2 ⟨?_, ?_⟩
      · -- `-(qPreCount pl k_busy) ≤ q`
        have hstep_pre := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -(k_busy : ℤ))
          (k₂ := 0) (by omega)).2
        have h0sub : ((0 - -(k_busy : ℤ) : ℤ) : ℝ) = (k_busy : ℝ) := by push_cast; ring
        rw [h0sub] at hstep_pre
        have hr_diff : r_ref - r_n ≤ Real.exp m.clockTolerance * ((k_busy : ℝ) * pl.tickHi
            + t34 m p) := by
          by_cases hle : tn ≤ pl.gridTime b 0 d
          · have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle).2
            rw [← hR.clock, ← hR.clock] at hclk
            have hdt : pl.gridTime b 0 d - tn ≤ (k_busy : ℝ) * pl.tickHi + t34 m p := by linarith
            have := mul_le_mul_of_nonneg_left hdt (Real.exp_pos m.clockTolerance).le
            linarith
          · push Not at hle
            have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle.le).1
            rw [← hR.clock, ← hR.clock] at hclk
            have hnn1 : 0 ≤ (k_busy : ℝ) * pl.tickHi :=
              mul_nonneg (Nat.cast_nonneg _) (mul_pos (Real.exp_pos _) su.htick).le
            have hnn2 : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])
            have hnn3 := mul_nonneg (Real.exp_pos m.clockTolerance).le (add_nonneg hnn1 hnn2)
            have hnn4 := mul_nonneg (Real.exp_pos (-m.clockTolerance)).le (sub_nonneg.2 hle.le)
            linarith
        have hdiv : -(Real.exp m.clockTolerance * ((k_busy : ℝ) * pl.tickHi + t34 m p) / δ)
            ≤ (r_n - r_ref) / δ := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
        have hceil := Nat.le_ceil (Real.exp m.clockTolerance
          * ((k_busy : ℝ) * pl.tickHi + t34 m p) / δ)
        have hfl_ge : (((-(qPreCount pl k_busy : ℤ) : ℤ) : ℝ)) ≤ (r_n - r_ref) / δ := by
          unfold qPreCount; rw [← hδ_def]; push_cast; linarith
        exact Int.le_floor.2 hfl_ge
      · -- `q < qPostCount pl`
        have hstep_post := (pl.gridTime_diff_bounds su.htick hd b (k₁ := 0)
          (k₂ := (pl.K_L : ℤ) - 1) (by have := pl.hKL_pos; omega)).2
        have hsub_p : (((pl.K_L : ℤ) - 1 - 0 : ℤ) : ℝ) ≤ (pl.K_L : ℝ) := by push_cast; linarith
        have htk_nn : 0 ≤ pl.tickHi := (mul_pos (Real.exp_pos _) su.htick).le
        have hr_diff : r_n - r_ref
            ≤ Real.exp m.clockTolerance * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev) := by
          by_cases hle : pl.gridTime b 0 d ≤ tn
          · have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle).2
            rw [← hR.clock, ← hR.clock] at hclk
            have hdt : tn - pl.gridTime b 0 d ≤ (pl.K_L : ℝ) * pl.tickHi + pl.D_rev := by
              nlinarith
            have := mul_le_mul_of_nonneg_left hdt (Real.exp_pos m.clockTolerance).le
            linarith
          · push Not at hle
            have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle.le).1
            rw [← hR.clock, ← hR.clock] at hclk
            have hnn1 : 0 ≤ (pl.K_L : ℝ) * pl.tickHi := mul_nonneg (Nat.cast_nonneg _) htk_nn
            have hnn2 := mul_nonneg (Real.exp_pos m.clockTolerance).le (add_nonneg hnn1 pl.hD_rev)
            have hnn3 := mul_nonneg (Real.exp_pos (-m.clockTolerance)).le (sub_nonneg.2 hle.le)
            linarith
        have hdiv : (r_n - r_ref) / δ
            ≤ Real.exp m.clockTolerance * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev) / δ :=
          div_le_div_of_nonneg_right hr_diff hδ_pos.le
        have hceil := Nat.le_ceil (Real.exp m.clockTolerance
          * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev) / δ)
        have hlt_r : ((q : ℤ) : ℝ) < (qPostCount pl : ℝ) := by
          have hfl := Int.floor_le ((r_n - r_ref) / δ)
          unfold qPostCount; rw [← hδ_def]; push_cast; linarith
        exact_mod_cast hlt_r
    have hwidth : wStop pl b q d - wStart pl b q d ≤ 3 * p.tick / 4 := by
      unfold wStop wStart; push_cast; linarith
    obtain ⟨hl_lt, hfat, hnum⟩ := retxOlderWindow_firstAt hR su.htick su.hpace_win
      (measurable_wStart pl b q) (measurable_wStop pl b q)
      (wStart_maskDraw pl b q) (wStop_maskDraw pl b q)
      hwidth hs_lt hget hlane hq_lo hq_hi
    refine ⟨hq_mem, hl_lt, hfat, ⟨msg, hget⟩, ?_⟩
    -- Prove `EvWJit pl la b q l d` from `hfep`, `hhpj`, `hfail`, and `hnum`.
    have hnum_eq : olderNum pl la b q l d
        = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l := hnum
    rw [← hnum_eq] at hfail
    have htlo_le : tWLo pl b q d ≤ tn := by
      unfold tWLo; rw [Draw.timeOfM_eq hd]
      have hsm : StrictMono (d.reading f m.sender) := fun a c hac => by
        have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hac.le).1
        linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
      refine hsm.le_iff_le.1 ?_; rw [hd.reading_timeOf, ← hR.clock]; exact hq_lo
    have hthi_ge : tn ≤ tWHi pl b q d := by
      unfold tWHi; rw [Draw.timeOfM_eq hd]
      have hsm : StrictMono (d.reading f m.sender) := fun a c hac => by
        have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hac.le).1
        linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
      refine hsm.le_iff_le.1 ?_; rw [hd.reading_timeOf, ← hR.clock]; exact hq_hi.le
    rcases hfep with ⟨hhp0, hlpF, hms0, houtF, hcs⟩
    have hlv : d.leaves m.sender tn = tn := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
        hhp0, add_zero]
    have hrel : d.released m.sender j tn = tn := by
      unfold Draw.released
      rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j), hlpF, add_zero]
    have hsb0 : GenerativeWorld.backlog (d.mediumStorm m.sender) (d.leaves m.sender tn) = 0 := by
      rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender)
        (hsh.mediumStorm_right m.sender), hms0]
    have hchb0 : GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender tn) = 0 := by
      unfold Draw.channelTime
      rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right, hcs]
    have hout0 : GenerativeWorld.backlog (d.outage m.sender j) tn = 0 := by
      rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j),
        houtF]
    unfold EvWJit; dsimp only
    rcases hfail with hlost | hlate
    · left
      unfold Draw.lost at hlost
      rw [hsb0, hchb0, hrel, hout0] at hlost
      simp only [lt_self_iff_false, false_or, false_and, or_false] at hlost
      exact hlost
    · right
      set arr := d.arrivesAtRx f m.sender j tn (olderNum pl la b q l d)
      set rch := d.reaches f m.sender j tn (olderNum pl la b q l d)
      have harr_eq : arr = tn + d.txJitter m.sender tn
          + d.split m.sender j * f.roundTrip m.sender j
          + d.jitter m.sender j tn + d.pktJitter m.sender j (olderNum pl la b q l d) := by
        dsimp only [arr, Draw.arrivesAtRx]
        rw [hsb0, hchb0, hrel, hlv]
        simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
      have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
        have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
          (f.roundTrip_pos m.sender j).le
        linarith
      have hrx_tn : 0 ≤ d.rxJitter j tn := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
      by_cases harr_gt : tn + pl.D_fwd < arr
      · exact ⟨tn, tn, tn, htlo_le, hthi_ge, htlo_le, hthi_ge, htlo_le, by linarith [pl.hD_fwd],
          by linarith⟩
      · push Not at harr_gt
        have hrch_eq : rch = arr + d.rxJitter j arr := rfl
        have harr_ge : tn ≤ arr := by
          have htx := (by unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _ :
            0 ≤ d.txJitter m.sender tn)
          have hown := (by unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _ :
            0 ≤ d.jitter m.sender j tn)
          have hpkt := hd.pktJitter_nonneg m.sender j (olderNum pl la b q l d)
          have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
          linarith
        by_cases hrch_gt : tn + pl.D_fwd < rch
        · exact ⟨tn, tn, arr, htlo_le, hthi_ge, htlo_le, hthi_ge, htlo_le.trans harr_ge,
            by linarith, by linarith⟩
        · push Not at hrch_gt
          have hrx_a : 0 ≤ d.rxJitter j arr := by
            unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          have hhpj0 := hhpj rch (by linarith) hrch_gt
          have hobs_eq : d.observed f m.sender j tn (olderNum pl la b q l d) = rch := by
            unfold Draw.observed
            rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j),
              hhpj0, add_zero]
          linarith
  -- Show `φ` is injective on `W`.
  have hφ_inj : Set.InjOn φ W := fun x₁ hx₁ x₂ hx₂ heq => by
    have hq_eq : qOf x₁.1 = qOf x₂.1 := congrArg Prod.fst heq
    have hl_eq : lOf x₁ = lOf x₂ := congrArg Prod.snd heq
    have hfat1 := (hslot_spec x₁ hx₁).2.2.1
    have hfat2 := (hslot_spec x₂ hx₂).2.2.1
    rw [hq_eq, hl_eq] at hfat1
    have hlex_eq : toLex (x₁.1, lOf x₂) = toLex (x₂.1, lOf x₂) := by
      rcases lt_trichotomy (toLex (x₁.1, lOf x₂)) (toLex (x₂.1, lOf x₂)) with hlt | h | hgt
      · exact absurd hfat1.1 (Set.mem_iInter.1 hfat2.2 ⟨_, hlt⟩)
      · exact h
      · exact absurd hfat2.1 (Set.mem_iInter.1 hfat1.2 ⟨_, hgt⟩)
    have hn_eq : x₁.1 = x₂.1 := congrArg (fun z => (ofLex z).1) hlex_eq
    obtain ⟨msg₁, hget1⟩ := (hslot_spec x₁ hx₁).2.2.2.1
    obtain ⟨msg₂, hget2⟩ := (hslot_spec x₂ hx₂).2.2.2.1
    rw [hn_eq, hl_eq] at hget1
    rw [hget1] at hget2
    have hcs_eq : codedSendOf p.fecK cfg.capBlock
          (some (x₁.2 / (p.fecK : ℕ), x₁.2 % (p.fecK : ℕ)))
        = codedSendOf p.fecK cfg.capBlock
          (some (x₂.2 / (p.fecK : ℕ), x₂.2 % (p.fecK : ℕ))) :=
      congrArg (fun z => z.2.2) (Option.some.inj hget2)
    unfold codedSendOf at hcs_eq
    have hinj := CodedSend.fec.inj hcs_eq
    have hdiv_eq : x₁.2 / (p.fecK : ℕ) = x₂.2 / (p.fecK : ℕ) :=
      fecGroup_injective p.fecK cfg.capBlock hinj.1
    have hmod_eq : x₁.2 % (p.fecK : ℕ) = x₂.2 % (p.fecK : ℕ) := hinj.2
    have hs_eq : x₁.2 = x₂.2 := by
      have h1 := Nat.div_add_mod x₁.2 (p.fecK : ℕ)
      have h2 := Nat.div_add_mod x₂.2 (p.fecK : ℕ)
      rw [← h1, ← h2, hdiv_eq, hmod_eq]
    exact Prod.ext hn_eq hs_eq
  let Q := Finset.Ico (-(qPreCount pl k_busy : ℤ)) (qPostCount pl : ℤ)
  let target := Q.biUnion fun q =>
    ((Finset.range p.arqBatchCap).filter fun l => EvWJit pl la b q l d).image fun l => (q, l)
  have hsub : W.image φ ⊆ target := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hqm, hll, -, -, hev⟩ := hslot_spec x hx
    exact Finset.mem_biUnion.2 ⟨qOf x.1, hqm, Finset.mem_image.2
      ⟨lOf x, Finset.mem_filter.2 ⟨Finset.mem_range.2 hll, hev⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injOn hφ_inj]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun _ _ => Finset.card_image_le

open Classical in
/-- **Deterministic `E_b` cardinality bound (`core_Eb_card_bound`):**
under `¬ blockHeldAt ... (tCap b + L) b`, `GoodRedB cp b d`, and `GoodHpjB pl b d`, any finset
`E_b` of `.audioRetx` retransmission steps of block `b` in `[tCap b, tCap b + L - rtt - D_red_b -
D_hpj_b]` with `FwdEpFree` maps injectively into cooldown windows `c < N_cd pl` satisfying
`EvEbJit`. -/
theorem core_Eb_card_bound [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hgood_red : GoodRedB cp b d) (hgood_hpj : GoodHpjB pl b d)
    {E_b : Finset ℕ}
    (hEb : ∀ n ∈ E_b,
      pl.tCap b d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
          + f.roundTrip m.sender j + pl.D_red_b + pl.D_hpj_b ≤ pl.tCap b d + L
      ∧ FwdEpFree f j d ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      ∧ ∃ msg,
          (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender
          ∧ msg.lane = .audioRetx) :
    E_b.card ≤ ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  let cOf : ℕ → ℕ := fun n =>
    Nat.floor (((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      - d.readingAtM f m.sender (pl.tCap b d)) / p.retxCooldown)
  have hwin_spec : ∀ n ∈ E_b,
      let c := cOf n
      c < N_cd pl
      ∧ (∃ l, d ∈ (retxBlockRule p cfg.capBlock m.sender j b (cdStart pl b c)
          (cdStop pl b c)).firstAt (adaptiveCodedSolution cfg p) m f la (toLex (n, l)))
      ∧ EvEbJit cp la b c d := by
    intro n hn c
    obtain ⟨ht_lo, ht_hi, hfep, msg, hsend, hlane⟩ := hEb n hn
    set tn := (adaptiveCodedSolution cfg p).eventTime w la n
    set r0 := d.readingAtM f m.sender (pl.tCap b d)
    set rn := (w.clock m.sender).read tn
    have hr0_eq : r0 = (w.clock m.sender).read (pl.tCap b d) := by
      dsimp only [r0]; rw [hR.clock, Draw.readingAtM_eq hd]
    have hr_ge : r0 ≤ rn := by
      rw [hr0_eq]; exact (w.clock m.sender).strictMono.monotone ht_lo
    have hnn : 0 ≤ (rn - r0) / p.retxCooldown :=
      div_nonneg (sub_nonneg.2 hr_ge) su.hcd_pos.le
    have hc_lo : cdStart pl b c d ≤ rn := by
      unfold cdStart
      have h1 := (le_div_iff₀ su.hcd_pos).1 (Nat.floor_le hnn)
      dsimp only [c, cOf, r0, rn] at *; linarith
    have hc_hi : rn < cdStop pl b c d := by
      unfold cdStop
      have h1 := (div_lt_iff₀ su.hcd_pos).1 (Nat.lt_floor_add_one ((rn - r0) / p.retxCooldown))
      dsimp only [c, cOf, r0, rn] at *; push_cast; linarith
    have hc_lt : c < N_cd pl := by
      have htn_le_L : tn ≤ pl.tCap b d + L := by
        linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht_lo).2
      rw [← hR.clock, ← hR.clock] at hclk
      have hr_diff : rn - r0 ≤ Real.exp m.clockTolerance * L := by
        have := mul_le_mul_of_nonneg_left (show tn - pl.tCap b d ≤ L by linarith)
          (Real.exp_pos m.clockTolerance).le
        linarith
      have hdiv : (rn - r0) / p.retxCooldown
          ≤ Real.exp m.clockTolerance * L / p.retxCooldown :=
        div_le_div_of_nonneg_right hr_diff su.hcd_pos.le
      have hceil := Nat.le_ceil (Real.exp m.clockTolerance * L / p.retxCooldown)
      have hlt_r : (c : ℝ) < (N_cd pl : ℝ) := by
        have hfl := Nat.floor_le hnn
        unfold N_cd; push_cast; linarith
      exact_mod_cast hlt_r
    have hwidth : cdStop pl b c d - cdStart pl b c d ≤ p.retxCooldown := by
      unfold cdStop cdStart; push_cast; linarith
    obtain ⟨l, hget, hfat, hnum⟩ := retxBlockWindow_unique_firstAt hR su.htick su.hpace_win
      su.hmsg_retx su.hfr_retx su.hcap_big (measurable_cdStart pl b c) (measurable_cdStop pl b c)
      (cdStart_maskDraw pl b c) (cdStop_maskDraw pl b c) hwidth hsend hlane hc_lo hc_hi
    refine ⟨hc_lt, ⟨l, hfat⟩, ?_⟩
    -- Prove `EvEbJit cp la b c d` by contradiction against `hnot_held`.
    refine ⟨⟨toLex (n, l), hfat⟩, ?_⟩
    by_contra hnot_ev
    push Not at hnot_ev
    obtain ⟨hndrop, hpkt_le⟩ := hnot_ev
    have hndrop_f : d.dropped m.sender j (retxBNum pl la b c d) = false :=
      Bool.eq_false_iff.2 hndrop
    rcases hfep with ⟨hhp0, hlpF, hms0, houtF, hcs⟩
    have hlv : d.leaves m.sender tn = tn := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
        hhp0, add_zero]
    have hrel : d.released m.sender j tn = tn := by
      unfold Draw.released
      rw [hlv, backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j), hlpF, add_zero]
    have hsb0 : GenerativeWorld.backlog (d.mediumStorm m.sender) (d.leaves m.sender tn) = 0 := by
      rw [hlv, backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender)
        (hsh.mediumStorm_right m.sender), hms0]
    have hchb0 : GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender tn) = 0 := by
      unfold Draw.channelTime
      rw [hlv, backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right, hcs]
    have hout0 : GenerativeWorld.backlog (d.outage m.sender j) tn = 0 := by
      rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j),
        houtF]
    have hnlost : ¬ d.lost f m.sender j tn (retxBNum pl la b c d) := by
      unfold Draw.lost
      rw [hsb0, hchb0, hrel, hout0]
      simp only [hndrop_f, lt_self_iff_false, false_and, or_false,
        Bool.false_eq_true, not_false_eq_true]
    have htn_le_L : tn ≤ pl.tCap b d + L := by
      linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    set arr := d.arrivesAtRx f m.sender j tn (retxBNum pl la b c d)
    set rch := d.reaches f m.sender j tn (retxBNum pl la b c d)
    have harr_eq : arr = tn + d.txJitter m.sender tn
        + d.split m.sender j * f.roundTrip m.sender j
        + d.jitter m.sender j tn + d.pktJitter m.sender j (retxBNum pl la b c d) := by
      dsimp only [arr, Draw.arrivesAtRx]
      rw [hsb0, hchb0, hrel, hlv]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, one_mul]
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    have hrx_tn : 0 ≤ d.rxJitter j tn := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
    have hred1 := hgood_red tn tn tn ht_lo htn_le_L ht_lo htn_le_L ht_lo htn_le_L
    have harr_le_L : arr ≤ pl.tCap b d + L := by linarith [pl.hD_hpj_b]
    have harr_ge_lo : pl.tCap b d ≤ arr := by
      have htx : 0 ≤ d.txJitter m.sender tn := by
        unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
      have hown : 0 ≤ d.jitter m.sender j tn := by
        unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
      have hpkt := hd.pktJitter_nonneg m.sender j (retxBNum pl la b c d)
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      linarith
    have hred2 := hgood_red tn tn arr ht_lo htn_le_L ht_lo htn_le_L harr_ge_lo harr_le_L
    have hrch_le : rch ≤ tn + f.roundTrip m.sender j + pl.D_red_b := by
      change arr + d.rxJitter j arr ≤ tn + f.roundTrip m.sender j + pl.D_red_b; linarith
    have hrch_le_L : rch ≤ pl.tCap b d + L := by linarith [pl.hD_hpj_b]
    have hrch_ge_lo : pl.tCap b d ≤ rch := by
      have hrx_a : 0 ≤ d.rxJitter j arr := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
      change pl.tCap b d ≤ arr + d.rxJitter j arr; linarith
    have hhpj_le := hgood_hpj rch hrch_ge_lo hrch_le_L
    have hobs_le : d.observed f m.sender j tn (retxBNum pl la b c d) ≤ pl.tCap b d + L := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      change rch + backlogM (d.hostPaused j) rch ≤ pl.tCap b d + L
      linarith
    have hnum_eq : retxBNum pl la b c d
        = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l := hnum
    have hdel : w.network.deliver m.sender j tn
        (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j)
        = some (d.observed f m.sender j tn (retxBNum pl la b c d)) := by
      rw [hR.deliver]
      have : ((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j
          = retxBNum pl la b c d := hnum_eq.symm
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

/-- A receiver grid tick offset `k` is **clean** when none of the 7 episode predicates or 5
trigger/reverse-jitter predicates fire at `k` (with `EvRevDiff` shifted to `k - 1`). -/
def IsCleanTick {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (la : ℕ+) (b : ℕ) (k : ℤ)
    (d : Draw H R) : Prop :=
  ¬ EvHp0 pl b k d ∧ ¬ EvLpF pl b k d ∧ ¬ EvMs0 pl b k d ∧ ¬ EvOutF pl b k d
    ∧ ¬ EvRev3 cp b k d ∧ ¬ EvOutR pl b k d ∧ ¬ EvHpj cp b k d
    ∧ ¬ EvTrigDev pl b k d ∧ ¬ EvTrigJit pl la b k d
    ∧ ¬ EvRevDrop pl la b k d ∧ ¬ EvRevPos cp la b k d ∧ ¬ EvRevDiff pl la b (k - 1) d

/-- Every clean tick `k ∈ [-k_busy, K_L)` has its trigger `sTrig b k d` delivered cleanly before
`u_k` and its feedback packet at `u_k` delivered cleanly within `[u_k, u_k + D_rev]` with
`RevEpFree f j d u_k`. -/
theorem cleanTick_clean_trigger_and_fb [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b k_busy : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (halive_ge : ∀ z : ℤ, pl.z0 b d - (k_busy : ℤ) ≤ z → z < pl.z0 b d →
      pl.Q_th ≤ (AliveAt pl w la b d z).card)
    {k : ℤ} (hk_lo : -(k_busy : ℤ) ≤ k) (hk_hi : k < (pl.K_L : ℤ))
    (hclean : IsCleanTick cp la b k d) :
    let cfg := ToldConfig.ofTold m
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
          ∧ (k < 0 → ∀ s ∈ AliveAt pl w la b d (pl.z0 b d + k), s ∈ miss) := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨nhp0, nlpF, nms0, noutF, nrev3, noutR, nhpj, ntdev, ntjit, nrdrop, nrpos, -⟩ := hclean
  set uk := pl.gridTime b k d
  -- 1. `RevEpFree f j d uk`.
  have hrev_free : RevEpFree f j d uk := by
    have h1 : backlogM (d.hostPaused j) uk = 0 :=
      le_antisymm (not_lt.1 fun hpos => nhpj ⟨uk, by
        have : 0 ≤ W_hpj_lo cp :=
          le_trans pl.hΔ_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))
        linarith, by linarith [pl.hD_rev, pl.hD_fwd], hpos⟩)
        (backlogM_nonneg (hsh.hostPaused_right j) uk)
    have hrev3_0 : backlogM (X_rev3 f j d) uk = 0 :=
      le_antisymm (not_lt.1 fun hpos => nrev3 ⟨uk, by
        have hnn : 0 ≤ W_rev3_lo cp := by
          have : 0 ≤ t34 m p + cp.B_st := add_nonneg
            (mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])) cp.B_st_nonneg
          exact le_trans this (le_max_right _ _)
        linarith, by linarith [pl.hD_rev, (f.roundTrip_pos m.sender m.sender).le], hpos⟩)
        (backlogM_nonneg (X_rev3_right hsh) uk)
    have hsum := sum_rev3_backlogM_le hsh su.hj uk (htame3.bddAbove (X_rev3_mono hsh) uk)
    have h2 : backlogM (d.linkPaused j m.sender) uk = 0 :=
      le_antisymm (by linarith [backlogM_nonneg (hsh.mediumStorm_right j) uk,
        backlogM_nonneg hsh.channelStorm_right (uk + d.split j m.sender * f.roundTrip j m.sender)])
        (backlogM_nonneg (hsh.linkPaused_right j m.sender) uk)
    have h3 : backlogM (d.mediumStorm j) uk = 0 :=
      le_antisymm (by linarith [backlogM_nonneg (hsh.linkPaused_right j m.sender) uk,
        backlogM_nonneg hsh.channelStorm_right (uk + d.split j m.sender * f.roundTrip j m.sender)])
        (backlogM_nonneg (hsh.mediumStorm_right j) uk)
    have h4 : backlogM (d.outage j m.sender) uk = 0 :=
      le_antisymm (not_lt.1 noutR) (backlogM_nonneg (hsh.outage_right j m.sender) uk)
    have h5 : backlogM d.channelStorm (uk + d.split j m.sender * f.roundTrip j m.sender) = 0 :=
      le_antisymm (by linarith [backlogM_nonneg (hsh.linkPaused_right j m.sender) uk,
        backlogM_nonneg (hsh.mediumStorm_right j) uk])
        (backlogM_nonneg hsh.channelStorm_right _)
    exact ⟨h1, h2, h3, h4, h5⟩
  -- 2. Show `¬ d.lost` and `uk ≤ observed ≤ uk + D_rev` for tick `k`'s feedback.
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
    simp only [hnd, lt_self_iff_false, false_and, or_false, Bool.false_eq_true,
      not_false_eq_true]
  -- 3. Show trigger `sTrig b k d` arrives cleanly before `uk` using `block_fail_cases`.
  have hbc_pos : 1 ≤ blockCountAtM f d (uk - pl.D_trig) := by
    by_cases hk0 : 0 ≤ k
    · have := (sTrig_gt_b_of_ge_neg_one pl su.htick (b := b) hd (by omega : -1 ≤ k)).1
      dsimp only [uk]; omega
    · have hge := halive_ge (pl.z0 b d + k) (by omega) (by omega)
      have hQpos : 0 < pl.Q_th := by unfold WifiArqPlan.Q_th; have := su.hbatch; omega
      obtain ⟨s_a, hs_a⟩ := Finset.card_pos.1 (lt_of_lt_of_le hQpos hge)
      have hs_lt : s_a < pl.sTrig b k d := by
        simp only [AliveAt, Finset.mem_filter] at hs_a
        have hsub : pl.z0 b d + k - pl.z0 b d = k := by ring
        rw [hsub] at hs_a; exact hs_a.2.1
      unfold WifiArqPlan.sTrig at hs_lt; dsimp only [uk]; omega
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
    · have hlo_f : uk - W_fwd_lo pl ≤ readyAtM f (pl.sTrig b k d) d := by
        have : pl.D_trig + blkHi1 m ≤ W_fwd_lo pl := le_max_left _ _
        unfold blkHi1 at *; linarith [h2.1]
      have hhi_f : readyAtM f (pl.sTrig b k d) d ≤ uk + pl.D_rev := by
        linarith [h2.2.1, pl.hD_rev]
      rcases not_fwdEpFree_imp_ev cp su.hj hd hsh htame3 hlo_f hhi_f h2.2.2 with
        e1 | e2 | e3 | e4 | e5
      · exact nhp0 e1
      · exact nlpF e2
      · exact nms0 e3
      · exact noutF e4
      · exact nrev3 e5
    · obtain ⟨t, ht1, ht2, hpos⟩ := h3
      exact nhpj ⟨t, by
        have : pl.Δ ≤ W_hpj_lo cp := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith, by linarith [pl.hD_rev, pl.hD_fwd], hpos⟩
    · rcases h4 with hdrop | ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, hjit⟩
      · exact ntjit (Or.inl hdrop)
      · have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
          have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
            (f.roundTrip_pos m.sender j).le
          linarith
        exact ntjit (Or.inr ⟨t1, t2, t3, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b, by linarith⟩)
  obtain ⟨n_fb, l_fb, m_z, ep, miss, stats, cs, br, stp, h1, h2, h3, h4, hfb_sent, h5, h6, h7, h8,
    h9, h10, h11⟩ := cleanTick_emits_feedback pl su hR hnot_held halive_ge hk_lo hk_hi
    htrig_ok.1 htrig_ok.2.1 htrig_ok.2.2 hnlost_fb
  set arr_r := d.arrivesAtRx f j m.sender uk (fbNum pl la b k d)
  set rch_r := d.reaches f j m.sender uk (fbNum pl la b k d)
  have harr_r_eq : arr_r = uk + d.txJitter j uk + d.split j m.sender * f.roundTrip j m.sender
      + d.jitter j m.sender uk + d.pktJitter j m.sender (fbNum pl la b k d) := by
    dsimp only [arr_r, Draw.arrivesAtRx]
    rw [hsb_r, hch_r, hrel_r, hlv_r]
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
  have hrch_r_ge : uk ≤ rch_r := by
    have hrx : 0 ≤ d.rxJitter m.sender arr_r := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    change uk ≤ arr_r + d.rxJitter m.sender arr_r; linarith
  have hrch_r_le : rch_r ≤ uk + pl.D_rev := by
    change arr_r + d.rxJitter m.sender arr_r ≤ uk + pl.D_rev; linarith [cp.hD_rev_eq]
  have hhp0_r : backlogM (d.hostPaused m.sender) rch_r = 0 :=
    le_antisymm (not_lt.1 fun hpos => nhp0 ⟨rch_r, by
      have hnn : 0 ≤ W_fwd_lo pl := le_trans (add_nonneg pl.hD_trig
        (mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)))
        (le_max_left _ _)
      linarith, hrch_r_le, hpos⟩) (backlogM_nonneg (hsh.hostPaused_right m.sender) rch_r)
  have hobs_r_eq : d.observed f j m.sender uk (fbNum pl la b k d) = rch_r := by
    unfold Draw.observed
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
      hhp0_r, add_zero]
  exact ⟨hrev_free, n_fb, l_fb, m_z, ep, miss, stats, cs, br, stp, h1, h2, h3, h4, h5, h6, h7, h8,
    by rw [h8, hobs_r_eq]; exact hrch_r_ge, by rw [h8, hobs_r_eq]; exact hrch_r_le, h9, h10, h11⟩

end WifiCoreConservation

end Unisono.Solutions.Adaptive


