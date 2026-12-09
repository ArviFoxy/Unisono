-- SPDX-License-Identifier: MPL-2.0
module

public import Unisono.Solutions.Adaptive.RunArqDrainRunCoord

/-!
# Piece-1 Deterministic Decomposition, `ChosenMessage` Disjointness & 16-Part Independence

Provides the deterministic and structural foundation for `RunArqDrainRun.lean`:
* **Section 1 (`Piece1Spec`):** collects the explicit Piece-1 parameters (horizon `K_start`,
  slot-skip `q_skip`, 3-way `X_rev3` weights, forward/reverse jitter thresholds, and the
  `9 + 10 + 1 + 1` real-Lindley drift/initial-load splits) plus the uniform-step window
  endpoints `epULo`/`epUHi` and `jitULo`/`jitUHi`.
* **Section 2 (`PointwiseDecomp`):** `handoverSent` extraction from readiness + `hp0 = 0`,
  pointwise decompositions of `EvTrigJit`, `EvUSlotJit`/`EvUSlotStormJit`, `EvWPipe`,
  `EvWJitPost`, `EvEbJit`, `EvRevDrop`, `EvRevDiff`, `EvRevPos`, `EvRevJitPre`, and exact
  pre/post pacing-window multiplicity bounds.
* **Section 3 (`DetSplit`):** master deterministic inequality `piece1_det_split` combining
  `wifi_post_clean_trig_conservation`, `qRem_one_step_pipe`, `qRem_zero_le_qRem_neg_two_add_five`,
  `qDelay_z0_card_le_three_age`, `realLindley_multi_split`, `realLindley_qLow_shift_le`, and
  `realLindley_unroll` into the 14 independent coordinates plus the centered 3-tier `ChosenMessage`
  expression.
* **Section 4 (`DisjointAndIndep`):** pairwise disjointness of all Piece-1 `ChosenMessage`s
  (`b0`, `preTrigOpt`, `nonTrigSlotOpt`, `olderNum`, `retxBNum`, `cleanTrigChosen`, `fbNum`)
  and `iIndepFun` of the `16` disjoint `Part H R` blocks (`baseParts`, `slF`, 9 episodes,
  5 redrawn jitters).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `Piece1Spec` & Uniform-Step Window Definitions -/

section Piece1SpecDef

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Explicit parameter bundle for the unconditional Piece-1 block-delivery upper bound
(`RunArqDrainRun`). -/
structure Piece1Spec {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (esp : WifiEpSpecs m f j) (ps : Piece0Spec pl cp esp) where
  K_start : ℕ
  hK_ge : 3 ≤ K_start
  M_trig : ℕ
  hM_trig : trigLagTicks pl ≤ M_trig
  q_skip : ℕ
  hq_skip_le : q_skip ≤ 5
  m_hpj : ℕ
  hm_hpj : 0 < m_hpj
  D_fwd_pipe : ℝ
  hD_pipe_nn : 0 ≤ D_fwd_pipe
  hpipe_emit_1 : pl.D_rev + f.roundTrip m.sender j + D_fwd_pipe < 2 * pl.tickLo
  hpipe_emit_2 : f.roundTrip m.sender j + D_fwd_pipe < pl.D_fwd
  hpipe_cool_1 : pl.D_rev + f.roundTrip m.sender j + D_fwd_pipe
    < pl.tickLo + Real.exp (-m.clockTolerance) * (3 * p.tick / 4)
  hcd_pipe : Real.exp m.clockTolerance * (pl.tickHi + pl.D_rev) ≤ p.retxCooldown
  ht34_le_cd : 3 * p.tick / 4 ≤ p.retxCooldown
  hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig
  hblkHi1_lt_tick : blkHi1 m < pl.tickLo
  hτ_trig : pl.τ_can ≤ pl.D_trig
  hτ_D_rev : pl.τ_can ≤ pl.D_rev
  hτ_le_blk : pl.τ_can ≤ pl.blkLo
  hblk_hi_rev : pl.tickHi + pl.τ_can ≤ pl.D_trig + pl.D_rev
  hD_rev_lt_t34 : pl.D_rev < Real.exp (-m.clockTolerance) * (3 * p.tick / 4)
  hW_cut_z0 : sp.W_cut ≤ pl.blkLo + pl.D_trig + pl.tickLo - pl.τ_can
  hW_rx_pos : 0 < sp.W_rx
  hW_own_pos : 0 < sp.W_own_lp
  hrev_jit_ge : cp.B_rev_pos ≤ sp.D_rev_jit_pre
  hcms : f.stormCoupling m.sender j ≤ 1
  hcch : f.channelCoupling m.sender j ≤ 1
  H_hp0_b : ℝ
  hH_hp0_nn : 0 ≤ H_hp0_b
  hH_hp0_cap : pl.τ_can + H_hp0_b < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
  hH_hp0_ks0 : pl.τ_can + H_hp0_b
    < ((ps.ks ⟨0, ps.hK_pos⟩ + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig - t34 m p
  H_lpF_cap : ℝ
  hH_lpF_pos : 0 < H_lpF_cap
  D_pkt_tr : ℝ
  hD_pkt_tr_nn : 0 ≤ D_pkt_tr
  hD_pkt_tr_lt : D_pkt_tr < pl.D_trig + pl.tickLo - pl.τ_can - f.roundTrip m.sender j
    - ps.D_txF - ps.D_ownF - ps.D_rxj
  -- 3-way `X_rev3` scaling weights (`α₁` for `lpR`, `α₂` for `ms1`, `α₃` for `cs`)
  α_lpR : ℝ
  α_ms1 : ℝ
  α_cs : ℝ
  hα_lpR_nn : 0 ≤ α_lpR
  hα_ms1_nn : 0 ≤ α_ms1
  hα_cs_nn : 0 ≤ α_cs
  hα_sum : α_lpR + α_ms1 + α_cs = 1
  hα_lpR_pos : 0 < esp.lpR.rate → 0 < α_lpR
  hα_ms1_pos : 0 < esp.ms1.rate → 0 < α_ms1
  hα_cs_pos : 0 < esp.cs.rate → 0 < α_cs
  -- Forward U-slot jitter thresholds (`q ≥ q_skip`)
  d_tx_U : ℝ
  d_own_U : ℝ
  d_rx_U : ℝ
  d_pkt_U : ℝ
  hd_tx_U : 0 ≤ d_tx_U
  hd_own_U : 0 ≤ d_own_U
  hd_rx_U : 0 ≤ d_rx_U
  hd_pkt_U : 0 ≤ d_pkt_U
  hU_bud : d_tx_U + d_own_U + d_rx_U + d_pkt_U
    ≤ ((q_skip + 1 : ℕ) : ℝ) * pl.blkLo - pl.τ_can
  hU_storm1 : d_tx_U + jScaleSingle f j * d_own_U + d_pkt_U
    ≤ sp.W_cut - sp.W_rx - f.roundTrip m.sender j
  hU_storm2 : d_tx_U + d_pkt_U
    ≤ sp.W_cut - sp.W_rx - sp.W_own_lp - f.roundTrip m.sender j
  -- Forward high-budget jitter thresholds (`EvWPipe`, `EvWJitPost`, `EvTrigJit`)
  d_tx_hi : ℝ
  d_own_hi : ℝ
  d_rx_hi : ℝ
  d_pkt_pipe : ℝ
  d_pkt_post : ℝ
  d_pkt_trig : ℝ
  hd_tx_hi : 0 ≤ d_tx_hi
  hd_own_hi : 0 ≤ d_own_hi
  hd_rx_hi : 0 ≤ d_rx_hi
  hd_pkt_pipe : 0 ≤ d_pkt_pipe
  hd_pkt_post : 0 ≤ d_pkt_post
  hd_pkt_trig : 0 ≤ d_pkt_trig
  hpipe_bud : d_tx_hi + d_own_hi + d_rx_hi + d_pkt_pipe ≤ D_fwd_pipe
  hpost_bud : d_tx_hi + jScaleSingle f j * d_own_hi + d_rx_hi + d_pkt_post
    ≤ pl.D_fwd - sp.D_f - f.roundTrip m.sender j
  htrig_bud : d_tx_hi + d_own_hi + d_rx_hi + d_pkt_trig
    ≤ pl.D_trig - pl.τ_can - f.roundTrip m.sender j
  hd_pkt_U_le_trig : d_pkt_U ≤ d_pkt_trig
  -- Reverse jitter thresholds (`EvRevDiff` & 3-level `EvRevPos` staircase)
  d_rx_diff : ℝ
  d_rx_pos : ℝ
  x1_txR : ℝ
  y1_ownR : ℝ
  y2_ownR : ℝ
  y3_ownR : ℝ
  hd_rx_diff : 0 ≤ d_rx_diff
  hd_rx_pos : 0 ≤ d_rx_pos
  hx1_txR : 0 ≤ x1_txR
  hy1_ownR : 0 ≤ y1_ownR
  hy12 : y1_ownR ≤ y2_ownR
  hy23 : y2_ownR ≤ y3_ownR
  hdiff_bud : d_rx_diff ≤ pl.tickLo - t34 m p
  hpos_bud : d_rx_pos + x1_txR + y3_ownR ≤ cp.B_rev_pos
  -- Pre-`0` real-Lindley drift shares (`q_skip` + 9 episodes + 10 jitters + 1 `ChosenMessage`)
  c_ep : Fin 9 → ℝ
  c_jit : Fin 10 → ℝ
  c_ch : ℝ
  hc_ep_nn : ∀ i, 0 ≤ c_ep i
  hc_jit_nn : ∀ i, 0 ≤ c_jit i
  hc_ch_nn : 0 ≤ c_ch
  hc_sum : (q_skip : ℝ) + (∑ i : Fin 9, c_ep i) + (∑ i : Fin 10, c_jit i) + c_ch
    ≤ (p.arqBatchCap : ℝ)
  -- Initial load split (`∑ A ≥ p.cacheCap + m.captureBuffer`)
  A_ep : Fin 9 → ℝ
  A_jit : Fin 10 → ℝ
  A_ch : ℝ
  hA_ep_nn : ∀ i, 0 ≤ A_ep i
  hA_jit_nn : ∀ i, 0 ≤ A_jit i
  hA_ch_nn : 0 ≤ A_ch
  hA_sum : ((p.cacheCap + m.captureBuffer : ℕ) : ℝ)
    ≤ (∑ i : Fin 9, A_ep i) + (∑ i : Fin 10, A_jit i) + A_ch

namespace Piece1Spec

variable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
variable {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
variable {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}

/-- Effective pre-`0` horizon (`K_start - 2`, covering `k ∈ Ico (-K_start) (-2)`). -/
def K_eff (p1 : Piece1Spec sp cp esp ps) : ℕ := p1.K_start - 2

/-- Extended pre-`0` cutoff `K_qloss := K_start + trigLagTicks pl + 1` passed to `QLoss`/`QRem`
and `GoodPiece1Calm`, eliminating the `nextGrid s ≤ z0 - K_qloss` disjunct for all `k ≥ -K_start`.
-/
def K_qloss (p1 : Piece1Spec sp cp esp ps) : ℕ := p1.K_start + trigLagTicks pl + 1

/-- Maximum number of pre-`0` ticks `k` overlapping a single negative pacing window `q`. -/
def M_w_pre (_p1 : Piece1Spec sp cp esp ps) : ℕ :=
  Nat.floor ((W_cd_pre m p + 2 * t34 m p + pl.D_rev) / pl.tickLo) + 1

/-- Maximum number of pre-`0` pacing windows `q < 0` overlapping a single tick `k`. -/
def M_q_per_k (_p1 : Piece1Spec sp cp esp ps) : ℕ :=
  Nat.floor ((W_cd_pre m p + 2 * t34 m p + pl.D_rev)
    / (Real.exp (-m.clockTolerance) * (3 * p.tick / 4))) + 1

/-- Number of post-`0` grid ticks covering all `q ∈ Ico 0 (qPostCount pl)` pacing windows. -/
def M_post_jit (_p1 : Piece1Spec sp cp esp ps) : ℕ :=
  pl.K_L + Nat.ceil (((pl.K_L : ℝ) * (Real.exp (2 * m.clockTolerance) * pl.tickHi - pl.tickLo)
    + Real.exp (2 * m.clockTolerance) * pl.D_rev + 2 * t34 m p) / pl.tickLo) + 1

/-- Effective U-slot backward lookback width `(trigLagTicks * tickHi + W_U)`. -/
def W_U_eff (_p1 : Piece1Spec sp cp esp ps) : ℝ := (trigLagTicks pl : ℝ) * pl.tickHi + W_U pl

/-- Post-`0` forward-episode backward lookback covering both `W_cd` and `epCleanTrig`. -/
def W_fwd_post (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (W_cd m p) (pl.tickHi + pl.D_trig + blkHi1 m)

/-- Post-`0` `hp0` backward lookback covering both `t34` and `epCleanTrig`. -/
def W_hp0_post (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (t34 m p) (pl.tickHi + pl.D_trig + blkHi1 m)

/-- Pre-`0` reverse-3 backward lookback. -/
def W_rev_pre (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (W_pre_lo sp + f.roundTrip m.sender j) (t34 m p + cp.B_st)

/-- Post-`0` `channelStorm` backward lookback covering `W_cd`, `t34 + B_st`, and `epCleanTrig`. -/
def W_cs_post (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (max (W_cd m p) (t34 m p + cp.B_st)) (pl.tickHi + pl.D_trig + blkHi1 m)

/-- Pre-`0` `hp1` backward lookback. -/
def W_hpj_pre (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (max ((trigLagTicks pl : ℝ) * pl.tickHi + pl.Δ) (W_pre_lo sp)) (t34 m p + cp.B_st)

/-- Post-`0` `hp1` backward lookback covering `Δ`, `t34 + B_st`, and `epCleanTrig`. -/
def W_hpj_post (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (max pl.Δ (t34 m p + cp.B_st)) (pl.tickHi + pl.D_trig + blkHi1 m)

/-- Pre-`0` pacing-window backward lookback covering `EvWPipe` and `EvTrigJit`. -/
def W_pipe_lo (_p1 : Piece1Spec sp cp esp ps) : ℝ :=
  max (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)

/-- Pre-`0` cooldown multiplier for `EvEbJit`. -/
def cdMult (_p1 : Piece1Spec sp cp esp ps) : ℕ := Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1

/-- Channel-storm forward shift `c0 = (1/2) * rtt(0, 0)`. -/
def c0Shift (_p1 : Piece1Spec sp cp esp ps) : ℝ := (1 / 2 : ℝ) * f.roundTrip m.sender m.sender

/-- Upper shift `C_hi` for each of the 9 episode coordinates (independent of `n`). -/
def epHiShift (_p1 : Piece1Spec sp cp esp ps) : Fin 9 → ℝ
  | ⟨0, _⟩ => pl.D_rev
  | ⟨1, _⟩ => pl.D_rev + sp.D_f
  | ⟨2, _⟩ => pl.D_rev
  | ⟨3, _⟩ => pl.D_rev
  | ⟨4, _⟩ => pl.D_rev + f.roundTrip m.sender m.sender + f.roundTrip j m.sender
  | ⟨5, _⟩ => max (pl.D_rev + pl.D_fwd) pl.tickHi
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => pl.D_rev + f.roundTrip m.sender m.sender
  | ⟨8, _⟩ => pl.D_rev + f.roundTrip m.sender m.sender

/-- Backward width `u_k - u_lo` for each of the 9 episode coordinates on `T_pre` (`n < K_start`). -/
def epLoPre (p1 : Piece1Spec sp cp esp ps) : Fin 9 → ℝ
  | ⟨0, _⟩ => W_pre_lo sp
  | ⟨1, _⟩ => W_pre_lo sp
  | ⟨2, _⟩ => W_pre_lo sp
  | ⟨3, _⟩ => W_pre_lo sp
  | ⟨4, _⟩ => p1.W_rev_pre
  | ⟨5, _⟩ => p1.W_hpj_pre
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => p1.W_rev_pre
  | ⟨8, _⟩ => p1.W_rev_pre

/-- Backward width `u_k - u_lo` for each of the 9 episode coordinates on `T_post`. -/
def epLoPost (p1 : Piece1Spec sp cp esp ps) : Fin 9 → ℝ
  | ⟨0, _⟩ => p1.W_hp0_post
  | ⟨1, _⟩ => p1.W_fwd_post
  | ⟨2, _⟩ => p1.W_fwd_post
  | ⟨3, _⟩ => p1.W_fwd_post
  | ⟨4, _⟩ => p1.W_cs_post
  | ⟨5, _⟩ => p1.W_hpj_post
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => t34 m p + cp.B_st
  | ⟨8, _⟩ => t34 m p + cp.B_st

/-- Scaled episode path for coordinate `i : Fin 9`:
`0 = hp0`, `1 = outF`, `2 = lpF`, `3 = ms0`, `4 = (1/α_cs)*cs`,
`5 = hp1`, `6 = outR`, `7 = (1/α_lpR)*lpR`, `8 = (1/α_ms1)*ms1`. -/
def epPath (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (d : Draw H R) : Time → ℝ :=
  match i with
  | ⟨0, _⟩ => d.hostPaused m.sender
  | ⟨1, _⟩ => d.outage m.sender j
  | ⟨2, _⟩ => d.linkPaused m.sender j
  | ⟨3, _⟩ => d.mediumStorm m.sender
  | ⟨4, _⟩ => if 0 < p1.α_cs then fun t => (1 / p1.α_cs) * d.channelStorm t else fun _ => 0
  | ⟨5, _⟩ => d.hostPaused j
  | ⟨6, _⟩ => d.outage j m.sender
  | ⟨7, _⟩ => if 0 < p1.α_lpR then fun t => (1 / p1.α_lpR) * d.linkPaused j m.sender t
              else fun _ => 0
  | ⟨8, _⟩ => if 0 < p1.α_ms1 then fun t => (1 / p1.α_ms1) * d.mediumStorm j t else fun _ => 0

/-- Lower window endpoint for episode coordinate `i : Fin 9` at index `n : ℕ`. -/
def epULo (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (b : ℕ) (d : Draw H R) (n : ℕ) : Time :=
  pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d
    - (if n < p1.K_start then p1.epLoPre i else p1.epLoPost i)

/-- Upper window endpoint for episode coordinate `i : Fin 9` at index `n : ℕ`. -/
def epUHi (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (b : ℕ) (d : Draw H R) (n : ℕ) : Time :=
  pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d + p1.epHiShift i

/-- Extra pre-`0` dirty-tick arrival weight `a_step` for episode coordinate `i : Fin 9`
(accounts for `QLoss(k+1) \ QLoss(k)` having at most `5` blocks via `EvBlockFwdLoss`/`EvHpjU`). -/
def epStepArr (_p1 : Piece1Spec sp cp esp ps) : Fin 9 → ℝ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => 0

/-- Lower window endpoint for redrawn-jitter sub-queue `q : Fin 10` at index `n : ℕ`:
`0 = txF_U`, `1 = txF_hi`, `2 = ownF_U`, `3 = ownF_hi`, `4 = rxJ_U`, `5 = rxJ_hi`,
`6 = rx0_diff`, `7 = rx0_pos`, `8 = txR_pos`, `9 = ownR_pos`. -/
def jitULo (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (b : ℕ) (d : Draw H R) (n : ℕ) : Time :=
  let uk := pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d
  match q with
  | ⟨0, _⟩ => uk - p1.W_U_eff
  | ⟨1, _⟩ => if n < p1.K_start then uk - p1.W_pipe_lo else uk
  | ⟨2, _⟩ => uk - p1.W_U_eff
  | ⟨3, _⟩ => if n < p1.K_start then uk - p1.W_pipe_lo else uk
  | ⟨4, _⟩ => uk - p1.W_U_eff
  | ⟨5, _⟩ => if n < p1.K_start then uk - p1.W_pipe_lo else uk
  | ⟨6, _⟩ => pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ) - 1) d
  | ⟨7, _⟩ => uk - 3 * pl.tickHi
  | ⟨8, _⟩ => uk - 3 * pl.tickHi
  | ⟨9, _⟩ => uk - 3 * pl.tickHi

/-- Upper window endpoint for redrawn-jitter sub-queue `q : Fin 10` at index `n : ℕ`. -/
def jitUHi (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (b : ℕ) (d : Draw H R) (n : ℕ) : Time :=
  let uk := pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d
  match q with
  | ⟨0, _⟩ => uk + pl.tickHi
  | ⟨1, _⟩ => uk + max (pl.D_rev + t34 m p) (pl.tickHi + t34 m p)
  | ⟨2, _⟩ => uk + pl.tickHi
  | ⟨3, _⟩ => uk + max (pl.D_rev + t34 m p) (pl.tickHi + t34 m p + sp.D_f)
  | ⟨4, _⟩ => uk + pl.tickHi
  | ⟨5, _⟩ => uk + max (pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe)
      (pl.tickHi + t34 m p + pl.D_fwd)
  | ⟨6, _⟩ => pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ) - 1) d + pl.D_rev
  | ⟨7, _⟩ => uk + pl.D_rev
  | ⟨8, _⟩ => uk
  | ⟨9, _⟩ => uk

/-- Jitter threshold `d_thr` for redrawn-jitter sub-queue `q : Fin 10`. -/
def jitThr (p1 : Piece1Spec sp cp esp ps) : Fin 10 → ℝ
  | ⟨0, _⟩ => p1.d_tx_U
  | ⟨1, _⟩ => p1.d_tx_hi
  | ⟨2, _⟩ => p1.d_own_U
  | ⟨3, _⟩ => p1.d_own_hi
  | ⟨4, _⟩ => p1.d_rx_U
  | ⟨5, _⟩ => p1.d_rx_hi
  | ⟨6, _⟩ => p1.d_rx_diff
  | ⟨7, _⟩ => p1.d_rx_pos
  | ⟨8, _⟩ => p1.x1_txR
  | ⟨9, _⟩ => p1.y3_ownR

/-- Redrawn count process `C` for jitter sub-queue `q : Fin 10`. -/
def jitCount (_p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (d : Draw H R) : Time → ℝ :=
  match q with
  | ⟨0, _⟩ | ⟨1, _⟩ => d.txJitterCount m.sender
  | ⟨2, _⟩ | ⟨3, _⟩ => d.jitterCount m.sender j
  | ⟨4, _⟩ | ⟨5, _⟩ => d.rxJitterCount j
  | ⟨6, _⟩ | ⟨7, _⟩ => d.rxJitterCount m.sender
  | ⟨8, _⟩ => d.txJitterCount j
  | ⟨9, _⟩ => d.jitterCount j m.sender

/-- Redrawn level array `L` for jitter sub-queue `q : Fin 10`. -/
def jitLevel (_p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (d : Draw H R) : ℤ → ℝ :=
  match q with
  | ⟨0, _⟩ | ⟨1, _⟩ => d.txJitterLevel m.sender
  | ⟨2, _⟩ | ⟨3, _⟩ => d.jitterLevel m.sender j
  | ⟨4, _⟩ | ⟨5, _⟩ => d.rxJitterLevel j
  | ⟨6, _⟩ | ⟨7, _⟩ => d.rxJitterLevel m.sender
  | ⟨8, _⟩ => d.txJitterLevel j
  | ⟨9, _⟩ => d.jitterLevel j m.sender

/-- Pre-`0` dirty-tick step arrival `a_step` for jitter sub-queue `q : Fin 10`. -/
def jitStepArr (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) : ℝ :=
  match q with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => 5
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => (p1.M_q_per_k * p.arqBatchCap : ℝ)
  | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => 0

/-- Pre-`0` Lindley penalty `B_j` for jitter sub-queue `q : Fin 10`. -/
def jitPreB (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) : ℝ :=
  match q with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => p1.c_jit q
  | _ => (p.arqBatchCap : ℝ)

/-- Post-`0` indicator count weight `w_post` for jitter sub-queue `q : Fin 10`. -/
def jitPostWt (_p1 : Piece1Spec sp cp esp ps) (q : Fin 10) : ℝ :=
  match q with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => 0
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => (2 * p.arqBatchCap : ℝ)
  | ⟨6, _⟩ => (p.arqBatchCap : ℝ)
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => (2 * p.arqBatchCap : ℝ)

/-- Measurable `valueAfter`-based clean-window predicate (agrees with `cleanPast` on every
right-continuous path). -/
def cleanPastM {ι : Type*} (X : Time → ℝ) (u_lo u_hi : ι → Time) (j : ι) : Prop :=
  backlogM X (u_lo j) = 0 ∧ valueAfter X (u_hi j) - valueAfter X (u_lo j) = 0

theorem cleanPastM_iff_cleanPast {ι : Type*} {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {u_lo u_hi : ι → Time} {j : ι} :
    cleanPastM X u_lo u_hi j ↔ cleanPast X u_lo u_hi j := by
  unfold cleanPastM cleanPast
  rw [valueAfter_eq (hright _), valueAfter_eq (hright _)]

/-- Episode-clean predicate `epClean` on `T_post` (`r : Fin pl.K_L`): conjunction of `cleanPastM`
for `hp0`, `outF`, `lpF`, `ms0`, `cs_sc`, and `hp1` at index `K_start + r.1`. -/
def p1EpClean (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (r : Fin pl.K_L) (d : Draw H R) : Prop :=
  cleanPastM (p1.epPath 0 d) (p1.epULo 0 b d) (p1.epUHi 0 b d) (p1.K_start + r.1)
    ∧ cleanPastM (p1.epPath 1 d) (p1.epULo 1 b d) (p1.epUHi 1 b d) (p1.K_start + r.1)
    ∧ cleanPastM (p1.epPath 2 d) (p1.epULo 2 b d) (p1.epUHi 2 b d) (p1.K_start + r.1)
    ∧ cleanPastM (p1.epPath 3 d) (p1.epULo 3 b d) (p1.epUHi 3 b d) (p1.K_start + r.1)
    ∧ cleanPastM (p1.epPath 4 d) (p1.epULo 4 b d) (p1.epUHi 4 b d) (p1.K_start + r.1)
    ∧ cleanPastM (p1.epPath 5 d) (p1.epULo 5 b d) (p1.epUHi 5 b d) (p1.K_start + r.1)

/-- Post-`0` `Q_pre + D_age + X_post` random variable for each episode coordinate `i : Fin 9`. -/
def epCoordZ (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (b : ℕ) (d : Draw H R) : ℝ := by
  classical
  let cl := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d)
  let Q := realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) cl
    (fun n => if cl n then 0 else p1.epStepArr i) p1.K_start
  let D_age := match i with
    | ⟨2, _⟩ => pureDelayAgeCard pl b (p1.epPath 2 d) 0 (readyAtM f b d) d
    | ⟨3, _⟩ => pureDelayAgeCard pl b (p1.epPath 3 d) 0 (readyAtM f b d) d
    | ⟨4, _⟩ => pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d
    | _ => 0
  let XP := (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
    fun n => ¬ cl n).card : ℝ)
  exact Q + D_age + XP

/-- Single redrawn-jitter sub-queue random variable `J_q` (`q : Fin 10`):
* `q ∈ {0, 2, 4}` (`U`-slot): pre-only `realLindley` on `[0, K_start)` (no post term).
* `q ∈ {1, 3, 5}` (`hi`): pre `[0, K_start)` + post `[K_start, K_start + M_post_jit)` with
  weight `2 * B`.
* `q = 6` (`rx0_diff`): pre `[0, K_start)` + post `[K_start, K_start + K_L)` with weight `B`.
* `q ∈ {7, 8, 9}` (`EvRevPos`): pre `[0, K_start - 3)` + post `[K_start - 3, K_start + K_L)`
  with weight `B`. -/
def jitSubZ (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (b : ℕ) (d : Draw H R) : ℝ := by
  classical
  let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
    (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
  let cl : ℕ → Prop := fun n => ¬ hit n
  match q with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
      (fun n => if cl n then 0 else p1.jitStepArr q) p1.K_start
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) p1.K_start
      + p1.jitPostWt q * (((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter
          hit).card : ℝ)
  | ⟨6, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) p1.K_start
      + p1.jitPostWt q * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter hit).card : ℝ)
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) (p1.K_start - 3)
      + p1.jitPostWt q * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter
          hit).card : ℝ)

omit [DecidableEq H] in
theorem K_eff_add_two (p1 : Piece1Spec sp cp esp ps) : p1.K_eff + 2 = p1.K_start := by
  unfold K_eff; have := p1.hK_ge; omega

omit [DecidableEq H] in
theorem c_ep_le_B (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) :
    p1.c_ep i ≤ (p.arqBatchCap : ℝ) := by
  have h1 : p1.c_ep i ≤ ∑ k : Fin 9, p1.c_ep k :=
    Finset.single_le_sum (fun k _ => p1.hc_ep_nn k) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ k : Fin 10, p1.c_jit k := Finset.sum_nonneg fun k _ => p1.hc_jit_nn k
  have h3 : (0 : ℝ) ≤ (p1.q_skip : ℝ) := Nat.cast_nonneg _
  linarith [p1.hc_sum, p1.hc_ch_nn]

omit [DecidableEq H] in
theorem c_jit_le_B (p1 : Piece1Spec sp cp esp ps) (i : Fin 10) :
    p1.c_jit i ≤ (p.arqBatchCap : ℝ) := by
  have h1 : p1.c_jit i ≤ ∑ k : Fin 10, p1.c_jit k :=
    Finset.single_le_sum (fun k _ => p1.hc_jit_nn k) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ k : Fin 9, p1.c_ep k := Finset.sum_nonneg fun k _ => p1.hc_ep_nn k
  have h3 : (0 : ℝ) ≤ (p1.q_skip : ℝ) := Nat.cast_nonneg _
  linarith [p1.hc_sum, p1.hc_ch_nn]

omit [DecidableEq H] in
theorem c_ch_le_B (p1 : Piece1Spec sp cp esp ps) : p1.c_ch ≤ (p.arqBatchCap : ℝ) := by
  have h1 : 0 ≤ ∑ k : Fin 9, p1.c_ep k := Finset.sum_nonneg fun k _ => p1.hc_ep_nn k
  have h2 : 0 ≤ ∑ k : Fin 10, p1.c_jit k := Finset.sum_nonneg fun k _ => p1.hc_jit_nn k
  have h3 : (0 : ℝ) ≤ (p1.q_skip : ℝ) := Nat.cast_nonneg _
  linarith [p1.hc_sum]

omit [DecidableEq H] in
theorem q_skip_le_B (p1 : Piece1Spec sp cp esp ps) :
    (p1.q_skip : ℝ) ≤ (p.arqBatchCap : ℝ) := by
  have h1 : 0 ≤ ∑ k : Fin 9, p1.c_ep k := Finset.sum_nonneg fun k _ => p1.hc_ep_nn k
  have h2 : 0 ≤ ∑ k : Fin 10, p1.c_jit k := Finset.sum_nonneg fun k _ => p1.hc_jit_nn k
  linarith [p1.hc_sum, p1.hc_ch_nn]

omit [DecidableEq H] in
theorem α_lpR_le_one (p1 : Piece1Spec sp cp esp ps) : p1.α_lpR ≤ 1 := by
  linarith [p1.hα_ms1_nn, p1.hα_cs_nn, p1.hα_sum]
omit [DecidableEq H] in
theorem α_ms1_le_one (p1 : Piece1Spec sp cp esp ps) : p1.α_ms1 ≤ 1 := by
  linarith [p1.hα_lpR_nn, p1.hα_cs_nn, p1.hα_sum]
omit [DecidableEq H] in
theorem α_cs_le_one (p1 : Piece1Spec sp cp esp ps) : p1.α_cs ≤ 1 := by
  linarith [p1.hα_lpR_nn, p1.hα_ms1_nn, p1.hα_sum]

end Piece1Spec

end Piece1SpecDef

/-! ## Section 2 — `handoverSent`, Pointwise Decompositions & Window Multiplicities -/

section PointwiseDecomp

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Any block `s` with `readyAtM f s d ≤ cap + pl.τ_can` and `backlogM hp0 (readyAtM f s d) = 0`
satisfies `CanSend` and hits `(handoverRule f p j s).firstAt`. -/
theorem canSend_and_handoverFirstAt_of_ready_not_hp0 [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {d : Draw H R} (hB : Builds m f d w)
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {s : ℕ}
    (hτ_cap : pl.τ_can < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo)
    (hready : readyAtM f s d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hhp0 : backlogM (d.hostPaused m.sender) (readyAtM f s d) = 0) :
    CanSend (ToldConfig.ofTold m) p w la j s
      ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
          (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t := by
  have hd := hR.regular
  have hsh := hR.shaped
  have hhand : w.source.handed s = readyAtM f s d := by
    rw [handed_eq_handedAtM hB su.hex hd hsh s]
    change readyAtM f s d + backlogM (d.hostPaused m.sender) (readyAtM f s d) = readyAtM f s d
    rw [hhp0, add_zero]
  have hkept : w.source.kept s = true := by
    rw [hB.toDevices.capture_kept s, hB.toDevices.capture_first,
      devices_capture_eq_captureAt hB.toDevices hd, hhand]
    have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
    have h1 : (s + 1) * m.devBlockSize none - 1 < (s + m.captureBuffer) * m.devBlockSize none := by
      have : (s + 1) * m.devBlockSize none ≤ (s + m.captureBuffer) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have hpos : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s) hbs
      omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
    have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
        ≤ (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hmul : (m.captureBuffer - 1) * m.devBlockSize none
          = (s + m.captureBuffer) * m.devBlockSize none - (s + 1) * m.devBlockSize none := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
    have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
        = Real.exp (-m.clockTolerance)
          * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
      unfold WifiArqPlan.blkLo; ring
    unfold Draw.captureAt at *; linarith
  have hcan : CanSend (ToldConfig.ofTold m) p w la j s :=
    canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept su.hmsg_fr su.hfr_fr su.hN_fr
  obtain ⟨n, l, _, _, _, _, hfat, -, -, -⟩ := handoverNumber_spec_cs hR su.hj_rem hcan
  exact ⟨hcan, toLex (n, l), hfat⟩

/-- Any `SendRule.firstAt` witness converts a predicate on `(pktJitter, dropped)` at `rule.number`
into `(rule.message ...).sentIn Set.univ A`. -/
theorem sendRule_sentIn_of_firstAt [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {la : ℕ+}
    {r : SendRule H R (Msg H R ℝ)} (hr : r.Decided) {d : Draw H R} {t : ℕ ×ₗ ℕ}
    (hfat : d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
    {A : Set (ℝ × Bool)}
    (hA : (d.pktJitter r.host r.dest
        (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d),
      d.dropped r.host r.dest
        (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)) ∈ A) :
    d ∈ (r.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la hr).sentIn
      Set.univ A := by
  have hnum : r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d
      = sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t d (r.host, r.dest) :=
    r.number_eq hfat
  refine ⟨t, trivial, hfat, ?_⟩
  change (d.pktJitter r.host r.dest (sentBefore _ m f la t d (r.host, r.dest)),
    d.dropped r.host r.dest (sentBefore _ m f la t d (r.host, r.dest))) ∈ A
  rw [← hnum]; exact hA

/-- Any `SendRule.slotFirstAt` witness converts a predicate on `(pktJitter, dropped)` at
`rule.slotNumber` into `(rule.slotMessage ...).sentIn Set.univ A`. -/
theorem sendRule_slotSentIn_of_slotFirstAt [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {la : ℕ+}
    {r : SendRule H R (Msg H R ℝ)} (hr : r.Decided) {slot : ℕ} {d : Draw H R} {t : ℕ ×ₗ ℕ}
    (hfat : d ∈ r.slotFirstAt slot (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
    {A : Set (ℝ × Bool)}
    (hA : (d.pktJitter r.host r.dest
        (r.slotNumber slot (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d),
      d.dropped r.host r.dest
        (r.slotNumber slot (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)) ∈ A) :
    d ∈ (r.slotMessage (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
      m f la hr slot).sentIn Set.univ A := by
  have hnum : r.slotNumber slot (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d
      = sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t d (r.host, r.dest) :=
    r.slotNumber_eq hfat
  refine ⟨t, trivial, hfat, ?_⟩
  change (d.pktJitter r.host r.dest (sentBefore _ m f la t d (r.host, r.dest)),
    d.dropped r.host r.dest (sentBefore _ m f la t d (r.host, r.dest))) ∈ A
  rw [← hnum]; exact hA

omit [DecidableEq H] in
/-- `realLindley` increases by at most `c` when stepping backward by 1 (`Q(n) ≤ Q(n + 1) + c`). -/
theorem realLindley_le_succ_add {A₀ c B : ℝ} {clean : ℕ → Prop} {X : ℕ → ℝ}
    (hc0 : 0 ≤ c) (hcB : c ≤ B) (hX : ∀ n, 0 ≤ X n) (n : ℕ) :
    realLindley A₀ c B clean X n ≤ realLindley A₀ c B clean X (n + 1) + c := by
  classical
  rw [realLindley]
  have h1 : realLindley A₀ c B clean X n - c
      ≤ max 0 (realLindley A₀ c B clean X n - if clean n then c else 0) := by
    by_cases h : clean n
    · rw [ite_eq_left h]; exact le_max_right _ _
    · rw [ite_eq_right h, sub_zero]
      exact (by linarith : realLindley A₀ c B clean X n - c ≤ realLindley A₀ c B clean X n).trans
        (le_max_right _ _)
  have h2 : 0 ≤ if clean n then 0 else B - c := by split_ifs <;> linarith
  linarith [hX n]

omit [DecidableEq H] in
/-- `realLindley` increases by at most `B` in 1 forward step (`Q(n + 1) ≤ Q(n) + B + X n`). -/
theorem realLindley_succ_le_add_B {A₀ c B : ℝ} {clean : ℕ → Prop} {X : ℕ → ℝ}
    (hc0 : 0 ≤ c) (hcB : c ≤ B) (hX : ∀ n, 0 ≤ X n) (n : ℕ) :
    realLindley A₀ c B clean X (n + 1) ≤ realLindley A₀ c B clean X n + B + X n := by
  classical
  rw [realLindley]
  have hQn := realLindley_nonneg A₀ c B hcB clean hX n
  by_cases h : clean n
  · rw [ite_eq_left h, ite_eq_left h, add_zero]
    have hmax : max 0 (realLindley A₀ c B clean X n - c) ≤ realLindley A₀ c B clean X n :=
      max_le hQn (by linarith)
    linarith
  · rw [ite_eq_right h, ite_eq_right h, sub_zero, max_eq_right hQn]
    linarith

/-- Pointwise `EvRevJitPre → EvRevPos` whenever `cp.B_rev_pos ≤ sp.D_rev_jit_pre`. -/
theorem evRevJitPre_imp_evRevPos {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    (hle : cp.B_rev_pos ≤ sp.D_rev_jit_pre) {la : ℕ+} {b : ℕ} {k : ℤ} {d : Draw H R}
    (h : EvRevJitPre sp la b k d) : EvRevPos cp la b k d := by
  obtain ⟨hfb, t_rx, h1, h2, hgt⟩ := h
  exact ⟨hfb, t_rx, h1, h2, lt_of_le_of_lt hle hgt⟩

omit [DecidableEq H] in
/-- Helper: `txJitter`, `jitter`, or `rxJitter` exceeding threshold at `t ∈ [a, b]` implies
`redrawnWindowHit`. -/
theorem redrawnWindowHit_of_tx {m : Told H R} {f : Member m} {d : Draw H R} (hsh : d.Shaped f)
    {h : H} {u_lo u_hi : ℕ → Time} {d_thr : ℝ} {i : ℕ} {t : Time}
    (ht1 : u_lo i ≤ t) (ht2 : t ≤ u_hi i) (hgt : d_thr < d.txJitter h t) :
    redrawnWindowHit (d.txJitterCount h) (d.txJitterLevel h) u_lo u_hi d_thr i :=
  redrawnWindowHit_of_exists (hsh.txJitterCount_monotone h) ⟨t, ht1, ht2, hgt⟩

omit [DecidableEq H] in
theorem redrawnWindowHit_of_own {m : Told H R} {f : Member m} {d : Draw H R} (hsh : d.Shaped f)
    {h₁ h₂ : H} {u_lo u_hi : ℕ → Time} {d_thr : ℝ} {i : ℕ} {t : Time}
    (ht1 : u_lo i ≤ t) (ht2 : t ≤ u_hi i) (hgt : d_thr < d.jitter h₁ h₂ t) :
    redrawnWindowHit (d.jitterCount h₁ h₂) (d.jitterLevel h₁ h₂) u_lo u_hi d_thr i :=
  redrawnWindowHit_of_exists (hsh.jitterCount_monotone h₁ h₂) ⟨t, ht1, ht2, hgt⟩

omit [DecidableEq H] in
theorem redrawnWindowHit_of_rx {m : Told H R} {f : Member m} {d : Draw H R} (hsh : d.Shaped f)
    {h : H} {u_lo u_hi : ℕ → Time} {d_thr : ℝ} {i : ℕ} {t : Time}
    (ht1 : u_lo i ≤ t) (ht2 : t ≤ u_hi i) (hgt : d_thr < d.rxJitter h t) :
    redrawnWindowHit (d.rxJitterCount h) (d.rxJitterLevel h) u_lo u_hi d_thr i :=
  redrawnWindowHit_of_exists (hsh.rxJitterCount_monotone h) ⟨t, ht1, ht2, hgt⟩

omit [DecidableEq H] in
/-- Pacing window `q < 0` overlaps at most `p1.M_w_pre` ticks `k ∈ Ico (-2 - m) (-2)`. -/
theorem pre_window_tick_overlap_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (htick : 0 < p.tick) {b : ℕ} {d : Draw H R} (hd : d.Regular f) {a c q : ℤ} :
    ((Finset.Ico a c).filter fun k =>
      pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev).card ≤ p1.M_w_pre := by
  let S := (Finset.Ico a c).filter fun k =>
    pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
      ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev
  change S.card ≤ p1.M_w_pre
  by_cases hne : S.Nonempty
  · set kmin := S.min' hne
    set kmax := S.max' hne
    have hmin_m := Finset.min'_mem S hne
    have hmax_m := Finset.max'_mem S hne
    have hlo_kmin := (Finset.mem_filter.1 hmin_m).2.2
    have hhi_kmax := (Finset.mem_filter.1 hmax_m).2.1
    have hle_k : kmin ≤ kmax := Finset.min'_le S kmax hmax_m
    have hdiff := (pl.gridTime_diff_bounds htick hd b hle_k).1
    have hsm_s : StrictMono (d.reading f m.sender) := fun a₁ a₂ hlt => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hlt.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hlt)]
    have hw_diff : tWHi pl b q d - tWLo pl b q d ≤ t34 m p := by
      have hws : wStart pl b q d ≤ wStop pl b q d := by
        unfold wStart wStop; push_cast; linarith
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender (t₁ := tWLo pl b q d)
        (t₂ := tWHi pl b q d) (by
          unfold tWLo tWHi; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]
          exact hsm_s.le_iff_le.1 (by rw [hd.reading_timeOf, hd.reading_timeOf]; exact hws))).1
      unfold tWLo tWHi at hclk
      rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd, hd.reading_timeOf, hd.reading_timeOf] at hclk
      have hgap : wStop pl b q d - wStart pl b q d = 3 * p.tick / 4 := by
        unfold wStop wStart; push_cast; ring
      rw [hgap] at hclk
      have hsc := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsc
      unfold t34 tWLo tWHi; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]; exact hsc
    have htk_pos : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
    have hspan : ((kmax - kmin : ℤ) : ℝ) * pl.tickLo ≤ W_cd_pre m p + 2 * t34 m p + pl.D_rev := by
      linarith
    have hnat_le : (kmax - kmin).toNat ≤ p1.M_w_pre - 1 := by
      have hdiv : ((kmax - kmin).toNat : ℝ)
          ≤ (W_cd_pre m p + 2 * t34 m p + pl.D_rev) / pl.tickLo := by
        rw [le_div_iff₀ htk_pos]
        have hcast : ((kmax - kmin).toNat : ℝ) = ((kmax - kmin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ kmax - kmin)
        rwa [hcast]
      have hfl := Nat.le_floor hdiv
      unfold Piece1Spec.M_w_pre; omega
    have hsub : S ⊆ Finset.Ico kmin (kmax + 1) := fun k hk =>
      Finset.mem_Ico.2 ⟨Finset.min'_le S k hk, by have := Finset.le_max' S k hk; omega⟩
    have hcard := (Finset.card_le_card hsub).trans (by rw [Int.card_Ico])
    have hM_pos : 1 ≤ p1.M_w_pre := by unfold Piece1Spec.M_w_pre; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

omit [DecidableEq H] in
/-- Every post-`0` pacing window `q ∈ Ico 0 (qPostCount pl)` has `tWLo q` inside
`[u_0, u_{M_post_jit})`, mapping to a unique `r(q) : Fin M_post_jit` with `u_{r(q)} ≤ tWLo q
< u_{r(q)+1}`, `tWHi q ≤ u_{r(q)} + pl.tickHi + t34 m p`, and at most `2` windows per `r`. -/
theorem post_window_map_card_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (htick : 0 < p.tick) {b : ℕ} {d : Draw H R} (hd : d.Regular f)
    {P_q : ℤ → Prop} {P_r : ℕ → Prop} [DecidablePred P_q] [DecidablePred P_r]
    (himp : ∀ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ), P_q q →
      ∀ r : Fin p1.M_post_jit,
        pl.gridTime b (r.1 : ℤ) d ≤ tWLo pl b q d →
        tWLo pl b q d < pl.gridTime b ((r.1 + 1 : ℕ) : ℤ) d →
        tWHi pl b q d ≤ pl.gridTime b (r.1 : ℤ) d + pl.tickHi + t34 m p → P_r r.1) :
    ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter P_q).card
      ≤ 2 * ((Finset.range p1.M_post_jit).filter P_r).card := by
  classical
  have htk_pos : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
  have ht34_lo_pos : 0 < Real.exp (-m.clockTolerance) * (3 * p.tick / 4) := by positivity
  have hsm_s : StrictMono (d.reading f m.sender) := fun a₁ a₂ hlt => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hlt.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hlt)]
  have htW0 : tWLo pl b 0 d = pl.gridTime b 0 d := by
    unfold tWLo wStart
    rw [Draw.timeOfM_eq hd, Draw.readingAtM_eq hd, Int.cast_zero, zero_mul, add_zero]
    exact hsm_s.injective (hd.reading_timeOf m.sender _)
  have htW_step_lo : ∀ q₁ q₂ : ℤ, q₁ ≤ q₂ →
      ((q₂ - q₁ : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * (3 * p.tick / 4))
        ≤ tWLo pl b q₂ d - tWLo pl b q₁ d := fun q₁ q₂ hle => by
    have hws : wStart pl b q₁ d ≤ wStart pl b q₂ d := by
      unfold wStart; have : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
      nlinarith
    have hle_t : tWLo pl b q₁ d ≤ tWLo pl b q₂ d := by
      unfold tWLo; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]
      exact hsm_s.le_iff_le.1 (by rw [hd.reading_timeOf, hd.reading_timeOf]; exact hws)
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).2
    unfold tWLo at hclk
    rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd, hd.reading_timeOf, hd.reading_timeOf] at hclk
    have hgap : wStart pl b q₂ d - wStart pl b q₁ d = ((q₂ - q₁ : ℤ) : ℝ) * (3 * p.tick / 4) := by
      unfold wStart; push_cast; ring
    rw [hgap] at hclk
    have hsc := mul_le_mul_of_nonneg_left hclk (Real.exp_pos (-m.clockTolerance)).le
    have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc (Real.exp (-m.clockTolerance)) (Real.exp m.clockTolerance), hexp, one_mul]
      at hsc
    unfold tWLo; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]; linarith
  have htW_step_hi : ∀ q₁ q₂ : ℤ, q₁ ≤ q₂ →
      tWLo pl b q₂ d - tWLo pl b q₁ d ≤ ((q₂ - q₁ : ℤ) : ℝ) * t34 m p := fun q₁ q₂ hle => by
    have hws : wStart pl b q₁ d ≤ wStart pl b q₂ d := by
      unfold wStart; have : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
      nlinarith
    have hle_t : tWLo pl b q₁ d ≤ tWLo pl b q₂ d := by
      unfold tWLo; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]
      exact hsm_s.le_iff_le.1 (by rw [hd.reading_timeOf, hd.reading_timeOf]; exact hws)
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).1
    unfold tWLo at hclk
    rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd, hd.reading_timeOf, hd.reading_timeOf] at hclk
    have hgap : wStart pl b q₂ d - wStart pl b q₁ d = ((q₂ - q₁ : ℤ) : ℝ) * (3 * p.tick / 4) := by
      unfold wStart; push_cast; ring
    rw [hgap] at hclk
    have hsc := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsc
    unfold t34 tWLo; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]; linarith
  have htW_lt_end : ∀ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
      tWLo pl b q d < pl.gridTime b (p1.M_post_jit : ℤ) d := by
    intro q hq
    obtain ⟨hq0, hqhi⟩ := Finset.mem_Ico.1 hq
    have h1 := htW_step_hi 0 q hq0
    rw [htW0, sub_zero] at h1
    have hq_le : (q : ℝ) ≤ ((qPostCount pl - 1 : ℕ) : ℝ) := by
      have hpos : 1 ≤ qPostCount pl := by unfold qPostCount; omega
      have : q ≤ (qPostCount pl - 1 : ℕ) := by omega
      exact_mod_cast this
    have hceil_lt : ((qPostCount pl - 1 : ℕ) : ℝ) * t34 m p
        < Real.exp (2 * m.clockTolerance) * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev)
          + 2 * t34 m p := by
      unfold qPostCount
      set x := Real.exp m.clockTolerance * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev) / (3 * p.tick / 4)
      have hx_nn : 0 ≤ x := by
        dsimp only [x]; have := pl.hD_rev
        have hth : 0 ≤ pl.tickHi := by unfold WifiArqPlan.tickHi; positivity
        positivity
      have hcl : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
      have hcast : ((Nat.ceil x + 2 - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) + 1 := by
        have : Nat.ceil x + 2 - 1 = Nat.ceil x + 1 := by omega
        rw [this]; push_cast; rfl
      rw [hcast]
      have ht34_pos : 0 < t34 m p := mul_pos (Real.exp_pos _) (by linarith)
      have hmul : x * t34 m p
          = Real.exp (2 * m.clockTolerance) * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev) := by
        dsimp only [x, t34]
        have h34 : (3 * p.tick / 4 : ℝ) ≠ 0 := by linarith
        have hexp : Real.exp m.clockTolerance * Real.exp m.clockTolerance
            = Real.exp (2 * m.clockTolerance) := by
          rw [← Real.exp_add]; congr 1; ring
        field_simp [h34]; rw [sq, hexp]; ring
      nlinarith
    have hstep_end := (pl.gridTime_diff_bounds htick hd b (k₁ := 0) (k₂ := p1.M_post_jit)
      (Nat.cast_nonneg _)).1
    rw [sub_zero, Int.cast_natCast] at hstep_end
    have hM_ge : Real.exp (2 * m.clockTolerance) * ((pl.K_L : ℝ) * pl.tickHi + pl.D_rev)
        + 2 * t34 m p ≤ (p1.M_post_jit : ℝ) * pl.tickLo := by
      unfold Piece1Spec.M_post_jit; push_cast
      have hcl := Nat.le_ceil
        (((pl.K_L : ℝ) * (Real.exp (2 * m.clockTolerance) * pl.tickHi - pl.tickLo)
          + Real.exp (2 * m.clockTolerance) * pl.D_rev + 2 * t34 m p) / pl.tickLo)
      have hmul := (div_le_iff₀ htk_pos).1 hcl
      nlinarith
    have ht34_nn : 0 ≤ t34 m p := (mul_pos (Real.exp_pos _) (by linarith)).le
    have hq_t34 : (q : ℝ) * t34 m p ≤ ((qPostCount pl - 1 : ℕ) : ℝ) * t34 m p :=
      mul_le_mul_of_nonneg_right hq_le ht34_nn
    linarith
  let S_q := (Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter P_q
  let S_r := (Finset.range p1.M_post_jit).filter P_r
  have hex_r : ∀ q ∈ S_q, ∃ r : Fin p1.M_post_jit,
      pl.gridTime b (r.1 : ℤ) d ≤ tWLo pl b q d
        ∧ tWLo pl b q d < pl.gridTime b ((r.1 + 1 : ℕ) : ℤ) d := by
    intro q hq
    have hqI := (Finset.mem_filter.1 hq).1
    have hq0 := (Finset.mem_Ico.1 hqI).1
    have hge0 : pl.gridTime b 0 d ≤ tWLo pl b q d := by
      have := htW_step_lo 0 q hq0; rw [htW0, sub_zero] at this
      have hnn : 0 ≤ (q : ℝ) * (Real.exp (-m.clockTolerance) * (3 * p.tick / 4)) :=
        mul_nonneg (by exact_mod_cast hq0) ht34_lo_pos.le
      linarith
    have hlt_M := htW_lt_end q hqI
    let T_r := (Finset.range p1.M_post_jit).filter fun r : ℕ =>
      pl.gridTime b (r : ℤ) d ≤ tWLo pl b q d
    have hTne : T_r.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
      unfold Piece1Spec.M_post_jit; omega), hge0⟩⟩
    let rmax := T_r.max' hTne
    have hrm_m := Finset.max'_mem T_r hTne
    have hrm_lt : rmax < p1.M_post_jit := Finset.mem_range.1 (Finset.mem_filter.1 hrm_m).1
    refine ⟨⟨rmax, hrm_lt⟩, (Finset.mem_filter.1 hrm_m).2, ?_⟩
    by_contra hge; push Not at hge
    by_cases hlt1 : rmax + 1 < p1.M_post_jit
    · have hle := Finset.le_max' T_r (rmax + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt1, hge⟩)
      omega
    · have heq : rmax + 1 = p1.M_post_jit := by omega
      rw [heq] at hge; linarith
  let rOf : ℤ → ℕ := fun q => if h : q ∈ S_q then (hex_r q h).choose.1 else 0
  have hrOf_mem : ∀ q ∈ S_q, rOf q ∈ S_r := fun q hq => by
    dsimp only [rOf]; rw [dite_eq_left hq]
    set r := (hex_r q hq).choose
    obtain ⟨hr1, hr2⟩ := (hex_r q hq).choose_spec
    have hstep := (pl.gridTime_diff_bounds htick hd b (k₁ := (r.1 : ℤ))
      (k₂ := ((r.1 + 1 : ℕ) : ℤ)) (by omega)).2
    have h1z : (((r.1 + 1 : ℕ) : ℤ) - (r.1 : ℤ) : ℝ) = 1 := by push_cast; ring
    have hstep' : pl.gridTime b ((r.1 + 1 : ℕ) : ℤ) d - pl.gridTime b (r.1 : ℤ) d ≤ pl.tickHi := by
      have : ((((r.1 + 1 : ℕ) : ℤ) - (r.1 : ℤ) : ℤ) : ℝ) = 1 := by push_cast; ring
      rwa [this, one_mul] at hstep
    have hwh : tWHi pl b q d - tWLo pl b q d ≤ t34 m p := by
      have h1 := htW_step_hi q (q + 1) (by omega)
      have h1z' : ((q + 1 - q : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [h1z', one_mul] at h1
      have heq_hi : tWHi pl b q d = tWLo pl b (q + 1) d := by
        unfold tWHi tWLo wStop wStart; rfl
      rwa [← heq_hi] at h1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 r.2,
      himp q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2 r hr1 hr2 (by linarith)⟩
  have hfiber : ∀ r ∈ S_r, (S_q.filter fun q => rOf q = r).card ≤ 2 := by
    intro r _
    let F_r := S_q.filter fun q => rOf q = r
    by_cases hne : F_r.Nonempty
    · set qmin := F_r.min' hne
      set qmax := F_r.max' hne
      have hmin_m := Finset.min'_mem F_r hne
      have hmax_m := Finset.max'_mem F_r hne
      have hqmin_S := (Finset.mem_filter.1 hmin_m).1
      have hqmax_S := (Finset.mem_filter.1 hmax_m).1
      have hrm1 := (Finset.mem_filter.1 hmin_m).2
      have hrm2 := (Finset.mem_filter.1 hmax_m).2
      have hsp1 := (hex_r qmin hqmin_S).choose_spec
      have hsp2 := (hex_r qmax hqmax_S).choose_spec
      have hr1_eq : (hex_r qmin hqmin_S).choose.1 = r := by
        dsimp only [rOf] at hrm1; rwa [dite_eq_left hqmin_S] at hrm1
      have hr2_eq : (hex_r qmax hqmax_S).choose.1 = r := by
        dsimp only [rOf] at hrm2; rwa [dite_eq_left hqmax_S] at hrm2
      rw [hr1_eq] at hsp1; rw [hr2_eq] at hsp2
      have hstep := (pl.gridTime_diff_bounds htick hd b (k₁ := (r : ℤ))
        (k₂ := ((r + 1 : ℕ) : ℤ)) (by omega)).2
      have hstep' : pl.gridTime b ((r + 1 : ℕ) : ℤ) d - pl.gridTime b (r : ℤ) d ≤ pl.tickHi := by
        have : ((((r + 1 : ℕ) : ℤ) - (r : ℤ) : ℤ) : ℝ) = 1 := by push_cast; ring
        rwa [this, one_mul] at hstep
      have hq_le : qmin ≤ qmax := Finset.min'_le F_r qmax hmax_m
      have hlo_d := htW_step_lo qmin qmax hq_le
      have hlt_diff : ((qmax - qmin : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * (3 * p.tick / 4))
          < pl.tickHi := by linarith
      have hdiff_lt2 : qmax - qmin < 2 := by
        by_contra hge2; push Not at hge2
        have h2r : (2 : ℝ) ≤ ((qmax - qmin : ℤ) : ℝ) := by exact_mod_cast hge2
        have h34_lt := pl.h34_lt_tick
        -- `Real.exp (-tol) * (3 * tick / 4) * 2 = 3/2 * exp(-tol) * tick > exp(tol) * tick`
        -- Wait: we only know `exp(tol) * 3/4 < exp(-tol)` (`h34_lt_tick`), so
        -- `exp(2*tol) < 4/3 < 3/2`, hence `tickHi < 2 * exp(-tol) * (3*tick/4)`!
        have hmul_34 : Real.exp m.clockTolerance * p.tick
            < 2 * (Real.exp (-m.clockTolerance) * (3 * p.tick / 4)) := by
          nlinarith [Real.exp_pos m.clockTolerance, Real.exp_pos (-m.clockTolerance)]
        unfold WifiArqPlan.tickHi at hlt_diff
        nlinarith
      have hsub : F_r ⊆ Finset.Ico qmin (qmax + 1) := fun q hq =>
        Finset.mem_Ico.2 ⟨Finset.min'_le F_r q hq, by have := Finset.le_max' F_r q hq; omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
    · dsimp only [F_r] at hne
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _
  calc S_q.card = ∑ r ∈ S_r, (S_q.filter fun q => rOf q = r).card :=
        Finset.card_eq_sum_card_fiberwise hrOf_mem
    _ ≤ ∑ _r ∈ S_r, 2 := Finset.sum_le_sum fun r hr => hfiber r hr
    _ = 2 * S_r.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end PointwiseDecomp

/-! ## Section 3 — Master Piece-1 Deterministic Decomposition (`piece1_det_split`) -/

section DetSplit

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Window index for unrolling `Q_ch` (`none` = post-only `m = 0`, `some none` = full-horizon
`init`, `some (some i)` = block `i : Fin nBlk_ch`). -/
abbrev ChWin (nBlk_ch : ℕ) := Option (Option (Fin nBlk_ch))

/-- Length parameter `m_hi` of a `Q_ch` window `w_ch`: `0` for `m = 0`, `K_eff` for `init`,
`blkHi_ch i` for block `i`. -/
def chWinHi {nBlk_ch : ℕ} (K_eff : ℕ) (blkHi_ch : Fin nBlk_ch → ℕ) : ChWin nBlk_ch → ℕ
  | none => 0
  | some none => K_eff
  | some (some i) => blkHi_ch i

/-- Drift credit `(m_lo - 1) * c_ch` (or `K_eff * c_ch - A_ch` for `init`) of a `Q_ch` window. -/
def chWinDrift {nBlk_ch : ℕ} (K_eff : ℕ) (c_ch A_ch : ℝ) (blkLo_ch : Fin nBlk_ch → ℕ) :
    ChWin nBlk_ch → ℝ
  | none => 0
  | some none => (K_eff : ℝ) * c_ch - A_ch
  | some (some i) => ((blkLo_ch i - 1 : ℕ) : ℝ) * c_ch

/-- Starting reverse-feedback offset `k_fb_lo` for a `Q_ch` window: `-3` for `m = 0`,
`-5 - m_hi` for `m_hi ≥ 1` (covers `Ico (k - 3) k` for `k ≥ -2 - m_hi` and `Ico (-3) K_L`). -/
def chWinFbLo {nBlk_ch : ℕ} (K_eff : ℕ) (blkHi_ch : Fin nBlk_ch → ℕ) (w : ChWin nBlk_ch) : ℤ :=
  match w with
  | none => -3
  | some _ => -5 - (chWinHi K_eff blkHi_ch w : ℤ)

/-- Number of reverse-feedback indices `M_d` in `Ico (chWinFbLo w) K_L`. -/
def chWinFbCount {nBlk_ch : ℕ} (K_eff K_L : ℕ) (blkHi_ch : Fin nBlk_ch → ℕ)
    (w : ChWin nBlk_ch) : ℕ :=
  match w with
  | none => K_L + 3
  | some _ => chWinHi K_eff blkHi_ch w + 5 + K_L

/-- Starting `q`-window for `olderNum` in `Q_ch` window `w`: `0` for `m = 0`,
`-qPreSlackCount pl (m_hi + 2)` for `m_hi ≥ 1`. -/
def chWinOlderLo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {nBlk_ch : ℕ} (K_eff : ℕ) (blkHi_ch : Fin nBlk_ch → ℕ)
    (w : ChWin nBlk_ch) : ℤ :=
  match w with
  | none => 0
  | some _ => -(qPreSlackCount pl (chWinHi K_eff blkHi_ch w + 2) : ℤ)

/-- Deterministic constant `detConst` in `piece1_det_split`:
`B` (`QInFlight 0`) `+ 5` (`QRem 0 - QRem (-2)`) `+ q_skip * (trigLagTicks + 2)` (`Q_low`)
`+ 2 * (∑ c_ep + ∑ c_jit)` (2-tick shift `K_eff → K_start`) `+ 3 * B` (1-tick shift
`K_eff → K_start - 3` on `J_7, J_8, J_9`). -/
def Piece1Spec.detConst {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) : ℝ :=
  (p.arqBatchCap : ℝ) + 5 + (p1.q_skip : ℝ) * ((trigLagTicks pl + 2 : ℕ) : ℝ)
    + 2 * ((∑ i : Fin 9, p1.c_ep i) + (∑ i : Fin 10, p1.c_jit i))
    + 3 * (p.arqBatchCap : ℝ)

/-- Unified `ChosenMessage` index type for the Binomial (`x`) component of a Piece-1 window `w_ch`:
* `Sum.inl k`: `preTrigOpt` at `k = -K_start + k.1` (`Fin K_start`, weight `B + 1`),
* `Sum.inr (Sum.inl (k', q'))`: `nonTrigSlotOpt` (`Fin (K_start + M_trig + 1) × Fin 5`, weight `1`),
* `Sum.inr (Sum.inr (Sum.inl (q_idx, l)))`: `olderSlot` (`Fin olderN × Fin B`, weight `M_w_pre` on
  `q < 0` and `1` on `q ≥ 0`),
* `Sum.inr (Sum.inr (Sum.inr c))`: `retxB` (`Fin (N_cd pl)`, weight `cdMult * B`). -/
abbrev P1XIdx {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (nPreQ : ℕ) :=
  Fin p1.K_start
    ⊕ (Fin (p1.K_start + p1.M_trig + 1) × Fin 5)
    ⊕ ((Fin (nPreQ + qPostCount pl) × Fin p.arqBatchCap) ⊕ Fin (N_cd pl))

/-- `ChosenMessage` family for the Binomial (`x`) component of Piece 1. -/
def Piece1Spec.xMsg [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (la : ℕ+) (b nPreQ : ℕ) :
    P1XIdx p1 nPreQ →
      ChosenMessage (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
  | .inl k =>
      let kz : ℤ := -(p1.K_start : ℤ) + (k.1 : ℤ)
      handoverOfOptMessage (m := m) (f := f) p la j
        (measurable_preTrigOpt pl b p1.K_start kz) (preTrigOpt_maskDraw pl b p1.K_start kz)
  | .inr (.inl (k', q')) =>
      let kz : ℤ := -(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + (k'.1 : ℤ)
      handoverOfOptMessage (m := m) (f := f) p la j
        (measurable_nonTrigSlotOpt pl b p1.K_start kz q')
        (nonTrigSlotOpt_maskDraw pl b p1.K_start kz q')
  | .inr (.inr (.inl (q_idx, l))) =>
      let qz : ℤ := -(nPreQ : ℤ) + (q_idx.1 : ℤ)
      (retxOlderRule p (ToldConfig.ofTold m).capBlock m.sender j b (wStart pl b qz)
        (wStop pl b qz)).slotMessage
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
        (retxOlderRule_decided p (ToldConfig.ofTold m).capBlock m.sender j b
          (measurable_wStart pl b qz) (measurable_wStop pl b qz)
          (wStart_maskDraw pl b qz) (wStop_maskDraw pl b qz)) l.1
  | .inr (.inr (.inr c)) =>
      (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b (cdStart pl b c.1)
        (cdStop pl b c.1)).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
        (retxBlockRule_decided p (ToldConfig.ofTold m).capBlock m.sender j b
          (measurable_cdStart pl b c.1) (measurable_cdStop pl b c.1)
          (cdStart_maskDraw pl b c.1) (cdStop_maskDraw pl b c.1))

/-- Bad `(pktJitter, dropped)` set `A_x` for each `u : P1XIdx p1 nPreQ`. -/
def Piece1Spec.xSet {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (nPreQ : ℕ) : P1XIdx p1 nPreQ → Set (ℝ × Bool)
  | .inl _ => {z | z.2 = true ∨ p1.d_pkt_U ≤ z.1}
  | .inr (.inl (_, q')) =>
      if p1.q_skip ≤ q'.1 then {z | z.2 = true ∨ p1.d_pkt_U ≤ z.1} else ∅
  | .inr (.inr (.inl (q_idx, _))) =>
      if q_idx.1 < nPreQ then {z | z.2 = true ∨ p1.d_pkt_pipe ≤ z.1}
      else {z | z.2 = true ∨ p1.d_pkt_post ≤ z.1}
  | .inr (.inr (.inr _)) => {z | z.2 = true ∨ cp.D_pkt_b ≤ z.1}

/-- Weight `a_x` for each `u : P1XIdx p1 nPreQ` in a `Q_ch` window `w_ch` (`m_hi = 0` zeros out
all pre-`0` trigger/slot terms; `m_hi ≥ 1` activates only the last `m_hi` pre-`0` triggers and
all `m_hi + M_trig + 1` slot ticks). -/
def Piece1Spec.xWt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (m_hi nPreQ : ℕ) : P1XIdx p1 nPreQ → ℝ
  | .inl k =>
      if m_hi = 0 then 0
      else if p1.K_eff - m_hi ≤ k.1 ∧ k.1 < p1.K_eff then (p.arqBatchCap + 1 : ℝ)
      else 0
  | .inr (.inl (k', q')) =>
      if m_hi = 0 then 0
      else if p1.q_skip ≤ q'.1 ∧ p1.K_eff - m_hi ≤ k'.1 then 1
      else 0
  | .inr (.inr (.inl (q_idx, _))) =>
      if q_idx.1 < nPreQ then (p1.M_w_pre : ℝ) else 1
  | .inr (.inr (.inr _)) => ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ)

/-- Reverse-diff Tier-1 threshold `thr1 k d` for `zMsg` at offset `k_lo + k.1`. -/
def Piece1Spec.revDiffThr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (k_lo : ℤ) {M_d : ℕ} (k : Fin M_d)
    (d : Draw H R) : ℝ :=
  (pl.tickLo - t34 m p - p1.d_rx_diff) - revDiffAB pl b (k_lo + (k.1 : ℤ) + 1) d

/-- Reverse-pos Tier-3 level selector `idx3 k d : Fin 3` (using `redrawnM` for measurability). -/
def Piece1Spec.revPosIdx {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (k_lo : ℤ) {M_d : ℕ} (k : Fin M_d)
    (d : Draw H R) : Fin 3 :=
  revPos3Idx p1.y1_ownR p1.y2_ownR
    (redrawnM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
      (pl.gridTime b (k_lo + (k.1 : ℤ)) d))

/-- Reverse-pos Tier-3 threshold table `g₃ : Fin 3 → ℝ`. -/
def Piece1Spec.revPosThr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) : Fin 3 → ℝ :=
  revPos3Thr (cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y1_ownR)
    (cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y2_ownR)
    (cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y3_ownR)

theorem Piece1Spec.measurable_revDiffThr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (k_lo : ℤ) {M_d : ℕ} (k : Fin M_d) :
    Measurable (p1.revDiffThr b k_lo k) :=
  measurable_const.sub (measurable_revDiffAB pl b _)

theorem Piece1Spec.revDiffThr_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (k_lo : ℤ) {M_d : ℕ} (k : Fin M_d) :
    MaskInvariantFun (p1.revDiffThr b k_lo k) := fun c d => by
  unfold Piece1Spec.revDiffThr; rw [revDiffAB_maskDraw]

omit [DecidableEq H] in
theorem Piece1Spec.measurable_revPosIdx {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (k_lo : ℤ) {M_d : ℕ} (k : Fin M_d) :
    Measurable (p1.revPosIdx b k_lo k) := by
  have hrm : Measurable fun d : Draw H R =>
      redrawnM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
        (pl.gridTime b (k_lo + (k.1 : ℤ)) d) :=
    measurable_redrawnM_comp
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount))
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
      (pl.measurable_gridTime b _)
  unfold Piece1Spec.revPosIdx revPos3Idx
  exact Measurable.ite (measurableSet_le hrm measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hrm measurable_const) measurable_const measurable_const)

theorem Piece1Spec.revPosIdx_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (k_lo : ℤ) {M_d : ℕ} (k : Fin M_d) :
    MaskInvariantFun (p1.revPosIdx b k_lo k) := fun c d => by
  have hgt : pl.gridTime b (k_lo + (k.1 : ℤ)) (maskDraw c d)
      = pl.gridTime b (k_lo + (k.1 : ℤ)) d := by
    rw [← pl.gridTime_keepDraw_clockSplit, keepDraw_clockSplit_maskDraw,
      pl.gridTime_keepDraw_clockSplit]
  unfold Piece1Spec.revPosIdx; rw [hgt]; rfl

omit [DecidableEq H] in
theorem Piece1Spec.revPosThr_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (s : Fin 3) : 0 ≤ p1.revPosThr s := by
  fin_cases s <;> dsimp only [Piece1Spec.revPosThr, revPos3Thr] <;>
    linarith [p1.hpos_bud, p1.hy12, p1.hy23]

/-- Reverse-feedback `ChosenMessage` family `z : Fin M_d → ChosenMessage` starting at offset
`k_lo : ℤ`. -/
def Piece1Spec.zMsg [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (_p1 : Piece1Spec sp cp esp ps) (la : ℕ+) (b : ℕ) (k_lo : ℤ) (M_d : ℕ) (k : Fin M_d) :
    ChosenMessage (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la) :=
  (gridFbRule (m := m) p j (fun d => pl.z0 b d + (k_lo + (k.1 : ℤ)))).message
    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
    (gridFbRule_decided (m := m) p j ((pl.measurable_z0 b).add_const (k_lo + (k.1 : ℤ)))
      (fun _ _ => by simp [pl.z0_maskDraw]))

omit [DecidableEq H] in
theorem Piece1Spec.measurableSet_xSet {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (nPreQ : ℕ) (u : P1XIdx p1 nPreQ) :
    MeasurableSet (p1.xSet nPreQ u) := by
  have hm_thr : ∀ t : ℝ, MeasurableSet {z : ℝ × Bool | z.2 = true ∨ t ≤ z.1} := fun t =>
    (measurable_snd (measurableSet_singleton true)).union
      (measurableSet_Ici.preimage measurable_fst)
  rcases u with k | ⟨k', q'⟩ | ⟨q_idx, l⟩ | c
  · exact hm_thr _
  · dsimp only [Piece1Spec.xSet]; split_ifs
    · exact hm_thr _
    · exact MeasurableSet.empty
  · dsimp only [Piece1Spec.xSet]; split_ifs <;> exact hm_thr _
  · exact hm_thr _

omit [DecidableEq H] in
theorem Piece1Spec.xWt_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (m_hi nPreQ : ℕ) (u : P1XIdx p1 nPreQ) :
    0 ≤ p1.xWt m_hi nPreQ u := by
  rcases u with k | ⟨k', q'⟩ | ⟨q_idx, l⟩ | c
  · dsimp only [Piece1Spec.xWt]; split_ifs <;> positivity
  · dsimp only [Piece1Spec.xWt]; split_ifs <;> positivity
  · dsimp only [Piece1Spec.xWt]; split_ifs <;> positivity
  · dsimp only [Piece1Spec.xWt]; exact Nat.cast_nonneg _

omit [DecidableEq H] in
theorem Piece1Spec.p1EpClean_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (r : Fin pl.K_L) :
    MeasurableSet {d | p1.p1EpClean b r d} := by
  have hm_ep : ∀ i : Fin 9, Measurable (fun d : Draw H R => p1.epPath i d) := fun i => by
    fin_cases i
    · exact (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
    · exact (measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_outage)
    · exact (measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
    · exact (measurable_pi_apply m.sender).comp measurable_draw_mediumStorm
    · dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          ((measurable_pi_apply t).comp measurable_draw_channelStorm)
      · exact measurable_const
    · exact (measurable_pi_apply j).comp measurable_draw_hostPaused
    · exact (measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_outage)
    · dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          ((measurable_pi_apply t).comp ((measurable_pi_apply m.sender).comp
            ((measurable_pi_apply j).comp measurable_draw_linkPaused)))
      · exact measurable_const
    · dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          ((measurable_pi_apply t).comp ((measurable_pi_apply j).comp measurable_draw_mediumStorm))
      · exact measurable_const
  have hm_clean : ∀ i : Fin 9, MeasurableSet
      {d | cleanPastM (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) (p1.K_start + r.1)} := by
    intro i
    have hu_lo : Measurable fun d : Draw H R => p1.epULo i b d (p1.K_start + r.1) :=
      (pl.measurable_gridTime b _).sub measurable_const
    have hu_hi : Measurable fun d : Draw H R => p1.epUHi i b d (p1.K_start + r.1) :=
      (pl.measurable_gridTime b _).add measurable_const
    have hbl : Measurable fun d : Draw H R =>
        backlogM (p1.epPath i d) (p1.epULo i b d (p1.K_start + r.1)) :=
      measurable_backlogM_comp (hm_ep i) hu_lo
    have hinc : Measurable fun d : Draw H R =>
        valueAfter (p1.epPath i d) (p1.epUHi i b d (p1.K_start + r.1))
          - valueAfter (p1.epPath i d) (p1.epULo i b d (p1.K_start + r.1)) :=
      (measurable_valueAfter_comp (hm_ep i) hu_hi).sub
        (measurable_valueAfter_comp (hm_ep i) hu_lo)
    exact (measurableSet_eq_fun hbl measurable_const).inter
      (measurableSet_eq_fun hinc measurable_const)
  exact (hm_clean 0).inter ((hm_clean 1).inter ((hm_clean 2).inter
    ((hm_clean 3).inter ((hm_clean 4).inter (hm_clean 5)))))

theorem Piece1Spec.p1EpClean_maskInvariant {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (r : Fin pl.K_L) :
    MaskInvariant {d | p1.p1EpClean b r d} := by
  refine ⟨p1.p1EpClean_measurable b r, fun c d => ?_⟩
  have hgt : ∀ k : ℤ, pl.gridTime b k (maskDraw c d) = pl.gridTime b k d := fun k => by
    rw [← pl.gridTime_keepDraw_clockSplit b k (maskDraw c d), keepDraw_clockSplit_maskDraw,
      pl.gridTime_keepDraw_clockSplit]
  have hep : ∀ i : Fin 9, p1.epPath i (maskDraw c d) = p1.epPath i d := fun i => by
    fin_cases i <;> rfl
  have hulo : ∀ i : Fin 9, p1.epULo i b (maskDraw c d) (p1.K_start + r.1)
      = p1.epULo i b d (p1.K_start + r.1) := fun i => by
    unfold Piece1Spec.epULo; rw [hgt]
  have huhi : ∀ i : Fin 9, p1.epUHi i b (maskDraw c d) (p1.K_start + r.1)
      = p1.epUHi i b d (p1.K_start + r.1) := fun i => by
    unfold Piece1Spec.epUHi; rw [hgt]
  simp only [Set.mem_ofPred_eq, Piece1Spec.p1EpClean, cleanPastM, hep, hulo, huhi]

/-- Exact 3-tier `ChosenMessage` RHS sum for a `Q_ch` window `(m_hi, nPreQ, k_lo, M_d, a₃)`. -/
def Piece1Spec.chSum [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (la : ℕ+) (b m_hi nPreQ : ℕ) (k_lo : ℤ) (M_d : ℕ) (a₃ : ℝ)
    (d : Draw H R) : ℝ := by
  classical
  exact (∑ u : P1XIdx p1 nPreQ,
      if d ∈ (p1.xMsg la b nPreQ u).sentIn Set.univ (p1.xSet nPreQ u)
      then p1.xWt m_hi nPreQ u else 0)
    + (cleanTrigCount pl la b (p1.p1EpClean_measurable b) (p1.p1EpClean_maskInvariant b)
        {z | z.2 = true ∨ p1.D_pkt_tr < z.1} d : ℝ) * (p.arqBatchCap : ℝ)
    + ∑ k : Fin M_d,
        if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
            {u : ℝ × Bool | p1.revPosThr (p1.revPosIdx b k_lo k d) ≤ u.1}
        then a₃
        else if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ {u : ℝ × Bool | u.2 = true}
        then (2 * p.arqBatchCap : ℝ)
        else if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
            {u : ℝ × Bool | max 0 (p1.revDiffThr b k_lo k d) ≤ u.1}
        then (p.arqBatchCap : ℝ) else 0

theorem Piece1Spec.p1EpClean_imp_epCleanTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (htick : 0 < p.tick) {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (htame_cs_s : 0 < p1.α_cs → GenerativeWorld.Tame fun t => (1 / p1.α_cs) * d.channelStorm t)
    (hcs_flat : p1.α_cs = 0 → ∀ t, d.channelStorm t = 0)
    (r : Fin pl.K_L) (h : p1.p1EpClean b r d) :
    epCleanTrig pl b r d := by
  obtain ⟨h0m, h1m, h2m, h3m, h4m, h5m⟩ := h
  have h0 := (cleanPastM_iff_cleanPast (hsh.hostPaused_right m.sender)).1 h0m
  have h1 := (cleanPastM_iff_cleanPast (hsh.outage_right m.sender j)).1 h1m
  have h2 := (cleanPastM_iff_cleanPast (hsh.linkPaused_right m.sender j)).1 h2m
  have h3 := (cleanPastM_iff_cleanPast (hsh.mediumStorm_right m.sender)).1 h3m
  have h5 := (cleanPastM_iff_cleanPast (hsh.hostPaused_right j)).1 h5m
  have hn_ge : ¬ (p1.K_start + r.1 < p1.K_start) := by omega
  have hk_eq : -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) = (r.1 : ℤ) := by push_cast; ring
  have hstep := (pl.gridTime_diff_bounds htick hd b (k₁ := (r.1 : ℤ) - 1) (k₂ := (r.1 : ℤ))
    (by omega)).2
  have h1z : (((r.1 : ℤ) - ((r.1 : ℤ) - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [h1z, one_mul] at hstep
  have hle_u : pl.gridTime b ((r.1 : ℤ) - 1) d ≤ pl.gridTime b (r.1 : ℤ) d := by
    have hlo := (pl.gridTime_diff_bounds htick hd b (k₁ := (r.1 : ℤ) - 1) (k₂ := (r.1 : ℤ))
      (by omega)).1
    rw [h1z, one_mul] at hlo
    unfold WifiArqPlan.tickLo at hlo
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) htick]
  have hcs_zero : ∀ t, pl.gridTime b (r.1 : ℤ) d - p1.W_cs_post ≤ t →
      t ≤ pl.gridTime b (r.1 : ℤ) d + pl.D_rev + f.roundTrip m.sender m.sender
          + f.roundTrip j m.sender →
      backlogM d.channelStorm t = 0 := fun t ht1 ht2 => by
    by_cases hα : 0 < p1.α_cs
    · have hm_s : Monotone (fun u => (1 / p1.α_cs) * d.channelStorm u) := fun a b hab =>
        mul_le_mul_of_nonneg_left (hsh.channelStorm_monotone hab) (one_div_nonneg.2 hα.le)
      have hrc_s : ∀ u, ContinuousWithinAt (fun v => (1 / p1.α_cs) * d.channelStorm v)
          (Set.Ici u) u := fun u => continuousWithinAt_const.mul (hsh.channelStorm_right u)
      have hcl : cleanPast (fun u => (1 / p1.α_cs) * d.channelStorm u)
          (p1.epULo 4 b d) (p1.epUHi 4 b d) (p1.K_start + r.1) :=
        (cleanPastM_iff_cleanPast hrc_s).1 (by
          simpa only [Piece1Spec.epPath, hα, ↓reduceIte] using h4m)
      have hbl_s := cleanPast_imp_backlogM_eq_zero hm_s hrc_s hcl (t := t)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPost; rw [ite_eq_right hn_ge, hk_eq]; exact ht1)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only; linarith)
      exact backlogM_eq_zero_of_scale_eq_zero hsh.channelStorm_monotone hsh.channelStorm_right
        htame_cs hα p1.α_cs_le_one (htame_cs_s hα) hbl_s
    · have hα0 : p1.α_cs = 0 := le_antisymm (not_lt.1 hα) p1.hα_cs_nn
      have hflat := hcs_flat hα0
      have heq : d.channelStorm = fun _ => 0 := funext hflat
      rw [heq]
      have hrc0 : ∀ u, ContinuousWithinAt (fun _ : Time => (0 : ℝ)) (Set.Ici u) u :=
        fun _ => continuousWithinAt_const
      refine le_antisymm ?_ (backlogM_nonneg hrc0 t)
      rw [backlogM_eq_iSup hrc0]
      exact ciSup_le fun u => by simp; exact_mod_cast u.2
  have hsp0 : d.split m.sender m.sender = 1 / 2 := by linarith [hsh.split_swap m.sender m.sender]
  have hW0_ge : pl.tickHi + pl.D_trig + blkHi1 m ≤ p1.W_hp0_post := le_max_right _ _
  have hWf_ge : pl.tickHi + pl.D_trig + blkHi1 m ≤ p1.W_fwd_post := le_max_right _ _
  have hWcs_ge : pl.tickHi + pl.D_trig + blkHi1 m ≤ p1.W_cs_post := le_max_right _ _
  have hWh_ge : pl.tickHi + pl.D_trig + blkHi1 m ≤ p1.W_hpj_post := le_max_right _ _
  refine ⟨fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
  · have ht_lo : pl.gridTime b (r.1 : ℤ) d - (pl.tickHi + pl.D_trig + blkHi1 m) ≤ t := by linarith
    have ht_hi : t ≤ pl.gridTime b (r.1 : ℤ) d + pl.D_rev := by
      linarith [p1.hτ_trig, pl.hD_rev]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone m.sender)
        (hsh.hostPaused_right m.sender) h0
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPost; rw [ite_eq_right hn_ge, hk_eq]; linarith)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; exact ht_hi)
    · exact cleanPast_imp_backlogM_eq_zero (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j) h2
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPost; rw [ite_eq_right hn_ge, hk_eq]; linarith)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; exact ht_hi)
    · exact cleanPast_imp_backlogM_eq_zero (hsh.mediumStorm_monotone m.sender)
        (hsh.mediumStorm_right m.sender) h3
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPost; rw [ite_eq_right hn_ge, hk_eq]; linarith)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; exact ht_hi)
    · exact cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone m.sender j)
        (hsh.outage_right m.sender j) h1
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPost; rw [ite_eq_right hn_ge, hk_eq]; linarith)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; linarith [sp.hD_f_nn])
    · rw [hsp0]
      exact hcs_zero _ (by linarith [(f.roundTrip_pos m.sender m.sender).le])
        (by linarith [(f.roundTrip_pos m.sender m.sender).le, (f.roundTrip_pos j m.sender).le])
  · exact cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) h5
      (by unfold Piece1Spec.epULo Piece1Spec.epLoPost; rw [ite_eq_right hn_ge, hk_eq]; linarith)
      (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]
          linarith [pl.hD_rev, pl.hD_fwd, le_max_left (pl.D_rev + pl.D_fwd) pl.tickHi])

/-- Almost-sure path tameness and rate-0 flatness bundle required by `piece1_det_split`. -/
structure Piece1Tame {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (d : Draw H R) : Prop where
  tame_rev3 : GenerativeWorld.Tame (X_rev3 f j d)
  tame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender)
  tame_cs : GenerativeWorld.Tame d.channelStorm
  tame_cs_s : 0 < p1.α_cs → GenerativeWorld.Tame fun t => (1 / p1.α_cs) * d.channelStorm t
  tame_lpR_s : 0 < p1.α_lpR →
    GenerativeWorld.Tame fun t => (1 / p1.α_lpR) * d.linkPaused j m.sender t
  tame_ms1_s : 0 < p1.α_ms1 → GenerativeWorld.Tame fun t => (1 / p1.α_ms1) * d.mediumStorm j t
  flat_cs : p1.α_cs = 0 → ∀ t, d.channelStorm t = 0
  flat_lpR : p1.α_lpR = 0 → ∀ t, d.linkPaused j m.sender t = 0
  flat_ms1 : p1.α_ms1 = 0 → ∀ t, d.mediumStorm j t = 0

omit [DecidableEq H] in
/-- A `realLindley` queue with `clean = True` and arrivals `if hit n then a else 0` is bounded by
`realLindley` with `B = c`, `clean = ¬ hit`, and the same arrivals on dirty steps. -/
theorem realLindley_true_le_selfB {A₀ c B a : ℝ} (hc0 : 0 ≤ c) (hcB : c ≤ B) (ha : 0 ≤ a)
    (hit : ℕ → Prop) : ∀ N : ℕ,
    realLindley A₀ c B (fun _ => True) (fun n => by classical exact if hit n then a else 0) N
      ≤ realLindley A₀ c c (fun n => ¬ hit n)
          (fun n => by classical exact if ¬ hit n then 0 else a) N
  | 0 => le_rfl
  | n + 1 => by
    classical
    have ih := realLindley_true_le_selfB (A₀ := A₀) (B := B) hc0 hcB ha hit n
    have hnn2 := realLindley_nonneg A₀ c c le_rfl (fun m => ¬ hit m)
      (X := fun m => if ¬ hit m then 0 else a) (fun m => by split_ifs <;> linarith) n
    rw [realLindley, realLindley]
    by_cases h : hit n
    · simp only [↓reduceIte, h, not_true_eq_false, sub_zero, sub_self, add_zero,
        max_eq_right hnn2]
      have hmax : max 0 (realLindley A₀ c B (fun _ => True) (fun m => if hit m then a else 0) n - c)
          ≤ realLindley A₀ c c (fun m => ¬ hit m) (fun m => if ¬ hit m then 0 else a) n :=
        max_le hnn2 (by linarith)
      linarith
    · simp only [↓reduceIte, h, not_false_eq_true, add_zero]
      exact max_le_max_left 0 (sub_le_sub_right ih c)

omit [DecidableEq H] in
/-- At most `p1.M_q_per_k` negative pacing windows `q` overlap a single tick `k`. -/
theorem pre_tick_window_overlap_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (htick : 0 < p.tick) {b : ℕ} {d : Draw H R} (hd : d.Regular f) {a c k : ℤ} :
    ((Finset.Ico a c).filter fun q =>
      pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev).card ≤ p1.M_q_per_k := by
  let S := (Finset.Ico a c).filter fun q =>
    pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
      ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev
  change S.card ≤ p1.M_q_per_k
  by_cases hne : S.Nonempty
  · set qmin := S.min' hne
    set qmax := S.max' hne
    have hmin_m := Finset.min'_mem S hne
    have hmax_m := Finset.max'_mem S hne
    have hhi_qmin := (Finset.mem_filter.1 hmin_m).2.1
    have hlo_qmax := (Finset.mem_filter.1 hmax_m).2.2
    have hle_q : qmin ≤ qmax := Finset.min'_le S qmax hmax_m
    have hsm_s : StrictMono (d.reading f m.sender) := fun a₁ a₂ hlt => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hlt.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hlt)]
    have hw_diff : tWHi pl b qmin d - tWLo pl b qmin d ≤ t34 m p := by
      have hws : wStart pl b qmin d ≤ wStop pl b qmin d := by
        unfold wStart wStop; push_cast; linarith
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender (t₁ := tWLo pl b qmin d)
        (t₂ := tWHi pl b qmin d) (by
          unfold tWLo tWHi; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]
          exact hsm_s.le_iff_le.1 (by rw [hd.reading_timeOf, hd.reading_timeOf]; exact hws))).1
      unfold tWLo tWHi at hclk
      rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd, hd.reading_timeOf, hd.reading_timeOf] at hclk
      have hgap : wStop pl b qmin d - wStart pl b qmin d = 3 * p.tick / 4 := by
        unfold wStop wStart; push_cast; ring
      rw [hgap] at hclk
      have hsc := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsc
      unfold t34 tWLo tWHi; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]; exact hsc
    have hstep_lo : ((qmax - qmin : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * (3 * p.tick / 4))
        ≤ tWLo pl b qmax d - tWLo pl b qmin d := by
      have hws : wStart pl b qmin d ≤ wStart pl b qmax d := by
        unfold wStart; have : (qmin : ℝ) ≤ (qmax : ℝ) := by exact_mod_cast hle_q
        nlinarith
      have hle_t : tWLo pl b qmin d ≤ tWLo pl b qmax d := by
        unfold tWLo; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]
        exact hsm_s.le_iff_le.1 (by rw [hd.reading_timeOf, hd.reading_timeOf]; exact hws)
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).2
      unfold tWLo at hclk
      rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd, hd.reading_timeOf, hd.reading_timeOf] at hclk
      have hgap : wStart pl b qmax d - wStart pl b qmin d
          = ((qmax - qmin : ℤ) : ℝ) * (3 * p.tick / 4) := by
        unfold wStart; push_cast; ring
      rw [hgap] at hclk
      have hsc := mul_le_mul_of_nonneg_left hclk (Real.exp_pos (-m.clockTolerance)).le
      have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← mul_assoc (Real.exp (-m.clockTolerance)) (Real.exp m.clockTolerance), hexp, one_mul]
        at hsc
      unfold tWLo; rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]; linarith
    have ht34_pos : 0 < Real.exp (-m.clockTolerance) * (3 * p.tick / 4) := by positivity
    have hspan : ((qmax - qmin : ℤ) : ℝ) * (Real.exp (-m.clockTolerance) * (3 * p.tick / 4))
        ≤ W_cd_pre m p + 2 * t34 m p + pl.D_rev := by linarith
    have hnat_le : (qmax - qmin).toNat ≤ p1.M_q_per_k - 1 := by
      have hdiv : ((qmax - qmin).toNat : ℝ)
          ≤ (W_cd_pre m p + 2 * t34 m p + pl.D_rev)
            / (Real.exp (-m.clockTolerance) * (3 * p.tick / 4)) := by
        rw [le_div_iff₀ ht34_pos]
        have hcast : ((qmax - qmin).toNat : ℝ) = ((qmax - qmin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ qmax - qmin)
        rwa [hcast]
      have hfl := Nat.le_floor hdiv
      unfold Piece1Spec.M_q_per_k; omega
    have hsub : S ⊆ Finset.Ico qmin (qmax + 1) := fun q hq =>
      Finset.mem_Ico.2 ⟨Finset.min'_le S q hq, by have := Finset.le_max' S q hq; omega⟩
    have hcard := (Finset.card_le_card hsub).trans (by rw [Int.card_Ico])
    have hM_pos : 1 ≤ p1.M_q_per_k := by unfold Piece1Spec.M_q_per_k; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

/-- `cleanPast` on `epPath 4` (`cs_sc`) implies `backlogM d.channelStorm t = 0` on
`[epULo 4 b d n, epUHi 4 b d n]`. -/
theorem Piece1Spec.cs_backlogM_eq_zero_of_cleanPast {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl}
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {b n : ℕ} {d : Draw H R} (hsh : d.Shaped f)
    (ht : Piece1Tame p1 d)
    (hcl : cleanPast (p1.epPath 4 d) (p1.epULo 4 b d) (p1.epUHi 4 b d) n)
    {t : Time} (ht1 : p1.epULo 4 b d n ≤ t) (ht2 : t ≤ p1.epUHi 4 b d n) :
    backlogM d.channelStorm t = 0 := by
  by_cases hα : 0 < p1.α_cs
  · have hm_s : Monotone (fun u => (1 / p1.α_cs) * d.channelStorm u) := fun a c hac =>
      mul_le_mul_of_nonneg_left (hsh.channelStorm_monotone hac) (one_div_nonneg.2 hα.le)
    have hrc_s : ∀ u, ContinuousWithinAt (fun v => (1 / p1.α_cs) * d.channelStorm v)
        (Set.Ici u) u := fun u => continuousWithinAt_const.mul (hsh.channelStorm_right u)
    have hcl' : cleanPast (fun u => (1 / p1.α_cs) * d.channelStorm u)
        (p1.epULo 4 b d) (p1.epUHi 4 b d) n := by
      simpa only [Piece1Spec.epPath, hα, ↓reduceIte] using hcl
    have hbl_s := cleanPast_imp_backlogM_eq_zero hm_s hrc_s hcl' (t := t) ht1 ht2
    exact backlogM_eq_zero_of_scale_eq_zero hsh.channelStorm_monotone hsh.channelStorm_right
      ht.tame_cs hα p1.α_cs_le_one (ht.tame_cs_s hα) hbl_s
  · have hα0 : p1.α_cs = 0 := le_antisymm (not_lt.1 hα) p1.hα_cs_nn
    have heq : d.channelStorm = fun _ => 0 := funext (ht.flat_cs hα0)
    rw [heq]
    have hrc0 : ∀ u, ContinuousWithinAt (fun _ : Time => (0 : ℝ)) (Set.Ici u) u :=
      fun _ => continuousWithinAt_const
    refine le_antisymm ?_ (backlogM_nonneg hrc0 t)
    rw [backlogM_eq_iSup hrc0]
    exact ciSup_le fun u => by simp; exact_mod_cast u.2

/-- `cleanPast` on `epPath 4` (`cs_sc`), `epPath 7` (`lpR_sc`), and `epPath 8` (`ms1_sc`) implies
`backlogM (X_rev3 f j d) t = 0`. -/
theorem Piece1Spec.X_rev3_backlogM_eq_zero_of_cleanPast {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl}
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (hj : j ≠ m.sender) {b n : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) (ht : Piece1Tame p1 d)
    (hcl4 : cleanPast (p1.epPath 4 d) (p1.epULo 4 b d) (p1.epUHi 4 b d) n)
    (hcl7 : cleanPast (p1.epPath 7 d) (p1.epULo 7 b d) (p1.epUHi 7 b d) n)
    (hcl8 : cleanPast (p1.epPath 8 d) (p1.epULo 8 b d) (p1.epUHi 8 b d) n)
    {t : Time}
    (ht4a : p1.epULo 4 b d n ≤ t) (ht4b : t + f.roundTrip j m.sender ≤ p1.epUHi 4 b d n)
    (ht7a : p1.epULo 7 b d n ≤ t) (ht7b : t ≤ p1.epUHi 7 b d n)
    (ht8a : p1.epULo 8 b d n ≤ t) (ht8b : t ≤ p1.epUHi 8 b d n) :
    backlogM (X_rev3 f j d) t = 0 := by
  let s_rev : ℝ := splitPart d j m.sender * f.roundTrip j m.sender
  have hs_nn : 0 ≤ s_rev := by
    dsimp only [s_rev]; rw [splitPart_eq_split hsh hj]
    exact mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
  have hs_le : s_rev ≤ f.roundTrip j m.sender := by
    dsimp only [s_rev]; rw [splitPart_eq_split hsh hj]
    nlinarith [(hd.split_mem j m.sender).2, (f.roundTrip_pos j m.sender).le]
  have hm3 : Monotone (fun u => d.channelStorm (u + s_rev)) := fun a c hac =>
    hsh.channelStorm_monotone (by linarith)
  have hrc3 : ∀ u, ContinuousWithinAt (fun v => d.channelStorm (v + s_rev)) (Set.Ici u) u :=
    fun u => (hsh.channelStorm_right (u + s_rev)).comp (f := fun v => v + s_rev)
      ((continuous_id.add continuous_const).continuousWithinAt)
      (fun v hv => by change u + s_rev ≤ v + s_rev; linarith [Set.mem_Ici.1 hv])
  refine backlogM_sum3_eq_zero (hsh.linkPaused_monotone j m.sender)
    (hsh.linkPaused_right j m.sender) (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j)
    hm3 hrc3 p1.hα_lpR_nn p1.hα_ms1_nn p1.hα_cs_nn p1.hα_sum ?_ ?_ ?_
  · by_cases hα : 0 < p1.α_lpR
    · left
      have hm_s : Monotone (fun u => (1 / p1.α_lpR) * d.linkPaused j m.sender u) := fun a c hac =>
        mul_le_mul_of_nonneg_left (hsh.linkPaused_monotone j m.sender hac) (one_div_nonneg.2 hα.le)
      have hrc_s : ∀ u, ContinuousWithinAt (fun v => (1 / p1.α_lpR) * d.linkPaused j m.sender v)
          (Set.Ici u) u := fun u => continuousWithinAt_const.mul (hsh.linkPaused_right j m.sender u)
      have hcl' : cleanPast (fun u => (1 / p1.α_lpR) * d.linkPaused j m.sender u)
          (p1.epULo 7 b d) (p1.epUHi 7 b d) n := by
        simpa only [Piece1Spec.epPath, hα, ↓reduceIte] using hcl7
      exact ⟨hα, ht.tame_lpR_s hα, cleanPast_imp_backlogM_eq_zero hm_s hrc_s hcl' ht7a ht7b⟩
    · right
      have h0 : p1.α_lpR = 0 := le_antisymm (not_lt.1 hα) p1.hα_lpR_nn
      exact ⟨h0, fun u _ => by rw [ht.flat_lpR h0 t, ht.flat_lpR h0 u, sub_self]⟩
  · by_cases hα : 0 < p1.α_ms1
    · left
      have hm_s : Monotone (fun u => (1 / p1.α_ms1) * d.mediumStorm j u) := fun a c hac =>
        mul_le_mul_of_nonneg_left (hsh.mediumStorm_monotone j hac) (one_div_nonneg.2 hα.le)
      have hrc_s : ∀ u, ContinuousWithinAt (fun v => (1 / p1.α_ms1) * d.mediumStorm j v)
          (Set.Ici u) u := fun u => continuousWithinAt_const.mul (hsh.mediumStorm_right j u)
      have hcl' : cleanPast (fun u => (1 / p1.α_ms1) * d.mediumStorm j u)
          (p1.epULo 8 b d) (p1.epUHi 8 b d) n := by
        simpa only [Piece1Spec.epPath, hα, ↓reduceIte] using hcl8
      exact ⟨hα, ht.tame_ms1_s hα, cleanPast_imp_backlogM_eq_zero hm_s hrc_s hcl' ht8a ht8b⟩
    · right
      have h0 : p1.α_ms1 = 0 := le_antisymm (not_lt.1 hα) p1.hα_ms1_nn
      exact ⟨h0, fun u _ => by rw [ht.flat_ms1 h0 t, ht.flat_ms1 h0 u, sub_self]⟩
  · by_cases hα : 0 < p1.α_cs
    · left
      have hm_s : Monotone (fun u => (1 / p1.α_cs) * d.channelStorm u) := fun a c hac =>
        mul_le_mul_of_nonneg_left (hsh.channelStorm_monotone hac) (one_div_nonneg.2 hα.le)
      have hrc_s : ∀ u, ContinuousWithinAt (fun v => (1 / p1.α_cs) * d.channelStorm v)
          (Set.Ici u) u := fun u => continuousWithinAt_const.mul (hsh.channelStorm_right u)
      have hrc_sh : ∀ u, ContinuousWithinAt (fun v => (1 / p1.α_cs) * d.channelStorm (v + s_rev))
          (Set.Ici u) u := fun u => continuousWithinAt_const.mul (hrc3 u)
      have htame_sh : GenerativeWorld.Tame
          (fun u => (1 / p1.α_cs) * d.channelStorm (u + s_rev)) := by
        obtain ⟨B, hB⟩ := ht.tame_cs_s hα
        refine ⟨B + Nat.ceil ((1 / p1.α_cs) * d.channelStorm s_rev
            - (1 / p1.α_cs) * d.channelStorm 0), fun k => ?_⟩
        have h1 := hB k
        have h2 : (1 / p1.α_cs) * d.channelStorm (-(k : ℝ))
            ≤ (1 / p1.α_cs) * d.channelStorm (-(k : ℝ) + s_rev) :=
          hm_s (by linarith)
        have h3 := Nat.le_ceil ((1 / p1.α_cs) * d.channelStorm s_rev
            - (1 / p1.α_cs) * d.channelStorm 0)
        dsimp only at h1 ⊢; rw [zero_add]; push_cast; linarith
      have hcl' : cleanPast (fun u => (1 / p1.α_cs) * d.channelStorm u)
          (p1.epULo 4 b d) (p1.epUHi 4 b d) n := by
        simpa only [Piece1Spec.epPath, hα, ↓reduceIte] using hcl4
      have hbl_at : backlogM (fun u => (1 / p1.α_cs) * d.channelStorm u) (t + s_rev) = 0 :=
        cleanPast_imp_backlogM_eq_zero hm_s hrc_s hcl' (t := t + s_rev) (by linarith) (by linarith)
      have hbl_eq : backlogM (fun u => (1 / p1.α_cs) * d.channelStorm (u + s_rev)) t
          = backlogM (fun u => (1 / p1.α_cs) * d.channelStorm u) (t + s_rev) := by
        rw [backlogM_eq_iSup hrc_sh, backlogM_eq_iSup hrc_s]
        congr 1; funext q
        have hsub : t - (q.1 : ℝ) + s_rev = (t + s_rev) - (q.1 : ℝ) := by ring
        rw [hsub]
      exact ⟨hα, htame_sh, hbl_eq.trans hbl_at⟩
    · right
      have h0 : p1.α_cs = 0 := le_antisymm (not_lt.1 hα) p1.hα_cs_nn
      exact ⟨h0, fun u _ => by rw [ht.flat_cs h0 (t + s_rev), ht.flat_cs h0 (u + s_rev), sub_self]⟩

end DetSplit

/-! ## Section 4 — Pairwise Disjointness of `ChosenMessage`s & 16-Part Independence -/

section DisjointAndIndep

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- General `iIndepFun` lift from `Prior.independent`: for ANY pairwise disjoint family of
`Part H R` sets `S : ι → Set (Part H R)`, `(fun i ω => keepDraw (S i) (D ω))` is mutually
independent under `P`. -/
theorem iIndepFun_keepDraw_of_pairwiseDisjoint [Countable H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ι : Type*} {S : ι → Set (Part H R)} (hdisj : Pairwise fun a b => Disjoint (S a) (S b)) :
    iIndepFun (fun i ω => keepDraw (S i) (D ω)) P := by
  classical
  have _ := hD.prob
  have hofParts_part : ∀ (x : (p : Part H R) → p.Val) (pt : Part H R),
      (Draw.ofParts x).part (GenerativeWorld.refOrientation H) pt = x pt := fun x pt => by
    cases pt with
    | split z =>
      set i := (GenerativeWorld.refOrientation H z).1.1
      set j := (GenerativeWorld.refOrientation H z).1.2
      have hne : i ≠ j := fun heq => by
        have hz : s(i, j) = z.1 := (GenerativeWorld.refOrientation H z).2
        exact z.2 (by rw [← hz, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hpair : GenerativeWorld.pairOf i j hne = z :=
        Subtype.ext (GenerativeWorld.refOrientation H z).2
      show (Draw.ofParts x).split i j = x (.split z)
      simp only [Draw.ofParts, dite_eq_right hne]
      rw [hpair]; exact ite_eq_left rfl
    | _ => rfl
  have hkeep_sub : ∀ (A B : Set (Part H R)), A ⊆ B → ∀ d : Draw H R,
      keepDraw A (keepDraw B d) = keepDraw A d := fun A B hAB d => by
    unfold keepDraw
    congr 1; funext pt; unfold keepParts
    by_cases hp : pt ∈ A
    · have hpB : pt ∈ B := hAB hp
      rw [ite_eq_left hp, hofParts_part, ite_eq_left hpB, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp [measure_univ]
  | @insert a T ha ih =>
    have hsets_T : ∀ i ∈ T, MeasurableSet (sets i) := fun i hi =>
      hsets i (Finset.mem_insert_of_mem hi)
    have hsets_a : MeasurableSet (sets a) := hsets a (Finset.mem_insert_self a T)
    let S_T : Set (Part H R) := ⋃ b ∈ T, S b
    have hdisj_aT : Disjoint (S a) S_T := by
      refine Set.disjoint_left.2 fun pt hpa hpT => ?_
      obtain ⟨b, hbT, hpb⟩ := Set.mem_iUnion₂.1 hpT
      exact Set.disjoint_left.1 (hdisj (show a ≠ b from fun h => ha (h ▸ hbT))) hpa hpb
    have hind := indepFun_keepDraw_of_disjoint hD hdisj_aT
    let E_T : Set (Draw H R) := ⋂ b ∈ T, (keepDraw (S b)) ⁻¹' sets b
    have hm_ET : MeasurableSet E_T :=
      Finset.measurableSet_biInter T fun b hb => (measurable_keepDraw (S b)) (hsets_T b hb)
    have hpre_T : (⋂ b ∈ T, (fun ω => keepDraw (S b) (D ω)) ⁻¹' sets b)
        = (fun ω => keepDraw S_T (D ω)) ⁻¹' E_T := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, E_T]
      refine forall₂_congr fun b hb => ?_
      have hsub : S b ⊆ S_T := Set.subset_biUnion_of_mem hb
      rw [hkeep_sub (S b) S_T hsub]
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hpre_T]
    have hmul := hind.measure_inter_preimage_eq_mul (sets a) E_T hsets_a hm_ET
    rw [hmul, ← hpre_T, ih hsets_T]

/-- The 16 mutually disjoint `Part H R` blocks for Piece 1:
* `0`: `baseParts := clockSplitParts H R ∪ {.deviceJitter none}` (clocks, splits, capture jitter),
* `1`: `{.stormLoss m.sender j}` (`slF`),
* `2..10`: the 9 independent episode processes (`hp0, outF, lpF, ms0, cs, hp1, outR, lpR, ms1`),
* `11..15`: the 5 independent redrawn jitter blocks (`txF, ownF, rxJ, rx0, (txR, ownR)`). -/
def p1PartGroup (m : Told H R) (j : H) : Fin 16 → Set (Part H R)
  | ⟨0, _⟩ => clockSplitParts H R ∪ {.deviceJitter none}
  | ⟨1, _⟩ => {.stormLoss m.sender j}
  | ⟨2, _⟩ => {.hostPaused m.sender}
  | ⟨3, _⟩ => {.outage m.sender j}
  | ⟨4, _⟩ => {.linkPaused m.sender j}
  | ⟨5, _⟩ => {.mediumStorm m.sender}
  | ⟨6, _⟩ => {.channelStorm}
  | ⟨7, _⟩ => {.hostPaused j}
  | ⟨8, _⟩ => {.outage j m.sender}
  | ⟨9, _⟩ => {.linkPaused j m.sender}
  | ⟨10, _⟩ => {.mediumStorm j}
  | ⟨11, _⟩ => {.txJitterCount m.sender, .txJitterLevel m.sender}
  | ⟨12, _⟩ => {.jitterCount m.sender j, .jitterLevel m.sender j}
  | ⟨13, _⟩ => {.rxJitterCount j, .rxJitterLevel j}
  | ⟨14, _⟩ => {.rxJitterCount m.sender, .rxJitterLevel m.sender}
  | ⟨_, _⟩ => {.txJitterCount j, .txJitterLevel j, .jitterCount j m.sender, .jitterLevel j m.sender}

/-- Fast classifier mapping every `Part H R` in `p1PartGroup m j a` to `some a`. -/
def p1PartTag (m : Told H R) (j : H) : Part H R → Option (Fin 16)
  | .split _ | .offset _ | .logRate _ | .wander _ _ | .deviceLogRate _ | .deviceWander _ _ =>
      some 0
  | .deviceJitter none => some 0
  | .stormLoss a b => if a = m.sender ∧ b = j then some 1 else none
  | .hostPaused h => if h = m.sender then some 2 else if h = j then some 7 else none
  | .outage a b =>
      if a = m.sender ∧ b = j then some 3 else if a = j ∧ b = m.sender then some 8 else none
  | .linkPaused a b =>
      if a = m.sender ∧ b = j then some 4 else if a = j ∧ b = m.sender then some 9 else none
  | .mediumStorm h => if h = m.sender then some 5 else if h = j then some 10 else none
  | .channelStorm => some 6
  | .txJitterCount h | .txJitterLevel h =>
      if h = m.sender then some 11 else if h = j then some 15 else none
  | .jitterCount a b | .jitterLevel a b =>
      if a = m.sender ∧ b = j then some 12 else if a = j ∧ b = m.sender then some 15 else none
  | .rxJitterCount h | .rxJitterLevel h =>
      if h = j then some 13 else if h = m.sender then some 14 else none
  | _ => none

theorem p1PartGroup_pairwiseDisjoint {m : Told H R} {j : H} (hj : j ≠ m.sender) :
    Pairwise fun a b : Fin 16 => Disjoint (p1PartGroup m j a) (p1PartGroup m j b) := by
  have htag : ∀ a : Fin 16, ∀ pt ∈ p1PartGroup m j a, p1PartTag m j pt = some a := by
    intro a pt hpt
    fin_cases a
    · rcases hpt with hcs | rfl
      · cases pt <;> simp [clockSplitParts, p1PartTag] at hcs ⊢
      · rfl
    all_goals
      simp only [p1PartGroup, Set.mem_insert_iff, Set.mem_singleton_iff] at hpt
      rcases hpt with rfl | rfl | rfl | rfl <;>
        simp [p1PartTag, hj, hj.symm]
  intro a b hne
  refine Set.disjoint_left.2 fun pt hpa hpb => ?_
  exact hne (Option.some.inj ((htag a pt hpa).symm.trans (htag b pt hpb)))

/-- All 16 Piece-1 `Part H R` groups are mutually independent under `Prior m f P D`. -/
theorem p1PartGroup_iIndepFun [Countable H] {m : Told H R} {f : Member m} {j : H}
    (hj : j ≠ m.sender) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) :
    iIndepFun (fun i : Fin 16 => fun ω => keepDraw (p1PartGroup m j i) (D ω)) P :=
  iIndepFun_keepDraw_of_pairwiseDisjoint hD (p1PartGroup_pairwiseDisjoint hj)

/-- Pairwise disjointness of ALL Piece-1 `ChosenMessage`s across:
`xf` (`b0`, `Fin n_f`, `n_f ≤ 1`), `x` (`P1XIdx p1 nPreQ`), `z` (`zMsg`, `Fin M_d`), and
`y` (`cleanTrigChosen`, `Fin pl.K_L`). -/
theorem Piece1Spec.p1Chosen_disjoint [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j) (la : ℕ+) (b nPreQ : ℕ)
    (k_lo : ℤ) (M_d : ℕ) {n_f : ℕ} (hn_f : n_f ≤ 1) :
    let xf : Fin n_f → ChosenMessage
        (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la) :=
      fun _ => handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b)
        measurable_const (fun _ _ => rfl)
    let x := p1.xMsg la b nPreQ
    let z := p1.zMsg la b k_lo M_d
    let y := cleanTrigChosen pl la b (p1.p1EpClean_measurable b) (p1.p1EpClean_maskInvariant b)
    ∀ u v : Fin n_f ⊕ (P1XIdx p1 nPreQ ⊕ Fin M_d) ⊕ Fin pl.K_L, u ≠ v → ∀ t,
      Disjoint ((Sum.elim xf (Sum.elim (Sum.elim x z) y) u).isAt t)
        ((Sum.elim xf (Sum.elim (Sum.elim x z) y) v).isAt t) := by
  intro xf x z y u v hne t
  have hτ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  have hopt_disj_rule : ∀ {sOpt : Draw H R → Option ℕ} (hs_m : Measurable sOpt)
      (hs_inv : MaskInvariantFun sOpt) (r : SendRule H R (Msg H R ℝ)),
      (r.host ≠ m.sender
        ∨ ∀ s, Disjoint (freshOwnContent (H := H) (R := R) p (ToldConfig.ofTold m).capBlock s)
            r.content) →
      Disjoint ((handoverOfOptMessage (m := m) (f := f) p la j hs_m hs_inv).isAt t)
        (r.hit (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) := by
    intro sOpt hs_m hs_inv r hdisj
    refine Set.disjoint_left.2 fun d hd1 hd2 => ?_
    obtain ⟨s, -, h1⟩ := Set.mem_iUnion.1 hd1
    have hdis_hit := SendRule.disjoint_hit (τ := adaptiveCodedSolution (ToldConfig.ofTold m) p)
      (m := m) (f := f) (la := la) (x := handoverRule f p j s) (y := r) ?_ t
    · exact Set.disjoint_left.1 hdis_hit h1.1 hd2
    · rcases hdisj with hne_h | hdis_c
      · exact Or.inl (by change m.sender ≠ r.host; exact hne_h.symm)
      · exact Or.inr (Or.inr (Or.inl (hdis_c s)))
  have hmsg_disj_rule : ∀ (r : SendRule H R (Msg H R ℝ)),
      (r.host ≠ m.sender
        ∨ ∀ s, Disjoint (freshOwnContent (H := H) (R := R) p (ToldConfig.ofTold m).capBlock s)
            r.content) →
      Disjoint ((handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b)
        measurable_const (fun _ _ => rfl)).isAt t)
        (r.hit (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) := by
    intro r hdisj
    refine Set.disjoint_left.2 fun d hd1 hd2 => ?_
    obtain ⟨s, -, h1⟩ := Set.mem_iUnion.1 hd1
    have hdis_hit := SendRule.disjoint_hit (τ := adaptiveCodedSolution (ToldConfig.ofTold m) p)
      (m := m) (f := f) (la := la) (x := handoverRule f p j s) (y := r) ?_ t
    · exact Set.disjoint_left.1 hdis_hit h1.1 hd2
    · rcases hdisj with hne_h | hdis_c
      · exact Or.inl (by change m.sender ≠ r.host; exact hne_h.symm)
      · exact Or.inr (Or.inr (Or.inl (hdis_c s)))
  have hfresh_retx_old : ∀ qz s, Disjoint
      (freshOwnContent (H := H) (R := R) p (ToldConfig.ofTold m).capBlock s)
      (retxOlderRule p (ToldConfig.ofTold m).capBlock m.sender j b (wStart pl b qz)
        (wStop pl b qz)).content := fun _ s =>
    disjoint_freshOwn_retxOlder p (ToldConfig.ofTold m).capBlock s b
  have hfresh_retx_b : ∀ c s, Disjoint
      (freshOwnContent (H := H) (R := R) p (ToldConfig.ofTold m).capBlock s)
      (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b (cdStart pl b c)
        (cdStop pl b c)).content := fun _ s =>
    disjoint_freshOwn_retxBlock p (ToldConfig.ofTold m).capBlock s b
  have hretx_old_b : ∀ qz c, Disjoint
      (retxOlderRule p (ToldConfig.ofTold m).capBlock m.sender j b (wStart pl b qz)
        (wStop pl b qz)).content
      (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b (cdStart pl b c)
        (cdStop pl b c)).content := fun _ _ =>
    (disjoint_retxBlock_retxOlder p (ToldConfig.ofTold m).capBlock b).symm
  have hw_sep : ∀ q₁ q₂ : ℤ, q₁ ≠ q₂ →
      (∀ d, wStop pl b q₁ d ≤ wStart pl b q₂ d) ∨ ∀ d, wStop pl b q₂ d ≤ wStart pl b q₁ d := by
    intro q₁ q₂ hq
    rcases lt_or_gt_of_ne hq with hlt | hlt
    · left; intro d; unfold wStop wStart
      have : ((q₁ + 1 : ℤ) : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (by omega : q₁ + 1 ≤ q₂)
      nlinarith [su.htick]
    · right; intro d; unfold wStop wStart
      have : ((q₂ + 1 : ℤ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (by omega : q₂ + 1 ≤ q₁)
      nlinarith [su.htick]
  have hcd_sep : ∀ c₁ c₂ : ℕ, c₁ ≠ c₂ →
      (∀ d, cdStop pl b c₁ d ≤ cdStart pl b c₂ d) ∨ ∀ d, cdStop pl b c₂ d ≤ cdStart pl b c₁ d := by
    intro c₁ c₂ hc
    rcases lt_or_gt_of_ne hc with hlt | hlt
    · left; intro d; unfold cdStop cdStart
      have : ((c₁ + 1 : ℕ) : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast (by omega : c₁ + 1 ≤ c₂)
      nlinarith [su.hcd_pos]
    · right; intro d; unfold cdStop cdStart
      have : ((c₂ + 1 : ℕ) : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (by omega : c₂ + 1 ≤ c₁)
      nlinarith [su.hcd_pos]
  have hfb_sep : ∀ k₁ k₂ : Fin M_d, k₁ ≠ k₂ →
      (∀ d, (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k_lo + (k₁.1 : ℤ)))).stop d
          ≤ (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k_lo + (k₂.1 : ℤ)))).start d)
      ∨ ∀ d, (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k_lo + (k₂.1 : ℤ)))).stop d
          ≤ (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k_lo + (k₁.1 : ℤ)))).start d := by
    intro k₁ k₂ hk
    rcases lt_or_gt_of_ne (fun h => hk (Fin.ext h)) with hlt | hlt
    · left; intro d
      change ((pl.z0 b d + (k_lo + (k₁.1 : ℤ)) : ℤ) : ℝ) * p.tick + p.tick / 2
        ≤ ((pl.z0 b d + (k_lo + (k₂.1 : ℤ)) : ℤ) : ℝ) * p.tick - p.tick / 2
      have : ((pl.z0 b d + (k_lo + (k₁.1 : ℤ)) : ℤ) : ℝ) + 1
          ≤ ((pl.z0 b d + (k_lo + (k₂.1 : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : pl.z0 b d + (k_lo + (k₁.1 : ℤ)) + 1
          ≤ pl.z0 b d + (k_lo + (k₂.1 : ℤ)))
      nlinarith [su.htick]
    · right; intro d
      change ((pl.z0 b d + (k_lo + (k₂.1 : ℤ)) : ℤ) : ℝ) * p.tick + p.tick / 2
        ≤ ((pl.z0 b d + (k_lo + (k₁.1 : ℤ)) : ℤ) : ℝ) * p.tick - p.tick / 2
      have : ((pl.z0 b d + (k_lo + (k₂.1 : ℤ)) : ℤ) : ℝ) + 1
          ≤ ((pl.z0 b d + (k_lo + (k₁.1 : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : pl.z0 b d + (k_lo + (k₂.1 : ℤ)) + 1
          ≤ pl.z0 b d + (k_lo + (k₁.1 : ℤ)))
      nlinarith [su.htick]
  rcases u with r₁ | ((k₁ | ⟨k₁', q₁'⟩ | ⟨q₁, l₁⟩ | c₁) | z₁) | y₁ <;>
    rcases v with r₂ | ((k₂ | ⟨k₂', q₂'⟩ | ⟨q₂, l₂⟩ | c₂) | z₂) | y₂
  all_goals dsimp only [Sum.elim, xf, x, z, y, Piece1Spec.xMsg, Piece1Spec.zMsg, cleanTrigChosen]
  -- 1. `xf` vs all
  · exact absurd (Fin.ext (by omega)) (fun h => hne (congrArg Sum.inl h))
  · exact (handoverOfOptMessage_disjoint_msg _ _ _ _
      (fun d hs => (preTrigOpt_lt_b pl hs).ne rfl) t).symm
  · exact (handoverOfOptMessage_disjoint_msg _ _ _ _
      (fun d hs => (nonTrigSlotOpt_lt_b pl hs).ne rfl) t).symm
  · exact (hmsg_disj_rule _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)
  · exact (hmsg_disj_rule _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left
  · exact (hmsg_disj_rule _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left
  · exact (handoverOfOptMessage_disjoint_msg _ _ _ _
      (fun d hs => (cleanTrigOpt_gt_b pl hs).ne' rfl) t).symm
  -- 2. `preTrigOpt` vs all
  · exact handoverOfOptMessage_disjoint_msg _ _ _ _
      (fun d hs => (preTrigOpt_lt_b pl hs).ne rfl) t
  · have hne' : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
    exact handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ =>
      preTrigOpt_disjoint_of_ne pl (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩) (by omega) h1 h2) t
  · exact (handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ =>
      nonTrigSlotOpt_disjoint_preTrigOpt pl (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h1 h2) t).symm
  · exact (hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)
  · exact (hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left
  · exact (hopt_disj_rule _ _ _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left
  · exact handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ => by
      have := preTrigOpt_lt_b pl h1; have := cleanTrigOpt_gt_b pl h2; omega) t
  -- 3. `nonTrigSlotOpt` vs all
  · exact handoverOfOptMessage_disjoint_msg _ _ _ _
      (fun d hs => (nonTrigSlotOpt_lt_b pl hs).ne rfl) t
  · exact handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ =>
      nonTrigSlotOpt_disjoint_preTrigOpt pl (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h1 h2) t
  · have hne' : (k₁', q₁') ≠ (k₂', q₂') := fun h => hne (by cases h; rfl)
    exact handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ =>
      nonTrigSlotOpt_disjoint_of_ne pl (by
        intro heq; apply hne'
        have h1' : k₁'.1 = k₂'.1 := by
          have := congrArg Prod.fst heq; omega
        have h2' : q₁' = q₂' := congrArg Prod.snd heq
        exact Prod.ext (Fin.ext h1') h2') h1 h2) t
  · exact (hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)
  · exact (hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left
  · exact (hopt_disj_rule _ _ _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left
  · exact handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ => by
      have := nonTrigSlotOpt_lt_b pl h1; have := cleanTrigOpt_gt_b pl h2; omega) t
  -- 4. `olderSlot` vs all
  · exact ((hmsg_disj_rule _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)).symm
  · exact ((hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)).symm
  · exact ((hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)).symm
  · have hne' : (q₁, l₁) ≠ (q₂, l₂) := fun h => hne (by cases h; rfl)
    refine SendRule.disjoint_slotMessage_slotMessage hτ _ _ l₁.1 l₂.1 ?_ t
    by_cases hl : l₁.1 ≠ l₂.1
    · exact Or.inl hl
    · push Not at hl
      have hq : q₁.1 ≠ q₂.1 := fun hq => hne' (Prod.ext (Fin.ext hq) (Fin.ext hl))
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hw_sep _ _ (by omega)⟩)))
  · exact SendRule.disjoint_slotMessage_message hτ _ _ l₁.1
      (Or.inr (Or.inr (Or.inl (hretx_old_b _ _)))) t
  · exact SendRule.disjoint_slotMessage_message hτ _ _ l₁.1 (Or.inl su.hj.symm) t
  · exact ((hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)).symm
  -- 5. `retxB` vs all
  · exact ((hmsg_disj_rule _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left).symm
  · exact ((hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left).symm
  · exact ((hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left).symm
  · exact (SendRule.disjoint_slotMessage_message hτ _ _ l₂.1
      (Or.inr (Or.inr (Or.inl (hretx_old_b _ _)))) t).symm
  · have hne' : c₁ ≠ c₂ := fun h => hne (by subst h; rfl)
    refine SendRule.disjoint_message hτ _ _ ?_ t
    exact Or.inr (Or.inr (Or.inr ⟨rfl, hcd_sep c₁.1 c₂.1 (fun h => hne' (Fin.ext h))⟩))
  · exact SendRule.disjoint_message hτ _ _ (Or.inl su.hj.symm) t
  · exact ((hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left).symm
  -- 6. `fb` (`z`) vs all
  · exact ((hmsg_disj_rule _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left).symm
  · exact ((hopt_disj_rule _ _ _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left).symm
  · exact ((hopt_disj_rule _ _ _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left).symm
  · exact (SendRule.disjoint_slotMessage_message hτ _ _ l₂.1 (Or.inl su.hj.symm) t).symm
  · exact (SendRule.disjoint_message hτ _ _ (Or.inl su.hj.symm) t).symm
  · have hne' : z₁ ≠ z₂ := fun h => hne (by subst h; rfl)
    refine SendRule.disjoint_message hτ _ _ ?_ t
    exact Or.inr (Or.inr (Or.inr ⟨rfl, hfb_sep z₁ z₂ hne'⟩))
  · exact ((hopt_disj_rule _ _ _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left).symm
  -- 7. `cleanTrigChosen` (`y`) vs all
  · exact handoverOfOptMessage_disjoint_msg _ _ _ _
      (fun d hs => (cleanTrigOpt_gt_b pl hs).ne' rfl) t
  · exact (handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ => by
      have := preTrigOpt_lt_b pl h1; have := cleanTrigOpt_gt_b pl h2; omega) t).symm
  · exact (handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ => by
      have := nonTrigSlotOpt_lt_b pl h1; have := cleanTrigOpt_gt_b pl h2; omega) t).symm
  · exact (hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_old _))).mono le_rfl
      (SendRule.slotMessage_isAt_subset_hit hτ _ _ t)
  · exact (hopt_disj_rule _ _ _ (Or.inr (hfresh_retx_b _))).mono le_rfl Set.inter_subset_left
  · exact (hopt_disj_rule _ _ _ (Or.inl su.hj)).mono le_rfl Set.inter_subset_left
  · have hne' : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
    exact handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ => by
      rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hlt
      · have := cleanTrigOpt_lt_of_lt pl (Fin.mk_lt_mk.2 hlt) h1 h2; omega
      · have := cleanTrigOpt_lt_of_lt pl (Fin.mk_lt_mk.2 hlt) h2 h1; omega) t

end DisjointAndIndep

end Unisono.Solutions.Adaptive
