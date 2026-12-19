-- SPDX-License-Identifier: MPL-2.0
module

public import Unisono.Solutions.Adaptive.RunArqDrainRunCoords

/-!
# Piece-1 `Piece1ProbSpec` and Fixed-`d₀` Per-Coordinate Tail Soundness

Defines `Piece1ProbSpec`, closed-form restriction caps `p1CoordRestrCap` / `p1CaseSlFCap`,
closed-form coordinate tails `p1CoordTail`, and proves `p1CaseSlF_prob_le`,
`p1CoordRestr_prob_le`, and `p1CoordTail_sound` for every fixed `d₀ ∈ GoodBase pl p1 b`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (pauseLaw sumLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 3 — `Piece1ProbSpec` and Fixed-`d₀` Per-Coordinate Tail Soundness -/

section CoordTails

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Parameters for `epLindleyPostTail` on one Piece-1 episode coordinate `i : Fin 9`. -/
structure EpUnrestrParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) where
  δ : ℝ
  hδ : 0 < δ
  m_step : ℕ
  hm_step : 1 ≤ m_step
  hmδ : (m_step : ℝ) * δ ≤ pl.tickLo
  s_shift : ℕ
  hs_shift_pre : p1.epLoPre i + p1.epHiShift i ≤ (s_shift : ℝ) * δ
  hs_shift_post : p1.epLoPost i + p1.epHiShift i ≤ (s_shift : ℝ) * δ
  nBlk : ℕ
  blkLo : Fin nBlk → ℕ
  blkHi : Fin nBlk → ℕ
  hblk_hi : ∀ r, blkHi r ≤ p1.K_start
  hblk_cov : ∀ k, 1 ≤ k → k ≤ p1.K_start → ∃ r : Fin nBlk, blkLo r ≤ k ∧ k ≤ blkHi r
  N_ab : ℕ
  hN_ab : 1 ≤ N_ab
  kmax : ℕ

/-- Parameters for `lastZeroPostTail` on one active Piece-1 episode coordinate `i : Fin 9` at
threshold `e_thresh ≥ 0` (used for unrestricted `D_age` on `i ∈ {2,3,4}` and Cases 1–6). -/
structure EpLastZeroParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (withAge : Bool) where
  δ : ℝ
  hδ : 0 < δ
  m_step : ℕ
  hm_step : 1 ≤ m_step
  hmδ : (m_step : ℝ) * δ ≤ pl.tickLo
  s_shift : ℕ
  hs_shift_pre : p1.epLoPre i + p1.epHiShift i ≤ (s_shift : ℝ) * δ
  s_shift_post : ℕ
  hs_shift_post : p1.epLoPost i + p1.epHiShift i ≤ (s_shift_post : ℝ) * δ
  N_post_cells : ℕ
  hN_post : ((pl.K_L - 1 : ℕ) : ℝ) * pl.tickHi + blkHi1 m + pl.D_trig + 2 * pl.tickHi
    + p1.epHiShift i < (N_post_cells : ℝ) * δ
  M_s : ℕ
  s_grid : ℕ → ℝ
  hs0 : s_grid 0 = 0
  hs_strict : ∀ r < M_s, s_grid r < s_grid (r + 1)
  s_trunc : ℝ
  hstr0 : 0 ≤ s_trunc
  hstr_lt : s_trunc < s_grid M_s
  k_cut : Fin M_s → ℕ
  hcut_le : ∀ r, k_cut r ≤ p1.K_start
  hcut_past : ∀ r : Fin M_s,
    s_grid (r.1 + 1) + blkHi1 m + pl.D_trig + 2 * pl.tickHi + p1.epHiShift i
      ≤ ((k_cut r + 1 : ℕ) : ℝ) * pl.tickLo
  nBlk_i : Fin M_s → ℕ
  blkLo_i : ∀ r : Fin M_s, Fin (nBlk_i r) → ℕ
  blkHi_i : ∀ r : Fin M_s, Fin (nBlk_i r) → ℕ
  hblk_lo : ∀ r b', 1 ≤ blkLo_i r b'
  hblk_le : ∀ r b', blkLo_i r b' ≤ blkHi_i r b'
  hblk_hi : ∀ r b', blkHi_i r b' ≤ p1.K_start - k_cut r
  hblk_cov : ∀ r k, 1 ≤ k → k ≤ p1.K_start - k_cut r →
    ∃ b' : Fin (nBlk_i r), blkLo_i r b' ≤ k ∧ k ≤ blkHi_i r b'
  m_grid : ℕ
  hm_grid : 0 < m_grid
  N_ab : ℕ
  hN_ab : 1 ≤ N_ab
  kmax : ℕ
  Nf : ℕ
  Ns : ℕ

omit [DecidableEq H] in
/-- Deterministic age cap `f_age` for `EpLastZeroParams`: `floor ((s(r+1) + τ_can) / blkLo) + 1`
when `withAge = true`, `0` otherwise. -/
def EpLastZeroParams.fAge {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {i : Fin 9} {withAge : Bool} (lz : EpLastZeroParams p1 i withAge) (r : Fin lz.M_s) : ℝ :=
  if withAge then ((Nat.floor ((lz.s_grid (r.1 + 1) + pl.τ_can) / pl.blkLo) + 1 : ℕ) : ℝ)
  else 0

/-- 2-state Markov eigenvalue witness for `redrawn1MarkovMat r a δ_c δ_c d_thr θ`. -/
structure RedrawnEigWitness (r a δ_c d_thr : ℝ) where
  θ : ℝ
  v₀ : ℝ
  v₁ : ℝ
  ρ : ℝ
  hθ : 0 ≤ θ
  hv₀ : 1 ≤ v₀
  hv₁ : 1 ≤ v₁
  hρ : 0 ≤ ρ
  hA0 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ).1.1 * v₀
      + (redrawn1MarkovMat r a δ_c δ_c d_thr θ).1.2 * v₁ ≤ ρ * v₀
  hA1 : (redrawn1MarkovMat r a δ_c δ_c d_thr θ).2.1 * v₀
      + (redrawn1MarkovMat r a δ_c δ_c d_thr θ).2.2 * v₁ ≤ ρ * v₁

/-- Window cell width upper bound `W_cell` for redrawn-jitter sub-queue `q : Fin 10`. -/
def p1JitWCell {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) : Fin 10 → ℝ
  | ⟨0, _⟩ => p1.W_U_eff + pl.tickHi
  | ⟨1, _⟩ => p1.W_pipe_lo + max (pl.D_rev + t34 m p) (pl.tickHi + t34 m p)
  | ⟨2, _⟩ => p1.W_U_eff + pl.tickHi
  | ⟨3, _⟩ => p1.W_pipe_lo + max (pl.D_rev + t34 m p) (pl.tickHi + t34 m p + sp.D_f)
  | ⟨4, _⟩ => p1.W_U_eff + pl.tickHi
  | ⟨5, _⟩ => p1.W_pipe_lo
      + max (pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe)
          (pl.tickHi + t34 m p + pl.D_fwd)
  | ⟨6, _⟩ => pl.D_rev
  | ⟨7, _⟩ => 3 * pl.tickHi + pl.D_rev
  | ⟨8, _⟩ => 3 * pl.tickHi
  | ⟨9, _⟩ => 3 * pl.tickHi

/-- Pre-`0` step count `K_q` for redrawn-jitter sub-queue `q : Fin 10`. -/
def p1JitPreK {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) : ℕ :=
  if q.1 < 7 then p1.K_start else p1.K_start - 3

/-- Post-`0` step count `M_q` for redrawn-jitter sub-queue `q : Fin 10` (`0` for `q ∈ {0,2,4}`). -/
def p1JitPostM {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) : ℕ :=
  if q.1 = 0 ∨ q.1 = 2 ∨ q.1 = 4 then 0
  else if q.1 < 6 then p1.M_post_jit
  else if q.1 = 6 then pl.K_L
  else pl.K_L + 3

/-- Redraw rate `r_q` for jitter sub-queue `q : Fin 10`. -/
def p1JitRate {m : Told H R} (f : Member m) (j : H) : Fin 10 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ => f.txJitterRate m.sender
  | ⟨2, _⟩ | ⟨3, _⟩ => f.jitterRate m.sender j
  | ⟨4, _⟩ | ⟨5, _⟩ => f.rxJitterRate j
  | ⟨6, _⟩ | ⟨7, _⟩ => f.rxJitterRate m.sender
  | ⟨8, _⟩ => f.txJitterRate j
  | ⟨9, _⟩ => f.jitterRate j m.sender

/-- Exponential rate `a_q` for jitter sub-queue `q : Fin 10`. -/
def Piece1ExpJitLaws.jitA {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) : Fin 10 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ => jl.a_txF
  | ⟨2, _⟩ | ⟨3, _⟩ => jl.a_ownF
  | ⟨4, _⟩ | ⟨5, _⟩ => jl.a_rxJ
  | ⟨6, _⟩ | ⟨7, _⟩ => jl.a_rx0
  | ⟨8, _⟩ => jl.a_txR
  | ⟨9, _⟩ => jl.a_ownR

/-- Redrawn-jitter Lindley tail parameters for sub-queue `q : Fin 10`. -/
structure JitSubTailParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (jl : Piece1ExpJitLaws esp p1) (q : Fin 10) where
  δ_c : ℝ
  hδ_c : 0 < δ_c
  m_mult : ℕ
  hm_mult : 1 ≤ m_mult
  hmult : p1JitWCell p1 q + δ_c ≤ (m_mult : ℝ) * pl.tickLo
  ew_m0 : RedrawnEigWitness (p1JitRate f j q) (jl.jitA q) δ_c (p1.jitThr q)
  ew_0 : RedrawnEigWitness (p1JitRate f j q) (jl.jitA q) δ_c (p1.jitThr q)
  nBlk : ℕ
  blkLo : Fin nBlk → ℕ
  blkHi : Fin nBlk → ℕ
  hblk_lo : ∀ r, 1 ≤ blkLo r
  hblk_le : ∀ r, blkLo r ≤ blkHi r
  hblk_hi : ∀ r, blkHi r ≤ p1JitPreK p1 q
  hblk_cov : ∀ k, 1 ≤ k → k ≤ p1JitPreK p1 q → ∃ r : Fin nBlk, blkLo r ≤ k ∧ k ≤ blkHi r
  ew_b : Fin nBlk → RedrawnEigWitness (p1JitRate f j q) (jl.jitA q) δ_c (p1.jitThr q)

/-- Post-only (`K = 0`) redrawn-jitter parameters for `p1CPosExcess` at `ownR > y_lvl`. -/
structure CPosExcessParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (jl : Piece1ExpJitLaws esp p1) (lvl : Fin 2) where
  δ_c : ℝ
  hδ_c : 0 < δ_c
  m_mult : ℕ
  hm_mult : 1 ≤ m_mult
  hmult : δ_c ≤ (m_mult : ℝ) * pl.tickLo
  ew : RedrawnEigWitness (f.jitterRate j m.sender) jl.a_ownR δ_c
    (match lvl with | ⟨0, _⟩ => p1.y1_ownR | ⟨1, _⟩ => p1.y2_ownR)

/-- Full probabilistic parameter bundle for `RunArqDrainRun` (`Piece1ProbSpec`). -/
structure Piece1ProbSpec {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (jl : Piece1ExpJitLaws esp p1) where
  h_grid : ℝ
  hh_grid : 0 < h_grid
  N_grid : ℕ
  -- `Q_ch` unroll blocks
  nBlk_ch : ℕ
  blkLo_ch : Fin nBlk_ch → ℕ
  blkHi_ch : Fin nBlk_ch → ℕ
  hblk_ch_hi : ∀ r, blkHi_ch r ≤ p1.K_eff
  hblk_ch_cov : ∀ k, 1 ≤ k → k ≤ p1.K_eff → ∃ r : Fin nBlk_ch, blkLo_ch r ≤ k ∧ k ≤ blkHi_ch r
  -- `S_ch` peeling parameters per `w_ch`
  N_ch : ℕ
  g_ch : ChWin nBlk_ch → ℕ → ℝ
  θ_ch : ChWin nBlk_ch → ℝ
  hθ_ch : ∀ w_ch, 0 < θ_ch w_ch
  L_bins : ℕ
  hL_bins : 0 < L_bins
  ht_max_pos : 0 < p1TMax p1
  -- Per-episode unrestricted & `lastZero` parameters
  epUn : ∀ i : Fin 9, EpUnrestrParams p1 i
  lz_hp0 : EpLastZeroParams p1 0 false
  lz_outF : EpLastZeroParams p1 1 false
  lz_lpF : EpLastZeroParams p1 2 true
  lz_ms0 : EpLastZeroParams p1 3 true
  lz_cs : EpLastZeroParams p1 4 true
  -- Per-jitter sub-queue parameters
  jitP : ∀ q : Fin 10, JitSubTailParams p1 jl q
  -- Coord 13 `C_diff` and `C_pos_excess` parameters per `w_ch`
  η_diff : ChWin nBlk_ch → ℝ
  hη_diff : ∀ w_ch, 0 ≤ η_diff w_ch
  cposP : ∀ (_w_ch : ChWin nBlk_ch) (lvl : Fin 2), CPosExcessParams p1 jl lvl
  -- Convex split weights for Coords 9..12 (2-way) and Coord 13 (5-way)
  β_pair : Fin 4 → ℝ
  hβ_pair_lo : ∀ r, 0 ≤ β_pair r
  hβ_pair_hi : ∀ r, β_pair r ≤ 1
  β_c13 : ChWin nBlk_ch → Fin 5 → ℝ
  hβ_c13_nn : ∀ w_ch r, 0 ≤ β_c13 w_ch r
  hβ_c13_sum : ∀ w_ch, ∑ r : Fin 5, β_c13 w_ch r = 1
  -- Branch A `hp1` window parameters
  m_hp1_A : ℕ
  hm_hp1_A : 0 < m_hp1_A
  N_ab_A : ℕ
  hN_ab_A : 1 ≤ N_ab_A
  kmax_A : ℕ

omit [DecidableEq H] in
/-- Closed-form `epLindleyPostTail` evaluation for episode `i : Fin 9` (returns `0` if rate = 0 and
`z ≥ A_ep i`). -/
def p1EpUnrestrBaseTail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (i : Fin 9) (z : ℝ) : ℝ :=
  if 0 < (jl.epSpec i).rate then
    epLindleyPostTail (jl.epSpec i) (pp.epUn i).δ pl.tickHi (p1.c_ep i)
      ((p.arqBatchCap : ℝ) + p1.epStepArr i) (p.arqBatchCap : ℝ) (p1.A_ep i)
      (pp.epUn i).m_step (pp.epUn i).s_shift p1.K_start pl.K_L
      (pp.epUn i).blkLo (pp.epUn i).blkHi z (pp.epUn i).N_ab (pp.epUn i).kmax
  else if z < p1.A_ep i then 1 else 0

omit [DecidableEq H] in
theorem p1EpUnrestrBaseTail_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (i : Fin 9) (z : ℝ) :
    0 ≤ p1EpUnrestrBaseTail pp i z := by
  unfold p1EpUnrestrBaseTail; split_ifs
  · exact epLindleyPostTail_nonneg (jl.epSpec_valid i) (pp.epUn i).hδ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact zero_le_one
  · exact le_rfl

omit [DecidableEq H] in
/-- Closed-form `lastZeroPostTail` evaluation for episode `i : Fin 9` (`0` if rate = 0). -/
def p1EpLastZeroTail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) {i : Fin 9} {withAge : Bool}
    (lz : EpLastZeroParams p1 i withAge) (e_thresh z : ℝ) : ℝ :=
  if 0 < (jl.epSpec i).rate then
    lastZeroPostTail (jl.epSpec i) lz.M_s lz.s_grid lz.s_trunc e_thresh lz.δ pl.tickHi
      (p1.c_ep i) ((p.arqBatchCap : ℝ) + p1.epStepArr i) (p.arqBatchCap : ℝ) (p1.A_ep i)
      lz.m_step lz.s_shift lz.s_shift_post p1.K_start lz.N_post_cells lz.k_cut lz.fAge
      lz.nBlk_i lz.blkLo_i lz.blkHi_i pp.h_grid pp.N_grid lz.m_grid lz.N_ab lz.kmax lz.Nf lz.Ns z
  else 0

omit [DecidableEq H] in
/-- Closed-form `redrawnLindleyTail` / `redrawnLindleyPostTail` evaluation for `q : Fin 10`. -/
def p1JitSubTail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (q : Fin 10) (z : ℝ) : ℝ :=
  let jp := pp.jitP q
  if q.1 = 0 ∨ q.1 = 2 ∨ q.1 = 4 then
    redrawnLindleyTail (jl.jitA q) (p1.jitThr q) jp.δ_c (p1JitWCell p1 q) pl.tickHi
      (p1.c_jit q) (p1.jitPreB q + p1.jitStepArr q) (p1.A_jit q) jp.m_mult (p1JitPreK p1 q)
      jp.ew_0.θ jp.ew_0.v₀ jp.ew_0.v₁ jp.ew_0.ρ jp.blkLo jp.blkHi
      (fun r => (jp.ew_b r).θ) (fun r => (jp.ew_b r).v₀) (fun r => (jp.ew_b r).v₁)
      (fun r => (jp.ew_b r).ρ) z
  else
    redrawnLindleyPostTail (jl.jitA q) (p1.jitThr q) jp.δ_c (p1JitWCell p1 q) pl.tickHi
      (p1.c_jit q) (p1.jitPreB q + p1.jitStepArr q) (p1.jitPostWt q) (p1.A_jit q)
      jp.m_mult (p1JitPreK p1 q) (p1JitPostM p1 q)
      jp.ew_m0.θ jp.ew_m0.v₀ jp.ew_m0.v₁ jp.ew_m0.ρ
      jp.ew_0.θ jp.ew_0.v₀ jp.ew_0.v₁ jp.ew_0.ρ jp.blkLo jp.blkHi
      (fun r => (jp.ew_b r).θ) (fun r => (jp.ew_b r).v₀) (fun r => (jp.ew_b r).v₁)
      (fun r => (jp.ew_b r).ρ) z

omit [DecidableEq H] in
/-- Closed-form `C_diff` tail (`revDiffLindleyPostTail` at `K = 0`) for window `w_ch`. -/
def p1CDiffTail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl)
    (w_ch : ChWin pp.nBlk_ch) (z : ℝ) : ℝ :=
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let t_max := p1TMax p1
  let δ_g := t_max / (pp.L_bins : ℝ)
  let θ := pp.θ_ch w_ch
  let w_post := ((Real.exp (θ * (p.arqBatchCap : ℝ)) - 1) / θ) * Real.exp (jl.a_pktR * δ_g)
  revDiffLindleyPostTail (f.txJitterRate j) jl.a_txR (f.jitterRate j m.sender) jl.a_pktR
    pl.tickHi t_max 0 1 w_post 0 0 M_d (pp.η_diff w_ch) 0
    (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℝ) z

omit [DecidableEq H] in
/-- Closed-form `C_pos_excess` tail (`redrawnLindleyPostTail` at `K = 0`) for window `w_ch`. -/
def p1CPosExcessTail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl)
    (w_ch : ChWin pp.nBlk_ch) (lvl : Fin 2) (z : ℝ) : ℝ :=
  let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
  let θ := pp.θ_ch w_ch
  let α₃ := (Real.exp (θ * a₃) - 1) / θ
  let y_thr := match lvl with | ⟨0, _⟩ => p1.y1_ownR | ⟨1, _⟩ => p1.y2_ownR
  let d_thr := match lvl with
    | ⟨0, _⟩ => cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y2_ownR
    | ⟨1, _⟩ => cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y3_ownR
  let cpP := pp.cposP w_ch lvl
  redrawnLindleyPostTail jl.a_ownR y_thr cpP.δ_c 0 pl.tickHi 0 1
    (α₃ * Real.exp (-jl.a_pktR * d_thr)) 0 cpP.m_mult 0 M_d
    cpP.ew.θ cpP.ew.v₀ cpP.ew.v₁ cpP.ew.ρ
    cpP.ew.θ cpP.ew.v₀ cpP.ew.v₁ cpP.ew.ρ
    (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℕ)
    (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)
    (Fin.elim0 : Fin 0 → ℝ) z

omit [DecidableEq H] in
/-- Closed-form marginal restriction probability cap `p1CoordRestrCap c i` for coordinate `i`
in Case `c`. -/
def p1CoordRestrCap {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (c : Fin 7) (i : Fin 14) : ℝ :=
  match c, i with
  | ⟨1, _⟩, ⟨1, _⟩ => esp.outF.load
  | ⟨2, _⟩, ⟨0, _⟩ => esp.hp0.load
  | ⟨3, _⟩, ⟨3, _⟩ => esp.ms0.load
  | ⟨4, _⟩, ⟨4, _⟩ => if 0 < p1.α_cs then (jl.epSpec 4).load else 0
  | ⟨5, _⟩, ⟨2, _⟩ => min esp.lpF.load (esp.lpF.longer (fun u => Real.exp (-u)) p1.H_lpF_cap)
  | ⟨6, _⟩, ⟨2, _⟩ => esp.lpF.load
  | ⟨6, _⟩, ⟨1, _⟩ => min 1 (esp.outF.rate * p1.H_lpF_cap)
  | _, _ => 1

omit [DecidableEq H] in
/-- Closed-form `slF` marginal probability cap in Case `c`. -/
def p1CaseSlFCap {m : Told H R} {f : Member m} {j : H} (esp : WifiEpSpecs m f j) (c : Fin 7) : ℝ :=
  match c with
  | ⟨3, _⟩ | ⟨4, _⟩ => esp.slF.load
  | _ => 1

omit [DecidableEq H] in
/-- Closed-form per-coordinate tail bound `p1CoordTail pp c w_ch i z` for every Case `c : Fin 7`,
window `w_ch`, coordinate `i : Fin 14`, and threshold `z : ℝ`. -/
def p1CoordTail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl)
    (c : Fin 7) (w_ch : ChWin pp.nBlk_ch) (i : Fin 14) (z : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => if c.1 = 2 then p1EpLastZeroTail pp pp.lz_hp0 0 z else p1EpUnrestrBaseTail pp 0 z
  | ⟨1, _⟩ =>
      if c.1 = 1 then p1EpLastZeroTail pp pp.lz_outF 0 z
      else if c.1 = 6 then min (min 1 (esp.outF.rate * p1.H_lpF_cap)) (p1EpUnrestrBaseTail pp 1 z)
      else p1EpUnrestrBaseTail pp 1 z
  | ⟨2, _⟩ =>
      if c.1 = 5 then p1EpLastZeroTail pp pp.lz_lpF p1.H_lpF_cap z
      else if c.1 = 6 then p1EpLastZeroTail pp pp.lz_lpF 0 z
      else min 1 (p1EpUnrestrBaseTail pp 2 z + p1EpLastZeroTail pp pp.lz_lpF 0 z)
  | ⟨3, _⟩ =>
      if c.1 = 3 then p1EpLastZeroTail pp pp.lz_ms0 0 z
      else min 1 (p1EpUnrestrBaseTail pp 3 z + p1EpLastZeroTail pp pp.lz_ms0 0 z)
  | ⟨4, _⟩ =>
      if c.1 = 4 then p1EpLastZeroTail pp pp.lz_cs 0 z
      else min 1 (p1EpUnrestrBaseTail pp 4 z + p1EpLastZeroTail pp pp.lz_cs 0 z)
  | ⟨5, _⟩ => p1EpUnrestrBaseTail pp 5 z
  | ⟨6, _⟩ => p1EpUnrestrBaseTail pp 6 z
  | ⟨7, _⟩ => p1EpUnrestrBaseTail pp 7 z
  | ⟨8, _⟩ => p1EpUnrestrBaseTail pp 8 z
  | ⟨9, _⟩ => min 1 (p1JitSubTail pp 0 (pp.β_pair 0 * z)
      + p1JitSubTail pp 1 ((1 - pp.β_pair 0) * z))
  | ⟨10, _⟩ => min 1 (p1JitSubTail pp 2 (pp.β_pair 1 * z)
      + p1JitSubTail pp 3 ((1 - pp.β_pair 1) * z))
  | ⟨11, _⟩ => min 1 (p1JitSubTail pp 4 (pp.β_pair 2 * z)
      + p1JitSubTail pp 5 ((1 - pp.β_pair 2) * z))
  | ⟨12, _⟩ => min 1 (p1JitSubTail pp 6 (pp.β_pair 3 * z)
      + p1JitSubTail pp 7 ((1 - pp.β_pair 3) * z))
  | ⟨13, _⟩ => min 1 (p1JitSubTail pp 8 (pp.β_c13 w_ch 0 * z)
      + p1JitSubTail pp 9 (pp.β_c13 w_ch 1 * z)
      + p1CDiffTail pp w_ch (pp.β_c13 w_ch 2 * z)
      + p1CPosExcessTail pp w_ch 0 (pp.β_c13 w_ch 3 * z)
      + p1CPosExcessTail pp w_ch 1 (pp.β_c13 w_ch 4 * z))

omit [DecidableEq H] in
theorem p1CoordRestrCap_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (c : Fin 7) (i : Fin 14) : 0 ≤ p1CoordRestrCap jl c i := by
  fin_cases c <;> fin_cases i <;> dsimp only [p1CoordRestrCap]
  any_goals exact zero_le_one
  · exact esp.houtF.load_nonneg
  · exact esp.hhp0.load_nonneg
  · exact esp.hms0.load_nonneg
  · split_ifs
    · exact (jl.epSpec_valid 4).load_nonneg
    · exact le_rfl
  · exact le_min esp.hlpF.load_nonneg (esp.hlpF.longer_nonneg (fun _ _ => le_rfl) p1.hH_lpF_pos.le)
  · exact le_min zero_le_one (mul_nonneg esp.houtF.rate_nonneg p1.hH_lpF_pos.le)
  · exact esp.hlpF.load_nonneg

omit [DecidableEq H] in
theorem p1CaseSlFCap_nonneg {m : Told H R} {f : Member m} {j : H} (esp : WifiEpSpecs m f j)
    (c : Fin 7) : 0 ≤ p1CaseSlFCap esp c := by
  fin_cases c <;> dsimp only [p1CaseSlFCap]
  any_goals exact zero_le_one
  all_goals exact esp.hslF.load_nonneg

omit [DecidableEq H] in
private theorem p1EpLastZeroTail_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) {i : Fin 9} {withAge : Bool}
    (lz : EpLastZeroParams p1 i withAge)
    (hμlt : 0 < (jl.epSpec i).rate → (jl.epSpec i).rate₂ < (jl.epSpec i).rate₁) (e_thr z : ℝ) :
    0 ≤ p1EpLastZeroTail pp lz e_thr z := by
  unfold p1EpLastZeroTail; split_ifs with hr
  · exact lastZeroPostTail_nonneg (jl.epSpec_valid i) (hμlt hr) lz.hs0 lz.hs_strict lz.hstr0 e_thr
      lz.hδ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact le_rfl

omit [DecidableEq H] in
private theorem p1JitSubTail_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (q : Fin 10) (z : ℝ) :
    0 ≤ p1JitSubTail pp q z := by
  have ha : 0 < jl.jitA q := by
    fin_cases q <;> dsimp only [Piece1ExpJitLaws.jitA] <;>
      first | exact jl.ha_txF | exact jl.ha_ownF | exact jl.ha_rxJ | exact jl.ha_rx0 |
        exact jl.ha_txR | exact jl.ha_ownR
  have hd : 0 ≤ p1.jitThr q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitThr] <;>
      first | exact p1.hd_tx_U | exact p1.hd_tx_hi | exact p1.hd_own_U | exact p1.hd_own_hi |
        exact p1.hd_rx_U | exact p1.hd_rx_hi | exact p1.hd_rx_diff | exact p1.hd_rx_pos |
        exact p1.hx1_txR | exact (p1.hy1_ownR.trans (p1.hy12.trans p1.hy23))
  have hv0_0 : 0 ≤ (pp.jitP q).ew_0.v₀ := by linarith [(pp.jitP q).ew_0.hv₀]
  have hv1_0 : 0 ≤ (pp.jitP q).ew_0.v₁ := by linarith [(pp.jitP q).ew_0.hv₁]
  have hρ_0 := (pp.jitP q).ew_0.hρ
  have hv0_m0 : 0 ≤ (pp.jitP q).ew_m0.v₀ := by linarith [(pp.jitP q).ew_m0.hv₀]
  have hv1_m0 : 0 ≤ (pp.jitP q).ew_m0.v₁ := by linarith [(pp.jitP q).ew_m0.hv₁]
  have hρ_m0 := (pp.jitP q).ew_m0.hρ
  have hv0_b : ∀ r, 0 ≤ ((pp.jitP q).ew_b r).v₀ := fun r => by linarith [((pp.jitP q).ew_b r).hv₀]
  have hv1_b : ∀ r, 0 ≤ ((pp.jitP q).ew_b r).v₁ := fun r => by linarith [((pp.jitP q).ew_b r).hv₁]
  have hρ_b : ∀ r, 0 ≤ ((pp.jitP q).ew_b r).ρ := fun r => ((pp.jitP q).ew_b r).hρ
  fin_cases q <;> dsimp only [p1JitSubTail]
  · exact redrawnLindleyTail_nonneg ha hd _ _ _ _ _ _ _ _ hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyTail_nonneg ha hd _ _ _ _ _ _ _ _ hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyTail_nonneg ha hd _ _ _ _ _ _ _ _ hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z
  · exact redrawnLindleyPostTail_nonneg ha hd _ _ _ _ _ _ _ _ _ _
      hv0_m0 hv1_m0 hρ_m0 hv0_0 hv1_0 hρ_0 _ _ hv0_b hv1_b hρ_b z

omit [DecidableEq H] in
private theorem p1_ep_rate2_lt_rate1 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (i : Fin 5) (hr : 0 < (jl.epSpec ⟨i.1, by omega⟩).rate) :
    (jl.epSpec ⟨i.1, by omega⟩).rate₂ < (jl.epSpec ⟨i.1, by omega⟩).rate₁ := by
  fin_cases i
  · exact jl.hμ_hp0 hr
  · exact jl.hμ_outF hr
  · exact jl.hμ_lpF hr
  · exact jl.hμ_ms0 hr
  · dsimp only [Piece1ExpJitLaws.epSpec] at hr ⊢
    split_ifs with hα
    · rw [ite_eq_left hα] at hr
      dsimp only [scaleTwoPhaseEpisodes] at hr ⊢
      exact div_lt_div_of_pos_right (jl.hμ_cs hr) (one_div_pos.2 hα)
    · rw [ite_eq_right hα] at hr; exact jl.hμ_cs hr

omit [DecidableEq H] in
theorem p1CoordTail_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl)
    (c : Fin 7) (w_ch : ChWin pp.nBlk_ch) (i : Fin 14) (z : ℝ) :
    0 ≤ p1CoordTail pp c w_ch i z := by
  fin_cases i <;> dsimp only [p1CoordTail]
  · split_ifs
    · exact p1EpLastZeroTail_nonneg pp pp.lz_hp0 (p1_ep_rate2_lt_rate1 jl 0) 0 z
    · exact p1EpUnrestrBaseTail_nonneg pp 0 z
  · split_ifs
    · exact p1EpLastZeroTail_nonneg pp pp.lz_outF (p1_ep_rate2_lt_rate1 jl 1) 0 z
    · exact le_min (le_min zero_le_one (mul_nonneg esp.houtF.rate_nonneg p1.hH_lpF_pos.le))
        (p1EpUnrestrBaseTail_nonneg pp 1 z)
    · exact p1EpUnrestrBaseTail_nonneg pp 1 z
  · split_ifs
    · exact p1EpLastZeroTail_nonneg pp pp.lz_lpF (p1_ep_rate2_lt_rate1 jl 2) p1.H_lpF_cap z
    · exact p1EpLastZeroTail_nonneg pp pp.lz_lpF (p1_ep_rate2_lt_rate1 jl 2) 0 z
    · exact le_min zero_le_one (add_nonneg (p1EpUnrestrBaseTail_nonneg pp 2 z)
        (p1EpLastZeroTail_nonneg pp pp.lz_lpF (p1_ep_rate2_lt_rate1 jl 2) 0 z))
  · split_ifs
    · exact p1EpLastZeroTail_nonneg pp pp.lz_ms0 (p1_ep_rate2_lt_rate1 jl 3) 0 z
    · exact le_min zero_le_one (add_nonneg (p1EpUnrestrBaseTail_nonneg pp 3 z)
        (p1EpLastZeroTail_nonneg pp pp.lz_ms0 (p1_ep_rate2_lt_rate1 jl 3) 0 z))
  · split_ifs
    · exact p1EpLastZeroTail_nonneg pp pp.lz_cs (p1_ep_rate2_lt_rate1 jl 4) 0 z
    · exact le_min zero_le_one (add_nonneg (p1EpUnrestrBaseTail_nonneg pp 4 z)
        (p1EpLastZeroTail_nonneg pp pp.lz_cs (p1_ep_rate2_lt_rate1 jl 4) 0 z))
  · exact p1EpUnrestrBaseTail_nonneg pp 5 z
  · exact p1EpUnrestrBaseTail_nonneg pp 6 z
  · exact p1EpUnrestrBaseTail_nonneg pp 7 z
  · exact p1EpUnrestrBaseTail_nonneg pp 8 z
  · exact le_min zero_le_one (add_nonneg (p1JitSubTail_nonneg pp 0 _) (p1JitSubTail_nonneg pp 1 _))
  · exact le_min zero_le_one (add_nonneg (p1JitSubTail_nonneg pp 2 _) (p1JitSubTail_nonneg pp 3 _))
  · exact le_min zero_le_one (add_nonneg (p1JitSubTail_nonneg pp 4 _) (p1JitSubTail_nonneg pp 5 _))
  · exact le_min zero_le_one (add_nonneg (p1JitSubTail_nonneg pp 6 _) (p1JitSubTail_nonneg pp 7 _))
  -- Coord 13
  have h1 := p1JitSubTail_nonneg pp 8 (pp.β_c13 w_ch 0 * z)
  have h2 := p1JitSubTail_nonneg pp 9 (pp.β_c13 w_ch 1 * z)
  have hth_nn : 0 ≤ pl.tickHi := by
    unfold WifiArqPlan.tickHi
    have hlt := p1.hD_rev_lt_t34; have := pl.hD_rev
    nlinarith [Real.exp_pos (-m.clockTolerance), Real.exp_pos m.clockTolerance]
  have h3 : 0 ≤ p1CDiffTail pp w_ch (pp.β_c13 w_ch 2 * z) := by
    unfold p1CDiffTail
    exact revDiffLindleyPostTail_nonneg (f.txJitterRate_nonneg j) (f.jitterRate_pos j m.sender).le
      jl.ha_txR jl.ha_pktR jl.ha_pktR_le_txR hth_nn
      pp.ht_max_pos.le _ _ (pp.hη_diff w_ch) le_rfl _ _ (fun r => Fin.elim0 r) _
  have h4 : 0 ≤ p1CPosExcessTail pp w_ch 0 (pp.β_c13 w_ch 3 * z) := by
    unfold p1CPosExcessTail; dsimp only
    exact redrawnLindleyPostTail_nonneg jl.ha_ownR p1.hy1_ownR _ _ _ _ _ _ _ _ _ _
      (by linarith [(pp.cposP w_ch 0).ew.hv₀]) (by linarith [(pp.cposP w_ch 0).ew.hv₁])
      (pp.cposP w_ch 0).ew.hρ (by linarith [(pp.cposP w_ch 0).ew.hv₀])
      (by linarith [(pp.cposP w_ch 0).ew.hv₁]) (pp.cposP w_ch 0).ew.hρ _ _
      (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) _
  have h5 : 0 ≤ p1CPosExcessTail pp w_ch 1 (pp.β_c13 w_ch 4 * z) := by
    unfold p1CPosExcessTail; dsimp only
    exact redrawnLindleyPostTail_nonneg jl.ha_ownR (p1.hy1_ownR.trans p1.hy12) _ _ _ _ _ _ _ _ _ _
      (by linarith [(pp.cposP w_ch 1).ew.hv₀]) (by linarith [(pp.cposP w_ch 1).ew.hv₁])
      (pp.cposP w_ch 1).ew.hρ (by linarith [(pp.cposP w_ch 1).ew.hv₀])
      (by linarith [(pp.cposP w_ch 1).ew.hv₁]) (pp.cposP w_ch 1).ew.hρ _ _
      (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) _
  exact le_min zero_le_one (by linarith)

/-- Helper: positive-increment probability bound for an `EpisodeProcess`:
`P {ω | 0 < X ω (t + H) - X ω t} ≤ ENNReal.ofReal (min 1 (rate * H))`. -/
private theorem measure_ep_inc_pos_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rate : ℝ} {law : Measure ℝ} [IsProbabilityMeasure law]
    {X : Ω → Time → ℝ} (hX : EpisodeProcess rate law X P) (t : Time) {H_w : ℝ} (hH : 0 ≤ H_w) :
    P {ω | 0 < X ω (t + H_w) - X ω t} ≤ ENNReal.ofReal (min 1 (rate * H_w)) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hlaw := hX.law t (t + H_w) (by linarith)
  have hsub : t + H_w - t = H_w := by ring
  rw [hsub] at hlaw
  set c : ℝ≥0 := Real.toNNReal (rate * H_w)
  have hc : (c : ℝ) = rate * H_w := Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hH)
  have hpre : P {ω | 0 < X ω (t + H_w) - X ω t} = pauseLaw c law (Set.Ioi 0) := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]; rfl
  rw [hpre]
  have hp_prob : IsProbabilityMeasure (pauseLaw c law) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c law⟩
  have h0_le : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c law ({0} : Set ℝ) := by
    unfold pauseLaw
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine (le_tsum (f := fun n : ℕ => (poissonMeasure c {n} • sumLaw law n) {0})
      (0 : ℕ)).trans_eq' ?_
    simp only [smul_apply, smul_eq_mul, poissonMeasure_singleton, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, sumLaw]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  have hdisj : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 => by
    simp only [Set.mem_singleton_iff] at h0; exact (ne_of_gt hx) h0
  have h1 : pauseLaw c law (Set.Ioi 0) ≤ 1 - ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
    refine (measure_mono hdisj).trans ?_
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
    exact tsub_le_tsub_left h0_le 1
  refine h1.trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp := Real.add_one_le_exp (-(c : ℝ))
  linarith

omit [DecidableEq H] in
/-- Fixed-`d₀` marginal bound on `p1CaseSlF`. -/
theorem p1CaseSlF_prob_le {m : Told H R} {f : Member m} {j : H} (esp : WifiEpSpecs m f j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (c : Fin 7) (b : ℕ) (d₀ : Draw H R) :
    P {ω | p1CaseSlF f j c b d₀ (D ω)} ≤ ENNReal.ofReal (p1CaseSlFCap esp c) := by
  have _ := hD.prob
  rcases c with ⟨c, hc⟩
  interval_cases c
  all_goals
    first
    | exact prob_le_one.trans_eq ENNReal.ofReal_one.symm
    | exact esp.hslF.measure_pos_le
        (esp.hslF_r ▸ esp.hslF_l ▸ episodeProcess_stormLoss hD m.sender j) (readyAtM f b d₀)

omit [DecidableEq H] in
/-- Fixed-`d₀` marginal bound on `p1CaseRestr c i`. -/
theorem p1CoordRestr_prob_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (c : Fin 7) (i : Fin 14) (b : ℕ) (d₀ : Draw H R) :
    P {ω | p1CaseRestr p1 c i b d₀ (D ω)} ≤ ENNReal.ofReal (p1CoordRestrCap jl c i) := by
  have _ := hD.prob
  rcases c with ⟨c, hc⟩; rcases i with ⟨i, hi⟩
  interval_cases c <;> interval_cases i
  all_goals try exact prob_le_one.trans_eq ENNReal.ofReal_one.symm
  · exact esp.houtF.measure_pos_le (esp.houtF_r ▸ esp.houtF_l ▸ episodeProcess_outage hD m.sender j)
      (readyAtM f b d₀)
  · exact esp.hhp0.measure_pos_le (esp.hhp0_r ▸ esp.hhp0_l ▸ episodeProcess_hostPaused hD m.sender)
      (readyAtM f b d₀)
  · exact esp.hms0.measure_pos_le (esp.hms0_r ▸ esp.hms0_l ▸ episodeProcess_mediumStorm hD m.sender)
      (readyAtM f b d₀)
  · change P {ω | 0 < backlogM (p1.epPath 4 (D ω)) (readyAtM f b d₀ + p1.c0Shift)}
        ≤ ENNReal.ofReal (if 0 < p1.α_cs then (jl.epSpec 4).load else 0)
    by_cases hα : 0 < p1.α_cs
    · rw [ite_eq_left hα]
      have hep := episodeProcess_scale esp.hcs
        (esp.hcs_r ▸ esp.hcs_l ▸ episodeProcess_channelStorm hD) (one_div_pos.2 hα) jl.tilt_cs
      have heq : ∀ ω, p1.epPath 4 (D ω) = fun t => (1 / p1.α_cs) * (D ω).channelStorm t :=
        fun ω => by unfold Piece1Spec.epPath; exact ite_eq_left hα
      simp_rw [heq]
      have hsc : jl.epSpec 4 = scaleTwoPhaseEpisodes esp.cs (1 / p1.α_cs) jl.tilt_cs := by
        unfold Piece1ExpJitLaws.epSpec; exact ite_eq_left hα
      rw [hsc]
      exact (jl.hcs_sc_valid hα).measure_pos_le hep (readyAtM f b d₀ + p1.c0Shift)
    · rw [ite_eq_right hα, ENNReal.ofReal_zero]
      have hset : {ω | 0 < backlogM (p1.epPath 4 (D ω)) (readyAtM f b d₀ + p1.c0Shift)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have heq : p1.epPath 4 (D ω) = fun _ => 0 := by
          unfold Piece1Spec.epPath; exact ite_eq_right hα
        rw [heq, backlogM_eq_iSup (fun _ => continuousWithinAt_const)]
        exact ciSup_le fun q => by simp; exact_mod_cast q.2
      rw [hset, measure_empty]
  · change P {ω | p1.H_lpF_cap < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b d₀)}
        ≤ ENNReal.ofReal (min esp.lpF.load (esp.lpF.longer (fun u => Real.exp (-u)) p1.H_lpF_cap))
    rw [ENNReal.ofReal_min]
    have hep := esp.hlpF_r ▸ esp.hlpF_l ▸ episodeProcess_linkPaused hD m.sender j
    exact le_min ((measure_mono fun ω h => lt_trans p1.hH_lpF_pos h).trans
        (esp.hlpF.measure_pos_le hep _))
      (esp.hlpF.measure_gt_le (fun _ _ => le_rfl) hep _ p1.hH_lpF_pos.le)
  · change P {ω | 0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b d₀ + p1.H_lpF_cap)
          - valueAfter ((D ω).outage m.sender j) (readyAtM f b d₀)}
        ≤ ENNReal.ofReal (min 1 (esp.outF.rate * p1.H_lpF_cap))
    have hep := esp.houtF_r ▸ esp.houtF_l ▸ episodeProcess_outage hD m.sender j
    have _ := esp.houtF.subExp.prob
    have hcov : {ω | 0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b d₀ + p1.H_lpF_cap)
          - valueAfter ((D ω).outage m.sender j) (readyAtM f b d₀)}
        ≤ᵐ[P] {ω | 0 < (D ω).outage m.sender j (readyAtM f b d₀ + p1.H_lpF_cap)
          - (D ω).outage m.sender j (readyAtM f b d₀)} :=
      ae_of_all _ fun ω hω => by
        have hsh := hD.shaped ω
        change 0 < _ at hω ⊢
        rwa [valueAfter_eq (hsh.outage_right m.sender j _),
          valueAfter_eq (hsh.outage_right m.sender j _)] at hω
    exact (measure_mono_ae hcov).trans (measure_ep_inc_pos_le hep _ p1.hH_lpF_pos.le)
  · exact esp.hlpF.measure_pos_le
      (esp.hlpF_r ▸ esp.hlpF_l ▸ episodeProcess_linkPaused hD m.sender j) (readyAtM f b d₀)

open scoped Classical in
omit [DecidableEq H] in
/-- Helper: fixed-`d₀` `epLindleyPostTail` bound for episode `i : Fin 9` (without `D_age`). -/
private theorem epCoord_base_tail_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b) (i : Fin 9) (z : ℝ) :
    let cl : Ω → ℕ → Prop := fun ω =>
      Piece1Spec.cleanPastM (p1.epPath i (D ω)) (p1.epULo i b d₀) (p1.epUHi i b d₀)
    P {ω | z < realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) (cl ω)
            (fun n => if cl ω n then 0 else p1.epStepArr i) p1.K_start
          + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
              fun n => ¬ cl ω n).card : ℝ)}
      ≤ ENNReal.ofReal (p1EpUnrestrBaseTail pp i z) := by
  have _ := hD.prob
  intro cl
  unfold p1EpUnrestrBaseTail
  by_cases hr : 0 < (jl.epSpec i).rate
  · rw [ite_eq_left hr]
    have hX := jl.epPath_process hD i hr
    have hcov : {ω | z < realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) (cl ω)
            (fun n => if cl ω n then 0 else p1.epStepArr i) p1.K_start
          + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
              fun n => ¬ cl ω n).card : ℝ)}
        ≤ᵐ[P] {ω | z < realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ)
              (cleanPast (p1.epPath i (D ω)) (p1.epULo i b d₀) (p1.epUHi i b d₀))
              (fun n => if cleanPast (p1.epPath i (D ω)) (p1.epULo i b d₀) (p1.epUHi i b d₀) n
                then 0 else p1.epStepArr i) p1.K_start
            + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
                fun n => ¬ cleanPast (p1.epPath i (D ω)) (p1.epULo i b d₀) (p1.epUHi i b d₀) n
                ).card : ℝ)} := by
      refine ae_of_all _ fun ω hω => ?_
      have hcl_eq : cl ω = cleanPast (p1.epPath i (D ω)) (p1.epULo i b d₀) (p1.epUHi i b d₀) :=
        funext fun n => propext (Piece1Spec.cleanPastM_iff_cleanPast (hX.rightContinuous ω))
      change z < _ at hω ⊢; rwa [← hcl_eq]
    refine (measure_mono_ae hcov).trans ?_
    have hstepLo : 0 < pl.tickLo := mul_pos (Real.exp_pos _) (by
      have := p1.hD_rev_lt_t34; have := pl.hD_rev; nlinarith [Real.exp_pos (-m.clockTolerance)])
    have ha0 : 0 ≤ p1.epStepArr i := by
      fin_cases i <;> dsimp only [Piece1Spec.epStepArr] <;> norm_num
    have hB_pos : 0 < (p.arqBatchCap : ℝ) := by exact_mod_cast hbatch
    have hu_win : ∀ n < p1.K_start + pl.K_L,
        p1.epULo i b d₀ n ≤ p1.epUHi i b d₀ n
          ∧ p1.epUHi i b d₀ n - p1.epULo i b d₀ n ≤ ((pp.epUn i).s_shift : ℝ) * (pp.epUn i).δ := by
      intro n _
      have hlo_nn : 0 ≤ if n < p1.K_start then p1.epLoPre i else p1.epLoPost i := by
        have hbh1 : 0 ≤ blkHi1 m := mul_nonneg (Real.exp_pos _).le
          (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
        have h34 : 0 ≤ t34 m p := by
          unfold t34; have := p1.hD_rev_lt_t34; have := pl.hD_rev
          nlinarith [Real.exp_pos m.clockTolerance, Real.exp_pos (-m.clockTolerance)]
        have hth : 0 ≤ pl.tickHi := by
          unfold WifiArqPlan.tickHi; have hlt := p1.hD_rev_lt_t34
          have := pl.hD_rev
          nlinarith [Real.exp_pos (-m.clockTolerance), Real.exp_pos m.clockTolerance]
        have hWpre : 0 ≤ W_pre_lo sp := by
          unfold W_pre_lo; have := pl.hD_trig
          exact le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_left _ _)
        have hBst := cp.B_st_nonneg
        have := pl.hD_trig; have := pl.hΔ_pos; have := (f.roundTrip_pos m.sender j).le
        split_ifs
        · fin_cases i <;> dsimp only [Piece1Spec.epLoPre, Piece1Spec.W_rev_pre,
            Piece1Spec.W_hpj_pre]
          all_goals
            first | exact hWpre | exact le_rfl | exact le_trans (by linarith) (le_max_right _ _)
        · fin_cases i <;> dsimp only [Piece1Spec.epLoPost, Piece1Spec.W_hp0_post,
            Piece1Spec.W_fwd_post, Piece1Spec.W_cs_post, Piece1Spec.W_hpj_post]
          all_goals
            first | exact le_rfl | exact le_trans (by linarith) (le_max_left _ _) |
              exact le_trans (by linarith) (le_max_right _ _) | linarith
      have hhi_nn : 0 ≤ p1.epHiShift i := by
        fin_cases i <;> dsimp only [Piece1Spec.epHiShift]
        all_goals
          have := pl.hD_rev; have := sp.hD_f_nn; have := pl.hD_fwd
          have := (f.roundTrip_pos m.sender m.sender).le
          have := (f.roundTrip_pos j m.sender).le
          first | exact le_rfl | linarith | exact le_trans (by linarith) (le_max_left _ _)
      unfold Piece1Spec.epULo Piece1Spec.epUHi; constructor
      · linarith
      · split_ifs
        · linarith [(pp.epUn i).hs_shift_pre]
        · linarith [(pp.epUn i).hs_shift_post]
    have hu_step : ∀ n, n + 1 < p1.K_start + pl.K_L →
        pl.tickLo ≤ p1.epUHi i b d₀ (n + 1) - p1.epUHi i b d₀ n
          ∧ p1.epUHi i b d₀ (n + 1) - p1.epUHi i b d₀ n ≤ pl.tickHi := by
      intro n hn
      have hmem : -(p1.K_start : ℤ) + (n : ℤ) ∈ Finset.Ico (-(p1.K_start : ℤ) - 5)
          ((max pl.K_L p1.M_post_jit : ℤ) + 2) :=
        Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hgb' := hgb.1 _ hmem
      have hk1 : -(p1.K_start : ℤ) + ((n + 1 : ℕ) : ℤ) = -(p1.K_start : ℤ) + (n : ℤ) + 1 := by
        push_cast; ring
      unfold Piece1Spec.epUHi; rw [hk1]; constructor <;> linarith [hgb'.1, hgb'.2]
    exact measure_ep_lindley_add_post_tail_le (jl.epSpec_valid i) hX hstepLo (pp.epUn i).hδ
      (p1.hA_ep_nn i) (p1.hc_ep_nn i) (p1.c_ep_le_B i) ha0 (by linarith) hB_pos
      (pp.epUn i).hm_step (pp.epUn i).hmδ (by have := pl.hKL_pos; omega)
      hu_win hu_step (pp.epUn i).hblk_hi (pp.epUn i).hblk_cov z (pp.epUn i).hN_ab (pp.epUn i).kmax
  · rw [ite_eq_right hr]
    by_cases hz : z < p1.A_ep i
    · rw [ite_eq_left hz, ENNReal.ofReal_one]; exact prob_le_one
    · rw [ite_eq_right hz, ENNReal.ofReal_zero]
      have hae0 := jl.epPath_ae_zero_of_rate_zero hD i hr
      have hnull : {ω | z < realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) (cl ω)
              (fun n => if cl ω n then 0 else p1.epStepArr i) p1.K_start
            + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
                fun n => ¬ cl ω n).card : ℝ)} ≤ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hae0] with ω h0 hω
        have hpath0 : p1.epPath i (D ω) = fun _ => 0 := funext h0
        have hcl_all : ∀ n, cl ω n := fun n => by
          dsimp only [cl, Piece1Spec.cleanPastM]; rw [hpath0]
          have hrc0 : ∀ t, ContinuousWithinAt (fun _ : Time => (0 : ℝ)) (Set.Ici t) t :=
            fun _ => continuousWithinAt_const
          refine ⟨le_antisymm ?_ (backlogM_nonneg hrc0 _), by
            rw [valueAfter_eq (hrc0 _), valueAfter_eq (hrc0 _), sub_self]⟩
          rw [backlogM_eq_iSup hrc0]; exact ciSup_le fun q => by simp; exact_mod_cast q.2
        have hQ_le : ∀ N, realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) (cl ω)
              (fun n => if cl ω n then 0 else p1.epStepArr i) N ≤ p1.A_ep i := by
          intro N; induction N with
          | zero => simp [realLindley, max_eq_right (p1.hA_ep_nn i)]
          | succ n ih =>
            simp only [realLindley, hcl_all n, ↓reduceIte, add_zero]
            exact max_le (p1.hA_ep_nn i) (by linarith [p1.hc_ep_nn i])
        have hemp : (Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
            (fun n => ¬ cl ω n) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.2 fun n hn => (Finset.mem_filter.1 hn).2 (hcl_all n)
        change z < _ at hω; rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hω
        exact absurd (lt_of_lt_of_le hω (hQ_le p1.K_start)) (not_lt.2 (not_lt.1 hz))
      exact (measure_mono_ae hnull).trans (by simp)

omit [DecidableEq H] in
/-- Helper: fixed-`d₀` `lastZeroPostTail` bound for active episode `i : Fin 5` (`hp0, outF, lpF,
ms0, cs_sc`) at threshold `e_thresh ≥ 0`. -/
private theorem epCoord_lastZero_tail_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b)
    (i : Fin 5) {withAge : Bool} (lz : EpLastZeroParams p1 ⟨i.1, by omega⟩ withAge)
    (hage_match : withAge = decide (i.1 ∈ ({2, 3, 4} : Finset ℕ)))
    {e_thresh : ℝ} (he : 0 ≤ e_thresh) (z : ℝ) :
    let idx : Fin 9 := ⟨i.1, by omega⟩
    let c_sh : ℝ := if i.1 = 4 then p1.c0Shift else 0
    P {ω | e_thresh < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh)
        ∧ z < epCoordZM p1 idx b d₀ (D ω)}
      ≤ ENNReal.ofReal (p1EpLastZeroTail pp lz e_thresh z) := by
  classical
  have _ := hD.prob
  intro idx c_sh
  unfold p1EpLastZeroTail
  by_cases hr : 0 < (jl.epSpec idx).rate
  · rw [ite_eq_left hr]
    have hX := jl.epPath_process hD idx hr
    have hv := jl.epSpec_valid idx
    have hX_tame : ∀ᵐ ω ∂P, GenerativeWorld.Tame (p1.epPath idx (D ω)) :=
      ae_tame_of_subExp hX hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)
    let D_age : Ω → ℝ := fun ω =>
      if withAge then pureDelayAgeCardM pl b (p1.epPath idx (D ω)) c_sh (readyAtM f b d₀) d₀
      else 0
    have hD_eq : ∀ ω, epCoordZM p1 idx b d₀ (D ω)
        = realLindley (p1.A_ep idx) (p1.c_ep idx) (p.arqBatchCap : ℝ)
            (cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀))
            (fun n => if cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀) n
              then 0 else p1.epStepArr idx) p1.K_start
          + D_age ω
          + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
              fun n => ¬ cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀) n
              ).card : ℝ) := fun ω => by
      have hcl_eq : Piece1Spec.cleanPastM (p1.epPath idx (D ω))
            (p1.epULo idx b d₀) (p1.epUHi idx b d₀)
          = cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀) :=
        funext fun n => propext (Piece1Spec.cleanPastM_iff_cleanPast (hX.rightContinuous ω))
      unfold epCoordZM; dsimp only; rw [hcl_eq]; refine congrArg (fun x => _ + x + _) ?_
      dsimp only [D_age, idx, c_sh]
      fin_cases i <;> simp [hage_match] <;> rfl
    have hcov : {ω | e_thresh < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh)
          ∧ z < epCoordZM p1 idx b d₀ (D ω)}
        ≤ᵐ[P] {ω | e_thresh < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh)
          ∧ z < realLindley (p1.A_ep idx) (p1.c_ep idx) (p.arqBatchCap : ℝ)
              (cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀))
              (fun n => if cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀) n
                then 0 else p1.epStepArr idx) p1.K_start
            + (if GenerativeWorld.Tame (p1.epPath idx (D ω)) then D_age ω else 0)
            + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
                fun n => ¬ cleanPast (p1.epPath idx (D ω)) (p1.epULo idx b d₀) (p1.epUHi idx b d₀) n
                ).card : ℝ)} := by
      filter_upwards [hX_tame] with ω ht ⟨hbl, hz⟩
      refine ⟨hbl, ?_⟩; rw [ite_eq_left ht, ← hD_eq ω]; exact hz
    refine (measure_mono_ae hcov).trans ?_
    have hstepLo : 0 < pl.tickLo := mul_pos (Real.exp_pos _) (by
      have := p1.hD_rev_lt_t34; have := pl.hD_rev; nlinarith [Real.exp_pos (-m.clockTolerance)])
    have hB_pos : 0 < (p.arqBatchCap : ℝ) := by exact_mod_cast hbatch
    have ha0 : 0 ≤ p1.epStepArr idx := by
      fin_cases i <;> dsimp only [idx, Piece1Spec.epStepArr] <;> norm_num
    have hhi_nn : 0 ≤ p1.epHiShift idx := by
      fin_cases i <;> dsimp only [idx, Piece1Spec.epHiShift]
      all_goals
        have := pl.hD_rev; have := sp.hD_f_nn
        have := (f.roundTrip_pos m.sender m.sender).le; have := (f.roundTrip_pos j m.sender).le
        linarith
    have hu_pre : ∀ n < p1.K_start, p1.epULo idx b d₀ n ≤ p1.epUHi idx b d₀ n
        ∧ p1.epUHi idx b d₀ n - p1.epULo idx b d₀ n ≤ (lz.s_shift : ℝ) * lz.δ := fun n hn => by
      have hWpre : 0 ≤ W_pre_lo sp := by
        unfold W_pre_lo; have := pl.hD_trig
        have hbh : 0 ≤ blkHi1 m := mul_nonneg (Real.exp_pos _).le
          (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
        exact le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_left _ _)
      have hlo_nn : 0 ≤ p1.epLoPre idx := by
        fin_cases i <;> dsimp only [idx, Piece1Spec.epLoPre, Piece1Spec.W_rev_pre]
        · exact hWpre
        · exact hWpre
        · exact hWpre
        · exact hWpre
        · exact le_trans (by linarith [(f.roundTrip_pos m.sender j).le]) (le_max_left _ _)
      unfold Piece1Spec.epULo Piece1Spec.epUHi; rw [ite_eq_left hn]
      exact ⟨by linarith, by linarith [lz.hs_shift_pre]⟩
    have hstep_diff : ∀ {a c : ℤ}, -(p1.K_start : ℤ) - 5 ≤ a → a ≤ c →
        c ≤ (max pl.K_L p1.M_post_jit : ℤ) + 2 →
        ((c - a : ℤ) : ℝ) * pl.tickLo ≤ pl.gridTime b c d₀ - pl.gridTime b a d₀
          ∧ pl.gridTime b c d₀ - pl.gridTime b a d₀ ≤ ((c - a : ℤ) : ℝ) * pl.tickHi := by
      intro a c ha hac hc
      obtain ⟨k, hk⟩ : ∃ k : ℕ, c = a + (k : ℤ) := ⟨(c - a).toNat, by omega⟩
      subst hk; induction k with
      | zero => simp
      | succ m' ih =>
        obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
        have hstep := hgb.1 (a + (m' : ℤ)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have heq1 : a + ((m' + 1 : ℕ) : ℤ) = a + (m' : ℤ) + 1 := by push_cast; ring
        have heq2 : ((a + ((m' + 1 : ℕ) : ℤ) - a : ℤ) : ℝ) = ((m' : ℕ) : ℝ) + 1 := by
          push_cast; ring
        have heq3 : ((a + (m' : ℤ) - a : ℤ) : ℝ) = ((m' : ℕ) : ℝ) := by push_cast; ring
        rw [heq2, heq1]; rw [heq3] at h1 h2; constructor <;> linarith
    have hu_post : ∀ n, p1.K_start ≤ n → n < p1.K_start + pl.K_L →
        p1.epULo idx b d₀ n ≤ p1.epUHi idx b d₀ n
          ∧ p1.epUHi idx b d₀ n - p1.epULo idx b d₀ n ≤ (lz.s_shift_post : ℝ) * lz.δ
          ∧ readyAtM f b d₀ + c_sh ≤ p1.epUHi idx b d₀ n
          ∧ p1.epUHi idx b d₀ n < readyAtM f b d₀ + c_sh + (lz.N_post_cells : ℝ) * lz.δ := by
      intro n hn1 hn2
      have hlo_nn : 0 ≤ p1.epLoPost idx := by
        have hbh1 : 0 ≤ blkHi1 m := mul_nonneg (Real.exp_pos _).le
          (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
        have hth : 0 ≤ pl.tickHi := by
          unfold WifiArqPlan.tickHi; have hlt := p1.hD_rev_lt_t34
          have := pl.hD_rev
          nlinarith [Real.exp_pos (-m.clockTolerance), Real.exp_pos m.clockTolerance]
        have := pl.hD_trig; have := cp.B_st_nonneg
        have h34 : 0 ≤ t34 m p := by
          unfold t34; have := p1.hD_rev_lt_t34; have := pl.hD_rev
          nlinarith [Real.exp_pos m.clockTolerance, Real.exp_pos (-m.clockTolerance)]
        fin_cases i <;> dsimp only [idx, Piece1Spec.epLoPost, Piece1Spec.W_hp0_post,
          Piece1Spec.W_fwd_post, Piece1Spec.W_cs_post]
        all_goals
          first | exact le_trans (by linarith) (le_max_left _ _) |
            exact le_trans (by linarith) (le_max_right _ _)
      have hge0 : 0 ≤ -(p1.K_start : ℤ) + (n : ℤ) := by omega
      have hleK : -(p1.K_start : ℤ) + (n : ℤ) ≤ (pl.K_L - 1 : ℕ) := by
        have := pl.hKL_pos; omega
      have hdiff0 := hstep_diff (a := 0) (c := -(p1.K_start : ℤ) + (n : ℤ))
        (by omega) hge0 (by omega)
      have hnn0 : 0 ≤ ((-(p1.K_start : ℤ) + (n : ℤ) - 0 : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : 0 ≤ -(p1.K_start : ℤ) + (n : ℤ) - 0)) hstepLo.le
      have hle_hi : ((-(p1.K_start : ℤ) + (n : ℤ) - 0 : ℤ) : ℝ) * pl.tickHi
          ≤ ((pl.K_L - 1 : ℕ) : ℝ) * pl.tickHi :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
          -(p1.K_start : ℤ) + (n : ℤ) - 0 ≤ (pl.K_L - 1 : ℕ)))
          (le_trans hstepLo.le (hgb.1 0 (Finset.mem_Ico.2 ⟨by omega, by omega⟩) |> fun h =>
            le_trans h.1 h.2))
      have hcsh_nn : 0 ≤ c_sh := by
        dsimp only [c_sh]; split_ifs
        · unfold Piece1Spec.c0Shift; exact mul_nonneg (by norm_num) (f.roundTrip_pos _ _).le
        · exact le_rfl
      have hcsh_le : c_sh + pl.τ_can ≤ p1.epHiShift idx := by
        fin_cases i <;> dsimp only [idx, c_sh, Piece1Spec.epHiShift, Piece1Spec.c0Shift]
        all_goals
          simp only [Nat.reduceEqDiff, ↓reduceIte]
          have := p1.hτ_D_rev; have := sp.hD_f_nn
          have := (f.roundTrip_pos m.sender m.sender).le; have := (f.roundTrip_pos j m.sender).le
          linarith
      have hcap_le_rd := hgb.2.2.1 b (Finset.mem_range.2 (Nat.lt_succ_self b))
      have hrd_le_cap := hgb.2.2.2.1
      have hcap_le_u0 := hgb.2.2.2.2.1
      have hu0_le := hgb.2.2.2.2.2
      have hD_trig := pl.hD_trig
      unfold Piece1Spec.epULo Piece1Spec.epUHi; rw [ite_eq_right (not_lt.2 hn1)]
      refine ⟨by linarith, by linarith [lz.hs_shift_post], by linarith, ?_⟩
      linarith [lz.hN_post]
    have hu_step : ∀ n, n + 1 < p1.K_start + pl.K_L →
        pl.tickLo ≤ p1.epUHi idx b d₀ (n + 1) - p1.epUHi idx b d₀ n
          ∧ p1.epUHi idx b d₀ (n + 1) - p1.epUHi idx b d₀ n ≤ pl.tickHi := fun n hn => by
      have hgb' := hgb.1 (-(p1.K_start : ℤ) + (n : ℤ)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hk1 : -(p1.K_start : ℤ) + ((n + 1 : ℕ) : ℤ) = -(p1.K_start : ℤ) + (n : ℤ) + 1 := by
        push_cast; ring
      unfold Piece1Spec.epUHi; rw [hk1]; constructor <;> linarith [hgb'.1, hgb'.2]
    have hcut_past : ∀ r : Fin lz.M_s, ∀ n < p1.K_start - lz.k_cut r,
        p1.epUHi idx b d₀ n ≤ readyAtM f b d₀ + c_sh - lz.s_grid (r.1 + 1) := by
      intro r n hn
      have hdiff := hstep_diff (a := -(p1.K_start : ℤ) + (n : ℤ)) (c := 0)
        (by omega) (by omega) (by omega)
      have hge_cut : ((lz.k_cut r + 1 : ℕ) : ℝ) * pl.tickLo
          ≤ ((0 - (-(p1.K_start : ℤ) + (n : ℤ)) : ℤ) : ℝ) * pl.tickLo :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
          (lz.k_cut r + 1 : ℕ) ≤ 0 - (-(p1.K_start : ℤ) + (n : ℤ)))) hstepLo.le
      have hcsh_nn : 0 ≤ c_sh := by
        dsimp only [c_sh]; split_ifs
        · unfold Piece1Spec.c0Shift; exact mul_nonneg (by norm_num) (f.roundTrip_pos _ _).le
        · exact le_rfl
      have hcap_le_rd := hgb.2.2.1 b (Finset.mem_range.2 (Nat.lt_succ_self b))
      have hu0_le := hgb.2.2.2.2.2
      unfold Piece1Spec.epUHi; linarith [lz.hcut_past r]
    have hD_age : ∀ ω, e_thresh < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh) →
        ∃ T ≤ readyAtM f b d₀ + c_sh,
          (∀ r ∈ Set.Icc T (readyAtM f b d₀ + c_sh), 0 < backlogM (p1.epPath idx (D ω)) r)
          ∧ ∀ r : Fin lz.M_s, readyAtM f b d₀ + c_sh - lz.s_grid (r.1 + 1) ≤ T →
              (if GenerativeWorld.Tame (p1.epPath idx (D ω)) then D_age ω else 0)
                ≤ lz.fAge r := fun ω hbl => by
      by_cases ht : GenerativeWorld.Tame (p1.epPath idx (D ω))
      · rw [ite_eq_left ht]
        by_cases hw : withAge = true
        · obtain ⟨T, hT1, hT2, hT3⟩ :=
            (pureDelayAgeCardM_goodBase_age hgb (hX.monotone ω) (hX.rightContinuous ω) ht c_sh).2
              he hbl (M_s := lz.M_s) (s := lz.s_grid)
          refine ⟨T, hT1, hT2, fun r hr => ?_⟩
          dsimp only [D_age, EpLastZeroParams.fAge]
          simp only [hw, ↓reduceIte]
          exact hT3 r hr
        · refine ⟨readyAtM f b d₀ + c_sh, le_rfl, fun r hr => ?_, fun r _ => ?_⟩
          · rw [le_antisymm hr.2 hr.1]; linarith
          · simp [D_age, EpLastZeroParams.fAge, hw]
      · rw [ite_eq_right ht]
        refine ⟨readyAtM f b d₀ + c_sh, le_rfl, fun r hr => ?_, fun r _ => ?_⟩
        · rw [le_antisymm hr.2 hr.1]; linarith
        · unfold EpLastZeroParams.fAge; split_ifs <;> positivity
    exact measure_lastZero_coupled_post_tail_le hv (p1_ep_rate2_lt_rate1 jl i hr) hX hX_tame
      (readyAtM f b d₀ + c_sh) he lz.hs0 lz.hs_strict lz.hstr0 lz.hstr_lt hstepLo lz.hδ
      (p1.hA_ep_nn idx) (p1.hc_ep_nn idx) (p1.c_ep_le_B idx) ha0 (by linarith) hB_pos
      lz.hm_step lz.hmδ hu_pre hu_post hu_step lz.hcut_le hcut_past hD_age
      lz.hblk_lo lz.hblk_le lz.hblk_hi lz.hblk_cov pp.hh_grid pp.N_grid lz.hm_grid lz.hN_ab
      lz.kmax lz.Nf lz.Ns z
  · rw [ite_eq_right hr, ENNReal.ofReal_zero]
    have hae0 := jl.epPath_ae_zero_of_rate_zero hD idx hr
    have hnull : {ω | e_thresh < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh)
        ∧ z < epCoordZM p1 idx b d₀ (D ω)} ≤ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hae0] with ω h0 ⟨hbl, _⟩
      have hpath0 : p1.epPath idx (D ω) = fun _ => 0 := funext h0
      rw [hpath0, backlogM_eq_iSup (fun _ => continuousWithinAt_const)] at hbl
      have hle0 : (⨆ q : {q : ℚ // 0 ≤ q}, (0 : ℝ) - 0 - (q.1 : ℝ)) ≤ 0 :=
        ciSup_le fun q => by simp; exact_mod_cast q.2
      linarith
    exact (measure_mono_ae hnull).trans (by simp)

omit [DecidableEq H] in
/-- Extract a genuinely `Measurable` a.e.-equal version of an `AEMeasurable` `EpisodeProcess`,
preserving pointwise `zero`, `monotone`, `rightContinuous`, `increments`, and `law`. -/
private theorem epProcess_measurable_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} {μ : Measure ℝ} {C : Ω → Time → ℝ}
    (hC_aem : AEMeasurable C P) (hC : EpisodeProcess r μ C P) :
    ∃ C' : Ω → Time → ℝ, Measurable C' ∧ C' =ᵐ[P] C ∧ EpisodeProcess r μ C' P := by
  classical
  let C_m := hC_aem.mk C
  have hnull : P {ω | C ω ≠ C_m ω} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hC_aem.ae_eq_mk
  obtain ⟨N₀, hsub, hN0_m, hN0_0⟩ := exists_measurable_superset_of_null hnull
  let C' : Ω → Time → ℝ := fun ω => if ω ∈ N₀ then (fun _ => 0) else C_m ω
  have hC'_m : Measurable C' := Measurable.ite hN0_m measurable_const hC_aem.measurable_mk
  have hC'_ae : C' =ᵐ[P] C := by
    filter_upwards [compl_mem_ae_iff.2 hN0_0] with ω hω
    dsimp only [C']; rw [ite_eq_right hω]
    exact (not_not.1 fun h => hω (hsub h)).symm
  refine ⟨C', hC'_m, hC'_ae, ⟨hC.prob, hC.rate_nonneg, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ω; by_cases h : ω ∈ N₀
    · simp only [C', ite_eq_left h]
    · dsimp only [C']; rw [ite_eq_right h, (not_not.1 fun hn => h (hsub hn)).symm]; exact hC.zero ω
  · intro ω; by_cases h : ω ∈ N₀
    · simp only [C', ite_eq_left h]; exact fun _ _ _ => le_rfl
    · dsimp only [C']; rw [ite_eq_right h, (not_not.1 fun hn => h (hsub hn)).symm]
      exact hC.monotone ω
  · intro ω t; by_cases h : ω ∈ N₀
    · simp only [C', ite_eq_left h]; exact continuousWithinAt_const
    · dsimp only [C']; rw [ite_eq_right h, (not_not.1 fun hn => h (hsub hn)).symm]
      exact hC.rightContinuous ω t
  · intro n t ht
    exact (hC.increments n t ht).congr fun i => hC'_ae.symm.mono fun ω h => by dsimp only; rw [h]
  · intro s t hst
    exact (hC.law s t hst).congr (hC'_ae.symm.mono fun ω h => by dsimp only; rw [h])

omit [DecidableEq H] in
/-- Extract a genuinely `Measurable` a.e.-equal version of an `infinitePi (expMeasure a)`
level sequence along with coordinate independence and marginal exponential laws. -/
private theorem infinitePi_exp_measurable_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℤ → ℝ} {a : ℝ} (ha : 0 < a)
    (hlaw : HasLaw L (Measure.infinitePi fun _ : ℤ => expMeasure a) P) :
    ∃ L' : Ω → ℤ → ℝ, Measurable L' ∧ L' =ᵐ[P] L
      ∧ iIndepFun (fun z' ω => L' ω z') P
      ∧ ∀ z', HasLaw (fun ω => L' ω z') (expMeasure a) P := by
  let L' := hlaw.aemeasurable.mk L
  have hL'_m : Measurable L' := hlaw.aemeasurable.measurable_mk
  have hL'_ae : L' =ᵐ[P] L := hlaw.aemeasurable.ae_eq_mk.symm
  have hlaw' : HasLaw L' (Measure.infinitePi fun _ : ℤ => expMeasure a) P :=
    hlaw.congr hL'_ae
  have _ := isProbabilityMeasure_expMeasure ha
  have hcoord : ∀ z', HasLaw (fun ω => L' ω z') (expMeasure a) P := fun z' =>
    ⟨(measurable_pi_apply z').comp_aemeasurable hlaw'.aemeasurable, by
      change Measure.map ((fun f : ℤ → ℝ => f z') ∘ L') P = _
      rw [← Measure.map_map (measurable_pi_apply z') hL'_m, hlaw'.map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure a) z').map_eq]⟩
  refine ⟨L', hL'_m, hL'_ae, ?_, hcoord⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpi_ind : iIndepFun (fun (z' : ℤ) (g : ℤ → ℝ) => g z')
      (Measure.infinitePi fun _ : ℤ => expMeasure a) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => expMeasure a) (X := fun _ x => x)
      (fun _ => measurable_id)
  have h1 := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hpi_ind S hsets
  have hpre : (⋂ z' ∈ S, (fun ω => L' ω z') ⁻¹' sets z')
      = L' ⁻¹' (⋂ z' ∈ S, (fun g : ℤ → ℝ => g z') ⁻¹' sets z') := by ext ω; simp
  have hmS : MeasurableSet (⋂ z' ∈ S, (fun g : ℤ → ℝ => g z') ⁻¹' sets z') :=
    Finset.measurableSet_biInter S fun z' hz' => (measurable_pi_apply z') (hsets z' hz')
  rw [hpre, ← Measure.map_apply hL'_m hmS, hlaw'.map_eq, h1]
  refine Finset.prod_congr rfl fun z' hz' => ?_
  rw [← hlaw'.map_eq, Measure.map_apply hL'_m ((measurable_pi_apply z') (hsets z' hz'))]; rfl

open scoped Classical in
/-- Helper: fixed-`d₀` tail bound for redrawn-jitter sub-queue `q : Fin 10`. -/
private theorem jitSub_tail_le [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl}
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    {p1 : Piece1Spec sp cp esp ps} {jl : Piece1ExpJitLaws esp p1}
    (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b) (q : Fin 10) (z : ℝ) :
    P {ω | z < jitSubZM p1 q b d₀ (D ω)} ≤ ENNReal.ofReal (p1JitSubTail pp q z) := by
  have _ := hD.prob
  have hstepLo : 0 < pl.tickLo := mul_pos (Real.exp_pos _) (by
    have := p1.hD_rev_lt_t34; have := pl.hD_rev; nlinarith [Real.exp_pos (-m.clockTolerance)])
  have hstep_diff : ∀ {a c : ℤ}, -(p1.K_start : ℤ) - 5 ≤ a → a ≤ c →
      c ≤ (max pl.K_L p1.M_post_jit : ℤ) + 2 →
      ((c - a : ℤ) : ℝ) * pl.tickLo ≤ pl.gridTime b c d₀ - pl.gridTime b a d₀
        ∧ pl.gridTime b c d₀ - pl.gridTime b a d₀ ≤ ((c - a : ℤ) : ℝ) * pl.tickHi := by
    intro a c ha hac hc
    obtain ⟨k, hk⟩ : ∃ k : ℕ, c = a + (k : ℤ) := ⟨(c - a).toNat, by omega⟩
    subst hk; induction k with
    | zero => simp
    | succ m' ih =>
      obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
      have hstep := hgb.1 (a + (m' : ℤ)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have heq1 : a + ((m' + 1 : ℕ) : ℤ) = a + (m' : ℤ) + 1 := by push_cast; ring
      have heq2 : ((a + ((m' + 1 : ℕ) : ℤ) - a : ℤ) : ℝ) = ((m' : ℕ) : ℝ) + 1 := by
        push_cast; ring
      have heq3 : ((a + (m' : ℤ) - a : ℤ) : ℝ) = ((m' : ℕ) : ℝ) := by push_cast; ring
      rw [heq2, heq1]; rw [heq3] at h1 h2; constructor <;> linarith
  have hind_part : ∀ (ptC ptL : Part H R), ptC ≠ ptL →
      ∀ (fC : Draw H R → Time → ℝ) (fL : Draw H R → ℤ → ℝ),
      Measurable fC → Measurable fL →
      (∀ d, fC (keepDraw {ptC} d) = fC d) → (∀ d, fL (keepDraw {ptL} d) = fL d) →
      IndepFun (fun ω => fC (D ω)) (fun ω => fL (D ω)) P := by
    intro ptC ptL hne fC fL hfC hfL hCeq hLeq
    have hdis : Disjoint ({ptC} : Set (Part H R)) {ptL} := Set.disjoint_singleton.2 hne
    have h1 := (indepFun_keepDraw_of_disjoint hD hdis).comp hfC hfL
    simpa only [Function.comp_def, hCeq, hLeq] using h1
  have hCL_ex : ∃ (C' : Ω → Time → ℝ) (L' : Ω → ℤ → ℝ),
      0 ≤ p1JitRate f j q ∧ 0 < jl.jitA q
      ∧ Measurable C' ∧ Measurable L'
      ∧ C' =ᵐ[P] (fun ω => p1.jitCount q (D ω)) ∧ L' =ᵐ[P] (fun ω => p1.jitLevel q (D ω))
      ∧ EpisodeProcess (p1JitRate f j q) (Measure.dirac 1) C' P
      ∧ iIndepFun (fun z' ω => L' ω z') P
      ∧ (∀ z', HasLaw (fun ω => L' ω z') (expMeasure (jl.jitA q)) P)
      ∧ IndepFun C' L' P := by
    have hmk : ∀ {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
        {fC : Draw H R → Time → ℝ} {fL : Draw H R → ℤ → ℝ}
        (hfC : Measurable fC) (hfL : Measurable fL)
        (hC : EpisodeProcess r (Measure.dirac 1) (fun ω => fC (D ω)) P)
        (hL : HasLaw (fun ω => fL (D ω)) (Measure.infinitePi fun _ : ℤ => expMeasure a) P)
        (hind : IndepFun (fun ω => fC (D ω)) (fun ω => fL (D ω)) P),
        ∃ (C' : Ω → Time → ℝ) (L' : Ω → ℤ → ℝ),
          0 ≤ r ∧ 0 < a ∧ Measurable C' ∧ Measurable L'
          ∧ C' =ᵐ[P] (fun ω => fC (D ω)) ∧ L' =ᵐ[P] (fun ω => fL (D ω))
          ∧ EpisodeProcess r (Measure.dirac 1) C' P
          ∧ iIndepFun (fun z' ω => L' ω z') P
          ∧ (∀ z', HasLaw (fun ω => L' ω z') (expMeasure a) P)
          ∧ IndepFun C' L' P := by
      intro r a hr ha fC fL hfC hfL hC hL hind
      obtain ⟨C', hmC', hC'_ae, hC'_ep⟩ :=
        epProcess_measurable_version (hfC.comp_aemeasurable hD.aemeasurable) hC
      obtain ⟨L', hmL', hL'_ae, hL'_ind, hL'_law⟩ :=
        infinitePi_exp_measurable_version ha hL
      exact ⟨C', L', hr, ha, hmC', hmL', hC'_ae, hL'_ae, hC'_ep, hL'_ind, hL'_law,
        hind.congr hC'_ae.symm hL'_ae.symm⟩
    fin_cases q <;> dsimp only [p1JitRate, Piece1ExpJitLaws.jitA, Piece1Spec.jitCount,
      Piece1Spec.jitLevel]
    any_goals
      exact hmk (f.txJitterRate_nonneg m.sender) jl.ha_txF
        ((measurable_pi_apply m.sender).comp measurable_draw_txJitterCount)
        ((measurable_pi_apply m.sender).comp measurable_draw_txJitterLevel)
        (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg m.sender)
          (hD.txJitterCount_law m.sender))
        (jl.hlaw_txF ▸ hD.txJitterLevel_law m.sender)
        (hind_part (.txJitterCount m.sender) (.txJitterLevel m.sender) (by intro h; cases h) _ _
          ((measurable_pi_apply m.sender).comp measurable_draw_txJitterCount)
          ((measurable_pi_apply m.sender).comp measurable_draw_txJitterLevel)
          (fun _ => by
            change keepParts _ _ (.txJitterCount m.sender) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl)
          (fun _ => by
            change keepParts _ _ (.txJitterLevel m.sender) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl))
    any_goals
      exact hmk (f.jitterRate_pos m.sender j).le jl.ha_ownF
        ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount))
        ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel))
        (episodeProcess_of_isEpisodePath (f.jitterRate_pos m.sender j).le
          (hD.jitterCount_law m.sender j))
        (jl.hlaw_ownF ▸ hD.jitterLevel_law m.sender j)
        (hind_part (.jitterCount m.sender j) (.jitterLevel m.sender j) (by intro h; cases h) _ _
          ((measurable_pi_apply j).comp
            ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount))
          ((measurable_pi_apply j).comp
            ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel))
          (fun _ => by
            change keepParts _ _ (.jitterCount m.sender j) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl)
          (fun _ => by
            change keepParts _ _ (.jitterLevel m.sender j) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl))
    any_goals
      exact hmk (f.rxJitterRate_nonneg j) jl.ha_rxJ
        ((measurable_pi_apply j).comp measurable_draw_rxJitterCount)
        ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel)
        (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j))
        (jl.hlaw_rxJ ▸ hD.rxJitterLevel_law j)
        (hind_part (.rxJitterCount j) (.rxJitterLevel j) (by intro h; cases h) _ _
          ((measurable_pi_apply j).comp measurable_draw_rxJitterCount)
          ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel)
          (fun _ => by
            change keepParts _ _ (.rxJitterCount j) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl)
          (fun _ => by
            change keepParts _ _ (.rxJitterLevel j) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl))
    any_goals
      exact hmk (f.rxJitterRate_nonneg m.sender) jl.ha_rx0
        ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
        ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
        (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg m.sender)
          (hD.rxJitterCount_law m.sender))
        (jl.hlaw_rx0 ▸ hD.rxJitterLevel_law m.sender)
        (hind_part (.rxJitterCount m.sender) (.rxJitterLevel m.sender) (by intro h; cases h) _ _
          ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
          ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
          (fun _ => by
            change keepParts _ _ (.rxJitterCount m.sender) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl)
          (fun _ => by
            change keepParts _ _ (.rxJitterLevel m.sender) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl))
    · exact hmk (f.txJitterRate_nonneg j) jl.ha_txR
        ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
        ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
        (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
        (jl.hlaw_txR ▸ hD.txJitterLevel_law j)
        (hind_part (.txJitterCount j) (.txJitterLevel j) (by intro h; cases h) _ _
          ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
          ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
          (fun _ => by
            change keepParts _ _ (.txJitterCount j) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl)
          (fun _ => by
            change keepParts _ _ (.txJitterLevel j) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl))
    · exact hmk (f.jitterRate_pos j m.sender).le jl.ha_ownR
        ((measurable_pi_apply m.sender).comp
          ((measurable_pi_apply j).comp measurable_draw_jitterCount))
        ((measurable_pi_apply m.sender).comp
          ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
        (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
          (hD.jitterCount_law j m.sender))
        (jl.hlaw_ownR ▸ hD.jitterLevel_law j m.sender)
        (hind_part (.jitterCount j m.sender) (.jitterLevel j m.sender) (by intro h; cases h) _ _
          ((measurable_pi_apply m.sender).comp
            ((measurable_pi_apply j).comp measurable_draw_jitterCount))
          ((measurable_pi_apply m.sender).comp
            ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
          (fun _ => by
            change keepParts _ _ (.jitterCount j m.sender) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl)
          (fun _ => by
            change keepParts _ _ (.jitterLevel j m.sender) = _
            unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl))
  obtain ⟨C', L', hr_q, ha_q, hmC, hmL, hC'_ae, hL'_ae, hCep, hLiid, hLlaw, hindCL⟩ := hCL_ex
  have hd_q : 0 ≤ p1.jitThr q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitThr] <;>
      first | exact p1.hd_tx_U | exact p1.hd_tx_hi | exact p1.hd_own_U | exact p1.hd_own_hi |
        exact p1.hd_rx_U | exact p1.hd_rx_hi | exact p1.hd_rx_diff | exact p1.hd_rx_pos |
        exact p1.hx1_txR | exact (p1.hy1_ownR.trans (p1.hy12.trans p1.hy23))
  have hcB : p1.c_jit q ≤ p1.jitPreB q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitPreB]
    any_goals exact le_rfl
    all_goals exact p1.c_jit_le_B _
  have ha0 : 0 ≤ p1.jitStepArr q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitStepArr] <;> positivity
  have hB_pos : 0 < (p.arqBatchCap : ℝ) := by exact_mod_cast hbatch
  have hw_pre : 0 < p1.jitPreB q + p1.jitStepArr q := by
    have hc := p1.hc_jit_nn q
    have hq_pos : ∀ k : Fin 10, (k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 4) → p1.jitStepArr k = 5 := by
      rintro ⟨k, hk⟩ h024; rcases h024 with rfl | rfl | rfl <;> rfl
    have hq_B : ∀ k : Fin 10, ¬(k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 4)
        → p1.jitPreB k = (p.arqBatchCap : ℝ) := by
      rintro ⟨k, hk⟩ hne; interval_cases k
      all_goals first | rfl | (exfalso; apply hne; simp)
    by_cases h024 : q.1 = 0 ∨ q.1 = 2 ∨ q.1 = 4
    · rw [hq_pos q h024]; linarith
    · rw [hq_B q h024]; linarith
  have hhit_ae : ∀ᵐ ω ∂P,
      redrawnWindowHitM (p1.jitCount q (D ω)) (p1.jitLevel q (D ω))
        (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q)
      = redrawnWindowHit (C' ω) (L' ω) (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) := by
    filter_upwards [hC'_ae, hL'_ae] with ω hCeq hLeq
    rw [← hCeq, ← hLeq]
    exact funext fun n => propext (redrawnWindowHitM_iff (hCep.rightContinuous ω))
  let hjp := pp.jitP q
  have hbh1 : 0 ≤ blkHi1 m := mul_nonneg (Real.exp_pos _).le
    (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
  have hbh : 0 ≤ blkHi m := mul_nonneg (Real.exp_pos _).le
    (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
  have hWpipe : 0 ≤ p1.W_pipe_lo := by
    unfold Piece1Spec.W_pipe_lo; have := pl.hD_trig
    exact le_trans (by linarith) (le_max_right _ _)
  have hwin_all : ∀ n < p1JitPreK p1 q + p1JitPostM p1 q,
      p1.jitULo q b d₀ n ≤ p1.jitUHi q b d₀ n
        ∧ p1.jitUHi q b d₀ n - p1.jitULo q b d₀ n ≤ p1JitWCell p1 q := by
    intro n hn
    have hth : 0 ≤ pl.tickHi := by
      have := hgb.1 0 (Finset.mem_Ico.2 ⟨by omega, by omega⟩); linarith
    have h34 : 0 ≤ t34 m p := by
      unfold t34; have := p1.hD_rev_lt_t34; have := pl.hD_rev
      nlinarith [Real.exp_pos m.clockTolerance, Real.exp_pos (-m.clockTolerance)]
    have hWU : 0 ≤ p1.W_U_eff := by
      unfold Piece1Spec.W_U_eff W_U; have := (f.roundTrip_pos m.sender j).le
      have := (Nat.cast_nonneg (α := ℝ) (trigLagTicks pl))
      nlinarith
    have hstep_b := hgb.1 (-(p1.K_start : ℤ) + (n : ℤ) - 1) (Finset.mem_Ico.2 ⟨by omega, by
      have := p1.hK_ge
      dsimp only [p1JitPreK, p1JitPostM] at hn; split_ifs at hn <;> omega⟩)
    have hstep_b_eq : -(p1.K_start : ℤ) + (n : ℤ) - 1 + 1 = -(p1.K_start : ℤ) + (n : ℤ) := by ring
    rw [hstep_b_eq] at hstep_b
    have hm1 := le_max_left (pl.D_rev + t34 m p) (pl.tickHi + t34 m p)
    have hm2 := le_max_left (pl.D_rev + t34 m p) (pl.tickHi + t34 m p + sp.D_f)
    have hm3 := le_max_left (pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe)
      (pl.tickHi + t34 m p + pl.D_fwd)
    have := pl.hD_rev; have := sp.hD_f_nn; have := p1.hD_pipe_nn; have := pl.hD_fwd
    have := (f.roundTrip_pos m.sender j).le
    fin_cases q <;> dsimp only [Piece1Spec.jitULo, Piece1Spec.jitUHi, p1JitWCell] <;>
      (try split_ifs) <;> exact ⟨by linarith, by linarith⟩
  let u_lo' : ℕ → Time := fun n =>
    let uk := pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d₀
    match q with
    | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => uk - p1.W_U_eff
    | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => uk - p1.W_pipe_lo
    | ⟨6, _⟩ => pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ) - 1) d₀
    | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => uk - 3 * pl.tickHi
  have hu_le : ∀ n, u_lo' n ≤ p1.jitULo q b d₀ n := fun n => by
    fin_cases q <;> dsimp only [u_lo', Piece1Spec.jitULo]
    any_goals exact le_rfl
    all_goals split_ifs <;> linarith
  have hwin' : ∀ n < p1JitPreK p1 q + p1JitPostM p1 q,
      u_lo' n ≤ p1.jitUHi q b d₀ n ∧ p1.jitUHi q b d₀ n - u_lo' n ≤ p1JitWCell p1 q := by
    intro n hn
    obtain ⟨h1, h2⟩ := hwin_all n hn
    refine ⟨(hu_le n).trans h1, ?_⟩
    fin_cases q <;> dsimp only [u_lo', Piece1Spec.jitUHi, p1JitWCell]
    all_goals linarith
  have hstep' : ∀ n, n + 1 < p1JitPreK p1 q + p1JitPostM p1 q →
      pl.tickLo ≤ u_lo' (n + 1) - u_lo' n ∧ u_lo' (n + 1) - u_lo' n ≤ pl.tickHi := by
    intro n hn
    have hK_eq : p1JitPreK p1 q + p1JitPostM p1 q ≤ p1.K_start + max pl.K_L p1.M_post_jit := by
      have := p1.hK_ge
      dsimp only [p1JitPreK, p1JitPostM]; split_ifs <;> omega
    fin_cases q <;> dsimp only [u_lo']
    any_goals
      have hgb' := hgb.1 (-(p1.K_start : ℤ) + (n : ℤ)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hk1 : -(p1.K_start : ℤ) + ((n + 1 : ℕ) : ℤ) = -(p1.K_start : ℤ) + (n : ℤ) + 1 := by
        push_cast; ring
      rw [hk1]; constructor <;> linarith [hgb'.1, hgb'.2]
    · have hgb' := hgb.1 (-(p1.K_start : ℤ) + (n : ℤ) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hk1 : -(p1.K_start : ℤ) + ((n + 1 : ℕ) : ℤ) - 1
          = -(p1.K_start : ℤ) + (n : ℤ) - 1 + 1 := by push_cast; ring
      rw [hk1]; constructor <;> linarith [hgb'.1, hgb'.2]
  have hhit_mono : ∀ ω n,
      redrawnWindowHit (C' ω) (L' ω) (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n →
      redrawnWindowHit (C' ω) (L' ω) u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n := by
    rintro ω n ⟨z', hz1, hz2, hgt⟩
    exact ⟨z', (Int.floor_mono (hCep.monotone ω (hu_le n))).trans hz1, hz2, hgt⟩
  have hQ_mono : ∀ ω N,
      realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
        (fun n => ¬ redrawnWindowHit (C' ω) (L' ω)
          (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n)
        (fun n => if ¬ redrawnWindowHit (C' ω) (L' ω)
          (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q) N
      ≤ realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
          (fun n => ¬ redrawnWindowHit (C' ω) (L' ω) u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n)
          (fun n => if ¬ redrawnWindowHit (C' ω) (L' ω)
            u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q) N := by
    intro ω N
    exact realLindley_mono_clean (p1.hc_jit_nn q) hcB
      (fun n => by split_ifs <;> linarith)
      (fun n h h1 => h (hhit_mono ω n h1))
      (fun n => by
        by_cases h1 : redrawnWindowHit (C' ω) (L' ω)
          (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n
        · have h2 := hhit_mono ω n h1; simp [h1, h2]
        · simp only [h1, not_false_eq_true, ↓reduceIte]; split_ifs <;> linarith) N
  have hpre_bound : p1JitPostM p1 q = 0 →
      P {ω | z < realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
        (fun n => ¬ redrawnWindowHit (C' ω) (L' ω) u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n)
        (fun n => if ¬ redrawnWindowHit (C' ω) (L' ω)
          u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q)
        (p1JitPreK p1 q)}
      ≤ ENNReal.ofReal (redrawnLindleyTail (jl.jitA q) (p1.jitThr q) hjp.δ_c (p1JitWCell p1 q)
          pl.tickHi (p1.c_jit q) (p1.jitPreB q + p1.jitStepArr q) (p1.A_jit q) hjp.m_mult
          (p1JitPreK p1 q) hjp.ew_0.θ hjp.ew_0.v₀ hjp.ew_0.v₁ hjp.ew_0.ρ hjp.blkLo hjp.blkHi
          (fun r => (hjp.ew_b r).θ) (fun r => (hjp.ew_b r).v₀) (fun r => (hjp.ew_b r).v₁)
          (fun r => (hjp.ew_b r).ρ) z) := fun hM0 =>
    measure_redrawn_realLindley_tail_le hr_q ha_q hstepLo hjp.hδ_c hd_q (p1.hA_jit_nn q)
      (p1.hc_jit_nn q) hcB ha0 hw_pre hmC hmL hCep hLiid hLlaw hindCL hjp.hm_mult hjp.hmult
      (fun n hn => hwin' n (by omega)) (fun n hn => hstep' n (by omega))
      hjp.ew_0.hθ hjp.ew_0.hv₀ hjp.ew_0.hv₁ hjp.ew_0.hρ hjp.ew_0.hA0 hjp.ew_0.hA1
      hjp.hblk_lo hjp.hblk_le hjp.hblk_hi hjp.hblk_cov
      (fun r => (hjp.ew_b r).hθ) (fun r => (hjp.ew_b r).hv₀) (fun r => (hjp.ew_b r).hv₁)
      (fun r => (hjp.ew_b r).hρ) (fun r => (hjp.ew_b r).hA0) (fun r => (hjp.ew_b r).hA1) z
  have hpost_bound : 1 ≤ p1JitPostM p1 q → 0 < p1.jitPostWt q →
      P {ω | z < realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
          (fun n => ¬ redrawnWindowHit (C' ω) (L' ω) u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n)
          (fun n => if ¬ redrawnWindowHit (C' ω) (L' ω)
            u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q)
          (p1JitPreK p1 q)
        + p1.jitPostWt q * (((Finset.Ico (p1JitPreK p1 q)
            (p1JitPreK p1 q + p1JitPostM p1 q)).filter fun n =>
            redrawnWindowHit (C' ω) (L' ω) u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n).card : ℝ)}
      ≤ ENNReal.ofReal (redrawnLindleyPostTail (jl.jitA q) (p1.jitThr q) hjp.δ_c (p1JitWCell p1 q)
          pl.tickHi (p1.c_jit q) (p1.jitPreB q + p1.jitStepArr q) (p1.jitPostWt q) (p1.A_jit q)
          hjp.m_mult (p1JitPreK p1 q) (p1JitPostM p1 q)
          hjp.ew_m0.θ hjp.ew_m0.v₀ hjp.ew_m0.v₁ hjp.ew_m0.ρ
          hjp.ew_0.θ hjp.ew_0.v₀ hjp.ew_0.v₁ hjp.ew_0.ρ hjp.blkLo hjp.blkHi
          (fun r => (hjp.ew_b r).θ) (fun r => (hjp.ew_b r).v₀) (fun r => (hjp.ew_b r).v₁)
          (fun r => (hjp.ew_b r).ρ) z) := fun hM_pos hw_post =>
    measure_redrawn_lindley_add_post_tail_le hr_q ha_q hstepLo hjp.hδ_c hd_q
      (p1.hA_jit_nn q) (p1.hc_jit_nn q) hcB ha0 hw_pre hw_post hmC hmL hCep hLiid hLlaw hindCL
      hjp.hm_mult hM_pos hjp.hmult hwin' hstep'
      hjp.ew_m0.hθ hjp.ew_m0.hv₀ hjp.ew_m0.hv₁ hjp.ew_m0.hρ hjp.ew_m0.hA0 hjp.ew_m0.hA1
      hjp.ew_0.hθ hjp.ew_0.hv₀ hjp.ew_0.hv₁ hjp.ew_0.hρ hjp.ew_0.hA0 hjp.ew_0.hA1
      hjp.hblk_hi hjp.hblk_cov
      (fun r => (hjp.ew_b r).hθ) (fun r => (hjp.ew_b r).hv₀) (fun r => (hjp.ew_b r).hv₁)
      (fun r => (hjp.ew_b r).hρ) (fun r => (hjp.ew_b r).hA0) (fun r => (hjp.ew_b r).hA1) z
  have hcov_pre : ∀ (hM0 : p1JitPostM p1 q = 0),
      (∀ ω, jitSubZM p1 q b d₀ (D ω) = realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
        (fun n => ¬ redrawnWindowHitM (p1.jitCount q (D ω)) (p1.jitLevel q (D ω))
          (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n)
        (fun n => if ¬ redrawnWindowHitM (p1.jitCount q (D ω)) (p1.jitLevel q (D ω))
          (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q)
        (p1JitPreK p1 q)) →
      P {ω | z < jitSubZM p1 q b d₀ (D ω)}
        ≤ ENNReal.ofReal (redrawnLindleyTail (jl.jitA q) (p1.jitThr q) hjp.δ_c (p1JitWCell p1 q)
          pl.tickHi (p1.c_jit q) (p1.jitPreB q + p1.jitStepArr q) (p1.A_jit q) hjp.m_mult
          (p1JitPreK p1 q) hjp.ew_0.θ hjp.ew_0.v₀ hjp.ew_0.v₁ hjp.ew_0.ρ hjp.blkLo hjp.blkHi
          (fun r => (hjp.ew_b r).θ) (fun r => (hjp.ew_b r).v₀) (fun r => (hjp.ew_b r).v₁)
          (fun r => (hjp.ew_b r).ρ) z) := fun hM0 hdef => by
    refine (measure_mono_ae ?_).trans (hpre_bound hM0)
    filter_upwards [hhit_ae] with ω heq hω
    change z < jitSubZM p1 q b d₀ (D ω) at hω
    rw [hdef ω] at hω; simp only [heq] at hω
    exact lt_of_lt_of_le hω (hQ_mono ω _)
  have hcov_post : ∀ (hM_pos : 1 ≤ p1JitPostM p1 q) (hw_post : 0 < p1.jitPostWt q),
      (∀ ω, jitSubZM p1 q b d₀ (D ω) = realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
          (fun n => ¬ redrawnWindowHitM (p1.jitCount q (D ω)) (p1.jitLevel q (D ω))
            (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n)
          (fun n => if ¬ redrawnWindowHitM (p1.jitCount q (D ω)) (p1.jitLevel q (D ω))
            (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q)
          (p1JitPreK p1 q)
        + p1.jitPostWt q * (((Finset.Ico (p1JitPreK p1 q)
            (p1JitPreK p1 q + p1JitPostM p1 q)).filter fun n =>
            redrawnWindowHitM (p1.jitCount q (D ω)) (p1.jitLevel q (D ω))
              (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n).card : ℝ)) →
      P {ω | z < jitSubZM p1 q b d₀ (D ω)}
        ≤ ENNReal.ofReal (redrawnLindleyPostTail (jl.jitA q) (p1.jitThr q) hjp.δ_c
          (p1JitWCell p1 q) pl.tickHi (p1.c_jit q) (p1.jitPreB q + p1.jitStepArr q)
          (p1.jitPostWt q) (p1.A_jit q) hjp.m_mult (p1JitPreK p1 q) (p1JitPostM p1 q)
          hjp.ew_m0.θ hjp.ew_m0.v₀ hjp.ew_m0.v₁ hjp.ew_m0.ρ
          hjp.ew_0.θ hjp.ew_0.v₀ hjp.ew_0.v₁ hjp.ew_0.ρ hjp.blkLo hjp.blkHi
          (fun r => (hjp.ew_b r).θ) (fun r => (hjp.ew_b r).v₀) (fun r => (hjp.ew_b r).v₁)
          (fun r => (hjp.ew_b r).ρ) z) := fun hM_pos hw_post hdef => by
    refine (measure_mono_ae ?_).trans (hpost_bound hM_pos hw_post)
    filter_upwards [hhit_ae] with ω heq hω
    change z < jitSubZM p1 q b d₀ (D ω) at hω
    rw [hdef ω] at hω; simp only [heq] at hω
    have hcard_le : (((Finset.Ico (p1JitPreK p1 q) (p1JitPreK p1 q + p1JitPostM p1 q)).filter
          fun n => redrawnWindowHit (C' ω) (L' ω)
            (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n).card : ℝ)
        ≤ (((Finset.Ico (p1JitPreK p1 q) (p1JitPreK p1 q + p1JitPostM p1 q)).filter
          fun n => redrawnWindowHit (C' ω) (L' ω) u_lo' (p1.jitUHi q b d₀) (p1.jitThr q) n
          ).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun n hn => by
        obtain ⟨hnI, hhit⟩ := Finset.mem_filter.1 hn
        exact Finset.mem_filter.2 ⟨hnI, hhit_mono ω n hhit⟩
    have hQ1 := hQ_mono ω (p1JitPreK p1 q)
    change z < _
    nlinarith
  have hKsub : p1.K_start - 3 + (pl.K_L + 3) = p1.K_start + pl.K_L := by
    have := p1.hK_ge; omega
  have hKL_pos := pl.hKL_pos
  unfold p1JitSubTail
  by_cases h024 : q.1 = 0 ∨ q.1 = 2 ∨ q.1 = 4
  · rw [ite_eq_left h024]
    refine hcov_pre (by unfold p1JitPostM; exact ite_eq_left h024) fun ω => ?_
    have hdef : ∀ k : Fin 10, (k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 4) →
        jitSubZM p1 k b d₀ (D ω) = realLindley (p1.A_jit k) (p1.c_jit k) (p1.jitPreB k)
          (fun n => ¬ redrawnWindowHitM (p1.jitCount k (D ω)) (p1.jitLevel k (D ω))
            (p1.jitULo k b d₀) (p1.jitUHi k b d₀) (p1.jitThr k) n)
          (fun n => if ¬ redrawnWindowHitM (p1.jitCount k (D ω)) (p1.jitLevel k (D ω))
            (p1.jitULo k b d₀) (p1.jitUHi k b d₀) (p1.jitThr k) n then 0 else p1.jitStepArr k)
          (p1JitPreK p1 k) := by
      rintro ⟨k, hk⟩ hk0; rcases hk0 with rfl | rfl | rfl <;> rfl
    exact hdef q h024
  · rw [ite_eq_right h024]
    have hM_pos : 1 ≤ p1JitPostM p1 q := by
      dsimp only [p1JitPostM, Piece1Spec.M_post_jit]; split_ifs <;> omega
    have hw_post : 0 < p1.jitPostWt q := by
      have hwt : ∀ k : Fin 10, ¬(k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 4) → 0 < p1.jitPostWt k := by
        rintro ⟨k, hk⟩ hne; interval_cases k
        all_goals first
          | (change 0 < (2 * p.arqBatchCap : ℝ); positivity)
          | (change 0 < (p.arqBatchCap : ℝ); exact hB_pos)
          | (exfalso; apply hne; simp)
      exact hwt q h024
    refine hcov_post hM_pos hw_post fun ω => ?_
    have hdef : ∀ k : Fin 10, ¬(k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 4) →
        jitSubZM p1 k b d₀ (D ω) = realLindley (p1.A_jit k) (p1.c_jit k) (p1.jitPreB k)
            (fun n => ¬ redrawnWindowHitM (p1.jitCount k (D ω)) (p1.jitLevel k (D ω))
              (p1.jitULo k b d₀) (p1.jitUHi k b d₀) (p1.jitThr k) n)
            (fun n => if ¬ redrawnWindowHitM (p1.jitCount k (D ω)) (p1.jitLevel k (D ω))
              (p1.jitULo k b d₀) (p1.jitUHi k b d₀) (p1.jitThr k) n then 0 else p1.jitStepArr k)
            (p1JitPreK p1 k)
          + p1.jitPostWt k * (((Finset.Ico (p1JitPreK p1 k)
              (p1JitPreK p1 k + p1JitPostM p1 k)).filter fun n =>
              redrawnWindowHitM (p1.jitCount k (D ω)) (p1.jitLevel k (D ω))
                (p1.jitULo k b d₀) (p1.jitUHi k b d₀) (p1.jitThr k) n).card : ℝ) := by
      rintro ⟨k, hk⟩ hne; interval_cases k
      · exact absurd (by simp) hne
      · rfl
      · exact absurd (by simp) hne
      · rfl
      · exact absurd (by simp) hne
      · rfl
      · rfl
      · change _ = _ + _ * (((Finset.Ico (p1.K_start - 3)
            (p1.K_start - 3 + (pl.K_L + 3))).filter _).card : ℝ); rw [hKsub]; rfl
      · change _ = _ + _ * (((Finset.Ico (p1.K_start - 3)
            (p1.K_start - 3 + (pl.K_L + 3))).filter _).card : ℝ); rw [hKsub]; rfl
      · change _ = _ + _ * (((Finset.Ico (p1.K_start - 3)
            (p1.K_start - 3 + (pl.K_L + 3))).filter _).card : ℝ); rw [hKsub]; rfl
    exact hdef q h024

/-- Helper: fixed-`d₀` tail bound on `p1CDiffTerm` via `measure_revDiff_lindley_post_tail_le`
at `K = 0`. -/
private theorem cDiff_tail_le [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl}
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    {p1 : Piece1Spec sp cp esp ps} {jl : Piece1ExpJitLaws esp p1}
    (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b)
    (w_ch : ChWin pp.nBlk_ch) (z : ℝ) :
    let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
    P {ω | z < p1CDiffTerm p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) b k_lo M_d d₀ (D ω)}
      ≤ ENNReal.ofReal (p1CDiffTail pp w_ch z) := by
  have _ := hD.prob
  intro k_lo M_d
  set t_max := p1TMax p1
  set δ_g := t_max / (pp.L_bins : ℝ)
  set θ := pp.θ_ch w_ch
  set w_post := ((Real.exp (θ * (p.arqBatchCap : ℝ)) - 1) / θ) * Real.exp (jl.a_pktR * δ_g)
  have hw_post : 0 < w_post := by
    have hB : 0 < (p.arqBatchCap : ℝ) := by exact_mod_cast hbatch
    have hθ := pp.hθ_ch w_ch
    have he1 : 0 < Real.exp (θ * (p.arqBatchCap : ℝ)) - 1 :=
      sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hθ hB))
    exact mul_pos (div_pos he1 hθ) (Real.exp_pos _)
  let u : Fin (0 + M_d + 1) → Time := fun i => pl.gridTime b (k_lo + (i.1 : ℤ)) d₀
  have hm_hi_le : chWinHi p1.K_eff pp.blkHi_ch w_ch ≤ p1.K_eff := by
    cases w_ch with
    | none => exact Nat.zero_le _
    | some o => cases o with
      | none => exact le_rfl
      | some i => exact pp.hblk_ch_hi i
  have hstep_pos : 0 < pl.tickLo := mul_pos (Real.exp_pos _) (by
    have := p1.hD_rev_lt_t34; have := pl.hD_rev; nlinarith [Real.exp_pos (-m.clockTolerance)])
  have hu_step : ∀ k : Fin (0 + M_d),
      u k.castSucc ≤ u k.succ ∧ u k.succ - u k.castSucc ≤ pl.tickHi := fun k => by
    have hmem : k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(p1.K_start : ℤ) - 5)
        ((max pl.K_L p1.M_post_jit : ℤ) + 2) := by
      have hKe := p1.K_eff_add_two
      dsimp only [k_lo, M_d] at k ⊢
      cases w_ch with
      | none =>
        dsimp only [chWinFbLo, chWinFbCount] at k ⊢
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      | some o =>
        dsimp only [chWinFbLo, chWinFbCount] at k ⊢
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := hgb.1 _ hmem
    have heq : k_lo + ((k.1 + 1 : ℕ) : ℤ) = k_lo + (k.1 : ℤ) + 1 := by push_cast; ring
    dsimp only [u, Fin.val_castSucc, Fin.val_succ]; rw [heq]
    exact ⟨by linarith, h1.2⟩
  have hth_nn : 0 ≤ pl.tickHi := by
    have := hgb.1 0 (Finset.mem_Ico.2 ⟨by omega, by omega⟩); linarith
  obtain ⟨C1', hmC1, hC1_ae, hC1⟩ := epProcess_measurable_version
    (((measurable_pi_apply j).comp measurable_draw_txJitterCount).comp_aemeasurable hD.aemeasurable)
    (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
  obtain ⟨C2', hmC2, hC2_ae, hC2⟩ := epProcess_measurable_version
    (((measurable_pi_apply m.sender).comp
      ((measurable_pi_apply j).comp measurable_draw_jitterCount)).comp_aemeasurable hD.aemeasurable)
    (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
      (hD.jitterCount_law j m.sender))
  obtain ⟨L1', hmL1, hL1_ae, hL1_ind, hL1_law⟩ :=
    infinitePi_exp_measurable_version jl.ha_txR (jl.hlaw_txR ▸ hD.txJitterLevel_law j)
  obtain ⟨L2', hmL2, hL2_ae, hL2_ind, hL2_law⟩ :=
    infinitePi_exp_measurable_version jl.ha_pktR
      (jl.ha_ownR_eq_pktR ▸ jl.hlaw_ownR ▸ hD.jitterLevel_law j m.sender)
  have hind_CL0 : IndepFun (fun ω => ((D ω).txJitterCount j, (D ω).jitterCount j m.sender))
      (fun ω => ((D ω).txJitterLevel j, (D ω).jitterLevel j m.sender)) P := by
    have hdis : Disjoint ({Part.txJitterCount j, Part.jitterCount j m.sender} : Set (Part H R))
        {Part.txJitterLevel j, Part.jitterLevel j m.sender} := by
      refine Set.disjoint_left.2 fun pt h1 h2 => ?_
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    have h1 := (indepFun_keepDraw_of_disjoint hD hdis).comp
      (((measurable_pi_apply j).comp measurable_draw_txJitterCount).prodMk
        ((measurable_pi_apply m.sender).comp
          ((measurable_pi_apply j).comp measurable_draw_jitterCount)))
      (((measurable_pi_apply j).comp measurable_draw_txJitterLevel).prodMk
        ((measurable_pi_apply m.sender).comp
          ((measurable_pi_apply j).comp measurable_draw_jitterLevel)))
    have ha1 : ∀ d : Draw H R, (keepDraw {Part.txJitterCount j, Part.jitterCount j m.sender}
        d).txJitterCount j = d.txJitterCount j := fun _ => by
      change keepParts _ _ (.txJitterCount j) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_insert _ _)]; rfl
    have ha2 : ∀ d : Draw H R, (keepDraw {Part.txJitterCount j, Part.jitterCount j m.sender}
        d).jitterCount j m.sender = d.jitterCount j m.sender := fun _ => by
      change keepParts _ _ (.jitterCount j m.sender) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_insert_of_mem _ (Set.mem_singleton _))]; rfl
    have hb1 : ∀ d : Draw H R, (keepDraw {Part.txJitterLevel j, Part.jitterLevel j m.sender}
        d).txJitterLevel j = d.txJitterLevel j := fun _ => by
      change keepParts _ _ (.txJitterLevel j) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_insert _ _)]; rfl
    have hb2 : ∀ d : Draw H R, (keepDraw {Part.txJitterLevel j, Part.jitterLevel j m.sender}
        d).jitterLevel j m.sender = d.jitterLevel j m.sender := fun _ => by
      change keepParts _ _ (.jitterLevel j m.sender) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_insert_of_mem _ (Set.mem_singleton _))]; rfl
    simpa only [Function.comp_def, ha1, ha2, hb1, hb2] using h1
  have hind_C0 : IndepFun (fun ω => (D ω).txJitterCount j)
      (fun ω => (D ω).jitterCount j m.sender) P := by
    have hdis : Disjoint ({Part.txJitterCount j} : Set (Part H R))
        {Part.jitterCount j m.sender} := Set.disjoint_singleton.2 (by intro h; cases h)
    have h1 := (indepFun_keepDraw_of_disjoint hD hdis).comp
      ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount))
    have ha1 : ∀ d : Draw H R, (keepDraw {Part.txJitterCount j} d).txJitterCount j
        = d.txJitterCount j := fun _ => by
      change keepParts _ _ (.txJitterCount j) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl
    have ha2 : ∀ d : Draw H R, (keepDraw {Part.jitterCount j m.sender} d).jitterCount j m.sender
        = d.jitterCount j m.sender := fun _ => by
      change keepParts _ _ (.jitterCount j m.sender) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl
    simpa only [Function.comp_def, ha1, ha2] using h1
  have hind_L0 : IndepFun (fun ω => (D ω).txJitterLevel j)
      (fun ω => (D ω).jitterLevel j m.sender) P := by
    have hdis : Disjoint ({Part.txJitterLevel j} : Set (Part H R))
        {Part.jitterLevel j m.sender} := Set.disjoint_singleton.2 (by intro h; cases h)
    have h1 := (indepFun_keepDraw_of_disjoint hD hdis).comp
      ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
    have hb1 : ∀ d : Draw H R, (keepDraw {Part.txJitterLevel j} d).txJitterLevel j
        = d.txJitterLevel j := fun _ => by
      change keepParts _ _ (.txJitterLevel j) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl
    have hb2 : ∀ d : Draw H R, (keepDraw {Part.jitterLevel j m.sender} d).jitterLevel j m.sender
        = d.jitterLevel j m.sender := fun _ => by
      change keepParts _ _ (.jitterLevel j m.sender) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl
    simpa only [Function.comp_def, hb1, hb2] using h1
  have hC_pair_ae : (fun ω => ((D ω).txJitterCount j, (D ω).jitterCount j m.sender))
      =ᵐ[P] fun ω => (C1' ω, C2' ω) := by
    filter_upwards [hC1_ae, hC2_ae] with ω h1 h2; exact Prod.ext h1.symm h2.symm
  have hL_pair_ae : (fun ω => ((D ω).txJitterLevel j, (D ω).jitterLevel j m.sender))
      =ᵐ[P] fun ω => (L1' ω, L2' ω) := by
    filter_upwards [hL1_ae, hL2_ae] with ω h1 h2; exact Prod.ext h1.symm h2.symm
  have hind_CL : IndepFun (fun ω => (C1' ω, C2' ω)) (fun ω => (L1' ω, L2' ω)) P :=
    hind_CL0.congr hC_pair_ae hL_pair_ae
  have hind_C : IndepFun C1' C2' P := hind_C0.congr hC1_ae.symm hC2_ae.symm
  have hind_L : IndepFun L1' L2' P := hind_L0.congr hL1_ae.symm hL2_ae.symm
  have hmain := measure_revDiff_lindley_post_tail_le (K := 0) (M := M_d) (u := u)
    (fun k => (hu_step k).1) (fun k => (hu_step k).2) (f.txJitterRate_nonneg j)
    (f.jitterRate_pos j m.sender).le jl.ha_txR jl.ha_pktR jl.ha_pktR_le_txR pp.ht_max_pos.le
    le_rfl le_rfl zero_le_one zero_lt_one hw_post hth_nn hmC1 hmC2 hmL1 hmL2 hC1 hC2
    hL1_law hL2_law hL1_ind hL2_ind hind_CL hind_C hind_L (pp.hη_diff w_ch) le_rfl
    (nBlk := 0) (blkLo := Fin.elim0) (blkHi := Fin.elim0) (fun r => Fin.elim0 r)
    (fun m' h1 h2 => by omega) (ηb := Fin.elim0) (fun r => Fin.elim0 r) z
  have hcov : {ω | z < p1CDiffTerm p1 jl.a_pktR pp.L_bins θ b k_lo M_d d₀ (D ω)}
      ≤ᵐ[P] {ω | z < realLindley 0 0 1 (fun _ => True)
            (fun i => 1 * if hi : i < 0 + M_d then
              let u0 := u ⟨i, by omega⟩
              let u1 := u ⟨i + 1, by omega⟩
              let A := if ⌊C1' ω u0⌋ < ⌊C1' ω u1⌋ then L1' ω ⌊C1' ω u0⌋ else 0
              let B := if ⌊C2' ω u0⌋ < ⌊C2' ω u1⌋ then L2' ω ⌊C2' ω u0⌋ else 0
              Real.exp (-jl.a_pktR * max 0 (t_max - (A + B))) else 0) 0
          + w_post * ∑ i ∈ Finset.Ico 0 (0 + M_d),
              if hi : i < 0 + M_d then
                let u0 := u ⟨i, by omega⟩
                let u1 := u ⟨i + 1, by omega⟩
                let A := if ⌊C1' ω u0⌋ < ⌊C1' ω u1⌋ then L1' ω ⌊C1' ω u0⌋ else 0
                let B := if ⌊C2' ω u0⌋ < ⌊C2' ω u1⌋ then L2' ω ⌊C2' ω u0⌋ else 0
                Real.exp (-jl.a_pktR * max 0 (t_max - (A + B))) else 0} := by
    filter_upwards [hD.ae_regular, hC1_ae, hC2_ae, hL1_ae, hL2_ae] with ω hd hc1 hc2 hl1 hl2 hω
    have hsh := hD.shaped ω
    change z < p1CDiffTerm p1 jl.a_pktR pp.L_bins θ b k_lo M_d d₀ (D ω) at hω
    change z < _
    simp only [realLindley, max_self, zero_add, Nat.Ico_zero_eq_range]
    have hsum_eq : ∑ k : Fin M_d, Real.exp (-jl.a_pktR * min t_max (max 0
          (t_max - revDiffABD pl b (k_lo + (k.1 : ℤ) + 1) d₀ (D ω))))
        = ∑ i ∈ Finset.range M_d, if hi : i < M_d then
            let u0 := u ⟨i, by omega⟩
            let u1 := u ⟨i + 1, by omega⟩
            let A := if ⌊C1' ω u0⌋ < ⌊C1' ω u1⌋ then L1' ω ⌊C1' ω u0⌋ else 0
            let B := if ⌊C2' ω u0⌋ < ⌊C2' ω u1⌋ then L2' ω ⌊C2' ω u0⌋ else 0
            Real.exp (-jl.a_pktR * max 0 (t_max - (A + B))) else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        Real.exp (-jl.a_pktR * min t_max (max 0
          (t_max - revDiffABD pl b (k_lo + (i : ℤ) + 1) d₀ (D ω))))) M_d]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiM : i < M_d := Finset.mem_range.1 hi
      rw [dite_eq_left hiM]
      have hab_eq : revDiffABD pl b (k_lo + (i : ℤ) + 1) d₀ (D ω)
          = (if ⌊C1' ω (u ⟨i, by omega⟩)⌋ < ⌊C1' ω (u ⟨i + 1, by omega⟩)⌋
              then L1' ω ⌊C1' ω (u ⟨i, by omega⟩)⌋ else 0)
            + (if ⌊C2' ω (u ⟨i, by omega⟩)⌋ < ⌊C2' ω (u ⟨i + 1, by omega⟩)⌋
              then L2' ω ⌊C2' ω (u ⟨i, by omega⟩)⌋ else 0) := by
        unfold revDiffABD
        have hk0 : k_lo + (i : ℤ) + 1 - 1 = k_lo + (i : ℤ) := by ring
        have hk1 : k_lo + (i : ℤ) + 1 = k_lo + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        dsimp only [Function.comp_def] at hc1 hc2
        rw [hk0, hk1, valueAfter_eq (hsh.txJitterCount_right j _),
          valueAfter_eq (hsh.txJitterCount_right j _),
          valueAfter_eq (hsh.jitterCount_right j m.sender _),
          valueAfter_eq (hsh.jitterCount_right j m.sender _),
          ← hc1, ← hc2, ← hl1, ← hl2]
      have hab_nn : 0 ≤ revDiffABD pl b (k_lo + (i : ℤ) + 1) d₀ (D ω) := by
        rw [hab_eq, hc1, hc2, hl1, hl2]
        exact add_nonneg (by split_ifs <;> [exact hd.txJitter_nonneg j _; exact le_rfl])
          (by split_ifs <;> [exact hd.jitter_nonneg j m.sender _; exact le_rfl])
      have hmin : min t_max (max 0 (t_max - revDiffABD pl b (k_lo + (i : ℤ) + 1) d₀ (D ω)))
          = max 0 (t_max - revDiffABD pl b (k_lo + (i : ℤ) + 1) d₀ (D ω)) :=
        min_eq_right (max_le pp.ht_max_pos.le (by linarith))
      rw [hmin, hab_eq]
    unfold p1CDiffTerm at hω
    simpa only [t_max, δ_g, θ, w_post, hsum_eq] using hω
  exact (measure_mono_ae hcov).trans hmain

open scoped Classical in
/-- Helper: fixed-`d₀` tail bound on `p1CPosExcess` via `measure_redrawn_lindley_add_post_tail_le`
at `K = 0`. -/
private theorem cPosExcess_tail_le [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {sp : WifiSlackParams pl} {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j}
    {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps} {jl : Piece1ExpJitLaws esp p1}
    (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b)
    (w_ch : ChWin pp.nBlk_ch) (lvl : Fin 2) (z : ℝ) :
    let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
    let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
    let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
    P {ω | z < p1CPosExcess p1 jl.a_pktR (pp.θ_ch w_ch) a₃ b k_lo M_d lvl d₀ (D ω)}
      ≤ ENNReal.ofReal (p1CPosExcessTail pp w_ch lvl z) := by
  have _ := hD.prob
  intro m_hi k_lo M_d a₃
  set cpP := pp.cposP w_ch lvl
  set y_thr := match lvl with | ⟨0, _⟩ => p1.y1_ownR | ⟨1, _⟩ => p1.y2_ownR
  set d_thr := match lvl with
    | ⟨0, _⟩ => cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y2_ownR
    | ⟨1, _⟩ => cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y3_ownR
  set θ := pp.θ_ch w_ch
  set α₃ := (Real.exp (θ * a₃) - 1) / θ
  set w_post := α₃ * Real.exp (-jl.a_pktR * d_thr)
  have ha3_pos : 0 < a₃ := by
    have hB : 0 < (p.arqBatchCap : ℝ) := by exact_mod_cast hbatch
    dsimp only [a₃]; split_ifs <;> linarith
  have hw_post : 0 < w_post :=
    mul_pos (div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos (pp.hθ_ch w_ch) ha3_pos)))
      (pp.hθ_ch w_ch)) (Real.exp_pos _)
  have hstepLo : 0 < pl.tickLo := mul_pos (Real.exp_pos _) (by
    have := p1.hD_rev_lt_t34; have := pl.hD_rev; nlinarith [Real.exp_pos (-m.clockTolerance)])
  have hy_nn : 0 ≤ y_thr := by
    fin_cases lvl <;> dsimp only [y_thr]
    · exact p1.hy1_ownR
    · exact p1.hy1_ownR.trans p1.hy12
  have hM_pos : 1 ≤ M_d := by
    dsimp only [M_d]; cases w_ch <;> dsimp only [chWinFbCount] <;> omega
  have hm_hi_le : m_hi ≤ p1.K_eff := by
    dsimp only [m_hi]; cases w_ch with
    | none => exact Nat.zero_le _
    | some o => cases o with | none => exact le_rfl | some i => exact pp.hblk_ch_hi i
  let u_pt : ℕ → Time := fun i => pl.gridTime b (k_lo + (i : ℤ)) d₀
  have hu_step : ∀ i, i + 1 < 0 + M_d →
      pl.tickLo ≤ u_pt (i + 1) - u_pt i ∧ u_pt (i + 1) - u_pt i ≤ pl.tickHi := fun i hi => by
    have hmem : k_lo + (i : ℤ) ∈ Finset.Ico (-(p1.K_start : ℤ) - 5)
        ((max pl.K_L p1.M_post_jit : ℤ) + 2) := by
      have hKe := p1.K_eff_add_two
      dsimp only [k_lo, M_d, m_hi] at hi hm_hi_le ⊢
      cases w_ch with
      | none =>
        dsimp only [chWinFbLo, chWinFbCount] at hi ⊢
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      | some o =>
        dsimp only [chWinFbLo, chWinFbCount] at hi ⊢
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := hgb.1 _ hmem
    have heq : k_lo + ((i + 1 : ℕ) : ℤ) = k_lo + (i : ℤ) + 1 := by push_cast; ring
    dsimp only [u_pt]; rw [heq]; exact h1
  obtain ⟨C', hmC, hC_ae, hC⟩ := epProcess_measurable_version
    (((measurable_pi_apply m.sender).comp
      ((measurable_pi_apply j).comp measurable_draw_jitterCount)).comp_aemeasurable hD.aemeasurable)
    (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
      (hD.jitterCount_law j m.sender))
  obtain ⟨L', hmL, hL_ae, hL_iid, hL_law⟩ :=
    infinitePi_exp_measurable_version jl.ha_ownR (jl.hlaw_ownR ▸ hD.jitterLevel_law j m.sender)
  have hind_CL0 : IndepFun (fun ω => (D ω).jitterCount j m.sender)
      (fun ω => (D ω).jitterLevel j m.sender) P := by
    have hdis : Disjoint ({Part.jitterCount j m.sender} : Set (Part H R))
        {Part.jitterLevel j m.sender} := Set.disjoint_singleton.2 (by intro h; cases h)
    have h1 := (indepFun_keepDraw_of_disjoint hD hdis).comp
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount))
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
    have ha1 : ∀ d : Draw H R, (keepDraw {Part.jitterCount j m.sender} d).jitterCount j m.sender
        = d.jitterCount j m.sender := fun _ => by
      change keepParts _ _ (.jitterCount j m.sender) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl
    have ha2 : ∀ d : Draw H R, (keepDraw {Part.jitterLevel j m.sender} d).jitterLevel j m.sender
        = d.jitterLevel j m.sender := fun _ => by
      change keepParts _ _ (.jitterLevel j m.sender) = _
      unfold keepParts; rw [ite_eq_left (Set.mem_singleton _)]; rfl
    simpa only [Function.comp_def, ha1, ha2] using h1
  have hind_CL : IndepFun C' L' P := hind_CL0.congr hC_ae.symm hL_ae.symm
  have hmain := measure_redrawn_lindley_add_post_tail_le (K := 0) (M := M_d)
    (W_cell := 0) (stepLo := pl.tickLo) (stepHi := pl.tickHi) (δ_c := cpP.δ_c)
    (d_thr := y_thr) (A₀ := 0) (c := 0) (B := 1) (a_step := 0) (w_post := w_post)
    (f.jitterRate_pos j m.sender).le jl.ha_ownR hstepLo cpP.hδ_c hy_nn le_rfl le_rfl zero_le_one
    le_rfl (by norm_num) hw_post hmC hmL hC hL_iid hL_law hind_CL cpP.hm_mult hM_pos
    (by simpa using cpP.hmult) (fun _ _ => ⟨le_rfl, by simp⟩) hu_step
    cpP.ew.hθ cpP.ew.hv₀ cpP.ew.hv₁ cpP.ew.hρ cpP.ew.hA0 cpP.ew.hA1
    cpP.ew.hθ cpP.ew.hv₀ cpP.ew.hv₁ cpP.ew.hρ cpP.ew.hA0 cpP.ew.hA1
    (nBlk := 0) (blkLo := Fin.elim0) (blkHi := Fin.elim0) (fun r => Fin.elim0 r)
    (fun m' h1 h2 => by omega) (θb := Fin.elim0) (v₀b := Fin.elim0) (v₁b := Fin.elim0)
    (ρb := Fin.elim0) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
    (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) z
  have hcov : {ω | z < p1CPosExcess p1 jl.a_pktR θ a₃ b k_lo M_d lvl d₀ (D ω)}
      ≤ᵐ[P] {ω | z < realLindley 0 0 1
          (fun i => ¬ redrawnWindowHit (C' ω) (L' ω) u_pt u_pt y_thr i)
          (fun i => if ¬ redrawnWindowHit (C' ω) (L' ω) u_pt u_pt y_thr i then 0 else 0) 0
        + w_post * (((Finset.Ico 0 (0 + M_d)).filter fun i =>
            redrawnWindowHit (C' ω) (L' ω) u_pt u_pt y_thr i).card : ℝ)} := by
    filter_upwards [hC_ae, hL_ae] with ω hCeq hLeq hω
    have hhit : redrawnWindowHitM ((D ω).jitterCount j m.sender) ((D ω).jitterLevel j m.sender)
          u_pt u_pt y_thr
        = redrawnWindowHit (C' ω) (L' ω) u_pt u_pt y_thr := by
      dsimp only [Function.comp_def] at hCeq
      rw [← hCeq, ← hLeq]
      exact funext fun n => propext (redrawnWindowHitM_iff (hC.rightContinuous ω))
    change z < _ at hω ⊢
    simp only [realLindley, max_self, zero_add]
    unfold p1CPosExcess at hω
    dsimp only [w_post, α₃, θ, d_thr, y_thr, u_pt] at hhit ⊢
    rw [← hhit]
    exact hω
  exact (measure_mono_ae hcov).trans (by
    unfold p1CPosExcessTail; dsimp only [cpP, y_thr, d_thr, θ, α₃, w_post] at hmain ⊢
    simpa only [add_zero] using hmain)

private theorem measure_sum2_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {β z t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (h1 : P {ω | β * z < X ω} ≤ ENNReal.ofReal t₁)
    (h2 : P {ω | (1 - β) * z < Y ω} ≤ ENNReal.ofReal t₂) :
    P {ω | z < X ω + Y ω} ≤ ENNReal.ofReal (min 1 (t₁ + t₂)) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hcov : {ω | z < X ω + Y ω} ⊆ {ω | β * z < X ω} ∪ {ω | (1 - β) * z < Y ω} := by
    intro ω hω; by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
    change z < X ω + Y ω at hω; linarith
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.ofReal_add ht₁ ht₂).symm))

private theorem measure_sum5_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 5 → Ω → ℝ} {β t : Fin 5 → ℝ} {z : ℝ}
    (hsum : ∑ r : Fin 5, β r = 1) (ht : ∀ r, 0 ≤ t r)
    (h : ∀ r, P {ω | β r * z < X r ω} ≤ ENNReal.ofReal (t r)) :
    P {ω | z < X 0 ω + X 1 ω + X 2 ω + X 3 ω + X 4 ω}
      ≤ ENNReal.ofReal (min 1 (t 0 + t 1 + t 2 + t 3 + t 4)) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hcov : {ω | z < X 0 ω + X 1 ω + X 2 ω + X 3 ω + X 4 ω}
      ⊆ ⋃ r : Fin 5, {ω | β r * z < X r ω} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    change z < X 0 ω + X 1 ω + X 2 ω + X 3 ω + X 4 ω at hω
    have h5 : β 0 + β 1 + β 2 + β 3 + β 4 = 1 := by
      simpa [Fin.sum_univ_five] using hsum
    have hmul : (β 0 + β 1 + β 2 + β 3 + β 4) * z = z := by rw [h5, one_mul]
    have := hnot 0; have := hnot 1; have := hnot 2; have := hnot 3; have := hnot 4
    linarith
  refine (measure_mono hcov).trans ((measure_iUnion_fintype_le P _).trans ?_)
  refine (Finset.sum_le_sum fun r _ => h r).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => ht r), Fin.sum_univ_five]

private theorem measure_and_right_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : Ω → Prop} {c : ℝ≥0∞} (h : P {ω | q ω} ≤ c) : P {ω | p ω ∧ q ω} ≤ c :=
  (measure_mono (fun _ hω => hω.2 : {ω | p ω ∧ q ω} ⊆ {ω | q ω})).trans h

private theorem measure_and_left_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : Ω → Prop} {c : ℝ≥0∞} (h : P {ω | p ω} ≤ c) : P {ω | p ω ∧ q ω} ≤ c :=
  (measure_mono (fun _ hω => hω.1 : {ω | p ω ∧ q ω} ⊆ {ω | p ω})).trans h

open scoped Classical in
/-- **Master fixed-`d₀` per-coordinate tail soundness (`p1CoordTail_sound`):**
for every fixed `d₀ ∈ GoodBase pl p1 b`, Case `c : Fin 7`, window `w_ch`, coordinate `i : Fin 14`,
and threshold `z : ℝ`:
`P {ω | p1CaseRestr p1 c i b d₀ (D ω) ∧ z < p1CoordZ ... i d₀ (D ω)} ≤ ofReal (p1CoordTail ...)`. -/
theorem p1CoordTail_sound [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl}
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    {p1 : Piece1Spec sp cp esp ps} {jl : Piece1ExpJitLaws esp p1}
    (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b)
    (c : Fin 7) (w_ch : ChWin pp.nBlk_ch) (i : Fin 14) (z : ℝ) :
    let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
    let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
    let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
    P {ω | p1CaseRestr p1 c i b d₀ (D ω)
        ∧ z < p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀ (D ω)}
      ≤ ENNReal.ofReal (p1CoordTail pp c w_ch i z) := by
  have _ := hD.prob
  intro m_hi k_lo M_d a₃
  -- Helper for unrestricted `i ∈ {2, 3, 4}` (splitting `backlogM = 0` vs `0 < backlogM`)
  have hunrestr_age : ∀ (idx5 : Fin 5) (lz : EpLastZeroParams p1 ⟨idx5.1, by omega⟩ true),
      decide (idx5.1 ∈ ({2, 3, 4} : Finset ℕ)) = true →
      P {ω | z < epCoordZM p1 ⟨idx5.1, by omega⟩ b d₀ (D ω)}
        ≤ ENNReal.ofReal (min 1 (p1EpUnrestrBaseTail pp ⟨idx5.1, by omega⟩ z
            + p1EpLastZeroTail pp lz 0 z)) := by
    intro idx5 lz hmem
    rcases idx5 with ⟨k, hk⟩
    have hmem' : k = 2 ∨ k = 3 ∨ k = 4 := by
      simp only [decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem
    let idx : Fin 9 := ⟨k, by omega⟩
    let c_sh : ℝ := if k = 4 then p1.c0Shift else 0
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    refine le_min prob_le_one ?_
    have hbase := epCoord_base_tail_le pp hbatch hD hgb idx z
    have hlz := epCoord_lastZero_tail_le pp hbatch hD hgb ⟨k, hk⟩ lz hmem.symm le_rfl z
    have htame : ∀ᵐ ω ∂P, GenerativeWorld.Tame (p1.epPath idx (D ω))
        ∧ Monotone (p1.epPath idx (D ω))
        ∧ ∀ t, ContinuousWithinAt (p1.epPath idx (D ω)) (Set.Ici t) t := by
      by_cases hr : 0 < (jl.epSpec idx).rate
      · have hX := jl.epPath_process hD idx hr
        have hv := jl.epSpec_valid idx
        filter_upwards [ae_tame_of_subExp hX hv.subExp
          ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)] with ω ht
        exact ⟨ht, hX.monotone ω, hX.rightContinuous ω⟩
      · filter_upwards [jl.epPath_ae_zero_of_rate_zero hD idx hr] with ω h0
        have heq : p1.epPath idx (D ω) = fun _ => 0 := funext h0
        rw [heq]
        exact ⟨⟨0, fun _ => by simp⟩, fun _ _ _ => le_rfl, fun _ => continuousWithinAt_const⟩
    have hcov : {ω | z < epCoordZM p1 idx b d₀ (D ω)}
        ≤ᵐ[P] {ω | z < realLindley (p1.A_ep idx) (p1.c_ep idx) (p.arqBatchCap : ℝ)
                (Piece1Spec.cleanPastM (p1.epPath idx (D ω))
                  (p1.epULo idx b d₀) (p1.epUHi idx b d₀))
                (fun n => if Piece1Spec.cleanPastM (p1.epPath idx (D ω)) (p1.epULo idx b d₀)
                  (p1.epUHi idx b d₀) n then 0 else p1.epStepArr idx) p1.K_start
              + (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
                  fun n => ¬ Piece1Spec.cleanPastM (p1.epPath idx (D ω)) (p1.epULo idx b d₀)
                    (p1.epUHi idx b d₀) n).card : ℝ)}
          ∪ {ω | 0 < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh)
              ∧ z < epCoordZM p1 idx b d₀ (D ω)} := by
      filter_upwards [htame] with ω ⟨ht, hmo, hrc⟩ hz
      by_cases hbl : 0 < backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh)
      · exact Or.inr ⟨hbl, hz⟩
      · left
        have hbl0 : backlogM (p1.epPath idx (D ω)) (readyAtM f b d₀ + c_sh) = 0 :=
          le_antisymm (not_lt.1 hbl) (backlogM_nonneg hrc _)
        have hage0 := (pureDelayAgeCardM_goodBase_age hgb hmo hrc ht c_sh).1 hbl0
        change z < epCoordZM p1 idx b d₀ (D ω) at hz
        rcases hmem' with rfl | rfl | rfl
        · change z < _ + pureDelayAgeCardM pl b (p1.epPath 2 (D ω)) 0 (readyAtM f b d₀) d₀ + _ at hz
          change pureDelayAgeCardM pl b (p1.epPath 2 (D ω)) 0 (readyAtM f b d₀) d₀ = 0 at hage0
          rwa [hage0, add_zero] at hz
        · change z < _ + pureDelayAgeCardM pl b (p1.epPath 3 (D ω)) 0 (readyAtM f b d₀) d₀ + _ at hz
          change pureDelayAgeCardM pl b (p1.epPath 3 (D ω)) 0 (readyAtM f b d₀) d₀ = 0 at hage0
          rwa [hage0, add_zero] at hz
        · change z < _ + pureDelayAgeCardM pl b (p1.epPath 4 (D ω)) p1.c0Shift
            (readyAtM f b d₀) d₀ + _ at hz
          change pureDelayAgeCardM pl b (p1.epPath 4 (D ω)) p1.c0Shift
            (readyAtM f b d₀) d₀ = 0 at hage0
          rwa [hage0, add_zero] at hz
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ?_)
    exact (add_le_add hbase hlz).trans_eq (ENNReal.ofReal_add
      (p1EpUnrestrBaseTail_nonneg pp idx z)
      (p1EpLastZeroTail_nonneg pp lz (p1_ep_rate2_lt_rate1 jl ⟨k, hk⟩) 0 z)).symm
  rcases i with ⟨i, hi⟩
  interval_cases i
  · -- `i = 0` (`hp0`)
    dsimp only [p1CoordZ, p1CoordTail]
    by_cases hc2 : c.1 = 2
    · rw [ite_eq_left hc2]
      have hc_eq : c = ⟨2, by omega⟩ := Fin.ext hc2
      rw [hc_eq]
      have h := epCoord_lastZero_tail_le pp hbatch hD hgb 0 pp.lz_hp0 (by decide) le_rfl z
      change P {ω | 0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b d₀ + 0)
        ∧ z < epCoordZM p1 0 b d₀ (D ω)} ≤ _ at h
      rw [add_zero] at h; exact h
    · rw [ite_eq_right hc2]
      exact measure_and_right_le
        (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 0 z)
  · -- `i = 1` (`outF`)
    dsimp only [p1CoordZ, p1CoordTail]
    by_cases hc1 : c.1 = 1
    · rw [ite_eq_left hc1]
      have hc_eq : c = ⟨1, by omega⟩ := Fin.ext hc1
      rw [hc_eq]
      have h := epCoord_lastZero_tail_le pp hbatch hD hgb 1 pp.lz_outF (by decide) le_rfl z
      change P {ω | 0 < backlogM ((D ω).outage m.sender j) (readyAtM f b d₀ + 0)
        ∧ z < epCoordZM p1 1 b d₀ (D ω)} ≤ _ at h
      rw [add_zero] at h; exact h
    · rw [ite_eq_right hc1]
      by_cases hc6 : c.1 = 6
      · rw [ite_eq_left hc6, ENNReal.ofReal_min]
        have hc_eq : c = ⟨6, by omega⟩ := Fin.ext hc6
        rw [hc_eq]
        refine le_min ?_ ?_
        · exact measure_and_left_le (p1CoordRestr_prob_le jl hD ⟨6, by omega⟩ 1 b d₀)
        · exact measure_and_right_le
            (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 1 z)
      · rw [ite_eq_right hc6]
        exact measure_and_right_le
          (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 1 z)
  · -- `i = 2` (`lpF`)
    dsimp only [p1CoordZ, p1CoordTail]
    by_cases hc5 : c.1 = 5
    · rw [ite_eq_left hc5]
      have hc_eq : c = ⟨5, by omega⟩ := Fin.ext hc5
      rw [hc_eq]
      have h := epCoord_lastZero_tail_le pp hbatch hD hgb 2 pp.lz_lpF (by decide)
        p1.hH_lpF_pos.le z
      change P {ω | p1.H_lpF_cap < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b d₀ + 0)
        ∧ z < epCoordZM p1 2 b d₀ (D ω)} ≤ _ at h
      rw [add_zero] at h; exact h
    · rw [ite_eq_right hc5]
      by_cases hc6 : c.1 = 6
      · rw [ite_eq_left hc6]
        have hc_eq : c = ⟨6, by omega⟩ := Fin.ext hc6
        rw [hc_eq]
        have h := epCoord_lastZero_tail_le pp hbatch hD hgb 2 pp.lz_lpF (by decide) le_rfl z
        change P {ω | 0 < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b d₀ + 0)
          ∧ z < epCoordZM p1 2 b d₀ (D ω)} ≤ _ at h
        rw [add_zero] at h; exact h
      · rw [ite_eq_right hc6]
        exact measure_and_right_le (hunrestr_age 2 pp.lz_lpF (by decide))
  · -- `i = 3` (`ms0`)
    dsimp only [p1CoordZ, p1CoordTail]
    by_cases hc3 : c.1 = 3
    · rw [ite_eq_left hc3]
      have hc_eq : c = ⟨3, by omega⟩ := Fin.ext hc3
      rw [hc_eq]
      have h := epCoord_lastZero_tail_le pp hbatch hD hgb 3 pp.lz_ms0 (by decide) le_rfl z
      change P {ω | 0 < backlogM ((D ω).mediumStorm m.sender) (readyAtM f b d₀ + 0)
        ∧ z < epCoordZM p1 3 b d₀ (D ω)} ≤ _ at h
      rw [add_zero] at h; exact h
    · rw [ite_eq_right hc3]
      exact measure_and_right_le (hunrestr_age 3 pp.lz_ms0 (by decide))
  · -- `i = 4` (`cs_sc`)
    dsimp only [p1CoordZ, p1CoordTail]
    by_cases hc4 : c.1 = 4
    · rw [ite_eq_left hc4]
      have hc_eq : c = ⟨4, by omega⟩ := Fin.ext hc4
      rw [hc_eq]
      exact epCoord_lastZero_tail_le pp hbatch hD hgb 4 pp.lz_cs (by decide) le_rfl z
    · rw [ite_eq_right hc4]
      exact measure_and_right_le (hunrestr_age 4 pp.lz_cs (by decide))
  · -- `i = 5`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 5 z)
  · -- `i = 6`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 6 z)
  · -- `i = 7`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 7 z)
  · -- `i = 8`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (by simpa [epCoordZM] using epCoord_base_tail_le pp hbatch hD hgb 8 z)
  · -- `i = 9`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (measure_sum2_gt_le (p1JitSubTail_nonneg pp 0 _) (p1JitSubTail_nonneg pp 1 _)
        (jitSub_tail_le pp hbatch hD hgb 0 _) (jitSub_tail_le pp hbatch hD hgb 1 _))
  · -- `i = 10`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (measure_sum2_gt_le (p1JitSubTail_nonneg pp 2 _) (p1JitSubTail_nonneg pp 3 _)
        (jitSub_tail_le pp hbatch hD hgb 2 _) (jitSub_tail_le pp hbatch hD hgb 3 _))
  · -- `i = 11`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (measure_sum2_gt_le (p1JitSubTail_nonneg pp 4 _) (p1JitSubTail_nonneg pp 5 _)
        (jitSub_tail_le pp hbatch hD hgb 4 _) (jitSub_tail_le pp hbatch hD hgb 5 _))
  · -- `i = 12`
    dsimp only [p1CoordZ, p1CoordTail]
    exact measure_and_right_le
      (measure_sum2_gt_le (p1JitSubTail_nonneg pp 6 _) (p1JitSubTail_nonneg pp 7 _)
        (jitSub_tail_le pp hbatch hD hgb 6 _) (jitSub_tail_le pp hbatch hD hgb 7 _))
  -- `i = 13` (5-way split on `(txR, ownR)` + `C_diff` + `C_pos_excess 0, 1`)
  dsimp only [p1CoordZ, p1CoordTail]
  refine measure_and_right_le ?_
  let X5 : Fin 5 → Ω → ℝ := fun r ω => match r with
    | ⟨0, _⟩ => jitSubZM p1 8 b d₀ (D ω)
    | ⟨1, _⟩ => jitSubZM p1 9 b d₀ (D ω)
    | ⟨2, _⟩ => p1CDiffTerm p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) b k_lo M_d d₀ (D ω)
    | ⟨3, _⟩ => p1CPosExcess p1 jl.a_pktR (pp.θ_ch w_ch) a₃ b k_lo M_d 0 d₀ (D ω)
    | ⟨4, _⟩ => p1CPosExcess p1 jl.a_pktR (pp.θ_ch w_ch) a₃ b k_lo M_d 1 d₀ (D ω)
  let t5 : Fin 5 → ℝ := fun r => match r with
    | ⟨0, _⟩ => p1JitSubTail pp 8 (pp.β_c13 w_ch 0 * z)
    | ⟨1, _⟩ => p1JitSubTail pp 9 (pp.β_c13 w_ch 1 * z)
    | ⟨2, _⟩ => p1CDiffTail pp w_ch (pp.β_c13 w_ch 2 * z)
    | ⟨3, _⟩ => p1CPosExcessTail pp w_ch 0 (pp.β_c13 w_ch 3 * z)
    | ⟨4, _⟩ => p1CPosExcessTail pp w_ch 1 (pp.β_c13 w_ch 4 * z)
  have hth_nn : 0 ≤ pl.tickHi := by
    unfold WifiArqPlan.tickHi
    have hlt := p1.hD_rev_lt_t34; have := pl.hD_rev
    nlinarith [Real.exp_pos (-m.clockTolerance), Real.exp_pos m.clockTolerance]
  have ht5_nn : ∀ r : Fin 5, 0 ≤ t5 r := fun r => by
    fin_cases r <;> dsimp only [t5]
    · exact p1JitSubTail_nonneg pp 8 _
    · exact p1JitSubTail_nonneg pp 9 _
    · unfold p1CDiffTail
      exact revDiffLindleyPostTail_nonneg (f.txJitterRate_nonneg j) (f.jitterRate_pos j m.sender).le
        jl.ha_txR jl.ha_pktR jl.ha_pktR_le_txR hth_nn
        pp.ht_max_pos.le _ _ (pp.hη_diff w_ch) le_rfl _ _ (fun r => Fin.elim0 r) _
    · unfold p1CPosExcessTail; dsimp only
      exact redrawnLindleyPostTail_nonneg jl.ha_ownR p1.hy1_ownR _ _ _ _ _ _ _ _ _ _
        (by linarith [(pp.cposP w_ch 0).ew.hv₀]) (by linarith [(pp.cposP w_ch 0).ew.hv₁])
        (pp.cposP w_ch 0).ew.hρ (by linarith [(pp.cposP w_ch 0).ew.hv₀])
        (by linarith [(pp.cposP w_ch 0).ew.hv₁]) (pp.cposP w_ch 0).ew.hρ _ _
        (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) _
    · unfold p1CPosExcessTail; dsimp only
      exact redrawnLindleyPostTail_nonneg jl.ha_ownR (p1.hy1_ownR.trans p1.hy12) _ _ _ _ _ _ _ _ _ _
        (by linarith [(pp.cposP w_ch 1).ew.hv₀]) (by linarith [(pp.cposP w_ch 1).ew.hv₁])
        (pp.cposP w_ch 1).ew.hρ (by linarith [(pp.cposP w_ch 1).ew.hv₀])
        (by linarith [(pp.cposP w_ch 1).ew.hv₁]) (pp.cposP w_ch 1).ew.hρ _ _
        (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) _
  have h5 := measure_sum5_gt_le (X := X5) (β := pp.β_c13 w_ch) (t := t5) (z := z)
    (pp.hβ_c13_sum w_ch) ht5_nn fun r => by
      fin_cases r <;> dsimp only [X5, t5]
      · exact jitSub_tail_le pp hbatch hD hgb 8 _
      · exact jitSub_tail_le pp hbatch hD hgb 9 _
      · exact cDiff_tail_le pp hbatch hD hgb w_ch _
      · exact cPosExcess_tail_le pp hbatch hD hgb w_ch 0 _
      · exact cPosExcess_tail_le pp hbatch hD hgb w_ch 1 _
  simpa only [X5, t5] using h5

end CoordTails

end Unisono.Solutions.Adaptive
