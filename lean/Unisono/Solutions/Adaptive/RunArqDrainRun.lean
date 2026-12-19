-- SPDX-License-Identifier: MPL-2.0
module

public import Unisono.Solutions.Adaptive.RunArqDrainRunTails

/-!
# Unconditional Wi-Fi / Hybrid / Clustered-Wi-Fi Block-Delivery Bound (`RunArqDrainRun`)

Final assembly layer of the end-to-end Wi-Fi / hybrid / clustered-Wi-Fi ARQ block-delivery
proof for `adaptiveCodedSolution`.

- **Section 1** defines the closed-form per-message, per-case, and per-window probabilities and
  proves the Fubini-conditioned 14-coordinate Abel convolution bound (`measure_p1_base_conv_le`)
  plus `MaskInvariant` of the decoupled Piece-1 coordinate events.
- **Section 2** proves the per-case, per-window `ChosenMessage` peeling bound
  (`measure_piece1_case_win_le`, combining `measure_chosen_peel_bins_le`,
  `measure_chosen_sentIn_vary_le`, and `measure_chosen_binom_geom_3tier_centered_le` via
  `Piece1Spec.p1Chosen_disjoint`) and the Branch-A `hp1` bound (`measure_piece1_branchA_le`).
- **Section 3** combines `streaming_algo_wifi_piece0_ext_uncond_le`,
  `measure_not_goodPiece1Calm_le`, `b0_lost_six_cases`, and `piece1_det_split` into the
  headline unconditional theorem `streaming_algo_block_not_held_wifi_uncond_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (pauseLaw sumLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ} [DecidableEq H]

/-! ### Section 1: Closed-form Piece-1 bounds, `MaskInvariant`, and Fubini Abel convolution -/

section BaseConv

private theorem measurableSet_comp_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : α → γ} {P : β → γ → Prop}
    (hf : Measurable f) (hg : Measurable g)
    (hP : MeasurableSet {q : β × γ | P q.1 q.2}) :
    MeasurableSet {a | P (f a) (g a)} :=
  (hf.prodMk hg) hP

private theorem measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α → β} {g : α → γ} {F : β → γ → δ}
    (hf : Measurable f) (hg : Measurable g)
    (hF : Measurable fun q : β × γ => F q.1 q.2) :
    Measurable fun a => F (f a) (g a) :=
  hF.comp (hf.prodMk hg)

/-- Every Piece-1 part group `p1PartGroup m j g` is invariant under `maskDraw` (none of the 16
groups contains `.packetJitter` or `.dropped`). -/
theorem keepDraw_p1Group_maskDraw {m : Told H R} (j : H) (g : Fin 16) (c : H × H → ℕ)
    (d : Draw H R) :
    keepDraw (p1PartGroup m j g) (maskDraw c d) = keepDraw (p1PartGroup m j g) d := by
  classical
  unfold keepDraw; congr 1; funext pt; unfold keepParts
  by_cases h : pt ∈ p1PartGroup m j g
  · rw [ite_eq_left h, ite_eq_left h]
    rcases g with ⟨g, hg⟩
    interval_cases g
    · rcases h with hcs | rfl
      · cases pt <;> simp [clockSplitParts] at hcs <;> rfl
      · rfl
    all_goals
      simp only [p1PartGroup, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl | rfl <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]

omit [DecidableEq H] in
/-- Per-message failure probability upper bound for `p1.xMsg` (`u : P1XIdx p1 nPreQ`). -/
def p1XProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (nPreQ : ℕ) : P1XIdx p1 nPreQ → ℝ
  | .inl _ => f.lossProbability m.sender j + Real.exp (-jl.a_pktF * p1.d_pkt_U)
  | .inr (.inl (_, q')) =>
      if p1.q_skip ≤ q'.1 then f.lossProbability m.sender j + Real.exp (-jl.a_pktF * p1.d_pkt_U)
      else 0
  | .inr (.inr (.inl (q_idx, _))) =>
      if q_idx.1 < nPreQ then f.lossProbability m.sender j + Real.exp (-jl.a_pktF * p1.d_pkt_pipe)
      else f.lossProbability m.sender j + Real.exp (-jl.a_pktF * p1.d_pkt_post)
  | .inr (.inr (.inr _)) => f.lossProbability m.sender j + Real.exp (-jl.a_pktF * cp.D_pkt_b)

omit [DecidableEq H] in
theorem p1XProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (nPreQ : ℕ) (u : P1XIdx p1 nPreQ) :
    0 ≤ p1XProb jl nPreQ u := by
  have hl := f.lossProbability_nonneg m.sender j
  rcases u with _ | ⟨_, _⟩ | ⟨_, _⟩ | _
  · exact add_nonneg hl (Real.exp_pos _).le
  · dsimp only [p1XProb]; split_ifs
    · exact add_nonneg hl (Real.exp_pos _).le
    · exact le_rfl
  · dsimp only [p1XProb]; split_ifs <;> exact add_nonneg hl (Real.exp_pos _).le
  · exact add_nonneg hl (Real.exp_pos _).le

omit [DecidableEq H] in
/-- Clean-trigger failure probability upper bound for `cleanTrigChosen`. -/
def p1CleanTrigProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) : ℝ :=
  f.lossProbability m.sender j + Real.exp (-jl.a_pktF * p1.D_pkt_tr)

omit [DecidableEq H] in
theorem p1CleanTrigProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) : 0 ≤ p1CleanTrigProb jl :=
  add_nonneg (f.lossProbability_nonneg m.sender j) (Real.exp_pos _).le

omit [DecidableEq H] in
/-- Grid index `min N_grid (⌈thr / h_grid⌉₊ - 1)`: for `0 < thr`, satisfies
`p1GridIdx pp thr ≤ pp.N_grid` and `(p1GridIdx pp thr : ℝ) * pp.h_grid < thr`. -/
def p1GridIdx {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (thr : ℝ) : ℕ :=
  min pp.N_grid (Nat.ceil (thr / pp.h_grid) - 1)

omit [DecidableEq H] in
theorem p1GridIdx_mul_lt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) {thr : ℝ} (hthr : 0 < thr) :
    (p1GridIdx pp thr : ℝ) * pp.h_grid < thr := by
  have hpos : 0 < thr / pp.h_grid := div_pos hthr pp.hh_grid
  have hc_pos : 1 ≤ Nat.ceil (thr / pp.h_grid) := Nat.succ_le_of_lt (Nat.ceil_pos.2 hpos)
  have hlt1 : ((Nat.ceil (thr / pp.h_grid) - 1 : ℕ) : ℝ) < thr / pp.h_grid := by
    have hlt := Nat.ceil_lt_add_one hpos.le
    rw [Nat.cast_sub hc_pos, Nat.cast_one]; linarith
  have hle : (p1GridIdx pp thr : ℝ) ≤ ((Nat.ceil (thr / pp.h_grid) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.min_le_right pp.N_grid _
  exact (mul_le_mul_of_nonneg_right hle pp.hh_grid.le).trans_lt
    ((lt_div_iff₀ pp.hh_grid).1 hlt1)

omit [DecidableEq H] in
theorem p1GridIdx_mono {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) {x y : ℝ} (hxy : x ≤ y) :
    p1GridIdx pp x ≤ p1GridIdx pp y :=
  min_le_min_left _ (Nat.sub_le_sub_right (Nat.ceil_mono (div_le_div_of_nonneg_right hxy
    pp.hh_grid.le)) 1)

omit [DecidableEq H] in
/-- Closed-form Fubini-averaged 14-coordinate Abel convolution probability bound for Case `c`,
window `w_ch`, and threshold `thr` (reduces to the restriction product when `thr ≤ 0`). -/
def p1BaseConvBound {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) (thr : ℝ) : ℝ :=
  if 0 < thr then
    p1CaseSlFCap esp c * abelConvFin 14 (p1CoordRestrCap jl c)
      (fun i k => p1CoordTail pp c w_ch i ((k : ℝ) * pp.h_grid)) (p1GridIdx pp thr)
  else
    p1CaseSlFCap esp c * ∏ i : Fin 14, p1CoordRestrCap jl c i

omit [DecidableEq H] in
theorem p1BaseConvBound_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) (thr : ℝ) :
    0 ≤ p1BaseConvBound pp c w_ch thr := by
  unfold p1BaseConvBound; split_ifs
  · exact mul_nonneg (p1CaseSlFCap_nonneg esp c)
      (abelConvFin_nonneg 14 (p1CoordRestrCap_nonneg jl c)
        (fun i k _ => p1CoordTail_nonneg pp c w_ch i _) (p1GridIdx pp thr) (Nat.min_le_left _ _))
  · exact mul_nonneg (p1CaseSlFCap_nonneg esp c)
      (Finset.prod_nonneg fun i _ => p1CoordRestrCap_nonneg jl c i)

/-- Effective Piece-1 RHS threshold for window `w_ch` after shifting `p1CPosConst` to the LHS. -/
def p1WinRhs {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (w_ch : ChWin pp.nBlk_ch) : ℝ :=
  let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
  (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
    + chWinDrift p1.K_eff p1.c_ch p1.A_ch pp.blkLo_ch w_ch
    - p1.detConst
    - p1CPosConst p1 jl.a_pktR (pp.θ_ch w_ch) a₃ M_d

omit [DecidableEq H] in
/-- Closed-form 3-tier `ChosenMessage` peeling bound at threshold `t_thr` for Case `c`,
window `w_ch`. -/
def p1ChosenWinBound {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) (t_thr : ℝ) : ℝ :=
  let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
  let nPreQ := if m_hi = 0 then 0 else qPreSlackCount pl (m_hi + 2)
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let n_f : ℕ := if c.1 = 0 then 1 else 0
  chosenBinomGeom3Bound (fun _ : Fin n_f => f.lossProbability m.sender j)
    (p1XProb jl nPreQ) (p1.xWt m_hi nPreQ)
    (p1CleanTrigProb jl) (p.arqBatchCap : ℝ) pl.K_L M_d
    (f.lossProbability j m.sender) (2 * p.arqBatchCap : ℝ) (pp.θ_ch w_ch) t_thr

omit [DecidableEq H] in
theorem p1ChosenWinBound_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) (t_thr : ℝ) :
    0 ≤ p1ChosenWinBound pp c w_ch t_thr :=
  chosenBinomGeom3Bound_nonneg (fun _ => f.lossProbability_nonneg m.sender j)
    (p1XProb_nonneg jl _) (p1.xWt_nonneg _ _) (p1CleanTrigProb_nonneg jl)
    (Nat.cast_nonneg _) (pp.hθ_ch w_ch).le

/-- Closed-form per-case, per-window Branch-B peeling probability bound (`p1CaseWinProb`). -/
def p1CaseWinProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) : ℝ :=
  let rhs := p1WinRhs pp w_ch
  let g := pp.g_ch w_ch
  (if c.1 = 0 then f.lossProbability m.sender j else 1) * p1BaseConvBound pp c w_ch (rhs - g 0)
    + (∑ r : Fin pp.N_ch,
        p1ChosenWinBound pp c w_ch (g r.1) * p1BaseConvBound pp c w_ch (rhs - g (r.1 + 1)))
    + p1ChosenWinBound pp c w_ch (g pp.N_ch) * p1BaseConvBound pp c w_ch 0

omit [DecidableEq H] in
theorem p1CaseWinProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) :
    0 ≤ p1CaseWinProb pp c w_ch := by
  unfold p1CaseWinProb
  have hf : 0 ≤ (if c.1 = 0 then f.lossProbability m.sender j else 1) := by
    split_ifs; exact f.lossProbability_nonneg m.sender j; exact zero_le_one
  exact add_nonneg (add_nonneg (mul_nonneg hf (p1BaseConvBound_nonneg pp c w_ch _))
      (Finset.sum_nonneg fun r _ => mul_nonneg (p1ChosenWinBound_nonneg pp c w_ch _)
        (p1BaseConvBound_nonneg pp c w_ch _)))
    (mul_nonneg (p1ChosenWinBound_nonneg pp c w_ch _) (p1BaseConvBound_nonneg pp c w_ch 0))

omit [DecidableEq H] in
/-- Closed-form per-case Branch-A (`hp1 > 0` on `[u_0 - Δ, u_0]`) probability bound. -/
def p1BranchAProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7) : ℝ :=
  (if c.1 = 0 then f.lossProbability m.sender j else 1)
    * p1CaseSlFCap esp c
    * (∏ i : Fin 14, p1CoordRestrCap jl c i)
    * hpjWindowTail esp.hp1 pp.m_hp1_A pp.N_ab_A pp.kmax_A pl.Δ 0

omit [DecidableEq H] in
theorem p1BranchAProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7) :
    0 ≤ p1BranchAProb pp c := by
  unfold p1BranchAProb
  have hf : 0 ≤ (if c.1 = 0 then f.lossProbability m.sender j else 1) := by
    split_ifs; exact f.lossProbability_nonneg m.sender j; exact zero_le_one
  exact mul_nonneg (mul_nonneg (mul_nonneg hf (p1CaseSlFCap_nonneg esp c))
      (Finset.prod_nonneg fun i _ => p1CoordRestrCap_nonneg jl c i))
    (hpjWindowTail_nonneg esp.hhp1 _ _ _ _ le_rfl)

/-- Total closed-form Piece-1 probability upper bound (`piece1Prob`). -/
def piece1Prob {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (m_hpj : ℕ) : ℝ :=
  goodPiece1CalmExtraProb sp ps p1.K_qloss p1.M_trig m_hpj
    + ∑ c : Fin 7, (p1BranchAProb pp c + ∑ w_ch : ChWin pp.nBlk_ch, p1CaseWinProb pp c w_ch)

omit [DecidableEq H] in
theorem piece1Prob_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (htick : 0 < p.tick) (m_hpj : ℕ) :
    0 ≤ piece1Prob pp m_hpj :=
  add_nonneg (goodPiece1CalmExtraProb_nonneg sp ps htick _ _ _)
    (Finset.sum_nonneg fun c _ => add_nonneg (p1BranchAProb_nonneg pp c)
      (Finset.sum_nonneg fun w_ch _ => p1CaseWinProb_nonneg pp c w_ch))

/-- Decoupled Piece-1 base event at threshold `thr` for Case `c`, window `w_ch`. -/
def p1BaseEvent {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) (b : ℕ) (thr : ℝ) : Set (Draw H R) :=
  let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
  let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
  {d | d ∈ GoodBase pl p1 b
    ∧ p1CaseSlF f j c b d d
    ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b d d)
    ∧ (0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
        < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d)}

theorem p1BaseEvent_maskInvariant {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (c : Fin 7)
    (w_ch : ChWin pp.nBlk_ch) (b : ℕ) (thr : ℝ) :
    MaskInvariant (p1BaseEvent pp c w_ch b thr) := by
  let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
  let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
  refine ⟨?_, ?_⟩
  · have hm1 := measurableSet_goodBase pl p1 b
    have hm2 : MeasurableSet {d : Draw H R | p1CaseSlF f j c b d d} :=
      measurableSet_comp_prod measurable_id measurable_id (measurableSet_p1CaseSlF_prod f j c b)
    have hm3 : MeasurableSet {d : Draw H R | ∀ i : Fin 14, p1CaseRestr p1 c i b d d} := by
      have heq : {d : Draw H R | ∀ i : Fin 14, p1CaseRestr p1 c i b d d}
          = ⋂ i : Fin 14, {d : Draw H R | p1CaseRestr p1 c i b d d} := by ext d; simp
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_comp_prod measurable_id measurable_id
          (measurableSet_p1CaseRestr_prod p1 c i b)
    have hm4 : MeasurableSet {d : Draw H R | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
        < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d} := by
      by_cases hpos : 0 < thr
      · have heq : {d : Draw H R | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
            < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d}
            = {d : Draw H R | (p1GridIdx pp thr : ℝ) * pp.h_grid
              < ∑ i : Fin 14,
                  p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d} := by
          ext d; simp [hpos]
        rw [heq]
        exact measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ =>
          measurable_comp_prod measurable_id measurable_id
            (measurable_p1CoordZ_prod p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i))
      · have heq : {d : Draw H R | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
            < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d}
            = Set.univ := by ext d; simp [hpos]
        rw [heq]; exact MeasurableSet.univ
    exact hm1.inter (hm2.inter (hm3.inter hm4))
  · intro cm d
    have hgb := (goodBase_maskInvariant pl p1 b).2 cm d
    have hsl : p1CaseSlF f j c b (maskDraw cm d) (maskDraw cm d) ↔ p1CaseSlF f j c b d d := by
      rw [← keepDraw_p1Coord_caseSlF f j c b (maskDraw cm d) (maskDraw cm d),
        keepDraw_p1Group_maskDraw j 0, keepDraw_p1Group_maskDraw j 1,
        keepDraw_p1Coord_caseSlF f j c b d d]
    have hre : ∀ i : Fin 14,
        p1CaseRestr p1 c i b (maskDraw cm d) (maskDraw cm d)
          ↔ p1CaseRestr p1 c i b d d := fun i => by
      rw [← keepDraw_p1Coord_caseRestr p1 c i b (maskDraw cm d) (maskDraw cm d),
        keepDraw_p1Group_maskDraw j 0, keepDraw_p1Group_maskDraw j ⟨i.1 + 2, by omega⟩,
        keepDraw_p1Coord_caseRestr p1 c i b d d]
    have hcz : ∀ i : Fin 14,
        p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
          (maskDraw cm d) (maskDraw cm d)
        = p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d := fun i => by
      rw [← keepDraw_p1Coord_coordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
          (maskDraw cm d) (maskDraw cm d),
        keepDraw_p1Group_maskDraw j 0, keepDraw_p1Group_maskDraw j ⟨i.1 + 2, by omega⟩,
        keepDraw_p1Coord_coordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d d]
    change (maskDraw cm d ∈ GoodBase pl p1 b ∧ _) ↔ (d ∈ GoodBase pl p1 b ∧ _)
    dsimp only [m_hi, k_lo, M_d, a₃] at hcz
    simp only [hgb, hsl, hre, hcz]

/-- Helper: `keepDraw S (keepDraw T d) = keepDraw S d` whenever `S ⊆ T`. -/
private theorem keepDraw_keepDraw_of_subset {S T : Set (Part H R)} (hST : S ⊆ T) (d : Draw H R) :
    keepDraw S (keepDraw T d) = keepDraw S d := by
  classical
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
  unfold keepDraw; congr 1; funext pt; unfold keepParts
  by_cases hS : pt ∈ S
  · rw [ite_eq_left hS, hofParts_part, ite_eq_left (hST hS), ite_eq_left hS]
  · rw [ite_eq_right hS, ite_eq_right hS]

/-- Helper: `keepDraw (p1PartGroup m j 0)` is idempotent. -/
private theorem keepDraw_p1Base_idem {m : Told H R} (j : H) (d : Draw H R) :
    keepDraw (p1PartGroup m j 0) (keepDraw (p1PartGroup m j 0) d)
      = keepDraw (p1PartGroup m j 0) d :=
  keepDraw_keepDraw_of_subset Set.Subset.rfl d

omit [DecidableEq H] in
/-- **Fubini conditioning + 14-coordinate Abel convolution bound (`measure_p1_base_conv_le`):**
for every Case `c : Fin 7`, window `w_ch`, block `b`, and threshold `thr : ℝ`,
`P {ω | D ω ∈ p1BaseEvent pp c w_ch b thr} ≤ ofReal (p1BaseConvBound pp c w_ch thr)`. -/
theorem measure_p1_base_conv_le [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {sp : WifiSlackParams pl} {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j}
    {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps} {jl : Piece1ExpJitLaws esp p1}
    (pp : Piece1ProbSpec p1 jl) (hbatch : 0 < p.arqBatchCap) (hj : j ≠ m.sender)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (c : Fin 7) (w_ch : ChWin pp.nBlk_ch) (b : ℕ) (thr : ℝ) :
    P {ω | D ω ∈ p1BaseEvent pp c w_ch b thr} ≤ ENNReal.ofReal (p1BaseConvBound pp c w_ch thr) := by
  let _ : DecidableEq H := Classical.decEq H
  have _ := hD.prob
  let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
  let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
  let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
  let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
  have ha3_nn : 0 ≤ a₃ := by dsimp only [a₃]; split_ifs <;> positivity
  -- Replace `D` by its genuinely `Measurable` a.e.-equal version `D'`.
  let D' : Ω → Draw H R := hD.aemeasurable.mk D
  have hDm : Measurable D' := hD.aemeasurable.measurable_mk
  have hD_ae : D =ᵐ[P] D' := hD.aemeasurable.ae_eq_mk
  let X₀ : Ω → Draw H R := fun ω => keepDraw (p1PartGroup m j 0) (D' ω)
  let Xr : Ω → (Fin 15 → Draw H R) := fun ω k => keepDraw (p1PartGroup m j k.succ) (D' ω)
  have hX0_m : Measurable X₀ := (measurable_keepDraw _).comp hDm
  have hXr_m : Measurable Xr := measurable_pi_iff.2 fun k => (measurable_keepDraw _).comp hDm
  have _ : IsProbabilityMeasure (P.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hX0_m.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P.map Xr) :=
    (Measure.isProbabilityMeasure_map_iff hXr_m.aemeasurable).2 inferInstance
  have hind0 : IndepFun X₀ Xr P := by
    let U : Set (Part H R) := ⋃ k : Fin 15, p1PartGroup m j k.succ
    have hdisj : Disjoint (p1PartGroup m j 0) U :=
      Set.disjoint_iUnion_right.2 fun k =>
        p1PartGroup_pairwiseDisjoint hj (Fin.succ_ne_zero k).symm
    have h1 := (indepFun_keepDraw_of_disjoint hD hdisj).comp measurable_id
      (measurable_pi_iff.2 fun k : Fin 15 => measurable_keepDraw (p1PartGroup m j k.succ))
    have hsub : ∀ (d : Draw H R) (k : Fin 15),
        keepDraw (p1PartGroup m j k.succ) (keepDraw U d) = keepDraw (p1PartGroup m j k.succ) d :=
      fun d k => keepDraw_keepDraw_of_subset
        (Set.subset_iUnion (fun k' : Fin 15 => p1PartGroup m j k'.succ) k) d
    have h1' : IndepFun (fun ω => keepDraw (p1PartGroup m j 0) (D ω))
        (fun ω (k : Fin 15) => keepDraw (p1PartGroup m j k.succ) (D ω)) P := by
      dsimp only [Function.comp_def, id_eq] at h1
      simp_rw [hsub] at h1
      exact h1
    exact h1'.congr (hD_ae.mono fun _ h => by dsimp only [X₀]; rw [h])
      (hD_ae.mono fun _ h => funext fun _ => by dsimp only [Xr]; rw [h])
  -- Product set `S` on `Draw × (Fin 15 → Draw)` matching `p1BaseEvent` under `(X₀, Xr)`.
  let S : Set (Draw H R × (Fin 15 → Draw H R)) :=
    {q | q.1 ∈ GoodBase pl p1 b
      ∧ p1CaseSlF f j c b (keepDraw (p1PartGroup m j 0) q.1) (q.2 0)
      ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ))
      ∧ (0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
          < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
              (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ))}
  have hmS : MeasurableSet S := by
    have hm0 : Measurable fun q : Draw H R × (Fin 15 → Draw H R) =>
        keepDraw (p1PartGroup m j 0) q.1 := (measurable_keepDraw _).comp measurable_fst
    have hm1 : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) | q.1 ∈ GoodBase pl p1 b} :=
      (measurableSet_goodBase pl p1 b).preimage measurable_fst
    have hm2 : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) |
        p1CaseSlF f j c b (keepDraw (p1PartGroup m j 0) q.1) (q.2 0)} :=
      measurableSet_comp_prod hm0 ((measurable_pi_apply 0).comp measurable_snd)
        (measurableSet_p1CaseSlF_prod f j c b)
    have hm3 : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) |
        ∀ i : Fin 14, p1CaseRestr p1 c i b (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ)} := by
      have heq : {q : Draw H R × (Fin 15 → Draw H R) |
          ∀ i : Fin 14, p1CaseRestr p1 c i b (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ)}
          = ⋂ i : Fin 14, {q | p1CaseRestr p1 c i b (keepDraw (p1PartGroup m j 0) q.1)
              (q.2 i.succ)} := by ext q; simp
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_comp_prod hm0 ((measurable_pi_apply i.succ).comp measurable_snd)
          (measurableSet_p1CaseRestr_prod p1 c i b)
    have hm4 : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) |
        0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
          < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
              (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ)} := by
      by_cases hpos : 0 < thr
      · have heq : {q : Draw H R × (Fin 15 → Draw H R) |
            0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
              < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
                  (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ)}
            = {q | (p1GridIdx pp thr : ℝ) * pp.h_grid
              < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
                  (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ)} := by ext q; simp [hpos]
        rw [heq]
        exact measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ =>
          measurable_comp_prod hm0 ((measurable_pi_apply i.succ).comp measurable_snd)
            (measurable_p1CoordZ_prod p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i))
      · have heq : {q : Draw H R × (Fin 15 → Draw H R) |
            0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
              < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
                  (keepDraw (p1PartGroup m j 0) q.1) (q.2 i.succ)}
            = Set.univ := by ext q; simp [hpos]
        rw [heq]; exact MeasurableSet.univ
    exact hm1.inter (hm2.inter (hm3.inter hm4))
  -- Identify `{D ω ∈ p1BaseEvent}` with `{(X₀ ω, Xr ω) ∈ S}` up to a.e. equality `D =ᵐ D'`.
  have hpre : P {ω | D ω ∈ p1BaseEvent pp c w_ch b thr}
      = P ((fun ω => (X₀ ω, Xr ω)) ⁻¹' S) := by
    refine measure_congr ?_
    filter_upwards [hD_ae] with ω hω
    change (D ω ∈ p1BaseEvent pp c w_ch b thr) ↔ ((X₀ ω, Xr ω) ∈ S)
    rw [hω]
    have hg0 : keepDraw (p1PartGroup m j 0) (X₀ ω) = keepDraw (p1PartGroup m j 0) (D' ω) :=
      keepDraw_p1Base_idem j (D' ω)
    have hsucc : ∀ i : Fin 14, (i.succ : Fin 15).succ = (⟨i.1 + 2, by omega⟩ : Fin 16) := fun i =>
      Fin.ext rfl
    have hgb : X₀ ω ∈ GoodBase pl p1 b ↔ D' ω ∈ GoodBase pl p1 b :=
      goodBase_keepDraw pl p1 b (D' ω)
    have hsl : p1CaseSlF f j c b (keepDraw (p1PartGroup m j 0) (X₀ ω)) (Xr ω 0)
        ↔ p1CaseSlF f j c b (D' ω) (D' ω) := by
      rw [hg0]; exact keepDraw_p1Coord_caseSlF f j c b (D' ω) (D' ω)
    have hre : ∀ i : Fin 14,
        p1CaseRestr p1 c i b (keepDraw (p1PartGroup m j 0) (X₀ ω)) (Xr ω i.succ)
        ↔ p1CaseRestr p1 c i b (D' ω) (D' ω) := fun i => by
      dsimp only [Xr]; rw [hg0, hsucc i]; exact keepDraw_p1Coord_caseRestr p1 c i b (D' ω) (D' ω)
    have hcz : ∀ i : Fin 14,
        p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
          (keepDraw (p1PartGroup m j 0) (X₀ ω)) (Xr ω i.succ)
        = p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i (D' ω) (D' ω) := by
      intro i
      dsimp only [Xr]; rw [hg0, hsucc i]
      exact keepDraw_p1Coord_coordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
        (D' ω) (D' ω)
    change (D' ω ∈ GoodBase pl p1 b ∧ _) ↔ (X₀ ω ∈ GoodBase pl p1 b ∧ _)
    dsimp only [m_hi, k_lo, M_d, a₃] at hcz ⊢
    simp only [hgb, hsl, hre, hcz]
  -- Apply Fubini (`Measure.prod_apply`) via `indepFun_iff_map_prod_eq_prod_map_map`.
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX0_m.aemeasurable hXr_m.aemeasurable).1 hind0
  rw [hpre, ← Measure.map_apply (hX0_m.prodMk hXr_m) hmS, hmap, Measure.prod_apply hmS]
  -- Bound the fiber `(P.map Xr) (Prod.mk d₀ ⁻¹' S)` uniformly in `d₀`!
  have hfiber : ∀ d₀ : Draw H R,
      (P.map Xr) (Prod.mk d₀ ⁻¹' S) ≤ ENNReal.ofReal (p1BaseConvBound pp c w_ch thr) := by
    intro d₀
    by_cases hgb : d₀ ∈ GoodBase pl p1 b
    swap
    · have hemp : Prod.mk d₀ ⁻¹' S = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx; exact hgb hx.1
      rw [hemp, measure_empty]; exact zero_le
    set d₀' := keepDraw (p1PartGroup m j 0) d₀
    have hgb' : d₀' ∈ GoodBase pl p1 b := (goodBase_keepDraw pl p1 b d₀).2 hgb
    have hd0'_id : keepDraw (p1PartGroup m j 0) d₀' = d₀' := keepDraw_p1Base_idem j d₀
    have hm_fib : MeasurableSet (Prod.mk d₀ ⁻¹' S) := hmS.preimage (measurable_prodMk_left)
    rw [Measure.map_apply hXr_m hm_fib]
    -- Peel `SlF` (group 1) from Coords `0..13` (groups `2..15`).
    let E_sl : Set Ω := {ω | p1CaseSlF f j c b d₀' (Xr ω 0)}
    let R_c : Fin 14 → Set Ω := fun i => {ω | p1CaseRestr p1 c i b d₀' (Xr ω i.succ)}
    let Z_c : Fin 14 → Ω → ℝ := fun i ω =>
      p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀' (Xr ω i.succ)
    let E_14 : Set Ω := (⋂ i : Fin 14, R_c i)
      ∩ {ω | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid < ∑ i : Fin 14, Z_c i ω}
    have hset_eq : Xr ⁻¹' (Prod.mk d₀ ⁻¹' S) = E_sl ∩ E_14 := by
      ext ω; simp [S, E_sl, E_14, R_c, Z_c, hgb, d₀']
    rw [hset_eq]
    have hm_R : ∀ i : Fin 14, MeasurableSet (R_c i) := fun i =>
      measurableSet_comp_prod measurable_const ((measurable_pi_apply i.succ).comp hXr_m)
        (measurableSet_p1CaseRestr_prod p1 c i b)
    have hm_Z : ∀ i : Fin 14, Measurable (Z_c i) := fun i =>
      measurable_comp_prod measurable_const ((measurable_pi_apply i.succ).comp hXr_m)
        (measurable_p1CoordZ_prod p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i)
    have hind_sl_14 : IndepFun (fun ω => Xr ω 0) (fun ω (i : Fin 14) => Xr ω i.succ) P := by
      let U14 : Set (Part H R) := ⋃ i : Fin 14, p1PartGroup m j ⟨i.1 + 2, by omega⟩
      have hdisj : Disjoint (p1PartGroup m j 1) U14 :=
        Set.disjoint_iUnion_right.2 fun i =>
          p1PartGroup_pairwiseDisjoint hj (by intro h; have := congrArg Fin.val h; simp at this)
      have h1 := (indepFun_keepDraw_of_disjoint hD hdisj).comp measurable_id
        (measurable_pi_iff.2 fun i : Fin 14 =>
          measurable_keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩))
      have hsub : ∀ (d : Draw H R) (i : Fin 14),
          keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) (keepDraw U14 d)
            = keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) d := fun d i =>
        keepDraw_keepDraw_of_subset
          (Set.subset_iUnion (fun i' : Fin 14 => p1PartGroup m j ⟨i'.1 + 2, by omega⟩) i) d
      have h1' : IndepFun (fun ω => keepDraw (p1PartGroup m j 1) (D ω))
          (fun ω (i : Fin 14) => keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) (D ω)) P := by
        dsimp only [Function.comp_def, id_eq] at h1
        simp_rw [hsub] at h1
        exact h1
      exact h1'.congr
        (hD_ae.mono fun _ h => by
          change keepDraw (p1PartGroup m j 1) (D _) = keepDraw (p1PartGroup m j 1) (D' _); rw [h])
        (hD_ae.mono fun _ h => funext fun i => by
          have hs : (i.succ : Fin 15).succ = (⟨i.1 + 2, by omega⟩ : Fin 16) := rfl
          dsimp only [Xr]; rw [hs, h])
    have hEsl_pre : E_sl = (fun ω => Xr ω 0) ⁻¹' {d | p1CaseSlF f j c b d₀' d} := rfl
    have hm_sl_set : MeasurableSet {d | p1CaseSlF f j c b d₀' d} :=
      measurableSet_comp_prod measurable_const measurable_id (measurableSet_p1CaseSlF_prod f j c b)
    let S14 : Set (Fin 14 → Draw H R) :=
      (⋂ i : Fin 14, {x | p1CaseRestr p1 c i b d₀' (x i)})
        ∩ {x | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
          < ∑ i : Fin 14,
              p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀' (x i)}
    have hm_S14 : MeasurableSet S14 := by
      refine (MeasurableSet.iInter fun i => measurableSet_comp_prod measurable_const
        (measurable_pi_apply i) (measurableSet_p1CaseRestr_prod p1 c i b)).inter ?_
      by_cases hpos : 0 < thr
      · have heq : {x : Fin 14 → Draw H R | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
            < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
                d₀' (x i)}
            = {x | (p1GridIdx pp thr : ℝ) * pp.h_grid
              < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
                  d₀' (x i)} := by ext x; simp [hpos]
        rw [heq]
        exact measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ =>
          measurable_comp_prod measurable_const (measurable_pi_apply i)
            (measurable_p1CoordZ_prod p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i))
      · have heq : {x : Fin 14 → Draw H R | 0 < thr → (p1GridIdx pp thr : ℝ) * pp.h_grid
            < ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
                d₀' (x i)}
            = Set.univ := by ext x; simp [hpos]
        rw [heq]; exact MeasurableSet.univ
    have hE14_pre : E_14 = (fun ω (i : Fin 14) => Xr ω i.succ) ⁻¹' S14 := by
      ext ω; simp [E_14, S14, R_c, Z_c]
    rw [hEsl_pre, hE14_pre,
      hind_sl_14.measure_inter_preimage_eq_mul _ _ hm_sl_set hm_S14, ← hEsl_pre, ← hE14_pre]
    -- Bound `P E_sl ≤ ofReal (p1CaseSlFCap esp c)`
    have hP_sl : P E_sl ≤ ENNReal.ofReal (p1CaseSlFCap esp c) := by
      have heq : P E_sl = P {ω | p1CaseSlF f j c b d₀' (D ω)} := by
        refine measure_congr ?_
        filter_upwards [hD_ae] with ω hω
        change p1CaseSlF f j c b d₀' (keepDraw (p1PartGroup m j 1) (D' ω))
          ↔ p1CaseSlF f j c b d₀' (D ω)
        have h1 := keepDraw_p1Coord_caseSlF f j c b d₀' (D ω)
        rw [hd0'_id] at h1; rw [← hω]; exact h1
      rw [heq]; exact p1CaseSlF_prob_le esp hD c b d₀'
    -- Mutual independence of the 14 coordinates `Xr · i.succ`.
    have hind14 : iIndepFun (fun i : Fin 14 => fun ω => Xr ω i.succ) P := by
      have hinj : Function.Injective (fun i : Fin 14 => (i.succ : Fin 15).succ) :=
        (Fin.succ_injective 15).comp (Fin.succ_injective 14)
      exact ((p1PartGroup_iIndepFun hj hD).precomp hinj).congr fun i =>
        hD_ae.mono fun _ h => by dsimp only [Xr, Function.comp_def]; rw [h]
    -- Marginal bounds on `R_c i` and `R_c i ∩ {z < Z_c i}` for every `i : Fin 14`.
    have hPR : ∀ i : Fin 14, P (R_c i) ≤ ENNReal.ofReal (p1CoordRestrCap jl c i) := fun i => by
      have heq : P (R_c i) = P {ω | p1CaseRestr p1 c i b d₀' (D ω)} := by
        refine measure_congr ?_
        filter_upwards [hD_ae] with ω hω
        change p1CaseRestr p1 c i b d₀' (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) (D' ω))
          ↔ p1CaseRestr p1 c i b d₀' (D ω)
        have h1 := keepDraw_p1Coord_caseRestr p1 c i b d₀' (D ω)
        rw [hd0'_id] at h1; rw [← hω]; exact h1
      rw [heq]; exact p1CoordRestr_prob_le jl hD c i b d₀'
    have hPTail : ∀ (i : Fin 14) (z : ℝ),
        P (R_c i ∩ {ω | z < Z_c i ω}) ≤ ENNReal.ofReal (p1CoordTail pp c w_ch i z) := fun i z => by
      have heq : P (R_c i ∩ {ω | z < Z_c i ω})
          = P {ω | p1CaseRestr p1 c i b d₀' (D ω)
              ∧ z < p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀' (D ω)} := by
        refine measure_congr ?_
        filter_upwards [hD_ae] with ω hω
        change (p1CaseRestr p1 c i b d₀' (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) (D' ω))
            ∧ z < p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀'
                (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) (D' ω)))
          ↔ (p1CaseRestr p1 c i b d₀' (D ω)
            ∧ z < p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀' (D ω))
        have h1 := keepDraw_p1Coord_caseRestr p1 c i b d₀' (D ω)
        have h2 := keepDraw_p1Coord_coordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i
          d₀' (D ω)
        rw [hd0'_id] at h1 h2; rw [← hω, h1, h2]
      rw [heq]; exact p1CoordTail_sound pp hbatch hD hgb' c w_ch i z
    unfold p1BaseConvBound
    by_cases hpos : 0 < thr
    · rw [ite_eq_left hpos, ENNReal.ofReal_mul (p1CaseSlFCap_nonneg esp c)]
      refine mul_le_mul' hP_sl ?_
      have hE14_eq : E_14 = (⋂ i : Fin 14, R_c i)
          ∩ {ω | (p1GridIdx pp thr : ℝ) * pp.h_grid < ∑ i : Fin 14, Z_c i ω} := by
        ext ω; simp [E_14, hpos]
      rw [hE14_eq]
      have hind_pairs : iIndepFun
          (fun i : Fin 14 => fun ω => ((R_c i).indicator (fun _ => (1 : ℝ)) ω, Z_c i ω)) P := by
        let φ : ∀ i : Fin 14, Draw H R → ℝ × ℝ := fun i d =>
          (({d' | p1CaseRestr p1 c i b d₀' d'}).indicator (fun _ => (1 : ℝ)) d,
            p1CoordZ p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i d₀' d)
        have hmφ : ∀ i : Fin 14, Measurable (φ i) := fun i =>
          (measurable_const.indicator (measurableSet_comp_prod measurable_const measurable_id
            (measurableSet_p1CaseRestr_prod p1 c i b))).prodMk
          (measurable_comp_prod measurable_const measurable_id
            (measurable_p1CoordZ_prod p1 jl.a_pktR pp.L_bins (pp.θ_ch w_ch) a₃ b k_lo M_d i))
        have hcomp := hind14.comp φ hmφ
        have heq_f : (fun i : Fin 14 => φ i ∘ fun ω => Xr ω i.succ)
            = fun i : Fin 14 => fun ω => ((R_c i).indicator (fun _ => (1 : ℝ)) ω, Z_c i ω) := by
          funext i ω; ext
          · by_cases h : p1CaseRestr p1 c i b d₀' (Xr ω i.succ) <;> simp [φ, R_c, h]
          · rfl
        rwa [heq_f] at hcomp
      exact abelConvFin_sound (by omega) pp.hh_grid hm_R hm_Z
        (fun i => ae_of_all _ fun ω => p1CoordZ_nonneg p1 (pp.hθ_ch w_ch) ha3_nn _ _ _ _ _ _ _)
        hind_pairs (p1CoordRestrCap_nonneg jl c) hPR
        (fun i k _ => p1CoordTail_nonneg pp c w_ch i _)
        (fun i k _ => hPTail i _) (p1GridIdx pp thr) (Nat.min_le_left _ _)
    · rw [ite_eq_right hpos, ENNReal.ofReal_mul (p1CaseSlFCap_nonneg esp c)]
      refine mul_le_mul' hP_sl ?_
      have hsub : E_14 ⊆ ⋂ i ∈ (Finset.univ : Finset (Fin 14)), R_c i := fun ω hω => by
        simp only [Set.mem_iInter, Finset.mem_univ, forall_const]; exact Set.mem_iInter.1 hω.1
      refine (measure_mono hsub).trans ?_
      have hpre_i : (⋂ i ∈ (Finset.univ : Finset (Fin 14)), R_c i)
          = ⋂ i ∈ (Finset.univ : Finset (Fin 14)),
              (fun ω => Xr ω i.succ) ⁻¹' {d | p1CaseRestr p1 c i b d₀' d} := rfl
      have hmR' : ∀ i ∈ (Finset.univ : Finset (Fin 14)),
          MeasurableSet {d | p1CaseRestr p1 c i b d₀' d} := fun i _ =>
        measurableSet_comp_prod measurable_const measurable_id
          (measurableSet_p1CaseRestr_prod p1 c i b)
      rw [hpre_i, iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind14 Finset.univ hmR']
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => p1CoordRestrCap_nonneg jl c i)]
      exact Finset.prod_le_prod fun i _ => hPR i
  -- Integrate `hfiber` over the probability measure `P.map X₀`.
  calc ∫⁻ d₀, (P.map Xr) (Prod.mk d₀ ⁻¹' S) ∂(P.map X₀)
      ≤ ∫⁻ _, ENNReal.ofReal (p1BaseConvBound pp c w_ch thr) ∂(P.map X₀) :=
        lintegral_mono hfiber
    _ = ENNReal.ofReal (p1BaseConvBound pp c w_ch thr) := by
        rw [lintegral_const, measure_univ, mul_one]

end BaseConv

/-! ### Section 2: Per-case, per-window `ChosenMessage` peeling and Branch A -/

section CasePeel

/-- For monotone right-continuous tame `X` and `a ≤ t ≤ b`,
`backlogM X t ≤ backlogM X a + (X b - X a)`. -/
private theorem backlogM_le_add_inc_of_tame {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (ht : GenerativeWorld.Tame X)
    {a t b : Time} (hat : a ≤ t) (htb : t ≤ b) :
    backlogM X t ≤ backlogM X a + (X b - X a) := by
  rw [backlogM_eq_iSup hrc t]
  refine ciSup_le fun q => ?_
  have hXb : X t ≤ X b := hmono htb
  by_cases hq : a ≤ t - (q.1 : ℝ)
  · have hXa : X a ≤ X (t - (q.1 : ℝ)) := hmono hq
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    have hba := backlogM_nonneg hrc a
    linarith
  · push Not at hq
    have hbl_a : X a - X (t - (q.1 : ℝ)) - (a - (t - (q.1 : ℝ))) ≤ backlogM X a := by
      rw [← backlog_eq_backlogM hmono hrc]
      exact le_csSup (ht.bddAbove hmono a) ⟨t - (q.1 : ℝ), hq.le, rfl⟩
    linarith

/-- **Per-case Branch-A (`∃ t ∈ [u_0 - Δ, u_0], 0 < backlogM hp1 t`) probability bound
(`measure_piece1_branchA_le`):** uses `measure_chosen_sentIn_vary_le` for Case `c = 0` (`b0` drop)
and Fubini conditioning on `p1PartGroup 0` + independence of groups `1, 2..6, 7`. -/
theorem measure_piece1_branchA_le [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (su : WifiRunSetup m f p j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (la : ℕ+) (c : Fin 7) (b : ℕ) :
    let xf0 := handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b)
      measurable_const (fun _ _ => rfl)
    P {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
        ∧ D ω ∈ GoodBase pl p1 b
        ∧ p1CaseSlF f j c b (D ω) (D ω)
        ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (D ω) (D ω))
        ∧ 0 < backlogM ((D ω).hostPaused j) (pl.gridTime b 0 (D ω) - pl.Δ)
              + (valueAfter ((D ω).hostPaused j) (pl.gridTime b 0 (D ω))
                - valueAfter ((D ω).hostPaused j) (pl.gridTime b 0 (D ω) - pl.Δ))}
      ≤ ENNReal.ofReal (p1BranchAProb pp c) := by
  have _ := hD.prob
  intro xf0
  let F_A : Set (Draw H R) :=
    {d | d ∈ GoodBase pl p1 b
      ∧ p1CaseSlF f j c b d d
      ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b d d)
      ∧ 0 < backlogM (d.hostPaused j) (pl.gridTime b 0 d - pl.Δ)
            + (valueAfter (d.hostPaused j) (pl.gridTime b 0 d)
              - valueAfter (d.hostPaused j) (pl.gridTime b 0 d - pl.Δ))}
  have hFA_inv : MaskInvariant F_A := by
    have hm_hp1 : Measurable fun d : Draw H R => d.hostPaused j :=
      (measurable_pi_apply j).comp measurable_draw_hostPaused
    have hm_u0 : Measurable fun d : Draw H R => pl.gridTime b 0 d := pl.measurable_gridTime b 0
    have hm_A : MeasurableSet {d : Draw H R |
        0 < backlogM (d.hostPaused j) (pl.gridTime b 0 d - pl.Δ)
            + (valueAfter (d.hostPaused j) (pl.gridTime b 0 d)
              - valueAfter (d.hostPaused j) (pl.gridTime b 0 d - pl.Δ))} :=
      measurableSet_lt measurable_const
        ((measurable_backlogM_comp hm_hp1 (hm_u0.sub_const _)).add
          ((measurable_valueAfter_comp hm_hp1 hm_u0).sub
            (measurable_valueAfter_comp hm_hp1 (hm_u0.sub_const _))))
    have hm_sl : MeasurableSet {d : Draw H R | p1CaseSlF f j c b d d} :=
      measurableSet_comp_prod measurable_id measurable_id (measurableSet_p1CaseSlF_prod f j c b)
    have hm_re : MeasurableSet {d : Draw H R | ∀ i : Fin 14, p1CaseRestr p1 c i b d d} := by
      have heq : {d : Draw H R | ∀ i : Fin 14, p1CaseRestr p1 c i b d d}
          = ⋂ i : Fin 14, {d | p1CaseRestr p1 c i b d d} := by ext d; simp
      rw [heq]; exact MeasurableSet.iInter fun i =>
        measurableSet_comp_prod measurable_id measurable_id
          (measurableSet_p1CaseRestr_prod p1 c i b)
    refine ⟨(measurableSet_goodBase pl p1 b).inter (hm_sl.inter (hm_re.inter hm_A)),
      fun cm d => ?_⟩
    have hgb := (goodBase_maskInvariant pl p1 b).2 cm d
    have hsl : p1CaseSlF f j c b (maskDraw cm d) (maskDraw cm d) ↔ p1CaseSlF f j c b d d := by
      rw [← keepDraw_p1Coord_caseSlF f j c b (maskDraw cm d) (maskDraw cm d),
        keepDraw_p1Group_maskDraw j 0, keepDraw_p1Group_maskDraw j 1,
        keepDraw_p1Coord_caseSlF f j c b d d]
    have hre : ∀ i : Fin 14,
        p1CaseRestr p1 c i b (maskDraw cm d) (maskDraw cm d)
          ↔ p1CaseRestr p1 c i b d d := fun i => by
      rw [← keepDraw_p1Coord_caseRestr p1 c i b (maskDraw cm d) (maskDraw cm d),
        keepDraw_p1Group_maskDraw j 0, keepDraw_p1Group_maskDraw j ⟨i.1 + 2, by omega⟩,
        keepDraw_p1Coord_caseRestr p1 c i b d d]
    have hgt : pl.gridTime b 0 (maskDraw cm d) = pl.gridTime b 0 d := by
      rw [← pl.gridTime_keepDraw_clockSplit, keepDraw_clockSplit_maskDraw,
        pl.gridTime_keepDraw_clockSplit]
    have hhp : (maskDraw cm d).hostPaused j = d.hostPaused j := rfl
    change (maskDraw cm d ∈ GoodBase pl p1 b ∧ _) ↔ (d ∈ GoodBase pl p1 b ∧ _)
    simp only [hgb, hsl, hre, hgt, hhp]
  -- Peel `xf0` drop when `c = 0`.
  have hP_FA : P {ω | D ω ∈ F_A} ≤ ENNReal.ofReal (p1CaseSlFCap esp c
      * (∏ i : Fin 14, p1CoordRestrCap jl c i)
      * hpjWindowTail esp.hp1 pp.m_hp1_A pp.N_ab_A pp.kmax_A pl.Δ 0) := by
    let D' : Ω → Draw H R := hD.aemeasurable.mk D
    have hDm : Measurable D' := hD.aemeasurable.measurable_mk
    have hD_ae : D =ᵐ[P] D' := hD.aemeasurable.ae_eq_mk
    let X₀ : Ω → Draw H R := fun ω => keepDraw (p1PartGroup m j 0) (D' ω)
    let Xr : Ω → (Fin 15 → Draw H R) := fun ω k => keepDraw (p1PartGroup m j k.succ) (D' ω)
    have hX0_m : Measurable X₀ := (measurable_keepDraw _).comp hDm
    have hXr_m : Measurable Xr := measurable_pi_iff.2 fun k => (measurable_keepDraw _).comp hDm
    have _ : IsProbabilityMeasure (P.map X₀) :=
      (Measure.isProbabilityMeasure_map_iff hX0_m.aemeasurable).2 inferInstance
    have _ : IsProbabilityMeasure (P.map Xr) :=
      (Measure.isProbabilityMeasure_map_iff hXr_m.aemeasurable).2 inferInstance
    have hind0 : IndepFun X₀ Xr P := by
      let U : Set (Part H R) := ⋃ k : Fin 15, p1PartGroup m j k.succ
      have hdisj : Disjoint (p1PartGroup m j 0) U :=
        Set.disjoint_iUnion_right.2 fun k =>
          p1PartGroup_pairwiseDisjoint su.hj (Fin.succ_ne_zero k).symm
      have h1 := (indepFun_keepDraw_of_disjoint hD hdisj).comp measurable_id
        (measurable_pi_iff.2 fun k : Fin 15 => measurable_keepDraw (p1PartGroup m j k.succ))
      have hsub : ∀ (d : Draw H R) (k : Fin 15),
          keepDraw (p1PartGroup m j k.succ) (keepDraw U d) = keepDraw (p1PartGroup m j k.succ) d :=
        fun d k => keepDraw_keepDraw_of_subset
          (Set.subset_iUnion (fun k' : Fin 15 => p1PartGroup m j k'.succ) k) d
      have h1' : IndepFun (fun ω => keepDraw (p1PartGroup m j 0) (D ω))
          (fun ω (k : Fin 15) => keepDraw (p1PartGroup m j k.succ) (D ω)) P := by
        dsimp only [Function.comp_def, id_eq] at h1
        simp_rw [hsub] at h1
        exact h1
      exact h1'.congr (hD_ae.mono fun _ h => by dsimp only [X₀]; rw [h])
        (hD_ae.mono fun _ h => funext fun _ => by dsimp only [Xr]; rw [h])
    let SA : Set (Draw H R × (Fin 15 → Draw H R)) :=
      {q | q.1 ∈ GoodBase pl p1 b
        ∧ p1CaseSlF f j c b (keepDraw (p1PartGroup m j 0) q.1) (q.2 0)
        ∧ (∀ i : Fin 5, p1CaseRestr p1 c ⟨i.1, by omega⟩ b
            (keepDraw (p1PartGroup m j 0) q.1) (q.2 ⟨i.1 + 1, by omega⟩))
        ∧ 0 < backlogM ((q.2 6).hostPaused j)
                (pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1) - pl.Δ)
              + (valueAfter ((q.2 6).hostPaused j)
                  (pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1))
                - valueAfter ((q.2 6).hostPaused j)
                  (pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1) - pl.Δ))}
    have hmSA : MeasurableSet SA := by
      have hm0 : Measurable fun q : Draw H R × (Fin 15 → Draw H R) =>
          keepDraw (p1PartGroup m j 0) q.1 := (measurable_keepDraw _).comp measurable_fst
      have hm_u0 : Measurable fun q : Draw H R × (Fin 15 → Draw H R) =>
          pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1) :=
        (pl.measurable_gridTime b 0).comp hm0
      have hm_hp1 : Measurable fun q : Draw H R × (Fin 15 → Draw H R) => (q.2 6).hostPaused j :=
        ((measurable_pi_apply j).comp measurable_draw_hostPaused).comp
          ((measurable_pi_apply 6).comp measurable_snd)
      have hm_sl : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) |
          p1CaseSlF f j c b (keepDraw (p1PartGroup m j 0) q.1) (q.2 0)} :=
        measurableSet_comp_prod hm0 ((measurable_pi_apply 0).comp measurable_snd)
          (measurableSet_p1CaseSlF_prod f j c b)
      have hm_re : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) |
          ∀ i : Fin 5, p1CaseRestr p1 c ⟨i.1, by omega⟩ b
            (keepDraw (p1PartGroup m j 0) q.1) (q.2 ⟨i.1 + 1, by omega⟩)} := by
        have heq : {q : Draw H R × (Fin 15 → Draw H R) |
            ∀ i : Fin 5, p1CaseRestr p1 c ⟨i.1, by omega⟩ b
              (keepDraw (p1PartGroup m j 0) q.1) (q.2 ⟨i.1 + 1, by omega⟩)}
            = ⋂ i : Fin 5, {q | p1CaseRestr p1 c ⟨i.1, by omega⟩ b
              (keepDraw (p1PartGroup m j 0) q.1) (q.2 ⟨i.1 + 1, by omega⟩)} := by ext q; simp
        rw [heq]
        exact MeasurableSet.iInter fun i =>
          measurableSet_comp_prod hm0
            ((measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin 15)).comp measurable_snd)
            (measurableSet_p1CaseRestr_prod p1 c ⟨i.1, by omega⟩ b)
      have hm_A : MeasurableSet {q : Draw H R × (Fin 15 → Draw H R) |
          0 < backlogM ((q.2 6).hostPaused j)
              (pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1) - pl.Δ)
            + (valueAfter ((q.2 6).hostPaused j)
                (pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1))
              - valueAfter ((q.2 6).hostPaused j)
                (pl.gridTime b 0 (keepDraw (p1PartGroup m j 0) q.1) - pl.Δ))} :=
        measurableSet_lt measurable_const
          ((measurable_backlogM_comp hm_hp1 (hm_u0.sub_const pl.Δ)).add
            ((measurable_valueAfter_comp hm_hp1 hm_u0).sub
              (measurable_valueAfter_comp hm_hp1 (hm_u0.sub_const pl.Δ))))
      exact ((measurableSet_goodBase pl p1 b).preimage measurable_fst).inter
        (hm_sl.inter (hm_re.inter hm_A))
    have h7_hp1 : ∀ d : Draw H R, (keepDraw (p1PartGroup m j 7) d).hostPaused j = d.hostPaused j :=
      fun d => by
        have hmem : Part.hostPaused (R := R) j ∈ p1PartGroup m j 7 := rfl
        change keepParts (p1PartGroup m j 7) (d.part (GenerativeWorld.refOrientation H))
          (.hostPaused j) = _
        unfold keepParts; rw [ite_eq_left hmem]; rfl
    have hcov : {ω | D ω ∈ F_A} ≤ᵐ[P] ((fun ω => (X₀ ω, Xr ω)) ⁻¹' SA) := by
      filter_upwards [hD_ae] with ω hω hFA
      change D ω ∈ F_A at hFA; rw [hω] at hFA
      have hg0 : keepDraw (p1PartGroup m j 0) (X₀ ω) = keepDraw (p1PartGroup m j 0) (D' ω) :=
        keepDraw_p1Base_idem j (D' ω)
      refine ⟨(goodBase_keepDraw pl p1 b (D' ω)).2 hFA.1, ?_, ?_, ?_⟩
      · rw [hg0]; exact (keepDraw_p1Coord_caseSlF f j c b (D' ω) (D' ω)).2 hFA.2.1
      · intro i
        have hgi : (⟨i.1 + 1, by omega⟩ : Fin 15).succ = (⟨i.1 + 2, by omega⟩ : Fin 16) := rfl
        dsimp only [Xr]; rw [hg0, hgi]
        exact (keepDraw_p1Coord_caseRestr p1 c ⟨i.1, by omega⟩ b (D' ω) (D' ω)).2
          (hFA.2.2.1 ⟨i.1, by omega⟩)
      · have h6 : (6 : Fin 15).succ = (7 : Fin 16) := rfl
        dsimp only [Xr]; rw [hg0, h6, h7_hp1, keepDraw_p1Base_gridTime]
        exact hFA.2.2.2
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX0_m.aemeasurable hXr_m.aemeasurable).1
      hind0
    refine (measure_mono_ae hcov).trans ?_
    rw [← Measure.map_apply (hX0_m.prodMk hXr_m) hmSA, hmap, Measure.prod_apply hmSA]
    have hfiber : ∀ d₀ : Draw H R, (P.map Xr) (Prod.mk d₀ ⁻¹' SA)
        ≤ ENNReal.ofReal (p1CaseSlFCap esp c * (∏ i : Fin 14, p1CoordRestrCap jl c i)
            * hpjWindowTail esp.hp1 pp.m_hp1_A pp.N_ab_A pp.kmax_A pl.Δ 0) := by
      intro d₀
      by_cases hgb : d₀ ∈ GoodBase pl p1 b
      swap
      · have hemp : Prod.mk d₀ ⁻¹' SA = ∅ := by
          ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hx; exact hgb hx.1
        rw [hemp, measure_empty]; exact zero_le
      set d₀' := keepDraw (p1PartGroup m j 0) d₀
      have hd0'_id : keepDraw (p1PartGroup m j 0) d₀' = d₀' := keepDraw_p1Base_idem j d₀
      rw [Measure.map_apply hXr_m (hmSA.preimage measurable_prodMk_left)]
      -- Use `iIndepFun` of the 7 groups `Xr · 0..6` (i.e. `p1PartGroup 1..7`)!
      let emb7 : Fin 7 → Fin 15 := fun k => ⟨k.1, by omega⟩
      have hind7 : iIndepFun (fun k : Fin 7 => fun ω => Xr ω (emb7 k)) P := by
        have hinj : Function.Injective (fun k : Fin 7 => (emb7 k).succ) :=
          fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [emb7] at this; omega)
        exact ((p1PartGroup_iIndepFun su.hj hD).precomp hinj).congr fun k =>
          hD_ae.mono fun _ h => by dsimp only [Xr, Function.comp_def]; rw [h]
      let sets7 : Fin 7 → Set (Draw H R) := fun k =>
        if hk0 : k.1 = 0 then {d | p1CaseSlF f j c b d₀' d}
        else if hk5 : k.1 < 6 then {d | p1CaseRestr p1 c ⟨k.1 - 1, by omega⟩ b d₀' d}
        else {d | 0 < backlogM (d.hostPaused j) (pl.gridTime b 0 d₀' - pl.Δ)
              + (valueAfter (d.hostPaused j) (pl.gridTime b 0 d₀')
                - valueAfter (d.hostPaused j) (pl.gridTime b 0 d₀' - pl.Δ))}
      have hm7 : ∀ k ∈ (Finset.univ : Finset (Fin 7)), MeasurableSet (sets7 k) := fun k _ => by
        dsimp only [sets7]; split_ifs with hk0 hk5
        · exact measurableSet_comp_prod measurable_const measurable_id
            (measurableSet_p1CaseSlF_prod f j c b)
        · exact measurableSet_comp_prod measurable_const measurable_id
            (measurableSet_p1CaseRestr_prod p1 c ⟨k.1 - 1, by omega⟩ b)
        · have hm_hp1 : Measurable fun d : Draw H R => d.hostPaused j :=
            (measurable_pi_apply j).comp measurable_draw_hostPaused
          exact measurableSet_lt measurable_const
            ((measurable_backlogM_comp hm_hp1 measurable_const).add
              ((measurable_valueAfter_comp hm_hp1 measurable_const).sub
                (measurable_valueAfter_comp hm_hp1 measurable_const)))
      have hset7 : Xr ⁻¹' (Prod.mk d₀ ⁻¹' SA)
          = ⋂ k ∈ (Finset.univ : Finset (Fin 7)), (fun ω => Xr ω (emb7 k)) ⁻¹' sets7 k := by
        ext ω
        simp only [Set.mem_preimage, SA, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ,
          forall_const, emb7]
        constructor
        · rintro ⟨-, hsl, hre, hA⟩ ⟨k, hk⟩
          dsimp only [sets7]; split_ifs with hk0 hk5
          · subst hk0; exact hsl
          · have hre' := hre ⟨k - 1, by omega⟩
            have hfin : (⟨k - 1 + 1, by omega⟩ : Fin 15) = ⟨k, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at hre'; exact hre'
          · have hk6 : k = 6 := by omega
            subst hk6; exact hA
        · intro hall
          refine ⟨hgb, ?_, ?_, ?_⟩
          · simpa [sets7] using hall 0
          · intro ⟨i, hi⟩
            have h1 := hall ⟨i + 1, by omega⟩
            dsimp only [sets7] at h1
            rw [dite_eq_right (by omega), dite_eq_left (by omega)] at h1
            have hfin : (⟨i + 1 - 1, by omega⟩ : Fin 14) = ⟨i, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at h1; exact h1
          · simpa [sets7] using hall 6
      rw [hset7, iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind7 Finset.univ hm7]
      have hprod_eq : (∏ i : Fin 14, p1CoordRestrCap jl c i)
          = ∏ i : Fin 5, p1CoordRestrCap jl c ⟨i.1, by omega⟩ := by
        have h1 : ∀ i : Fin 14, 5 ≤ i.1 → p1CoordRestrCap jl c i = 1 := by
          rintro ⟨i, hi⟩ hge; interval_cases i
          all_goals (rcases c with ⟨c, hc⟩; interval_cases c <;> rfl)
        let fR : ℕ → ℝ := fun i => if hi : i < 14 then p1CoordRestrCap jl c ⟨i, hi⟩ else 1
        have hfn14 : (∏ i : Fin 14, p1CoordRestrCap jl c i) = ∏ i : Fin 14, fR i.1 :=
          Finset.prod_congr rfl fun i _ => by dsimp only [fR]; rw [dite_eq_left i.2]
        have hfn5 : (∏ i : Fin 5, p1CoordRestrCap jl c ⟨i.1, by omega⟩) = ∏ i : Fin 5, fR i.1 :=
          Finset.prod_congr rfl fun i _ => by
            dsimp only [fR]; rw [dite_eq_left (by omega : i.1 < 14)]
        rw [hfn14, hfn5, Fin.prod_univ_eq_prod_range fR 14, Fin.prod_univ_eq_prod_range fR 5]
        have hsplit : Finset.range 14 = Finset.range 5 ∪ Finset.Ico 5 14 := by decide
        rw [hsplit, Finset.prod_union (by decide)]
        have hone : (∏ i ∈ Finset.Ico 5 14, fR i) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hmem := Finset.mem_Ico.1 hi
            dsimp only [fR]; rw [dite_eq_left hmem.2]; exact h1 ⟨i, hmem.2⟩ hmem.1
        rw [hone, mul_one]
      have hP0 : P ((fun ω => Xr ω 0) ⁻¹' sets7 0) ≤ ENNReal.ofReal (p1CaseSlFCap esp c) := by
        have heq : P ((fun ω => Xr ω 0) ⁻¹' sets7 0) = P {ω | p1CaseSlF f j c b d₀' (D ω)} := by
          refine measure_congr ?_
          filter_upwards [hD_ae] with ω hω
          change p1CaseSlF f j c b d₀' (keepDraw (p1PartGroup m j 1) (D' ω))
            ↔ p1CaseSlF f j c b d₀' (D ω)
          have h1 := keepDraw_p1Coord_caseSlF f j c b d₀' (D ω)
          rw [hd0'_id] at h1; rw [← hω]; exact h1
        rw [heq]; exact p1CaseSlF_prob_le esp hD c b d₀'
      have hPi : ∀ i : Fin 5,
          P ((fun ω => Xr ω ⟨i.1 + 1, by omega⟩) ⁻¹' sets7 ⟨i.1 + 1, by omega⟩)
            ≤ ENNReal.ofReal (p1CoordRestrCap jl c ⟨i.1, by omega⟩) := fun i => by
        have heq : P ((fun ω => Xr ω ⟨i.1 + 1, by omega⟩) ⁻¹' sets7 ⟨i.1 + 1, by omega⟩)
            = P {ω | p1CaseRestr p1 c ⟨i.1, by omega⟩ b d₀' (D ω)} := by
          refine measure_congr ?_
          filter_upwards [hD_ae] with ω hω
          dsimp only [Set.mem_preimage, sets7]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hfin : (⟨i.1 + 1 - 1, by omega⟩ : Fin 14) = ⟨i.1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          change p1CaseRestr p1 c ⟨i.1, by omega⟩ b d₀'
              (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) (D' ω))
            ↔ p1CaseRestr p1 c ⟨i.1, by omega⟩ b d₀' (D ω)
          have h1 := keepDraw_p1Coord_caseRestr p1 c ⟨i.1, by omega⟩ b d₀' (D ω)
          rw [hd0'_id] at h1; rw [← hω]; exact h1
        rw [heq]; exact p1CoordRestr_prob_le jl hD c ⟨i.1, by omega⟩ b d₀'
      have hP6 : P ((fun ω => Xr ω 6) ⁻¹' sets7 6)
          ≤ ENNReal.ofReal (hpjWindowTail esp.hp1 pp.m_hp1_A pp.N_ab_A pp.kmax_A pl.Δ 0) := by
        have heq : P ((fun ω => Xr ω 6) ⁻¹' sets7 6)
            = P {ω | 0 < backlogM ((D ω).hostPaused j) (pl.gridTime b 0 d₀' - pl.Δ)
                  + ((D ω).hostPaused j ((pl.gridTime b 0 d₀' - pl.Δ) + pl.Δ)
                    - (D ω).hostPaused j (pl.gridTime b 0 d₀' - pl.Δ))} := by
          refine measure_congr ?_
          filter_upwards [hD_ae] with ω hω
          have hsh := hD.shaped ω
          have h6 : (6 : Fin 15).succ = (7 : Fin 16) := rfl
          have ht : (pl.gridTime b 0 d₀' - pl.Δ) + pl.Δ = pl.gridTime b 0 d₀' := by ring
          change (0 < backlogM ((keepDraw (p1PartGroup m j 7) (D' ω)).hostPaused j)
              (pl.gridTime b 0 d₀' - pl.Δ)
            + (valueAfter ((keepDraw (p1PartGroup m j 7) (D' ω)).hostPaused j)
                (pl.gridTime b 0 d₀')
              - valueAfter ((keepDraw (p1PartGroup m j 7) (D' ω)).hostPaused j)
                (pl.gridTime b 0 d₀' - pl.Δ))) ↔ _
          rw [← hω, h7_hp1, ht, valueAfter_eq (hsh.hostPaused_right j _),
            valueAfter_eq (hsh.hostPaused_right j _)]
        rw [heq]
        exact measure_backlogM_add_inc_gt_le esp.hhp1
          (esp.hhp1_r ▸ esp.hhp1_l ▸ episodeProcess_hostPaused hD j)
          (pl.gridTime b 0 d₀' - pl.Δ) pl.hΔ_pos.le le_rfl pp.hm_hp1_A pp.hN_ab_A pp.kmax_A
      have hprod7 : (∏ k : Fin 7, P ((fun ω => Xr ω (emb7 k)) ⁻¹' sets7 k))
          = P ((fun ω => Xr ω 0) ⁻¹' sets7 0)
            * (∏ i : Fin 5, P ((fun ω => Xr ω ⟨i.1 + 1, by omega⟩) ⁻¹' sets7 ⟨i.1 + 1, by omega⟩))
            * P ((fun ω => Xr ω 6) ⁻¹' sets7 6) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, ← mul_assoc]; rfl
      rw [hprod7, hprod_eq,
        ENNReal.ofReal_mul (mul_nonneg (p1CaseSlFCap_nonneg esp c)
          (Finset.prod_nonneg fun i _ => p1CoordRestrCap_nonneg jl c _)),
        ENNReal.ofReal_mul (p1CaseSlFCap_nonneg esp c),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => p1CoordRestrCap_nonneg jl c _)]
      exact mul_le_mul' (mul_le_mul' hP0 (Finset.prod_le_prod fun i _ => hPi i)) hP6
    calc ∫⁻ d₀, (P.map Xr) (Prod.mk d₀ ⁻¹' SA) ∂(P.map X₀)
        ≤ ∫⁻ _, ENNReal.ofReal (p1CaseSlFCap esp c * (∏ i : Fin 14, p1CoordRestrCap jl c i)
            * hpjWindowTail esp.hp1 pp.m_hp1_A pp.N_ab_A pp.kmax_A pl.Δ 0) ∂(P.map X₀) :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (p1CaseSlFCap esp c * (∏ i : Fin 14, p1CoordRestrCap jl c i)
            * hpjWindowTail esp.hp1 pp.m_hp1_A pp.N_ab_A pp.kmax_A pl.Δ 0) := by
          rw [lintegral_const, measure_univ, mul_one]
  unfold p1BranchAProb
  by_cases hc0 : c.1 = 0
  · rw [ite_eq_left hc0]
    have hsub : {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
          ∧ D ω ∈ F_A}
        ⊆ {ω | D ω ∈ F_A ∧ ∀ _ ∈ ({()} : Finset Unit),
            D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true}} := fun ω hω =>
      ⟨hω.2, fun _ _ => hω.1 hc0⟩
    refine (measure_mono hsub).trans ?_
    have : Countable (ℕ ×ₗ ℕ) :=
      (Equiv.countable_iff (Equiv.ofBijective (ofLex (α := ℕ × ℕ))
        ⟨fun _ _ h => h, fun x => ⟨toLex x, rfl⟩⟩)).2 inferInstance
    have hpeel := measure_chosen_sentIn_vary_le hD
      (knownAt_sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
      (fun t => measurable_sentBefore (m := m) (f := f) (la := la)
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) t)
      (fun d => sentBefore_mono d) (fun _ : Unit => xf0)
      (fun a b hne => absurd (Subsingleton.elim a b) hne)
      (A := fun _ => {u : ℝ × Bool | u.2 = true})
      (fun _ => measurable_snd (measurableSet_singleton true))
      (p := fun _ => ENNReal.ofReal (f.lossProbability m.sender j))
      (fun _ => drawLaw_drop_le m.sender j) {()} hFA_inv
    refine hpeel.trans ?_
    simp only [Finset.prod_singleton]
    rw [mul_comm, mul_assoc (f.lossProbability m.sender j),
      mul_assoc (f.lossProbability m.sender j),
      ENNReal.ofReal_mul (f.lossProbability_nonneg m.sender j)]
    exact mul_le_mul' le_rfl hP_FA
  · rw [ite_eq_right hc0, one_mul]
    have hsubA : {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
        ∧ D ω ∈ F_A} ⊆ {ω | D ω ∈ F_A} := fun _ hω => hω.2
    exact (measure_mono hsubA).trans hP_FA

/-- **Per-case, per-window Branch-B peeling bound (`measure_piece1_case_win_le`):**
combines `measure_chosen_peel_bins_le`, `measure_chosen_sentIn_vary_le` (Bin 0),
`measure_chosen_binom_geom_3tier_centered_le` (Bins `1..N_ch` & Overflow via
`Piece1Spec.p1Chosen_disjoint`), and `measure_p1_base_conv_le`. -/
theorem measure_piece1_case_win_le [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (su : WifiRunSetup m f p j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (la : ℕ+) (c : Fin 7) (w_ch : ChWin pp.nBlk_ch) (b : ℕ) :
    let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
    let nPreQ := if m_hi = 0 then 0 else qPreSlackCount pl (m_hi + 2)
    let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
    let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
    let xf0 := handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b)
      measurable_const (fun _ _ => rfl)
    P {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
        ∧ D ω ∈ GoodBase pl p1 b
        ∧ p1CaseSlF f j c b (D ω) (D ω)
        ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (D ω) (D ω))
        ∧ (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
            + chWinDrift p1.K_eff p1.c_ch p1.A_ch pp.blkLo_ch w_ch - p1.detConst
          ≤ (∑ i : Fin 9, epCoordZM p1 i b (D ω) (D ω))
            + (∑ q : Fin 10, jitSubZM p1 q b (D ω) (D ω))
            + p1.chSum la b m_hi nPreQ k_lo M_d a₃ (D ω)}
      ≤ ENNReal.ofReal (p1CaseWinProb pp c w_ch) := by
  have _ := hD.prob
  intro m_hi nPreQ k_lo M_d a₃ xf0
  set rhs := p1WinRhs pp w_ch
  set g := pp.g_ch w_ch
  set θ := pp.θ_ch w_ch
  have ha3_nn : 0 ≤ a₃ := by dsimp only [a₃]; split_ifs <;> positivity
  let α₁ : ℝ := (Real.exp (θ * (p.arqBatchCap : ℝ)) - 1) / θ
  let α₃ : ℝ := (Real.exp (θ * a₃) - 1) / θ
  let δ_g : ℝ := p1TMax p1 / (pp.L_bins : ℝ)
  let C_diff : Draw H R → ℝ := fun d =>
    α₁ * Real.exp (jl.a_pktR * δ_g)
      * ∑ k : Fin M_d, Real.exp (-jl.a_pktR * min (p1TMax p1) (max 0 (p1.revDiffThr b k_lo k d)))
  let C_pos : Draw H R → ℝ := fun d =>
    α₃ * ∑ k : Fin M_d, Real.exp (-jl.a_pktR * p1.revPosThr (p1.revPosIdx b k_lo k d))
  let L_ch : Draw H R → ℝ := fun d => p1.chSum la b m_hi nPreQ k_lo M_d a₃ d - C_diff d - C_pos d
  let n_f : ℕ := if c.1 = 0 then 1 else 0
  let xf : Fin n_f → ChosenMessage
      (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la) := fun _ => xf0
  let F_extra : Set (Draw H R) :=
    {d | ∀ r : Fin n_f, d ∈ (xf r).sentIn Set.univ {u : ℝ × Bool | u.2 = true}}
  let E_top : Set (Draw H R) := p1BaseEvent pp c w_ch b 0
  let E_ep : ℝ → Set (Draw H R) := fun x => p1BaseEvent pp c w_ch b (rhs - x)
  -- Helper: `chosen_binom_geom_3tier_centered_le` applied to `MaskInvariant F` and threshold `t`.
  have h3tier : ∀ (F : Set (Draw H R)) (_hF : MaskInvariant F) (t_thr : ℝ),
      P {ω | D ω ∈ F_extra ∧ D ω ∈ F ∧ t_thr ≤ L_ch (D ω)}
        ≤ ENNReal.ofReal (p1ChosenWinBound pp c w_ch t_thr) * P {ω | D ω ∈ F} := by
    intro F hF t_thr
    have hsub : {ω | D ω ∈ F_extra ∧ D ω ∈ F ∧ t_thr ≤ L_ch (D ω)}
        ⊆ {ω | D ω ∈ F
          ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ {u : ℝ × Bool | u.2 = true})
          ∧ t_thr + C_diff (D ω) + C_pos (D ω) ≤ p1.chSum la b m_hi nPreQ k_lo M_d a₃ (D ω)} :=
      fun ω ⟨hf, hF', hle⟩ => ⟨hF', hf, by dsimp only [L_ch] at hle; linarith⟩
    refine (measure_mono hsub).trans ?_
    have hdisj := p1.p1Chosen_disjoint su la b nPreQ k_lo M_d (n_f := n_f)
      (by dsimp only [n_f]; split_ifs <;> omega)
    have hpx : ∀ u : P1XIdx p1 nPreQ,
        drawLaw f (p1.xMsg la b nPreQ u).link (p1.xSet nPreQ u)
          ≤ ENNReal.ofReal (p1XProb jl nPreQ u) := fun u => by
      rcases u with k | ⟨k', q'⟩ | ⟨q_idx, l⟩ | c_i
      · exact drawLaw_dropOrGe_exp_le m.sender j jl.ha_pktF p1.hd_pkt_U jl.hlaw_pktF
      · dsimp only [Piece1Spec.xMsg, Piece1Spec.xSet, p1XProb]; split_ifs
        · exact drawLaw_dropOrGe_exp_le m.sender j jl.ha_pktF p1.hd_pkt_U jl.hlaw_pktF
        · rw [measure_empty]; exact zero_le
      · dsimp only [Piece1Spec.xMsg, Piece1Spec.xSet, p1XProb]; split_ifs
        · exact drawLaw_dropOrGe_exp_le m.sender j jl.ha_pktF p1.hd_pkt_pipe jl.hlaw_pktF
        · exact drawLaw_dropOrGe_exp_le m.sender j jl.ha_pktF p1.hd_pkt_post jl.hlaw_pktF
      · exact drawLaw_dropOrGe_exp_le m.sender j jl.ha_pktF cp.hD_pkt_b jl.hlaw_pktF
    have hpy : ∀ k : Fin pl.K_L,
        drawLaw f (cleanTrigChosen pl la b (p1.p1EpClean_measurable b)
            (p1.p1EpClean_maskInvariant b) k).link {z : ℝ × Bool | z.2 = true ∨ p1.D_pkt_tr < z.1}
          ≤ ENNReal.ofReal (p1CleanTrigProb jl) := fun _ => by
      have hsub_tr : {z : ℝ × Bool | z.2 = true ∨ p1.D_pkt_tr < z.1}
          ⊆ {z : ℝ × Bool | z.2 = true ∨ p1.D_pkt_tr ≤ z.1} := fun _ hz => hz.imp id le_of_lt
      exact (measure_mono hsub_tr).trans
        (drawLaw_dropOrGe_exp_le m.sender j jl.ha_pktF p1.hD_pkt_tr_nn jl.hlaw_pktF)
    have hBy_m : MeasurableSet {z : ℝ × Bool | z.2 = true ∨ p1.D_pkt_tr < z.1} :=
      (measurable_snd (measurableSet_singleton true)).union
        (measurableSet_Ioi.preimage measurable_fst)
    have : Countable (ℕ ×ₗ ℕ) :=
      (Equiv.countable_iff (Equiv.ofBijective (ofLex (α := ℕ × ℕ))
        ⟨fun _ _ h => h, fun x => ⟨toLex x, rfl⟩⟩)).2 inferInstance
    exact measure_chosen_binom_geom_3tier_centered_le hD
      (knownAt_sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
      (fun t => measurable_sentBefore (m := m) (f := f) (la := la)
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) t)
      (fun d => sentBefore_mono d) pp.hL_bins
      xf (fun _ => {u : ℝ × Bool | u.2 = true}) (fun _ => f.lossProbability m.sender j)
      (fun _ => measurable_snd (measurableSet_singleton true))
      (fun _ => f.lossProbability_nonneg m.sender j)
      (fun _ => drawLaw_drop_le m.sender j)
      (p1.xMsg la b nPreQ) (p1.xSet nPreQ) (p1XProb jl nPreQ) (p1.xWt m_hi nPreQ)
      (p1.measurableSet_xSet nPreQ) (p1XProb_nonneg jl nPreQ) (p1.xWt_nonneg m_hi nPreQ) hpx
      (cleanTrigChosen pl la b (p1.p1EpClean_measurable b) (p1.p1EpClean_maskInvariant b))
      (fun _ => {z : ℝ × Bool | z.2 = true ∨ p1.D_pkt_tr < z.1})
      (p1CleanTrigProb jl) (p.arqBatchCap : ℝ)
      (fun _ => hBy_m) (p1CleanTrigProb_nonneg jl) (Nat.cast_nonneg _) hpy
      (p1.zMsg la b k_lo M_d)
      (fun k => p1.revDiffThr b k_lo k) (fun k => p1.measurable_revDiffThr b k_lo k)
      (fun k => p1.revDiffThr_maskDraw b k_lo k)
      (fun _ => {u : ℝ × Bool | u.2 = true})
      (fun _ => measurable_snd (measurableSet_singleton true))
      (f.lossProbability_nonneg j m.sender) (fun _ => drawLaw_drop_le j m.sender)
      (fun k => p1.revPosIdx b k_lo k) (fun k => p1.measurable_revPosIdx b k_lo k)
      (fun k => p1.revPosIdx_maskDraw b k_lo k)
      p1.revPosThr p1.revPosThr_nonneg
      jl.ha_pktR pp.ht_max_pos (Nat.cast_nonneg _) (by positivity) ha3_nn (pp.hθ_ch w_ch)
      (fun _ g' hg' => drawLaw_ge_exp_le j m.sender jl.ha_pktR hg' jl.hlaw_pktR)
      hdisj
      (cleanTrigCount pl la b (p1.p1EpClean_measurable b) (p1.p1EpClean_maskInvariant b)
        {z : ℝ × Bool | z.2 = true ∨ p1.D_pkt_tr < z.1})
      (cleanTrigCount_le pl la b _ _ _)
      (cleanTrigCount_chain pl la b _ _ _)
      hF t_thr
  -- Monotonicity of `E_ep`.
  have hmono_E : ∀ x y : ℝ, x ≤ y → E_ep x ⊆ E_ep y := fun x y hxy d ⟨h1, h2, h3, h4⟩ => by
    refine ⟨h1, h2, h3, fun hy => ?_⟩
    have hx : 0 < rhs - x := by linarith
    have hidx : (p1GridIdx pp (rhs - y) : ℝ) * pp.h_grid
        ≤ (p1GridIdx pp (rhs - x) : ℝ) * pp.h_grid :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (p1GridIdx_mono pp (by linarith))) pp.hh_grid.le
    exact lt_of_le_of_lt hidx (h4 hx)
  -- Inclusion of the target event into `E_top ∩ F_extra ∩ {D ω ∈ E_ep (L_ch (D ω))}`.
  have hcov : {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
        ∧ D ω ∈ GoodBase pl p1 b
        ∧ p1CaseSlF f j c b (D ω) (D ω)
        ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (D ω) (D ω))
        ∧ (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
            + chWinDrift p1.K_eff p1.c_ch p1.A_ch pp.blkLo_ch w_ch - p1.detConst
          ≤ (∑ i : Fin 9, epCoordZM p1 i b (D ω) (D ω))
            + (∑ q : Fin 10, jitSubZM p1 q b (D ω) (D ω))
            + p1.chSum la b m_hi nPreQ k_lo M_d a₃ (D ω)}
      ⊆ {ω | D ω ∈ E_top ∧ D ω ∈ F_extra ∧ D ω ∈ E_ep (L_ch (D ω))} := by
    intro ω ⟨hxf, hgb, hsl, hre, hineq⟩
    have hF_ex : D ω ∈ F_extra := fun r => by
      have hc0 : c.1 = 0 := by
        have hr := r.2; dsimp only [n_f] at hr
        split_ifs at hr with h
        · exact h
        · omega
      exact hxf hc0
    have htop : D ω ∈ E_top := ⟨hgb, hsl, hre, fun h => absurd h (lt_irrefl 0)⟩
    have hsum14 : (∑ i : Fin 9, epCoordZM p1 i b (D ω) (D ω))
          + (∑ q : Fin 10, jitSubZM p1 q b (D ω) (D ω))
          + C_diff (D ω) + C_pos (D ω)
        ≤ (∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d i (D ω) (D ω))
          + p1CPosConst p1 jl.a_pktR θ a₃ M_d := by
      have hcpos := p1CPos_le_const_add_excess p1 (a_pkt := jl.a_pktR) (pp.hθ_ch w_ch) ha3_nn
        b k_lo M_d (D ω)
      have hcdiff_eq : C_diff (D ω) = p1CDiffTerm p1 jl.a_pktR pp.L_bins θ b k_lo M_d (D ω) (D ω) :=
        rfl
      have hexp14 : (∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d i (D ω) (D ω))
          = (∑ i : Fin 9, epCoordZM p1 i b (D ω) (D ω))
            + (∑ q : Fin 10, jitSubZM p1 q b (D ω) (D ω))
            + p1CDiffTerm p1 jl.a_pktR pp.L_bins θ b k_lo M_d (D ω) (D ω)
            + p1CPosExcess p1 jl.a_pktR θ a₃ b k_lo M_d 0 (D ω) (D ω)
            + p1CPosExcess p1 jl.a_pktR θ a₃ b k_lo M_d 1 (D ω) (D ω) := by
        have hu14 : (Finset.univ : Finset (Fin 14))
            = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
        have hu9 : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
        have hu10 : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
        rw [hu14, hu9, hu10]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
        have hz0 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 0 (D ω) (D ω)
            = epCoordZM p1 0 b (D ω) (D ω) := rfl
        have hz1 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 1 (D ω) (D ω)
            = epCoordZM p1 1 b (D ω) (D ω) := rfl
        have hz2 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 2 (D ω) (D ω)
            = epCoordZM p1 2 b (D ω) (D ω) := rfl
        have hz3 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 3 (D ω) (D ω)
            = epCoordZM p1 3 b (D ω) (D ω) := rfl
        have hz4 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 4 (D ω) (D ω)
            = epCoordZM p1 4 b (D ω) (D ω) := rfl
        have hz5 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 5 (D ω) (D ω)
            = epCoordZM p1 5 b (D ω) (D ω) := rfl
        have hz6 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 6 (D ω) (D ω)
            = epCoordZM p1 6 b (D ω) (D ω) := rfl
        have hz7 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 7 (D ω) (D ω)
            = epCoordZM p1 7 b (D ω) (D ω) := rfl
        have hz8 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 8 (D ω) (D ω)
            = epCoordZM p1 8 b (D ω) (D ω) := rfl
        have hz9 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 9 (D ω) (D ω)
            = jitSubZM p1 0 b (D ω) (D ω) + jitSubZM p1 1 b (D ω) (D ω) := rfl
        have hz10 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 10 (D ω) (D ω)
            = jitSubZM p1 2 b (D ω) (D ω) + jitSubZM p1 3 b (D ω) (D ω) := rfl
        have hz11 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 11 (D ω) (D ω)
            = jitSubZM p1 4 b (D ω) (D ω) + jitSubZM p1 5 b (D ω) (D ω) := rfl
        have hz12 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 12 (D ω) (D ω)
            = jitSubZM p1 6 b (D ω) (D ω) + jitSubZM p1 7 b (D ω) (D ω) := rfl
        have hz13 : p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d 13 (D ω) (D ω)
            = jitSubZM p1 8 b (D ω) (D ω) + jitSubZM p1 9 b (D ω) (D ω)
              + p1CDiffTerm p1 jl.a_pktR pp.L_bins θ b k_lo M_d (D ω) (D ω)
              + p1CPosExcess p1 jl.a_pktR θ a₃ b k_lo M_d 0 (D ω) (D ω)
              + p1CPosExcess p1 jl.a_pktR θ a₃ b k_lo M_d 1 (D ω) (D ω) := rfl
        rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13]
        ring
      dsimp only [C_pos, α₃] at hcpos ⊢
      linarith
    have hep : D ω ∈ E_ep (L_ch (D ω)) := by
      refine ⟨hgb, hsl, hre, fun hpos => ?_⟩
      have hlt := p1GridIdx_mul_lt pp hpos
      have hrhs : rhs - L_ch (D ω)
          ≤ ∑ i : Fin 14, p1CoordZ p1 jl.a_pktR pp.L_bins θ a₃ b k_lo M_d i (D ω) (D ω) := by
        dsimp only [rhs, p1WinRhs, L_ch]
        linarith
      exact lt_of_lt_of_le hlt hrhs
    exact ⟨htop, hF_ex, hep⟩
  -- Peel `L_ch` via `measure_chosen_peel_bins_le`.
  refine (measure_mono hcov).trans
    ((measure_chosen_peel_bins_le (J := pp.N_ch) (g := g) hmono_E L_ch).trans ?_)
  -- Bound Bin 0.
  have hbin0 : P {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g 0)}
      ≤ ENNReal.ofReal ((if c.1 = 0 then f.lossProbability m.sender j else 1)
          * p1BaseConvBound pp c w_ch (rhs - g 0)) := by
    by_cases hc0 : c.1 = 0
    · rw [ite_eq_left hc0, ENNReal.ofReal_mul (f.lossProbability_nonneg m.sender j)]
      have hsub : {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g 0)}
          ⊆ {ω | D ω ∈ E_ep (g 0) ∧ ∀ _ ∈ ({()} : Finset Unit),
              D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true}} := fun ω ⟨hf, he⟩ =>
        ⟨he, fun _ _ => hf ⟨0, by dsimp only [n_f]; rw [ite_eq_left hc0]; omega⟩⟩
      refine (measure_mono hsub).trans ?_
      have : Countable (ℕ ×ₗ ℕ) :=
        (Equiv.countable_iff (Equiv.ofBijective (ofLex (α := ℕ × ℕ))
          ⟨fun _ _ h => h, fun x => ⟨toLex x, rfl⟩⟩)).2 inferInstance
      have hpeel := measure_chosen_sentIn_vary_le hD
        (knownAt_sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
        (fun t => measurable_sentBefore (m := m) (f := f) (la := la)
          (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) t)
        (fun d => sentBefore_mono d) (fun _ : Unit => xf0)
        (fun a b hne => absurd (Subsingleton.elim a b) hne)
        (A := fun _ => {u : ℝ × Bool | u.2 = true})
        (fun _ => measurable_snd (measurableSet_singleton true))
        (p := fun _ => ENNReal.ofReal (f.lossProbability m.sender j))
        (fun _ => drawLaw_drop_le m.sender j) {()}
        (p1BaseEvent_maskInvariant pp c w_ch b (rhs - g 0))
      refine hpeel.trans ?_
      simp only [Finset.prod_singleton]
      rw [mul_comm]
      exact mul_le_mul' le_rfl (measure_p1_base_conv_le pp su.hbatch su.hj hD c w_ch b _)
    · rw [ite_eq_right hc0, one_mul]
      have hsub0 : {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g 0)} ⊆ {ω | D ω ∈ E_ep (g 0)} :=
        fun _ hω => hω.2
      exact (measure_mono hsub0).trans
        (measure_p1_base_conv_le pp su.hbatch su.hj hD c w_ch b _)
  -- Bound Bins `1..N_ch`.
  have hbins : (∑ r : Fin pp.N_ch, P {ω | D ω ∈ F_extra ∧ D ω ∈ E_ep (g (r.1 + 1))
        ∧ g r.1 ≤ L_ch (D ω)})
      ≤ ENNReal.ofReal (∑ r : Fin pp.N_ch,
          p1ChosenWinBound pp c w_ch (g r.1) * p1BaseConvBound pp c w_ch (rhs - g (r.1 + 1))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ =>
      mul_nonneg (p1ChosenWinBound_nonneg pp c w_ch _) (p1BaseConvBound_nonneg pp c w_ch _))]
    refine Finset.sum_le_sum fun r _ => ?_
    refine (h3tier (E_ep (g (r.1 + 1))) (p1BaseEvent_maskInvariant pp c w_ch b _) (g r.1)).trans ?_
    rw [ENNReal.ofReal_mul (p1ChosenWinBound_nonneg pp c w_ch _)]
    exact mul_le_mul' le_rfl (measure_p1_base_conv_le pp su.hbatch su.hj hD c w_ch b _)
  -- Bound Overflow.
  have hovf : P {ω | D ω ∈ F_extra ∧ D ω ∈ E_top ∧ g pp.N_ch ≤ L_ch (D ω)}
      ≤ ENNReal.ofReal (p1ChosenWinBound pp c w_ch (g pp.N_ch) * p1BaseConvBound pp c w_ch 0) := by
    refine (h3tier E_top (p1BaseEvent_maskInvariant pp c w_ch b 0) (g pp.N_ch)).trans ?_
    rw [ENNReal.ofReal_mul (p1ChosenWinBound_nonneg pp c w_ch _)]
    exact mul_le_mul' le_rfl (measure_p1_base_conv_le pp su.hbatch su.hj hD c w_ch b 0)
  have hf_nn : 0 ≤ (if c.1 = 0 then f.lossProbability m.sender j else 1) := by
    split_ifs; exact f.lossProbability_nonneg m.sender j; exact zero_le_one
  have h0_nn : 0 ≤ (if c.1 = 0 then f.lossProbability m.sender j else 1)
      * p1BaseConvBound pp c w_ch (rhs - g 0) :=
    mul_nonneg hf_nn (p1BaseConvBound_nonneg pp c w_ch _)
  have hs_nn : 0 ≤ ∑ r : Fin pp.N_ch,
      p1ChosenWinBound pp c w_ch (g r.1) * p1BaseConvBound pp c w_ch (rhs - g (r.1 + 1)) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (p1ChosenWinBound_nonneg pp c w_ch _) (p1BaseConvBound_nonneg pp c w_ch _)
  have ho_nn : 0 ≤ p1ChosenWinBound pp c w_ch (g pp.N_ch) * p1BaseConvBound pp c w_ch 0 :=
    mul_nonneg (p1ChosenWinBound_nonneg pp c w_ch _) (p1BaseConvBound_nonneg pp c w_ch 0)
  unfold p1CaseWinProb
  rw [ENNReal.ofReal_add (add_nonneg h0_nn hs_nn) ho_nn, ENNReal.ofReal_add h0_nn hs_nn]
  exact add_le_add (add_le_add hbin0 hbins) hovf

end CasePeel

/-! ### Section 3: Headline unconditional Wi-Fi / hybrid / clustered-Wi-Fi block-delivery theorem -/

section Headline

/-- Helper: `0 < backlogM X t → 0 < backlogM (c • X) t` when `1 ≤ c` and `c • X` is tame. -/
private theorem backlogM_scale_pos {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    {c : ℝ} (hc : 1 ≤ c) (ht_c : GenerativeWorld.Tame (fun u => c * X u))
    {t : Time} (hpos : 0 < backlogM X t) :
    0 < backlogM (fun u => c * X u) t := by
  have hm_c : Monotone (fun u => c * X u) := fun a b hab =>
    mul_le_mul_of_nonneg_left (hmono hab) (by linarith)
  have hrc_c : ∀ u, ContinuousWithinAt (fun v => c * X v) (Set.Ici u) u := fun u =>
    continuousWithinAt_const.mul (hrc u)
  rw [← backlog_eq_backlogM hmono hrc] at hpos
  rw [← backlog_eq_backlogM hm_c hrc_c]
  obtain ⟨s, hs_le, hgt⟩ : ∃ s ≤ t, 0 < X t - X s - (t - s) := by
    by_contra hnot; push Not at hnot
    have hle0 : GenerativeWorld.backlog X t ≤ 0 := csSup_le ⟨0, ⟨t, le_rfl, by ring⟩⟩ (by
      rintro _ ⟨s, hs, rfl⟩; exact hnot s hs)
    linarith
  have hXt_s : 0 ≤ X t - X s := sub_nonneg.2 (hmono hs_le)
  have hle_c : X t - X s - (t - s) ≤ c * X t - c * X s - (t - s) := by nlinarith
  exact lt_of_lt_of_le (lt_of_lt_of_le hgt hle_c)
    (le_csSup (ht_c.bddAbove hm_c t) ⟨s, hs_le, rfl⟩)

/-- **Headline unconditional Wi-Fi / hybrid / clustered-Wi-Fi block-delivery theorem
(`streaming_algo_block_not_held_wifi_uncond_le`):**
for any `Member m`, `WifiArqPlan m f p j L`, `Piece0Spec`, `Piece1Spec`, `Piece1ExpJitLaws`,
`Piece1ProbSpec`, `WifiRunSetup`, `CalmBudget`, and any block `b` past the capture-origin
warmup window, the unconditional probability that `adaptiveCodedSolution` fails to hold block `b`
at speaker `j` by deadline `pl.tCap b (D ω) + L` is bounded by
`bud_cap.originFail + ENNReal.ofReal (piece0Prob ps H_hp0_b) + ENNReal.ofReal (piece1Prob pp m_hpj)`
with **zero unproved hypotheses**. -/
theorem streaming_algo_block_not_held_wifi_uncond_le [Fintype H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {jl : Piece1ExpJitLaws esp p1} (pp : Piece1ProbSpec p1 jl) (su : WifiRunSetup m f p j)
    (hL_nn : 0 ≤ L) (hW_rx_pos : 0 < sp.W_rx) (hW_own_pos : 0 < sp.W_own_lp)
    (hfit_red : ps.D_txF
      + (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * ps.D_ownF
      + ps.D_rxj + cp.D_pkt_b ≤ pl.D_red_b)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {world : Ω → World H R} (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θh Mh : ℝ}
    (hsub_h : MemberSubExp f θh Mh) (hst_h : MemberStable f θh Mh)
    {h_calm : ℕ} (hh : 1 ≤ h_calm) (bud_cap : CalmBudget m none p.devWin h_calm)
    {E_cap B_cap : ℝ} (hE_cap : 0 ≤ E_cap) (hB_cap : bud_cap.backlogBound ≤ B_cap)
    (he_fit : deviceErr m f none p.devWin E_cap B_cap ≤ pl.e_orig)
    (la : ℕ+) {b : ℕ} (hb_calm : 2 * p.devWin + bud_cap.spill ≤ b)
    (hae_run : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω))
    {H_hp0_b : ℝ} (hH_hp0_nn : 0 ≤ H_hp0_b)
    (hH_hp0_cap : pl.τ_can + H_hp0_b < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo)
    (hH_hp0_ks0 : pl.τ_can + H_hp0_b
      < ((ps.ks ⟨0, ps.hK_pos⟩ + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig - t34 m p)
    {m_hpj : ℕ} (hm_hpj : 0 < m_hpj) :
    P {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
          (m.devBlockSize none) j (pl.tCap b (D ω) + L) b}
      ≤ bud_cap.originFail f m.sender E_cap θh Mh
        + ENNReal.ofReal (piece0Prob ps H_hp0_b)
        + ENNReal.ofReal (piece1Prob pp m_hpj) := by
  have _ := hD.prob
  let E_p0 : Set Ω :=
    {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
          (m.devBlockSize none) j (pl.tCap b (D ω) + L) b
        ∧ ((QAlive pl (world ω) la b (D ω) (pl.z0 b (D ω))).card < p.arqBatchCap
          ∨ ¬ GoodPiece0Jit ps (world ω) la b (D ω)
          ∨ H_hp0_b < backlogM ((D ω).hostPaused m.sender)
              ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
          ∨ ¬ (D ω).lost f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω)))}
  let E_calm1 : Set Ω := {ω | ¬ GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig (D ω)}
  let xf0 := handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b)
    measurable_const (fun _ _ => rfl)
  let E_A : Fin 7 → Set Ω := fun c =>
    {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
      ∧ D ω ∈ GoodBase pl p1 b
      ∧ p1CaseSlF f j c b (D ω) (D ω)
      ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (D ω) (D ω))
      ∧ 0 < backlogM ((D ω).hostPaused j) (pl.gridTime b 0 (D ω) - pl.Δ)
            + (valueAfter ((D ω).hostPaused j) (pl.gridTime b 0 (D ω))
              - valueAfter ((D ω).hostPaused j) (pl.gridTime b 0 (D ω) - pl.Δ))}
  let E_B : Fin 7 → ChWin pp.nBlk_ch → Set Ω := fun c w_ch =>
    let m_hi := chWinHi p1.K_eff pp.blkHi_ch w_ch
    let nPreQ := if m_hi = 0 then 0 else qPreSlackCount pl (m_hi + 2)
    let k_lo := chWinFbLo p1.K_eff pp.blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L pp.blkHi_ch w_ch
    let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
    {ω | (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
      ∧ D ω ∈ GoodBase pl p1 b
      ∧ p1CaseSlF f j c b (D ω) (D ω)
      ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (D ω) (D ω))
      ∧ (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
          + chWinDrift p1.K_eff p1.c_ch p1.A_ch pp.blkLo_ch w_ch - p1.detConst
        ≤ (∑ i : Fin 9, epCoordZM p1 i b (D ω) (D ω))
          + (∑ q : Fin 10, jitSubZM p1 q b (D ω) (D ω))
          + p1.chSum la b m_hi nPreQ k_lo M_d a₃ (D ω)}
  -- Almost-sure deterministic coverage of `{¬ blockHeldAt b}` by Piece 0 + Calm1 + 7 × (A ∪ B).
  have hcov : {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
        (m.devBlockSize none) j (pl.tCap b (D ω) + L) b}
      ≤ᵐ[P] E_p0 ∪ (E_calm1 ∪ ⋃ c : Fin 7, (E_A c ∪ ⋃ w_ch : ChWin pp.nBlk_ch, E_B c w_ch)) := by
    have htame_hp1 : ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).hostPaused j) :=
      ae_tame_of_subExp (esp.hhp1_r ▸ esp.hhp1_l ▸ episodeProcess_hostPaused hD j)
        esp.hhp1.subExp ((div_lt_one esp.hhp1.tilt_pos).1 esp.hhp1.ratio_lt_one)
    filter_upwards [hae_run, ae_piece1Tame jl su.hj hD, htame_hp1] with ω hR ht hthp1 hnot_held
    by_cases hp0 : (QAlive pl (world ω) la b (D ω) (pl.z0 b (D ω))).card < p.arqBatchCap
        ∨ ¬ GoodPiece0Jit ps (world ω) la b (D ω)
        ∨ H_hp0_b < backlogM ((D ω).hostPaused m.sender)
            ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
        ∨ ¬ (D ω).lost f m.sender j ((world ω).source.handed b)
              (handoverNumber f p la j b (D ω))
    · exact Or.inl ⟨hnot_held, hp0⟩
    right
    by_cases hcalm : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig (D ω)
    swap
    · exact Or.inl hcalm
    right
    push Not at hp0
    obtain ⟨_, hgood0, hhp0_b, hlost⟩ := hp0
    have hd := hR.regular; have hsh := hR.shaped
    have hgb : D ω ∈ GoodBase pl p1 b := goodBase_of_goodPiece0Jit p1 su hd hsh hgood0
    have hgood_red : GoodRedBSlack cp b (D ω) := goodRedBSlack_of_goodPiece0Jit hgood0 hfit_red
    -- Extract the active Case `c : Fin 7` from `b0_lost_six_cases`.
    have hcases := b0_lost_six_cases ps su (hB ω) hR hgood0 hhp0_b hH_hp0_cap p1.hH_lpF_pos hlost
    have hex_c : ∃ c : Fin 7,
        (c.1 = 0 → D ω ∈ xf0.sentIn Set.univ {u : ℝ × Bool | u.2 = true})
        ∧ p1CaseSlF f j c b (D ω) (D ω)
        ∧ (∀ i : Fin 14, p1CaseRestr p1 c i b (D ω) (D ω)) := by
      rcases hcases with h0 | h1 | h2 | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩ | h5 | ⟨h6a, h6b⟩
      · exact ⟨0, fun _ => h0, trivial, fun i => by
          rcases i with ⟨i, hi⟩; interval_cases i <;> trivial⟩
      · refine ⟨1, fun h => absurd h (by decide), trivial, fun i => ?_⟩
        rcases i with ⟨i, hi⟩; interval_cases i
        all_goals trivial
      · refine ⟨2, fun h => absurd h (by decide), trivial, fun i => ?_⟩
        rcases i with ⟨i, hi⟩; interval_cases i
        all_goals trivial
      · refine ⟨3, fun h => absurd h (by decide), h3b, fun i => ?_⟩
        rcases i with ⟨i, hi⟩; interval_cases i
        all_goals trivial
      · refine ⟨4, fun h => absurd h (by decide), h4b, fun i => ?_⟩
        rcases i with ⟨i, hi⟩; interval_cases i
        all_goals try trivial
        -- `0 < backlogM d.channelStorm (t_b0 + c0)` implies
        -- `0 < backlogM (p1.epPath 4 d) (t_b0 + c0Shift)`
        by_cases hα : 0 < p1.α_cs
        · have heq : p1.epPath 4 (D ω) = fun t => (1 / p1.α_cs) * (D ω).channelStorm t := by
            unfold Piece1Spec.epPath; exact ite_eq_left hα
          change 0 < backlogM (p1.epPath 4 (D ω)) (readyAtM f b (D ω) + p1.c0Shift)
          rw [heq]
          exact backlogM_scale_pos hsh.channelStorm_monotone hsh.channelStorm_right
            ((one_le_div hα).2 p1.α_cs_le_one) (ht.tame_cs_s hα) h4a
        · exfalso
          have h0 : p1.α_cs = 0 := le_antisymm (not_lt.1 hα) p1.hα_cs_nn
          have hflat : (D ω).channelStorm = fun _ => 0 := funext (ht.flat_cs h0)
          rw [hflat, backlogM_eq_iSup (fun _ => continuousWithinAt_const)] at h4a
          have hle0 : (⨆ q : {q : ℚ // 0 ≤ q}, (0 : ℝ) - 0 - (q.1 : ℝ)) ≤ 0 :=
            ciSup_le fun q => by simp; exact_mod_cast q.2
          linarith
      · refine ⟨5, fun h => absurd h (by decide), trivial, fun i => ?_⟩
        rcases i with ⟨i, hi⟩; interval_cases i
        all_goals trivial
      · refine ⟨6, fun h => absurd h (by decide), trivial, fun i => ?_⟩
        rcases i with ⟨i, hi⟩; interval_cases i
        all_goals try trivial
        change 0 < valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω) + p1.H_lpF_cap)
          - valueAfter ((D ω).outage m.sender j) (readyAtM f b (D ω))
        rwa [valueAfter_eq (hsh.outage_right m.sender j _),
          valueAfter_eq (hsh.outage_right m.sender j _)]
    obtain ⟨c, hxf_c, hsl_c, hre_c⟩ := hex_c
    refine Set.mem_iUnion.2 ⟨c, ?_⟩
    -- Branch A vs Branch B on `hp1` in `[u_0 - pl.Δ, u_0]`.
    by_cases hhp1 : ∀ t, pl.gridTime b 0 (D ω) - pl.Δ ≤ t → t ≤ pl.gridTime b 0 (D ω) →
        backlogM ((D ω).hostPaused j) t = 0
    · right
      -- Establish `w.source.brings b ≠ []` from `hgood0.2.1`, `hhp0_b`, `hH_hp0_cap`.
      have hkept_b : (world ω).source.brings b ≠ [] := by
        have hhand_b_ub : (world ω).source.handed b
            ≤ (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can + H_hp0_b := by
          rw [handed_eq_handedAtM (hB ω) su.hex hd hsh b]
          have hm := add_backlogM_mono (hsh.hostPaused_monotone m.sender)
            (hsh.hostPaused_right m.sender) hgood0.2.1
          rw [Draw.captureAtM_eq hd] at hm hhp0_b
          change readyAtM f b (D ω) + backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω)) ≤ _
          linarith
        have hk : (world ω).source.kept b = true := by
          rw [(hB ω).toDevices.capture_kept b, (hB ω).toDevices.capture_first,
            devices_capture_eq_captureAt (hB ω).toDevices hd]
          have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
          have h1 : (b + 1) * m.devBlockSize none - 1
              < (b + m.captureBuffer) * m.devBlockSize none := by
            have : (b + 1) * m.devBlockSize none ≤ (b + m.captureBuffer) * m.devBlockSize none :=
              Nat.mul_le_mul_right _ (by omega)
            have hpos : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
            omega
          have hdev_diff := (hd.deviceTime_sub_bounds none ((D ω).timeOf f m.sender f.captureStart)
            (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
          have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
              ≤ (((b + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
                - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
            rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
            refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
            have hmul : (m.captureBuffer - 1) * m.devBlockSize none
                = (b + m.captureBuffer) * m.devBlockSize none - (b + 1) * m.devBlockSize none := by
              rw [← Nat.sub_mul]; congr 1; omega
            omega
          have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
          have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
              = Real.exp (-m.clockTolerance)
                * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
            unfold WifiArqPlan.blkLo; ring
          unfold Draw.captureAt at *; linarith
        have hmem : (world ω).source.first b ∈ (world ω).source.block b := by
          unfold CaptureDevice.block; rw [List.mem_range'_1]
          have := (world ω).source.first_strictMono (Nat.lt_add_one b); omega
        simp [CaptureDevice.brings, hk]; exact List.ne_nil_of_mem hmem
      obtain ⟨w_ch, hw⟩ := piece1_det_split p1 su (hB ω) hR ht hnot_held hkept_b hgood0 hcalm
        hgood_red hhp1 pp.hblk_ch_hi pp.hblk_ch_cov
      refine Set.mem_iUnion.2 ⟨w_ch, hxf_c, hgb, hsl_c, hre_c, ?_⟩
      have hep_eq : (∑ i : Fin 9, epCoordZM p1 i b (D ω) (D ω))
          = ∑ i : Fin 9, p1.epCoordZ i b (D ω) :=
        Finset.sum_congr rfl fun i _ => epCoordZM_eq_epCoordZ p1 i b hd hsh
      have hjit_eq : (∑ q : Fin 10, jitSubZM p1 q b (D ω) (D ω))
          = ∑ q : Fin 10, p1.jitSubZ q b (D ω) :=
        Finset.sum_congr rfl fun q _ => jitSubZM_eq_jitSubZ p1 q b hsh
      rw [hep_eq, hjit_eq]; exact hw
    · left
      push Not at hhp1
      obtain ⟨t, ht1, ht2, hne0⟩ := hhp1
      have hpos_t : 0 < backlogM ((D ω).hostPaused j) t :=
        lt_of_le_of_ne (backlogM_nonneg (hsh.hostPaused_right j) t) (Ne.symm hne0)
      have hle_inc := backlogM_le_add_inc_of_tame (hsh.hostPaused_monotone j)
        (hsh.hostPaused_right j) hthp1 ht1 ht2
      refine ⟨hxf_c, hgb, hsl_c, hre_c, ?_⟩
      rw [valueAfter_eq (hsh.hostPaused_right j _), valueAfter_eq (hsh.hostPaused_right j _)]
      exact lt_of_lt_of_le hpos_t hle_inc
  -- Combine all probability bounds via union bound!
  have hP0 := streaming_algo_wifi_piece0_ext_uncond_le ps su hL_nn hD hB hκ hsub_h hst_h hh bud_cap
    hE_cap hB_cap he_fit la hb_calm hae_run hH_hp0_nn hH_hp0_cap hH_hp0_ks0
  have hPc1 := measure_not_goodPiece1Calm_le sp ps su.htick su.hj hL_nn hW_rx_pos hW_own_pos hD la b
    p1.K_qloss p1.M_trig hm_hpj
  have hP1 : P (E_calm1 ∪ ⋃ c : Fin 7, (E_A c ∪ ⋃ w_ch : ChWin pp.nBlk_ch, E_B c w_ch))
      ≤ ENNReal.ofReal (piece1Prob pp m_hpj) := by
    refine (measure_union_le _ _).trans ?_
    have hU : P (⋃ c : Fin 7, (E_A c ∪ ⋃ w_ch : ChWin pp.nBlk_ch, E_B c w_ch))
        ≤ ENNReal.ofReal (∑ c : Fin 7, (p1BranchAProb pp c
            + ∑ w_ch : ChWin pp.nBlk_ch, p1CaseWinProb pp c w_ch)) := by
      refine (measure_iUnion_fintype_le P _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun c _ =>
        add_nonneg (p1BranchAProb_nonneg pp c)
          (Finset.sum_nonneg fun w_ch _ => p1CaseWinProb_nonneg pp c w_ch))]
      refine Finset.sum_le_sum fun c _ => ?_
      refine (measure_union_le _ _).trans ?_
      rw [ENNReal.ofReal_add (p1BranchAProb_nonneg pp c)
        (Finset.sum_nonneg fun w_ch _ => p1CaseWinProb_nonneg pp c w_ch)]
      refine add_le_add (measure_piece1_branchA_le pp su hD la c b) ?_
      refine (measure_iUnion_fintype_le P _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun w_ch _ => p1CaseWinProb_nonneg pp c w_ch)]
      exact Finset.sum_le_sum fun w_ch _ => measure_piece1_case_win_le pp su hD la c w_ch b
    unfold piece1Prob
    rw [ENNReal.ofReal_add (goodPiece1CalmExtraProb_nonneg sp ps su.htick _ _ _)
      (Finset.sum_nonneg fun c _ => add_nonneg (p1BranchAProb_nonneg pp c)
        (Finset.sum_nonneg fun w_ch _ => p1CaseWinProb_nonneg pp c w_ch))]
    exact add_le_add hPc1 hU
  exact (measure_mono_ae hcov).trans ((measure_union_le _ _).trans (add_le_add hP0 hP1))

end Headline

end Unisono.Solutions.Adaptive
