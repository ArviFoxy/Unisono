/-
Copyright (c) 2025 Unisono Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevProb

/-!
# Full-Prior Device-Window Bad-Block & Exit Bounds (`UnifiedRemoteClosedLoopDevWin`)

Proves the unconditional full-prior bounds on both:
1. the bad-block count `∑_{b < N_b} 1[¬ DevWindowGood b]`, and
2. the exit count `∑_{b < N_b} 1[0 < b ∧ ¬ DevWindowGood (b - 1) ∧ DevWindowGood b]`

for the exact sliding-window device-estimator hypotheses (`hAcc` and `hRef` in
`unifiedOutRead_err_of_window` / `unifiedCapRead_err_of_window`), parameterized symbolically by
`DevWinAnalysisParams` with zero hardcoded magic constants and zero 2nd-moment `switchedCox`
computations:
- `RegGood` (all host regimes across the sliding window have `(1/2)*xiOs + (2/5)*devRegimeParam 0
  ≤ z_cb * √(41/100)`) is kept INSIDE `DevWindowGood`, so every bad regime causes at most one exit
  (`Exits(RegGood) ≤ #{m ∈ [m₀, m_{N_b}] | bad m}`).
- `AccOk` and `RefOk` are kept UNSPLIT, so consecutive exits have strictly disjoint failed windows
  and embedded grid sub-windows `U_q = [q * L_step, q * L_step + L_win)`.
- Inside each failed sub-window, callback jitter is bounded by `devCbSubWinFailProb` (telescoping
  deep spill-in + i.i.d. `unitExp` cover-sum Chernoff), while host-pause busy blocks are bounded by
  the 1st-moment global sums `unified_hostPaused_pos_blocks_lintegral_le` (`AccOk`) and
  `unified_hostPaused_busy_blocks_lintegral_le` (`RefOk`), with measurable `o(N_b)` initial-backlog
  terms killed by `tendsto_div_K_lintegral_min_zero` in the long-run limit.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
  Unisono.Spec.GenerativeWorld

namespace Unisono.Solutions.Adaptive.Unified

variable {H : Type} {R : ℕ}

/-! ## Section 1: Symbolic Analysis Parameters, `DevWindowGood`, and Rate Formulas -/

section DevWinDefs

/-- Free symbolic analysis parameters for device-window bad-block and exit bounds.
None of these enter the algorithm; they parameterize the proof decomposition symbolically. -/
structure DevWinAnalysisParams where
  /-- Gaussian quantile threshold on `(1/2)*xiOs + (2/5)*devRegimeParam 0`. -/
  z_cb : ℝ
  /-- Pre-pause callback-jitter budget for `hRef` (`Δ_base = δ_ref + P_ref`). -/
  δ_ref : ℝ
  /-- Host-pause backlog budget for `hRef` (`Δ_base = δ_ref + P_ref`). -/
  P_ref : ℝ
  /-- Sub-window grid step (`0 < L_step < win`, with `L_win = win - L_step`). -/
  L_step : ℕ
  /-- Deep spill-in lookback blocks before each sub-window. -/
  s_skip : ℕ
  /-- Chernoff tilt for `AccOk` callback-jitter cover sum. -/
  t_acc : ℝ
  /-- Chernoff tilt for `RefOk` callback-jitter cover sum. -/
  t_ref : ℝ
  /-- Host-pause busy-block fraction threshold for `AccOk` (`0 < ρ_acc < 1`). -/
  ρ_acc : ℝ
  /-- Host-pause busy-block fraction threshold for `RefOk` (`0 < ρ_ref < 1`). -/
  ρ_ref : ℝ

/-- Upper cap on callback-jitter scale `devCbJitter / max 0 E` whenever
`(1/2)*xiOs + (2/5)*devRegimeParam 0 ≤ z_cb * √(41/100)`. -/
def devScaleCap (z_cb : ℝ) : ℝ :=
  (1 / 10000 : ℝ) * Real.exp (1 + z_cb * Real.sqrt (41 / 100))

theorem devScaleCap_pos (z_cb : ℝ) : 0 < devScaleCap z_cb := by
  unfold devScaleCap; positivity

/-- Total reference-block delay tolerance `Δ_base = δ_ref + P_ref`. -/
def DevWinAnalysisParams.deltaBase (ap : DevWinAnalysisParams) : ℝ :=
  ap.δ_ref + ap.P_ref

/-- Validity conditions relating `ap : DevWinAnalysisParams` to device window `win` and block
duration `D`. -/
structure DevWinAnalysisValid (ap : DevWinAnalysisParams) (win : ℕ) (D : ℝ) : Prop where
  win_pos : 0 < win
  D_pos : 0 < D
  δ_ref_pos : 0 < ap.δ_ref
  P_ref_pos : 0 < ap.P_ref
  L_step_pos : 0 < ap.L_step
  L_step_lt_win : ap.L_step < win
  t_acc_pos : 0 < ap.t_acc
  t_acc_lt : ap.t_acc * devScaleCap ap.z_cb < D * Real.exp (-maxClockLogRate)
  t_ref_pos : 0 < ap.t_ref
  t_ref_lt : ap.t_ref * devScaleCap ap.z_cb < D * Real.exp (-maxClockLogRate)
  ρ_acc_pos : 0 < ap.ρ_acc
  ρ_acc_lt_one : ap.ρ_acc < 1
  ρ_ref_pos : 0 < ap.ρ_ref
  ρ_ref_lt_one : ap.ρ_ref < 1

/-- Callback-jitter sub-window failure probability (deep telescoping spill-in + i.i.d. `unitExp`
cover-sum Chernoff) for sub-window length `L`, delay threshold `δ`, lookback `s_skip`, tilt `t`,
and covered-block threshold `θ`. -/
def devCbSubWinFailProb (c_cap D δ : ℝ) (s_skip L : ℕ) (t θ : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  fpDevCbJitterPow4Mean / (3 * D_eff * (δ + (s_skip : ℝ) * D_eff) ^ 3)
    + Real.exp (((L + s_skip : ℕ) : ℝ) * Real.log (devCoverMgf c_cap δ D_eff t) - t * θ)

theorem devCbSubWinFailProb_nonneg {c_cap D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (s_skip L : ℕ) (t θ : ℝ) : 0 ≤ devCbSubWinFailProb c_cap D δ s_skip L t θ := by
  unfold devCbSubWinFailProb
  have h4 := fpDevCbJitterPow4Mean_nonneg
  have hDeff : 0 < D * Real.exp (-maxClockLogRate) := mul_pos hD (Real.exp_pos _)
  exact add_nonneg (div_nonneg h4 (by positivity)) (Real.exp_pos _).le

/-- Regime-scale goodness across all host regimes touched by `[b + 1 - 2 * win - s_skip, b]`. -/
def DevRegGood (dep : Deployment H R) (x : Option (Fin R))
    (tBase : UnifiedSpace H R → ℕ → Time) (win s_skip : ℕ) (z_cb : ℝ)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let h := PathSample.devHost dep x
  ∀ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tBase p (b + 1 - 2 * win - s_skip)))
      (PathSample.hostRegime (extractHyper p.1) h (tBase p b)),
    (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
      ≤ z_cb * Real.sqrt (41 / 100)

/-- Acceptance-block condition `hAcc` on `[b + 1 - win, b]`. -/
def DevAccOk (tBase tcb : UnifiedSpace H R → ℕ → Time) (win : ℕ) (D : ℝ)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  ∃ j₀, b + 1 - win ≤ j₀ ∧ j₀ ≤ b
    ∧ tcb p j₀ - tBase p j₀ ≤ (D / 2) * Real.exp (-maxClockLogRate)

/-- Single-anchor reference-block condition on `[j - win, j]`. -/
def DevRefWin (tBase tcb : UnifiedSpace H R → ℕ → Time) (win : ℕ) (Δ_base : ℝ)
    (p : UnifiedSpace H R) (j : ℕ) : Prop :=
  ∃ i, j - win ≤ i ∧ i ≤ j ∧ tcb p i - tBase p i ≤ Δ_base

/-- Window-wide reference-block condition `hRef` on `[b + 1 - win, b]`. -/
def DevRefOk (tBase tcb : UnifiedSpace H R → ℕ → Time) (win : ℕ) (Δ_base : ℝ)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  ∀ j, b + 1 - win ≤ j → j ≤ b → DevRefWin tBase tcb win Δ_base p j

/-- Complete good-window event combining warmup, `DevRegGood`, `DevAccOk`, and `DevRefOk`. -/
def DevWindowGood (dep : Deployment H R) (x : Option (Fin R))
    (tBase tcb : UnifiedSpace H R → ℕ → Time) (win : ℕ) (D : ℝ)
    (ap : DevWinAnalysisParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  2 * win + ap.s_skip ≤ b + 1
    ∧ DevRegGood dep x tBase win ap.s_skip ap.z_cb p b
    ∧ DevAccOk tBase tcb win D p b
    ∧ DevRefOk tBase tcb win ap.deltaBase p b

/-- Explicit symbolic per-block bad-window rate `devWinBadRate ap win D` (all knobs visible). -/
def devWinBadRate (ap : DevWinAnalysisParams) (win : ℕ) (D : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let δ_acc := (D / 2) * Real.exp (-maxClockLogRate)
  let s_ref := min ap.P_ref D_eff
  let L_win := win - ap.L_step
  let L_reg := Real.exp maxClockLogRate * (((2 * win + ap.s_skip - 1 : ℕ) : ℝ) * D)
  let c_cap := devScaleCap ap.z_cb
  let q_cnt := ((win / ap.L_step + 2 : ℕ) : ℝ)
  fpGaussTail ap.z_cb * (1 + fpHostSwRateMean * L_reg)
    + devCbSubWinFailProb c_cap D δ_acc ap.s_skip win ap.t_acc ((1 - ap.ρ_acc) * (win : ℝ))
    + (1 / ap.ρ_acc) * (fpHostPausedRate * (Real.exp maxClockLogRate * D)
        + fpHostPausedLoad * (Real.exp maxClockLogRate * D) / D_eff)
    + q_cnt * devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
        ((1 - ap.ρ_ref) * (L_win : ℝ))
    + ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
        * (fpHostPausedLoad * (Real.exp maxClockLogRate * D) / s_ref)

/-- Explicit symbolic `O(1)` additive constant in `E[#{b < N_b | ¬ DevWindowGood b}]`. -/
def devWinBadConst (ap : DevWinAnalysisParams) (win : ℕ) (D : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let δ_acc := (D / 2) * Real.exp (-maxClockLogRate)
  let s_ref := min ap.P_ref D_eff
  let L_win := win - ap.L_step
  let Δ_top := max δ_acc (ap.δ_ref + s_ref)
  ((2 * win + ap.s_skip : ℕ) : ℝ)
    + (1 / ap.ρ_acc)
    + ((1 / ap.ρ_acc) / D_eff + ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ))) / s_ref)
        * (fpHostPausedLoad * Δ_top)

/-- Explicit symbolic per-block exit rate `devWinExitRate ap win D` (all parameters visible). -/
def devWinExitRate (ap : DevWinAnalysisParams) (win : ℕ) (D : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let s_ref := min ap.P_ref D_eff
  let L_win := win - ap.L_step
  let c_cap := devScaleCap ap.z_cb
  fpGaussTail ap.z_cb * (fpHostSwRateMean * (Real.exp maxClockLogRate * D))
    + (1 / (ap.L_step : ℝ))
        * devCbSubWinFailProb c_cap D ((D / 2) * Real.exp (-maxClockLogRate))
            ap.s_skip L_win ap.t_acc ((1 - ap.ρ_acc) * (L_win : ℝ))
    + (1 / (ap.ρ_acc * (L_win : ℝ)))
        * (fpHostPausedRate * (Real.exp maxClockLogRate * D)
            + fpHostPausedLoad * (Real.exp maxClockLogRate * D) / D_eff)
    + (1 / (ap.L_step : ℝ))
        * devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
            ((1 - ap.ρ_ref) * (L_win : ℝ))
    + (1 / (ap.ρ_ref * (L_win : ℝ)))
        * (fpHostPausedLoad * (Real.exp maxClockLogRate * D) / s_ref)

/-- Explicit symbolic `O(1)` additive constant in `E[#{b < N_b | exit b}]`. -/
def devWinExitConst (ap : DevWinAnalysisParams) (win : ℕ) (D : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let δ_acc := (D / 2) * Real.exp (-maxClockLogRate)
  let s_ref := min ap.P_ref D_eff
  let L_win := win - ap.L_step
  let Δ_top := max δ_acc (ap.δ_ref + s_ref)
  let c_cap := devScaleCap ap.z_cb
  1 + fpGaussTail ap.z_cb
    + devCbSubWinFailProb c_cap D δ_acc ap.s_skip L_win ap.t_acc ((1 - ap.ρ_acc) * (L_win : ℝ))
    + devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref ((1 - ap.ρ_ref) * (L_win : ℝ))
    + 1 / (ap.ρ_acc * (L_win : ℝ))
    + ((1 / (ap.ρ_acc * (L_win : ℝ))) / D_eff + (1 / (ap.ρ_ref * (L_win : ℝ))) / s_ref)
        * (fpHostPausedLoad * Δ_top)

end DevWinDefs

/-! ## Section 2: Cover-Sum, Sub-Window Tail, Fubini, and Disjoint Exit Lemmas -/

section CoverSumAndSubWin

private theorem dw_hostPaused_mono (p : UnifiedSpace H R) (h : H) :
    Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_monotone _ _ _ _ _ _ _ _

private theorem dw_hostPaused_tame (p : UnifiedSpace H R) (h : H) :
    GenerativeWorld.Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_tame _ _ _ _ _ _ _ _

private theorem dw_hostRegime_mono (p : UnifiedSpace H R) (h : H) {t₁ t₂ : Time} (hle : t₁ ≤ t₂) :
    PathSample.hostRegime (extractHyper p.1) h t₁
      ≤ PathSample.hostRegime (extractHyper p.1) h t₂ := by
  unfold PathSample.hostRegime regimeIdx extractHyper extractHyperCoord; dsimp only
  exact Int.floor_mono (pausedPath_monotone _
    (mul_le_mul_of_nonneg_left hle (PathSample.logNorm_pos _ _ _).le))

/-- **Deterministic cover-sum bound (`fifoMax_bad_card_le_cover_sum`):**
if no callback before `a - s_skip` spills past `tBase a + δ`, and every callback in
`[a - s_skip, a + L)` has jitter bounded by `c_cap * max 0 (e b')`, then the number of blocks
`j ∈ [a, a + L)` with `fifoMax (tBase + J) j > tBase j + δ` is bounded by the cover sum
`∑_{b' ∈ [a - s_skip, a + L)} devCoverFun c_cap δ D_eff (e b')`. -/
theorem fifoMax_bad_card_le_cover_sum {tBase J e : ℕ → ℝ} {c_cap δ D_eff : ℝ}
    (hD_eff : 0 < D_eff)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k → (((k : ℝ) - (i : ℝ)) * D_eff) ≤ tBase k - tBase i)
    {a L s_skip : ℕ}
    (hJ_le : ∀ b' ∈ Finset.Ico (a - s_skip) (a + L), J b' ≤ c_cap * max 0 (e b'))
    (hno_spill : ∀ b' < a - s_skip, tBase b' + J b' ≤ tBase a + δ) :
    (((Finset.Ico a (a + L)).filter fun j =>
        tBase j + δ < StreamingWorld.fifoMax (fun b' => tBase b' + J b') j).card : ℝ)
      ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a + L), devCoverFun c_cap δ D_eff (e b') := by
  classical
  let S : ℕ → Finset ℕ := fun b' =>
    (Finset.Ico a (a + L)).filter fun j => b' ≤ j ∧ tBase j + δ < tBase b' + J b'
  have hsub : ((Finset.Ico a (a + L)).filter fun j =>
        tBase j + δ < StreamingWorld.fifoMax (fun b' => tBase b' + J b') j)
      ⊆ (Finset.Ico (a - s_skip) (a + L)).biUnion S := by
    intro j hj
    obtain ⟨hj_ico, hgt⟩ := Finset.mem_filter.mp hj
    obtain ⟨ha_le, hj_lt⟩ := Finset.mem_Ico.mp hj_ico
    have hex : ∃ b' ≤ j, tBase j + δ < tBase b' + J b' := by
      by_contra hall; push Not at hall
      have hle : StreamingWorld.fifoMax (fun b' => tBase b' + J b') j ≤ tBase j + δ :=
        Finset.sup'_le _ _ fun b' hb' => hall b' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'))
      exact not_lt_of_ge hle hgt
    obtain ⟨b', hb'_le, hb'_gt⟩ := hex
    have hb'_ge : a - s_skip ≤ b' := by
      by_contra hlt; push Not at hlt
      have hsp := hno_spill b' hlt
      have hmono : tBase a ≤ tBase j := by
        have hst := htBase_step ha_le
        have hnn : 0 ≤ ((j : ℝ) - (a : ℝ)) * D_eff :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha_le)) hD_eff.le
        linarith
      linarith
    rw [Finset.mem_biUnion]
    exact ⟨b', Finset.mem_Ico.mpr ⟨hb'_ge, lt_of_le_of_lt hb'_le hj_lt⟩,
      Finset.mem_filter.mpr ⟨hj_ico, hb'_le, hb'_gt⟩⟩
  have hcard_b : ∀ b' ∈ Finset.Ico (a - s_skip) (a + L),
      ((S b').card : ℝ) ≤ devCoverFun c_cap δ D_eff (e b') := fun b' hb' => by
    by_cases hemp : (S b').Nonempty
    · obtain ⟨j₀, hj₀⟩ := hemp
      obtain ⟨_, hb'j₀, hgt₀⟩ := Finset.mem_filter.mp hj₀
      have hJb' := hJ_le b' hb'
      have hmono₀ : tBase b' ≤ tBase j₀ := by
        have hst := htBase_step hb'j₀
        have hnn : 0 ≤ ((j₀ : ℝ) - (b' : ℝ)) * D_eff :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb'j₀)) hD_eff.le
        linarith
      have hδ_lt : δ < c_cap * max 0 (e b') := by linarith
      set M := Nat.floor ((c_cap * max 0 (e b') - δ) / D_eff)
      have hsub_icc : S b' ⊆ Finset.Icc b' (b' + M) := by
        intro j hj
        obtain ⟨_, hb'j, hgt⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_Icc]; refine ⟨hb'j, ?_⟩
        have hst := htBase_step hb'j
        have hdiv_lt : (j : ℝ) - (b' : ℝ) < (c_cap * max 0 (e b') - δ) / D_eff :=
          (lt_div_iff₀ hD_eff).mpr (by linarith)
        have hfl := Nat.lt_floor_add_one ((c_cap * max 0 (e b') - δ) / D_eff)
        have hlt_r : (j : ℝ) < ((b' + M + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt_n : j < b' + M + 1 := by exact_mod_cast hlt_r
        omega
      have hcard_le : (S b').card ≤ M + 1 := by
        calc (S b').card ≤ (Finset.Icc b' (b' + M)).card := Finset.card_le_card hsub_icc
          _ = M + 1 := by rw [Nat.card_Icc]; omega
      have hfl_le : (M : ℝ) ≤ (c_cap * max 0 (e b') - δ) / D_eff :=
        Nat.floor_le (div_nonneg (by linarith) hD_eff.le)
      unfold devCoverFun; rw [ite_eq_left hδ_lt]
      have hcr : ((S b').card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
      exact devCoverFun_nonneg hD_eff (e b')
  have hcard_nat : ((Finset.Ico a (a + L)).filter fun j =>
        tBase j + δ < StreamingWorld.fifoMax (fun b' => tBase b' + J b') j).card
      ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a + L), (S b').card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (((Finset.Ico a (a + L)).filter _).card : ℝ)
      ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a + L), ((S b').card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a + L), devCoverFun c_cap δ D_eff (e b') :=
        Finset.sum_le_sum hcard_b

/-- **Sub-window callback-jitter probability bound (`unified_devCb_subWin_fail_prob_le`):**
combines `fifoMax_bad_card_le_cover_sum` with `unified_fifoMax_spill_prob_le` and
`unified_devCb_cover_sum_prob_le`. -/
theorem unified_devCb_subWin_fail_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ z_cb t θ : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t)
    (htc : t * devScaleCap z_cb < D * Real.exp (-maxClockLogRate))
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    {a L s_skip : ℕ} (hs_le : s_skip ≤ a) (_hL : 0 < L) :
    let h := PathSample.devHost dep x
    let c_cap := devScaleCap z_cb
    unifiedMeasure {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ z_cb * Real.sqrt (41 / 100))
        ∧ θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
            tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
              + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                  dep x b' (tBase p b')) j).card : ℝ)}
      ≤ ENNReal.ofReal (devCbSubWinFailProb c_cap D δ s_skip L t θ) := by
  intro h c_cap
  set D_eff := D * Real.exp (-maxClockLogRate)
  have hDeff : 0 < D_eff := mul_pos hD (Real.exp_pos _)
  have hcov : {p : UnifiedSpace H R |
        (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ z_cb * Real.sqrt (41 / 100))
        ∧ θ ≤ (((Finset.Ico a (a + L)).filter fun j =>
            tBase p j + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
              + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                  dep x b' (tBase p b')) j).card : ℝ)}
      ⊆ {p : UnifiedSpace H R | ∃ b' < a - s_skip,
          tBase p (a - s_skip) + (δ + (s_skip : ℝ) * D_eff)
            < tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                dep x b' (tBase p b')}
        ∪ {p : UnifiedSpace H R |
          θ ≤ ∑ b' ∈ Finset.Ico (a - s_skip) (a - s_skip + (L + s_skip)),
            devCoverFun c_cap δ D_eff (p.2 (.devCbExp x b'))} := by
    intro p ⟨hreg_ok, hθ⟩
    by_cases hsp : ∃ b' < a - s_skip,
        tBase p (a - s_skip) + (δ + (s_skip : ℝ) * D_eff)
          < tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep x b' (tBase p b')
    · exact Or.inl hsp
    · right
      push Not at hsp
      have hno_sp : ∀ b' < a - s_skip,
          tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep x b' (tBase p b') ≤ tBase p a + δ := fun b' hb' => by
        have hst := htBase_step p (Nat.sub_le a s_skip)
        have hsub_r : (a : ℝ) - ((a - s_skip : ℕ) : ℝ) = (s_skip : ℝ) := by
          rw [Nat.cast_sub hs_le]; ring
        rw [hsub_r] at hst
        have h1 := hsp b' hb'
        dsimp only [D_eff] at h1; linarith
      have hJ_le : ∀ b' ∈ Finset.Ico (a - s_skip) (a + L),
          PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')
            ≤ c_cap * max 0 (p.2 (.devCbExp x b')) := fun b' hb' => by
        obtain ⟨hb'_lo, hb'_hi⟩ := Finset.mem_Ico.mp hb'
        have hm_in : PathSample.hostRegime (extractHyper p.1) h (tBase p b')
            ∈ Finset.Icc
                (PathSample.hostRegime (extractHyper p.1) h (tBase p (a - s_skip)))
                (PathSample.hostRegime (extractHyper p.1) h (tBase p (a + L - 1))) := by
          rw [Finset.mem_Icc]
          have hlo : tBase p (a - s_skip) ≤ tBase p b' := by
            have hst := htBase_step p hb'_lo
            have hnn : 0 ≤ Real.exp (-maxClockLogRate)
                * (((b' : ℝ) - ((a - s_skip : ℕ) : ℝ)) * D) :=
              mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb'_lo))
                hD.le)
            linarith
          have hhi : tBase p b' ≤ tBase p (a + L - 1) := by
            have hle_n : b' ≤ a + L - 1 := by omega
            have hst := htBase_step p hle_n
            have hnn : 0 ≤ Real.exp (-maxClockLogRate)
                * ((((a + L - 1 : ℕ) : ℝ) - (b' : ℝ)) * D) :=
              mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_n))
                hD.le)
            linarith
          exact ⟨dw_hostRegime_mono p h hlo, dw_hostRegime_mono p h hhi⟩
        have hrg := hreg_ok _ hm_in
        have hst := sigmoid_mul_tanh_le_one
          (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1
            (PathSample.hostRegime (extractHyper p.1) h (tBase p b'))))
          (PathSample.devGP (extractHyper p.1) x 0 (tBase p b'))
        refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
        change Real.exp (Real.log (1 / 10000) + (1 / 2) * p.1 (.xiHostOs h)
            + (2 / 5) * p.1 (.devRegimeParam x 0
                (PathSample.hostRegime (extractHyper p.1) h (tBase p b'))))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1
              (PathSample.hostRegime (extractHyper p.1) h (tBase p b'))))
            * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 (tBase p b'))) ≤ c_cap
        rw [← Real.exp_add]
        have hcap_eq : c_cap = Real.exp (Real.log (1 / 10000)
            + (1 + z_cb * Real.sqrt (41 / 100))) := by
          dsimp only [c_cap, devScaleCap]
          rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
        rw [hcap_eq]; exact Real.exp_le_exp.mpr (by linarith)
      have hcs := fifoMax_bad_card_le_cover_sum (D_eff := D_eff) hDeff
        (fun {i k} hik => by
          have hst := htBase_step p hik; dsimp only [D_eff]; linarith)
        hJ_le hno_sp
      have heq_end : a - s_skip + (L + s_skip) = a + L := by omega
      rw [heq_end]; exact hθ.trans hcs
  have hsp_bd := unified_fifoMax_spill_prob_le dep x hD
    (by positivity : 0 < δ + (s_skip : ℝ) * D_eff) htBase_m htBase_step htBase_noG htBase_noExp
    (a - s_skip)
  have hch_bd := unified_devCb_cover_sum_prob_le (H := H) (R := R) x (a - s_skip) (L + s_skip)
    (devScaleCap_pos z_cb) hδ.le hDeff ht htc (θ := θ)
  have h4 := fpDevCbJitterPow4Mean_nonneg
  calc unifiedMeasure _
      ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * D_eff * (δ + (s_skip : ℝ) * D_eff) ^ 3))
        + ENNReal.ofReal (Real.exp (((L + s_skip : ℕ) : ℝ)
            * Real.log (devCoverMgf c_cap δ D_eff t) - t * θ)) := add_le_add hsp_bd hch_bd
    _ = ENNReal.ofReal (devCbSubWinFailProb c_cap D δ s_skip L t θ) := by
        rw [← ENNReal.ofReal_add (div_nonneg h4 (by positivity)) (Real.exp_pos _).le]
        rfl

/-- **Fubini double-counting bound for sliding-window heavy blocks (`card_sliding_heavy_le`):**
if a block `b < N_b` is marked whenever at least `θ > 0` indices `j ∈ [b + 1 - W, b]` satisfy
`P j`, then `θ * #{b < N_b | heavy b} ≤ W * #{j < N_b | P j}`. -/
private theorem card_sliding_heavy_le (P : ℕ → Prop) [DecidablePred P] (W N_b : ℕ) {θ : ℝ}
    (_hθ : 0 < θ) :
    θ * (((Finset.range N_b).filter fun b =>
        θ ≤ (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ)).card : ℝ)
      ≤ (W : ℝ) * (((Finset.range N_b).filter P).card : ℝ) := by
  let Hset := (Finset.range N_b).filter fun b =>
    θ ≤ (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ)
  have h1 : θ * (Hset.card : ℝ)
      ≤ ∑ b ∈ Hset, (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ) := by
    calc θ * (Hset.card : ℝ) = ∑ _b ∈ Hset, θ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Hset, (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ) :=
          Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
  have h2 : ∑ b ∈ Finset.range N_b, ((Finset.Icc (b + 1 - W) b).filter P).card
      ≤ W * ((Finset.range N_b).filter P).card := by
    have hrew : ∀ b ∈ Finset.range N_b,
        ((Finset.Icc (b + 1 - W) b).filter P).card
        = ∑ j ∈ (Finset.range N_b).filter P, if b + 1 - W ≤ j ∧ j ≤ b then 1 else 0 := by
      intro b hb
      rw [Finset.card_filter, Finset.sum_filter]
      have hsub_l : ∀ j ∈ Finset.Icc (b + 1 - W) b,
          (if P j then 1 else 0) = if P j then if b + 1 - W ≤ j ∧ j ≤ b then 1 else 0 else 0 := by
        intro j hj; rw [ite_eq_left (Finset.mem_Icc.mp hj)]
      rw [Finset.sum_congr rfl hsub_l]
      refine Finset.sum_subset (fun j hj => ?_) (fun j _ hnot => ?_)
      · exact Finset.mem_range.mpr
          (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (Finset.mem_range.mp hb))
      · split_ifs with h1 h2
        · exfalso; exact hnot (Finset.mem_Icc.mpr h2)
        · rfl
        · rfl
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    calc ∑ j ∈ (Finset.range N_b).filter P,
            ∑ b ∈ Finset.range N_b, (if b + 1 - W ≤ j ∧ j ≤ b then 1 else 0)
        ≤ ∑ _j ∈ (Finset.range N_b).filter P, W := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.card_filter]
          have hsub : ((Finset.range N_b).filter fun b => b + 1 - W ≤ j ∧ j ≤ b)
              ⊆ Finset.Ico j (j + W) := fun b hb => by
            have hcond := (Finset.mem_filter.mp hb).2
            exact Finset.mem_Ico.mpr ⟨hcond.2, by omega⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
      _ = W * ((Finset.range N_b).filter P).card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h12 : ∑ b ∈ Hset, (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ)
      ≤ ∑ b ∈ Finset.range N_b, (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h2r : ∑ b ∈ Finset.range N_b, (((Finset.Icc (b + 1 - W) b).filter P).card : ℝ)
      ≤ (W : ℝ) * (((Finset.range N_b).filter P).card : ℝ) := by exact_mod_cast h2
  linarith

open Classical in
/-- **Bad-regime exit injection (`regGood_exit_card_le`):**
if `m_lo` and `m_hi` are monotone with `m_lo b ≤ m_hi b`, then the number of exits of
`∀ m ∈ [m_lo b, m_hi b], Good m` in `[0, N_b)` is at most `#{m ∈ [m_lo 0, m_hi N_b] | ¬ Good m}`! -/
private theorem regGood_exit_card_le {m_lo m_hi : ℕ → ℤ} {Good : ℤ → Prop}
    (hlo_mono : Monotone m_lo) (hhi_mono : Monotone m_hi) (N_b : ℕ) :
    (((Finset.range N_b).filter fun b =>
        0 < b
        ∧ ¬ (∀ m ∈ Finset.Icc (m_lo (b - 1)) (m_hi (b - 1)), Good m)
        ∧ (∀ m ∈ Finset.Icc (m_lo b) (m_hi b), Good m)).card)
      ≤ ((Finset.Icc (m_lo 0) (m_hi N_b)).filter fun m => ¬ Good m).card := by
  set E := (Finset.range N_b).filter fun b =>
    0 < b
    ∧ ¬ (∀ m ∈ Finset.Icc (m_lo (b - 1)) (m_hi (b - 1)), Good m)
    ∧ (∀ m ∈ Finset.Icc (m_lo b) (m_hi b), Good m)
  have hex : ∀ b ∈ E, ∃ m, m_lo (b - 1) ≤ m ∧ m < m_lo b ∧ m ≤ m_hi (b - 1) ∧ ¬ Good m := by
    intro b hb
    simp only [E, Finset.mem_filter] at hb
    obtain ⟨_, _, hneg, hpos⟩ := hb
    push Not at hneg
    obtain ⟨m, hm_icc, hng⟩ := hneg
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm_icc
    have hlt : m < m_lo b := by
      by_contra hge; push Not at hge
      have h2' : m ≤ m_hi b := h2.trans (hhi_mono (Nat.sub_le b 1))
      exact hng (hpos m (Finset.mem_Icc.mpr ⟨hge, h2'⟩))
    exact ⟨m, h1, hlt, h2, hng⟩
  let f : ℕ → ℤ := fun b => if hb : b ∈ E then (hex b hb).choose else 0
  refine Finset.card_le_card_of_injOn f (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_)
  · have hbE : b ∈ E := Finset.mem_coe.mp hb
    dsimp only [f]; rw [dite_eq_left hbE]
    obtain ⟨h1, _, h2, hng⟩ := (hex b hbE).choose_spec
    have hbr : b < N_b := by simp only [E, Finset.mem_filter, Finset.mem_range] at hbE; exact hbE.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(hlo_mono (Nat.zero_le _)).trans h1, h2.trans (hhi_mono (by omega))⟩, hng⟩)
  · have hb₁E : b₁ ∈ E := Finset.mem_coe.mp hb₁
    have hb₂E : b₂ ∈ E := Finset.mem_coe.mp hb₂
    dsimp only [f] at heq; rw [dite_eq_left hb₁E, dite_eq_left hb₂E] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hex b₁ hb₁E).choose_spec.2.1
      have h2 := (hex b₂ hb₂E).choose_spec.1
      have hm : m_lo b₁ ≤ m_lo (b₂ - 1) := hlo_mono (by omega)
      omega
    · have h1 := (hex b₂ hb₂E).choose_spec.2.1
      have h2 := (hex b₁ hb₁E).choose_spec.1
      have hm : m_lo b₂ ≤ m_lo (b₁ - 1) := hlo_mono (by omega)
      omega

/-- **Disjoint-window exit bound via embedded grid sub-windows (`disjoint_exit_grid_card_le`):**
for any exit set `E ⊆ Finset.range N_b` whose bad intervals `[start b, start b + W)` are pairwise
disjoint subsets of `[0, N_b)` with `start b ≥ s_skip`, splitting each embedded grid sub-window
`U_{q(b)} = [q(b) * L_step, q(b) * L_step + L_win)` (`q(b) = start b / L_step + 1`) into host-busy
vs callback-bad yields:
`E.card ≤ #{j < N_b | HpBad j} / (ρ * L_win) + #{q < N_b / L_step + 1 | SubCbBad q}`! -/
private theorem disjoint_exit_grid_card_le (HpBad : ℕ → Prop) [DecidablePred HpBad]
    (SubCbBad : ℕ → Prop) [DecidablePred SubCbBad]
    {E : Finset ℕ} {start : ℕ → ℕ} {W L_step N_b : ℕ} {ρ : ℝ}
    (hL_pos : 0 < L_step) (hL_lt : L_step < W) (hρ : 0 < ρ)
    (hstart_end : ∀ b ∈ E, start b + W ≤ N_b)
    (hdisj : ∀ b₁ ∈ E, ∀ b₂ ∈ E, b₁ < b₂ → start b₁ + W ≤ start b₂)
    (hsplit : ∀ b ∈ E,
      let q := start b / L_step + 1
      let L_win := W - L_step
      ρ * (L_win : ℝ) ≤ (((Finset.Ico (q * L_step) (q * L_step + L_win)).filter HpBad).card : ℝ)
        ∨ SubCbBad q) :
    let L_win := W - L_step
    (E.card : ℝ)
      ≤ (1 / (ρ * (L_win : ℝ))) * (((Finset.range N_b).filter HpBad).card : ℝ)
        + (((Finset.range (N_b / L_step + 1)).filter SubCbBad).card : ℝ) := by
  classical
  intro L_win
  have hLwin_pos : 0 < L_win := Nat.sub_pos_of_lt hL_lt
  have hρL : 0 < ρ * (L_win : ℝ) := mul_pos hρ (Nat.cast_pos.mpr hLwin_pos)
  let qf : ℕ → ℕ := fun b => start b / L_step + 1
  have hU_sub : ∀ b ∈ E, Finset.Ico (qf b * L_step) (qf b * L_step + L_win)
      ⊆ Finset.Ico (start b) (start b + W) := fun b _ => by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hdiv := Nat.div_add_mod (start b) L_step
    have hmod := Nat.mod_lt (start b) hL_pos
    have hq_lo : start b < qf b * L_step := by
      dsimp only [qf]; rw [Nat.add_mul, one_mul, Nat.mul_comm (start b / L_step)]; omega
    have hq_hi : qf b * L_step ≤ start b + L_step := by
      dsimp only [qf]; rw [Nat.add_mul, one_mul, Nat.mul_comm (start b / L_step)]; omega
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let E_hp := E.filter fun b =>
    ρ * (L_win : ℝ) ≤ (((Finset.Ico (qf b * L_step) (qf b * L_step + L_win)).filter HpBad).card : ℝ)
  let E_cb := E.filter fun b => SubCbBad (qf b)
  have hE_sub : E ⊆ E_hp ∪ E_cb := fun b hb => by
    rw [Finset.mem_union]
    rcases hsplit b hb with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hb, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hb, h2⟩)
  have hE_hp_le : (ρ * (L_win : ℝ)) * (E_hp.card : ℝ)
      ≤ (((Finset.range N_b).filter HpBad).card : ℝ) := by
    have hpw : (E_hp : Set ℕ).PairwiseDisjoint
        (fun b => (Finset.Ico (qf b * L_step) (qf b * L_step + L_win)).filter HpBad) := by
      intro b₁ hb₁ b₂ hb₂ hne
      have hb₁E := (Finset.mem_filter.mp hb₁).1
      have hb₂E := (Finset.mem_filter.mp hb₂).1
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      have h1 := Finset.mem_Ico.mp (hU_sub b₁ hb₁E (Finset.mem_filter.mp hj₁).1)
      have h2 := Finset.mem_Ico.mp (hU_sub b₂ hb₂E (Finset.mem_filter.mp hj₂).1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hdisj b₁ hb₁E b₂ hb₂E hlt; omega
      · have := hdisj b₂ hb₂E b₁ hb₁E hgt; omega
    have hbi_sub : E_hp.biUnion
          (fun b => (Finset.Ico (qf b * L_step) (qf b * L_step + L_win)).filter HpBad)
        ⊆ (Finset.range N_b).filter HpBad := by
      intro j hj
      obtain ⟨b, hb, hj_in⟩ := Finset.mem_biUnion.mp hj
      have hbE := (Finset.mem_filter.mp hb).1
      obtain ⟨hj_u, hj_p⟩ := Finset.mem_filter.mp hj_in
      have hj_s := Finset.mem_Ico.mp (hU_sub b hbE hj_u)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hj_s.2 (hstart_end b hbE)),
        hj_p⟩
    have hsum_nat :
        ∑ b ∈ E_hp, ((Finset.Ico (qf b * L_step) (qf b * L_step + L_win)).filter HpBad).card
        ≤ ((Finset.range N_b).filter HpBad).card := by
      rw [← Finset.card_biUnion hpw]
      exact Finset.card_le_card hbi_sub
    calc (ρ * (L_win : ℝ)) * (E_hp.card : ℝ)
        = ∑ _b ∈ E_hp, (ρ * (L_win : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ E_hp, (((Finset.Ico (qf b * L_step) (qf b * L_step + L_win)).filter HpBad).card : ℝ)
          := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      _ ≤ (((Finset.range N_b).filter HpBad).card : ℝ) := by exact_mod_cast hsum_nat
  have hE_cb_le : E_cb.card ≤ ((Finset.range (N_b / L_step + 1)).filter SubCbBad).card := by
    refine Finset.card_le_card_of_injOn qf (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_)
    · obtain ⟨hbE, hsub_q⟩ := Finset.mem_filter.mp hb
      have hq_lt' : qf b < N_b / L_step + 1 := by
        have h1 : start b + L_step ≤ N_b := by have := hstart_end b hbE; omega
        have h2 : (start b + L_step) / L_step ≤ N_b / L_step := Nat.div_le_div_right h1
        rw [Nat.add_div_right _ hL_pos] at h2
        dsimp only [qf]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt', hsub_q⟩
    · by_contra hne
      have hb₁E := (Finset.mem_filter.mp hb₁).1
      have hb₂E := (Finset.mem_filter.mp hb₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hdisj b₁ hb₁E b₂ hb₂E hlt
        have h2 := Finset.mem_Ico.mp (hU_sub b₁ hb₁E (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
        have h3 := Finset.mem_Ico.mp (hU_sub b₂ hb₂E (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
        rw [heq] at h2; omega
      · have h1 := hdisj b₂ hb₂E b₁ hb₁E hgt
        have h2 := Finset.mem_Ico.mp (hU_sub b₁ hb₁E (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
        have h3 := Finset.mem_Ico.mp (hU_sub b₂ hb₂E (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
        rw [heq] at h2; omega
  have hcard_le : (E.card : ℝ) ≤ (E_hp.card : ℝ) + (E_cb.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hE_sub).trans (Finset.card_union_le E_hp E_cb)
  have hhp_div : (E_hp.card : ℝ) ≤ (1 / (ρ * (L_win : ℝ)))
      * (((Finset.range N_b).filter HpBad).card : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hρL, mul_comm]; exact hE_hp_le
  have hcb_r : (E_cb.card : ℝ)
      ≤ (((Finset.range (N_b / L_step + 1)).filter SubCbBad).card : ℝ) := by
    exact_mod_cast hE_cb_le
  linarith

end CoverSumAndSubWin

/-! ## Section 3: Master Full-Prior Device-Window Bad-Block & Exit Theorem -/

section MasterDevWindowTheorem

/-- **Combined measurable-left + single-increment `hostPaused` integral bound
(`unified_hostPaused_combo_lintegral_le`):** bounds
`∫⁻ (a₁ * N_pos + a₂ * N_busy)` with ZERO measurability assumptions on `backlog` or `hostPaused`,
by folding both `hostPaused` increments into a single monotone increment up to
`Δ_top = max δ₁ (δ₂ + s₂)`. -/
private theorem unified_hostPaused_combo_lintegral_le (h : H)
    {tBase : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {D δ₁ δ₂ P₂ a₁ a₂ : ℝ} (hD : 0 < D) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hP₂ : 0 < P₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
      (tBase p 0) ≤ f₀ p)
    (N_b : ℕ) :
    let s₁ := D * Real.exp (-maxClockLogRate)
    let s₂ := min P₂ s₁
    let Δ_top := max δ₁ (δ₂ + s₂)
    ∫⁻ p : UnifiedSpace H R,
        (ENNReal.ofReal a₁
          * ((((Finset.range N_b).filter fun j =>
              0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                (tBase p j + δ₁)).card : ℕ) : ℝ≥0∞)
        + ENNReal.ofReal a₂
          * ((((Finset.range N_b).filter fun i =>
              P₂ ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                (tBase p i + δ₂)).card : ℕ) : ℝ≥0∞)) ∂unifiedMeasure
      ≤ ENNReal.ofReal a₁
          * (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁)) ∂unifiedMeasure)
        + ENNReal.ofReal a₂
          * (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂)) ∂unifiedMeasure)
        + ENNReal.ofReal (a₁ * (1 + (N_b : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D)))
            + (a₁ / s₁ + a₂ / s₂) * (fpHostPausedLoad
                * (Real.exp maxClockLogRate * ((N_b : ℝ) * D) + Δ_top))) := by
  classical
  intro s₁ s₂ Δ_top
  have hs₁ : 0 < s₁ := mul_pos hD (Real.exp_pos _)
  have hs₂ : 0 < s₂ := lt_min hP₂ hs₁
  have hΔ : 0 ≤ Δ_top := le_trans hδ₁ (le_max_left _ _)
  let J : ℕ → Set (UnifiedSpace H R) := fun j =>
    {q | 0 < j
      ∧ PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q (j - 1) + δ₁)
        < PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q j + δ₁)}
  let Jm : ℕ → Set (UnifiedSpace H R) := fun j => toMeasurable unifiedMeasure (J j)
  have hpt : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal a₁ * ((((Finset.range N_b).filter fun j =>
          0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
            (tBase p j + δ₁)).card : ℕ) : ℝ≥0∞)
        + ENNReal.ofReal a₂ * ((((Finset.range N_b).filter fun i =>
          P₂ ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
            (tBase p i + δ₂)).card : ℕ) : ℝ≥0∞)
      ≤ (ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁))
          + ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂))
          + ENNReal.ofReal a₁
          + ENNReal.ofReal a₁ * ∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p)
        + ENNReal.ofReal (a₁ / s₁ + a₂ / s₂)
          * ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
              (tBase p N_b + Δ_top)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have hXmono : Monotone X := switchedCox_monotone _ _ _ _ _ _ _ _
    have hXtame : GenerativeWorld.Tame X := switchedCox_tame _ _ _ _ _ _ _ _
    have hbl : ∀ t, IsBacklog X t (backlog X t) := fun t => isBacklog_backlog hXtame hXmono t
    have hbl0_nn : 0 ≤ backlog X (tBase p 0) := by
      have := (hbl (tBase p 0)).1 ⟨tBase p 0, le_rfl, rfl⟩; linarith
    have h0K : tBase p 0 ≤ tBase p N_b := by
      have hst := (htBase_step p (Nat.zero_le N_b)).1
      rw [Nat.cast_zero, sub_zero] at hst
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((N_b : ℝ) * D) := by positivity
      linarith
    have hinc_nn : 0 ≤ X (tBase p N_b + Δ_top) - X (tBase p 0) :=
      sub_nonneg.mpr (hXmono (by linarith))
    have hinc1_le : X (tBase p N_b + δ₁) - X (tBase p 0)
        ≤ X (tBase p N_b + Δ_top) - X (tBase p 0) :=
      sub_le_sub_right (hXmono (by linarith [le_max_left δ₁ (δ₂ + s₂)])) _
    have hinc2_le : X (tBase p N_b + δ₂ + s₂) - X (tBase p 0)
        ≤ X (tBase p N_b + Δ_top) - X (tBase p 0) :=
      sub_le_sub_right (hXmono (by linarith [le_max_right δ₁ (δ₂ + s₂)])) _
    -- Bound 1: `N_pos` via `hostPaused_pos_blocks_card_le`.
    set N1 := ((Finset.range N_b).filter fun j => 0 < backlog X (tBase p j + δ₁)).card
    set NJ := ((Finset.range N_b).filter fun j =>
      0 < j ∧ X (tBase p (j - 1) + δ₁) < X (tBase p j + δ₁)).card
    have hN1_leK : (N1 : ℝ) ≤ (N_b : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hN1_div : (N1 : ℝ) ≤ min (N_b : ℝ) (f₀ p / s₁) + 1 + (NJ : ℝ)
        + (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₁ := by
      rcases le_total (N_b : ℝ) (f₀ p / s₁) with hle | hle
      · rw [min_eq_left hle]
        have : 0 ≤ (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₁ := div_nonneg hinc_nn hs₁.le
        linarith [Nat.cast_nonneg (α := ℝ) NJ]
      · rw [min_eq_right hle]
        have hpos := hostPaused_pos_blocks_card_le hXmono hbl hD hδ₁
          (fun hik => (htBase_step p hik).1) N_b
        have hmul : (N1 : ℝ) * s₁ ≤ (backlog X (tBase p 0) / s₁ + 1 + (NJ : ℝ)
            + (X (tBase p N_b + δ₁) - X (tBase p 0)) / s₁) * s₁ := by
          have hrw : (backlog X (tBase p 0) / s₁ + 1 + (NJ : ℝ)
              + (X (tBase p N_b + δ₁) - X (tBase p 0)) / s₁) * s₁
              = s₁ + s₁ * (NJ : ℝ) + backlog X (tBase p 0)
                + (X (tBase p N_b + δ₁) - X (tBase p 0)) := by field_simp [hs₁.ne']; ring
          rw [hrw]; exact hpos
        have h1 := le_of_mul_le_mul_right hmul hs₁
        have h2 : backlog X (tBase p 0) / s₁ ≤ f₀ p / s₁ :=
          div_le_div_of_nonneg_right (hf₀_ge p) hs₁.le
        have h3 : (X (tBase p N_b + δ₁) - X (tBase p 0)) / s₁
            ≤ (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₁ :=
          div_le_div_of_nonneg_right hinc1_le hs₁.le
        linarith
    -- Bound 2: `N_busy` via `hostPaused_busy_blocks_card_le`.
    set N2 := ((Finset.range N_b).filter fun i => P₂ ≤ backlog X (tBase p i + δ₂)).card
    have hN2_leK : (N2 : ℝ) ≤ (N_b : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hN2_div : (N2 : ℝ) ≤ min (N_b : ℝ) (f₀ p / s₂)
        + (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₂ := by
      rcases le_total (N_b : ℝ) (f₀ p / s₂) with hle | hle
      · rw [min_eq_left hle]
        have : 0 ≤ (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₂ := div_nonneg hinc_nn hs₂.le
        linarith
      · rw [min_eq_right hle]
        have hbus := hostPaused_busy_blocks_card_le hXmono hbl hD hP₂ hδ₂
          (fun hik => (htBase_step p hik).1) N_b
        have hmul : (N2 : ℝ) * s₂ ≤ (backlog X (tBase p 0) / s₂
            + (X (tBase p N_b + δ₂ + s₂) - X (tBase p 0)) / s₂) * s₂ := by
          have hrw : (backlog X (tBase p 0) / s₂
              + (X (tBase p N_b + δ₂ + s₂) - X (tBase p 0)) / s₂) * s₂
              = backlog X (tBase p 0) + (X (tBase p N_b + δ₂ + s₂) - X (tBase p 0)) := by
            field_simp [hs₂.ne']
          rw [hrw]; exact hbus
        have h1 := le_of_mul_le_mul_right hmul hs₂
        have h2 : backlog X (tBase p 0) / s₂ ≤ f₀ p / s₂ :=
          div_le_div_of_nonneg_right (hf₀_ge p) hs₂.le
        have h3 : (X (tBase p N_b + δ₂ + s₂) - X (tBase p 0)) / s₂
            ≤ (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₂ :=
          div_le_div_of_nonneg_right hinc2_le hs₂.le
        linarith
    have hJ_le : (NJ : ℝ≥0∞) ≤ ∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p := by
      dsimp only [NJ]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hcond : 0 < j ∧ X (tBase p (j - 1) + δ₁) < X (tBase p j + δ₁)
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (J j) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    have hmin1_nn : 0 ≤ min (N_b : ℝ) (f₀ p / s₁) :=
      le_min (Nat.cast_nonneg _) (div_nonneg (hbl0_nn.trans (hf₀_ge p)) hs₁.le)
    have hmin2_nn : 0 ≤ min (N_b : ℝ) (f₀ p / s₂) :=
      le_min (Nat.cast_nonneg _) (div_nonneg (hbl0_nn.trans (hf₀_ge p)) hs₂.le)
    have hcomb_r : a₁ * (N1 : ℝ) + a₂ * (N2 : ℝ)
        ≤ a₁ * min (N_b : ℝ) (f₀ p / s₁) + a₂ * min (N_b : ℝ) (f₀ p / s₂)
          + a₁ + a₁ * (NJ : ℝ)
          + (a₁ / s₁ + a₂ / s₂) * (X (tBase p N_b + Δ_top) - X (tBase p 0)) := by
      have hm1 := mul_le_mul_of_nonneg_left hN1_div ha₁
      have hm2 := mul_le_mul_of_nonneg_left hN2_div ha₂
      have hring : a₁ * (min (N_b : ℝ) (f₀ p / s₁) + 1 + (NJ : ℝ)
              + (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₁)
            + a₂ * (min (N_b : ℝ) (f₀ p / s₂)
              + (X (tBase p N_b + Δ_top) - X (tBase p 0)) / s₂)
          = a₁ * min (N_b : ℝ) (f₀ p / s₁) + a₂ * min (N_b : ℝ) (f₀ p / s₂)
            + a₁ + a₁ * (NJ : ℝ)
            + (a₁ / s₁ + a₂ / s₂) * (X (tBase p N_b + Δ_top) - X (tBase p 0)) := by ring
      linarith
    have hlhs_eq : ENNReal.ofReal a₁ * (N1 : ℝ≥0∞) + ENNReal.ofReal a₂ * (N2 : ℝ≥0∞)
        = ENNReal.ofReal (a₁ * (N1 : ℝ) + a₂ * (N2 : ℝ)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ha₁, ENNReal.ofReal_mul ha₂,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hlhs_eq]
    calc ENNReal.ofReal (a₁ * (N1 : ℝ) + a₂ * (N2 : ℝ))
        ≤ ENNReal.ofReal (a₁ * min (N_b : ℝ) (f₀ p / s₁) + a₂ * min (N_b : ℝ) (f₀ p / s₂)
            + a₁ + a₁ * (NJ : ℝ)
            + (a₁ / s₁ + a₂ / s₂) * (X (tBase p N_b + Δ_top) - X (tBase p 0))) :=
          ENNReal.ofReal_le_ofReal hcomb_r
      _ = (ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁))
            + ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂))
            + ENNReal.ofReal a₁ + ENNReal.ofReal a₁ * (NJ : ℝ≥0∞))
          + ENNReal.ofReal (a₁ / s₁ + a₂ / s₂)
            * ENNReal.ofReal (X (tBase p N_b + Δ_top) - X (tBase p 0)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) ha₁,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul ha₁, ENNReal.ofReal_mul ha₂, ENNReal.ofReal_mul ha₁,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ_le zero_le)) le_rfl
  -- Integrate each term cleanly!
  have hmf1 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁)) :=
    measurable_const.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.min (hf₀_m.div_const s₁)))
  have hmf2 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂)) :=
    measurable_const.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.min (hf₀_m.div_const s₂)))
  have hmJ : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal a₁ * ∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (J j)))
  have hJ_int : ∫⁻ p : UnifiedSpace H R, (∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N_b : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D))) := by
    rw [lintegral_finsetSum (Finset.range N_b) (f := fun j => Set.indicator (Jm j) 1) fun j _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (J j))]
    calc ∑ j ∈ Finset.range N_b, ∫⁻ p, Set.indicator (Jm j) 1 p ∂unifiedMeasure
        = ∑ j ∈ Finset.range N_b, unifiedMeasure (J j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (J j)),
            measure_toMeasurable]
      _ ≤ ∑ _j ∈ Finset.range N_b,
            ENNReal.ofReal (fpHostPausedRate * (Real.exp maxClockLogRate * D)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj0 : j = 0
          · subst hj0; have hemp : J 0 = ∅ := by ext q; simp [J]
            rw [hemp, measure_empty]; exact zero_le
          · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
            have hsub : J j ⊆ {q |
                PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q (j - 1) + δ₁)
                  < PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q j + δ₁)} :=
              fun _ hq => hq.2
            refine (measure_mono hsub).trans ?_
            exact (unified_hostPaused_clockDev_inc_and_jump_le h
              (t₀ := fun q => tBase q (j - 1) + δ₁) (t₁ := fun q => tBase q j + δ₁)
              (L := Real.exp maxClockLogRate * D) (by positivity)
              (fun q => by
                have hst := (htBase_step q (Nat.sub_le j 1)).1
                have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
                  have : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
                  have hr : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
                  linarith
                rw [hdiff, one_mul] at hst
                linarith [mul_nonneg (Real.exp_pos (-maxClockLogRate)).le hD.le])
              (fun q => by
                have hst := (htBase_step q (Nat.sub_le j 1)).2
                have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
                  have : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
                  have hr : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
                  linarith
                rw [hdiff, one_mul] at hst; linarith)
              ((htBase_m (j - 1)).add measurable_const)
              (fun p₁ p₂ hH hD' => by rw [htBase_cd (j - 1) p₁ p₂ hH hD'])).2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hinc := (unified_hostPaused_clockDev_inc_and_jump_le h
    (t₀ := fun p => tBase p 0) (t₁ := fun p => tBase p N_b + Δ_top)
    (L := Real.exp maxClockLogRate * ((N_b : ℝ) * D) + Δ_top) (by positivity)
    (fun p => by
      have hst := (htBase_step p (Nat.zero_le N_b)).1
      rw [Nat.cast_zero, sub_zero] at hst
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((N_b : ℝ) * D) := by positivity
      linarith)
    (fun p => by
      have hst := (htBase_step p (Nat.zero_le N_b)).2
      simp only [Nat.cast_zero, sub_zero] at hst; linarith)
    (htBase_m 0) (htBase_cd 0)).1
  have hrnn := fpHostPausedRate_nonneg
  have hlnn := fpHostPausedLoad_nonneg
  have hm12 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁))
        + ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂)) := hmf1.add hmf2
  have hm12c : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁))
        + ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂))
        + ENNReal.ofReal a₁ := hm12.add measurable_const
  have hm12cJ : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁))
        + ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂))
        + ENNReal.ofReal a₁
        + ENNReal.ofReal a₁ * ∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p := hm12c.add hmJ
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, ((ENNReal.ofReal a₁ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁))
            + ENNReal.ofReal a₂ * ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂))
            + ENNReal.ofReal a₁
            + ENNReal.ofReal a₁ * ∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p)
          + ENNReal.ofReal (a₁ / s₁ + a₂ / s₂)
            * ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p N_b + Δ_top)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = ((ENNReal.ofReal a₁ * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁)) ∂unifiedMeasure)
            + ENNReal.ofReal a₂ * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂)) ∂unifiedMeasure)
            + ENNReal.ofReal a₁
            + ENNReal.ofReal a₁
                * (∫⁻ p, (∑ j ∈ Finset.range N_b, Set.indicator (Jm j) 1 p) ∂unifiedMeasure))
          + ENNReal.ofReal (a₁ / s₁ + a₂ / s₂)
            * ∫⁻ p, ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p N_b + Δ_top)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0))
              ∂unifiedMeasure) := by
        rw [lintegral_add_left hm12cJ, lintegral_add_left hm12c, lintegral_add_left hm12,
          lintegral_add_left hmf1,
          lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ((ENNReal.ofReal a₁ * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₁)) ∂unifiedMeasure)
            + ENNReal.ofReal a₂ * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s₂)) ∂unifiedMeasure)
            + ENNReal.ofReal a₁
            + ENNReal.ofReal a₁
                * ENNReal.ofReal ((N_b : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D))))
          + ENNReal.ofReal (a₁ / s₁ + a₂ / s₂)
            * ENNReal.ofReal (fpHostPausedLoad
                * (Real.exp maxClockLogRate * ((N_b : ℝ) * D) + Δ_top))) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ_int zero_le))
          (mul_le_mul_of_nonneg_left hinc zero_le)
    _ = _ := by
        have hrearr : ∀ u v w y z : ℝ≥0∞, ((u + v + w + y) + z) = u + v + (w + (y + z)) :=
          fun _ _ _ _ _ => by ac_rfl
        rw [← ENNReal.ofReal_mul ha₁, ← ENNReal.ofReal_mul (by positivity), hrearr,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add ha₁ (by positivity)]
        congr 2; ring

open Classical in
/-- **Master full-prior device-window bad-block bound (`unified_devWindow_bad_lintegral_le`):**
bounds `E[#{b < N_b | ¬ DevWindowGood b}]` symbolically in `(win, D, ap)` plus two measurable
`o(N_b)` initial-backlog terms! -/
theorem unified_devWindow_bad_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {win : ℕ} {D : ℝ} {ap : DevWinAnalysisParams} (hv : DevWinAnalysisValid ap win D)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x)) (tBase p 0) ≤ f₀ p)
    (N_b : ℕ) :
    let h := PathSample.devHost dep x
    let D_eff := D * Real.exp (-maxClockLogRate)
    let s_ref := min ap.P_ref D_eff
    let L_win := win - ap.L_step
    let prePause : UnifiedSpace H R → ℕ → Time := fun p b =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b
    let tcb : UnifiedSpace H R → ℕ → Time := fun p b =>
      handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (prePause p b)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          ¬ DevWindowGood dep x tBase tcb win D ap p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / ap.ρ_acc)
          * (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devWinBadRate ap win D + devWinBadConst ap win D) := by
  intro h D_eff s_ref L_win prePause tcb
  set δ_acc := (D / 2) * Real.exp (-maxClockLogRate)
  set c_cap := devScaleCap ap.z_cb
  have hDp : 0 < D := hv.D_pos
  have hρa : 0 < ap.ρ_acc := hv.ρ_acc_pos
  have hρr : 0 < ap.ρ_ref := hv.ρ_ref_pos
  have hδr : 0 < ap.δ_ref := hv.δ_ref_pos
  have hPr : 0 < ap.P_ref := hv.P_ref_pos
  have hDeff : 0 < D_eff := mul_pos hv.D_pos (Real.exp_pos _)
  have hδacc : 0 < δ_acc := mul_pos (half_pos hv.D_pos) (Real.exp_pos _)
  have hsref : 0 < s_ref := lt_min hv.P_ref_pos hDeff
  have hLwin_pos : 0 < L_win := Nat.sub_pos_of_lt hv.L_step_lt_win
  have hwin_pos : (0 : ℝ) < (win : ℝ) := Nat.cast_pos.mpr hv.win_pos
  have hLwin_r : (0 : ℝ) < (L_win : ℝ) := Nat.cast_pos.mpr hLwin_pos
  have h1m_acc : 0 < 1 - ap.ρ_acc := sub_pos.mpr hv.ρ_acc_lt_one
  have h1m_ref : 0 < 1 - ap.ρ_ref := sub_pos.mpr hv.ρ_ref_lt_one
  -- Helper coordinate-independence facts from `htBase_cd`.
  have htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b := fun b m θ₁ θ₂ ω hne =>
    htBase_cd b (θ₁, ω) (θ₂, ω)
      (fun c hc => hne c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢)) (fun _ _ => rfl)
  have htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b := fun b b' θ ω₁ ω₂ hne =>
    htBase_cd b (θ, ω₁) (θ, ω₂) (fun _ _ => rfl)
      (fun d hd => hne d (by cases d <;> simp [isClockDevDynCoord] at hd ⊢))
  -- Define measurable wrappers for per-block sets (`S_reg`, `S_cbAcc`, `S_cbRef`).
  let S_reg : ℕ → Set (UnifiedSpace H R) := fun b =>
    {p | 2 * win + ap.s_skip ≤ b + 1 ∧ ¬ DevRegGood dep x tBase win ap.s_skip ap.z_cb p b}
  let S_cbAcc : ℕ → Set (UnifiedSpace H R) := fun b =>
    {p | 2 * win + ap.s_skip ≤ b + 1
      ∧ DevRegGood dep x tBase win ap.s_skip ap.z_cb p b
      ∧ (1 - ap.ρ_acc) * (win : ℝ) ≤ (((Finset.Ico (b + 1 - win) (b + 1 - win + win)).filter
          fun j => tBase p j + δ_acc < prePause p j).card : ℝ)}
  let S_cbRefQ : ℕ → Set (UnifiedSpace H R) := fun q =>
    {p | ap.s_skip ≤ q * ap.L_step
      ∧ (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step - ap.s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step + L_win - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ ap.z_cb * Real.sqrt (41 / 100))
      ∧ (1 - ap.ρ_ref) * (L_win : ℝ) ≤ (((Finset.Ico (q * ap.L_step)
          (q * ap.L_step + L_win)).filter fun i => tBase p i + ap.δ_ref < prePause p i).card : ℝ)}
  let S_cbRef : ℕ → Set (UnifiedSpace H R) := fun b =>
    {p | 2 * win + ap.s_skip ≤ b + 1
      ∧ ∃ q ∈ Finset.Icc ((b + 1 - 2 * win) / ap.L_step + 1) ((b - win) / ap.L_step + 1),
          p ∈ S_cbRefQ q}
  let Tm : (ℕ → Set (UnifiedSpace H R)) → ℕ → Set (UnifiedSpace H R) :=
    fun S b => toMeasurable unifiedMeasure (S b)
  -- Pathwise pointwise decomposition of `#{b < N_b | ¬ DevWindowGood b}`.
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b =>
        ¬ DevWindowGood dep x tBase tcb win D ap p b).card : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
        + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_reg b) 1 p)
        + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbAcc b) 1 p)
        + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbRef b) 1 p)
        + ENNReal.ofReal (1 / ap.ρ_acc)
            * ((((Finset.range N_b).filter fun j =>
                0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                  (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
        + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
            * ((((Finset.range N_b).filter fun i =>
                ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                  (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    let B_warm := (Finset.range N_b).filter fun b => b + 1 < 2 * win + ap.s_skip
    let B_reg := (Finset.range N_b).filter fun b => p ∈ S_reg b
    let B_cbAcc := (Finset.range N_b).filter fun b => p ∈ S_cbAcc b
    let B_hpAcc := (Finset.range N_b).filter fun b =>
      ap.ρ_acc * (win : ℝ) ≤ (((Finset.Icc (b + 1 - win) b).filter fun j =>
        0 < backlog X (tBase p j + δ_acc)).card : ℝ)
    let B_cbRef := (Finset.range N_b).filter fun b => p ∈ S_cbRef b
    let B_hpRef := (Finset.range N_b).filter fun b =>
      ap.ρ_ref * (L_win : ℝ) ≤ (((Finset.Icc (b + 1 - 2 * win) b).filter fun i =>
        ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ)
    have hcov : ((Finset.range N_b).filter fun b =>
          ¬ DevWindowGood dep x tBase tcb win D ap p b)
        ⊆ B_warm ∪ B_reg ∪ B_cbAcc ∪ B_hpAcc ∪ B_cbRef ∪ B_hpRef := by
      intro b hb
      obtain ⟨hbr, hng⟩ := Finset.mem_filter.mp hb
      by_cases hwm : b + 1 < 2 * win + ap.s_skip
      · simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hbr, hwm⟩)))))
      · push Not at hwm
        by_cases hrg : DevRegGood dep x tBase win ap.s_skip ap.z_cb p b
        · by_cases hacc : DevAccOk tBase tcb win D p b
          · -- Must fail `DevRefOk`!
            have hnref : ¬ DevRefOk tBase tcb win ap.deltaBase p b := fun hr =>
              hng ⟨hwm, hrg, hacc, hr⟩
            unfold DevRefOk DevRefWin at hnref; push Not at hnref
            obtain ⟨j, hj_lo, hj_hi, hbad_all⟩ := hnref
            let q := (j - win) / ap.L_step + 1
            have hq_lo : (b + 1 - 2 * win) / ap.L_step + 1 ≤ q :=
              Nat.succ_le_succ (Nat.div_le_div_right (by omega))
            have hq_hi : q ≤ (b - win) / ap.L_step + 1 :=
              Nat.succ_le_succ (Nat.div_le_div_right (by omega))
            have hq_sub : Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)
                ⊆ Finset.Icc (j - win) j := fun i hi => by
              obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
              have hdiv := Nat.div_add_mod (j - win) ap.L_step
              have hmod := Nat.mod_lt (j - win) hv.L_step_pos
              have hq1 : j - win < q * ap.L_step := by
                dsimp only [q]; rw [Nat.add_mul, one_mul, Nat.mul_comm ((j - win) / ap.L_step)]
                omega
              have hq2 : q * ap.L_step ≤ j - win + ap.L_step := by
                dsimp only [q]; rw [Nat.add_mul, one_mul, Nat.mul_comm ((j - win) / ap.L_step)]
                omega
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hU_cov : Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)
                ⊆ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                    tBase p i + ap.δ_ref < prePause p i)
                  ∪ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)) := fun i hi => by
              rw [Finset.mem_union]
              by_cases hcb : tBase p i + ap.δ_ref < prePause p i
              · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hcb⟩)
              · right; refine Finset.mem_filter.mpr ⟨hi, ?_⟩
                have hcb_le : prePause p i ≤ tBase p i + ap.δ_ref := not_lt.mp hcb
                have hm := handledAt_mono (dw_hostPaused_tame p h) (dw_hostPaused_mono p h) hcb_le
                have hi_icc := Finset.mem_Icc.mp (hq_sub hi)
                have hgt := hbad_all i hi_icc.1 hi_icc.2
                dsimp only [tcb, DevWinAnalysisParams.deltaBase] at hgt
                unfold handledAt at hm hgt; linarith
            have hsum_card : (L_win : ℝ)
                ≤ (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                    tBase p i + ap.δ_ref < prePause p i).card : ℝ)
                  + (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ) := by
              have hnat : L_win
                  ≤ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                      tBase p i + ap.δ_ref < prePause p i).card
                    + ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                      ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card := by
                calc L_win = (Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).card := by
                      rw [Nat.card_Ico, Nat.add_sub_cancel_left]
                  _ ≤ _ := (Finset.card_le_card hU_cov).trans (Finset.card_union_le _ _)
              exact_mod_cast hnat
            by_cases hhp_big : ap.ρ_ref * (L_win : ℝ)
                ≤ (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ)
            · simp only [Finset.mem_union]; right
              refine Finset.mem_filter.mpr ⟨hbr, hhp_big.trans ?_⟩
              have hsub_b : ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win)).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref))
                  ⊆ (Finset.Icc (b + 1 - 2 * win) b).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref) := by
                intro i hi; obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
                have hji := Finset.mem_Icc.mp (hq_sub hi1)
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi2⟩
              exact_mod_cast Finset.card_le_card hsub_b
            · simp only [Finset.mem_union]; left; right
              refine Finset.mem_filter.mpr ⟨hbr, hwm, q, Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩, ?_⟩
              have hq_ge_s : ap.s_skip ≤ q * ap.L_step := by
                have h1 := (Finset.mem_Icc.mp (hq_sub (Finset.mem_Ico.mpr
                  ⟨le_rfl, by omega⟩))).1
                omega
              have hq_rg : ∀ m ∈ Finset.Icc
                  (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step - ap.s_skip)))
                  (PathSample.hostRegime (extractHyper p.1) h
                    (tBase p (q * ap.L_step + L_win - 1))),
                  (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                    ≤ ap.z_cb * Real.sqrt (41 / 100) := fun m hm => by
                refine hrg m (Finset.mem_Icc.mpr ?_)
                obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
                have hlo_n : b + 1 - 2 * win - ap.s_skip ≤ q * ap.L_step - ap.s_skip := by
                  have h1 := (Finset.mem_Icc.mp (hq_sub (Finset.mem_Ico.mpr
                    ⟨le_rfl, by omega⟩))).1
                  omega
                have hhi_n : q * ap.L_step + L_win - 1 ≤ b := by
                  have h1 := (Finset.mem_Icc.mp (hq_sub
                    (show q * ap.L_step + L_win - 1
                        ∈ Finset.Ico (q * ap.L_step) (q * ap.L_step + L_win) from
                      Finset.mem_Ico.mpr ⟨by have := hLwin_pos; omega,
                        by have := hLwin_pos; omega⟩))).2
                  omega
                have ht_lo : tBase p (b + 1 - 2 * win - ap.s_skip)
                    ≤ tBase p (q * ap.L_step - ap.s_skip) := by
                  have hst := (htBase_step p hlo_n).1
                  have hnn : 0 ≤ Real.exp (-maxClockLogRate)
                      * ((((q * ap.L_step - ap.s_skip : ℕ) : ℝ)
                          - ((b + 1 - 2 * win - ap.s_skip : ℕ) : ℝ)) * D) :=
                    mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr
                      (by exact_mod_cast hlo_n)) hv.D_pos.le)
                  linarith
                have ht_hi : tBase p (q * ap.L_step + L_win - 1) ≤ tBase p b := by
                  have hst := (htBase_step p hhi_n).1
                  have hnn : 0 ≤ Real.exp (-maxClockLogRate)
                      * (((b : ℝ) - ((q * ap.L_step + L_win - 1 : ℕ) : ℝ)) * D) :=
                    mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr
                      (by exact_mod_cast hhi_n)) hv.D_pos.le)
                  linarith
                exact ⟨(dw_hostRegime_mono p h ht_lo).trans hm1,
                  hm2.trans (dw_hostRegime_mono p h ht_hi)⟩
              exact ⟨hq_ge_s, hq_rg, by linarith⟩
          · -- Must fail `DevAccOk`!
            unfold DevAccOk at hacc; push Not at hacc
            have hI_eq : Finset.Ico (b + 1 - win) (b + 1 - win + win)
                = Finset.Icc (b + 1 - win) b := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
            have hW_cov : Finset.Ico (b + 1 - win) (b + 1 - win + win)
                ⊆ ((Finset.Ico (b + 1 - win) (b + 1 - win + win)).filter fun j =>
                    tBase p j + δ_acc < prePause p j)
                  ∪ ((Finset.Icc (b + 1 - win) b).filter fun j =>
                    0 < backlog X (tBase p j + δ_acc)) := fun j hj => by
              rw [Finset.mem_union]
              by_cases hcb : tBase p j + δ_acc < prePause p j
              · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hcb⟩)
              · right; rw [← hI_eq]; refine Finset.mem_filter.mpr ⟨hj, ?_⟩
                have hcb_le : prePause p j ≤ tBase p j + δ_acc := not_lt.mp hcb
                have hm := handledAt_mono (dw_hostPaused_tame p h) (dw_hostPaused_mono p h) hcb_le
                have hj_icc := Finset.mem_Icc.mp (hI_eq ▸ hj)
                have hgt := hacc j hj_icc.1 hj_icc.2
                dsimp only [tcb, δ_acc, X] at hm hgt ⊢; unfold handledAt at hm hgt; linarith
            have hsum_card : (win : ℝ)
                ≤ (((Finset.Ico (b + 1 - win) (b + 1 - win + win)).filter fun j =>
                    tBase p j + δ_acc < prePause p j).card : ℝ)
                  + (((Finset.Icc (b + 1 - win) b).filter fun j =>
                    0 < backlog X (tBase p j + δ_acc)).card : ℝ) := by
              have hnat : win
                  ≤ ((Finset.Ico (b + 1 - win) (b + 1 - win + win)).filter fun j =>
                      tBase p j + δ_acc < prePause p j).card
                    + ((Finset.Icc (b + 1 - win) b).filter fun j =>
                      0 < backlog X (tBase p j + δ_acc)).card := by
                calc win = (Finset.Ico (b + 1 - win) (b + 1 - win + win)).card := by
                      rw [Nat.card_Ico, Nat.add_sub_cancel_left]
                  _ ≤ _ := (Finset.card_le_card hW_cov).trans (Finset.card_union_le _ _)
              exact_mod_cast hnat
            by_cases hhp_big : ap.ρ_acc * (win : ℝ)
                ≤ (((Finset.Icc (b + 1 - win) b).filter fun j =>
                    0 < backlog X (tBase p j + δ_acc)).card : ℝ)
            · simp only [Finset.mem_union]
              exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hbr, hhp_big⟩)))
            · simp only [Finset.mem_union]
              exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr
                ⟨hbr, hwm, hrg, by linarith⟩))))
        · simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hbr, hwm, hrg⟩)))))
    have hwarm_le : B_warm.card ≤ 2 * win + ap.s_skip := by
      have hsub : B_warm ⊆ Finset.range (2 * win + ap.s_skip) := fun b hb =>
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hb).2; omega)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have hhpAcc_le : (B_hpAcc.card : ℝ)
        ≤ (1 / ap.ρ_acc)
          * (((Finset.range N_b).filter fun j => 0 < backlog X (tBase p j + δ_acc)).card : ℝ) := by
      have hfub := card_sliding_heavy_le (fun j => 0 < backlog X (tBase p j + δ_acc)) win N_b
        (mul_pos hv.ρ_acc_pos hwin_pos)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hv.ρ_acc_pos]
      have hmul : (ap.ρ_acc * (win : ℝ)) * (B_hpAcc.card : ℝ)
          ≤ (win : ℝ) * (((Finset.range N_b).filter fun j =>
              0 < backlog X (tBase p j + δ_acc)).card : ℝ) := hfub
      nlinarith
    have hhpRef_le : (B_hpRef.card : ℝ)
        ≤ ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
          * (((Finset.range N_b).filter fun i =>
              ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ) := by
      have hfub := card_sliding_heavy_le (fun i => ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref))
        (2 * win) N_b (mul_pos hv.ρ_ref_pos hLwin_r)
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hv.ρ_ref_pos hLwin_r)]
      push_cast at hfub; linarith
    have hind_le : ∀ (S : ℕ → Set (UnifiedSpace H R)) [DecidablePred fun b => p ∈ S b],
        ((((Finset.range N_b).filter fun b => p ∈ S b).card : ℕ) : ℝ≥0∞)
          ≤ ∑ b ∈ Finset.range N_b, Set.indicator (Tm S b) 1 p := fun S _ => by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hcond : p ∈ S b
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (S b) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    have hcard_un : ((Finset.range N_b).filter fun b =>
          ¬ DevWindowGood dep x tBase tcb win D ap p b).card
        ≤ B_warm.card + B_reg.card + B_cbAcc.card + B_hpAcc.card + B_cbRef.card + B_hpRef.card := by
      calc _ ≤ (B_warm ∪ B_reg ∪ B_cbAcc ∪ B_hpAcc ∪ B_cbRef ∪ B_hpRef).card :=
            Finset.card_le_card hcov
        _ ≤ _ := by
            have u1 := Finset.card_union_le (B_warm ∪ B_reg ∪ B_cbAcc ∪ B_hpAcc ∪ B_cbRef) B_hpRef
            have u2 := Finset.card_union_le (B_warm ∪ B_reg ∪ B_cbAcc ∪ B_hpAcc) B_cbRef
            have u3 := Finset.card_union_le (B_warm ∪ B_reg ∪ B_cbAcc) B_hpAcc
            have u4 := Finset.card_union_le (B_warm ∪ B_reg) B_cbAcc
            have u5 := Finset.card_union_le B_warm B_reg
            omega
    have hhpAcc_e : (B_hpAcc.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (1 / ap.ρ_acc)
          * ((((Finset.range N_b).filter fun j =>
              0 < backlog X (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hhpAcc_le
    have hhpRef_e : (B_hpRef.card : ℝ≥0∞)
        ≤ ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
          * ((((Finset.range N_b).filter fun i =>
              ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hhpRef_le
    have hwarm_e : (B_warm.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]; exact_mod_cast hwarm_le
    calc ((((Finset.range N_b).filter _).card : ℕ) : ℝ≥0∞)
        ≤ ((B_warm.card + B_reg.card + B_cbAcc.card + B_hpAcc.card
            + B_cbRef.card + B_hpRef.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard_un
      _ = (B_warm.card : ℝ≥0∞) + (B_reg.card : ℝ≥0∞) + (B_cbAcc.card : ℝ≥0∞)
            + (B_cbRef.card : ℝ≥0∞) + (B_hpAcc.card : ℝ≥0∞) + (B_hpRef.card : ℝ≥0∞) := by
          push_cast; ac_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hwarm_e (hind_le S_reg))
          (hind_le S_cbAcc)) (hind_le S_cbRef)) hhpAcc_e) hhpRef_e
  -- Integrate each of the 5 terms!
  have hsum_ind : ∀ (S : ℕ → Set (UnifiedSpace H R)),
      ∫⁻ p : UnifiedSpace H R, (∑ b ∈ Finset.range N_b, Set.indicator (Tm S b) 1 p) ∂unifiedMeasure
        = ∑ b ∈ Finset.range N_b, unifiedMeasure (S b) := fun S => by
    rw [lintegral_finsetSum (Finset.range N_b) (f := fun b => Set.indicator (Tm S b) 1) fun b _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (S b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (S b)),
      measure_toMeasurable]
  set L_reg := Real.exp maxClockLogRate * (((2 * win + ap.s_skip - 1 : ℕ) : ℝ) * D)
  have hreg_bd : ∑ b ∈ Finset.range N_b, unifiedMeasure (S_reg b)
      ≤ ENNReal.ofReal ((N_b : ℝ) * (fpGaussTail ap.z_cb * (1 + fpHostSwRateMean * L_reg))) := by
    calc ∑ b ∈ Finset.range N_b, unifiedMeasure (S_reg b)
        ≤ ∑ _b ∈ Finset.range N_b,
            ENNReal.ofReal (fpGaussTail ap.z_cb * (1 + fpHostSwRateMean * L_reg)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hwm : 2 * win + ap.s_skip ≤ b + 1
          · let lo := b + 1 - 2 * win - ap.s_skip
            have hle_n : lo ≤ b := by omega
            have hsub_r : (b : ℝ) - (lo : ℝ) = ((2 * win + ap.s_skip - 1 : ℕ) : ℝ) := by
              have : lo + (2 * win + ap.s_skip - 1) = b := by dsimp only [lo]; omega
              have hr : (lo : ℝ) + ((2 * win + ap.s_skip - 1 : ℕ) : ℝ) = (b : ℝ) := by
                exact_mod_cast this
              linarith
            have hcnt := unified_hostRegime_badDevScale_lintegral_le dep x ap.z_cb
              (t₀ := fun p => tBase p lo) (t₁ := fun p => tBase p b) (L := L_reg) (by positivity)
              (fun p => by
                have hst := (htBase_step p hle_n).1
                have hnn : 0 ≤ Real.exp (-maxClockLogRate) * (((b : ℝ) - (lo : ℝ)) * D) :=
                  mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr
                    (by exact_mod_cast hle_n)) hv.D_pos.le)
                linarith)
              (fun p => by have hst := (htBase_step p hle_n).2; rwa [hsub_r] at hst)
              (htBase_cd lo)
            have hmarkov : unifiedMeasure (S_reg b)
                ≤ ∫⁻ p : UnifiedSpace H R,
                    (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p lo))
                        (PathSample.hostRegime (extractHyper p.1) h (tBase p b))).filter fun m =>
                      ap.z_cb * Real.sqrt (41 / 100) < (1 / 2) * p.1 (.xiHostOs h)
                        + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞) ∂unifiedMeasure := by
              have hle_ind : ∀ p : UnifiedSpace H R,
                  Set.indicator (S_reg b) (1 : UnifiedSpace H R → ℝ≥0∞) p
                  ≤ (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p lo))
                        (PathSample.hostRegime (extractHyper p.1) h (tBase p b))).filter fun m =>
                      ap.z_cb * Real.sqrt (41 / 100) < (1 / 2) * p.1 (.xiHostOs h)
                        + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞) := fun p => by
                by_cases hp : p ∈ S_reg b
                · rw [Set.indicator_of_mem hp]
                  have hng := hp.2; dsimp only [DevRegGood] at hng; push Not at hng
                  obtain ⟨m, hm_in, hgt⟩ := hng
                  exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr
                    ⟨hm_in, hgt⟩⟩)
                · rw [Set.indicator_of_notMem hp]; exact zero_le
              calc unifiedMeasure (S_reg b)
                  = ∫⁻ _p in S_reg b, (1 : ℝ≥0∞) ∂unifiedMeasure := by
                      rw [setLIntegral_const, one_mul]
                _ ≤ ∫⁻ p in S_reg b,
                      (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p lo))
                          (PathSample.hostRegime (extractHyper p.1) h (tBase p b))).filter fun m =>
                        ap.z_cb * Real.sqrt (41 / 100) < (1 / 2) * p.1 (.xiHostOs h)
                          + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
                        ∂unifiedMeasure := by
                    -- Note: `S_reg b` is measurable, or even simpler, `1 ≤ card` on `S_reg b`!
                    have hSm : MeasurableSet (S_reg b) := by
                      -- Use `setLIntegral_const` via `toMeasurable`? Wait: `S_reg b` IS measurable!
                      have hm0 := fp_measurable_hostRegime h (htBase_m lo)
                      have hm1 := fp_measurable_hostRegime h (htBase_m b)
                      have heq : S_reg b = ⋃ m : ℤ,
                          {p | 2 * win + ap.s_skip ≤ b + 1
                            ∧ PathSample.hostRegime (extractHyper p.1) h (tBase p lo) ≤ m
                            ∧ m ≤ PathSample.hostRegime (extractHyper p.1) h (tBase p b)
                            ∧ ap.z_cb * Real.sqrt (41 / 100) < (1 / 2) * p.1 (.xiHostOs h)
                              + (2 / 5) * p.1 (.devRegimeParam x 0 m)} := by
                        ext p; simp only [S_reg, DevRegGood, Set.mem_iUnion,
                          Finset.mem_Icc, not_forall, not_le]
                        constructor
                        · rintro ⟨h1, m, ⟨h2, h3⟩, h4⟩; exact ⟨m, h1, h2, h3, h4⟩
                        · rintro ⟨m, h1, h2, h3, h4⟩; exact ⟨h1, m, ⟨h2, h3⟩, h4⟩
                      rw [heq]; refine MeasurableSet.iUnion fun m => ?_
                      have hs0 : MeasurableSet {p : UnifiedSpace H R | 2 * win + ap.s_skip ≤ b + 1}
                          := MeasurableSet.const _
                      have hs1 : MeasurableSet {p : UnifiedSpace H R |
                          PathSample.hostRegime (extractHyper p.1) h (tBase p lo) ≤ m} :=
                        measurableSet_le hm0 measurable_const
                      have hs2 : MeasurableSet {p : UnifiedSpace H R |
                          m ≤ PathSample.hostRegime (extractHyper p.1) h (tBase p b)} :=
                        measurableSet_le measurable_const hm1
                      have hs3 : MeasurableSet {p : UnifiedSpace H R |
                          ap.z_cb * Real.sqrt (41 / 100) < (1 / 2) * p.1 (.xiHostOs h)
                            + (2 / 5) * p.1 (.devRegimeParam x 0 m)} :=
                        measurableSet_lt measurable_const ((measurable_const.mul
                          ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp
                            measurable_fst)).add (measurable_const.mul
                          ((measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)
                            ).comp measurable_fst)))
                      exact hs0.inter (hs1.inter (hs2.inter hs3))
                    refine setLIntegral_mono' hSm fun p hp => ?_
                    have := hle_ind p; rwa [Set.indicator_of_mem hp] at this
                _ ≤ _ := (lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ _)
            exact hmarkov.trans hcnt
          · have hemp : S_reg b = ∅ := by ext p; simp [S_reg, hwm]
            rw [hemp, measure_empty]; exact zero_le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hcbAcc_bd : ∑ b ∈ Finset.range N_b, unifiedMeasure (S_cbAcc b)
      ≤ ENNReal.ofReal ((N_b : ℝ) * devCbSubWinFailProb c_cap D δ_acc ap.s_skip win ap.t_acc
          ((1 - ap.ρ_acc) * (win : ℝ))) := by
    calc ∑ b ∈ Finset.range N_b, unifiedMeasure (S_cbAcc b)
        ≤ ∑ _b ∈ Finset.range N_b, ENNReal.ofReal (devCbSubWinFailProb c_cap D δ_acc ap.s_skip win
            ap.t_acc ((1 - ap.ρ_acc) * (win : ℝ))) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hwm : 2 * win + ap.s_skip ≤ b + 1
          · have hsub : S_cbAcc b ⊆ {p : UnifiedSpace H R |
                (∀ m ∈ Finset.Icc
                    (PathSample.hostRegime (extractHyper p.1) h (tBase p (b + 1 - win - ap.s_skip)))
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p (b + 1 - win + win - 1))),
                  (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                    ≤ ap.z_cb * Real.sqrt (41 / 100))
                ∧ (1 - ap.ρ_acc) * (win : ℝ) ≤ (((Finset.Ico (b + 1 - win)
                    (b + 1 - win + win)).filter fun j =>
                      tBase p j + δ_acc < prePause p j).card : ℝ)} := by
              intro p ⟨_, hrg, hcnt⟩
              refine ⟨fun m hm => hrg m (Finset.mem_Icc.mpr ?_), hcnt⟩
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              have hlo_n : b + 1 - 2 * win - ap.s_skip ≤ b + 1 - win - ap.s_skip := by omega
              have hhi_eq : b + 1 - win + win - 1 = b := by omega
              have ht_lo : tBase p (b + 1 - 2 * win - ap.s_skip)
                  ≤ tBase p (b + 1 - win - ap.s_skip) := by
                have hst := (htBase_step p hlo_n).1
                have hnn : 0 ≤ Real.exp (-maxClockLogRate)
                    * ((((b + 1 - win - ap.s_skip : ℕ) : ℝ)
                        - ((b + 1 - 2 * win - ap.s_skip : ℕ) : ℝ)) * D) :=
                  mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr
                    (by exact_mod_cast hlo_n)) hv.D_pos.le)
                linarith
              rw [hhi_eq] at hm2
              exact ⟨(dw_hostRegime_mono p h ht_lo).trans hm1, hm2⟩
            exact (measure_mono hsub).trans (unified_devCb_subWin_fail_prob_le dep x hv.D_pos hδacc
              hv.t_acc_pos hv.t_acc_lt htBase_m (fun p {_ _} hik => (htBase_step p hik).1)
              htBase_noG htBase_noExp (by omega) hv.win_pos)
          · have hemp : S_cbAcc b = ∅ := by ext p; simp [S_cbAcc, hwm]
            rw [hemp, measure_empty]; exact zero_le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hcbRefQ_bd : ∀ q : ℕ, unifiedMeasure (S_cbRefQ q)
      ≤ ENNReal.ofReal (devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
          ((1 - ap.ρ_ref) * (L_win : ℝ))) := fun q => by
    by_cases hqs : ap.s_skip ≤ q * ap.L_step
    · have hsub : S_cbRefQ q ⊆ {p : UnifiedSpace H R |
          (∀ m ∈ Finset.Icc
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step - ap.s_skip)))
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step + L_win - 1))),
            (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
              ≤ ap.z_cb * Real.sqrt (41 / 100))
          ∧ (1 - ap.ρ_ref) * (L_win : ℝ) ≤ (((Finset.Ico (q * ap.L_step)
              (q * ap.L_step + L_win)).filter fun i =>
                tBase p i + ap.δ_ref < prePause p i).card : ℝ)} := fun _ hp => ⟨hp.2.1, hp.2.2⟩
      exact (measure_mono hsub).trans (unified_devCb_subWin_fail_prob_le dep x hv.D_pos hv.δ_ref_pos
        hv.t_ref_pos hv.t_ref_lt htBase_m (fun p {_ _} hik => (htBase_step p hik).1)
        htBase_noG htBase_noExp hqs hLwin_pos)
    · have hemp : S_cbRefQ q = ∅ := by ext p; simp [S_cbRefQ, hqs]
      rw [hemp, measure_empty]; exact zero_le
  have hcbRef_bd : ∑ b ∈ Finset.range N_b, unifiedMeasure (S_cbRef b)
      ≤ ENNReal.ofReal ((N_b : ℝ) * (((win / ap.L_step + 2 : ℕ) : ℝ)
          * devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
              ((1 - ap.ρ_ref) * (L_win : ℝ)))) := by
    set pQ := devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
      ((1 - ap.ρ_ref) * (L_win : ℝ))
    have hpQ_nn : 0 ≤ pQ := devCbSubWinFailProb_nonneg hv.D_pos hv.δ_ref_pos _ _ _ _
    calc ∑ b ∈ Finset.range N_b, unifiedMeasure (S_cbRef b)
        ≤ ∑ _b ∈ Finset.range N_b, ENNReal.ofReal (((win / ap.L_step + 2 : ℕ) : ℝ) * pQ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hwm : 2 * win + ap.s_skip ≤ b + 1
          · set Q := Finset.Icc ((b + 1 - 2 * win) / ap.L_step + 1) ((b - win) / ap.L_step + 1)
            have hsub : S_cbRef b ⊆ ⋃ q ∈ Q, S_cbRefQ q := fun p hp => by
              obtain ⟨_, q, hq, hpq⟩ := hp; exact Set.mem_iUnion₂.mpr ⟨q, hq, hpq⟩
            have hQ_card : Q.card ≤ win / ap.L_step + 2 := by
              rw [Nat.card_Icc]
              have hn : b - win ≤ (b + 1 - 2 * win) + win := by omega
              have hdiv1 : (b - win) / ap.L_step ≤ ((b + 1 - 2 * win) + win) / ap.L_step :=
                Nat.div_le_div_right hn
              have hdiv2 : ((b + 1 - 2 * win) + win) / ap.L_step
                  ≤ (b + 1 - 2 * win) / ap.L_step + win / ap.L_step + 1 := by
                have h1 := Nat.div_add_mod (b + 1 - 2 * win) ap.L_step
                have h2 := Nat.div_add_mod win ap.L_step
                have hm1 := Nat.mod_lt (b + 1 - 2 * win) hv.L_step_pos
                have hm2 := Nat.mod_lt win hv.L_step_pos
                have hlt : (b + 1 - 2 * win) + win
                    < ((b + 1 - 2 * win) / ap.L_step + win / ap.L_step + 2) * ap.L_step := by
                  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm _ ap.L_step,
                    Nat.mul_comm (win / ap.L_step) ap.L_step]; omega
                have hlt2 : ((b + 1 - 2 * win) + win) / ap.L_step
                    < (b + 1 - 2 * win) / ap.L_step + win / ap.L_step + 2 :=
                  (Nat.div_lt_iff_lt_mul hv.L_step_pos).mpr hlt
                omega
              have hlo_le : (b + 1 - 2 * win) / ap.L_step ≤ (b - win) / ap.L_step :=
                Nat.div_le_div_right (by omega)
              omega
            calc unifiedMeasure (S_cbRef b)
                ≤ ∑ q ∈ Q, unifiedMeasure (S_cbRefQ q) :=
                  (measure_mono hsub).trans (measure_biUnion_finset_le Q S_cbRefQ)
              _ ≤ ∑ _q ∈ Q, ENNReal.ofReal pQ := Finset.sum_le_sum fun q _ => hcbRefQ_bd q
              _ = (Q.card : ℝ≥0∞) * ENNReal.ofReal pQ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((win / ap.L_step + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal pQ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hQ_card) zero_le
              _ = ENNReal.ofReal (((win / ap.L_step + 2 : ℕ) : ℝ) * pQ) := by
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          · have hemp : S_cbRef b = ∅ := by ext p; simp [S_cbRef, hwm]
            rw [hemp, measure_empty]; exact zero_le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hcombo := unified_hostPaused_combo_lintegral_le h hv.D_pos hδacc.le hv.δ_ref_pos.le
    hv.P_ref_pos (by positivity : 0 ≤ 1 / ap.ρ_acc)
    (by positivity : 0 ≤ (2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
    htBase_m htBase_cd htBase_step hf₀_m hf₀_ge N_b
  -- Measurability of the finite indicator sums so `lintegral_add_left` works cleanly!
  have hm_sum : ∀ (S : ℕ → Set (UnifiedSpace H R)), Measurable fun p : UnifiedSpace H R =>
      ∑ b ∈ Finset.range N_b, Set.indicator (Tm S b) (1 : UnifiedSpace H R → ℝ≥0∞) p := fun S =>
    Finset.measurable_sum _ fun b _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (S b))
  have hpt_grp : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b =>
        ¬ DevWindowGood dep x tBase tcb win D ap p b).card : ℕ) : ℝ≥0∞)
      ≤ (ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
          + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_reg b) 1 p)
          + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbAcc b) 1 p)
          + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbRef b) 1 p))
        + (ENNReal.ofReal (1 / ap.ρ_acc)
            * ((((Finset.range N_b).filter fun j =>
                0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                  (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
          + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
            * ((((Finset.range N_b).filter fun i =>
                ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                  (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)) := fun p => by
    have h1 := hpt p; rwa [add_assoc] at h1
  have hrnn := fpHostPausedRate_nonneg
  have hlnn := fpHostPausedLoad_nonneg
  have hgt := fpGaussTail_nonneg ap.z_cb
  have hsw := fpHostSwRateMean_nonneg
  have hcb1 := devCbSubWinFailProb_nonneg (c_cap := c_cap) hv.D_pos hδacc ap.s_skip win ap.t_acc
    ((1 - ap.ρ_acc) * (win : ℝ))
  have hcb2 := devCbSubWinFailProb_nonneg (c_cap := c_cap) hv.D_pos hv.δ_ref_pos ap.s_skip L_win
    ap.t_ref ((1 - ap.ρ_ref) * (L_win : ℝ))
  have hm_w : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm S_reg b) 1 p :=
    measurable_const.add (hm_sum S_reg)
  have hm_wa : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm S_reg b) 1 p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbAcc b) 1 p :=
    hm_w.add (hm_sum S_cbAcc)
  have hm_war : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm S_reg b) 1 p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbAcc b) 1 p
        + ∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbRef b) 1 p :=
    hm_wa.add (hm_sum S_cbRef)
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, ((ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
            + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_reg b) 1 p)
            + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbAcc b) 1 p)
            + (∑ b ∈ Finset.range N_b, Set.indicator (Tm S_cbRef b) 1 p))
          + (ENNReal.ofReal (1 / ap.ρ_acc)
              * ((((Finset.range N_b).filter fun j =>
                  0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
            + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun i =>
                  ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)))
          ∂unifiedMeasure := lintegral_mono hpt_grp
    _ = (ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
          + ∑ b ∈ Finset.range N_b, unifiedMeasure (S_reg b)
          + ∑ b ∈ Finset.range N_b, unifiedMeasure (S_cbAcc b)
          + ∑ b ∈ Finset.range N_b, unifiedMeasure (S_cbRef b))
        + ∫⁻ p, (ENNReal.ofReal (1 / ap.ρ_acc)
              * ((((Finset.range N_b).filter fun j =>
                  0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
            + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun i =>
                  ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)) ∂unifiedMeasure := by
        rw [lintegral_add_left hm_war, lintegral_add_left hm_wa, lintegral_add_left hm_w,
          lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one,
          hsum_ind S_reg, hsum_ind S_cbAcc, hsum_ind S_cbRef]
    _ ≤ (ENNReal.ofReal ((2 * win + ap.s_skip : ℕ) : ℝ)
          + ENNReal.ofReal ((N_b : ℝ) * (fpGaussTail ap.z_cb * (1 + fpHostSwRateMean * L_reg)))
          + ENNReal.ofReal ((N_b : ℝ) * devCbSubWinFailProb c_cap D δ_acc ap.s_skip win ap.t_acc
              ((1 - ap.ρ_acc) * (win : ℝ)))
          + ENNReal.ofReal ((N_b : ℝ) * (((win / ap.L_step + 2 : ℕ) : ℝ)
              * devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
                  ((1 - ap.ρ_ref) * (L_win : ℝ)))))
        + (ENNReal.ofReal (1 / ap.ρ_acc)
            * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
          + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
            * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
          + ENNReal.ofReal ((1 / ap.ρ_acc)
                * (1 + (N_b : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D)))
              + ((1 / ap.ρ_acc) / D_eff + ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ))) / s_ref)
                * (fpHostPausedLoad
                    * (Real.exp maxClockLogRate * ((N_b : ℝ) * D)
                        + max δ_acc (ap.δ_ref + s_ref))))) :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl hreg_bd) hcbAcc_bd) hcbRef_bd) hcombo
    _ = _ := by
        set I1 := ENNReal.ofReal (1 / ap.ρ_acc)
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        set I2 := ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        have hΔnn : 0 ≤ max δ_acc (ap.δ_ref + s_ref) := le_trans hδacc.le (le_max_left _ _)
        have hrearr : ∀ a b c d e : ℝ≥0∞, (a + b + c + d) + (I1 + I2 + e)
            = I1 + I2 + (a + b + c + d + e) := fun a b c d e => by ac_rfl
        rw [hrearr,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; unfold devWinBadRate devWinBadConst
        dsimp only [D_eff, δ_acc, s_ref, L_win, L_reg, c_cap]; ring

open Classical in
/-- **Master full-prior device-window exit-count bound (`unified_devWindow_exit_lintegral_le`):**
bounds `E[#{b < N_b | 0 < b ∧ ¬ DevWindowGood (b - 1) ∧ DevWindowGood b}]` symbolically in
`(win, D, ap)` plus two measurable `o(N_b)` initial-backlog terms! -/
theorem unified_devWindow_exit_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {win : ℕ} {D : ℝ} {ap : DevWinAnalysisParams} (hv : DevWinAnalysisValid ap win D)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x)) (tBase p 0) ≤ f₀ p)
    (N_b : ℕ) :
    let h := PathSample.devHost dep x
    let D_eff := D * Real.exp (-maxClockLogRate)
    let s_ref := min ap.P_ref D_eff
    let L_win := win - ap.L_step
    let prePause : UnifiedSpace H R → ℕ → Time := fun p b =>
      StreamingWorld.fifoMax (fun b' => tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b
    let tcb : UnifiedSpace H R → ℕ → Time := fun p b =>
      handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (prePause p b)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b
          ∧ ¬ DevWindowGood dep x tBase tcb win D ap p (b - 1)
          ∧ DevWindowGood dep x tBase tcb win D ap p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
          * (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devWinExitRate ap win D + devWinExitConst ap win D) := by
  intro h D_eff s_ref L_win prePause tcb
  set δ_acc := (D / 2) * Real.exp (-maxClockLogRate)
  set c_cap := devScaleCap ap.z_cb
  have hDp : 0 < D := hv.D_pos
  have hρa : 0 < ap.ρ_acc := hv.ρ_acc_pos
  have hρr : 0 < ap.ρ_ref := hv.ρ_ref_pos
  have hδr : 0 < ap.δ_ref := hv.δ_ref_pos
  have hPr : 0 < ap.P_ref := hv.P_ref_pos
  have hDeff : 0 < D_eff := mul_pos hv.D_pos (Real.exp_pos _)
  have hδacc : 0 < δ_acc := mul_pos (half_pos hv.D_pos) (Real.exp_pos _)
  have hsref : 0 < s_ref := lt_min hv.P_ref_pos hDeff
  have hLwin_pos : 0 < L_win := Nat.sub_pos_of_lt hv.L_step_lt_win
  have hLwin_r : (0 : ℝ) < (L_win : ℝ) := Nat.cast_pos.mpr hLwin_pos
  have hLstep_r : (0 : ℝ) < (ap.L_step : ℝ) := Nat.cast_pos.mpr hv.L_step_pos
  have htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b := fun b m θ₁ θ₂ ω hne =>
    htBase_cd b (θ₁, ω) (θ₂, ω)
      (fun c hc => hne c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢)) (fun _ _ => rfl)
  have htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b := fun b b' θ ω₁ ω₂ hne =>
    htBase_cd b (θ, ω₁) (θ, ω₂) (fun _ _ => rfl)
      (fun d hd => hne d (by cases d <;> simp [isClockDevDynCoord] at hd ⊢))
  -- Sub-window callback-bad events on grid `q < N_b / L_step + 1`.
  let Q_cbAcc : ℕ → Set (UnifiedSpace H R) := fun q =>
    {p | ap.s_skip ≤ q * ap.L_step
      ∧ (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step - ap.s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step + L_win - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ ap.z_cb * Real.sqrt (41 / 100))
      ∧ (1 - ap.ρ_acc) * (L_win : ℝ) ≤ (((Finset.Ico (q * ap.L_step)
          (q * ap.L_step + L_win)).filter fun j => tBase p j + δ_acc < prePause p j).card : ℝ)}
  let Q_cbRef : ℕ → Set (UnifiedSpace H R) := fun q =>
    {p | ap.s_skip ≤ q * ap.L_step
      ∧ (∀ m ∈ Finset.Icc
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step - ap.s_skip)))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p (q * ap.L_step + L_win - 1))),
          (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
            ≤ ap.z_cb * Real.sqrt (41 / 100))
      ∧ (1 - ap.ρ_ref) * (L_win : ℝ) ≤ (((Finset.Ico (q * ap.L_step)
          (q * ap.L_step + L_win)).filter fun i => tBase p i + ap.δ_ref < prePause p i).card : ℝ)}
  let Tm : (ℕ → Set (UnifiedSpace H R)) → ℕ → Set (UnifiedSpace H R) :=
    fun S q => toMeasurable unifiedMeasure (S q)
  let N_q := N_b / ap.L_step + 1
  -- Measurable bad-regime count across `[tBase 0, tBase N_b]`.
  let Rbad : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p 0))
        (PathSample.hostRegime (extractHyper p.1) h (tBase p N_b))).filter fun m =>
      ap.z_cb * Real.sqrt (41 / 100)
        < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
  have hm_Rbad : Measurable Rbad := by
    have hm0 := fp_measurable_hostRegime h (htBase_m 0)
    have hm1 := fp_measurable_hostRegime h (htBase_m N_b)
    let Sm : ℤ → Set (UnifiedSpace H R) := fun m =>
      {q : UnifiedSpace H R |
        PathSample.hostRegime (extractHyper q.1) h (tBase q 0) ≤ m
        ∧ m ≤ PathSample.hostRegime (extractHyper q.1) h (tBase q N_b)
        ∧ ap.z_cb * Real.sqrt (41 / 100)
          < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)}
    have heq : Rbad = fun p => ⨆ s : Finset ℤ,
        ∑ m ∈ s, Set.indicator (Sm m) (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      funext p; rw [← tsum_eq_iSup_sum]; dsimp only [Rbad]
      rw [tsum_eq_sum (s := Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p 0))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p N_b)))
        (fun m hm => by
          rw [Set.indicator_of_notMem]
          intro hmem; exact hm (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩))]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      by_cases hgt : ap.z_cb * Real.sqrt (41 / 100)
          < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
      · rw [ite_eq_left hgt, Set.indicator_of_mem (show p ∈ Sm m from ⟨h1, h2, hgt⟩)]; simp
      · rw [ite_eq_right hgt, Set.indicator_of_notMem (show p ∉ Sm m from fun hc => hgt hc.2.2)]
        simp
    rw [heq]
    refine Measurable.iSup fun s => Finset.measurable_sum s fun m _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator ?_
    have hs1 : MeasurableSet {q : UnifiedSpace H R |
        PathSample.hostRegime (extractHyper q.1) h (tBase q 0) ≤ m} :=
      measurableSet_le hm0 measurable_const
    have hs2 : MeasurableSet {q : UnifiedSpace H R |
        m ≤ PathSample.hostRegime (extractHyper q.1) h (tBase q N_b)} :=
      measurableSet_le measurable_const hm1
    have hs3 : MeasurableSet {q : UnifiedSpace H R | ap.z_cb * Real.sqrt (41 / 100)
        < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)} :=
      measurableSet_lt measurable_const ((measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply
          (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)).comp measurable_fst)))
    exact hs1.inter (hs2.inter hs3)
  -- Pathwise exit decomposition!
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b =>
        0 < b
        ∧ ¬ DevWindowGood dep x tBase tcb win D ap p (b - 1)
        ∧ DevWindowGood dep x tBase tcb win D ap p b).card : ℕ) : ℝ≥0∞)
      ≤ (ENNReal.ofReal 1 + Rbad p
          + (∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbAcc q) 1 p)
          + (∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbRef q) 1 p))
        + (ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
            * ((((Finset.range N_b).filter fun j =>
                0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                  (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
          + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
            * ((((Finset.range N_b).filter fun i =>
                ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                  (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have ht_mono : Monotone (tBase p) := fun i k hik => by
      have hst := (htBase_step p hik).1
      have hnn : 0 ≤ Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hik))
          hv.D_pos.le)
      linarith
    have hhr_mono : Monotone (fun b => PathSample.hostRegime (extractHyper p.1) h (tBase p b)) :=
      fun _ _ hik => dw_hostRegime_mono p h (ht_mono hik)
    let E_warm := (Finset.range N_b).filter fun b =>
      0 < b ∧ b < 2 * win + ap.s_skip ∧ 2 * win + ap.s_skip ≤ b + 1
    let E_reg := (Finset.range N_b).filter fun b =>
      0 < b ∧ ¬ DevRegGood dep x tBase win ap.s_skip ap.z_cb p (b - 1)
        ∧ DevRegGood dep x tBase win ap.s_skip ap.z_cb p b
    let E_acc := (Finset.range N_b).filter fun b =>
      0 < b ∧ 2 * win + ap.s_skip ≤ b
        ∧ DevRegGood dep x tBase win ap.s_skip ap.z_cb p (b - 1)
        ∧ ¬ DevAccOk tBase tcb win D p (b - 1)
        ∧ DevAccOk tBase tcb win D p b
    let E_ref := (Finset.range N_b).filter fun b =>
      0 < b ∧ 2 * win + ap.s_skip ≤ b
        ∧ DevRegGood dep x tBase win ap.s_skip ap.z_cb p (b - 1)
        ∧ ¬ DevRefOk tBase tcb win ap.deltaBase p (b - 1)
        ∧ DevRefOk tBase tcb win ap.deltaBase p b
    have hcov : ((Finset.range N_b).filter fun b =>
          0 < b
          ∧ ¬ DevWindowGood dep x tBase tcb win D ap p (b - 1)
          ∧ DevWindowGood dep x tBase tcb win D ap p b)
        ⊆ E_warm ∪ E_reg ∪ E_acc ∪ E_ref := by
      intro b hb
      obtain ⟨hbr, hb0, hng, hok⟩ := Finset.mem_filter.mp hb
      obtain ⟨hwm_b, hrg_b, hacc_b, href_b⟩ := hok
      by_cases hwm_p : 2 * win + ap.s_skip ≤ b
      · by_cases hrg_p : DevRegGood dep x tBase win ap.s_skip ap.z_cb p (b - 1)
        · by_cases hacc_p : DevAccOk tBase tcb win D p (b - 1)
          · have hnref_p : ¬ DevRefOk tBase tcb win ap.deltaBase p (b - 1) := fun hr =>
              hng ⟨by omega, hrg_p, hacc_p, hr⟩
            simp only [Finset.mem_union]
            exact Or.inr (Finset.mem_filter.mpr ⟨hbr, hb0, hwm_p, hrg_p, hnref_p, href_b⟩)
          · simp only [Finset.mem_union]
            exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hbr, hb0, hwm_p, hrg_p, hacc_p, hacc_b⟩))
        · simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hbr, hb0, hrg_p, hrg_b⟩)))
      · simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hbr, hb0, by omega, hwm_b⟩)))
    have hwarm_le : E_warm.card ≤ 1 := by
      have hsub : E_warm ⊆ {2 * win + ap.s_skip - 1} := fun b hb => by
        obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_singleton.mpr (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hreg_le : (E_reg.card : ℝ≥0∞) ≤ Rbad p := by
      have h1 := regGood_exit_card_le
        (m_lo := fun b => PathSample.hostRegime (extractHyper p.1) h
          (tBase p (b + 1 - 2 * win - ap.s_skip)))
        (m_hi := fun b => PathSample.hostRegime (extractHyper p.1) h (tBase p b))
        (Good := fun m => (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
          ≤ ap.z_cb * Real.sqrt (41 / 100))
        (fun i k hik => hhr_mono (by omega)) hhr_mono N_b
      have h0eq : 0 + 1 - 2 * win - ap.s_skip = 0 := by have := hv.win_pos; omega
      rw [h0eq] at h1
      have hfeq : ((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p 0))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p N_b))).filter fun m =>
              ¬ ((1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                ≤ ap.z_cb * Real.sqrt (41 / 100)))
          = ((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (tBase p 0))
            (PathSample.hostRegime (extractHyper p.1) h (tBase p N_b))).filter fun m =>
              ap.z_cb * Real.sqrt (41 / 100)
                < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)) := by
        ext m; simp [not_le]
      rw [hfeq] at h1
      have hEeq : E_reg = (Finset.range N_b).filter fun b =>
          0 < b
          ∧ ¬ (∀ m ∈ Finset.Icc
              (PathSample.hostRegime (extractHyper p.1) h
                (tBase p (b - 1 + 1 - 2 * win - ap.s_skip)))
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (b - 1))),
            (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
              ≤ ap.z_cb * Real.sqrt (41 / 100))
          ∧ (∀ m ∈ Finset.Icc
              (PathSample.hostRegime (extractHyper p.1) h (tBase p (b + 1 - 2 * win - ap.s_skip)))
              (PathSample.hostRegime (extractHyper p.1) h (tBase p b)),
            (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
              ≤ ap.z_cb * Real.sqrt (41 / 100)) := by
        ext b; dsimp only [E_reg]
        rw [@Finset.mem_filter, @Finset.mem_filter]; rfl
      rw [hEeq]; exact Nat.cast_le.mpr (by convert h1)
    -- `E_acc` bound via `disjoint_exit_grid_card_le` with `start b = b - win, W = win`!
    have hacc_le : (E_acc.card : ℝ)
        ≤ (1 / (ap.ρ_acc * (L_win : ℝ)))
            * (((Finset.range N_b).filter fun j => 0 < backlog X (tBase p j + δ_acc)).card : ℝ)
          + (((Finset.range N_q).filter fun q => p ∈ Q_cbAcc q).card : ℝ) := by
      refine disjoint_exit_grid_card_le (fun j => 0 < backlog X (tBase p j + δ_acc))
        (fun q => p ∈ Q_cbAcc q) (E := E_acc) (start := fun b => b - win) (W := win)
        hv.L_step_pos hv.L_step_lt_win hv.ρ_acc_pos
        (fun b hb => by
          obtain ⟨hbr, _, hwm, _, _, _⟩ := Finset.mem_filter.mp hb
          have := Finset.mem_range.mp hbr; omega)
        (fun b₁ hb₁ b₂ hb₂ hlt => by
          obtain ⟨_, _, hwm₁, _, hna₁, ha₁⟩ := Finset.mem_filter.mp hb₁
          obtain ⟨_, _, hwm₂, _, hna₂, _⟩ := Finset.mem_filter.mp hb₂
          obtain ⟨j₀, hj₀_lo, hj₀_hi, hj₀_ok⟩ := ha₁
          have hj₀_eq : j₀ = b₁ := by
            by_contra hne
            exact hna₁ ⟨j₀, by omega, by omega, hj₀_ok⟩
          rw [hj₀_eq] at hj₀_ok
          by_contra hge; push Not at hge
          exact hna₂ ⟨b₁, by omega, by omega, hj₀_ok⟩)
        (fun b hb => by
          obtain ⟨_, _, hwm, hrg, hna, _⟩ := Finset.mem_filter.mp hb
          intro q L_w
          have hU_sub : Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)
              ⊆ Finset.Ico (b - win) b := fun j hj => by
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            have hdiv := Nat.div_add_mod (b - win) ap.L_step
            have hmod := Nat.mod_lt (b - win) hv.L_step_pos
            have hq1 : b - win < q * ap.L_step := by
              dsimp only [q]; rw [Nat.add_mul, one_mul, Nat.mul_comm ((b - win) / ap.L_step)]
              omega
            have hq2 : q * ap.L_step ≤ b - win + ap.L_step := by
              dsimp only [q]; rw [Nat.add_mul, one_mul, Nat.mul_comm ((b - win) / ap.L_step)]
              omega
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hU_cov : Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)
              ⊆ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                  tBase p j + δ_acc < prePause p j)
                ∪ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                  0 < backlog X (tBase p j + δ_acc)) := fun j hj => by
            rw [Finset.mem_union]
            by_cases hcb : tBase p j + δ_acc < prePause p j
            · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hcb⟩)
            · right; refine Finset.mem_filter.mpr ⟨hj, ?_⟩
              have hcb_le : prePause p j ≤ tBase p j + δ_acc := not_lt.mp hcb
              have hm := handledAt_mono (dw_hostPaused_tame p h) (dw_hostPaused_mono p h) hcb_le
              have hj_in := Finset.mem_Ico.mp (hU_sub hj)
              unfold DevAccOk at hna; push Not at hna
              have hgt := hna j (by omega) (by omega)
              dsimp only [tcb, δ_acc, X] at hm hgt ⊢; unfold handledAt at hm hgt; linarith
          have hsum : (L_w : ℝ)
              ≤ (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                  tBase p j + δ_acc < prePause p j).card : ℝ)
                + (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                  0 < backlog X (tBase p j + δ_acc)).card : ℝ) := by
            have hnat : L_w
                ≤ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                    tBase p j + δ_acc < prePause p j).card
                  + ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                    0 < backlog X (tBase p j + δ_acc)).card := by
              calc L_w = (Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).card := by
                    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
                _ ≤ _ := (Finset.card_le_card hU_cov).trans (Finset.card_union_le _ _)
            exact_mod_cast hnat
          by_cases hhp : ap.ρ_acc * (L_w : ℝ)
              ≤ (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun j =>
                  0 < backlog X (tBase p j + δ_acc)).card : ℝ)
          · exact Or.inl hhp
          · right
            have hq_lo : b - win ≤ q * ap.L_step :=
              (Finset.mem_Ico.mp (hU_sub
                (show q * ap.L_step ∈ Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w) from
                  Finset.mem_Ico.mpr ⟨le_rfl, by have := hLwin_pos; omega⟩))).1
            have hq_hi : q * ap.L_step + L_w - 1 ≤ b - 1 := by
              have h1 := (Finset.mem_Ico.mp (hU_sub
                (show q * ap.L_step + L_w - 1 ∈ Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)
                  from Finset.mem_Ico.mpr ⟨by have := hLwin_pos; omega,
                    by have := hLwin_pos; omega⟩))).2
              omega
            refine ⟨by omega, fun m hm => hrg m (Finset.mem_Icc.mpr ?_), by linarith⟩
            obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
            exact ⟨(hhr_mono (by omega)).trans hm1, hm2.trans (hhr_mono (by omega))⟩)
    -- `E_ref` bound via `disjoint_exit_grid_card_le` with `start b = b - 2 * win, W = win`!
    have href_le : (E_ref.card : ℝ)
        ≤ (1 / (ap.ρ_ref * (L_win : ℝ)))
            * (((Finset.range N_b).filter fun i =>
                ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ)
          + (((Finset.range N_q).filter fun q => p ∈ Q_cbRef q).card : ℝ) := by
      have href_neg_win : ∀ b ∈ E_ref, ¬ DevRefWin tBase tcb win ap.deltaBase p (b - win) := by
        intro b hb
        obtain ⟨_, _, hwm, _, hnr, hr⟩ := Finset.mem_filter.mp hb
        unfold DevRefOk at hnr; push Not at hnr
        obtain ⟨j, hj1, hj2, hnj⟩ := hnr
        have hj_eq : j = b - win := by
          by_contra hne
          exact hnj (hr j (by omega) (by omega))
        rwa [← hj_eq]
      refine disjoint_exit_grid_card_le (fun i => ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref))
        (fun q => p ∈ Q_cbRef q) (E := E_ref) (start := fun b => b - 2 * win) (W := win)
        hv.L_step_pos hv.L_step_lt_win hv.ρ_ref_pos
        (fun b hb => by
          obtain ⟨hbr, _, hwm, _, _, _⟩ := Finset.mem_filter.mp hb
          have := Finset.mem_range.mp hbr; omega)
        (fun b₁ hb₁ b₂ hb₂ hlt => by
          obtain ⟨_, _, hwm₁, _, _, hr₁⟩ := Finset.mem_filter.mp hb₁
          obtain ⟨_, _, hwm₂, _, _, _⟩ := Finset.mem_filter.mp hb₂
          have hnw₁ := href_neg_win b₁ hb₁
          have hnw₂ := href_neg_win b₂ hb₂
          have hwin1 : DevRefWin tBase tcb win ap.deltaBase p (b₁ - win + 1) :=
            hr₁ (b₁ - win + 1) (by omega) (by omega)
          obtain ⟨i₁, hi₁_lo, hi₁_hi, hi₁_ok⟩ := hwin1
          have hi₁_eq : i₁ = b₁ - win + 1 := by
            by_contra hne
            exact hnw₁ ⟨i₁, by omega, by omega, hi₁_ok⟩
          subst hi₁_eq
          by_contra hge; push Not at hge
          exact hnw₂ ⟨b₁ - win + 1, by omega, by omega, hi₁_ok⟩)
        (fun b hb => by
          obtain ⟨_, _, hwm, hrg, _, _⟩ := Finset.mem_filter.mp hb
          have hnw := href_neg_win b hb
          intro q L_w
          have hU_sub : Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)
              ⊆ Finset.Ico (b - 2 * win) (b - win) := fun i hi => by
            obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
            have hdiv := Nat.div_add_mod (b - 2 * win) ap.L_step
            have hmod := Nat.mod_lt (b - 2 * win) hv.L_step_pos
            have hq1 : b - 2 * win < q * ap.L_step := by
              dsimp only [q]; rw [Nat.add_mul, one_mul, Nat.mul_comm ((b - 2 * win) / ap.L_step)]
              omega
            have hq2 : q * ap.L_step ≤ b - 2 * win + ap.L_step := by
              dsimp only [q]; rw [Nat.add_mul, one_mul, Nat.mul_comm ((b - 2 * win) / ap.L_step)]
              omega
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hU_cov : Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)
              ⊆ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                  tBase p i + ap.δ_ref < prePause p i)
                ∪ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                  ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)) := fun i hi => by
            rw [Finset.mem_union]
            by_cases hcb : tBase p i + ap.δ_ref < prePause p i
            · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hcb⟩)
            · right; refine Finset.mem_filter.mpr ⟨hi, ?_⟩
              have hcb_le : prePause p i ≤ tBase p i + ap.δ_ref := not_lt.mp hcb
              have hm := handledAt_mono (dw_hostPaused_tame p h) (dw_hostPaused_mono p h) hcb_le
              have hi_in := Finset.mem_Ico.mp (hU_sub hi)
              unfold DevRefWin at hnw; push Not at hnw
              have hgt := hnw i (by omega) (by omega)
              dsimp only [tcb, DevWinAnalysisParams.deltaBase] at hgt
              unfold handledAt at hm hgt; linarith
          have hsum : (L_w : ℝ)
              ≤ (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                  tBase p i + ap.δ_ref < prePause p i).card : ℝ)
                + (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                  ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ) := by
            have hnat : L_w
                ≤ ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                    tBase p i + ap.δ_ref < prePause p i).card
                  + ((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card := by
              calc L_w = (Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).card := by
                    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
                _ ≤ _ := (Finset.card_le_card hU_cov).trans (Finset.card_union_le _ _)
            exact_mod_cast hnat
          by_cases hhp : ap.ρ_ref * (L_w : ℝ)
              ≤ (((Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)).filter fun i =>
                  ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℝ)
          · exact Or.inl hhp
          · right
            have hq_lo : b - 2 * win ≤ q * ap.L_step :=
              (Finset.mem_Ico.mp (hU_sub
                (show q * ap.L_step ∈ Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w) from
                  Finset.mem_Ico.mpr ⟨le_rfl, by have := hLwin_pos; omega⟩))).1
            have hq_hi : q * ap.L_step + L_w - 1 ≤ b - 1 := by
              have h1 := (Finset.mem_Ico.mp (hU_sub
                (show q * ap.L_step + L_w - 1 ∈ Finset.Ico (q * ap.L_step) (q * ap.L_step + L_w)
                  from Finset.mem_Ico.mpr ⟨by have := hLwin_pos; omega,
                    by have := hLwin_pos; omega⟩))).2
              omega
            refine ⟨by omega, fun m hm => hrg m (Finset.mem_Icc.mpr ?_), by linarith⟩
            obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
            exact ⟨(hhr_mono (by omega)).trans hm1, hm2.trans (hhr_mono (by omega))⟩)
    have hind_q : ∀ (Q : ℕ → Set (UnifiedSpace H R)) [DecidablePred fun q => p ∈ Q q],
        ((((Finset.range N_q).filter fun q => p ∈ Q q).card : ℕ) : ℝ≥0∞)
          ≤ ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q q) 1 p := fun Q _ => by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hcond : p ∈ Q q
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (Q q) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    have hacc_e : (E_acc.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
            * ((((Finset.range N_b).filter fun j =>
                0 < backlog X (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
          + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbAcc q) 1 p := by
      have h1 : (E_acc.card : ℝ≥0∞)
          ≤ ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun j =>
                  0 < backlog X (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
            + ((((Finset.range N_q).filter fun q => p ∈ Q_cbAcc q).card : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hacc_le
      exact h1.trans (add_le_add le_rfl (hind_q Q_cbAcc))
    have href_e : (E_ref.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
            * ((((Finset.range N_b).filter fun i =>
                ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)
          + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbRef q) 1 p := by
      have h1 : (E_ref.card : ℝ≥0∞)
          ≤ ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun i =>
                  ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)
            + ((((Finset.range N_q).filter fun q => p ∈ Q_cbRef q).card : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal href_le
      exact h1.trans (add_le_add le_rfl (hind_q Q_cbRef))
    have hcard_un : ((Finset.range N_b).filter fun b =>
          0 < b
          ∧ ¬ DevWindowGood dep x tBase tcb win D ap p (b - 1)
          ∧ DevWindowGood dep x tBase tcb win D ap p b).card
        ≤ E_warm.card + E_reg.card + E_acc.card + E_ref.card := by
      calc _ ≤ (E_warm ∪ E_reg ∪ E_acc ∪ E_ref).card := Finset.card_le_card hcov
        _ ≤ _ := by
            have u1 := Finset.card_union_le (E_warm ∪ E_reg ∪ E_acc) E_ref
            have u2 := Finset.card_union_le (E_warm ∪ E_reg) E_acc
            have u3 := Finset.card_union_le E_warm E_reg
            omega
    have hwarm_e : (E_warm.card : ℝ≥0∞) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]; exact_mod_cast hwarm_le
    calc ((((Finset.range N_b).filter fun b =>
            0 < b
            ∧ ¬ DevWindowGood dep x tBase tcb win D ap p (b - 1)
            ∧ DevWindowGood dep x tBase tcb win D ap p b).card : ℕ) : ℝ≥0∞)
        ≤ ((E_warm.card + E_reg.card + E_acc.card + E_ref.card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hcard_un
      _ = (E_warm.card : ℝ≥0∞) + (E_reg.card : ℝ≥0∞) + (E_acc.card : ℝ≥0∞)
            + (E_ref.card : ℝ≥0∞) := by push_cast; rfl
      _ ≤ ENNReal.ofReal 1 + Rbad p
            + (ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
                * ((((Finset.range N_b).filter fun j =>
                    0 < backlog X (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
              + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbAcc q) 1 p)
            + (ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
                * ((((Finset.range N_b).filter fun i =>
                    ap.P_ref ≤ backlog X (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)
              + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbRef q) 1 p) :=
          add_le_add (add_le_add (add_le_add hwarm_e hreg_le) hacc_e) href_e
      _ = _ := by ac_rfl
  -- Integrate each term!
  have hsum_q : ∀ (Q : ℕ → Set (UnifiedSpace H R)),
      ∫⁻ p : UnifiedSpace H R, (∑ q ∈ Finset.range N_q, Set.indicator (Tm Q q) 1 p) ∂unifiedMeasure
        = ∑ q ∈ Finset.range N_q, unifiedMeasure (Q q) := fun Q => by
    rw [lintegral_finsetSum (Finset.range N_q) (f := fun q => Set.indicator (Tm Q q) 1) fun q _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (Q q))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (Q q)),
      measure_toMeasurable]
  have hNq_le : (N_q : ℝ) ≤ (N_b : ℝ) / (ap.L_step : ℝ) + 1 := by
    dsimp only [N_q]; push_cast
    have h1 : ((N_b / ap.L_step : ℕ) : ℝ) * (ap.L_step : ℝ) ≤ (N_b : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N_b ap.L_step
    have h2 : ((N_b / ap.L_step : ℕ) : ℝ) ≤ (N_b : ℝ) / (ap.L_step : ℝ) :=
      (le_div_iff₀ hLstep_r).mpr h1
    linarith
  have hRbad_int : ∫⁻ p : UnifiedSpace H R, Rbad p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpGaussTail ap.z_cb
          * (1 + fpHostSwRateMean * (Real.exp maxClockLogRate * ((N_b : ℝ) * D)))) :=
    unified_hostRegime_badDevScale_lintegral_le dep x ap.z_cb
      (t₀ := fun p => tBase p 0) (t₁ := fun p => tBase p N_b)
      (L := Real.exp maxClockLogRate * ((N_b : ℝ) * D)) (by positivity)
      (fun p => by
        have hst := (htBase_step p (Nat.zero_le N_b)).1
        rw [Nat.cast_zero, sub_zero] at hst
        have : 0 ≤ Real.exp (-maxClockLogRate) * ((N_b : ℝ) * D) := by positivity
        linarith)
      (fun p => by
        have hst := (htBase_step p (Nat.zero_le N_b)).2
        simp only [Nat.cast_zero, sub_zero] at hst; exact hst)
      (htBase_cd 0)
  have hqAcc_bd : ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbAcc q)
      ≤ ENNReal.ofReal (((N_b : ℝ) * (1 / (ap.L_step : ℝ)) + 1)
          * devCbSubWinFailProb c_cap D δ_acc ap.s_skip L_win ap.t_acc
              ((1 - ap.ρ_acc) * (L_win : ℝ))) := by
    set pA := devCbSubWinFailProb c_cap D δ_acc ap.s_skip L_win ap.t_acc
      ((1 - ap.ρ_acc) * (L_win : ℝ))
    have hpA_nn : 0 ≤ pA := devCbSubWinFailProb_nonneg hv.D_pos hδacc _ _ _ _
    calc ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbAcc q)
        ≤ ∑ _q ∈ Finset.range N_q, ENNReal.ofReal pA := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hqs : ap.s_skip ≤ q * ap.L_step
          · have hsub : Q_cbAcc q ⊆ {p |
                (∀ m ∈ Finset.Icc
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p (q * ap.L_step - ap.s_skip)))
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p (q * ap.L_step + L_win - 1))),
                  (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                    ≤ ap.z_cb * Real.sqrt (41 / 100))
                ∧ (1 - ap.ρ_acc) * (L_win : ℝ) ≤ (((Finset.Ico (q * ap.L_step)
                    (q * ap.L_step + L_win)).filter fun j =>
                      tBase p j + δ_acc < prePause p j).card : ℝ)} := fun _ hp => ⟨hp.2.1, hp.2.2⟩
            exact (measure_mono hsub).trans (unified_devCb_subWin_fail_prob_le dep x hv.D_pos hδacc
              hv.t_acc_pos hv.t_acc_lt htBase_m (fun p {_ _} hik => (htBase_step p hik).1)
              htBase_noG htBase_noExp hqs hLwin_pos)
          · have hemp : Q_cbAcc q = ∅ := by ext p; simp [Q_cbAcc, hqs]
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((N_q : ℝ) * pA) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_q)]
      _ ≤ ENNReal.ofReal (((N_b : ℝ) * (1 / (ap.L_step : ℝ)) + 1) * pA) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hpA_nn)
          rw [mul_one_div]; exact hNq_le
  have hqRef_bd : ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbRef q)
      ≤ ENNReal.ofReal (((N_b : ℝ) * (1 / (ap.L_step : ℝ)) + 1)
          * devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
              ((1 - ap.ρ_ref) * (L_win : ℝ))) := by
    set pR := devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
      ((1 - ap.ρ_ref) * (L_win : ℝ))
    have hpR_nn : 0 ≤ pR := devCbSubWinFailProb_nonneg hv.D_pos hv.δ_ref_pos _ _ _ _
    calc ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbRef q)
        ≤ ∑ _q ∈ Finset.range N_q, ENNReal.ofReal pR := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hqs : ap.s_skip ≤ q * ap.L_step
          · have hsub : Q_cbRef q ⊆ {p |
                (∀ m ∈ Finset.Icc
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p (q * ap.L_step - ap.s_skip)))
                    (PathSample.hostRegime (extractHyper p.1) h
                      (tBase p (q * ap.L_step + L_win - 1))),
                  (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
                    ≤ ap.z_cb * Real.sqrt (41 / 100))
                ∧ (1 - ap.ρ_ref) * (L_win : ℝ) ≤ (((Finset.Ico (q * ap.L_step)
                    (q * ap.L_step + L_win)).filter fun i =>
                      tBase p i + ap.δ_ref < prePause p i).card : ℝ)} :=
              fun _ hp => ⟨hp.2.1, hp.2.2⟩
            exact (measure_mono hsub).trans (unified_devCb_subWin_fail_prob_le dep x hv.D_pos
              hv.δ_ref_pos hv.t_ref_pos hv.t_ref_lt htBase_m
              (fun p {_ _} hik => (htBase_step p hik).1) htBase_noG htBase_noExp hqs hLwin_pos)
          · have hemp : Q_cbRef q = ∅ := by ext p; simp [Q_cbRef, hqs]
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((N_q : ℝ) * pR) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_q)]
      _ ≤ ENNReal.ofReal (((N_b : ℝ) * (1 / (ap.L_step : ℝ)) + 1) * pR) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hpR_nn)
          rw [mul_one_div]; exact hNq_le
  have hcombo := unified_hostPaused_combo_lintegral_le h hv.D_pos hδacc.le hv.δ_ref_pos.le
    hv.P_ref_pos (by positivity : 0 ≤ 1 / (ap.ρ_acc * (L_win : ℝ)))
    (by positivity : 0 ≤ 1 / (ap.ρ_ref * (L_win : ℝ)))
    htBase_m htBase_cd htBase_step hf₀_m hf₀_ge N_b
  have hm_sumQ : ∀ (Q : ℕ → Set (UnifiedSpace H R)), Measurable fun p : UnifiedSpace H R =>
      ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q q) (1 : UnifiedSpace H R → ℝ≥0∞) p := fun Q =>
    Finset.measurable_sum _ fun q _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (Q q))
  have hrnn := fpHostPausedRate_nonneg
  have hlnn := fpHostPausedLoad_nonneg
  have hgt := fpGaussTail_nonneg ap.z_cb
  have hsw := fpHostSwRateMean_nonneg
  have hcb1 := devCbSubWinFailProb_nonneg (c_cap := c_cap) hv.D_pos hδacc ap.s_skip L_win ap.t_acc
    ((1 - ap.ρ_acc) * (L_win : ℝ))
  have hcb2 := devCbSubWinFailProb_nonneg (c_cap := c_cap) hv.D_pos hv.δ_ref_pos ap.s_skip L_win
    ap.t_ref ((1 - ap.ρ_ref) * (L_win : ℝ))
  have hm_1r : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal 1 + Rbad p :=
    measurable_const.add hm_Rbad
  have hm_1ra : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal 1 + Rbad p + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbAcc q) 1 p :=
    hm_1r.add (hm_sumQ Q_cbAcc)
  have hm_1rar : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal 1 + Rbad p + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbAcc q) 1 p
        + ∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbRef q) 1 p :=
    hm_1ra.add (hm_sumQ Q_cbRef)
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, ((ENNReal.ofReal 1 + Rbad p
            + (∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbAcc q) 1 p)
            + (∑ q ∈ Finset.range N_q, Set.indicator (Tm Q_cbRef q) 1 p))
          + (ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun j =>
                  0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
            + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun i =>
                  ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = (ENNReal.ofReal 1 + (∫⁻ p, Rbad p ∂unifiedMeasure)
          + ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbAcc q)
          + ∑ q ∈ Finset.range N_q, unifiedMeasure (Q_cbRef q))
        + ∫⁻ p, (ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun j =>
                  0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p j + δ_acc)).card : ℕ) : ℝ≥0∞)
            + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
              * ((((Finset.range N_b).filter fun i =>
                  ap.P_ref ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
                    (tBase p i + ap.δ_ref)).card : ℕ) : ℝ≥0∞)) ∂unifiedMeasure := by
        rw [lintegral_add_left hm_1rar, lintegral_add_left hm_1ra, lintegral_add_left hm_1r,
          lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one,
          hsum_q Q_cbAcc, hsum_q Q_cbRef]
    _ ≤ (ENNReal.ofReal 1
          + ENNReal.ofReal (fpGaussTail ap.z_cb
              * (1 + fpHostSwRateMean * (Real.exp maxClockLogRate * ((N_b : ℝ) * D))))
          + ENNReal.ofReal (((N_b : ℝ) * (1 / (ap.L_step : ℝ)) + 1)
              * devCbSubWinFailProb c_cap D δ_acc ap.s_skip L_win ap.t_acc
                  ((1 - ap.ρ_acc) * (L_win : ℝ)))
          + ENNReal.ofReal (((N_b : ℝ) * (1 / (ap.L_step : ℝ)) + 1)
              * devCbSubWinFailProb c_cap D ap.δ_ref ap.s_skip L_win ap.t_ref
                  ((1 - ap.ρ_ref) * (L_win : ℝ))))
        + (ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
            * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
          + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
            * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
          + ENNReal.ofReal ((1 / (ap.ρ_acc * (L_win : ℝ)))
                * (1 + (N_b : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D)))
              + ((1 / (ap.ρ_acc * (L_win : ℝ))) / D_eff + (1 / (ap.ρ_ref * (L_win : ℝ))) / s_ref)
                * (fpHostPausedLoad
                    * (Real.exp maxClockLogRate * ((N_b : ℝ) * D)
                        + max δ_acc (ap.δ_ref + s_ref))))) :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl hRbad_int) hqAcc_bd) hqRef_bd) hcombo
    _ = _ := by
        set I1 := ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        set I2 := ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        have hΔnn : 0 ≤ max δ_acc (ap.δ_ref + s_ref) := le_trans hδacc.le (le_max_left _ _)
        have hrearr : ∀ a b c d e : ℝ≥0∞, (a + b + c + d) + (I1 + I2 + e)
            = I1 + I2 + (a + b + c + d + e) := fun a b c d e => by ac_rfl
        rw [hrearr,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; unfold devWinExitRate devWinExitConst
        dsimp only [D_eff, δ_acc, s_ref, L_win, c_cap]; ring

end MasterDevWindowTheorem

/-! ## Section 4: Speaker (`OutWindowGood`) and Capture (`CapWindowGood`) Specializations -/

section SpeakerAndCaptureSpecializations

variable [DecidableEq H]

/-- Good speaker-device window at block `b` of speaker `r`. -/
def OutWindowGood (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    (ap : DevWinAnalysisParams) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  DevWindowGood dep (some (dep.device r))
    (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
    (fun q i => ((unifiedWorld dep q).speaker r).asked i)
    (2 * (knobs.devWinHalf : ℕ) + 1)
    ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) ap p b

/-- Good capture-device window at block `b` on `dep.sender`. -/
def CapWindowGood (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    (ap : DevWinAnalysisParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  DevWindowGood dep none
    (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((i + 1) * dep.devBlockSize none - 1))
    (fun q i => (unifiedWorld dep q).source.handed i)
    (2 * (knobs.devWinHalf : ℕ) + 1)
    ((dep.devBlockSize none : ℝ) / dep.rate) ap p b

/-- `OutWindowGood` immediately discharges `unifiedOutRead_err_of_window`. -/
theorem outWindowGood_implies_readErr (dep : Deployment H R) {knobs : UnifiedKnobs ℝ}
    (hk : UnifiedKnobsValid knobs) (ap : DevWinAnalysisParams) (r : Fin R)
    (p : UnifiedSpace H R) {stride b : ℕ} (hgood : OutWindowGood dep knobs ap r p b)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
      (unifiedOutSafeRep dep knobs w r) b
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ ∀ k, b * B ≤ k → k < (b + 1) * B →
          |e.readAt dep.rate D k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
            ≤ unifiedDevReadErr knobs D (dep.speakerLead r) ap.deltaBase :=
  unifiedOutRead_err_of_window dep hk p r (by have := hgood.1; omega) hgood.2.2.1 hgood.2.2.2
    slowRing

/-- `CapWindowGood` immediately discharges `unifiedCapRead_err_of_window`. -/
theorem capWindowGood_implies_readErr (dep : Deployment H R) {knobs : UnifiedKnobs ℝ}
    (hk : UnifiedKnobsValid knobs) (ap : DevWinAnalysisParams)
    (p : UnifiedSpace H R) {stride b : ℕ} (hgood : CapWindowGood dep knobs ap p b)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock dep.sender).read (w.source.handed i))
      (unifiedCapSafeRep dep knobs w) b
    let now := (w.clock dep.sender).read (w.source.handed b)
    let capErr := unifiedDevReadErr knobs D (-D) ap.deltaBase + 1 / dep.rate
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ |e.readAt dep.rate D (b * B) - (w.clock dep.sender).read (w.source.capture (b * B))|
          ≤ capErr
      ∧ (w.source.kept b = true →
          |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
              - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr) :=
  unifiedCapRead_err_of_window dep hk p (by have := hgood.1; omega) hgood.2.2.1 hgood.2.2.2 slowRing

open Classical in
/-- **Full-prior speaker device-window bad-block & exit bounds
(`unified_outWindow_bad_and_exit_lintegral_le`).** -/
theorem unified_outWindow_bad_and_exit_lintegral_le (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    {ap : DevWinAnalysisParams} (r : Fin R)
    (hv : DevWinAnalysisValid ap (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let D_eff := D * Real.exp (-maxClockLogRate)
    let s_ref := min ap.P_ref D_eff
    let L_win := win - ap.L_step
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      ((unifiedWorld dep p).speaker r).asked 0
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r 0
    (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          ¬ OutWindowGood dep knobs ap r p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / ap.ρ_acc)
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devWinBadRate ap win D + devWinBadConst ap win D))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ OutWindowGood dep knobs ap r p (b - 1)
            ∧ OutWindowGood dep knobs ap r p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devWinExitRate ap win D + devWinExitConst ap win D)) := by
  intro win D D_eff s_ref L_win f₀
  set B_r := dep.devBlockSize (some (dep.device r))
  have htBase_step : ∀ p : UnifiedSpace H R, ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
        ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
      ∧ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
        ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro p i k hik
    have hle : (((i * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        ≤ (((k * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by
      have : (i * B_r : ℕ) ≤ k * B_r := Nat.mul_le_mul_right B_r hik
      have hr : ((i * B_r : ℕ) : ℝ) ≤ ((k * B_r : ℕ) : ℝ) := by exact_mod_cast this
      linarith [div_le_div_of_nonneg_right hr dep.rate_pos.le]
    have hdiff : (((k * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        - (((i * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = ((k : ℝ) - (i : ℝ)) * D := by
      dsimp only [D, B_r]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
    rwa [hdiff] at hsb
  have hhost_eq : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).asked r 0).sub (measurable_requestAt dep r 0)
  have hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep (some (dep.device r))))
      (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r 0) ≤ f₀ p := fun p => by
    rw [hhost_eq]
    exact backlog_hostPaused_tBase0_le (dep.host r) p (by
      unfold PathSample.speakerPrePause StreamingWorld.fifoMax
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have htcb_eq : (fun p b => ((unifiedWorld dep p).speaker r).asked b)
      = fun p b => handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
          (PathSample.devHost dep (some (dep.device r))))
        (StreamingWorld.fifoMax (fun b' =>
          PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) b'
              (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')) b) := by
    funext p b; rw [hhost_eq]; rfl
  have hOut_eq : OutWindowGood dep knobs ap r
      = DevWindowGood dep (some (dep.device r))
          (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
          (fun q i => handledAt (PathSample.hostPaused (extractHyper q.1) (extractDyn q.2)
              (PathSample.devHost dep (some (dep.device r))))
            (StreamingWorld.fifoMax (fun b' =>
              PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r b'
              + PathSample.devCbJitter (extractHyper q.1) (extractDyn q.2) dep (some (dep.device r))
                  b' (PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r b')) i))
          win D ap := by
    funext p b; unfold OutWindowGood; rw [htcb_eq]
  rw [hOut_eq]
  refine ⟨?_, ?_⟩
  · exact unified_devWindow_bad_lintegral_le dep (some (dep.device r)) hv
      (fun b => measurable_requestAt dep r b)
      (fun b _ _ hH hD => requestAt_clockDev_only dep r b hH hD)
      htBase_step hf₀_m hf₀_ge N_b
  · exact unified_devWindow_exit_lintegral_le dep (some (dep.device r)) hv
      (fun b => measurable_requestAt dep r b)
      (fun b _ _ hH hD => requestAt_clockDev_only dep r b hH hD)
      htBase_step hf₀_m hf₀_ge N_b

open Classical in
/-- **Full-prior capture device-window bad-block & exit bounds
(`unified_capWindow_bad_and_exit_lintegral_le`).** -/
theorem unified_capWindow_bad_and_exit_lintegral_le (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    {ap : DevWinAnalysisParams}
    (hv : DevWinAnalysisValid ap (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B_c := dep.devBlockSize none
    let D := (B_c : ℝ) / dep.rate
    let D_eff := D * Real.exp (-maxClockLogRate)
    let s_ref := min ap.P_ref D_eff
    let L_win := win - ap.L_step
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      (unifiedWorld dep p).source.handed 0
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1)
    (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          ¬ CapWindowGood dep knobs ap p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / ap.ρ_acc)
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal ((2 * (win : ℝ)) / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devWinBadRate ap win D + devWinBadConst ap win D))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ CapWindowGood dep knobs ap p (b - 1)
            ∧ CapWindowGood dep knobs ap p b).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 / (ap.ρ_acc * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / D_eff)) ∂unifiedMeasure)
        + ENNReal.ofReal (1 / (ap.ρ_ref * (L_win : ℝ)))
          * (∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_ref)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * devWinExitRate ap win D + devWinExitConst ap win D)) := by
  intro win B_c D D_eff s_ref L_win f₀
  have hBc : 0 < B_c := dep.devBlockSize_pos none
  have htBase_step : ∀ p : UnifiedSpace H R, ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B_c - 1)
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B_c - 1)
      ∧ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B_c - 1)
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B_c - 1)
        ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro p i k hik
    have hle_n : (i + 1) * B_c - 1 ≤ (k + 1) * B_c - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B_c (Nat.add_le_add_right hik 1)) 1
    have hle : (((i + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
        ≤ (((k + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle_n) dep.rate_pos.le
    have h1i : 1 ≤ (i + 1) * B_c := Nat.mul_pos (Nat.succ_pos i) hBc
    have h1k : 1 ≤ (k + 1) * B_c := Nat.mul_pos (Nat.succ_pos k) hBc
    have hdiff : (((k + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
        - (((i + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate = ((k : ℝ) - (i : ℝ)) * D := by
      rw [Nat.cast_sub h1k, Nat.cast_sub h1i]; dsimp only [D]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep none 0 hle
    rwa [hdiff] at hsb
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).handed 0).sub (measurable_captureAt dep (B_c - 1))
  have hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep none))
      (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1))
      ≤ f₀ p := fun p => by
    simp only [zero_add, one_mul]
    exact backlog_hostPaused_tBase0_le dep.sender p (by
      change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1)
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none 0
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1))
      simp only [zero_add, one_mul]
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have hCap_eq : CapWindowGood dep knobs ap
      = DevWindowGood dep none
          (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
            ((i + 1) * B_c - 1))
          (fun q i => handledAt (PathSample.hostPaused (extractHyper q.1) (extractDyn q.2)
              (PathSample.devHost dep none))
            (StreamingWorld.fifoMax (fun b' =>
              PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep ((b' + 1) * B_c - 1)
              + PathSample.devCbJitter (extractHyper q.1) (extractDyn q.2) dep none b'
                  (PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                    ((b' + 1) * B_c - 1))) i))
          win D ap := rfl
  rw [hCap_eq]
  refine ⟨?_, ?_⟩
  · exact unified_devWindow_bad_lintegral_le dep none hv
      (fun b => measurable_captureAt dep ((b + 1) * B_c - 1))
      (fun b _ _ hH hD => captureAt_clockDev_only dep ((b + 1) * B_c - 1) hH hD)
      htBase_step hf₀_m hf₀_ge N_b
  · exact unified_devWindow_exit_lintegral_le dep none hv
      (fun b => measurable_captureAt dep ((b + 1) * B_c - 1))
      (fun b _ _ hH hD => captureAt_clockDev_only dep ((b + 1) * B_c - 1) hH hD)
      htBase_step hf₀_m hf₀_ge N_b

end SpeakerAndCaptureSpecializations

end Unisono.Solutions.Adaptive.Unified
