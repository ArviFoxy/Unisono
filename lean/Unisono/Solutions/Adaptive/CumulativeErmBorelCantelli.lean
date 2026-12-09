/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.EpochMixingBridge
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Unisono.Solutions.Optimal.CostDecompV2
public import Unisono.Spec.Models.StreamingShift

/-!
# Zero Asymptotic Excess Risk for Cumulative ERM via Borel–Cantelli

Proves that cumulative empirical risk minimization (accumulating block statistics across epochs
`e = 0, 1, ...` with `N_e` blocks growing linearly in `e + 1`, while keeping clock tracking on
a short adaptation window) achieves **exact zero asymptotic excess risk (`ε_erm = 0`)** in
stationary `StreamingWorld`, eliminating both finite-epoch Hoeffding barriers and fixed-window
variance penalties.

## Structure
1. **Logarithmic Residue Separation & Summability (Section 1):**
   - Pure-`ℕ` growing residue stride `logResidueStride C_sep e = C_sep * (Nat.log 2 (e + 2) + 1)`,
     explicit decay-rate predicate `LinkMixSpec.HasDecayRate`, and general-grid Hoeffding bound
     `gridErmHoeffdingBound R K N mres ε`.
   - Self-contained summability proofs (`summable_inv_add_two_sq`,
     `summable_logStride_epochMixProb`, `summable_logStride_gridHoeffding`) plus vanishing mixing
     bias (`tendsto_logStride_mixRate_zero`) and prefix-drop ratio
     (`tendsto_logStride_prefixRatio_zero`).
2. **General Monotone-Grid ERM & Prefix/Suffix Stability (Section 2):**
   - `gridErmLevels` on any monotone grid `G : Fin (K + 1) → ℝ` (covering uniform grids, exact
     constant levels with zero `c.sync * Δ²` penalty, and general piecewise grids), exact match
     with `Algorithm.chooseEpochLevels` on `uniformGrid`, deterministic one-sided excess-risk
     bounds, general-grid discretization witnesses (`exists_grid_centre_le`,
     `exists_grid_const_le`), and exact `[0, 1]` prefix/suffix stability
     (`abs_prefixAvg_sub_suffixAvg_le`).
3. **Borel–Cantelli Zero Excess Risk — Abstract & `StreamingWorld.Prior` (Section 3):**
   - Abstract Borel–Cantelli engine via `MeasureTheory.measure_limsup_atTop_eq_zero`:
     `cumulative_erm_ae_eventually_le`, `cumulative_erm_ae_limsup_le`, and
     `cumulative_erm_ae_limsup_real_le`.
   - Unconditional `StreamingWorld.Prior` cumulative-stream concentration and zero asymptotic
     excess risk for both fixed splits and the full 24-part prior (including random `Part.split`
     and `Part.channelStorm` via `Draw.ofParts` Tonelli), on any monotone grid `G` as well as
     `Algorithm.chooseEpochLevels` (`streaming_cumulative_grid_ae_limsup_le`,
     `streaming_cumulative_grid_ae_limsup_const_le`,
     `streaming_cumulative_grid_lintegral_limsup_le`,
     `streaming_cumulative_grid_lintegral_limsup_const_le`,
     `streaming_cumulative_chooseEpochLevels_ae_limsup_le`,
     `streaming_cumulative_chooseEpochLevels_ae_limsup_const_le`).
4. **Cesàro Long-Run Average Bridge & Master `expectedCost` Assembly (Section 4):**
   - Elementary Cesàro `limsup` lemmas in both `ℝ≥0∞` and `ℝ`
     (`cesaro_limsup_ofReal_le_of_eventually_le`, `cesaro_limsup_ofReal_le_of_limsup_le`,
     `cesaro_limsup_le_of_eventually_le`, `cesaro_limsup_le_of_limsup_le`,
     `ae_cesaro_limsup_le_of_limsup_le`).
   - Master long-run `expectedCost` theorems with Cauchy–Schwarz sync-shift coupling (**zero**
     `L_cum ⊥ δ` assumption, **zero** Hoeffding excess risk, **zero** finite-window variance):
     `expectedCost_le_of_cumulative_erm` (direct pathwise `limsup`, no exact Cesàro limit needed),
     `expectedCost_le_of_cumulative_erm_const` (equalized levels, zero sync cross-term), and
     `expectedCost_le_of_cumulative_erm_avg` (direct plug-in to epoch-average assembly).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec (World Time Weights)
open Unisono.Spec.StreamingWorld (Told Member Draw Part Prior
  measurable_shiftTime measurable_ofParts measurable_part measurable_draw
  Draw.ofParts Draw.ofParts_eq
  measurable_draw_split measurable_draw_offset measurable_draw_logRate
  measurable_draw_wander measurable_draw_deviceLogRate measurable_draw_deviceWander
  measurable_draw_reportError measurable_draw_deviceJitter
  measurable_draw_hostPaused measurable_draw_linkPaused
  measurable_draw_outage measurable_draw_mediumStorm measurable_draw_channelStorm
  measurable_draw_stormLoss measurable_draw_reportQuant measurable_draw_reportOutlier
  measurable_draw_txJitterCount measurable_draw_txJitterLevel
  measurable_draw_jitterCount measurable_draw_jitterLevel measurable_draw_rxJitterCount
  measurable_draw_rxJitterLevel measurable_draw_pktJitter measurable_draw_dropped
  dropLaw)
open Unisono.Spec.GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)
open Unisono.Solutions.Optimal.V2

/-! ## Section 1: Logarithmic Residue Separation & Summability -/

section LogStrideSummability

/-- Pure-`ℕ` logarithmically growing residue stride `C_sep * (Nat.log 2 (e + 2) + 1)`. -/
def logResidueStride (C_sep e : ℕ) : ℕ :=
  C_sep * (Nat.log 2 (e + 2) + 1)

/-- Residue parameter `mres(e) = logResidueStride C_sep e - 1`, so `mres(e) + 1 = B(e)` whenever
`1 ≤ C_sep`. -/
def logResidueParam (C_sep e : ℕ) : ℕ :=
  logResidueStride C_sep e - 1

theorem logResidueStride_pos {C_sep : ℕ} (hC : 1 ≤ C_sep) (e : ℕ) :
    0 < logResidueStride C_sep e :=
  Nat.mul_pos hC (Nat.succ_pos _)

theorem logResidueParam_succ {C_sep : ℕ} (hC : 1 ≤ C_sep) (e : ℕ) :
    logResidueParam C_sep e + 1 = logResidueStride C_sep e :=
  Nat.sub_add_cancel (logResidueStride_pos hC e)

theorem le_logResidueStride (C_sep e : ℕ) : C_sep ≤ logResidueStride C_sep e :=
  Nat.le_mul_of_pos_right C_sep (Nat.succ_pos _)

private theorem sq_succ_le_four_mul_two_pow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
      have ih := sq_succ_le_four_mul_two_pow (k + 2)
      have h1 : (k + 3 + 1) ^ 2 = k ^ 2 + 8 * k + 16 := by ring
      have h2 : 2 * (k + 2 + 1) ^ 2 = 2 * k ^ 2 + 12 * k + 18 := by ring
      have hsq : (k + 3 + 1) ^ 2 ≤ 2 * (k + 2 + 1) ^ 2 := by omega
      have hpow : 4 * 2 ^ (k + 3) = 2 * (4 * 2 ^ (k + 2)) := by ring
      omega

/-- Elementary square-root bound on `Nat.log 2 n + 1`: `(Nat.log 2 n + 1)² ≤ 4 n` for `n ≥ 1`. -/
theorem nat_log_two_add_one_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n + 1) ^ 2 ≤ 4 * n := by
  have h1 := sq_succ_le_four_mul_two_pow (Nat.log 2 n)
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact h1.trans (Nat.mul_le_mul_left 4 h2)

theorem logResidueStride_le_two_mul_sqrt (C_sep e : ℕ) :
    (logResidueStride C_sep e : ℝ) ≤ 2 * (C_sep : ℝ) * Real.sqrt ((e : ℝ) + 2) := by
  have hsq : ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt ((e : ℝ) + 2)) ^ 2 := by
    have hnat : ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((e : ℝ) + 2) := by
      exact_mod_cast nat_log_two_add_one_sq_le (n := e + 2) (by omega)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hle : ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((e : ℝ) + 2) := by
    nlinarith [Real.sqrt_nonneg ((e : ℝ) + 2), Nat.cast_nonneg (α := ℝ) (Nat.log 2 (e + 2) + 1)]
  unfold logResidueStride
  push_cast at hle ⊢
  have hC0 : (0 : ℝ) ≤ (C_sep : ℝ) := Nat.cast_nonneg C_sep
  nlinarith

theorem real_log_le_nat_log_two_mul (e : ℕ) :
    Real.log ((e : ℝ) + 2) ≤ ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) * Real.log 2 := by
  have hlt : e + 2 < 2 ^ (Nat.log 2 (e + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (e + 2)
  have hltR : ((e : ℝ) + 2) < (2 : ℝ) ^ (Nat.log 2 (e + 2) + 1) := by exact_mod_cast hlt
  calc Real.log ((e : ℝ) + 2)
      ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (e + 2) + 1)) :=
        Real.log_le_log (by positivity) hltR.le
    _ = ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _

/-- Self-contained telescoping proof that `∑' e : ℕ, ((e : ℝ) + 2)⁻¹ ^ 2` converges. -/
theorem summable_inv_add_two_sq : Summable fun e : ℕ => ((e : ℝ) + 2)⁻¹ ^ 2 := by
  refine summable_of_sum_range_le (c := (1 : ℝ)) (fun _ => by positivity) fun N => ?_
  have hterm : ∀ e : ℕ, ((e : ℝ) + 2)⁻¹ ^ 2 ≤ ((e : ℝ) + 1)⁻¹ - ((e : ℝ) + 2)⁻¹ := fun e => by
    have h1 : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (e : ℝ) + 2 := by positivity
    rw [inv_sub_inv h1.ne' h2.ne', sq, ← mul_inv,
      show ((e : ℝ) + 2) - ((e : ℝ) + 1) = 1 by ring, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  calc ∑ e ∈ Finset.range N, ((e : ℝ) + 2)⁻¹ ^ 2
      ≤ ∑ e ∈ Finset.range N, (((e : ℝ) + 1)⁻¹ - ((e : ℝ) + 2)⁻¹) :=
        Finset.sum_le_sum fun e _ => hterm e
    _ = ((0 : ℝ) + 1)⁻¹ - ((N : ℝ) + 1)⁻¹ := by
        simpa only [Nat.cast_zero, show ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) + 1 = (e : ℝ) + 2 by
          intro e; push_cast; ring] using
          Finset.sum_range_sub' (fun e : ℕ => ((e : ℝ) + 1)⁻¹) N
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
        linarith [show ((0 : ℝ) + 1)⁻¹ = 1 by norm_num]

/-- Choose a logarithmic stride constant `C_sep ≥ 1` simultaneously guaranteeing exponential decay
`3 log 2 ≤ θ_min * δ_blk * C_sep` and non-negative guard windows `W_off ≤ C_sep * δ_blk`. -/
theorem exists_logResidue_coeff {θ_min δ_blk W_off : ℝ} (hθ : 0 < θ_min) (hδ : 0 < δ_blk) :
    ∃ C_sep : ℕ, 1 ≤ C_sep ∧ 3 * Real.log 2 ≤ θ_min * δ_blk * (C_sep : ℝ)
      ∧ W_off ≤ (C_sep : ℝ) * δ_blk := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (3 * Real.log 2 / (θ_min * δ_blk))
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (W_off / δ_blk)
  let C_sep : ℕ := max 1 (max k₁ k₂)
  refine ⟨C_sep, le_max_left _ _, ?_, ?_⟩
  · have h1 : 3 * Real.log 2 < θ_min * δ_blk * (k₁ : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hθ hδ)).mp hk₁; linarith
    have h2 : (k₁ : ℝ) ≤ (C_sep : ℝ) := by
      exact_mod_cast le_trans (le_max_left k₁ k₂) (le_max_right 1 _)
    nlinarith [mul_pos hθ hδ]
  · have h1 : W_off < (k₂ : ℝ) * δ_blk := (div_lt_iff₀ hδ).mp hk₂
    have h2 : (k₂ : ℝ) ≤ (C_sep : ℝ) := by
      exact_mod_cast le_trans (le_max_right k₁ k₂) (le_max_right 1 _)
    nlinarith

/-- Exponential decay rate certificate for an `EpisodeMixSpec`. -/
def EpisodeMixSpec.HasDecayRate {rate : ℝ} {μ : Measure ℝ}
    (spec : EpisodeMixSpec rate μ) (θ : ℝ) : Prop :=
  match spec with
  | .quiet _ => True
  | .subExp θ₀ M _ _ => θ ≤ θ₀ - rate * (M - 1)

theorem EpisodeMixSpec.failProb_le_exp {rate : ℝ} {μ : Measure ℝ}
    {spec : EpisodeMixSpec rate μ} {θ W : ℝ} (hθ : spec.HasDecayRate θ) (hW : 0 ≤ W) :
    spec.failProb W ≤ Real.exp (-θ * W) := by
  cases spec with
  | quiet _ => exact (Real.exp_pos _).le
  | subExp θ₀ M _ _ =>
      dsimp only [EpisodeMixSpec.HasDecayRate] at hθ
      dsimp only [EpisodeMixSpec.failProb]
      exact Real.exp_le_exp.mpr (by nlinarith)

/-- Exponential decay rate certificate for a `RedrawMixSpec`. -/
def RedrawMixSpec.HasDecayRate {rate : ℝ} {μ : Measure ℝ}
    (spec : RedrawMixSpec rate μ) (θ : ℝ) : Prop :=
  match spec with
  | .constant _ _ => True
  | .active => θ ≤ rate

theorem RedrawMixSpec.failProb_le_exp {rate : ℝ} {μ : Measure ℝ}
    {spec : RedrawMixSpec rate μ} {θ W : ℝ} (hθ : spec.HasDecayRate θ) (hW : 0 ≤ W) :
    spec.failProb W ≤ Real.exp (-θ * W) := by
  cases spec with
  | constant _ _ => exact (Real.exp_pos _).le
  | active =>
      dsimp only [RedrawMixSpec.HasDecayRate] at hθ
      dsimp only [RedrawMixSpec.failProb]
      exact Real.exp_le_exp.mpr (by nlinarith)

/-- Uniform exponential decay rate `θ` across all 10 components of a `LinkMixSpec`. -/
structure LinkMixSpec.HasDecayRate {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {i j : H}
    (spec : LinkMixSpec m f i j) (θ : ℝ) : Prop where
  hostI : spec.hostI.HasDecayRate θ
  hostJ : spec.hostJ.HasDecayRate θ
  linkP : spec.linkP.HasDecayRate θ
  outage : spec.outage.HasDecayRate θ
  medSt : spec.medSt.HasDecayRate θ
  chanSt : spec.chanSt.HasDecayRate θ
  stLoss : spec.stLoss.HasDecayRate θ
  txJit : spec.txJit.HasDecayRate θ
  ownJit : spec.ownJit.HasDecayRate θ
  rxJit : spec.rxJit.HasDecayRate θ

theorem LinkMixSpec.blockFailProb_le_ten_mul_exp {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    {i j : H} {spec : LinkMixSpec m f i j} {θ W : ℝ}
    (hθ : spec.HasDecayRate θ) (hW : 0 ≤ W) :
    spec.blockFailProb W ≤ 10 * Real.exp (-θ * W) := by
  unfold LinkMixSpec.blockFailProb
  linarith [EpisodeMixSpec.failProb_le_exp hθ.hostI hW,
    EpisodeMixSpec.failProb_le_exp hθ.hostJ hW,
    EpisodeMixSpec.failProb_le_exp hθ.linkP hW,
    EpisodeMixSpec.failProb_le_exp hθ.outage hW,
    EpisodeMixSpec.failProb_le_exp hθ.medSt hW,
    EpisodeMixSpec.failProb_le_exp hθ.chanSt hW,
    EpisodeMixSpec.failProb_le_exp hθ.stLoss hW,
    RedrawMixSpec.failProb_le_exp hθ.txJit hW,
    RedrawMixSpec.failProb_le_exp hθ.ownJit hW,
    RedrawMixSpec.failProb_le_exp hθ.rxJit hW]

theorem epochLinkMixRate_le_exp {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    {spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)} {θ W : ℝ}
    (hθ : ∀ r, (spec r).HasDecayRate θ) (hW : 0 ≤ W) :
    epochLinkMixRate spec W ≤ 10 * (R : ℝ) * Real.exp (-θ * W) := by
  unfold epochLinkMixRate
  calc ∑ r : Fin R, (spec r).blockFailProb W
      ≤ ∑ _r : Fin R, (10 * Real.exp (-θ * W)) :=
        Finset.sum_le_sum fun r _ => LinkMixSpec.blockFailProb_le_ten_mul_exp (hθ r) hW
    _ = 10 * (R : ℝ) * Real.exp (-θ * W) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem epochMixProb_le_exp {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    {spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)} {θ W : ℝ}
    (hθ : ∀ r, (spec r).HasDecayRate θ) (hW : 0 ≤ W) (N : ℕ) :
    epochMixProb spec N W ≤ 10 * (R : ℝ) * (N : ℝ) * Real.exp (-θ * W) := by
  unfold epochMixProb
  have := mul_le_mul_of_nonneg_left (epochLinkMixRate_le_exp hθ hW) (Nat.cast_nonneg N)
  linarith

/-- General-grid one-sided residue-class Hoeffding failure bound over `R` speakers, `K + 1` grid
points plus 1 reference point per speaker, `N` blocks, and `mres + 1` residue classes. -/
def gridErmHoeffdingBound (R K N mres : ℕ) (ε : ℝ) : ℝ :=
  (R : ℝ) * ((((K + 1 : ℕ) : ℝ) + 1) * ((mres : ℝ) + 1)
    * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2))

theorem gridErmHoeffdingBound_nonneg (R K N mres : ℕ) (ε : ℝ) :
    0 ≤ gridErmHoeffdingBound R K N mres ε := by
  unfold gridErmHoeffdingBound; positivity

theorem gridErmHoeffdingBound_gridSteps_eq (R N mres : ℕ) (ε : ℝ) :
    gridErmHoeffdingBound R gridSteps N mres ε = epochErmHoeffdingBound R N mres ε := rfl

private theorem exp_neg_logStride_le_inv_cube {θ_min δ_blk W_off : ℝ} {C_sep : ℕ}
    (hC_sep : 3 * Real.log 2 ≤ θ_min * δ_blk * (C_sep : ℝ)) (e : ℕ) :
    Real.exp (-θ_min * ((logResidueStride C_sep e : ℝ) * δ_blk - W_off))
      ≤ Real.exp (θ_min * W_off) * ((e : ℝ) + 2)⁻¹ ^ 3 := by
  have hlog := real_log_le_nat_log_two_mul e
  have hB : (logResidueStride C_sep e : ℝ) * δ_blk
      = (C_sep : ℝ) * δ_blk * ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) := by
    unfold logResidueStride; push_cast; ring
  have h3log : 3 * Real.log ((e : ℝ) + 2)
      ≤ θ_min * ((logResidueStride C_sep e : ℝ) * δ_blk) := by
    rw [hB]
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 (e + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hC_sep hnn
    linarith [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 3)]
  have hexp_le : -θ_min * ((logResidueStride C_sep e : ℝ) * δ_blk - W_off)
      ≤ θ_min * W_off + (-3 * Real.log ((e : ℝ) + 2)) := by linarith
  calc Real.exp (-θ_min * ((logResidueStride C_sep e : ℝ) * δ_blk - W_off))
      ≤ Real.exp (θ_min * W_off + (-3 * Real.log ((e : ℝ) + 2))) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (θ_min * W_off) * Real.exp (-(3 : ℕ) * Real.log ((e : ℝ) + 2)) := by
        rw [Real.exp_add]; norm_num
    _ = Real.exp (θ_min * W_off) * ((e : ℝ) + 2)⁻¹ ^ 3 := by
        congr 1
        rw [show -(3 : ℕ) * Real.log ((e : ℝ) + 2) = -(((3 : ℕ) : ℝ) * Real.log ((e : ℝ) + 2))
          by push_cast; ring,
          Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by positivity), inv_pow]

/-- Under the logarithmic residue stride, the per-block mixing bias `epochLinkMixRate` vanishes
as `e → ∞`. -/
theorem tendsto_logStride_mixRate_zero {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min δ_blk W_off : ℝ} {C_sep : ℕ} (hδ : 0 ≤ δ_blk)
    (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (hC_sep : 3 * Real.log 2 ≤ θ_min * δ_blk * (C_sep : ℝ))
    (hW_off : W_off ≤ (C_sep : ℝ) * δ_blk) :
    Tendsto (fun e : ℕ =>
        epochLinkMixRate spec ((logResidueStride C_sep e : ℝ) * δ_blk - W_off))
      atTop (𝓝 0) := by
  let C₀ : ℝ := 10 * (R : ℝ) * Real.exp (θ_min * W_off)
  have hzero : Tendsto (fun e : ℕ => C₀ * ((e : ℝ) + 2)⁻¹ ^ 3) atTop (𝓝 0) := by
    have h1 : Tendsto (fun e : ℕ => ((e : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using (h1.pow 3).const_mul C₀
  refine squeeze_zero (fun e => epochLinkMixRate_nonneg spec _) (fun e => ?_) hzero
  have hW_nn : 0 ≤ (logResidueStride C_sep e : ℝ) * δ_blk - W_off := by
    have hle : (C_sep : ℝ) ≤ (logResidueStride C_sep e : ℝ) := by
      exact_mod_cast le_logResidueStride C_sep e
    nlinarith
  have h1 := epochLinkMixRate_le_exp hdec hW_nn
  have h2 := exp_neg_logStride_le_inv_cube (W_off := W_off) hC_sep e
  dsimp only [C₀]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 * (R : ℝ) by positivity)]

/-- Under the logarithmic residue stride with linearly growing `N e ≤ C_N * (e + 2)`, the union-
bound mixing failure probability `epochMixProb spec (N e) (W_e)` is summable in `e`. -/
theorem summable_logStride_epochMixProb {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min δ_blk W_off C_N : ℝ} {C_sep : ℕ} {N : ℕ → ℕ}
    (hδ : 0 ≤ δ_blk) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (hC_sep : 3 * Real.log 2 ≤ θ_min * δ_blk * (C_sep : ℝ))
    (hW_off : W_off ≤ (C_sep : ℝ) * δ_blk)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2)) :
    Summable fun e : ℕ =>
      epochMixProb spec (N e) ((logResidueStride C_sep e : ℝ) * δ_blk - W_off) := by
  let C_tot : ℝ := 10 * (R : ℝ) * max C_N 0 * Real.exp (θ_min * W_off)
  refine Summable.of_nonneg_of_le (fun e => epochMixProb_nonneg spec _ _) (fun e => ?_)
    (summable_inv_add_two_sq.mul_left C_tot)
  have hW_nn : 0 ≤ (logResidueStride C_sep e : ℝ) * δ_blk - W_off := by
    have hle : (C_sep : ℝ) ≤ (logResidueStride C_sep e : ℝ) := by
      exact_mod_cast le_logResidueStride C_sep e
    nlinarith
  have h1 := epochMixProb_le_exp hdec hW_nn (N e)
  have h2 := exp_neg_logStride_le_inv_cube (W_off := W_off) hC_sep e
  have hN' : (N e : ℝ) ≤ max C_N 0 * ((e : ℝ) + 2) :=
    (hN_ub e).trans (mul_le_mul_of_nonneg_right (le_max_left C_N 0) (by positivity))
  have hinv : ((e : ℝ) + 2) * ((e : ℝ) + 2)⁻¹ ^ 3 = ((e : ℝ) + 2)⁻¹ ^ 2 := by
    have hpos : ((e : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hpos]
  calc epochMixProb spec (N e) ((logResidueStride C_sep e : ℝ) * δ_blk - W_off)
      ≤ 10 * (R : ℝ) * (N e : ℝ)
          * (Real.exp (θ_min * W_off) * ((e : ℝ) + 2)⁻¹ ^ 3) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ 10 * (R : ℝ) * (max C_N 0 * ((e : ℝ) + 2))
          * (Real.exp (θ_min * W_off) * ((e : ℝ) + 2)⁻¹ ^ 3) := by
        gcongr
    _ = C_tot * ((e : ℝ) + 2)⁻¹ ^ 2 := by
        dsimp only [C_tot]
        rw [show 10 * (R : ℝ) * (max C_N 0 * ((e : ℝ) + 2))
              * (Real.exp (θ_min * W_off) * ((e : ℝ) + 2)⁻¹ ^ 3)
            = 10 * (R : ℝ) * max C_N 0 * Real.exp (θ_min * W_off)
              * (((e : ℝ) + 2) * ((e : ℝ) + 2)⁻¹ ^ 3) by ring, hinv]

/-- Elementary `x⁶ / 720 ≤ exp x` bound for `x ≥ 0`. -/
private theorem pow_six_div_720_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 6 / 720 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 7
  have hmem : (6 : ℕ) ∈ Finset.range 7 := Finset.mem_range.mpr (by decide)
  have hsingle := Finset.single_le_sum (f := fun k : ℕ => x ^ k / (k.factorial : ℝ))
    (fun k _ => by positivity) hmem
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at hsingle
  exact hsingle.trans hsum

/-- The prefix-drop ratio `B_e / N_e` vanishes as `e → ∞` whenever `N_e ≥ (e + 1) * N_0`. -/
theorem tendsto_logStride_prefixRatio_zero {C_sep N_0 : ℕ} {N : ℕ → ℕ}
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) :
    Tendsto (fun e : ℕ => (logResidueStride C_sep e : ℝ) / (N e : ℝ)) atTop (𝓝 0) := by
  have hN0_pos : (0 : ℝ) < (N_0 : ℝ) := by exact_mod_cast hN0
  let C₁ : ℝ := 4 * (C_sep : ℝ) / (N_0 : ℝ)
  have hzero : Tendsto (fun e : ℕ => C₁ * (Real.sqrt ((e : ℝ) + 2))⁻¹) atTop (𝓝 0) := by
    have hsq : Tendsto (fun e : ℕ => Real.sqrt ((e : ℝ) + 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : Tendsto (fun e : ℕ => C₁ * (Real.sqrt ((e : ℝ) + 2))⁻¹) atTop (𝓝 (C₁ * 0)) :=
      (tendsto_inv_atTop_zero.comp hsq).const_mul C₁
    rwa [mul_zero] at h0
  refine squeeze_zero (fun e => by positivity) (fun e => ?_) hzero
  have hNe_ge : ((e : ℝ) + 2) / 2 * (N_0 : ℝ) ≤ (N e : ℝ) := by
    have h1 : ((e : ℝ) + 1) * (N_0 : ℝ) ≤ (N e : ℝ) := by exact_mod_cast hN_lb e
    nlinarith
  have hrt_pos : 0 < Real.sqrt ((e : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hB := logResidueStride_le_two_mul_sqrt C_sep e
  calc (logResidueStride C_sep e : ℝ) / (N e : ℝ)
      ≤ (2 * (C_sep : ℝ) * Real.sqrt ((e : ℝ) + 2)) / (((e : ℝ) + 2) / 2 * (N_0 : ℝ)) :=
        div_le_div₀ (by positivity) hB (by positivity) hNe_ge
    _ = C₁ * (Real.sqrt ((e : ℝ) + 2))⁻¹ := by
        dsimp only [C₁]
        field_simp [hrt_pos.ne', hN0_pos.ne']
        rw [Real.sq_sqrt (by positivity)]; ring

/-- Eventually `2 * logResidueStride C_sep e ≤ N e` whenever `N e ≥ (e + 1) * N_0` (`N_0 > 0`). -/
theorem eventually_two_mul_logStride_le {C_sep N_0 : ℕ} {N : ℕ → ℕ}
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) :
    ∀ᶠ e : ℕ in atTop, 2 * logResidueStride C_sep e ≤ N e := by
  have hlim := tendsto_logStride_prefixRatio_zero (C_sep := C_sep) hN0 hN_lb
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with e he
  have hNe_pos : (0 : ℝ) < (N e : ℝ) := by
    have : 1 ≤ N e := le_trans (Nat.mul_pos (Nat.succ_pos e) hN0) (hN_lb e)
    exact_mod_cast this
  have hmul : (logResidueStride C_sep e : ℝ) ≤ (1 / 2 : ℝ) * (N e : ℝ) :=
    (div_le_iff₀ hNe_pos).mp he
  have h2 : (2 * logResidueStride C_sep e : ℝ) ≤ (N e : ℝ) := by linarith
  exact_mod_cast h2

/-- Under the logarithmic residue stride with linearly growing `N e ≥ (e + 1) * N_0`, the
general-grid Hoeffding tail on the `N e - B_e` suffix blocks is summable for EVERY `ε > 0`. -/
theorem summable_logStride_gridHoeffding (R K : ℕ) {C_sep N_0 : ℕ} {N : ℕ → ℕ}
    (hC : 1 ≤ C_sep) (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun e : ℕ =>
      gridErmHoeffdingBound R K (N e - logResidueStride C_sep e)
        (logResidueParam C_sep e) ε := by
  obtain ⟨e₀, he₀⟩ := eventually_atTop.mp
    (eventually_two_mul_logStride_le (C_sep := C_sep) hN0 hN_lb)
  rw [← summable_nat_add_iff e₀]
  have hC_pos : (0 : ℝ) < (C_sep : ℝ) := by exact_mod_cast hC
  have hN0_pos : (0 : ℝ) < (N_0 : ℝ) := by exact_mod_cast hN0
  let α : ℝ := (N_0 : ℝ) * ε ^ 2 / (4 * (C_sep : ℝ))
  have hα : 0 < α := by positivity
  let M_const : ℝ := (R : ℝ) * (((K + 1 : ℕ) : ℝ) + 1) * (2 * (C_sep : ℝ))
    * Real.exp (2 * ε ^ 2) * (720 / α ^ 6)
  refine Summable.of_nonneg_of_le (fun _ => gridErmHoeffdingBound_nonneg _ _ _ _ _)
    (fun k => ?_) (((summable_nat_add_iff e₀).mpr summable_inv_add_two_sq).mul_left M_const)
  set e := k + e₀
  have h2B : 2 * logResidueStride C_sep e ≤ N e := he₀ e (Nat.le_add_left e₀ k)
  have hBpos : 0 < logResidueStride C_sep e := logResidueStride_pos hC e
  have hBposR : (0 : ℝ) < (logResidueStride C_sep e : ℝ) := by exact_mod_cast hBpos
  have hm_succ := logResidueParam_succ hC e
  have hrt_pos : 0 < Real.sqrt ((e : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hN'_ge : (N e : ℝ) / 2 ≤ ((N e - logResidueStride C_sep e : ℕ) : ℝ) := by
    have hnat : N e ≤ 2 * (N e - logResidueStride C_sep e) := by omega
    have hR : (N e : ℝ) ≤ 2 * ((N e - logResidueStride C_sep e : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hN_ge : ((e : ℝ) + 2) / 2 * (N_0 : ℝ) ≤ (N e : ℝ) := by
    have h1 : ((e : ℝ) + 1) * (N_0 : ℝ) ≤ (N e : ℝ) := by exact_mod_cast hN_lb e
    nlinarith
  have hdiv_ge : α * Real.sqrt ((e : ℝ) + 2) - 2 * ε ^ 2
      ≤ 2 * (((N e - logResidueStride C_sep e) / logResidueStride C_sep e : ℕ) : ℝ) * ε ^ 2 := by
    have hfloor : ((N e - logResidueStride C_sep e : ℕ) : ℝ) / (logResidueStride C_sep e : ℝ) - 1
        ≤ (((N e - logResidueStride C_sep e) / logResidueStride C_sep e : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod (N e - logResidueStride C_sep e) (logResidueStride C_sep e)
      have hlt := Nat.mod_lt (N e - logResidueStride C_sep e) hBpos
      have hle : N e - logResidueStride C_sep e
          ≤ logResidueStride C_sep e
            * ((N e - logResidueStride C_sep e) / logResidueStride C_sep e)
            + logResidueStride C_sep e := by omega
      have hleR : ((N e - logResidueStride C_sep e : ℕ) : ℝ)
          ≤ (logResidueStride C_sep e : ℝ)
            * (((N e - logResidueStride C_sep e) / logResidueStride C_sep e : ℕ) : ℝ)
            + (logResidueStride C_sep e : ℝ) := by exact_mod_cast hle
      rw [sub_le_iff_le_add, div_le_iff₀ hBposR]; linarith
    have hB_le := logResidueStride_le_two_mul_sqrt C_sep e
    have hquot : (N_0 : ℝ) / (8 * (C_sep : ℝ)) * Real.sqrt ((e : ℝ) + 2)
        ≤ ((N e - logResidueStride C_sep e : ℕ) : ℝ) / (logResidueStride C_sep e : ℝ) := by
      have h1 : ((e : ℝ) + 2) / 4 * (N_0 : ℝ) ≤ ((N e - logResidueStride C_sep e : ℕ) : ℝ) := by
        linarith
      have h2 := div_le_div₀ (by positivity) h1 hBposR hB_le
      refine le_trans (le_of_eq ?_) h2
      field_simp [hrt_pos.ne', hC_pos.ne']
      rw [Real.sq_sqrt (by positivity)]; ring
    have hmul := mul_le_mul_of_nonneg_right
      (show (N_0 : ℝ) / (8 * (C_sep : ℝ)) * Real.sqrt ((e : ℝ) + 2) - 1
          ≤ (((N e - logResidueStride C_sep e) / logResidueStride C_sep e : ℕ) : ℝ) by linarith)
      (show (0 : ℝ) ≤ 2 * ε ^ 2 by positivity)
    have hlhs : ((N_0 : ℝ) / (8 * (C_sep : ℝ)) * Real.sqrt ((e : ℝ) + 2) - 1) * (2 * ε ^ 2)
        = (N_0 : ℝ) * ε ^ 2 / (4 * (C_sep : ℝ)) * Real.sqrt ((e : ℝ) + 2) - 2 * ε ^ 2 := by ring
    dsimp only [α]
    linarith
  have hexp_bound :
      Real.exp (-2 * (((N e - logResidueStride C_sep e)
          / (logResidueParam C_sep e + 1) : ℕ) : ℝ) * ε ^ 2)
        ≤ Real.exp (2 * ε ^ 2) * (720 / (α ^ 6 * ((e : ℝ) + 2) ^ 3)) := by
    rw [hm_succ]
    have h1 : Real.exp (-2 * (((N e - logResidueStride C_sep e)
            / logResidueStride C_sep e : ℕ) : ℝ) * ε ^ 2)
        ≤ Real.exp (2 * ε ^ 2 - α * Real.sqrt ((e : ℝ) + 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(α * Real.sqrt ((e : ℝ) + 2)))
        ≤ 720 / (α ^ 6 * ((e : ℝ) + 2) ^ 3) := by
      have hpoly := pow_six_div_720_le_exp (x := α * Real.sqrt ((e : ℝ) + 2)) (by positivity)
      have h6 : (α * Real.sqrt ((e : ℝ) + 2)) ^ 6 = α ^ 6 * ((e : ℝ) + 2) ^ 3 := by
        rw [mul_pow,
          show Real.sqrt ((e : ℝ) + 2) ^ 6 = (Real.sqrt ((e : ℝ) + 2) ^ 2) ^ 3 by ring,
          Real.sq_sqrt (by positivity)]
      rw [h6] at hpoly
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      have h720 : (0 : ℝ) < 720 := by norm_num
      have := (div_le_iff₀ h720).mp hpoly
      linarith
    rw [sub_eq_add_neg, Real.exp_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hB_le_lin : (logResidueStride C_sep e : ℝ) ≤ 2 * (C_sep : ℝ) * ((e : ℝ) + 2) := by
    have hrt_le : Real.sqrt ((e : ℝ) + 2) ≤ (e : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (e : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) e]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (e : ℝ) + 2 by positivity),
        Real.sqrt_nonneg ((e : ℝ) + 2)]
    exact (logResidueStride_le_two_mul_sqrt C_sep e).trans
      (mul_le_mul_of_nonneg_left hrt_le (by positivity))
  unfold gridErmHoeffdingBound
  have hmR : ((logResidueParam C_sep e : ℝ) + 1) = (logResidueStride C_sep e : ℝ) := by
    exact_mod_cast hm_succ
  rw [hmR]
  calc (R : ℝ) * ((((K + 1 : ℕ) : ℝ) + 1) * (logResidueStride C_sep e : ℝ)
          * Real.exp (-2 * (((N e - logResidueStride C_sep e)
              / (logResidueParam C_sep e + 1) : ℕ) : ℝ) * ε ^ 2))
      ≤ (R : ℝ) * ((((K + 1 : ℕ) : ℝ) + 1) * (2 * (C_sep : ℝ) * ((e : ℝ) + 2))
          * (Real.exp (2 * ε ^ 2) * (720 / (α ^ 6 * ((e : ℝ) + 2) ^ 3)))) := by
        gcongr
    _ = M_const * (((k + e₀ : ℕ) : ℝ) + 2)⁻¹ ^ 2 := by
        dsimp only [M_const, e]
        have hpos : ((k + e₀ : ℕ) : ℝ) + 2 ≠ 0 := by positivity
        push_cast at hpos ⊢
        field_simp [hpos, hα.ne']

end LogStrideSummability

/-! ## Section 2: General Monotone-Grid ERM & Prefix/Suffix Stability -/

section GeneralGridErm

/-- Per-speaker grid cost table on an arbitrary monotone grid `G : Fin (K + 1) → ℝ`. -/
def gridErmCost {R K : ℕ} (c : Weights) (L_tgt wTail : ℝ) (G : Fin (K + 1) → ℝ)
    (p_emp : Fin R → Fin (K + 1) → ℝ) (r : Fin R) (m j : Fin (K + 1)) : ℝ :=
  (c.sync : ℝ) * (G j - G m) ^ 2 + levelPenalty c L_tgt (G j) + wTail * p_emp r j

/-- Exact `O(R (K + 1)²)` coupled grid ERM indices on an arbitrary grid `G : Fin (K + 1) → ℝ`. -/
def gridErmIdx {R K : ℕ} (c : Weights) (L_tgt wTail : ℝ) (G : Fin (K + 1) → ℝ)
    (p_emp : Fin R → Fin (K + 1) → ℝ) : Fin R → Fin (K + 1) :=
  coupledIdx (gridErmCost c L_tgt wTail G p_emp)

/-- Coupled grid ERM buffer levels on an arbitrary monotone grid `G : Fin (K + 1) → ℝ`. -/
def gridErmLevels {R K : ℕ} (c : Weights) (L_tgt wTail : ℝ) (G : Fin (K + 1) → ℝ)
    (p_emp : Fin R → Fin (K + 1) → ℝ) : Fin R → ℝ :=
  fun r => G (gridErmIdx c L_tgt wTail G p_emp r)

/-- Exact reference objective at centre `m_ref` and grid indices `j_ref` on `G`. -/
def gridObjRef {R K : ℕ} (c : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D_true : Fin R → ℝ → ℝ) (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, gridCost c L_tgt G D_true r m_ref (j_ref r)

theorem gridObjRef_const_eq {R K : ℕ} (c : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D_true : Fin R → ℝ → ℝ) (j₀ : Fin (K + 1)) :
    gridObjRef c L_tgt G D_true j₀ (fun _ => j₀)
      = coupledObj R c L_tgt D_true (fun _ => G j₀) := by
  unfold gridObjRef coupledObj gridCost
  rw [varFin_eq_zero_of_const (fun _ _ => rfl), mul_zero, zero_add]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

theorem gridObjRef_nonneg {R K : ℕ} (c : Weights) (L_tgt : ℝ) {G : Fin (K + 1) → ℝ}
    (hG0 : ∀ j, 0 ≤ G j) {D_true : Fin R → ℝ → ℝ} (hD0 : ∀ r j, 0 ≤ D_true r (G j))
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    0 ≤ gridObjRef c L_tgt G D_true m_ref j_ref := by
  unfold gridObjRef gridCost levelPenalty
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ =>
    add_nonneg (add_nonneg (mul_nonneg c.sync.coe_nonneg (sq_nonneg _))
      (add_nonneg (mul_nonneg c.latency.coe_nonneg (hG0 _))
        (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _)))) (hD0 r _))

theorem gridErmLevels_mem_Icc {R K : ℕ} (c : Weights) (L_tgt wTail : ℝ)
    {G : Fin (K + 1) → ℝ} (hG : Monotone G) (p_emp : Fin R → Fin (K + 1) → ℝ) (r : Fin R) :
    G 0 ≤ gridErmLevels c L_tgt wTail G p_emp r
      ∧ gridErmLevels c L_tgt wTail G p_emp r ≤ G (Fin.last K) :=
  ⟨hG (Fin.zero_le _), hG (Fin.le_last _)⟩

/-- Exact equivalence between `gridErmLevels` on `piecewiseGrid p.maxLat` and
`Algorithm.chooseEpochLevels`. -/
theorem gridErmLevels_eq_chooseEpochLevels {H : Type} {R : ℕ} (m : Told H R)
    (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) :
    let p := paramsOfTold m lookahead c u adaptTime
    gridErmLevels c m.targetLatency (epochDelayWeight p) (piecewiseGrid p.maxLat)
        (fun r => (stats r).empMissRate)
      = chooseEpochLevels (ToldConfig.ofTold m) p stats := by
  intro p
  have hmax := paramsOfTold_maxLat_pos m lookahead c u adaptTime
  let D_emp : Fin R → ℝ → ℝ := liftGridCurve p.maxLat fun r j => epochDelayCost p (stats r) j
  have hD : ∀ r j, D_emp r (piecewiseGrid p.maxLat j) = epochDelayCost p (stats r) j :=
    fun r j => liftGridCurve_piecewiseGrid hmax _ r j
  rw [chooseEpochLevels_eq_coupledGridOpt m lookahead c u adaptTime stats hlen D_emp hD]
  have hcost : gridErmCost c m.targetLatency (epochDelayWeight p) (piecewiseGrid p.maxLat)
        (fun r => (stats r).empMissRate)
      = gridCost c m.targetLatency (piecewiseGrid p.maxLat) D_emp := by
    funext r' m' j'
    unfold gridErmCost gridCost
    rw [hD r' j']
    rfl
  unfold gridErmLevels gridErmIdx coupledGridOpt coupledGridIdx
  rw [hcost]

/-- **Deterministic one-sided ERM excess-risk bound on any grid `G : Fin (K + 1) → ℝ`**:
for any reference centre `m_ref` and grid indices `j_ref`, if `p_true r (G j) - p_emp r j ≤ δ`
for all `(r, j)` and `p_emp r (j_ref r) - p_true r (G (j_ref r)) ≤ δ` for all `r`, then
`coupledObj D_true (gridErmLevels ...) ≤ gridObjRef D_true m_ref j_ref + 2 * wTail * δ`. -/
theorem gridErmLevels_trueObj_le_of_oneSided {R K : ℕ} (hR : 0 < R) (c : Weights)
    (L_tgt : ℝ) {wTail δ : ℝ} (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (p_true : Fin R → ℝ → ℝ) (p_emp : Fin R → Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (hlo : ∀ r j, p_true r (G j) - p_emp r j ≤ δ)
    (hhi : ∀ r, p_emp r (j_ref r) - p_true r (G (j_ref r)) ≤ δ) :
    let D_true : Fin R → ℝ → ℝ := fun r x => wTail * p_true r x
    coupledObj R c L_tgt D_true (gridErmLevels c L_tgt wTail G p_emp)
      ≤ gridObjRef c L_tgt G D_true m_ref j_ref + 2 * (wTail * δ) := by
  intro D_true
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set jg := gridErmIdx c L_tgt wTail G p_emp
  set m_hat := bestCentreIdx (gridErmCost c L_tgt wTail G p_emp)
  have hvar : varFin (fun r => G (jg r))
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (G (jg r) - G m_hat) ^ 2 :=
    varFin_le_meanSq _ _
  have hopt_sum : ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_hat (jg r)
      ≤ ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_ref (j_ref r) :=
    coupledIdx_le (gridErmCost c L_tgt wTail G p_emp) m_ref j_ref
  have hstep1 : coupledObj R c L_tgt D_true (fun r => G (jg r))
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_hat (jg r)
        + wTail * δ := by
    have h1 : coupledObj R c L_tgt D_true (fun r => G (jg r))
        ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, gridCost c L_tgt G D_true r m_hat (jg r) := by
      unfold coupledObj gridCost
      have hsync := mul_le_mul_of_nonneg_left hvar c.sync.coe_nonneg
      have hexp : (R : ℝ)⁻¹ * ∑ r : Fin R, ((c.sync : ℝ) * (G (jg r) - G m_hat) ^ 2
            + levelPenalty c L_tgt (G (jg r)) + D_true r (G (jg r)))
          = (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (G (jg r) - G m_hat) ^ 2)
            + (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty c L_tgt (G (jg r)) + D_true r (G (jg r))) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; ring
      linarith
    have hdiff : (R : ℝ)⁻¹ * ∑ r : Fin R, gridCost c L_tgt G D_true r m_hat (jg r)
          - (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_hat (jg r)
        ≤ wTail * δ := by
      have heq : (R : ℝ)⁻¹ * ∑ r : Fin R, gridCost c L_tgt G D_true r m_hat (jg r)
            - (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_hat (jg r)
          = (R : ℝ)⁻¹ * ∑ r : Fin R, wTail * (p_true r (G (jg r)) - p_emp r (jg r)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        unfold gridCost gridErmCost; dsimp only [D_true]; ring
      rw [heq]
      calc (R : ℝ)⁻¹ * ∑ r : Fin R, wTail * (p_true r (G (jg r)) - p_emp r (jg r))
          ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, (wTail * δ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hlo r (jg r)) hw)
              (by positivity)
        _ = wTail * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hRpos.ne']
    linarith
  have hstep2 : (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_hat (jg r)
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_ref (j_ref r) :=
    mul_le_mul_of_nonneg_left hopt_sum (by positivity)
  have hstep3 : (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_ref (j_ref r)
        - gridObjRef c L_tgt G D_true m_ref j_ref
      ≤ wTail * δ := by
    have heq : (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost c L_tgt wTail G p_emp r m_ref (j_ref r)
          - gridObjRef c L_tgt G D_true m_ref j_ref
        = (R : ℝ)⁻¹ * ∑ r : Fin R, wTail * (p_emp r (j_ref r) - p_true r (G (j_ref r))) := by
      unfold gridObjRef; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      unfold gridCost gridErmCost; dsimp only [D_true]; ring
    rw [heq]
    calc (R : ℝ)⁻¹ * ∑ r : Fin R, wTail * (p_emp r (j_ref r) - p_true r (G (j_ref r)))
        ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, (wTail * δ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hhi r) hw)
            (by positivity)
      _ = wTail * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hRpos.ne']
  change coupledObj R c L_tgt D_true (fun r => G (jg r)) ≤ _
  linarith

/-- Constant equalized grid-level specialization of `gridErmLevels_trueObj_le_of_oneSided`
(exact match to `coupledObj(fun _ => G j₀)`, zero `c.sync * Δ²` error). -/
theorem gridErmLevels_trueObj_const_le_of_oneSided {R K : ℕ} (hR : 0 < R) (c : Weights)
    (L_tgt : ℝ) {wTail δ : ℝ} (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (p_true : Fin R → ℝ → ℝ) (p_emp : Fin R → Fin (K + 1) → ℝ) (j₀ : Fin (K + 1))
    (hlo : ∀ r j, p_true r (G j) - p_emp r j ≤ δ)
    (hhi : ∀ r, p_emp r j₀ - p_true r (G j₀) ≤ δ) :
    let D_true : Fin R → ℝ → ℝ := fun r x => wTail * p_true r x
    coupledObj R c L_tgt D_true (gridErmLevels c L_tgt wTail G p_emp)
      ≤ coupledObj R c L_tgt D_true (fun _ => G j₀) + 2 * (wTail * δ) := by
  simpa only [gridObjRef_const_eq] using
    gridErmLevels_trueObj_le_of_oneSided hR c L_tgt hw G p_true p_emp j₀ (fun _ => j₀) hlo hhi

/-- General monotone-grid discretization witness: on ANY monotone grid `G : Fin (K + 1) → ℝ`
whose consecutive steps are at most `Δ`, some centre `m` and indices `j` achieve
`gridObjRef ≤ coupledObj L_star + gridDiscErr c L_tgt (G last) Δ`. -/
theorem exists_grid_centre_le {R K : ℕ} (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc (G 0) (G (Fin.last K))))
    (L : Fin R → ℝ) (hL : ∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) :
    ∃ (m : Fin (K + 1)) (j : Fin R → Fin (K + 1)),
      gridObjRef c L_tgt G D m j
        ≤ coupledObj R c L_tgt D L + gridDiscErr c L_tgt (G (Fin.last K)) Δ := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  set T := G (Fin.last K)
  have hG0T : G 0 ≤ T := hG (Fin.zero_le _)
  set u : Fin R → ℝ := fun r => min (L r + Δ) T
  obtain ⟨hlo, hhi⟩ := meanFin_mem_Icc hR (L := u) (a := G 0) (b := T) fun r =>
    ⟨le_min (by linarith [(hL r).1]) hG0T, min_le_right _ _⟩
  obtain ⟨m, hm⟩ := exists_near hΔ hstep hlo hhi
  choose j hj using fun r =>
    exists_grid_level_le hG hΔ hstep c L_tgt (hD r) (G m) (hL r).1 (hL r).2
  refine ⟨m, j, ?_⟩
  set E1 := (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * max (T - L_tgt) 0 * Δ
  have h2 : ∑ r : Fin R, gridCost c L_tgt G D r m (j r)
      ≤ ∑ r : Fin R, ((c.sync : ℝ) * ((u r - G m) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1) :=
    Finset.sum_le_sum fun r _ => by simpa only [gridCost, T, u, E1] using hj r
  have hvar : varFin u ≤ varFin L := varFin_comp_le L (fun y => min (y + Δ) T) fun a b => by
    simpa using abs_min_sub_min_le_max (a + Δ) T (b + Δ) T
  have h3 : (R : ℝ)⁻¹ * ∑ r, (u r - G m) ^ 2 ≤ varFin L + Δ ^ 2 / 4 := by
    rw [meanSq_eq_varFin_add hR]; linarith
  have hsum : (R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * ((u r - G m) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1)
      = (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (u r - G m) ^ 2) + (c.sync : ℝ) * (Δ ^ 2 / 4)
        + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D r (L r)) + E1 := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hR']
  have h4 := mul_le_mul_of_nonneg_left h3 c.sync.coe_nonneg
  have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Nat.cast_nonneg R))
  unfold gridObjRef coupledObj gridDiscErr
  linarith [show (c.sync : ℝ) * (varFin L + Δ ^ 2 / 4) + (c.sync : ℝ) * (Δ ^ 2 / 4)
    = (c.sync : ℝ) * varFin L + (c.sync : ℝ) * Δ ^ 2 / 2 by ring]

/-- General monotone-grid constant-level witness: for any `L₀ ∈ [G 0, G last]` on a monotone grid
`G` with step `≤ Δ`, some grid point `j₀` satisfies `coupledObj(fun _ => G j₀) ≤
coupledObj(fun _ => L₀) + levelSlopeBound c L_tgt (G last) * Δ` (zero `c.sync * Δ²` penalty). -/
theorem exists_grid_const_le {R K : ℕ} (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ L₀ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ)
    (hL0 : G 0 ≤ L₀) (hL1 : L₀ ≤ G (Fin.last K))
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc (G 0) (G (Fin.last K)))) :
    ∃ j₀ : Fin (K + 1),
      coupledObj R c L_tgt D (fun _ => G j₀)
        ≤ coupledObj R c L_tgt D (fun _ => L₀)
          + levelSlopeBound c L_tgt (G (Fin.last K)) * Δ := by
  have hR' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bracket hΔ hstep hL0 hL1
  refine ⟨b, ?_⟩
  have hb_top : G b ≤ G (Fin.last K) := hG (Fin.le_last b)
  have hpen : levelPenalty c L_tgt (G b)
      ≤ levelPenalty c L_tgt L₀ + levelSlopeBound c L_tgt (G (Fin.last K)) * Δ :=
    (levelPenalty_le_add c L_tgt hb hb_top).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (show G b - L₀ ≤ Δ by linarith)
        (levelSlopeBound_nonneg c L_tgt (G (Fin.last K)))))
  unfold coupledObj
  rw [varFin_eq_zero_of_const (fun _ _ => rfl), varFin_eq_zero_of_const (fun _ _ => rfl),
    mul_zero, zero_add, zero_add]
  have hsum : ∑ r : Fin R, (levelPenalty c L_tgt (G b) + D r (G b))
      ≤ ∑ r : Fin R, ((levelPenalty c L_tgt L₀ + D r L₀)
        + levelSlopeBound c L_tgt (G (Fin.last K)) * Δ) :=
    Finset.sum_le_sum fun r _ => by
      have hDr : D r (G b) ≤ D r L₀ := hD r ⟨hL0, hL1⟩ ⟨hL0.trans hb, hb_top⟩ hb
      linarith
  calc (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty c L_tgt (G b) + D r (G b))
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, ((levelPenalty c L_tgt L₀ + D r L₀)
          + levelSlopeBound c L_tgt (G (Fin.last K)) * Δ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty c L_tgt L₀ + D r L₀)
          + levelSlopeBound c L_tgt (G (Fin.last K)) * Δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add]
        congr 1; field_simp [hR'.ne']

/-- Exact prefix/suffix stability for `[0, 1]`-valued averages: dropping the first `K < N` entries
changes the empirical average by at most `K / N`. -/
theorem abs_prefixAvg_sub_suffixAvg_le {N K : ℕ} (hKN : K < N) {a : ℕ → ℝ}
    (h01 : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) :
    |(N : ℝ)⁻¹ * (∑ k : Fin N, a k.val)
        - ((N - K : ℕ) : ℝ)⁻¹ * (∑ k : Fin (N - K), a (K + k.val))|
      ≤ (K : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℝ) < ((N - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - K by omega)
  let S_pre : ℝ := ∑ k ∈ Finset.range K, a k
  let S_suf : ℝ := ∑ k : Fin (N - K), a (K + k.val)
  have hsplit : ∑ k : Fin N, a k.val = S_pre + S_suf := by
    rw [Fin.sum_univ_eq_sum_range a N, show N = K + (N - K) by omega,
      Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun j => a (K + j)) (N - K)]
  have hpre_lo : 0 ≤ S_pre := Finset.sum_nonneg fun k _ => (h01 k).1
  have hpre_hi : S_pre ≤ (K : ℝ) :=
    (Finset.sum_le_sum fun k _ => (h01 k).2).trans_eq (by simp)
  have hsuf_lo : 0 ≤ S_suf := Finset.sum_nonneg fun k _ => (h01 _).1
  have hsuf_hi : S_suf ≤ ((N - K : ℕ) : ℝ) :=
    (Finset.sum_le_sum fun k _ => (h01 _).2).trans_eq (by simp)
  have hN_eq : (N : ℝ) = (K : ℝ) + ((N - K : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N = K + (N - K))
  have hdiff : (N : ℝ)⁻¹ * (S_pre + S_suf) - ((N - K : ℕ) : ℝ)⁻¹ * S_suf
      = (S_pre * ((N - K : ℕ) : ℝ) - (K : ℝ) * S_suf) / ((N : ℝ) * ((N - K : ℕ) : ℝ)) := by
    rw [hN_eq] at hNpos ⊢; field_simp [hNpos.ne', hMpos.ne']; ring
  rw [hsplit, hdiff, abs_div, abs_of_pos (mul_pos hNpos hMpos),
    div_le_div_iff₀ (mul_pos hNpos hMpos) hNpos]
  have habs : |S_pre * ((N - K : ℕ) : ℝ) - (K : ℝ) * S_suf| ≤ (K : ℝ) * ((N - K : ℕ) : ℝ) :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  nlinarith

end GeneralGridErm

/-! ## Section 3: Borel–Cantelli Zero Asymptotic Excess Risk (`ε_erm = 0`) -/

section BorelCantelliErm

/-! ### 3.1 Abstract Borel–Cantelli engine -/

/-- Direct Borel–Cantelli corollary of `MeasureTheory.measure_limsup_atTop_eq_zero`: if
`∑' e, P (E e) ≠ ⊤`, then almost surely `ω ∉ E e` for all sufficiently large `e`. -/
theorem ae_eventually_not_mem_of_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Set Ω} (hsum : ∑' e : ℕ, P (E e) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop, ω ∉ E e := by
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff, show {ω | ¬ ω ∉ limsup E atTop} = limsup E atTop from Set.ext fun _ => not_not]
    exact measure_limsup_atTop_eq_zero hsum
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] at hω
  obtain ⟨E₀, hE₀⟩ := hω
  exact eventually_atTop.mpr ⟨E₀, hE₀⟩

/-- **Borel–Cantelli eventual excess-risk bound (`cumulative_erm_ae_eventually_le`):**
if `P {ω | J_ref ω + 2 * w * ε < J_true ω (L_cum ω e)}` is summable in `e`, then almost surely
there exists `E₀(ω)` such that `J_true ω (L_cum ω e) ≤ J_ref ω + 2 * w * ε` for all `e ≥ E₀(ω)`. -/
theorem cumulative_erm_ae_eventually_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : ℕ}
    {J_true : Ω → (Fin R → ℝ) → ℝ} {L_cum : Ω → ℕ → Fin R → ℝ} {J_ref : Ω → ℝ}
    {w ε : ℝ}
    (hsum : ∑' e : ℕ, P {ω | J_ref ω + 2 * w * ε < J_true ω (L_cum ω e)} ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop, J_true ω (L_cum ω e) ≤ J_ref ω + 2 * w * ε := by
  filter_upwards [ae_eventually_not_mem_of_summable hsum] with ω hω
  exact hω.mono fun e he => not_lt.mp he

/-- **Borel–Cantelli zero asymptotic excess risk in `ℝ≥0∞` (`cumulative_erm_ae_limsup_le`):**
intersecting `cumulative_erm_ae_eventually_le` over the countable sequence `ε_m = 1 / (m + 1)`
yields `∀ᵐ ω ∂P, limsup (fun e => ofReal (J_true ω (L_cum ω e))) atTop ≤ ofReal (J_ref ω)`. -/
theorem cumulative_erm_ae_limsup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : ℕ}
    {J_true : Ω → (Fin R → ℝ) → ℝ} {L_cum : Ω → ℕ → Fin R → ℝ} {J_ref : Ω → ℝ} {w : ℝ}
    (hsum : ∀ ε > 0, ∑' e : ℕ, P {ω | J_ref ω + 2 * w * ε < J_true ω (L_cum ω e)} ≠ ⊤) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ => ENNReal.ofReal (J_true ω (L_cum ω e))) atTop
        ≤ ENNReal.ofReal (J_ref ω) := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      J_true ω (L_cum ω e) ≤ J_ref ω + 2 * w * (1 / ((m : ℝ) + 1)) := fun m =>
    cumulative_erm_ae_eventually_le (hsum (1 / ((m : ℝ) + 1)) (by positivity))
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (J_ref ω + 2 * w * (1 / ((m : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal (J_ref ω))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h0 : Tendsto (fun m : ℕ => 2 * w * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * w)
    simpa only [add_zero] using (tendsto_const_nhds (x := J_ref ω)).add h0
  refine ge_of_tendsto' hlim fun m => ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  exact (hω m).mono fun e he => ENNReal.ofReal_le_ofReal he

/-- **Borel–Cantelli zero asymptotic excess risk in `ℝ` (`cumulative_erm_ae_limsup_real_le`):**
real-valued `Filter.limsup` counterpart when `J_true ω (L_cum ω e)` is bounded below. -/
theorem cumulative_erm_ae_limsup_real_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : ℕ}
    {J_true : Ω → (Fin R → ℝ) → ℝ} {L_cum : Ω → ℕ → Fin R → ℝ} {J_ref : Ω → ℝ} {w : ℝ}
    (hlo : ∀ᵐ ω ∂P, ∃ m_lo : ℝ, ∀ e, m_lo ≤ J_true ω (L_cum ω e))
    (hsum : ∀ ε > 0, ∑' e : ℕ, P {ω | J_ref ω + 2 * w * ε < J_true ω (L_cum ω e)} ≠ ⊤) :
    ∀ᵐ ω ∂P, Filter.limsup (fun e : ℕ => J_true ω (L_cum ω e)) atTop ≤ J_ref ω := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      J_true ω (L_cum ω e) ≤ J_ref ω + 2 * w * (1 / ((m : ℝ) + 1)) := fun m =>
    cumulative_erm_ae_eventually_le (hsum (1 / ((m : ℝ) + 1)) (by positivity))
  filter_upwards [hlo, ae_all_iff.mpr hall] with ω ⟨m_lo, hmlo⟩ hω
  have hlim : Tendsto (fun m : ℕ => J_ref ω + 2 * w * (1 / ((m : ℝ) + 1)))
      atTop (𝓝 (J_ref ω)) := by
    have h0 : Tendsto (fun m : ℕ => 2 * w * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * w)
    simpa only [add_zero] using (tendsto_const_nhds (x := J_ref ω)).add h0
  refine ge_of_tendsto' hlim fun m => ?_
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop hmlo) (hω m)

/-! ### 3.2 Cumulative multi-packet stream & general-grid concentration on `StreamingWorld.Prior` -/

/-- Infinite cumulative stream of multi-packet blocks for `R` speakers (`M_pkt` packets per block).
At epoch `e`, cumulative ERM uses the first `N e` blocks `0, ..., N e - 1`. -/
structure CumulativeStream (R M_pkt : ℕ) where
  s_blk : ℕ → Time
  sendTime : Fin R → ℕ → Fin M_pkt → Time
  pktSeq : Fin R → ℕ → Fin M_pkt → ℕ
  decode : (Fin M_pkt → Option ℝ) → Option ℝ
  decode_measurable : Measurable decode
  pktSeq_inj : ∀ r, Function.Injective fun p : ℕ × Fin M_pkt => pktSeq r p.1 p.2

/-- Prefix `EpochSchedule` covering blocks `0, ..., N - 1`. -/
def CumulativeStream.prefixSchedule {R M_pkt : ℕ} (st : CumulativeStream R M_pkt) (N : ℕ) :
    EpochSchedule R N M_pkt where
  s_blk := fun k => st.s_blk k.val
  sendTime := fun r k u => st.sendTime r k.val u
  pktSeq := fun r k u => st.pktSeq r k.val u
  decode := st.decode
  decode_measurable := st.decode_measurable
  pktSeq_inj := fun r p₁ p₂ h => by
    have h' := st.pktSeq_inj r (a₁ := (p₁.1.val, p₁.2)) (a₂ := (p₂.1.val, p₂.2)) h
    exact Prod.ext (Fin.ext (Prod.ext_iff.mp h').1) (Prod.ext_iff.mp h').2

/-- Suffix `EpochSchedule` covering blocks `K, ..., N - 1` (used to separate mixing windows). -/
def CumulativeStream.suffixSchedule {R M_pkt : ℕ} (st : CumulativeStream R M_pkt) (K N : ℕ) :
    EpochSchedule R (N - K) M_pkt where
  s_blk := fun k => st.s_blk (K + k.val)
  sendTime := fun r k u => st.sendTime r (K + k.val) u
  pktSeq := fun r k u => st.pktSeq r (K + k.val) u
  decode := st.decode
  decode_measurable := st.decode_measurable
  pktSeq_inj := fun r p₁ p₂ h => by
    have h' := st.pktSeq_inj r (a₁ := (K + p₁.1.val, p₁.2)) (a₂ := (K + p₂.1.val, p₂.2)) h
    have h1 : K + p₁.1.val = K + p₂.1.val := (Prod.ext_iff.mp h').1
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Prod.ext_iff.mp h').2

/-- Regularity & shift-invariance of a cumulative stream with minimum inter-block spacing `δ_blk`
and relative packet offsets `pktOff`. -/
structure CumulativeStream.Regular {R M_pkt : ℕ} (st : CumulativeStream R M_pkt)
    (δ_blk L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time) : Prop where
  δ_pos : 0 < δ_blk
  L_cap_nonneg : 0 ≤ L_cap
  s_blk_zero_nonneg : 0 ≤ st.s_blk 0
  step_ge : ∀ k : ℕ, st.s_blk k + δ_blk ≤ st.s_blk (k + 1)
  sendTime_eq : ∀ r k u, st.sendTime r k u = st.s_blk k + pktOff r u
  pktOff_mem : ∀ r u, 0 ≤ pktOff r u ∧ pktOff r u ≤ L_cap

theorem CumulativeStream.Regular.s_blk_add_ge {R M_pkt : ℕ} {st : CumulativeStream R M_pkt}
    {δ_blk L_cap : Time} {pktOff : Fin R → Fin M_pkt → Time}
    (hreg : st.Regular δ_blk L_cap pktOff) (k d : ℕ) :
    st.s_blk k + (d : ℝ) * δ_blk ≤ st.s_blk (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := hreg.step_ge (k + d)
      rw [show k + (d + 1) = (k + d) + 1 by omega]
      push_cast; linarith

theorem CumulativeStream.Regular.suffix_wellSpaced {H : Type} {R M_pkt : ℕ}
    {m : Told H R} (f : Member m) {st : CumulativeStream R M_pkt}
    {δ_blk L_cap : Time} {pktOff : Fin R → Fin M_pkt → Time}
    (hreg : st.Regular δ_blk L_cap pktOff) {C_sep : ℕ} (hC : 1 ≤ C_sep)
    (hW_off : L_cap + senderChannelOffset f ≤ (C_sep : ℝ) * δ_blk) (e N : ℕ) :
    (st.suffixSchedule (logResidueStride C_sep e) N).WellSpaced f
      (logResidueParam C_sep e)
      ((logResidueStride C_sep e : ℝ) * δ_blk - (L_cap + senderChannelOffset f))
      L_cap where
  W_nonneg := by
    have hle : (C_sep : ℝ) ≤ (logResidueStride C_sep e : ℝ) := by
      exact_mod_cast le_logResidueStride C_sep e
    nlinarith [hreg.δ_pos]
  L_cap_nonneg := hreg.L_cap_nonneg
  s_blk_ge := fun k => by
    have h0 := hreg.s_blk_add_ge 0 (logResidueStride C_sep e + k.val)
    rw [zero_add] at h0
    have hB_le : (logResidueStride C_sep e : ℝ) * δ_blk
        ≤ ((logResidueStride C_sep e + k.val : ℕ) : ℝ) * δ_blk :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hreg.δ_pos.le
    change _ ≤ st.s_blk (logResidueStride C_sep e + k.val)
    linarith [hreg.s_blk_zero_nonneg, hreg.L_cap_nonneg, senderChannelOffset_nonneg f]
  sendTime_mem := fun r k u => by
    change st.s_blk (logResidueStride C_sep e + k.val) ≤ st.sendTime r _ u
      ∧ st.sendTime r _ u ≤ st.s_blk _ + L_cap
    rw [hreg.sendTime_eq]
    exact ⟨by linarith [(hreg.pktOff_mem r u).1], by linarith [(hreg.pktOff_mem r u).2]⟩
  sep := fun k₁ k₂ hstep => by
    change st.s_blk (logResidueStride C_sep e + k₁.val) + L_cap + senderChannelOffset f
      ≤ st.s_blk (logResidueStride C_sep e + k₂.val)
        - ((logResidueStride C_sep e : ℝ) * δ_blk - (L_cap + senderChannelOffset f))
    rw [logResidueParam_succ hC e] at hstep
    have hgap := hreg.s_blk_add_ge (logResidueStride C_sep e + k₁.val) (k₂.val - k₁.val)
    rw [show logResidueStride C_sep e + k₁.val + (k₂.val - k₁.val)
      = logResidueStride C_sep e + k₂.val by omega] at hgap
    have hB_le : (logResidueStride C_sep e : ℝ) * δ_blk
        ≤ ((k₂.val - k₁.val : ℕ) : ℝ) * δ_blk :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : logResidueStride C_sep e ≤ k₂.val - k₁.val))
        hreg.δ_pos.le
    linarith

/-- Empirical miss rate on an arbitrary grid `G : Fin (K + 1) → ℝ` over `N` blocks of an
`EpochSchedule` under fixed link propagation `c_link`. -/
def scheduleGridEmpMiss {H : Type} {R K N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (G : Fin (K + 1) → ℝ)
    (c_link : Fin R → ℝ) (d : Draw H R) (L_cap : ℝ) (r : Fin R) (j : Fin (K + 1)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, blockLateReal (G j) (trueBlockObs f sch c_link d r k L_cap)

/-- Cumulative empirical miss rate on `G` over the first `N` blocks of `st` under fixed `c_link`. -/
def cumulativeEmpMiss {H : Type} {R K M_pkt : ℕ} {m : Told H R} (f : Member m)
    (st : CumulativeStream R M_pkt) (G : Fin (K + 1) → ℝ)
    (c_link : Fin R → ℝ) (d : Draw H R) (L_cap : ℝ) (N : ℕ) (r : Fin R) (j : Fin (K + 1)) : ℝ :=
  scheduleGridEmpMiss f (st.prefixSchedule N) G c_link d L_cap r j

/-- Realized cumulative empirical miss rate on `G` over the first `N` blocks of `st` (using the
draw's actual `Part.split`). -/
def realCumulativeEmpMiss {H : Type} {R K M_pkt : ℕ} {m : Told H R} (f : Member m)
    (st : CumulativeStream R M_pkt) (G : Fin (K + 1) → ℝ)
    (d : Draw H R) (L_cap : ℝ) (N : ℕ) (r : Fin R) (j : Fin (K + 1)) : ℝ :=
  cumulativeEmpMiss f st G (speakerSplitDelay f d) d L_cap N r j

theorem realCumulativeEmpMiss_piecewiseGrid_eq {H : Type} {R M_pkt : ℕ} {m : Told H R}
    (f : Member m) (st : CumulativeStream R M_pkt) {maxLat : ℝ} (hmax : 0 ≤ maxLat)
    (d : Draw H R) (L_cap : ℝ) {N : ℕ} (hN : 0 < N) (r : Fin R) (j : Fin (gridSteps + 1)) :
    realCumulativeEmpMiss f st (piecewiseGrid maxLat) d L_cap N r j
      = (realEpochStats f (st.prefixSchedule N) maxLat d L_cap r).empMissRate j := by
  unfold realCumulativeEmpMiss cumulativeEmpMiss scheduleGridEmpMiss realEpochStats
    epochStatsOfSplit
  rw [statsOfEpochObs_empMissRate_eq_empTailAvg hN hmax
    (fun k (_ : Unit) => trueBlockObs f (st.prefixSchedule N) (speakerSplitDelay f d) d r k L_cap)
    () j]
  unfold empTailAvg
  exact congrArg _ (Finset.sum_congr rfl fun k _ =>
    blockLateReal_piecewiseGrid_eq_blockLateInd maxLat _ j)

/-- Split-conditioned stationary single-block miss rate at time `0` with relative packet offsets
`pktOff` and canonical sequence indices `u ↦ u.val`. -/
def condStationaryBlockMissAt {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (P : Measure Ω) (D : Ω → Draw H R) (f : Member m)
    (c_link : Fin R → ℝ) (pktOff : Fin R → Fin M_pkt → Time)
    (decode : (Fin M_pkt → Option ℝ) → Option ℝ) (L_cap : ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  ∫ ω, blockLateReal x (decode fun u =>
    trueCapDeliveryM f (c_link r) (senderChannelOffset f) (D ω)
      m.sender (m.host r) 0 (pktOff r u) u.val L_cap) ∂P

/-! ### 3.3 Measurability, shift invariance, and split independence via `Draw.ofParts` -/

private theorem measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {g : β × γ → δ} {f₁ : α → β} {f₂ : α → γ}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun a => g (f₁ a, f₂ a) :=
  hg.comp (hf₁.prodMk hf₂)

private theorem cum_measurable_valueAfter :
    Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

private theorem cum_measurable_backlogM_comp {α : Type*} [MeasurableSpace α]
    {x : α → ℝ → ℝ} {t : α → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable fun a => backlogM (x a) (t a) :=
  Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => backlogM q.1 q.2) (f := fun a => (x a, t a))
    measurable_backlogM (hx.prodMk ht)

private theorem cum_measurable_evalRedrawnM_comp {α : Type*} [MeasurableSpace α]
    {c : α → Time → ℝ} {l : α → ℤ → ℝ} {t : α → Time}
    (hc : Measurable c) (hl : Measurable l) (ht : Measurable t) :
    Measurable fun a => evalRedrawnM (c a) (l a) (t a) := by
  have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  have hva : Measurable fun a => valueAfter (c a) (t a) :=
    Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => valueAfter q.1 q.2) (f := fun a => (c a, t a))
      cum_measurable_valueAfter (hc.prodMk ht)
  exact hev.comp (hl.prodMk (Int.measurable_floor.comp hva))

private theorem measurable_trueCapDeliveryM_pair {H : Type} {R : ℕ} {m : Told H R}
    (f : Member m) (c_ch : ℝ) (i j : H) (s_blk s : Time) (q : ℕ) (L_cap : ℝ) :
    Measurable fun p : ℝ × Draw H R =>
      trueCapDeliveryM f p.1 c_ch p.2 i j s_blk s q L_cap := by
  classical
  have hhostI : Measurable fun p : ℝ × Draw H R => p.2.hostPaused i :=
    ((measurable_pi_apply i).comp measurable_draw_hostPaused).comp measurable_snd
  have hhostJ : Measurable fun p : ℝ × Draw H R => p.2.hostPaused j :=
    ((measurable_pi_apply j).comp measurable_draw_hostPaused).comp measurable_snd
  have hlinkP : Measurable fun p : ℝ × Draw H R => p.2.linkPaused i j :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_linkPaused)).comp
      measurable_snd
  have hout : Measurable fun p : ℝ × Draw H R => p.2.outage i j :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_outage)).comp
      measurable_snd
  have hmed : Measurable fun p : ℝ × Draw H R => p.2.mediumStorm i :=
    ((measurable_pi_apply i).comp measurable_draw_mediumStorm).comp measurable_snd
  have hchan : Measurable fun p : ℝ × Draw H R => p.2.channelStorm :=
    measurable_draw_channelStorm.comp measurable_snd
  have hstl : Measurable fun p : ℝ × Draw H R => p.2.stormLoss i j :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_stormLoss)).comp
      measurable_snd
  have htxC : Measurable fun p : ℝ × Draw H R => p.2.txJitterCount i :=
    ((measurable_pi_apply i).comp measurable_draw_txJitterCount).comp measurable_snd
  have htxL : Measurable fun p : ℝ × Draw H R => p.2.txJitterLevel i :=
    ((measurable_pi_apply i).comp measurable_draw_txJitterLevel).comp measurable_snd
  have hlkC : Measurable fun p : ℝ × Draw H R => p.2.jitterCount i j :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterCount)).comp
      measurable_snd
  have hlkL : Measurable fun p : ℝ × Draw H R => p.2.jitterLevel i j :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterLevel)).comp
      measurable_snd
  have hrxC : Measurable fun p : ℝ × Draw H R => p.2.rxJitterCount j :=
    ((measurable_pi_apply j).comp measurable_draw_rxJitterCount).comp measurable_snd
  have hrxL : Measurable fun p : ℝ × Draw H R => p.2.rxJitterLevel j :=
    ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel).comp measurable_snd
  have hpkt : Measurable fun p : ℝ × Draw H R => p.2.pktJitter i j q :=
    ((measurable_pi_apply q).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp measurable_draw_pktJitter))).comp measurable_snd
  have hdrop : Measurable fun p : ℝ × Draw H R => p.2.dropped i j q :=
    ((measurable_pi_apply q).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp measurable_draw_dropped))).comp measurable_snd
  let lv : ℝ × Draw H R → Time := fun p => s + backlogM (p.2.hostPaused i) s
  have hlv : Measurable lv :=
    measurable_const.add (cum_measurable_backlogM_comp hhostI measurable_const)
  let rel : ℝ × Draw H R → Time := fun p => lv p + backlogM (p.2.linkPaused i j) (lv p)
  have hrel : Measurable rel := hlv.add (cum_measurable_backlogM_comp hlinkP hlv)
  let sb : ℝ × Draw H R → ℝ := fun p => backlogM (p.2.mediumStorm i) (lv p)
  have hsb : Measurable sb := cum_measurable_backlogM_comp hmed hlv
  let chb : ℝ × Draw H R → ℝ := fun p => backlogM p.2.channelStorm (lv p + c_ch)
  have hchb : Measurable chb := cum_measurable_backlogM_comp hchan (hlv.add measurable_const)
  let jS : ℝ × Draw H R → ℝ := fun p =>
    1 + (if 0 < sb p then f.stormJitterFactor i j else 0)
      + (if 0 < chb p then f.channelJitterFactor i j else 0)
  have hjS : Measurable jS :=
    (measurable_const.add (Measurable.ite (measurableSet_lt measurable_const hsb)
      measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const)
  let arr : ℝ × Draw H R → Time := fun p =>
    rel p + f.stormCoupling i j * sb p + f.channelCoupling i j * chb p
      + evalRedrawnM (p.2.txJitterCount i) (p.2.txJitterLevel i) (lv p) + p.1
      + jS p * evalRedrawnM (p.2.jitterCount i j) (p.2.jitterLevel i j) (rel p)
      + p.2.pktJitter i j q
  have harr : Measurable arr :=
    ((((((hrel.add (hsb.const_mul _)).add (hchb.const_mul _)).add
      (cum_measurable_evalRedrawnM_comp htxC htxL hlv)).add measurable_fst).add
      (hjS.mul (cum_measurable_evalRedrawnM_comp hlkC hlkL hrel))).add hpkt)
  let rch : ℝ × Draw H R → Time := fun p =>
    arr p + evalRedrawnM (p.2.rxJitterCount j) (p.2.rxJitterLevel j) (arr p)
  have hrch : Measurable rch := harr.add (cum_measurable_evalRedrawnM_comp hrxC hrxL harr)
  let obs : ℝ × Draw H R → Time := fun p => rch p + backlogM (p.2.hostPaused j) (rch p)
  have hobs : Measurable obs := hrch.add (cum_measurable_backlogM_comp hhostJ hrch)
  have houtM := cum_measurable_backlogM_comp hout hrel
  have hstlM := cum_measurable_backlogM_comp hstl hlv
  have hcond : MeasurableSet {p : ℝ × Draw H R |
      (0 < backlogM (p.2.outage i j) (rel p)
        ∨ (p.2.dropped i j q = true
          ∨ ((0 < sb p ∨ 0 < chb p) ∧ 0 < backlogM (p.2.stormLoss i j) (lv p))))
      ∨ s_blk + L_cap ≤ obs p} :=
    ((measurableSet_lt measurable_const houtM).union
      ((measurableSet_eq_fun hdrop measurable_const).union
        (((measurableSet_lt measurable_const hsb).union
          (measurableSet_lt measurable_const hchb)).inter
          (measurableSet_lt measurable_const hstlM)))).union
      (measurableSet_le measurable_const hobs)
  unfold trueCapDeliveryM
  exact Measurable.ite hcond measurable_const
    (Unisono.Spec.StreamingWorld.RunMeasurable.measurable_some.comp (hobs.sub measurable_const))

private def zeroDraw {H : Type} {R : ℕ} : Draw H R where
  split := fun _ _ => 1 / 2
  offset := fun _ => 0
  logRate := fun _ => 0
  wander := fun _ _ _ => 0
  deviceLogRate := fun _ => 0
  deviceWander := fun _ _ _ => 0
  reportError := fun _ _ => 0
  deviceJitter := fun _ _ => 0
  jitterCount := fun _ _ _ => 0
  jitterLevel := fun _ _ _ => 0
  linkPaused := fun _ _ _ => 0
  outage := fun _ _ _ => 0
  dropped := fun _ _ _ => false
  hostPaused := fun _ _ => 0
  reportQuant := fun _ _ => 0
  reportOutlier := fun _ _ => 0
  txJitterCount := fun _ _ => 0
  txJitterLevel := fun _ _ => 0
  rxJitterCount := fun _ _ => 0
  rxJitterLevel := fun _ _ => 0
  pktJitter := fun _ _ _ => 0
  mediumStorm := fun _ _ => 0
  stormLoss := fun _ _ _ => 0
  channelStorm := fun _ => 0

private def partExtend {H : Type} {R : ℕ} (S : Set (Part H R)) [DecidablePred (· ∈ S)]
    (base : (p : Part H R) → p.Val)
    (x : (p : (Sᶜ : Set (Part H R))) → p.1.Val) (p : Part H R) : p.Val :=
  if h : p ∈ S then base p else x ⟨p, h⟩

private theorem measurable_partExtend {H : Type} {R : ℕ} (S : Set (Part H R))
    [DecidablePred (· ∈ S)] (base : (p : Part H R) → p.Val) :
    Measurable (partExtend S base) :=
  measurable_pi_iff.mpr fun p => by
    dsimp only [partExtend]; split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _

private def splitParts (H : Type) (R : ℕ) : Set (Part H R) := {p | ∃ z, p = .split z}

private def drawZeroSplit {H : Type} {R : ℕ} (d : Draw H R) : Draw H R :=
  { d with split := fun _ _ => 1 / 2 }

private theorem ofParts_partExtend_split_eq {H : Type} [DecidableEq H] {R : ℕ}
    [DecidablePred (· ∈ splitParts H R)] (d : Draw H R) :
    Draw.ofParts (partExtend (splitParts H R) (zeroDraw.part (refOrientation H))
      fun p : ((splitParts H R)ᶜ : Set (Part H R)) => d.part (refOrientation H) p.1)
      = drawZeroSplit d := by
  have hfun : partExtend (splitParts H R) (zeroDraw.part (refOrientation H))
        (fun p : ((splitParts H R)ᶜ : Set (Part H R)) => d.part (refOrientation H) p.1)
      = (drawZeroSplit d).part (refOrientation H) := by
    funext p; dsimp only [partExtend]
    split_ifs with h
    · rcases h with ⟨z, rfl⟩; rfl
    · cases p with
      | split z => exact absurd ⟨z, rfl⟩ h
      | _ => rfl
  rw [hfun]
  exact Draw.ofParts_eq (drawZeroSplit d) fun _ _ => by dsimp [drawZeroSplit]; norm_num

private theorem indepFun_split_drawZeroSplit {H : Type} [DecidableEq H] [Countable H] {R : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    AEMeasurable (fun ω => speakerSplitDelay f (D ω)) P
      ∧ AEMeasurable (fun ω => drawZeroSplit (D ω)) P
      ∧ IndepFun (fun ω => speakerSplitDelay f (D ω)) (fun ω => drawZeroSplit (D ω)) P := by
  classical
  have _ := hD.prob
  let o := refOrientation H
  let φ_sp : ((p : splitParts H R) → p.1.Val) → Fin R → ℝ := fun x r =>
    (if h : m.sender = m.host r then (1 / 2 : ℝ)
      else let z := pairOf m.sender (m.host r) h
        if (o z).1.1 = m.sender then x ⟨.split z, ⟨z, rfl⟩⟩ else 1 - x ⟨.split z, ⟨z, rfl⟩⟩)
      * f.roundTrip m.sender (m.host r)
  have hφ_sp_m : Measurable φ_sp := measurable_pi_iff.mpr fun r => by
    refine Measurable.mul_const ?_ _
    by_cases h : m.sender = m.host r
    · simp only [dite_eq_left h]; exact measurable_const
    · simp only [dite_eq_right h]
      by_cases ho : (o (pairOf m.sender (m.host r) h)).1.1 = m.sender
      · simp only [ite_eq_left ho]
        exact measurable_pi_apply (⟨.split _, ⟨_, rfl⟩⟩ : splitParts H R)
      · simp only [ite_eq_right ho]
        exact measurable_const.sub
          (measurable_pi_apply (⟨.split _, ⟨_, rfl⟩⟩ : splitParts H R))
  have hφ_sp_eq : ∀ ω, φ_sp (fun p => (D ω).part o p.1) = speakerSplitDelay f (D ω) := fun ω => by
    funext r; unfold φ_sp speakerSplitDelay; congr 1
    by_cases h : m.sender = m.host r
    · rw [dite_eq_left h, h, split_self_eq_half hD ω]
    · rw [dite_eq_right h]; set z := pairOf m.sender (m.host r) h
      rcases Sym2.eq_iff.mp (o z).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1]; dsimp only [Draw.part]; rw [h1, h2]
      · have hne : (o z).1.1 ≠ m.sender := by rw [h1]; exact Ne.symm h
        rw [ite_eq_right hne]; dsimp only [Draw.part]; rw [h1, h2]
        linarith [hD.split_swap ω m.sender (m.host r)]
  let φ_rest : ((p : ((splitParts H R)ᶜ : Set (Part H R))) → p.1.Val) → Draw H R :=
    fun x => Draw.ofParts (partExtend (splitParts H R) (zeroDraw.part o) x)
  have hφ_rest_m : Measurable φ_rest :=
    measurable_ofParts.comp (measurable_partExtend _ _)
  have hφ_rest_eq : ∀ ω, φ_rest (fun p => (D ω).part o p.1) = drawZeroSplit (D ω) :=
    fun ω => ofParts_partExtend_split_eq (D ω)
  have hind := ((iIndepFun.indepFun_set₀ disjoint_compl_right (hD.independent o)
    (fun p => (measurable_part o p).comp_aemeasurable hD.aemeasurable)).comp
      hφ_sp_m hφ_rest_m).congr (ae_of_all _ hφ_sp_eq) (ae_of_all _ hφ_rest_eq)
  have hsp_ae : AEMeasurable (fun ω => speakerSplitDelay f (D ω)) P :=
    (measurable_pi_iff.mpr fun r => (((measurable_pi_apply (m.host r)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul_const _)).comp_aemeasurable
      hD.aemeasurable
  have hrest_ae : AEMeasurable (fun ω => drawZeroSplit (D ω)) P := by
    have hcomp : (fun ω => drawZeroSplit (D ω))
        = (fun d : Draw H R => φ_rest fun p => d.part o p.1) ∘ D :=
      funext fun ω => (hφ_rest_eq ω).symm
    rw [hcomp]
    exact (hφ_rest_m.comp (measurable_pi_iff.mpr fun p => measurable_part o p.1)).comp_aemeasurable
      hD.aemeasurable
  exact ⟨hsp_ae, hrest_ae, hind⟩

private theorem measure_prod_le_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) {E : Set (α × β)} (hE : MeasurableSet E)
    {S : Set α} (hS : ∀ᵐ a ∂(P.map X), a ∈ S) {p : ℝ≥0∞}
    (hslice : ∀ a ∈ S, P {ω | (a, Y ω) ∈ E} ≤ p) :
    P {ω | (X ω, Y ω) ∈ E} ≤ p := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.prodMk hY
  have hmap : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hind
  calc P {ω | (X ω, Y ω) ∈ E}
      = P.map (fun ω => (X ω, Y ω)) E := (Measure.map_apply_of_aemeasurable hXY hE).symm
    _ = ((P.map X).prod (P.map Y)) E := by rw [hmap]
    _ = ∫⁻ a, (P.map Y) (Prod.mk a ⁻¹' E) ∂(P.map X) := Measure.prod_apply hE
    _ ≤ ∫⁻ _, p ∂(P.map X) := by
        refine lintegral_mono_ae (hS.mono fun a ha => ?_)
        rw [Measure.map_apply_of_aemeasurable hY (measurable_prodMk_left hE)]
        exact hslice a ha
    _ = p := by rw [lintegral_const, measure_univ, mul_one]

private theorem cum_backlogM_shift_sub {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (ℓ t : Time) :
    backlogM (fun u => X (u + ℓ) - X ℓ) t = backlogM X (t + ℓ) := by
  have hrc : ∀ u, ContinuousWithinAt (fun v => X (v + ℓ) - X ℓ) (Set.Ici u) u := fun u =>
    ((hright (u + ℓ)).comp (f := fun v => v + ℓ)
      (continuousWithinAt_id.add continuousWithinAt_const)
      (fun v hv => by simp only [Set.mem_Ici] at hv ⊢; linarith)).sub continuousWithinAt_const
  rw [backlogM_eq_iSup hrc t, backlogM_eq_iSup hright (t + ℓ)]
  congr 1; funext q
  rw [show t - ((q : ℚ) : ℝ) + ℓ = t + ℓ - ((q : ℚ) : ℝ) by ring]; ring

private theorem cum_evalRedrawnM_shift {C : Time → ℝ} {L : ℤ → ℝ}
    (hright : ∀ t, ContinuousWithinAt C (Set.Ici t) t) {ℓ : Time}
    (hint : ∃ z : ℤ, C ℓ = (z : ℝ)) (t : Time) :
    evalRedrawnM (fun u => C (u + ℓ) - C ℓ) (fun n => L (n + ⌊C ℓ⌋)) t
      = evalRedrawnM C L (t + ℓ) := by
  obtain ⟨z, hz⟩ := hint
  have hrc : ContinuousWithinAt (fun v => C (v + ℓ) - C ℓ) (Set.Ici t) t :=
    ((hright (t + ℓ)).comp (f := fun v => v + ℓ)
      (continuousWithinAt_id.add continuousWithinAt_const)
      (fun v hv => by simp only [Set.mem_Ici] at hv ⊢; linarith)).sub continuousWithinAt_const
  unfold evalRedrawnM
  rw [valueAfter_eq hrc, valueAfter_eq (hright (t + ℓ)), hz, Int.floor_intCast]
  have hsub : C (t + ℓ) - (z : ℝ) = C (t + ℓ) + ((-z : ℤ) : ℝ) := by push_cast; ring
  exact congrArg L (by rw [hsub, Int.floor_add_intCast]; ring)

private theorem cum_trueCapDeliveryM_shiftTime {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Shaped f) (i j : H) (ℓ s_off : Time) (q : ℕ) (c_link c_ch L_cap : ℝ)
    (hTx : ∃ z : ℤ, d.txJitterCount i ℓ = (z : ℝ))
    (hLk : ∃ z : ℤ, d.jitterCount i j ℓ = (z : ℝ))
    (hRx : ∃ z : ℤ, d.rxJitterCount j ℓ = (z : ℝ)) :
    trueCapDeliveryM f c_link c_ch (d.shiftTime m ℓ) i j 0 s_off q L_cap
      = trueCapDeliveryM f c_link c_ch d i j ℓ (ℓ + s_off) q L_cap := by
  classical
  have hs : s_off + ℓ = ℓ + s_off := add_comm s_off ℓ
  have hlv : s_off + backlogM ((d.shiftTime m ℓ).hostPaused i) s_off + ℓ
      = (ℓ + s_off) + backlogM (d.hostPaused i) (ℓ + s_off) := by
    change s_off + backlogM (fun u => d.hostPaused i (u + ℓ) - d.hostPaused i ℓ) s_off + ℓ = _
    rw [cum_backlogM_shift_sub (hd.hostPaused_right i) ℓ s_off, hs]; ring
  set lv0 := s_off + backlogM ((d.shiftTime m ℓ).hostPaused i) s_off
  set lv := (ℓ + s_off) + backlogM (d.hostPaused i) (ℓ + s_off)
  have hrel : lv0 + backlogM ((d.shiftTime m ℓ).linkPaused i j) lv0 + ℓ
      = lv + backlogM (d.linkPaused i j) lv := by
    change lv0 + backlogM (fun u => d.linkPaused i j (u + ℓ) - d.linkPaused i j ℓ) lv0 + ℓ = _
    rw [cum_backlogM_shift_sub (hd.linkPaused_right i j) ℓ lv0, hlv]; linarith [hlv]
  set rel0 := lv0 + backlogM ((d.shiftTime m ℓ).linkPaused i j) lv0
  set rel := lv + backlogM (d.linkPaused i j) lv
  have hsb : backlogM ((d.shiftTime m ℓ).mediumStorm i) lv0 = backlogM (d.mediumStorm i) lv := by
    change backlogM (fun u => d.mediumStorm i (u + ℓ) - d.mediumStorm i ℓ) lv0 = _
    rw [cum_backlogM_shift_sub (hd.mediumStorm_right i) ℓ lv0, hlv]
  have hchb : backlogM (d.shiftTime m ℓ).channelStorm (lv0 + c_ch)
      = backlogM d.channelStorm (lv + c_ch) := by
    change backlogM (fun u => d.channelStorm (u + ℓ) - d.channelStorm ℓ) (lv0 + c_ch) = _
    rw [cum_backlogM_shift_sub hd.channelStorm_right ℓ (lv0 + c_ch),
      show lv0 + c_ch + ℓ = lv + c_ch by linarith]
  have htx :
      evalRedrawnM ((d.shiftTime m ℓ).txJitterCount i) ((d.shiftTime m ℓ).txJitterLevel i) lv0
      = evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) lv := by
    change evalRedrawnM (fun u => d.txJitterCount i (u + ℓ) - d.txJitterCount i ℓ)
      (fun n => d.txJitterLevel i (n + ⌊d.txJitterCount i ℓ⌋)) lv0 = _
    rw [cum_evalRedrawnM_shift (hd.txJitterCount_right i) hTx lv0, hlv]
  have hown :
      evalRedrawnM ((d.shiftTime m ℓ).jitterCount i j) ((d.shiftTime m ℓ).jitterLevel i j) rel0
      = evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) rel := by
    change evalRedrawnM (fun u => d.jitterCount i j (u + ℓ) - d.jitterCount i j ℓ)
      (fun n => d.jitterLevel i j (n + ⌊d.jitterCount i j ℓ⌋)) rel0 = _
    rw [cum_evalRedrawnM_shift (hd.jitterCount_right i j) hLk rel0, hrel]
  set sb0 := backlogM ((d.shiftTime m ℓ).mediumStorm i) lv0
  set chb0 := backlogM (d.shiftTime m ℓ).channelStorm (lv0 + c_ch)
  set jS0 := 1 + (if 0 < sb0 then f.stormJitterFactor i j else 0)
    + (if 0 < chb0 then f.channelJitterFactor i j else 0)
  set arr0 := rel0 + f.stormCoupling i j * sb0 + f.channelCoupling i j * chb0
    + evalRedrawnM ((d.shiftTime m ℓ).txJitterCount i) ((d.shiftTime m ℓ).txJitterLevel i) lv0
    + c_link + jS0 * evalRedrawnM ((d.shiftTime m ℓ).jitterCount i j)
      ((d.shiftTime m ℓ).jitterLevel i j) rel0 + (d.shiftTime m ℓ).pktJitter i j q
  set sb := backlogM (d.mediumStorm i) lv
  set chb := backlogM d.channelStorm (lv + c_ch)
  set jS := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  set arr := rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) lv
    + c_link + jS * evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) rel + d.pktJitter i j q
  have hjS : jS0 = jS := by dsimp only [jS0, jS]; rw [hsb, hchb]
  have hpkt : (d.shiftTime m ℓ).pktJitter i j q = d.pktJitter i j q := rfl
  have harr : arr0 + ℓ = arr := by
    dsimp only [arr0, arr]; rw [hsb, hchb, htx, hjS, hown, hpkt]; linarith [hrel]
  have hrx :
      evalRedrawnM ((d.shiftTime m ℓ).rxJitterCount j) ((d.shiftTime m ℓ).rxJitterLevel j) arr0
      = evalRedrawnM (d.rxJitterCount j) (d.rxJitterLevel j) arr := by
    change evalRedrawnM (fun u => d.rxJitterCount j (u + ℓ) - d.rxJitterCount j ℓ)
      (fun n => d.rxJitterLevel j (n + ⌊d.rxJitterCount j ℓ⌋)) arr0 = _
    rw [cum_evalRedrawnM_shift (hd.rxJitterCount_right j) hRx arr0, harr]
  set rch0 := arr0 + evalRedrawnM ((d.shiftTime m ℓ).rxJitterCount j)
    ((d.shiftTime m ℓ).rxJitterLevel j) arr0
  set rch := arr + evalRedrawnM (d.rxJitterCount j) (d.rxJitterLevel j) arr
  have hrch : rch0 + ℓ = rch := by dsimp only [rch0, rch]; linarith [harr, hrx]
  have hobs : rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0 + ℓ
      = rch + backlogM (d.hostPaused j) rch := by
    change rch0 + backlogM (fun u => d.hostPaused j (u + ℓ) - d.hostPaused j ℓ) rch0 + ℓ = _
    rw [cum_backlogM_shift_sub (hd.hostPaused_right j) ℓ rch0, hrch]; linarith [hrch]
  have hout : backlogM ((d.shiftTime m ℓ).outage i j) rel0 = backlogM (d.outage i j) rel := by
    change backlogM (fun u => d.outage i j (u + ℓ) - d.outage i j ℓ) rel0 = _
    rw [cum_backlogM_shift_sub (hd.outage_right i j) ℓ rel0, hrel]
  have hstl : backlogM ((d.shiftTime m ℓ).stormLoss i j) lv0 = backlogM (d.stormLoss i j) lv := by
    change backlogM (fun u => d.stormLoss i j (u + ℓ) - d.stormLoss i j ℓ) lv0 = _
    rw [cum_backlogM_shift_sub (hd.stormLoss_right i j) ℓ lv0, hlv]
  unfold trueCapDeliveryM; dsimp only
  have hobs0 : rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0 - 0
      = rch + backlogM (d.hostPaused j) rch - ℓ := by linarith [hobs]
  have hcap : (0 + L_cap ≤ rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0)
      ↔ (ℓ + L_cap ≤ rch + backlogM (d.hostPaused j) rch) :=
    ⟨fun h => by linarith [hobs], fun h => by linarith [hobs]⟩
  change (if (0 < backlogM ((d.shiftTime m ℓ).outage i j) rel0
            ∨ ((d.shiftTime m ℓ).dropped i j q = true
              ∨ ((0 < sb0 ∨ 0 < chb0) ∧ 0 < backlogM ((d.shiftTime m ℓ).stormLoss i j) lv0)))
          ∨ 0 + L_cap ≤ rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0
        then none else some (rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0 - 0)) = _
  rw [hout, hsb, hchb, hstl, hobs0]; simp only [hcap]; rfl

private def pktParts {H : Type} {R : ℕ} (i j : H) : Set (Part H R) :=
  {.pktJitter i j} ∪ Set.range (Part.dropped i j)

private def drawReplacePkt {H : Type} [DecidableEq H] {R M_pkt : ℕ} (i j : H)
    (d : Draw H R) (pj : Fin M_pkt → ℝ) (dr : Fin M_pkt → Bool) : Draw H R :=
  { d with
    pktJitter := fun i' j' q =>
      if i' = i ∧ j' = j then if h : q < M_pkt then pj ⟨q, h⟩ else 0 else d.pktJitter i' j' q
    dropped := fun i' j' q =>
      if i' = i ∧ j' = j then if h : q < M_pkt then dr ⟨q, h⟩ else false else d.dropped i' j' q }

private theorem measurable_drawReplacePkt {H : Type} [DecidableEq H] {R M_pkt : ℕ} (i j : H) :
    Measurable fun q : Draw H R × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      drawReplacePkt i j q.1 q.2.1 q.2.2 := by
  let Q := Draw H R × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool))
  have hproj : ∀ {β : Type} [MeasurableSpace β] {proj : Draw H R → β},
      Measurable proj → Measurable fun q : Q => proj q.1 := fun h => h.comp measurable_fst
  refine measurable_draw (g := fun q : Q => drawReplacePkt i j q.1 q.2.1 q.2.2)
    (hproj measurable_draw_split) (hproj measurable_draw_offset)
    (hproj measurable_draw_logRate) (hproj measurable_draw_wander)
    (hproj measurable_draw_deviceLogRate) (hproj measurable_draw_deviceWander)
    (hproj measurable_draw_reportError) (hproj measurable_draw_deviceJitter)
    (hproj measurable_draw_jitterCount) (hproj measurable_draw_jitterLevel)
    (hproj measurable_draw_linkPaused) (hproj measurable_draw_outage)
    ?_ (hproj measurable_draw_hostPaused)
    (hproj measurable_draw_reportQuant) (hproj measurable_draw_reportOutlier)
    (hproj measurable_draw_txJitterCount) (hproj measurable_draw_txJitterLevel)
    (hproj measurable_draw_rxJitterCount) (hproj measurable_draw_rxJitterLevel)
    ?_ (hproj measurable_draw_mediumStorm)
    (hproj measurable_draw_stormLoss) (hproj measurable_draw_channelStorm)
  · refine measurable_pi_iff.mpr fun i' => measurable_pi_iff.mpr fun j' =>
      measurable_pi_iff.mpr fun n => ?_
    dsimp only [drawReplacePkt]
    by_cases h : i' = i ∧ j' = j
    · simp only [h, and_self, ↓reduceIte]
      by_cases hn : n < M_pkt
      · simp only [hn, ↓reduceDIte]
        exact (measurable_pi_apply (⟨n, hn⟩ : Fin M_pkt)).comp (measurable_snd.comp measurable_snd)
      · simp only [hn, ↓reduceDIte]; exact measurable_const
    · simp only [h, ↓reduceIte]
      exact ((measurable_pi_apply n).comp ((measurable_pi_apply j').comp
        ((measurable_pi_apply i').comp measurable_draw_dropped))).comp measurable_fst
  · refine measurable_pi_iff.mpr fun i' => measurable_pi_iff.mpr fun j' =>
      measurable_pi_iff.mpr fun n => ?_
    dsimp only [drawReplacePkt]
    by_cases h : i' = i ∧ j' = j
    · simp only [h, and_self, ↓reduceIte]
      by_cases hn : n < M_pkt
      · simp only [hn, ↓reduceDIte]
        exact (measurable_pi_apply (⟨n, hn⟩ : Fin M_pkt)).comp (measurable_fst.comp measurable_snd)
      · simp only [hn, ↓reduceDIte]; exact measurable_const
    · simp only [h, ↓reduceIte]
      exact ((measurable_pi_apply n).comp ((measurable_pi_apply j').comp
        ((measurable_pi_apply i').comp measurable_draw_pktJitter))).comp measurable_fst

private theorem map_pktSeq_eq_finVal_cum {H : Type} [Countable H] {R M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) {q : Fin M_pkt → ℕ} (hq : Function.Injective q) :
    P.map (fun ω => (fun u : Fin M_pkt => (D ω).pktJitter i j (q u),
        fun u : Fin M_pkt => (D ω).dropped i j (q u)))
      = P.map (fun ω => (fun u : Fin M_pkt => (D ω).pktJitter i j u.val,
        fun u : Fin M_pkt => (D ω).dropped i j u.val)) := by
  have _ := hD.prob; have _ := f.pktJitterLaw_prob i j
  let o := refOrientation H
  have hlaw_p : ∀ (seq : Fin M_pkt → ℕ), Function.Injective seq →
      P.map (fun ω (u : Fin M_pkt) => (D ω).pktJitter i j (seq u))
        = Measure.pi fun _ : Fin M_pkt => f.pktJitterLaw i j := fun seq hseq => by
    have hlaw := hD.pktJitter_law i j
    rw [show (fun ω (u : Fin M_pkt) => (D ω).pktJitter i j (seq u))
        = (fun g : ℕ → ℝ => fun u : Fin M_pkt => g (seq u)) ∘ fun ω => (D ω).pktJitter i j from rfl,
      ← AEMeasurable.map_map_of_aemeasurable
        (measurable_pi_iff.mpr fun u => measurable_pi_apply (seq u)).aemeasurable hlaw.aemeasurable,
      hlaw.map_eq, Measure.map_infinitePi_infinitePi_of_inj hseq, Measure.infinitePi_eq_pi]
  have hlaw_d : ∀ (seq : Fin M_pkt → ℕ), Function.Injective seq →
      P.map (fun ω (u : Fin M_pkt) => (D ω).dropped i j (seq u))
        = Measure.pi fun _ : Fin M_pkt => dropLaw (f.lossProbability i j) := fun seq hseq => by
    have hdrop : iIndepFun (fun n ω => (D ω).dropped i j n) P :=
      (hD.independent o).precomp (g := Part.dropped i j) fun _ _ h => by injection h
    have hi : iIndepFun (fun u : Fin M_pkt => fun ω => (D ω).dropped i j (seq u)) P :=
      hdrop.precomp hseq
    have hm : ∀ u : Fin M_pkt, AEMeasurable (fun ω => (D ω).dropped i j (seq u)) P :=
      fun u => (hD.dropped_law i j (seq u)).aemeasurable
    rw [hi.map_fun_eq_pi_map hm]
    congr 1; funext u; exact (hD.dropped_law i j (seq u)).map_eq
  have hind : ∀ (seq : Fin M_pkt → ℕ),
      IndepFun (fun ω (u : Fin M_pkt) => (D ω).pktJitter i j (seq u))
        (fun ω (u : Fin M_pkt) => (D ω).dropped i j (seq u)) P := fun seq => by
    let S₁ : Set (Part H R) := {.pktJitter i j}
    let S₂ : Set (Part H R) := Set.range (Part.dropped i j)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_singleton_left]; rintro ⟨_, h⟩; cases h
    have h0 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hD.aemeasurable)
    let φ₁ : ((p : S₁) → p.1.Val) → Fin M_pkt → ℝ :=
      fun x u => x ⟨.pktJitter i j, Set.mem_singleton _⟩ (seq u)
    let φ₂ : ((p : S₂) → p.1.Val) → Fin M_pkt → Bool :=
      fun x u => x ⟨.dropped i j (seq u), ⟨seq u, rfl⟩⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun u =>
      (measurable_pi_apply (seq u)).comp
        (measurable_pi_apply (⟨.pktJitter i j, Set.mem_singleton _⟩ : S₁))
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun u =>
      measurable_pi_apply (⟨.dropped i j (seq u), ⟨seq u, rfl⟩⟩ : S₂)
    exact h0.comp hφ₁ hφ₂
  have hae_p : ∀ (seq : Fin M_pkt → ℕ),
      AEMeasurable (fun ω (u : Fin M_pkt) => (D ω).pktJitter i j (seq u)) P := fun seq =>
    aemeasurable_pi_iff.mpr fun u =>
      (measurable_pi_apply (seq u)).comp_aemeasurable (hD.pktJitter_law i j).aemeasurable
  have hae_d : ∀ (seq : Fin M_pkt → ℕ),
      AEMeasurable (fun ω (u : Fin M_pkt) => (D ω).dropped i j (seq u)) P := fun seq =>
    aemeasurable_pi_iff.mpr fun u => (hD.dropped_law i j (seq u)).aemeasurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hae_p q) (hae_d q)).mp (hind q),
    (indepFun_iff_map_prod_eq_prod_map_map (hae_p Fin.val) (hae_d Fin.val)).mp (hind Fin.val),
    hlaw_p q hq, hlaw_p Fin.val Fin.val_injective, hlaw_d q hq, hlaw_d Fin.val Fin.val_injective]

/-- Under a time-shift-invariant block schedule (`sendTime r k u = s_blk k + pktOff r u`), the
split-conditioned epoch miss curve `condEpochMissAt` equals the time-invariant single-block
stationary miss curve `condStationaryBlockMissAt` for EVERY split vector `c_link`. -/
theorem condEpochMissAt_eq_condStationary {H : Type} [DecidableEq H] [Countable H]
    {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ)
    (pktOff : Fin R → Fin M_pkt → Time)
    (hshift : ∀ r k u, sch.sendTime r k u = sch.s_blk k + pktOff r u)
    (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    condEpochMissAt P D f sch c_link L_cap r x
      = condStationaryBlockMissAt P D f c_link pktOff sch.decode L_cap r x := by
  classical
  have _ := hD.prob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let i := m.sender; let j := m.host r
  let evalBlk : Draw H R × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) → ℝ := fun q =>
    blockLateReal x (sch.decode fun u =>
      trueCapDeliveryM f (c_link r) (senderChannelOffset f)
        (drawReplacePkt i j q.1 q.2.1 q.2.2) i j 0 (pktOff r u) u.val L_cap)
  have heval_m : Measurable evalBlk :=
    (measurable_blockLateReal x).comp (sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
      measurable_comp_prod
        (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) i j 0 (pktOff r u) u.val L_cap)
        measurable_const (measurable_drawReplacePkt i j)))
  have heval_eq : ∀ (d : Draw H R) (seq : Fin M_pkt → ℕ),
      evalBlk (drawReplacePkt i j d (fun _ : Fin 0 => 0) (fun _ : Fin 0 => false),
          (fun u => d.pktJitter i j (seq u), fun u => d.dropped i j (seq u)))
        = blockLateReal x (sch.decode fun u =>
            trueCapDeliveryM f (c_link r) (senderChannelOffset f) d i j
              0 (pktOff r u) (seq u) L_cap) := fun d seq => by
    dsimp only [evalBlk]; congr 2; funext u
    unfold trueCapDeliveryM
    dsimp only [drawReplacePkt]
    simp only [and_self, ↓reduceIte, u.isLt, ↓reduceDIte, Fin.eta]
  have hterm : ∀ k : Fin N,
      ∫ ω, blockLateReal x (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P
        = condStationaryBlockMissAt P D f c_link pktOff sch.decode L_cap r x := fun k => by
    let ℓ := sch.s_blk k
    let g0 : Draw H R → ℝ := fun d => blockLateReal x (sch.decode fun u =>
      trueCapDeliveryM f (c_link r) (senderChannelOffset f) d i j
        0 (pktOff r u) (sch.pktSeq r k u) L_cap)
    have hg0_m : Measurable g0 :=
      (measurable_blockLateReal x).comp (sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
        measurable_comp_prod
          (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) i j 0 (pktOff r u)
            (sch.pktSeq r k u) L_cap)
          measurable_const measurable_id))
    have hae_shift : (fun ω => g0 ((D ω).shiftTime m ℓ))
        =ᵐ[P] fun ω => blockLateReal x (trueBlockObs f sch c_link (D ω) r k L_cap) := by
      filter_upwards [(hD.txJitterCount_law i).ae_int_at_dirac_one ℓ,
        (hD.jitterCount_law i j).ae_int_at_dirac_one ℓ,
        (hD.rxJitterCount_law j).ae_int_at_dirac_one ℓ] with ω hTx hLk hRx
      dsimp only [g0, trueBlockObs]
      congr 2; funext u; rw [hshift r k u]
      exact cum_trueCapDeliveryM_shiftTime (hD.shaped ω) i j ℓ (pktOff r u) (sch.pktSeq r k u)
        (c_link r) (senderChannelOffset f) L_cap hTx hLk hRx
    have hstep1 : ∫ ω, blockLateReal x (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P
        = ∫ ω, g0 (D ω) ∂P := by
      rw [← integral_congr_ae hae_shift]
      calc ∫ ω, g0 ((D ω).shiftTime m ℓ) ∂P
          = ∫ d, g0 d ∂(P.map fun ω => (D ω).shiftTime m ℓ) :=
            (integral_map ((measurable_shiftTime m ℓ).comp_aemeasurable hD.aemeasurable)
              hg0_m.aestronglyMeasurable).symm
        _ = ∫ d, g0 d ∂(P.map D) := by rw [hD.map_shiftTime ℓ]
        _ = ∫ ω, g0 (D ω) ∂P := integral_map hD.aemeasurable hg0_m.aestronglyMeasurable
    rw [hstep1]
    let o := refOrientation H
    let baseNoPkt : Draw H R → Draw H R := fun d =>
      drawReplacePkt i j d (fun _ : Fin 0 => 0) (fun _ : Fin 0 => false)
    have hbase_ae : AEMeasurable (fun ω => baseNoPkt (D ω)) P :=
      (measurable_drawReplacePkt (M_pkt := 0) i j).comp_aemeasurable
        (hD.aemeasurable.prodMk
          (aemeasurable_const (b := (fun _ : Fin 0 => (0 : ℝ), fun _ : Fin 0 => false))))
    have hbase_eq_parts : ∀ ω,
        Draw.ofParts (partExtend (pktParts (R := R) i j) (zeroDraw.part o)
          fun p : ((pktParts (R := R) i j)ᶜ : Set (Part H R)) => (D ω).part o p.1)
          = baseNoPkt (D ω) := fun ω => by
      have hfun : partExtend (pktParts (R := R) i j) (zeroDraw.part o)
            (fun p : ((pktParts (R := R) i j)ᶜ : Set (Part H R)) => (D ω).part o p.1)
          = (baseNoPkt (D ω)).part o := by
        funext p; dsimp only [partExtend]
        split_ifs with h
        · rcases h with rfl | ⟨q, rfl⟩
          · funext n; simp [zeroDraw, baseNoPkt, drawReplacePkt, Draw.part]
          · simp [zeroDraw, baseNoPkt, drawReplacePkt, Draw.part]
        · cases p with
          | pktJitter i' j' =>
            have hne : ¬ (i' = i ∧ j' = j) := by rintro ⟨rfl, rfl⟩; exact h (Or.inl rfl)
            funext n; simp [baseNoPkt, drawReplacePkt, Draw.part, hne]
          | dropped i' j' q =>
            have hne : ¬ (i' = i ∧ j' = j) := by rintro ⟨rfl, rfl⟩; exact h (Or.inr ⟨q, rfl⟩)
            dsimp only [baseNoPkt, drawReplacePkt, Draw.part]
            rw [ite_eq_right hne]
          | _ => rfl
      rw [hfun]
      exact Draw.ofParts_eq (baseNoPkt (D ω)) (hD.split_swap ω)
    have hind_seq : ∀ seq : Fin M_pkt → ℕ, IndepFun (fun ω => baseNoPkt (D ω))
        (fun ω => (fun u => (D ω).pktJitter i j (seq u),
          fun u => (D ω).dropped i j (seq u))) P := fun seq => by
      let φ_s : ((p : pktParts (R := R) i j) → p.1.Val) → (Fin M_pkt → ℝ) × (Fin M_pkt → Bool) :=
        fun x => (fun u => x ⟨.pktJitter i j, Or.inl rfl⟩ (seq u),
          fun u => x ⟨.dropped i j (seq u), Or.inr ⟨seq u, rfl⟩⟩)
      have hφ_s_m : Measurable φ_s :=
        (measurable_pi_iff.mpr fun u => (measurable_pi_apply (seq u)).comp
          (measurable_pi_apply (⟨.pktJitter i j, Or.inl rfl⟩ : pktParts (R := R) i j))).prodMk
        (measurable_pi_iff.mpr fun u =>
          measurable_pi_apply (⟨.dropped i j (seq u), Or.inr ⟨seq u, rfl⟩⟩ :
            pktParts (R := R) i j))
      exact ((iIndepFun.indepFun_set₀ disjoint_compl_left (hD.independent o)
        (fun p => (measurable_part o p).comp_aemeasurable hD.aemeasurable)).comp
        (measurable_ofParts.comp (measurable_partExtend _ _)) hφ_s_m).congr
        (ae_of_all _ hbase_eq_parts) (ae_of_all _ fun _ => rfl)
    have hae_s : ∀ seq : Fin M_pkt → ℕ, AEMeasurable (fun ω =>
        (fun u : Fin M_pkt => (D ω).pktJitter i j (seq u),
         fun u : Fin M_pkt => (D ω).dropped i j (seq u))) P := fun seq =>
      (aemeasurable_pi_iff.mpr fun u =>
        (measurable_pi_apply (seq u)).comp_aemeasurable (hD.pktJitter_law i j).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun u => (hD.dropped_law i j (seq u)).aemeasurable)
    have hq_inj : Function.Injective (sch.pktSeq r k) := fun u₁ u₂ h =>
      (Prod.ext_iff.mp (sch.pktSeq_inj r (a₁ := (k, u₁)) (a₂ := (k, u₂)) h)).2
    have hprod_eq : P.map (fun ω => (baseNoPkt (D ω),
          (fun u : Fin M_pkt => (D ω).pktJitter i j (sch.pktSeq r k u),
           fun u : Fin M_pkt => (D ω).dropped i j (sch.pktSeq r k u))))
        = P.map (fun ω => (baseNoPkt (D ω),
          (fun u : Fin M_pkt => (D ω).pktJitter i j u.val,
           fun u : Fin M_pkt => (D ω).dropped i j u.val))) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hbase_ae (hae_s (sch.pktSeq r k))).mp
            (hind_seq (sch.pktSeq r k)),
        (indepFun_iff_map_prod_eq_prod_map_map hbase_ae (hae_s Fin.val)).mp (hind_seq Fin.val),
        map_pktSeq_eq_finVal_cum hD i j hq_inj]
    have h1 := integral_map (hbase_ae.prodMk (hae_s (sch.pktSeq r k))) heval_m.aestronglyMeasurable
    have h2 := integral_map (hbase_ae.prodMk (hae_s Fin.val)) heval_m.aestronglyMeasurable
    rw [hprod_eq] at h1
    have h12 := h1.symm.trans h2
    simp_rw [baseNoPkt, heval_eq] at h12
    exact h12
  unfold condEpochMissAt
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hNpos.ne']

theorem condStationaryBlockMissAt_mem_Icc {H : Type} [DecidableEq H] [Countable H] {R M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (c_link : Fin R → ℝ)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    condStationaryBlockMissAt P D f c_link pktOff decode L_cap r x ∈ Set.Icc (0 : ℝ) 1 := by
  have _ := hD.prob
  have hm : AEMeasurable (fun ω => blockLateReal x (decode fun u =>
      trueCapDeliveryM f (c_link r) (senderChannelOffset f) (D ω)
        m.sender (m.host r) 0 (pktOff r u) u.val L_cap)) P :=
    ((measurable_blockLateReal x).comp (hdec.comp (measurable_pi_iff.mpr fun u =>
      measurable_comp_prod
        (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
          0 (pktOff r u) u.val L_cap)
        measurable_const measurable_id))).comp_aemeasurable hD.aemeasurable
  have hint : Integrable (fun ω => blockLateReal x (decode fun u =>
      trueCapDeliveryM f (c_link r) (senderChannelOffset f) (D ω)
        m.sender (m.host r) 0 (pktOff r u) u.val L_cap)) P :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (blockLateReal_mem_Icc x _).1]; exact (blockLateReal_mem_Icc x _).2)
  exact ⟨integral_nonneg fun ω => (blockLateReal_mem_Icc x _).1,
    (integral_mono hint (integrable_const (1 : ℝ))
      fun ω => (blockLateReal_mem_Icc x _).2).trans_eq (by simp)⟩

theorem condStationaryBlockMissAt_antitone {H : Type} [DecidableEq H] [Countable H] {R M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (c_link : Fin R → ℝ)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (r : Fin R) :
    Antitone (condStationaryBlockMissAt P D f c_link pktOff decode L_cap r) := by
  have _ := hD.prob
  intro x y hxy
  have hint : ∀ z : ℝ, Integrable (fun ω => blockLateReal z (decode fun u =>
      trueCapDeliveryM f (c_link r) (senderChannelOffset f) (D ω)
        m.sender (m.host r) 0 (pktOff r u) u.val L_cap)) P := fun z =>
    (integrable_const (1 : ℝ)).mono'
      (((measurable_blockLateReal z).comp (hdec.comp (measurable_pi_iff.mpr fun u =>
        measurable_comp_prod
          (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
            0 (pktOff r u) u.val L_cap)
          measurable_const measurable_id))).comp_aemeasurable hD.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (blockLateReal_mem_Icc z _).1]; exact (blockLateReal_mem_Icc z _).2)
  exact integral_mono (hint y) (hint x) fun ω => blockLateReal_antitone _ hxy

private theorem measurable_condStationaryBlockMissAt {H : Type} [DecidableEq H] [Countable H]
    {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    Measurable fun c : Fin R → ℝ =>
      condStationaryBlockMissAt P D f c pktOff decode L_cap r x := by
  have _ := hD.prob
  let F : (Fin R → ℝ) × Draw H R → ℝ := fun q =>
    blockLateReal x (decode fun u =>
      trueCapDeliveryM f (q.1 r) (senderChannelOffset f) q.2
        m.sender (m.host r) 0 (pktOff r u) u.val L_cap)
  have hFm : Measurable F :=
    (measurable_blockLateReal x).comp (hdec.comp (measurable_pi_iff.mpr fun u =>
      measurable_comp_prod
        (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
          0 (pktOff r u) u.val L_cap)
        ((measurable_pi_apply r).comp measurable_fst) measurable_snd))
  have heq : (fun c : Fin R → ℝ => condStationaryBlockMissAt P D f c pktOff decode L_cap r x)
      = fun c => ∫ d, F (c, d) ∂(P.map D) := by
    funext c
    have hslice : Measurable fun d : Draw H R => F (c, d) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    exact (integral_map hD.aemeasurable hslice.aestronglyMeasurable).symm
  rw [heq]
  exact hFm.stronglyMeasurable.integral_prod_right'.measurable

/-- Integrating the realized-split stationary miss curve over random `Part.split` recovers
`stationaryBlockMissAt` identically. -/
theorem integral_condStationaryBlockMissAt_eq_stationary {H : Type} [DecidableEq H] [Countable H]
    {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    ∫ ω, condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff decode L_cap r x ∂P
      = stationaryBlockMissAt P D f pktOff decode L_cap r x := by
  have _ := hD.prob
  obtain ⟨hsp, hrest, hind⟩ := indepFun_split_drawZeroSplit hD
  have _ : IsProbabilityMeasure (P.map fun ω => speakerSplitDelay f (D ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsp).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map fun ω => drawZeroSplit (D ω)) :=
    (Measure.isProbabilityMeasure_map_iff hrest).mpr inferInstance
  let F : (Fin R → ℝ) × Draw H R → ℝ := fun q =>
    blockLateReal x (decode fun u =>
      trueCapDeliveryM f (q.1 r) (senderChannelOffset f) q.2
        m.sender (m.host r) 0 (pktOff r u) u.val L_cap)
  have hFm : Measurable F :=
    (measurable_blockLateReal x).comp (hdec.comp (measurable_pi_iff.mpr fun u =>
      measurable_comp_prod
        (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
          0 (pktOff r u) u.val L_cap)
        ((measurable_pi_apply r).comp measurable_fst) measurable_snd))
  have hFint : Integrable F ((P.map fun ω => speakerSplitDelay f (D ω)).prod
      (P.map fun ω => drawZeroSplit (D ω))) :=
    (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (blockLateReal_mem_Icc x _).1]; exact (blockLateReal_mem_Icc x _).2)
  have hmap : P.map (fun ω => (speakerSplitDelay f (D ω), drawZeroSplit (D ω)))
      = (P.map fun ω => speakerSplitDelay f (D ω)).prod (P.map fun ω => drawZeroSplit (D ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hsp hrest).mp hind
  have hslice_eq : ∀ c : Fin R → ℝ,
      ∫ d, F (c, d) ∂(P.map fun ω => drawZeroSplit (D ω))
        = condStationaryBlockMissAt P D f c pktOff decode L_cap r x := fun c => by
    have hsm : Measurable fun d : Draw H R => F (c, d) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hrest hsm.aestronglyMeasurable]; rfl
  have hcm := measurable_condStationaryBlockMissAt hD pktOff hdec L_cap r x
  calc ∫ ω, condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω))
          pktOff decode L_cap r x ∂P
      = ∫ c, condStationaryBlockMissAt P D f c pktOff decode L_cap r x
          ∂(P.map fun ω => speakerSplitDelay f (D ω)) :=
        (integral_map hsp hcm.aestronglyMeasurable).symm
    _ = ∫ c, (∫ d, F (c, d) ∂(P.map fun ω => drawZeroSplit (D ω)))
          ∂(P.map fun ω => speakerSplitDelay f (D ω)) :=
        integral_congr_ae (ae_of_all _ fun c => (hslice_eq c).symm)
    _ = ∫ q, F q ∂((P.map fun ω => speakerSplitDelay f (D ω)).prod
          (P.map fun ω => drawZeroSplit (D ω))) := (integral_prod F hFint).symm
    _ = ∫ q, F q ∂(P.map fun ω => (speakerSplitDelay f (D ω), drawZeroSplit (D ω))) := by
        rw [hmap]
    _ = ∫ ω, F (speakerSplitDelay f (D ω), drawZeroSplit (D ω)) ∂P :=
        integral_map (hsp.prodMk hrest) hFm.aestronglyMeasurable
    _ = stationaryBlockMissAt P D f pktOff decode L_cap r x := rfl

/-! ### 3.4 General-grid one-sided concentration & unconditional Borel–Cantelli (`ε_erm = 0`) -/

private theorem iIndepFun_localBlockMiss_grid {H : Type} [DecidableEq H] {R K N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt)
    {mres : ℕ} {W L_cap : Time} (hws : sch.WellSpaced f mres W L_cap)
    (c_link : Fin R → ℝ) (G : Fin (K + 1) → ℝ) (r : Fin R) (j : Fin (K + 1))
    (b : Fin (mres + 1)) :
    iIndepFun (fun k : {k : Fin N // residueClass mres k = b} =>
      fun ω => blockLateReal (G j) (localBlockObs f sch c_link (D ω) r k.1 W L_cap)) P := by
  let ι := {k : Fin N // residueClass mres k = b}
  let code : ι → ℕ := fun k => k.1.val
  have hcode : Function.Injective code := fun k₁ k₂ h => Subtype.ext (Fin.ext h)
  have hord : ∀ k₁ k₂ : ι, code k₁ < code k₂ →
      sch.s_blk k₁.1 + L_cap + senderChannelOffset f ≤ sch.s_blk k₂.1 - W := by
    intro k₁ k₂ hlt; dsimp only [code] at hlt
    have hm1 : k₁.1.val % (mres + 1) = b.val := congrArg Fin.val k₁.2
    have hm2 : k₂.1.val % (mres + 1) = b.val := congrArg Fin.val k₂.2
    have hd1 : (mres + 1) * (k₁.1.val / (mres + 1)) + b.val = k₁.1.val := by
      rw [← hm1]; exact Nat.div_add_mod _ _
    have hd2 : (mres + 1) * (k₂.1.val / (mres + 1)) + b.val = k₂.1.val := by
      rw [← hm2]; exact Nat.div_add_mod _ _
    have hdiv : k₁.1.val / (mres + 1) + 1 ≤ k₂.1.val / (mres + 1) := by
      by_contra hge; push Not at hge
      have hmul := Nat.mul_le_mul_left (mres + 1) (Nat.le_of_lt_succ hge); omega
    have hstep : k₁.1.val + (mres + 1) ≤ k₂.1.val := by
      have hmul := Nat.mul_le_mul_left (mres + 1) hdiv
      have hdist : (mres + 1) * (k₁.1.val / (mres + 1) + 1)
          = (mres + 1) * (k₁.1.val / (mres + 1)) + (mres + 1) := by ring
      omega
    exact hws.sep k₁.1 k₂.1 hstep
  have hwin := iIndepFun_linkWindowData hD m.sender (m.host r) (ι := ι) code hcode
    (a := fun k => sch.s_blk k.1 - W) (b := fun k => sch.s_blk k.1 + L_cap + senderChannelOffset f)
    (fun k => sub_nonneg.mpr (hws.s_blk_ge k.1))
    (fun k => by linarith [hws.W_nonneg, hws.L_cap_nonneg, senderChannelOffset_nonneg f])
    hord (fun k => sch.pktSeq r k.1)
    (fun ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (sch.pktSeq_inj r (a₁ := (k₁.1, u₁)) (a₂ := (k₂.1, u₂)) h)
      exact Prod.ext (Subtype.ext h1) h2)
  have hloc_m : ∀ k : ι, Measurable (localBlockObsOfWin f sch c_link r k.1 L_cap) := fun k => by
    unfold localBlockObsOfWin
    exact sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
      measurable_comp_prod
        (measurable_localCapDelivery f (senderChannelOffset f) m.sender (m.host r)
          (sch.s_blk k.1) (sch.sendTime r k.1 u) u L_cap)
        measurable_const measurable_id)
  exact hwin.comp (fun k w => blockLateReal (G j) (localBlockObsOfWin f sch c_link r k.1 L_cap w))
    fun k => (measurable_blockLateReal (G j)).comp (hloc_m k)

/-- **Unconditional fixed-split one-sided empirical miss-rate concentration on ANY grid
`G : Fin (K + 1) → ℝ`** directly from `StreamingWorld.Prior` (zero mixing assumptions). -/
theorem streaming_grid_oneSided_gt_le_fixedSplit {H : Type} [DecidableEq H] [Countable H]
    {R K N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    (G : Fin (K + 1) → ℝ) (j_ref : Fin R → Fin (K + 1)) {ε : ℝ} (hε : 0 ≤ ε) :
    let p_emp := fun ω => scheduleGridEmpMiss f sch G c_link (D ω) L_cap
    let p_true := condEpochMissAt P D f sch c_link L_cap
    P {ω | (∃ r j, ε + epochLinkMixRate spec W < p_true r (G j) - p_emp ω r j)
        ∨ (∃ r, ε + epochLinkMixRate spec W < p_emp ω r (j_ref r) - p_true r (G (j_ref r)))}
      ≤ ENNReal.ofReal (epochMixProb spec N W + gridErmHoeffdingBound R K N mres ε) := by
  have _ := hD.prob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let miss : Fin R → Fin N → Fin (K + 1) → Ω → ℝ := fun r k j ω =>
    blockLateReal (G j) (localBlockObs f sch c_link (D ω) r k W L_cap)
  have hmiss_ae : ∀ r k j, AEMeasurable (miss r k j) P := fun r k j => by
    have hloc_m : Measurable (localBlockObsOfWin f sch c_link r k L_cap) := by
      unfold localBlockObsOfWin
      exact sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
        measurable_comp_prod
          (measurable_localCapDelivery f (senderChannelOffset f) m.sender (m.host r)
            (sch.s_blk k) (sch.sendTime r k u) u L_cap)
          measurable_const measurable_id)
    have hwin_m : Measurable fun d : Draw H R =>
        linkWindowData d m.sender (m.host r) (sch.s_blk k - W)
          (sch.s_blk k + L_cap + senderChannelOffset f) (sch.pktSeq r k) k.val := by
      have hm := measurable_windowPath (sch.s_blk k - W)
        (sch.s_blk k + L_cap + senderChannelOffset f)
      have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
        measurable_from_prod_countable_left fun z => measurable_pi_apply z
      have hloc : ∀ {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ},
          Measurable C → Measurable L →
          Measurable fun d => localLevel (C d) (L d) (sch.s_blk k - W)
            (sch.s_blk k + L_cap + senderChannelOffset f) k.val := fun hC hL =>
        measurable_pi_iff.mpr fun n =>
          hev.comp (hL.prodMk ((measurable_windowLevelIdx _ _ k.val n).comp hC))
      have hHP : Measurable fun d : Draw H R => d.hostPaused := measurable_draw_hostPaused
      have hLP : Measurable fun d : Draw H R => d.linkPaused := measurable_draw_linkPaused
      have hOU : Measurable fun d : Draw H R => d.outage := measurable_draw_outage
      have hMS : Measurable fun d : Draw H R => d.mediumStorm := measurable_draw_mediumStorm
      have hCS : Measurable fun d : Draw H R => d.channelStorm := measurable_draw_channelStorm
      have hSL : Measurable fun d : Draw H R => d.stormLoss := measurable_draw_stormLoss
      have hTC : Measurable fun d : Draw H R => d.txJitterCount := measurable_draw_txJitterCount
      have hTL : Measurable fun d : Draw H R => d.txJitterLevel := measurable_draw_txJitterLevel
      have hJC : Measurable fun d : Draw H R => d.jitterCount := measurable_draw_jitterCount
      have hJL : Measurable fun d : Draw H R => d.jitterLevel := measurable_draw_jitterLevel
      have hRC : Measurable fun d : Draw H R => d.rxJitterCount := measurable_draw_rxJitterCount
      have hRL : Measurable fun d : Draw H R => d.rxJitterLevel := measurable_draw_rxJitterLevel
      have hPJ : Measurable fun d : Draw H R => d.pktJitter := measurable_draw_pktJitter
      have hDR : Measurable fun d : Draw H R => d.dropped := measurable_draw_dropped
      have g1 := ((hm.comp ((measurable_pi_apply m.sender).comp hHP)).prodMk
          (hm.comp ((measurable_pi_apply (m.host r)).comp hHP))).prodMk
        ((hm.comp ((measurable_pi_apply (m.host r)).comp
            ((measurable_pi_apply m.sender).comp hLP))).prodMk
          (hm.comp ((measurable_pi_apply (m.host r)).comp
            ((measurable_pi_apply m.sender).comp hOU))))
      have g2 := ((hm.comp ((measurable_pi_apply m.sender).comp hMS)).prodMk
          (hm.comp hCS)).prodMk
        (hm.comp ((measurable_pi_apply (m.host r)).comp
          ((measurable_pi_apply m.sender).comp hSL)))
      have g3 := ((hm.comp ((measurable_pi_apply m.sender).comp hTC)).prodMk
          (hm.comp ((measurable_pi_apply (m.host r)).comp
            ((measurable_pi_apply m.sender).comp hJC)))).prodMk
        (hm.comp ((measurable_pi_apply (m.host r)).comp hRC))
      have g4 := ((hloc ((measurable_pi_apply m.sender).comp hTC)
            ((measurable_pi_apply m.sender).comp hTL)).prodMk
          (hloc ((measurable_pi_apply (m.host r)).comp
              ((measurable_pi_apply m.sender).comp hJC))
            ((measurable_pi_apply (m.host r)).comp
              ((measurable_pi_apply m.sender).comp hJL)))).prodMk
        (hloc ((measurable_pi_apply (m.host r)).comp hRC)
          ((measurable_pi_apply (m.host r)).comp hRL))
      have g5 := (measurable_pi_iff.mpr fun u => (measurable_pi_apply (sch.pktSeq r k u)).comp
            ((measurable_pi_apply (m.host r)).comp
              ((measurable_pi_apply m.sender).comp hPJ))).prodMk
        (measurable_pi_iff.mpr fun u => (measurable_pi_apply (sch.pktSeq r k u)).comp
          ((measurable_pi_apply (m.host r)).comp
            ((measurable_pi_apply m.sender).comp hDR)))
      exact (measurable_linkWindowData_ofTuple M_pkt).comp
        (g1.prodMk (g2.prodMk (g3.prodMk (g4.prodMk g5))))
    exact ((measurable_blockLateReal (G j)).comp (hloc_m.comp hwin_m)).comp_aemeasurable
      hD.aemeasurable
  have hcouple_blk : ∀ ω r k, ω ∉ linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k) →
      localBlockObs f sch c_link (D ω) r k W L_cap = trueBlockObs f sch c_link (D ω) r k L_cap :=
    fun ω r k hg => by
      unfold localBlockObs localBlockObsOfWin trueBlockObs; congr 1; funext u
      exact localCapDelivery_eq_trueCapDeliveryM (hD.shaped ω) (hc r) (senderChannelOffset_nonneg f)
        (by linarith [hws.W_nonneg]) (hws.sendTime_mem r k u).1 (hws.sendTime_mem r k u).2
        le_rfl hg (sch.pktSeq r k) u k.val
  have hmean : ∀ r j,
      |meanTailAvg P (miss r) j - condEpochMissAt P D f sch c_link L_cap r (G j)|
        ≤ epochLinkMixRate spec W := fun r j => by
    have hterm : ∀ k : Fin N,
        |∫ ω, miss r k j ω ∂P
          - ∫ ω, blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P|
          ≤ (spec r).blockFailProb W := fun k => by
      set E := linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k)
      have hLocI : Integrable (miss r k j) P :=
        (integrable_const (1 : ℝ)).mono' (hmiss_ae r k j).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (blockLateReal_mem_Icc _ _).1]
            exact (blockLateReal_mem_Icc _ _).2)
      have hTruM : AEMeasurable (fun ω =>
          blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap)) P :=
        ((measurable_blockLateReal (G j)).comp (sch.decode_measurable.comp
          (measurable_pi_iff.mpr fun u =>
            measurable_comp_prod
              (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
                (sch.s_blk k) (sch.sendTime r k u) (sch.pktSeq r k u) L_cap)
              measurable_const measurable_id))).comp_aemeasurable hD.aemeasurable
      have hTruI : Integrable (fun ω =>
          blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap)) P :=
        (integrable_const (1 : ℝ)).mono' hTruM.aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (blockLateReal_mem_Icc _ _).1]
            exact (blockLateReal_mem_Icc _ _).2)
      have hEm : MeasurableSet (toMeasurable P E) := measurableSet_toMeasurable P E
      have hpt : ∀ ω, |miss r k j ω
            - blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap)|
          ≤ (toMeasurable P E).indicator (fun _ => (1 : ℝ)) ω := fun ω => by
        by_cases hω : ω ∈ toMeasurable P E
        · rw [Set.indicator_of_mem hω]
          have h1 := blockLateReal_mem_Icc (G j) (localBlockObs f sch c_link (D ω) r k W L_cap)
          have h2 := blockLateReal_mem_Icc (G j) (trueBlockObs f sch c_link (D ω) r k L_cap)
          exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        · rw [Set.indicator_of_notMem hω]
          have hg : ω ∉ E := fun hE => hω (subset_toMeasurable P E hE)
          dsimp only [miss]; rw [hcouple_blk ω r k hg, sub_self, abs_zero]
      have hmeasE : P E ≤ ENNReal.ofReal ((spec r).blockFailProb W) := by
        simpa only [sub_sub_cancel] using measure_linkMixBad_le hD (spec r)
          (a := sch.s_blk k - W) (s := sch.s_blk k) (by linarith [hws.W_nonneg])
      calc |∫ ω, miss r k j ω ∂P
              - ∫ ω, blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P|
          = |∫ ω, (miss r k j ω
              - blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap)) ∂P| := by
            rw [integral_sub hLocI hTruI]
        _ ≤ ∫ ω, |miss r k j ω
              - blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap)| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, (toMeasurable P E).indicator (fun _ => (1 : ℝ)) ω ∂P :=
            integral_mono (hLocI.sub hTruI).abs ((integrable_const (1 : ℝ)).indicator hEm) hpt
        _ = P.real (toMeasurable P E) := by
            rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one]
        _ = P.real E := by simp only [Measure.real, measure_toMeasurable]
        _ ≤ (spec r).blockFailProb W :=
            ENNReal.toReal_le_of_le_ofReal ((spec r).blockFailProb_nonneg W) hmeasE
    have havg : |meanTailAvg P (miss r) j - condEpochMissAt P D f sch c_link L_cap r (G j)|
        ≤ (spec r).blockFailProb W := by
      unfold meanTailAvg condEpochMissAt
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * |∑ k : Fin N, _|
          ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |∫ ω, miss r k j ω ∂P
              - ∫ ω, blockLateReal (G j) (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (spec r).blockFailProb W :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
        _ = (spec r).blockFailProb W := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
    exact havg.trans (Finset.single_le_sum (f := fun r' => (spec r').blockFailProb W)
      (fun r' _ => (spec r').blockFailProb_nonneg W) (Finset.mem_univ r))
  have hsub : {ω | (∃ r j, ε + epochLinkMixRate spec W
              < condEpochMissAt P D f sch c_link L_cap r (G j)
                - scheduleGridEmpMiss f sch G c_link (D ω) L_cap r j)
          ∨ (∃ r, ε + epochLinkMixRate spec W
              < scheduleGridEmpMiss f sch G c_link (D ω) L_cap r (j_ref r)
                - condEpochMissAt P D f sch c_link L_cap r (G (j_ref r)))}
      ⊆ epochMixBad spec D sch W ∪ ⋃ r : Fin R,
          {ω | (∃ j : Fin (K + 1), ε < meanTailAvg P (miss r) j - empTailAvg (miss r) ω j)
              ∨ ε < empTailAvg (miss r) ω (j_ref r) - meanTailAvg P (miss r) (j_ref r)} := by
    intro ω hω
    by_cases hbad : ω ∈ epochMixBad spec D sch W
    · exact Or.inl hbad
    · refine Or.inr ?_
      have heq : ∀ r j, scheduleGridEmpMiss f sch G c_link (D ω) L_cap r j
          = empTailAvg (miss r) ω j := fun r j => by
        unfold scheduleGridEmpMiss empTailAvg; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hgk : ω ∉ linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k) := fun hb =>
          hbad (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨k, hb⟩⟩)
        dsimp only [miss]; rw [hcouple_blk ω r k hgk]
      rcases hω with ⟨r, j, hlt⟩ | ⟨r, hlt⟩
      · rw [heq r j] at hlt
        exact Set.mem_iUnion.mpr ⟨r, Or.inl ⟨j, by linarith [(abs_le.mp (hmean r j)).1]⟩⟩
      · rw [heq r (j_ref r)] at hlt
        exact Set.mem_iUnion.mpr ⟨r, Or.inr (by linarith [(abs_le.mp (hmean r (j_ref r))).2])⟩
  calc P _ ≤ P (epochMixBad spec D sch W ∪ ⋃ r : Fin R,
            {ω | (∃ j : Fin (K + 1), ε < meanTailAvg P (miss r) j - empTailAvg (miss r) ω j)
                ∨ ε < empTailAvg (miss r) ω (j_ref r) - meanTailAvg P (miss r) (j_ref r)}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (epochMixProb spec N W) + ∑ _r : Fin R,
          ENNReal.ofReal ((((K + 1 : ℕ) : ℝ) + 1) * ((mres : ℝ) + 1)
            * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
        (measure_union_le _ _).trans (add_le_add (measure_epochMixBad_le hD spec sch hws.W_nonneg)
          ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun r _ =>
            measure_oneSided_empTail_gt_le hN mres (miss r) (hmiss_ae r)
              (fun k j _ => blockLateReal_mem_Icc _ _)
              (iIndepFun_localBlockMiss_grid hD sch hws c_link G r)
              (fun _ => rfl) (j_ref r) hε)))
    _ = ENNReal.ofReal (epochMixProb spec N W + gridErmHoeffdingBound R K N mres ε) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R),
          ← ENNReal.ofReal_add (epochMixProb_nonneg spec N W) (by positivity)]
        rfl

/-- **Unconditional 24-part `StreamingWorld.Prior` one-sided concentration on ANY grid `G`**
(including random `Part.split` and `Part.channelStorm`, via `Draw.ofParts` Tonelli). -/
theorem streaming_grid_oneSided_gt_le_uncond {H : Type} [DecidableEq H] [Countable H]
    {R K N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap)
    (pktOff : Fin R → Fin M_pkt → Time)
    (hshift : ∀ r k u, sch.sendTime r k u = sch.s_blk k + pktOff r u)
    (G : Fin (K + 1) → ℝ) (j_ref : Fin R → Fin (K + 1)) {ε : ℝ} (hε : 0 ≤ ε) :
    let p_emp := fun ω => scheduleGridEmpMiss f sch G (speakerSplitDelay f (D ω)) (D ω) L_cap
    let p_cond := fun ω =>
      condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff sch.decode L_cap
    P {ω | (∃ r j, ε + epochLinkMixRate spec W < p_cond ω r (G j) - p_emp ω r j)
        ∨ (∃ r, ε + epochLinkMixRate spec W < p_emp ω r (j_ref r) - p_cond ω r (G (j_ref r)))}
      ≤ ENNReal.ofReal (epochMixProb spec N W + gridErmHoeffdingBound R K N mres ε) := by
  have _ := hD.prob
  obtain ⟨hsp, hrest, hind⟩ := indepFun_split_drawZeroSplit hD
  let E : Set ((Fin R → ℝ) × Draw H R) := {q |
    (∃ r j, ε + epochLinkMixRate spec W
        < condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G j)
          - scheduleGridEmpMiss f sch G q.1 q.2 L_cap r j)
    ∨ (∃ r, ε + epochLinkMixRate spec W
        < scheduleGridEmpMiss f sch G q.1 q.2 L_cap r (j_ref r)
          - condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G (j_ref r)))}
  have hemp_m : ∀ r j, Measurable fun q : (Fin R → ℝ) × Draw H R =>
      scheduleGridEmpMiss f sch G q.1 q.2 L_cap r j := fun r j =>
    (Finset.measurable_sum Finset.univ fun k _ =>
      (measurable_blockLateReal (G j)).comp (sch.decode_measurable.comp
        (measurable_pi_iff.mpr fun u =>
          measurable_comp_prod
            (measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
              (sch.s_blk k) (sch.sendTime r k u) (sch.pktSeq r k u) L_cap)
            ((measurable_pi_apply r).comp measurable_fst) measurable_snd))).const_mul _
  have hcond_m : ∀ r j, Measurable fun q : (Fin R → ℝ) × Draw H R =>
      condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G j) := fun r j =>
    (measurable_condStationaryBlockMissAt hD pktOff sch.decode_measurable L_cap r (G j)).comp
      measurable_fst
  have hE_m : MeasurableSet E := by
    have h1 : MeasurableSet {q : (Fin R → ℝ) × Draw H R | ∃ r j, ε + epochLinkMixRate spec W
        < condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G j)
          - scheduleGridEmpMiss f sch G q.1 q.2 L_cap r j} := by
      rw [show {q : (Fin R → ℝ) × Draw H R | _} = ⋃ r : Fin R, ⋃ j : Fin (K + 1),
          {q | ε + epochLinkMixRate spec W
            < condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G j)
              - scheduleGridEmpMiss f sch G q.1 q.2 L_cap r j} by ext; simp]
      exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun j =>
        measurableSet_lt measurable_const ((hcond_m r j).sub (hemp_m r j))
    have h2 : MeasurableSet {q : (Fin R → ℝ) × Draw H R | ∃ r, ε + epochLinkMixRate spec W
        < scheduleGridEmpMiss f sch G q.1 q.2 L_cap r (j_ref r)
          - condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G (j_ref r))} := by
      rw [show {q : (Fin R → ℝ) × Draw H R | _} = ⋃ r : Fin R,
          {q | ε + epochLinkMixRate spec W
            < scheduleGridEmpMiss f sch G q.1 q.2 L_cap r (j_ref r)
              - condStationaryBlockMissAt P D f q.1 pktOff sch.decode L_cap r (G (j_ref r))}
        by ext; simp]
      exact MeasurableSet.iUnion fun r =>
        measurableSet_lt measurable_const ((hemp_m r (j_ref r)).sub (hcond_m r (j_ref r)))
    exact h1.union h2
  have hae_nn : ∀ᵐ c ∂(P.map fun ω => speakerSplitDelay f (D ω)), ∀ r, 0 ≤ c r := by
    have hS : MeasurableSet {c : Fin R → ℝ | ∀ r, 0 ≤ c r} := by
      rw [show {c : Fin R → ℝ | ∀ r, 0 ≤ c r}
          = ⋂ r : Fin R, (fun c : Fin R → ℝ => c r) ⁻¹' Set.Ici 0 by ext; simp]
      exact MeasurableSet.iInter fun r => measurable_pi_apply r measurableSet_Ici
    exact (ae_map_iff hsp hS).mpr (ae_of_all _ fun ω r => speakerSplitDelay_nonneg (hD.shaped ω) r)
  have hslice : ∀ c : Fin R → ℝ, (∀ r, 0 ≤ c r) →
      P {ω | (c, drawZeroSplit (D ω)) ∈ E}
        ≤ ENNReal.ofReal (epochMixProb spec N W + gridErmHoeffdingBound R K N mres ε) :=
    fun c hc => by
      have hcongr : {ω | (c, drawZeroSplit (D ω)) ∈ E}
          = {ω | (∃ r j, ε + epochLinkMixRate spec W
                < condEpochMissAt P D f sch c L_cap r (G j)
                  - scheduleGridEmpMiss f sch G c (D ω) L_cap r j)
              ∨ (∃ r, ε + epochLinkMixRate spec W
                < scheduleGridEmpMiss f sch G c (D ω) L_cap r (j_ref r)
                  - condEpochMissAt P D f sch c L_cap r (G (j_ref r)))} := by
        ext ω; simp only [E, Set.mem_ofPred_eq]
        have hst : ∀ r x, condStationaryBlockMissAt P D f c pktOff sch.decode L_cap r x
            = condEpochMissAt P D f sch c L_cap r x :=
          fun r x => (condEpochMissAt_eq_condStationary hD hN sch c pktOff hshift L_cap r x).symm
        simp only [hst]; rfl
      rw [hcongr]
      exact streaming_grid_oneSided_gt_le_fixedSplit hD hN spec sch hws hc G j_ref hε
  exact measure_prod_le_of_indepFun hsp hrest hind hE_m (S := {c : Fin R → ℝ | ∀ r, 0 ≤ c r})
    hae_nn hslice

/-- **Unconditional Borel–Cantelli eventual excess-risk bound on ANY grid `G : Fin (K + 1) → ℝ`**
directly from the 24-part `StreamingWorld.Prior` (including random `Part.split` and
`Part.channelStorm`): for every `ε > 0`, almost surely there exists `E₀(ω)` such that for all
`e ≥ E₀(ω)`, cumulative ERM on the first `N e` blocks is within `2 * wTail * ε` of
`gridObjRef (D_cond (speakerSplitDelay f (D ω))) m_ref j_ref`. -/
theorem streaming_cumulative_grid_ae_eventually_le {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) {wTail : ℝ} (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    let D_cond := fun ω r x =>
      wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      gridErmLevels cw L_tgt wTail G (realCumulativeEmpMiss f st G (D ω) L_cap (N e))
    ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)
        ≤ gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref + 2 * wTail * ε := by
  have _ := hD.prob
  intro D_cond L_cum
  refine cumulative_erm_ae_eventually_le (w := wTail) (ε := ε) ?_
  obtain ⟨C_sep, hC_sep_pos, hC_sep_dec, hC_sep_off⟩ :=
    exists_logResidue_coeff (W_off := L_cap + senderChannelOffset f) hθ hreg.δ_pos
  set W_e : ℕ → ℝ := fun e =>
    (logResidueStride C_sep e : ℝ) * δ_blk - (L_cap + senderChannelOffset f)
  have hmix_zero := tendsto_logStride_mixRate_zero spec hreg.δ_pos.le hdec hC_sep_dec hC_sep_off
  have hpre_zero := tendsto_logStride_prefixRatio_zero (C_sep := C_sep) hN0 hN_lb
  have h2B := eventually_two_mul_logStride_le (C_sep := C_sep) hN0 hN_lb
  have hev_all : ∀ᶠ e : ℕ in atTop,
      2 * logResidueStride C_sep e ≤ N e
      ∧ epochLinkMixRate spec (W_e e) ≤ ε / 3
      ∧ (logResidueStride C_sep e : ℝ) / (N e : ℝ) ≤ ε / 3 := by
    filter_upwards [h2B, hmix_zero.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 3)),
      hpre_zero.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 3))] with e h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨e₀, he₀⟩ := eventually_atTop.mp hev_all
  have hsum_mix : Summable fun e : ℕ =>
      epochMixProb spec (N e - logResidueStride C_sep e) (W_e e) :=
    summable_logStride_epochMixProb spec hreg.δ_pos.le hdec hC_sep_dec hC_sep_off
      (N := fun e => N e - logResidueStride C_sep e) (C_N := C_N) fun e =>
        le_trans (by exact_mod_cast Nat.sub_le (N e) (logResidueStride C_sep e)) (hN_ub e)
  have hsum_hoeff := summable_logStride_gridHoeffding R K hC_sep_pos hN0 hN_lb
    (ε := ε / 3) (by positivity)
  let f_bd : ℕ → ℝ := fun e =>
    (if e < e₀ then (1 : ℝ) else 0)
      + (epochMixProb spec (N e - logResidueStride C_sep e) (W_e e)
        + gridErmHoeffdingBound R K (N e - logResidueStride C_sep e)
            (logResidueParam C_sep e) (ε / 3))
  have hsum_real : Summable f_bd :=
    (summable_of_ne_finset_zero (s := Finset.range e₀) fun e he => by
      simp [Finset.mem_range.not.mp he]).add (hsum_mix.add hsum_hoeff)
  have hterm_le : ∀ e : ℕ,
      P {ω | gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref + 2 * wTail * ε
          < coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)}
        ≤ ENNReal.ofReal (f_bd e) := fun e => by
    dsimp only [f_bd]
    by_cases he : e < e₀
    · simp only [he, ↓reduceIte]
      calc P _ ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (1 + (epochMixProb spec _ _ + gridErmHoeffdingBound _ _ _ _ _)) :=
            ENNReal.ofReal_le_ofReal (by
              linarith [epochMixProb_nonneg spec (N e - logResidueStride C_sep e) (W_e e),
                gridErmHoeffdingBound_nonneg R K (N e - logResidueStride C_sep e)
                  (logResidueParam C_sep e) (ε / 3)])
    · simp only [he, ↓reduceIte, zero_add]
      obtain ⟨h2Be, hmix_e, hpre_e⟩ := he₀ e (not_lt.mp he)
      have hBpos : 0 < logResidueStride C_sep e := logResidueStride_pos hC_sep_pos e
      have hKN : logResidueStride C_sep e < N e := by omega
      have hN'pos : 0 < N e - logResidueStride C_sep e := by omega
      let schS := st.suffixSchedule (logResidueStride C_sep e) (N e)
      have hws := hreg.suffix_wellSpaced f hC_sep_pos hC_sep_off e (N e)
      have hshiftS : ∀ r k u, schS.sendTime r k u = schS.s_blk k + pktOff r u :=
        fun r k u => hreg.sendTime_eq r (logResidueStride C_sep e + k.val) u
      have hsub : {ω | gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref + 2 * wTail * ε
              < coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)}
          ⊆ {ω | (∃ r j, ε / 3 + epochLinkMixRate spec (W_e e)
                < condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode
                    L_cap r (G j)
                  - scheduleGridEmpMiss f schS G (speakerSplitDelay f (D ω)) (D ω) L_cap r j)
              ∨ (∃ r, ε / 3 + epochLinkMixRate spec (W_e e)
                < scheduleGridEmpMiss f schS G (speakerSplitDelay f (D ω)) (D ω) L_cap r (j_ref r)
                  - condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode
                    L_cap r (G (j_ref r)))} := by
        intro ω hω
        by_contra hgood
        simp only [Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hgood
        have hstab : ∀ r j,
            |realCumulativeEmpMiss f st G (D ω) L_cap (N e) r j
              - scheduleGridEmpMiss f schS G (speakerSplitDelay f (D ω)) (D ω) L_cap r j|
              ≤ (logResidueStride C_sep e : ℝ) / (N e : ℝ) := fun r j =>
          abs_prefixAvg_sub_suffixAvg_le hKN
            (a := fun k => blockLateReal (G j) (st.decode fun u =>
              trueCapDeliveryM f (speakerSplitDelay f (D ω) r) (senderChannelOffset f) (D ω)
                m.sender (m.host r) (st.s_blk k) (st.sendTime r k u) (st.pktSeq r k u) L_cap))
            (fun _ => blockLateReal_mem_Icc _ _)
        have hdet := gridErmLevels_trueObj_le_of_oneSided hR cw L_tgt (δ := ε) hw G
          (condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap)
          (realCumulativeEmpMiss f st G (D ω) L_cap (N e)) m_ref j_ref
          (fun r j => by linarith [(abs_le.mp (hstab r j)).1, hgood.1 r j, hmix_e, hpre_e])
          (fun r => by linarith [(abs_le.mp (hstab r (j_ref r))).2, hgood.2 r, hmix_e, hpre_e])
        change coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)
          ≤ gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref + 2 * (wTail * ε) at hdet
        linarith [Set.mem_ofPred_eq.mp hω]
      exact (measure_mono hsub).trans
        (streaming_grid_oneSided_gt_le_uncond hD hN'pos spec schS hws pktOff hshiftS G j_ref
          (by positivity))
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' e : ℕ, f_bd e)) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun e => add_nonneg (by split_ifs <;> norm_num)
    (add_nonneg (epochMixProb_nonneg spec _ _) (gridErmHoeffdingBound_nonneg _ _ _ _ _))) hsum_real]
  exact tsum_le_tsum hterm_le

/-- **Unconditional zero asymptotic excess risk (`ε_erm = 0`) on ANY monotone grid `G`**
(`streaming_cumulative_grid_ae_limsup_le`): almost surely under the full 24-part
`StreamingWorld.Prior`, `limsup_e ofReal (coupledObj (D_cond ω) (L_cum ω e)) ≤ ofReal
(gridObjRef (D_cond ω) m_ref j_ref)`. -/
theorem streaming_cumulative_grid_ae_limsup_le {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) {wTail : ℝ} (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    let D_cond := fun ω r x =>
      wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      gridErmLevels cw L_tgt wTail G (realCumulativeEmpMiss f st G (D ω) L_cap (N e))
    ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ => ENNReal.ofReal (coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)))
        atTop ≤ ENNReal.ofReal (gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref) := by
  have _ := hD.prob
  intro D_cond L_cum
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)
        ≤ gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref + 2 * wTail * (1 / ((n : ℝ) + 1)) :=
    fun n => streaming_cumulative_grid_ae_eventually_le hD hR spec hθ hdec st pktOff hreg
      hN0 hN_lb hN_ub cw L_tgt hw G m_ref j_ref (by positivity)
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  have hlim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref
        + 2 * wTail * (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal (gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h0 : Tendsto (fun n : ℕ => 2 * wTail * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * wTail)
    simpa only [add_zero] using (tendsto_const_nhds (x := _)).add h0
  refine ge_of_tendsto' hlim fun n => ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  exact (hω n).mono fun e he => ENNReal.ofReal_le_ofReal he

/-- **Unconditional zero asymptotic excess risk at any constant equalized grid level `G j₀`**
(`streaming_cumulative_grid_ae_limsup_const_le`, zero `c.sync * Δ²` error). -/
theorem streaming_cumulative_grid_ae_limsup_const_le {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) {wTail : ℝ} (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (j₀ : Fin (K + 1)) :
    let D_cond := fun ω r x =>
      wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      gridErmLevels cw L_tgt wTail G (realCumulativeEmpMiss f st G (D ω) L_cap (N e))
    ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ => ENNReal.ofReal (coupledObj R cw L_tgt (D_cond ω) (L_cum ω e)))
        atTop ≤ ENNReal.ofReal (coupledObj R cw L_tgt (D_cond ω) (fun _ => G j₀)) := by
  simpa only [gridObjRef_const_eq] using
    streaming_cumulative_grid_ae_limsup_le hD hR spec hθ hdec st pktOff hreg hN0 hN_lb hN_ub
      cw L_tgt hw G j₀ (fun _ => j₀)

/-- **Integrated zero asymptotic excess risk on ANY monotone grid `G`**
(`streaming_cumulative_grid_lintegral_limsup_le`): integrating over `ω ~ P` (averaging out
random `Part.split`) yields `∫⁻ ω, limsup_e ofReal (coupledObj (D_cond ω) (L_cum ω e)) ∂P ≤
ofReal (gridObjRef D_stat m_ref j_ref)`. -/
theorem streaming_cumulative_grid_lintegral_limsup_le {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) {wTail : ℝ} (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ}
    (hG0 : ∀ j, 0 ≤ G j) (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    let D_cond := fun ω r x =>
      wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let D_stat := fun r x => wTail * stationaryBlockMissAt P D f pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      gridErmLevels cw L_tgt wTail G (realCumulativeEmpMiss f st G (D ω) L_cap (N e))
    ∫⁻ ω, Filter.limsup (fun e : ℕ =>
        ENNReal.ofReal (coupledObj R cw L_tgt (D_cond ω) (L_cum ω e))) atTop ∂P
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G D_stat m_ref j_ref) := by
  have _ := hD.prob
  intro D_cond D_stat L_cum
  have hae := streaming_cumulative_grid_ae_limsup_le hD hR spec hθ hdec st pktOff hreg
    hN0 hN_lb hN_ub cw L_tgt hw G m_ref j_ref
  have hsp_ae := (indepFun_split_drawZeroSplit hD).1
  have hD_int : ∀ r, Integrable (fun ω => D_cond ω r (G (j_ref r))) P := fun r =>
    (integrable_const wTail).mono'
      (((measurable_const.mul (measurable_condStationaryBlockMissAt hD pktOff st.decode_measurable
        L_cap r (G (j_ref r)))).comp_aemeasurable hsp_ae)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        have hI := condStationaryBlockMissAt_mem_Icc hD (speakerSplitDelay f (D ω)) pktOff
          st.decode_measurable L_cap r (G (j_ref r))
        rw [Real.norm_of_nonneg (mul_nonneg hw hI.1)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hI.2 hw)
  have href_eq : (fun ω => gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref)
      = fun ω => gridObjRef cw L_tgt G (fun _ _ => 0) m_ref j_ref
          + (R : ℝ)⁻¹ * ∑ r : Fin R, D_cond ω r (G (j_ref r)) := by
    funext ω; unfold gridObjRef gridCost
    simp only [add_zero, Finset.sum_add_distrib, mul_add]
  have href_int : Integrable (fun ω => gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref) P := by
    rw [href_eq]
    exact (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun r _ => hD_int r).const_mul _)
  have href_nn : ∀ ω, 0 ≤ gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref := fun ω =>
    gridObjRef_nonneg cw L_tgt hG0 (D_true := D_cond ω) (fun r j => mul_nonneg hw
      (condStationaryBlockMissAt_mem_Icc hD (speakerSplitDelay f (D ω)) pktOff
        st.decode_measurable L_cap r (G j)).1) m_ref j_ref
  have hint_eq : ∫ ω, gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref ∂P
      = gridObjRef cw L_tgt G D_stat m_ref j_ref := by
    rw [href_eq, integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun r _ => hD_int r).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hD_int r]
    unfold gridObjRef gridCost
    simp only [add_zero, Finset.sum_add_distrib, mul_add]
    congr 2; refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [D_cond, D_stat]
    rw [integral_const_mul,
      integral_condStationaryBlockMissAt_eq_stationary hD pktOff st.decode_measurable L_cap r _]
  calc ∫⁻ ω, Filter.limsup (fun e : ℕ =>
          ENNReal.ofReal (coupledObj R cw L_tgt (D_cond ω) (L_cum ω e))) atTop ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref) ∂P :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (∫ ω, gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal href_int (ae_of_all _ href_nn)).symm
    _ = ENNReal.ofReal (gridObjRef cw L_tgt G D_stat m_ref j_ref) := by rw [hint_eq]

/-- **Integrated zero asymptotic excess risk at any constant equalized grid level `G j₀`**
(`streaming_cumulative_grid_lintegral_limsup_const_le`, exact `coupledObj D_stat (fun _ => G j₀)`,
zero `c.sync * Δ²` error). -/
theorem streaming_cumulative_grid_lintegral_limsup_const_le {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) {wTail : ℝ} (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ}
    (hG0 : ∀ j, 0 ≤ G j) (j₀ : Fin (K + 1)) :
    let D_cond := fun ω r x =>
      wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let D_stat := fun r x => wTail * stationaryBlockMissAt P D f pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      gridErmLevels cw L_tgt wTail G (realCumulativeEmpMiss f st G (D ω) L_cap (N e))
    ∫⁻ ω, Filter.limsup (fun e : ℕ =>
        ENNReal.ofReal (coupledObj R cw L_tgt (D_cond ω) (L_cum ω e))) atTop ∂P
      ≤ ENNReal.ofReal (coupledObj R cw L_tgt D_stat (fun _ => G j₀)) := by
  simpa only [gridObjRef_const_eq] using
    streaming_cumulative_grid_lintegral_limsup_le hD hR spec hθ hdec st pktOff hreg
      hN0 hN_lb hN_ub cw L_tgt hw hG0 j₀ (fun _ => j₀)

/-- Direct specialization of `streaming_cumulative_grid_ae_limsup_le` to
`Algorithm.chooseEpochLevels` on `piecewiseGrid p.maxLat`. -/
theorem streaming_cumulative_chooseEpochLevels_ae_limsup_le {H : Type} [DecidableEq H] [Countable H]
    {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ)
    (m_ref : Fin (gridSteps + 1)) (j_ref : Fin R → Fin (gridSteps + 1)) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_cond := fun ω r x =>
      epochDelayWeight p
        * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      chooseEpochLevels (ToldConfig.ofTold m) p
        (realEpochStats f (st.prefixSchedule (N e)) p.maxLat (D ω) L_cap)
    ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ => ENNReal.ofReal (coupledObj R cw m.targetLatency (D_cond ω)
          (L_cum ω e))) atTop
        ≤ ENNReal.ofReal (gridObjRef cw m.targetLatency (piecewiseGrid p.maxLat)
            (D_cond ω) m_ref j_ref) := by
  intro p D_cond L_cum
  have hmax := paramsOfTold_maxLat_pos m lookahead cw u adaptTime
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead cw u adaptTime
  have heq : ∀ ω e,
      gridErmLevels cw m.targetLatency (epochDelayWeight p) (piecewiseGrid p.maxLat)
        (realCumulativeEmpMiss f st (piecewiseGrid p.maxLat) (D ω) L_cap (N e))
      = L_cum ω e := fun ω e => by
    have hNe : 0 < N e := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos e) hN0) (hN_lb e)
    have hemp : realCumulativeEmpMiss f st (piecewiseGrid p.maxLat) (D ω) L_cap (N e)
        = fun r =>
          (realEpochStats f (st.prefixSchedule (N e)) p.maxLat (D ω) L_cap r).empMissRate :=
      funext fun r => funext fun j =>
        realCumulativeEmpMiss_piecewiseGrid_eq f st hmax.le (D ω) L_cap hNe r j
    rw [hemp]
    exact gridErmLevels_eq_chooseEpochLevels m lookahead cw u adaptTime _
      fun _ => statsOfEpochObs_counts_length _ _
  filter_upwards [streaming_cumulative_grid_ae_limsup_le hD hR spec hθ hdec st pktOff hreg
    hN0 hN_lb hN_ub cw m.targetLatency hw (piecewiseGrid p.maxLat) m_ref j_ref] with ω hω
  dsimp only [D_cond, p] at heq hω ⊢
  simpa only [heq] using hω

/-- Direct specialization of `streaming_cumulative_grid_ae_limsup_const_le` to
`Algorithm.chooseEpochLevels` at any constant grid level `piecewiseGrid p.maxLat j₀`
(zero `c.sync * Δ²` error). -/
theorem streaming_cumulative_chooseEpochLevels_ae_limsup_const_le {H : Type} [DecidableEq H]
    [Countable H] {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    {θ_min : ℝ} (hθ : 0 < θ_min) (hdec : ∀ r, (spec r).HasDecayRate θ_min)
    (st : CumulativeStream R M_pkt) {δ_blk L_cap : Time}
    (pktOff : Fin R → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff)
    {N : ℕ → ℕ} {N_0 : ℕ} {C_N : ℝ} (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ) (j₀ : Fin (gridSteps + 1)) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_cond := fun ω r x =>
      epochDelayWeight p
        * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x
    let L_cum := fun ω e =>
      chooseEpochLevels (ToldConfig.ofTold m) p
        (realEpochStats f (st.prefixSchedule (N e)) p.maxLat (D ω) L_cap)
    ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ => ENNReal.ofReal (coupledObj R cw m.targetLatency (D_cond ω)
          (L_cum ω e))) atTop
        ≤ ENNReal.ofReal (coupledObj R cw m.targetLatency (D_cond ω)
            (fun _ => piecewiseGrid p.maxLat j₀)) := by
  filter_upwards [streaming_cumulative_chooseEpochLevels_ae_limsup_le hD hR spec hθ hdec st pktOff
    hreg hN0 hN_lb hN_ub lookahead cw u adaptTime j₀ (fun _ => j₀)] with ω hω
  exact hω.trans_eq (congrArg ENNReal.ofReal
    (gridObjRef_const_eq (K := piecewiseGridSteps) cw m.targetLatency
      (piecewiseGrid (paramsOfTold m lookahead cw u adaptTime).maxLat) _ j₀))

end BorelCantelliErm

/-! ## Section 4: Cesàro Long-Run Average Bridge & Master `expectedCost` Assembly -/

section CesaroLongRunBridge

/-! ### 4.1 Elementary Cesàro `limsup` lemmas (in `ℝ≥0∞` and `ℝ`) -/

/-- Elementary Cesàro eventual upper bound in `ℝ`: if `a e ≤ L` for all `e ≥ E₀`, then for every
`ε > 0`, eventually `(∑ e ∈ Finset.range N, a e) / N ≤ L + ε`. -/
theorem cesaro_eventually_le_of_eventually_le {a : ℕ → ℝ} {L : ℝ}
    (hev : ∀ᶠ e : ℕ in atTop, a e ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ e ∈ Finset.range N, a e) / (N : ℝ) ≤ L + ε := by
  obtain ⟨E₀, hE₀⟩ := eventually_atTop.mp hev
  let S₀ : ℝ := ∑ e ∈ Finset.range E₀, max (a e - L) 0
  have hS0_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hzero : Tendsto (fun N : ℕ => S₀ / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max E₀ 1), hzero.eventually (ge_mem_nhds hε)] with N hN hNε
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsum : ∑ e ∈ Finset.range N, a e ≤ (N : ℝ) * L + S₀ := by
    have hpt : ∀ e ∈ Finset.range N, a e ≤ L + if e < E₀ then max (a e - L) 0 else 0 :=
      fun e _ => by
      by_cases he : e < E₀
      · simp only [he, ↓reduceIte]; linarith [le_max_left (a e - L) 0]
      · simp only [he, ↓reduceIte, add_zero]; exact hE₀ e (not_lt.mp he)
    calc ∑ e ∈ Finset.range N, a e
        ≤ ∑ e ∈ Finset.range N, (L + if e < E₀ then max (a e - L) 0 else 0) :=
          Finset.sum_le_sum hpt
      _ = (N : ℝ) * L + ∑ e ∈ (Finset.range N).filter (· < E₀), max (a e - L) 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const_zero, add_zero]
      _ ≤ (N : ℝ) * L + S₀ := by
          gcongr
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => Finset.mem_range.mpr (Finset.mem_filter.mp he).2)
            fun _ _ _ => le_max_right _ _
  calc (∑ e ∈ Finset.range N, a e) / (N : ℝ)
      ≤ ((N : ℝ) * L + S₀) / (N : ℝ) := div_le_div_of_nonneg_right hsum hNpos.le
    _ = L + S₀ / (N : ℝ) := by field_simp [hNpos.ne']
    _ ≤ L + ε := by linarith

/-- Cesàro `limsup` bound in `ℝ≥0∞` from an eventual bound `∀ᶠ e, a e ≤ L`. -/
theorem cesaro_limsup_ofReal_le_of_eventually_le {a : ℕ → ℝ} {L : ℝ}
    (hev : ∀ᶠ e : ℕ in atTop, a e ≤ L) :
    Filter.limsup (fun N : ℕ => ENNReal.ofReal ((∑ e ∈ Finset.range N, a e) / (N : ℝ))) atTop
      ≤ ENNReal.ofReal L := by
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (L + 1 / ((m : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' hlim fun m => Filter.limsup_le_of_le (by isBoundedDefault) ?_
  exact (cesaro_eventually_le_of_eventually_le hev (by positivity)).mono
    fun _ h => ENNReal.ofReal_le_ofReal h

/-- Cesàro `limsup` bound in `ℝ≥0∞` from `limsup_e (ofReal (a e)) ≤ ofReal L`. -/
theorem cesaro_limsup_ofReal_le_of_limsup_le {a : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlim : Filter.limsup (fun e : ℕ => ENNReal.ofReal (a e)) atTop ≤ ENNReal.ofReal L) :
    Filter.limsup (fun N : ℕ => ENNReal.ofReal ((∑ e ∈ Finset.range N, a e) / (N : ℝ))) atTop
      ≤ ENNReal.ofReal L := by
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (L + 1 / ((m : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' htend fun m => ?_
  have hlt : Filter.limsup (fun e : ℕ => ENNReal.ofReal (a e)) atTop
      < ENNReal.ofReal (L + 1 / ((m : ℝ) + 1)) :=
    lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith))
  have hev : ∀ᶠ e : ℕ in atTop, a e ≤ L + 1 / ((m : ℝ) + 1) := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with e he
    by_contra hgt; push Not at hgt
    exact not_le.mpr he (ENNReal.ofReal_le_ofReal hgt.le)
  exact cesaro_limsup_ofReal_le_of_eventually_le hev

/-- Cesàro `limsup` bound in `ℝ` from an eventual bound `∀ᶠ e, a e ≤ L` (with `0 ≤ a`). -/
theorem cesaro_limsup_le_of_eventually_le {a : ℕ → ℝ} {L : ℝ}
    (ha0 : ∀ e, 0 ≤ a e) (hev : ∀ᶠ e : ℕ in atTop, a e ≤ L) :
    Filter.limsup (fun N : ℕ => (∑ e ∈ Finset.range N, a e) / (N : ℝ)) atTop ≤ L := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun N : ℕ => (∑ e ∈ Finset.range N, a e) / (N : ℝ)) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun N =>
      div_nonneg (Finset.sum_nonneg fun e _ => ha0 e) (Nat.cast_nonneg N)
  have htend : Tendsto (fun m : ℕ => L + 1 / ((m : ℝ) + 1)) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' htend fun m => Filter.limsup_le_of_le hcob ?_
  exact cesaro_eventually_le_of_eventually_le hev (by positivity)

/-- Cesàro `limsup` bound in `ℝ` from `0 ≤ a e ≤ M_cap` and `limsup a ≤ L`. -/
theorem cesaro_limsup_le_of_limsup_le {a : ℕ → ℝ} {M_cap L : ℝ}
    (ha0 : ∀ e, 0 ≤ a e) (haM : ∀ e, a e ≤ M_cap)
    (hlim : Filter.limsup a atTop ≤ L) :
    Filter.limsup (fun N : ℕ => (∑ e ∈ Finset.range N, a e) / (N : ℝ)) atTop ≤ L := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of ⟨M_cap, haM⟩
  have htend : Tendsto (fun m : ℕ => L + 1 / ((m : ℝ) + 1)) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' htend fun m => ?_
  have hlt : Filter.limsup a atTop < L + 1 / ((m : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hev : ∀ᶠ e : ℕ in atTop, a e ≤ L + 1 / ((m : ℝ) + 1) :=
    (Filter.eventually_lt_of_limsup_lt hlt hbdd).mono fun _ h => h.le
  exact cesaro_limsup_le_of_eventually_le ha0 hev

/-- Almost-sure Cesàro `limsup` lemma (`ae_cesaro_limsup_le_of_limsup_le`): if almost surely
`0 ≤ a ω e ≤ M_cap` and `limsup_e (a ω e) ≤ L ω`, then almost surely
`limsup_N ((∑ e ∈ Finset.range N, a ω e) / N) ≤ L ω`. -/
theorem ae_cesaro_limsup_le_of_limsup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → ℕ → ℝ} {L : Ω → ℝ} {M_cap : ℝ}
    (hbdd : ∀ᵐ ω ∂P, ∀ e, 0 ≤ a ω e ∧ a ω e ≤ M_cap)
    (hlim : ∀ᵐ ω ∂P, Filter.limsup (fun e => a ω e) atTop ≤ L ω) :
    ∀ᵐ ω ∂P, Filter.limsup (fun N : ℕ => (∑ e ∈ Finset.range N, a ω e) / (N : ℝ)) atTop ≤ L ω := by
  filter_upwards [hbdd, hlim] with ω hωb hωl
  exact cesaro_limsup_le_of_limsup_le (fun e => (hωb e).1) (fun e => (hωb e).2) hωl

/-! ### 4.2 Master `expectedCost` theorems for cumulative ERM (`ε_erm = 0`, ZERO `L_cum ⊥ δ`) -/

private theorem ofReal_limsup_eventually_le {a : ℕ → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hlim : Filter.limsup (fun e : ℕ => ENNReal.ofReal (a e)) atTop ≤ ENNReal.ofReal L) :
    ∀ᶠ M : ℕ in atTop, ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), a e ≤ L + ε := by
  have hlt : Filter.limsup (fun e : ℕ => ENNReal.ofReal (a e)) atTop
      < ENNReal.ofReal (L + ε / 2) :=
    lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hev : ∀ᶠ e : ℕ in atTop, a e ≤ L + ε / 2 := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with e he
    by_contra hgt; push Not at hgt
    exact not_le.mpr he (ENNReal.ofReal_le_ofReal hgt.le)
  have hces := (tendsto_add_atTop_nat 1).eventually
    (cesaro_eventually_le_of_eventually_le hev (show 0 < ε / 2 by linarith))
  filter_upwards [hces] with M hM
  rw [div_eq_inv_mul] at hM
  linarith

/-- **Master cumulative-ERM long-run `expectedCost` theorem (`expectedCost_le_of_cumulative_erm`):**
combines Borel–Cantelli zero asymptotic excess risk (`herm_lim`), the Cesàro `limsup` bridge, and
centered Cauchy–Schwarz sync-shift coupling (**zero `L_ep ⊥ δ` independence**, **zero exact Cesàro
limit assumption `hconv`**, **zero Hoeffding excess risk `ε_erm`**, and **zero finite-window
variance penalty**) to match `U_star` (e.g., `coupledObj(L_grid*)`) cleanly. -/
theorem expectedCost_le_of_cumulative_erm {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (D_true : Ω → Fin R → ℝ → ℝ) (L_det : Fin R → ℝ)
    (U_ref r_out_fn S_lim T_lim : Ω → ℝ)
    {U_star R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep : ℝ}
    (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep)
    (hS_sync_nn : 0 ≤ S_sync_δ) (hS_track_nn : 0 ≤ S_track_δ)
    (hSL_nn : 0 ≤ S_L) (hTL_nn : 0 ≤ T_L)
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    (hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
      alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
      alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂))
    (herm_lim : ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ =>
        ENNReal.ofReal (coupledObj R c L_tgt (D_true ω) (L_ep ω e))) atTop
        ≤ ENNReal.ofReal (U_ref ω))
    (hU_nn : ∀ᵐ ω ∂P, 0 ≤ U_ref ω) (hU_int : Integrable U_ref P)
    (hU_exp : ∫ ω, U_ref ω ∂P ≤ U_star)
    (hout_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        (o_ep ω e - (R : ℝ)⁻¹ * ∑ r, D_true ω r (L_ep ω e r)) ≤ r_out_fn ω + ε)
    (hr_int : Integrable r_out_fn P) (hr_exp : ∫ ω, r_out_fn ω ∂P ≤ R_out)
    (hS_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        syncCost c (fun r => L_ep ω e r - L_det r) ≤ S_lim ω + ε)
    (hS_lim_int : Integrable S_lim P) (hS_lim_exp : ∫ ω, S_lim ω ∂P ≤ S_L)
    (hT_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        trackShiftCost c (fun r => L_ep ω e r - L_det r) ≤ T_lim ω + ε)
    (hT_lim_int : Integrable T_lim P) (hT_lim_exp : ∫ ω, T_lim ω ∂P ≤ T_L)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W) * (U_star + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) := by
  have hδ_meas : ∀ r, AEMeasurable (fun ω => δ ω r) P := fun r =>
    (hδ_int r).aestronglyMeasurable.aemeasurable
  have hsyncδ := integrable_syncCost_of_shiftCost c hδ_meas hshift
  have htrackδ := integrable_trackShiftCost_of_shiftCost c hδ_meas hshift
  have hlin_int : Integrable (fun ω => ∑ r, shiftSlope c L_tgt L_det r * δ ω r) P :=
    integrable_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _
  have hlin_zero : ∫ ω, (∑ r, shiftSlope c L_tgt L_det r * δ ω r) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun r _ => (hδ_int r).const_mul _]
    simp [integral_const_mul, hmean]
  have hshift_eq : ∫ ω, shiftCost c (δ ω) ∂P
      = ∫ ω, syncCost c (δ ω) ∂P + ∫ ω, trackShiftCost c (δ ω) ∂P :=
    integral_add hsyncδ htrackδ
  have h1a : 1 ≤ 1 + a_ep / W := by have : 0 ≤ a_ep / W := div_nonneg ha hW.le; linarith
  have h1a_pos : 0 < 1 + a_ep / W := by linarith
  -- Young-parameterized family of upper bounds for every `α > 0, β > 0`.
  have hyoung : ∀ α β : ℝ, 0 < α → 0 < β →
      0 ≤ U_star + R_out + (S_sync_δ + S_track_δ)
            + (α * S_L + α⁻¹ * S_sync_δ) + (β * T_L + β⁻¹ * S_track_δ)
      ∧ ∫⁻ ω, (world ω).cost (plays ω) c ∂P
        ≤ ENNReal.ofReal ((1 + a_ep / W) * (U_star + R_out + (S_sync_δ + S_track_δ)
            + (α * S_L + α⁻¹ * S_sync_δ) + (β * T_L + β⁻¹ * S_track_δ)) + e_rate) := by
    intro α β hα hβ
    let K : Ω → ℝ := fun ω =>
      U_ref ω + r_out_fn ω + shiftCost c (δ ω) + (∑ r, shiftSlope c L_tgt L_det r * δ ω r)
        + α * S_lim ω + α⁻¹ * syncCost c (δ ω) + β * T_lim ω + β⁻¹ * trackShiftCost c (δ ω)
    have hK_int : Integrable K P :=
      ((((((hU_int.add hr_int).add hshift).add hlin_int).add
        (hS_lim_int.const_mul α)).add (hsyncδ.const_mul α⁻¹)).add
        (hT_lim_int.const_mul β)).add (htrackδ.const_mul β⁻¹)
    have hpath : ∀ᵐ ω ∂P, 0 ≤ K ω
        ∧ (world ω).cost (plays ω) c ≤ ENNReal.ofReal ((1 + a_ep / W) * K ω + e_rate) := by
      filter_upwards [hfin, hlat, hspan, hpert, hout, herm_lim, hU_nn, hout_lim, hS_lim, hT_lim]
        with ω hωfin hωlat hωspan ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hωerm hωU0 hωout hωS hωT
      set base : ℕ → ℝ := fun e =>
        coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
      have hbase0 : ∀ e, 0 ≤ base e := fun e => coupledObj_zero_nonneg c L_tgt _ (hlev ω e)
      have hpt_ep : ∀ e : ℕ, base e + o_ep ω e
          ≤ coupledObj R c L_tgt (D_true ω) (L_ep ω e)
            + (o_ep ω e - (R : ℝ)⁻¹ * ∑ r, D_true ω r (L_ep ω e r))
            + shiftCost c (δ ω) + (∑ r, shiftSlope c L_tgt L_det r * δ ω r)
            + α * syncCost c (fun r => L_ep ω e r - L_det r) + α⁻¹ * syncCost c (δ ω)
            + β * trackShiftCost c (fun r => L_ep ω e r - L_det r)
            + β⁻¹ * trackShiftCost c (δ ω) := fun e => by
        have hcent := coupledObj_shift_centered_eq hR c L_tgt L_det (L_ep ω e) (δ ω)
        have hcs1 := (le_abs_self _).trans
          (abs_syncCross_le_young hR c (fun r => L_ep ω e r - L_det r) (δ ω) hα)
        have hcs2 := (le_abs_self _).trans
          (abs_trackCross_le_young c (fun r => L_ep ω e r - L_det r) (δ ω) hβ)
        have hobjD := coupledObj_eq_zero_add_delay R c L_tgt (D_true ω) (L_ep ω e)
        dsimp only [base]; linarith
      have havg_ev : ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
          ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), (base e + o_ep ω e) ≤ K ω + ε := by
        intro ε hε
        have h1 := ofReal_limsup_eventually_le hωU0 (show 0 < ε / 4 by linarith) hωerm
        have h2 := hωout (ε / 4) (by linarith)
        have h3 := hωS (ε / (4 * α)) (by positivity)
        have h4 := hωT (ε / (4 * β)) (by positivity)
        filter_upwards [h1, h2, h3, h4] with M hM1 hM2 hM3 hM4
        have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hsum_le := Finset.sum_le_sum (s := Finset.range (M + 1)) fun e _ => hpt_ep e
        have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hMpos.le)
        have hsplit : ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
            (coupledObj R c L_tgt (D_true ω) (L_ep ω e)
              + (o_ep ω e - (R : ℝ)⁻¹ * ∑ r, D_true ω r (L_ep ω e r))
              + shiftCost c (δ ω) + (∑ r, shiftSlope c L_tgt L_det r * δ ω r)
              + α * syncCost c (fun r => L_ep ω e r - L_det r) + α⁻¹ * syncCost c (δ ω)
              + β * trackShiftCost c (fun r => L_ep ω e r - L_det r)
              + β⁻¹ * trackShiftCost c (δ ω))
            = ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
                coupledObj R c L_tgt (D_true ω) (L_ep ω e)
              + ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
                (o_ep ω e - (R : ℝ)⁻¹ * ∑ r, D_true ω r (L_ep ω e r))
              + shiftCost c (δ ω) + (∑ r, shiftSlope c L_tgt L_det r * δ ω r)
              + α * (((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
                syncCost c (fun r => L_ep ω e r - L_det r))
              + α⁻¹ * syncCost c (δ ω)
              + β * (((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
                trackShiftCost c (fun r => L_ep ω e r - L_det r))
              + β⁻¹ * trackShiftCost c (δ ω) := by
          have h1 : ((M + 1 : ℕ) : ℝ)⁻¹ * ((M + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ hMpos.ne'
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_add]
          linear_combination (shiftCost c (δ ω) + (∑ r, shiftSlope c L_tgt L_det r * δ ω r)
            + α⁻¹ * syncCost c (δ ω) + β⁻¹ * trackShiftCost c (δ ω)) * h1
        have hαm : α * (((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
            syncCost c (fun r => L_ep ω e r - L_det r)) ≤ α * S_lim ω + ε / 4 := by
          have := mul_le_mul_of_nonneg_left hM3 hα.le
          have hcancel : α * (ε / (4 * α)) = ε / 4 := by field_simp [hα.ne']
          linarith
        have hβm : β * (((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
            trackShiftCost c (fun r => L_ep ω e r - L_det r)) ≤ β * T_lim ω + ε / 4 := by
          have := mul_le_mul_of_nonneg_left hM4 hβ.le
          have hcancel : β * (ε / (4 * β)) = ε / 4 := by field_simp [hβ.ne']
          linarith
        rw [hsplit] at hmul_le
        dsimp only [K]; linarith
      have hK0 : 0 ≤ K ω := by
        by_contra hlt; push Not at hlt
        obtain ⟨M, hM⟩ := (havg_ev (-K ω / 2) (by linarith)).exists
        have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), (base e + o_ep ω e) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => add_nonneg (hbase0 e) (ho0 ω e))
        linarith
      refine ⟨hK0, cost_le_of_aligned_epoch_rate (world ω) (plays ω) c hW
        (add_nonneg (mul_nonneg h1a_pos.le hK0) he) hωfin fun ε hε => ?_⟩
      have hvan : ∀ C : ℝ, Tendsto (fun M : ℕ => max C 0 / (((M + 1 : ℕ) : ℝ) * W)) atTop (𝓝 0) :=
        fun C => by
          have h1 : Tendsto (fun M : ℕ => (max C 0 / W) * (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
            simpa only [mul_zero] using
              tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max C 0 / W)
          exact h1.congr fun M => by push_cast; field_simp [hW.ne']
      filter_upwards [havg_ev (ε / (3 * (1 + a_ep / W))) (by positivity),
        (hvan B₁).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 3 by linarith)),
        (hvan B₂).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))] with M hM1 hMB1 hMB2
      set T_M : ℝ := ((M + 1 : ℕ) : ℝ) * W
      have hTM_pos : 0 < T_M := by positivity
      have hepoch := epochAccrued_le hR c hW (le_rfl : T_M ≤ ((M + 1 : ℕ) : ℝ) * W)
        (L_ep ω) (δ ω) (η ω) hωlat (fun e _ => hlev ω e) (hη0 ω) (htgt ω)
      have hsum_ep : ∑ e ∈ Finset.range (M + 1), ENNReal.ofReal (base e)
            * alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) (min W (T_M - (e : ℝ) * W))
          ≤ ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hbase0 e) (by positivity)]
        refine Finset.sum_le_sum fun e he' => ?_
        have heM : ((e + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 he')
        rw [min_eq_left (by dsimp only [T_M]; push_cast at heM ⊢; nlinarith),
          ENNReal.ofReal_mul (hbase0 e)]
        exact mul_le_mul_right (hωspan e) _
      have hp : alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
          (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
          L_tgt (η ω) n)) (tStart ω) T_M
          ≤ ENNReal.ofReal (e_rate * T_M + max B₁ 0) :=
        (hB₁ M).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₁ 0]))
      have ho' : alignedOutputAccrued (world ω) (plays ω) c (tStart ω) T_M
          ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0) :=
        (hB₂ M).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₂ 0]))
      have hs1_nn : 0 ≤ ∑ e ∈ Finset.range (M + 1), base e * (W + a_ep) :=
        Finset.sum_nonneg fun e _ => mul_nonneg (hbase0 e) (by positivity)
      have hs2_nn : 0 ≤ e_rate * T_M + max B₁ 0 :=
        add_nonneg (mul_nonneg he hTM_pos.le) (le_max_right _ _)
      have hs3_nn : 0 ≤ W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0 :=
        add_nonneg (mul_nonneg hW.le (Finset.sum_nonneg fun e _ => ho0 ω e)) (le_max_right _ _)
      calc (world ω).alignedAccruedCost (plays ω) c (tStart ω) T_M
          ≤ ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
              + ENNReal.ofReal (e_rate * T_M + max B₁ 0)
              + ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0) :=
            hepoch.trans (add_le_add (add_le_add hsum_ep hp) ho')
        _ = ENNReal.ofReal ((∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
              + (e_rate * T_M + max B₁ 0)
              + (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0)) := by
            rw [← ENNReal.ofReal_add hs1_nn hs2_nn,
              ← ENNReal.ofReal_add (add_nonneg hs1_nn hs2_nn) hs3_nn]
        _ ≤ ENNReal.ofReal (((1 + a_ep / W) * K ω + e_rate + ε) * T_M) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hM1_pos : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hcomb_le : (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
                  + W * (∑ e ∈ Finset.range (M + 1), o_ep ω e)
                ≤ (1 + a_ep / W) * (((M + 1 : ℕ) : ℝ)⁻¹
                    * ∑ e ∈ Finset.range (M + 1), (base e + o_ep ω e)) * T_M := by
              have hterm : ∑ e ∈ Finset.range (M + 1), (base e * (W + a_ep) + W * o_ep ω e)
                  ≤ ∑ e ∈ Finset.range (M + 1), ((W + a_ep) * (base e + o_ep ω e)) :=
                Finset.sum_le_sum fun e _ => by nlinarith [ho0 ω e]
              have hrew : (∑ e ∈ Finset.range (M + 1), base e * (W + a_ep))
                    + W * (∑ e ∈ Finset.range (M + 1), o_ep ω e)
                  = ∑ e ∈ Finset.range (M + 1), (base e * (W + a_ep) + W * o_ep ω e) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              have hrhs : ∑ e ∈ Finset.range (M + 1), ((W + a_ep) * (base e + o_ep ω e))
                  = (1 + a_ep / W) * (((M + 1 : ℕ) : ℝ)⁻¹
                      * ∑ e ∈ Finset.range (M + 1), (base e + o_ep ω e)) * T_M := by
                rw [← Finset.mul_sum]; dsimp only [T_M]; field_simp [hW.ne', hM1_pos]
              linarith
            have hB1' : max B₁ 0 ≤ (ε / 3) * T_M := (div_le_iff₀ hTM_pos).1 hMB1
            have hB2' : max B₂ 0 ≤ (ε / 3) * T_M := (div_le_iff₀ hTM_pos).1 hMB2
            have hKmul : (1 + a_ep / W) * (((M + 1 : ℕ) : ℝ)⁻¹
                  * ∑ e ∈ Finset.range (M + 1), (base e + o_ep ω e))
                ≤ (1 + a_ep / W) * K ω + ε / 3 := by
              have h1 := mul_le_mul_of_nonneg_left hM1 h1a_pos.le
              have hcancel : (1 + a_ep / W) * (ε / (3 * (1 + a_ep / W))) = ε / 3 := by
                field_simp [h1a_pos.ne']
              linarith
            nlinarith
    have hK_exp : ∫ ω, K ω ∂P ≤ U_star + R_out + (S_sync_δ + S_track_δ)
        + (α * S_L + α⁻¹ * S_sync_δ) + (β * T_L + β⁻¹ * S_track_δ) := by
      have hi1 : Integrable (fun ω => U_ref ω + r_out_fn ω) P := hU_int.add hr_int
      have hi2 : Integrable (fun ω => U_ref ω + r_out_fn ω + shiftCost c (δ ω)) P :=
        hi1.add hshift
      have hi3 : Integrable (fun ω => U_ref ω + r_out_fn ω + shiftCost c (δ ω)
          + ∑ r, shiftSlope c L_tgt L_det r * δ ω r) P := hi2.add hlin_int
      have hi4 : Integrable (fun ω => U_ref ω + r_out_fn ω + shiftCost c (δ ω)
          + ∑ r, shiftSlope c L_tgt L_det r * δ ω r + α * S_lim ω) P :=
        hi3.add (hS_lim_int.const_mul α)
      have hi5 : Integrable (fun ω => U_ref ω + r_out_fn ω + shiftCost c (δ ω)
          + ∑ r, shiftSlope c L_tgt L_det r * δ ω r + α * S_lim ω
          + α⁻¹ * syncCost c (δ ω)) P := hi4.add (hsyncδ.const_mul α⁻¹)
      have hi6 : Integrable (fun ω => U_ref ω + r_out_fn ω + shiftCost c (δ ω)
          + ∑ r, shiftSlope c L_tgt L_det r * δ ω r + α * S_lim ω
          + α⁻¹ * syncCost c (δ ω) + β * T_lim ω) P := hi5.add (hT_lim_int.const_mul β)
      have heval : ∫ ω, K ω ∂P = ∫ ω, U_ref ω ∂P + ∫ ω, r_out_fn ω ∂P
          + ∫ ω, shiftCost c (δ ω) ∂P + 0
          + α * ∫ ω, S_lim ω ∂P + α⁻¹ * ∫ ω, syncCost c (δ ω) ∂P
          + β * ∫ ω, T_lim ω ∂P + β⁻¹ * ∫ ω, trackShiftCost c (δ ω) ∂P := by
        dsimp only [K]
        rw [integral_add hi6 (htrackδ.const_mul β⁻¹), integral_add hi5 (hT_lim_int.const_mul β),
          integral_add hi4 (hsyncδ.const_mul α⁻¹), integral_add hi3 (hS_lim_int.const_mul α),
          integral_add hi2 hlin_int, integral_add hi1 hshift, integral_add hU_int hr_int,
          hlin_zero, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [heval, hshift_eq]
      nlinarith [mul_le_mul_of_nonneg_left hS_lim_exp hα.le,
        mul_le_mul_of_nonneg_left hS_sync (inv_nonneg.2 hα.le),
        mul_le_mul_of_nonneg_left hT_lim_exp hβ.le,
        mul_le_mul_of_nonneg_left hS_track (inv_nonneg.2 hβ.le)]
    refine ⟨le_trans (integral_nonneg_of_ae (hpath.mono fun _ h => h.1)) hK_exp, ?_⟩
    calc ∫⁻ ω, (world ω).cost (plays ω) c ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((1 + a_ep / W) * K ω + e_rate) ∂P :=
          lintegral_mono_ae (hpath.mono fun _ h => h.2)
      _ = ENNReal.ofReal (∫ ω, ((1 + a_ep / W) * K ω + e_rate) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal ((hK_int.const_mul _).add (integrable_const e_rate))
            (hpath.mono fun _ h => add_nonneg (mul_nonneg h1a_pos.le h.1) he)).symm
      _ = ENNReal.ofReal ((1 + a_ep / W) * (∫ ω, K ω ∂P) + e_rate) := by
          rw [integral_add (hK_int.const_mul _) (integrable_const e_rate),
            integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ ENNReal.ofReal ((1 + a_ep / W) * (U_star + R_out + (S_sync_δ + S_track_δ)
            + (α * S_L + α⁻¹ * S_sync_δ) + (β * T_L + β⁻¹ * S_track_δ)) + e_rate) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  -- Optimize over `α > 0` and `β > 0` via `le_two_sqrt_mul_of_forall_young`.
  set I_cost : ℝ≥0∞ := ∫⁻ ω, (world ω).cost (plays ω) c ∂P
  have hI_ne : I_cost ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hyoung 1 1 one_pos one_pos).2
  have hreal : ∀ α β : ℝ, 0 < α → 0 < β →
      I_cost.toReal ≤ (1 + a_ep / W) * (U_star + R_out + (S_sync_δ + S_track_δ)
        + (α * S_L + α⁻¹ * S_sync_δ) + (β * T_L + β⁻¹ * S_track_δ)) + e_rate := fun α β hα hβ =>
    ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (mul_nonneg h1a_pos.le (hyoung α β hα hβ).1) he) (hyoung α β hα hβ).2
  have hstep_β : ∀ α : ℝ, 0 < α →
      (I_cost.toReal - e_rate) / (1 + a_ep / W)
        - (U_star + R_out + (S_sync_δ + S_track_δ) + (α * S_L + α⁻¹ * S_sync_δ))
      ≤ 2 * Real.sqrt (T_L * S_track_δ) := fun α hα =>
    le_two_sqrt_mul_of_forall_young hTL_nn hS_track_nn fun β hβ => by
      have h1 := hreal α β hα hβ
      have h2 : (I_cost.toReal - e_rate) / (1 + a_ep / W)
          ≤ U_star + R_out + (S_sync_δ + S_track_δ)
            + (α * S_L + α⁻¹ * S_sync_δ) + (β * T_L + β⁻¹ * S_track_δ) :=
        (div_le_iff₀ h1a_pos).mpr (by linarith)
      linarith
  have hstep_α :
      (I_cost.toReal - e_rate) / (1 + a_ep / W)
        - (U_star + R_out + (S_sync_δ + S_track_δ) + 2 * Real.sqrt (T_L * S_track_δ))
      ≤ 2 * Real.sqrt (S_L * S_sync_δ) :=
    le_two_sqrt_mul_of_forall_young hSL_nn hS_sync_nn fun α hα => by
      linarith [hstep_β α hα]
  have hfinal : I_cost.toReal
      ≤ (1 + a_ep / W) * (U_star + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate := by
    have h1 : (I_cost.toReal - e_rate) / (1 + a_ep / W)
        ≤ U_star + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) := by linarith
    have h2 := (div_le_iff₀ h1a_pos).mp h1
    linarith
  rw [← ENNReal.ofReal_toReal hI_ne]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- **Equalized-level cumulative-ERM master `expectedCost` theorem
(`expectedCost_le_of_cumulative_erm_const`):** when `L_ep ω e` is equalized across speakers, the
synchronization cross-term vanishes identically (`S_L = 0`, zero `L_ep ⊥ δ` assumption), and in
low-latency mode (`c.tracking = 0`, `S_track_δ = 0`) BOTH cross-terms vanish identically. -/
theorem expectedCost_le_of_cumulative_erm_const {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (D_true : Ω → Fin R → ℝ → ℝ) (L_det : ℝ)
    (U_ref r_out_fn T_lim : Ω → ℝ)
    {U_star R_out S_sync_δ S_track_δ T_L e_rate a_ep : ℝ}
    (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep)
    (hS_sync_nn : 0 ≤ S_sync_δ) (hS_track_nn : 0 ≤ S_track_δ) (hTL_nn : 0 ≤ T_L)
    (hconst : ∀ ω e r r', L_ep ω e r = L_ep ω e r')
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    (hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
      alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
      alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂))
    (herm_lim : ∀ᵐ ω ∂P,
      Filter.limsup (fun e : ℕ =>
        ENNReal.ofReal (coupledObj R c L_tgt (D_true ω) (L_ep ω e))) atTop
        ≤ ENNReal.ofReal (U_ref ω))
    (hU_nn : ∀ᵐ ω ∂P, 0 ≤ U_ref ω) (hU_int : Integrable U_ref P)
    (hU_exp : ∫ ω, U_ref ω ∂P ≤ U_star)
    (hout_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        (o_ep ω e - (R : ℝ)⁻¹ * ∑ r, D_true ω r (L_ep ω e r)) ≤ r_out_fn ω + ε)
    (hr_int : Integrable r_out_fn P) (hr_exp : ∫ ω, r_out_fn ω ∂P ≤ R_out)
    (hT_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        trackShiftCost c (fun r => L_ep ω e r - L_det) ≤ T_lim ω + ε)
    (hT_lim_int : Integrable T_lim P) (hT_lim_exp : ∫ ω, T_lim ω ∂P ≤ T_L)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W) * (U_star + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) := by
  have hsync0 : ∀ ω e, syncCost c (fun r => L_ep ω e r - L_det) = 0 := fun ω e =>
    syncCost_eq_zero_of_const c fun r r' => by rw [hconst ω e r r']
  have h := expectedCost_le_of_cumulative_erm P hR c L_tgt hW tStart L_ep δ world plays η o_ep
    D_true (fun _ => L_det) U_ref r_out_fn (fun _ => 0) T_lim he ha hS_sync_nn hS_track_nn
    le_rfl hTL_nn hfin hlat hlev hη0 ho0 htgt hspan hpert hout herm_lim hU_nn hU_int hU_exp
    hout_lim hr_int hr_exp
    (ae_of_all _ fun ω ε hε => Eventually.of_forall fun M => by
      simp only [hsync0, Finset.sum_const_zero, mul_zero, zero_add]; exact hε.le)
    (integrable_const (0 : ℝ)) (by simp) hT_lim hT_lim_int hT_lim_exp
    hδ_int hshift hmean hS_sync hS_track
  simpa only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] using h

/-- **Direct epoch-average plug-in (`expectedCost_le_of_cumulative_erm_avg`):**
when cumulative ERM drives per-epoch expected risk `∫ coupledObj D_true (L_ep e)` eventually
within `ε` of `U_star` for every `ε > 0`, plugs directly into
`AlgorithmEpochErm.expectedCost_le_of_epoch_erm_package` / `expectedCost_le_of_epoch_avg`
(zero `L_ep ⊥ δ`, zero `ε_erm`). -/
theorem expectedCost_le_of_cumulative_erm_avg {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) (D_true : Fin R → ℝ → ℝ)
    {U_star S_sync_δ S_track_δ S_L T_L r_out B_init e_rate a_ep : ℝ}
    (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep)
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hL_nn : ∀ ω e r, 0 ≤ L_ep ω e r)
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    (hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
      alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
      alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂))
    (hL_meas : ∀ e r, AEMeasurable (fun ω => L_ep ω e r) P)
    (hobj0 : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (hD_int : ∀ e, Integrable (fun ω => (R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) P)
    (ho_int : ∀ e, Integrable (fun ω => o_ep ω e) P)
    (hδ_int : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0)
    (hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ)
    (hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ)
    (hSL : ∀ e, ∫ ω, syncCost c (L_ep ω e) ∂P ≤ S_L)
    (hTL : ∀ e, ∫ ω, trackCost c L_tgt (L_ep ω e) ∂P ≤ T_L)
    (herm_ev : ∀ ε > 0, ∀ᶠ e : ℕ in atTop,
      ∫ ω, coupledObj R c L_tgt D_true (L_ep ω e) ∂P ≤ U_star + ε)
    (hout_ep : ∀ e,
      ∫ ω, o_ep ω e ∂P ≤ ∫ ω, ((R : ℝ)⁻¹ * ∑ r, D_true r (L_ep ω e r)) ∂P + r_out)
    (hinit : ∀ e,
      ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r) ∂P
        + ∫ ω, o_ep ω e ∂P ≤ B_init)
    (hdom : ∃ D : Ω → ℝ, Integrable D P ∧ ∀ M : ℕ, ∀ᵐ ω ∂P,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
          + o_ep ω e) ≤ D ω)
    (hconv : ∃ K : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun M : ℕ =>
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
          + o_ep ω e)) atTop (𝓝 (K ω))) :
    let B_ss := U_star + (S_sync_δ + S_track_δ)
      + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ) + r_out
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W) * B_ss + e_rate) := by
  intro B_ss
  have hstep : ∀ ε > 0,
      ∫⁻ ω, (world ω).cost (plays ω) c ∂P
        ≤ ENNReal.ofReal ((1 + a_ep / W) * (B_ss + ε) + e_rate) := fun ε hε => by
    obtain ⟨e₀, he₀⟩ := eventually_atTop.mp (herm_ev ε hε)
    have h := expectedCost_le_of_epoch_erm_package P hR c L_tgt hW tStart L_ep δ world plays η
      o_ep D_true e₀ (U_erm := U_star + ε) (S_sync_δ := S_sync_δ) (S_track_δ := S_track_δ)
      (S_L := S_L) (T_L := T_L) (r_out := r_out) (B_init := B_init) (e_rate := e_rate)
      (a_ep := a_ep) he ha hfin hlat hL_nn hlev hη0 ho0 htgt hspan hpert hout hL_meas hobj0
      (fun e _ => hD_int e) ho_int hδ_int hshift hmean hS_sync hS_track
      (fun e _ => hSL e) (fun e _ => hTL e) he₀ (fun e _ => hout_ep e)
      (fun e _ => hinit e) hdom hconv
    refine h.trans_eq ?_
    congr 1; dsimp only [B_ss]; ring
  have hlim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((1 + a_ep / W) * (B_ss + 1 / ((n : ℝ) + 1)) + e_rate)) atTop
      (𝓝 (ENNReal.ofReal ((1 + a_ep / W) * B_ss + e_rate))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n : ℕ => B_ss + 1 / ((n : ℝ) + 1)) atTop (𝓝 (B_ss + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (h1.const_mul (1 + a_ep / W)).add tendsto_const_nhds
  exact ge_of_tendsto' hlim fun n => hstep _ (by positivity)

end CesaroLongRunBridge

end Unisono.Solutions.Adaptive
