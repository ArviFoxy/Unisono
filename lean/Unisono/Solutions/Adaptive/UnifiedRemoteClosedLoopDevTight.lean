/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevWin

/-!
# Tight Majority-Median Device-Filter Bounds on `UnifiedWorld` (`UnifiedRemoteClosedLoopDevTight`)

Tightens the device-filter timestamp read error from the worst-case `devSafeReport` clamp ceiling
(`~27 ms`) down to the physical clean-report median error `ε_rep + 2 * (maxRelSkew + γ) * (win * D)`
(`~7–9 ms`) using `medianOf_mem_Icc_of_majority` (`UnifiedEstBound`), shrinking the playback tube
width `M_tube` by `~3×` without any changes to `UnifiedAlgorithm`:

1. **Section 1 (`TightDeviceFilterDet`):** proves generalized
   `pauseGateAccepts_true_of_delay_le_gen` (for any `δ_cb` with
   `exp κ * δ_cb + win * (exp (2κ) - 1) * D ≤ gateTol`), the majority-median origin bound
   `deviceFilterWithSlow_tight_origin_err`, and drop-in speaker/capture bounds
   `unifiedOutRead_tight_err_of_window` and `unifiedCapRead_tight_err_of_window`.
2. **Section 2 (`TightDevParamsAndDefs`):** defines `tightGaussTail`, two-threshold sliding-window
   hysteresis `hystGood` and `hystCount_bad_and_exit_le`, symbolic `DevTightParams`,
   `DevTightValid`, `DevTightGood`, `devTightBadRate`, `devTightBadConst`, `devTightExitRate`,
   `devTightExitConst`, and deterministic `devTightGood_imp_majority`.

Full-prior probability bounds and speaker/capture specializations live in
`UnifiedRemoteClosedLoopDevTightProb`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog handledAt handledAt_mono le_handledAt)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one fifoMax fifoMax_mono le_fifoMax)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Deterministic majority-median tight `deviceFilterWithSlow` error -/

section TightDeviceFilterDet

/-- **Tight majority-median device-filter read-error ceiling (`unifiedTightDevReadErr`):**
explicit symbolic function of `knobs.devWinHalf`, block duration `D`, report offset `refOff`, and
clean-report tolerance `ε_rep` (no `biasTol`, `Δ_base`, or `gateTol` inflation). -/
def unifiedTightDevReadErr (knobs : UnifiedKnobs ℝ) (D refOff ε_rep : ℝ) : ℝ :=
  let win : ℕ := 2 * (knobs.devWinHalf : ℕ) + 1
  ε_rep + (2 * (maxRelSkew + (Real.exp (2 * maxClockLogRate) - 1))) * ((win : ℝ) * D)
    + (Real.exp (2 * maxClockLogRate) - 1) * |refOff|

/-- Helper: `exp (2 * maxClockLogRate) - 1 ≤ 2 * maxRelSkew`. -/
theorem exp_two_kappa_sub_one_le_two_maxRelSkew :
    Real.exp (2 * maxClockLogRate) - 1 ≤ 2 * (maxRelSkew (K := ℝ)) := by
  have h1 := exp_two_kappa_sub_one_le_physSlope
  unfold physRateBound at h1; unfold maxRelSkew
  linarith

private theorem ringValue_deviceRing_eq_dev {cap b j : ℕ} {tcb rep : ℕ → ℝ} (D : ℝ)
    (pick : ℝ × ℝ → ℝ) (hj : j ∈ lastBlocks cap b) :
    ringValue D pick (deviceRing cap tcb rep b) j = pick (tcb j, rep j) := by
  unfold ringValue deviceRing
  have hsome : ((lastBlocks cap b).find? fun i => decide (i = j)) = some j := by
    cases hf : (lastBlocks cap b).find? (fun i => decide (i = j)) with
    | none => exact absurd (List.find?_eq_none.mp hf j hj) (by simp)
    | some k =>
        have hkj : k = j := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (i = j)) hf)
        subst hkj; rfl
  rw [List.find?_map, show (fun e : ℕ × ℝ × ℝ => decide (e.1 = j))
    ∘ (fun i => (i, tcb i, rep i)) = fun i => decide (i = j) from rfl, hsome]; rfl

private theorem hostReading_diff_bounds (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) {t₁ t₂ : Time} (hle : t₁ ≤ t₂) :
    Real.exp (-maxClockLogRate) * (t₂ - t₁)
        ≤ PathSample.hostReading θ ω h t₂ - PathSample.hostReading θ ω h t₁
      ∧ PathSample.hostReading θ ω h t₂ - PathSample.hostReading θ ω h t₁
          ≤ Real.exp maxClockLogRate * (t₂ - t₁) := by
  have hsb := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds
    (PathSample.continuous_hostLogRateAt θ ω hreg h)
    (PathSample.abs_hostLogRateAt_le θ ω h) hle
  have heq : PathSample.hostReading θ ω h t₂ - PathSample.hostReading θ ω h t₁
      = clockAdvance (PathSample.hostLogRateAt θ ω h) t₂
        - clockAdvance (PathSample.hostLogRateAt θ ω h) t₁ := by
    unfold PathSample.hostReading; ring
  rw [heq]; exact hsb

private theorem hostReading_tbase_drift (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) {tBase : ℕ → Time} {D : ℝ} (hD0 : 0 ≤ D)
    (htBase_step : ∀ {i j : ℕ}, i ≤ j →
      Real.exp (-maxClockLogRate) * (((j : ℝ) - (i : ℝ)) * D) ≤ tBase j - tBase i
      ∧ tBase j - tBase i ≤ Real.exp maxClockLogRate * (((j : ℝ) - (i : ℝ)) * D))
    {i j : ℕ} (hij : i ≤ j) :
    |(PathSample.hostReading θ ω h (tBase j) - (j : ℝ) * D)
      - (PathSample.hostReading θ ω h (tBase i) - (i : ℝ) * D)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * (((j : ℝ) - (i : ℝ)) * D) := by
  set κ := maxClockLogRate
  have hji_nn : 0 ≤ ((j : ℝ) - (i : ℝ)) * D :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) hD0
  obtain ⟨hlo_t, hhi_t⟩ := htBase_step hij
  have hle_t : tBase i ≤ tBase j := by
    have : 0 ≤ Real.exp (-κ) * (((j : ℝ) - (i : ℝ)) * D) :=
      mul_nonneg (Real.exp_pos _).le hji_nn
    linarith
  obtain ⟨hlo_c, hhi_c⟩ := hostReading_diff_bounds θ ω hreg h hle_t
  have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by rw [← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-2 * κ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hhi_all : PathSample.hostReading θ ω h (tBase j) - PathSample.hostReading θ ω h (tBase i)
      ≤ Real.exp (2 * κ) * (((j : ℝ) - (i : ℝ)) * D) := by
    calc PathSample.hostReading θ ω h (tBase j) - PathSample.hostReading θ ω h (tBase i)
        ≤ Real.exp κ * (tBase j - tBase i) := hhi_c
      _ ≤ Real.exp κ * (Real.exp κ * (((j : ℝ) - (i : ℝ)) * D)) :=
          mul_le_mul_of_nonneg_left hhi_t (Real.exp_pos _).le
      _ = Real.exp (2 * κ) * (((j : ℝ) - (i : ℝ)) * D) := by rw [← mul_assoc, he2]
  have hlo_all : Real.exp (-2 * κ) * (((j : ℝ) - (i : ℝ)) * D)
      ≤ PathSample.hostReading θ ω h (tBase j) - PathSample.hostReading θ ω h (tBase i) := by
    calc Real.exp (-2 * κ) * (((j : ℝ) - (i : ℝ)) * D)
        = (Real.exp (-κ) * Real.exp (-κ)) * (((j : ℝ) - (i : ℝ)) * D) := by rw [hem2]
      _ = Real.exp (-κ) * (Real.exp (-κ) * (((j : ℝ) - (i : ℝ)) * D)) := by rw [mul_assoc]
      _ ≤ Real.exp (-κ) * (tBase j - tBase i) :=
          mul_le_mul_of_nonneg_left hlo_t (Real.exp_pos _).le
      _ ≤ PathSample.hostReading θ ω h (tBase j) - PathSample.hostReading θ ω h (tBase i) := hlo_c
  have h1m := one_sub_exp_neg_two_kappa_le
  rw [show (PathSample.hostReading θ ω h (tBase j) - (j : ℝ) * D)
      - (PathSample.hostReading θ ω h (tBase i) - (i : ℝ) * D)
    = (PathSample.hostReading θ ω h (tBase j) - PathSample.hostReading θ ω h (tBase i))
      - (((j : ℝ) - (i : ℝ)) * D) by ring, abs_le]
  exact ⟨by nlinarith only [hlo_all, h1m, hji_nn], by nlinarith only [hhi_all, hji_nn]⟩

/-- Generalized `pauseGateAccepts` acceptance lemma for any delay threshold `δ_cb` satisfying
`exp κ * δ_cb + win * (exp (2κ) - 1) * D ≤ gateTol physRateBound win D`. -/
theorem pauseGateAccepts_true_of_delay_le_gen (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) {win b j : ℕ} {D δ_cb : ℝ} (hwin : 1 ≤ win) (hD0 : 0 ≤ D)
    (hb : 2 * win ≤ b + 1) (hj_lo : b + 1 - win ≤ j) (hj_hi : j ≤ b)
    (hδ_gate : Real.exp maxClockLogRate * δ_cb
      + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D ≤ gateTol physRateBound win D)
    {tBase tcb : ℕ → Time} (hge : ∀ i, tBase i ≤ tcb i)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hdel_j : tcb j - tBase j ≤ δ_cb) (rep : ℕ → ℝ) :
    let ch := PathSample.hostReading θ ω h
    pauseGateAccepts win (gateTol physRateBound win D) D
      (ringValue D Prod.fst (deviceRing (2 * win) (fun i => ch (tcb i)) rep b)) j = true := by
  intro ch
  set ring := deviceRing (2 * win) (fun i => ch (tcb i)) rep b
  unfold pauseGateAccepts; rw [decide_eq_true_eq, sub_le_iff_le_add]
  have hj_mem : j ∈ lastBlocks (2 * win) b := mem_lastBlocks.mpr ⟨by omega, hj_hi⟩
  rw [ringValue_deviceRing_eq_dev D Prod.fst hj_mem]; dsimp only
  have hinf : ∀ i ∈ Finset.Icc (j - win) j,
      ch (tcb j) - (j : ℝ) * D ≤ gateTol physRateBound win D
        + (ringValue D Prod.fst ring i - (i : ℝ) * D) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have hi_mem : i ∈ lastBlocks (2 * win) b := mem_lastBlocks.mpr ⟨by omega, by omega⟩
    rw [ringValue_deviceRing_eq_dev D Prod.fst hi_mem]; dsimp only
    have hi_ge : ch (tBase i) ≤ ch (tcb i) := by
      have h1 := (hostReading_diff_bounds θ ω hreg h (hge i)).1
      have h2 := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr (hge i))
      linarith
    have hj_le : ch (tcb j) ≤ ch (tBase j) + Real.exp maxClockLogRate * δ_cb := by
      have h1 := (hostReading_diff_bounds θ ω hreg h (hge j)).2
      have h2 := mul_le_mul_of_nonneg_left hdel_j (Real.exp_pos maxClockLogRate).le
      linarith
    have hdrift := (abs_le.mp (hostReading_tbase_drift θ ω hreg h hD0 htBase_step hi.2)).2
    have hji_le : ((j : ℝ) - (i : ℝ)) * D ≤ (win : ℝ) * D := by
      have hnat : j - i ≤ win := by omega
      have hreal : ((j - i : ℕ) : ℝ) ≤ (win : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hi.2] at hreal
      exact mul_le_mul_of_nonneg_right hreal hD0
    have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
    have hdrift2 : (Real.exp (2 * maxClockLogRate) - 1) * (((j : ℝ) - (i : ℝ)) * D)
        ≤ (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D := by
      have h1 := mul_le_mul_of_nonneg_left hji_le hkap_nn
      linarith
    linarith
  have hle : ch (tcb j) - (j : ℝ) * D - gateTol physRateBound win D
      ≤ (Finset.Icc (j - win) j).inf' ⟨j, Finset.mem_Icc.mpr ⟨Nat.sub_le j win, le_rfl⟩⟩
          (fun i => ringValue D Prod.fst ring i - (i : ℝ) * D) :=
    Finset.le_inf' _ _ fun i hi => by linarith [hinf i hi]
  unfold slidingMinEnv; linarith

/-- Helper: if `devSafeReport` receives `adjRep` within `[-loTol, +biasTol]` of `now + refOff`,
it returns `adjRep` untouched. -/
theorem devSafeReport_eq_self_of_bounds {cbJitterTol biasTol refOff now adjRep : ℝ}
    (hlo : now + refOff - max cbJitterTol biasTol ≤ adjRep)
    (hhi : adjRep ≤ now + refOff + biasTol) :
    devSafeReport cbJitterTol biasTol refOff now adjRep = adjRep := by
  unfold devSafeReport; dsimp only; rw [ite_eq_left ⟨hlo, hhi⟩]

/-- Helper: `halfWindowSlopes` entries lie in `[-maxRelSkew, +maxRelSkew]`. -/
private theorem tight_halfWindowSlopes_abs_le (D : ℝ) (acc : List (ℕ × ℝ)) (x : ℝ)
    (hx : x ∈ halfWindowSlopes D acc) : |x| ≤ maxRelSkew := by
  unfold halfWindowSlopes at hx; rw [List.mem_filterMap] at hx
  obtain ⟨⟨⟨b₁, r₁⟩, ⟨b₂, r₂⟩⟩, _, hsome⟩ := hx; dsimp only at hsome
  split_ifs at hsome with hlt
  simp only [Option.some.injEq] at hsome; rw [← hsome]
  unfold clampSkew; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by unfold maxRelSkew; norm_num) (min_le_left _ _)⟩

/-- Helper: elements of `lastBlocks cap b` match `Finset.Icc (b + 1 - cap) b` with `Nodup`. -/
private theorem tight_lastBlocks_nodup_len (cap b : ℕ) (hb : cap ≤ b + 1) :
    (lastBlocks cap b).Nodup ∧ (lastBlocks cap b).length = cap := by
  unfold lastBlocks
  refine ⟨List.nodup_range', ?_⟩
  rw [List.length_range']; omega

/-- **Majority-median tight origin error for `deviceFilterWithSlow`
(`deviceFilterWithSlow_tight_origin_err`):**
whenever strictly more than `win / 2` blocks `j ∈ Finset.Icc (b + 1 - win) b` are BOTH accepted by
`pauseGateAccepts` AND satisfy `|safeRep j - (ch (tBase j) + refOff)| ≤ ε_rep`,
`deviceFilterWithSlow` returns `some e` with `e.refBlock ∈ [b + 1 - win, b]`, `|e.slope| ≤
maxRelSkew`, and `|e.origin + e.refBlock * D - (ch (tBase e.refBlock) + refOff)| ≤ ε_rep +
(maxRelSkew + (exp (2κ) - 1)) * (win * D)`! -/
theorem deviceFilterWithSlow_tight_origin_err (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) {slowCap slowMinAnchors : ℕ+} {win stride b : ℕ}
    {D refOff ε_rep : ℝ} (hwin : 1 ≤ win) (hD0 : 0 ≤ D) (hb : 2 * win ≤ b + 1)
    {tBase tcb : ℕ → Time} {safeRep : ℕ → ℝ}
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hmaj :
      let ch := PathSample.hostReading θ ω h
      let ring := deviceRing (2 * win) (fun i => ch (tcb i)) safeRep b
      win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
        pauseGateAccepts win (gateTol physRateBound win D) D (ringValue D Prod.fst ring) j = true
          ∧ |safeRep j - (ch (tBase j) + refOff)| ≤ ε_rep).card)
    (slowRing : List (ℕ × ℝ)) :
    let ch := PathSample.hostReading θ ω h
    let ring := deviceRing (2 * win) (fun i => ch (tcb i)) safeRep b
    ∃ e, (deviceFilterWithSlow slowCap slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ b + 1 - win ≤ e.refBlock ∧ e.refBlock ≤ b ∧ |e.devSlope| ≤ maxRelSkew
      ∧ |e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + refOff)|
          ≤ ε_rep + (maxRelSkew + (Real.exp (2 * maxClockLogRate) - 1)) * ((win : ℝ) * D) := by
  intro ch ring
  set goodSet := (Finset.Icc (b + 1 - win) b).filter fun j =>
    pauseGateAccepts win (gateTol physRateBound win D) D (ringValue D Prod.fst ring) j = true
      ∧ |safeRep j - (ch (tBase j) + refOff)| ≤ ε_rep
  have hgood_pos : 0 < goodSet.card := lt_of_le_of_lt (Nat.zero_le _) hmaj
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hgood_pos
  obtain ⟨hj₀_icc, hj₀_pg, _⟩ := Finset.mem_filter.mp hj₀
  obtain ⟨hj₀_lo, hj₀_hi⟩ := Finset.mem_Icc.mp hj₀_icc
  obtain ⟨e, he⟩ := deviceFilterWithSlow_isSome_of_accepts (slowCap := slowCap)
    (slowMinAnchors := slowMinAnchors) (stride := stride) hb hj₀_lo hj₀_hi hj₀_pg slowRing
  refine ⟨e, he, ?_⟩
  set tol := gateTol physRateBound win D
  set errTol := ε_rep + (maxRelSkew + (Real.exp (2 * maxClockLogRate) - 1)) * ((win : ℝ) * D)
  have hdrop : (ring.drop (ring.length - win)).map Prod.fst = lastBlocks win b := by
    have hlen : ring.length = 2 * win := by
      dsimp only [ring]; unfold deviceRing
      rw [List.length_map]; exact (tight_lastBlocks_nodup_len (2 * win) b hb).2
    have hsub : ring.length - win = win := by omega
    rw [hsub]; dsimp only [ring]; unfold deviceRing
    rw [← List.map_drop, List.map_map,
      show (Prod.fst ∘ fun j => (j, (fun i => ch (tcb i)) j, safeRep j)) = id from rfl,
      List.map_id]
    unfold lastBlocks; rw [List.drop_range']; congr 1 <;> omega
  unfold deviceFilterWithSlow at he; dsimp only at he
  set accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  set acc := accBlocks.map fun k => (k, ringValue D Prod.snd ring k - (k : ℝ) * D)
  cases hlast : acc.getLast? with
  | none => rw [hlast] at he; simp at he
  | some pRef =>
      rcases pRef with ⟨bRef, rRef⟩
      rw [hlast] at he; dsimp only at he; simp only [Option.some.injEq] at he
      set nextSlow := updateSlowRing slowCap stride slowRing acc
      set slopeSrc := if (slowMinAnchors : ℕ) ≤ nextSlow.length then nextSlow else acc
      set slopes := halfWindowSlopes D slopeSrc
      set slope := if slopes.isEmpty then 0 else medianOf slopes
      set origs := acc.map fun (j, r) => r - slope * (((j : ℝ) - (bRef : ℝ)) * D)
      have he_eq : e = ⟨bRef, medianOf origs, slope⟩ := he.symm
      have hbRef_mem_acc : (bRef, rRef) ∈ acc := List.mem_of_getLast? hlast
      have hbRef_mem_blk : bRef ∈ accBlocks := by
        obtain ⟨j, hj, hp⟩ := List.mem_map.mp hbRef_mem_acc
        simp only [Prod.mk.injEq] at hp; exact hp.1 ▸ hj
      have hbRef_rg : b + 1 - win ≤ bRef ∧ bRef ≤ b := by
        have h1 := (List.mem_filter.mp hbRef_mem_blk).1
        rw [hdrop] at h1; obtain ⟨hlo, hhi⟩ := mem_lastBlocks.mp h1; exact ⟨by omega, hhi⟩
      have hslope_bd : |slope| ≤ maxRelSkew := by
        dsimp only [slope]
        by_cases hemp : slopes.isEmpty = true
        · rw [ite_eq_left hemp, abs_zero]; unfold maxRelSkew; norm_num
        · rw [ite_eq_right hemp]
          have hne : slopes ≠ [] := fun h => hemp (by simp [h])
          have hpos : 0 < slopes.length := List.length_pos_of_ne_nil hne
          have hfeq : slopes.filter (fun x => decide (-maxRelSkew ≤ x ∧ x ≤ maxRelSkew))
              = slopes := List.filter_eq_self.mpr fun x hx =>
            decide_eq_true_eq.mpr (abs_le.mp (tight_halfWindowSlopes_abs_le D slopeSrc x hx))
          exact abs_le.mpr (medianOf_mem_Icc_of_majority hne (by rw [hfeq]; omega))
      have hacc_ne : acc ≠ [] := fun h => by rw [h] at hlast; cases hlast
      have horigs_ne : origs ≠ [] := by dsimp only [origs]; simp [hacc_ne]
      have hacc_nd : accBlocks.Nodup := by
        dsimp only [accBlocks]; rw [hdrop]
        exact (tight_lastBlocks_nodup_len win b (by omega)).1.filter _
      have horigs_len_le : origs.length ≤ win := by
        dsimp only [origs, acc, accBlocks]
        rw [List.length_map, List.length_map, hdrop]
        exact (List.length_filter_le _ _).trans (tight_lastBlocks_nodup_len win b (by omega)).2.le
      have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
      set lo := (ch (tBase bRef) + refOff - (bRef : ℝ) * D) - errTol
      set hi := (ch (tBase bRef) + refOff - (bRef : ℝ) * D) + errTol
      let fOrig : ℕ → ℝ := fun j =>
        (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
      have horigs_eq : origs = accBlocks.map fOrig := by
        dsimp only [origs, acc, fOrig]; rw [List.map_map]; rfl
      have hgood_orig : ∀ j ∈ goodSet, j ∈ accBlocks ∧ lo ≤ fOrig j ∧ fOrig j ≤ hi := by
        intro j hj
        obtain ⟨hj_icc, hj_pg, hj_err⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_icc
        have hj_in_acc : j ∈ accBlocks := by
          dsimp only [accBlocks]; rw [hdrop]
          exact List.mem_filter.mpr ⟨mem_lastBlocks.mpr ⟨by omega, hj_hi⟩, hj_pg⟩
        have hj_ring : j ∈ lastBlocks (2 * win) b := mem_lastBlocks.mpr ⟨by omega, hj_hi⟩
        have hr_eq : ringValue D Prod.snd ring j = safeRep j :=
          ringValue_deviceRing_eq_dev D Prod.snd hj_ring
        have hjb_dist : |(j : ℝ) - (bRef : ℝ)| ≤ (win : ℝ) := by
          rw [abs_le]
          have h5 : (j : ℝ) - (bRef : ℝ) ≤ (win : ℝ) := by
            have : j ≤ bRef + win := by omega
            have : (j : ℝ) ≤ (bRef : ℝ) + (win : ℝ) := by exact_mod_cast this
            linarith
          have h6 : (bRef : ℝ) - (j : ℝ) ≤ (win : ℝ) := by
            have : bRef ≤ j + win := by omega
            have : (bRef : ℝ) ≤ (j : ℝ) + (win : ℝ) := by exact_mod_cast this
            linarith
          exact ⟨by linarith, h5⟩
        have hdrift_jb : |(ch (tBase j) - (j : ℝ) * D) - (ch (tBase bRef) - (bRef : ℝ) * D)|
            ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((win : ℝ) * D) := by
          rcases le_total j bRef with hle | hle
          · have hd := hostReading_tbase_drift θ ω hreg h hD0 htBase_step hle
            rw [abs_sub_comm] at hd
            have hle_w : ((bRef : ℝ) - (j : ℝ)) * D ≤ (win : ℝ) * D :=
              mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hjb_dist).1]) hD0
            exact hd.trans (mul_le_mul_of_nonneg_left hle_w hkap_nn)
          · have hd := hostReading_tbase_drift θ ω hreg h hD0 htBase_step hle
            have hle_w : ((j : ℝ) - (bRef : ℝ)) * D ≤ (win : ℝ) * D :=
              mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hjb_dist).2]) hD0
            exact hd.trans (mul_le_mul_of_nonneg_left hle_w hkap_nn)
        have hsl_term : |slope * (((j : ℝ) - (bRef : ℝ)) * D)|
            ≤ maxRelSkew * ((win : ℝ) * D) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hD0]
          have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
          exact mul_le_mul hslope_bd (mul_le_mul_of_nonneg_right hjb_dist hD0)
            (mul_nonneg (abs_nonneg _) hD0) hmrs0
        have hde : fOrig j - (ch (tBase bRef) + refOff - (bRef : ℝ) * D)
            = (safeRep j - (ch (tBase j) + refOff))
              + ((ch (tBase j) - (j : ℝ) * D) - (ch (tBase bRef) - (bRef : ℝ) * D))
              - slope * (((j : ℝ) - (bRef : ℝ)) * D) := by
          dsimp only [fOrig]; rw [hr_eq]; ring
        have habs : |fOrig j - (ch (tBase bRef) + refOff - (bRef : ℝ) * D)| ≤ errTol := by
          rw [hde]
          have h1 := abs_sub ((safeRep j - (ch (tBase j) + refOff))
            + ((ch (tBase j) - (j : ℝ) * D) - (ch (tBase bRef) - (bRef : ℝ) * D)))
            (slope * (((j : ℝ) - (bRef : ℝ)) * D))
          have h2 := abs_add_le (safeRep j - (ch (tBase j) + refOff))
            ((ch (tBase j) - (j : ℝ) * D) - (ch (tBase bRef) - (bRef : ℝ) * D))
          dsimp only [errTol]; nlinarith only [h1, h2, hj_err, hdrift_jb, hsl_term]
        obtain ⟨h1, h2⟩ := abs_le.mp habs
        exact ⟨hj_in_acc, by dsimp only [lo]; linarith, by dsimp only [hi]; linarith⟩
      have hcard_le : goodSet.card
          ≤ (origs.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length := by
        rw [horigs_eq, List.filter_map, List.length_map]
        set filt := accBlocks.filter fun j => decide (lo ≤ fOrig j ∧ fOrig j ≤ hi)
        have hnd_filt : filt.Nodup := hacc_nd.filter _
        have hsub : goodSet ⊆ filt.toFinset := fun j hj => by
          obtain ⟨hin, hlo, hhi⟩ := hgood_orig j hj
          exact List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hin, decide_eq_true_eq.mpr ⟨hlo, hhi⟩⟩)
        calc goodSet.card ≤ filt.toFinset.card := Finset.card_le_card hsub
          _ = filt.length := List.toFinset_card_of_nodup hnd_filt
      have hmaj_orig : origs.length / 2
          < (origs.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length := by
        have hdiv : origs.length / 2 ≤ win / 2 := Nat.div_le_div_right horigs_len_le
        have hgt : win / 2 < goodSet.card := hmaj
        omega
      have hmed := medianOf_mem_Icc_of_majority horigs_ne hmaj_orig
      rw [he_eq]
      refine ⟨hbRef_rg.1, hbRef_rg.2, hslope_bd, ?_⟩
      dsimp only
      rw [abs_le]
      exact ⟨by dsimp only [lo] at hmed; linarith [hmed.1],
        by dsimp only [hi] at hmed; linarith [hmed.2]⟩

/-- Helper: host-clock vs device-clock drift between two `devTimeOf` instants (public copy). -/
private theorem tight_hostReading_devTimeOf_drift (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (h : H) (x : Option (Fin R))
    (tStart a₁ a₂ : ℝ) :
    |(PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₂)
        - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₁)) - (a₂ - a₁)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * |a₂ - a₁| := by
  set κ := maxClockLogRate
  have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by rw [← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-2 * κ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1m := one_sub_exp_neg_two_kappa_le
  have hstep : ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ →
      |(PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart u₂)
          - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart u₁)) - (u₂ - u₁)|
        ≤ (Real.exp (2 * κ) - 1) * (u₂ - u₁) := fun {u₁ u₂} hle => by
    have hdu : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hle
    obtain ⟨hlo_t, hhi_t⟩ := devTimeOf_sub_bounds θ ω hreg dep x tStart hle
    have htle : PathSample.devTimeOf θ ω dep x tStart u₁
        ≤ PathSample.devTimeOf θ ω dep x tStart u₂ := by
      have := mul_nonneg (Real.exp_pos (-κ)).le hdu; linarith
    obtain ⟨hlo_c, hhi_c⟩ := hostReading_diff_bounds θ ω hreg h htle
    have hhi_all : PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart u₂)
        - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart u₁)
        ≤ Real.exp (2 * κ) * (u₂ - u₁) := by
      calc _ ≤ Real.exp κ * (PathSample.devTimeOf θ ω dep x tStart u₂
                - PathSample.devTimeOf θ ω dep x tStart u₁) := hhi_c
        _ ≤ Real.exp κ * (Real.exp κ * (u₂ - u₁)) :=
            mul_le_mul_of_nonneg_left hhi_t (Real.exp_pos _).le
        _ = Real.exp (2 * κ) * (u₂ - u₁) := by rw [← mul_assoc, he2]
    have hlo_all : Real.exp (-2 * κ) * (u₂ - u₁)
        ≤ PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart u₂)
          - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart u₁) := by
      calc Real.exp (-2 * κ) * (u₂ - u₁)
          = (Real.exp (-κ) * Real.exp (-κ)) * (u₂ - u₁) := by rw [hem2]
        _ = Real.exp (-κ) * (Real.exp (-κ) * (u₂ - u₁)) := by rw [mul_assoc]
        _ ≤ Real.exp (-κ) * (PathSample.devTimeOf θ ω dep x tStart u₂
              - PathSample.devTimeOf θ ω dep x tStart u₁) :=
            mul_le_mul_of_nonneg_left hlo_t (Real.exp_pos _).le
        _ ≤ _ := hlo_c
    rw [abs_le]; exact ⟨by nlinarith only [hlo_all, h1m, hdu], by nlinarith only [hhi_all, hdu]⟩
  rcases le_total a₁ a₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep hle
  · rw [abs_sub_comm a₂ a₁, abs_of_nonneg (sub_nonneg.mpr hle),
      show (PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₂)
          - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₁)) - (a₂ - a₁)
        = -((PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₁)
          - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₂))
          - (a₁ - a₂)) by ring, abs_neg]
    exact hstep hle

/-- **Tight majority-median speaker `readAt` bound (`unifiedOutRead_tight_err_of_window`):**
drop-in upgrade of `unifiedOutRead_err_of_window` using clean-report majority on `[b + 1 - win, b]`,
giving `|e.readAt dep.rate D_r k - ch (outAt k)| ≤ unifiedTightDevReadErr knobs D_r (lead r) ε_rep`
(with `ε_rep = ε_err + (exp (2κ) - 1) * |lead r|`). -/
theorem unifiedOutRead_tight_err_of_window [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R) (r : Fin R)
    {stride b : ℕ} {δ_cb ε_err : ℝ}
    (hb : 2 * (2 * (knobs.devWinHalf : ℕ) + 1) ≤ b + 1)
    (hδ_gate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      Real.exp maxClockLogRate * δ_cb + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D
        ≤ gateTol physRateBound win D)
    (hε_hi :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε_rep := ε_err + (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r|
      ε_rep ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
    (hε_lo :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε_rep := ε_err + (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r|
      Real.exp maxClockLogRate * δ_cb + ε_rep
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (dep.speakerLead r)))
    (hmaj :
      let w := unifiedWorld dep p
      let θ := extractHyper p.1; let ω := extractDyn p.2
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let B := dep.devBlockSize (some (dep.device r))
      win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
        (w.speaker r).asked j - PathSample.requestAt θ ω dep r j ≤ δ_cb
          ∧ |PathSample.devTotalReportErr θ ω dep (some (dep.device r)) j
              (PathSample.outAt θ ω dep r (j * B)) (PathSample.speakerPrePause θ ω dep r j)|
              ≤ ε_err).card)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    let ε_rep := ε_err + (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r|
    let ring := deviceRing (2 * win) (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
      (unifiedOutSafeRep dep knobs w r) b
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ ∀ k, b * B ≤ k → k < (b + 1) * B →
          |e.readAt dep.rate D k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
            ≤ unifiedTightDevReadErr knobs D (dep.speakerLead r) ε_rep := by
  intro w win B D ε_rep ring
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  have hwin : 1 ≤ win := by dsimp only [win]; omega
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg B) dep.rate_pos.le
  set tBase : ℕ → Time := fun i => PathSample.requestAt θ ω dep r i
  set tcb : ℕ → Time := fun i => (w.speaker r).asked i
  set ch := PathSample.hostReading θ ω (dep.host r)
  have hge : ∀ i, tBase i ≤ tcb i := fun i => by
    have h1 : tBase i ≤ PathSample.speakerPrePause θ ω dep r i := by
      unfold PathSample.speakerPrePause
      refine le_trans (le_add_of_nonneg_right
        (PathSample.devCbJitter_nonneg θ ω dep (some (dep.device r)) i (tBase i))) ?_
      exact le_fifoMax (fun b' => PathSample.requestAt θ ω dep r b'
        + PathSample.devCbJitter θ ω dep (some (dep.device r)) b'
            (PathSample.requestAt θ ω dep r b')) i
    exact h1.trans (le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _)
  have htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro i k hik
    have hle : (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        ≤ (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by
      have : (i * B : ℕ) ≤ k * B := Nat.mul_le_mul_right B hik
      have h1 : ((i * B : ℕ) : ℝ) ≤ ((k * B : ℕ) : ℝ) := by exact_mod_cast this
      linarith [div_le_div_of_nonneg_right h1 dep.rate_pos.le]
    have hdiff : (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        - (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = ((k : ℝ) - (i : ℝ)) * D := by
      dsimp only [D]; push_cast; ring
    have hsb := devTimeOf_sub_bounds θ ω hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) hle
    rwa [hdiff] at hsb
  have hmaj_orig : win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      pauseGateAccepts win (gateTol physRateBound win D) D (ringValue D Prod.fst ring) j = true
        ∧ |unifiedOutSafeRep dep knobs w r j - (ch (tBase j) + dep.speakerLead r)|
            ≤ ε_rep).card := by
    refine lt_of_lt_of_le hmaj (Finset.card_le_card fun j hj => ?_)
    obtain ⟨hj_icc, hdel_j, herr_j⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_icc
    refine Finset.mem_filter.mpr ⟨hj_icc, ?_, ?_⟩
    · exact pauseGateAccepts_true_of_delay_le_gen θ ω hreg (dep.host r) hwin hD0 hb hj_lo hj_hi
        hδ_gate hge htBase_step hdel_j (unifiedOutSafeRep dep knobs w r)
    · have hlead_j : |(ch (PathSample.outAt θ ω dep r (j * B)) - ch (tBase j))
          - dep.speakerLead r| ≤ (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r| := by
        have hsub : ((j * B : ℕ) : ℝ) / dep.rate
            - (((j * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = dep.speakerLead r := by ring
        simpa [PathSample.outAt, tBase, PathSample.requestAt, hsub] using
          tight_hostReading_devTimeOf_drift θ ω hreg dep (dep.host r) (some (dep.device r))
            (PathSample.devStartTime ω (dep.device r))
            (((j * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
            (((j * B : ℕ) : ℝ) / dep.rate)
      have hraw_err : |(w.speaker r).reported j - (ch (tBase j) + dep.speakerLead r)| ≤ ε_rep := by
        have hde : (w.speaker r).reported j - (ch (tBase j) + dep.speakerLead r)
            = ((ch (PathSample.outAt θ ω dep r (j * B)) - ch (tBase j)) - dep.speakerLead r)
              + PathSample.devTotalReportErr θ ω dep (some (dep.device r)) j
                  (PathSample.outAt θ ω dep r (j * B))
                  (PathSample.speakerPrePause θ ω dep r j) := by
          change ch (PathSample.outAt θ ω dep r (j * B)) + _ - _ = _; ring
        rw [hde]
        exact (abs_add_le _ _).trans (by dsimp only [ε_rep]; linarith)
      obtain ⟨hnow_lo, hnow_hi⟩ := hostReading_diff_bounds θ ω hreg (dep.host r) (hge j)
      have hnow_ge : ch (tBase j) ≤ ch (tcb j) := by
        have := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr (hge j))
        linarith
      have hnow_le : ch (tcb j) ≤ ch (tBase j) + Real.exp maxClockLogRate * δ_cb := by
        have := mul_le_mul_of_nonneg_left hdel_j (Real.exp_pos maxClockLogRate).le
        linarith
      obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hraw_err
      have hsafe_eq : unifiedOutSafeRep dep knobs w r j = (w.speaker r).reported j := by
        unfold unifiedOutSafeRep; dsimp only at hε_hi hε_lo
        change devSafeReport knobs.cbJitterTol
          (devBiasTol knobs.biasTolFloor D (dep.speakerLead r)) (dep.speakerLead r)
          (ch (tcb j)) ((w.speaker r).reported j) = (w.speaker r).reported j
        exact devSafeReport_eq_self_of_bounds (by linarith) (by linarith)
      rw [hsafe_eq]; exact hraw_err
  obtain ⟨e, he, hbRef_lo, hbRef_hi, hslope_bd, horig_err⟩ :=
    deviceFilterWithSlow_tight_origin_err θ ω hreg (dep.host r) (slowCap := knobs.devSlowCap)
      (slowMinAnchors := knobs.slowMinAnchors) (stride := stride) hwin hD0 hb htBase_step
      hmaj_orig slowRing
  refine ⟨e, he, fun k hk_lo hk_hi => ?_⟩
  have hdiff_k : 0 ≤ (k : ℝ) / dep.rate - (e.refBlock : ℝ) * D
      ∧ (k : ℝ) / dep.rate - (e.refBlock : ℝ) * D ≤ (win : ℝ) * D := by
    have h1 : e.refBlock * B ≤ k := le_trans (Nat.mul_le_mul_right B hbRef_hi) hk_lo
    have h2 : k ≤ (e.refBlock + win) * B := by
      have : b + 1 ≤ e.refBlock + win := by omega
      exact le_trans (Nat.le_of_lt hk_hi) (Nat.mul_le_mul_right B this)
    have h1r : ((e.refBlock * B : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2r : (k : ℝ) ≤ (((e.refBlock + win) * B : ℕ) : ℝ) := by exact_mod_cast h2
    have hd1 := div_le_div_of_nonneg_right h1r dep.rate_pos.le
    have hd2 := div_le_div_of_nonneg_right h2r dep.rate_pos.le
    have heq1 : ((e.refBlock * B : ℕ) : ℝ) / dep.rate = (e.refBlock : ℝ) * D := by
      dsimp only [D]; push_cast; ring
    have heq2 : (((e.refBlock + win) * B : ℕ) : ℝ) / dep.rate
        = (e.refBlock : ℝ) * D + (win : ℝ) * D := by
      dsimp only [D]; push_cast; ring
    rw [heq1] at hd1; rw [heq2] at hd2
    exact ⟨by linarith, by linarith⟩
  have hlead_drift : |(ch (PathSample.outAt θ ω dep r (e.refBlock * B)) - ch (tBase e.refBlock))
      - dep.speakerLead r| ≤ (Real.exp (2 * maxClockLogRate) - 1) * |dep.speakerLead r| := by
    have hsub : ((e.refBlock * B : ℕ) : ℝ) / dep.rate
        - (((e.refBlock * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = dep.speakerLead r := by
      ring
    simpa [PathSample.outAt, tBase, PathSample.requestAt, hsub] using
      tight_hostReading_devTimeOf_drift θ ω hreg dep (dep.host r) (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r))
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate)
  have hout_drift : |(ch (PathSample.outAt θ ω dep r k)
      - ch (PathSample.outAt θ ω dep r (e.refBlock * B)))
      - ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((win : ℝ) * D) := by
    have hsub : (k : ℝ) / dep.rate - ((e.refBlock * B : ℕ) : ℝ) / dep.rate
        = (k : ℝ) / dep.rate - (e.refBlock : ℝ) * D := by dsimp only [D]; push_cast; ring
    have hd := tight_hostReading_devTimeOf_drift θ ω hreg dep (dep.host r) (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r))
      (((e.refBlock * B : ℕ) : ℝ) / dep.rate) ((k : ℝ) / dep.rate)
    rw [hsub, abs_of_nonneg hdiff_k.1] at hd
    have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
    exact hd.trans (mul_le_mul_of_nonneg_left hdiff_k.2 hkap_nn)
  have hsl_term : |e.devSlope * ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
      ≤ maxRelSkew * ((win : ℝ) * D) := by
    rw [abs_mul, abs_of_nonneg hdiff_k.1]
    have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
    exact mul_le_mul hslope_bd hdiff_k.2 hdiff_k.1 hmrs0
  have hde : e.readAt dep.rate D k - ch (PathSample.outAt θ ω dep r k)
      = (e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + dep.speakerLead r))
        - ((ch (PathSample.outAt θ ω dep r (e.refBlock * B)) - ch (tBase e.refBlock))
          - dep.speakerLead r)
        - ((ch (PathSample.outAt θ ω dep r k) - ch (PathSample.outAt θ ω dep r (e.refBlock * B)))
          - ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
        + e.devSlope * ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D) := by
    unfold DevEst.readAt; ring
  change |e.readAt dep.rate D k - ch (PathSample.outAt θ ω dep r k)| ≤ _
  rw [hde]
  have htri : ∀ a₁ a₂ a₃ a₄ : ℝ, |a₁ - a₂ - a₃ + a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
    fun a₁ a₂ a₃ a₄ => by
      have h1 := abs_add_le (a₁ - a₂ - a₃) a₄
      have h2 := abs_sub (a₁ - a₂) a₃
      have h3 := abs_sub a₁ a₂
      linarith
  calc _ ≤ _ := htri _ _ _ _
    _ ≤ unifiedTightDevReadErr knobs D (dep.speakerLead r) ε_rep := by
      dsimp only [unifiedTightDevReadErr, win]
      nlinarith only [horig_err, hlead_drift, hout_drift, hsl_term]

/-- **Tight majority-median capture `readAt` & clamped `capRead` bound
(`unifiedCapRead_tight_err_of_window`):**
drop-in upgrade of `unifiedCapRead_err_of_window` using clean-report majority on `[b + 1 - win, b]`.
-/
theorem unifiedCapRead_tight_err_of_window [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R)
    {stride b : ℕ} {δ_cb ε_err : ℝ}
    (hb : 2 * (2 * (knobs.devWinHalf : ℕ) + 1) ≤ b + 1)
    (hδ_gate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      Real.exp maxClockLogRate * δ_cb + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D
        ≤ gateTol physRateBound win D)
    (hε_hi :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε_rep := ε_err + (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate
      ε_rep ≤ devBiasTol knobs.biasTolFloor D (-D))
    (hε_lo :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε_rep := ε_err + (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate
      Real.exp maxClockLogRate * δ_cb + ε_rep
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D)))
    (hmaj :
      let w := unifiedWorld dep p
      let θ := extractHyper p.1; let ω := extractDyn p.2
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let B := dep.devBlockSize none
      win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
        w.source.handed j - PathSample.captureAt θ ω dep ((j + 1) * B - 1) ≤ δ_cb
          ∧ |PathSample.devTotalReportErr θ ω dep none j
              (PathSample.captureAt θ ω dep (j * B)) (PathSample.capturePrePause θ ω dep j)|
              ≤ ε_err).card)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let ε_rep := ε_err + (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock dep.sender).read (w.source.handed i))
      (unifiedCapSafeRep dep knobs w) b
    let now := (w.clock dep.sender).read (w.source.handed b)
    let capErr := unifiedTightDevReadErr knobs D (-D) ε_rep + 1 / dep.rate
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ |e.readAt dep.rate D (b * B) - (w.clock dep.sender).read (w.source.capture (b * B))|
          ≤ capErr
      ∧ (w.source.kept b = true →
          |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
              - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr) := by
  intro w cfg win B D ε_rep ring now capErr
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  have hwin : 1 ≤ win := by dsimp only [win]; omega
  have hBpos : 1 ≤ B := dep.devBlockSize_pos none
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg B) dep.rate_pos.le
  have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
  set tBase : ℕ → Time := fun i => PathSample.captureAt θ ω dep ((i + 1) * B - 1)
  set tcb : ℕ → Time := fun i => w.source.handed i
  set ch := PathSample.hostReading θ ω dep.sender
  have hge : ∀ i, tBase i ≤ tcb i := fun i => w.source.handed_after i
  have htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro i k hik
    have hnat : (i + 1) * B - 1 ≤ (k + 1) * B - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B (Nat.add_le_add_right hik 1)) 1
    have hle : (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate ≤ (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnat) dep.rate_pos.le
    have hdiff : (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate
        - (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate = ((k : ℝ) - (i : ℝ)) * D := by
      have hi1 : 1 ≤ (i + 1) * B := by nlinarith
      have hk1 : 1 ≤ (k + 1) * B := by nlinarith
      rw [Nat.cast_sub hi1, Nat.cast_sub hk1]; dsimp only [D]; push_cast; ring
    have hsb := devTimeOf_sub_bounds θ ω hreg dep none 0 hle
    rwa [hdiff] at hsb
  have hcap_off : ∀ j : ℕ,
      |(ch (PathSample.captureAt θ ω dep (j * B)) - ch (tBase j)) - (-D)|
        ≤ (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate := fun j => by
    have hj1 : 1 ≤ (j + 1) * B := by nlinarith
    have hsub : ((j * B : ℕ) : ℝ) / dep.rate - (((j + 1) * B - 1 : ℕ) : ℝ) / dep.rate
        = -(D - 1 / dep.rate) := by
      rw [Nat.cast_sub hj1]; dsimp only [D]; push_cast; ring
    have hD_ge : 1 / dep.rate ≤ D := by
      dsimp only [D]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hBpos) dep.rate_pos.le
    have habs_sub : |-(D - 1 / dep.rate)| ≤ D := by
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hD_ge)]
      linarith [div_pos one_pos dep.rate_pos]
    have hd := tight_hostReading_devTimeOf_drift θ ω hreg dep dep.sender none 0
      ((((j + 1) * B - 1 : ℕ) : ℝ) / dep.rate) (((j * B : ℕ) : ℝ) / dep.rate)
    rw [hsub] at hd
    have h1 := hd.trans (mul_le_mul_of_nonneg_left habs_sub hkap_nn)
    have heq : (ch (PathSample.captureAt θ ω dep (j * B)) - ch (tBase j)) - (-D)
        = ((ch (PathSample.captureAt θ ω dep (j * B)) - ch (tBase j)) - -(D - 1 / dep.rate))
          + 1 / dep.rate := by ring
    rw [heq]
    calc _ ≤ _ + |1 / dep.rate| := abs_add_le _ _
      _ ≤ (Real.exp (2 * maxClockLogRate) - 1) * D + 1 / dep.rate := by
        rw [abs_of_pos (div_pos one_pos dep.rate_pos)]
        change |ch (PathSample.captureAt θ ω dep (j * B)) - ch (tBase j) - -(D - 1 / dep.rate)|
          ≤ (Real.exp (2 * maxClockLogRate) - 1) * D at h1
        linarith
  have hmaj_orig : win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      pauseGateAccepts win (gateTol physRateBound win D) D (ringValue D Prod.fst ring) j = true
        ∧ |unifiedCapSafeRep dep knobs w j - (ch (tBase j) + (-D))| ≤ ε_rep).card := by
    refine lt_of_lt_of_le hmaj (Finset.card_le_card fun j hj => ?_)
    obtain ⟨hj_icc, hdel_j, herr_j⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_icc
    refine Finset.mem_filter.mpr ⟨hj_icc, ?_, ?_⟩
    · exact pauseGateAccepts_true_of_delay_le_gen θ ω hreg dep.sender hwin hD0 hb hj_lo hj_hi
        hδ_gate hge htBase_step hdel_j (unifiedCapSafeRep dep knobs w)
    · have hraw_err : |w.source.reported j - (ch (tBase j) + (-D))| ≤ ε_rep := by
        have hde : w.source.reported j - (ch (tBase j) + (-D))
            = ((ch (PathSample.captureAt θ ω dep (j * B)) - ch (tBase j)) - (-D))
              + PathSample.devTotalReportErr θ ω dep none j
                  (PathSample.captureAt θ ω dep (j * B))
                  (PathSample.capturePrePause θ ω dep j) := by
          change ch (PathSample.captureAt θ ω dep (j * B)) + _ - _ = _; ring
        rw [hde]
        exact (abs_add_le _ _).trans (by dsimp only [ε_rep]; linarith [hcap_off j])
      obtain ⟨hnow_lo, hnow_hi⟩ := hostReading_diff_bounds θ ω hreg dep.sender (hge j)
      have hnow_ge : ch (tBase j) ≤ ch (tcb j) := by
        have := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr (hge j))
        linarith
      have hnow_le : ch (tcb j) ≤ ch (tBase j) + Real.exp maxClockLogRate * δ_cb := by
        have := mul_le_mul_of_nonneg_left hdel_j (Real.exp_pos maxClockLogRate).le
        linarith
      obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hraw_err
      have hsafe_eq : unifiedCapSafeRep dep knobs w j = w.source.reported j := by
        unfold unifiedCapSafeRep; dsimp only at hε_hi hε_lo
        change devSafeReport knobs.cbJitterTol
          (devBiasTol knobs.biasTolFloor D (-D)) (-D)
          (ch (tcb j)) (w.source.reported j) = w.source.reported j
        exact devSafeReport_eq_self_of_bounds (by linarith) (by linarith)
      rw [hsafe_eq]; exact hraw_err
  obtain ⟨e, he, hbRef_lo, hbRef_hi, hslope_bd, horig_err⟩ :=
    deviceFilterWithSlow_tight_origin_err θ ω hreg dep.sender (slowCap := knobs.devSlowCap)
      (slowMinAnchors := knobs.slowMinAnchors) (stride := stride) hwin hD0 hb htBase_step
      hmaj_orig slowRing
  have hraw_bd : |e.readAt dep.rate D (b * B) - ch (PathSample.captureAt θ ω dep (b * B))|
      ≤ capErr := by
    have hdiff_b : 0 ≤ ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D
        ∧ ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D ≤ (win : ℝ) * D := by
      have heq : ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D
          = ((b : ℝ) - (e.refBlock : ℝ)) * D := by dsimp only [D]; push_cast; ring
      rw [heq]
      have h1 : (e.refBlock : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbRef_hi
      have h2 : (b : ℝ) - (e.refBlock : ℝ) ≤ (win : ℝ) := by
        have : b ≤ e.refBlock + win := by omega
        have : (b : ℝ) ≤ (e.refBlock : ℝ) + (win : ℝ) := by exact_mod_cast this
        linarith
      exact ⟨mul_nonneg (by linarith) hD0, mul_le_mul_of_nonneg_right h2 hD0⟩
    have hcap_drift : |(ch (PathSample.captureAt θ ω dep (b * B))
        - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
        - (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
        ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((win : ℝ) * D) := by
      have hsub : ((b * B : ℕ) : ℝ) / dep.rate - ((e.refBlock * B : ℕ) : ℝ) / dep.rate
          = ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D := by
        dsimp only [D]; push_cast; ring
      have hd := tight_hostReading_devTimeOf_drift θ ω hreg dep dep.sender none 0
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate) (((b * B : ℕ) : ℝ) / dep.rate)
      rw [hsub, abs_of_nonneg hdiff_b.1] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hdiff_b.2 hkap_nn)
    have hsl_term : |e.devSlope * (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
        ≤ maxRelSkew * ((win : ℝ) * D) := by
      rw [abs_mul, abs_of_nonneg hdiff_b.1]
      have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
      exact mul_le_mul hslope_bd hdiff_b.2 hdiff_b.1 hmrs0
    have hde : e.readAt dep.rate D (b * B) - ch (PathSample.captureAt θ ω dep (b * B))
        = (e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + (-D)))
          - ((ch (PathSample.captureAt θ ω dep (e.refBlock * B)) - ch (tBase e.refBlock)) - (-D))
          - ((ch (PathSample.captureAt θ ω dep (b * B))
              - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
            - (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
          + e.devSlope * (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D) := by
      unfold DevEst.readAt; ring
    rw [hde]
    have htri : ∀ a₁ a₂ a₃ a₄ : ℝ, |a₁ - a₂ - a₃ + a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
      fun a₁ a₂ a₃ a₄ => by
        have h1 := abs_add_le (a₁ - a₂ - a₃) a₄
        have h2 := abs_sub (a₁ - a₂) a₃
        have h3 := abs_sub a₁ a₂
        linarith
    have habs_negD : |-D| = D := by rw [abs_neg, abs_of_nonneg hD0]
    calc _ ≤ _ := htri _ _ _ _
      _ ≤ capErr := by
        dsimp only [capErr, unifiedTightDevReadErr, win]
        rw [habs_negD]
        nlinarith only [horig_err, hcap_off e.refBlock, hcap_drift, hsl_term]
  refine ⟨e, he, hraw_bd, fun hkept => ?_⟩
  -- Identical clamping proof: `now - 2 * capBufDur ≤ ch (captureAt (b * B)) ≤ now` when `kept b`.
  have hle_now : ch (PathSample.captureAt θ ω dep (b * B)) ≤ now := by
    have ht1 : PathSample.captureAt θ ω dep (b * B) ≤ tBase b := by
      have hnat : b * B ≤ (b + 1) * B - 1 := by
        have : b * B + 1 ≤ (b + 1) * B := by nlinarith
        omega
      exact (PathSample.captureAt_strictMono θ ω hreg dep).monotone hnat
    have ht2 : PathSample.captureAt θ ω dep (b * B) ≤ w.source.handed b := ht1.trans (hge b)
    have h1 := (hostReading_diff_bounds θ ω hreg dep.sender ht2).1
    have h2 := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr ht2)
    change ch (PathSample.captureAt θ ω dep (b * B)) ≤ ch (w.source.handed b)
    linarith
  have hge_lo : now - 2 * cfg.capBufDur ≤ ch (PathSample.captureAt θ ω dep (b * B)) := by
    have hlt : w.source.handed b < PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B) := by
      change decide _ = true at hkept; exact of_decide_eq_true hkept
    have ht_le : PathSample.captureAt θ ω dep (b * B) ≤ w.source.handed b := by
      have hnat : b * B ≤ (b + 1) * B - 1 := by
        have : b * B + 1 ≤ (b + 1) * B := by nlinarith
        omega
      exact ((PathSample.captureAt_strictMono θ ω hreg dep).monotone hnat).trans (hge b)
    have hdiff_c := (hostReading_diff_bounds θ ω hreg dep.sender ht_le).2
    have hdiff_t : PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B)
        - PathSample.captureAt θ ω dep (b * B)
        ≤ Real.exp maxClockLogRate * cfg.capBufDur := by
      have hle : ((b * B : ℕ) : ℝ) / dep.rate
          ≤ (((b + dep.captureBuffer) * B : ℕ) : ℝ) / dep.rate := by
        have hnat : b * B ≤ (b + dep.captureBuffer) * B :=
          Nat.mul_le_mul_right B (Nat.le_add_right _ _)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) dep.rate_pos.le
      have hsub : (((b + dep.captureBuffer) * B : ℕ) : ℝ) / dep.rate
          - ((b * B : ℕ) : ℝ) / dep.rate = cfg.capBufDur := by
        dsimp only [cfg]; unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
          UnifiedConfig.capBlock UnifiedConfig.ofDeployment
        rw [Nat.max_eq_right hBpos]; push_cast; ring
      have hsb := (devTimeOf_sub_bounds θ ω hreg dep none 0 hle).2
      rwa [hsub] at hsb
    have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
        = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
    have he2_le2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have := exp_two_kappa_sub_one_le_two_maxRelSkew
      unfold maxRelSkew at this; linarith
    have hbuf0 : 0 ≤ cfg.capBufDur := by
      dsimp only [cfg]; unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
        UnifiedConfig.ofDeployment
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
    change ch (w.source.handed b) - 2 * cfg.capBufDur ≤ ch (PathSample.captureAt θ ω dep (b * B))
    have h1 : ch (w.source.handed b) - ch (PathSample.captureAt θ ω dep (b * B))
        ≤ Real.exp maxClockLogRate * (Real.exp maxClockLogRate * cfg.capBufDur) :=
      hdiff_c.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    rw [← mul_assoc, he2] at h1
    nlinarith only [h1, he2_le2, hbuf0]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hraw_bd
  change |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
      - ch (PathSample.captureAt θ ω dep (b * B))| ≤ capErr
  rw [abs_le]
  constructor
  · have : min now (e.readAt dep.rate D (b * B))
        ≥ ch (PathSample.captureAt θ ω dep (b * B)) - capErr :=
      le_min (by linarith [abs_nonneg (e.readAt dep.rate D (b * B)
        - ch (PathSample.captureAt θ ω dep (b * B)))]) (by linarith)
    linarith [le_max_right (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))]
  · have h1 : now - 2 * cfg.capBufDur ≤ ch (PathSample.captureAt θ ω dep (b * B)) + capErr := by
      linarith [abs_nonneg (e.readAt dep.rate D (b * B)
        - ch (PathSample.captureAt θ ω dep (b * B)))]
    have h2 : min now (e.readAt dep.rate D (b * B))
        ≤ ch (PathSample.captureAt θ ω dep (b * B)) + capErr :=
      (min_le_right _ _).trans (by linarith)
    linarith [max_le h1 h2]

end TightDeviceFilterDet

/-! ## Section 2: Tight Gaussian Tail, Sliding-Window Hysteresis, and `DevTight` Definitions -/

section TightDevParamsAndDefs

/-- **Tight standard-Gaussian upper tail (`tightGaussTail`):**
`min ((1/2) * exp (-z²/2)) (fpGaussTail z)` — 2× tighter than `fpGaussTail` at small `z > 0` and
exact Mills-ratio asymptotics at large `z`. -/
def tightGaussTail (z : ℝ) : ℝ :=
  min ((1 / 2) * Real.exp (-(z ^ 2 / 2))) (fpGaussTail z)

theorem tightGaussTail_nonneg (z : ℝ) : 0 ≤ tightGaussTail z :=
  le_min (by positivity) (fpGaussTail_nonneg z)

theorem tightGaussTail_le_fpGaussTail (z : ℝ) : tightGaussTail z ≤ fpGaussTail z :=
  min_le_right _ _

/-- **Half-exponential Gaussian tail bound:** for every `a ≥ 0`,
`gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal ((1 / 2) * exp (-(a ^ 2 / 2)))`. -/
theorem gaussianReal_Ioi_le_half_exp {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-(a ^ 2 / 2))) := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_apply_eq_integral 0 h1ne (Set.Ioi a)]
  have hshift : ∫ x in Set.Ioi a, gaussianPDFReal 0 1 x
      = ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + a) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self (f := fun x =>
        (Set.Ioi a).indicator (gaussianPDFReal 0 1) x) a]
    congr 1; funext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show u + a ∈ Set.Ioi a by dsimp [Set.Ioi]; linarith),
        Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (show u + a ∉ Set.Ioi a by dsimp [Set.Ioi]; linarith),
        Set.indicator_of_notMem hu]
  rw [hshift]
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      gaussianPDFReal 0 1 (u + a)
        ≤ Real.exp (-(a ^ 2 / 2)) * gaussianPDFReal 0 1 u := fun u hu => by
    have hu0 : 0 ≤ u := le_of_lt hu
    unfold gaussianPDFReal; simp only [NNReal.coe_one, sub_zero, mul_one]
    have hexp : Real.exp (-(u + a) ^ 2 / 2)
        = Real.exp (-(a ^ 2 / 2)) * Real.exp (-(u * a)) * Real.exp (-u ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hle1 : Real.exp (-(u * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [hexp]
    have h1 : Real.exp (-(a ^ 2 / 2)) * Real.exp (-(u * a)) * Real.exp (-u ^ 2 / 2)
        ≤ Real.exp (-(a ^ 2 / 2)) * 1 * Real.exp (-u ^ 2 / 2) := by
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    linarith
  have hint_u : IntegrableOn (fun u => gaussianPDFReal 0 1 u) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_ua : IntegrableOn (fun u => gaussianPDFReal 0 1 (u + a)) (Set.Ioi (0 : ℝ)) volume :=
    ((integrable_gaussianPDFReal 0 1).comp_add_right a).integrableOn
  have hint_le : ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + a)
      ≤ Real.exp (-(a ^ 2 / 2)) * ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_mono_on hint_ua (hint_u.const_mul _) measurableSet_Ioi hpt
  have hhalf : ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
    have hsym : ∫ u in Set.Iio (0 : ℝ), gaussianPDFReal 0 1 u
        = ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self (f := fun x =>
          (Set.Iio (0 : ℝ)).indicator (gaussianPDFReal 0 1) x)]
      congr 1; funext u
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (show -u ∈ Set.Iio (0 : ℝ) by dsimp [Set.Iio]; linarith),
          Set.indicator_of_mem hu]
        unfold gaussianPDFReal; simp only [NNReal.coe_one, sub_zero, neg_sq]
      · rw [Set.indicator_of_notMem (show -u ∉ Set.Iio (0 : ℝ) by dsimp [Set.Iio]; linarith),
          Set.indicator_of_notMem hu]
    have htot : ∫ u : ℝ, gaussianPDFReal 0 1 u = 1 :=
      integral_gaussianPDFReal_eq_one (0 : ℝ) (by norm_num : (1 : ℝ≥0) ≠ 0)
    have hsplit : (∫ u in Set.Iio (0 : ℝ), gaussianPDFReal 0 1 u)
        + (∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u) = 1 := by
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2
      have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
        ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact lt_or_lt_iff_ne
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (integrable_gaussianPDFReal 0 1).integrableOn hint_u, hunion]
      have hcompl : ∫ u in ({0} : Set ℝ)ᶜ, gaussianPDFReal 0 1 u
          = ∫ u : ℝ, gaussianPDFReal 0 1 u := by
        rw [MeasureTheory.setIntegral_compl (measurableSet_singleton (0 : ℝ))
          (integrable_gaussianPDFReal 0 1),
          MeasureTheory.setIntegral_measure_zero _ Real.volume_singleton, sub_zero]
      rw [hcompl, htot]
    linarith
  rw [hhalf] at hint_le
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Tight Gaussian upper tail (`fp_gaussianReal_Ioi_tight_le`):**
for every `a > 0`, `gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal (tightGaussTail a)`. -/
theorem fp_gaussianReal_Ioi_tight_le {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal (tightGaussTail a) := by
  unfold tightGaussTail
  by_cases h : (1 / 2) * Real.exp (-(a ^ 2 / 2)) ≤ fpGaussTail a
  · rw [min_eq_left h]; exact gaussianReal_Ioi_le_half_exp ha.le
  · rw [min_eq_right (le_of_not_ge h)]; exact fp_gaussianReal_Ioi_le a

/-- Tight Gaussian exceedance bound for any random variable `X ~ N(0, 1)`. -/
theorem fp_prob_gaussian_tight_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {a : ℝ} (ha : 0 < a) :
    P {ω | a < X ω} ≤ ENNReal.ofReal (tightGaussTail a) := by
  have hpre : {ω | a < X ω} = X ⁻¹' Set.Ioi a := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi, hX.map_eq]
  exact fp_gaussianReal_Ioi_tight_le ha

/-- **Two-threshold sliding-window hysteresis state (`hystGood`):**
enters GOOD when `cnt b < θ_lo`, stays GOOD while `cnt b < θ_hi`. Purely a proof predicate! -/
def hystGood (cnt : ℕ → ℕ) (θ_lo θ_hi : ℕ) : ℕ → Bool
  | 0 => decide (cnt 0 < θ_lo)
  | b + 1 => if hystGood cnt θ_lo θ_hi b then decide (cnt (b + 1) < θ_hi)
             else decide (cnt (b + 1) < θ_lo)

theorem hystGood_lt_hi {cnt : ℕ → ℕ} {θ_lo θ_hi : ℕ} (hle : θ_lo ≤ θ_hi) {b : ℕ}
    (hg : hystGood cnt θ_lo θ_hi b = true) : cnt b < θ_hi := by
  cases b with
  | zero => exact lt_of_lt_of_le (of_decide_eq_true hg) hle
  | succ b =>
      unfold hystGood at hg
      cases hp : hystGood cnt θ_lo θ_hi b <;> rw [hp] at hg <;> simp only [Bool.false_eq_true,
        ↓reduceIte] at hg
      · exact lt_of_lt_of_le (of_decide_eq_true hg) hle
      · exact of_decide_eq_true hg

theorem hystGood_false_ge_lo {cnt : ℕ → ℕ} {θ_lo θ_hi : ℕ} (hle : θ_lo ≤ θ_hi) {b : ℕ}
    (hb : hystGood cnt θ_lo θ_hi b ≠ true) : θ_lo ≤ cnt b := by
  cases b with
  | zero => exact Nat.le_of_not_lt fun h => hb (decide_eq_true h)
  | succ b =>
      unfold hystGood at hb
      cases hp : hystGood cnt θ_lo θ_hi b <;> rw [hp] at hb <;> simp only [Bool.false_eq_true,
        ↓reduceIte] at hb
      · exact Nat.le_of_not_lt fun h => hb (decide_eq_true h)
      · exact le_trans hle (Nat.le_of_not_lt fun h => hb (decide_eq_true h))

/-- **Deterministic sliding-window hysteresis bad-block & exit bounds
(`hystCount_bad_and_exit_le`):**
for ANY predicate `P : ℕ → Prop`, window `win ≥ 1`, and thresholds `1 ≤ θ_lo ≤ θ_hi`:
1. `θ_lo * #{b < N | ¬ (hystGood b = true)} ≤ win * #{j < N | P j}`, and
2. `(θ_hi - θ_lo + 1) * (#{b < N | 0 < b ∧ ¬ (hystGood (b - 1) = true) ∧ hystGood b = true} - 1)
   ≤ #{j < N | P j}`. -/
theorem hystCount_bad_and_exit_le (P : ℕ → Prop) [DecidablePred P]
    {win θ_lo θ_hi : ℕ} (hwin : 1 ≤ win) (_hlo_pos : 1 ≤ θ_lo) (hlo_hi : θ_lo ≤ θ_hi) (N : ℕ) :
    let cnt : ℕ → ℕ := fun b => ((Finset.Icc (b + 1 - win) b).filter P).card
    let good : ℕ → Prop := fun b => hystGood cnt θ_lo θ_hi b = true
    (θ_lo * ((Finset.range N).filter fun b => ¬ good b).card
        ≤ win * ((Finset.range N).filter P).card)
      ∧ ((θ_hi - θ_lo + 1) * (((Finset.range N).filter fun b =>
          0 < b ∧ ¬ good (b - 1) ∧ good b).card - 1)
        ≤ ((Finset.range N).filter P).card) := by
  classical
  intro cnt good
  constructor
  · set Bad := (Finset.range N).filter fun b => ¬ good b
    set Pset := (Finset.range N).filter P
    have hlo_sum : θ_lo * Bad.card ≤ ∑ b ∈ Bad, cnt b := by
      calc θ_lo * Bad.card = ∑ _b ∈ Bad, θ_lo := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ Bad, cnt b := Finset.sum_le_sum fun b hb =>
            hystGood_false_ge_lo hlo_hi (Finset.mem_filter.mp hb).2
    have hhi_sum : ∑ b ∈ Bad, cnt b ≤ win * Pset.card := by
      have hsub : ∀ b ∈ Bad, (Finset.Icc (b + 1 - win) b).filter P
          ⊆ Pset.filter fun j => b + 1 - win ≤ j ∧ j ≤ b := fun b hb j hj => by
        have hbN : b < N := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        obtain ⟨hj_icc, hjP⟩ := Finset.mem_filter.mp hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj_icc
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjP⟩,
          h1, h2⟩
      calc ∑ b ∈ Bad, cnt b
          ≤ ∑ b ∈ Bad, (Pset.filter fun j => b + 1 - win ≤ j ∧ j ≤ b).card :=
            Finset.sum_le_sum fun b hb => Finset.card_le_card (hsub b hb)
        _ = ∑ b ∈ Bad, ∑ j ∈ Pset, (if b + 1 - win ≤ j ∧ j ≤ b then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.card_filter]
        _ = ∑ j ∈ Pset, ∑ b ∈ Bad, (if b + 1 - win ≤ j ∧ j ≤ b then 1 else 0) :=
            Finset.sum_comm
        _ ≤ ∑ j ∈ Pset, win := Finset.sum_le_sum fun j _ => by
            rw [← Finset.card_filter]
            have hsub_b : Bad.filter (fun b => b + 1 - win ≤ j ∧ j ≤ b)
                ⊆ Finset.Ico j (j + win) := fun b hb => by
              obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hb
              exact Finset.mem_Ico.mpr ⟨h2, by omega⟩
            exact (Finset.card_le_card hsub_b).trans (by rw [Nat.card_Ico]; omega)
        _ = win * Pset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact hlo_sum.trans hhi_sum
  · set Ex := (Finset.range N).filter fun b => 0 < b ∧ ¬ good (b - 1) ∧ good b
    by_cases hcard : Ex.card ≤ 1
    · have h0 : Ex.card - 1 = 0 := by omega
      rw [h0, mul_zero]; exact Nat.zero_le _
    · push Not at hcard
      let emb := Ex.orderEmbOfFin rfl
      have he_mem : ∀ k (hk : k < Ex.card), (emb ⟨k, hk⟩ : ℕ) ∈ Ex := fun k hk =>
        Finset.orderEmbOfFin_mem Ex rfl ⟨k, hk⟩
      have hex_a : ∀ k (hk : k < Ex.card - 1),
          ∃ a, (emb ⟨k, by omega⟩ : ℕ) < a ∧ a ≤ (emb ⟨k + 1, by omega⟩ : ℕ) - 1
            ∧ good (a - 1) ∧ ¬ good a := fun k hk => by
        set ek := (emb ⟨k, by omega⟩ : ℕ)
        set ek1 := (emb ⟨k + 1, by omega⟩ : ℕ)
        have hlt_e : ek < ek1 := emb.strictMono (by simp)
        have hgood_ek : good ek := (Finset.mem_filter.mp (he_mem k (by omega))).2.2.2
        have hbad_ek1 : ¬ good (ek1 - 1) := (Finset.mem_filter.mp (he_mem (k + 1) (by omega))).2.2.1
        have hlt_ek1 : ek < ek1 - 1 := by
          by_contra hge
          have heq : ek = ek1 - 1 := by omega
          exact hbad_ek1 (heq ▸ hgood_ek)
        set S := (Finset.Ioc ek (ek1 - 1)).filter fun a => ¬ good a
        have hSne : S.Nonempty := ⟨ek1 - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hlt_ek1, le_rfl⟩, hbad_ek1⟩⟩
        set a := S.min' hSne
        have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
        obtain ⟨ha_gt, ha_le⟩ := Finset.mem_Ioc.mp ha_mem.1
        have hgood_prev : good (a - 1) := by
          by_cases h1 : a - 1 = ek
          · exact h1 ▸ hgood_ek
          · by_contra hbad_p
            have hp_in : a - 1 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hbad_p⟩
            have hle_a := Finset.min'_le S (a - 1) hp_in
            omega
        exact ⟨a, ha_gt, ha_le, hgood_prev, ha_mem.2⟩
      choose a ha_gt ha_le ha_prev ha_bad using hex_a
      let I : ℕ → Finset ℕ := fun k =>
        if hk : k < Ex.card - 1 then
          (Finset.Ioc (emb ⟨k, by omega⟩ : ℕ) (a k hk)).filter P
        else ∅
      have hI_card : ∀ k ∈ Finset.range (Ex.card - 1), θ_hi - θ_lo + 1 ≤ (I k).card := by
        intro k hk
        have hk' : k < Ex.card - 1 := Finset.mem_range.mp hk
        dsimp only [I]; rw [dite_eq_left hk']
        set ek := (emb ⟨k, by omega⟩ : ℕ)
        set ak := a k hk'
        have hek_ex : 0 < ek ∧ ¬ good (ek - 1) ∧ good ek :=
          (Finset.mem_filter.mp (he_mem k (by omega))).2
        have hek_lt : cnt ek < θ_lo := by
          cases hek_eq : ek with
          | zero => omega
          | succ m =>
              have h1 : hystGood cnt θ_lo θ_hi m ≠ true := by
                have := hek_ex.2.1; rw [hek_eq] at this; exact this
              have h2 : hystGood cnt θ_lo θ_hi (m + 1) = true := by
                have := hek_ex.2.2; rw [hek_eq] at this; exact this
              have hf : hystGood cnt θ_lo θ_hi m = false := Bool.eq_false_iff.mpr h1
              unfold hystGood at h2
              rw [hf] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
              exact of_decide_eq_true h2
        have hak_ge : θ_hi ≤ cnt ak := by
          have hak_pos : 0 < ak := by have := ha_gt k hk'; omega
          cases hak_eq : ak with
          | zero => omega
          | succ m =>
              have h1 : hystGood cnt θ_lo θ_hi m = true := by
                have htmp : good (ak - 1) := ha_prev k hk'; rw [hak_eq] at htmp; exact htmp
              have h2 : hystGood cnt θ_lo θ_hi (m + 1) ≠ true := by
                have htmp : ¬ good ak := ha_bad k hk'; rw [hak_eq] at htmp; exact htmp
              unfold hystGood at h2
              rw [h1] at h2; simp only [↓reduceIte] at h2
              exact Nat.le_of_not_lt fun hlt => h2 (decide_eq_true hlt)
        have hcov : (Finset.Icc (ak + 1 - win) ak).filter P
            ⊆ ((Finset.Icc (ek + 1 - win) ek).filter P) ∪ ((Finset.Ioc ek ak).filter P) := by
          intro j hj
          obtain ⟨hj_icc, hjP⟩ := Finset.mem_filter.mp hj
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj_icc
          have hgt := ha_gt k hk'
          by_cases hje : j ≤ ek
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hje⟩, hjP⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hjP⟩)
        have hcle : cnt ak ≤ cnt ek + ((Finset.Ioc ek ak).filter P).card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        omega
      have hI_disj : Set.PairwiseDisjoint (Finset.range (Ex.card - 1) : Set ℕ) I := by
        intro k₁ hk₁ k₂ hk₂ hne
        have hk₁' : k₁ < Ex.card - 1 := Finset.mem_range.mp hk₁
        have hk₂' : k₂ < Ex.card - 1 := Finset.mem_range.mp hk₂
        have hdisj_lt : ∀ {i₁ i₂} (hi₁ : i₁ < Ex.card - 1) (hi₂ : i₂ < Ex.card - 1),
            i₁ < i₂ → Disjoint (I i₁) (I i₂) := fun {i₁ i₂} hi₁ hi₂ hilt => by
          dsimp only [I]; rw [dite_eq_left hi₁, dite_eq_left hi₂]
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj₁).1).2
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj₂).1).1
          have ha1 := ha_le i₁ hi₁
          have he_le : (emb ⟨i₁ + 1, by omega⟩ : ℕ) ≤ (emb ⟨i₂, by omega⟩ : ℕ) :=
            emb.monotone (by simp; omega)
          have hpos : 0 < (emb ⟨i₁ + 1, by omega⟩ : ℕ) :=
            (Finset.mem_filter.mp (he_mem (i₁ + 1) (by omega))).2.1
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hdisj_lt hk₁' hk₂' hlt
        · exact (hdisj_lt hk₂' hk₁' hgt).symm
      have hI_sub : (Finset.range (Ex.card - 1)).biUnion I ⊆ (Finset.range N).filter P := by
        intro j hj
        obtain ⟨k, hk, hjI⟩ := Finset.mem_biUnion.mp hj
        have hk' : k < Ex.card - 1 := Finset.mem_range.mp hk
        dsimp only [I] at hjI; rw [dite_eq_left hk'] at hjI
        obtain ⟨hj_ioc, hjP⟩ := Finset.mem_filter.mp hjI
        have hltN : (emb ⟨k + 1, by omega⟩ : ℕ) < N :=
          Finset.mem_range.mp (Finset.mem_filter.mp (he_mem (k + 1) (by omega))).1
        have ha1 := ha_le k hk'
        have h2 := (Finset.mem_Ioc.mp hj_ioc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjP⟩
      calc (θ_hi - θ_lo + 1) * (Ex.card - 1)
          = ∑ _k ∈ Finset.range (Ex.card - 1), (θ_hi - θ_lo + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ Finset.range (Ex.card - 1), (I k).card := Finset.sum_le_sum hI_card
        _ = ((Finset.range (Ex.card - 1)).biUnion I).card := (Finset.card_biUnion hI_disj).symm
        _ ≤ ((Finset.range N).filter P).card := Finset.card_le_card hI_sub

/-- Free symbolic analysis parameters for tight majority-median device-window bounds.
None of these enter `UnifiedAlgorithm`; they parameterize the proof decomposition symbolically. -/
structure DevTightParams where
  /-- Gaussian quantile for callback-jitter scale `(1/2)*xiOs + (2/5)*devRegimeParam 0`. -/
  z_cb : ℝ
  /-- Gaussian quantile for quantization step `devQuantStepG`. -/
  z_q : ℝ
  /-- Gaussian quantile for GP report std `devRegimeParam 2`. -/
  z_r : ℝ
  /-- Gaussian quantile for outlier logit `(2/5)*xiOs + (3/10)*devRegimeParam 4`. -/
  z_o : ℝ
  /-- Gaussian quantile for `devReportGP` standard normal evaluation. -/
  z_g : ℝ
  /-- Gaussian quantile for pause-bias scale `(3/5)*xiOs + (2/5)*devRegimeParam 6`. -/
  z_p : ℝ
  /-- Callback delay threshold `δ_cb` (`exp κ * δ_cb + win * (exp(2κ)-1) * D ≤ gateTol`). -/
  δ_cb : ℝ
  /-- Deep callback-jitter spill-in lookback blocks. -/
  s_skip : ℕ
  /-- Chunk length for `BadCb` and `BadOut` Chernoff checks. -/
  L_blk : ℕ
  /-- Past-lookback horizon `W_bias` for `devBiasEp` backlog occupancy bound. -/
  W_bias : ℝ
  /-- Discretization grid width `δ_grid` for freezing `clockDev` on `devBiasEp`. -/
  δ_grid : ℝ
  /-- Chernoff tilt for `BadCb` cover-sum MGF. -/
  t_cb : ℝ
  /-- Chernoff tilt for i.i.d. Bernoulli `BadOut`. -/
  t_out : ℝ
  /-- Chunk count threshold for `BadCb` (strict `< θ_cb` in `[a_q, a_q + W_ch)`). -/
  θ_cb : ℕ
  /-- Chunk count threshold for `BadOut` (strict `< θ_out` in `[a_q, a_q + W_ch)`). -/
  θ_out : ℕ
  /-- Lower/upper sliding-window hysteresis thresholds for `BadHost`. -/
  θ_h_lo : ℕ
  θ_h_hi : ℕ
  /-- Lower/upper sliding-window hysteresis thresholds for `BadGp`. -/
  θ_gp_lo : ℕ
  θ_gp_hi : ℕ
  /-- Lower/upper sliding-window hysteresis thresholds for `BadBias`. -/
  θ_bias_lo : ℕ
  θ_bias_hi : ℕ

/-- Clean-report hardware error ceiling `|devTotalReportErr| ≤ devTightErrCore ap`. -/
def devTightErrCore (ap : DevTightParams) : ℝ :=
  (1 / 10000) * Real.exp (1 + (2 / 5) * ap.z_r) * ap.z_g
    + (1 / 4000) * Real.exp ((1 / 2) * ap.z_q)
    + (1 / 200) * Real.exp (ap.z_p * Real.sqrt (13 / 25)) * ap.δ_cb

/-- Regime-capped outlier probability `(1/2) * sigmoid (-9/2 + (1/2) * z_o)`. -/
def devOutProbCap (z_o : ℝ) : ℝ :=
  (1 / 2) * sigmoid (-9 / 2 + (1 / 2) * z_o)

theorem devOutProbCap_pos (z_o : ℝ) : 0 < devOutProbCap z_o := by
  unfold devOutProbCap; exact mul_pos (by norm_num) (sigmoid_pos _)

theorem devOutProbCap_le_one (z_o : ℝ) : devOutProbCap z_o ≤ 1 := by
  unfold devOutProbCap
  have h1 := sigmoid_lt_one (-9 / 2 + (1 / 2) * z_o)
  linarith

/-- Exact full-prior load-times-mean variance constant for `devBiasEp` (`≈ 3.16e-5 s`). -/
def fpDevBiasCvar : ℝ :=
  (1 / 4) * 2 * Real.exp (-11 + (3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 2 / 2)

theorem fpDevBiasCvar_nonneg : 0 ≤ fpDevBiasCvar := by unfold fpDevBiasCvar; positivity

/-- Symbolic validity conditions relating `ap : DevTightParams` to window `win` and block duration
`D`. -/
structure DevTightValid (ap : DevTightParams) (win : ℕ) (D : ℝ) : Prop where
  win_pos : 1 ≤ win
  D_pos : 0 < D
  δ_cb_pos : 0 < ap.δ_cb
  L_blk_pos : 1 ≤ ap.L_blk
  W_bias_pos : 0 < ap.W_bias
  δ_grid_pos : 0 < ap.δ_grid
  z_cb_pos : 0 < ap.z_cb
  z_q_pos : 0 < ap.z_q
  z_r_pos : 0 < ap.z_r
  z_o_pos : 0 < ap.z_o
  z_g_pos : 0 < ap.z_g
  z_p_pos : 0 < ap.z_p
  t_cb_pos : 0 < ap.t_cb
  t_cb_lt : ap.t_cb * devScaleCap ap.z_cb < D * Real.exp (-maxClockLogRate)
  t_out_pos : 0 < ap.t_out
  θ_cb_pos : 1 ≤ ap.θ_cb
  θ_out_pos : 1 ≤ ap.θ_out
  θ_h_lo_pos : 1 ≤ ap.θ_h_lo
  θ_h_le : ap.θ_h_lo ≤ ap.θ_h_hi
  θ_gp_lo_pos : 1 ≤ ap.θ_gp_lo
  θ_gp_le : ap.θ_gp_lo ≤ ap.θ_gp_hi
  θ_bias_lo_pos : 1 ≤ ap.θ_bias_lo
  θ_bias_le : ap.θ_bias_lo ≤ ap.θ_bias_hi
  majority : (ap.θ_cb - 1) + (ap.θ_out - 1) + (ap.θ_h_hi - 1)
    + (ap.θ_gp_hi - 1) + (ap.θ_bias_hi - 1) + win / 2 < win

/-- Pointwise `BadCb` predicate: pre-pause callback delay exceeds `δ_cb`. -/
def DevTightBadCb (tBase qPre : UnifiedSpace H R → ℕ → Time) (δ_cb : ℝ)
    (p : UnifiedSpace H R) (j : ℕ) : Prop :=
  tBase p j + δ_cb < qPre p j

/-- Pointwise `BadHost` predicate: host pause backlog at `tBase j + δ_cb` is strictly positive. -/
def DevTightBadHost (dep : Deployment H R) (x : Option (Fin R))
    (tBase : UnifiedSpace H R → ℕ → Time) (δ_cb : ℝ) (p : UnifiedSpace H R) (j : ℕ) : Prop :=
  0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x))
    (tBase p j + δ_cb)

/-- Pointwise `BadOut` predicate: outlier uniform falls below `devOutProbCap z_o`. -/
def DevTightBadOut (x : Option (Fin R)) (z_o : ℝ) (p : UnifiedSpace H R) (j : ℕ) : Prop :=
  p.2 (.devOutU x j) < devOutProbCap z_o

/-- Pointwise `BadGp` predicate: `|devReportGP x (t0 j / repTime)| > z_g`. -/
def DevTightBadGp (x : Option (Fin R)) (t0 : UnifiedSpace H R → ℕ → Time) (z_g : ℝ)
    (p : UnifiedSpace H R) (j : ℕ) : Prop :=
  z_g < |(extractDyn p.2) (.devReportGP x)
    (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))|

/-- Pointwise `BadBias` predicate: `devBiasEp x` is active at `t0 j`. -/
def DevTightBadBias (dep : Deployment H R) (x : Option (Fin R))
    (t0 : UnifiedSpace H R → ℕ → Time) (p : UnifiedSpace H R) (j : ℕ) : Prop :=
  0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (t0 p j)

/-- Host-regime goodness across `[tRegLo p b, tRegHi p b]` for all 4 regime-switched device scales.
-/
def DevTightRegGood (dep : Deployment H R) (x : Option (Fin R))
    (tRegLo tRegHi : UnifiedSpace H R → ℕ → Time) (ap : DevTightParams)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let h := PathSample.devHost dep x
  ∀ m ∈ Finset.Icc
      (PathSample.hostRegime (extractHyper p.1) h (tRegLo p b))
      (PathSample.hostRegime (extractHyper p.1) h (tRegHi p b)),
    (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
        ≤ ap.z_cb * Real.sqrt (41 / 100)
      ∧ p.1 (.devRegimeParam x 2 m) ≤ ap.z_r
      ∧ (2 / 5) * p.1 (.xiHostOs h) + (3 / 10) * p.1 (.devRegimeParam x 4 m)
          ≤ (1 / 2) * ap.z_o
      ∧ (3 / 5) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 6 m)
          ≤ ap.z_p * Real.sqrt (13 / 25)

/-- Chunk-aligned `BadCb` count check on chunk `q` (`[q * L_blk + 1 - win, (q + 1) * L_blk)`). -/
def DevTightCbChunkGood (tBase qPre : UnifiedSpace H R → ℕ → Time) (win : ℕ)
    (ap : DevTightParams) (p : UnifiedSpace H R) (q : ℕ) : Prop :=
  open Classical in
  ((Finset.Ico (q * ap.L_blk + 1 - win) ((q + 1) * ap.L_blk)).filter
    (DevTightBadCb tBase qPre ap.δ_cb p)).card < ap.θ_cb

/-- Chunk-aligned `BadOut` count check on chunk `q`. -/
def DevTightOutChunkGood (x : Option (Fin R)) (win : ℕ) (ap : DevTightParams)
    (p : UnifiedSpace H R) (q : ℕ) : Prop :=
  open Classical in
  ((Finset.Ico (q * ap.L_blk + 1 - win) ((q + 1) * ap.L_blk)).filter
    (DevTightBadOut x ap.z_o p)).card < ap.θ_out

/-- Sliding-window hysteresis state for `BadHost`. -/
def DevTightHostHyst (dep : Deployment H R) (x : Option (Fin R))
    (tBase : UnifiedSpace H R → ℕ → Time) (win : ℕ) (ap : DevTightParams)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  open Classical in
  hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
    (DevTightBadHost dep x tBase ap.δ_cb p)).card) ap.θ_h_lo ap.θ_h_hi b = true

/-- Sliding-window hysteresis state for `BadGp`. -/
def DevTightGpHyst (x : Option (Fin R)) (t0 : UnifiedSpace H R → ℕ → Time) (win : ℕ)
    (ap : DevTightParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  open Classical in
  hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
    (DevTightBadGp x t0 ap.z_g p)).card) ap.θ_gp_lo ap.θ_gp_hi b = true

/-- Sliding-window hysteresis state for `BadBias`. -/
def DevTightBiasHyst (dep : Deployment H R) (x : Option (Fin R))
    (t0 : UnifiedSpace H R → ℕ → Time) (win : ℕ) (ap : DevTightParams)
    (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  open Classical in
  hystGood (fun i => ((Finset.Icc (i + 1 - win) i).filter
    (DevTightBadBias dep x t0 p)).card) ap.θ_bias_lo ap.θ_bias_hi b = true

/-- Complete tight device-window goodness predicate `DevTightGood`. -/
def DevTightGood (dep : Deployment H R) (x : Option (Fin R))
    (tBase t0 tRegLo tRegHi qPre : UnifiedSpace H R → ℕ → Time) (win : ℕ)
    (ap : DevTightParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  2 * win + ap.L_blk + ap.s_skip ≤ b + 1
    ∧ p.1 (.devQuantStepG x) ≤ ap.z_q
    ∧ DevTightRegGood dep x tRegLo tRegHi ap p b
    ∧ DevTightCbChunkGood tBase qPre win ap p (b / ap.L_blk)
    ∧ DevTightOutChunkGood x win ap p (b / ap.L_blk)
    ∧ DevTightHostHyst dep x tBase win ap p b
    ∧ DevTightGpHyst x t0 win ap p b
    ∧ DevTightBiasHyst dep x t0 win ap p b

/-- Bernoulli Chernoff upper bound for `BadOut` over `W_ch` i.i.d. uniform blocks. -/
def devOutChunkFailProb (z_o : ℝ) (W_ch : ℕ) (t_out : ℝ) (θ_out : ℕ) : ℝ :=
  Real.exp ((W_ch : ℝ) * Real.log (1 + devOutProbCap z_o * (Real.exp t_out - 1))
    - t_out * (θ_out : ℝ))

theorem devOutChunkFailProb_nonneg (z_o : ℝ) (W_ch : ℕ) (t_out : ℝ) (θ_out : ℕ) :
    0 ≤ devOutChunkFailProb z_o W_ch t_out θ_out :=
  (Real.exp_pos _).le

/-- Single-block `devBiasEp` positive-backlog probability cap. -/
def devBiasBlockFailProb (W_bias δ_grid : ℝ) : ℝ :=
  fpDevBiasRate * (W_bias + δ_grid) + fpDevBiasLoad + (86 / 9) * fpDevBiasCvar / W_bias

theorem devBiasBlockFailProb_nonneg {W_bias δ_grid : ℝ} (hW : 0 < W_bias) (hδ : 0 < δ_grid) :
    0 ≤ devBiasBlockFailProb W_bias δ_grid := by
  unfold devBiasBlockFailProb
  have h1 := fpDevBiasRate_nonneg; have h2 := fpDevBiasLoad_nonneg
  have h3 := fpDevBiasCvar_nonneg
  positivity

/-- Explicit symbolic per-block bad-window rate for `DevTightGood` (with regime span `L_reg`
and single-block step `L_step_reg`). -/
def devTightBadRate (ap : DevTightParams) (win : ℕ) (D L_reg : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let W_ch := win + ap.L_blk - 1
  let regSum := tightGaussTail ap.z_cb + tightGaussTail ap.z_r
    + tightGaussTail ap.z_o + tightGaussTail ap.z_p
  let p_cb := devCbSubWinFailProb (devScaleCap ap.z_cb) D ap.δ_cb ap.s_skip W_ch ap.t_cb
    (ap.θ_cb : ℝ)
  let p_out := devOutChunkFailProb ap.z_o W_ch ap.t_out ap.θ_out
  let hostRate := fpHostPausedRate * (Real.exp maxClockLogRate * D)
    + fpHostPausedLoad * (Real.exp maxClockLogRate * D) / D_eff
  let gpRate := 2 * tightGaussTail ap.z_g
  let biasRate := devBiasBlockFailProb ap.W_bias ap.δ_grid
  tightGaussTail ap.z_q + regSum * (1 + fpHostSwRateMean * L_reg)
    + p_cb + p_out
    + ((win : ℝ) / (ap.θ_h_lo : ℝ)) * hostRate
    + ((win : ℝ) / (ap.θ_gp_lo : ℝ)) * gpRate
    + ((win : ℝ) / (ap.θ_bias_lo : ℝ)) * biasRate

/-- Explicit symbolic `O(1)` additive constant in `E[#{b < N_b | ¬ DevTightGood b}]`. -/
def devTightBadConst (ap : DevTightParams) (win : ℕ) (D : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  ((2 * win + ap.L_blk + ap.s_skip : ℕ) : ℝ)
    + ((win : ℝ) / (ap.θ_h_lo : ℝ)) * (1 + fpHostPausedLoad * ap.δ_cb / D_eff)

/-- Explicit symbolic per-block exit rate for `DevTightGood`. -/
def devTightExitRate (ap : DevTightParams) (win : ℕ) (D L_step : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let W_ch := win + ap.L_blk - 1
  let regSum := tightGaussTail ap.z_cb + tightGaussTail ap.z_r
    + tightGaussTail ap.z_o + tightGaussTail ap.z_p
  let p_cb := devCbSubWinFailProb (devScaleCap ap.z_cb) D ap.δ_cb ap.s_skip W_ch ap.t_cb
    (ap.θ_cb : ℝ)
  let p_out := devOutChunkFailProb ap.z_o W_ch ap.t_out ap.θ_out
  let hostRate := fpHostPausedRate * (Real.exp maxClockLogRate * D)
    + fpHostPausedLoad * (Real.exp maxClockLogRate * D) / D_eff
  let gpRate := 2 * tightGaussTail ap.z_g
  let biasRate := devBiasBlockFailProb ap.W_bias ap.δ_grid
  regSum * (fpHostSwRateMean * L_step)
    + (p_cb + p_out) / (ap.L_blk : ℝ)
    + hostRate / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ)
    + gpRate / ((ap.θ_gp_hi - ap.θ_gp_lo + 1 : ℕ) : ℝ)
    + biasRate / ((ap.θ_bias_hi - ap.θ_bias_lo + 1 : ℕ) : ℝ)

/-- Explicit symbolic `O(1)` additive constant in `E[#{b < N_b | exit b}]`. -/
def devTightExitConst (ap : DevTightParams) (win : ℕ) (D L_reg : ℝ) : ℝ :=
  let D_eff := D * Real.exp (-maxClockLogRate)
  let W_ch := win + ap.L_blk - 1
  let regSum := tightGaussTail ap.z_cb + tightGaussTail ap.z_r
    + tightGaussTail ap.z_o + tightGaussTail ap.z_p
  let p_cb := devCbSubWinFailProb (devScaleCap ap.z_cb) D ap.δ_cb ap.s_skip W_ch ap.t_cb
    (ap.θ_cb : ℝ)
  let p_out := devOutChunkFailProb ap.z_o W_ch ap.t_out ap.θ_out
  4 + regSum * (1 + fpHostSwRateMean * L_reg)
    + p_cb + p_out
    + (1 + fpHostPausedLoad * ap.δ_cb / D_eff) / ((ap.θ_h_hi - ap.θ_h_lo + 1 : ℕ) : ℝ)

/-- **Deterministic implication (`devTightGood_imp_majority`):**
`DevTightGood` implies strictly more than `win / 2` blocks in `[b + 1 - win, b]` satisfy BOTH
`tcb j - tBase j ≤ δ_cb` AND `|devTotalReportErr ... j (t0 j) (qPre j)| ≤ devTightErrCore ap`. -/
theorem devTightGood_imp_majority (dep : Deployment H R) (x : Option (Fin R))
    {tBase t0 tRegLo tRegHi qPre : UnifiedSpace H R → ℕ → Time} {win : ℕ} {D : ℝ}
    {ap : DevTightParams} (hv : DevTightValid ap win D) (p : UnifiedSpace H R) {b : ℕ}
    (htBase_le_q : ∀ j, tBase p j ≤ qPre p j)
    (ht0_reg : ∀ j ∈ Finset.Icc (b + 1 - win) b, tRegLo p b ≤ t0 p j ∧ t0 p j ≤ tRegHi p b)
    (hgood : DevTightGood dep x tBase t0 tRegLo tRegHi qPre win ap p b) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    let h := PathSample.devHost dep x
    let tcb := fun j => handledAt (PathSample.hostPaused θ ω h) (qPre p j)
    win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      tcb j - tBase p j ≤ ap.δ_cb
        ∧ |PathSample.devTotalReportErr θ ω dep x j (t0 p j) (qPre p j)|
            ≤ devTightErrCore ap).card := by
  classical
  intro θ ω h tcb
  obtain ⟨hwarm, hq_le, hreg_ok, hcb_ok, hout_ok, hh_ok, hgp_ok, hbias_ok⟩ := hgood
  set W := Finset.Icc (b + 1 - win) b
  set B1 := W.filter (DevTightBadCb tBase qPre ap.δ_cb p)
  set B2 := W.filter (DevTightBadOut x ap.z_o p)
  set B3 := W.filter (DevTightBadHost dep x tBase ap.δ_cb p)
  set B4 := W.filter (DevTightBadGp x t0 ap.z_g p)
  set B5 := W.filter (DevTightBadBias dep x t0 p)
  set Good := W.filter fun j =>
    tcb j - tBase p j ≤ ap.δ_cb
      ∧ |PathSample.devTotalReportErr θ ω dep x j (t0 p j) (qPre p j)| ≤ devTightErrCore ap
  have hq_sub : W ⊆ Finset.Ico ((b / ap.L_blk) * ap.L_blk + 1 - win)
      (((b / ap.L_blk) + 1) * ap.L_blk) := fun j hj => by
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj
    have hq_le_b : (b / ap.L_blk) * ap.L_blk ≤ b := Nat.div_mul_le_self b ap.L_blk
    have hb_lt_q : b < (b / ap.L_blk + 1) * ap.L_blk := by
      have h1 := Nat.div_add_mod b ap.L_blk
      have h2 := Nat.mod_lt b hv.L_blk_pos
      nlinarith
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hB1 : B1.card < ap.θ_cb :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hq_sub)) hcb_ok
  have hB2 : B2.card < ap.θ_out :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hq_sub)) hout_ok
  have hB3 : B3.card < ap.θ_h_hi := hystGood_lt_hi hv.θ_h_le hh_ok
  have hB4 : B4.card < ap.θ_gp_hi := hystGood_lt_hi hv.θ_gp_le hgp_ok
  have hB5 : B5.card < ap.θ_bias_hi := hystGood_lt_hi hv.θ_bias_le hbias_ok
  have hclean : ∀ j ∈ W, j ∉ B1 → j ∉ B2 → j ∉ B3 → j ∉ B4 → j ∉ B5 → j ∈ Good := by
    intro j hjW hj1 hj2 hj3 hj4 hj5
    have hncb : qPre p j ≤ tBase p j + ap.δ_cb :=
      not_lt.mp fun hlt => hj1 (Finset.mem_filter.mpr ⟨hjW, hlt⟩)
    have hnout : devOutProbCap ap.z_o ≤ p.2 (.devOutU x j) :=
      not_lt.mp fun hlt => hj2 (Finset.mem_filter.mpr ⟨hjW, hlt⟩)
    have hnhost : ¬ 0 < backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb) :=
      fun hlt => hj3 (Finset.mem_filter.mpr ⟨hjW, hlt⟩)
    have hngp : |(extractDyn p.2) (.devReportGP x)
        (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))| ≤ ap.z_g :=
      not_lt.mp fun hlt => hj4 (Finset.mem_filter.mpr ⟨hjW, hlt⟩)
    have hnbias : ¬ 0 < backlog (PathSample.devBiasEp θ ω dep x) (t0 p j) :=
      fun hlt => hj5 (Finset.mem_filter.mpr ⟨hjW, hlt⟩)
    have hbl_eq0 : backlog (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb) = 0 :=
      le_antisymm (not_lt.mp hnhost) (backlog_nonneg _ _)
    have htcb_le : tcb j ≤ tBase p j + ap.δ_cb := by
      have hm : handledAt (PathSample.hostPaused θ ω h) (qPre p j)
          ≤ handledAt (PathSample.hostPaused θ ω h) (tBase p j + ap.δ_cb) :=
        handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hncb
      dsimp only [tcb]; unfold handledAt at hm ⊢; linarith
    have hbl_q : backlog (PathSample.hostPaused θ ω h) (qPre p j) ≤ ap.δ_cb := by
      have h1 : qPre p j + backlog (PathSample.hostPaused θ ω h) (qPre p j) = tcb j := rfl
      linarith [htBase_le_q j]
    -- Check `hostRegime θ h (t0 p j)` lies in `[hostRegime (tRegLo b), hostRegime (tRegHi b)]`.
    have hm_in : PathSample.hostRegime θ h (t0 p j) ∈ Finset.Icc
        (PathSample.hostRegime θ h (tRegLo p b)) (PathSample.hostRegime θ h (tRegHi p b)) := by
      obtain ⟨hlo, hhi⟩ := ht0_reg j hjW
      have hmono : ∀ {t₁ t₂ : Time}, t₁ ≤ t₂ →
          PathSample.hostRegime θ h t₁ ≤ PathSample.hostRegime θ h t₂ := fun {t₁ t₂} hle => by
        unfold PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _
          (mul_le_mul_of_nonneg_left hle (PathSample.logNorm_pos _ _ _).le))
      exact Finset.mem_Icc.mpr ⟨hmono hlo, hmono hhi⟩
    obtain ⟨_, hr_le, ho_le, hp_le⟩ := hreg_ok _ hm_in
    refine Finset.mem_filter.mpr ⟨hjW, by linarith, ?_⟩
    unfold PathSample.devTotalReportErr; dsimp only
    set m := PathSample.hostRegime θ h (t0 p j)
    have hgp_bd : |PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
          * Real.tanh (PathSample.devGP θ x 1 (t0 p j)))
        * ω (.devReportGP x) (t0 p j / PathSample.logNorm (Real.log 2) (3 / 5)
            (θ (.devReportTimeG x)))|
        ≤ (1 / 10000) * Real.exp (1 + (2 / 5) * ap.z_r) * ap.z_g := by
      rw [abs_mul, abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _),
        abs_of_pos (Real.exp_pos _)]
      have hst := sigmoid_mul_tanh_le_one (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
        (PathSample.devGP θ x 1 (t0 p j))
      have hcoef : PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
              * Real.tanh (PathSample.devGP θ x 1 (t0 p j)))
          ≤ (1 / 10000) * Real.exp (1 + (2 / 5) * ap.z_r) := by
        unfold PathSample.logNorm
        rw [Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        change (2 / 5) * p.1 (.devRegimeParam x 2 m) + _ ≤ _
        linarith
      exact mul_le_mul hcoef hngp (abs_nonneg _) (by positivity)
    have hq_bd : |PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
        * (Int.fract (t0 p j / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            (θ (.devQuantStepG x)) + ω (.devQuantU x 0)) - 1 / 2)|
        ≤ (1 / 4000) * Real.exp ((1 / 2) * ap.z_q) := by
      rw [abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _)]
      have hfr : |Int.fract (t0 p j / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            (θ (.devQuantStepG x)) + ω (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [Int.fract_nonneg (t0 p j / PathSample.logNorm (Real.log (1 / 2000))
            (1 / 2) (θ (.devQuantStepG x)) + ω (.devQuantU x 0))],
          by linarith [Int.fract_lt_one (t0 p j / PathSample.logNorm (Real.log (1 / 2000))
            (1 / 2) (θ (.devQuantStepG x)) + ω (.devQuantU x 0))]⟩
      have hqs : PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
          ≤ (1 / 2000) * Real.exp ((1 / 2) * ap.z_q) := by
        unfold PathSample.logNorm
        rw [Real.exp_add, Real.exp_log (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          change (1 / 2) * p.1 (.devQuantStepG x) ≤ _; linarith)) (by norm_num)
      calc _ ≤ ((1 / 2000) * Real.exp ((1 / 2) * ap.z_q)) * (1 / 2) :=
            mul_le_mul hqs hfr (abs_nonneg _) (by positivity)
        _ = (1 / 4000) * Real.exp ((1 / 2) * ap.z_q) := by ring
    have hout_eq0 : (if ω (.devOutU x j) < (1 / 2) * sigmoid ((-5
          + (2 / 5) * PathSample.xiOs θ h + (3 / 10) * θ (.devRegimeParam x 4 m))
          + (1 / 2) * Real.tanh (PathSample.devGP θ x 2 (t0 p j)))
        then PathSample.logNorm (Real.log 1) (3 / 5) (θ (.devRegimeParam x 5 m))
          * ω (.devOutJumpG x j)
        else 0) = 0 := by
      refine ite_eq_right fun hlt => False.elim ?_
      have ht1 : Real.tanh (PathSample.devGP θ x 2 (t0 p j)) ≤ 1 :=
        (abs_le.mp (abs_tanh_le_one _)).2
      have hsig_mono : ∀ {a b : ℝ}, a ≤ b → sigmoid a ≤ sigmoid b := fun {a b} hab => by
        unfold sigmoid
        have hpos : (0 : ℝ) < 1 + Real.exp (-b) := by positivity
        have hle : 1 + Real.exp (-b) ≤ 1 + Real.exp (-a) := by
          linarith [Real.exp_le_exp.mpr (neg_le_neg hab)]
        simpa only [one_div] using one_div_le_one_div_of_le hpos hle
      have hprob_le : (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs θ h
            + (3 / 10) * θ (.devRegimeParam x 4 m))
            + (1 / 2) * Real.tanh (PathSample.devGP θ x 2 (t0 p j)))
          ≤ devOutProbCap ap.z_o := by
        unfold devOutProbCap
        refine mul_le_mul_of_nonneg_left (hsig_mono ?_) (by norm_num)
        change (-5 + (2 / 5) * p.1 (.xiHostOs h) + (3 / 10) * p.1 (.devRegimeParam x 4 m)) + _ ≤ _
        linarith
      change p.2 (.devOutU x j) < _ at hlt
      linarith
    have hpb_bd : |(PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
          (θ (.devRegimeParam x 6 m)) * Real.tanh (θ (.devRegimeParam x 7 m)))
        * backlog (PathSample.hostPaused θ ω h) (qPre p j)|
        ≤ (1 / 200) * Real.exp (ap.z_p * Real.sqrt (13 / 25)) * ap.δ_cb := by
      rw [abs_mul, abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _),
        abs_of_nonneg (backlog_nonneg _ _)]
      have hth := abs_tanh_le_one (θ (.devRegimeParam x 7 m))
      have hln : PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
            (θ (.devRegimeParam x 6 m))
          ≤ (1 / 200) * Real.exp (ap.z_p * Real.sqrt (13 / 25)) := by
        unfold PathSample.logNorm
        rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        change (3 / 5) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 6 m) ≤ _
        exact hp_le
      have hcoef : PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
            (θ (.devRegimeParam x 6 m)) * |Real.tanh (θ (.devRegimeParam x 7 m))|
          ≤ (1 / 200) * Real.exp (ap.z_p * Real.sqrt (13 / 25)) :=
        (mul_le_of_le_one_right (PathSample.logNorm_pos _ _ _).le hth).trans hln
      exact mul_le_mul hcoef hbl_q (backlog_nonneg _ _) (by positivity)
    have hbias_eq0 : PathSample.devBiasStep θ ω dep x (t0 p j) = 0 := by
      unfold PathSample.devBiasStep; dsimp only; exact ite_eq_right hnbias
    rw [hout_eq0, hbias_eq0, add_zero, add_zero]
    have htri : ∀ a₁ a₂ a₃ : ℝ, |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| := fun a₁ a₂ a₃ => by
      have h1 := abs_add_le (a₁ + a₂) a₃
      have h2 := abs_add_le a₁ a₂
      linarith
    exact (htri _ _ _).trans (by unfold devTightErrCore; linarith)
  have hcov : W ⊆ Good ∪ (B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5)))) := fun j hj => by
    by_cases h1 : j ∈ B1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    by_cases h2 : j ∈ B2
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h2))
    by_cases h3 : j ∈ B3
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ h3)))
    by_cases h4 : j ∈ B4
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ h4))))
    by_cases h5 : j ∈ B5
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ h5))))
    exact Finset.mem_union_left _ (hclean j hj h1 h2 h3 h4 h5)
  have hW_card : W.card = win := by
    dsimp only [W]; rw [Nat.card_Icc]; omega
  have hle_sum : W.card ≤ Good.card + B1.card + B2.card + B3.card + B4.card + B5.card := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le B1 (B2 ∪ (B3 ∪ (B4 ∪ B5)))
    have h3 := Finset.card_union_le B2 (B3 ∪ (B4 ∪ B5))
    have h4 := Finset.card_union_le B3 (B4 ∪ B5)
    have h5 := Finset.card_union_le B4 B5
    omega
  have hmaj := hv.majority
  omega

end TightDevParamsAndDefs

end Unisono.Solutions.Adaptive.Unified
