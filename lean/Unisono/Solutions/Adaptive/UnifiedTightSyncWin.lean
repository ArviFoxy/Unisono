/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncInv
public import Unisono.Solutions.Adaptive.UnifiedTightEpoch
public import Unisono.Solutions.Adaptive.UnifiedTightProbCore

/-!
# Closed Half-Window Sync Coverage Invariant (`UnifiedTightSyncWin`)

Bridges the deterministic sync-gate invariant (`UnifiedTightSyncInv`) with ping-pong liveness
(`UnifiedTightSyncLive`) and the probabilistic network/jitter full-prior bounds
(`UnifiedTightSyncL2`) for `unifiedTightSolution` on `UnifiedWorld` (100% symbolic parametric
in all deployment parameters, all 6 objective weights `c : Weights`, and all `knobs : TightKnobs ℝ`;
zero hardcoded magic constants):

- `syncBaseRttGate`: tight single-pong `baseRtt` ceiling implied by `minRtt ≤ 2 * tp.syncBudget`.
- `goodHalfWin_off_err_le_sumFB`: separates `hw.minF` and `hw.minB` inside `GoodHalfWin` so
  forward and backward delays minimize independently across a closed half-window.
- `TightSyncWinInv` & `tightSyncWinInv_run`: inductive run invariant proving that every ready
  `AlgEdgeEst` / `AlgSyncInfo` satisfies BOTH `baseRtt ≤ syncBaseRttGate` AND the exact
  step-independent 2-branch dichotomy (`EdgeWinCov` / `SyncInfoWinCov`):
  - **Branch 1 (closed half-window):** `∃ s_open` with `rs s_open ∈ [refTime - 2*syncWin,
    refTime - (1/2)*syncWin]` such that `minF`, `minB`, `minRtt` dominate EVERY valid pong
    arriving in `(rs s_open, rs s_open + (1/2)*syncWin)` across the entire run.
  - **Branch 2 (pong-free gap):** `∃ a_gap b_gap` with `[a_gap, b_gap) ⊆ [refTime - 2*syncWin,
    refTime]` and `b_gap - a_gap ≥ (1/4)*syncWin` containing ZERO valid pongs across the run.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (step_eq_cases states_succ_cases codedSendOf playAt_mem)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld

variable {H : Type} {R : ℕ}

/-! ## Section 1: Single-Pong `baseRtt` Ceiling & Closed Half-Window Coverage Invariant -/

section SinglePongBaseRttAndWindowCov

variable [DecidableEq H]

/-- Tight single-pong `baseRtt` ceiling implied by `minRtt ≤ 2 * tp.syncBudget`
(`≈ 31.5 ms` at HiFi weights — 100% parametric in `dep`, `lookahead`, `c`, `knobs`). -/
def syncBaseRttGate (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : ℝ :=
  let tp := tightParamsOfDeployment dep lookahead c knobs
  Real.exp maxClockLogRate
    * (2 * tp.syncBudget + (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag)

omit [DecidableEq H] in
theorem syncBaseRttGate_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 < syncBaseRttGate dep lookahead c knobs := by
  unfold syncBaseRttGate
  have hg : 0 < (tightParamsOfDeployment dep lookahead c knobs).syncErrGate := by
    unfold tightParamsOfDeployment deriveParams; dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      have hposW : (0 : ℝ) < (c.sync : ℝ) + (c.tracking : ℝ) := of_decide_eq_true h.1
      have hcm : (0 : ℝ) < (c.missed : ℝ) := of_decide_eq_true h.2
      have hsq : 0 < Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ))) :=
        Real.sqrt_pos.mpr (div_pos (mul_pos hcm dep.rate_pos) hposW)
      exact lt_min hk.maxLat_pos (by
        change (0 : ℝ) < ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
          * Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ)))
        linarith)
    · exact hk.maxLat_pos
  have h1 : 0 < (tightParamsOfDeployment dep lookahead c knobs).syncBudget :=
    lt_min hk.maxLat_pos (mul_pos (by
      change (0 : ℝ) < ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)
      norm_num) hg)
  have h2 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
  have h3 : 0 ≤ knobs.maxReplyLag := hk.maxReplyLag_pos.le
  exact mul_pos (Real.exp_pos _) (by nlinarith)

/-- **Single-pong `baseRtt` lower bound on `rtt` (`singlePong_baseRtt_le`):**
for any causally valid 4-timestamp pong `(s₁, a₂, s₃, a₄)` with `rh s₃ - rh a₂ ≤ maxReplyLag`,
`exp (-κ) * baseRtt - (exp (2κ) - 1) * maxReplyLag ≤ (rh a₂ - rs s₁) + (rs a₄ - rh s₃)`. -/
theorem singlePong_baseRtt_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (peer : H) {s₁ a₂ s₃ a₄ : Time}
    (h12 : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂)
    (h23 : a₂ ≤ s₃)
    (h34 : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄)
    (hlag : ((unifiedWorld dep p).clock peer).read s₃ - ((unifiedWorld dep p).clock peer).read a₂
        ≤ knobs.maxReplyLag) :
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let rh := (w.clock peer).read
    let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
    Real.exp (-maxClockLogRate) * bRtt
        - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag
      ≤ (rh a₂ - rs s₁) + (rs a₄ - rh s₃) := by
  intro w rs rh bRtt
  have hsp_sym : PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
      = 1 - PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer := by
    have h := baseSplit_add_symm_sc (extractHyper p.1) (extractDyn p.2) dep.sender peer
    linarith
  have hbr_sym : PathSample.baseRtt (extractHyper p.1) peer dep.sender = bRtt :=
    baseRtt_symm_sc (extractHyper p.1) peer dep.sender
  rw [hsp_sym, hbr_sym] at h34
  have hs14 : s₁ + bRtt + (s₃ - a₂) ≤ a₄ := by nlinarith
  have hs1_le_a4 : s₁ ≤ a₄ := by
    have hb_pos : 0 < bRtt := baseRtt_pos_sc (extractHyper p.1) dep.sender peer
    linarith
  have hrs_lo : Real.exp (-maxClockLogRate) * (a₄ - s₁) ≤ rs a₄ - rs s₁ :=
    (unifiedWorld_clock_sub_bounds dep p dep.sender hs1_le_a4).1
  have hrh_hi : rh s₃ - rh a₂ ≤ Real.exp maxClockLogRate * (s₃ - a₂) :=
    (unifiedWorld_clock_sub_bounds dep p peer h23).2
  have hrh_lo : Real.exp (-maxClockLogRate) * (s₃ - a₂) ≤ rh s₃ - rh a₂ :=
    (unifiedWorld_clock_sub_bounds dep p peer h23).1
  have hds_le : s₃ - a₂ ≤ Real.exp maxClockLogRate * knobs.maxReplyLag := by
    have h1 := mul_le_mul_of_nonneg_left (hrh_lo.trans hlag) (Real.exp_pos maxClockLogRate).le
    have hprod : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    rw [← mul_assoc, hprod, one_mul] at h1
    exact h1
  have hdiff_nn : 0 ≤ Real.exp maxClockLogRate - Real.exp (-maxClockLogRate) := by
    have hle : Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate :=
      Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
    linarith
  have hexp_id : (Real.exp maxClockLogRate - Real.exp (-maxClockLogRate))
        * Real.exp maxClockLogRate
      = Real.exp (2 * maxClockLogRate) - 1 := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    have h1 : maxClockLogRate + maxClockLogRate = 2 * maxClockLogRate := by ring
    have h2 : -maxClockLogRate + maxClockLogRate = 0 := by ring
    rw [h1, h2, Real.exp_zero]
  have hgap : (Real.exp maxClockLogRate - Real.exp (-maxClockLogRate)) * (s₃ - a₂)
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag := by
    calc _ ≤ (Real.exp maxClockLogRate - Real.exp (-maxClockLogRate))
              * (Real.exp maxClockLogRate * knobs.maxReplyLag) :=
            mul_le_mul_of_nonneg_left hds_le hdiff_nn
      _ = ((Real.exp maxClockLogRate - Real.exp (-maxClockLogRate)) * Real.exp maxClockLogRate)
            * knobs.maxReplyLag := by ring
      _ = _ := by rw [hexp_id]
  have hlow : Real.exp (-maxClockLogRate) * (bRtt + (s₃ - a₂)) ≤ rs a₄ - rs s₁ :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans hrs_lo
  have hrew : (rh a₂ - rs s₁) + (rs a₄ - rh s₃) = (rs a₄ - rs s₁) - (rh s₃ - rh a₂) := by ring
  rw [hrew]; linarith

/-- **Separate `minF + minB` offset-error bound on any `GoodHalfWin`
(`goodHalfWin_off_err_le_sumFB`):** sharpens `goodHalfWin_off_err_le` by keeping
`max 0 (hw.minF + hw.minB - exp (-κ) * baseRtt) / 2` instead of coarsening to `hw.minRtt`. -/
theorem goodHalfWin_off_err_le_sumFB (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (peer : H) {hw : HalfSyncWin ℝ}
    (hg : GoodHalfWin dep p knobs peer hw) (hobs : hw.hasObs = true) :
    let rs := ((unifiedWorld dep p).clock dep.sender).read
    let rh := ((unifiedWorld dep p).clock peer).read
    let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
    let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
    ∃ s₁ a₄ : Time,
      rs s₁ = hw.tMinF ∧ rs a₄ = hw.tMinB
      ∧ |(hw.minF - hw.minB) / 2 - ((rh s₁ - rs s₁) + (rh a₄ - rs a₄)) / 2|
          ≤ |(sp - 1 / 2) * bRtt|
            + max 0 (hw.minF + hw.minB - Real.exp (-maxClockLogRate) * bRtt) / 2
            + (1 / 2) * hostPairClockRate dep p peer * |hw.tMinF - hw.tMinB| := by
  intro rs rh sp bRtt
  obtain ⟨_, _, _, ⟨s₁, a₂, h12, ht1, hminF⟩, ⟨s₃, a₄, h34, ht4, hminB⟩⟩ := hg hobs
  refine ⟨s₁, a₄, ht1, ht4, ?_⟩
  set DF := rh a₂ - rh s₁
  set DB := rh a₄ - rh s₃
  have hb_pos : 0 < bRtt := baseRtt_pos_sc (extractHyper p.1) dep.sender peer
  have hsp_pos : 0 < sp := PathSample.baseSplit_pos _ _ dep.sender peer
  have hsp_lt1 : sp < 1 := PathSample.baseSplit_lt_one _ _ dep.sender peer
  have hsp_sym : PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender = 1 - sp := by
    have h := baseSplit_add_symm_sc (extractHyper p.1) (extractDyn p.2) dep.sender peer; linarith
  have hbr_sym : PathSample.baseRtt (extractHyper p.1) peer dep.sender = bRtt :=
    baseRtt_symm_sc (extractHyper p.1) peer dep.sender
  have hs12 : s₁ ≤ a₂ := by nlinarith
  have hs34 : s₃ ≤ a₄ := by rw [hsp_sym, hbr_sym] at h34; nlinarith
  set eM : ℝ := Real.exp (-maxClockLogRate)
  have hDF_ge : eM * (sp * bRtt) ≤ DF :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans
      (unifiedWorld_clock_sub_bounds dep p peer hs12).1
  have hDB_ge : eM * ((1 - sp) * bRtt) ≤ DB := by
    rw [hsp_sym, hbr_sym] at h34
    exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans
      (unifiedWorld_clock_sub_bounds dep p peer hs34).1
  set dF : ℝ := DF - eM * (sp * bRtt)
  set dB : ℝ := DB - eM * ((1 - sp) * bRtt)
  have hdF : 0 ≤ dF := sub_nonneg.mpr hDF_ge
  have hdB : 0 ≤ dB := sub_nonneg.mpr hDB_ge
  have hF_eq : hw.minF = (rh s₁ - rs s₁) + DF := by dsimp only [DF]; linarith
  have hB_eq : hw.minB = -(rh a₄ - rs a₄) + DB := by dsimp only [DB]; linarith
  have hdiff_eq : (hw.minF - hw.minB) / 2 - ((rh s₁ - rs s₁) + (rh a₄ - rs a₄)) / 2
      = eM * ((sp - 1 / 2) * bRtt) + (dF - dB) / 2 := by dsimp only [dF, dB]; linarith
  have hsum_eq : dF + dB = hw.minF + hw.minB - eM * bRtt
      - ((rh s₁ - rs s₁) - (rh a₄ - rs a₄)) := by dsimp only [dF, dB]; linarith
  have hskew' : |(rh s₁ - rs s₁) - (rh a₄ - rs a₄)|
      ≤ hostPairClockRate dep p peer * |hw.tMinF - hw.tMinB| := by
    simpa [rs, rh, ht1, ht4] using unifiedWorld_clockOffset_sub_abs_le_pair dep p peer a₄ s₁
  have heM_le1 : eM ≤ 1 := Real.exp_le_one_iff.mpr (by unfold maxClockLogRate; norm_num)
  have htri : |eM * ((sp - 1 / 2) * bRtt) + (dF - dB) / 2|
      ≤ eM * |(sp - 1 / 2) * bRtt| + |dF - dB| / 2 := by
    have h1 := abs_add_le (eM * ((sp - 1 / 2) * bRtt)) ((dF - dB) / 2)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hdFB : |dF - dB| ≤ dF + dB := by rw [abs_le]; constructor <;> linarith
  have h1 : dF + dB ≤ max 0 (hw.minF + hw.minB - eM * bRtt)
      + |(rh s₁ - rs s₁) - (rh a₄ - rs a₄)| := by
    have hlo := (abs_le.mp (le_refl |(rh s₁ - rs s₁) - (rh a₄ - rs a₄)|)).1
    have hmax := le_max_right (0 : ℝ) (hw.minF + hw.minB - eM * bRtt)
    linarith
  have hasym : eM * |(sp - 1 / 2) * bRtt| ≤ |(sp - 1 / 2) * bRtt| :=
    mul_le_of_le_one_left (abs_nonneg _) heM_le1
  rw [hdiff_eq]; linarith

/-- Pure real pigeonhole lemma: removing two half-open intervals `[a₁, a₁ + S/2)` and
`[a₂, a₂ + S/2)` (`a₁ + S/2 ≤ a₂`, `0 < S`) from `[R - 2*S, R]` leaves a subinterval
`[a_gap, b_gap) ⊆ [R - 2*S, R]` of length `≥ (1/4) * S` disjoint from both! -/
private theorem exists_gap_avoiding_two_intervals {S R_end a₁ a₂ : ℝ} (hS : 0 < S)
    (h12 : a₁ + (1 / 2) * S ≤ a₂) :
    ∃ a_gap b_gap : ℝ,
      R_end - 2 * S ≤ a_gap ∧ a_gap + (1 / 4) * S ≤ b_gap ∧ b_gap ≤ R_end
      ∧ ∀ x : ℝ, a_gap ≤ x → x < b_gap →
          ¬ (a₁ ≤ x ∧ x < a₁ + (1 / 2) * S) ∧ ¬ (a₂ ≤ x ∧ x < a₂ + (1 / 2) * S) := by
  set L := R_end - 2 * S
  set x₁ := min R_end (max L a₁)
  set y₁ := max L (min R_end (a₁ + (1 / 2) * S))
  set x₂ := min R_end (max L a₂)
  set y₂ := max L (min R_end (a₂ + (1 / 2) * S))
  have hLR : L ≤ R_end := by dsimp only [L]; linarith
  have hclamp : ∀ a : ℝ, max L (min R_end (a + (1 / 2) * S)) - min R_end (max L a)
      ≤ (1 / 2) * S := fun a => by
    have h1 : min R_end (a + (1 / 2) * S) ≤ min R_end (max L a) + (1 / 2) * S := by
      rcases le_total R_end (max L a) with hr | hr
      · rw [min_eq_left hr]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hr]
        exact (min_le_right _ _).trans (by linarith [le_max_right L a])
    have h2 : L ≤ min R_end (max L a) + (1 / 2) * S := by
      have : L ≤ min R_end (max L a) := le_min hLR (le_max_left _ _)
      linarith
    linarith [max_le h2 h1]
  have hsum : (x₁ - L) + (x₂ - y₁) + (R_end - y₂) ≥ S := by
    have h1 := hclamp a₁; have h2 := hclamp a₂
    dsimp only [L, x₁, y₁, x₂, y₂] at h1 h2 ⊢; linarith
  by_cases hJ1 : (1 / 4) * S ≤ x₁ - L
  · refine ⟨L, x₁, le_rfl, by linarith, min_le_left _ _, fun x hlo hhi => ?_⟩
    have hx_lt_a1 : x < a₁ := by
      have hmax : x < max L a₁ := lt_of_lt_of_le hhi (min_le_right _ _)
      rcases max_cases L a₁ with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hmax; linarith
      · rwa [hm] at hmax
    exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩
  · by_cases hJ2 : (1 / 4) * S ≤ x₂ - y₁
    · refine ⟨y₁, x₂, le_max_left _ _, by linarith, min_le_left _ _, fun x hlo hhi => ?_⟩
      have hx_ge_a1 : a₁ + (1 / 2) * S ≤ x := by
        have hmin : min R_end (a₁ + (1 / 2) * S) ≤ x := (le_max_right _ _).trans hlo
        have hxR : x < R_end := lt_of_lt_of_le hhi (min_le_left _ _)
        rcases min_cases R_end (a₁ + (1 / 2) * S) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hmin; linarith
        · rwa [hm] at hmin
      have hx_lt_a2 : x < a₂ := by
        have hmax : x < max L a₂ := lt_of_lt_of_le hhi (min_le_right _ _)
        have hLx : L ≤ x := (le_max_left _ _).trans hlo
        rcases max_cases L a₂ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hmax; linarith
        · rwa [hm] at hmax
      exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.1]⟩
    · refine ⟨y₂, R_end, le_max_left _ _, by linarith, le_rfl, fun x hlo hhi => ?_⟩
      have hx_ge_a2 : a₂ + (1 / 2) * S ≤ x := by
        have hmin : min R_end (a₂ + (1 / 2) * S) ≤ x := (le_max_right _ _).trans hlo
        rcases min_cases R_end (a₂ + (1 / 2) * S) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hmin; linarith
        · rwa [hm] at hmin
      exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.2]⟩

/-- Step `k` delivers a valid `.pong` from `peer` to `dep.sender` at true arrival time `t_ev`,
with causal 4-timestamp witness `(s₁, a₂, s₃, a₄)` passing every `updatePeerSync` validity gate. -/
def ValidPongAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (k : ℕ)
    (t_ev s₁ a₂ s₃ a₄ : Time) : Prop :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let rs := (w.clock dep.sender).read
  let rh := (w.clock peer).read
  let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
  let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
  ∃ (idx : ℕ) (m : InFlight H (AlgMsg H R ℝ × CodedSend)),
    earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due = some (.arrival idx)
    ∧ (σ.states w la k).inFlight[idx]? = some m
    ∧ m.origin = peer ∧ m.destination = dep.sender ∧ m.arrival = t_ev ∧ m.reached = a₄
    ∧ m.contents.1 = AlgMsg.pong (rs s₁) (rh a₂) (rh s₃)
    ∧ s₁ + sp * bRtt ≤ a₂ ∧ a₂ ≤ s₃
    ∧ s₃ + (1 - sp) * bRtt ≤ a₄ ∧ a₄ ≤ t_ev
    ∧ 0 ≤ rh s₃ - rh a₂ ∧ rh s₃ - rh a₂ ≤ knobs.maxReplyLag
    ∧ rs s₁ ≤ rs a₄ ∧ rs a₄ ≤ rs t_ev
    ∧ rs t_ev - rs s₁ ≤ (1 / 4) * knobs.syncWin
    ∧ 0 ≤ (rh a₂ - rs s₁) + (rs a₄ - rh s₃)
    ∧ (rh a₂ - rs s₁) + (rs a₄ - rh s₃) ≤ 2 * knobs.maxLat

/-- Helper: `ValidPongAt` implies `t_ev = σ.eventTime w la k`. -/
theorem ValidPongAt.eventTime_eq {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {knobs : TightKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {peer : H} {k : ℕ}
    {t_ev s₁ a₂ s₃ a₄ : Time}
    (hv : ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄) :
    (unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la k = t_ev := by
  obtain ⟨idx, m, he, hget, _, _, harr, _⟩ := hv
  unfold CodedSolution.eventTime
  rw [he]; simp only [State.key, hget, Option.map_some, Option.getD_some]; exact harr

/-- Helper: if `ValidPongAt` holds at step `k` and `rs t_ev < rs (eventTime n)`, then `k < n`. -/
theorem ValidPongAt.step_lt_of_read_lt {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {knobs : TightKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {peer : H} {k n : ℕ}
    {t_ev s₁ a₂ s₃ a₄ : Time}
    (hv : ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄)
    (hlt : ((unifiedWorld dep p).clock dep.sender).read t_ev
      < ((unifiedWorld dep p).clock dep.sender).read
          ((unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la n)) :
    k < n := by
  by_contra hge
  push Not at hge
  have hmono := CodedSolution.eventTime_mono (unifiedTightSolution dep lookahead c knobs)
    (unifiedWorld dep p) la hge
  rw [hv.eventTime_eq] at hmono
  have hrm := ((unifiedWorld dep p).clock dep.sender).strictMono.monotone hmono
  linarith

/-- Window-coverage property of a single `HalfSyncWin` at step `n`. -/
def HalfWinCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (n : ℕ) (hw : HalfSyncWin ℝ) : Prop :=
  hw.hasObs = true →
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
    Real.exp (-maxClockLogRate) * bRtt
        - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag ≤ hw.minRtt
    ∧ hw.winStart - (1 / 4) * knobs.syncWin ≤ hw.tMinF
    ∧ hw.tMinF ≤ hw.winStart + (1 / 2) * knobs.syncWin
    ∧ hw.winStart - (1 / 4) * knobs.syncWin ≤ hw.tMinB
    ∧ hw.tMinB ≤ hw.winStart + (1 / 2) * knobs.syncWin
    ∧ (∀ k < n, ∀ t_ev s₁ a₂ s₃ a₄,
        ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
        hw.winStart < rs t_ev → rs t_ev < hw.winStart + (1 / 2) * knobs.syncWin →
        let rh := (w.clock peer).read
        hw.minF ≤ rh a₂ - rs s₁
        ∧ hw.minB ≤ rs a₄ - rh s₃
        ∧ hw.minRtt ≤ (rh a₂ - rs s₁) + (rs a₄ - rh s₃))

/-- Full coverage invariant on `PeerSyncState` (`prev2, prev1, cur`) at step `n`. -/
def PeerSyncCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (n : ℕ) (ps : PeerSyncState ℝ) : Prop :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let rs := (w.clock dep.sender).read
  HalfWinCov dep lookahead c knobs p la peer n ps.prev2
  ∧ HalfWinCov dep lookahead c knobs p la peer n ps.prev1
  ∧ HalfWinCov dep lookahead c knobs p la peer n ps.cur
  ∧ (ps.cur.hasObs = true →
      (∃ t_c : Time, rs t_c = ps.cur.winStart ∧ (σ.states w la n).toState.DueFrom w t_c)
      ∧ ∀ k < n, ∀ t_ev s₁ a₂ s₃ a₄,
          ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
          rs t_ev < ps.cur.winStart + (1 / 2) * knobs.syncWin)
  ∧ (ps.prev1.hasObs = true →
      ps.cur.hasObs = true
      ∧ ps.prev1.winStart + (1 / 2) * knobs.syncWin ≤ ps.cur.winStart
      ∧ ∀ k < n, ∀ t_ev s₁ a₂ s₃ a₄,
          ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
          ps.prev1.winStart + (1 / 2) * knobs.syncWin ≤ rs t_ev → rs t_ev < ps.cur.winStart →
          False)
  ∧ (ps.prev2.hasObs = true →
      ps.prev1.hasObs = true
      ∧ ps.prev2.winStart + (1 / 2) * knobs.syncWin ≤ ps.prev1.winStart)
  ∧ (ps.cur.hasObs = false →
      ∀ k < n, ∀ t_ev s₁ a₂ s₃ a₄,
        ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ → False)
  ∧ (ps.cur.hasObs = true → ps.prev1.hasObs = false →
      ∀ k < n, ∀ t_ev s₁ a₂ s₃ a₄,
        ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
        ps.cur.winStart ≤ rs t_ev ∧ rs t_ev < ps.cur.winStart + (1 / 2) * knobs.syncWin)
  ∧ (ps.prev1.hasObs = true → ps.prev2.hasObs = false →
      ∀ k < n, ∀ t_ev s₁ a₂ s₃ a₄,
        ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
        (ps.prev1.winStart ≤ rs t_ev ∧ rs t_ev < ps.prev1.winStart + (1 / 2) * knobs.syncWin)
        ∨ (ps.cur.winStart ≤ rs t_ev ∧ rs t_ev < ps.cur.winStart + (1 / 2) * knobs.syncWin))

/-- **Step-independent** edge coverage & sharp offset-error property (`EdgeWinCov`):
every `AlgEdgeEst` stored at `dep.sender` for `peer` satisfies:
1. single-pong `baseRtt` lower bound on `e.minRtt`,
2. sharper `sumFB ≤ e.minRtt` offset-error bound (`|off_true - e.off| ≤ asym + max 0 (sumFB - eM*bRtt)/2 + ...`), AND
3. the exact 2-branch dichotomy over ALL steps `k : ℕ` (Branch 1: closed half-window covering
   `(rs s_open, rs s_open + (1/2)*syncWin)` for `sumFB ≤ fwd + bwd`; Branch 2: a `(1/4)*syncWin`
   pong-free gap inside `[e.refTime - 2*syncWin, e.refTime]`). -/
def EdgeWinCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (e : AlgEdgeEst ℝ) : Prop :=
  let w := unifiedWorld dep p
  let rs := (w.clock dep.sender).read
  let rh := (w.clock peer).read
  let tp := tightParamsOfDeployment dep lookahead c knobs
  let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
  let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
  Real.exp (-maxClockLogRate) * bRtt
      - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag ≤ e.minRtt
  ∧ ∃ t_e : Time, rs t_e = e.refTime
    ∧ ∃ sumFB : ℝ, sumFB ≤ e.minRtt
      ∧ |(rh t_e - rs t_e) - e.off|
          ≤ |(sp - 1 / 2) * bRtt|
            + max 0 (sumFB - Real.exp (-maxClockLogRate) * bRtt) / 2
            + (9 / 4) * hostPairClockRate dep p peer * knobs.syncWin
            + (3 / 2) * tp.syncSlopeCap * knobs.syncWin
      ∧ ((∃ s_open : Time,
            e.refTime - 2 * knobs.syncWin ≤ rs s_open
            ∧ rs s_open + (1 / 2) * knobs.syncWin ≤ e.refTime
            ∧ ∀ (k₁ k₂ : ℕ) (t₁ s₁₁ a₁₂ s₁₃ a₁₄ t₂ s₂₁ a₂₂ s₂₃ a₂₄ : Time),
                ValidPongAt dep lookahead c knobs p la peer k₁ t₁ s₁₁ a₁₂ s₁₃ a₁₄ →
                ValidPongAt dep lookahead c knobs p la peer k₂ t₂ s₂₁ a₂₂ s₂₃ a₂₄ →
                rs s_open < rs t₁ → rs t₁ < rs s_open + (1 / 2) * knobs.syncWin →
                rs s_open < rs t₂ → rs t₂ < rs s_open + (1 / 2) * knobs.syncWin →
                sumFB ≤ (rh a₁₂ - rs s₁₁) + (rs a₂₄ - rh s₂₃))
         ∨ (∃ a_gap b_gap : ℝ,
              e.refTime - 2 * knobs.syncWin ≤ a_gap
              ∧ a_gap + (1 / 4) * knobs.syncWin ≤ b_gap
              ∧ b_gap ≤ e.refTime
              ∧ ∀ (k : ℕ) (t_ev s₁ a₂ s₃ a₄ : Time),
                  ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
                  a_gap ≤ rs t_ev → rs t_ev < b_gap → False))

/-- **Step-independent** `AlgSyncInfo` coverage & `baseRtt ≤ syncBaseRttGate` property
(`SyncInfoWinCov`): lifts `EdgeWinCov` across `syncInfoFor` into in-flight `.sync`/`.audio`
messages and remote `stH.sync`. -/
def SyncInfoWinCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (info : AlgSyncInfo R ℝ) : Prop :=
  info.ready = true →
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let rh := (w.clock peer).read
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
    let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
    bRtt ≤ syncBaseRttGate dep lookahead c knobs
    ∧ |info.slope| ≤ tp.syncSlopeCap
    ∧ ∃ t_i t_e : Time,
        rs t_i = info.refTime
        ∧ rs t_e ≤ rs t_i ∧ rs t_i - rs t_e ≤ tp.fenceAge
        ∧ ∃ sumFB : ℝ, sumFB ≤ 2 * tp.syncBudget
          ∧ |(rh t_i - rs t_i) - info.off|
              ≤ |(sp - 1 / 2) * bRtt|
                + max 0 (sumFB - Real.exp (-maxClockLogRate) * bRtt) / 2
                + hostPairClockRate dep p peer * ((9 / 4) * knobs.syncWin + tp.fenceAge)
                + tp.syncSlopeCap * ((3 / 2) * knobs.syncWin + tp.fenceAge)
          ∧ ((∃ s_open : Time,
                rs t_e - 2 * knobs.syncWin ≤ rs s_open
                ∧ rs s_open + (1 / 2) * knobs.syncWin ≤ rs t_e
                ∧ ∀ (k₁ k₂ : ℕ) (t₁ s₁₁ a₁₂ s₁₃ a₁₄ t₂ s₂₁ a₂₂ s₂₃ a₂₄ : Time),
                    ValidPongAt dep lookahead c knobs p la peer k₁ t₁ s₁₁ a₁₂ s₁₃ a₁₄ →
                    ValidPongAt dep lookahead c knobs p la peer k₂ t₂ s₂₁ a₂₂ s₂₃ a₂₄ →
                    rs s_open < rs t₁ → rs t₁ < rs s_open + (1 / 2) * knobs.syncWin →
                    rs s_open < rs t₂ → rs t₂ < rs s_open + (1 / 2) * knobs.syncWin →
                    sumFB ≤ (rh a₁₂ - rs s₁₁) + (rs a₂₄ - rh s₂₃))
             ∨ (∃ a_gap b_gap : ℝ,
                  rs t_e - 2 * knobs.syncWin ≤ a_gap
                  ∧ a_gap + (1 / 4) * knobs.syncWin ≤ b_gap
                  ∧ b_gap ≤ rs t_e
                  ∧ ∀ (k : ℕ) (t_ev s₁ a₂ s₃ a₄ : Time),
                      ValidPongAt dep lookahead c knobs p la peer k t_ev s₁ a₂ s₃ a₄ →
                      a_gap ≤ rs t_ev → rs t_ev < b_gap → False))

/-- Lift `EdgeWinCov` through `syncInfoFor` into `SyncInfoWinCov` (also proving
`baseRtt ≤ syncBaseRttGate`). -/
theorem syncInfoFor_winCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (st : AlgState H R ℝ) (dst : H) {now : ℝ} {tNow : Time}
    (hnow : ((unifiedWorld dep p).clock dep.sender).read tNow = now)
    (hedge : ∀ e, lookupEdge st.edges dst = some e →
      EdgeWinCov dep lookahead c knobs p la dst e ∧ e.refTime ≤ now) :
    SyncInfoWinCov dep lookahead c knobs p la dst
      (syncInfoFor (tightParamsOfDeployment dep lookahead c knobs) st dst now) := by
  set tp := tightParamsOfDeployment dep lookahead c knobs
  intro hready
  unfold syncInfoFor at hready ⊢
  dsimp only at hready ⊢
  cases hlk : lookupEdge st.edges dst with
  | none => rw [hlk] at hready; cases hready
  | some e =>
      rw [hlk] at hready; dsimp only at hready ⊢
      obtain ⟨⟨hbr_lo, t_e, hte_read, sumFB, hsum_le, hoff_e, hbranch⟩, hte_le⟩ := hedge e hlk
      simp only [Bool.and_eq_true] at hready
      obtain ⟨hfresh, hgate⟩ := hready
      have hage_le : now - e.refTime ≤ tp.fenceAge := of_decide_eq_true hfresh
      have hage_nn : 0 ≤ now - e.refTime := sub_nonneg.mpr hte_le
      have hrtt_le : e.minRtt ≤ 2 * tp.syncBudget := rtt_le_of_sync_radius hgate
      have hbr_gate : PathSample.baseRtt (extractHyper p.1) dep.sender dst
          ≤ syncBaseRttGate dep lookahead c knobs := by
        unfold syncBaseRttGate
        have h1 : Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender dst
            ≤ 2 * tp.syncBudget + (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag := by
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos maxClockLogRate).le
        have hprod : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
          rw [← Real.exp_add]; simp
        rw [← mul_assoc, hprod, one_mul] at h2
        exact h2
      have hcap_nn : 0 ≤ tp.syncSlopeCap := tightParams_syncSlopeCap_nonneg dep lookahead c hk
      have hcl : |clampSymK tp.syncSlopeCap e.slope| ≤ tp.syncSlopeCap :=
        clampSymK_abs_le hcap_nn e.slope
      refine ⟨hbr_gate, hcl, tNow, t_e, hnow, by rw [hte_read, hnow]; exact hte_le,
        by rw [hte_read, hnow]; exact hage_le, sumFB, hsum_le.trans hrtt_le, ?_,
        by simpa only [hte_read] using hbranch⟩
      set rs := ((unifiedWorld dep p).clock dep.sender).read
      set rh := ((unifiedWorld dep p).clock dst).read
      set κp := hostPairClockRate dep p dst
      have hκp_nn : 0 ≤ κp := hostPairClockRate_nonneg dep p dst
      have hdrift : |(rh tNow - rs tNow) - (rh t_e - rs t_e)| ≤ κp * tp.fenceAge := by
        have h1 := unifiedWorld_clockOffset_sub_abs_le_pair dep p dst t_e tNow
        have h2 : |(rh tNow - rs tNow) - (rh t_e - rs t_e)| ≤ κp * (now - e.refTime) := by
          simpa [rs, rh, κp, hnow, hte_read, abs_of_nonneg hage_nn] using h1
        exact h2.trans (mul_le_mul_of_nonneg_left hage_le hκp_nn)
      have hcl_age : |clampSymK tp.syncSlopeCap e.slope * (now - e.refTime)|
          ≤ tp.syncSlopeCap * tp.fenceAge := by
        rw [abs_mul, abs_of_nonneg hage_nn]
        exact mul_le_mul hcl hage_le hage_nn hcap_nn
      have hsplit : (rh tNow - rs tNow)
            - (e.off + clampSymK tp.syncSlopeCap e.slope * (now - e.refTime))
          = ((rh tNow - rs tNow) - (rh t_e - rs t_e))
            + ((rh t_e - rs t_e) - e.off)
            - clampSymK tp.syncSlopeCap e.slope * (now - e.refTime) := by ring
      change |(rh tNow - rs tNow)
        - (e.off + clampSymK tp.syncSlopeCap e.slope * (now - e.refTime))| ≤ _
      rw [hsplit]
      have htri1 := abs_sub
        (((rh tNow - rs tNow) - (rh t_e - rs t_e)) + ((rh t_e - rs t_e) - e.off))
        (clampSymK tp.syncSlopeCap e.slope * (now - e.refTime))
      have htri2 := abs_add_le
        ((rh tNow - rs tNow) - (rh t_e - rs t_e)) ((rh t_e - rs t_e) - e.off)
      linarith

/-- `applySync` preserves `SyncInfoWinCov` on `st.sync`. -/
theorem applySync_winCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (now : ℝ)
    (st : AlgState H R ℝ) (info : AlgSyncInfo R ℝ)
    (hcur : ∀ s, st.sync = some s → SyncInfoWinCov dep lookahead c knobs p la peer s)
    (hnew : SyncInfoWinCov dep lookahead c knobs p la peer info) :
    ∀ s, (applySync knobs now st info).sync = some s →
      SyncInfoWinCov dep lookahead c knobs p la peer s := by
  intro s hs
  unfold applySync at hs; dsimp only at hs
  split_ifs at hs
  · injection hs with heq; subst heq; exact hnew
  · exact hcur s hs

/-- Helper: build the offset-error inequality in `EdgeWinCov` from any fresh active `HalfSyncWin`. -/
private theorem edgeOff_le_of_active_sumFB (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (slopeCap : ℝ) (hcap : 0 ≤ slopeCap) (peer : H)
    {now : ℝ} {tNow : Time}
    (hnow : ((unifiedWorld dep p).clock dep.sender).read tNow = now)
    (act : HalfSyncWin ℝ) (sl : ℝ)
    (hga : GoodHalfWin dep p knobs peer act) (haobs : act.hasObs = true)
    (hf1 : act.tMinF ≤ now) (hf2 : now - act.tMinF ≤ (3 / 2) * knobs.syncWin)
    (hb1 : act.tMinB ≤ now) (hb2 : now - act.tMinB ≤ (3 / 2) * knobs.syncWin)
    (hsl : |sl| ≤ slopeCap) :
    let rs := ((unifiedWorld dep p).clock dep.sender).read
    let rh := ((unifiedWorld dep p).clock peer).read
    let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
    let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
    act.minF + act.minB ≤ max knobs.rttFloor act.minRtt
    ∧ |(rh tNow - rs tNow)
          - ((act.minF - act.minB) / 2 + sl * (now - (act.tMinF + act.tMinB) / 2))|
        ≤ |(sp - 1 / 2) * bRtt|
          + max 0 (act.minF + act.minB - Real.exp (-maxClockLogRate) * bRtt) / 2
          + (9 / 4) * hostPairClockRate dep p peer * knobs.syncWin
          + (3 / 2) * slopeCap * knobs.syncWin := by
  intro rs rh sp bRtt
  obtain ⟨hsum_le, _, _, _, _⟩ := hga haobs
  obtain ⟨s1', a4', hs1', ha4', hoff_err⟩ := goodHalfWin_off_err_le_sumFB dep p knobs peer hga haobs
  refine ⟨hsum_le.trans (le_max_right _ _), ?_⟩
  set κp := hostPairClockRate dep p peer
  have hκp_nn : 0 ≤ κp := hostPairClockRate_nonneg dep p peer
  have hskew1 : |(rh tNow - rs tNow) - (rh s1' - rs s1')| ≤ κp * (now - act.tMinF) := by
    have h := unifiedWorld_clockOffset_sub_abs_le_pair dep p peer s1' tNow
    have hd : |rs tNow - rs s1'| = now - act.tMinF := by
      dsimp only [rs]; rw [hnow, hs1', abs_of_nonneg (sub_nonneg.mpr hf1)]
    simpa [rs, rh, κp, hd] using h
  have hskew4 : |(rh tNow - rs tNow) - (rh a4' - rs a4')| ≤ κp * (now - act.tMinB) := by
    have h := unifiedWorld_clockOffset_sub_abs_le_pair dep p peer a4' tNow
    have hd : |rs tNow - rs a4'| = now - act.tMinB := by
      dsimp only [rs]; rw [hnow, ha4', abs_of_nonneg (sub_nonneg.mpr hb1)]
    simpa [rs, rh, κp, hd] using h
  have hgap_fb : |act.tMinF - act.tMinB| ≤ (3 / 2) * knobs.syncWin := by
    rw [abs_le]; constructor <;> linarith
  have htcur_age : |now - (act.tMinF + act.tMinB) / 2| ≤ (3 / 2) * knobs.syncWin := by
    rw [abs_le]; constructor <;> linarith
  have hsl_mul : |sl * (now - (act.tMinF + act.tMinB) / 2)|
      ≤ (3 / 2) * slopeCap * knobs.syncWin := by
    rw [abs_mul]
    calc |sl| * |now - (act.tMinF + act.tMinB) / 2|
        ≤ slopeCap * ((3 / 2) * knobs.syncWin) := mul_le_mul hsl htcur_age (abs_nonneg _) hcap
      _ = (3 / 2) * slopeCap * knobs.syncWin := by ring
  have htri : (rh tNow - rs tNow)
        - ((act.minF - act.minB) / 2 + sl * (now - (act.tMinF + act.tMinB) / 2))
      = (((rh tNow - rs tNow) - (rh s1' - rs s1'))
          + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2
        - ((act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2)
        - sl * (now - (act.tMinF + act.tMinB) / 2) := by ring
  have hmid : |(((rh tNow - rs tNow) - (rh s1' - rs s1'))
        + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2|
      ≤ (3 / 2) * κp * knobs.syncWin := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := abs_add_le ((rh tNow - rs tNow) - (rh s1' - rs s1'))
      ((rh tNow - rs tNow) - (rh a4' - rs a4'))
    nlinarith
  rw [htri]
  have h1 := abs_sub
    ((((rh tNow - rs tNow) - (rh s1' - rs s1')) + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2
      - ((act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2))
    (sl * (now - (act.tMinF + act.tMinB) / 2))
  have h2 := abs_sub
    ((((rh tNow - rs tNow) - (rh s1' - rs s1')) + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2)
    ((act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2)
  nlinarith

/-- Helper: `rs` is surjective, so any sender-clock reading `x : ℝ` has a unique true-time
preimage `t : Time` with `rs t = x`. -/
private theorem clock_read_surjective (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    (x : ℝ) : ∃ t : Time, ((unifiedWorld dep p).clock h).read t = x := by
  let rd := ((unifiedWorld dep p).clock h).read
  let B : ℝ := |x - rd 0| * Real.exp maxClockLogRate + 1
  have hB : 0 ≤ B := by positivity
  have hexp_mul : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : Real.exp (-maxClockLogRate) * B
      = |x - rd 0| + Real.exp (-maxClockLogRate) := by
    dsimp only [B]
    calc Real.exp (-maxClockLogRate) * (|x - rd 0| * Real.exp maxClockLogRate + 1)
        = |x - rd 0| * (Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate)
          + Real.exp (-maxClockLogRate) := by ring
      _ = |x - rd 0| + Real.exp (-maxClockLogRate) := by rw [hexp_mul, mul_one]
  have hexp : 0 < Real.exp (-maxClockLogRate) := Real.exp_pos _
  have hlo : rd (-B) ≤ x := by
    have hbl := (unifiedWorld_clock_sub_bounds dep p h (by linarith : -B ≤ 0)).1
    have habs : rd 0 - x ≤ |x - rd 0| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hhi : x ≤ rd B := by
    have hbl := (unifiedWorld_clock_sub_bounds dep p h hB).1
    have habs : x - rd 0 ≤ |x - rd 0| := le_abs_self _
    linarith
  have ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -B ≤ B)
    ((unifiedWorld dep p).clock h).continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht⟩

/-- Helper: construct `EdgeWinCov` for the `AlgEdgeEst` emitted by `updatePeerSync` on a valid
pong at step `n` from the post-step triple `(p2, p1, c1)` and `freshW`. -/
private theorem updatePeerSync_mkEdge_winCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (peer : H) (n : ℕ) {tNow : Time} {t1 t4 : ℝ}
    (hev_n : (unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la n = tNow)
    (ht14 : t1 ≤ t4) (ht4now : t4 ≤ ((unifiedWorld dep p).clock dep.sender).read tNow)
    (hnow_t1 : ((unifiedWorld dep p).clock dep.sender).read tNow - t1 ≤ (1 / 4) * knobs.syncWin)
    (p2 p1 c1 freshW : HalfSyncWin ℝ)
    (hf_obs : freshW.hasObs = true) (hf_tF : freshW.tMinF = t1) (hf_tB : freshW.tMinB = t4)
    (hp1g : GoodHalfWin dep p knobs peer p1) (hc1g : GoodHalfWin dep p knobs peer c1)
    (hfg : GoodHalfWin dep p knobs peer freshW)
    (hfc : HalfWinCov dep lookahead c knobs p la peer (n + 1) freshW)
    (hcov1 : PeerSyncCov dep lookahead c knobs p la peer (n + 1) ⟨p2, p1, c1⟩)
    (hp1_le : p1.hasObs = true →
      p1.winStart + (1 / 2) * knobs.syncWin ≤ ((unifiedWorld dep p).clock dep.sender).read tNow)
    (hp1_gap : p1.hasObs = true →
      ∀ k < n + 1, ∀ t_ev' s₁' a₂' s₃' a₄',
        ValidPongAt dep lookahead c knobs p la peer k t_ev' s₁' a₂' s₃' a₄' →
        p1.winStart + (1 / 2) * knobs.syncWin ≤ ((unifiedWorld dep p).clock dep.sender).read t_ev' →
        ((unifiedWorld dep p).clock dep.sender).read t_ev' < c1.winStart → False)
    (hc1_le : c1.winStart ≤ ((unifiedWorld dep p).clock dep.sender).read tNow)
    (hc1_lt : ((unifiedWorld dep p).clock dep.sender).read tNow < c1.winStart + (1 / 2) * knobs.syncWin) :
    let w := unifiedWorld dep p
    let now := (w.clock dep.sender).read tNow
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let ageCap := sMul (sQ 3 2) knobs.syncWin
    let p1Fresh := p1.hasObs
      && AlgScalar.le p1.tMinF now && AlgScalar.le (sSub now p1.tMinF) ageCap
      && AlgScalar.le p1.tMinB now && AlgScalar.le (sSub now p1.tMinB) ageCap
    let useP12 := p1Fresh && p2.hasObs
    let c1Fresh := c1.hasObs
      && AlgScalar.le c1.tMinF now && AlgScalar.le (sSub now c1.tMinF) ageCap
      && AlgScalar.le c1.tMinB now && AlgScalar.le (sSub now c1.tMinB) ageCap
    let active := if useP12 then p1 else if c1Fresh then c1 else freshW
    let older := if useP12 then p2 else if p1Fresh then p1 else HalfSyncWin.empty
    let offCur := sMul (sQ 1 2) (sSub active.minF active.minB)
    let tCur := sMul (sQ 1 2) (sAdd active.tMinF active.tMinB)
    let slope :=
      if older.hasObs then
        let offPrev := sMul (sQ 1 2) (sSub older.minF older.minB)
        let tPrev := sMul (sQ 1 2) (sAdd older.tMinF older.tMinB)
        let dt := sSub tCur tPrev
        let minSpan := sMul (sQ 1 4) knobs.syncWin
        if AlgScalar.le minSpan dt then
          clampSymK tp.syncSlopeCap (sDiv (sSub offCur offPrev) dt)
        else s0
      else s0
    EdgeWinCov dep lookahead c knobs p la peer
      ⟨sAdd offCur (sMul slope (sSub now tCur)), slope, now,
       sMax knobs.rttFloor active.minRtt⟩ := by
  intro w now tp ageCap p1Fresh useP12 c1Fresh active older offCur tCur slope
  have hS_pos : 0 < knobs.syncWin := hk.syncWin_pos
  obtain ⟨_, hp1c1, hc1c1, _, hp1_rel1, hp2_rel1, hno1, hcur1, hp11⟩ := hcov1
  have hcap_nn : 0 ≤ tp.syncSlopeCap := tightParams_syncSlopeCap_nonneg dep lookahead c hk
  have hsl : |slope| ≤ tp.syncSlopeCap := by
    dsimp only [slope]; split_ifs
    · exact clampSymK_abs_le hcap_nn _
    · change |(0 : ℝ)| ≤ tp.syncSlopeCap; simpa only [abs_zero] using hcap_nn
    · change |(0 : ℝ)| ≤ tp.syncSlopeCap; simpa only [abs_zero] using hcap_nn
  have hact_data : GoodHalfWin dep p knobs peer active ∧ active.hasObs = true
      ∧ HalfWinCov dep lookahead c knobs p la peer (n + 1) active
      ∧ active.tMinF ≤ now ∧ now - active.tMinF ≤ (3 / 2) * knobs.syncWin
      ∧ active.tMinB ≤ now ∧ now - active.tMinB ≤ (3 / 2) * knobs.syncWin := by
    dsimp only [active]
    by_cases hu : useP12 = true
    · simp only [hu, ↓reduceIte]
      dsimp only [useP12, p1Fresh] at hu; simp only [Bool.and_eq_true] at hu
      obtain ⟨⟨⟨⟨⟨hobs, hf1⟩, hf2⟩, hb1⟩, hb2⟩, _⟩ := hu
      refine ⟨hp1g, hobs, hp1c1, of_decide_eq_true hf1, ?_, of_decide_eq_true hb1, ?_⟩
      · have h : now - p1.tMinF ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
          of_decide_eq_true hf2; linarith
      · have h : now - p1.tMinB ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
          of_decide_eq_true hb2; linarith
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hc1f : c1Fresh = true
      · simp only [hc1f, ↓reduceIte]
        dsimp only [c1Fresh] at hc1f; simp only [Bool.and_eq_true] at hc1f
        obtain ⟨⟨⟨⟨hobs, hf1⟩, hf2⟩, hb1⟩, hb2⟩ := hc1f
        refine ⟨hc1g, hobs, hc1c1, of_decide_eq_true hf1, ?_, of_decide_eq_true hb1, ?_⟩
        · have h : now - c1.tMinF ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
            of_decide_eq_true hf2; linarith
        · have h : now - c1.tMinB ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
            of_decide_eq_true hb2; linarith
      · simp only [Bool.eq_false_iff.mpr hc1f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hfg, hf_obs, hfc, hf_tF ▸ ht14.trans ht4now, ?_, hf_tB ▸ ht4now, ?_⟩
        · rw [hf_tF]; linarith
        · rw [hf_tB]; linarith
  obtain ⟨hga, haobs, hacov, hf1, hf2, hb1, hb2⟩ := hact_data
  have hbr_act : Real.exp (-maxClockLogRate)
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer
        - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag
      ≤ max knobs.rttFloor active.minRtt :=
    (hacov haobs).1.trans (le_max_right _ _)
  obtain ⟨hsum_le, hoff_act⟩ := edgeOff_le_of_active_sumFB dep p knobs tp.syncSlopeCap hcap_nn
    peer (tNow := tNow) rfl active slope hga haobs hf1 hf2 hb1 hb2 hsl
  have hoff_rew : sAdd offCur (sMul slope (sSub now tCur))
      = (active.minF - active.minB) / 2
        + slope * (now - (active.tMinF + active.tMinB) / 2) := by
    dsimp only [offCur, tCur]
    change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * (active.minF - active.minB)
      + slope * (now - ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * (active.tMinF + active.tMinB)) = _
    ring
  refine ⟨hbr_act, tNow, rfl, active.minF + active.minB, hsum_le, ?_, ?_⟩
  · change |((w.clock peer).read tNow - (w.clock dep.sender).read tNow)
      - sAdd offCur (sMul slope (sSub now tCur))| ≤ _
    rw [hoff_rew]; exact hoff_act
  · by_cases hu : useP12 = true
    · left
      have hact_eq : active = p1 := by dsimp only [active]; simp [hu]
      dsimp only [useP12, p1Fresh] at hu; simp only [Bool.and_eq_true] at hu
      obtain ⟨⟨⟨⟨⟨hp1_obs, _⟩, _⟩, _⟩, hnb⟩, _⟩ := hu
      have hnow_tb : now - p1.tMinB ≤ (3 / 2) * knobs.syncWin := by
        have h : now - p1.tMinB ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
          of_decide_eq_true hnb; linarith
      obtain ⟨_, _, _, _, htb_hi, hp1_k⟩ := hp1c1 hp1_obs
      obtain ⟨s_open, hs_open⟩ := clock_read_surjective dep p dep.sender p1.winStart
      refine ⟨s_open, by rw [hs_open]; linarith, by rw [hs_open]; exact hp1_le hp1_obs,
        fun k₁ k₂ t₁ s₁₁ a₁₂ s₁₃ a₁₄ t₂ s₂₁ a₂₂ s₂₃ a₂₄ hv1 hv2 h1lo h1hi h2lo h2hi => ?_⟩
      rw [hs_open] at h1lo h1hi h2lo h2hi
      have hk1_lt : k₁ < n + 1 := Nat.lt_succ_of_lt (hv1.step_lt_of_read_lt (by
        rw [hev_n]; exact lt_of_lt_of_le h1hi (hp1_le hp1_obs)))
      have hk2_lt : k₂ < n + 1 := Nat.lt_succ_of_lt (hv2.step_lt_of_read_lt (by
        rw [hev_n]; exact lt_of_lt_of_le h2hi (hp1_le hp1_obs)))
      have hF := (hp1_k k₁ hk1_lt t₁ s₁₁ a₁₂ s₁₃ a₁₄ hv1 h1lo h1hi).1
      have hB := (hp1_k k₂ hk2_lt t₂ s₂₁ a₂₂ s₂₃ a₂₄ hv2 h2lo h2hi).2.1
      rw [hact_eq]; linarith
    · right
      dsimp only [useP12] at hu
      rw [Bool.and_eq_true, not_and] at hu
      by_cases hp2_obs : p2.hasObs = true
      · have hp1_obs : p1.hasObs = true := (hp2_rel1 hp2_obs).1
        obtain ⟨_, htf_lo, htf_hi, htb_lo, htb_hi, _⟩ := hp1c1 hp1_obs
        have hnot_fresh : ¬ p1Fresh = true := fun hf => hu hf hp2_obs
        have hf1_t : AlgScalar.le p1.tMinF now = true :=
          decide_eq_true (htf_hi.trans (hp1_le hp1_obs))
        have hb1_t : AlgScalar.le p1.tMinB now = true :=
          decide_eq_true (htb_hi.trans (hp1_le hp1_obs))
        have hage_gt : (3 / 2) * knobs.syncWin < now - p1.tMinF
            ∨ (3 / 2) * knobs.syncWin < now - p1.tMinB := by
          by_contra hnot; push Not at hnot
          have hf2_t : AlgScalar.le (sSub now p1.tMinF) ageCap = true :=
            decide_eq_true (by change now - p1.tMinF ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin; linarith)
          have hb2_t : AlgScalar.le (sSub now p1.tMinB) ageCap = true :=
            decide_eq_true (by change now - p1.tMinB ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin; linarith)
          exact hnot_fresh (by dsimp only [p1Fresh]; rw [hp1_obs, hf1_t, hf2_t, hb1_t, hb2_t]; rfl)
        have hspan : (5 / 4) * knobs.syncWin < now - p1.winStart := by
          rcases hage_gt with h1 | h2 <;> linarith
        refine ⟨c1.winStart - (1 / 4) * knobs.syncWin, c1.winStart, by linarith, by linarith, hc1_le,
          fun k t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => ?_⟩
        have hk_lt : k < n + 1 := Nat.lt_succ_of_lt (hv.step_lt_of_read_lt (by
          rw [hev_n]; exact lt_of_lt_of_le hhi hc1_le))
        exact hp1_gap hp1_obs k hk_lt t_ev' s₁' a₂' s₃' a₄' hv (by linarith) hhi
      · have hp2_f : p2.hasObs = false := Bool.eq_false_iff.mpr hp2_obs
        by_cases hp1_obs : p1.hasObs = true
        · obtain ⟨_, hp1_c1, _⟩ := hp1_rel1 hp1_obs
          obtain ⟨ag, bg, hag, hlen, hbg, havoid⟩ :=
            exists_gap_avoiding_two_intervals hS_pos hp1_c1 (R_end := now)
          refine ⟨ag, bg, hag, hlen, hbg, fun k t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => ?_⟩
          have hk_lt : k < n + 1 := Nat.lt_succ_of_lt (hv.step_lt_of_read_lt (by
            rw [hev_n]; exact lt_of_lt_of_le hhi hbg))
          rcases hp11 hp1_obs hp2_f k hk_lt t_ev' s₁' a₂' s₃' a₄' hv with h1 | h2
          · exact (havoid _ hlo hhi).1 h1
          · exact (havoid _ hlo hhi).2 h2
        · have hp1_f : p1.hasObs = false := Bool.eq_false_iff.mpr hp1_obs
          by_cases hc1_obs : c1.hasObs = true
          · obtain ⟨ag, bg, hag, hlen, hbg, havoid⟩ :=
              exists_gap_avoiding_two_intervals hS_pos
                (a₁ := c1.winStart) (a₂ := max now (c1.winStart + (1 / 2) * knobs.syncWin))
                (le_max_right _ _) (R_end := now)
            refine ⟨ag, bg, hag, hlen, hbg, fun k t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => ?_⟩
            have hk_lt : k < n + 1 := Nat.lt_succ_of_lt (hv.step_lt_of_read_lt (by
              rw [hev_n]; exact lt_of_lt_of_le hhi hbg))
            exact (havoid _ hlo hhi).1 (hcur1 hc1_obs hp1_f k hk_lt t_ev' s₁' a₂' s₃' a₄' hv)
          · have hc1_f : c1.hasObs = false := Bool.eq_false_iff.mpr hc1_obs
            refine ⟨now - (1 / 4) * knobs.syncWin, now, by linarith, by linarith, le_rfl,
              fun k t_ev' s₁' a₂' s₃' a₄' hv _ hhi => ?_⟩
            have hk_lt : k < n + 1 := Nat.lt_succ_of_lt (hv.step_lt_of_read_lt (by
              rw [hev_n]; exact hhi))
            exact hno1 hc1_f k hk_lt t_ev' s₁' a₂' s₃' a₄' hv

/-- **Core step lemma (`updatePeerSync_winCov`):** when step `n` delivers a causally valid `.pong`
from `peer` to `dep.sender`, `updatePeerSync` preserves `PeerSyncCov` to step `n + 1` AND every
emitted `AlgEdgeEst` satisfies the step-independent `EdgeWinCov`! -/
private theorem updatePeerSync_winCov (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (peer : H) (n idx : ℕ) (m0 : InFlight H (AlgMsg H R ℝ × CodedSend))
    {s₁ a₂ s₃ : Time}
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx))
    (hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
        n).inFlight[idx]? = some m0)
    (_horig : m0.origin = peer) (_hdest : m0.destination = dep.sender)
    (hmsg : m0.contents.1 = .pong (((unifiedWorld dep p).clock dep.sender).read s₁)
      (((unifiedWorld dep p).clock peer).read a₂) (((unifiedWorld dep p).clock peer).read s₃))
    (h12 : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂)
    (h23 : a₂ ≤ s₃)
    (h34 : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ m0.reached)
    (_hra : m0.reached ≤ m0.arrival)
    (hdue_next : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
        (n + 1)).toState.DueFrom (unifiedWorld dep p) m0.arrival)
    {ps : PeerSyncState ℝ}
    (hgood : GoodHalfWin dep p knobs peer ps.prev2
      ∧ GoodHalfWin dep p knobs peer ps.prev1
      ∧ GoodHalfWin dep p knobs peer ps.cur)
    (hcov : PeerSyncCov dep lookahead c knobs p la peer n ps) :
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let rh := (w.clock peer).read
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let res := updatePeerSync knobs tp.syncSlopeCap (rs m0.arrival)
      (rs s₁) (rh a₂) (rh s₃) (rs m0.reached) ps
    PeerSyncCov dep lookahead c knobs p la peer (n + 1) res.1
    ∧ ∀ e, res.2 = some e → EdgeWinCov dep lookahead c knobs p la peer e := by
  intro w rs rh tp
  set σ := unifiedTightSolution dep lookahead c knobs
  change (σ.states w la n).inFlight[idx]? = some m0 at hget
  unfold updatePeerSync; dsimp only
  set now := rs m0.arrival
  set t1 := rs s₁
  set t2 := rh a₂
  set t3 := rh s₃
  set t4 := rs m0.reached
  set replyLag := sSub t3 t2
  set fwd := sSub t2 t1
  set bwd := sSub t4 t3
  set rtt := sAdd fwd bwd
  set maxRtt := sMul (sQ 2 1) knobs.maxLat
  have hS_pos : 0 < knobs.syncWin := hk.syncWin_pos
  have hev_n : σ.eventTime w la n = m0.arrival := by
    unfold CodedSolution.eventTime
    rw [he]; simp only [State.key, hget, Option.map_some, Option.getD_some]
  have hdue_n : ∀ {t_c : Time}, (σ.states w la n).toState.DueFrom w t_c → t_c ≤ m0.arrival := by
    intro t_c htc
    have h1 := dueFrom_le_of_mem_due' htc (earliest_spec _ _ _ he).1
    simpa only [State.key, hget, Option.map_some, Option.getD_some] using h1
  have hsp_sym : PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
      = 1 - PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer := by
    have h := baseSplit_add_symm_sc (extractHyper p.1) (extractDyn p.2) dep.sender peer; linarith
  have hbr_sym : PathSample.baseRtt (extractHyper p.1) peer dep.sender
      = PathSample.baseRtt (extractHyper p.1) dep.sender peer :=
    baseRtt_symm_sc (extractHyper p.1) peer dep.sender
  obtain ⟨hp2c, hp1c, hcc, hcur_due, hp1_rel, hp2_rel, hno_cur, hcur_only, hp1_only⟩ := hcov
  by_cases hbad : (AlgScalar.lt replyLag s0 || AlgScalar.lt knobs.maxReplyLag replyLag
      || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
      || AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1)
      || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt) = true
  · -- Invalid pong at step `n`: `ValidPongAt` cannot hold at step `n`, so `k < n + 1 → k < n`!
    rw [ite_eq_left hbad]
    have hnot_val : ∀ t_ev' s₁' a₂' s₃' a₄',
        ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁' a₂' s₃' a₄' := by
      intro t_ev' s₁' a₂' s₃' a₄' hv
      obtain ⟨idx', m', he', hget', _, _, harr', hreach', hmsg', _, _, _, _,
        hl0, hlm, ht14', ht4n', hnt1', hr0', hrm'⟩ := hv
      rw [he] at he'; injection he' with hdu; injection hdu with hidx; subst hidx
      rw [hget] at hget'; injection hget' with hm'; subst hm'
      rw [hmsg] at hmsg'; injection hmsg' with h1' h2' h3'
      have h1e : ((unifiedWorld dep p).clock dep.sender).read s₁' = t1 := h1'.symm
      have h2e : ((unifiedWorld dep p).clock peer).read a₂' = t2 := h2'.symm
      have h3e : ((unifiedWorld dep p).clock peer).read s₃' = t3 := h3'.symm
      have h4e : ((unifiedWorld dep p).clock dep.sender).read a₄' = t4 := hreach' ▸ rfl
      have hne : ((unifiedWorld dep p).clock dep.sender).read t_ev' = now := harr' ▸ rfl
      rw [h2e, h3e] at hl0 hlm
      rw [h1e, h4e] at ht14'
      rw [h4e, hne] at ht4n'
      rw [h1e, hne] at hnt1'
      rw [h1e, h2e, h3e, h4e] at hr0' hrm'
      have hf : (AlgScalar.lt replyLag s0 || AlgScalar.lt knobs.maxReplyLag replyLag
          || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
          || AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1)
          || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt) = false := by
        simp only [Bool.or_eq_false_iff]
        dsimp only [replyLag, fwd, bwd, rtt, maxRtt]
        refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact decide_eq_false (not_lt.mpr (by change (0 : ℝ) ≤ t3 - t2; linarith only [hl0]))
        · exact decide_eq_false (not_lt.mpr (by change t3 - t2 ≤ knobs.maxReplyLag; linarith only [hlm]))
        · exact decide_eq_false (not_lt.mpr (by change t1 ≤ t4; linarith only [ht14']))
        · exact decide_eq_false (not_lt.mpr (by change t4 ≤ now; linarith only [ht4n']))
        · exact decide_eq_false (not_lt.mpr (by
            change now - t1 ≤ ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * knobs.syncWin
            norm_num; linarith only [hnt1']))
        · exact decide_eq_false (not_lt.mpr (by change (0 : ℝ) ≤ (t2 - t1) + (t4 - t3); linarith only [hr0']))
        · exact decide_eq_false (not_lt.mpr (by
            change (t2 - t1) + (t4 - t3) ≤ ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * knobs.maxLat
            norm_num; linarith only [hrm']))
      rw [hf] at hbad; cases hbad
    have hhw_adv : ∀ hw, HalfWinCov dep lookahead c knobs p la peer n hw →
        HalfWinCov dep lookahead c knobs p la peer (n + 1) hw := fun hw hhw hobs => by
      obtain ⟨hb, hf1, hf2, hb1, hb2, hcov_k⟩ := hhw hobs
      refine ⟨hb, hf1, hf2, hb1, hb2, fun k hk t_ev' s₁' a₂' s₃' a₄' hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hcov_k k hlt t_ev' s₁' a₂' s₃' a₄' hv
      · exact False.elim (hnot_val t_ev' s₁' a₂' s₃' a₄' hv)
    refine ⟨⟨hhw_adv _ hp2c, hhw_adv _ hp1c, hhw_adv _ hcc,
      fun hobs => by
        obtain ⟨⟨t_c, htc, hd⟩, hlt_c⟩ := hcur_due hobs
        refine ⟨⟨t_c, htc, dueFrom_mono_time' (hdue_n hd) hdue_next⟩,
          fun k hk t_ev' s₁' a₂' s₃' a₄' hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hlt_c k hlt t_ev' s₁' a₂' s₃' a₄' hv
        · exact False.elim (hnot_val t_ev' s₁' a₂' s₃' a₄' hv),
      fun hobs => by
        obtain ⟨hc, hle, hgap⟩ := hp1_rel hobs
        refine ⟨hc, hle, fun k hk t_ev' s₁' a₂' s₃' a₄' hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hgap k hlt t_ev' s₁' a₂' s₃' a₄' hv
        · exact fun _ _ => hnot_val t_ev' s₁' a₂' s₃' a₄' hv,
      hp2_rel,
      fun hc k hk t_ev' s₁' a₂' s₃' a₄' hv => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hno_cur hc k hlt t_ev' s₁' a₂' s₃' a₄' hv
        · exact hnot_val t_ev' s₁' a₂' s₃' a₄' hv,
      fun hc hp1 k hk t_ev' s₁' a₂' s₃' a₄' hv => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hcur_only hc hp1 k hlt t_ev' s₁' a₂' s₃' a₄' hv
        · exact False.elim (hnot_val t_ev' s₁' a₂' s₃' a₄' hv),
      fun hp1 hp2 k hk t_ev' s₁' a₂' s₃' a₄' hv => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hp1_only hp1 hp2 k hlt t_ev' s₁' a₂' s₃' a₄' hv
        · exact False.elim (hnot_val t_ev' s₁' a₂' s₃' a₄' hv)⟩,
      fun _ h => by cases h⟩
  · -- Valid pong at step `n`!
    have hbf : (AlgScalar.lt replyLag s0 || AlgScalar.lt knobs.maxReplyLag replyLag
        || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
        || AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1)
        || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt) = false := Bool.eq_false_iff.mpr hbad
    rw [ite_eq_right hbad]
    simp only [Bool.or_eq_false_iff] at hbf
    obtain ⟨⟨⟨⟨⟨⟨hl0', hlm'⟩, ht14'⟩, ht4n'⟩, hnt1'⟩, hr0'⟩, hrm'⟩ := hbf
    have hlm : t3 - t2 ≤ knobs.maxReplyLag := not_lt.mp fun h => by
      have : AlgScalar.lt knobs.maxReplyLag replyLag = true := decide_eq_true h
      rw [this] at hlm'; cases hlm'
    have ht14 : t1 ≤ t4 := not_lt.mp fun h => by
      have : AlgScalar.lt t4 t1 = true := decide_eq_true h; rw [this] at ht14'; cases ht14'
    have ht4now : t4 ≤ now := not_lt.mp fun h => by
      have : AlgScalar.lt now t4 = true := decide_eq_true h; rw [this] at ht4n'; cases ht4n'
    have hnow_t1 : now - t1 ≤ (1 / 4) * knobs.syncWin := by
      have h1 : now - t1 ≤ ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * knobs.syncWin := not_lt.mp fun h => by
        have : AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1) = true := decide_eq_true h
        rw [this] at hnt1'; cases hnt1'
      norm_num at h1; linarith
    have hr0 : 0 ≤ rtt := not_lt.mp fun h => by
      have : AlgScalar.lt rtt (s0 : ℝ) = true := decide_eq_true h; rw [this] at hr0'; cases hr0'
    have hrm : rtt ≤ 2 * knobs.maxLat := by
      have h1 : rtt ≤ ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * knobs.maxLat := not_lt.mp fun h => by
        have : AlgScalar.lt maxRtt rtt = true := decide_eq_true h; rw [this] at hrm'; cases hrm'
      norm_num at h1; linarith
    have hbr_this : Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer
        - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag ≤ rtt :=
      singlePong_baseRtt_le dep p knobs peer h12 h23 h34 hlm
    have hstep_n_eq : ∀ {t_ev' s₁' a₂' s₃' a₄'},
        ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁' a₂' s₃' a₄' →
        rs t_ev' = now ∧ rh a₂' - rs s₁' = fwd ∧ rs a₄' - rh s₃' = bwd
          ∧ (rh a₂' - rs s₁') + (rs a₄' - rh s₃') = rtt := by
      intro t_ev' s₁' a₂' s₃' a₄' hv
      obtain ⟨idx', m', he', hget', _, _, harr', hreach', hmsg', _⟩ := hv
      rw [he] at he'; injection he' with hdu; injection hdu with hidx; subst hidx
      rw [hget] at hget'; injection hget' with hm'; subst hm'
      rw [hmsg] at hmsg'; injection hmsg' with h1' h2' h3'
      have h1e : rs s₁' = t1 := h1'.symm; have h2e : rh a₂' = t2 := h2'.symm
      have h3e : rh s₃' = t3 := h3'.symm; have h4e : rs a₄' = t4 := hreach' ▸ rfl
      have hne : rs t_ev' = now := harr' ▸ rfl
      exact ⟨hne, by rw [h2e, h1e]; rfl, by rw [h4e, h3e]; rfl, by rw [h2e, h1e, h4e, h3e]; rfl⟩
    set freshW : HalfSyncWin ℝ :=
      { hasObs := true, winStart := now, minF := fwd, tMinF := t1,
        minB := bwd, tMinB := t4, minRtt := rtt }
    have hfresh_good : GoodHalfWin dep p knobs peer freshW := fun _ =>
      ⟨le_rfl, hr0, hrm, ⟨s₁, a₂, h12, rfl, rfl⟩, ⟨s₃, m0.reached, h34, rfl, rfl⟩⟩
    have hfresh_cov : HalfWinCov dep lookahead c knobs p la peer (n + 1) freshW := fun _ =>
      ⟨hbr_this, by dsimp only [freshW]; linarith, by dsimp only [freshW]; linarith,
        by dsimp only [freshW]; linarith, by dsimp only [freshW]; linarith,
        fun k hk t_ev' s₁' a₂' s₃' a₄' hv hgt _ => by
          have hle_ev : t_ev' ≤ m0.arrival := by
            rw [← hv.eventTime_eq, ← hev_n]
            exact CodedSolution.eventTime_mono σ w la (Nat.lt_succ_iff.mp hk)
          have hle_rs : rs t_ev' ≤ now := (w.clock dep.sender).strictMono.monotone hle_ev
          dsimp only [freshW] at hgt; linarith⟩
    have hclosed_cov : ∀ hw, HalfWinCov dep lookahead c knobs p la peer n hw →
        (hw.hasObs = true → hw.winStart + (1 / 2) * knobs.syncWin ≤ now) →
        HalfWinCov dep lookahead c knobs p la peer (n + 1) hw := fun hw hhw hbound hobs => by
      obtain ⟨hb, hf1, hf2, hb1, hb2, hcov_k⟩ := hhw hobs
      refine ⟨hb, hf1, hf2, hb1, hb2, fun k hk t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hcov_k k hlt t_ev' s₁' a₂' s₃' a₄' hv hlo hhi
      · have hne := (hstep_n_eq hv).1
        linarith [hbound hobs]
    by_cases hrot : (!ps.cur.hasObs
        || AlgScalar.le (sAdd ps.cur.winStart (sMul (sQ 1 2) knobs.syncWin)) now) = true
    · rw [ite_eq_left hrot]
      have hrot_cases : ps.cur.hasObs = false
          ∨ (ps.cur.hasObs = true ∧ ps.cur.winStart + (1 / 2) * knobs.syncWin ≤ now) := by
        rw [Bool.or_eq_true] at hrot
        rcases hrot with h1 | h2
        · left; cases hc : ps.cur.hasObs
          · rfl
          · rw [hc] at h1; cases h1
        · by_cases hc : ps.cur.hasObs = true
          · right
            have hle : ps.cur.winStart + ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin ≤ now :=
              of_decide_eq_true h2
            exact ⟨hc, by linarith⟩
          · left; exact Bool.eq_false_iff.mpr hc
      have hp1_bound : ps.cur.hasObs = true → ps.cur.winStart + (1 / 2) * knobs.syncWin ≤ now := by
        intro hc
        rcases hrot_cases with hf | ⟨_, hle⟩
        · rw [hc] at hf; cases hf
        · exact hle
      have hp2_bound : ps.prev1.hasObs = true →
          ps.prev1.winStart + (1 / 2) * knobs.syncWin ≤ now := fun hp1 => by
        obtain ⟨hc, hle, _⟩ := hp1_rel hp1
        have hcur_le : ps.cur.winStart ≤ now := by
          obtain ⟨⟨t_c, htc, hd⟩, _⟩ := hcur_due hc
          exact htc ▸ (w.clock dep.sender).strictMono.monotone (hdue_n hd)
        linarith
      have hcov_next : PeerSyncCov dep lookahead c knobs p la peer (n + 1)
          ⟨ps.prev1, ps.cur, freshW⟩ := by
        refine ⟨hclosed_cov _ hp1c hp2_bound, hclosed_cov _ hcc hp1_bound, hfresh_cov,
          fun _ => ⟨⟨m0.arrival, rfl, hdue_next⟩, fun k hk t_ev' s₁' a₂' s₃' a₄' hv => by
            have hle_ev : t_ev' ≤ m0.arrival := by
              rw [← hv.eventTime_eq, ← hev_n]
              exact CodedSolution.eventTime_mono σ w la (Nat.lt_succ_iff.mp hk)
            have hle_rs : rs t_ev' ≤ now := (w.clock dep.sender).strictMono.monotone hle_ev
            dsimp only [freshW]; linarith⟩,
          fun hc => ⟨rfl, hp1_bound hc, fun k hk t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · have hlt_c := (hcur_due hc).2 k hlt t_ev' s₁' a₂' s₃' a₄' hv
              linarith
            · have hne := (hstep_n_eq hv).1; dsimp only [freshW] at hhi; linarith⟩,
          fun hp1 => ⟨(hp1_rel hp1).1, (hp1_rel hp1).2.1⟩,
          fun hf => by simp [freshW] at hf,
          fun _ hc_f k hk t_ev' s₁' a₂' s₃' a₄' hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact False.elim (hno_cur hc_f k hlt t_ev' s₁' a₂' s₃' a₄' hv)
            · have hne : ((unifiedWorld dep p).clock dep.sender).read t_ev' = now := (hstep_n_eq hv).1
              dsimp only [freshW]; rw [hne]; exact ⟨le_rfl, by linarith⟩,
          fun hc hp1_f k hk t_ev' s₁' a₂' s₃' a₄' hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl (hcur_only hc hp1_f k hlt t_ev' s₁' a₂' s₃' a₄' hv)
            · have hne : ((unifiedWorld dep p).clock dep.sender).read t_ev' = now := (hstep_n_eq hv).1
              dsimp only [freshW]; rw [hne]
              exact Or.inr ⟨le_rfl, by linarith⟩⟩
      exact ⟨hcov_next, fun e he => by
        injection he with heq; subst heq
        exact updatePeerSync_mkEdge_winCov dep lookahead c hk p la peer n hev_n
          ht14 ht4now hnow_t1 ps.prev1 ps.cur freshW freshW rfl rfl rfl
          hgood.2.2 hfresh_good hfresh_good hfresh_cov hcov_next hp1_bound
          (fun hc => (hcov_next.2.2.2.2.1 hc).2.2) le_rfl (by linarith only [hS_pos])⟩
    · -- `rotate = false`: update `ps.cur` in place!
      have hrf : (!ps.cur.hasObs
            || AlgScalar.le (sAdd ps.cur.winStart (sMul (sQ 1 2) knobs.syncWin)) now) = false :=
        Bool.eq_false_iff.mpr hrot
      rw [ite_eq_right hrot]
      clear hbad hrot
      rw [Bool.or_eq_false_iff] at hrf
      have hcur_obs : ps.cur.hasObs = true := by
        cases h : ps.cur.hasObs
        · rw [h] at hrf; cases hrf.1
        · rfl
      have hnow_lt : now < ps.cur.winStart + (1 / 2) * knobs.syncWin := by
        have h1 : now < ps.cur.winStart + ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
          not_le.mp fun hle => by
            have : AlgScalar.le (sAdd ps.cur.winStart (sMul (sQ 1 2) knobs.syncWin)) now = true :=
              decide_eq_true hle
            rw [this] at hrf; cases hrf.2
        norm_num at h1; linarith only [h1]
      obtain ⟨⟨t_c, htc_read, htc_due⟩, hcur_lt⟩ := hcur_due hcur_obs
      have hcur_le_now : ps.cur.winStart ≤ now :=
        htc_read ▸ (w.clock dep.sender).strictMono.monotone (hdue_n htc_due)
      have hp1_bound : ps.prev1.hasObs = true →
          ps.prev1.winStart + (1 / 2) * knobs.syncWin ≤ now := fun hp1 =>
        (hp1_rel hp1).2.1.trans hcur_le_now
      have hp2_bound : ps.prev2.hasObs = true →
          ps.prev2.winStart + (1 / 2) * knobs.syncWin ≤ now := fun hp2 => by
        obtain ⟨hp1, h21⟩ := hp2_rel hp2
        exact h21.trans ((hp1_bound hp1).trans' (by linarith only [hS_pos]))
      let c0 := ps.cur
      let fp : ℝ × ℝ := if AlgScalar.lt fwd c0.minF then (fwd, t1) else (c0.minF, c0.tMinF)
      let bp : ℝ × ℝ := if AlgScalar.lt bwd c0.minB then (bwd, t4) else (c0.minB, c0.tMinB)
      let nr : ℝ := sMin c0.minRtt rtt
      let c1 : HalfSyncWin ℝ :=
        { c0 with minF := fp.1, tMinF := fp.2, minB := bp.1, tMinB := bp.2, minRtt := nr }
      have hnf_le : fp.1 ≤ c0.minF ∧ fp.1 ≤ fwd := by
        dsimp only [fp]; split_ifs with h
        · exact ⟨(of_decide_eq_true h).le, le_rfl⟩
        · exact ⟨le_rfl, not_lt.mp fun hlt => h (decide_eq_true hlt)⟩
      have hnb_le : bp.1 ≤ c0.minB ∧ bp.1 ≤ bwd := by
        dsimp only [bp]; split_ifs with h
        · exact ⟨(of_decide_eq_true h).le, le_rfl⟩
        · exact ⟨le_rfl, not_lt.mp fun hlt => h (decide_eq_true hlt)⟩
      have hc1_good : GoodHalfWin dep p knobs peer c1 := fun _ => by
        obtain ⟨hsum, hr0', hrM', hF, hB⟩ := hgood.2.2 hcur_obs
        have hnr_eq : nr = min c0.minRtt rtt := rfl
        have hrtt_eq : rtt = fwd + bwd := rfl
        dsimp only [c1]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hnr_eq]; exact le_min (by linarith only [hnf_le.1, hnb_le.1, hsum])
            (by linarith only [hnf_le.2, hnb_le.2, hrtt_eq])
        · rw [hnr_eq]; exact le_min hr0' hr0
        · rw [hnr_eq]; exact (min_le_right _ _).trans hrm
        · dsimp only [fp]; split_ifs
          · exact ⟨s₁, a₂, h12, rfl, rfl⟩
          · exact hF
        · dsimp only [bp]; split_ifs
          · exact ⟨s₃, m0.reached, h34, rfl, rfl⟩
          · exact hB
      have hc1_cov : HalfWinCov dep lookahead c knobs p la peer (n + 1) c1 := fun _ => by
        obtain ⟨hbr0, hf10, hf20, hb10, hb20, hcov0⟩ := hcc hcur_obs
        have hnr_eq : nr = min c0.minRtt rtt := rfl
        refine ⟨by dsimp only [c1]; rw [hnr_eq]; exact le_min hbr0 hbr_this,
          by dsimp only [c1, fp]; split_ifs <;> linarith only [hf10, hnow_t1, hcur_le_now],
          by dsimp only [c1, fp]; split_ifs <;> linarith only [hf20, ht14, ht4now, hnow_lt],
          by dsimp only [c1, bp]; split_ifs <;> linarith only [hb10, ht14, hnow_t1, hcur_le_now],
          by dsimp only [c1, bp]; split_ifs <;> linarith only [hb20, ht4now, hnow_lt],
          fun k hk t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · obtain ⟨h1, h2, h3⟩ := hcov0 k hlt t_ev' s₁' a₂' s₃' a₄' hv hlo hhi
          dsimp only [c1]
          exact ⟨hnf_le.1.trans h1, hnb_le.1.trans h2, (min_le_left _ _).trans h3⟩
        · obtain ⟨_, hfe, hbe, hre⟩ := hstep_n_eq hv
          dsimp only [c1]
          exact ⟨hfe ▸ hnf_le.2, hbe ▸ hnb_le.2, hre ▸ min_le_right _ _⟩
      have hcov_next : PeerSyncCov dep lookahead c knobs p la peer (n + 1)
          ⟨ps.prev2, ps.prev1, c1⟩ := by
        refine ⟨hclosed_cov _ hp2c hp2_bound, hclosed_cov _ hp1c hp1_bound, hc1_cov,
          fun _ => ⟨⟨t_c, htc_read, dueFrom_mono_time' (hdue_n htc_due) hdue_next⟩,
            fun k hk t_ev' s₁' a₂' s₃' a₄' hv => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · exact hcur_lt k hlt t_ev' s₁' a₂' s₃' a₄' hv
              · have hne : ((unifiedWorld dep p).clock dep.sender).read t_ev' = now := (hstep_n_eq hv).1
                rw [hne]; exact hnow_lt⟩,
          fun hp1 => ⟨hcur_obs, (hp1_rel hp1).2.1, fun k hk t_ev' s₁' a₂' s₃' a₄' hv hlo hhi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact (hp1_rel hp1).2.2 k hlt t_ev' s₁' a₂' s₃' a₄' hv hlo hhi
            · have hne := (hstep_n_eq hv).1; dsimp only [c1] at hhi; linarith only [hne, hcur_le_now, hhi]⟩,
          hp2_rel,
          fun hf => (by change ps.cur.hasObs = false at hf; rw [hcur_obs] at hf; cases hf),
          fun _ hp1_f k hk t_ev' s₁' a₂' s₃' a₄' hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact hcur_only hcur_obs hp1_f k hlt t_ev' s₁' a₂' s₃' a₄' hv
            · have hne : ((unifiedWorld dep p).clock dep.sender).read t_ev' = now := (hstep_n_eq hv).1
              rw [hne]; exact ⟨hcur_le_now, hnow_lt⟩,
          fun hp1 hp2_f k hk t_ev' s₁' a₂' s₃' a₄' hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact hp1_only hp1 hp2_f k hlt t_ev' s₁' a₂' s₃' a₄' hv
            · have hne : ((unifiedWorld dep p).clock dep.sender).read t_ev' = now := (hstep_n_eq hv).1
              rw [hne]; exact Or.inr ⟨hcur_le_now, hnow_lt⟩⟩
      exact ⟨hcov_next, fun e he => by
        injection he with heq; subst heq
        exact updatePeerSync_mkEdge_winCov dep lookahead c hk p la peer n hev_n
          ht14 ht4now hnow_t1 ps.prev2 ps.prev1 c1 freshW rfl rfl rfl
          hgood.2.1 hc1_good hfresh_good hfresh_cov hcov_next hp1_bound
          (fun hp1 => (hcov_next.2.2.2.2.1 hp1).2.2) hcur_le_now hnow_lt⟩

/-- Lightweight 4-field inductive run invariant (`TightSyncWinInv`) layering closed half-window
coverage and single-pong `baseRtt ≤ syncBaseRttGate` on top of `TightSyncInv`. -/
structure TightSyncWinInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  peerSync_cov :
    ∀ peer, PeerSyncCov dep lookahead c knobs p la peer n
      (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).peerSync
        peer PeerSyncState.empty)
  edges_cov :
    ∀ peer e,
      lookupEdge (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).edges
        peer = some e →
      EdgeWinCov dep lookahead c knobs p la peer e
  inFlight_sync_cov :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      (∀ info, m.contents.1 = .sync info →
        SyncInfoWinCov dep lookahead c knobs p la m.destination info)
      ∧ (∀ seq first capR tgt fr info, m.contents.1 = .audio seq first capR tgt fr info →
        SyncInfoWinCov dep lookahead c knobs p la m.destination info)
  remote_sync_cov :
    ∀ h info, h ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).sync = some info →
      SyncInfoWinCov dep lookahead c knobs p la h info

/-- Helper: advance `PeerSyncCov` from step `n` to `n + 1` when step `n` is NOT a valid pong
arrival from `peer` to `dep.sender`, and `DueFrom` advances via `t_ev`. -/
private theorem peerSyncCov_step_noPong (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (peer : H) (n : ℕ)
    {t_ev : Time} {ps : PeerSyncState ℝ}
    (hdue_n : ∀ {t_c : Time},
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
          n).toState.DueFrom (unifiedWorld dep p) t_c → t_c ≤ t_ev)
    (hdue_next : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
        (n + 1)).toState.DueFrom (unifiedWorld dep p) t_ev)
    (hno : ∀ t_ev' s₁ a₂ s₃ a₄,
      ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁ a₂ s₃ a₄)
    (hcov : PeerSyncCov dep lookahead c knobs p la peer n ps) :
    PeerSyncCov dep lookahead c knobs p la peer (n + 1) ps := by
  obtain ⟨hp2, hp1, hc, hcd, hp1r, hp2r, hnoc, hco, hp1o⟩ := hcov
  have hhw : ∀ hw, HalfWinCov dep lookahead c knobs p la peer n hw →
      HalfWinCov dep lookahead c knobs p la peer (n + 1) hw := fun hw h hobs => by
    obtain ⟨a, b, c1, d, e, hk⟩ := h hobs
    refine ⟨a, b, c1, d, e, fun k hk' t_ev' s₁ a₂ s₃ a₄ hv => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
    · exact hk k hlt t_ev' s₁ a₂ s₃ a₄ hv
    · exact False.elim (hno t_ev' s₁ a₂ s₃ a₄ hv)
  refine ⟨hhw _ hp2, hhw _ hp1, hhw _ hc,
    fun hobs => by
      obtain ⟨⟨t_c, htc, hd⟩, hlt_c⟩ := hcd hobs
      refine ⟨⟨t_c, htc, dueFrom_mono_time' (hdue_n hd) hdue_next⟩,
        fun k hk' t_ev' s₁ a₂ s₃ a₄ hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
      · exact hlt_c k hlt t_ev' s₁ a₂ s₃ a₄ hv
      · exact False.elim (hno t_ev' s₁ a₂ s₃ a₄ hv),
    fun hobs => by
      obtain ⟨h1, h2, h3⟩ := hp1r hobs
      refine ⟨h1, h2, fun k hk' t_ev' s₁ a₂ s₃ a₄ hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
      · exact h3 k hlt t_ev' s₁ a₂ s₃ a₄ hv
      · exact fun _ _ => hno t_ev' s₁ a₂ s₃ a₄ hv,
    hp2r,
    fun hf k hk' t_ev' s₁ a₂ s₃ a₄ hv => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
      · exact hnoc hf k hlt t_ev' s₁ a₂ s₃ a₄ hv
      · exact hno t_ev' s₁ a₂ s₃ a₄ hv,
    fun h1 h2 k hk' t_ev' s₁ a₂ s₃ a₄ hv => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
      · exact hco h1 h2 k hlt t_ev' s₁ a₂ s₃ a₄ hv
      · exact False.elim (hno t_ev' s₁ a₂ s₃ a₄ hv),
    fun h1 h2 k hk' t_ev' s₁ a₂ s₃ a₄ hv => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
      · exact hp1o h1 h2 k hlt t_ev' s₁ a₂ s₃ a₄ hv
      · exact False.elim (hno t_ev' s₁ a₂ s₃ a₄ hv)⟩

/-- Helper: advance `TightSyncWinInv` across a no-op step (`σ.states w la (n + 1) = σ.states w la n`)
when no valid pong is delivered at step `n`. -/
private theorem tightSyncWinInv_of_states_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (ih : TightSyncWinInv dep lookahead c knobs p la n)
    (hsame : (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la (n + 1)
      = (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n)
    (hno : ∀ peer t_ev' s₁ a₂ s₃ a₄,
      ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁ a₂ s₃ a₄) :
    TightSyncWinInv dep lookahead c knobs p la (n + 1) := by
  have hst : ∀ h', tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h' (n + 1)
      = tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h' n := fun h' => by
    unfold tightHostStateAt; rw [hsame]
  refine
    { peerSync_cov := fun peer => by
        rw [hst dep.sender]
        obtain ⟨hp2, hp1, hc, hcd, hp1r, hp2r, hnoc, hco, hp1o⟩ := ih.peerSync_cov peer
        have hhw : ∀ hw, HalfWinCov dep lookahead c knobs p la peer n hw →
            HalfWinCov dep lookahead c knobs p la peer (n + 1) hw := fun hw h hobs => by
          obtain ⟨a, b, c1, d, e, hk'⟩ := h hobs
          refine ⟨a, b, c1, d, e, fun k hlt t_ev' s₁ a₂ s₃ a₄ hv => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact hk' k h1 t_ev' s₁ a₂ s₃ a₄ hv
          · exact False.elim (hno peer t_ev' s₁ a₂ s₃ a₄ hv)
        refine ⟨hhw _ hp2, hhw _ hp1, hhw _ hc,
          fun hobs => by
            obtain ⟨⟨t_c, htc, hd⟩, hlt_c⟩ := hcd hobs
            refine ⟨⟨t_c, htc, by rwa [hsame]⟩, fun k hlt t_ev' s₁ a₂ s₃ a₄ hv => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
            · exact hlt_c k h1 t_ev' s₁ a₂ s₃ a₄ hv
            · exact False.elim (hno peer t_ev' s₁ a₂ s₃ a₄ hv),
          fun hobs => by
            obtain ⟨h1, h2, h3⟩ := hp1r hobs
            refine ⟨h1, h2, fun k hlt t_ev' s₁ a₂ s₃ a₄ hv => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1' | rfl
            · exact h3 k h1' t_ev' s₁ a₂ s₃ a₄ hv
            · exact fun _ _ => hno peer t_ev' s₁ a₂ s₃ a₄ hv,
          hp2r,
          fun hf k hlt t_ev' s₁ a₂ s₃ a₄ hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
            · exact hnoc hf k h1 t_ev' s₁ a₂ s₃ a₄ hv
            · exact hno peer t_ev' s₁ a₂ s₃ a₄ hv,
          fun h1 h2 k hlt t_ev' s₁ a₂ s₃ a₄ hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1' | rfl
            · exact hco h1 h2 k h1' t_ev' s₁ a₂ s₃ a₄ hv
            · exact False.elim (hno peer t_ev' s₁ a₂ s₃ a₄ hv),
          fun h1 h2 k hlt t_ev' s₁ a₂ s₃ a₄ hv => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1' | rfl
            · exact hp1o h1 h2 k h1' t_ev' s₁ a₂ s₃ a₄ hv
            · exact False.elim (hno peer t_ev' s₁ a₂ s₃ a₄ hv)⟩
      edges_cov := fun peer ed hlk => by rw [hst dep.sender] at hlk; exact ih.edges_cov peer ed hlk
      inFlight_sync_cov := fun m hm => by rw [hsame] at hm; exact ih.inFlight_sync_cov m hm
      remote_sync_cov := fun h' info hne hsy => by
        rw [hst h'] at hsy; exact ih.remote_sync_cov h' info hne hsy }

/-- Helper: `stepHanded` preserves `peerSync`, `edges`, `sync` and emits only `.audio` with
`SyncInfoWinCov`. -/
private theorem tightSyncWinInv_step_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (n b : ℕ) (ih : TightSyncWinInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.handed b)) :
    TightSyncWinInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set t_ev := w.source.handed b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
  have hnext : σ.states w la (n + 1)
      = { st.handle σ w la dep.sender t_ev obs with handedNext := b + 1 } := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have hkey_eq : (st.toState.key w (.handed b)).1 = t_ev := rfl
  have htime_eq : σ.eventTime w la n = t_ev := by unfold CodedSolution.eventTime; rw [he]; rfl
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
    have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
    rwa [hkey_eq] at h1
  have hdue_n : ∀ {t_c : Time}, (σ.states w la n).toState.DueFrom w t_c → t_c ≤ t_ev := fun htc =>
    dueFrom_le_of_mem_due' htc (earliest_spec _ _ _ he).1
  have hsync_inv := tightSyncInv_run dep lookahead c hk p la n
  have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = dep.sender then
          (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hnext]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h' t_ev obs st rfl
  have hps_ed : (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).peerSync
        = (tightHostStateAt dep lookahead c knobs w la dep.sender n).peerSync
      ∧ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges
        = (tightHostStateAt dep lookahead c knobs w la dep.sender n).edges := by
    rw [hviews_eq dep.sender, ite_eq_left rfl]
    unfold stepHost stepHanded; dsimp only [obs, toAlgObs]; exact ⟨rfl, rfl⟩
  have hno : ∀ peer t_ev' s₁ a₂ s₃ a₄,
      ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁ a₂ s₃ a₄ := by
    intro peer t_ev' s₁ a₂ s₃ a₄ ⟨idx, _, he', _⟩; rw [he] at he'; cases he'
  refine
    { peerSync_cov := fun peer => by
        rw [hps_ed.1]; exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n
          hdue_n hdue_step (hno peer) (ih.peerSync_cov peer)
      edges_cov := fun peer ed hlk => by rw [hps_ed.2] at hlk; exact ih.edges_cov peer ed hlk
      inFlight_sync_cov := fun m hm => by
        rw [hnext] at hm
        rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n dep.sender t_ev obs st
            rfl hm with hold | ⟨dst, msg, sym?, hsm, _, hd, hmc, _, _⟩
        · exact ih.inFlight_sync_cov m hold
        · have hmc' : m.contents.1 = msg := congrArg Prod.fst hmc
          have hcand := gateOutbound_mem' hsm
          dsimp only [stepHost, obs, toAlgObs] at hcand
          have hc0 : (stepHanded cfg tp dep.sender
              (tightHostStateAt dep lookahead c knobs w la dep.sender n)
              ((w.clock dep.sender).read t_ev)
              ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)).ctrl
              = [] := rfl
          rw [hc0, List.map_nil, List.append_nil, ite_eq_left (show dep.sender = cfg.sender from rfl),
            List.mem_map] at hcand
          obtain ⟨a, ha_mem, ha_eq⟩ := hcand
          injection ha_eq with hd' hrest; injection hrest with hm' _
          subst hd'; subst hm'
          obtain ⟨stTmp, hedges, seq, first, capR, tgt, fr, hmsg_eq⟩ :=
            stepHanded_audio_mem_win cfg tp dep.sender _ _ _ _ ha_mem
          refine ⟨fun info' hi => ?_, fun seq' first' capR' tgt' fr' info' hi => ?_⟩
          · rw [hmc', hmsg_eq] at hi; cases hi
          · rw [hmc', hmsg_eq] at hi; injection hi with _ _ _ _ _ hinf; subst hinf
            rw [hd]
            exact syncInfoFor_winCov dep lookahead c hk p la stTmp a.1 (tNow := t_ev) rfl fun ed hlk => by
              rw [hedges] at hlk
              obtain ⟨_, t_e, hte_r, hte_d⟩ := hsync_inv.edges_good a.1 ed hlk
              exact ⟨ih.edges_cov a.1 ed hlk,
                hte_r ▸ (w.clock dep.sender).strictMono.monotone (hdue_n hte_d)⟩
      remote_sync_cov := fun h' info hne hsy => by
        rw [hviews_eq h', ite_eq_right hne] at hsy; exact ih.remote_sync_cov h' info hne hsy }
where
  stepHanded_audio_mem_win (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
      (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ)
      {a : H × AlgMsg H R ℝ × ℕ × ℕ}
      (ha : a ∈ (stepHanded cfg tp h st now frames rep).audio) :
      ∃ stTmp, stTmp.edges = st.edges ∧ ∃ seq first capR tgt fr,
        a.2.1 = AlgMsg.audio seq first capR tgt fr (syncInfoFor tp stTmp a.1 now) := by
    unfold stepHanded at ha; dsimp only at ha
    rw [List.mem_flatMap] at ha
    obtain ⟨dst, _, ha⟩ := ha
    by_cases hloss : frames.isEmpty = true
    · simp only [hloss, ↓reduceIte] at ha; cases ha
    · simp only [hloss] at ha
      rcases List.mem_cons.mp ha with rfl | hpar
      · refine ⟨_, ?_, _, _, _, _, _, rfl⟩; rfl
      · cases hslot : pacedParitySlot tp.fecK (min tp.fecParities (assocGet st.fecPar dst 0))
            st.capCount with
        | none => simp [hslot] at hpar
        | some j =>
            simp only [hslot] at hpar
            by_cases hok : ((List.range tp.fecK).all fun m =>
                st.cache.any fun e => e.1 == (st.capCount / tp.fecK - 1) * tp.fecK + m) = true
            · simp only [hok, ↓reduceIte, List.mem_singleton] at hpar
              subst hpar; refine ⟨_, ?_, _, _, _, _, _, rfl⟩; rfl
            · simp only [hok] at hpar; cases hpar

/-- Helper: `stepAsked` preserves `TightSyncWinInv` (emits no messages and touches none of
`peerSync`, `edges`, `sync`). -/
private theorem tightSyncWinInv_step_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    (n : ℕ) (r : Fin R) (b : ℕ) (ih : TightSyncWinInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.asked r b)) :
    TightSyncWinInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set h := dep.host r
  set t_ev := (w.speaker r).asked b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hnext : σ.states w la (n + 1)
      = { st.handle σ w la h t_ev obs with askedNext := Function.update st.askedNext r (b + 1) } := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have hkey_eq : (st.toState.key w (.asked r b)).1 = t_ev := rfl
  have htime_eq : σ.eventTime w la n = t_ev := by unfold CodedSolution.eventTime; rw [he]; rfl
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
    have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
    rwa [hkey_eq] at h1
  have hdue_n : ∀ {t_c : Time}, (σ.states w la n).toState.DueFrom w t_c → t_c ≤ t_ev := fun htc =>
    dueFrom_le_of_mem_due' htc (earliest_spec _ _ _ he).1
  have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hnext]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st rfl
  have hsame_f : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
        = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
        = (tightHostStateAt dep lookahead c knobs w la h' n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
        = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
    rw [hviews_eq h']; by_cases hEq : h' = h
    · subst hEq; rw [ite_eq_left rfl]; unfold stepHost stepAsked; dsimp only [obs, toAlgObs]
      exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
  have hno : ∀ peer t_ev' s₁ a₂ s₃ a₄,
      ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁ a₂ s₃ a₄ := by
    intro peer t_ev' s₁ a₂ s₃ a₄ ⟨idx, _, he', _⟩; rw [he] at he'; cases he'
  refine
    { peerSync_cov := fun peer => by
        rw [(hsame_f dep.sender).1]; exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n
          hdue_n hdue_step (hno peer) (ih.peerSync_cov peer)
      edges_cov := fun peer ed hlk => by
        rw [(hsame_f dep.sender).2.1] at hlk; exact ih.edges_cov peer ed hlk
      inFlight_sync_cov := fun m hm => by
        rw [hnext] at hm
        rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n h t_ev obs st
            rfl hm with hold | ⟨_, _, _, hsm, _, _, _, _, _⟩
        · exact ih.inFlight_sync_cov m hold
        · have hcand := gateOutbound_mem' hsm
          dsimp only [stepHost, obs, toAlgObs, stepAsked] at hcand
          simp only [List.map_nil, List.append_nil] at hcand
          split_ifs at hcand <;> cases hcand
      remote_sync_cov := fun h' info hne hsy => by
        rw [(hsame_f h').2.2] at hsy; exact ih.remote_sync_cov h' info hne hsy }

/-- Helper: `stepTimer` preserves `TightSyncWinInv`. -/
private theorem tightSyncWinInv_step_timer (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (n idx : ℕ) (ih : TightSyncWinInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.timer idx)) :
    TightSyncWinInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hget : st.timers[idx]? with
  | none =>
      have hsame : σ.states w la (n + 1) = st := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]
      exact tightSyncWinInv_of_states_eq dep lookahead c knobs p la n ih hsame
        fun _ _ _ _ _ _ ⟨_, _, he', _⟩ => by rw [he] at he'; cases he'
  | some tm =>
      set h := tm.host
      set t_ev := tm.time
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .timer
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
      have hnext : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hkey_eq : (st.toState.key w (.timer idx)).1 = t_ev := by
        simp [State.key, hget, t_ev]
      have htime_eq : σ.eventTime w la n = t_ev := by
        unfold CodedSolution.eventTime; rw [he]; exact hkey_eq
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
        have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
        rwa [hkey_eq] at h1
      have hdue_n : ∀ {t_c : Time}, (σ.states w la n).toState.DueFrom w t_c → t_c ≤ t_ev := fun htc => by
        have h1 := dueFrom_le_of_mem_due' htc (earliest_spec _ _ _ he).1
        rw [show (σ.states w la n) = st from rfl] at h1
        simpa only [State.key, hget, Option.map_some, Option.getD_some] using h1
      have hsync_inv := tightSyncInv_run dep lookahead c hk p la n
      have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hnext]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hsame_f : ∀ h',
          (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
            = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
            = (tightHostStateAt dep lookahead c knobs w la h' n).edges
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
            = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
        rw [hviews_eq h']; by_cases hEq : h' = h
        · subst hEq; rw [ite_eq_left rfl]; unfold stepHost stepTimer; dsimp only [obs, toAlgObs]
          split_ifs <;> exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
      have hno : ∀ peer t_ev' s₁ a₂ s₃ a₄,
          ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁ a₂ s₃ a₄ := by
        intro peer t_ev' s₁ a₂ s₃ a₄ ⟨idx', _, he', _⟩; rw [he] at he'; cases he'
      refine
        { peerSync_cov := fun peer => by
            rw [(hsame_f dep.sender).1]; exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n
              hdue_n hdue_step (hno peer) (ih.peerSync_cov peer)
          edges_cov := fun peer ed hlk => by
            rw [(hsame_f dep.sender).2.1] at hlk; exact ih.edges_cov peer ed hlk
          inFlight_sync_cov := fun m hm => by
            rw [hnext] at hm
            rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n h t_ev obs st0
                rfl hm with hold | ⟨dst, msg, sym?, hsm, _, hd, hmc, _, _⟩
            · exact ih.inFlight_sync_cov m hold
            · have hmc' : m.contents.1 = msg := congrArg Prod.fst hmc
              have hcand := gateOutbound_mem' hsm
              dsimp only [stepHost, obs, toAlgObs] at hcand
              have ha0 : (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                  ((w.clock h).read t_ev)).audio = [] := by
                unfold stepTimer; dsimp only; split_ifs <;> rfl
              rw [ha0] at hcand
              have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                  (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
              rw [h1, List.nil_append, List.mem_map] at hcand
              obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
              injection heq with hd' hrest; injection hrest with hm' _
              subst hd'; subst hm'
              unfold stepTimer at hdm; dsimp only at hdm
              by_cases hs : h = cfg.sender
              · rw [ite_eq_left hs] at hdm; dsimp only at hdm
                simp only [List.mem_append] at hdm
                rcases hdm with (hping | hsync) | hpong
                · rw [List.mem_map] at hping; obtain ⟨_, _, h2⟩ := hping
                  injection h2 with _ hm2; rw [← hm2] at hmc'
                  exact ⟨fun _ hi => (by rw [hmc'] at hi; cases hi),
                    fun _ _ _ _ _ _ hi => (by rw [hmc'] at hi; cases hi)⟩
                · rw [List.mem_map] at hsync; obtain ⟨d0, _, h2⟩ := hsync
                  injection h2 with hd0 hm2; subst hd0; rw [← hm2] at hmc'
                  refine ⟨fun info' hi => ?_, fun _ _ _ _ _ _ hi => (by rw [hmc'] at hi; cases hi)⟩
                  rw [hmc'] at hi; injection hi with hinf; subst hinf; rw [hd]
                  have hs' : h = dep.sender := hs
                  exact syncInfoFor_winCov dep lookahead c hk p la _ d0 (tNow := t_ev) (by rw [hs'])
                    fun ed hlk => by
                      rw [hs'] at hlk ⊢
                      obtain ⟨_, t_e, hte_r, hte_d⟩ := hsync_inv.edges_good d0 ed hlk
                      exact ⟨ih.edges_cov d0 ed hlk,
                        hte_r ▸ (w.clock dep.sender).strictMono.monotone (hdue_n hte_d)⟩
                · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2⟩ := hpong
                  cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
                  | none => simp [hp] at h2
                  | some xy =>
                      simp only [hp, Option.map_some, Option.some.injEq] at h2
                      injection h2 with _ hm2; rw [← hm2] at hmc'
                      exact ⟨fun _ hi => (by rw [hmc'] at hi; cases hi),
                        fun _ _ _ _ _ _ hi => (by rw [hmc'] at hi; cases hi)⟩
              · rw [ite_eq_right hs] at hdm; dsimp only at hdm
                simp only [List.mem_append] at hdm
                rcases hdm with (hping | hfb) | hpong
                · rw [List.mem_map] at hping; obtain ⟨_, _, h2⟩ := hping
                  injection h2 with _ hm2; rw [← hm2] at hmc'
                  exact ⟨fun _ hi => (by rw [hmc'] at hi; cases hi),
                    fun _ _ _ _ _ _ hi => (by rw [hmc'] at hi; cases hi)⟩
                · split_ifs at hfb
                  · cases hfb
                  · rw [List.mem_singleton] at hfb; injection hfb with _ hm2; rw [hm2] at hmc'
                    exact ⟨fun _ hi => (by rw [hmc'] at hi; cases hi),
                      fun _ _ _ _ _ _ hi => (by rw [hmc'] at hi; cases hi)⟩
                · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2⟩ := hpong
                  cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
                  | none => simp [hp] at h2
                  | some xy =>
                      simp only [hp, Option.map_some, Option.some.injEq] at h2
                      injection h2 with _ hm2; rw [← hm2] at hmc'
                      exact ⟨fun _ hi => (by rw [hmc'] at hi; cases hi),
                        fun _ _ _ _ _ _ hi => (by rw [hmc'] at hi; cases hi)⟩
          remote_sync_cov := fun h' info hne hsy => by
            rw [(hsame_f h').2.2] at hsy; exact ih.remote_sync_cov h' info hne hsy }

/-- Helper: `stepReceived` (`arrival`) preserves `TightSyncWinInv`. -/
private theorem tightSyncWinInv_step_arrival (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (n idx : ℕ) (ih : TightSyncWinInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx)) :
    TightSyncWinInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hget : st.inFlight[idx]? with
  | none =>
      have hsame : σ.states w la (n + 1) = st := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]
      exact tightSyncWinInv_of_states_eq dep lookahead c knobs p la n ih hsame
        fun _ _ _ _ _ _ ⟨idx', _, he', hget', _⟩ => by
          rw [he] at he'; injection he' with hd'; injection hd' with hi; subst hi
          rw [hget] at hget'; cases hget'
  | some m0 =>
      set h := m0.destination
      set t_ev := m0.arrival
      set brought := st.brought m0
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
        .received m0.origin m0.contents brought ((w.clock m0.destination).read m0.reached)
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
      have hnext : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by
        simp [State.key, hget, t_ev]
      have htime_eq : σ.eventTime w la n = t_ev := by
        unfold CodedSolution.eventTime; rw [he]; exact hkey_eq
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
        have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
        rwa [hkey_eq] at h1
      have hdue_n : ∀ {t_c : Time}, (σ.states w la n).toState.DueFrom w t_c → t_c ≤ t_ev := fun htc => by
        have h1 := dueFrom_le_of_mem_due' htc (earliest_spec _ _ _ he).1
        rw [show (σ.states w la n) = st from rfl] at h1
        simpa only [State.key, hget, Option.map_some, Option.getD_some] using h1
      have hsync_inv := tightSyncInv_run dep lookahead c hk p la n
      have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hget
      have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hnext]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hinf_step : ∀ m ∈ (σ.states w la (n + 1)).inFlight,
          m ∈ st.inFlight ∨
          ∃ dst msg sym?,
            (dst, msg, sym?) ∈ (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends
            ∧ m.destination = dst ∧ m.contents.1 = msg := by
        intro m hm; rw [hnext] at hm
        rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n h t_ev obs st0
            rfl hm with hold | ⟨dst, msg, sym?, hsm, _, hd, hmc, _, _⟩
        · exact Or.inl (List.mem_of_mem_eraseIdx hold)
        · exact Or.inr ⟨dst, msg, sym?, hsm, hd, congrArg Prod.fst hmc⟩
      have hno_pong_of : ∀ peer, (m0.destination ≠ dep.sender ∨ m0.origin ≠ peer
            ∨ ∀ t1 t2 t3, m0.contents.1 ≠ .pong t1 t2 t3) →
          ∀ t_ev' s₁ a₂ s₃ a₄, ¬ ValidPongAt dep lookahead c knobs p la peer n t_ev' s₁ a₂ s₃ a₄ := by
        intro peer hcond t_ev' s₁ a₂ s₃ a₄ ⟨idx', m', he', hget', ho', hd', _, _, hmsg', _⟩
        rw [he] at he'; injection he' with hdu'; injection hdu' with hi; subst hi
        rw [hget] at hget'; injection hget' with hm; subst hm
        rcases hcond with h1 | h2 | h3
        · exact h1 hd'
        · exact h2 ho'
        · exact h3 _ _ _ hmsg'
      cases hmsg : m0.contents.1 with
      | ping t1 =>
          have hsame : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]; unfold stepHost; dsimp only [obs, toAlgObs]
              rw [hmsg]; unfold stepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
          refine
            { peerSync_cov := fun peer => by
                rw [(hsame dep.sender).1]
                exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                  (hno_pong_of peer (Or.inr (Or.inr fun _ _ _ hc => by rw [hmsg] at hc; cases hc)))
                  (ih.peerSync_cov peer)
              edges_cov := fun peer ed hlk => by
                rw [(hsame dep.sender).2.1] at hlk; exact ih.edges_cov peer ed hlk
              inFlight_sync_cov := fun m hm => by
                rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _⟩
                · exact ih.inFlight_sync_cov m hold
                · have hcand := gateOutbound_mem' hsm
                  dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
                  unfold stepReceived at hcand; dsimp only at hcand
                  simp only [List.map_nil, List.append_nil] at hcand
                  split_ifs at hcand <;> cases hcand
              remote_sync_cov := fun h' info hne hsy => by
                rw [(hsame h').2.2] at hsy; exact ih.remote_sync_cov h' info hne hsy }
      | pong t1 t2 t3 =>
          by_cases hs : h = dep.sender
          · have hdst : m0.destination = dep.sender := hs
            obtain ⟨s₁, a₂, s₃, h12, h23, h34, hra, hr1, hr2, hr3⟩ :=
              hsync_inv.inFlight_pong_good m0 hm0_mem t1 t2 t3 hmsg
            have h12' : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender m0.origin
                * PathSample.baseRtt (extractHyper p.1) dep.sender m0.origin ≤ a₂ := by
              simpa only [hdst] using h12
            have h34' : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) m0.origin dep.sender
                * PathSample.baseRtt (extractHyper p.1) m0.origin dep.sender ≤ m0.reached := by
              simpa only [hdst] using h34
            have hr1' : (w.clock dep.sender).read s₁ = t1 := by simpa only [hdst] using hr1
            have hmsg' : m0.contents.1 = .pong ((w.clock dep.sender).read s₁)
                ((w.clock m0.origin).read a₂) ((w.clock m0.origin).read s₃) := by
              rw [hmsg, hr1', hr2, hr3]
            have hupd := updatePeerSync_winCov dep lookahead c hk p la m0.origin n idx m0
              he hget rfl hdst hmsg' h12' h23 h34' hra hdue_step
              (hsync_inv.peerSync_good m0.origin) (ih.peerSync_cov m0.origin)
            set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
            have hstep_eq : stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩
                = stepHost cfg tp dep.sender stS ⟨(w.clock dep.sender).read t_ev,
                    .received m0.origin (.pong ((w.clock dep.sender).read s₁)
                      ((w.clock m0.origin).read a₂) ((w.clock m0.origin).read s₃))
                      (brought.sort (· ≤ ·)) ((w.clock dep.sender).read m0.reached)⟩ := by
              dsimp only [h, obs, toAlgObs, stS]; rw [hdst, hmsg']
            refine
              { peerSync_cov := fun peer => by
                  rw [hviews_eq dep.sender, ite_eq_left hs.symm, hstep_eq]
                  unfold stepHost stepReceived; dsimp only
                  rw [ite_eq_left (show dep.sender = cfg.sender from rfl)]
                  cases hres2 : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev)
                      ((w.clock dep.sender).read s₁) ((w.clock m0.origin).read a₂)
                      ((w.clock m0.origin).read s₃) ((w.clock dep.sender).read m0.reached)
                      (assocGet stS.peerSync m0.origin PeerSyncState.empty)).2 with
                  | none =>
                      by_cases hpe : peer = m0.origin
                      · subst hpe; rw [assocGet_assocSet_self]; exact hupd.1
                      · rw [assocGet_assocSet_ne _ (Ne.symm hpe)]
                        exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                          (hno_pong_of peer (Or.inr (Or.inl (Ne.symm hpe)))) (ih.peerSync_cov peer)
                  | some eNew =>
                      by_cases hpe : peer = m0.origin
                      · subst hpe; rw [assocGet_assocSet_self]; exact hupd.1
                      · rw [assocGet_assocSet_ne _ (Ne.symm hpe)]
                        exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                          (hno_pong_of peer (Or.inr (Or.inl (Ne.symm hpe)))) (ih.peerSync_cov peer)
                edges_cov := fun peer ed hlk => by
                  rw [hviews_eq dep.sender, ite_eq_left hs.symm, hstep_eq] at hlk
                  unfold stepHost stepReceived at hlk; dsimp only at hlk
                  rw [ite_eq_left (show dep.sender = cfg.sender from rfl)] at hlk
                  cases hres2 : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev)
                      ((w.clock dep.sender).read s₁) ((w.clock m0.origin).read a₂)
                      ((w.clock m0.origin).read s₃) ((w.clock dep.sender).read m0.reached)
                      (assocGet stS.peerSync m0.origin PeerSyncState.empty)).2 with
                  | none => rw [hres2] at hlk; exact ih.edges_cov peer ed hlk
                  | some eNew =>
                      rw [hres2] at hlk; dsimp only at hlk
                      by_cases hpe : peer = m0.origin
                      · subst hpe; rw [lookupEdge_setEdgeEst_self] at hlk
                        injection hlk with heq; subst heq; exact hupd.2 eNew hres2
                      · rw [lookupEdge_setEdgeEst_ne _ (Ne.symm hpe)] at hlk
                        exact ih.edges_cov peer ed hlk
                inFlight_sync_cov := fun m hm => by
                  rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, hd, hmc⟩
                  · exact ih.inFlight_sync_cov m hold
                  · rw [hstep_eq] at hsm
                    have hcand := gateOutbound_mem' hsm
                    dsimp only [stepHost] at hcand; unfold stepReceived at hcand; dsimp only at hcand
                    rw [ite_eq_left (show dep.sender = cfg.sender from rfl)] at hcand
                    cases hres2 : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock dep.sender).read t_ev)
                        ((w.clock dep.sender).read s₁) ((w.clock m0.origin).read a₂)
                        ((w.clock m0.origin).read s₃) ((w.clock dep.sender).read m0.reached)
                        (assocGet stS.peerSync m0.origin PeerSyncState.empty)).2 with
                    | none =>
                        rw [hres2] at hcand
                        rw [ite_eq_left (show dep.sender = cfg.sender from rfl)] at hcand
                        simp at hcand
                    | some eNew =>
                        rw [hres2] at hcand
                        rw [ite_eq_left (show dep.sender = cfg.sender from rfl)] at hcand
                        simp only [List.map_nil, List.nil_append, List.mem_map] at hcand
                        obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
                        injection heq with hd' hrest; injection hrest with hm' _
                        subst hd'; subst hm'
                        have heNew_cov := hupd.2 eNew hres2
                        have heNew_ref : eNew.refTime = (w.clock dep.sender).read t_ev := by
                          have h1 := (updatePeerSync_good dep p tp.syncSlopeCap
                            (tightParams_syncSlopeCap_nonneg dep lookahead c hk) m0.origin h12' h34'
                            rfl rfl rfl rfl (tNow := m0.arrival) rfl
                            (hsync_inv.peerSync_good m0.origin).1 (hsync_inv.peerSync_good m0.origin).2.1
                            (hsync_inv.peerSync_good m0.origin).2.2).2.2.2 eNew hres2
                          exact h1.2
                        have hed_new : ∀ peer ed, lookupEdge (setEdgeEst stS.edges m0.origin eNew) peer
                            = some ed → EdgeWinCov dep lookahead c knobs p la peer ed
                              ∧ ed.refTime ≤ (w.clock dep.sender).read t_ev := fun peer ed hlk => by
                          by_cases hpe : peer = m0.origin
                          · subst hpe; rw [lookupEdge_setEdgeEst_self] at hlk
                            injection hlk with heq'; subst heq'; exact ⟨heNew_cov, heNew_ref.le⟩
                          · rw [lookupEdge_setEdgeEst_ne _ (Ne.symm hpe)] at hlk
                            obtain ⟨_, t_e, hte_r, hte_d⟩ := hsync_inv.edges_good peer ed hlk
                            exact ⟨ih.edges_cov peer ed hlk,
                              hte_r ▸ (w.clock dep.sender).strictMono.monotone (hdue_n hte_d)⟩
                        split_ifs at hdm
                        · rw [List.mem_map] at hdm; obtain ⟨d0, _, hd0⟩ := hdm
                          injection hd0 with hdd hmm; subst hdd; rw [← hmm] at hmc
                          refine ⟨fun info' hi => ?_, fun _ _ _ _ _ _ hi => (by rw [hmc] at hi; cases hi)⟩
                          rw [hmc] at hi; injection hi with hinf; subst hinf; rw [hd]
                          exact syncInfoFor_winCov dep lookahead c hk p la _ d0 rfl (hed_new d0)
                        · rw [List.mem_singleton] at hdm
                          injection hdm with hdd hmm; subst hdd; rw [hmm] at hmc
                          refine ⟨fun info' hi => ?_, fun _ _ _ _ _ _ hi => (by rw [hmc] at hi; cases hi)⟩
                          rw [hmc] at hi; injection hi with hinf; subst hinf; rw [hd]
                          exact syncInfoFor_winCov dep lookahead c hk p la _ m0.origin rfl
                            (hed_new m0.origin)
                remote_sync_cov := fun h' info hne hsy => by
                  rw [hviews_eq h', ite_eq_right (hs.symm ▸ hne)] at hsy
                  exact ih.remote_sync_cov h' info hne hsy }
          · -- `h ≠ dep.sender`: sender state unchanged, no messages sent, `st.sync` unchanged!
            have hne_s : dep.sender ≠ h := Ne.symm hs
            have hsync_same : ∀ h',
                (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
              rw [hviews_eq h']; by_cases hEq : h' = h
              · subst hEq; rw [ite_eq_left rfl]; unfold stepHost; dsimp only [obs, toAlgObs]
                rw [hmsg]; unfold stepReceived; dsimp only
                rw [ite_eq_right (show h ≠ cfg.sender from hs)]; split_ifs <;> rfl
              · rw [ite_eq_right hEq]
            refine
              { peerSync_cov := fun peer => by
                  rw [hviews_eq dep.sender, ite_eq_right hne_s]
                  exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                    (hno_pong_of peer (Or.inl hs)) (ih.peerSync_cov peer)
                edges_cov := fun peer ed hlk => by
                  rw [hviews_eq dep.sender, ite_eq_right hne_s] at hlk
                  exact ih.edges_cov peer ed hlk
                inFlight_sync_cov := fun m hm => by
                  rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _⟩
                  · exact ih.inFlight_sync_cov m hold
                  · have hcand := gateOutbound_mem' hsm
                    dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
                    unfold stepReceived at hcand; dsimp only at hcand
                    rw [ite_eq_right (show h ≠ cfg.sender from hs),
                      ite_eq_right (show h ≠ cfg.sender from hs)] at hcand
                    cases hcand
                remote_sync_cov := fun h' info hne hsy => by
                  rw [hsync_same h'] at hsy; exact ih.remote_sync_cov h' info hne hsy }
      | sync info =>
          have hsame : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                = (tightHostStateAt dep lookahead c knobs w la h' n).edges := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]; unfold stepHost; dsimp only [obs, toAlgObs]
              rw [hmsg]; unfold stepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl⟩
          refine
            { peerSync_cov := fun peer => by
                rw [(hsame dep.sender).1]
                exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                  (hno_pong_of peer (Or.inr (Or.inr fun _ _ _ hc => by rw [hmsg] at hc; cases hc)))
                  (ih.peerSync_cov peer)
              edges_cov := fun peer ed hlk => by
                rw [(hsame dep.sender).2] at hlk; exact ih.edges_cov peer ed hlk
              inFlight_sync_cov := fun m hm => by
                rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _⟩
                · exact ih.inFlight_sync_cov m hold
                · have hcand := gateOutbound_mem' hsm
                  dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
                  unfold stepReceived at hcand; dsimp only at hcand
                  simp only [List.map_nil, List.append_nil] at hcand
                  split_ifs at hcand <;> cases hcand
              remote_sync_cov := fun h' info' hne hsy => by
                rw [hviews_eq h'] at hsy
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy
                  unfold stepHost at hsy; dsimp only [obs, toAlgObs] at hsy; rw [hmsg] at hsy
                  unfold stepReceived at hsy; dsimp only at hsy
                  rw [ite_eq_right (show h ≠ cfg.sender from hne)] at hsy
                  exact applySync_winCov dep lookahead c knobs p la h ((w.clock h).read t_ev) _ info
                    (fun s hs' => ih.remote_sync_cov h s hne hs')
                    ((ih.inFlight_sync_cov m0 hm0_mem).1 info hmsg) info' hsy
                · rw [ite_eq_right hEq] at hsy; exact ih.remote_sync_cov h' info' hne hsy }
      | audio seq first capR tgt fr info =>
          have hsame : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                = (tightHostStateAt dep lookahead c knobs w la h' n).edges := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]; unfold stepHost; dsimp only [obs, toAlgObs]
              rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs
              · exact ⟨rfl, rfl⟩
              · dsimp only [receiveAudio, applySync]; exact ⟨rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl⟩
          refine
            { peerSync_cov := fun peer => by
                rw [(hsame dep.sender).1]
                exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                  (hno_pong_of peer (Or.inr (Or.inr fun _ _ _ hc => by rw [hmsg] at hc; cases hc)))
                  (ih.peerSync_cov peer)
              edges_cov := fun peer ed hlk => by
                rw [(hsame dep.sender).2] at hlk; exact ih.edges_cov peer ed hlk
              inFlight_sync_cov := fun m hm => by
                rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _, hmc⟩
                · exact ih.inFlight_sync_cov m hold
                · have hcand := gateOutbound_mem' hsm
                  dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
                  unfold stepReceived at hcand; dsimp only at hcand
                  by_cases hb : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
                  · simp only [hb, ↓reduceIte, List.map_nil, List.append_nil] at hcand
                    split_ifs at hcand <;> cases hcand
                  · have hbf : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = false :=
                      Bool.eq_false_iff.mpr hb
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hcand
                    have hne_s : h ≠ cfg.sender := fun h1 => by simp [h1] at hbf
                    rw [ite_eq_right hne_s, List.map_nil, List.nil_append, List.mem_map] at hcand
                    obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
                    injection heq with _ hrest; injection hrest with hm' _; subst hm'
                    have hfb_only : ∀ x ∈ (receiveAudio cfg tp h
                        (applySync tp.knobs ((w.clock h).read t_ev)
                          { (tightHostStateAt dep lookahead c knobs w la h n) with
                            held := addHeldFrames cfg.capBlock tp.cacheCap
                              (tightHostStateAt dep lookahead c knobs w la h n).held
                              (brought.sort (· ≤ ·)) } info)
                        ((w.clock h).read t_ev) seq first capR tgt (brought.sort (· ≤ ·))).2,
                        ∃ ep ms stL, x.2 = AlgMsg.feedback ep ms stL := by
                      intro x hx; dsimp only [receiveAudio] at hx
                      by_cases hn : (!((List.range'
                          (((applySync tp.knobs ((w.clock h).read t_ev)
                            { (tightHostStateAt dep lookahead c knobs w la h n) with
                              held := addHeldFrames cfg.capBlock tp.cacheCap
                                (tightHostStateAt dep lookahead c knobs w la h n).held
                                (brought.sort (· ≤ ·)) } info).rxMax.map (· + 1)).getD 0)
                          (max ((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).foldl max seq)
                            ((applySync tp.knobs ((w.clock h).read t_ev)
                              { (tightHostStateAt dep lookahead c knobs w la h n) with
                                held := addHeldFrames cfg.capBlock tp.cacheCap
                                  (tightHostStateAt dep lookahead c knobs w la h n).held
                                  (brought.sort (· ≤ ·)) } info).rxMax.getD
                              ((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).foldl max seq))
                            + 1 - (((applySync tp.knobs ((w.clock h).read t_ev)
                              { (tightHostStateAt dep lookahead c knobs w la h n) with
                                held := addHeldFrames cfg.capBlock tp.cacheCap
                                  (tightHostStateAt dep lookahead c knobs w la h n).held
                                  (brought.sort (· ≤ ·)) } info).rxMax.map (· + 1)).getD 0))).filter
                          fun s => !((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).contains s)).isEmpty
                        && !((sortDedupNat (((applySync tp.knobs ((w.clock h).read t_ev)
                          { (tightHostStateAt dep lookahead c knobs w la h n) with
                            held := addHeldFrames cfg.capBlock tp.cacheCap
                              (tightHostStateAt dep lookahead c knobs w la h n).held
                              (brought.sort (· ≤ ·)) } info).missing.filter
                          fun s => !((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).contains s))
                          ++ ((List.range'
                            (((applySync tp.knobs ((w.clock h).read t_ev)
                              { (tightHostStateAt dep lookahead c knobs w la h n) with
                                held := addHeldFrames cfg.capBlock tp.cacheCap
                                  (tightHostStateAt dep lookahead c knobs w la h n).held
                                  (brought.sort (· ≤ ·)) } info).rxMax.map (· + 1)).getD 0)
                            (max ((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).foldl max seq)
                              ((applySync tp.knobs ((w.clock h).read t_ev)
                                { (tightHostStateAt dep lookahead c knobs w la h n) with
                                  held := addHeldFrames cfg.capBlock tp.cacheCap
                                    (tightHostStateAt dep lookahead c knobs w la h n).held
                                    (brought.sort (· ≤ ·)) } info).rxMax.getD
                                ((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).foldl max seq))
                              + 1 - (((applySync tp.knobs ((w.clock h).read t_ev)
                                { (tightHostStateAt dep lookahead c knobs w la h n) with
                                  held := addHeldFrames cfg.capBlock tp.cacheCap
                                    (tightHostStateAt dep lookahead c knobs w la h n).held
                                    (brought.sort (· ≤ ·)) } info).rxMax.map (· + 1)).getD 0))).filter
                            fun s => !((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).contains s)))).filter
                          fun s => decide (max ((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).foldl max seq)
                            ((applySync tp.knobs ((w.clock h).read t_ev)
                              { (tightHostStateAt dep lookahead c knobs w la h n) with
                                held := addHeldFrames cfg.capBlock tp.cacheCap
                                  (tightHostStateAt dep lookahead c knobs w la h n).held
                                  (brought.sort (· ≤ ·)) } info).rxMax.getD
                              ((extractBroughtBlocks cfg.capBlock (brought.sort (· ≤ ·))).foldl max seq))
                            < s + tp.grace)).isEmpty) = true
                      · rw [ite_eq_left hn, List.mem_singleton] at hx; subst hx; exact ⟨_, _, _, rfl⟩
                      · rw [ite_eq_right hn] at hx; cases hx
                    obtain ⟨_, _, _, hm2⟩ := hfb_only (d', m') hdm
                    rw [hm2] at hmc
                    exact ⟨fun _ hi => (by rw [hmc] at hi; cases hi),
                      fun _ _ _ _ _ _ hi => (by rw [hmc] at hi; cases hi)⟩
              remote_sync_cov := fun h' info' hne hsy => by
                rw [hviews_eq h'] at hsy
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy
                  unfold stepHost at hsy; dsimp only [obs, toAlgObs] at hsy; rw [hmsg] at hsy
                  unfold stepReceived at hsy; dsimp only at hsy
                  by_cases hb : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
                  · simp only [hb, ↓reduceIte] at hsy; exact ih.remote_sync_cov h info' hne hsy
                  · have hbf : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = false :=
                      Bool.eq_false_iff.mpr hb
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hsy
                    have hsync_ra : ∀ stA, (receiveAudio cfg tp h stA ((w.clock h).read t_ev)
                        seq first capR tgt (brought.sort (· ≤ ·))).1.sync = stA.sync := fun _ => rfl
                    rw [hsync_ra] at hsy
                    exact applySync_winCov dep lookahead c knobs p la h ((w.clock h).read t_ev) _ info
                      (fun s hs' => ih.remote_sync_cov h s hne hs')
                      ((ih.inFlight_sync_cov m0 hm0_mem).2 seq first capR tgt fr info hmsg) info' hsy
                · rw [ite_eq_right hEq] at hsy; exact ih.remote_sync_cov h' info' hne hsy }
      | feedback fbEp miss stats =>
          have hsame : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]; unfold stepHost; dsimp only [obs, toAlgObs]
              rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs
              · unfold receiveFeedback; dsimp only; exact ⟨rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
          refine
            { peerSync_cov := fun peer => by
                rw [(hsame dep.sender).1]
                exact peerSyncCov_step_noPong dep lookahead c knobs p la peer n hdue_n hdue_step
                  (hno_pong_of peer (Or.inr (Or.inr fun _ _ _ hc => by rw [hmsg] at hc; cases hc)))
                  (ih.peerSync_cov peer)
              edges_cov := fun peer ed hlk => by
                rw [(hsame dep.sender).2.1] at hlk; exact ih.edges_cov peer ed hlk
              inFlight_sync_cov := fun m hm => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, hd, hmc⟩
                · exact ih.inFlight_sync_cov m hold
                · have hcand := gateOutbound_mem' hsm
                  dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
                  unfold stepReceived at hcand; dsimp only at hcand
                  by_cases hs : h = cfg.sender
                  · simp only [hs, ↓reduceIte, List.map_nil, List.append_nil, List.mem_map] at hcand
                    obtain ⟨a, ha_mem, ha_eq⟩ := hcand
                    injection ha_eq with hd' hrest; injection hrest with hm' _
                    subst hd'; subst hm'
                    obtain ⟨st1, hst1_ed, seq', first', capR', tgt', hmsg_eq⟩ :=
                      receiveFeedback_audio_win cfg tp m0.origin _ _ fbEp miss stats ha_mem
                    refine ⟨fun _ hi => (by rw [hmc, hmsg_eq] at hi; cases hi),
                      fun _ _ _ _ _ info' hi => ?_⟩
                    rw [hmc, hmsg_eq] at hi; injection hi with _ _ _ _ _ hinf; subst hinf; rw [hd]
                    exact syncInfoFor_winCov dep lookahead c hk p la st1 a.1 (tNow := t_ev) rfl
                      fun ed hlk => by
                        rw [hst1_ed] at hlk
                        change lookupEdge (tightHostStateAt dep lookahead c knobs w la dep.sender n).edges
                          a.1 = some ed at hlk
                        obtain ⟨_, t_e, hte_r, hte_d⟩ := hsync_inv.edges_good a.1 ed hlk
                        exact ⟨ih.edges_cov a.1 ed hlk,
                          hte_r ▸ (w.clock dep.sender).strictMono.monotone (hdue_n hte_d)⟩
                  · simp only [hs, ↓reduceIte, List.map_nil, List.append_nil] at hcand; cases hcand
              remote_sync_cov := fun h' info hne hsy => by
                rw [(hsame h').2.2] at hsy; exact ih.remote_sync_cov h' info hne hsy }
where
  receiveFeedback_audio_win (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (origin : H)
      (st : AlgState H R ℝ) (now : ℝ) (fbEp : ℕ) (miss : List ℕ)
      (stats : List (Fin R × AlgSpeakerStats ℝ)) {a : H × AlgMsg H R ℝ × ℕ × ℕ}
      (ha : a ∈ (receiveFeedback cfg tp origin st now fbEp miss stats).2) :
      ∃ st1 : AlgState H R ℝ, st1.edges = st.edges ∧ ∃ seq first capR tgt,
        a.2.1 = AlgMsg.audio seq first capR tgt false (syncInfoFor tp st1 a.1 now) := by
    unfold receiveFeedback at ha; dsimp only at ha
    let emptyS := AlgSpeakerStats.empty (K := ℝ) tp.knobs.latGrid
    let nextStats := if fbEp == st.epochId then
        stats.foldl (fun acc x =>
          if (assocGet acc x.1 emptyS).total ≤ x.2.total then assocSet acc x.1 x.2
          else acc) st.curRoundStats
      else st.curRoundStats
    let qAll := sortDedupNat miss
    let newNacks := assocGet st.dstNacks origin 0 + qAll.length
    let nextNacks := if qAll.isEmpty then st.dstNacks else assocSet st.dstNacks origin newNacks
    let nextFec := if qAll.isEmpty then st.fecPar
      else
        let targetPar := min tp.fecParities (if max 1 tp.knobs.fecHighNacks ≤ newNacks then 2 else 1)
        assocSet st.fecPar origin (max (assocGet st.fecPar origin 0) targetPar)
    let st1 : AlgState H R ℝ :=
      { st with curRoundStats := nextStats, dstNacks := nextNacks, fecPar := nextFec }
    have hfold_gen : ∀ (xs : List ℕ)
        (f : (List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) → ℕ →
          (List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))),
        (∀ acc s y, y ∈ (f acc s).1 → y ∈ acc.1 ∨
          (y.1 = origin ∧ ∃ seq first capR tgt,
            y.2.1 = AlgMsg.audio seq first capR tgt false (syncInfoFor tp st1 origin now))) →
        ∀ init y, y ∈ (xs.foldl f init).1 → y ∈ init.1 ∨
          (y.1 = origin ∧ ∃ seq first capR tgt,
            y.2.1 = AlgMsg.audio seq first capR tgt false (syncInfoFor tp st1 origin now)) := by
      intro xs f hf
      induction xs with
      | nil => intro init y hy; exact Or.inl hy
      | cons s xs ih =>
          intro init y hy
          rcases ih (f init s) y hy with h1 | h2
          · exact hf init s y h1
          · exact Or.inr h2
    by_cases hp : ((assocGet st.log (AlgLane.audioRetx, origin) []).all fun x =>
        AlgScalar.le tp.knobs.retxPace (sSub now x.1)) = true
    · rw [ite_eq_left hp] at ha
      rcases hfold_gen qAll _ (fun acc s y hy => by
        by_cases hcond : (decide (acc.1.length < tp.arqBatchCap)
            && !acc.2.any fun e => e.1 == s && AlgScalar.lt (sSub now e.2) tp.knobs.retxCooldown) = true
        · rw [ite_eq_left hcond] at hy
          cases hfd : st.cache.find? fun e =>
              e.1 == s && AlgScalar.le (sSub now e.2.2.1) tp.knobs.maxLat with
          | none => rw [hfd] at hy; exact Or.inl hy
          | some e =>
              rw [hfd] at hy
              rcases List.mem_append.mp hy with h1 | h2
              · exact Or.inl h1
              · rw [List.mem_singleton] at h2; subst h2
                exact Or.inr ⟨rfl, e.1, e.2.1, e.2.2.1, e.2.2.2, rfl⟩
        · rw [ite_eq_right hcond] at hy; exact Or.inl hy) ([], assocGet st.lastRetx origin []) a ha with hnil | ⟨ho, seq, first, capR, tgt, hmsg⟩
      · cases hnil
      · refine ⟨st1, rfl, seq, first, capR, tgt, ?_⟩; rw [ho]; exact hmsg
    · rw [ite_eq_right hp] at ha; cases ha

/-- **Main closed half-window sync coverage invariant (`tightSyncWinInv_run`):**
holds at every step `n` of `unifiedTightSolution` on `UnifiedWorld`. -/
theorem tightSyncWinInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, TightSyncWinInv dep lookahead c knobs p la n := by
  intro n
  induction n with
  | zero =>
      have hst0 : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h 0
          = AlgState.init knobs.latGrid := fun h => by
        simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]; rfl
      refine
        { peerSync_cov := fun _ => by
            rw [hst0 dep.sender]
            simp only [AlgState.init, assocGet, List.find?_nil, PeerSyncState.empty,
              HalfSyncWin.empty]
            exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
              fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
              fun _ k hk => (by omega), fun h => (by cases h), fun h => (by cases h)⟩
          edges_cov := fun _ _ h => by
            rw [hst0 dep.sender] at h; simp [AlgState.init, lookupEdge] at h
          inFlight_sync_cov := fun _ hm => by cases hm
          remote_sync_cov := fun h _ _ hs => by rw [hst0 h] at hs; simp [AlgState.init] at hs }
  | succ n ih =>
      set σ := unifiedTightSolution dep lookahead c knobs
      set w := unifiedWorld dep p
      cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
      | none =>
          have hsame : σ.states w la (n + 1) = σ.states w la n := by
            change (σ.states w la n).step σ w la = _; unfold CodedState.step; rw [he]
          exact tightSyncWinInv_of_states_eq dep lookahead c knobs p la n ih hsame
            fun _ _ _ _ _ _ ⟨_, _, he', _⟩ => by rw [he] at he'; cases he'
      | some e =>
          cases e with
          | handed b => exact tightSyncWinInv_step_handed dep lookahead c hk p la n b ih he
          | asked r b => exact tightSyncWinInv_step_asked dep lookahead c knobs p la n r b ih he
          | arrival idx => exact tightSyncWinInv_step_arrival dep lookahead c hk p la n idx ih he
          | timer idx => exact tightSyncWinInv_step_timer dep lookahead c hk p la n idx ih he

end SinglePongBaseRttAndWindowCov

end Unisono.Solutions.Tight
