/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDet
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopInvariants
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopRoom
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopPlayout
public import Unisono.Solutions.Adaptive.UnifiedEstBound

/-!
# Deterministic Device-Filter, Causal-Edge & Sync Bridge (`UnifiedRemoteClosedLoopDev`)

Bridges the pure deterministic engines in `UnifiedRemoteClosedLoopDet`, `UnifiedClosedLoopLiveness`,
and `UnifiedClosedLoopPlayout` directly to live runs of `unifiedSolution` on `UnifiedWorld` for
arbitrary finite topologies `[Fintype H] [DecidableEq H]`, arbitrary `R : ℕ`, and fully symbolic
`(dep, lookahead, c, u, knobs)`:

1. **Safe-Report + Pause-Gate Device Filter Bounds (`Section 1`):**
   - `devSafeReport_bounds`: deterministic clamping of every hardware report to `[anchor - loTol,
     anchor + biasTol]` (kills `devOut`, `gpErr`, `qErr`, and `devBiasStep` completely!).
   - `driftCompOneWayEst_minRtt_le_of_mem_recent`: `e.minRtt ≤ max rttFloor ((1 + maxRelSkew) *
     x₀.rtt + maxRelSkew * x₀.replyLag)` for any valid recent probe `x₀`.
   - `pauseGateAccepts_true_of_delay_le` & `deviceFilterWithSlow_readAt_err_of_safe`: general
     parametric `win = 2 * knobs.devWinHalf + 1` bounds for BOTH capture (`dep.sender`) and any
     speaker `r : Fin R` (`dep.host r`), using only physical crystal limits (`maxClockLogRate`).
   - `disjoint_hostSmall_exit_card_le`: proves via `pathwise_disjoint_busy_sum_le` that exits from
     the `P_tol`-bounded `hostPaused` window consume pairwise-disjoint busy intervals of length
     `P_tol`, bounding `N_exit ≤ 1 + (hostPaused T - hostPaused t₀ + backlog t₀) / P_tol`.
2. **Causal Probe / Edge / Sync Invariants Along `unifiedSolution` Runs (`Section 2`):**
   - `unifiedHostStateAt_probes_and_edges_causal`: proves by induction over `σ.states w la n` that
     every probe in `st.probes` is a `PhysicalProbe` with timestamps `≤ now`, every edge in
     `st.edges` satisfies `|e.slope| ≤ maxRelSkew` and causal offset error, and every ready `sync`
     info on any host `h` originates from `unifiedSyncFor` on `dep.sender`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld Unisono.Spec.GenerativeWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.ExactLaplacian
open Unisono.Solutions.Optimal.V2

variable {H : Type} {R : ℕ}

/-! ## Section 1: Safe-Report + Pause-Gate Device Filter & Recent-Probe Min-RTT Bounds -/

section DeviceFilterSafeBound

/-- **Deterministic `devSafeReport` clamping bounds (`devSafeReport_bounds`):**
independent of device timestamp outliers, GP error, quantization, or bias steps. -/
theorem devSafeReport_bounds {cbJitterTol biasTol refOff now adjRep : ℝ}
    (_hcb : 0 ≤ cbJitterTol) (hbt : 0 ≤ biasTol) :
    now + refOff - max cbJitterTol biasTol
        ≤ devSafeReport cbJitterTol biasTol refOff now adjRep
      ∧ devSafeReport cbJitterTol biasTol refOff now adjRep ≤ now + refOff + biasTol := by
  unfold devSafeReport; dsimp only
  split_ifs with h
  · exact h
  · exact ⟨by linarith [le_max_right cbJitterTol biasTol], by linarith⟩

/-- Helper: `exp (2 * maxClockLogRate) - 1 ≤ 2 * (physRateBound - 1) / (2 - physRateBound)`. -/
theorem exp_two_kappa_sub_one_le_physSlope :
    Real.exp (2 * maxClockLogRate) - 1
      ≤ 2 * (physRateBound - 1) / (2 - physRateBound) := by
  have h1 : 1 - 2 * maxClockLogRate ≤ Real.exp (-(2 * maxClockLogRate)) := by
    linarith [Real.add_one_le_exp (-(2 * maxClockLogRate))]
  have hpos : 0 < 1 - 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
  have hinv : Real.exp (2 * maxClockLogRate) ≤ 1 / (1 - 2 * maxClockLogRate) := by
    rw [le_div_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * maxClockLogRate)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    linarith
  unfold maxClockLogRate at hinv ⊢; unfold physRateBound
  linarith

/-- Helper: `1 - exp (-2 * maxClockLogRate) ≤ exp (2 * maxClockLogRate) - 1`. -/
theorem one_sub_exp_neg_two_kappa_le :
    1 - Real.exp (-2 * maxClockLogRate) ≤ Real.exp (2 * maxClockLogRate) - 1 := by
  linarith [Real.add_one_le_exp (-2 * maxClockLogRate), Real.add_one_le_exp (2 * maxClockLogRate)]

/-- **Recent-probe upper bound on `driftCompOneWayEst` `minRtt`
(`driftCompOneWayEst_minRtt_le_of_mem_recent`):**
if `driftCompOneWayEst` returns `some e` and `x₀` is ANY valid recent probe (`tCut ≤ x₀.sendTime`),
then `e.minRtt ≤ max rttFloor ((1 + maxRelSkew) * x₀.rtt + maxRelSkew * x₀.replyLag)`! -/
theorem driftCompOneWayEst_minRtt_le_of_mem_recent
    {slopeGridHalf knotEnds : ℕ+} {slopePenFrac maxReplyLag rttFloor now tCut : ℝ}
    {xs : List (EdgeObs ℝ)} {e : EdgeEst ℝ} {x₀ : EdgeObs ℝ}
    (hx₀ : x₀ ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime))
    (he : driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor
        now tCut xs = some e) :
    e.minRtt ≤ max rttFloor ((1 + maxRelSkew) * x₀.rtt + maxRelSkew * x₀.replyLag) := by
  have hx₀_val : x₀ ∈ validExchanges maxReplyLag xs := (List.mem_filter.mp hx₀).1
  have hv := (List.mem_filter.mp hx₀_val).2
  simp only [decide_eq_true_eq] at hv
  have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  have hrtt_le_up : x₀.rtt ≤ (1 + maxRelSkew) * x₀.rtt + maxRelSkew * x₀.replyLag := by
    nlinarith only [hv.1, hv.2.2, hmrs0]
  unfold driftCompOneWayEst at he; dsimp only at he
  cases hmin : (validExchanges maxReplyLag xs).argmin EdgeObs.rtt with
  | none => simp [hmin] at he
  | some best =>
      rw [hmin] at he; dsimp only at he
      have hbest_le : best.rtt ≤ x₀.rtt := (List.argmin_eq_some_iff.mp hmin).2.1 x₀ hx₀_val
      set recent := (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime)
      cases hrec : recent with
      | nil => rw [hrec] at hx₀; cases hx₀
      | cons r0 rs =>
          cases rs with
          | nil =>
              rw [hrec] at he hx₀; simp only [Option.some.injEq] at he; subst he
              simp only [List.mem_singleton] at hx₀; subst hx₀
              exact max_le_max_left rttFloor hrtt_le_up
          | cons r1 rs' =>
              rw [hrec] at he; dsimp only at he
              set pen := slopePenFrac * max 0 (now - tCut)
              set cands := (slopeGrid slopeGridHalf
                ++ pairSlopeKnots knotEnds (r0 :: r1 :: rs')).filterMap
                  (evalSlopeCand now (r0 :: r1 :: rs'))
              cases hbp : bestSlopeCandPen pen cands with
              | none =>
                  rw [hbp] at he; simp only [Option.some.injEq] at he; subst he
                  exact max_le_max_left rttFloor (hbest_le.trans hrtt_le_up)
              | some cand =>
                  rcases cand with ⟨rttEst, offEst, sEst⟩
                  rw [hbp] at he; simp only [Option.some.injEq] at he; subst he
                  have hcand_mem : (rttEst, offEst, sEst) ∈ cands := by
                    have haux : ∀ (l : List (ℝ × ℝ × ℝ)) (acc : ℝ × ℝ × ℝ),
                        l.foldl (fun best cur =>
                          if slopeCandScore pen best < slopeCandScore pen cur then cur else best)
                          acc ∈ acc :: l := by
                      intro l; induction l with
                      | nil => intro acc; exact List.mem_cons_self
                      | cons y ys ih =>
                          intro acc; dsimp only [List.foldl_cons]
                          split_ifs
                          · exact List.mem_cons_of_mem _ (ih y)
                          · rcases List.mem_cons.mp (ih acc) with heq | hm
                            · rw [heq]; exact List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
                    cases hc : cands with
                    | nil => rw [hc] at hbp; simp [bestSlopeCandPen] at hbp
                    | cons c0 cs =>
                        rw [hc] at hbp; simp only [bestSlopeCandPen, Option.some.injEq] at hbp
                        rw [← hbp]; exact haux cs c0
                  obtain ⟨s0, hs0_mem, heval⟩ := List.mem_filterMap.mp hcand_mem
                  unfold evalSlopeCand at heval
                  cases hfN : (r0 :: r1 :: rs').argmin (compFwdDelay now s0) with
                  | none => simp [hfN] at heval
                  | some fN =>
                      cases hbN : (r0 :: r1 :: rs').argmin (compBwdDelay now s0) with
                      | none => simp [hfN, hbN] at heval
                      | some bN =>
                          rw [hfN, hbN] at heval; dsimp only at heval
                          split_ifs at heval with hle_fb
                          simp only [Option.some.injEq, Prod.mk.injEq] at heval
                          obtain ⟨hrtt_eq, _, hs_eq⟩ := heval; subst hs_eq
                          have hs0_bd : |s0| ≤ maxRelSkew := by
                            rcases List.mem_append.mp hs0_mem with hsg | hpk
                            · simp only [slopeGrid, List.mem_map] at hsg
                              obtain ⟨z, hz, rfl⟩ := hsg
                              have hz' : ∃ k < 2 * (slopeGridHalf : ℕ) + 1, z = (k : ℤ) := by
                                simpa [List.mem_range] using hz
                              obtain ⟨k, hk_lt, rfl⟩ := hz'
                              have hm_pos : (0 : ℝ) < ((slopeGridHalf : ℕ) : ℝ) :=
                                Nat.cast_pos.mpr slopeGridHalf.pos
                              rw [mul_div_assoc, abs_mul, abs_of_nonneg hmrs0]
                              have hfrac : |((((k : ℤ) - ((slopeGridHalf : ℕ) : ℤ) : ℤ) : ℝ)
                                  / ((slopeGridHalf : ℕ) : ℝ))| ≤ 1 := by
                                rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos, abs_le]
                                have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                                have h2 : (k : ℝ) ≤ 2 * ((slopeGridHalf : ℕ) : ℝ) := by
                                  exact_mod_cast (show k ≤ 2 * (slopeGridHalf : ℕ) by omega)
                                push_cast; constructor <;> linarith
                              nlinarith only [hfrac, hmrs0]
                            · unfold pairSlopeKnots at hpk
                              obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hpk
                              obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
                              rcases List.mem_append.mp h2 with ha | hb
                              · split_ifs at ha
                                · simp only [List.mem_singleton] at ha; subst ha
                                  unfold clampSkew; rw [abs_le]
                                  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
                                · simp at ha
                              · split_ifs at hb
                                · simp only [List.mem_singleton] at hb; subst hb
                                  unfold clampSkew; rw [abs_le]
                                  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
                                · simp at hb
                          have hx₀_rec : x₀ ∈ r0 :: r1 :: rs' := hrec ▸ hx₀
                          have hf_le := (List.argmin_eq_some_iff.mp hfN).2.1 x₀ hx₀_rec
                          have hb_le := (List.argmin_eq_some_iff.mp hbN).2.1 x₀ hx₀_rec
                          have hsum : compFwdDelay now s0 x₀ + compBwdDelay now s0 x₀
                              = x₀.rtt + s0 * (x₀.rtt + x₀.replyLag) := by
                            unfold compFwdDelay compBwdDelay EdgeObs.rtt EdgeObs.replyLag; ring
                          have hs0_ub : s0 ≤ maxRelSkew := (abs_le.mp hs0_bd).2
                          have hrr_nn : 0 ≤ x₀.rtt + x₀.replyLag := by linarith [hv.1, hv.2.2]
                          have hrtt_ub : rttEst
                              ≤ (1 + maxRelSkew) * x₀.rtt + maxRelSkew * x₀.replyLag := by
                            rw [← hrtt_eq]
                            nlinarith only [hf_le, hb_le, hsum, hs0_ub, hrr_nn]
                          exact max_le_max_left rttFloor hrtt_ub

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
  have hsb := clockAdvance_sub_bounds (PathSample.continuous_hostLogRateAt θ ω hreg h)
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

/-- **Parametric `pauseGateAccepts` acceptance lemma (`pauseGateAccepts_true_of_delay_le`):**
for ANY `win ≥ 1`, any `b ≥ 2 * win`, and any `j ∈ [b + 1 - win, b]`, if callback `j` has physical
delay `tcb j - tBase j ≤ (D / 2) * exp (-maxClockLogRate)`, `pauseGateAccepts` deterministically
accepts `j` (using ONLY physical crystal limits `maxClockLogRate`!). -/
theorem pauseGateAccepts_true_of_delay_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) {win b j : ℕ} {D : ℝ} (hwin : 1 ≤ win) (hD0 : 0 ≤ D)
    (hb : 2 * win ≤ b + 1) (hj_lo : b + 1 - win ≤ j) (hj_hi : j ≤ b)
    {tBase tcb : ℕ → Time} (hge : ∀ i, tBase i ≤ tcb i)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hdel_j : tcb j - tBase j ≤ (D / 2) * Real.exp (-maxClockLogRate)) (rep : ℕ → ℝ) :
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
    have hj_le : ch (tcb j) ≤ ch (tBase j) + D / 2 := by
      have h1 := (hostReading_diff_bounds θ ω hreg h (hge j)).2
      have h2 := mul_le_mul_of_nonneg_left hdel_j (Real.exp_pos maxClockLogRate).le
      have he0 : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp maxClockLogRate * ((D / 2) * Real.exp (-maxClockLogRate)) = D / 2 := by
        rw [mul_left_comm, he0, mul_one]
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
        ≤ (win : ℝ) * (2 * D * (physRateBound - 1) / (2 - physRateBound)) := by
      have hs := exp_two_kappa_sub_one_le_physSlope
      have h1 := mul_le_mul_of_nonneg_left hji_le hkap_nn
      have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg (Nat.cast_nonneg win) hD0)
      have heq : (2 * (physRateBound - 1) / (2 - physRateBound)) * ((win : ℝ) * D)
          = (win : ℝ) * (2 * D * (physRateBound - 1) / (2 - physRateBound)) := by ring
      linarith
    unfold gateTol; linarith
  have hle : ch (tcb j) - (j : ℝ) * D - gateTol physRateBound win D
      ≤ (Finset.Icc (j - win) j).inf' ⟨j, Finset.mem_Icc.mpr ⟨Nat.sub_le j win, le_rfl⟩⟩
          (fun i => ringValue D Prod.fst ring i - (i : ℝ) * D) :=
    Finset.le_inf' _ _ fun i hi => by linarith only [hinf i hi]
  unfold slidingMinEnv; linarith only [hle]

/-- Helper: every `x ∈ l` in `[lo, hi]` implies `medianOf l ∈ [lo, hi]` when `l ≠ []`. -/
private theorem medianOf_mem_Icc_of_all {l : List ℝ} (hne : l ≠ []) {lo hi : ℝ}
    (hall : ∀ x ∈ l, lo ≤ x ∧ x ≤ hi) : lo ≤ medianOf l ∧ medianOf l ≤ hi := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hmaj : l.length / 2 < (l.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length := by
    have hfeq : l.filter (fun x => decide (lo ≤ x ∧ x ≤ hi)) = l :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true_eq.mpr (hall x hx)
    rw [hfeq]; omega
  exact medianOf_mem_Icc_of_majority hne hmaj

private theorem halfWindowSlopes_abs_le_dev (D : ℝ) (acc : List (ℕ × ℝ)) (x : ℝ)
    (hx : x ∈ halfWindowSlopes D acc) : |x| ≤ maxRelSkew := by
  unfold halfWindowSlopes at hx; rw [List.mem_filterMap] at hx
  obtain ⟨⟨⟨b₁, r₁⟩, ⟨b₂, r₂⟩⟩, _, hsome⟩ := hx; dsimp only at hsome
  split_ifs at hsome with hlt
  simp only [Option.some.injEq] at hsome; rw [← hsome]
  unfold clampSkew; rw [abs_le]
  have hm : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Safe-report + pause-gate `deviceFilterWithSlow` error bound
(`deviceFilterWithSlow_readAt_err_of_safe`):**
for ANY `win ≥ 1`, `b ≥ 2 * win - 1`, if `(deviceFilterWithSlow ...).1 = some e` on
`deviceRing (2 * win) (ch ∘ tcb) safeRep b`, where EVERY `j ∈ [b + 1 - win, b]` has some
reference `i ∈ [j - win, j]` with `tcb i - tBase i ≤ Δ_base`, then:
1. `b + 1 - win ≤ e.refBlock ∧ e.refBlock ≤ b` and `|e.devSlope| ≤ maxRelSkew`,
2. For ANY frame/sample `idx` with true time `t_idx` and `tBase_ref := tBase e.refBlock`:
   `|e.readAt rate D idx - (ch t_idx + (ch (tBase e.refBlock) + refOff - ch (tBase e.refBlock)))|`
   — explicitly, `|e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + refOff)|` is bounded
   solely by `max loTol (exp κ * Δ_base + gateTol + biasTol + win * (exp (2κ) - 1) * D)` plus
   `(maxRelSkew + exp (2κ) - 1) * win * D`, with **ZERO** `devOut`, `gpErr`, `qErr`, or
   `devBiasStep` dependence! -/
theorem deviceFilterWithSlow_origin_err_of_safe (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) {slowCap slowMinAnchors : ℕ+} {win stride b : ℕ}
    {D cbJitterTol biasTol refOff Δ_base : ℝ}
    (hwin : 1 ≤ win) (hD0 : 0 ≤ D) (hcb0 : 0 ≤ cbJitterTol) (hbt0 : 0 ≤ biasTol)
    (hb : 2 * win ≤ b + 1)
    {tBase tcb : ℕ → Time} (hge : ∀ i, tBase i ≤ tcb i)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hRefSmall : ∀ j, b + 1 - win ≤ j → j ≤ b →
      ∃ i, j - win ≤ i ∧ i ≤ j ∧ tcb i - tBase i ≤ Δ_base)
    (rawRep : ℕ → ℝ) (slowRing : List (ℕ × ℝ)) {e : DevEst ℝ}
    (he : (deviceFilterWithSlow slowCap slowMinAnchors win stride
        (gateTol physRateBound win D) D
        (deviceRing (2 * win) (fun i => PathSample.hostReading θ ω h (tcb i))
          (fun i => devSafeReport cbJitterTol biasTol refOff
            (PathSample.hostReading θ ω h (tcb i)) (rawRep i)) b)
        slowRing).1 = some e) :
    let ch := PathSample.hostReading θ ω h
    let loTol := max cbJitterTol biasTol
    let errTol := max loTol
      (Real.exp maxClockLogRate * Δ_base + gateTol physRateBound win D + biasTol
        + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D)
      + (maxRelSkew + (Real.exp (2 * maxClockLogRate) - 1)) * ((win : ℝ) * D)
    b + 1 - win ≤ e.refBlock ∧ e.refBlock ≤ b ∧ |e.devSlope| ≤ maxRelSkew
      ∧ |e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + refOff)| ≤ errTol := by
  intro ch loTol errTol
  set safeRep : ℕ → ℝ := fun i =>
    devSafeReport cbJitterTol biasTol refOff (ch (tcb i)) (rawRep i)
  set ring := deviceRing (2 * win) (fun i => ch (tcb i)) safeRep b
  set tol := gateTol physRateBound win D
  set accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  set acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
  have hring_len : ring.length = 2 * win := by
    dsimp only [ring, deviceRing, lastBlocks]; simp only [List.length_map, List.length_range']
    omega
  have hdrop_mem : ∀ j ∈ (ring.drop (ring.length - win)).map Prod.fst,
      b + 1 - win ≤ j ∧ j ≤ b := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    have hlen_sub : ring.length - win = win := by omega
    rw [hlen_sub] at hp
    have hlb : ring = (List.range' (b + 1 - 2 * win) (2 * win)).map
        (fun i => (i, ch (tcb i), safeRep i)) := by
      dsimp only [ring, deviceRing, lastBlocks]
      have h2 : b + 1 - (b + 1 - 2 * win) = 2 * win := by omega
      rw [h2]
    rw [hlb, ← List.map_drop, List.drop_range'] at hp
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hp
    rw [List.mem_range'] at hi
    rw [← heq]; dsimp only; omega
  unfold deviceFilterWithSlow at he; dsimp only at he
  cases hlast : acc.getLast? with
  | none => rw [hlast] at he; cases he
  | some pRef =>
      rcases pRef with ⟨bRef, rRef⟩
      rw [hlast] at he; simp only [Option.some.injEq] at he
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
      have hbRef_rg : b + 1 - win ≤ bRef ∧ bRef ≤ b :=
        hdrop_mem bRef (List.mem_filter.mp hbRef_mem_blk).1
      have hslope_bd : |slope| ≤ maxRelSkew := by
        dsimp only [slope]
        by_cases hemp : slopes.isEmpty = true
        · rw [ite_eq_left hemp, abs_zero]; unfold maxRelSkew; norm_num
        · rw [ite_eq_right hemp]
          have hne : slopes ≠ [] := fun h => hemp (by simp [h])
          have hm := medianOf_mem_Icc_of_all hne (lo := -maxRelSkew) (hi := maxRelSkew)
            (fun x hx => abs_le.mp (halfWindowSlopes_abs_le_dev D slopeSrc x hx))
          exact abs_le.mpr hm
      have hacc_ne : acc ≠ [] := fun h => by rw [h] at hlast; cases hlast
      have horigs_ne : origs ≠ [] := by dsimp only [origs]; simp [hacc_ne]
      have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
      have hall_orig : ∀ y ∈ origs,
          (ch (tBase bRef) + refOff - (bRef : ℝ) * D) - errTol ≤ y
            ∧ y ≤ (ch (tBase bRef) + refOff - (bRef : ℝ) * D) + errTol := by
        intro y hy
        obtain ⟨⟨j0, r⟩, hjr, rfl⟩ := List.mem_map.mp hy
        obtain ⟨j, hj_acc, hpair⟩ := List.mem_map.mp hjr
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        have hj_flt := List.mem_filter.mp hj_acc
        have hj_rg := hdrop_mem j hj_flt.1
        have hj_mem_ring : j ∈ lastBlocks (2 * win) b := mem_lastBlocks.mpr ⟨by omega, hj_rg.2⟩
        have hr_eq : ringValue D Prod.snd ring j = safeRep j :=
          ringValue_deviceRing_eq_dev D Prod.snd hj_mem_ring
        rw [hr_eq]
        have hsr := devSafeReport_bounds (refOff := refOff) (now := ch (tcb j))
          (adjRep := rawRep j) hcb0 hbt0
        -- 1. Lower bound on `safeRep j - ch (tBase j) - refOff`: `≥ -loTol`.
        have hch_ge : ch (tBase j) ≤ ch (tcb j) := by
          have h1 := (hostReading_diff_bounds θ ω hreg h (hge j)).1
          have h2 := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr (hge j))
          linarith
        have hlo_j : -loTol ≤ safeRep j - (ch (tBase j) + refOff) := by
          dsimp only [safeRep, loTol]; linarith [hsr.1, hch_ge]
        -- 2. Upper bound on `safeRep j - ch (tBase j) - refOff` via `pauseGateAccepts`.
        obtain ⟨i, hi_lo, hi_hi, hdel_i⟩ := hRefSmall j hj_rg.1 hj_rg.2
        have hpg := hj_flt.2
        unfold pauseGateAccepts at hpg; rw [decide_eq_true_eq, sub_le_iff_le_add] at hpg
        rw [ringValue_deviceRing_eq_dev D Prod.fst hj_mem_ring] at hpg; dsimp only at hpg
        have hi_icc : i ∈ Finset.Icc (j - win) j := Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩
        have hmin_le : slidingMinEnv win (fun k => ringValue D Prod.fst ring k - (k : ℝ) * D) j
            ≤ ringValue D Prod.fst ring i - (i : ℝ) * D := by
          unfold slidingMinEnv; exact Finset.inf'_le _ hi_icc
        have hi_mem_ring : i ∈ lastBlocks (2 * win) b := mem_lastBlocks.mpr ⟨by omega, by omega⟩
        rw [ringValue_deviceRing_eq_dev D Prod.fst hi_mem_ring] at hmin_le; dsimp only at hmin_le
        have hcb_i_le : ch (tcb i) ≤ ch (tBase i) + Real.exp maxClockLogRate * Δ_base := by
          have h1 := (hostReading_diff_bounds θ ω hreg h (hge i)).2
          have h2 := mul_le_mul_of_nonneg_left hdel_i (Real.exp_pos maxClockLogRate).le
          linarith
        have hdrift_ij := (abs_le.mp (hostReading_tbase_drift θ ω hreg h hD0 htBase_step hi_hi)).1
        have hji_le : ((j : ℝ) - (i : ℝ)) * D ≤ (win : ℝ) * D := by
          have hnat : j - i ≤ win := by omega
          have hreal : ((j - i : ℕ) : ℝ) ≤ (win : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hi_hi] at hreal
          exact mul_le_mul_of_nonneg_right hreal hD0
        have hhi_j : safeRep j - (ch (tBase j) + refOff)
            ≤ Real.exp maxClockLogRate * Δ_base + tol + biasTol
              + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D := by
          have h1 := mul_le_mul_of_nonneg_left hji_le hkap_nn
          dsimp only [safeRep]; linarith [hsr.2, hpg, hmin_le, hcb_i_le, hdrift_ij]
        -- 3. Relate `(ch (tBase j) - j * D)` to `bRef` and bound `slope * (j - bRef) * D`.
        have hjb_dist : |(j : ℝ) - (bRef : ℝ)| ≤ (win : ℝ) := by
          rw [abs_le]
          have h1 : (b + 1 - win : ℕ) ≤ j := hj_rg.1
          have h2 : j ≤ b := hj_rg.2
          have h3 : (b + 1 - win : ℕ) ≤ bRef := hbRef_rg.1
          have h4 : bRef ≤ b := hbRef_rg.2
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
        have hde : (safeRep j - (j : ℝ) * D - slope * (((j : ℝ) - (bRef : ℝ)) * D))
            - (ch (tBase bRef) + refOff - (bRef : ℝ) * D)
            = (safeRep j - (ch (tBase j) + refOff))
              + ((ch (tBase j) - (j : ℝ) * D) - (ch (tBase bRef) - (bRef : ℝ) * D))
              - slope * (((j : ℝ) - (bRef : ℝ)) * D) := by ring
        have hmax_lo : loTol ≤ max loTol (Real.exp maxClockLogRate * Δ_base + tol + biasTol
            + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D) := le_max_left _ _
        have hmax_hi : Real.exp maxClockLogRate * Δ_base + tol + biasTol
            + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D
            ≤ max loTol (Real.exp maxClockLogRate * Δ_base + tol + biasTol
                + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D) := le_max_right _ _
        have h1 := (abs_le.mp hdrift_jb).1; have h2 := (abs_le.mp hdrift_jb).2
        have h3 := (abs_le.mp hsl_term).1; have h4 := (abs_le.mp hsl_term).2
        dsimp only [errTol, tol] at hmax_lo hmax_hi hhi_j ⊢
        constructor <;> nlinarith only [hde, hlo_j, hhi_j, h1, h2, h3, h4, hmax_lo, hmax_hi]
      have hmed := medianOf_mem_Icc_of_all horigs_ne hall_orig
      rw [he_eq]; dsimp only
      refine ⟨hbRef_rg.1, hbRef_rg.2, hslope_bd, ?_⟩
      rw [show medianOf origs + (bRef : ℝ) * D - (ch (tBase bRef) + refOff)
          = medianOf origs - (ch (tBase bRef) + refOff - (bRef : ℝ) * D) by ring, abs_le]
      exact ⟨by linarith [hmed.1], by linarith [hmed.2]⟩

/-- **Disjoint-busy-interval exit count for `P_tol`-bounded `hostPaused` windows
(`disjoint_hostSmall_exit_card_le`):**
if `HostSmall b := ∀ j ∈ [b - m_dev, b], backlog X (tcb j) ≤ P_tol` where `tcb` advances by at
least `P_tol` over `m_dev` blocks (`tcb j₁ + P_tol ≤ tcb j₂` whenever `j₁ + m_dev < j₂`), then
every exit `m_dev + 1 ≤ b ∧ ¬ HostSmall (b - 1) ∧ HostSmall b` witnesses a pairwise-disjoint busy
interval of `X` of length `P_tol`, bounding `N_exit` directly by
`(X T_hi - X T_lo + backlog X T_lo) / P_tol`! -/
theorem disjoint_hostSmall_exit_card_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ t, GenerativeWorld.IsBacklog X t (backlog X t))
    {tcb : ℕ → Time} {P_tol T_lo T_hi : ℝ} (hP : 0 < P_tol) (hT : T_lo ≤ T_hi) (m_dev K : ℕ)
    (hlo : ∀ b ≤ K, m_dev + 1 ≤ b → T_lo ≤ tcb (b - 1 - m_dev))
    (hhi : ∀ b ≤ K, m_dev + 1 ≤ b → tcb (b - 1 - m_dev) + P_tol ≤ T_hi)
    (hsep : ∀ j₁ j₂ : ℕ, j₁ + m_dev < j₂ → tcb j₁ + P_tol ≤ tcb j₂) :
    let HostSmall := fun b => ∀ j, b - m_dev ≤ j → j ≤ b → backlog X (tcb j) ≤ P_tol
    let Exits := (Finset.range (K + 1)).filter fun b =>
      m_dev + 1 ≤ b ∧ ¬ HostSmall (b - 1) ∧ HostSmall b
    (Exits.card : ℝ) * P_tol ≤ backlog X T_lo + (X T_hi - X T_lo) := by
  intro HostSmall Exits
  have hexit_gt : ∀ b ∈ Exits, P_tol < backlog X (tcb (b - 1 - m_dev)) := by
    intro b hb
    obtain ⟨_, hm1, hnot, hok⟩ := Finset.mem_filter.mp hb
    have hex : ∃ j, b - 1 - m_dev ≤ j ∧ j ≤ b - 1 ∧ P_tol < backlog X (tcb j) := by
      by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨j, hj1, hj2, hgt⟩ := hex
    have hjeq : j = b - 1 - m_dev := by
      by_contra hne
      have hj_in : b - m_dev ≤ j := by omega
      exact absurd (hok j hj_in (by omega)) (not_le_of_gt hgt)
    rwa [← hjeq]
  have hexit_sep : ∀ b₁ ∈ Exits, ∀ b₂ ∈ Exits, b₁ < b₂ →
      (b₁ - 1 - m_dev) + m_dev < b₂ - 1 - m_dev := by
    intro b₁ hb₁ b₂ hb₂ hlt
    have hm1 := (Finset.mem_filter.mp hb₁).2.1
    have hok1 := (Finset.mem_filter.mp hb₁).2.2.2
    have hgt2 := hexit_gt b₂ hb₂
    by_contra hle; push Not at hle
    have hmem1 : b₁ - m_dev ≤ b₂ - 1 - m_dev := by omega
    have hmem2 : b₂ - 1 - m_dev ≤ b₁ := by omega
    exact absurd (hok1 (b₂ - 1 - m_dev) hmem1 hmem2) (not_le_of_gt hgt2)
  let emb := Exits.orderEmbOfFin rfl
  let a : ℕ → Time := fun k =>
    if hk : k < Exits.card then tcb ((emb ⟨k, hk⟩ : ℕ) - 1 - m_dev) else 0
  let c : ℕ → Time := fun k => a k + P_tol
  have ha_mem : ∀ k (hk : k < Exits.card), (emb ⟨k, hk⟩ : ℕ) ∈ Exits := fun k hk =>
    Finset.orderEmbOfFin_mem Exits rfl ⟨k, hk⟩
  have hsum := pathwise_disjoint_busy_sum_le hXmono hbl hT (K := Exits.card) (a := a) (b := c)
    (fun k _ => by dsimp only [c]; linarith)
    (fun k hk => by
      dsimp only [a]; rw [dite_eq_left hk]
      have hm := Finset.mem_filter.mp (ha_mem k hk)
      exact hlo _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)) hm.2.1)
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk]
      have hm := Finset.mem_filter.mp (ha_mem k hk)
      exact hhi _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)) hm.2.1)
    (fun k hk1 => by
      have hk : k < Exits.card := by omega
      dsimp only [c, a]; rw [dite_eq_left hk, dite_eq_left hk1]
      have hlt : (emb ⟨k, hk⟩ : ℕ) < (emb ⟨k + 1, hk1⟩ : ℕ) := emb.strictMono (by simp)
      exact hsep _ _ (hexit_sep _ (ha_mem k hk) _ (ha_mem (k + 1) hk1) hlt))
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk, add_sub_cancel_left]
      exact (hexit_gt _ (ha_mem k hk)).le)
  have hsum_eq : ∑ k ∈ Finset.range Exits.card, (c k - a k) = (Exits.card : ℝ) * P_tol := by
    simp only [c, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [hsum_eq] at hsum

/-- **Parametric device-filter read-error ceiling (`unifiedDevReadErr`):** explicit symbolic
function of `knobs`, block duration `D`, report offset `refOff`, and reference delay `Δ_base`. -/
def unifiedDevReadErr (knobs : UnifiedKnobs ℝ) (D refOff Δ_base : ℝ) : ℝ :=
  let win : ℕ := 2 * (knobs.devWinHalf : ℕ) + 1
  let biasTol := devBiasTol knobs.biasTolFloor D refOff
  let loTol := max knobs.cbJitterTol biasTol
  max loTol
    (Real.exp maxClockLogRate * Δ_base + gateTol physRateBound win D + biasTol
      + (win : ℝ) * (Real.exp (2 * maxClockLogRate) - 1) * D)
    + (2 * (maxRelSkew + (Real.exp (2 * maxClockLogRate) - 1))) * ((win : ℝ) * D)
    + (Real.exp (2 * maxClockLogRate) - 1) * |refOff|

/-- Nonnegativity of `devBiasTol` whenever `0 ≤ D`. -/
theorem devBiasTol_nonneg {biasTolFloor D refOff : ℝ} (hD0 : 0 ≤ D) :
    0 ≤ devBiasTol biasTolFloor D refOff := by
  unfold devBiasTol
  have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  have habs : 0 ≤ (if 0 ≤ refOff then refOff else -refOff) := by split_ifs <;> linarith
  exact le_trans (by nlinarith) (le_max_right _ _)

/-- Whenever at least one block `j₀ ∈ [b + 1 - win, b]` passes `pauseGateAccepts`,
`deviceFilterWithSlow` returns `some e`. -/
theorem deviceFilterWithSlow_isSome_of_accepts {slowCap slowMinAnchors : ℕ+} {win stride b : ℕ}
    {tol D : ℝ} (hb : 2 * win ≤ b + 1) {tcb rep : ℕ → ℝ} {j₀ : ℕ}
    (hj₀_lo : b + 1 - win ≤ j₀) (hj₀_hi : j₀ ≤ b)
    (hacc : pauseGateAccepts win tol D
      (ringValue D Prod.fst (deviceRing (2 * win) tcb rep b)) j₀ = true)
    (slowRing : List (ℕ × ℝ)) :
    ∃ e, (deviceFilterWithSlow slowCap slowMinAnchors win stride tol D
      (deviceRing (2 * win) tcb rep b) slowRing).1 = some e := by
  set ring := deviceRing (2 * win) tcb rep b
  set accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  set acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
  have hring_len : ring.length = 2 * win := by
    dsimp only [ring, deviceRing, lastBlocks]; simp only [List.length_map, List.length_range']
    omega
  have hj₀_drop : j₀ ∈ (ring.drop (ring.length - win)).map Prod.fst := by
    have hlen_sub : ring.length - win = win := by omega
    rw [hlen_sub]
    have hlb : ring = (List.range' (b + 1 - 2 * win) (2 * win)).map
        (fun i => (i, tcb i, rep i)) := by
      dsimp only [ring, deviceRing, lastBlocks]
      have h2 : b + 1 - (b + 1 - 2 * win) = 2 * win := by omega
      rw [h2]
    rw [hlb, ← List.map_drop, List.drop_range']
    refine List.mem_map.mpr ⟨(j₀, tcb j₀, rep j₀), ?_, rfl⟩
    refine List.mem_map.mpr ⟨j₀, ?_, rfl⟩
    rw [List.mem_range'_1]; omega
  have hj₀_mem : j₀ ∈ accBlocks := List.mem_filter.mpr ⟨hj₀_drop, hacc⟩
  have hacc_ne : acc ≠ [] := by
    intro hnil
    have hm : (j₀, ringValue D Prod.snd ring j₀ - (j₀ : ℝ) * D) ∈ acc :=
      List.mem_map.mpr ⟨j₀, hj₀_mem, rfl⟩
    rw [hnil] at hm; cases hm
  unfold deviceFilterWithSlow; dsimp only
  cases hlast : acc.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hacc_ne
  | some pRef => exact ⟨_, rfl⟩

/-- Helper: host-clock vs device-clock drift between any two `devTimeOf` instants. -/
private theorem hostReading_devTimeOf_drift (θ : HyperPaths H R) (ω : DynPaths H R)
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

/-- **Speaker device-filter `readAt` bound (`unifiedOutRead_err_of_window`):**
for ANY speaker `r : Fin R` (local or remote!), on any block `b` with `2 * win ≤ b + 1`, if at
least one block `j₀ ∈ [b + 1 - win, b]` has callback delay `≤ (D_r / 2) * exp (-κ)` and every block
`j ∈ [b + 1 - win, b]` has a reference block `i ∈ [j - win, j]` with delay `≤ Δ_base`, then
`deviceFilterWithSlow` returns `some e` and for EVERY sample `k ∈ [b * B_r, (b + 1) * B_r)`:
`|e.readAt dep.rate D_r k - ch (outAt θ ω dep r k)| ≤ unifiedDevReadErr knobs D_r (lead r) Δ_base`.
-/
theorem unifiedOutRead_err_of_window [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R)
    {stride b : ℕ} {Δ_base : ℝ}
    (hb : 2 * (2 * (knobs.devWinHalf : ℕ) + 1) ≤ b + 1)
    (hAcc : ∃ j₀, b + 1 - (2 * (knobs.devWinHalf : ℕ) + 1) ≤ j₀ ∧ j₀ ≤ b ∧
      ((unifiedWorld dep p).speaker r).asked j₀
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j₀
        ≤ (((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) / 2)
          * Real.exp (-maxClockLogRate))
    (hRef : ∀ j, b + 1 - (2 * (knobs.devWinHalf : ℕ) + 1) ≤ j → j ≤ b →
      ∃ i, j - (2 * (knobs.devWinHalf : ℕ) + 1) ≤ i ∧ i ≤ j ∧
        ((unifiedWorld dep p).speaker r).asked i
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i ≤ Δ_base)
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
            ≤ unifiedDevReadErr knobs D (dep.speakerLead r) Δ_base := by
  intro w win B D ring
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  have hwin : 1 ≤ win := by dsimp only [win]; omega
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg B) dep.rate_pos.le
  have hbt0 : 0 ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r) := devBiasTol_nonneg hD0
  set tBase : ℕ → Time := fun i => PathSample.requestAt θ ω dep r i
  set tcb : ℕ → Time := fun i => ((unifiedWorld dep p).speaker r).asked i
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
    rw [hdiff] at hsb
    exact hsb
  obtain ⟨j₀, hj₀_lo, hj₀_hi, hdel_j₀⟩ := hAcc
  have hpg : pauseGateAccepts win (gateTol physRateBound win D) D
      (ringValue D Prod.fst ring) j₀ = true :=
    pauseGateAccepts_true_of_delay_le θ ω hreg (dep.host r) hwin hD0 hb hj₀_lo hj₀_hi
      hge htBase_step hdel_j₀ (unifiedOutSafeRep dep knobs w r)
  obtain ⟨e, he⟩ := deviceFilterWithSlow_isSome_of_accepts (slowCap := knobs.devSlowCap)
    (slowMinAnchors := knobs.slowMinAnchors) (stride := stride) hb hj₀_lo hj₀_hi hpg slowRing
  refine ⟨e, he, fun k hk_lo hk_hi => ?_⟩
  have hsafe := deviceFilterWithSlow_origin_err_of_safe θ ω hreg (dep.host r) hwin hD0
    hk.cbJitterTol_nonneg hbt0 hb hge htBase_step hRef
    (fun i => (w.speaker r).reported i) slowRing he
  obtain ⟨hbRef_lo, hbRef_hi, hslope_bd, horig_err⟩ := hsafe
  set ch := PathSample.hostReading θ ω (dep.host r)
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
      hostReading_devTimeOf_drift θ ω hreg dep (dep.host r) (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r))
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate)
  have hout_drift : |(ch (PathSample.outAt θ ω dep r k)
      - ch (PathSample.outAt θ ω dep r (e.refBlock * B)))
      - ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((win : ℝ) * D) := by
    have hsub : (k : ℝ) / dep.rate - ((e.refBlock * B : ℕ) : ℝ) / dep.rate
        = (k : ℝ) / dep.rate - (e.refBlock : ℝ) * D := by dsimp only [D]; push_cast; ring
    have hd := hostReading_devTimeOf_drift θ ω hreg dep (dep.host r) (some (dep.device r))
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
  have htri : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    have h1 := abs_add_le (a - b - c) d
    have h2 := abs_sub (a - b) c
    have h3 := abs_sub a b
    linarith
  calc |e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + dep.speakerLead r)
        - ((ch (PathSample.outAt θ ω dep r (e.refBlock * B)) - ch (tBase e.refBlock))
          - dep.speakerLead r)
        - ((ch (PathSample.outAt θ ω dep r k) - ch (PathSample.outAt θ ω dep r (e.refBlock * B)))
          - ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
        + e.devSlope * ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
      ≤ _ := htri _ _ _ _
    _ ≤ unifiedDevReadErr knobs D (dep.speakerLead r) Δ_base := by
      dsimp only [unifiedDevReadErr, win]
      nlinarith only [horig_err, hlead_drift, hout_drift, hsl_term]

/-- **Capture device-filter `readAt` & clamped `capRead` bound (`unifiedCapRead_err_of_window`):**
for capture block `b` on `dep.sender` with `2 * win ≤ b + 1`, if at least one block
`j₀ ∈ [b + 1 - win, b]` has callback delay `≤ (D_c / 2) * exp (-κ)` and every block
`j ∈ [b + 1 - win, b]` has a reference block `i ∈ [j - win, j]` with delay `≤ Δ_base`, then
`deviceFilterWithSlow` returns `some e`, `rawCapRead = e.readAt dep.rate D_c (b * B_c)` lies within
`unifiedDevReadErr knobs D_c (-D_c) Δ_base + 1 / dep.rate` of `ch (captureAt (b * B_c))`, AND
whenever `w.source.kept b = true`, the clamped `capRead = max (now - 2 * capBufDur) (min now
rawCapRead)` satisfies the EXACT same error bound! -/
theorem unifiedCapRead_err_of_window [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    {stride b : ℕ} {Δ_base : ℝ}
    (hb : 2 * (2 * (knobs.devWinHalf : ℕ) + 1) ≤ b + 1)
    (hAcc : ∃ j₀, b + 1 - (2 * (knobs.devWinHalf : ℕ) + 1) ≤ j₀ ∧ j₀ ≤ b ∧
      (unifiedWorld dep p).source.handed j₀
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((j₀ + 1) * dep.devBlockSize none - 1)
        ≤ (((dep.devBlockSize none : ℝ) / dep.rate) / 2) * Real.exp (-maxClockLogRate))
    (hRef : ∀ j, b + 1 - (2 * (knobs.devWinHalf : ℕ) + 1) ≤ j → j ≤ b →
      ∃ i, j - (2 * (knobs.devWinHalf : ℕ) + 1) ≤ i ∧ i ≤ j ∧
        (unifiedWorld dep p).source.handed i
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((i + 1) * dep.devBlockSize none - 1) ≤ Δ_base)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock dep.sender).read (w.source.handed i))
      (unifiedCapSafeRep dep knobs w) b
    let now := (w.clock dep.sender).read (w.source.handed b)
    let capErr := unifiedDevReadErr knobs D (-D) Δ_base + 1 / dep.rate
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ |e.readAt dep.rate D (b * B) - (w.clock dep.sender).read (w.source.capture (b * B))|
          ≤ capErr
      ∧ (w.source.kept b = true →
          |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
              - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr) := by
  intro w cfg win B D ring now capErr
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  have hwin : 1 ≤ win := by dsimp only [win]; omega
  have hBpos : 1 ≤ B := dep.devBlockSize_pos none
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg B) dep.rate_pos.le
  have hbt0 : 0 ≤ devBiasTol knobs.biasTolFloor D (-D) := devBiasTol_nonneg hD0
  set tBase : ℕ → Time := fun i => PathSample.captureAt θ ω dep ((i + 1) * B - 1)
  set tcb : ℕ → Time := fun i => w.source.handed i
  have hge : ∀ i, tBase i ≤ tcb i := fun i => w.source.handed_after i
  have htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i
      ∧ tBase k - tBase i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
    intro i k hik
    have hnat : (i + 1) * B - 1 ≤ (k + 1) * B - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B (Nat.add_le_add_right hik 1)) 1
    have hle : (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate ≤ (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnat) dep.rate_pos.le
    have hsub_nat : (((k + 1) * B - 1 : ℕ) : ℝ) - (((i + 1) * B - 1 : ℕ) : ℝ)
        = ((k : ℝ) - (i : ℝ)) * (B : ℝ) := by
      have hi1 : 1 ≤ (i + 1) * B := by nlinarith
      have hk1 : 1 ≤ (k + 1) * B := by nlinarith
      rw [Nat.cast_sub hk1, Nat.cast_sub hi1]; push_cast; ring
    have hdiff : (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate - (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate
        = ((k : ℝ) - (i : ℝ)) * D := by
      dsimp only [D]; rw [← sub_div, hsub_nat]; ring
    have hsb := devTimeOf_sub_bounds θ ω hreg dep none 0 hle
    rw [hdiff] at hsb
    exact hsb
  obtain ⟨j₀, hj₀_lo, hj₀_hi, hdel_j₀⟩ := hAcc
  have hpg : pauseGateAccepts win (gateTol physRateBound win D) D
      (ringValue D Prod.fst ring) j₀ = true :=
    pauseGateAccepts_true_of_delay_le θ ω hreg dep.sender hwin hD0 hb hj₀_lo hj₀_hi
      hge htBase_step hdel_j₀ (unifiedCapSafeRep dep knobs w)
  obtain ⟨e, he⟩ := deviceFilterWithSlow_isSome_of_accepts (slowCap := knobs.devSlowCap)
    (slowMinAnchors := knobs.slowMinAnchors) (stride := stride) hb hj₀_lo hj₀_hi hpg slowRing
  have hsafe := deviceFilterWithSlow_origin_err_of_safe θ ω hreg dep.sender hwin hD0
    hk.cbJitterTol_nonneg hbt0 hb hge htBase_step hRef
    (fun i => w.source.reported i) slowRing he
  obtain ⟨hbRef_lo, hbRef_hi, hslope_bd, horig_err⟩ := hsafe
  set ch := PathSample.hostReading θ ω dep.sender
  have hraw_err : |e.readAt dep.rate D (b * B) - ch (PathSample.captureAt θ ω dep (b * B))|
      ≤ capErr := by
    have hdiff_b : 0 ≤ ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D
        ∧ ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D ≤ (win : ℝ) * D := by
      have h1 : (e.refBlock : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbRef_hi
      have h2 : (b : ℝ) - (e.refBlock : ℝ) ≤ (win : ℝ) := by
        have : b ≤ e.refBlock + win := by omega
        have : (b : ℝ) ≤ (e.refBlock : ℝ) + (win : ℝ) := by exact_mod_cast this
        linarith
      have heq : ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D
          = ((b : ℝ) - (e.refBlock : ℝ)) * D := by dsimp only [D]; push_cast; ring
      rw [heq]; exact ⟨mul_nonneg (by linarith) hD0, mul_le_mul_of_nonneg_right h2 hD0⟩
    have hstep_bref : |(ch (tBase e.refBlock) - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
        - (D - 1 / dep.rate)| ≤ (Real.exp (2 * maxClockLogRate) - 1) * D := by
      have hsub_nat : (((e.refBlock + 1) * B - 1 : ℕ) : ℝ) - ((e.refBlock * B : ℕ) : ℝ)
          = (B : ℝ) - 1 := by
        have h1 : 1 ≤ (e.refBlock + 1) * B := by nlinarith
        rw [Nat.cast_sub h1]; push_cast; ring
      have hsub : (((e.refBlock + 1) * B - 1 : ℕ) : ℝ) / dep.rate
          - ((e.refBlock * B : ℕ) : ℝ) / dep.rate = D - 1 / dep.rate := by
        dsimp only [D]; rw [← sub_div, hsub_nat, sub_div]
      have hnn : 0 ≤ D - 1 / dep.rate := by
        dsimp only [D]; rw [← sub_div]
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hBpos
        exact div_nonneg (by linarith) dep.rate_pos.le
      have hd := hostReading_devTimeOf_drift θ ω hreg dep dep.sender none 0
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate)
        ((((e.refBlock + 1) * B - 1 : ℕ) : ℝ) / dep.rate)
      rw [hsub, abs_of_nonneg hnn] at hd
      have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
      have hleD : D - 1 / dep.rate ≤ D := by
        have : 0 ≤ 1 / dep.rate := div_nonneg zero_le_one dep.rate_pos.le; linarith
      exact hd.trans (mul_le_mul_of_nonneg_left hleD hkap_nn)
    have hcap_drift : |(ch (PathSample.captureAt θ ω dep (b * B))
        - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
        - (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
        ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((win : ℝ) * D) := by
      have hsub : ((b * B : ℕ) : ℝ) / dep.rate - ((e.refBlock * B : ℕ) : ℝ) / dep.rate
          = ((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D := by
        dsimp only [D]; push_cast; ring
      have hd := hostReading_devTimeOf_drift θ ω hreg dep dep.sender none 0
        (((e.refBlock * B : ℕ) : ℝ) / dep.rate) (((b * B : ℕ) : ℝ) / dep.rate)
      rw [hsub, abs_of_nonneg hdiff_b.1] at hd
      have hkap_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
      exact hd.trans (mul_le_mul_of_nonneg_left hdiff_b.2 hkap_nn)
    have hsl_term : |e.devSlope * (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D)|
        ≤ maxRelSkew * ((win : ℝ) * D) := by
      rw [abs_mul, abs_of_nonneg hdiff_b.1]
      have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
      exact mul_le_mul hslope_bd hdiff_b.2 hdiff_b.1 hmrs0
    have hde : e.readAt dep.rate D (b * B) - ch (PathSample.captureAt θ ω dep (b * B))
        = (e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + (-D)))
          + ((ch (tBase e.refBlock) - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
            - (D - 1 / dep.rate))
          - ((ch (PathSample.captureAt θ ω dep (b * B))
              - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
            - (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
          + e.devSlope * (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D)
          - 1 / dep.rate := by
      unfold DevEst.readAt; ring
    rw [hde]
    have htri : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ,
        |a₁ + a₂ - a₃ + a₄ - a₅| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := fun a₁ a₂ a₃ a₄ a₅ => by
      have h1 := abs_sub (a₁ + a₂ - a₃ + a₄) a₅
      have h2 := abs_add_le (a₁ + a₂ - a₃) a₄
      have h3 := abs_sub (a₁ + a₂) a₃
      have h4 := abs_add_le a₁ a₂
      linarith
    have h1r_abs : |1 / dep.rate| = 1 / dep.rate :=
      abs_of_nonneg (div_nonneg zero_le_one dep.rate_pos.le)
    have habsD : |-D| = D := by rw [abs_neg, abs_of_nonneg hD0]
    calc |e.origin + (e.refBlock : ℝ) * D - (ch (tBase e.refBlock) + (-D))
          + ((ch (tBase e.refBlock) - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
            - (D - 1 / dep.rate))
          - ((ch (PathSample.captureAt θ ω dep (b * B))
              - ch (PathSample.captureAt θ ω dep (e.refBlock * B)))
            - (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D))
          + e.devSlope * (((b * B : ℕ) : ℝ) / dep.rate - (e.refBlock : ℝ) * D)
          - 1 / dep.rate|
        ≤ _ := htri _ _ _ _ _
      _ ≤ capErr := by
        dsimp only [capErr, unifiedDevReadErr, win]; rw [habsD]
        nlinarith only [horig_err, hstep_bref, hcap_drift, hsl_term, h1r_abs]
  refine ⟨e, he, hraw_err, fun hkept => ?_⟩
  set ctrue := ch (PathSample.captureAt θ ω dep (b * B))
  have htrue_le_now : ctrue ≤ now := by
    have h1 : b * B ≤ (b + 1) * B - 1 := by
      have : b * B + 1 ≤ (b + 1) * B := by nlinarith
      omega
    have h2 : PathSample.captureAt θ ω dep (b * B) ≤ tcb b :=
      (PathSample.captureAt_strictMono θ ω hreg dep |>.monotone h1).trans (hge b)
    exact (w.clock dep.sender).strictMono.monotone h2
  have hlo_le_true : now - 2 * cfg.capBufDur ≤ ctrue := by
    have hlt : tcb b < PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B) := by
      change decide (tcb b < PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B)) = true
        at hkept
      exact of_decide_eq_true hkept
    have hch_lt : now ≤ ch (PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B)) :=
      (w.clock dep.sender).strictMono.monotone hlt.le
    have hbuf_eq : ((b + dep.captureBuffer) * B : ℕ) / dep.rate - ((b * B : ℕ) : ℝ) / dep.rate
        = cfg.capBufDur := by
      dsimp only [cfg, UnifiedConfig.capBufDur, UnifiedConfig.blockDur, UnifiedConfig.capBlock,
        UnifiedConfig.ofDeployment]
      rw [Nat.max_eq_right hBpos]; push_cast; ring
    have hbuf_nn : 0 ≤ cfg.capBufDur := by
      dsimp only [cfg, UnifiedConfig.capBufDur, UnifiedConfig.blockDur, UnifiedConfig.ofDeployment]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
    have hdrift := hostReading_devTimeOf_drift θ ω hreg dep dep.sender none 0
      (((b * B : ℕ) : ℝ) / dep.rate) ((((b + dep.captureBuffer) * B : ℕ) : ℝ) / dep.rate)
    have hsub_eq : (((b + dep.captureBuffer) * B : ℕ) : ℝ) / dep.rate
        - ((b * B : ℕ) : ℝ) / dep.rate = cfg.capBufDur := by
      dsimp only [cfg, UnifiedConfig.capBufDur, UnifiedConfig.blockDur, UnifiedConfig.capBlock,
        UnifiedConfig.ofDeployment]
      rw [Nat.max_eq_right hBpos]; push_cast; ring
    rw [hsub_eq, abs_of_nonneg hbuf_nn] at hdrift
    have he2_le : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have h1 := exp_two_kappa_sub_one_le_physSlope
      unfold physRateBound at h1; linarith
    have h2 := (abs_le.mp hdrift).2
    dsimp only [ch, ctrue, PathSample.captureAt] at hch_lt ⊢
    nlinarith only [hch_lt, h2, he2_le, hbuf_nn]
  -- Clamping `rawCapRead` into `[now - 2 * capBufDur, now] ∋ ctrue` never increases `|· - ctrue|`.
  set raw := e.readAt dep.rate D (b * B)
  have hclamp : |max (now - 2 * cfg.capBufDur) (min now raw) - ctrue| ≤ |raw - ctrue| := by
    rw [abs_le]
    have h1 := (abs_le.mp (le_refl |raw - ctrue|)).1
    have h2 := (abs_le.mp (le_refl |raw - ctrue|)).2
    constructor
    · refine le_trans ?_ (sub_le_sub_right (le_max_right _ _) ctrue)
      by_cases hle : now ≤ raw
      · rw [min_eq_left hle]; linarith [abs_nonneg (raw - ctrue)]
      · rw [min_eq_right (le_of_not_ge hle)]; linarith
    · rw [sub_le_iff_le_add]
      refine max_le (by linarith [abs_nonneg (raw - ctrue)]) ?_
      exact (min_le_right _ _).trans (by linarith)
  exact hclamp.trans hraw_err

end DeviceFilterSafeBound

/-! ## Section 2: Causal Probe, Edge, and Sync Invariants Along `unifiedSolution` Runs -/

section CausalEdgesAndSyncInv

variable [DecidableEq H]

/-- Causal physical probe witness on `UnifiedWorld` with all four true timestamps `≤ t_cap`. -/
def CausalProbe (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (x : EdgeObs ℝ)
    (t_cap : Time) : Prop :=
  ∃ hp : PhysicalProbe θ ω i j x,
    hp.t₁ < hp.t₂ ∧ hp.t₂ ≤ hp.t₃ ∧ hp.t₃ < hp.t₄ ∧ hp.t₄ ≤ t_cap

theorem CausalProbe.mono {θ : HyperPaths H R} {ω : DynPaths H R} {i j : H} {x : EdgeObs ℝ}
    {t₁ t₂ : Time} (h : CausalProbe θ ω i j x t₁) (hle : t₁ ≤ t₂) :
    CausalProbe θ ω i j x t₂ := by
  obtain ⟨hp, h12, h23, h34, h4⟩ := h
  exact ⟨hp, h12, h23, h34, h4.trans hle⟩

/-- Causal peer edge estimate produced by `unifiedPeerEdge` on `(u, v)` at or before `t_cap`. -/
def CausalPeerEdge (θ : HyperPaths H R) (ω : DynPaths H R) (P : ProtocolParams ℝ)
    (u v : H) (e : EdgeEst ℝ) (t_cap : Time) : Prop :=
  u ≠ v ∧ 0 < e.minRtt ∧ |e.slope| ≤ maxRelSkew
    ∧ e.refTime ≤ PathSample.hostReading θ ω u t_cap
    ∧ ∀ (t_now : Time) (W_age : ℝ), 0 ≤ W_age →
        |PathSample.hostReading θ ω u t_now - e.refTime| ≤ W_age →
        |e.offsetAt (PathSample.hostReading θ ω u t_now)
          - (PathSample.hostReading θ ω v t_now - PathSample.hostReading θ ω u t_now)|
          ≤ (Real.exp (2 * maxClockLogRate) / 2) * e.minRtt
            + (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
                * (P.adaptTime + W_age + P.maxReplyLag / 2)

omit [DecidableEq H] in
theorem CausalPeerEdge.mono {θ : HyperPaths H R} {ω : DynPaths H R} (hreg : PathsRegular θ ω)
    {P : ProtocolParams ℝ} {u v : H} {e : EdgeEst ℝ} {t₁ t₂ : Time}
    (h : CausalPeerEdge θ ω P u v e t₁) (hle : t₁ ≤ t₂) :
    CausalPeerEdge θ ω P u v e t₂ := by
  obtain ⟨hne, hrtt, hsl, href, herr⟩ := h
  exact ⟨hne, hrtt, hsl, href.trans ((PathSample.hostReading_strictMono θ ω hreg u).monotone hle),
    herr⟩

/-- Helper: `unifiedPeerEdge` on causal probes produces a `CausalPeerEdge`, and when all probes
satisfy `now - adaptTime ≤ x.sendTime`, also satisfies `now - adaptTime ≤ e.refTime`. -/
theorem unifiedPeerEdge_causal (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    {knobs : UnifiedKnobs ℝ} {P : ProtocolParams ℝ} {u v : H} {t_e : Time}
    {xs : List (EdgeObs ℝ)} {e : EdgeEst ℝ}
    (hne : u ≠ v) (hA0 : 0 ≤ P.adaptTime) (hrlag0 : 0 ≤ P.maxReplyLag) (hrtt0 : 0 < P.rttFloor)
    (hphys : ∀ x ∈ xs, CausalProbe θ ω u v x t_e)
    (he : unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac
      P (PathSample.hostReading θ ω u t_e) xs = some e) :
    CausalPeerEdge θ ω P u v e t_e
      ∧ ((∀ x ∈ xs, PathSample.hostReading θ ω u t_e - P.adaptTime ≤ x.sendTime) →
          PathSample.hostReading θ ω u t_e - P.adaptTime ≤ e.refTime) := by
  set now_e := PathSample.hostReading θ ω u t_e
  set tCut := now_e - P.adaptTime
  have hmono_u := (PathSample.hostReading_strictMono θ ω hreg u).monotone
  have hprobe_le : ∀ x ∈ xs, x.sendTime ≤ x.recvTime ∧ x.recvTime ≤ now_e := fun x hx => by
    obtain ⟨hp, h12, h23, h34, h4⟩ := hphys x hx
    rw [hp.hsend, hp.hrecv]
    exact ⟨hmono_u (by linarith), hmono_u h4⟩
  have hphys_val : ∀ x ∈ validExchanges P.maxReplyLag xs, Nonempty (PhysicalProbe θ ω u v x) :=
    fun x hx => by
      obtain ⟨hp, _⟩ := hphys x (List.mem_filter.mp hx).1
      exact ⟨hp⟩
  have hrec_le : ∀ x ∈ (validExchanges P.maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      x.sendTime ≤ now_e ∧ x.recvTime ≤ now_e := fun x hx => by
    have h1 := hprobe_le x (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    exact ⟨h1.1.trans h1.2, h1.2⟩
  have hW_eq : P.adaptTime = now_e - tCut := by dsimp only [tCut]; ring
  have hcausal : ∀ (t_now : Time) (W_age : ℝ), 0 ≤ W_age →
      |PathSample.hostReading θ ω u t_now - e.refTime| ≤ W_age →
      |e.slope| ≤ maxRelSkew
        ∧ |e.offsetAt (PathSample.hostReading θ ω u t_now)
            - (PathSample.hostReading θ ω v t_now - PathSample.hostReading θ ω u t_now)|
            ≤ (Real.exp (2 * maxClockLogRate) / 2) * e.minRtt
              + (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
                  * (P.adaptTime + W_age + P.maxReplyLag / 2) :=
    fun t_now W_age hWage hage =>
      driftCompOneWayEst_causal_offset_err_le θ ω hreg hW_eq hA0 hWage hrlag0 hrtt0.le
        hphys_val hrec_le he t_now hage
  have hslope_bd : |e.slope| ≤ maxRelSkew := by
    have h0 := hcausal t_e |now_e - e.refTime| (abs_nonneg _) le_rfl
    exact h0.1
  -- Check `0 < e.minRtt`, `e.refTime ≤ now_e`, and lower bound on `e.refTime` in all 4 branches.
  have href_min : 0 < e.minRtt ∧ e.refTime ≤ now_e
      ∧ ((∀ x ∈ xs, tCut ≤ x.sendTime) → tCut ≤ e.refTime) := by
    unfold unifiedPeerEdge driftCompOneWayEst at he; dsimp only at he
    cases hmin : (validExchanges P.maxReplyLag xs).argmin EdgeObs.rtt with
    | none => simp [hmin] at he
    | some best =>
        have hbest_xs : best ∈ xs := (List.mem_filter.mp (List.argmin_mem hmin)).1
        have hbest_le := hprobe_le best hbest_xs
        have hbest_mid : best.sendTime ≤ best.midTime ∧ best.midTime ≤ now_e := by
          unfold EdgeObs.midTime; constructor <;> linarith
        rw [hmin] at he; dsimp only at he
        set recent := (validExchanges P.maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime)
        cases hrec : recent with
        | nil =>
            rw [hrec] at he; simp only [Option.some.injEq] at he; subst he
            exact ⟨lt_of_lt_of_le hrtt0 (le_max_left _ _), hbest_mid.2,
              fun hall => (hall best hbest_xs).trans hbest_mid.1⟩
        | cons r0 rs =>
            cases rs with
            | nil =>
                rw [hrec] at he; simp only [Option.some.injEq] at he; subst he
                have hr0_rec : r0 ∈ recent := hrec ▸ List.mem_cons_self
                have hr0_xs : r0 ∈ xs := (List.mem_filter.mp (List.mem_filter.mp hr0_rec).1).1
                have hr0_le := hprobe_le r0 hr0_xs
                have hr0_mid : r0.sendTime ≤ r0.midTime ∧ r0.midTime ≤ now_e := by
                  unfold EdgeObs.midTime; constructor <;> linarith
                exact ⟨lt_of_lt_of_le hrtt0 (le_max_left _ _), hr0_mid.2,
                  fun hall => (hall r0 hr0_xs).trans hr0_mid.1⟩
            | cons r1 rs' =>
                rw [hrec] at he; dsimp only at he
                cases hbp : bestSlopeCandPen (knobs.slopePenFrac * max 0 (now_e - tCut))
                    ((slopeGrid knobs.slopeGridHalf
                      ++ pairSlopeKnots knobs.knotEnds (r0 :: r1 :: rs')).filterMap
                        (evalSlopeCand now_e (r0 :: r1 :: rs'))) with
                | none =>
                    rw [hbp] at he; simp only [Option.some.injEq] at he; subst he
                    exact ⟨lt_of_lt_of_le hrtt0 (le_max_left _ _), hbest_mid.2,
                      fun hall => (hall best hbest_xs).trans hbest_mid.1⟩
                | some cand =>
                    rcases cand with ⟨rttEst, offEst, sEst⟩
                    rw [hbp] at he; simp only [Option.some.injEq] at he; subst he
                    exact ⟨lt_of_lt_of_le hrtt0 (le_max_left _ _), le_rfl,
                      fun _ => by dsimp only [tCut]; linarith⟩
  exact ⟨⟨hne, href_min.1, hslope_bd, href_min.2.1,
      fun t_now W_age hWage hage => (hcausal t_now W_age hWage hage).2⟩,
    href_min.2.2⟩

/-- **Symbolic additive error ceiling for indirect `.edgeReport` edges
(`unifiedIndirectEdgeAddErr`):** explicit symbolic function of `P` and direct-edge RTT cap `R_all`,
zero hardcoded constants and zero `1 / rttFloor` amplification. -/
def unifiedIndirectEdgeAddErr (P : ProtocolParams ℝ) (R_all : ℝ) : ℝ :=
  let γ := Real.exp (2 * maxClockLogRate) - 1
  let γm := γ + maxRelSkew
  let γ2m := γ + 2 * maxRelSkew
  let Δ_eo := (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor R_all
    + γm * (2 * P.adaptTime + P.tick + P.maxReplyLag / 2)
  γm * ((1 + Real.exp (2 * maxClockLogRate)) * P.adaptTime + P.maxReplyLag / 2)
    + maxRelSkew * γ * P.adaptTime + 2 * γ2m * Δ_eo

/-- Direct-edge additive error is bounded by `unifiedIndirectEdgeAddErr P R_all`. -/
theorem directEdge_addErr_le_indirect (P : ProtocolParams ℝ) {R_all : ℝ}
    (hA0 : 0 ≤ P.adaptTime) (htick0 : 0 ≤ P.tick) (hrlag0 : 0 ≤ P.maxReplyLag)
    (hrtt0 : 0 ≤ P.rttFloor) :
    (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew) * (2 * P.adaptTime + P.maxReplyLag / 2)
      ≤ unifiedIndirectEdgeAddErr P R_all := by
  unfold unifiedIndirectEdgeAddErr; dsimp only
  have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hγ0 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by linarith
  have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  have hmax0 : 0 ≤ max P.rttFloor R_all := le_trans hrtt0 (le_max_left _ _)
  have hΔ0 : 0 ≤ (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor R_all
      + (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
          * (2 * P.adaptTime + P.tick + P.maxReplyLag / 2) := by
    nlinarith only [hge1, hγ0, hmrs0, hmax0, hA0, htick0, hrlag0]
  have h1 : 0 ≤ maxRelSkew * (Real.exp (2 * maxClockLogRate) - 1) * P.adaptTime :=
    mul_nonneg (mul_nonneg hmrs0 hγ0) hA0
  have h2 : 0 ≤ 2 * (Real.exp (2 * maxClockLogRate) - 1 + 2 * maxRelSkew) *
      ((Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor R_all
        + (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
            * (2 * P.adaptTime + P.tick + P.maxReplyLag / 2)) :=
    mul_nonneg (by linarith) hΔ0
  have h3 : (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
        * (2 * P.adaptTime + P.maxReplyLag / 2)
      ≤ (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
          * ((1 + Real.exp (2 * maxClockLogRate)) * P.adaptTime + P.maxReplyLag / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hge1, hA0]) (by linarith)
  linarith only [h1, h2, h3]

omit [DecidableEq H] in
/-- **Indirect `.edgeReport` offset error bound (`causalIndirectEdge_offset_err_le`):**
if `(orig, peer, e)` was stored on `dep.sender` at time `t_rx ≤ t_now` from `e_raw` and direct edge
`eo` (`eo.minRtt ≤ max P.rttFloor R_all`), and `e` is fresh at `t_now` (`cs t_now - adaptTime ≤
e.refTime`), then `|e.offsetAt (cs t_now) - (c_peer t_now - c_orig t_now)|` is bounded by
`(exp(2κ)/2) * max P.rttFloor e.minRtt + unifiedIndirectEdgeAddErr P R_all`! -/
theorem causalIndirectEdge_offset_err_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (P : ProtocolParams ℝ)
    {orig peer : H} {t_rx t_now : Time} {e_raw eo : EdgeEst ℝ} {R_all : ℝ}
    (hA0 : 0 ≤ P.adaptTime) (htick0 : 0 ≤ P.tick) (hrx_le : t_rx ≤ t_now)
    (hraw : CausalPeerEdge θ ω P orig peer e_raw t_rx)
    (heo : CausalPeerEdge θ ω P dep.sender orig eo t_rx)
    (heo_fresh : PathSample.hostReading θ ω dep.sender t_rx - P.adaptTime - P.tick ≤ eo.refTime)
    (heo_rtt : eo.minRtt ≤ max P.rttFloor R_all)
    (he_fresh : PathSample.hostReading θ ω dep.sender t_now - P.adaptTime
      ≤ min (PathSample.hostReading θ ω dep.sender t_rx)
          (e_raw.refTime - eo.offsetAt (PathSample.hostReading θ ω dep.sender t_rx))) :
    let cs := PathSample.hostReading θ ω dep.sender
    let ref := min (cs t_rx) (e_raw.refTime - eo.offsetAt (cs t_rx))
    let e : EdgeEst ℝ := ⟨e_raw.off, e_raw.slope, ref, e_raw.minRtt⟩
    |e.offsetAt (cs t_now)
      - (PathSample.hostReading θ ω peer t_now - PathSample.hostReading θ ω orig t_now)|
      ≤ (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor e.minRtt
        + unifiedIndirectEdgeAddErr P R_all := by
  intro cs ref e
  set cu := PathSample.hostReading θ ω orig
  set cv := PathSample.hostReading θ ω peer
  set γ := Real.exp (2 * maxClockLogRate) - 1
  have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hγ0 : 0 ≤ γ := by dsimp only [γ]; linarith
  have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
  have hcs_le : cs t_rx ≤ cs t_now :=
    (PathSample.hostReading_strictMono θ ω hreg dep.sender).monotone hrx_le
  have href_le_rx : ref ≤ cs t_rx := min_le_left _ _
  have hdt_now_rx : 0 ≤ cs t_now - cs t_rx ∧ cs t_now - cs t_rx ≤ P.adaptTime :=
    ⟨by linarith, by linarith⟩
  have hdt_now_ref : 0 ≤ cs t_now - ref ∧ cs t_now - ref ≤ P.adaptTime :=
    ⟨by linarith, by linarith⟩
  -- 1. Bound `Δ := |eo.offsetAt (cs t_rx) - (cu t_rx - cs t_rx)| ≤ Δ_eo`.
  have heo_age : |cs t_rx - eo.refTime| ≤ P.adaptTime + P.tick := by
    rw [abs_le]; exact ⟨by linarith [heo.2.2.2.1], by linarith⟩
  have hΔ_bound := heo.2.2.2.2 t_rx (P.adaptTime + P.tick) (by linarith) heo_age
  set Δ := |eo.offsetAt (cs t_rx) - (cu t_rx - cs t_rx)|
  set Δ_eo := (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor R_all
    + (γ + maxRelSkew) * (2 * P.adaptTime + P.tick + P.maxReplyLag / 2)
  have hΔ_le : Δ ≤ Δ_eo := by
    have hm := mul_le_mul_of_nonneg_left heo_rtt
      (by positivity : (0 : ℝ) ≤ Real.exp (2 * maxClockLogRate) / 2)
    dsimp only [Δ, Δ_eo, γ]; linarith
  -- 2. Bound `|ref - (e_raw.refTime - eo.offsetAt (cs t_rx))| ≤ Δ`.
  have href_gap : |(e_raw.refTime - eo.offsetAt (cs t_rx)) - ref| ≤ Δ := by
    by_cases hle : cs t_rx ≤ e_raw.refTime - eo.offsetAt (cs t_rx)
    · have href_eq : ref = cs t_rx := min_eq_left hle
      rw [href_eq, abs_of_nonneg (by linarith)]
      have h1 : (cu t_rx - cs t_rx) - eo.offsetAt (cs t_rx) ≤ Δ := by
        dsimp only [Δ]; rw [abs_sub_comm]; exact le_abs_self _
      linarith [hraw.2.2.2.1]
    · have href_eq : ref = e_raw.refTime - eo.offsetAt (cs t_rx) := min_eq_right (le_of_not_ge hle)
      rw [href_eq, sub_self, abs_zero]; exact abs_nonneg _
  -- 3. Bound `|(cu t_now - cs t_now) - (cu t_rx - cs t_rx)| ≤ γ * P.adaptTime`.
  have hoff_drift : |(cu t_now - cs t_now) - (cu t_rx - cs t_rx)| ≤ γ * P.adaptTime := by
    have hd : |(cu t_now - cs t_now) - (cu t_rx - cs t_rx)| ≤ γ * |cs t_now - cs t_rx| :=
      hostOffset_diff_le_of_clockRead θ ω hreg dep.sender orig t_rx t_now
    rw [abs_of_nonneg hdt_now_rx.1] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hdt_now_rx.2 hγ0)
  -- 4. Bound `diffT := (cs t_now - ref) - (cu t_now - e_raw.refTime)`.
  set diffT := (cs t_now - ref) - (cu t_now - e_raw.refTime)
  have hdiffT_eq : diffT = ((e_raw.refTime - eo.offsetAt (cs t_rx)) - ref)
      + (eo.offsetAt (cs t_rx) - (cu t_rx - cs t_rx))
      - ((cu t_now - cs t_now) - (cu t_rx - cs t_rx)) := by
    dsimp only [diffT]; ring
  have hdiffT_abs : |diffT| ≤ 2 * Δ_eo + γ * P.adaptTime := by
    rw [hdiffT_eq]
    have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_sub (a + b) c, abs_add_le a b]
    have hs := htri ((e_raw.refTime - eo.offsetAt (cs t_rx)) - ref)
      (eo.offsetAt (cs t_rx) - (cu t_rx - cs t_rx))
      ((cu t_now - cs t_now) - (cu t_rx - cs t_rx))
    dsimp only [Δ] at href_gap hΔ_le
    linarith
  -- 5. Bound `|cu t_now - e_raw.refTime|` and apply `hraw`.
  have hWage_nn : 0 ≤ Real.exp (2 * maxClockLogRate) * P.adaptTime + 2 * Δ_eo := by
    have : 0 ≤ Δ_eo := le_trans (abs_nonneg _) hΔ_le
    nlinarith only [hge1, hA0, this]
  have hcu_age : |cu t_now - e_raw.refTime|
      ≤ Real.exp (2 * maxClockLogRate) * P.adaptTime + 2 * Δ_eo := by
    have hrew : cu t_now - e_raw.refTime = (cs t_now - ref) - diffT := by dsimp only [diffT]; ring
    rw [hrew]
    have h1 := abs_sub (cs t_now - ref) diffT
    rw [abs_of_nonneg hdt_now_ref.1] at h1
    dsimp only [γ] at hdiffT_abs
    linarith
  have hraw_err := hraw.2.2.2.2 t_now (Real.exp (2 * maxClockLogRate) * P.adaptTime + 2 * Δ_eo)
    hWage_nn hcu_age
  have hsl_err : |e_raw.slope * diffT| ≤ maxRelSkew * (2 * Δ_eo + γ * P.adaptTime) := by
    rw [abs_mul]
    exact mul_le_mul hraw.2.2.1 hdiffT_abs (abs_nonneg _) hmrs0
  have he_eq : e.offsetAt (cs t_now) - (cv t_now - cu t_now)
      = (e_raw.offsetAt (cu t_now) - (cv t_now - cu t_now)) + e_raw.slope * diffT := by
    dsimp only [e, diffT]; unfold EdgeEst.offsetAt; ring
  have hm_rtt : e_raw.minRtt ≤ max P.rttFloor e.minRtt := le_max_right _ _
  have hrtt_mul : (Real.exp (2 * maxClockLogRate) / 2) * e_raw.minRtt
      ≤ (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor e.minRtt :=
    mul_le_mul_of_nonneg_left hm_rtt (by positivity)
  rw [he_eq]
  have htri := abs_add_le (e_raw.offsetAt (cu t_now) - (cv t_now - cu t_now)) (e_raw.slope * diffT)
  unfold unifiedIndirectEdgeAddErr; dsimp only
  dsimp only [γ, Δ_eo] at hraw_err hsl_err ⊢
  nlinarith only [htri, hraw_err, hsl_err, hrtt_mul]

/-- Pairwise-distinct `(u, v)` key invariant for `st.edges`, bounding `edges.length ≤ |H|^2`. -/
theorem edges_length_le_card_sq [Fintype H] {edges : List (H × H × EdgeEst ℝ)}
    (hnd : (edges.map fun x => (x.1, x.2.1)).Nodup) :
    edges.length ≤ Fintype.card H * Fintype.card H := by
  have hlen : edges.length = (edges.map fun x => (x.1, x.2.1)).length := (List.length_map _).symm
  rw [hlen, ← List.toFinset_card_of_nodup hnd]
  calc (edges.map fun x => (x.1, x.2.1)).toFinset.card
      ≤ (Finset.univ : Finset (H × H)).card := Finset.card_le_univ _
    _ = Fintype.card H * Fintype.card H := by rw [Finset.card_univ, Fintype.card_prod]

omit [DecidableEq H] in
theorem edges_nodup_filter {edges : List (H × H × EdgeEst ℝ)}
    (hnd : (edges.map fun x => (x.1, x.2.1)).Nodup) (p : H × H × EdgeEst ℝ → Bool) :
    ((edges.filter p).map fun x => (x.1, x.2.1)).Nodup :=
  hnd.sublist ((List.filter_sublist).map _)

theorem edges_nodup_setEdge {edges : List (H × H × EdgeEst ℝ)}
    (hnd : (edges.map fun x => (x.1, x.2.1)).Nodup) (u v : H) (e : EdgeEst ℝ) :
    ((setEdge edges u v e).map fun x => (x.1, x.2.1)).Nodup := by
  unfold setEdge
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨edges_nodup_filter hnd _, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
  simp only [List.mem_singleton] at hb; subst hb; subst heq
  obtain ⟨x, hx, hpair⟩ := List.mem_map.mp ha
  have hflt := (List.mem_filter.mp hx).2
  simp only [Prod.mk.injEq] at hpair
  simp [hpair.1, hpair.2] at hflt

private theorem unifiedHostStateAt_succ_cases_dev (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)
        = unifiedHostStateAt dep lookahead c u knobs w la h n
      ∨ ∃ obs : Observation H R (Msg H R ℝ × CodedSend),
          unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)
            = (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
                (paramsOfDeployment dep lookahead c u knobs) h
                (unifiedHostStateAt dep lookahead c u knobs w la h n)
                (toHostEvent ⟨(w.clock h).read
                  ((unifiedSolution dep lookahead c u knobs).eventTime w la n), obs⟩)).1 := by
  set σ := unifiedSolution dep lookahead c u knobs
  obtain ⟨h₀, obs, hv, _, _⟩ := states_succ_cases σ w la n
  by_cases hh : h = h₀
  · subst hh
    right; refine ⟨obs, ?_⟩
    unfold unifiedHostStateAt; rw [hv, Function.update_self, List.map_append, List.map_singleton]
    unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  · left; unfold unifiedHostStateAt; rw [hv, Function.update_of_ne hh]

/-- Event-dispatch core of `unifiedStepHost` taking the pre-initialized host state `st0` as a
free parameter (keeps `st0` opaque and prevents record-update expansion in invariant proofs). -/
def unifiedStepOutcomeCore (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (st0 : UnifiedState H R ℝ) (now : ℝ) (obs : Obs H R ℝ) : UnifiedOutcome H R ℝ :=
  match obs with
  | .handed frames reported => unifiedStepHanded cfg up h st0 now frames reported
  | .asked r outputs reported =>
      unifiedStepAsked Nat.floor cfg up h st0 now r outputs reported
  | .received origin contents brought stamp =>
      unifiedStepReceived cfg up h st0 now origin contents brought stamp
  | .timer => unifiedStepTimer cfg up h st0 now

theorem unifiedStepHost_state_fields (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1
    let st0 := if st.ticking then st else { st with epochStart := ev.reading }
    let o := unifiedStepOutcomeCore cfg up h st0 ev.reading ev.obs
    st'.probes = o.state.probes ∧ st'.edges = o.state.edges ∧ st'.blue = o.state.blue
      ∧ st'.blueRef = o.state.blueRef ∧ st'.sync = o.state.sync ∧ st'.ready = o.state.ready
      ∧ st'.pend = o.state.pend ∧ st'.ticking = true := by
  unfold unifiedStepHost unifiedStepOutcomeCore
  cases ev with
  | mk now obs => cases obs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `unifiedStepReceived` keeps `edges` unchanged except on `pong` (`setEdge`) and `edgeReport`
(`setEdge`). -/
theorem unifiedStepReceived_edges_nodup (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (st0 : UnifiedState H R ℝ) (now : ℝ) (orig : H) (contents : Msg H R ℝ) (brought : List ℕ)
    (stamp : ℝ) (h0 : (st0.edges.map fun x => (x.1, x.2.1)).Nodup) :
    ((unifiedStepReceived cfg up h st0 now orig contents brought stamp).state.edges.map
      fun x => (x.1, x.2.1)).Nodup := by
  unfold unifiedStepReceived
  cases contents with
  | ping _ =>
      dsimp only; split_ifs <;> exact h0
  | pong _ _ _ =>
      dsimp only [unifiedReceivePong]
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]
        cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
          up.base now _ with
        | none => exact h0
        | some e => exact edges_nodup_setEdge h0 _ _ _
      · simp only [hh, ↓reduceIte]; split_ifs <;> exact h0
  | edgeReport peer e =>
      dsimp only; split_ifs
      · exact edges_nodup_setEdge h0 _ _ _
      · exact h0
  | sync info =>
      dsimp only
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; exact h0
      · simp only [hh, ↓reduceIte]; unfold unifiedApplySync; dsimp only; split_ifs <;> exact h0
  | audio _ _ _ _ _ info =>
      dsimp only
      by_cases hh : h = cfg.sender ∨ orig ≠ cfg.sender
      · simp only [hh, ↓reduceIte]; exact h0
      · simp only [hh, ↓reduceIte]
        have happ : ∀ (s : UnifiedState H R ℝ),
            (unifiedApplySync up.knobs.latGrid s info).edges = s.edges := fun s => by
          unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
        have hrec : ∀ (s : UnifiedState H R ℝ) seq first capRead tgtLat,
            (unifiedReceiveAudio cfg up.knobs up.base h s now seq first capRead
              tgtLat brought).1.edges
              = s.edges := fun _ _ _ _ _ => rfl
        rw [hrec, happ]; exact h0
  | feedback _ _ _ =>
      dsimp only
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; exact h0
      · simp only [hh, ↓reduceIte]; exact h0

theorem unifiedHostStateAt_edges_nodup (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    ((unifiedHostStateAt dep lookahead c u knobs w la h n).edges.map fun x => (x.1, x.2.1)).Nodup
    := by
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  have hcore : ∀ (st0 : UnifiedState H R ℝ) (now : ℝ) (obs : Obs H R ℝ),
      (st0.edges.map fun x => (x.1, x.2.1)).Nodup →
      ((unifiedStepOutcomeCore cfg up h st0 now obs).state.edges.map
        fun x => (x.1, x.2.1)).Nodup := by
    intro st0 now obs h0
    cases obs with
    | handed _ _ => exact h0
    | asked _ _ _ => exact h0
    | timer =>
        dsimp only [unifiedStepOutcomeCore, unifiedStepTimer]
        by_cases hh : h = cfg.sender
        · simp only [hh, ↓reduceIte]; exact edges_nodup_filter h0 _
        · simp only [hh, ↓reduceIte]; exact h0
    | received orig contents brought stamp =>
        exact unifiedStepReceived_edges_nodup cfg up h st0 now orig contents brought stamp h0
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
      rcases unifiedHostStateAt_succ_cases_dev dep lookahead c u knobs w la h k with
        heq | ⟨obs, heq⟩
      · rw [heq]; exact ih
      · rw [heq, (unifiedStepHost_state_fields cfg up h _ _).2.1]
        exact hcore _ _ _ (by split_ifs <;> exact ih)

/-- `gateSends` returns a sublist of the candidate sends. -/
theorem gateSends_sublist {K : Type} [Sub K] [LinearOrder K] {budget : Lane → ℕ × ℕ}
    {cost : Option (ℕ × ℕ) → ℕ} {window now : K} {log : Lane → H → List (K × ℕ)}
    (cands : List (H × Msg H R K × Option (ℕ × ℕ))) :
    (gateSends budget cost window now log cands).2.Sublist cands := by
  have key : ∀ (cs : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)))
      (pre : List (H × Msg H R K × Option (ℕ × ℕ))),
      acc.2.Sublist pre →
      (cs.foldl (gateStep budget cost window now) acc).2.Sublist (pre ++ cs) := by
    intro cs
    induction cs with
    | nil => intro acc pre h; simpa using h
    | cons x xs ih =>
        intro acc pre h
        rw [List.foldl_cons]
        have heq : pre ++ x :: xs = (pre ++ [x]) ++ xs := by simp [List.append_assoc]
        rw [heq]
        refine ih _ (pre ++ [x]) ?_
        rcases gateStep_snd budget cost window now acc x with h1 | h1 <;> rw [h1]
        · exact h.append (List.Sublist.refl [x])
        · exact h.trans (List.sublist_append_left pre [x])
  unfold gateSends
  simpa using key cands (log, []) [] (List.Sublist.refl [])

/-- Every pending timer `tm` of host `h` at step `n` satisfies `c_h(tm.time) ≤ c_h(t_n) + tick`. -/
theorem unified_timer_time_le_now_add_tick (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R)
    (la : ℕ+) (n : ℕ) :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u knobs
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    ∀ tm ∈ (σ.states w la n).timers,
      (w.clock tm.host).read tm.time ≤ (w.clock tm.host).read (σ.eventTime w la n) + P.tick := by
  intro w σ P
  have htick_pos : 0 < P.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep) lookahead
      (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  have hstep_timers : ∀ (st : UnifiedState H R ℝ) (h₀ : H) (ev : HostEvent H R ℝ) (c0 : ℝ),
      c0 ∈ (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u knobs) h₀ st ev).2.timers →
      c0 = nextTimer Int.floor P.tick ev.reading := by
    intro st h₀ ev c0 hc0
    have hif : ∀ (b : Bool) (x : ℝ), c0 ∈ (if b = true then [x] else []) → c0 = x := by
      intro b x h; cases b <;> simp at h; exact h
    exact hif _ _ hc0
  have hhandle : ∀ (cs : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg H R ℝ × CodedSend)),
      (∀ tm ∈ cs.timers, (w.clock tm.host).read tm.time ≤ (w.clock tm.host).read t + P.tick) →
      ∀ tm ∈ (cs.handle σ w la h₀ t obs).timers,
        (w.clock tm.host).read tm.time ≤ (w.clock tm.host).read t + P.tick := by
    intro cs h₀ t obs hold tm htm
    have hfl_timers : ∀ (held : Finset ℕ) (l : List (H × (Msg H R ℝ × CodedSend)))
        (s : CodedState H R (Msg H R ℝ)),
        (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).timers
          = s.timers := by
      intro held l; induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
          intro s; rw [List.foldl_cons, ih]; unfold CodedState.send
          cases w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) <;> rfl
    unfold CodedState.handle CodedState.sendAll at htm; dsimp only at htm
    rw [hfl_timers] at htm
    rcases List.mem_append.mp htm with h1 | h2
    · exact hold tm h1
    · obtain ⟨c0, hc0, hmap⟩ := List.mem_filterMap.mp h2
      split_ifs at hmap with hlt
      obtain ⟨t0, hta, heq⟩ := Option.map_eq_some_iff.mp hmap
      subst heq
      have hread : (w.clock h₀).read t0 = c0 := Clock.read_timeAt hta
      dsimp only; rw [hread]
      have hc0_eq : c0 = nextTimer Int.floor P.tick ((w.clock h₀).read t) := by
        dsimp only [σ, unifiedSolution] at hc0
        rw [List.map_append, List.map_singleton] at hc0
        change c0 ∈ ((runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h₀
          ((cs.views h₀).map toHostEvent
            ++ [toHostEvent ⟨(w.clock h₀).read t, obs⟩])).2.toCodedAction
          P.fecK (UnifiedConfig.ofDeployment dep).capBlock).timers at hc0
        unfold runUnifiedHostStep at hc0
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hc0
        exact hstep_timers _ h₀ (toHostEvent ⟨(w.clock h₀).read t, obs⟩) c0 hc0
      rw [hc0_eq]; unfold nextTimer
      have hfl_le : ((⌊(w.clock h₀).read t / P.tick⌋ : ℤ) : ℝ) ≤ (w.clock h₀).read t / P.tick :=
        Int.floor_le _
      have hm := mul_le_mul_of_nonneg_right hfl_le htick_pos.le
      rw [div_mul_cancel₀ _ htick_pos.ne'] at hm
      push_cast; linarith
  induction n with
  | zero => intro tm htm; cases htm
  | succ k ih =>
      intro tm htm
      have hmono : ∀ h', (w.clock h').read (σ.eventTime w la k)
          ≤ (w.clock h').read (σ.eventTime w la (k + 1)) := fun h' =>
        (w.clock h').strictMono.monotone (σ.eventTime_mono w la (Nat.le_succ k))
      set cs := σ.states w la k
      obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
      have hev_eq : σ.eventTime w la k = (cs.toState.key w e₀).1 := by
        unfold CodedSolution.eventTime
        change (match earliest (cs.toState.key w) cs.toState.due with
          | some e => (cs.toState.key w e).1 | none => 0) = _
        rw [he₀]
      have hmem := (earliest_spec _ _ _ he₀).1
      have hstep : σ.states w la (k + 1) = cs.step σ w la := rfl
      rw [hstep] at htm; unfold CodedState.step at htm; rw [he₀] at htm
      rcases cs.toState.mem_due hmem with rfl | ⟨r₀, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have htk : w.source.handed cs.handedNext = σ.eventTime w la k := hev_eq.symm
        have h1 := hhandle cs w.sender (w.source.handed cs.handedNext) _
          (fun u hu => htk ▸ ih u hu) tm htm
        rw [htk] at h1; linarith [hmono tm.host]
      · have htk : (w.speaker r₀).asked (cs.askedNext r₀) = σ.eventTime w la k := hev_eq.symm
        have h1 := hhandle cs (w.host r₀) ((w.speaker r₀).asked (cs.askedNext r₀)) _
          (fun u hu => htk ▸ ih u hu) tm htm
        rw [htk] at h1; linarith [hmono tm.host]
      · have hm : cs.inFlight[q]? = some cs.inFlight[q] := List.getElem?_eq_getElem hq
        set m := cs.inFlight[q]
        dsimp only at htm; rw [hm] at htm
        have htk : m.arrival = σ.eventTime w la k := by
          rw [hev_eq]; unfold State.key CodedState.toState; dsimp only; rw [hm]; rfl
        have h1 := hhandle { cs with inFlight := cs.inFlight.eraseIdx q } m.destination m.arrival _
          (fun u hu => htk ▸ ih u hu) tm htm
        rw [htk] at h1; linarith [hmono tm.host]
      · have hu0 : cs.timers[q]? = some cs.timers[q] := List.getElem?_eq_getElem hq
        set u0 := cs.timers[q]
        dsimp only at htm; rw [hu0] at htm
        have htk : u0.time = σ.eventTime w la k := by
          rw [hev_eq]; unfold State.key CodedState.toState; dsimp only; rw [hu0]; rfl
        have h1 := hhandle { cs with timers := cs.timers.eraseIdx q } u0.host u0.time .timer
          (fun u hu => htk ▸ ih u (List.mem_of_mem_eraseIdx hu)) tm htm
        rw [htk] at h1; linarith [hmono tm.host]

/-- **Probe window no-eviction bound (`unified_kept_probes_length_le_probeCap`):**
any duplicate-free list `xs` of causal probes on `(h, orig)` with `replySendTime`s on the `P.tick`
grid and `ch h t_now - P.adaptTime ≤ y.sendTime` has `xs.length ≤ P.probeCap`. -/
theorem unified_kept_probes_length_le_probeCap (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) {h orig : H} {t_now : Time} {xs : List (EdgeObs ℝ)}
    (hnd : (xs.map EdgeObs.replySendTime).Nodup)
    (hphys : ∀ y ∈ xs, CausalProbe (extractHyper p.1) (extractDyn p.2) h orig y t_now)
    (hrec : ∀ y ∈ xs, PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t_now
      - (paramsOfDeployment dep lookahead c u knobs).base.adaptTime ≤ y.sendTime)
    (hgrid : ∀ y ∈ xs, ∃ z : ℤ,
      y.replySendTime = (z : ℝ) * (paramsOfDeployment dep lookahead c u knobs).base.tick) :
    xs.length ≤ (paramsOfDeployment dep lookahead c u knobs).base.probeCap := by
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  set P := (paramsOfDeployment dep lookahead c u knobs).base
  have htick_pos : 0 < P.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep) lookahead
      (ObjectiveWeights.ofWeights c) u knobs hk.adaptTime_pos
  have hA_pos : 0 < P.adaptTime := hk.adaptTime_pos
  have hcap_eq : P.probeCap = Nat.floor (2 * P.adaptTime / P.tick) + 2 := rfl
  obtain ⟨t_cut, _, ht_cut⟩ := unifiedWorld_clock_timeAt_some dep p h
    (PathSample.hostReading θ ω h t_now - P.adaptTime)
  change PathSample.hostReading θ ω h t_cut = PathSample.hostReading θ ω h t_now - P.adaptTime
    at ht_cut
  have ht_cut_le : t_cut ≤ t_now := by
    by_contra hgt; push Not at hgt
    have := PathSample.hostReading_strictMono θ ω hreg h hgt
    linarith
  have hdt_le : t_now - t_cut ≤ Real.exp maxClockLogRate * P.adaptTime := by
    have hlo := (hostReading_diff_bounds θ ω hreg h ht_cut_le).1
    have h1 := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ht_cut] at h1
    linarith
  have hdu_le : PathSample.hostReading θ ω orig t_now - PathSample.hostReading θ ω orig t_cut
      ≤ Real.exp (2 * maxClockLogRate) * P.adaptTime := by
    have hhi := (hostReading_diff_bounds θ ω hreg orig ht_cut_le).2
    have h1 := mul_le_mul_of_nonneg_left hdt_le (Real.exp_pos maxClockLogRate).le
    have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
        = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, he2] at h1
    linarith
  set zLo : ℤ := ⌈PathSample.hostReading θ ω orig t_cut / P.tick⌉
  set zHi : ℤ := ⌊PathSample.hostReading θ ω orig t_now / P.tick⌋
  -- Inject `xs.map EdgeObs.replySendTime` into `Finset.Icc zLo zHi` via `r ↦ ⌊r / P.tick⌋`.
  have hmem_icc : ∀ y ∈ xs, ∃ z ∈ Finset.Icc zLo zHi, y.replySendTime = (z : ℝ) * P.tick := by
    intro y hy
    obtain ⟨z, hz⟩ := hgrid y hy
    obtain ⟨hp, h12, h23, h34, h4⟩ := hphys y hy
    have ht1_ge : t_cut ≤ hp.t₁ := by
      by_contra hlt; push Not at hlt
      have := PathSample.hostReading_strictMono θ ω hreg h hlt
      have hrec_y := hrec y hy; rw [hp.hsend] at hrec_y; linarith
    have ht3_ge : t_cut ≤ hp.t₃ := by linarith
    have ht3_le : hp.t₃ ≤ t_now := by linarith
    have hr_lo : PathSample.hostReading θ ω orig t_cut ≤ (z : ℝ) * P.tick := by
      rw [← hz, hp.hrepSend]
      exact (PathSample.hostReading_strictMono θ ω hreg orig).monotone ht3_ge
    have hr_hi : (z : ℝ) * P.tick ≤ PathSample.hostReading θ ω orig t_now := by
      rw [← hz, hp.hrepSend]
      exact (PathSample.hostReading_strictMono θ ω hreg orig).monotone ht3_le
    refine ⟨z, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hz⟩
    · exact Int.ceil_le.mpr ((div_le_iff₀ htick_pos).mpr hr_lo)
    · exact Int.le_floor.mpr ((le_div_iff₀ htick_pos).mpr hr_hi)
  have hsub : (xs.map EdgeObs.replySendTime).toFinset
      ⊆ (Finset.Icc zLo zHi).image (fun z : ℤ => (z : ℝ) * P.tick) := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    obtain ⟨z, hz, heq⟩ := hmem_icc y hy
    exact Finset.mem_image.mpr ⟨z, hz, heq.symm⟩
  have hcard : xs.length ≤ (Finset.Icc zLo zHi).card := by
    have h1 : xs.length = (xs.map EdgeObs.replySendTime).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    rw [h1]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_le : (Finset.Icc zLo zHi).card ≤ Nat.floor (2 * P.adaptTime / P.tick) + 2 := by
    rw [Int.card_Icc]
    have he2_le : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have h1 := exp_two_kappa_sub_one_le_physSlope
      unfold physRateBound at h1; linarith
    have hlo_r : PathSample.hostReading θ ω orig t_cut / P.tick ≤ (zLo : ℝ) := Int.le_ceil _
    have hhi_r : (zHi : ℝ) ≤ PathSample.hostReading θ ω orig t_now / P.tick := Int.floor_le _
    have hdiff_r : ((zHi + 1 - zLo : ℤ) : ℝ) ≤ 2 * P.adaptTime / P.tick + 1 := by
      push_cast
      have hd1 : (zHi : ℝ) - (zLo : ℝ)
          ≤ (PathSample.hostReading θ ω orig t_now
              - PathSample.hostReading θ ω orig t_cut) / P.tick := by
        rw [sub_div]; linarith
      have hd2 : (PathSample.hostReading θ ω orig t_now
            - PathSample.hostReading θ ω orig t_cut) / P.tick
          ≤ 2 * P.adaptTime / P.tick := by
        refine div_le_div_of_nonneg_right ?_ htick_pos.le
        nlinarith only [hdu_le, he2_le, hA_pos]
      linarith
    have hfl_gt : 2 * P.adaptTime / P.tick < (Nat.floor (2 * P.adaptTime / P.tick) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlt_r : ((zHi + 1 - zLo : ℤ) : ℝ)
        < ((Nat.floor (2 * P.adaptTime / P.tick) + 2 : ℕ) : ℝ) := by
      push_cast at hdiff_r ⊢; linarith
    have hlt_z : zHi + 1 - zLo < ((Nat.floor (2 * P.adaptTime / P.tick) + 2 : ℕ) : ℤ) := by
      exact_mod_cast hlt_r
    omega
  rw [hcap_eq]; exact hcard.trans hcard_le

/-- Direct edge `(dep.sender, v, e)` witness along a run of `unifiedSolution` up to step `n`. -/
def CausalDirectEdge (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (v : H) (e : EdgeEst ℝ) : Prop :=
  let w := unifiedWorld dep p
  let σ := unifiedSolution dep lookahead c u knobs
  let P := (paramsOfDeployment dep lookahead c u knobs).base
  CausalPeerEdge (extractHyper p.1) (extractDyn p.2) P dep.sender v e (σ.eventTime w la n)
    ∧ ∃ k < n,
        let t_k := σ.eventTime w la k
        let stNext := unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)
        unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac
          P ((w.clock dep.sender).read t_k) (stNext.probes v) = some e
          ∧ (w.clock dep.sender).read t_k - P.adaptTime ≤ e.refTime
          ∧ e.refTime ≤ (w.clock dep.sender).read t_k

theorem CausalDirectEdge.mono {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {knobs : UnifiedKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {n₁ n₂ : ℕ} {v : H} {e : EdgeEst ℝ}
    (h : CausalDirectEdge dep lookahead c u knobs p la n₁ v e) (hle : n₁ ≤ n₂) :
    CausalDirectEdge dep lookahead c u knobs p la n₂ v e := by
  refine ⟨h.1.mono (extractRegular p.1 p.2)
    ((unifiedSolution dep lookahead c u knobs).eventTime_mono
    (unifiedWorld dep p) la hle), ?_⟩
  obtain ⟨k, hk, hrest⟩ := h.2
  exact ⟨k, lt_of_lt_of_le hk hle, hrest⟩

/-- Indirect `.edgeReport` edge `(orig, peer, e)` witness along a run up to step `n`. -/
def CausalIndirectEdge (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (orig peer : H) (e : EdgeEst ℝ) : Prop :=
  let w := unifiedWorld dep p
  let σ := unifiedSolution dep lookahead c u knobs
  let P := (paramsOfDeployment dep lookahead c u knobs).base
  orig ≠ dep.sender ∧ peer ≠ dep.sender ∧ orig ≠ peer
    ∧ ∃ k < n, ∃ e_raw eo : EdgeEst ℝ,
        let t_rx := σ.eventTime w la k
        let now_rx := (w.clock dep.sender).read t_rx
        CausalPeerEdge (extractHyper p.1) (extractDyn p.2) P orig peer e_raw t_rx
          ∧ CausalDirectEdge dep lookahead c u knobs p la k orig eo
          ∧ now_rx - P.adaptTime - P.tick ≤ eo.refTime
          ∧ e = ⟨e_raw.off, e_raw.slope,
              min now_rx (e_raw.refTime - eo.offsetAt now_rx), e_raw.minRtt⟩

theorem CausalIndirectEdge.mono {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {knobs : UnifiedKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {n₁ n₂ : ℕ}
    {orig peer : H} {e : EdgeEst ℝ}
    (h : CausalIndirectEdge dep lookahead c u knobs p la n₁ orig peer e) (hle : n₁ ≤ n₂) :
    CausalIndirectEdge dep lookahead c u knobs p la n₂ orig peer e := by
  obtain ⟨h1, h2, h3, k, hk, e_raw, eo, hrest⟩ := h
  exact ⟨h1, h2, h3, k, lt_of_lt_of_le hk hle, e_raw, eo, hrest⟩

/-- Exact witness that a ready `SyncInfo` for `dst` was produced by `blindBlueSolve` on
`dep.sender` at step `k < n`. -/
def ReadySyncWitness (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (dst : H) (info : SyncInfo R ℝ) : Prop :=
  let w := unifiedWorld dep p
  let σ := unifiedSolution dep lookahead c u knobs
  let cfg := UnifiedConfig.ofDeployment dep
  let P := (paramsOfDeployment dep lookahead c u knobs).base
  ∃ k < n,
    let t_k := σ.eventTime w la k
    let now_k := (w.clock dep.sender).read t_k
    let edges_k := (unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)).edges
    info.refTime = now_k
      ∧ info.off = (blindBlueSolve cfg P edges_k now_k dst).1
      ∧ info.slope = (blindBlueSolve cfg P edges_k now_k dst).2
      ∧ (edgeLookup (freshEdges P.adaptTime now_k edges_k) dep.sender dst).isSome = true

theorem ReadySyncWitness.mono {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {knobs : UnifiedKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {n₁ n₂ : ℕ}
    {dst : H} {info : SyncInfo R ℝ}
    (h : ReadySyncWitness dep lookahead c u knobs p la n₁ dst info) (hle : n₁ ≤ n₂) :
    ReadySyncWitness dep lookahead c u knobs p la n₂ dst info := by
  obtain ⟨k, hk, hrest⟩ := h
  exact ⟨k, lt_of_lt_of_le hk hle, hrest⟩

/-- Causal in-flight packet invariant at step `n`. -/
def InFlightCausal (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (m : InFlight H (Msg H R ℝ × CodedSend)) : Prop :=
  let w := unifiedWorld dep p
  let θ := extractHyper p.1; let ω := extractDyn p.2
  let P := (paramsOfDeployment dep lookahead c u knobs).base
  m.origin ≠ m.destination ∧
    match m.contents.1 with
    | .ping t1 =>
        ∃ t₁ : Time, t₁ + trueMinOneWay θ ω m.origin m.destination ≤ m.reached
          ∧ t₁ < m.reached ∧ (w.clock m.origin).read t₁ = t1
    | .pong t1 t2 t3 =>
        ∃ t₁ t₂ t₃ : Time,
          t₁ + trueMinOneWay θ ω m.destination m.origin ≤ t₂
            ∧ t₁ < t₂ ∧ t₂ ≤ t₃
            ∧ t₃ + trueMinOneWay θ ω m.origin m.destination ≤ m.reached
            ∧ t₃ < m.reached
            ∧ (w.clock m.destination).read t₁ = t1
            ∧ (w.clock m.origin).read t₂ = t2
            ∧ (w.clock m.origin).read t₃ = t3
    | .edgeReport peer e =>
        m.origin ≠ dep.sender ∧ m.destination = dep.sender
          ∧ CausalPeerEdge θ ω P m.origin peer e m.arrival
    | .sync info =>
        m.origin = dep.sender ∧ (info.ready = true →
          ReadySyncWitness dep lookahead c u knobs p la n m.destination info)
    | .audio _ _ _ _ _ info =>
        m.origin = dep.sender ∧ (info.ready = true →
          ReadySyncWitness dep lookahead c u knobs p la n m.destination info)
    | .feedback _ _ _ => True

theorem InFlightCausal.mono {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {knobs : UnifiedKnobs ℝ} {p : UnifiedSpace H R} {la : ℕ+} {n₁ n₂ : ℕ}
    {m : InFlight H (Msg H R ℝ × CodedSend)}
    (h : InFlightCausal dep lookahead c u knobs p la n₁ m) (hle : n₁ ≤ n₂) :
    InFlightCausal dep lookahead c u knobs p la n₂ m := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hm : m.contents.1 with
  | ping _ | pong _ _ _ | edgeReport _ _ | feedback _ _ _ => rw [hm] at h2; exact h2
  | sync info =>
      rw [hm] at h2; exact ⟨h2.1, fun hr => (h2.2 hr).mono hle⟩
  | audio _ _ _ _ _ info =>
      rw [hm] at h2; exact ⟨h2.1, fun hr => (h2.2 hr).mono hle⟩

/-- Pong `replySendTime`s currently in flight from `orig` to `h`. -/
def inFlightPongTimes (orig h : H) (fl : List (InFlight H (Msg H R ℝ × CodedSend))) : List ℝ :=
  fl.filterMap fun m =>
    if m.origin = orig ∧ m.destination = h then
      match m.contents.1 with
      | .pong _ _ t3 => some t3
      | _ => none
    else none

/-- Complete causal probe / edge / Graph-BLUE / sync invariant along `unifiedSolution.states`. -/
structure CausalSyncRunInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  pend_causal :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let σ := unifiedSolution dep lookahead c u knobs
    ∀ h orig t1 t2,
      (unifiedHostStateAt dep lookahead c u knobs w la h n).pend orig = some (t1, t2) →
      orig ≠ h ∧ ∃ t₁ t₂ : Time,
        t₁ + trueMinOneWay θ ω orig h ≤ t₂ ∧ t₁ < t₂ ∧ t₂ ≤ σ.eventTime w la n
          ∧ (w.clock orig).read t₁ = t1 ∧ (w.clock h).read t₂ = t2
  probes_causal :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let σ := unifiedSolution dep lookahead c u knobs
    ∀ h orig x, x ∈ (unifiedHostStateAt dep lookahead c u knobs w la h n).probes orig →
      orig ≠ h ∧ CausalProbe θ ω h orig x (σ.eventTime w la n)
  inFlight_causal :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    ∀ m ∈ (σ.states w la n).inFlight, InFlightCausal dep lookahead c u knobs p la n m
  sender_edges_causal :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    ∀ u' v' e,
      (u', v', e) ∈ (unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).edges →
      (u' = dep.sender ∧ CausalDirectEdge dep lookahead c u knobs p la n v' e
        ∧ ∀ tm ∈ (σ.states w la n).timers, tm.host = dep.sender →
            (w.clock dep.sender).read tm.time - P.tick - P.adaptTime ≤ e.refTime)
      ∨ CausalIndirectEdge dep lookahead c u knobs p la n u' v' e
  sender_blue_eq :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    let cfg := UnifiedConfig.ofDeployment dep
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    let stS := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    stS.blue = blindBlueSolve cfg P stS.edges stS.blueRef
      ∧ (stS.edges ≠ [] →
          ∃ k < n,
            stS.blueRef = (w.clock dep.sender).read (σ.eventTime w la k)
              ∧ stS.edges
                  = (unifiedHostStateAt dep lookahead c u knobs w la dep.sender (k + 1)).edges
              ∧ ∀ tm ∈ (σ.states w la n).timers, tm.host = dep.sender →
                  (w.clock dep.sender).read tm.time - P.tick ≤ stS.blueRef)
  sync_ready :
    let w := unifiedWorld dep p
    ∀ h info, h ≠ dep.sender →
      (unifiedHostStateAt dep lookahead c u knobs w la h n).sync = some info →
      info.ready = true →
      ReadySyncWitness dep lookahead c u knobs p la n h info
  pong_grid_nodup :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u knobs
    let P := (paramsOfDeployment dep lookahead c u knobs).base
    ∀ h orig,
      let inF := inFlightPongTimes orig h (σ.states w la n).inFlight
      let prb := ((unifiedHostStateAt dep lookahead c u knobs w la h n).probes orig).map
        EdgeObs.replySendTime
      (inF ++ prb).Nodup ∧ ∀ r ∈ inF ++ prb,
        (∃ z : ℤ, r = (z : ℝ) * P.tick)
          ∧ ∀ tm ∈ (σ.states w la n).timers, tm.host = orig → r < (w.clock orig).read tm.time

/-- **Symbolic Graph-BLUE offset error ceiling (`unifiedBlueOffsetErr`):** explicit symbolic
function of `|H|`, `P`, direct RTT cap `R_sh`, and cross-host direct RTT cap `R_all`. -/
def unifiedBlueOffsetErr [Fintype H] (P : ProtocolParams ℝ) (R_sh R_all : ℝ) : ℝ :=
  (Real.exp (2 * maxClockLogRate) / 2) * (Fintype.card H : ℝ) * max P.rttFloor R_sh
    + ((Fintype.card H - 1 : ℕ) : ℝ) * unifiedIndirectEdgeAddErr P R_all

/-- **Symbolic remote-host affine offset error ceiling (`unifiedSyncAffErr`):** explicit symbolic
function of `|H|`, `P`, `R_sh`, `R_all`, and sync-epoch extrapolation span `Δ_sync`. -/
def unifiedSyncAffErr [Fintype H] (P : ProtocolParams ℝ) (R_sh R_all Δ_sync : ℝ) : ℝ :=
  (1 / (1 - 2 * maxRelSkew)) * unifiedBlueOffsetErr (H := H) P R_sh R_all
    + (((Real.exp (2 * maxClockLogRate) - 1) + 2 * maxRelSkew) / (1 - 2 * maxRelSkew)) * Δ_sync

/-- **Witness-level Graph-BLUE & `unifiedOffsetFromSender` error theorem
(`unifiedSyncOffsetErr_of_witness`):**
given any `SyncInfo` produced by `blindBlueSolve` on `edges_k` at `t_k` with active graph
connectivity, direct RTT `≤ R_sh`, and causal edge errors bounded by `unifiedIndirectEdgeAddErr P
R_all`, bounds BOTH `|info.off - (ch h t_k - ch sender t_k)|`, the affine offset error
`|A_aff t_play| ≤ unifiedSyncAffErr P R_sh R_all Δ_sync`, and the slope sensitivity
`|offEst(outRead) - offEst(ch h t_play)| ≤ (2 * maxRelSkew / (1 - 2 * maxRelSkew)) *
|outRead - ch h t_play|`! -/
theorem unifiedSyncOffsetErr_of_witness [Fintype H] (dep : Deployment H R)
    (P : ProtocolParams ℝ) (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω)
    {h : H} (hh : h ≠ dep.sender) {t_k t_play : Time} {edges_k : List (H × H × EdgeEst ℝ)}
    {info : SyncInfo R ℝ} {stR : UnifiedState H R ℝ} {R_sh R_all Δ_sync : ℝ}
    (hrtt : 0 < P.rttFloor) (hA0 : 0 ≤ P.adaptTime) (htick0 : 0 ≤ P.tick)
    (hrlag0 : 0 ≤ P.maxReplyLag)
    (hAnt : AntisymmEdges edges_k) (hNd : (edges_k.map fun x => (x.1, x.2.1)).Nodup)
    (hsync : stR.sync = some info)
    (href : info.refTime = PathSample.hostReading θ ω dep.sender t_k)
    (hoff : info.off = (blindBlueSolve (UnifiedConfig.ofDeployment dep) P edges_k
      (PathSample.hostReading θ ω dep.sender t_k) h).1)
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges P.adaptTime
        (PathSample.hostReading θ ω dep.sender t_k) edges_k) u v).isSome)
      dep.sender v)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges P.adaptTime
        (PathSample.hostReading θ ω dep.sender t_k) edges_k → u ≠ v →
      |e.offsetAt (PathSample.hostReading θ ω dep.sender t_k)
        - (PathSample.hostReading θ ω v t_k - PathSample.hostReading θ ω u t_k)|
        ≤ (Real.exp (2 * maxClockLogRate) / 2) * max P.rttFloor e.minRtt
          + unifiedIndirectEdgeAddErr P R_all)
    (hdirect : ∃ e_sh, edgeLookup (freshEdges P.adaptTime
        (PathSample.hostReading θ ω dep.sender t_k) edges_k) dep.sender h = some e_sh
      ∧ e_sh.minRtt ≤ R_sh)
    (hspan : |PathSample.hostReading θ ω dep.sender t_play
      - PathSample.hostReading θ ω dep.sender t_k| ≤ Δ_sync) :
    let cfg := UnifiedConfig.ofDeployment dep
    let cs := PathSample.hostReading θ ω dep.sender
    let ch := PathSample.hostReading θ ω h
    let A_aff := unifiedOffsetFromSender cfg h stR (ch t_play) - (ch t_play - cs t_play)
    |info.off - (ch t_k - cs t_k)| ≤ unifiedBlueOffsetErr (H := H) P R_sh R_all
      ∧ |A_aff| ≤ unifiedSyncAffErr (H := H) P R_sh R_all Δ_sync
      ∧ ∀ outRead : ℝ,
          |unifiedOffsetFromSender cfg h stR outRead - (ch t_play - cs t_play + A_aff)|
            ≤ (2 * maxRelSkew / (1 - 2 * maxRelSkew)) * |outRead - ch t_play| := by
  intro cfg cs ch A_aff
  set now_k := cs t_k
  set active := freshEdges P.adaptTime now_k edges_k
  have hδ0 : 0 ≤ unifiedIndirectEdgeAddErr P R_all := by
    have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    have hγ0 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by linarith
    have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
    have hdir0 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1 + maxRelSkew)
        * (2 * P.adaptTime + P.maxReplyLag / 2) := by nlinarith only [hγ0, hmrs0, hA0, hrlag0]
    exact hdir0.trans (directEdge_addErr_le_indirect P hA0 htick0 hrlag0 hrtt.le)
  have hblue_raw := blindBlueSolve_offset_err_le_directRtt_add dep P edges_k now_k hrtt
    (antisymmEdges_freshEdges hAnt _ _) hconn
    (φ := fun v => PathSample.hostReading θ ω v t_k - cs t_k) (sub_self _)
    (α := Real.exp (2 * maxClockLogRate) / 2) (δ_add := unifiedIndirectEdgeAddErr P R_all)
    (by positivity) hδ0
    (fun u v e hm hne => by
      have hsub : (PathSample.hostReading θ ω v t_k - cs t_k)
          - (PathSample.hostReading θ ω u t_k - cs t_k)
          = PathSample.hostReading θ ω v t_k - PathSample.hostReading θ ω u t_k := by ring
      rw [hsub]; exact hedge u v e hm hne)
    (Or.inr hdirect)
  have hact_len : active.length ≤ Fintype.card H * Fintype.card H :=
    edges_length_le_card_sq (edges_nodup_filter hNd _)
  have hsqrt_le : Real.sqrt (active.length : ℝ) ≤ (Fintype.card H : ℝ) := by
    have h1 : (active.length : ℝ) ≤ ((Fintype.card H : ℝ)) ^ 2 := by
      rw [sq]; exact_mod_cast hact_len
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have hblue_err : |info.off - (ch t_k - cs t_k)| ≤ unifiedBlueOffsetErr (H := H) P R_sh R_all := by
    rw [hoff]
    have hmax0 : 0 ≤ max P.rttFloor R_sh := le_trans hrtt.le (le_max_left _ _)
    have hm1 : (Real.exp (2 * maxClockLogRate) / 2) * Real.sqrt (active.length : ℝ)
        * max P.rttFloor R_sh
        ≤ (Real.exp (2 * maxClockLogRate) / 2) * (Fintype.card H : ℝ) * max P.rttFloor R_sh := by
      refine mul_le_mul_of_nonneg_right ?_ hmax0
      exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    unfold unifiedBlueOffsetErr
    exact hblue_raw.trans (add_le_add_left hm1 _)
  -- Slope clamp parameters `s ∈ [-2 * maxRelSkew, 2 * maxRelSkew]` and `q := s / (1 + s)`.
  set s : ℝ := max (-(2 * maxRelSkew)) (min (2 * maxRelSkew) info.slope)
  have hs_abs : |s| ≤ 2 * maxRelSkew := by
    dsimp only [s]; rw [abs_le]
    have hmrs0 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hden_lo : 1 - 2 * maxRelSkew ≤ 1 + s := by linarith [(abs_le.mp hs_abs).1]
  have hden_pos : (0 : ℝ) < 1 - 2 * maxRelSkew := by unfold maxRelSkew; norm_num
  have h1s_pos : 0 < 1 + s := by linarith
  set q : ℝ := s / (1 + s)
  have hq_abs : |q| ≤ 2 * maxRelSkew / (1 - 2 * maxRelSkew) := by
    dsimp only [q]; rw [abs_div, abs_of_pos h1s_pos]
    exact div_le_div₀ (by unfold maxRelSkew; norm_num) hs_abs hden_pos hden_lo
  have h1mq_eq : 1 - q = 1 / (1 + s) := by dsimp only [q]; field_simp [h1s_pos.ne']; ring
  have h1mq_abs : |1 - q| ≤ 1 / (1 - 2 * maxRelSkew) := by
    rw [h1mq_eq, abs_of_pos (div_pos one_pos h1s_pos)]
    exact one_div_le_one_div_of_le hden_pos hden_lo
  have hoff_eq : ∀ t : ℝ, unifiedOffsetFromSender cfg h stR t
      = info.off + q * (t - info.off - info.refTime) := fun t => by
    unfold unifiedOffsetFromSender
    have hne_cfg : h ≠ cfg.sender := hh
    rw [ite_eq_right hne_cfg, hsync]; dsimp only [s, q]; ring
  have hA_eq : A_aff = (1 - q) * (info.off - (ch t_k - cs t_k))
      - (1 - q) * ((ch t_play - cs t_play) - (ch t_k - cs t_k))
      + q * (cs t_play - cs t_k) := by
    dsimp only [A_aff]; rw [hoff_eq (ch t_play), href]; ring
  have hdrift : |(ch t_play - cs t_play) - (ch t_k - cs t_k)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * Δ_sync := by
    have hd : |(ch t_play - cs t_play) - (ch t_k - cs t_k)|
        ≤ (Real.exp (2 * maxClockLogRate) - 1) * |cs t_play - cs t_k| :=
      hostOffset_diff_le_of_clockRead θ ω hreg dep.sender h t_k t_play
    have hγ0 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
    exact hd.trans (mul_le_mul_of_nonneg_left hspan hγ0)
  have hA_bound : |A_aff| ≤ unifiedSyncAffErr (H := H) P R_sh R_all Δ_sync := by
    rw [hA_eq]
    have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_add_le (a - b) c, abs_sub a b]
    have ht1 : |(1 - q) * (info.off - (ch t_k - cs t_k))|
        ≤ (1 / (1 - 2 * maxRelSkew)) * unifiedBlueOffsetErr (H := H) P R_sh R_all := by
      rw [abs_mul]
      exact mul_le_mul h1mq_abs hblue_err (abs_nonneg _) (div_nonneg zero_le_one hden_pos.le)
    have ht2 : |(1 - q) * ((ch t_play - cs t_play) - (ch t_k - cs t_k))|
        ≤ (1 / (1 - 2 * maxRelSkew)) * ((Real.exp (2 * maxClockLogRate) - 1) * Δ_sync) := by
      rw [abs_mul]
      exact mul_le_mul h1mq_abs hdrift (abs_nonneg _) (div_nonneg zero_le_one hden_pos.le)
    have hq_nn : (0 : ℝ) ≤ 2 * maxRelSkew / (1 - 2 * maxRelSkew) := by unfold maxRelSkew; norm_num
    have ht3 : |q * (cs t_play - cs t_k)| ≤ (2 * maxRelSkew / (1 - 2 * maxRelSkew)) * Δ_sync := by
      rw [abs_mul]
      exact mul_le_mul hq_abs hspan (abs_nonneg _) hq_nn
    have hsum := htri ((1 - q) * (info.off - (ch t_k - cs t_k)))
      ((1 - q) * ((ch t_play - cs t_play) - (ch t_k - cs t_k))) (q * (cs t_play - cs t_k))
    have halg : (1 / (1 - 2 * maxRelSkew)) * ((Real.exp (2 * maxClockLogRate) - 1) * Δ_sync)
        + (2 * maxRelSkew / (1 - 2 * maxRelSkew)) * Δ_sync
        = (((Real.exp (2 * maxClockLogRate) - 1) + 2 * maxRelSkew)
            / (1 - 2 * maxRelSkew)) * Δ_sync := by
      ring
    unfold unifiedSyncAffErr; linarith
  refine ⟨hblue_err, hA_bound, fun outRead => ?_⟩
  have hdiff : unifiedOffsetFromSender cfg h stR outRead - (ch t_play - cs t_play + A_aff)
      = q * (outRead - ch t_play) := by
    dsimp only [A_aff]; rw [hoff_eq outRead, hoff_eq (ch t_play)]; ring
  rw [hdiff, abs_mul]
  exact mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _)

end CausalEdgesAndSyncInv

end Unisono.Solutions.Adaptive.Unified
