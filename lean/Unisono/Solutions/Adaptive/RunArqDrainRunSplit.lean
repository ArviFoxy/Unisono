-- SPDX-License-Identifier: MPL-2.0
module

public import Unisono.Solutions.Adaptive.RunArqDrainRunDet

/-!
# Piece-1 Pre-`0` & Post-`0` Deterministic Splits (`p1_pre_qRem_le`, `p1_post_split`)

Combines `RunArqDrainRunDet`, `RunArqDrainRunPrePipe`, `RunArqDrainRunPostCons`, and
`RunArqDrainRunCoord` into the pre-`0` 21-channel real-Lindley split (`p1_pre_qRem_le`) and the
post-`0` conservation split (`p1_post_split`) for the unconditional Wi-Fi / hybrid /
clustered-Wi-Fi block-delivery theorem (`RunArqDrainRun`):

* **Section 1 (`PreStepSplit`):** defines the `Q_ch` channel's clean/arrival predicates
  `p1CleanCh`/`p1XCh`, proves capture-time bounds for `s ∈ [sTrig k, sTrig (k+1))`, and
  proves the 21-channel real-Lindley decoupling `p1_pre_qRem_le`.
* **Section 2 (`PostSplit`):** decomposes `wifi_post_clean_trig_conservation` into the 9 episode
  post terms, 10 redrawn-jitter post terms, and the post-`0` `ChosenMessage` contribution
  `p1PostChTerm` (`p1_post_split`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Pre-`0` `Q_ch` Predicates & `Fin 21` Lindley Step Split -/

section PreStepSplit

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Window-independent `Q_ch` clean-tick predicate at pre-`0` index `n : ℕ` (`k = -K_start + n`).
Holds when no pre-`0` trigger packet, reverse feedback drop, reverse-diff packet jitter, or
reverse-pos staircase packet jitter fails at tick `k`. -/
def p1CleanCh [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (la : ℕ+) (b n : ℕ) (d : Draw H R) : Prop :=
  let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
  (∀ hn : n < p1.K_start,
      d ∉ (p1.xMsg la b 0 (.inl ⟨n, hn⟩)).sentIn Set.univ {z | z.2 = true ∨ p1.d_pkt_U ≤ z.1})
    ∧ ¬ EvRevDrop pl la b k d
    ∧ ¬ (EvRevDiff pl la b (k - 1) d
        ∧ pl.tickLo - t34 m p - p1.d_rx_diff
            ≤ revDiffAB pl b k d + d.pktJitter j m.sender (fbNum pl la b (k - 1) d))
    ∧ ∀ k' ∈ Finset.Ico (k - 3) (k + 1),
        ¬ (EvRevPos cp la b k' d
          ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                (d.jitter j m.sender (pl.gridTime b k' d)))
              ≤ d.pktJitter j m.sender (fbNum pl la b k' d))

/-- Window-independent `Q_ch` arrival count at pre-`0` index `n : ℕ` (`k = -K_start + n`):
failed `q_skip ≤ slotOf` fresh handover blocks entering `QLoss` + failed pre-`0` retx-older slots.
-/
def p1XCh [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (w : World H R) (la : ℕ+) (b n : ℕ) (d : Draw H R) : ℝ := by
  classical
  let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
  let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k
  let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)
  let nSlot := ((Qk1 \ Qk).filter fun s =>
    p1.q_skip ≤ pl.slotOf s d
      ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
          ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
      ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
          (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card
  let nPipe := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
      (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
      ((Finset.range p.arqBatchCap).filter fun l =>
        olderSent pl la b q l d
          ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
              ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card
  exact (nSlot : ℝ) + (nPipe : ℝ)

omit [DecidableEq H] in
/-- Capture-time bounds for any block `s` with `sTrig k ≤ s < sTrig (k + 1)`. -/
theorem p1_sTrig_cap_bounds {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {b : ℕ} {k : ℤ} {d : Draw H R} (hd : d.Regular f) {s : ℕ}
    (hs_lo : pl.sTrig b k d ≤ s) (hs_hi : s < pl.sTrig b (k + 1) d) :
    pl.gridTime b k d - pl.D_trig - blkHi1 m ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
      ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
          ≤ pl.gridTime b (k + 1) d - pl.D_trig := by
  have hsm_d : StrictMono (d.deviceReading f none) :=
    clockAdvance_strictMono (hd.device_continuous none)
  have hbs_pos : 0 < m.devBlockSize none := m.devBlockSize_pos none
  have hcap_mono : ∀ i₁ i₂ : ℕ, i₁ ≤ i₂ → d.captureAt f i₁ ≤ d.captureAt f i₂ := fun i₁ i₂ h =>
    hsm_d.le_iff_le.1 (by
      rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 h) m.rate_pos.le])
  constructor
  · by_cases hbc : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)
    · have hpred := (blockCountAtM_pred_bounds hd hbc).2
      have hidx : (pl.sTrig b k d + 1) * m.devBlockSize none - 1
          ≤ (s + 1) * m.devBlockSize none - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
      have h1 := hcap_mono _ _ hidx
      unfold WifiArqPlan.sTrig at h1
      have hsimp : blockCountAtM f d (pl.gridTime b k d - pl.D_trig) - 1 + 1
          = blockCountAtM f d (pl.gridTime b k d - pl.D_trig) := by omega
      rw [hsimp] at h1 hpred
      unfold blkHi1; linarith
    · have hbc0 : blockCountAtM f d (pl.gridTime b k d - pl.D_trig) = 0 := by omega
      have hlt_cap : pl.gridTime b k d - pl.D_trig < d.captureAt f (m.devBlockSize none) := by
        by_contra hge; push Not at hge
        have hdr := hsm_d.monotone hge
        rw [deviceReading_captureAt hd] at hdr
        have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast hbs_pos
        have h1 : (1 : ℝ) ≤ (d.deviceReading f none (pl.gridTime b k d - pl.D_trig)
            - d.deviceReading f none (d.timeOf f m.sender f.captureStart))
            * m.rate / (m.devBlockSize none : ℝ) := by
          rw [le_div_iff₀ hbs, one_mul]
          have hsub : ((m.devBlockSize none : ℕ) : ℝ) / m.rate * m.rate
              = (m.devBlockSize none : ℝ) := div_mul_cancel₀ _ m.rate_pos.ne'
          nlinarith [m.rate_pos]
        have hfloor : 1 ≤ Int.toNat ⌊(d.deviceReading f none (pl.gridTime b k d - pl.D_trig)
            - d.deviceReading f none (d.timeOf f m.sender f.captureStart))
            * m.rate / (m.devBlockSize none : ℝ)⌋ := by
          have := Int.le_floor.2 (by exact_mod_cast h1 : ((1 : ℤ) : ℝ) ≤ _)
          omega
        have hbc_ge : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) := by
          unfold blockCountAtM
          rw [Draw.deviceReadingAtM_eq hd, Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd]
          exact hfloor
        omega
      have hdiff : d.captureAt f (m.devBlockSize none) - d.captureAt f (m.devBlockSize none - 1)
          ≤ blkHi1 m := by
        have h1 : m.devBlockSize none - 1 ≤ m.devBlockSize none := Nat.sub_le _ _
        have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
          (div_le_div_of_nonneg_right (Nat.cast_le.2 h1) m.rate_pos.le)).2
        have hgap : ((m.devBlockSize none : ℕ) : ℝ) / m.rate
            - ((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
            ≤ ((m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate := by
          rw [← sub_div, ← Nat.cast_sub h1]
          refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
          omega
        unfold Draw.captureAt blkHi1
        nlinarith [Real.exp_pos m.clockTolerance]
      have hidx : m.devBlockSize none - 1 ≤ (s + 1) * m.devBlockSize none - 1 :=
        Nat.sub_le_sub_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)) 1
      have hle_s := hcap_mono _ _ hidx
      linarith
  · have hbc1 : 1 ≤ blockCountAtM f d (pl.gridTime b (k + 1) d - pl.D_trig) := by
      unfold WifiArqPlan.sTrig at hs_hi; omega
    have hpred := (blockCountAtM_pred_bounds hd hbc1).1
    have hidx : (s + 1) * m.devBlockSize none - 1
        ≤ (blockCountAtM f d (pl.gridTime b (k + 1) d - pl.D_trig) - 1 + 1)
            * m.devBlockSize none - 1 := by
      unfold WifiArqPlan.sTrig at hs_hi
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    exact (hcap_mono _ _ hidx).trans hpred

omit [DecidableEq H] in
/-- Helper: `tWHi q - tWLo q ≤ t34 m p` for any `q : ℤ` on a regular draw. -/
private theorem tWHi_sub_tWLo_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {q : ℤ} {d : Draw H R}
    (hd : d.Regular f) :
    tWHi pl b q d - tWLo pl b q d ≤ t34 m p := by
  have hsm_s : StrictMono (d.reading f m.sender) := fun a₁ a₂ hlt => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hlt.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hlt)]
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

/-- Clean-tick part of `p1_pre_step_split`: if all 9 episodes, all high-budget/reverse jitter
sub-queues (`1, 3, 5, 6, 7, 8, 9`), and `p1CleanCh` are clean at pre-`0` step `n < K_eff`, then
`1 ≤ blockCountAtM (u_k - D_trig) → IsCleanTickPreSlack ∧ ∀ k' ∈ Ico (k - 3) k, ¬ EvRevPos k'`. -/
private theorem p1_pre_clean_imp [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (ht : Piece1Tame p1 d)
    (hcalm1 : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig d)
    {n : ℕ} (hn : n < p1.K_eff)
    (hep : ∀ i : Fin 9, cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n)
    (hjit : ∀ q : Fin 10, q.1 ∉ ({0, 2, 4} : Finset ℕ) →
      ¬ redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
          (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n)
    (hch : p1CleanCh p1 la b n d) :
    let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
    1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) →
      IsCleanTickPreSlack sp cp la b k d
        ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d := by
  intro k hbc
  have hd := hR.regular; have hsh := hR.shaped
  have hn_lt : n < p1.K_start := by have := p1.K_eff_add_two; omega
  have hk_le_m3 : k ≤ -3 := by dsimp only [k]; have := p1.K_eff_add_two; omega
  have hk_neg : k < 0 := by omega
  have hk_in_qloss : k ∈ Finset.Ico (-(p1.K_qloss : ℤ)) 0 := by
    refine Finset.mem_Ico.2 ⟨?_, hk_neg⟩
    dsimp only [k]; unfold Piece1Spec.K_qloss; omega
  have hsp0 : d.split m.sender m.sender = 1 / 2 := by linarith [hsh.split_swap m.sender m.sender]
  have hno_revPos : ∀ k' ∈ Finset.Ico (k - 3) (k + 1), ¬ EvRevPos cp la b k' d := by
    intro k' hk' hrev
    obtain ⟨hk'1, hk'2⟩ := Finset.mem_Ico.1 hk'
    have hrev_copy := hrev
    obtain ⟨-, t_rx, hrx1, hrx2, hsum⟩ := hrev_copy
    have hstep_hi := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k') (k₂ := k) (by omega)).2
    have hstep_lo := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k') (k₂ := k) (by omega)).1
    have hdiff_le3 : ((k - k' : ℤ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : k - k' ≤ 3)
    have hdiff_nn : (0 : ℝ) ≤ ((k - k' : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ k - k')
    have hth_nn : 0 ≤ pl.tickHi := by
      unfold WifiArqPlan.tickHi; exact mul_nonneg (Real.exp_pos _).le su.htick.le
    have htl_nn : 0 ≤ pl.tickLo := by
      unfold WifiArqPlan.tickLo; exact mul_nonneg (Real.exp_pos _).le su.htick.le
    have huk'_lo : pl.gridTime b k d - 3 * pl.tickHi ≤ pl.gridTime b k' d := by nlinarith
    have huk'_hi : pl.gridTime b k' d ≤ pl.gridTime b k d := by nlinarith
    have hsplit := revPos_staircase_split (d_rx := p1.d_rx_pos) (x₁ := p1.x1_txR) p1.hy12 p1.hy23
      (by linarith : cp.B_rev_pos <
        d.txJitter j (pl.gridTime b k' d) + d.jitter j m.sender (pl.gridTime b k' d)
          + d.rxJitter m.sender t_rx + d.pktJitter j m.sender (fbNum pl la b k' d))
    rcases hsplit with hrx | htx | hy3 | hpkt
    · exact hjit 7 (by decide) (redrawnWindowHit_of_rx hsh (i := n) (t := t_rx)
        (by unfold Piece1Spec.jitULo; dsimp only; linarith)
        (by unfold Piece1Spec.jitUHi; dsimp only; linarith) hrx)
    · exact hjit 8 (by decide) (redrawnWindowHit_of_tx hsh (i := n) (t := pl.gridTime b k' d)
        (by unfold Piece1Spec.jitULo; dsimp only; linarith)
        (by unfold Piece1Spec.jitUHi; dsimp only; exact huk'_hi) htx)
    · exact hjit 9 (by decide) (redrawnWindowHit_of_own hsh (i := n) (t := pl.gridTime b k' d)
        (by unfold Piece1Spec.jitULo; dsimp only; linarith)
        (by unfold Piece1Spec.jitUHi; dsimp only; exact huk'_hi) hy3)
    · exact hch.2.2.2 k' hk' ⟨hrev, hpkt⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hch.2.1, ?_, ?_, ?_⟩,
    fun k' hk' => hno_revPos k' (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk').1, by
      have := (Finset.mem_Ico.1 hk').2; omega⟩)⟩
  · intro t ht1 ht2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone m.sender)
        (hsh.hostPaused_right m.sender) (hep 0)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht1)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; exact ht2)
    · exact cleanPast_imp_backlogM_eq_zero (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j) (hep 2)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht1)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; exact ht2)
    · exact cleanPast_imp_backlogM_eq_zero (hsh.mediumStorm_monotone m.sender)
        (hsh.mediumStorm_right m.sender) (hep 3)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht1)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; exact ht2)
    · exact cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone m.sender j)
        (hsh.outage_right m.sender j) (hep 1)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht1)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; linarith [sp.hD_f_nn])
    · rw [hsp0]
      exact p1.cs_backlogM_eq_zero_of_cleanPast hsh ht (hep 4)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_rev_pre
            rw [ite_eq_left hn_lt]
            have := le_max_left (W_pre_lo sp + f.roundTrip m.sender j) (t34 m p + cp.B_st)
            linarith [(f.roundTrip_pos m.sender j).le, (f.roundTrip_pos m.sender m.sender).le])
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift
            linarith [(f.roundTrip_pos m.sender m.sender).le, (f.roundTrip_pos j m.sender).le])
  · intro t ht1 ht2
    exact p1.X_rev3_backlogM_eq_zero_of_cleanPast su.hj hd hsh ht (hep 4) (hep 7) (hep 8)
      (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_rev_pre
          rw [ite_eq_left hn_lt]; exact ht1)
      (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only; linarith)
      (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_rev_pre
          rw [ite_eq_left hn_lt]; exact ht1)
      (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only; linarith)
      (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_rev_pre
          rw [ite_eq_left hn_lt]; exact ht1)
      (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only; linarith)
  · exact cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone j m.sender)
      (hsh.outage_right j m.sender) (hep 6)
      (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; dsimp only; linarith)
      (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only; linarith)
  · intro t ht1 ht2
    exact cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
      (hep 5)
      (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_hpj_pre
          rw [ite_eq_left hn_lt]; dsimp only
          have h1 : pl.Δ ≤ (trigLagTicks pl : ℝ) * pl.tickHi + pl.Δ := by
            have : 0 ≤ pl.tickHi := by
              unfold WifiArqPlan.tickHi; exact mul_nonneg (Real.exp_pos _).le su.htick.le
            nlinarith
          have h2 := max_le_max_right (W_pre_lo sp) h1
          have h3 := max_le_max_right (t34 m p + cp.B_st) h2
          linarith)
      (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only
          linarith [le_max_left (pl.D_rev + pl.D_fwd) pl.tickHi])
  · exact hcalm1.2.2.2.2.2.1 k hk_in_qloss
  · intro htr
    have hndev := hcalm1.2.2.2.2.2.1 k hk_in_qloss
    unfold EvTrigDev at hndev; push Not at hndev
    have hs_lt : pl.sTrig b k d < b :=
      sTrig_lt_b_of_le_neg_three pl su.htick hd p1.hblkHi1_lt_tick hk_le_m3 hbc
    have hpre_eq : preTrigOpt pl b p1.K_start k d = some (pl.sTrig b k d) :=
      preTrigOpt_eq_some_of_regular pl su.htick hd hs_lt hbc
    have hpred := blockCountAtM_pred_bounds hd hbc
    have hcap_le : d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1)
        ≤ pl.gridTime b k d - pl.D_trig := by
      unfold WifiArqPlan.sTrig; exact hpred.1
    have hcap_ge : pl.gridTime b k d - pl.D_trig - blkHi1 m
        ≤ d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1) := by
      unfold WifiArqPlan.sTrig blkHi1; linarith [hpred.2]
    have hcap_rd : d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1)
        ≤ readyAtM f (pl.sTrig b k d) d := by
      simpa only [sub_self, mul_zero, add_zero] using
        captureAt_add_le_readyAtM hd hsh (b := pl.sTrig b k d) le_rfl
    have hhp0_s : backlogM (d.hostPaused m.sender) (readyAtM f (pl.sTrig b k d) d) = 0 :=
      cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone m.sender)
        (hsh.hostPaused_right m.sender) (hep 0)
        (by unfold Piece1Spec.epULo Piece1Spec.epLoPre W_pre_lo
            rw [ite_eq_left hn_lt]; dsimp only [k] at hcap_ge ⊢
            have h1 := le_max_left (pl.D_trig + blkHi1 m) sp.W_cut
            have h2 := le_max_left (max (pl.D_trig + blkHi1 m) sp.W_cut) (W_cd_pre m p)
            linarith)
        (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only [k] at hcap_le ⊢
            linarith [p1.hτ_trig, pl.hD_rev])
    have ⟨_, t_f, hfat⟩ := canSend_and_handoverFirstAt_of_ready_not_hp0 pl su hB hR
      (by linarith [p1.hH_hp0_cap, p1.hH_hp0_nn]) hndev hhp0_s
    have hpkt_or_drop : d.dropped m.sender j (handoverNumber f p la j (pl.sTrig b k d) d) = true
        ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j (pl.sTrig b k d) d) := by
      rcases htr with hdrop | ⟨t_tx, t_own, t_rx, htx1, htx2, hown1, hown2, hrx1, hrx2, hsum⟩
      · exact Or.inl hdrop
      · have htx_le : d.txJitter m.sender t_tx ≤ p1.d_tx_hi := by
          by_contra hgt; push Not at hgt
          exact hjit 1 (by decide) (redrawnWindowHit_of_tx hsh (i := n) (t := t_tx)
            (by unfold Piece1Spec.jitULo Piece1Spec.W_pipe_lo; dsimp only
                rw [ite_eq_left hn_lt]; dsimp only [k] at htx1
                linarith [le_max_right (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)])
            (by unfold Piece1Spec.jitUHi; dsimp only; dsimp only [k] at htx2
                have : 0 ≤ pl.D_rev + t34 m p := by
                  have := pl.hD_rev; unfold t34; have := su.htick; positivity
                linarith [le_max_left (pl.D_rev + t34 m p) (pl.tickHi + t34 m p)]) hgt)
        have hown_le : d.jitter m.sender j t_own ≤ p1.d_own_hi := by
          by_contra hgt; push Not at hgt
          exact hjit 3 (by decide) (redrawnWindowHit_of_own hsh (i := n) (t := t_own)
            (by unfold Piece1Spec.jitULo Piece1Spec.W_pipe_lo; dsimp only
                rw [ite_eq_left hn_lt]; dsimp only [k] at hown1
                linarith [le_max_right (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)])
            (by unfold Piece1Spec.jitUHi; dsimp only; dsimp only [k] at hown2
                have : 0 ≤ pl.D_rev + t34 m p := by
                  have := pl.hD_rev; unfold t34; have := su.htick; positivity
                linarith [le_max_left (pl.D_rev + t34 m p) (pl.tickHi + t34 m p + sp.D_f)]) hgt)
        have hrx_le : d.rxJitter j t_rx ≤ p1.d_rx_hi := by
          by_contra hgt; push Not at hgt
          exact hjit 5 (by decide) (redrawnWindowHit_of_rx hsh (i := n) (t := t_rx)
            (by unfold Piece1Spec.jitULo Piece1Spec.W_pipe_lo; dsimp only
                rw [ite_eq_left hn_lt]; dsimp only [k] at hrx1
                linarith [le_max_right (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)])
            (by unfold Piece1Spec.jitUHi; dsimp only; dsimp only [k] at hrx2
                have : 0 ≤ pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe := by
                  have := pl.hD_rev; have := (f.roundTrip_pos m.sender j).le
                  have := p1.hD_pipe_nn; unfold t34; have := su.htick; positivity
                linarith [le_max_left (pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe)
                  (pl.tickHi + t34 m p + pl.D_fwd)]) hgt)
        have hlt_trig : p1.d_pkt_trig
            ≤ d.pktJitter m.sender j (handoverNumber f p la j (pl.sTrig b k d) d) := by
          linarith [p1.htrig_bud]
        exact Or.inr (p1.hd_pkt_U_le_trig.trans hlt_trig)
    exact hch.1 hn_lt (handoverOfOptMessage_sentIn (measurable_preTrigOpt pl b p1.K_start k)
      (preTrigOpt_maskDraw pl b p1.K_start k) hpre_eq hfat (by
        change d.dropped m.sender j _ = true ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j _
        exact hpkt_or_drop))
  · exact hno_revPos k (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  · intro hdiff
    rcases evRevDiff_imp_rx_or_abPkt pl su.htick hd hsh p1.d_rx_diff hdiff with hrx | hpkt
    · obtain ⟨t_rx, h1, h2, hgt⟩ := hrx
      exact hjit 6 (by decide) (redrawnWindowHit_of_rx hsh (i := n) (t := t_rx)
        (by unfold Piece1Spec.jitULo; dsimp only; exact h1)
        (by unfold Piece1Spec.jitUHi; dsimp only; exact h2) hgt)
    · exact hch.2.2.1 ⟨hdiff, hpkt⟩
  · intro hrevj
    exact hno_revPos k (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      (evRevJitPre_imp_evRevPos p1.hrev_jit_ge hrevj)

/-- Helper: splits any sum over `Fin 21` into `0 + (1..9) + (10..19) + 20`. -/
private theorem fin21_sum_split (g : Fin 21 → ℝ) :
    ∑ r : Fin 21, g r = g 0 + (∑ i : Fin 9, g ⟨1 + i.1, by omega⟩)
      + (∑ q : Fin 10, g ⟨10 + q.1, by omega⟩) + g 20 := by
  have h1 : ∑ r : Fin 21, g r = (∑ r : Fin 20, g r.castSucc) + g 20 :=
    Fin.sum_univ_castSucc g
  have h2 : ∑ r : Fin 20, g r.castSucc
      = (∑ r : Fin 10, g (Fin.castAdd 10 r).castSucc)
        + ∑ q : Fin 10, g (Fin.natAdd 10 q).castSucc :=
    Fin.sum_univ_add (a := 10) (b := 10) (fun r : Fin (10 + 10) => g r.castSucc)
  have h3 : ∑ r : Fin 10, g (Fin.castAdd 10 r).castSucc
      = g 0 + ∑ i : Fin 9, g (Fin.castAdd 10 i.succ).castSucc :=
    Fin.sum_univ_succ (fun r : Fin 10 => g (Fin.castAdd 10 r).castSucc)
  have heq1 : (∑ i : Fin 9, g (Fin.castAdd 10 i.succ).castSucc)
      = ∑ i : Fin 9, g ⟨1 + i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext (by simp [Nat.add_comm]))
  have heq2 : (∑ q : Fin 10, g (Fin.natAdd 10 q).castSucc)
      = ∑ q : Fin 10, g ⟨10 + q.1, by omega⟩ :=
    Finset.sum_congr rfl fun q _ => congrArg g (Fin.ext (by simp [Nat.add_comm]))
  rw [h1, h2, h3, heq1, heq2]

open Classical in
/-- Single-step pre-`0` `QLoss \ QLoss` and `W_k` decomposition for `p1_pre_step_split`. -/
private theorem p1_pre_arr_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (ht : Piece1Tame p1 d)
    (hcalm1 : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig d)
    {n : ℕ} (hn : n < p1.K_eff) :
    let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
    let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k
    let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)
    let W_k := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
        (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
          ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
        ((Finset.range p.arqBatchCap).filter fun l => EvWPipe pl p1.D_fwd_pipe la b q l d).card
    let epCl : Fin 9 → Prop := fun i =>
      cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n
    let jitH : Fin 10 → Prop := fun q =>
      redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n
    (((Qk1 \ Qk).card : ℝ) + (W_k : ℝ))
      ≤ (((Qk1 \ Qk).filter fun s => pl.slotOf s d < p1.q_skip).card : ℝ)
        + (∑ i : Fin 9, by classical exact if epCl i then 0 else p1.epStepArr i)
        + (∑ q : Fin 10, by classical exact if jitH q then p1.jitStepArr q else 0)
        + p1XCh p1 w la b n d := by
  classical
  intro k Qk Qk1 W_k epCl jitH
  have hd := hR.regular; have hsh := hR.shaped
  have hn_lt : n < p1.K_start := by have := p1.K_eff_add_two; omega
  have hk_neg : k < 0 := by dsimp only [k]; have := p1.K_eff_add_two; omega
  have hsp0 : d.split m.sender m.sender = 1 / 2 := by linarith [hsh.split_swap m.sender m.sender]
  -- Part A: `(Qk1 \ Qk).card ≤ qLow + ∑ epArr + ∑ jitUArr + nSlot`.
  have hpartA : ((Qk1 \ Qk).card : ℝ)
      ≤ (((Qk1 \ Qk).filter fun s => pl.slotOf s d < p1.q_skip).card : ℝ)
        + (∑ i : Fin 9, if epCl i then 0 else p1.epStepArr i)
        + (∑ q ∈ ({0, 2, 4} : Finset (Fin 10)), if jitH q then p1.jitStepArr q else 0)
        + (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d
            ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
            ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card : ℝ) := by
    have hsplit_q : (Qk1 \ Qk).card
        = ((Qk1 \ Qk).filter fun s => pl.slotOf s d < p1.q_skip).card
          + ((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d).card := by
      have := (Finset.card_filter_add_card_filter_not (s := Qk1 \ Qk)
        (fun s => pl.slotOf s d < p1.q_skip)).symm
      rw [this]; congr 2; ext s; simp [not_lt]
    have hle5 : ((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d).card ≤ 5 := by
      have hsub : (Qk1 \ Qk).filter (fun s => p1.q_skip ≤ pl.slotOf s d)
          ⊆ Finset.Ico (pl.sTrig b k d) (pl.sTrig b (k + 1) d) := fun s hs => by
        have hst := (qLoss_dirty_step pl su.htick hd k).2 s (Finset.mem_filter.1 hs).1
        exact Finset.mem_Ico.2 ⟨hst.2.1, hst.2.2.1⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Nat.card_Ico]; exact sTrig_step_card_le_five pl su.htick hd (b := b) k)
    have hsum_ep_nn : 0 ≤ ∑ i : Fin 9, if epCl i then 0 else p1.epStepArr i :=
      Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact le_rfl
        · fin_cases i <;> dsimp only [Piece1Spec.epStepArr] <;> norm_num
    have hsum_jitU_nn : 0 ≤ ∑ q ∈ ({0, 2, 4} : Finset (Fin 10)),
        if jitH q then p1.jitStepArr q else 0 :=
      Finset.sum_nonneg fun q hq => by
        split_ifs
        · fin_cases q <;> simp at hq <;> dsimp only [Piece1Spec.jitStepArr] <;> norm_num
        · exact le_rfl
    by_cases hep_all : ∀ i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)), epCl i
    · by_cases hjitU_any : ∃ q ∈ ({0, 2, 4} : Finset (Fin 10)), jitH q
      · obtain ⟨q₀, hq0_m, hq0⟩ := hjitU_any
        have hterm5 : (5 : ℝ) ≤ ∑ q ∈ ({0, 2, 4} : Finset (Fin 10)),
            if jitH q then p1.jitStepArr q else 0 := by
          have h1 := Finset.single_le_sum (f := fun q : Fin 10 =>
              if jitH q then p1.jitStepArr q else 0)
            (fun q hq => by
              split_ifs
              · fin_cases q <;> simp at hq <;> dsimp only [Piece1Spec.jitStepArr] <;> norm_num
              · exact le_rfl) hq0_m
          rw [ite_eq_left hq0] at h1
          have h5 : p1.jitStepArr q₀ = 5 := by
            fin_cases q₀ <;> simp at hq0_m <;> rfl
          linarith
        have hle5' : (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d).card : ℝ) ≤ 5 := by
          exact_mod_cast hle5
        rw [hsplit_q]; push_cast
        have : (0 : ℝ) ≤ (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d
            ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
            ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card : ℝ) :=
          Nat.cast_nonneg _
        linarith
      · push Not at hjitU_any
        have hsub : (Qk1 \ Qk).filter (fun s => p1.q_skip ≤ pl.slotOf s d)
            ⊆ (Qk1 \ Qk).filter (fun s => p1.q_skip ≤ pl.slotOf s d
              ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                  ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
              ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                  (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t) := by
          intro s hs
          obtain ⟨hsD, hslot_ge⟩ := Finset.mem_filter.1 hs
          obtain ⟨hs_lt, hst_lo, hst_hi, hloss⟩ := (qLoss_dirty_step pl su.htick hd k).2 s hsD
          obtain ⟨hng_lo, hng_hi⟩ :=
            nextGrid_bounds_of_sTrig_Ico pl su hd hsh p1.hblk_trig hst_lo hst_hi
          obtain ⟨hcap_lo, hcap_hi⟩ := p1_sTrig_cap_bounds pl hd hst_lo hst_hi
          have hstep1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 1)
            (by omega)).2
          have h1z : (((k + 1) - k : ℤ) : ℝ) = 1 := by push_cast; ring
          rw [h1z, one_mul] at hstep1
          set ks : ℤ := pl.nextGrid s d - pl.z0 b d
          have hks_lo : k - (trigLagTicks pl : ℤ) ≤ ks := by dsimp only [ks]; omega
          have hks_hi : ks ≤ k + 1 := by dsimp only [ks]; omega
          have hnot_anc : ¬ pl.nextGrid s d ≤ pl.z0 b d - (p1.K_qloss : ℤ) := by
            unfold Piece1Spec.K_qloss; dsimp only [k] at hng_lo; omega
          have hnot_fwd : ¬ EvBlockFwdLoss pl s d := by
            intro ⟨t, ht1, ht2, hbad⟩
            have ht_lo : pl.gridTime b k d - W_pre_lo sp ≤ t := by
              unfold W_pre_lo
              have h1 := le_max_left (pl.D_trig + blkHi1 m) sp.W_cut
              have h2 := le_max_left (max (pl.D_trig + blkHi1 m) sp.W_cut) (W_cd_pre m p)
              linarith
            have ht_hi : t ≤ pl.gridTime b k d + pl.D_rev := by linarith [p1.hblk_hi_rev]
            have h0 := cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone m.sender)
              (hsh.hostPaused_right m.sender) (hep_all 0 (by decide)) (t := t)
              (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht_lo)
              (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; exact ht_hi)
            have h1 := cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone m.sender j)
              (hsh.outage_right m.sender j) (hep_all 1 (by decide)) (t := t)
              (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht_lo)
              (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; linarith [sp.hD_f_nn])
            have h2 := cleanPast_imp_backlogM_eq_zero (hsh.linkPaused_monotone m.sender j)
              (hsh.linkPaused_right m.sender j) (hep_all 2 (by decide)) (t := t)
              (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht_lo)
              (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; exact ht_hi)
            have h3 := cleanPast_imp_backlogM_eq_zero (hsh.mediumStorm_monotone m.sender)
              (hsh.mediumStorm_right m.sender) (hep_all 3 (by decide)) (t := t)
              (by unfold Piece1Spec.epULo Piece1Spec.epLoPre; rw [ite_eq_left hn_lt]; exact ht_lo)
              (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; exact ht_hi)
            have h4 : backlogM d.channelStorm
                (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 := by
              rw [hsp0]
              exact p1.cs_backlogM_eq_zero_of_cleanPast hsh ht (hep_all 4 (by decide))
                (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_rev_pre
                    rw [ite_eq_left hn_lt]
                    have := le_max_left (W_pre_lo sp + f.roundTrip m.sender j) (t34 m p + cp.B_st)
                    linarith [(f.roundTrip_pos m.sender j).le,
                      (f.roundTrip_pos m.sender m.sender).le])
                (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift
                    linarith [(f.roundTrip_pos m.sender m.sender).le,
                      (f.roundTrip_pos j m.sender).le])
            rcases hbad with h | h | ⟨h | h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
          have hnot_hpj : ¬ EvHpjU pl b ks d := by
            intro ⟨t, ht1, ht2, hpos⟩
            have hth_nn : 0 ≤ pl.tickHi := by
              unfold WifiArqPlan.tickHi; exact mul_nonneg (Real.exp_pos _).le su.htick.le
            have htl_nn : 0 ≤ pl.tickLo := by
              unfold WifiArqPlan.tickLo; exact mul_nonneg (Real.exp_pos _).le su.htick.le
            have huk_lo : pl.gridTime b k d - (trigLagTicks pl : ℝ) * pl.tickHi
                ≤ pl.gridTime b ks d := by
              by_cases hle : ks ≤ k
              · have hs := (pl.gridTime_diff_bounds su.htick hd b hle).2
                have hdl : ((k - ks : ℤ) : ℝ) ≤ (trigLagTicks pl : ℝ) := by exact_mod_cast
                  (by omega : k - ks ≤ (trigLagTicks pl : ℤ))
                nlinarith
              · push Not at hle
                have hs := (pl.gridTime_diff_bounds su.htick hd b hle.le).1
                have hdl : (0 : ℝ) ≤ ((ks - k : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ ks - k)
                nlinarith
            have huk_hi : pl.gridTime b ks d ≤ pl.gridTime b k d + pl.tickHi := by
              by_cases hle : ks ≤ k
              · have hs := (pl.gridTime_diff_bounds su.htick hd b hle).1
                have hdl : (0 : ℝ) ≤ ((k - ks : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ k - ks)
                nlinarith
              · push Not at hle
                have heq : ks = k + 1 := by omega
                rw [heq]; linarith
            have h5 := cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone j)
              (hsh.hostPaused_right j) (hep_all 5 (by decide)) (t := t)
              (by unfold Piece1Spec.epULo Piece1Spec.epLoPre Piece1Spec.W_hpj_pre
                  rw [ite_eq_left hn_lt]; dsimp only [k] at huk_lo ⊢
                  have h1 := le_max_left ((trigLagTicks pl : ℝ) * pl.tickHi + pl.Δ) (W_pre_lo sp)
                  have h2 := le_max_left
                    (max ((trigLagTicks pl : ℝ) * pl.tickHi + pl.Δ) (W_pre_lo sp))
                    (t34 m p + cp.B_st)
                  linarith)
              (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only [k] at huk_hi ⊢
                  linarith [le_max_right (pl.D_rev + pl.D_fwd) pl.tickHi])
            linarith
          rcases hloss with hanc | ⟨q, hq_eq, hq_bad⟩ | hfwd | hhpj
          · exact absurd hanc hnot_anc
          · have hks_in : ks ∈ Finset.Ico (-(p1.K_qloss : ℤ) - (p1.M_trig : ℤ) - 1) 0 := by
              refine Finset.mem_Ico.2 ⟨?_, ?_⟩
              · unfold Piece1Spec.K_qloss; have := p1.hM_trig; dsimp only [k] at hks_lo; omega
              · dsimp only [k] at hks_hi; have := p1.K_eff_add_two; omega
            have hndev := hcalm1.2.2.2.2.2.2.1 ks hks_in q
            have hready_s : readyAtM f s d
                ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can := by
              by_contra hgt; push Not at hgt
              exact hndev ⟨s, hs_lt, by dsimp only [ks]; ring, hq_eq, hgt⟩
            have hcap_rd : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d := by
              simpa only [sub_self, mul_zero, add_zero] using
                captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
            have hhp0_s : backlogM (d.hostPaused m.sender) (readyAtM f s d) = 0 :=
              cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone m.sender)
                (hsh.hostPaused_right m.sender) (hep_all 0 (by decide))
                (by unfold Piece1Spec.epULo Piece1Spec.epLoPre W_pre_lo
                    rw [ite_eq_left hn_lt]; dsimp only [k] at hcap_lo ⊢
                    have h1 := le_max_left (pl.D_trig + blkHi1 m) sp.W_cut
                    have h2 := le_max_left (max (pl.D_trig + blkHi1 m) sp.W_cut) (W_cd_pre m p)
                    linarith)
                (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; dsimp only [k] at hcap_hi hstep1 ⊢
                    linarith [p1.hblk_hi_rev])
            have ⟨_, hfat⟩ := canSend_and_handoverFirstAt_of_ready_not_hp0 pl su hB hR
              (by linarith [p1.hH_hp0_cap, p1.hH_hp0_nn]) hready_s hhp0_s
            have hks_t_bounds : pl.gridTime b k d - (trigLagTicks pl : ℝ) * pl.tickHi
                  ≤ pl.gridTime b ks d ∧ pl.gridTime b ks d ≤ pl.gridTime b k d + pl.tickHi := by
              have hth_nn : 0 ≤ pl.tickHi := by
                unfold WifiArqPlan.tickHi; exact mul_nonneg (Real.exp_pos _).le su.htick.le
              have htl_nn : 0 ≤ pl.tickLo := by
                unfold WifiArqPlan.tickLo; exact mul_nonneg (Real.exp_pos _).le su.htick.le
              constructor
              · by_cases hle : ks ≤ k
                · have hs := (pl.gridTime_diff_bounds su.htick hd b hle).2
                  have hdl : ((k - ks : ℤ) : ℝ) ≤ (trigLagTicks pl : ℝ) := by
                    exact_mod_cast (by omega : k - ks ≤ (trigLagTicks pl : ℤ))
                  nlinarith
                · push Not at hle
                  have hs := (pl.gridTime_diff_bounds su.htick hd b hle.le).1
                  have hdl : (0 : ℝ) ≤ ((ks - k : ℤ) : ℝ) := by
                    exact_mod_cast (by omega : 0 ≤ ks - k)
                  nlinarith
              · by_cases hle : ks ≤ k
                · have hs := (pl.gridTime_diff_bounds su.htick hd b hle).1
                  have hdl : (0 : ℝ) ≤ ((k - ks : ℤ) : ℝ) := by
                    exact_mod_cast (by omega : 0 ≤ k - ks)
                  nlinarith
                · push Not at hle
                  have heq : ks = k + 1 := by omega
                  rw [heq]; linarith
            have htx_U_le : ∀ t, pl.gridTime b ks d - W_U pl ≤ t → t ≤ pl.gridTime b ks d →
                d.txJitter m.sender t ≤ p1.d_tx_U := fun t ht1 ht2 => by
              by_contra hgt; push Not at hgt
              exact hjitU_any 0 (by decide) (redrawnWindowHit_of_tx hsh (i := n) (t := t)
                (by unfold Piece1Spec.jitULo Piece1Spec.W_U_eff; dsimp only [k] at hks_t_bounds ⊢
                    linarith)
                (by unfold Piece1Spec.jitUHi; dsimp only [k] at hks_t_bounds ⊢; linarith) hgt)
            have hown_U_le : ∀ t, pl.gridTime b ks d - W_U pl ≤ t → t ≤ pl.gridTime b ks d →
                d.jitter m.sender j t ≤ p1.d_own_U := fun t ht1 ht2 => by
              by_contra hgt; push Not at hgt
              exact hjitU_any 2 (by decide) (redrawnWindowHit_of_own hsh (i := n) (t := t)
                (by unfold Piece1Spec.jitULo Piece1Spec.W_U_eff; dsimp only [k] at hks_t_bounds ⊢
                    linarith)
                (by unfold Piece1Spec.jitUHi; dsimp only [k] at hks_t_bounds ⊢; linarith) hgt)
            have hrx_U_le : ∀ t, pl.gridTime b ks d - W_U pl ≤ t → t ≤ pl.gridTime b ks d →
                d.rxJitter j t ≤ p1.d_rx_U := fun t ht1 ht2 => by
              by_contra hgt; push Not at hgt
              exact hjitU_any 4 (by decide) (redrawnWindowHit_of_rx hsh (i := n) (t := t)
                (by unfold Piece1Spec.jitULo Piece1Spec.W_U_eff; dsimp only [k] at hks_t_bounds ⊢
                    linarith)
                (by unfold Piece1Spec.jitUHi; dsimp only [k] at hks_t_bounds ⊢; linarith) hgt)
            have hs_uniq : ∀ s' < b, pl.nextGrid s' d = pl.z0 b d + ks → pl.slotOf s' d = q.1 →
                s' = s := fun s' hs'_lt hng' hsl' => by
              have h1 := slotBlockOpt_eq_some_of_regular pl su.htick su.hj hd hsh hs_lt
                (show pl.nextGrid s d = pl.z0 b d + ks by dsimp only [ks]; ring) hq_eq
              have h2 := slotBlockOpt_eq_some_of_regular pl su.htick su.hj hd hsh hs'_lt hng' hsl'
              exact Option.some.inj (h2.symm.trans h1)
            refine Finset.mem_filter.2 ⟨hsD, hslot_ge, ?_, hfat⟩
            have hjsc_nn : 0 ≤ jScaleSingle f j := by
              unfold jScaleSingle
              have := f.stormJitterFactor_nonneg m.sender j
              linarith [le_max_left (f.stormJitterFactor m.sender j)
                (f.channelJitterFactor m.sender j)]
            have hblk_nn : 0 ≤ pl.blkLo := by
              unfold WifiArqPlan.blkLo; have := m.rate_pos; positivity
            rcases hq_bad with hdev | hjit_u | hjit_st
            · exact absurd hdev hndev
            · obtain ⟨s', hs'_lt, hng', hsl', hbad⟩ := hjit_u
              have hs'_eq := hs_uniq s' hs'_lt hng' hsl'; subst hs'_eq
              rcases hbad with hdrop | ⟨t_tx, t_own, t_rx, htx1, htx2, hown1, hown2,
                  hrx1, hrx2, hsum⟩
              · exact Or.inl hdrop
              · have h1 := htx_U_le t_tx htx1 htx2
                have h2 := hown_U_le t_own hown1 hown2
                have h3 := hrx_U_le t_rx hrx1 hrx2
                have hq_r : ((p1.q_skip + 1 : ℕ) : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : p1.q_skip + 1 ≤ q.1 + 1)
                have hmul : ((p1.q_skip + 1 : ℕ) : ℝ) * pl.blkLo
                    ≤ ((q.1 + 1 : ℕ) : ℝ) * pl.blkLo :=
                  mul_le_mul_of_nonneg_right hq_r hblk_nn
                exact Or.inr (by linarith [p1.hU_bud])
            · obtain ⟨s', hs'_lt, hng', hsl', hbad⟩ := hjit_st
              have hs'_eq := hs_uniq s' hs'_lt hng' hsl'; subst hs'_eq
              rcases hbad with hdrop
                  | ⟨t_tx, t_own, htx1, htx2, hown1, hown2, hsum1⟩
                  | ⟨t_tx, htx1, htx2, hsum2⟩
              · exact Or.inl hdrop
              · have h1 := htx_U_le t_tx htx1 htx2
                have h2 := hown_U_le t_own hown1 hown2
                have h2s := mul_le_mul_of_nonneg_left h2 hjsc_nn
                exact Or.inr (by linarith [p1.hU_storm1])
              · have h1 := htx_U_le t_tx htx1 htx2
                exact Or.inr (by linarith [p1.hU_storm2])
          · exact absurd hfwd hnot_fwd
          · exact absurd hhpj hnot_hpj
        have hcard_le : (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d).card : ℝ)
            ≤ (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d
                ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                    ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
                ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                    (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        rw [hsplit_q]; push_cast; linarith
    · push Not at hep_all
      obtain ⟨i₀, hi0_m, hi0⟩ := hep_all
      have hterm5 : (5 : ℝ) ≤ ∑ i : Fin 9, if epCl i then 0 else p1.epStepArr i := by
        have h1 := Finset.single_le_sum (f := fun i : Fin 9 =>
            if epCl i then 0 else p1.epStepArr i)
          (fun i _ => by
            split_ifs
            · exact le_rfl
            · fin_cases i <;> dsimp only [Piece1Spec.epStepArr] <;> norm_num)
          (Finset.mem_univ i₀)
        rw [ite_eq_right hi0] at h1
        have h5 : p1.epStepArr i₀ = 5 := by fin_cases i₀ <;> simp at hi0_m <;> rfl
        linarith
      have hle5' : (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d).card : ℝ) ≤ 5 := by
        exact_mod_cast hle5
      rw [hsplit_q]; push_cast
      have : (0 : ℝ) ≤ (((Qk1 \ Qk).filter fun s => p1.q_skip ≤ pl.slotOf s d
          ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
              ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
          ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
              (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
  -- Part B: `W_k ≤ ∑_{q ∈ {1, 3, 5}} jitStepArr + nPipe`.
  have hpartB : (W_k : ℝ)
      ≤ (∑ q ∈ ({1, 3, 5} : Finset (Fin 10)), if jitH q then p1.jitStepArr q else 0)
        + ((∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
            (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
            ((Finset.range p.arqBatchCap).filter fun l =>
              olderSent pl la b q l d
                ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                    ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card)
          : ℝ) := by
    have hsum_hi_nn : 0 ≤ ∑ q ∈ ({1, 3, 5} : Finset (Fin 10)),
        if jitH q then p1.jitStepArr q else 0 :=
      Finset.sum_nonneg fun q hq => by
        split_ifs
        · fin_cases q <;> simp at hq <;> dsimp only [Piece1Spec.jitStepArr] <;> positivity
        · exact le_rfl
    by_cases hhi_any : ∃ q ∈ ({1, 3, 5} : Finset (Fin 10)), jitH q
    · obtain ⟨q₀, hq0_m, hq0⟩ := hhi_any
      have hWk_le : W_k ≤ p1.M_q_per_k * p.arqBatchCap := by
        dsimp only [W_k]
        calc ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
              (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
              ((Finset.range p.arqBatchCap).filter fun l =>
                EvWPipe pl p1.D_fwd_pipe la b q l d).card
            ≤ ∑ _q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
                (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                  ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
                p.arqBatchCap := Finset.sum_le_sum fun _ _ =>
              (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
          _ = ((Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
                (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                  ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev)).card * p.arqBatchCap := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ p1.M_q_per_k * p.arqBatchCap :=
              Nat.mul_le_mul_right _ (pre_tick_window_overlap_le p1 su.htick hd)
      have hterm : ((p1.M_q_per_k * p.arqBatchCap : ℕ) : ℝ)
          ≤ ∑ q ∈ ({1, 3, 5} : Finset (Fin 10)), if jitH q then p1.jitStepArr q else 0 := by
        have h1 := Finset.single_le_sum (f := fun q : Fin 10 =>
            if jitH q then p1.jitStepArr q else 0)
          (fun q hq => by
            split_ifs
            · fin_cases q <;> simp at hq <;> dsimp only [Piece1Spec.jitStepArr] <;> positivity
            · exact le_rfl) hq0_m
        rw [ite_eq_left hq0] at h1
        have heq : p1.jitStepArr q₀ = ((p1.M_q_per_k * p.arqBatchCap : ℕ) : ℝ) := by
          fin_cases q₀ <;> simp at hq0_m <;> simp [Piece1Spec.jitStepArr]
        linarith
      have hWk_r : (W_k : ℝ) ≤ ((p1.M_q_per_k * p.arqBatchCap : ℕ) : ℝ) := by exact_mod_cast hWk_le
      exact (hWk_r.trans hterm).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    · push Not at hhi_any
      have hle_nat : W_k ≤ ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
            (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
            ((Finset.range p.arqBatchCap).filter fun l =>
              olderSent pl la b q l d
                ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                    ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card := by
        refine Finset.sum_le_sum fun q hq => Finset.card_le_card fun l hl => ?_
        obtain ⟨hlr, hsent, hpipe⟩ := Finset.mem_filter.1 hl
        obtain ⟨hlo_q, hhi_q⟩ := (Finset.mem_filter.1 hq).2
        have hw_diff := tWHi_sub_tWLo_le pl su.htick (b := b) (q := q) hd
        refine Finset.mem_filter.2 ⟨hlr, hsent, ?_⟩
        rcases hpipe with hdrop | ⟨t_tx, t_own, t_rx, htx1, htx2, hown1, hown2, hrx1, hrx2, hsum⟩
        · exact Or.inl hdrop
        · have htx_le : d.txJitter m.sender t_tx ≤ p1.d_tx_hi := by
            by_contra hgt; push Not at hgt
            exact hhi_any 1 (by decide) (redrawnWindowHit_of_tx hsh (i := n) (t := t_tx)
              (by unfold Piece1Spec.jitULo Piece1Spec.W_pipe_lo; dsimp only
                  rw [ite_eq_left hn_lt]; dsimp only [k] at hlo_q
                  linarith [le_max_left (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)])
              (by unfold Piece1Spec.jitUHi; dsimp only; dsimp only [k] at hhi_q
                  linarith [le_max_left (pl.D_rev + t34 m p) (pl.tickHi + t34 m p)]) hgt)
          have hown_le : d.jitter m.sender j t_own ≤ p1.d_own_hi := by
            by_contra hgt; push Not at hgt
            exact hhi_any 3 (by decide) (redrawnWindowHit_of_own hsh (i := n) (t := t_own)
              (by unfold Piece1Spec.jitULo Piece1Spec.W_pipe_lo; dsimp only
                  rw [ite_eq_left hn_lt]; dsimp only [k] at hlo_q
                  linarith [le_max_left (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)])
              (by unfold Piece1Spec.jitUHi; dsimp only; dsimp only [k] at hhi_q
                  linarith [le_max_left (pl.D_rev + t34 m p) (pl.tickHi + t34 m p + sp.D_f)]) hgt)
          have hrx_le : d.rxJitter j t_rx ≤ p1.d_rx_hi := by
            by_contra hgt; push Not at hgt
            exact hhi_any 5 (by decide) (redrawnWindowHit_of_rx hsh (i := n) (t := t_rx)
              (by unfold Piece1Spec.jitULo Piece1Spec.W_pipe_lo; dsimp only
                  rw [ite_eq_left hn_lt]; dsimp only [k] at hlo_q
                  linarith [le_max_left (W_cd_pre m p + 2 * t34 m p) (pl.D_trig + blkHi1 m)])
              (by unfold Piece1Spec.jitUHi; dsimp only; dsimp only [k] at hhi_q
                  linarith [le_max_left
                    (pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe)
                    (pl.tickHi + t34 m p + pl.D_fwd)]) hgt)
          exact Or.inr (by linarith [p1.hpipe_bud])
      have hle_r : (W_k : ℝ) ≤ ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
            (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
            (((Finset.range p.arqBatchCap).filter fun l =>
              olderSent pl la b q l d
                ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                    ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card
              : ℝ) := by
        rw [← Nat.cast_sum]; exact Nat.cast_le.2 hle_nat
      linarith
  have hsum_jit : (∑ q ∈ ({0, 2, 4} : Finset (Fin 10)), if jitH q then p1.jitStepArr q else 0)
      + (∑ q ∈ ({1, 3, 5} : Finset (Fin 10)), if jitH q then p1.jitStepArr q else 0)
      ≤ ∑ q : Fin 10, if jitH q then p1.jitStepArr q else 0 := by
    have hdisj : Disjoint ({0, 2, 4} : Finset (Fin 10)) ({1, 3, 5} : Finset (Fin 10)) := by decide
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun q => by
      split_ifs
      · fin_cases q <;> dsimp only [Piece1Spec.jitStepArr] <;> positivity
      · exact le_rfl
  have hp1_eq : p1XCh p1 w la b n d
      = ((Finset.filter (fun s => p1.q_skip ≤ pl.slotOf s d
            ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
            ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
          (Qk1 \ Qk)).card : ℝ)
        + ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
            (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
            (((Finset.range p.arqBatchCap).filter fun l =>
              olderSent pl la b q l d
                ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                    ∨ p1.d_pkt_pipe
                        ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card : ℝ) := by
    unfold p1XCh; dsimp only; rw [Nat.cast_sum]
  rw [hp1_eq]; linarith

omit [DecidableEq H] in
private theorem p1_epStepArr_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) : 0 ≤ p1.epStepArr i := by
  fin_cases i <;> dsimp only [Piece1Spec.epStepArr] <;> norm_num

omit [DecidableEq H] in
private theorem p1_jitStepArr_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) : 0 ≤ p1.jitStepArr q := by
  fin_cases q <;> dsimp only [Piece1Spec.jitStepArr] <;> positivity

omit [DecidableEq H] in
private theorem p1_jitPreB_of_mem_U {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {q : Fin 10} (hU : q.1 ∈ ({0, 2, 4} : Finset ℕ)) :
    p1.jitPreB q = p1.c_jit q ∧ q.1 ∉ ({7, 8, 9} : Finset ℕ) := by
  fin_cases q <;> simp at hU ⊢ <;> rfl

omit [DecidableEq H] in
private theorem p1_jitPreB_of_not_U {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {q : Fin 10} (hU : q.1 ∉ ({0, 2, 4} : Finset ℕ)) :
    p1.jitPreB q = (p.arqBatchCap : ℝ) := by
  fin_cases q <;> simp at hU <;> rfl

omit [DecidableEq H] in
private theorem p1_jitStepArr_of_789 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {q : Fin 10} (h7 : q.1 ∈ ({7, 8, 9} : Finset ℕ)) :
    p1.jitStepArr q = 0 := by
  fin_cases q <;> simp at h7 <;> rfl

private def p1C21 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (r : Fin 21) : ℝ :=
  if h0 : r.1 = 0 then (p1.q_skip : ℝ)
  else if h1 : r.1 < 10 then p1.c_ep ⟨r.1 - 1, by omega⟩
  else if h2 : r.1 < 20 then p1.c_jit ⟨r.1 - 10, by omega⟩
  else p1.c_ch

private def p1A21 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (r : Fin 21) : ℝ :=
  if h0 : r.1 = 0 then 0
  else if h1 : r.1 < 10 then p1.A_ep ⟨r.1 - 1, by omega⟩
  else if h2 : r.1 < 20 then p1.A_jit ⟨r.1 - 10, by omega⟩
  else p1.A_ch

private def p1Cl21 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (la : ℕ+) (b : ℕ) (d : Draw H R) (r : Fin 21) (n : ℕ) : Prop :=
  if h0 : r.1 = 0 then True
  else if h1 : r.1 < 10 then
    let i : Fin 9 := ⟨r.1 - 1, by omega⟩
    cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n
  else if h2 : r.1 < 20 then
    let q : Fin 10 := ⟨r.1 - 10, by omega⟩
    if q.1 ∈ ({0, 2, 4} : Finset ℕ) then True
    else ¬ redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
      (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n
  else p1CleanCh p1 la b n d

open Classical in
private noncomputable def p1X21 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R)
    (r : Fin 21) (n : ℕ) : ℝ :=
  let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
  if h0 : r.1 = 0 then
    (((QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)
        \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k).filter
          fun s => pl.slotOf s d < p1.q_skip).card : ℝ)
  else if h1 : r.1 < 10 then
    let i : Fin 9 := ⟨r.1 - 1, by omega⟩
    if cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n then 0 else p1.epStepArr i
  else if h2 : r.1 < 20 then
    let q : Fin 10 := ⟨r.1 - 10, by omega⟩
    if redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n
    then p1.jitStepArr q else 0
  else p1XCh p1 w la b n d

omit [DecidableEq H] in
private theorem p1C21_0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps) :
    p1C21 p1 0 = (p1.q_skip : ℝ) := by unfold p1C21; simp

omit [DecidableEq H] in
private theorem p1C21_ep {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (i : Fin 9) : p1C21 p1 ⟨1 + i.1, by omega⟩ = p1.c_ep i := by
  unfold p1C21; dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

omit [DecidableEq H] in
private theorem p1C21_jit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (q : Fin 10) : p1C21 p1 ⟨10 + q.1, by omega⟩ = p1.c_jit q := by
  unfold p1C21; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

omit [DecidableEq H] in
private theorem p1C21_20 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps) :
    p1C21 p1 20 = p1.c_ch := by
  unfold p1C21
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide)]

omit [DecidableEq H] in
private theorem p1A21_0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps) :
    p1A21 p1 0 = 0 := by unfold p1A21; simp

omit [DecidableEq H] in
private theorem p1A21_ep {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (i : Fin 9) : p1A21 p1 ⟨1 + i.1, by omega⟩ = p1.A_ep i := by
  unfold p1A21; dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

omit [DecidableEq H] in
private theorem p1A21_jit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (q : Fin 10) : p1A21 p1 ⟨10 + q.1, by omega⟩ = p1.A_jit q := by
  unfold p1A21; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

omit [DecidableEq H] in
private theorem p1A21_20 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps) :
    p1A21 p1 20 = p1.A_ch := by
  unfold p1A21
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide)]

private theorem p1Cl21_0 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (la : ℕ+) (b : ℕ) (d : Draw H R) : p1Cl21 p1 la b d 0 = fun _ => True :=
  funext fun _ => by unfold p1Cl21; simp

private theorem p1Cl21_ep [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (la : ℕ+) (b : ℕ) (d : Draw H R) (i : Fin 9) :
    p1Cl21 p1 la b d ⟨1 + i.1, by omega⟩
      = cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) :=
  funext fun _ => by
    unfold p1Cl21; dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    have hi : (⟨1 + i.1 - 1, by omega⟩ : Fin 9) = i := Fin.ext (by dsimp only; omega)
    simp only [hi]

private theorem p1Cl21_jit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (la : ℕ+) (b : ℕ) (d : Draw H R) (q : Fin 10) :
    p1Cl21 p1 la b d ⟨10 + q.1, by omega⟩
      = fun n => if q.1 ∈ ({0, 2, 4} : Finset ℕ) then True
          else ¬ redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
            (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n :=
  funext fun _ => by
    unfold p1Cl21; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]

private theorem p1Cl21_20 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (la : ℕ+) (b : ℕ) (d : Draw H R) :
    p1Cl21 p1 la b d 20 = fun n => p1CleanCh p1 la b n d :=
  funext fun _ => by
    unfold p1Cl21
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide)]

open Classical in
private theorem p1X21_0 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R) :
    p1X21 p1 w la b d 0 = fun (n : ℕ) =>
      (((QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
            (-(p1.K_start : ℤ) + (n : ℤ) + 1)
          \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
            (-(p1.K_start : ℤ) + (n : ℤ))).filter
            fun s => pl.slotOf s d < p1.q_skip).card : ℝ) :=
  funext fun _ => by unfold p1X21; dsimp only; simp only [Fin.val_zero, ↓reduceDIte]

open Classical in
private theorem p1X21_ep [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R) (i : Fin 9) :
    p1X21 p1 w la b d ⟨1 + i.1, by omega⟩ = fun n =>
      if cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n
      then 0 else p1.epStepArr i :=
  funext fun _ => by
    unfold p1X21; dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    have hi : (⟨1 + i.1 - 1, by omega⟩ : Fin 9) = i := Fin.ext (by dsimp only; omega)
    simp only [hi]

open Classical in
private theorem p1X21_jit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R) (q : Fin 10) :
    p1X21 p1 w la b d ⟨10 + q.1, by omega⟩ = fun n =>
      if redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
          (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n
      then p1.jitStepArr q else 0 :=
  funext fun _ => by
    unfold p1X21; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]

open Classical in
private theorem p1X21_20 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} (p1 : Piece1Spec sp cp esp ps)
    (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R) :
    p1X21 p1 w la b d 20 = fun n => p1XCh p1 w la b n d :=
  funext fun _ => by
    unfold p1X21; dsimp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide)]

open Classical in
private theorem p1_pre_qRem_step [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (ht : Piece1Tame p1 d)
    (hgood0 : GoodPiece0Jit ps w la b d)
    (hcalm1 : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig d)
    {n : ℕ} (hn : n < p1.K_eff) :
    let Aseq : ℕ → ℝ := fun t =>
      ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-(p1.K_start : ℤ) + (t : ℤ))).card
        : ℝ)
    Aseq (n + 1)
      ≤ max 0 (Aseq n - if (∀ r : Fin 21, p1Cl21 p1 la b d r n) then (p.arqBatchCap : ℝ) else 0)
        + ∑ r : Fin 21, p1X21 p1 w la b d r n := by
  intro Aseq
  have hstorm_all : GoodRevStorm cp (pl.gridTime b (-(p1.K_qloss : ℤ) - (ps.K_prev : ℤ)) d)
      (pl.tCap b d + L) d :=
    goodRevStorm_append hcalm1.2.1 hgood0.2.2.2.2.1
  have hpkt_all : GoodRevPkt cp la b (-(p1.K_qloss : ℤ) - (ps.K_prev : ℤ)) (pl.K_L : ℤ) d :=
    goodRevPkt_append hcalm1.2.2.1 hgood0.2.2.2.2.2.2.1
  set k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
  have hk_lo : -(p1.K_qloss : ℤ) ≤ k := by dsimp only [k]; unfold Piece1Spec.K_qloss; omega
  have hk_neg : k < 0 := by dsimp only [k]; have := p1.K_eff_add_two; omega
  have hpipe := qRem_one_step_pipe sp cp su hB hR ht.tame_rev3 ht.tame_ms0 ht.tame_cs
    p1.hcms p1.hcch p1.hblk_trig p1.hτ_trig p1.ht34_le_cd p1.hcd_pipe p1.hD_pipe_nn
    p1.hpipe_emit_1 p1.hpipe_emit_2 p1.hpipe_cool_1 hcalm1.1 hstorm_all hpkt_all
    hcalm1.2.2.2.1 hk_lo hk_neg
  have harr := p1_pre_arr_le p1 su hB hR ht hcalm1 hn
  have hXsum_eq : ∑ r : Fin 21, p1X21 p1 w la b d r n
      = (((QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)
            \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k).filter
              fun s => pl.slotOf s d < p1.q_skip).card : ℝ)
        + (∑ i : Fin 9, if cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n
            then 0 else p1.epStepArr i)
        + (∑ q : Fin 10, if redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
            (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n then p1.jitStepArr q else 0)
        + p1XCh p1 w la b n d := by
    rw [fin21_sum_split, congrFun (p1X21_0 p1 w la b d) n, congrFun (p1X21_20 p1 w la b d) n]
    simp_rw [fun i => congrFun (p1X21_ep p1 w la b d i) n,
      fun q => congrFun (p1X21_jit p1 w la b d q) n]; rfl
  have hkn1 : -(p1.K_start : ℤ) + ((n + 1 : ℕ) : ℤ) = k + 1 := by dsimp only [k]; push_cast; ring
  have hA_eq : Aseq (n + 1)
      = ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)).card : ℝ) := by
    dsimp only [Aseq]; rw [hkn1]
  rw [hA_eq, hXsum_eq]
  dsimp only at hpipe harr
  by_cases hall : ∀ r : Fin 21, p1Cl21 p1 la b d r n
  · rw [ite_eq_left hall]
    have hep_n : ∀ i : Fin 9, cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n :=
      fun i => by have h := hall ⟨1 + i.1, by omega⟩; rwa [p1Cl21_ep] at h
    have hjit_n : ∀ q : Fin 10, q.1 ∉ ({0, 2, 4} : Finset ℕ) →
        ¬ redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
            (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n := fun q hq => by
      have h := hall ⟨10 + q.1, by omega⟩
      rw [p1Cl21_jit] at h; rwa [ite_eq_right hq] at h
    have hch_n : p1CleanCh p1 la b n d := by have h := hall 20; rwa [p1Cl21_20] at h
    have himp := p1_pre_clean_imp p1 su hB hR ht hcalm1 hn hep_n hjit_n hch_n
    dsimp only at himp
    rw [ite_eq_left himp, add_zero] at hpipe
    dsimp only [Aseq] at hpipe harr ⊢
    linarith only [hpipe, harr]
  · rw [ite_eq_right hall, sub_zero]
    have hAn_nn : 0 ≤ Aseq n := Nat.cast_nonneg _
    have hdirty_nat : (QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)).card
        ≤ (QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k).card
          + (QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)
              \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k).card := by
      have hsub := QRem_sdiff_subset_QLoss pl hR (W_cut := sp.W_cut) (W_rx := sp.W_rx)
        (W_own_lp := sp.W_own_lp) (b := b) (K_start := p1.K_qloss) k
      have h1 := Finset.card_sdiff_add_card_inter
        (QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1))
        (QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k)
      have h2 := Finset.card_le_card (Finset.inter_subset_right
        (s₁ := QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1))
        (s₂ := QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k))
      have h3 := Finset.card_le_card hsub
      omega
    have hdirty_r : ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)).card : ℝ)
        ≤ Aseq n + ((QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (k + 1)
            \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d k).card : ℝ) := by
      dsimp only [Aseq]; exact_mod_cast hdirty_nat
    have hW_nn : (0 : ℝ) ≤ ((∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
          (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
            ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
          ((Finset.range p.arqBatchCap).filter fun l =>
            EvWPipe pl p1.D_fwd_pipe la b q l d).card : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [max_eq_right hAn_nn]
    dsimp only [Aseq] at hdirty_r harr ⊢
    linarith only [hdirty_r, harr, hW_nn]

open Classical in
private theorem p1_pre_jit_shift_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R)
    (q : Fin 10) :
    let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
      (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
    let cl : ℕ → Prop := fun n => ¬ hit n
    let N_q := if q.1 ∈ ({7, 8, 9} : Finset ℕ) then p1.K_start - 3 else p1.K_start
    realLindley (p1A21 p1 ⟨10 + q.1, by omega⟩) (p1C21 p1 ⟨10 + q.1, by omega⟩) (p.arqBatchCap : ℝ)
        (p1Cl21 p1 la b d ⟨10 + q.1, by omega⟩) (p1X21 p1 w la b d ⟨10 + q.1, by omega⟩) p1.K_eff
      ≤ realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
          (fun n => if cl n then 0 else p1.jitStepArr q) N_q
        + 2 * p1.c_jit q
        + if q.1 ∈ ({7, 8, 9} : Finset ℕ) then (p.arqBatchCap : ℝ) else 0 := by
  intro hit cl N_q
  rw [p1A21_jit, p1C21_jit, p1Cl21_jit, p1X21_jit]
  have hX_flip : (fun n => if hit n then p1.jitStepArr q else 0)
      = (fun n => if cl n then 0 else p1.jitStepArr q) := funext fun n => by
    dsimp only [cl]; by_cases h : hit n <;> simp [h]
  have hstep_nn : 0 ≤ p1.jitStepArr q := p1_jitStepArr_nonneg p1 q
  have hXn : ∀ n, 0 ≤ if cl n then 0 else p1.jitStepArr q := fun n => by split_ifs <;> linarith
  by_cases hU : q.1 ∈ ({0, 2, 4} : Finset ℕ)
  · obtain ⟨hpreB, hnot7⟩ := p1_jitPreB_of_mem_U p1 hU
    have hcl_eq : (fun n => if q.1 ∈ ({0, 2, 4} : Finset ℕ) then True else ¬ hit n)
        = fun _ => True := funext fun _ => ite_eq_left hU
    rw [hcl_eq, ite_eq_right hnot7, add_zero]
    have h0 := realLindley_true_le_selfB (A₀ := p1.A_jit q) (p1.hc_jit_nn q) (p1.c_jit_le_B q)
      hstep_nn hit p1.K_eff
    have h1 := realLindley_le_succ_add (A₀ := p1.A_jit q) (B := p1.c_jit q) (clean := cl)
      (p1.hc_jit_nn q) le_rfl hXn p1.K_eff
    have h2 := realLindley_le_succ_add (A₀ := p1.A_jit q) (B := p1.c_jit q) (clean := cl)
      (p1.hc_jit_nn q) le_rfl hXn (p1.K_eff + 1)
    have hK2 : p1.K_eff + 1 + 1 = p1.K_start := by have := p1.K_eff_add_two; omega
    rw [hK2] at h2
    have hNq : N_q = p1.K_start := ite_eq_right hnot7
    rw [hNq, hpreB]; dsimp only [cl] at h1 h2 ⊢; linarith only [h0, h1, h2]
  · have hcl_eq : (fun n => if q.1 ∈ ({0, 2, 4} : Finset ℕ) then True else ¬ hit n) = cl :=
      funext fun _ => ite_eq_right hU
    have hpreB := p1_jitPreB_of_not_U p1 hU
    rw [hcl_eq, hX_flip, hpreB]
    by_cases h7 : q.1 ∈ ({7, 8, 9} : Finset ℕ)
    · rw [ite_eq_left h7]
      have hNq : N_q = p1.K_start - 3 := ite_eq_left h7
      have hstep0 := p1_jitStepArr_of_789 p1 h7
      have hKeff_eq : p1.K_eff = (p1.K_start - 3) + 1 := by
        unfold Piece1Spec.K_eff; have := p1.hK_ge; omega
      rw [hNq, hKeff_eq]
      have h1 := realLindley_succ_le_add_B (A₀ := p1.A_jit q) (clean := cl)
        (p1.hc_jit_nn q) (p1.c_jit_le_B q) hXn (p1.K_start - 3)
      have hX0 : (if cl (p1.K_start - 3) then 0 else p1.jitStepArr q) = 0 := by
        rw [hstep0]; simp
      linarith only [h1, p1.hc_jit_nn q, hX0]
    · rw [ite_eq_right h7, add_zero]
      have hNq : N_q = p1.K_start := ite_eq_right h7
      rw [hNq]
      have h1 := realLindley_le_succ_add (A₀ := p1.A_jit q) (clean := cl)
        (p1.hc_jit_nn q) (p1.c_jit_le_B q) hXn p1.K_eff
      have h2 := realLindley_le_succ_add (A₀ := p1.A_jit q) (clean := cl)
        (p1.hc_jit_nn q) (p1.c_jit_le_B q) hXn (p1.K_eff + 1)
      have hK2 : p1.K_eff + 1 + 1 = p1.K_start := by have := p1.K_eff_add_two; omega
      rw [hK2] at h2; linarith only [h1, h2]

open Classical in
/-- **Pre-`0` `QRem(-2)` 21-channel real-Lindley decoupling (`p1_pre_qRem_le`):**
applies `realLindley_multi_split` over `K_eff = K_start - 2` steps (`k ∈ Ico (-K_start) (-2)`)
and shifts `ep` (`0..8`) and `jit` (`0..6`) forward 2 ticks (`K_eff → K_start`) and `jit` (`7..9`)
backward 1 tick (`K_eff → K_start - 3`). -/
theorem p1_pre_qRem_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (ht : Piece1Tame p1 d)
    (hgood0 : GoodPiece0Jit ps w la b d)
    (hcalm1 : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig d) :
    let epQ : Fin 9 → ℝ := fun i =>
      let cl := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d)
      realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) cl
        (fun n => if cl n then 0 else p1.epStepArr i) p1.K_start
    let jitQ : Fin 10 → ℝ := fun q =>
      let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
      let cl : ℕ → Prop := fun n => ¬ hit n
      let N_q := if q.1 ∈ ({7, 8, 9} : Finset ℕ) then p1.K_start - 3 else p1.K_start
      realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) N_q
    ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-2)).card : ℝ)
      ≤ (p1.q_skip : ℝ) * ((trigLagTicks pl + 2 : ℕ) : ℝ)
        + 2 * ((∑ i : Fin 9, p1.c_ep i) + (∑ q : Fin 10, p1.c_jit q))
        + 3 * (p.arqBatchCap : ℝ)
        + (∑ i : Fin 9, epQ i) + (∑ q : Fin 10, jitQ q)
        + realLindley p1.A_ch p1.c_ch (p.arqBatchCap : ℝ)
            (fun n => p1CleanCh p1 la b n d) (fun n => p1XCh p1 w la b n d) p1.K_eff := by
  intro epQ jitQ
  have hd := hR.regular; have hsh := hR.shaped
  let Aseq : ℕ → ℝ := fun n =>
    ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-(p1.K_start : ℤ) + (n : ℤ))).card
      : ℝ)
  have hc0 : ∀ r : Fin 21, 0 ≤ p1C21 p1 r := fun r => by
    unfold p1C21; split_ifs
    · exact Nat.cast_nonneg _
    · exact p1.hc_ep_nn _
    · exact p1.hc_jit_nn _
    · exact p1.hc_ch_nn
  have hc_sum : ∑ r : Fin 21, p1C21 p1 r ≤ (p.arqBatchCap : ℝ) := by
    rw [fin21_sum_split, p1C21_0, p1C21_20]; simp_rw [p1C21_ep, p1C21_jit]; exact p1.hc_sum
  have hXnn : ∀ r n, 0 ≤ p1X21 p1 w la b d r n := fun r n => by
    unfold p1X21; dsimp only; split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
    · exact p1_epStepArr_nonneg p1 _
    · exact p1_jitStepArr_nonneg p1 _
    · exact le_rfl
    · unfold p1XCh; exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hA0 : Aseq 0 ≤ ∑ r : Fin 21, max 0 (p1A21 p1 r) := by
    have hQle : (QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-(p1.K_start : ℤ))).card
        ≤ p.cacheCap + m.captureBuffer :=
      (Finset.card_le_card ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))).trans
        (QAlive_card_le_hardCap pl hB hR _)
    have hA_sum : ((p.cacheCap + m.captureBuffer : ℕ) : ℝ)
        ≤ ∑ r : Fin 21, max 0 (p1A21 p1 r) := by
      rw [fin21_sum_split, p1A21_0, p1A21_20, max_eq_left le_rfl, max_eq_right p1.hA_ch_nn]
      simp_rw [p1A21_ep, p1A21_jit, max_eq_right (p1.hA_ep_nn _), max_eq_right (p1.hA_jit_nn _)]
      linarith only [p1.hA_sum]
    have hcast : Aseq 0 ≤ ((p.cacheCap + m.captureBuffer : ℕ) : ℝ) := by
      dsimp only [Aseq]; rw [Nat.cast_zero, add_zero]; exact_mod_cast hQle
    exact hcast.trans hA_sum
  have hms := realLindley_multi_split hc0 hc_sum hXnn hA0
    (fun n hn => p1_pre_qRem_step p1 su hB hR ht hgood0 hcalm1 hn)
  have hk_m2 : -(p1.K_start : ℤ) + (p1.K_eff : ℤ) = -2 := by have := p1.K_eff_add_two; omega
  have hAseq_end : Aseq p1.K_eff
      = ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-2)).card : ℝ) := by
    dsimp only [Aseq]; rw [hk_m2]
  rw [hAseq_end, fin21_sum_split] at hms
  have hB0 : realLindley (p1A21 p1 0) (p1C21 p1 0) (p.arqBatchCap : ℝ) (p1Cl21 p1 la b d 0)
        (p1X21 p1 w la b d 0) p1.K_eff
      ≤ (p1.q_skip : ℝ) * ((trigLagTicks pl + 2 : ℕ) : ℝ) := by
    rw [p1A21_0, p1C21_0, p1Cl21_0, p1X21_0]
    exact realLindley_qLow_shift_le pl su (-(p1.K_start : ℤ)) hd hsh p1.hblk_trig p1.q_skip_le_B
  have hB1 : ∀ i : Fin 9,
      realLindley (p1A21 p1 ⟨1 + i.1, by omega⟩) (p1C21 p1 ⟨1 + i.1, by omega⟩) (p.arqBatchCap : ℝ)
          (p1Cl21 p1 la b d ⟨1 + i.1, by omega⟩) (p1X21 p1 w la b d ⟨1 + i.1, by omega⟩) p1.K_eff
        ≤ epQ i + 2 * p1.c_ep i := fun i => by
    rw [p1A21_ep, p1C21_ep, p1Cl21_ep, p1X21_ep]
    have hXn : ∀ n, 0 ≤ if cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n
        then 0 else p1.epStepArr i := fun n => by
      split_ifs
      · exact le_rfl
      · exact p1_epStepArr_nonneg p1 i
    have h1 := realLindley_le_succ_add (A₀ := p1.A_ep i)
      (clean := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d))
      (p1.hc_ep_nn i) (p1.c_ep_le_B i) hXn p1.K_eff
    have h2 := realLindley_le_succ_add (A₀ := p1.A_ep i)
      (clean := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d))
      (p1.hc_ep_nn i) (p1.c_ep_le_B i) hXn (p1.K_eff + 1)
    have hK2 : p1.K_eff + 1 + 1 = p1.K_start := by have := p1.K_eff_add_two; omega
    rw [hK2] at h2
    dsimp only [epQ] at ⊢; linarith only [h1, h2]
  have hsum1 : ∑ i : Fin 9, realLindley (p1A21 p1 ⟨1 + i.1, by omega⟩)
        (p1C21 p1 ⟨1 + i.1, by omega⟩) (p.arqBatchCap : ℝ) (p1Cl21 p1 la b d ⟨1 + i.1, by omega⟩)
        (p1X21 p1 w la b d ⟨1 + i.1, by omega⟩) p1.K_eff
      ≤ (∑ i : Fin 9, epQ i) + 2 * ∑ i : Fin 9, p1.c_ep i := by
    calc _ ≤ ∑ i : Fin 9, (epQ i + 2 * p1.c_ep i) := Finset.sum_le_sum fun i _ => hB1 i
      _ = (∑ i : Fin 9, epQ i) + 2 * ∑ i : Fin 9, p1.c_ep i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum2 : ∑ q : Fin 10, realLindley (p1A21 p1 ⟨10 + q.1, by omega⟩)
        (p1C21 p1 ⟨10 + q.1, by omega⟩) (p.arqBatchCap : ℝ) (p1Cl21 p1 la b d ⟨10 + q.1, by omega⟩)
        (p1X21 p1 w la b d ⟨10 + q.1, by omega⟩) p1.K_eff
      ≤ (∑ q : Fin 10, jitQ q) + 2 * (∑ q : Fin 10, p1.c_jit q) + 3 * (p.arqBatchCap : ℝ) := by
    have h3B : (∑ q : Fin 10, if q.1 ∈ ({7, 8, 9} : Finset ℕ) then (p.arqBatchCap : ℝ) else 0)
        = 3 * (p.arqBatchCap : ℝ) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlo : ∑ q : Fin 7,
          (if q.castSucc.castSucc.castSucc.1 ∈ ({7, 8, 9} : Finset ℕ)
            then (p.arqBatchCap : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun q _ => ite_eq_right (by
          simp only [Fin.val_castSucc, Finset.mem_insert, Finset.mem_singleton]; omega)
      rw [hlo]; norm_num; ring
    calc _ ≤ ∑ q : Fin 10, (jitQ q + 2 * p1.c_jit q
            + if q.1 ∈ ({7, 8, 9} : Finset ℕ) then (p.arqBatchCap : ℝ) else 0) :=
          Finset.sum_le_sum fun q _ => p1_pre_jit_shift_le p1 w la b d q
      _ = (∑ q : Fin 10, jitQ q) + 2 * (∑ q : Fin 10, p1.c_jit q)
            + ∑ q : Fin 10, if q.1 ∈ ({7, 8, 9} : Finset ℕ) then (p.arqBatchCap : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ q : Fin 10, jitQ q) + 2 * (∑ q : Fin 10, p1.c_jit q) + 3 * (p.arqBatchCap : ℝ) := by
          rw [h3B]
  have hB3 : realLindley (p1A21 p1 20) (p1C21 p1 20) (p.arqBatchCap : ℝ) (p1Cl21 p1 la b d 20)
        (p1X21 p1 w la b d 20) p1.K_eff
      = realLindley p1.A_ch p1.c_ch (p.arqBatchCap : ℝ)
          (fun n => p1CleanCh p1 la b n d) (fun n => p1XCh p1 w la b n d) p1.K_eff := by
    rw [p1A21_20, p1C21_20, p1Cl21_20, p1X21_20]
  linarith only [hms, hB0, hsum1, hsum2, hB3]

end PreStepSplit

/-! ## Section 2 — Post-`0` Conservation Split (`p1_post_split`) -/

section PostSplit

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Post-`0` `ChosenMessage` contribution (`W_jit_post` pkt/drop + `cdMult * B * Eb_jit_card`
+ `B * cleanTrigCount` + post `EvRevDrop` + `EvRevDiff` pkt + `EvRevPos` pkt). -/
def p1PostChTerm [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (la : ℕ+) (b : ℕ) (d : Draw H R) : ℝ := by
  classical
  let wPostPkt := ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
    ((Finset.range p.arqBatchCap).filter fun l =>
      olderSent pl la b q l d
        ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
            ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card
  let ebCard := ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
  let trCnt := cleanTrigCount pl la b (p1.p1EpClean_measurable b) (p1.p1EpClean_maskInvariant b)
    {z | z.2 = true ∨ p1.D_pkt_tr < z.1} d
  let revDropPost := ((Finset.range pl.K_L).filter fun r : ℕ => EvRevDrop pl la b (r : ℤ) d).card
  let revDiffPost := ((Finset.range pl.K_L).filter fun r : ℕ =>
    EvRevDiff pl la b ((r : ℤ) - 1) d
      ∧ pl.tickLo - t34 m p - p1.d_rx_diff
          ≤ revDiffAB pl b (r : ℤ) d + d.pktJitter j m.sender (fbNum pl la b ((r : ℤ) - 1) d)).card
  let revPosPost := ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
    EvRevPos cp la b k d
      ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR (d.jitter j m.sender (pl.gridTime b k d)))
          ≤ d.pktJitter j m.sender (fbNum pl la b k d)).card
  exact (wPostPkt : ℝ)
    + ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ) * (ebCard : ℝ)
    + (p.arqBatchCap : ℝ) * (trCnt : ℝ)
    + (p.arqBatchCap : ℝ) * (revDropPost : ℝ)
    + (p.arqBatchCap : ℝ) * (revDiffPost : ℝ)
    + (2 * p.arqBatchCap : ℝ) * (revPosPost : ℝ)

open Classical in
/-- **Post-`0` conservation split (`p1_post_split`):**
bounds `B * K_L` by `(QAlive z0).card` plus the post-`0` episode indicators, post-`0` redrawn-jitter
indicators, and `p1PostChTerm`. -/
theorem p1_post_split [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (ht : Piece1Tame p1 d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hkept_b : w.source.brings b ≠ [])
    (hgood0 : GoodPiece0Jit ps w la b d)
    (hcalm1 : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig d)
    (hgood_red : GoodRedBSlack cp b d) :
    let epPost : Fin 9 → ℝ := fun i =>
      let cl := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d)
      (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
        fun n => ¬ cl n).card : ℝ)
    let jitPost : Fin 10 → ℝ := fun q =>
      let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
      match q with
      | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => 0
      | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => p1.jitPostWt q
          * (((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter hit).card : ℝ)
      | ⟨6, _⟩ => p1.jitPostWt q
          * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter hit).card : ℝ)
      | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => p1.jitPostWt q
          * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter hit).card : ℝ)
    (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
      ≤ ((QAlive pl w la b d (pl.z0 b d)).card : ℝ)
        + (∑ i : Fin 9, epPost i) + (∑ q : Fin 10, jitPost q)
        + p1PostChTerm p1 la b d := by
  classical
  intro epPost jitPost
  have hd := hR.regular; have hsh := hR.shaped
  have hcons := wifi_post_clean_trig_conservation sp cp ps su hB hR ht.tame_rev3 ht.tame_ms0
    ht.tame_cs p1.hcms p1.hcch hnot_held hkept_b hgood0 hcalm1 hgood_red p1.hD_pkt_tr_lt
    (p1.p1EpClean_measurable b) (p1.p1EpClean_maskInvariant b)
    (fun r hr => p1.p1EpClean_imp_epCleanTrig su.htick hd hsh ht.tame_cs ht.tame_cs_s
      ht.flat_cs r hr)
  have hcons_r : (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
      ≤ ((QAlive pl w la b d (pl.z0 b d)).card : ℝ)
        + ((∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
            ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card) : ℝ)
        + ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ)
            * (((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card : ℝ)
        + (p.arqBatchCap : ℝ) * (cleanTrigCount pl la b (p1.p1EpClean_measurable b)
            (p1.p1EpClean_maskInvariant b) {z | z.2 = true ∨ p1.D_pkt_tr < z.1} d : ℝ)
        + (p.arqBatchCap : ℝ) * (((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ p1.p1EpClean b r d)).card : ℝ)
        + (p.arqBatchCap : ℝ) * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
            EvRevPos cp la b k d).card : ℝ) := by
    have : (p.arqBatchCap * pl.K_L : ℕ) ≤ _ := hcons
    unfold Piece1Spec.cdMult; exact_mod_cast this
  -- 1. Bound `W_jit_post` by `jitPost 1 + jitPost 3 + jitPost 5 + wPostPkt`.
  let hitJ : Fin 10 → ℕ → Prop := fun q n =>
    redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
      (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) n
  have hwPost_le : ((∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
        ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card) : ℝ)
      ≤ jitPost 1 + jitPost 3 + jitPost 5
        + ((∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
            ((Finset.range p.arqBatchCap).filter fun l =>
              olderSent pl la b q l d
                ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                    ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card)
          : ℝ) := by
    let Ptx : ℤ → Prop := fun q => ∃ t, tWLo pl b q d ≤ t ∧ t ≤ tWHi pl b q d
      ∧ p1.d_tx_hi < d.txJitter m.sender t
    let Pown : ℤ → Prop := fun q => ∃ t, tWLo pl b q d ≤ t ∧ t ≤ tWHi pl b q d + sp.D_f
      ∧ p1.d_own_hi < d.jitter m.sender j t
    let Prx : ℤ → Prop := fun q => ∃ t, tWLo pl b q d ≤ t ∧ t ≤ tWHi pl b q d + pl.D_fwd
      ∧ p1.d_rx_hi < d.rxJitter j t
    have hq_split : ∀ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
        ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card
          ≤ (if Ptx q then p.arqBatchCap else 0) + (if Pown q then p.arqBatchCap else 0)
            + (if Prx q then p.arqBatchCap else 0)
            + ((Finset.range p.arqBatchCap).filter fun l =>
                olderSent pl la b q l d
                  ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                      ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card := by
      intro q _
      by_cases h1 : Ptx q
      · rw [ite_eq_left h1]
        have := (Finset.card_filter_le (Finset.range p.arqBatchCap)
          (fun l => EvWJitPost sp la b q l d)).trans (by rw [Finset.card_range])
        omega
      by_cases h2 : Pown q
      · rw [ite_eq_left h2]
        have := (Finset.card_filter_le (Finset.range p.arqBatchCap)
          (fun l => EvWJitPost sp la b q l d)).trans (by rw [Finset.card_range])
        omega
      by_cases h3 : Prx q
      · rw [ite_eq_left h3]
        have := (Finset.card_filter_le (Finset.range p.arqBatchCap)
          (fun l => EvWJitPost sp la b q l d)).trans (by rw [Finset.card_range])
        omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, zero_add, zero_add, zero_add]
      refine Finset.card_le_card fun l hl => ?_
      obtain ⟨hlr, hsent, hbad⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨hlr, hsent, ?_⟩
      rcases hbad with hdrop | ⟨t_tx, t_own, t_rx, htx1, htx2, hown1, hown2, hrx1, hrx2, hsum⟩
      · exact Or.inl hdrop
      · have htx_le : d.txJitter m.sender t_tx ≤ p1.d_tx_hi := by
          by_contra hgt; push Not at hgt; exact h1 ⟨t_tx, htx1, htx2, hgt⟩
        have hown_le : d.jitter m.sender j t_own ≤ p1.d_own_hi := by
          by_contra hgt; push Not at hgt; exact h2 ⟨t_own, hown1, hown2, hgt⟩
        have hrx_le : d.rxJitter j t_rx ≤ p1.d_rx_hi := by
          by_contra hgt; push Not at hgt; exact h3 ⟨t_rx, hrx1, hrx2, hgt⟩
        have hjsc_nn : 0 ≤ jScaleSingle f j := by
          unfold jScaleSingle
          have := f.stormJitterFactor_nonneg m.sender j
          linarith [le_max_left (f.stormJitterFactor m.sender j)
            (f.channelJitterFactor m.sender j)]
        have hown_s := mul_le_mul_of_nonneg_left hown_le hjsc_nn
        exact Or.inr (by linarith [p1.hpost_bud])
    have hmap_tx : ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Ptx).card
        ≤ 2 * ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 1)).card := by
      have h1 := post_window_map_card_le p1 su.htick hd (P_q := Ptx)
        (P_r := fun r => hitJ 1 (p1.K_start + r)) fun q _ ⟨t, ht1, ht2, hgt⟩ r hr1 _ hr3 => by
          have hk_eq : -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) = (r.1 : ℤ) := by
            push_cast; ring
          exact redrawnWindowHit_of_tx hsh (i := p1.K_start + r.1) (t := t)
            (by unfold Piece1Spec.jitULo; dsimp only; rw [ite_eq_right (by omega), hk_eq]; linarith)
            (by unfold Piece1Spec.jitUHi; dsimp only; rw [hk_eq]
                linarith [le_max_right (pl.D_rev + t34 m p) (pl.tickHi + t34 m p)]) hgt
      have heq_card : ((Finset.range p1.M_post_jit).filter fun r => hitJ 1 (p1.K_start + r)).card
          = ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 1)).card := by
        refine Finset.card_bij (fun r _ => p1.K_start + r)
          (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,
            by have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega⟩,
            (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ _ _ h => by omega)
          (fun n hn => ⟨n - p1.K_start, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
            have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega),
            by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1
               have he : p1.K_start + (n - p1.K_start) = n := by omega
               rw [he]; exact (Finset.mem_filter.1 hn).2⟩,
            by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega⟩)
      rwa [heq_card] at h1
    have hmap_own : ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Pown).card
        ≤ 2 * ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 3)).card := by
      have h1 := post_window_map_card_le p1 su.htick hd (P_q := Pown)
        (P_r := fun r => hitJ 3 (p1.K_start + r)) fun q _ ⟨t, ht1, ht2, hgt⟩ r hr1 _ hr3 => by
          have hk_eq : -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) = (r.1 : ℤ) := by
            push_cast; ring
          exact redrawnWindowHit_of_own hsh (i := p1.K_start + r.1) (t := t)
            (by unfold Piece1Spec.jitULo; dsimp only; rw [ite_eq_right (by omega), hk_eq]; linarith)
            (by unfold Piece1Spec.jitUHi; dsimp only; rw [hk_eq]
                linarith [le_max_right (pl.D_rev + t34 m p) (pl.tickHi + t34 m p + sp.D_f)]) hgt
      have heq_card : ((Finset.range p1.M_post_jit).filter fun r => hitJ 3 (p1.K_start + r)).card
          = ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 3)).card := by
        refine Finset.card_bij (fun r _ => p1.K_start + r)
          (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,
            by have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega⟩,
            (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ _ _ h => by omega)
          (fun n hn => ⟨n - p1.K_start, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
            have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega),
            by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1
               have he : p1.K_start + (n - p1.K_start) = n := by omega
               rw [he]; exact (Finset.mem_filter.1 hn).2⟩,
            by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega⟩)
      rwa [heq_card] at h1
    have hmap_rx : ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Prx).card
        ≤ 2 * ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 5)).card := by
      have h1 := post_window_map_card_le p1 su.htick hd (P_q := Prx)
        (P_r := fun r => hitJ 5 (p1.K_start + r)) fun q _ ⟨t, ht1, ht2, hgt⟩ r hr1 _ hr3 => by
          have hk_eq : -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) = (r.1 : ℤ) := by
            push_cast; ring
          exact redrawnWindowHit_of_rx hsh (i := p1.K_start + r.1) (t := t)
            (by unfold Piece1Spec.jitULo; dsimp only; rw [ite_eq_right (by omega), hk_eq]; linarith)
            (by unfold Piece1Spec.jitUHi; dsimp only; rw [hk_eq]
                linarith [le_max_right
                  (pl.D_rev + t34 m p + f.roundTrip m.sender j + p1.D_fwd_pipe)
                  (pl.tickHi + t34 m p + pl.D_fwd)]) hgt
      have heq_card : ((Finset.range p1.M_post_jit).filter fun r => hitJ 5 (p1.K_start + r)).card
          = ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 5)).card := by
        refine Finset.card_bij (fun r _ => p1.K_start + r)
          (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,
            by have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega⟩,
            (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ _ _ h => by omega)
          (fun n hn => ⟨n - p1.K_start, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
            have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega),
            by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1
               have he : p1.K_start + (n - p1.K_start) = n := by omega
               rw [he]; exact (Finset.mem_filter.1 hn).2⟩,
            by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega⟩)
      rwa [heq_card] at h1
    have hsum_nat : ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
          ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card
        ≤ ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Ptx).card * p.arqBatchCap
          + ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Pown).card * p.arqBatchCap
          + ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Prx).card * p.arqBatchCap
          + ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
              ((Finset.range p.arqBatchCap).filter fun l =>
                olderSent pl la b q l d
                  ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                      ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card := by
      have hite_card : ∀ (P : ℤ → Prop) [DecidablePred P],
          ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ), (if P q then p.arqBatchCap else 0)
            = ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter P).card * p.arqBatchCap := by
        intro P _
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      calc _ ≤ ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
              ((if Ptx q then p.arqBatchCap else 0) + (if Pown q then p.arqBatchCap else 0)
                + (if Prx q then p.arqBatchCap else 0)
                + ((Finset.range p.arqBatchCap).filter fun l =>
                    olderSent pl la b q l d
                      ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                          ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card)
              := Finset.sum_le_sum hq_split
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              hite_card Ptx, hite_card Pown, hite_card Prx]
    have h1r : (((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Ptx).card * p.arqBatchCap : ℝ)
        ≤ jitPost 1 := by
      dsimp only [jitPost, Piece1Spec.jitPostWt]
      have : ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Ptx).card * p.arqBatchCap
          ≤ 2 * p.arqBatchCap
            * ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 1)).card := by
        have := Nat.mul_le_mul_right p.arqBatchCap hmap_tx; linarith
      exact_mod_cast this
    have h3r : (((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Pown).card * p.arqBatchCap : ℝ)
        ≤ jitPost 3 := by
      dsimp only [jitPost, Piece1Spec.jitPostWt]
      have : ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Pown).card * p.arqBatchCap
          ≤ 2 * p.arqBatchCap
            * ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 3)).card := by
        have := Nat.mul_le_mul_right p.arqBatchCap hmap_own; linarith
      exact_mod_cast this
    have h5r : (((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Prx).card * p.arqBatchCap : ℝ)
        ≤ jitPost 5 := by
      dsimp only [jitPost, Piece1Spec.jitPostWt]
      have : ((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Prx).card * p.arqBatchCap
          ≤ 2 * p.arqBatchCap
            * ((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter (hitJ 5)).card := by
        have := Nat.mul_le_mul_right p.arqBatchCap hmap_rx; linarith
      exact_mod_cast this
    have hsum_r : ((∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
          ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card) : ℝ)
        ≤ (((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Ptx).card : ℝ) * (p.arqBatchCap : ℝ)
          + (((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Pown).card : ℝ) * (p.arqBatchCap : ℝ)
          + (((Finset.Ico (0 : ℤ) (qPostCount pl : ℤ)).filter Prx).card : ℝ) * (p.arqBatchCap : ℝ)
          + ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
              (((Finset.range p.arqBatchCap).filter fun l =>
                olderSent pl la b q l d
                  ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                      ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card : ℝ)
        := by
      have h := Nat.cast_le (α := ℝ).2 hsum_nat
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at h
      exact h
    linarith
  -- 2. Bound post-`0` dirty-tick count `¬ (IsCleanTickPostSlack ∧ p1EpClean)` + `EvRevPos`.
  let epCl : Fin 9 → ℕ → Prop := fun i n =>
    cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n
  have hrevPos_split : ∀ k ∈ Finset.Ico (-3 : ℤ) (pl.K_L : ℤ), EvRevPos cp la b k d →
      let n : ℕ := (p1.K_start + k).toNat
      hitJ 7 n ∨ hitJ 8 n ∨ hitJ 9 n
        ∨ (EvRevPos cp la b k d
            ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                  (d.jitter j m.sender (pl.gridTime b k d)))
                ≤ d.pktJitter j m.sender (fbNum pl la b k d)) := by
    intro k hk hrev n
    have hrev_copy := hrev
    obtain ⟨-, t_rx, hrx1, hrx2, hsum⟩ := hrev_copy
    have hn_eq : -(p1.K_start : ℤ) + (n : ℤ) = k := by
      have := (Finset.mem_Ico.1 hk).1; have := p1.hK_ge; dsimp only [n]; omega
    have hth_nn : 0 ≤ pl.tickHi := by
      unfold WifiArqPlan.tickHi; exact mul_nonneg (Real.exp_pos _).le su.htick.le
    rcases revPos_staircase_split (d_rx := p1.d_rx_pos) (x₁ := p1.x1_txR) p1.hy12 p1.hy23
      (by linarith : cp.B_rev_pos <
        d.txJitter j (pl.gridTime b k d) + d.jitter j m.sender (pl.gridTime b k d)
          + d.rxJitter m.sender t_rx + d.pktJitter j m.sender (fbNum pl la b k d)) with
      hrx | htx | hy3 | hpkt
    · left; exact redrawnWindowHit_of_rx hsh (i := n) (t := t_rx)
        (by unfold Piece1Spec.jitULo; rw [hn_eq]; dsimp only; linarith)
        (by unfold Piece1Spec.jitUHi; rw [hn_eq]; dsimp only; linarith) hrx
    · right; left; exact redrawnWindowHit_of_tx hsh (i := n) (t := pl.gridTime b k d)
        (by unfold Piece1Spec.jitULo; rw [hn_eq]; dsimp only; linarith)
        (by unfold Piece1Spec.jitUHi; rw [hn_eq]) htx
    · right; right; left; exact redrawnWindowHit_of_own hsh (i := n) (t := pl.gridTime b k d)
        (by unfold Piece1Spec.jitULo; rw [hn_eq]; dsimp only; linarith)
        (by unfold Piece1Spec.jitUHi; rw [hn_eq]) hy3
    · right; right; right; exact ⟨hrev, hpkt⟩
  have hdirty_post_r : ∀ r : Fin pl.K_L,
      ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ p1.p1EpClean b r d) →
      (∃ i : Fin 9, ¬ epCl i (p1.K_start + r.1))
        ∨ hitJ 6 (p1.K_start + r.1)
        ∨ EvRevDrop pl la b (r.1 : ℤ) d
        ∨ (EvRevDiff pl la b ((r.1 : ℤ) - 1) d
            ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                ≤ revDiffAB pl b (r.1 : ℤ) d
                  + d.pktJitter j m.sender (fbNum pl la b ((r.1 : ℤ) - 1) d))
        ∨ EvRevPos cp la b (r.1 : ℤ) d := by
    intro r hbad
    by_contra hnone; push Not at hnone
    obtain ⟨hep_all, hnh6, hndrop, hndiff_p, hnpos⟩ := hnone
    have hn_ge : ¬ (p1.K_start + r.1 < p1.K_start) := by omega
    have hk_eq : -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) = (r.1 : ℤ) := by push_cast; ring
    have hsp0 : d.split m.sender m.sender = 1 / 2 := by linarith [hsh.split_swap m.sender m.sender]
    have hrc_cs : ∀ u, ContinuousWithinAt (p1.epPath 4 d) (Set.Ici u) u := fun u => by
      dsimp only [Piece1Spec.epPath]; split_ifs
      · exact continuousWithinAt_const.mul (hsh.channelStorm_right u)
      · exact continuousWithinAt_const
    have hp1cl : p1.p1EpClean b r d :=
      ⟨(Piece1Spec.cleanPastM_iff_cleanPast (hsh.hostPaused_right m.sender)).2 (hep_all 0),
       (Piece1Spec.cleanPastM_iff_cleanPast (hsh.outage_right m.sender j)).2 (hep_all 1),
       (Piece1Spec.cleanPastM_iff_cleanPast (hsh.linkPaused_right m.sender j)).2 (hep_all 2),
       (Piece1Spec.cleanPastM_iff_cleanPast (hsh.mediumStorm_right m.sender)).2 (hep_all 3),
       (Piece1Spec.cleanPastM_iff_cleanPast hrc_cs).2 (hep_all 4),
       (Piece1Spec.cleanPastM_iff_cleanPast (hsh.hostPaused_right j)).2 (hep_all 5)⟩
    have hndiff : ¬ EvRevDiff pl la b ((r.1 : ℤ) - 1) d := fun hdiff => by
      rcases evRevDiff_imp_rx_or_abPkt pl su.htick hd hsh p1.d_rx_diff hdiff with hrx | hpkt
      · obtain ⟨t_rx, h1, h2, hgt⟩ := hrx
        exact hnh6 (redrawnWindowHit_of_rx hsh (i := p1.K_start + r.1) (t := t_rx)
          (by unfold Piece1Spec.jitULo; dsimp only
              rw [show -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) - 1 = (r.1 : ℤ) - 1 by
                push_cast; ring]
              exact h1)
          (by unfold Piece1Spec.jitUHi; dsimp only
              rw [show -(p1.K_start : ℤ) + ((p1.K_start + r.1 : ℕ) : ℤ) - 1 = (r.1 : ℤ) - 1 by
                push_cast; ring]
              exact h2) hgt)
      · exact absurd hpkt (not_le.2 (hndiff_p hdiff))
    have hclean_post : IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d := by
      have hlp_0 : ∀ t, pl.gridTime b (r.1 : ℤ) d - W_cd m p ≤ t →
          t ≤ pl.gridTime b (r.1 : ℤ) d + pl.D_rev → backlogM (d.linkPaused m.sender j) t = 0 :=
        fun t ht1 ht2 => cleanPast_imp_backlogM_eq_zero (hsh.linkPaused_monotone m.sender j)
          (hsh.linkPaused_right m.sender j) (hep_all 2)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_fwd_post
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only
              linarith [le_max_left (W_cd m p) (pl.tickHi + pl.D_trig + blkHi1 m)])
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; exact ht2)
      have hms_0 : ∀ t, pl.gridTime b (r.1 : ℤ) d - W_cd m p ≤ t →
          t ≤ pl.gridTime b (r.1 : ℤ) d + pl.D_rev → backlogM (d.mediumStorm m.sender) t = 0 :=
        fun t ht1 ht2 => cleanPast_imp_backlogM_eq_zero (hsh.mediumStorm_monotone m.sender)
          (hsh.mediumStorm_right m.sender) (hep_all 3)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_fwd_post
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only
              linarith [le_max_left (W_cd m p) (pl.tickHi + pl.D_trig + blkHi1 m)])
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; exact ht2)
      have hcs_0 : ∀ t, pl.gridTime b (r.1 : ℤ) d - W_cd m p ≤ t →
          t ≤ pl.gridTime b (r.1 : ℤ) d + pl.D_rev →
          backlogM d.channelStorm
            (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 :=
        fun t ht1 ht2 => by
          rw [hsp0]
          exact p1.cs_backlogM_eq_zero_of_cleanPast hsh ht (hep_all 4)
            (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_cs_post
                rw [ite_eq_right hn_ge, hk_eq]; dsimp only
                have h1 := le_max_left (W_cd m p) (t34 m p + cp.B_st)
                have h2 := le_max_left (max (W_cd m p) (t34 m p + cp.B_st))
                  (pl.tickHi + pl.D_trig + blkHi1 m)
                linarith [(f.roundTrip_pos m.sender m.sender).le])
            (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only
                linarith [(f.roundTrip_pos m.sender m.sender).le,
                  (f.roundTrip_pos j m.sender).le])
      have hW_cd_nn : 0 ≤ W_cd m p := by
        unfold W_cd; have := su.hcd_pos; have := su.htick; positivity
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hndrop, hnpos, hndiff⟩
      · intro t ht1 ht2
        exact cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone m.sender)
          (hsh.hostPaused_right m.sender) (hep_all 0)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_hp0_post
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only
              linarith [le_max_left (t34 m p) (pl.tickHi + pl.D_trig + blkHi1 m)])
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; exact ht2)
      · intro t ht1 ht2
        exact cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone m.sender j)
          (hsh.outage_right m.sender j) (hep_all 1)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_fwd_post
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only
              linarith [le_max_left (W_cd m p) (pl.tickHi + pl.D_trig + blkHi1 m)])
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only; linarith)
      · intro t ht1 ht2 hor
        rcases hor with hm | hc
        · linarith [hms_0 t ht1 ht2]
        · linarith [hcs_0 t ht1 ht2]
      · intro t ht1 ht2
        refine ⟨fun ⟨h1, _⟩ => by linarith [hlp_0 t ht1 ht2],
          fun ⟨h1, _⟩ => by linarith [hlp_0 t ht1 ht2],
          fun ⟨h1, _⟩ => by linarith [hms_0 t ht1 ht2]⟩
      · intro t ht1 ht2; rw [hlp_0 t (by linarith) ht2]; exact sp.hD_f_nn
      · intro t ht1 ht2; rw [hms_0 t (by linarith) ht2]; exact sp.hD_f_nn
      · intro t ht1 ht2
        exact p1.X_rev3_backlogM_eq_zero_of_cleanPast su.hj hd hsh ht (hep_all 4) (hep_all 7)
          (hep_all 8)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_cs_post
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only
              have h1 := le_max_right (W_cd m p) (t34 m p + cp.B_st)
              have h2 := le_max_left (max (W_cd m p) (t34 m p + cp.B_st))
                (pl.tickHi + pl.D_trig + blkHi1 m)
              linarith)
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only; linarith)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only; exact ht1)
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only; linarith)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only; exact ht1)
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only; linarith)
      · exact cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone j m.sender)
          (hsh.outage_right j m.sender) (hep_all 6)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only; linarith)
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only; linarith)
      · intro t ht1 ht2
        exact cleanPast_imp_backlogM_eq_zero (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)
          (hep_all 5)
          (by unfold Piece1Spec.epULo Piece1Spec.epLoPost Piece1Spec.W_hpj_post
              rw [ite_eq_right hn_ge, hk_eq]; dsimp only
              have := le_max_left (max pl.Δ (t34 m p + cp.B_st)) (pl.tickHi + pl.D_trig + blkHi1 m)
              linarith)
          (by unfold Piece1Spec.epUHi Piece1Spec.epHiShift; rw [hk_eq]; dsimp only
              linarith [le_max_left (pl.D_rev + pl.D_fwd) pl.tickHi])
    exact hbad ⟨hclean_post, hp1cl⟩
  -- Count both dirty-tick terms cleanly by summing indicators!
  have hcard_dirty : ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
        ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ p1.p1EpClean b r d)).card
      ≤ (∑ i : Fin 9, ((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
          fun n => ¬ epCl i n).card)
        + ((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter (hitJ 6)).card
        + ((Finset.range pl.K_L).filter fun r : ℕ => EvRevDrop pl la b (r : ℤ) d).card
        + ((Finset.range pl.K_L).filter fun r : ℕ =>
            EvRevDiff pl la b ((r : ℤ) - 1) d
              ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                  ≤ revDiffAB pl b (r : ℤ) d
                    + d.pktJitter j m.sender (fbNum pl la b ((r : ℤ) - 1) d)).card
        + ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k => EvRevPos cp la b k d).card := by
    have hstep : ∀ r : Fin pl.K_L,
        (if ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ p1.p1EpClean b r d) then 1 else 0)
        ≤ (∑ i : Fin 9, if ¬ epCl i (p1.K_start + r.1) then 1 else 0)
          + (if hitJ 6 (p1.K_start + r.1) then 1 else 0)
          + (if EvRevDrop pl la b (r.1 : ℤ) d then 1 else 0)
          + (if EvRevDiff pl la b ((r.1 : ℤ) - 1) d
                ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                    ≤ revDiffAB pl b (r.1 : ℤ) d
                      + d.pktJitter j m.sender (fbNum pl la b ((r.1 : ℤ) - 1) d) then 1 else 0)
          + (if EvRevPos cp la b (r.1 : ℤ) d then 1 else 0) := by
      intro r
      by_cases hb : ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ p1.p1EpClean b r d)
      · rw [ite_eq_left hb]
        rcases hdirty_post_r r hb with ⟨i₀, hi0⟩ | h6 | hdr | hdf | hpos
        · have h1 : 1 ≤ ∑ i : Fin 9, if ¬ epCl i (p1.K_start + r.1) then 1 else 0 := by
            have := Finset.single_le_sum (f := fun i : Fin 9 =>
                if ¬ epCl i (p1.K_start + r.1) then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
            rw [ite_eq_left hi0] at this; exact this
          omega
        · rw [ite_eq_left h6]; omega
        · rw [ite_eq_left hdr]; omega
        · rw [ite_eq_left hdf]; omega
        · rw [ite_eq_left hpos]; omega
      · rw [ite_eq_right hb]; exact Nat.zero_le _
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin pl.K_L))) => hstep r
    simp only [Finset.sum_add_distrib] at hsum
    have hfin_Ico : ∀ (P : ℕ → Prop) [DecidablePred P],
        (∑ r : Fin pl.K_L, if P (p1.K_start + r.1) then 1 else 0)
          = ((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter P).card := by
      intro P _
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun r _ => p1.K_start + r.1)
        (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩,
          (Finset.mem_filter.1 hr).2⟩)
        (fun _ _ _ _ h => Fin.ext (by omega))
        (fun n hn => ⟨⟨n - p1.K_start, by
          have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1
            have he : p1.K_start + (n - p1.K_start) = n := by omega
            rw [he]; exact (Finset.mem_filter.1 hn).2⟩,
          by dsimp only; have := Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1; omega⟩)
    have hfin_rng : ∀ (P : ℕ → Prop) [DecidablePred P],
        (∑ r : Fin pl.K_L, if P r.1 then 1 else 0) = ((Finset.range pl.K_L).filter P).card := by
      intro P _
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun r _ => r.1)
        (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_range.2 r.2, (Finset.mem_filter.1 hr).2⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, Finset.mem_range.1 (Finset.mem_filter.1 hn).1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hn).2⟩, rfl⟩)
    have hpos_le : (∑ r : Fin pl.K_L, if EvRevPos cp la b (r.1 : ℤ) d then 1 else 0)
        ≤ ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k => EvRevPos cp la b k d).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact Finset.card_le_card_of_injOn (fun r : Fin pl.K_L => (r.1 : ℤ))
        (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by dsimp only; omega,
            by dsimp only; have := r.2; omega⟩,
          (Finset.mem_filter.1 hr).2⟩)
        (fun _ _ _ _ h => Fin.ext (by dsimp only at h; exact_mod_cast h))
    have hep_eq : (∑ i : Fin 9, ∑ r : Fin pl.K_L, if ¬ epCl i (p1.K_start + r.1) then 1 else 0)
        = ∑ i : Fin 9, ((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
            fun n => ¬ epCl i n).card :=
      Finset.sum_congr rfl fun i _ => hfin_Ico (fun n => ¬ epCl i n)
    rw [Finset.sum_boole, Nat.cast_id, Finset.sum_comm, hep_eq, hfin_Ico (hitJ 6)] at hsum
    rw [hfin_rng (fun n : ℕ => EvRevDrop pl la b (n : ℤ) d),
      hfin_rng (fun n : ℕ => EvRevDiff pl la b ((n : ℤ) - 1) d
        ∧ pl.tickLo - t34 m p - p1.d_rx_diff
            ≤ revDiffAB pl b (n : ℤ) d
              + d.pktJitter j m.sender (fbNum pl la b ((n : ℤ) - 1) d))] at hsum
    omega
  have hcard_revPos : ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
        EvRevPos cp la b k d).card
      ≤ ((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ 7)).card
        + ((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ 8)).card
        + ((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ 9)).card
        + ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
            EvRevPos cp la b k d
              ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                    (d.jitter j m.sender (pl.gridTime b k d)))
                  ≤ d.pktJitter j m.sender (fbNum pl la b k d)).card := by
    have hstep : ∀ k ∈ Finset.Ico (-3 : ℤ) (pl.K_L : ℤ),
        (if EvRevPos cp la b k d then 1 else 0)
        ≤ (if hitJ 7 ((p1.K_start : ℤ) + k).toNat then 1 else 0)
          + (if hitJ 8 ((p1.K_start : ℤ) + k).toNat then 1 else 0)
          + (if hitJ 9 ((p1.K_start : ℤ) + k).toNat then 1 else 0)
          + (if EvRevPos cp la b k d
                ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                      (d.jitter j m.sender (pl.gridTime b k d)))
                    ≤ d.pktJitter j m.sender (fbNum pl la b k d) then 1 else 0) := by
      intro k hk
      by_cases hr : EvRevPos cp la b k d
      · rw [ite_eq_left hr]
        rcases hrevPos_split k hk hr with h7 | h8 | h9 | hp
        · rw [ite_eq_left h7]; omega
        · rw [ite_eq_left h8]; omega
        · rw [ite_eq_left h9]; omega
        · rw [ite_eq_left hp]; omega
      · rw [ite_eq_right hr]; exact Nat.zero_le _
    have hsum := Finset.sum_le_sum hstep
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    have hbij : ∀ q : Fin 10,
        ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k : ℤ =>
            hitJ q ((p1.K_start : ℤ) + k).toNat).card
          = ((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ q)).card := by
      intro q
      refine Finset.card_bij (fun (k : ℤ) _ => ((p1.K_start : ℤ) + k).toNat)
        (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by
          have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).1; have := p1.hK_ge; omega,
          by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).2; have := p1.hK_ge; omega⟩,
          (Finset.mem_filter.1 hk).2⟩)
        (fun k₁ hk₁ k₂ hk₂ h => by
          have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk₁).1).1
          have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk₂).1).1
          have := p1.hK_ge; omega)
        (fun n hn => ⟨(n : ℤ) - (p1.K_start : ℤ), Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by
          have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).1; have := p1.hK_ge; omega,
          by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).2; omega⟩,
          by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).1
             have he : ((p1.K_start : ℤ) + ((n : ℤ) - (p1.K_start : ℤ))).toNat = n := by omega
             rw [he]; exact (Finset.mem_filter.1 hn).2⟩,
          by omega⟩)
    rw [hbij 7, hbij 8, hbij 9] at hsum
    exact hsum
  have hsum_jit_eq : ∑ q : Fin 10, jitPost q
      = jitPost 1 + jitPost 3 + jitPost 5 + jitPost 6 + jitPost 7 + jitPost 8 + jitPost 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change jitPost 0 + (jitPost 1 + (jitPost 2 + (jitPost 3 + (jitPost 4 + (jitPost 5
        + (jitPost 6 + (jitPost 7 + (jitPost 8 + (jitPost 9 + 0))))))))) = _
    have h0 : jitPost 0 = 0 := rfl
    rw [h0]; ring
  have hsum_ep_eq : ∑ i : Fin 9, epPost i
      = (p.arqBatchCap : ℝ) * ((∑ i : Fin 9, ((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
          fun n => ¬ epCl i n).card) : ℝ) := by
    dsimp only [epPost, epCl]; rw [← Finset.mul_sum, ← Nat.cast_sum]
  have hdirty_r : (p.arqBatchCap : ℝ) * (((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
        ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ p1.p1EpClean b r d)).card : ℝ)
      + (p.arqBatchCap : ℝ) * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
          EvRevPos cp la b k d).card : ℝ)
      ≤ (∑ i : Fin 9, epPost i) + jitPost 6 + jitPost 7 + jitPost 8 + jitPost 9
        + (p.arqBatchCap : ℝ) * (((Finset.range pl.K_L).filter fun r : ℕ =>
            EvRevDrop pl la b (r : ℤ) d).card : ℝ)
        + (p.arqBatchCap : ℝ) * (((Finset.range pl.K_L).filter fun r : ℕ =>
            EvRevDiff pl la b ((r : ℤ) - 1) d
              ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                  ≤ revDiffAB pl b (r : ℤ) d
                    + d.pktJitter j m.sender (fbNum pl la b ((r : ℤ) - 1) d)).card : ℝ)
        + (2 * p.arqBatchCap : ℝ) * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
            EvRevPos cp la b k d
              ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                    (d.jitter j m.sender (pl.gridTime b k d)))
                  ≤ d.pktJitter j m.sender (fbNum pl la b k d)).card : ℝ) := by
    rw [hsum_ep_eq]
    have h6 : jitPost 6 = (p.arqBatchCap : ℝ)
        * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter (hitJ 6)).card : ℝ) := rfl
    have h7 : jitPost 7 = (2 * p.arqBatchCap : ℝ)
        * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ 7)).card : ℝ) := rfl
    have h8 : jitPost 8 = (2 * p.arqBatchCap : ℝ)
        * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ 8)).card : ℝ) := rfl
    have h9 : jitPost 9 = (2 * p.arqBatchCap : ℝ)
        * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter (hitJ 9)).card : ℝ) := rfl
    rw [h6, h7, h8, h9]
    have hd_r := Nat.cast_le (α := ℝ).2 hcard_dirty
    simp only [Nat.cast_add, Nat.cast_sum] at hd_r
    have hp_r := Nat.cast_le (α := ℝ).2 hcard_revPos
    simp only [Nat.cast_add] at hp_r
    have hB_nn : (0 : ℝ) ≤ (p.arqBatchCap : ℝ) := Nat.cast_nonneg _
    nlinarith only [hd_r, hp_r, hB_nn]
  have hpct : p1PostChTerm p1 la b d
      = (∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
            (((Finset.range p.arqBatchCap).filter fun l =>
              olderSent pl la b q l d
                ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                    ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card : ℝ))
        + ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ)
            * (((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card : ℝ)
        + (p.arqBatchCap : ℝ) * (cleanTrigCount pl la b (p1.p1EpClean_measurable b)
            (p1.p1EpClean_maskInvariant b) {z | z.2 = true ∨ p1.D_pkt_tr < z.1} d : ℝ)
        + (p.arqBatchCap : ℝ)
            * (((Finset.range pl.K_L).filter fun r : ℕ => EvRevDrop pl la b (r : ℤ) d).card : ℝ)
        + (p.arqBatchCap : ℝ) * (((Finset.range pl.K_L).filter fun r : ℕ =>
            EvRevDiff pl la b ((r : ℤ) - 1) d
              ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                  ≤ revDiffAB pl b (r : ℤ) d
                    + d.pktJitter j m.sender (fbNum pl la b ((r : ℤ) - 1) d)).card : ℝ)
        + (2 * p.arqBatchCap : ℝ) * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
            EvRevPos cp la b k d
              ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                    (d.jitter j m.sender (pl.gridTime b k d)))
                  ≤ d.pktJitter j m.sender (fbNum pl la b k d)).card : ℝ) := by
    unfold p1PostChTerm; dsimp only; rw [Nat.cast_sum]
  rw [hpct, hsum_jit_eq]; linarith

end PostSplit

end Unisono.Solutions.Adaptive
