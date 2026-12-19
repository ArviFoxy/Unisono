/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmClockAndDevice
public import Unisono.Solutions.Adaptive.AlgorithmDeviceFilter
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge

/-!
# From device callbacks and messages to accurate target positions

How rarely the estimates of `Unisono.Solutions.Adaptive.Algorithm` around a stretch of true time are
not good, and how accurate the target positions are when they are, in every member of the streaming
model. `κ` is `m.clockTolerance`. `AlgorithmEstClosure` goes on from the targets to the cost.

* **Section 1: the devices.** A window of a device's callbacks is calm (`DeviceCalm`) when few
  callbacks are late and the host pauses little (`DeviceCallbacks.calm_of_counts`). In every random
  world a window is not calm with probability at most `CalmBudget.fail`, a sum of tails of the
  member's `deviceJitterLaw`, `hostPauseRate` and `hostPauseLength` (without a series in
  `CalmBudget.fail_le`), for every device (`streaming_deviceCalm_fail_le`), so the bound of
  `streaming_algo_device_run_fail_le` is explicit (`streaming_algo_device_run_fail_explicit_le`).
* **Section 2: control messages, and the blocks of a true time.** Of the control messages that a
  host sends at the ticks of its clock in a window, one arrives within the window except with
  probability at most `quietTailOn` (`streaming_control_delivery_fail_le`). The block that a device
  runs at a true time is within explicit bounds (`blockIndex_of_trueTime_bounds`). Its index is
  random, but fixed by the clocks, so the device bounds hold at it
  (`streaming_captureOrigin_index_fail_le`, `streaming_speakerOrigin_index_fail_le`). The estimates
  around a cell of true time are not good with probability at most `cellEstimatesFail`
  (`streaming_cellEstimates_fail_le`).
* **Section 3: the targets.** On good estimates the target position of every sample is within
  `targetErr` (`LinksQuiet.askedTarget_error_le`, `CellEstimates.askedTarget_error_le`).

Not shown: that the runs have the records `GraphRecord` and `RequestRecord` of Section 3; anything
about messages whose numbers depend on the network (the numbers `qI`, `qJ`, `qC` of the messages of
the ticks are fixed injective functions of the tick) or about the first `2 win + spill` blocks.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## Section 1: calm windows of a device -/

section CalmOfCounts

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- The least true time between two callbacks of device `x`: `D / (1 + κ)` for the block length `D`
and `κ = exp m.clockTolerance - 1`. -/
def blockGapLo (m : Told H R) (x : Option (Fin R)) : ℝ :=
  m.devBlockSize x / m.rate / (1 + (Real.exp m.clockTolerance - 1))

/-- The largest true time between two callbacks of device `x`: `D / (1 - κ)`. -/
def blockGapHi (m : Told H R) (x : Option (Fin R)) : ℝ :=
  m.devBlockSize x / m.rate / (1 - (Real.exp m.clockTolerance - 1))

private theorem kappa_nonneg (m : Told H R) : 0 ≤ Real.exp m.clockTolerance - 1 := by
  linarith [Real.add_one_le_exp m.clockTolerance, m.clockTolerance_nonneg]

/-- The least time between two callbacks is positive. -/
theorem blockGapLo_pos (m : Told H R) (x : Option (Fin R)) : 0 < blockGapLo m x :=
  div_pos (div_pos (by exact_mod_cast m.devBlockSize_pos x) m.rate_pos)
    (by linarith [kappa_nonneg m])

/-- Callbacks are due between `blockGapLo` and `blockGapHi` apart, block by block. -/
theorem DeviceCallbacks.fin_sub_bounds (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H} {fin pre : ℕ → Time}
    {tcb : ℕ → ℝ} (hC : DeviceCallbacks m f d w x h₀ fin pre tcb) {i j : ℕ} (hij : i ≤ j) :
    ((j : ℝ) - i) * blockGapLo m x ≤ fin j - fin i
      ∧ fin j - fin i ≤ ((j : ℝ) - i) * blockGapHi m x := by
  have hdv := Draw.deviceRateBounds hd x
  have hκ0 := kappa_nonneg m
  have hij' : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hD0 : (0 : ℝ) ≤ m.devBlockSize x / m.rate := div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
  have hdev : (Draw.deviceClock hd x).read (fin j) - (Draw.deviceClock hd x).read (fin i)
      = ((j : ℝ) - i) * (m.devBlockSize x / m.rate) := hC.dev i j
  have hle : fin i ≤ fin j := by
    by_contra hlt
    have := (Draw.deviceClock hd x).strictMono (not_le.1 hlt)
    nlinarith [mul_nonneg hij' hD0]
  have hr := hdv.read_sub_mem hle
  rw [hdev] at hr
  unfold blockGapLo blockGapHi
  constructor
  · rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith [hr.2]
  · rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith [hr.1]

/-- A late callback comes from a large jitter of one of the last `spill` blocks, when the jitter of
every block is at most `δf` plus the gap that `spill`, or the distance to the window, gives it. -/
private theorem exists_large_jitter_of_late (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H} {fin pre : ℕ → Time}
    {tcb : ℕ → ℝ} (hC : DeviceCallbacks m f d w x h₀ fin pre tcb) {a j spill : ℕ} {δf : ℝ}
    (haj : a + 1 ≤ j)
    (hcap : ∀ b' ≤ j, d.deviceJitter x b'
      ≤ δf + (max spill (a + 1 - b') : ℕ) * blockGapLo m x)
    (hlate : fin j + δf < pre j) :
    ∃ b' ≤ j, j < b' + spill ∧ δf < d.deviceJitter x b' := by
  have hs := blockGapLo_pos m x
  rw [hC.pre_eq j] at hlate
  obtain ⟨b', hb', hlt⟩ := (Finset.lt_sup'_iff _).1 hlate
  have hb'j : b' ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb')
  have hgap := (hC.fin_sub_bounds hd hκ hb'j).1
  have hjb : ((j : ℝ) - b') = ((j - b' : ℕ) : ℝ) := by rw [Nat.cast_sub hb'j]
  have hcapb := hcap b' hb'j
  have hltr : ((j - b' : ℕ) : ℝ) < ((max spill (a + 1 - b') : ℕ) : ℝ) := by
    rw [hjb] at hgap
    by_contra hle
    have := mul_le_mul_of_nonneg_right (not_lt.1 hle) hs.le
    linarith
  have hltn : j - b' < max spill (a + 1 - b') := by exact_mod_cast hltr
  have hsp : j - b' < spill := by
    rcases lt_max_iff.1 hltn with h | h
    · exact h
    · omega
  refine ⟨b', hb'j, by omega, ?_⟩
  have h0 : 0 ≤ ((j : ℝ) - b') * blockGapLo m x := by
    rw [hjb]
    positivity
  linarith

/-- **Few late callbacks and little pause work make a window calm**
(`DeviceCallbacks.calm_of_counts`). Let `a = b - 2 win`, and let the callbacks of block `a + i` be
due at `t_i`. Let `κ = exp m.clockTolerance - 1`. If the jitter of every block up to `b` is at most
`δf` plus `spill`, or its distance to block `a + 1`, times the least gap `blockGapLo`; fewer than
`nLate` of the newest `2 win + spill` blocks have a jitter above `δf`; the host's pauses grow in
fewer than `nPause` of the `2 win + 1` gaps between `t_0` and `t_(2 win + 1)`; the pause backlog at
`t_0` plus the pauses of all the gaps is at most `work`; and `spill (nLate - 1) + 2 (nPause - 1) +
work / blockGapLo + 2 (h - 1) < win`, the window is calm. -/
theorem DeviceCallbacks.calm_of_counts (hw : Devices m f d w) (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H} {fin pre : ℕ → Time}
    {tcb : ℕ → ℝ} (hC : DeviceCallbacks m f d w x h₀ fin pre tcb)
    {win h b spill nLate nPause : ℕ} {tol δf work : ℝ}
    (htol : (1 + (Real.exp m.clockTolerance - 1)) * δf
      + win * (2 * (Real.exp m.clockTolerance - 1) * (m.devBlockSize x / m.rate)
        / (1 - (Real.exp m.clockTolerance - 1))) ≤ tol)
    (hb : 2 * win + spill ≤ b) (hδD : δf ≤ blockGapLo m x)
    (hcap : ∀ b' ≤ b, d.deviceJitter x b'
      ≤ δf + (max spill (b - 2 * win + 1 - b') : ℕ) * blockGapLo m x)
    (hlate : ((Finset.range (2 * win + spill)).filter fun i =>
      δf < d.deviceJitter x (b - i)).card < nLate)
    (hinc : ((Finset.range (2 * win + 1)).filter fun i =>
      0 < d.hostPaused h₀ (fin (b - 2 * win + (i + 1)))
        - d.hostPaused h₀ (fin (b - 2 * win + i))).card < nPause)
    (hwork : GenerativeWorld.backlog (d.hostPaused h₀) (fin (b - 2 * win))
      + (d.hostPaused h₀ (fin (b - 2 * win + (2 * win + 1)))
        - d.hostPaused h₀ (fin (b - 2 * win))) ≤ work)
    (hbudget : (spill * (nLate - 1) + 2 * (nPause - 1) : ℝ) + work / blockGapLo m x
      + 2 * ((h - 1 : ℕ) : ℝ) < win) :
    DeviceCalm win h tol (m.devBlockSize x / m.rate)
      (pauseGateBacklogBound (Real.exp m.clockTolerance - 1) tol (m.devBlockSize x / m.rate)
        (blockGapLo m x) δf win) tcb
      (fun j => GenerativeWorld.backlog (d.hostPaused h₀) (pre j)) b := by
  classical
  have hs := blockGapLo_pos m x
  set s := blockGapLo m x with hsdef
  set a := b - 2 * win with ha
  set X := d.hostPaused h₀ with hX
  have hmono : Monotone X := hd.hostPaused_monotone h₀
  set t : ℕ → ℝ := fun i => fin (a + i) with ht
  have htstep : ∀ i, s ≤ t (i + 1) - t i := fun i => by
    have h1 := (hC.fin_sub_bounds hd hκ (show a + i ≤ a + (i + 1) by omega)).1
    have e : (((a + (i + 1) : ℕ) : ℝ) - ((a + i : ℕ) : ℝ)) = 1 := by push_cast; ring
    rw [e, one_mul] at h1
    exact h1
  set bl : ℕ → ℝ := fun i => GenerativeWorld.backlog X (t i) with hbl
  set J : ℕ → ℝ := fun i => X (t (i + 1)) - X (t i) with hJ
  have hstep : ∀ i, bl (i + 1) ≤ max (bl i - s) 0 + J i := fun i => by
    have h1 := Unisono.Solutions.Optimal.V2.backlog_add_le hmono (t i)
      (show 0 ≤ t (i + 1) - t i by linarith [htstep i])
    rw [add_sub_cancel] at h1
    exact h1.trans (add_le_add (max_le_max (by linarith [htstep i]) le_rfl) le_rfl)
  have hJ0 : ∀ i, 0 ≤ J i := fun i => sub_nonneg.2 (hmono (by linarith [htstep i]))
  -- the gaps that begin with more than a gap of backlog
  have hcarry : (((Finset.range (2 * win)).filter fun i => s < bl i).card : ℝ) * s ≤ work := by
    have h1 := card_gt_mul_le_of_lindley hs.le le_rfl (fun i => backlog_nonneg _ _) hstep (2 * win)
    have h2 : ∑ i ∈ Finset.range (2 * win), J i = X (t (2 * win)) - X (t 0) :=
      Finset.sum_range_sub (fun i => X (t i)) (2 * win)
    have h3 : X (t (2 * win)) ≤ X (t (2 * win + 1)) := hmono (by linarith [htstep (2 * win)])
    have h4 : bl 0 + (X (t (2 * win + 1)) - X (t 0)) ≤ work := hwork
    linarith
  -- an unclean callback is late, or meets pauses of its gap, of the one before, or left over
  have hunclean : ∀ i < 2 * win, ¬ CleanCallback d h₀ fin pre δf (a + 1 + i) →
      fin (a + 1 + i) + δf < pre (a + 1 + i) ∨ 0 < J (i + 1) ∨ 0 < J i ∨ s < bl i := by
    intro i _ hun
    by_contra hno
    simp only [not_or, not_lt] at hno
    obtain ⟨h1, h2, h3, h4⟩ := hno
    apply hun
    have hfin : t (i + 1) = fin (a + 1 + i) := by simp only [ht]; congr 1; omega
    have hpre : t (i + 1) ≤ pre (a + 1 + i) := by
      rw [hfin, hC.pre_eq]
      have := le_fifoMax (fun b' => fin b' + d.deviceJitter x b') (a + 1 + i)
      linarith [hd.deviceJitter_nonneg x (a + 1 + i)]
    refine ⟨?_, h1⟩
    have hb1 : bl (i + 1) ≤ 0 := (hstep i).trans (by
      rw [max_eq_right (by linarith)]
      linarith)
    have hgrow := Unisono.Solutions.Optimal.V2.backlog_add_le hmono (t (i + 1))
      (show 0 ≤ pre (a + 1 + i) - t (i + 1) by linarith)
    rw [add_sub_cancel] at hgrow
    have hle : X (pre (a + 1 + i)) ≤ X (t (i + 1 + 1)) := hmono (by
      rw [hfin] at hpre
      linarith [htstep (i + 1), hfin])
    have hbl' : GenerativeWorld.backlog X (t (i + 1)) ≤ 0 := hb1
    rw [max_eq_right (by linarith)] at hgrow
    exact le_antisymm (by simp only [hJ] at h2; linarith) (backlog_nonneg _ _)
  -- the number of unclean callbacks in the window
  set un := (Finset.range (2 * win)).filter fun i => ¬ CleanCallback d h₀ fin pre δf (a + 1 + i)
    with hun
  set large := (Finset.range (2 * win + spill)).filter fun i => δf < d.deviceJitter x (b - i)
    with hlarge
  set grow := (Finset.range (2 * win + 1)).filter fun i => 0 < J i with hgrow
  have hlatecard : ((Finset.range (2 * win)).filter fun i =>
      fin (a + 1 + i) + δf < pre (a + 1 + i)).card ≤ large.card * spill := by
    have hsub : ((Finset.range (2 * win)).filter fun i =>
        fin (a + 1 + i) + δf < pre (a + 1 + i))
        ⊆ large.biUnion fun i' => (Finset.range spill).image fun k => b - i' + k - (a + 1) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hi1 := Finset.mem_range.1 hi1
      obtain ⟨b', hb1, hb2, hb3⟩ := exists_large_jitter_of_late hd hκ hC (a := a) (spill := spill)
        (by omega) (fun b' hb' => hcap b' (by omega)) hi2
      refine Finset.mem_biUnion.2 ⟨b - b', Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩,
        Finset.mem_image.2 ⟨a + 1 + i - b', Finset.mem_range.2 (by omega), by omega⟩⟩
      rw [show b - (b - b') = b' by omega]
      exact hb3
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ spill fun i' _ => ?_).trans_eq (by rw [smul_eq_mul])
    exact Finset.card_image_le.trans_eq (Finset.card_range spill)
  have hcard : (un.card : ℝ) ≤ spill * (nLate - 1) + 2 * (nPause - 1) + work / s := by
    have hsub : un ⊆ ((Finset.range (2 * win)).filter fun i =>
          fin (a + 1 + i) + δf < pre (a + 1 + i))
        ∪ (((Finset.range (2 * win)).filter fun i => 0 < J (i + 1))
          ∪ (((Finset.range (2 * win)).filter fun i => 0 < J i)
            ∪ ((Finset.range (2 * win)).filter fun i => s < bl i))) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      simp only [Finset.mem_union, Finset.mem_filter, hi1, true_and]
      exact hunclean i (Finset.mem_range.1 hi1) hi2
    have h1 : ((Finset.range (2 * win)).filter fun i => 0 < J (i + 1)).card ≤ grow.card := by
      refine Finset.card_le_card_of_injOn (fun i => i + 1) (fun i hi => ?_)
        fun _ _ _ _ h => Nat.succ_injective h
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        have := Finset.mem_range.1 hi1
        show i + 1 < 2 * win + 1
        omega), hi2⟩
    have h2 : ((Finset.range (2 * win)).filter fun i => 0 < J i).card ≤ grow.card := by
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        have := Finset.mem_range.1 hi1
        omega), hi2⟩
    have h3 : (((Finset.range (2 * win)).filter fun i => s < bl i).card : ℝ) ≤ work / s :=
      (le_div_iff₀ hs).2 hcarry
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add le_rfl ((Finset.card_union_le _ _).trans
        (add_le_add le_rfl (Finset.card_union_le _ _)))))
    have hc' : (un.card : ℝ) ≤ (large.card * spill : ℕ) + (grow.card + (grow.card
        + (((Finset.range (2 * win)).filter fun i => s < bl i).card : ℕ)) : ℕ) := by
      exact_mod_cast hc.trans (add_le_add hlatecard (add_le_add h1 (add_le_add h2 le_rfl)))
    have hL : (large.card : ℝ) ≤ nLate - 1 := by
      have : large.card + 1 ≤ nLate := hlate
      have : (large.card : ℝ) + 1 ≤ nLate := by exact_mod_cast this
      linarith
    have hG : (grow.card : ℝ) ≤ nPause - 1 := by
      have : grow.card + 1 ≤ nPause := hinc
      have : (grow.card : ℝ) + 1 ≤ nPause := by exact_mod_cast this
      linarith
    push_cast at hc'
    have := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) spill)
    linarith
  have hlt : (un.card : ℝ) + 2 * ((h - 1 : ℕ) : ℝ) < win := by linarith
  have hltn : un.card + 2 * (h - 1) < win := by exact_mod_cast hlt
  -- counting clean callbacks
  have hcalm := hC.calm_of_clean hw hd hκ (win := win) (h := h) (b := b) (tol := tol) (δf := δf)
    htol (fun j hj => ?_) (by
      have hlast : (lastBlocks win b).countP (fun j => decide (¬ CleanCallback d h₀ fin pre δf j))
          ≤ un.card := by
        rw [List.countP_eq_length_filter]
        have hnd : ((lastBlocks win b).filter fun j =>
            decide (¬ CleanCallback d h₀ fin pre δf j)).Nodup :=
          (List.nodup_range' ..).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_le_card_of_injOn (fun j => j - (a + 1)) (fun j hj => ?_)
          fun j hj j' hj' he => ?_
        · have hj1 := List.mem_filter.1 (List.mem_toFinset.1 hj)
          have hj2 := mem_lastBlocks.1 hj1.1
          have e : a + 1 + (j - (a + 1)) = j := by omega
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (show j - (a + 1) < 2 * win by omega), ?_⟩
          show ¬ CleanCallback d h₀ fin pre δf (a + 1 + (j - (a + 1)))
          rw [e]
          exact of_decide_eq_true hj1.2
        · have hj2 := mem_lastBlocks.1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).1
          have hj3 := mem_lastBlocks.1 (List.mem_filter.1 (List.mem_toFinset.1 hj')).1
          simp only at he
          omega
      have hlen : (lastBlocks win b).length = win := by
        rw [lastBlocks, List.length_range']
        omega
      have hsplit := List.length_eq_countP_add_countP
        (fun j => decide (CleanCallback d h₀ fin pre δf j)) (l := lastBlocks win b)
      have hneg : (lastBlocks win b).countP
          (fun j => decide ¬ decide (CleanCallback d h₀ fin pre δf j) = true)
          = (lastBlocks win b).countP
            (fun j => decide (¬ CleanCallback d h₀ fin pre δf j)) := by
        congr 1
      rw [hneg] at hsplit
      omega)
  · exact hcalm
  · -- a clean callback among the `win` predecessors
    have hj' := mem_lastBlocks.1 hj
    by_contra hno
    have hno' : ∀ i, j - win ≤ i → i ≤ j → ¬ CleanCallback d h₀ fin pre δf i :=
      fun i h1 h2 h3 => hno ⟨i, h1, h2, h3⟩
    have hsub : (Finset.range (win + 1)).image (fun k => j - win + k - (a + 1)) ⊆ un := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      have hk' := Finset.mem_range.1 hk
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      rw [show a + 1 + (j - win + k - (a + 1)) = j - win + k by omega]
      exact hno' (j - win + k) (by omega) (by omega)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun k _ k' _ he => by
      have he' : j - win + k - (a + 1) = j - win + k' - (a + 1) := he
      omega), Finset.card_range] at hc
    omega

end CalmOfCounts

section CalmTails

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

private theorem measurable_valueAfter_pair :
    Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (Unisono.Solutions.Optimal.V2.ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

/-- The backlog of a nondecreasing right-continuous path is its measurable version. -/
private theorem backlog_eq_backlogM_path {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) :
    GenerativeWorld.backlog X t = backlogM X t := by
  by_cases hbdd : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · exact (backlogM_eq hmono hright (isLUB_csSup ⟨0, t, le_rfl, by simp⟩ hbdd)).symm
  · have hnbdd : ¬ BddAbove
        (Set.range fun q : {q : ℚ // 0 ≤ q} => X t - X (t - (q : ℚ)) - (q : ℚ)) := by
      rintro ⟨M, hM⟩; apply hbdd; refine ⟨M + 1, ?_⟩
      rintro x ⟨s, hst, rfl⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + 1 by linarith)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hst).trans hq1.le
      have hle : X t - X (t - (q : ℚ)) - (q : ℚ) ≤ M := hM ⟨⟨q, hq0⟩, rfl⟩
      have hXm : X (t - (q : ℚ)) ≤ X s := hmono (by linarith)
      linarith
    unfold GenerativeWorld.backlog
    rw [Real.sSup_of_not_bddAbove hbdd, backlogM_eq_iSup hright, Real.iSup_of_not_bddAbove hnbdd]

/-- **What the clocks fix is independent of every other part** (`indepFun_clocks_part`). Let `D'` be
a measurable version of the draws of a random world of member `f`, and `g` a measurable function of
the draw that reads only its clocks. Then `g (D' ω)` is independent of any part that is not a clock
part. -/
theorem indepFun_clocks_part (hD : Prior m f P D) {D' : Ω → Draw H R} (hD'm : Measurable D')
    (hDD' : D =ᵐ[P] D') {p : Part H R} (hp : ¬ isClockPart p) {β : Type*} [MeasurableSpace β]
    {g : Draw H R → β} (hg : Measurable g) (hgc : ∀ d, g (clockDraw (drawClocks d)) = g d) :
    IndepFun (fun ω => g (D' ω))
      (fun ω => (D' ω).part (GenerativeWorld.refOrientation H) p) P := by
  set o := GenerativeWorld.refOrientation H with ho
  have hpm : ∀ p, Measurable fun ω => (D' ω).part o p := fun p =>
    (measurable_part o p).comp hD'm
  have hind : iIndepFun (fun p ω => (D' ω).part o p) P :=
    (hD.independent o).congr fun p => hDD'.fun_comp fun d => d.part o p
  have hdisj : Disjoint {p : Part H R | isClockPart p} {q | q = p} :=
    Set.disjoint_left.2 fun q hq hqp => hp (by
      rw [← (show q = p from hqp)]
      exact hq)
  have hI := indep_iSup_of_disjoint (fun p => (hpm p).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · have hm : Measurable[clockSigma D'] fun ω => g (clockDraw (drawClocks (D' ω))) :=
      (hg.comp measurable_clockDraw).comp (measurable_drawClocks_clockSigma D')
    simp only [hgc] at hm
    exact hm.comap_le
  · exact le_iSup₂ (f := fun q (_ : q ∈ {q : Part H R | q = p}) =>
      MeasurableSpace.comap (fun ω => (D' ω).part o q) inferInstance) p rfl

/-- **Pauses of a host in a window that the clocks fix** (`pause_window_fail_le`). Let `t_0 ≤ … ≤
t_K` be times fixed by the clocks of the draw, at most `hi` apart, and let the lengths of the pauses
of host `h₀` have the moment bound `SubExpLaw θ M` with `rate (M - 1) ≤ θ`, for the rate of the
pauses. The probability that the pauses grow in at least `n` of the `K` gaps, or that the backlog at
`t_0` plus the pauses from `t_0` to `t_K` exceed `y`, is at most `C(K, n) (1 - e^(-rate hi))^n +
e^(rate K hi (M - 1) - θ y)`. -/
theorem pause_window_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D) (h₀ : H)
    {θ M : ℝ} (hsub : SubExpLaw (f.hostPauseLength h₀) θ M)
    (hstab : f.hostPauseRate h₀ * (M - 1) ≤ θ) {K : ℕ} {tM : Fin (K + 1) → Draw H R → ℝ}
    (htm : ∀ i, Measurable (tM i)) (htc : ∀ i d, tM i (clockDraw (drawClocks d)) = tM i d)
    {hi : ℝ} (hhi : 0 ≤ hi)
    (hsp : ∀ᵐ ω ∂P, ∀ i : Fin K, tM i.castSucc (D ω) ≤ tM i.succ (D ω)
      ∧ tM i.succ (D ω) - tM i.castSucc (D ω) ≤ hi) (n : ℕ) (y : ℝ) :
    P {ω | n ≤ (Finset.univ.filter fun i : Fin K =>
          0 < (D ω).hostPaused h₀ (tM i.succ (D ω))
            - (D ω).hostPaused h₀ (tM i.castSucc (D ω))).card
        ∨ y < GenerativeWorld.backlog ((D ω).hostPaused h₀) (tM 0 (D ω))
          + ((D ω).hostPaused h₀ (tM (Fin.last K) (D ω))
            - (D ω).hostPaused h₀ (tM 0 (D ω)))}
      ≤ ENNReal.ofReal (K.choose n * (1 - Real.exp (-(f.hostPauseRate h₀ * hi))) ^ n)
        + ENNReal.ofReal (Real.exp (f.hostPauseRate h₀ * (K * hi) * (M - 1) - θ * y)) := by
  classical
  have hprob := hD.prob
  have hX := streaming_hostPaused_episode hD h₀
  have hDm := hD.aemeasurable
  set D' := hDm.mk D with hD'
  have hD'm : Measurable D' := hDm.measurable_mk
  have hDD' : D =ᵐ[P] D' := hDm.ae_eq_mk
  set rate := f.hostPauseRate h₀ with hrate
  have hrate0 : 0 ≤ rate := hX.rate_nonneg
  -- the event on times and path
  let V : (Fin (K + 1) → ℝ) × (ℝ → ℝ) → Fin (K + 1) → ℝ := fun p i => valueAfter p.2 (p.1 i)
  have hV : ∀ i, Measurable fun p => V p i := fun i =>
    measurable_valueAfter_pair.comp (measurable_snd.prodMk
      ((measurable_pi_apply i).comp measurable_fst))
  let S : Set ((Fin (K + 1) → ℝ) × (ℝ → ℝ)) :=
    {p | ∀ i : Fin K, p.1 i.castSucc ≤ p.1 i.succ ∧ p.1 i.succ - p.1 i.castSucc ≤ hi}
      ∩ ({p | n ≤ (Finset.univ.filter fun i : Fin K => 0 < V p i.succ - V p i.castSucc).card}
        ∪ {p | y < backlogM p.2 (p.1 0) + (V p (Fin.last K) - V p 0)})
  have hp1 : ∀ i, Measurable fun p : (Fin (K + 1) → ℝ) × (ℝ → ℝ) => p.1 i := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter ?_ (MeasurableSet.union ?_ ?_)
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (measurableSet_le (hp1 _) (hp1 _)).inter
        (measurableSet_le ((hp1 _).sub (hp1 _)) measurable_const)
    · simp only [Finset.card_filter]
      exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
        Measurable.ite (measurableSet_lt measurable_const ((hV _).sub (hV _))) measurable_const
          measurable_const)
    · exact measurableSet_lt measurable_const
        ((measurable_backlogM.comp (measurable_snd.prodMk (hp1 0))).add ((hV _).sub (hV _)))
  set b := ENNReal.ofReal (K.choose n * (1 - Real.exp (-(rate * hi))) ^ n)
    + ENNReal.ofReal (Real.exp (rate * (K * hi) * (M - 1) - θ * y)) with hb
  -- fixed times
  have hfix : ∀ t : Fin (K + 1) → ℝ, P {ω | (t, (D' ω).hostPaused h₀) ∈ S} ≤ b := by
    intro t
    have hcongr : P {ω | (t, (D' ω).hostPaused h₀) ∈ S} = P {ω | (t, (D ω).hostPaused h₀) ∈ S} :=
      measure_congr (by
        filter_upwards [hDD'] with ω hω
        show (t, (D' ω).hostPaused h₀) ∈ S ↔ (t, (D ω).hostPaused h₀) ∈ S
        rw [hω])
    rw [hcongr]
    by_cases hspt : ∀ i : Fin K, t i.castSucc ≤ t i.succ ∧ t i.succ - t i.castSucc ≤ hi
    swap
    · rw [Set.eq_empty_of_forall_notMem (s := {ω | (t, (D ω).hostPaused h₀) ∈ S})
        fun ω hω => hspt hω.1, measure_empty]
      exact zero_le
    have hmono : Monotone t := Fin.monotone_iff_le_succ.2 fun i => (hspt i).1
    have hval : ∀ ω i, valueAfter ((D ω).hostPaused h₀) (t i) = (D ω).hostPaused h₀ (t i) :=
      fun ω i => valueAfter_eq (hX.rightContinuous ω (t i))
    have hspan : t (Fin.last K) - t 0 ≤ K * hi := by
      have hk : ∀ k : ℕ, ∀ hk : k < K + 1, t ⟨k, hk⟩ - t 0 ≤ k * hi := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := (hspt ⟨k, by omega⟩).2
          have e1 : (Fin.succ ⟨k, by omega⟩ : Fin (K + 1)) = ⟨k + 1, hk⟩ := rfl
          have e2 : (Fin.castSucc ⟨k, by omega⟩ : Fin (K + 1)) = ⟨k, by omega⟩ := rfl
          rw [e1, e2] at h2
          push_cast
          linarith
      exact hk K (Nat.lt_succ_self K)
    refine (measure_mono (t := {ω | n ≤ (Finset.univ.filter fun i : Fin K =>
          ω ∈ {ω | 0 < (D ω).hostPaused h₀ (t i.succ) - (D ω).hostPaused h₀ (t i.castSucc)}).card}
        ∪ {ω | y < backlogM ((D ω).hostPaused h₀) (t 0)
          + ((D ω).hostPaused h₀ (t 0 + (t (Fin.last K) - t 0)) - (D ω).hostPaused h₀ (t 0))})
      fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · obtain ⟨-, h | h⟩ := hω
      · left
        have h' : n ≤ (Finset.univ.filter fun i : Fin K =>
            0 < valueAfter ((D ω).hostPaused h₀) (t i.succ)
              - valueAfter ((D ω).hostPaused h₀) (t i.castSucc)).card := h
        simp only [hval] at h'
        exact h'
      · right
        have h' : y < backlogM ((D ω).hostPaused h₀) (t 0)
            + (valueAfter ((D ω).hostPaused h₀) (t (Fin.last K))
              - valueAfter ((D ω).hostPaused h₀) (t 0)) := h
        simp only [hval] at h'
        show y < _
        rwa [add_sub_cancel]
    · refine measure_card_ge_le P (p := 1 - Real.exp (-(rate * hi)))
        (fun i : Fin K => {ω | 0 < (D ω).hostPaused h₀ (t i.succ)
          - (D ω).hostPaused h₀ (t i.castSucc)}) fun T hT => ?_
      have hind := hX.increments K t hmono
      have hinter := hind.measure_inter_preimage_eq_mul T
        (sets := fun _ => Set.Ioi (0 : ℝ)) (fun _ _ => measurableSet_Ioi)
      have hle : ∀ i : Fin K, P {ω | 0 < (D ω).hostPaused h₀ (t i.succ)
          - (D ω).hostPaused h₀ (t i.castSucc)}
          ≤ ENNReal.ofReal (1 - Real.exp (-(rate * hi))) := fun i => by
        have h1 := measure_increment_pos_le hX (t i.castSucc) (sub_nonneg.2 (hspt i).1)
        rw [add_sub_cancel] at h1
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have : rate * (t i.succ - t i.castSucc) ≤ rate * hi :=
          mul_le_mul_of_nonneg_left (hspt i).2 hrate0
        have := Real.exp_le_exp.2 (neg_le_neg this)
        linarith
      calc P (⋂ i ∈ T, {ω | 0 < (D ω).hostPaused h₀ (t i.succ)
              - (D ω).hostPaused h₀ (t i.castSucc)})
          = ∏ i ∈ T, P {ω | 0 < (D ω).hostPaused h₀ (t i.succ)
              - (D ω).hostPaused h₀ (t i.castSucc)} := hinter
        _ ≤ ∏ _i ∈ T, ENNReal.ofReal (1 - Real.exp (-(rate * hi))) :=
            Finset.prod_le_prod fun i _ => hle i
        _ = ENNReal.ofReal ((1 - Real.exp (-(rate * hi))) ^ n) := by
            rw [Finset.prod_const, hT, ENNReal.ofReal_pow]
            have := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hrate0 hhi))
            linarith
    · have hW : 0 ≤ t (Fin.last K) - t 0 := sub_nonneg.2 (hmono (Fin.zero_le _))
      refine (measure_backlog_add_inc_gt_le_of_subExp hX hsub hstab (t 0) hW y).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have h1 : rate * (t (Fin.last K) - t 0) * (M - 1) ≤ rate * (K * hi) * (M - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hspan hrate0)
          (by linarith [hsub.one_le_M])
      linarith
  -- random times
  have hτm : Measurable fun d : Draw H R => fun i => tM i d := measurable_pi_iff.2 htm
  have hpm : Measurable fun ω => (D' ω).hostPaused h₀ :=
    (measurable_pi_apply h₀).comp (measurable_draw_hostPaused.comp hD'm)
  have hind : IndepFun (fun ω => fun i => tM i (D' ω)) (fun ω => (D' ω).hostPaused h₀) P :=
    indepFun_clocks_part hD hD'm hDD' (p := .hostPaused h₀) (fun h => h) hτm
      fun d => funext fun i => htc i d
  refine (measure_mono_ae ?_).trans (measure_mem_le_of_indepFun (hτm.comp hD'm).aemeasurable
    hpm.aemeasurable hind hS hfix)
  filter_upwards [hDD', hsp] with ω hω hspω hbad
  have hval : ∀ t, valueAfter ((D ω).hostPaused h₀) t = (D ω).hostPaused h₀ t :=
    fun t => valueAfter_eq (hX.rightContinuous ω t)
  show ((fun i => tM i (D' ω)), (D' ω).hostPaused h₀) ∈ S
  rw [← hω]
  refine ⟨hspω, ?_⟩
  rcases hbad with h | h
  · left
    show n ≤ (Finset.univ.filter fun i : Fin K =>
      0 < valueAfter ((D ω).hostPaused h₀) (tM i.succ (D ω))
        - valueAfter ((D ω).hostPaused h₀) (tM i.castSucc (D ω))).card
    simp only [hval]
    exact h
  · right
    show y < backlogM ((D ω).hostPaused h₀) (tM 0 (D ω))
      + (valueAfter ((D ω).hostPaused h₀) (tM (Fin.last K) (D ω))
        - valueAfter ((D ω).hostPaused h₀) (tM 0 (D ω)))
    rw [hval, hval, ← backlog_eq_backlogM_path (hX.monotone ω) (hX.rightContinuous ω)]
    exact h

/-- **An independent index may be treated as fixed** (`measure_index_mem_le`): if for every index
`b` the sequence `Y` is in `S b` with probability at most `q`, then so it is at an index `N` that is
independent of `Y`. -/
private theorem measure_index_mem_le [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {N : Ω → ℕ} {Y : Ω → β} (hN : Measurable N) (hY : AEMeasurable Y P) (hind : IndepFun N Y P)
    {S : ℕ → Set β} (hS : ∀ b, MeasurableSet (S b)) {q : ℝ≥0∞} (hq : ∀ b, P {ω | Y ω ∈ S b} ≤ q) :
    P {ω | Y ω ∈ S (N ω)} ≤ q := by
  have hmeas : MeasurableSet {p : ℕ × β | p.2 ∈ S p.1} := by
    have he : {p : ℕ × β | p.2 ∈ S p.1} = ⋃ b, {b} ×ˢ S b := by
      ext ⟨b, y⟩
      simp
    rw [he]
    exact MeasurableSet.iUnion fun b => (measurableSet_singleton b).prod (hS b)
  exact measure_mem_le_of_indepFun hN.aemeasurable hY hind hmeas hq

/-- **The jitter of one callback** (`measure_deviceJitter_gt`). -/
private theorem measure_deviceJitter_gt (hD : Prior m f P D) (x : Option (Fin R)) (b : ℕ) (c : ℝ) :
    P {ω | c < (D ω).deviceJitter x b} = f.deviceJitterLaw x (Set.Ioi c) := by
  have _ := f.deviceJitterLaw_prob x
  have hY := hD.deviceJitter_law x
  show P ((fun ω => (D ω).deviceJitter x) ⁻¹' ((fun g : ℕ → ℝ => g b) ⁻¹' Set.Ioi c)) = _
  rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable
    (measurable_pi_apply b measurableSet_Ioi), hY.map_eq,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw x) b).measure_preimage
      measurableSet_Ioi.nullMeasurableSet]

/-- **Many late callbacks are rare** (`measure_large_jitter_le`): `n` or more of the `N` newest
blocks up to `b` have a callback jitter above `δf` with probability at most `C(N, n) q^n`, for the
probability `q` of one. -/
private theorem measure_large_jitter_le (hD : Prior m f P D) (x : Option (Fin R)) {b N : ℕ}
    (hN : N ≤ b + 1) (n : ℕ) (δf : ℝ) :
    P {ω | n ≤ ((Finset.range N).filter fun i => δf < (D ω).deviceJitter x (b - i)).card}
      ≤ ENNReal.ofReal (N.choose n * (f.deviceJitterLaw x).real (Set.Ioi δf) ^ n) := by
  classical
  have _ := f.deviceJitterLaw_prob x
  have hY := hD.deviceJitter_law x
  have hset : {ω | n ≤ ((Finset.range N).filter fun i => δf < (D ω).deviceJitter x (b - i)).card}
      = {ω | n ≤ (Finset.univ.filter fun i : Fin N =>
        ω ∈ {ω | δf < (D ω).deviceJitter x (b - i)}).card} := by
    ext ω
    have hc : ((Finset.range N).filter fun i => δf < (D ω).deviceJitter x (b - i)).card
        = (Finset.univ.filter fun i : Fin N => δf < (D ω).deviceJitter x (b - i)).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range]
    show n ≤ _ ↔ n ≤ _
    rw [hc]
    rfl
  rw [hset]
  refine measure_card_ge_le P _ fun T hT => ?_
  set T' : Finset ℕ := T.image fun j : Fin N => b - (j : ℕ) with hT'
  have hcardT' : T'.card = T.card := by
    refine Finset.card_image_of_injOn fun i _ j _ hij => Fin.ext ?_
    have hij' : b - (i : ℕ) = b - (j : ℕ) := hij
    have := i.isLt
    have := j.isLt
    omega
  have hpre : (⋂ j ∈ T, {ω | δf < (D ω).deviceJitter x (b - j)})
      = (fun ω => (D ω).deviceJitter x) ⁻¹' Set.pi (↑T') (fun _ => Set.Ioi δf) := by
    ext ω
    simp [hT', Set.mem_pi]
  have hmeas : MeasurableSet (Set.pi (↑T' : Set ℕ) (fun _ => Set.Ioi δf)) :=
    MeasurableSet.pi T'.countable_toSet fun _ _ => measurableSet_Ioi
  rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas, hY.map_eq,
    Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioi, Finset.prod_const, hcardT', hT,
    ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Very late callbacks are rare** (`measure_deviceJitter_cap_le`): some block up to `b` has a
callback jitter above `δf` plus `spill`, or its distance to block `a + 1`, times `g`, with
probability at most that of the `b - a + spill` newest blocks above `δf + spill g`, plus those of
the older blocks. -/
private theorem measure_deviceJitter_cap_le (hD : Prior m f P D) (x : Option (Fin R))
    {a b spill : ℕ} (hab : a ≤ b) (hsa : spill ≤ a) (δf g : ℝ) :
    P {ω | ¬ ∀ b' ≤ b, (D ω).deviceJitter x b' ≤ δf + (max spill (a + 1 - b') : ℕ) * g}
      ≤ ((b - a + spill : ℕ) : ℝ≥0∞) * f.deviceJitterLaw x (Set.Ioi (δf + spill * g))
        + ∑' k : ℕ, f.deviceJitterLaw x (Set.Ioi (δf + (spill + 1 + k : ℕ) * g)) := by
  set G : ℕ → ℝ≥0∞ := fun k => f.deviceJitterLaw x (Set.Ioi (δf + (k : ℕ) * g)) with hG
  have hsub : {ω | ¬ ∀ b' ≤ b, (D ω).deviceJitter x b' ≤ δf + (max spill (a + 1 - b') : ℕ) * g}
      ⊆ ⋃ b' ∈ Finset.range (b + 1),
        {ω | δf + (max spill (a + 1 - b') : ℕ) * g < (D ω).deviceJitter x b'} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨b', hb', h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨b', Finset.mem_range.2 (Nat.lt_succ_of_le hb'), h⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [measure_deviceJitter_gt hD]
  have hsplit : Finset.range (b + 1)
      = Finset.range (a + 1 - spill) ∪ Finset.Ico (a + 1 - spill) (b + 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (a + 1 - spill)) (Finset.Ico (a + 1 - spill) (b + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have h1 := Finset.mem_range.1 hi
    have h2 := (Finset.mem_Ico.1 hi').1
    omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  refine add_le_add ?_ ?_
  · have hterm : ∀ b' ∈ Finset.Ico (a + 1 - spill) (b + 1),
        f.deviceJitterLaw x (Set.Ioi (δf + (max spill (a + 1 - b') : ℕ) * g)) = G spill := by
      intro b' hb'
      have h1 := (Finset.mem_Ico.1 hb').1
      rw [max_eq_left (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    refine mul_le_mul_left ?_ _
    exact_mod_cast (show b + 1 - (a + 1 - spill) ≤ b - a + spill by omega)
  · have hterm : ∀ b' ∈ Finset.range (a + 1 - spill),
        f.deviceJitterLaw x (Set.Ioi (δf + (max spill (a + 1 - b') : ℕ) * g))
          = G (spill + 1 + (a + 1 - spill - 1 - b')) := by
      intro b' hb'
      have h1 := Finset.mem_range.1 hb'
      rw [max_eq_right (by omega), show a + 1 - b' = spill + 1 + (a + 1 - spill - 1 - b') by omega]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_reflect (fun k => G (spill + 1 + k)) (a + 1 - spill)]
    exact sum_le_tsum _

end CalmTails

section CalmFail

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m}

/-- **What a calm window may contain** (`CalmBudget`): device `x` of a host has at most `nLate - 1`
callback jitters above `δf` among the blocks of the window, each delaying at most `spill` callbacks;
the host's pauses grow in at most `nPause - 1` of the gaps between callbacks, by at most `work` in
all, with the backlog at the start. `δf` is within half a block, and the callbacks this makes
unclean leave more than `2 (h - 1)` clean ones in every `win` blocks. -/
structure CalmBudget (m : Told H R) (x : Option (Fin R)) (win h : ℕ) where
  /-- The callbacks that a large jitter delays, at most. -/
  spill : ℕ
  /-- One more than the number of large jitters allowed. -/
  nLate : ℕ
  /-- One more than the number of gaps with pauses allowed. -/
  nPause : ℕ
  /-- The largest jitter of a clean callback. -/
  δf : ℝ
  /-- The pause work allowed. -/
  work : ℝ
  /-- The gate accepts a callback with a jitter of `δf`. -/
  δf_le : (1 + (Real.exp m.clockTolerance - 1)) * δf ≤ (m.devBlockSize x / m.rate : ℝ) / 2
  /-- The unclean callbacks leave enough clean ones. -/
  budget : (spill * (nLate - 1) + 2 * (nPause - 1) : ℝ) + work / blockGapLo m x
    + 2 * ((h - 1 : ℕ) : ℝ) < win

/-- The clean jitter is at most the least gap between callbacks. -/
theorem CalmBudget.δf_le_gap {x : Option (Fin R)} {win h : ℕ} (bud : CalmBudget m x win h) :
    bud.δf ≤ blockGapLo m x := by
  have hκ := kappa_nonneg m
  have hD : (0 : ℝ) ≤ m.devBlockSize x / m.rate := div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
  unfold blockGapLo
  rw [le_div_iff₀ (by linarith)]
  linarith [bud.δf_le]

/-- The largest pause backlog of an accepted callback of a calm window. -/
def CalmBudget.backlogBound {x : Option (Fin R)} {win h : ℕ} (bud : CalmBudget m x win h) : ℝ :=
  pauseGateBacklogBound (Real.exp m.clockTolerance - 1)
    (gateTol (ToldConfig.ofTold m).rateBound win (m.devBlockSize x / m.rate))
    (m.devBlockSize x / m.rate) (blockGapLo m x) bud.δf win

/-- **The probability that a window is not calm, bounded** (`CalmBudget.fail`), for device `x` of
host `h₀` and pause lengths with `SubExpLaw θ M`: the probability that a callback jitter is so large
that it delays a callback more than `spill` blocks away into the window; that of `nLate` of `2 win +
spill` jitters above `δf`; that of pauses in `nPause` of `2 win + 1` gaps; and that of more pause
work than `work`. Every term is a tail of the member's `deviceJitterLaw`, or of its Poisson number
of pauses (`hostPauseRate`) with the exponential moments of `hostPauseLength`. -/
def CalmBudget.fail {x : Option (Fin R)} {win h : ℕ} (bud : CalmBudget m x win h) (f : Member m)
    (h₀ : H) (θ M : ℝ) : ℝ≥0∞ :=
  (((2 * win + bud.spill : ℕ) : ℝ≥0∞)
        * f.deviceJitterLaw x (Set.Ioi (bud.δf + bud.spill * blockGapLo m x))
      + ∑' k : ℕ, f.deviceJitterLaw x
          (Set.Ioi (bud.δf + (bud.spill + 1 + k : ℕ) * blockGapLo m x)))
    + ENNReal.ofReal ((2 * win + bud.spill).choose bud.nLate
        * (f.deviceJitterLaw x).real (Set.Ioi bud.δf) ^ bud.nLate)
    + (ENNReal.ofReal ((2 * win + 1).choose bud.nPause
          * (1 - Real.exp (-(f.hostPauseRate h₀ * blockGapHi m x))) ^ bud.nPause)
      + ENNReal.ofReal (Real.exp (f.hostPauseRate h₀ * ((2 * win + 1 : ℕ) * blockGapHi m x)
          * (M - 1) - θ * bud.work)))

/-- The sum of the tails of a law at equal steps is at most its mean excess in steps. -/
theorem tsum_measure_Ioi_le (μ : Measure ℝ) (a : ℝ) {g : ℝ} (hg : 0 < g) :
    ∑' k : ℕ, μ (Set.Ioi (a + (k + 1 : ℕ) * g)) ≤ ∫⁻ x, ENNReal.ofReal ((x - a) / g) ∂μ := by
  have h1 : ∀ k : ℕ, μ (Set.Ioi (a + (k + 1 : ℕ) * g))
      = ∫⁻ x, (Set.Ioi (a + (k + 1 : ℕ) * g)).indicator (fun _ => 1) x ∂μ := fun k =>
    (lintegral_indicator_one measurableSet_Ioi).symm
  simp_rw [h1]
  rw [← lintegral_tsum fun k => (measurable_const.indicator measurableSet_Ioi).aemeasurable]
  refine lintegral_mono fun x => ?_
  have hzero : ∀ k ∉ Finset.range ⌊(x - a) / g⌋₊,
      (Set.Ioi (a + (k + 1 : ℕ) * g)).indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := fun k hk => by
    refine Set.indicator_of_notMem (fun hx => hk (Finset.mem_range.2 ?_)) _
    have h2 : ((k + 1 : ℕ) : ℝ) * g ≤ x - a := by
      have : a + ((k + 1 : ℕ) : ℝ) * g < x := hx
      linarith
    exact Nat.le_floor ((le_div_iff₀ hg).2 h2)
  show ∑' k : ℕ, (Set.Ioi (a + (k + 1 : ℕ) * g)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ _
  rw [tsum_eq_sum hzero]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun k _ =>
    Set.indicator_le_self' (fun _ _ => zero_le) x).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  by_cases hq : 0 ≤ (x - a) / g
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le hq)
  · rw [Nat.floor_of_nonpos (not_le.1 hq).le, Nat.cast_zero]
    exact zero_le

/-- **The probability that a window is not calm, without a series** (`CalmBudget.fail_le`): the
tails of the older callbacks are at most the mean excess of a callback jitter over `δf + spill g`,
in units of the least gap `g = blockGapLo m x`. -/
theorem CalmBudget.fail_le {x : Option (Fin R)} {win h : ℕ} (bud : CalmBudget m x win h)
    (f : Member m) (h₀ : H) (θ M : ℝ) :
    bud.fail f h₀ θ M
      ≤ (((2 * win + bud.spill : ℕ) : ℝ≥0∞)
            * f.deviceJitterLaw x (Set.Ioi (bud.δf + bud.spill * blockGapLo m x))
          + ∫⁻ y, ENNReal.ofReal ((y - (bud.δf + bud.spill * blockGapLo m x)) / blockGapLo m x)
            ∂(f.deviceJitterLaw x))
        + ENNReal.ofReal ((2 * win + bud.spill).choose bud.nLate
            * (f.deviceJitterLaw x).real (Set.Ioi bud.δf) ^ bud.nLate)
        + (ENNReal.ofReal ((2 * win + 1).choose bud.nPause
              * (1 - Real.exp (-(f.hostPauseRate h₀ * blockGapHi m x))) ^ bud.nPause)
          + ENNReal.ofReal (Real.exp (f.hostPauseRate h₀ * ((2 * win + 1 : ℕ) * blockGapHi m x)
              * (M - 1) - θ * bud.work))) := by
  unfold CalmBudget.fail
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl
  refine le_of_eq_of_le ?_ (tsum_measure_Ioi_le (f.deviceJitterLaw x)
    (bud.δf + bud.spill * blockGapLo m x) (blockGapLo_pos m x))
  refine tsum_congr fun k => ?_
  congr 2
  push_cast
  ring

/-- A calm window stays calm with a larger backlog bound. -/
theorem DeviceCalm.mono {win h : ℕ} {tol D B B' : ℝ} {tcb backlog : ℕ → ℝ} {b : ℕ}
    (hcalm : DeviceCalm win h tol D B tcb backlog b) (hB : B ≤ B') :
    DeviceCalm win h tol D B' tcb backlog b :=
  ⟨hcalm.1, fun j hj => (hcalm.2 j hj).trans hB⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- What the callback jitters may not do in the window of block `b` (`jitterBad`). -/
private def jitterBad {x : Option (Fin R)} {win h : ℕ} (bud : CalmBudget m x win h) (b : ℕ) :
    Set (ℕ → ℝ) :=
  {_g | 2 * win + bud.spill ≤ b} ∩ ({g | ¬ ∀ b' ≤ b, g b'
      ≤ bud.δf + (max bud.spill (b - 2 * win + 1 - b') : ℕ) * blockGapLo m x}
    ∪ {g | bud.nLate
      ≤ ((Finset.range (2 * win + bud.spill)).filter fun i => bud.δf < g (b - i)).card})

private theorem measurableSet_jitterBad {x : Option (Fin R)} {win h : ℕ}
    (bud : CalmBudget m x win h) (b : ℕ) : MeasurableSet (jitterBad bud b) := by
  classical
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.union ?_ ?_)
  · refine MeasurableSet.compl (s := {g : ℕ → ℝ | ∀ b' ≤ b, g b'
      ≤ bud.δf + (max bud.spill (b - 2 * win + 1 - b') : ℕ) * blockGapLo m x}) ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun b' => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply b') measurable_const
  · simp only [Finset.card_filter]
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const
        measurable_const)

private theorem measure_jitterBad_le (hD : Prior m f P D) {x : Option (Fin R)} {win h : ℕ}
    (bud : CalmBudget m x win h) (b : ℕ) :
    P {ω | (D ω).deviceJitter x ∈ jitterBad bud b}
      ≤ (((2 * win + bud.spill : ℕ) : ℝ≥0∞)
            * f.deviceJitterLaw x (Set.Ioi (bud.δf + bud.spill * blockGapLo m x))
          + ∑' k : ℕ, f.deviceJitterLaw x
              (Set.Ioi (bud.δf + (bud.spill + 1 + k : ℕ) * blockGapLo m x)))
        + ENNReal.ofReal ((2 * win + bud.spill).choose bud.nLate
            * (f.deviceJitterLaw x).real (Set.Ioi bud.δf) ^ bud.nLate) := by
  by_cases hb : 2 * win + bud.spill ≤ b
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {ω | (D ω).deviceJitter x ∈ jitterBad bud b})
      fun ω hω => hb hω.1, measure_empty]
    exact zero_le
  have hcap := measure_deviceJitter_cap_le hD x (show b - 2 * win ≤ b by omega)
    (show bud.spill ≤ b - 2 * win by omega) bud.δf (blockGapLo m x)
  have hlate := measure_large_jitter_le hD x (show 2 * win + bud.spill ≤ b + 1 by omega)
    bud.nLate bud.δf
  rw [show b - (b - 2 * win) + bud.spill = 2 * win + bud.spill by omega] at hcap
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hcap hlate))
  exact hω.2

/-- **A window is rarely not calm** (`deviceCalm_index_fail_le`), at a block index `idx` that is
fixed by the clocks, for a device whose callbacks are due at measurable functions of the clocks. -/
private theorem deviceCalm_index_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H}
    {fin pre : Ω → ℕ → Time} {tcb : Ω → ℕ → ℝ}
    (hC : ∀ ω, DeviceCallbacks m f (D ω) (Wd ω) x h₀ (fin ω) (pre ω) (tcb ω))
    {finM : ℕ → Draw H R → ℝ} (hfm : ∀ j, Measurable (finM j))
    (hfc : ∀ j d, finM j (clockDraw (drawClocks d)) = finM j d)
    (hfin : ∀ᵐ ω ∂P, ∀ j, fin ω j = finM j (D ω)) {win h : ℕ} (bud : CalmBudget m x win h)
    {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength h₀) θ M) (hstab : f.hostPauseRate h₀ * (M - 1) ≤ θ)
    {B : ℝ} (hB : bud.backlogBound ≤ B) :
    P {ω | 2 * win + bud.spill ≤ idx (D ω) ∧ ¬ DeviceCalm win h
        (gateTol (ToldConfig.ofTold m).rateBound win (m.devBlockSize x / m.rate))
        (m.devBlockSize x / m.rate) B (tcb ω)
        (fun j => GenerativeWorld.backlog ((D ω).hostPaused h₀) (pre ω j)) (idx (D ω))}
      ≤ bud.fail f h₀ θ M := by
  classical
  have hprob := hD.prob
  have hDm := hD.aemeasurable
  -- the pauses
  set tM : Fin (2 * win + 1 + 1) → Draw H R → ℝ := fun i d => finM (idx d - 2 * win + i) d with htM
  have htm : ∀ i, Measurable (tM i) := fun i => by
    have h1 : Measurable fun p : Draw H R × ℕ => finM p.2 p.1 :=
      measurable_from_prod_countable_left fun j => hfm j
    have h2 : Measurable fun n : ℕ => n - 2 * win + (i : ℕ) := Measurable.of_discrete
    exact h1.comp (measurable_id.prodMk (h2.comp hidx))
  have htc : ∀ i d, tM i (clockDraw (drawClocks d)) = tM i d := fun i d => by
    simp only [htM, hidxc, hfc]
  have hhi : 0 ≤ blockGapHi m x := div_nonneg
    (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le) (by linarith)
  have hsp : ∀ᵐ ω ∂P, ∀ i : Fin (2 * win + 1), tM i.castSucc (D ω) ≤ tM i.succ (D ω)
      ∧ tM i.succ (D ω) - tM i.castSucc (D ω) ≤ blockGapHi m x := by
    filter_upwards [hfin] with ω hω i
    set a := idx (D ω) - 2 * win with ha
    have h1 := (hC ω).fin_sub_bounds (hD.shaped ω) hκ
      (show a + (i : ℕ) ≤ a + ((i : ℕ) + 1) by omega)
    have e : (((a + ((i : ℕ) + 1) : ℕ) : ℝ) - ((a + (i : ℕ) : ℕ) : ℝ)) = 1 := by push_cast; ring
    rw [e, one_mul, one_mul, hω, hω] at h1
    have hs := blockGapLo_pos m x
    exact ⟨by
      show finM (a + (i : ℕ)) (D ω) ≤ finM (a + ((i : ℕ) + 1)) (D ω)
      linarith [h1.1], h1.2⟩
  have hp := pause_window_fail_le hD h₀ hsub hstab (K := 2 * win + 1) (tM := tM)
    htm htc hhi hsp bud.nPause bud.work
  -- the jitters
  have hind : IndepFun (fun ω => idx (hDm.mk D ω)) (fun ω => (hDm.mk D ω).deviceJitter x) P :=
    indepFun_clocks_part hD hDm.measurable_mk hDm.ae_eq_mk (p := .deviceJitter x) (fun h => h)
      hidx hidxc
  have hj : P {ω | (hDm.mk D ω).deviceJitter x ∈ jitterBad bud (idx (hDm.mk D ω))} ≤ _ :=
    measure_index_mem_le (hidx.comp hDm.measurable_mk)
      (((measurable_pi_apply x).comp measurable_draw_deviceJitter).comp
        hDm.measurable_mk).aemeasurable hind (measurableSet_jitterBad bud) fun b => by
        refine (measure_mono_ae ?_).trans (measure_jitterBad_le hD bud b)
        filter_upwards [hDm.ae_eq_mk] with ω hω hb
        show (D ω).deviceJitter x ∈ jitterBad bud b
        rw [hω]
        exact hb
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add hj hp))
  filter_upwards [hfin, hDm.ae_eq_mk] with ω hω hmk hbad
  by_contra hno
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_lt, ← hmk] at hno
  obtain ⟨h1, h3, h4⟩ := hno
  obtain ⟨hb, hcalm⟩ := hbad
  apply hcalm
  have hcap : ∀ b' ≤ idx (D ω), (D ω).deviceJitter x b'
      ≤ bud.δf + (max bud.spill (idx (D ω) - 2 * win + 1 - b') : ℕ) * blockGapLo m x := by
    by_contra hc
    exact h1 ⟨hb, Or.inl hc⟩
  have hlate : ((Finset.range (2 * win + bud.spill)).filter fun i =>
      bud.δf < (D ω).deviceJitter x (idx (D ω) - i)).card < bud.nLate := by
    by_contra hc
    exact h1 ⟨hb, Or.inr (not_lt.1 hc)⟩
  refine ((hC ω).calm_of_counts (hW ω) (hD.shaped ω) hκ (le_gateTol_ofTold m bud.δf_le) hb
    bud.δf_le_gap (fun b' hb' => hcap b' hb') hlate ?_ ?_ bud.budget).mono hB
  · have hc : ((Finset.range (2 * win + 1)).filter fun i =>
        0 < (D ω).hostPaused h₀ (fin ω (idx (D ω) - 2 * win + (i + 1)))
          - (D ω).hostPaused h₀ (fin ω (idx (D ω) - 2 * win + i))).card
        = (Finset.univ.filter fun i : Fin (2 * win + 1) =>
          0 < (D ω).hostPaused h₀ (tM i.succ (D ω))
            - (D ω).hostPaused h₀ (tM i.castSucc (D ω))).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hω, hω]
      rfl
    rw [hc]
    exact h3
  · rw [hω, hω]
    exact h4

/-- The time at which the device asks for block `b` of speaker `r`, as a measurable function of the
draw. -/
private def requestAtM (f : Member m) (r : Fin R) (b : ℕ) (d : Draw H R) : Time :=
  invMonoM (d.deviceReadingM f (some (m.device r)))
    (d.deviceReadingAtM f (some (m.device r))
      (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
      + (((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r))

private theorem measurable_requestAtM (f : Member m) (r : Fin R) (b : ℕ) :
    Measurable (requestAtM f r b) :=
  measurable_invMonoM (fun q => measurable_deviceReadingM f (some (m.device r)) q)
    ((measurable_deviceReadingAtM f (some (m.device r))
      (measurable_timeOfM f (m.host r) measurable_const)).add measurable_const)

/-- On a regular draw the callbacks of a speaker are due at the request times of the draw. -/
private theorem speaker_due_eq {d : Draw H R} {w : World H R} (hw : Devices m f d w)
    (hd : d.Regular f) (r : Fin R) (b : ℕ) :
    (hw.speaker_asked r b).choose b = requestAtM f r b d := by
  have hreq : requestAtM f r b d = d.requestAt f r b := by
    unfold requestAtM Draw.requestAt Draw.deviceTime
    have hF : d.deviceReadingM f (some (m.device r))
        = clockAdvance (d.deviceLogRateAt f (some (m.device r))) :=
      funext fun t => Draw.deviceReadingM_eq hd (some (m.device r)) t
    rw [hF, Draw.timeOfM_eq hd (m.host r) (f.speakerStart (m.device r)),
      Draw.deviceReadingAtM_eq hd (some (m.device r))]
    exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous (some (m.device r))))
      (clockAdvance_clockAdvanceTime (clockAdvance_surjective
        (hd.device_continuous (some (m.device r))) (hd.device_top (some (m.device r)))
        (hd.device_bot (some (m.device r)))) _)
  rw [hreq]
  apply (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
  have h1 := (hw.speaker_asked r b).choose_spec.1 b le_rfl
  rw [hw.speaker_first r b, devices_out_eq_outAt hw hd r] at h1
  have h2 : d.deviceReading f (some (m.device r))
        (d.outAt f r (b * m.devBlockSize (some (m.device r))))
      - d.deviceReading f (some (m.device r)) (d.requestAt f r b) = m.speakerLead r := by
    unfold Draw.outAt Draw.requestAt
    rw [hd.reading_deviceTime, hd.reading_deviceTime]
    ring
  rw [Draw.deviceReading_eq, Draw.deviceReading_eq] at h1 h2
  linarith

/-- **The windows of the devices are rarely not calm** (`streaming_deviceCalm_fail_le`). In the
worlds of a prior, for pause lengths of the hosts with `SubExpLaw θ M` and stable pauses
(`MemberSubExp`, `MemberStable`), the pause gate of the algorithm finds the window of capture block
`b` not calm with probability at most `CalmBudget.fail` of any budget of the capture device, and
that of playback block `b` of speaker `r` with probability at most `CalmBudget.fail` of any budget
of its device: a callback is unclean only if the device's own jitter, or the pauses of the host
around it, delay it. -/
theorem streaming_deviceCalm_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (hst : MemberStable f θ M) {win h : ℕ} :
    (∀ (bud : CalmBudget m none win h) {b : ℕ}, 2 * win + bud.spill ≤ b →
      ∀ {B : ℝ}, bud.backlogBound ≤ B →
      P {ω | ¬ DeviceCalm win h (gateTol (ToldConfig.ofTold m).rateBound win
            (ToldConfig.ofTold m).blockDur) (ToldConfig.ofTold m).blockDur B
          (fun b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
          (fun j => GenerativeWorld.backlog ((D ω).hostPaused m.sender)
            (capturePrePauseTime (Wd ω) (D ω) j)) b}
        ≤ bud.fail f m.sender θ M)
    ∧ ∀ (r : Fin R) (bud : CalmBudget m (some (m.device r)) win h) {b : ℕ},
      2 * win + bud.spill ≤ b → ∀ {B : ℝ}, bud.backlogBound ≤ B →
      P {ω | ¬ DeviceCalm win h (gateTol (ToldConfig.ofTold m).rateBound win
            ((ToldConfig.ofTold m).outBlockDur r)) ((ToldConfig.ofTold m).outBlockDur r) B
          (fun b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
          (fun j => GenerativeWorld.backlog ((D ω).hostPaused (m.host r))
            (speakerPrePauseTime (hW ω) r j)) b}
        ≤ bud.fail f (m.host r) θ M := by
  have hprob := hD.prob
  have hreg := hD.ae_regular
  refine ⟨fun bud b hb B hB => ?_, fun r bud b hb B hB => ?_⟩
  · rw [blockDur_ofTold]
    refine (measure_mono ?_).trans (deviceCalm_index_fail_le hD hW hκ
      (fin := fun ω b => (Wd ω).source.capture ((Wd ω).source.first (b + 1) - 1))
      (fun ω => (hW ω).sender_eq ▸ deviceCallbacks_capture (hW ω))
      (finM := fun j d => d.captureAtM f ((j + 1) * m.devBlockSize none - 1))
      (fun j => measurable_captureAtM f _) (fun j d => captureAtM_clockDraw d _) ?_ bud
      (idx := fun _ => b) measurable_const (fun _ => rfl) (hsub.host _) (hst.host _) hB)
    · exact fun ω hω => ⟨hb, hω⟩
    · filter_upwards [hreg] with ω hω j
      rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hω]
  · rw [outBlockDur_ofTold]
    refine (measure_mono ?_).trans (deviceCalm_index_fail_le hD hW hκ
      (x := some (m.device r)) (h₀ := m.host r)
      (fin := fun ω b => ((hW ω).speaker_asked r b).choose b)
      (pre := fun ω => speakerPrePauseTime (hW ω) r)
      (tcb := fun ω b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
      (fun ω => congrFun (hW ω).host_eq r ▸ deviceCallbacks_speaker (hW ω) (hD.shaped ω) r)
      (finM := fun j => requestAtM f r j)
      (fun j => measurable_requestAtM f r j) (fun j d => rfl) ?_ bud
      (idx := fun _ => b) measurable_const (fun _ => rfl) (hsub.host _) (hst.host _) hB)
    · exact fun ω hω => ⟨hb, hω⟩
    · filter_upwards [hreg] with ω hω j
      exact speaker_due_eq (hW ω) hω r j

end CalmFail

section OriginFail

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m}

/-- **The capture origin of block `b` is accurate** (`CaptureOrigin`): the sender's pause-gated
median over its newest `2 win` callbacks up to capture block `b` is within `e` of the reading of the
block's start on the sender's clock, minus the block's position. -/
def CaptureOrigin (m : Told H R) (w : World H R) (win : ℕ) (e : ℝ) (b : ℕ) : Prop :=
  ∃ o, deviceOrigin? win
      (gateTol (ToldConfig.ofTold m).rateBound win (ToldConfig.ofTold m).blockDur)
      (ToldConfig.ofTold m).blockDur (deviceRing (2 * win)
        (fun b => (w.clock m.sender).read (w.source.handed b)) w.source.reported b) = some o
    ∧ |o - ((w.clock m.sender).read (w.source.capture (w.source.first b))
        - (b : ℝ) * (ToldConfig.ofTold m).blockDur)| ≤ e

/-- **The playback origin of block `b` of speaker `r` is accurate** (`SpeakerOrigin`). -/
def SpeakerOrigin (m : Told H R) (w : World H R) (win : ℕ) (r : Fin R) (e : ℝ) (b : ℕ) : Prop :=
  ∃ o, deviceOrigin? win
      (gateTol (ToldConfig.ofTold m).rateBound win ((ToldConfig.ofTold m).outBlockDur r))
      ((ToldConfig.ofTold m).outBlockDur r) (deviceRing (2 * win)
        (fun b => (w.clock (m.host r)).read ((w.speaker r).asked b)) (w.speaker r).reported b)
        = some o
    ∧ |o - ((w.clock (m.host r)).read ((w.speaker r).out ((w.speaker r).first b))
        - (b : ℝ) * (ToldConfig.ofTold m).outBlockDur r)| ≤ e

/-- **The probability that a device origin is wrong, bounded** (`CalmBudget.originFail`): the
Gaussian tail of the `win` report errors beyond `E`, that of `h` gross outliers among `win` blocks,
and `CalmBudget.fail`. -/
def CalmBudget.originFail {x : Option (Fin R)} {win h : ℕ} (bud : CalmBudget m x win h)
    (f : Member m) (h₀ : H) (E θ M : ℝ) : ℝ≥0∞ :=
  (win : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize x ^ 2)))
    + ENNReal.ofReal (win.choose h * f.reportOutlierRate x ^ h) + bud.fail f h₀ θ M

private theorem countP_lastBlocks_le (win b : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (lastBlocks win b).countP (fun j => decide (q j))
      ≤ ((Finset.range win).filter fun i => q (b - i)).card := by
  classical
  rw [List.countP_eq_length_filter]
  have hnd : ((lastBlocks win b).filter fun j => decide (q j)).Nodup :=
    (List.nodup_range' ..).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn (fun j => b - j) (fun j hj => ?_) fun j hj j' hj' he => ?_
  · have hj1 := List.mem_filter.1 (List.mem_toFinset.1 hj)
    have hj2 := mem_lastBlocks.1 hj1.1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (show b - j < win by omega), ?_⟩
    show q (b - (b - j))
    rw [show b - (b - j) = j by omega]
    exact of_decide_eq_true hj1.2
  · have hj2 := mem_lastBlocks.1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).1
    have hj3 := mem_lastBlocks.1 (List.mem_filter.1 (List.mem_toFinset.1 hj')).1
    simp only at he
    omega

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

private theorem measure_outliers_le (hD : Prior m f P D) (x : Option (Fin R)) {win b : ℕ}
    (hb : win ≤ b) (h : ℕ) :
    P {ω | h ≤ ((Finset.range win).filter fun i => (D ω).reportOutlier x (b - i) ≠ 0).card}
      ≤ ENNReal.ofReal (win.choose h * f.reportOutlierRate x ^ h) := by
  classical
  refine (measure_mono fun ω hω => ?_).trans
    (measure_window_outliers_ge_le_rate hD x (b + 1 - win) win h)
  have hc : ((Finset.range win).filter fun i => (D ω).reportOutlier x (b - i) ≠ 0).card
      = (Finset.univ.filter fun j : Fin win =>
        (D ω).reportOutlier x (b + 1 - win + j) ≠ 0).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_range_reflect,
      Finset.sum_range fun i => _]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    rw [show b - (win - 1 - (i : ℕ)) = b + 1 - win + i by omega]
  show h ≤ _
  rw [← hc]
  exact hω

/-- **The origin of a device is rarely wrong at a block index fixed by the clocks**
(`origin_index_fail_le`). -/
private theorem origin_index_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H}
    {start fin pre : Ω → ℕ → Time} {rep tcb : Ω → ℕ → ℝ}
    (hB : ∀ ω, DeviceBlocks m f (D ω) (Wd ω) x h₀ (start ω) (pre ω) (rep ω))
    (hC : ∀ ω, DeviceCallbacks m f (D ω) (Wd ω) x h₀ (fin ω) (pre ω) (tcb ω))
    {startM finM : ℕ → Draw H R → ℝ} (hsm : ∀ j, Measurable (startM j))
    (hsc : ∀ j d, startM j (clockDraw (drawClocks d)) = startM j d)
    (hstart : ∀ᵐ ω ∂P, ∀ j, start ω j = startM j (D ω))
    (hfm : ∀ j, Measurable (finM j))
    (hfc : ∀ j d, finM j (clockDraw (drawClocks d)) = finM j d)
    (hfin : ∀ᵐ ω ∂P, ∀ j, fin ω j = finM j (D ω)) {win h : ℕ} (hh : 1 ≤ h)
    (bud : CalmBudget m x win h) {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength h₀) θ M) (hstab : f.hostPauseRate h₀ * (M - 1) ≤ θ)
    {E B : ℝ} (hE : 0 ≤ E) (hBB : bud.backlogBound ≤ B) :
    P {ω | 2 * win + bud.spill ≤ idx (D ω) ∧ ¬ ∃ o,
        deviceOrigin? win (gateTol (ToldConfig.ofTold m).rateBound win (m.devBlockSize x / m.rate))
          (m.devBlockSize x / m.rate) (deviceRing (2 * win) (tcb ω) (rep ω) (idx (D ω))) = some o
        ∧ |o - (((Wd ω).clock h₀).read (start ω (idx (D ω)))
            - (idx (D ω) : ℝ) * (m.devBlockSize x / m.rate))| ≤ deviceErr m f x win E B}
      ≤ bud.originFail f h₀ E θ M := by
  classical
  have hprob := hD.prob
  have hDm := hD.aemeasurable
  -- the report errors
  have hgauss : P (⋃ i : Fin win, {ω | E < |(D ω).reportError x (startM (idx (D ω) - i) (D ω))|})
      ≤ (win : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize x ^ 2))) := by
    refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum (g := fun _ =>
      ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize x ^ 2)))) fun i _ => ?_).trans_eq ?_)
    · refine measure_reportError_clockTime_gt_le hD x (τ := fun d => startM (idx d - i) d) ?_
        (fun d => by simp only [hidxc, hsc]) (Eventually.of_forall fun ω => rfl) hE
      have h1 : Measurable fun p : Draw H R × ℕ => startM p.2 p.1 :=
        measurable_from_prod_countable_left fun j => hsm j
      have h2 : Measurable fun n : ℕ => n - (i : ℕ) := Measurable.of_discrete
      exact h1.comp (measurable_id.prodMk (h2.comp hidx))
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the outliers
  set T : ℕ → Set (ℕ → ℝ) := fun b => {_g | 2 * win + bud.spill ≤ b}
    ∩ {g | h ≤ ((Finset.range win).filter fun i => g (b - i) ≠ 0).card} with hT
  have hTm : ∀ b, MeasurableSet (T b) := fun b => by
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    simp only [Finset.card_filter]
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
      Measurable.ite ((measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply _))
        measurable_const measurable_const)
  have hind : IndepFun (fun ω => idx (hDm.mk D ω)) (fun ω => (hDm.mk D ω).reportOutlier x) P :=
    indepFun_clocks_part hD hDm.measurable_mk hDm.ae_eq_mk (p := .reportOutlier x) (fun h => h)
      hidx hidxc
  have hout : P {ω | (hDm.mk D ω).reportOutlier x ∈ T (idx (hDm.mk D ω))}
      ≤ ENNReal.ofReal (win.choose h * f.reportOutlierRate x ^ h) :=
    measure_index_mem_le (hidx.comp hDm.measurable_mk)
      (((measurable_pi_apply x).comp measurable_draw_reportOutlier).comp
        hDm.measurable_mk).aemeasurable hind hTm fun b => by
        by_cases hb : 2 * win + bud.spill ≤ b
        · refine (measure_mono_ae ?_).trans (measure_outliers_le hD x (show win ≤ b by omega) h)
          filter_upwards [hDm.ae_eq_mk] with ω hω hb'
          show h ≤ ((Finset.range win).filter fun i => (D ω).reportOutlier x (b - i) ≠ 0).card
          rw [hω]
          exact hb'.2
        · refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
          exact fun ω hω => absurd hω.1 hb
  -- the calm window
  have hcalm := deviceCalm_index_fail_le hD hW hκ hC hfm hfc hfin bud hidx hidxc hsub hstab hBB
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hgauss hout)) hcalm))
  filter_upwards [hstart, hDm.ae_eq_mk] with ω hω hmk hbad
  by_contra hno
  simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt, not_and,
    not_not, ← hmk] at hno
  obtain ⟨⟨h1, h2⟩, h3⟩ := hno
  obtain ⟨hb, hwrong⟩ := hbad
  apply hwrong
  refine deviceOrigin?_error_le_of_calm (hW ω) (hD.shaped ω) hκ (hB ω) hh (fun j hj => ?_) ?_
    (h3 hb)
  · have hj' := mem_lastBlocks.1 hj
    have h := h1 ⟨idx (D ω) - j, by omega⟩
    rw [hω j]
    rwa [show idx (D ω) - (idx (D ω) - j) = j by omega] at h
  · refine (countP_lastBlocks_le win (idx (D ω)) fun j => (D ω).reportOutlier x j ≠ 0).trans_lt ?_
    by_contra hc
    exact h2 ⟨hb, not_lt.1 hc⟩

/-- **The capture origin is rarely wrong at the block of a true time**
(`streaming_captureOrigin_index_fail_le`): at any block index `idx` that the clocks of the draw fix,
such as the block that is captured at a given true time (`runningCaptureBlock`), the capture origin
of the algorithm is wrong with probability at most `CalmBudget.originFail` (the index being past the
first `2 win + spill` blocks). -/
theorem streaming_captureOrigin_index_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (hst : MemberStable f θ M) {win h : ℕ} (hh : 1 ≤ h) (bud : CalmBudget m none win h)
    {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {E B : ℝ} (hE : 0 ≤ E)
    (hB : bud.backlogBound ≤ B) :
    P {ω | 2 * win + bud.spill ≤ idx (D ω)
        ∧ ¬ CaptureOrigin m (Wd ω) win (deviceErr m f none win E B) (idx (D ω))}
      ≤ bud.originFail f m.sender E θ M := by
  have hprob := hD.prob
  have hreg := hD.ae_regular
  unfold CaptureOrigin
  rw [blockDur_ofTold]
  refine origin_index_fail_le hD hW hκ (h₀ := m.sender)
    (start := fun ω b => (Wd ω).source.capture ((Wd ω).source.first b))
    (fin := fun ω b => (Wd ω).source.capture ((Wd ω).source.first (b + 1) - 1))
    (tcb := fun ω b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
    (fun ω => (hW ω).sender_eq ▸ deviceBlocks_capture (hW ω))
    (fun ω => (hW ω).sender_eq ▸ deviceCallbacks_capture (hW ω))
    (startM := fun j d => d.captureAtM f (j * m.devBlockSize none))
    (finM := fun j d => d.captureAtM f ((j + 1) * m.devBlockSize none - 1))
    (fun j => measurable_captureAtM f _) (fun j d => captureAtM_clockDraw d _) ?_
    (fun j => measurable_captureAtM f _) (fun j d => captureAtM_clockDraw d _) ?_ hh bud hidx hidxc
    (hsub.host _) (hst.host _) hE hB
  · filter_upwards [hreg] with ω hω j
    rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hω]
  · filter_upwards [hreg] with ω hω j
    rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hω]

/-- **The playback origin of a speaker is rarely wrong at the block of a true time**
(`streaming_speakerOrigin_index_fail_le`), as `streaming_captureOrigin_index_fail_le` for the
playback device of speaker `r`. -/
theorem streaming_speakerOrigin_index_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (hst : MemberStable f θ M) {win h : ℕ} (hh : 1 ≤ h) (r : Fin R)
    (bud : CalmBudget m (some (m.device r)) win h) {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {E B : ℝ} (hE : 0 ≤ E)
    (hB : bud.backlogBound ≤ B) :
    P {ω | 2 * win + bud.spill ≤ idx (D ω)
        ∧ ¬ SpeakerOrigin m (Wd ω) win r (deviceErr m f (some (m.device r)) win E B) (idx (D ω))}
      ≤ bud.originFail f (m.host r) E θ M := by
  have hprob := hD.prob
  have hreg := hD.ae_regular
  unfold SpeakerOrigin
  rw [outBlockDur_ofTold]
  refine origin_index_fail_le hD hW hκ (h₀ := m.host r)
    (start := fun ω b => ((Wd ω).speaker r).out (((Wd ω).speaker r).first b))
    (fin := fun ω b => ((hW ω).speaker_asked r b).choose b)
    (pre := fun ω => speakerPrePauseTime (hW ω) r)
    (tcb := fun ω b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
    (fun ω => congrFun (hW ω).host_eq r ▸ deviceBlocks_speaker (hW ω) r)
    (fun ω => congrFun (hW ω).host_eq r ▸ deviceCallbacks_speaker (hW ω) (hD.shaped ω) r)
    (startM := fun j d => d.outAtM f r (j * m.devBlockSize (some (m.device r))))
    (finM := fun j => requestAtM f r j)
    (fun j => measurable_outAtM f r _) (fun j d => outAtM_clockDraw d r _) ?_
    (fun j => measurable_requestAtM f r j) (fun j d => rfl) ?_ hh bud hidx hidxc
    (hsub.host _) (hst.host _) hE hB
  · filter_upwards [hreg] with ω hω j
    rw [(hW ω).speaker_first, out_eq_outAtM_of_devices (hW ω) hω]
  · filter_upwards [hreg] with ω hω j
    exact speaker_due_eq (hW ω) hω r j

/-- **The device filter of the run fails rarely, explicitly**
(`streaming_algo_device_run_fail_explicit_le`): `streaming_algo_device_run_fail_le` with the
probabilities that the windows are not calm replaced by their bounds
(`streaming_deviceCalm_fail_le`). No probability is left unbounded: with probability at least `1 -
originFail - originFail`, at every state of the run after capture block `bc` and before the next
one, and after block `bs` of speaker `r` and before the next one, the origins that the algorithm
computes are accurate. -/
theorem streaming_algo_device_run_fail_explicit_le [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (p : ProtocolParams ℝ) (lookahead : ℕ+) {h : ℕ}
    (hh : 1 ≤ h) {bc bs : ℕ} (r : Fin R) {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (hst : MemberStable f θ M) (budc : CalmBudget m none p.devWin h)
    (buds : CalmBudget m (some (m.device r)) p.devWin h) (hbc : 2 * p.devWin + budc.spill ≤ bc)
    (hbs : 2 * p.devWin + buds.spill ≤ bs) {E B : ℝ} (hE : 0 ≤ E) (hBc : budc.backlogBound ≤ B)
    (hBs : buds.backlogBound ≤ B) :
    P {ω | ¬ ∀ n,
        (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).handedNext
            = bc + 1 →
          ∃ o, deviceOrigin? p.devWin (gateTol (ToldConfig.ofTold m).rateBound p.devWin
              (ToldConfig.ofTold m).blockDur) (ToldConfig.ofTold m).blockDur
              (runHost Nat.floor Int.floor (ToldConfig.ofTold m) p (Wd ω).sender
                ((((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).views
                  (Wd ω).sender).map toHostEvent)).capRing = some o
            ∧ |o - (((Wd ω).clock m.sender).read ((Wd ω).source.capture ((Wd ω).source.first bc))
                - (bc : ℝ) * (ToldConfig.ofTold m).blockDur)| ≤ deviceErr m f none p.devWin E B)
        ∧ (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).askedNext r
            = bs + 1 →
          ∃ o, deviceOrigin? p.devWin (gateTol (ToldConfig.ofTold m).rateBound p.devWin
              ((ToldConfig.ofTold m).outBlockDur r)) ((ToldConfig.ofTold m).outBlockDur r)
              ((runHost Nat.floor Int.floor (ToldConfig.ofTold m) p ((Wd ω).host r)
                ((((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).views
                  ((Wd ω).host r)).map toHostEvent)).outRing r) = some o
            ∧ |o - (((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).out
                  (((Wd ω).speaker r).first bs)) - (bs : ℝ) * (ToldConfig.ofTold m).outBlockDur r)|
              ≤ deviceErr m f (some (m.device r)) p.devWin E B)}
      ≤ budc.originFail f m.sender E θ M + buds.originFail f (m.host r) E θ M :=
  have hcalm := streaming_deviceCalm_fail_le hD hW hκ hsub hst (win := p.devWin) (h := h)
  (streaming_algo_device_run_fail_le hD hW hκ p lookahead hh bc bs r hE).trans
    (add_le_add (add_le_add le_rfl (hcalm.1 budc hbc hBc))
      (add_le_add le_rfl (hcalm.2 r buds hbs hBs)))

end OriginFail

/-! ## Section 2: control messages, and the blocks of a true time -/

section ControlDelivery

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m}

/-- **A control message of the last `τ` has arrived** (`ControlArrives`). Host `i` sends a control
message (an edge report or a sync message) to `j` whenever its clock `Ci` reads a multiple of
`tick`, numbering that of tick `k` as message `q k`. By true time `t`, host `j` has handled one that
was sent at or after `t - τ`: it was not lost, and neither the link nor the pauses of the hosts
delayed it past `t`. -/
def ControlArrives (d : Draw H R) (f : Member m) (Ci : Clock) (i j : H) (tick : ℝ) (q : ℤ → ℕ)
    (τ t : ℝ) : Prop :=
  ∃ k : ℤ, t - τ ≤ tickTime Ci (k * tick) ∧ ¬ d.lost f i j (tickTime Ci (k * tick)) (q k)
    ∧ d.observed f i j (tickTime Ci (k * tick)) (q k) ≤ t

/-- A quiet exchange delivers its first message within the quiet interval. -/
private theorem delivered_of_quiet {d : Draw H R} {w : World H R} (hS : ShapedWorld m f d w)
    {i j : H} {s T ε : ℝ} {q q' : ℕ} (hε : 0 ≤ ε) (hT : PairFits f i j ε T)
    (hq : Draw.QuietExchange d i j s T ε q q') :
    ¬ d.lost f i j s q ∧ d.observed f i j s q ≤ s + T := by
  have hle : ∀ i j, Draw.leastDelay d f i j ≤ f.roundTrip i j := fun i j => by
    have h := hS.mem i j
    unfold Draw.leastDelay
    nlinarith [f.roundTrip_pos i j, h.2]
  have hadd : Draw.leastDelay d f i j + Draw.leastDelay d f j i = f.roundTrip i j := by
    unfold Draw.leastDelay
    rw [f.roundTrip_symm j i, ← add_mul, hS.swap, one_mul]
  obtain ⟨hl₁, -, -, hfin, -⟩ := Draw.pingPongExchange_clean_of_quiet hS.shaped hε
    (by linarith [hT.1]) ⟨(hle i m.sender).trans hT.2.1,
      by linarith [hle i j, hle j m.sender, hT.2.2]⟩ hq
  have hleast := (Draw.pingPongExchange_least hS.shaped i j s q q').2
  have h0 := Draw.leastDelay_nonneg hS.shaped j i
  have hs : (Draw.pingPongExchange d f i j s q q').sendJ = d.observed f i j s q := rfl
  exact ⟨hl₁, by linarith⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {Wd : Ω → World H R}
  {θ M : ℝ} (hD : Prior m f P D)
  (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P)
  (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
  (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
  (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
  (hW : ∀ ω, Devices m f (D ω) (Wd ω))
include hD hpart_meas hsub hst hsubS hstS hsubC hstC hW

/-- **Some control message of every window arrives, except rarely**
(`streaming_control_delivery_fail_le`). Host `i` sends a control message to `j` at every tick of its
clock. The probability that by `t` none of those sent in the last `2 K Δ` has been handled by `j`,
because every one was lost or delayed too long, is at most `quietTailOn`, the bound of
`streaming_no_quiet_tick_le`. The send times are fixed by `i`'s clock and are random. -/
theorem streaming_control_delivery_fail_le (hκ : Real.exp m.clockTolerance - 1 < 1) {i j : H}
    (hij : i ≠ j) {q : ℤ → ℕ} (hq : Function.Injective q) {tick : ℝ} (htick : 0 < tick) (t : ℝ)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hfit : PairFits f i j ε (Δ - tick / (1 - (Real.exp m.clockTolerance - 1)))) (K n r : ℕ)
    {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P {ω | ¬ ControlArrives (D ω) f ((Wd ω).clock i) i j tick q (2 * K * Δ) t}
      ≤ quietTailOn f i j θ M β S Δ ε K n r redraw := by
  have hu : 0 < 1 - (Real.exp m.clockTolerance - 1) := by linarith
  have hgap : tick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (2 * Δ) := by
    have h1 : tick / (1 - (Real.exp m.clockTolerance - 1)) ≤ Δ := by
      linarith [hfit.1, f.roundTrip_pos i j]
    rw [div_le_iff₀ hu] at h1
    nlinarith [mul_pos hu hΔ]
  refine (measure_mono fun ω hω => ?_).trans (streaming_no_quiet_tick_le hD hpart_meas hsub hst
    hsubS hstS hsubC hstC hW hκ hij hq Equiv.intEquivNat.injective htick (t - 2 * K * Δ) hΔ hgap ε
    K n r hβ hnK hlev1)
  rintro ⟨k, hk1, hk2, hquiet⟩
  obtain ⟨hl, hobs⟩ := delivered_of_quiet (.of_prior hD hW ω) hε hfit hquiet
  exact hω ⟨k, by linarith, hl, by linarith⟩

/-- **Every host hears from every other host, except rarely**
(`streaming_control_all_fail_le`): the probability that, for some ordered pair of hosts, no control
message of the window before `t₁`, or none of the window before `t₂`, has arrived. -/
theorem streaming_control_all_fail_le [Fintype H] [DecidableEq H]
    (hκ : Real.exp m.clockTolerance - 1 < 1) {q : H → H → ℤ → ℕ}
    (hq : ∀ i j, Function.Injective (q i j)) {tick : ℝ} (htick : 0 < tick) (t₁ t₂ : ℝ)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hfit : ∀ i j, i ≠ j →
      PairFits f i j ε (Δ - tick / (1 - (Real.exp m.clockTolerance - 1)))) (K n r : ℕ)
    {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : H → H → Fin 6 → Bool}
    (hlev1 : ∀ i j c, redraw i j c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P {ω | ¬ ∀ i j, i ≠ j →
        ControlArrives (D ω) f ((Wd ω).clock i) i j tick (q i j) (2 * K * Δ) t₁
        ∧ ControlArrives (D ω) f ((Wd ω).clock i) i j tick (q i j) (2 * K * Δ) t₂}
      ≤ ∑ x ∈ (Finset.univ : Finset H).offDiag,
        2 * quietTailOn f x.1 x.2 θ M β S Δ ε K n r (redraw x.1 x.2) := by
  refine (measure_mono (t := ⋃ x ∈ (Finset.univ : Finset H).offDiag,
    ({ω | ¬ ControlArrives (D ω) f ((Wd ω).clock x.1) x.1 x.2 tick (q x.1 x.2) (2 * K * Δ) t₁}
      ∪ {ω | ¬ ControlArrives (D ω) f ((Wd ω).clock x.1) x.1 x.2 tick (q x.1 x.2) (2 * K * Δ)
        t₂})) ?_).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x hx => ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_and_or] at hω
    obtain ⟨i, j, hij, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨(i, j), by simpa using hij, h⟩
  · have hne : x.1 ≠ x.2 := by simpa using hx
    have htail : ∀ t, _ := fun t => streaming_control_delivery_fail_le hD hpart_meas hsub hst hsubS
      hstS hsubC hstC hW hκ hne (hq x.1 x.2) htick t hΔ hε (hfit x.1 x.2 hne) K n r hβ hnK
      (hlev1 x.1 x.2)
    exact (measure_union_le _ _).trans ((add_le_add (htail t₁) (htail t₂)).trans_eq
      (two_mul _).symm)

end ControlDelivery

section BlockIndex

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m}

/-- The block of device `x` that is running at true time `t`, when its block `0` starts at `t₀`. -/
def runningDeviceBlock (f : Member m) (x : Option (Fin R)) (t₀ t : Time) (d : Draw H R) : ℕ :=
  ⌊(d.deviceReading f x t - d.deviceReading f x t₀) / (m.devBlockSize x / m.rate)⌋₊

/-- **True times and block indices** (`blockIndex_of_trueTime_bounds`). On a regular draw let device
`x` start its block `0` at `t₀ ≤ s ≤ t`, and let `b = runningDeviceBlock f x t₀ t d`. Block `b`
starts at or before `t` and block `b + 1` after it. With the block length `D` and `κ =
m.clockTolerance`, `e^(-κ) (t - t₀) / D - 1 < b ≤ e^κ (t - t₀) / D`; between `s` and `t` the index
grows, by at most `e^κ (t - s) / D + 1`; and block `b - k` starts at most `e^κ (k + 1) D` before
`t`. -/
theorem blockIndex_of_trueTime_bounds {d : Draw H R} (hd : d.Regular f) (x : Option (Fin R))
    {t₀ s t : Time} (hs : t₀ ≤ s) (hst : s ≤ t) :
    let N := m.devBlockSize x
    let start : ℕ → Time := fun b => d.deviceTime f x t₀ (((b * N : ℕ) : ℝ) / m.rate)
    let b := runningDeviceBlock f x t₀ t d
    start b ≤ t ∧ t < start (b + 1)
      ∧ Real.exp (-m.clockTolerance) * (t - t₀) / (N / m.rate) - 1 < b
      ∧ (b : ℝ) ≤ Real.exp m.clockTolerance * (t - t₀) / (N / m.rate)
      ∧ runningDeviceBlock f x t₀ s d ≤ b
      ∧ (b : ℝ) ≤ runningDeviceBlock f x t₀ s d
          + Real.exp m.clockTolerance * (t - s) / (N / m.rate) + 1
      ∧ ∀ k ≤ b, t - Real.exp m.clockTolerance * ((k + 1) * (N / m.rate)) ≤ start (b - k) := by
  intro N start b
  set A : Time → ℝ := fun u => d.deviceReading f x u - d.deviceReading f x t₀ with hA
  have hmono := clockAdvance_strictMono (hd.device_continuous x)
  have hN : (0 : ℝ) < N := by exact_mod_cast m.devBlockSize_pos x
  have hDpos : (0 : ℝ) < N / m.rate := div_pos hN m.rate_pos
  have hAmono : ∀ {u v}, u ≤ v → A u ≤ A v := fun {u v} huv => sub_le_sub_right
    (hmono.monotone huv) _
  have hA0 : A t₀ = 0 := sub_self _
  have hstart : ∀ b' : ℕ, A (start b') = (b' : ℝ) * (N / m.rate) := fun b' => by
    simp only [hA, start]
    rw [hd.reading_deviceTime]
    push_cast
    ring
  have hinv : ∀ u, d.deviceTime f x t₀ (A u) = u := fun u => hmono.injective (by
    have h := hd.reading_deviceTime x t₀ (A u)
    rw [Draw.deviceReading_eq] at h
    rw [h, hA]
    simp only
    rw [Draw.deviceReading_eq, Draw.deviceReading_eq]
    ring)
  have hrate : ∀ {u v}, u ≤ v → Real.exp (-m.clockTolerance) * (A v - A u) ≤ v - u
      ∧ v - u ≤ Real.exp m.clockTolerance * (A v - A u) := fun {u v} huv => by
    have h := hd.deviceTime_sub_bounds x t₀ (hAmono huv)
    rwa [hinv, hinv] at h
  have hlt_of : ∀ {u v}, A u < A v → u < v := fun {u v} h => by
    by_contra hle
    exact absurd (hAmono (not_lt.1 hle)) (not_le.2 h)
  have hle_of : ∀ {u v}, A u ≤ A v → u ≤ v := fun {u v} h => by
    by_contra hlt
    have := hmono (not_le.1 hlt)
    simp only [hA, Draw.deviceReading_eq] at h
    linarith
  have hfloor : ∀ u, t₀ ≤ u → (runningDeviceBlock f x t₀ u d : ℝ) * (N / m.rate) ≤ A u
      ∧ A u < ((runningDeviceBlock f x t₀ u d : ℝ) + 1) * (N / m.rate) := fun u hu => by
    have h0 : 0 ≤ A u / (N / m.rate) := div_nonneg (by rw [← hA0]; exact hAmono hu) hDpos.le
    constructor
    · rw [← le_div_iff₀ hDpos]
      exact Nat.floor_le h0
    · rw [← div_lt_iff₀ hDpos]
      exact Nat.lt_floor_add_one _
  have ht : t₀ ≤ t := hs.trans hst
  obtain ⟨hb1, hb2⟩ := hfloor t ht
  obtain ⟨hs1, hs2⟩ := hfloor s hs
  have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp1 := Real.exp_pos m.clockTolerance
  have hexp2 := Real.exp_pos (-m.clockTolerance)
  have hup : ∀ {u v}, u ≤ v → A v - A u ≤ Real.exp m.clockTolerance * (v - u) := fun {u v} huv => by
    have h := mul_le_mul_of_nonneg_left (hrate huv).1 hexp1.le
    rw [← mul_assoc, mul_comm (Real.exp m.clockTolerance), hexp, one_mul] at h
    exact h
  have hlo : ∀ {u v}, u ≤ v → Real.exp (-m.clockTolerance) * (v - u) ≤ A v - A u :=
    fun {u v} huv => by
    have h := mul_le_mul_of_nonneg_left (hrate huv).2 hexp2.le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h
  refine ⟨hle_of (by rw [hstart]; exact hb1), hlt_of (by rw [hstart]; push_cast; exact hb2), ?_, ?_,
    ?_, ?_, ?_⟩
  · have h := hlo ht
    rw [hA0, sub_zero] at h
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hDpos]
    linarith
  · have h := hup ht
    rw [hA0, sub_zero] at h
    rw [le_div_iff₀ hDpos]
    linarith
  · exact Nat.floor_mono (div_le_div_of_nonneg_right (hAmono hst) hDpos.le)
  · have h := hup hst
    have h2 : ((b : ℝ) - runningDeviceBlock f x t₀ s d - 1) * (N / m.rate)
        ≤ Real.exp m.clockTolerance * (t - s) := by
      have e : ((b : ℝ) - runningDeviceBlock f x t₀ s d - 1) * (N / m.rate)
          = (b : ℝ) * (N / m.rate)
            - ((runningDeviceBlock f x t₀ s d : ℝ) + 1) * (N / m.rate) := by ring
      rw [e]
      linarith
    rw [← le_div_iff₀ hDpos] at h2
    linarith
  · intro k hk
    have hAk : A (start (b - k)) = ((b : ℝ) - k) * (N / m.rate) := by
      rw [hstart, Nat.cast_sub hk]
    have hle : start (b - k) ≤ t := hle_of (by
      rw [hAk]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    have h := (hrate hle).2
    rw [hAk] at h
    have h2 : A t - ((b : ℝ) - k) * (N / m.rate) ≤ ((k : ℝ) + 1) * (N / m.rate) := by
      have : A t < ((b : ℝ) + 1) * (N / m.rate) := hb2
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hexp1.le
    linarith

/-- A device that started long enough ago has run many blocks: after `e^κ n D` for blocks of length
`D`, at least `n`. -/
theorem le_runningDeviceBlock {d : Draw H R} (hd : d.Regular f) (x : Option (Fin R)) {t₀ t : Time}
    {n : ℕ} (h : Real.exp m.clockTolerance * (n * (m.devBlockSize x / m.rate)) ≤ t - t₀) :
    n ≤ runningDeviceBlock f x t₀ t d := by
  have hD : (0 : ℝ) < m.devBlockSize x / m.rate :=
    div_pos (by exact_mod_cast m.devBlockSize_pos x) m.rate_pos
  have ht : t₀ ≤ t := by
    have : 0 ≤ Real.exp m.clockTolerance * (n * (m.devBlockSize x / m.rate)) := by positivity
    linarith
  have h1 := (blockIndex_of_trueTime_bounds hd x le_rfl ht).2.2.1
  have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : (n : ℝ) ≤ Real.exp (-m.clockTolerance) * (t - t₀) / (m.devBlockSize x / m.rate) := by
    rw [le_div_iff₀ hD]
    have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-m.clockTolerance)).le
    rw [← mul_assoc, hexp, one_mul] at h3
    exact h3
  have h4 : (n : ℝ) < (runningDeviceBlock f x t₀ t d : ℝ) + 1 := by linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)

/-- The capture block at true time `t`, as a measurable function of the draw that reads only its
clocks. -/
def runningCaptureBlock (f : Member m) (t : Time) (d : Draw H R) : ℕ :=
  ⌊(d.deviceReadingM f none t - d.deviceReadingAtM f none (d.captureAtM f 0))
    / (m.devBlockSize none / m.rate)⌋₊

/-- The playback block of speaker `r` at true time `t`, as a measurable function of the draw that
reads only its clocks. -/
def runningSpeakerBlock (f : Member m) (r : Fin R) (t : Time) (d : Draw H R) : ℕ :=
  ⌊(d.deviceReadingM f (some (m.device r)) t
      - d.deviceReadingAtM f (some (m.device r)) (d.outAtM f r 0))
    / (m.devBlockSize (some (m.device r)) / m.rate)⌋₊

/-- `runningCaptureBlock` is measurable. -/
theorem measurable_runningCaptureBlock (f : Member m) (t : Time) :
    Measurable (runningCaptureBlock (R := R) f t) :=
  Nat.measurable_floor.comp (((measurable_deviceReadingM f none t).sub
    (measurable_deviceReadingAtM f none (measurable_captureAtM f 0))).div_const _)

/-- `runningSpeakerBlock` is measurable. -/
theorem measurable_runningSpeakerBlock (f : Member m) (r : Fin R) (t : Time) :
    Measurable (runningSpeakerBlock f r t) :=
  Nat.measurable_floor.comp (((measurable_deviceReadingM f (some (m.device r)) t).sub
    (measurable_deviceReadingAtM f (some (m.device r)) (measurable_outAtM f r 0))).div_const _)

/-- `runningCaptureBlock` reads only the clocks. -/
theorem runningCaptureBlock_clockDraw (f : Member m) (t : Time) (d : Draw H R) :
    runningCaptureBlock f t (clockDraw (drawClocks d)) = runningCaptureBlock f t d := rfl

/-- `runningSpeakerBlock` reads only the clocks. -/
theorem runningSpeakerBlock_clockDraw (f : Member m) (r : Fin R) (t : Time) (d : Draw H R) :
    runningSpeakerBlock f r t (clockDraw (drawClocks d)) = runningSpeakerBlock f r t d := rfl

/-- On a regular draw `runningCaptureBlock` is the block that is running at `t`. -/
theorem runningCaptureBlock_eq {d : Draw H R} (hd : d.Regular f) (t : Time) :
    runningCaptureBlock f t d = runningDeviceBlock f none (d.captureAt f 0) t d := by
  unfold runningCaptureBlock runningDeviceBlock
  rw [Draw.deviceReadingM_eq hd, Draw.deviceReadingAtM_eq hd, Draw.captureAtM_eq hd]

/-- On a regular draw `runningSpeakerBlock` is the block that is running at `t`. -/
theorem runningSpeakerBlock_eq {d : Draw H R} (hd : d.Regular f) (r : Fin R) (t : Time) :
    runningSpeakerBlock f r t d = runningDeviceBlock f (some (m.device r)) (d.outAt f r 0) t d := by
  unfold runningSpeakerBlock runningDeviceBlock
  rw [Draw.deviceReadingM_eq hd, Draw.deviceReadingAtM_eq hd, Draw.outAtM_eq hd]

end BlockIndex

/-! ## Section 3: capture positions and asked playback origins -/

section TargetError

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- Every true time is the capture time of some position of the source. -/
theorem exists_captured_eq (hw : Devices m f d w) (hd : d.Regular f) (t : Time) :
    ∃ x, w.captured x = t := by
  have hc : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have hC : 0 ≤ Real.exp m.clockTolerance / m.rate := (div_pos (Real.exp_pos _) m.rate_pos).le
  have hlip : LipschitzWith (Real.toNNReal (Real.exp m.clockTolerance / m.rate)) w.captured := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · obtain ⟨h1, h2⟩ := devices_captured_sub_bounds hw hd h
      have h3 : 0 ≤ (y - x) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (by linarith) hc.le
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.2 h)]
      linarith
    · obtain ⟨h1, h2⟩ := devices_captured_sub_bounds hw hd h
      have h3 : 0 ≤ (x - y) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (by linarith) hc.le
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 h)]
      linarith
  set D := |w.captured 0 - t| / (Real.exp (-m.clockTolerance) / m.rate) with hD
  have hD0 : 0 ≤ D := div_nonneg (abs_nonneg _) hc.le
  have hDc : D * (Real.exp (-m.clockTolerance) / m.rate) = |w.captured 0 - t| :=
    div_mul_cancel₀ _ hc.ne'
  refine mem_range_of_exists_le_of_exists_ge hlip.continuous ⟨-D, ?_⟩ ⟨D, ?_⟩
  · have h := (devices_captured_sub_bounds hw hd (show -D ≤ 0 by linarith)).1
    rw [zero_sub, neg_neg, hDc] at h
    linarith [le_abs_self (w.captured 0 - t)]
  · have h := (devices_captured_sub_bounds hw hd hD0).1
    rw [sub_zero, hDc] at h
    linarith [neg_abs_le (w.captured 0 - t)]

/-- Positions are as far apart as their capture times, up to the rate. -/
private theorem abs_sub_le_of_captured (hw : Devices m f d w) (hd : d.Regular f) {x y A : ℝ}
    (h : |w.captured x - w.captured y| ≤ A) : |x - y| ≤ m.rate * Real.exp m.clockTolerance * A := by
  have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add]
    simp
  have key : ∀ {x y : ℝ}, x ≤ y → |w.captured x - w.captured y| ≤ A →
      y - x ≤ m.rate * Real.exp m.clockTolerance * A := fun {x y} hxy h => by
    have h1 := (devices_captured_sub_bounds hw hd hxy).1
    have h2 : (y - x) * (Real.exp (-m.clockTolerance) / m.rate) ≤ A := by
      rw [abs_sub_comm] at h
      linarith [le_abs_self (w.captured y - w.captured x)]
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg m.rate_pos.le (Real.exp_pos m.clockTolerance).le)
    have e : m.rate * Real.exp m.clockTolerance
        * ((y - x) * (Real.exp (-m.clockTolerance) / m.rate)) = y - x := by
      have : m.rate * Real.exp m.clockTolerance
          * ((y - x) * (Real.exp (-m.clockTolerance) / m.rate))
          = (y - x) * (Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance)
            * (m.rate / m.rate) := by ring
      rw [this, hexp, div_self m.rate_pos.ne', mul_one, mul_one]
    linarith
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key hxy h
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key hxy (by rwa [abs_sub_comm])

variable [DecidableEq H] {p : ProtocolParams ℝ} {la : ℕ+}

/-- **The origin that the request of block `b` uses** (`askedOrigin_eq`): when the host of speaker
`r` is asked for block `b`, the ring that it extends by the block is `deviceRing` up to `b`, so its
origin is the pause-gated median `o` of that ring. -/
theorem askedOrigin_eq (hw : Devices m f d w) (r : Fin R) (n : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hn : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).askedNext r = b) {o : ℝ}
    (ho : deviceOrigin? p.devWin
      (gateTol (ToldConfig.ofTold m).rateBound p.devWin ((ToldConfig.ofTold m).outBlockDur r))
      ((ToldConfig.ofTold m).outBlockDur r) (deviceRing (2 * p.devWin)
        (fun b => (w.clock (m.host r)).read ((w.speaker r).asked b)) (w.speaker r).reported b)
        = some o) :
    let st := hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n
    ((deviceOrigin? p.devWin
      (gateTol (ToldConfig.ofTold m).rateBound p.devWin ((ToldConfig.ofTold m).outBlockDur r))
      ((ToldConfig.ofTold m).outBlockDur r) (pushBounded (2 * p.devWin)
        (st.outCount r, (w.clock (w.host r)).read ((w.speaker r).asked b),
          (w.speaker r).reported b - ((((w.speaker r).block b).head?.getD 0 : ℕ)
            - ((st.outCount r * (ToldConfig.ofTold m).outBlock r : ℕ) : ℝ))
              / (ToldConfig.ofTold m).rate) (st.outRing r))).or (st.lastSpkOrigin r)).getD 0
      = o := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  intro st
  obtain ⟨h1, h2⟩ := algo_outRing (p := p) (lookahead := la) hw r n hn
  have hN := m.devBlockSize_pos (some (m.device r))
  have hfirst : ((((w.speaker r).block (b' + 1)).head?.getD 0 : ℕ) : ℝ)
      = (((b' + 1) * (ToldConfig.ofTold m).outBlock r : ℕ) : ℝ) := by
    have hlt : (w.speaker r).first (b' + 1) < (w.speaker r).first (b' + 1 + 1) := by
      rw [hw.speaker_first, hw.speaker_first]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hN
    have hblk : ((w.speaker r).block (b' + 1)).head? = some ((w.speaker r).first (b' + 1)) := by
      unfold PlaybackDevice.block
      rw [List.head?_range', ite_eq_right (by omega)]
    have hout : (ToldConfig.ofTold m).outBlock r = m.devBlockSize (some (m.device r)) :=
      max_eq_right hN
    rw [hblk, hout, ← hw.speaker_first]
    rfl
  have hc : st.outCount r = b' + 1 := h1
  have hr : st.outRing r = _ := h2
  rw [hc, hr, hfirst, sub_self, zero_div, sub_zero]
  have hpush := pushBounded_deviceRing (2 * p.devWin)
    (fun b => (w.clock (w.host r)).read ((w.speaker r).asked b)) (w.speaker r).reported b'
  rw [hpush, hw.host_eq, ho]
  rfl

end TargetError

end Unisono.Solutions.Adaptive
