/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.StreamingDrawLaw
public import Unisono.Spec.Models.StreamingShift
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Solutions.Adaptive.Algorithm

/-!
# Coded MDS-FEC + Multi-Attempt ARQ Delivery Bounds for the Adaptive Algorithm

This module bridges `StreamingWorld.Prior` (all 24 independent draw parts, including host pauses,
link pauses, burst outages, host medium storms, shared AP-frame RF channel storms, storm-gated
burst losses, and independent Bernoulli packet drops) directly to `FastArqBounds.LossModel` and to
the deterministic state machine of `Unisono.Solutions.Adaptive.Algorithm`:

## Sections
1. **`StreamingWorld` → `FastArqBounds.LossModel` Bridge:**
   - `backlog_eq_backlogM` and `add_backlog_mono` on every monotone right-continuous path (no
     `Tame` assumption required).
   - Direct `EpisodeProcess` projections for all six compound-Poisson processes of `Prior`, and
     `streamingLossModel` constructing `FastArqBounds.LossModel` from `Prior.independent`.
   - Exact equivalence `streaming_lost_iff_episodeLoss_or_drop` between `Draw.lost` and
     `EpisodeLoss ∨ dropped = true`.
   - Part-disjoint independence (`indepFun_parts_of_disjoint`) yielding `IndepFun` of `(times, Y)`
     from `Part.dropped` and `iIndepFun` of `Part.dropped` across distinct sequence indices for
     both deterministic and `S_sched`-random (e.g., capture-handover) send schedules.
2. **Multi-Attempt MDS-FEC + `K`-Attempt Spaced ARQ Delivery Bounds in `StreamingWorld`:**
   - Deterministic arrival-delay excess predicates `delayExceeds` (`reaches - s > Δ`) and
     `observedDelayExceeds` (`observed - s > Δ`), with exact physical decomposition.
   - Exact marginal law `measure_redrawn_mem_eq_of_indep` for TX, own-link, and RX redrawn jitters
     at their true random evaluation times, yielding `streaming_single_attempt_delay_tail_le`,
     `streaming_single_attempt_observed_delay_tail_le`, and
     `streaming_single_attempt_delay_tail_le_of_subExp` with **zero** `lossProbability` term.
   - `streaming_fecArq_miss_le_of_irregular`, `streaming_fecArq_deadline_miss_le`,
     `streaming_arq_deadline_miss_le`, and `streaming_fecArq_deadline_miss_le_det`:
     multi-attempt `(k + r, k)` MDS-FEC + `K`-attempt spaced ARQ deadline miss bounds directly in
     `StreamingWorld`, driving independent drops to `p ^ K` (`p ^ (K + r)` for pure drops).
3. **Deterministic Decoding & Epoch-Observation Bridge to `Algorithm.lean`:**
   - `blockFrames_subset_recovered_of_mem_sys`, `blockFrames_subset_recovered_of_card_ge`,
     `mem_broughtBlocks_of_blockFrames_subset`, `codedState_blockFrames_subset_held_of_arrival`,
     and `stepReceived_audio_held_block`: direct delivery, ARQ retransmission, or any `p.fecK`
     distinct MDS symbols of `fecGroup p.fecK cfg.capBlock (b / p.fecK)` decode block `b` into
     both `CodedState.held` and `HostState.held` (`heldAll`) and include `b` in `broughtBlocks`.
   - `effDelayOf_le_of_deadline` and `receiveAudio_records_block`: exact effective-delay recording
     and `lateCount` accounting on `Algorithm.receiveAudio`.
   - `recordRecovered_lateCount`, `recordUnrecovered_lateCount`, `epochStatsOfList_lateCount`,
     `epochStatsOfList_empMissRate_eq_empTailAvg`, `epochStatsOfList_empMissRate_le_indicatorAvg`,
     `chooseEpochLevels_coupledObj_erm_le`, and `chooseEpochLevels_coupledObj_erm_le_of_gridRef`:
     exact bridge from `SpeakerStats` and `Algorithm.chooseEpochLevels` to
     `PolynomialBufferOpt.empTailAvg` and `PolynomialBufferOpt.integral_erm_trueObj_le_of_oneSided`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

/-! ## Section 1 — `StreamingWorld` → `FastArqBounds.LossModel` Bridge -/

section LossModelBridge

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Joint measurability of right-limit evaluation `valueAfter`. -/
theorem measurable_valueAfter : Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

/-- Fast `Measurable` combinator for `backlogM` (avoids `whnf` unfolding `⨆`). -/
theorem measurable_backlogM_comp {α : Type*} [MeasurableSpace α] {x : α → ℝ → ℝ} {t : α → ℝ}
    (hx : Measurable x) (ht : Measurable t) : Measurable fun a => backlogM (x a) (t a) :=
  Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => backlogM q.1 q.2) (f := fun a => (x a, t a))
    measurable_backlogM (hx.prodMk ht)

/-- Fast `Measurable` combinator for `valueAfter`. -/
theorem measurable_valueAfter_comp {α : Type*} [MeasurableSpace α] {x : α → ℝ → ℝ} {t : α → ℝ}
    (hx : Measurable x) (ht : Measurable t) : Measurable fun a => valueAfter (x a) (t a) :=
  Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => valueAfter q.1 q.2) (f := fun a => (x a, t a))
    measurable_valueAfter (hx.prodMk ht)

/-- Measurable departure time `s + backlogM hp s`. -/
def leavesM (hp : Time → ℝ) (s : Time) : Time :=
  s + backlogM hp s

/-- Measurable link-release time `leavesM hp s + backlogM lp (leavesM hp s)`. -/
def releasedM (hp lp : Time → ℝ) (s : Time) : Time :=
  leavesM hp s + backlogM lp (leavesM hp s)

/-- Measurable `redrawn` using `valueAfter`. -/
def redrawnM (count : Time → ℝ) (level : ℤ → ℝ) (t : Time) : ℝ :=
  level ⌊valueAfter count t⌋

theorem measurable_leavesM_comp {α : Type*} [MeasurableSpace α] {hp : α → Time → ℝ} {s : α → Time}
    (hhp : Measurable hp) (hs : Measurable s) : Measurable fun a => leavesM (hp a) (s a) :=
  hs.add (measurable_backlogM_comp hhp hs)

theorem measurable_releasedM_comp {α : Type*} [MeasurableSpace α] {hp lp : α → Time → ℝ}
    {s : α → Time} (hhp : Measurable hp) (hlp : Measurable lp) (hs : Measurable s) :
    Measurable fun a => releasedM (hp a) (lp a) (s a) :=
  (measurable_leavesM_comp hhp hs).add
    (measurable_backlogM_comp hlp (measurable_leavesM_comp hhp hs))

theorem measurable_redrawnM_comp {α : Type*} [MeasurableSpace α] {c : α → Time → ℝ}
    {l : α → ℤ → ℝ} {t : α → Time} (hc : Measurable c) (hl : Measurable l) (ht : Measurable t) :
    Measurable fun a => redrawnM (c a) (l a) (t a) := by
  have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  exact hev.comp (hl.prodMk (Int.measurable_floor.comp (measurable_valueAfter_comp hc ht)))

/-- On any monotone right-continuous path, `GenerativeWorld.backlog` coincides identically with
`FastArqBounds.backlogM` at every time (without requiring `Tame`). -/
theorem backlog_eq_backlogM {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) :
    GenerativeWorld.backlog X t = backlogM X t := by
  by_cases hbdd : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · have his : GenerativeWorld.IsBacklog X t (GenerativeWorld.backlog X t) :=
      isLUB_csSup ⟨0, t, le_rfl, by simp⟩ hbdd
    exact (backlogM_eq hmono hright his).symm
  · have hnbdd : ¬ BddAbove
        (Set.range fun q : {q : ℚ // 0 ≤ q} => X t - X (t - (q : ℚ)) - (q : ℚ)) := by
      rintro ⟨M, hM⟩
      apply hbdd
      refine ⟨M + 1, ?_⟩
      rintro x ⟨s, hst, rfl⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + 1 by linarith)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hst).trans hq1.le
      have hle : X t - X (t - (q : ℚ)) - (q : ℚ) ≤ M := hM ⟨⟨q, hq0⟩, rfl⟩
      have hXm : X (t - (q : ℚ)) ≤ X s := hmono (by linarith)
      linarith
    unfold GenerativeWorld.backlog
    rw [Real.sSup_of_not_bddAbove hbdd, backlogM_eq_iSup hright, Real.iSup_of_not_bddAbove hnbdd]

/-- For every monotone path `X : Time → ℝ`, `t ↦ t + GenerativeWorld.backlog X t` is monotone
(without requiring `Tame`). -/
theorem add_backlog_mono {X : Time → ℝ} (hmono : Monotone X) :
    Monotone (fun t : Time => t + GenerativeWorld.backlog X t) := by
  intro t t' htt'
  have hiff : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
      ↔ BddAbove {x | ∃ s ≤ t', x = X t' - X s - (t' - s)} := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨max (M + (X t' - X t)) (X t' - X t), ?_⟩
      rintro x ⟨s, hst', rfl⟩
      rcases le_total s t with hst | hts
      · have h1 : X t - X s - (t - s) ≤ M := hM ⟨s, hst, rfl⟩
        exact le_trans (by linarith) (le_max_left _ _)
      · have h1 : X t ≤ X s := hmono hts
        exact le_trans (by linarith) (le_max_right _ _)
    · rintro ⟨M', hM'⟩
      refine ⟨M' + (t' - t), ?_⟩
      rintro x ⟨s, hst, rfl⟩
      have h1 : X t' - X s - (t' - s) ≤ M' := hM' ⟨s, hst.trans htt', rfl⟩
      have h2 : X t ≤ X t' := hmono htt'
      linarith
  by_cases hbdd : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · have h1 : GenerativeWorld.IsBacklog X t (GenerativeWorld.backlog X t) :=
      isLUB_csSup ⟨0, t, le_rfl, by simp⟩ hbdd
    have h2 : GenerativeWorld.IsBacklog X t' (GenerativeWorld.backlog X t') :=
      isLUB_csSup ⟨0, t', le_rfl, by simp⟩ (hiff.mp hbdd)
    exact h1.add_le_add hmono h2 htt'
  · have hbdd' : ¬ BddAbove {x | ∃ s ≤ t', x = X t' - X s - (t' - s)} := mt hiff.mpr hbdd
    unfold GenerativeWorld.backlog; dsimp only
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', add_zero, add_zero]
    exact htt'

theorem shaped_leaves_mono {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i : H) : Monotone (d.leaves i) :=
  add_backlog_mono (hd.hostPaused_monotone i)

theorem shaped_released_mono {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) : Monotone (d.released i j) :=
  (add_backlog_mono (hd.linkPaused_monotone i j)).comp (shaped_leaves_mono hd i)

theorem shaped_channelTime_mono {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i : H) : Monotone (d.channelTime f i) :=
  fun _ _ hst => by dsimp only [Draw.channelTime]; linarith [shaped_leaves_mono hd i hst]

/-- Any `StreamingWorld.IsEpisodePath` with nonnegative rate on a probability space is a
`FastArqBounds.EpisodeProcess`. -/
theorem episodeProcess_of_isEpisodePath {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hr : 0 ≤ rate)
    (hX : IsEpisodePath rate μ (fun t ω => X ω t) P) : EpisodeProcess rate μ X P where
  prob := inferInstance
  rate_nonneg := hr
  zero := hX.zero
  monotone := hX.monotone
  rightContinuous := hX.rightContinuous
  increments := hX.increments
  law := hX.law

theorem episodeProcess_outage {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) :
    EpisodeProcess (f.outageRate i j) (f.outageLength i j) (fun ω => (D ω).outage i j) P :=
  letI := hD.prob; episodeProcess_of_isEpisodePath (f.outageRate_nonneg i j) (hD.outage_law i j)

theorem episodeProcess_mediumStorm {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i : H) :
    EpisodeProcess (f.stormRate i) (f.stormLaw i) (fun ω => (D ω).mediumStorm i) P :=
  letI := hD.prob; episodeProcess_of_isEpisodePath (f.stormRate_nonneg i) (hD.mediumStorm_law i)

theorem episodeProcess_channelStorm {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    EpisodeProcess f.channelStormRate f.channelStormLaw (fun ω => (D ω).channelStorm) P :=
  letI := hD.prob; episodeProcess_of_isEpisodePath f.channelStormRate_nonneg hD.channelStorm_law

theorem episodeProcess_stormLoss {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) :
    EpisodeProcess (f.stormLossRate i j) (f.stormLossLaw i j) (fun ω => (D ω).stormLoss i j) P :=
  letI := hD.prob
  episodeProcess_of_isEpisodePath (f.stormLossRate_nonneg i j) (hD.stormLoss_law i j)

theorem episodeProcess_linkPaused {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) :
    EpisodeProcess (f.linkPauseRate i j) (f.linkPauseLength i j)
      (fun ω => (D ω).linkPaused i j) P :=
  letI := hD.prob
  episodeProcess_of_isEpisodePath (f.linkPauseRate_nonneg i j) (hD.linkPaused_law i j)

theorem episodeProcess_hostPaused {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (h : H) :
    EpisodeProcess (f.hostPauseRate h) (f.hostPauseLength h) (fun ω => (D ω).hostPaused h) P :=
  letI := hD.prob
  episodeProcess_of_isEpisodePath (f.hostPauseRate_nonneg h) (hD.hostPaused_law h)

/-- Every individual `Part` of `StreamingWorld.Prior` is a.e.-measurable (without `Countable H`). -/
theorem aemeasurable_part {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (o : Orientation H) (p : Part H R) :
    AEMeasurable (fun ω => (D ω).part o p) P := by
  cases p with
  | split z =>
    have hne : (o z).1.1 ≠ (o z).1.2 := fun h =>
      z.2 (by rw [← (o z).2]; exact Sym2.mk_isDiag_iff.mpr h)
    exact (hD.split_law _ _ hne).aemeasurable
  | offset h => exact HasLaw.aemeasurable (hD.offset_law h)
  | logRate h => exact (hD.logRate_law h).aemeasurable
  | wander h k =>
    exact Unisono.Spec.aemeasurable_path (fun t => (hD.wander_gaussian h k).aemeasurable t)
      fun ω t => (hD.wander_continuous ω h k).continuousWithinAt
  | deviceLogRate x => exact (hD.deviceLogRate_law x).aemeasurable
  | deviceWander x k =>
    exact Unisono.Spec.aemeasurable_path (fun t => (hD.deviceWander_gaussian x k).aemeasurable t)
      fun ω t => (hD.deviceWander_continuous ω x k).continuousWithinAt
  | reportError x =>
    exact Unisono.Spec.aemeasurable_path (fun t => (hD.reportError_gaussian x).aemeasurable t)
      fun ω t => (hD.reportError_continuous ω x).continuousWithinAt
  | deviceJitter x => exact (hD.deviceJitter_law x).aemeasurable
  | jitterCount i j => exact (hD.jitterCount_law i j).aemeasurable_path
  | jitterLevel i j => exact (hD.jitterLevel_law i j).aemeasurable
  | linkPaused i j => exact (hD.linkPaused_law i j).aemeasurable_path
  | outage i j => exact (hD.outage_law i j).aemeasurable_path
  | dropped i j q => exact (hD.dropped_law i j q).aemeasurable
  | hostPaused h => exact (hD.hostPaused_law h).aemeasurable_path
  | reportQuant x => exact (hD.reportQuant_law x).aemeasurable
  | reportOutlier x => exact (hD.reportOutlier_law x).aemeasurable
  | txJitterCount h => exact (hD.txJitterCount_law h).aemeasurable_path
  | txJitterLevel h => exact (hD.txJitterLevel_law h).aemeasurable
  | rxJitterCount h => exact (hD.rxJitterCount_law h).aemeasurable_path
  | rxJitterLevel h => exact (hD.rxJitterLevel_law h).aemeasurable
  | pktJitter i j => exact (hD.pktJitter_law i j).aemeasurable
  | mediumStorm h => exact (hD.mediumStorm_law h).aemeasurable_path
  | stormLoss i j => exact (hD.stormLoss_law i j).aemeasurable_path
  | channelStorm => exact hD.channelStorm_law.aemeasurable_path

/-- General part-disjoint independence under `StreamingWorld.Prior`. -/
theorem indepFun_parts_of_disjoint {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (o : Orientation H)
    {S₁ S₂ : Set (Part H R)} (hdisj : Disjoint S₁ S₂)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ₁ : ((p : S₁) → p.1.Val) → α} {φ₂ : ((p : S₂) → p.1.Val) → β}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    IndepFun (fun ω => φ₁ fun p => (D ω).part o p.1)
      (fun ω => φ₂ fun p => (D ω).part o p.1) P := by
  have _ := hD.prob
  exact (iIndepFun.indepFun_set₀ hdisj (hD.independent o) (aemeasurable_part hD o)).comp hφ₁ hφ₂

/-- The four loss-causing episode paths on directed link `(i, j)`, as `FastArqBounds.LossPaths`. -/
def streamingLossPaths (d : Draw H R) (i j : H) : LossPaths :=
  (d.outage i j, (d.mediumStorm i, d.channelStorm), d.stormLoss i j)

/-- The three message times `(released, leaves, channelTime)` of a packet sent by `i` to `j` at
true time `s`, as `FastArqBounds.MessageTimes`. -/
def streamingMsgTimes {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) :
    MessageTimes :=
  (d.released i j s, d.leaves i s, d.channelTime f i s)

/-- Measurable `MessageTimes` using `backlogM`. -/
def streamingMsgTimesM {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) :
    MessageTimes :=
  (releasedM (d.hostPaused i) (d.linkPaused i j) s, leavesM (d.hostPaused i) s,
    leavesM (d.hostPaused i) s + d.split i m.sender * f.roundTrip i m.sender)

theorem shaped_leaves_eq_M {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i : H) (s : Time) : d.leaves i s = leavesM (d.hostPaused i) s := by
  unfold Draw.leaves leavesM
  rw [backlog_eq_backlogM (hd.hostPaused_monotone i) (hd.hostPaused_right i)]

theorem shaped_released_eq_M {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) (s : Time) :
    d.released i j s = releasedM (d.hostPaused i) (d.linkPaused i j) s := by
  unfold Draw.released releasedM
  rw [shaped_leaves_eq_M hd i s,
    backlog_eq_backlogM (hd.linkPaused_monotone i j) (hd.linkPaused_right i j)]

theorem shaped_streamingMsgTimes_eq_M {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) (s : Time) :
    streamingMsgTimes f d i j s = streamingMsgTimesM f d i j s := by
  unfold streamingMsgTimes streamingMsgTimesM Draw.channelTime
  rw [shaped_released_eq_M hd i j s, shaped_leaves_eq_M hd i s]

/-- **Exact equivalence of `StreamingWorld.Draw.lost` and `FastArqBounds.EpisodeLoss ∨ drop`** on
every shaped draw `d.Shaped f`. -/
theorem streaming_lost_iff_episodeLoss_or_drop {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.lost f i j s q
      ↔ EpisodeLoss (streamingLossPaths d i j) (streamingMsgTimes f d i j s)
          ∨ d.dropped i j q = true := by
  unfold Draw.lost EpisodeLoss streamingLossPaths streamingMsgTimes
  dsimp only
  rw [backlog_eq_backlogM (hd.outage_monotone i j) (hd.outage_right i j),
    backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i),
    backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right,
    backlog_eq_backlogM (hd.stormLoss_monotone i j) (hd.stormLoss_right i j)]
  tauto

theorem streaming_lost_iff_episodeLossM_or_drop {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.lost f i j s q
      ↔ EpisodeLoss (streamingLossPaths d i j) (streamingMsgTimesM f d i j s)
          ∨ d.dropped i j q = true := by
  rw [← shaped_streamingMsgTimes_eq_M hd i j s]
  exact streaming_lost_iff_episodeLoss_or_drop hd i j s q

/-- The four `Part`s driving `streamingLossPaths d i j`. -/
def lossParts (i j : H) : Set (Part H R) :=
  {.outage i j, .mediumStorm i, .channelStorm, .stormLoss i j}

/-- All `Part.dropped i j q` parts for directed link `(i, j)`. -/
def dropParts (i j : H) : Set (Part H R) := Set.range (Part.dropped i j)

/-- The `Part`s of `d` used to compute `streamingMsgTimesM f d i j s` given `s`. -/
def msgTimeParts [DecidableEq H] (m : Told H R) (i j : H) : Set (Part H R) :=
  if h : i = m.sender then {.hostPaused i, .linkPaused i j}
  else {.hostPaused i, .linkPaused i j, .split (pairOf i m.sender h)}

theorem disjoint_lossParts_dropParts (i j : H) :
    Disjoint (lossParts (R := R) i j) (dropParts (R := R) i j) :=
  Set.disjoint_left.mpr fun _ hp ⟨_, hq⟩ => by subst hq; simp [lossParts] at hp

theorem disjoint_msgTimeParts_lossParts [DecidableEq H] (m : Told H R) (i j : H) :
    Disjoint (msgTimeParts m i j) (lossParts (R := R) i j) := by
  rw [Set.disjoint_left]; intro p hp hl; unfold msgTimeParts at hp
  split_ifs at hp <;> simp only [lossParts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hl <;>
    rcases hp with rfl | rfl | rfl <;> rcases hl with h | h | h | h <;> cases h

theorem disjoint_msgTimeParts_dropParts [DecidableEq H] (m : Told H R) (i j : H) :
    Disjoint (msgTimeParts m i j) (dropParts (R := R) i j) := by
  rw [Set.disjoint_left]; rintro p hp ⟨q, rfl⟩; unfold msgTimeParts at hp
  split_ifs at hp <;> simp at hp

theorem aemeasurable_streamingLossPaths {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) :
    AEMeasurable (fun ω => streamingLossPaths (D ω) i j) P :=
  (hD.outage_law i j).aemeasurable_path.prodMk
    (((hD.mediumStorm_law i).aemeasurable_path.prodMk hD.channelStorm_law.aemeasurable_path).prodMk
      (hD.stormLoss_law i j).aemeasurable_path)

theorem indepFun_streamingLoss_outage {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) :
    IndepFun (fun ω => (streamingLossPaths (D ω) i j).1)
      (fun ω => (streamingLossPaths (D ω) i j).2) P := by
  let S₁ : Set (Part H R) := {.outage i j}
  let S₂ : Set (Part H R) := {.mediumStorm i, .channelStorm, .stormLoss i j}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p hp1 hp2 => by
    simp only [S₁, S₂, Set.mem_singleton_iff, Set.mem_insert_iff] at hp1 hp2
    subst hp1; rcases hp2 with h | h | h <;> cases h
  exact indepFun_parts_of_disjoint hD (refOrientation H) hdisj
    (φ₁ := fun x : (p : S₁) → p.1.Val => (x ⟨.outage i j, by simp [S₁]⟩ : Time → ℝ))
    (φ₂ := fun x : (p : S₂) → p.1.Val =>
      (((x ⟨.mediumStorm i, by simp [S₂]⟩ : Time → ℝ),
        (x ⟨.channelStorm, by simp [S₂]⟩ : Time → ℝ)),
        (x ⟨.stormLoss i j, by simp [S₂]⟩ : Time → ℝ)))
    (measurable_pi_apply _)
    (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk (measurable_pi_apply _))

theorem indepFun_streamingLoss_burst {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) :
    IndepFun (fun ω => (streamingLossPaths (D ω) i j).2.1)
      (fun ω => (streamingLossPaths (D ω) i j).2.2) P := by
  let S₁ : Set (Part H R) := {.mediumStorm i, .channelStorm}
  let S₂ : Set (Part H R) := {.stormLoss i j}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p hp1 hp2 => by
    simp only [S₁, S₂, Set.mem_singleton_iff, Set.mem_insert_iff] at hp1 hp2
    subst hp2; rcases hp1 with h | h <;> cases h
  exact indepFun_parts_of_disjoint hD (refOrientation H) hdisj
    (φ₁ := fun x : (p : S₁) → p.1.Val =>
      ((x ⟨.mediumStorm i, by simp [S₁]⟩ : Time → ℝ),
        (x ⟨.channelStorm, by simp [S₁]⟩ : Time → ℝ)))
    (φ₂ := fun x : (p : S₂) → p.1.Val => (x ⟨.stormLoss i j, by simp [S₂]⟩ : Time → ℝ))
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)

theorem indepFun_streamingLoss_storm {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) :
    IndepFun (fun ω => (streamingLossPaths (D ω) i j).2.1.1)
      (fun ω => (streamingLossPaths (D ω) i j).2.1.2) P :=
  (hD.independent (refOrientation H)).indepFun (show Part.mediumStorm (R := R) i ≠ .channelStorm
    from fun h => by cases h)

/-- Two-phase exponential-mixture parameters matching all four loss processes of a `StreamingWorld`
member `f` on directed link `(i, j)`. -/
structure TwoPhaseLinkEpisodes (m : Told H R) (f : Member m) (i j : H) where
  outage : TwoPhaseEpisodes
  outage_valid : outage.Valid
  outage_rate : outage.rate = f.outageRate i j
  outage_law : outage.law = f.outageLength i j
  medium : TwoPhaseEpisodes
  medium_valid : medium.Valid
  medium_rate : medium.rate = f.stormRate i
  medium_law : medium.law = f.stormLaw i
  channel : TwoPhaseEpisodes
  channel_valid : channel.Valid
  channel_rate : channel.rate = f.channelStormRate
  channel_law : channel.law = f.channelStormLaw
  burst : TwoPhaseEpisodes
  burst_valid : burst.Valid
  burst_rate : burst.rate = f.stormLossRate i j
  burst_law : burst.law = f.stormLossLaw i j

/-- **Direct construction of `FastArqBounds.LossModel` from `StreamingWorld.Prior`** for any
directed link `(i, j)`. -/
theorem streamingLossModel {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {i j : H} (spec : TwoPhaseLinkEpisodes m f i j) :
    LossModel spec.outage spec.medium spec.channel spec.burst
      (fun ω => streamingLossPaths (D ω) i j) P where
  outage_valid := spec.outage_valid
  medium_valid := spec.medium_valid
  channel_valid := spec.channel_valid
  burst_valid := spec.burst_valid
  outage := by rw [spec.outage_rate, spec.outage_law]; exact episodeProcess_outage hD i j
  medium := by rw [spec.medium_rate, spec.medium_law]; exact episodeProcess_mediumStorm hD i
  channel := by rw [spec.channel_rate, spec.channel_law]; exact episodeProcess_channelStorm hD
  burst := by rw [spec.burst_rate, spec.burst_law]; exact episodeProcess_stormLoss hD i j
  indep_outage := indepFun_streamingLoss_outage hD i j
  indep_burst := indepFun_streamingLoss_burst hD i j
  indep_storm := indepFun_streamingLoss_storm hD i j

theorem iIndepFun_dropped {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) : iIndepFun (fun q ω => (D ω).dropped i j q) P :=
  (hD.independent (refOrientation H)).precomp (g := Part.dropped i j) fun _ _ h => by injection h

theorem iIndepFun_dropped_comp {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) {ι : Type*} {seq : ι → ℕ} (hseq : Function.Injective seq) :
    iIndepFun (fun x ω => (D ω).dropped i j (seq x)) P :=
  (iIndepFun_dropped hD i j).precomp hseq

theorem measure_dropped_true {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) (q : ℕ) :
    P {ω | (D ω).dropped i j q = true} = ENNReal.ofReal (f.lossProbability i j) := by
  have hlaw := hD.dropped_law i j q
  have hset : {ω | (D ω).dropped i j q = true}
      = (fun ω => (D ω).dropped i j q) ⁻¹' {b : Bool | b = true} := rfl
  have hm : MeasurableSet {b : Bool | b = true} :=
    measurableSet_eq_fun measurable_id measurable_const
  rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm, hlaw.map_eq]
  exact dropLaw_true (f.lossProbability i j)

private def splitPairOfParts [DecidableEq H] (a b : H) (S : Set (Part H R))
    (hS : ∀ h : a ≠ b, Part.split (pairOf a b h) ∈ S) (x : (p : S) → p.1.Val) : ℝ :=
  if h : a = b then 1 / 2
  else
    let v : ℝ := x ⟨.split (pairOf a b h), hS h⟩
    if (refOrientation H (pairOf a b h)).1 = (a, b) then v else 1 - v

private theorem measurable_splitPairOfParts [DecidableEq H] (a b : H) (S : Set (Part H R))
    (hS : ∀ h : a ≠ b, Part.split (pairOf a b h) ∈ S) :
    Measurable (splitPairOfParts a b S hS) := by
  unfold splitPairOfParts
  by_cases h : a = b
  · simp only [dite_eq_left h]; exact measurable_const
  · simp only [dite_eq_right h]
    let p0 : S := ⟨.split (pairOf a b h), hS h⟩
    have hp0 : Measurable fun x : (p : S) → p.1.Val => (x p0 : ℝ) := measurable_pi_apply p0
    by_cases hp : (refOrientation H (pairOf a b h)).1 = (a, b)
    · simp only [ite_eq_left hp]; exact hp0
    · simp only [ite_eq_right hp]; exact measurable_const.sub hp0

private theorem splitPairOfParts_eq [DecidableEq H] (a b : H) (d : Draw H R)
    (hswap : ∀ u v, d.split u v + d.split v u = 1) (S : Set (Part H R))
    (hS : ∀ h : a ≠ b, Part.split (pairOf a b h) ∈ S) :
    splitPairOfParts a b S hS (fun p => d.part (refOrientation H) p.1) = d.split a b := by
  unfold splitPairOfParts
  by_cases h : a = b
  · subst h; simp only [↓reduceDIte]; linarith [hswap a a]
  · simp only [dite_eq_right h]
    rcases refOrientation_pairOf a b h with hp | hp
    · rw [ite_eq_left hp]
      change d.split (refOrientation H (pairOf a b h)).1.1
        (refOrientation H (pairOf a b h)).1.2 = d.split a b
      rw [hp]
    · have hne : (refOrientation H (pairOf a b h)).1 ≠ (a, b) := by
        rw [hp]; intro he; exact h (Prod.ext_iff.mp he).2
      rw [ite_eq_right hne]
      change 1 - d.split (refOrientation H (pairOf a b h)).1.1
        (refOrientation H (pairOf a b h)).1.2 = d.split a b
      rw [hp]; linarith [hswap a b]

private theorem msgTimeParts_countable [DecidableEq H] (m : Told H R) (i j : H) :
    Countable (msgTimeParts m i j) := by
  unfold msgTimeParts; split_ifs
  · exact ((Set.finite_singleton _).insert _).countable.to_subtype
  · exact (((Set.finite_singleton _).insert _).insert _).countable.to_subtype

private def msgTimesOfParts [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    {S_sched : Set (Part H R)} {ι : Type*}
    (sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time)
    (x : (p : (S_sched ∪ msgTimeParts m i j : Set (Part H R))) → p.1.Val) (k : ι) :
    MessageTimes :=
  let hp : Time → ℝ :=
    x ⟨.hostPaused i, Set.mem_union_right _ (by unfold msgTimeParts; split_ifs <;> simp)⟩
  let lp : Time → ℝ :=
    x ⟨.linkPaused i j, Set.mem_union_right _ (by unfold msgTimeParts; split_ifs <;> simp)⟩
  let s : Time := sendTimeOf (fun p => x ⟨p.1, Set.mem_union_left _ p.2⟩) k
  let sp : ℝ := splitPairOfParts i m.sender (S_sched ∪ msgTimeParts m i j)
    (fun h => Set.mem_union_right _ (by unfold msgTimeParts; simp [h])) x
  (releasedM hp lp s, leavesM hp s, leavesM hp s + sp * f.roundTrip i m.sender)

private theorem measurable_msgTimesOfParts [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    {S_sched : Set (Part H R)} {ι : Type*}
    {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time} (hsend : Measurable sendTimeOf) :
    Measurable (msgTimesOfParts f i j sendTimeOf) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold msgTimesOfParts
  let U : Set (Part H R) := S_sched ∪ msgTimeParts m i j
  have hhp : Measurable fun x : (p : U) → p.1.Val =>
      (x ⟨.hostPaused i, Set.mem_union_right _ (by unfold msgTimeParts; split_ifs <;> simp)⟩ :
        Time → ℝ) := measurable_pi_apply _
  have hlp : Measurable fun x : (p : U) → p.1.Val =>
      (x ⟨.linkPaused i j, Set.mem_union_right _ (by unfold msgTimeParts; split_ifs <;> simp)⟩ :
        Time → ℝ) := measurable_pi_apply _
  have hs : Measurable fun x : (p : U) → p.1.Val =>
      sendTimeOf (fun p => x ⟨p.1, Set.mem_union_left _ p.2⟩) k :=
    (measurable_pi_apply k).comp (hsend.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
  have hsp := measurable_splitPairOfParts i m.sender U
    (fun h => Set.mem_union_right _ (by unfold msgTimeParts; simp [h]))
  exact (measurable_releasedM_comp hhp hlp hs).prodMk
    ((measurable_leavesM_comp hhp hs).prodMk
      ((measurable_leavesM_comp hhp hs).add (hsp.mul_const _)))

private theorem msgTimesOfParts_eq [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    {S_sched : Set (Part H R)} {ι : Type*}
    (sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time) (d : Draw H R)
    (hswap : ∀ a b, d.split a b + d.split b a = 1) (k : ι) :
    msgTimesOfParts f i j sendTimeOf (fun p => d.part (refOrientation H) p.1) k
      = streamingMsgTimesM f d i j (sendTimeOf (fun p => d.part (refOrientation H) p.1) k) := by
  dsimp only [msgTimesOfParts, streamingMsgTimesM]
  rw [splitPairOfParts_eq i m.sender d hswap]
  rfl

/-- `streamingMsgTimesM` for any `S_sched`-measurable send schedule (`[Countable S_sched]`) is
a.e.-measurable in `ι → MessageTimes` for arbitrary `ι`. -/
theorem aemeasurable_streamingMsgTimesM_of_parts [DecidableEq H] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H)
    {S_sched : Set (Part H R)} [Countable S_sched] {ι : Type*}
    {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time} (hsend : Measurable sendTimeOf) :
    AEMeasurable (fun ω k =>
      streamingMsgTimesM f (D ω) i j
        (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) k)) P := by
  have _ : Countable ((S_sched ∪ msgTimeParts m i j : Set (Part H R))) :=
    ((Set.countable_coe_iff.mp inferInstance).union
      (Set.countable_coe_iff.mp (msgTimeParts_countable m i j))).to_subtype
  have hpi : AEMeasurable
      (fun ω (p : (S_sched ∪ msgTimeParts m i j : Set (Part H R))) =>
        (D ω).part (refOrientation H) p.1) P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD (refOrientation H) p.1
  exact ((measurable_msgTimesOfParts f i j hsend).comp_aemeasurable hpi).congr
    (ae_of_all _ fun ω => funext fun k =>
      msgTimesOfParts_eq f i j sendTimeOf (D ω) (hD.split_swap ω) k)

/-- For any `S_sched`-measurable send schedule disjoint from `lossParts i j`, the message times are
independent of the four loss episode paths `streamingLossPaths`. -/
theorem indepFun_streamingMsgTimesM_lossPaths_of_parts [DecidableEq H] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H)
    {S_sched : Set (Part H R)} (hdisjS : Disjoint S_sched (lossParts (R := R) i j))
    {ι : Type*} {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time}
    (hsend : Measurable sendTimeOf) :
    IndepFun (fun ω k =>
        streamingMsgTimesM f (D ω) i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) k))
      (fun ω => streamingLossPaths (D ω) i j) P := by
  have hdisj : Disjoint (S_sched ∪ msgTimeParts m i j) (lossParts (R := R) i j) :=
    Set.disjoint_union_left.mpr ⟨hdisjS, disjoint_msgTimeParts_lossParts m i j⟩
  have hφ₂ : Measurable fun x : (p : lossParts (R := R) i j) → p.1.Val =>
      ((x ⟨.outage i j, by simp [lossParts]⟩ : Time → ℝ),
        ((x ⟨.mediumStorm i, by simp [lossParts]⟩ : Time → ℝ),
          (x ⟨.channelStorm, by simp [lossParts]⟩ : Time → ℝ)),
        (x ⟨.stormLoss i j, by simp [lossParts]⟩ : Time → ℝ)) :=
    (measurable_pi_apply _).prodMk
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk (measurable_pi_apply _))
  exact (indepFun_parts_of_disjoint hD (refOrientation H) hdisj
    (measurable_msgTimesOfParts f i j hsend) hφ₂).congr
    (ae_of_all _ fun ω => funext fun k =>
      msgTimesOfParts_eq f i j sendTimeOf (D ω) (hD.split_swap ω) k)
    (ae_of_all _ fun _ => rfl)

/-- For any `S_sched`-measurable send schedule disjoint from `dropParts i j`, the pair
`(times, streamingLossPaths)` is independent of all drop flags `(D ω).dropped i j (seq x)`. -/
theorem indepFun_streamingMsgTimesM_lossPaths_dropped_of_parts [DecidableEq H]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) {S_sched : Set (Part H R)} (hdisjS : Disjoint S_sched (dropParts (R := R) i j))
    {ι : Type*} {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time}
    (hsend : Measurable sendTimeOf) (seq : ι → ℕ) :
    IndepFun (fun ω => (fun k =>
        streamingMsgTimesM f (D ω) i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) k),
        streamingLossPaths (D ω) i j))
      (fun ω k => (D ω).dropped i j (seq k)) P := by
  let S₁ : Set (Part H R) := (S_sched ∪ msgTimeParts m i j) ∪ lossParts (R := R) i j
  have hdisj : Disjoint S₁ (dropParts (R := R) i j) :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨hdisjS, disjoint_msgTimeParts_dropParts m i j⟩,
        disjoint_lossParts_dropParts i j⟩
  have hproj1 : Measurable fun x : (p : S₁) → p.1.Val =>
      fun p : (S_sched ∪ msgTimeParts m i j : Set (Part H R)) => x ⟨p.1, Or.inl p.2⟩ :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hφ₁ : Measurable fun x : (p : S₁) → p.1.Val =>
      (msgTimesOfParts f i j sendTimeOf (fun p => x ⟨p.1, Or.inl p.2⟩),
        ((x ⟨.outage i j, Or.inr (by simp [lossParts])⟩ : Time → ℝ),
          ((x ⟨.mediumStorm i, Or.inr (by simp [lossParts])⟩ : Time → ℝ),
            (x ⟨.channelStorm, Or.inr (by simp [lossParts])⟩ : Time → ℝ)),
          (x ⟨.stormLoss i j, Or.inr (by simp [lossParts])⟩ : Time → ℝ))) :=
    ((measurable_msgTimesOfParts f i j hsend).comp hproj1).prodMk
      ((measurable_pi_apply _).prodMk
        (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk (measurable_pi_apply _)))
  have hφ₂ : Measurable fun x : (p : dropParts (R := R) i j) → p.1.Val =>
      fun k : ι => (x ⟨.dropped i j (seq k), ⟨seq k, rfl⟩⟩ : Bool) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact (indepFun_parts_of_disjoint hD (refOrientation H) hdisj hφ₁ hφ₂).congr
    (ae_of_all _ fun ω => Prod.ext
      (funext fun k => msgTimesOfParts_eq f i j sendTimeOf (D ω) (hD.split_swap ω) k) rfl)
    (ae_of_all _ fun _ => rfl)

theorem aemeasurable_streamingMsgTimesM_det [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) {ι : Type*}
    (sendTime : ι → Time) :
    AEMeasurable (fun ω k => streamingMsgTimesM f (D ω) i j (sendTime k)) P :=
  aemeasurable_streamingMsgTimesM_of_parts hD i j (S_sched := (∅ : Set (Part H R)))
    (sendTimeOf := fun _ => sendTime) measurable_const

theorem indepFun_streamingMsgTimesM_lossPaths_det [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) {ι : Type*}
    (sendTime : ι → Time) :
    IndepFun (fun ω k => streamingMsgTimesM f (D ω) i j (sendTime k))
      (fun ω => streamingLossPaths (D ω) i j) P :=
  indepFun_streamingMsgTimesM_lossPaths_of_parts hD i j (S_sched := (∅ : Set (Part H R)))
    (Set.empty_disjoint _) (sendTimeOf := fun _ => sendTime) measurable_const

theorem indepFun_streamingMsgTimesM_lossPaths_dropped_det [DecidableEq H] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H)
    {ι : Type*} (sendTime : ι → Time) (seq : ι → ℕ) :
    IndepFun (fun ω => (fun k => streamingMsgTimesM f (D ω) i j (sendTime k),
        streamingLossPaths (D ω) i j))
      (fun ω k => (D ω).dropped i j (seq k)) P :=
  indepFun_streamingMsgTimesM_lossPaths_dropped_of_parts hD i j (S_sched := (∅ : Set (Part H R)))
    (Set.empty_disjoint _) (sendTimeOf := fun _ => sendTime) measurable_const seq

end LossModelBridge

/-! ## Section 2 — Multi-Attempt MDS-FEC + `K`-Attempt Spaced ARQ Delivery Bounds -/

section DeliveryBounds

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Deterministic kernel-arrival delay excess event on link `(i, j)`: `d.reaches f i j s q - s > Δ`.
Decomposes into host TX pause, link FIFO pause, coupled host/channel storm backlogs, propagation,
and TX/own/packet/RX jitters — with **zero** `lossProbability` term. -/
def delayExceeds {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) (q : ℕ)
    (Δ : ℝ) : Prop :=
  Δ < d.reaches f i j s q - s

/-- Deterministic userspace-observation delay excess event on link `(i, j)`:
`d.observed f i j s q - s > Δ` (kernel arrival delay plus receiver host-pause backlog). -/
def observedDelayExceeds {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) (q : ℕ)
    (Δ : ℝ) : Prop :=
  Δ < d.observed f i j s q - s

/-- Worst-case own-link jitter scale factor during simultaneous host and channel storms. -/
def maxJitterScale {m : Told H R} (f : Member m) (i j : H) : ℝ :=
  1 + f.stormJitterFactor i j + f.channelJitterFactor i j

theorem maxJitterScale_ge_one {m : Told H R} (f : Member m) (i j : H) :
    1 ≤ maxJitterScale f i j := by
  unfold maxJitterScale; linarith [f.stormJitterFactor_nonneg i j, f.channelJitterFactor_nonneg i j]

theorem maxJitterScale_pos {m : Told H R} (f : Member m) (i j : H) :
    0 < maxJitterScale f i j :=
  lt_of_lt_of_le zero_lt_one (maxJitterScale_ge_one f i j)

/-- Exact physical decomposition of kernel-arrival delay `d.reaches f i j s q - s`. -/
theorem reaches_sub_eq_decomp {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time)
    (q : ℕ) :
    let lv := d.leaves i s
    let rel := d.released i j s
    let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
    let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
    let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
      + (if 0 < chb then f.channelJitterFactor i j else 0)
    d.reaches f i j s q - s
      = GenerativeWorld.backlog (d.hostPaused i) s
        + GenerativeWorld.backlog (d.linkPaused i j) lv
        + f.stormCoupling i j * sb
        + f.channelCoupling i j * chb
        + d.txJitter i lv
        + d.split i j * f.roundTrip i j
        + jScale * d.jitter i j rel
        + d.pktJitter i j q
        + d.rxJitter j (d.arrivesAtRx f i j s q) := by
  unfold Draw.reaches Draw.arrivesAtRx Draw.released Draw.leaves; dsimp only; ring

theorem observed_sub_eq_reaches_add {m : Told H R} (f : Member m) (d : Draw H R) (i j : H)
    (s : Time) (q : ℕ) :
    d.observed f i j s q - s
      = (d.reaches f i j s q - s)
        + GenerativeWorld.backlog (d.hostPaused j) (d.reaches f i j s q) := by
  unfold Draw.observed; ring

theorem shaped_released_sub_le_reaches_sub {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.released i j s - s ≤ d.reaches f i j s q - s := by
  rw [reaches_sub_eq_decomp]
  have hrel : d.released i j s - s = GenerativeWorld.backlog (d.hostPaused i) s
      + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s) := by
    unfold Draw.released Draw.leaves; ring
  rw [hrel]
  have h1 : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
  have h2 : 0 ≤ f.channelCoupling i j *
      GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
  have h3 : 0 ≤ d.txJitter i (d.leaves i s) := hd.txJitterLevel_nonneg i _
  have h4 : 0 ≤ d.split i j * f.roundTrip i j :=
    mul_nonneg (hd.split_mem i j).1.le (f.roundTrip_pos i j).le
  have h5 : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) := by
    refine mul_nonneg ?_ (hd.jitterLevel_nonneg i j _)
    have ha : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0 := by
      split_ifs; exact f.stormJitterFactor_nonneg i j; exact le_rfl
    have hc : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0 := by
      split_ifs; exact f.channelJitterFactor_nonneg i j; exact le_rfl
    linarith
  have h6 : 0 ≤ d.pktJitter i j q := hd.pktJitter_nonneg i j q
  have h7 : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := hd.rxJitterLevel_nonneg j _
  linarith

theorem reaches_sub_le_observed_sub {m : Told H R} (f : Member m) (d : Draw H R) (i j : H)
    (s : Time) (q : ℕ) : d.reaches f i j s q - s ≤ d.observed f i j s q - s := by
  rw [observed_sub_eq_reaches_add]
  linarith [backlog_nonneg (d.hostPaused j) (d.reaches f i j s q)]

/-- **Exact marginal law of a `redrawn` jitter process evaluated at any independent random time.**
Whenever `level` is an i.i.d. `ℤ`-indexed sequence with marginal `μ` and `(count, τ)` is
independent of `level` (with right-continuous `count`), `redrawn count level τ` has exact law `μ`.
-/
theorem measure_redrawn_mem_eq_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {count : Ω → Time → ℝ} {level : Ω → ℤ → ℝ} {τ : Ω → Time}
    (hcount : AEMeasurable count P) (hτ : AEMeasurable τ P)
    (hright : ∀ ω t, ContinuousWithinAt (count ω) (Set.Ici t) t)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P)
    (hind : IndepFun (fun ω => (count ω, τ ω)) level P)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P {ω | redrawn (count ω) (level ω) (τ ω) ∈ A} = μ A := by
  let φ : (Time → ℝ) × Time → ℤ := fun q => ⌊valueAfter q.1 q.2⌋
  have hφ_m : Measurable φ :=
    Measurable.comp (g := Int.floor) (f := fun q : (Time → ℝ) × Time => valueAfter q.1 q.2)
      Int.measurable_floor (measurable_valueAfter_comp measurable_fst measurable_snd)
  let N0 : Ω → ℤ := φ ∘ fun ω => (count ω, τ ω)
  have hN0_eq : ∀ ω, redrawn (count ω) (level ω) (τ ω) = level ω (N0 ω) := fun ω => by
    unfold redrawn; dsimp only [N0, φ, Function.comp_apply]
    rw [valueAfter_eq (hright ω (τ ω))]
  have hN0_aem : AEMeasurable N0 P := hφ_m.comp_aemeasurable (hcount.prodMk hτ)
  have hN0_ind : IndepFun N0 level P := hind.comp hφ_m measurable_id
  generalize N0 = N at hN0_eq hN0_aem hN0_ind
  have hdecomp : {ω | redrawn (count ω) (level ω) (τ ω) ∈ A}
      = ⋃ n : ℤ, (N ⁻¹' {n} ∩ level ⁻¹' ((fun g : ℤ → ℝ => g n) ⁻¹' A)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, hN0_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨N ω, rfl, h⟩, fun ⟨n, hn, hA'⟩ => hn ▸ hA'⟩
  have hdisjN : Pairwise fun m n : ℤ => Disjoint (N ⁻¹' {m}) (N ⁻¹' {n}) := fun m n hmn =>
    Set.disjoint_left.mpr fun ω hm hn =>
      hmn ((Set.mem_singleton_iff.mp hm).symm.trans (Set.mem_singleton_iff.mp hn))
  have hNm : ∀ n : ℤ, NullMeasurableSet (N ⁻¹' {n}) P := fun n =>
    hN0_aem.nullMeasurableSet_preimage (measurableSet_singleton n)
  have hLm : ∀ n : ℤ, NullMeasurableSet (level ⁻¹' ((fun g : ℤ → ℝ => g n) ⁻¹' A)) P := fun n =>
    hlevel.aemeasurable.nullMeasurableSet_preimage (measurable_pi_apply n hA)
  have hterm : ∀ n : ℤ, P (N ⁻¹' {n} ∩ level ⁻¹' ((fun g : ℤ → ℝ => g n) ⁻¹' A))
      = P (N ⁻¹' {n}) * μ A := fun n => by
    rw [hN0_ind.measure_inter_preimage_eq_mul {n} ((fun g : ℤ → ℝ => g n) ⁻¹' A)
      (measurableSet_singleton n) (measurable_pi_apply n hA)]
    congr 1
    rw [← Measure.map_apply_of_aemeasurable hlevel.aemeasurable (measurable_pi_apply n hA),
      hlevel.map_eq, (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) n).measure_preimage
        hA.nullMeasurableSet]
  rw [hdecomp, measure_iUnion₀
    (fun m n hmn => ((hdisjN hmn).mono Set.inter_subset_left Set.inter_subset_left).aedisjoint)
    fun n => (hNm n).inter (hLm n)]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  rw [← measure_iUnion₀ (fun m n hmn => (hdisjN hmn).aedisjoint) hNm]
  have huniv : (⋃ n : ℤ, N ⁻¹' {n}) = Set.univ := by ext ω; simp
  rw [huniv, measure_univ, one_mul]

/-- A backlog evaluated at an independent random time `τ` has the exact same upper tail
as at `0`. -/
theorem measure_backlogM_gt_at_le_zero {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    {P : Measure Ω} (hX : EpisodeProcess rate μ X P) (hXm : AEMeasurable X P)
    {τ : Ω → Time} (hτ : AEMeasurable τ P) (hind : IndepFun τ X P) (B : ℝ) :
    P {ω | B < backlogM (X ω) (τ ω)} ≤ P {ω | B < backlogM (X ω) 0} := by
  have _ := hX.prob
  have hS : MeasurableSet {q : Time × (Time → ℝ) | B < backlogM q.2 q.1} :=
    measurableSet_lt measurable_const (measurable_backlogM_comp measurable_snd measurable_fst)
  refine measure_mem_le_of_indepFun hτ hXm hind hS fun t => le_of_eq ?_
  exact (identDistrib_backlogM hX t 0).measure_mem_eq measurableSet_Ioi

/-- Chernoff tail bound for any `SubExpLaw μ θ M` on `(B, ∞)`. -/
theorem subExpLaw_Ioi_le {μ : Measure ℝ} {θ M : ℝ} (hμ : SubExpLaw μ θ M) (B : ℝ) :
    μ (Set.Ioi B) ≤ ENNReal.ofReal (M * Real.exp (-θ * B)) := by
  have hsub : Set.Ioi B ⊆ {x | ENNReal.ofReal (Real.exp (θ * B))
      ≤ ENNReal.ofReal (Real.exp (θ * x))} := fun _ hx =>
    ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hμ.θ_pos.le))
  have hle : ENNReal.ofReal (Real.exp (θ * B)) * μ (Set.Ioi B) ≤ ENNReal.ofReal M :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ (by fun_prop) _).trans hμ.lintegral_exp_le)
  rw [show μ (Set.Ioi B) = (ENNReal.ofReal (Real.exp (θ * B)))⁻¹
      * (ENNReal.ofReal (Real.exp (θ * B)) * μ (Set.Ioi B)) by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top, one_mul]]
  exact (mul_le_mul_right hle _).trans_eq (by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm, neg_mul])

/-- Per-component delay budget splitting a deadline margin `Δ` across the 8 independent non-loss
disturbance terms in `d.reaches f i j s q - s` (propagation `f.roundTrip i j` is paid
separately). -/
structure DelayBudget where
  hostTx : ℝ
  linkPause : ℝ
  mediumStorm : ℝ
  channelStorm : ℝ
  txJitter : ℝ
  ownJitter : ℝ
  pktJitter : ℝ
  rxJitter : ℝ

def DelayBudget.sum (b : DelayBudget) : ℝ :=
  b.hostTx + b.linkPause + b.mediumStorm + b.channelStorm
    + b.txJitter + b.ownJitter + b.pktJitter + b.rxJitter

structure DelayBudget.Nonneg (b : DelayBudget) : Prop where
  hostTx : 0 ≤ b.hostTx
  linkPause : 0 ≤ b.linkPause
  mediumStorm : 0 ≤ b.mediumStorm
  channelStorm : 0 ≤ b.channelStorm
  txJitter : 0 ≤ b.txJitter
  ownJitter : 0 ≤ b.ownJitter
  pktJitter : 0 ≤ b.pktJitter
  rxJitter : 0 ≤ b.rxJitter

private def arrivesAtRxParts [DecidableEq H] (m : Told H R) (i j : H) : Set (Part H R) :=
  msgTimeParts m i j ∪
    ({.mediumStorm i, .channelStorm, .txJitterCount i, .txJitterLevel i,
      .jitterCount i j, .jitterLevel i j, .pktJitter i j} : Set (Part H R)) ∪
    (if h : i = j then ∅ else {.split (pairOf i j h)})

private theorem arrivesAtRxParts_countable [DecidableEq H] (m : Told H R) (i j : H) :
    Countable (arrivesAtRxParts m i j) := by
  have h1 := Set.countable_coe_iff.mp (msgTimeParts_countable m i j)
  have h2 : ({.mediumStorm i, .channelStorm, .txJitterCount i, .txJitterLevel i,
      .jitterCount i j, .jitterLevel i j, .pktJitter i j} : Set (Part H R)).Countable :=
    (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
      _).countable
  have h3 : (if h : i = j then (∅ : Set (Part H R)) else {.split (pairOf i j h)}).Countable := by
    split_ifs; exact Set.countable_empty; exact Set.countable_singleton _
  exact ((h1.union h2).union h3).to_subtype

private def arrivesAtRxOfParts [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) (x : (p : arrivesAtRxParts m i j) → p.1.Val) : Time :=
  let hp : Time → ℝ := x ⟨.hostPaused i, show _ ∈ arrivesAtRxParts m i j from
    Set.mem_union_left _ (Set.mem_union_left _ (by unfold msgTimeParts; split_ifs <;> simp))⟩
  let lp : Time → ℝ := x ⟨.linkPaused i j, show _ ∈ arrivesAtRxParts m i j from
    Set.mem_union_left _ (Set.mem_union_left _ (by unfold msgTimeParts; split_ifs <;> simp))⟩
  let lv : Time := leavesM hp s
  let rel : Time := releasedM hp lp s
  let spS : ℝ := splitPairOfParts i m.sender (arrivesAtRxParts m i j)
    (fun h => show _ ∈ arrivesAtRxParts m i j from
      Set.mem_union_left _ (Set.mem_union_left _ (by unfold msgTimeParts; simp [h]))) x
  let spIJ : ℝ := splitPairOfParts i j (arrivesAtRxParts m i j)
    (fun h => show _ ∈ arrivesAtRxParts m i j from Set.mem_union_right _ (by simp [h])) x
  let ct : Time := lv + spS * f.roundTrip i m.sender
  let sb : ℝ := backlogM (x ⟨.mediumStorm i, show _ ∈ arrivesAtRxParts m i j from
    Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩) lv
  let chb : ℝ := backlogM (x ⟨.channelStorm, show _ ∈ arrivesAtRxParts m i j from
    Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩) ct
  let jScale : ℝ := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + redrawnM
        (x ⟨.txJitterCount i, show _ ∈ arrivesAtRxParts m i j from
          Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩)
        (x ⟨.txJitterLevel i, show _ ∈ arrivesAtRxParts m i j from
          Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩) lv
    + spIJ * f.roundTrip i j
    + jScale * redrawnM
        (x ⟨.jitterCount i j, show _ ∈ arrivesAtRxParts m i j from
          Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩)
        (x ⟨.jitterLevel i j, show _ ∈ arrivesAtRxParts m i j from
          Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩) rel
    + (x ⟨.pktJitter i j, show _ ∈ arrivesAtRxParts m i j from
        Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : ℕ → ℝ) q

private theorem measurable_arrivesAtRxOfParts [DecidableEq H] {m : Told H R} (f : Member m)
    (i j : H) (s : Time) (q : ℕ) : Measurable (arrivesAtRxOfParts f i j s q) := by
  unfold arrivesAtRxOfParts
  let S := arrivesAtRxParts m i j
  let T := (p : S) → p.1.Val
  have hhp : Measurable fun x : T => (x ⟨.hostPaused i, show _ ∈ S from Set.mem_union_left _
      (Set.mem_union_left _ (by unfold msgTimeParts; split_ifs <;> simp))⟩ : Time → ℝ) :=
    measurable_pi_apply _
  have hlp : Measurable fun x : T => (x ⟨.linkPaused i j, show _ ∈ S from Set.mem_union_left _
      (Set.mem_union_left _ (by unfold msgTimeParts; split_ifs <;> simp))⟩ : Time → ℝ) :=
    measurable_pi_apply _
  have hlv := measurable_leavesM_comp hhp (measurable_const (a := s))
  have hrel := measurable_releasedM_comp hhp hlp (measurable_const (a := s))
  have hspS := measurable_splitPairOfParts i m.sender S
    (fun h => show _ ∈ S from Set.mem_union_left _
      (Set.mem_union_left _ (by unfold msgTimeParts; simp [h])))
  have hspIJ := measurable_splitPairOfParts i j S
    (fun h => show _ ∈ S from Set.mem_union_right _ (by simp [h]))
  have hct := hlv.add (hspS.mul_const (f.roundTrip i m.sender))
  have hsb := measurable_backlogM_comp (measurable_pi_apply (⟨.mediumStorm i,
    show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : S)) hlv
  have hchb := measurable_backlogM_comp (measurable_pi_apply (⟨.channelStorm,
    show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : S)) hct
  have hjS : Measurable fun x : T =>
      (1 : ℝ) + (if 0 < backlogM (x ⟨.mediumStorm i, show _ ∈ S from Set.mem_union_left _
          (Set.mem_union_right _ (by simp))⟩) (leavesM _ s) then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (x ⟨.channelStorm, show _ ∈ S from Set.mem_union_left _
          (Set.mem_union_right _ (by simp))⟩) _ then f.channelJitterFactor i j else 0) :=
    ((measurable_const (a := (1 : ℝ))).add
      (Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hsb)
        (measurable_const (a := f.stormJitterFactor i j))
        (measurable_const (a := (0 : ℝ))))).add
      (Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hchb)
        (measurable_const (a := f.channelJitterFactor i j))
        (measurable_const (a := (0 : ℝ))))
  have htx := measurable_redrawnM_comp
    (measurable_pi_apply (⟨.txJitterCount i,
      show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : S))
    (measurable_pi_apply (⟨.txJitterLevel i,
      show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : S))
    hlv
  have hjit := measurable_redrawnM_comp
    (measurable_pi_apply (⟨.jitterCount i j,
      show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : S))
    (measurable_pi_apply (⟨.jitterLevel i j,
      show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : S))
    hrel
  have hpkt : Measurable fun x : T => (x ⟨.pktJitter i j,
      show _ ∈ S from Set.mem_union_left _ (Set.mem_union_right _ (by simp))⟩ : ℕ → ℝ) q :=
    (measurable_pi_apply q).comp (measurable_pi_apply _)
  exact (((((hrel.add (hsb.const_mul _)).add (hchb.const_mul _)).add htx).add
    (hspIJ.mul_const _)).add (hjS.mul hjit)).add hpkt

private theorem arrivesAtRxOfParts_eq [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (s : Time) (q : ℕ) {d : Draw H R} (hd : d.Shaped f) :
    arrivesAtRxOfParts f i j s q (fun p => d.part (refOrientation H) p.1)
      = d.arrivesAtRx f i j s q := by
  dsimp only [arrivesAtRxOfParts, Draw.arrivesAtRx, Draw.channelTime, Draw.txJitter, Draw.jitter,
    redrawn, redrawnM]
  rw [splitPairOfParts_eq i m.sender d hd.split_swap, splitPairOfParts_eq i j d hd.split_swap]
  dsimp only [Draw.part]
  simp only [← shaped_leaves_eq_M hd i s, ← shaped_released_eq_M hd i j s,
    backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i),
    backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right,
    valueAfter_eq (hd.txJitterCount_right i _), valueAfter_eq (hd.jitterCount_right i j _)]

/-- **Single-attempt kernel-arrival delay tail bound (`streaming_single_attempt_delay_tail_le`):**
union bound over the 8 independent non-loss disturbance components of `d.reaches f i j s q - s`,
using the exact marginal laws at the true random evaluation times — with **zero**
`lossProbability` term. -/
theorem streaming_single_attempt_delay_tail_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) (s : Time) (q : ℕ)
    {Δ : ℝ} (b : DelayBudget) (hb : b.Nonneg) (hsum : b.sum + f.roundTrip i j ≤ Δ) :
    P {ω | delayExceeds f (D ω) i j s q Δ}
      ≤ P {ω | b.hostTx < backlogM ((D ω).hostPaused i) 0}
        + P {ω | b.linkPause < backlogM ((D ω).linkPaused i j) 0}
        + (if 0 < f.stormCoupling i j then
            P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0}
          else 0)
        + (if 0 < f.channelCoupling i j then
            P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0}
          else 0)
        + (f.txJitterLaw i) (Set.Ioi b.txJitter)
        + (f.jitterLaw i j) (Set.Ioi (b.ownJitter / maxJitterScale f i j))
        + (f.pktJitterLaw i j) (Set.Ioi b.pktJitter)
        + (f.rxJitterLaw j) (Set.Ioi b.rxJitter) := by
  have _ := hD.prob
  have _ := f.txJitterLaw_prob i
  have _ := f.jitterLaw_prob i j
  have _ := f.pktJitterLaw_prob i j
  have _ := f.rxJitterLaw_prob j
  let o := refOrientation H
  let E₁ : Set Ω := {ω | b.hostTx < backlogM ((D ω).hostPaused i) s}
  let E₂ : Set Ω := {ω | b.linkPause < backlogM ((D ω).linkPaused i j) ((D ω).leaves i s)}
  let E₃ : Set Ω :=
    {ω | b.mediumStorm < f.stormCoupling i j * backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
  let E₄ : Set Ω :=
    {ω | b.channelStorm
      < f.channelCoupling i j * backlogM (D ω).channelStorm ((D ω).channelTime f i s)}
  let E₅ : Set Ω := {ω | b.txJitter < (D ω).txJitter i ((D ω).leaves i s)}
  let E₆ : Set Ω :=
    {ω | b.ownJitter / maxJitterScale f i j < (D ω).jitter i j ((D ω).released i j s)}
  let E₇ : Set Ω := {ω | b.pktJitter < (D ω).pktJitter i j q}
  let E₈ : Set Ω := {ω | b.rxJitter < (D ω).rxJitter j ((D ω).arrivesAtRx f i j s q)}
  have hcover : {ω | delayExceeds f (D ω) i j s q Δ}
      ⊆ ((((((E₁ ∪ E₂) ∪ E₃) ∪ E₄) ∪ E₅) ∪ E₆) ∪ E₇) ∪ E₈ := by
    intro ω hω
    change Δ < (D ω).reaches f i j s q - s at hω
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, E₃, E₄, E₅, E₆, E₇, E₈, Set.mem_ofPred_eq,
      not_lt] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    have hd := hD.shaped ω
    have hdec := reaches_sub_eq_decomp f (D ω) i j s q
    dsimp only at hdec
    rw [backlog_eq_backlogM (hd.hostPaused_monotone i) (hd.hostPaused_right i),
      backlog_eq_backlogM (hd.linkPaused_monotone i j) (hd.linkPaused_right i j),
      backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i),
      backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right] at hdec
    have hsp : (D ω).split i j * f.roundTrip i j ≤ f.roundTrip i j := by
      nlinarith [(hd.split_mem i j).2, f.roundTrip_pos i j]
    have hjS_le : 1 + (if 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
          then f.channelJitterFactor i j else 0) ≤ maxJitterScale f i j := by
      unfold maxJitterScale
      have ha : (if 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)
          then f.stormJitterFactor i j else 0) ≤ f.stormJitterFactor i j := by
        split_ifs; exact le_rfl; exact f.stormJitterFactor_nonneg i j
      have hc : (if 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
          then f.channelJitterFactor i j else 0) ≤ f.channelJitterFactor i j := by
        split_ifs; exact le_rfl; exact f.channelJitterFactor_nonneg i j
      linarith
    have hjit_le : (1 + (if 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
          then f.channelJitterFactor i j else 0)) * (D ω).jitter i j ((D ω).released i j s)
        ≤ b.ownJitter := by
      have hsc := maxJitterScale_pos f i j
      have hmul : maxJitterScale f i j * (D ω).jitter i j ((D ω).released i j s) ≤ b.ownJitter := by
        have := mul_le_mul_of_nonneg_left h6 hsc.le; rwa [mul_div_cancel₀ _ hsc.ne'] at this
      exact (mul_le_mul_of_nonneg_right hjS_le (hd.jitterLevel_nonneg i j _)).trans hmul
    unfold DelayBudget.sum at hsum
    linarith
  have hlv_aem : AEMeasurable (fun ω => (D ω).leaves i s) P :=
    (measurable_leavesM_comp measurable_id (measurable_const (a := s))).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path |>.congr
        (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
  have hrel_aem : AEMeasurable (fun ω => (D ω).released i j s) P :=
    (measurable_releasedM_comp measurable_fst measurable_snd
      (measurable_const (a := s))).comp_aemeasurable
      ((hD.hostPaused_law i).aemeasurable_path.prodMk
        (hD.linkPaused_law i j).aemeasurable_path) |>.congr
        (ae_of_all _ fun ω => (shaped_released_eq_M (hD.shaped ω) i j s).symm)
  have hct_aem : AEMeasurable (fun ω => (D ω).channelTime f i s) P := by
    have hsp : AEMeasurable (fun ω => (D ω).split i m.sender) P := by
      by_cases h : i = m.sender
      · have hc : (fun ω => (D ω).split i m.sender) = fun _ => 1 / 2 := funext fun ω => by
          rw [h]; linarith [hD.split_swap ω m.sender m.sender]
        rw [hc]; exact aemeasurable_const
      · exact (hD.split_law i m.sender h).aemeasurable
    exact hlv_aem.add (hsp.mul_const _)
  have harr_aem : AEMeasurable (fun ω => (D ω).arrivesAtRx f i j s q) P := by
    have _ := arrivesAtRxParts_countable m i j
    have hpi : AEMeasurable (fun ω (p : arrivesAtRxParts m i j) => (D ω).part o p.1) P :=
      aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1
    exact ((measurable_arrivesAtRxOfParts f i j s q).comp_aemeasurable hpi).congr
      (ae_of_all _ fun ω => arrivesAtRxOfParts_eq f i j s q (hD.shaped ω))
  have hE1 : P E₁ ≤ P {ω | b.hostTx < backlogM ((D ω).hostPaused i) 0} :=
    le_of_eq ((identDistrib_backlogM (episodeProcess_hostPaused hD i) s 0).measure_mem_eq
      measurableSet_Ioi)
  have hE2 : P E₂ ≤ P {ω | b.linkPause < backlogM ((D ω).linkPaused i j) 0} := by
    have hind : IndepFun (fun ω => (D ω).leaves i s) (fun ω => (D ω).linkPaused i j) P :=
      (indepFun_parts_of_disjoint hD o (by simp :
        Disjoint ({Part.hostPaused (R := R) i} : Set (Part H R)) {.linkPaused i j})
        (φ₁ := fun x => leavesM (x ⟨.hostPaused i, by simp⟩) s)
        (φ₂ := fun x => (x ⟨.linkPaused i j, by simp⟩ : Time → ℝ))
        (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
        (ae_of_all _ fun _ => rfl)
    exact measure_backlogM_gt_at_le_zero (episodeProcess_linkPaused hD i j)
      (hD.linkPaused_law i j).aemeasurable_path hlv_aem hind b.linkPause
  have hE3 : P E₃ ≤ (if 0 < f.stormCoupling i j then
      P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0} else 0) := by
    split_ifs with hc
    · have hind : IndepFun (fun ω => (D ω).leaves i s) (fun ω => (D ω).mediumStorm i) P :=
        (indepFun_parts_of_disjoint hD o (by simp :
          Disjoint ({Part.hostPaused (R := R) i} : Set (Part H R)) {.mediumStorm i})
          (φ₁ := fun x => leavesM (x ⟨.hostPaused i, by simp⟩) s)
          (φ₂ := fun x => (x ⟨.mediumStorm i, by simp⟩ : Time → ℝ))
          (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)
          (measurable_pi_apply _)).congr
          (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
          (ae_of_all _ fun _ => rfl)
      have heq : E₃ = {ω | b.mediumStorm / f.stormCoupling i j
          < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)} := by
        ext ω; simp only [E₃, Set.mem_ofPred_eq, div_lt_iff₀' hc]
      rw [heq]
      exact measure_backlogM_gt_at_le_zero (episodeProcess_mediumStorm hD i)
        (hD.mediumStorm_law i).aemeasurable_path hlv_aem hind _
    · have h0 : f.stormCoupling i j = 0 := le_antisymm (not_lt.mp hc) (f.stormCoupling_nonneg i j)
      have hempty : E₃ = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
        change b.mediumStorm < f.stormCoupling i j * _ at hω
        rw [h0, zero_mul] at hω; linarith [hb.mediumStorm]
      rw [hempty, measure_empty]
  have hE4 : P E₄ ≤ (if 0 < f.channelCoupling i j then
      P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0} else 0) := by
    split_ifs with hc
    · have hind : IndepFun (fun ω => (D ω).channelTime f i s) (fun ω => (D ω).channelStorm) P := by
        have hdisj : Disjoint (msgTimeParts m i j)
            ({Part.channelStorm (H := H) (R := R)} : Set (Part H R)) := by
          rw [Set.disjoint_singleton_right]; unfold msgTimeParts; split_ifs <;> simp
        have hhpM : Measurable fun x : (p : msgTimeParts m i j) → p.1.Val =>
            (x ⟨.hostPaused i, by unfold msgTimeParts; split_ifs <;> simp⟩ : Time → ℝ) :=
          measurable_pi_apply _
        have hlvM := measurable_leavesM_comp hhpM (measurable_const (a := s))
        have hspM := measurable_splitPairOfParts i m.sender (msgTimeParts m i j)
          (fun h => by unfold msgTimeParts; simp [h])
        refine (indepFun_parts_of_disjoint hD o hdisj
          (φ₁ := fun x => leavesM (x ⟨.hostPaused i, by unfold msgTimeParts; split_ifs <;> simp⟩) s
            + splitPairOfParts i m.sender (msgTimeParts m i j)
                (fun h => by unfold msgTimeParts; simp [h]) x * f.roundTrip i m.sender)
          (φ₂ := fun x => (x ⟨.channelStorm, by simp⟩ : Time → ℝ))
          (hlvM.add (hspM.mul_const _)) (measurable_pi_apply _)).congr (ae_of_all _ fun ω => ?_)
          (ae_of_all _ fun _ => rfl)
        dsimp only [o, Draw.channelTime]
        rw [splitPairOfParts_eq i m.sender (D ω) (hD.split_swap ω)]
        dsimp only [Draw.part]; rw [← shaped_leaves_eq_M (hD.shaped ω) i s]
      have heq : E₄ = {ω | b.channelStorm / f.channelCoupling i j
          < backlogM (D ω).channelStorm ((D ω).channelTime f i s)} := by
        ext ω; simp only [E₄, Set.mem_ofPred_eq, div_lt_iff₀' hc]
      rw [heq]
      exact measure_backlogM_gt_at_le_zero (episodeProcess_channelStorm hD)
        hD.channelStorm_law.aemeasurable_path hct_aem hind _
    · have h0 : f.channelCoupling i j = 0 :=
        le_antisymm (not_lt.mp hc) (f.channelCoupling_nonneg i j)
      have hempty : E₄ = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
        change b.channelStorm < f.channelCoupling i j * _ at hω
        rw [h0, zero_mul] at hω; linarith [hb.channelStorm]
      rw [hempty, measure_empty]
  have hE5 : P E₅ = (f.txJitterLaw i) (Set.Ioi b.txJitter) := by
    let S₁ : Set (Part H R) := {.txJitterCount i, .hostPaused i}
    have hdisj : Disjoint S₁ ({Part.txJitterLevel i} : Set (Part H R)) := by
      rw [Set.disjoint_singleton_right]; simp [S₁]
    have hind : IndepFun (fun ω => ((D ω).txJitterCount i, (D ω).leaves i s))
        (fun ω => (D ω).txJitterLevel i) P :=
      (indepFun_parts_of_disjoint hD o hdisj
        (φ₁ := fun x : (p : S₁) → p.1.Val =>
          ((x ⟨.txJitterCount i, by simp [S₁]⟩ : Time → ℝ),
            leavesM (x ⟨.hostPaused i, by simp [S₁]⟩) s))
        (φ₂ := fun x : (p : ({Part.txJitterLevel i} : Set (Part H R))) → p.1.Val =>
          (x ⟨.txJitterLevel i, by simp⟩ : ℤ → ℝ))
        ((measurable_pi_apply _).prodMk
          (measurable_leavesM_comp (measurable_pi_apply _) measurable_const))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
        (ae_of_all _ fun _ => rfl)
    exact measure_redrawn_mem_eq_of_indep (hD.txJitterCount_law i).aemeasurable_path hlv_aem
      (fun ω t => (hD.shaped ω).txJitterCount_right i t) (hD.txJitterLevel_law i) hind
      measurableSet_Ioi
  have hE6 : P E₆ = (f.jitterLaw i j) (Set.Ioi (b.ownJitter / maxJitterScale f i j)) := by
    let S₁ : Set (Part H R) := {.jitterCount i j, .hostPaused i, .linkPaused i j}
    have hdisj : Disjoint S₁ ({Part.jitterLevel i j} : Set (Part H R)) := by
      rw [Set.disjoint_singleton_right]; simp [S₁]
    have hind : IndepFun (fun ω => ((D ω).jitterCount i j, (D ω).released i j s))
        (fun ω => (D ω).jitterLevel i j) P :=
      (indepFun_parts_of_disjoint hD o hdisj
        (φ₁ := fun x : (p : S₁) → p.1.Val =>
          ((x ⟨.jitterCount i j, by simp [S₁]⟩ : Time → ℝ),
            releasedM (x ⟨.hostPaused i, by simp [S₁]⟩) (x ⟨.linkPaused i j, by simp [S₁]⟩) s))
        (φ₂ := fun x : (p : ({Part.jitterLevel i j} : Set (Part H R))) → p.1.Val =>
          (x ⟨.jitterLevel i j, by simp⟩ : ℤ → ℝ))
        ((measurable_pi_apply _).prodMk
          (measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
            measurable_const))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (shaped_released_eq_M (hD.shaped ω) i j s).symm)
        (ae_of_all _ fun _ => rfl)
    exact measure_redrawn_mem_eq_of_indep (hD.jitterCount_law i j).aemeasurable_path hrel_aem
      (fun ω t => (hD.shaped ω).jitterCount_right i j t) (hD.jitterLevel_law i j) hind
      measurableSet_Ioi
  have hE7 : P E₇ = (f.pktJitterLaw i j) (Set.Ioi b.pktJitter) := by
    have hlaw := hD.pktJitter_law i j
    change P ((fun ω => (D ω).pktJitter i j) ⁻¹'
      ((fun g : ℕ → ℝ => g q) ⁻¹' Set.Ioi b.pktJitter)) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurable_pi_apply q measurableSet_Ioi), hlaw.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw i j) q).measure_preimage
        measurableSet_Ioi.nullMeasurableSet]
  have hE8 : P E₈ = (f.rxJitterLaw j) (Set.Ioi b.rxJitter) := by
    let S₁ : Set (Part H R) := insert (.rxJitterCount j) (arrivesAtRxParts m i j)
    have hdisj : Disjoint S₁ ({Part.rxJitterLevel j} : Set (Part H R)) := by
      rw [Set.disjoint_singleton_right]
      intro hmem; simp only [S₁, arrivesAtRxParts, Set.mem_insert_iff, Set.mem_union] at hmem
      rcases hmem with h | (h | h) | h
      · cases h
      · unfold msgTimeParts at h; split_ifs at h <;> simp at h
      · simp at h
      · split_ifs at h <;> simp at h
    have hφ₁m : Measurable fun x : (p : S₁) → p.1.Val =>
        ((x ⟨.rxJitterCount j, Set.mem_insert _ _⟩ : Time → ℝ),
          arrivesAtRxOfParts f i j s q (fun p => x ⟨p.1, Set.mem_insert_of_mem _ p.2⟩)) :=
      (measurable_pi_apply (a := (⟨.rxJitterCount j, Set.mem_insert _ _⟩ : S₁))).prodMk
        ((measurable_arrivesAtRxOfParts f i j s q).comp
          (measurable_pi_iff.mpr fun p =>
            measurable_pi_apply (a := (⟨p.1, Set.mem_insert_of_mem _ p.2⟩ : S₁))))
    have hind : IndepFun (fun ω => ((D ω).rxJitterCount j, (D ω).arrivesAtRx f i j s q))
        (fun ω => (D ω).rxJitterLevel j) P :=
      (indepFun_parts_of_disjoint hD o hdisj hφ₁m
        (φ₂ := fun x : (p : ({Part.rxJitterLevel j} : Set (Part H R))) → p.1.Val =>
          (x ⟨.rxJitterLevel j, by simp⟩ : ℤ → ℝ))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (arrivesAtRxOfParts_eq f i j s q (hD.shaped ω)))
        (ae_of_all _ fun _ => rfl)
    exact measure_redrawn_mem_eq_of_indep (hD.rxJitterCount_law j).aemeasurable_path harr_aem
      (fun ω t => (hD.shaped ω).rxJitterCount_right j t) (hD.rxJitterLevel_law j) hind
      measurableSet_Ioi
  calc P {ω | delayExceeds f (D ω) i j s q Δ}
      ≤ P (((((((E₁ ∪ E₂) ∪ E₃) ∪ E₄) ∪ E₅) ∪ E₆) ∪ E₇) ∪ E₈) := measure_mono hcover
    _ ≤ P E₁ + P E₂ + P E₃ + P E₄ + P E₅ + P E₆ + P E₇ + P E₈ := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ _ := by rw [hE5, hE6, hE7, hE8]; gcongr

/-- **Single-attempt userspace-observation delay tail bound** (`i ≠ j`): adds the independent
receiver host-pause backlog tail `P(b_hostRx < backlogM (hostPaused j) 0)` — still with **zero**
`lossProbability` term. -/
theorem streaming_single_attempt_observed_delay_tail_le [DecidableEq H] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (hij : i ≠ j) (s : Time) (q : ℕ) {Δ b_hostRx : ℝ} (b : DelayBudget) (hb : b.Nonneg)
    (hsum : b.sum + b_hostRx + f.roundTrip i j ≤ Δ) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ}
      ≤ P {ω | b.hostTx < backlogM ((D ω).hostPaused i) 0}
        + P {ω | b.linkPause < backlogM ((D ω).linkPaused i j) 0}
        + (if 0 < f.stormCoupling i j then
            P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0}
          else 0)
        + (if 0 < f.channelCoupling i j then
            P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0}
          else 0)
        + (f.txJitterLaw i) (Set.Ioi b.txJitter)
        + (f.jitterLaw i j) (Set.Ioi (b.ownJitter / maxJitterScale f i j))
        + (f.pktJitterLaw i j) (Set.Ioi b.pktJitter)
        + (f.rxJitterLaw j) (Set.Ioi b.rxJitter)
        + P {ω | b_hostRx < backlogM ((D ω).hostPaused j) 0} := by
  have _ := hD.prob
  let o := refOrientation H
  have hcover : {ω | observedDelayExceeds f (D ω) i j s q Δ}
      ⊆ {ω | delayExceeds f (D ω) i j s q (b.sum + f.roundTrip i j)}
        ∪ {ω | b_hostRx < backlogM ((D ω).hostPaused j) ((D ω).reaches f i j s q)} := by
    intro ω hω
    change Δ < (D ω).observed f i j s q - s at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, delayExceeds, not_lt] at hnot
    have hdec := observed_sub_eq_reaches_add f (D ω) i j s q
    rw [backlog_eq_backlogM ((hD.shaped ω).hostPaused_monotone j)
      ((hD.shaped ω).hostPaused_right j)] at hdec
    linarith [hnot.1, hnot.2]
  let S_rch : Set (Part H R) :=
    insert (.rxJitterCount j) (insert (.rxJitterLevel j) (arrivesAtRxParts m i j))
  have _ : Countable S_rch :=
    (((Set.countable_coe_iff.mp (arrivesAtRxParts_countable m i j)).insert _).insert _).to_subtype
  have hdisj : Disjoint S_rch ({Part.hostPaused (R := R) j} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]
    intro hmem; simp only [S_rch, arrivesAtRxParts, Set.mem_insert_iff, Set.mem_union] at hmem
    rcases hmem with h | h | (h | h) | h
    · cases h
    · cases h
    · unfold msgTimeParts at h
      split_ifs at h <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      · rcases h with h | h
        · injection h with hij'; exact hij hij'.symm
        · cases h
      · rcases h with h | h | h
        · injection h with hij'; exact hij hij'.symm
        · cases h
        · cases h
    · simp at h
    · split_ifs at h <;> simp at h
  let reachesOf : ((p : S_rch) → p.1.Val) → Time := fun x =>
    let arr := arrivesAtRxOfParts f i j s q
      (fun p => x ⟨p.1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ p.2)⟩)
    arr + redrawnM (x ⟨.rxJitterCount j, Set.mem_insert _ _⟩)
      (x ⟨.rxJitterLevel j, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩) arr
  have hreachesOf_m : Measurable reachesOf := by
    unfold reachesOf
    have hsub : Measurable fun (x : (p : S_rch) → p.1.Val) (p : arrivesAtRxParts m i j) =>
        x ⟨p.1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ p.2)⟩ :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have harr := (measurable_arrivesAtRxOfParts f i j s q).comp hsub
    have hc : Measurable fun x : (p : S_rch) → p.1.Val =>
        (x ⟨.rxJitterCount j, Set.mem_insert _ _⟩ : Time → ℝ) := measurable_pi_apply _
    have hl : Measurable fun x : (p : S_rch) → p.1.Val =>
        (x ⟨.rxJitterLevel j, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩ : ℤ → ℝ) :=
      measurable_pi_apply _
    exact harr.add (measurable_redrawnM_comp hc hl harr)
  have hreachesOf_eq : ∀ ω,
      reachesOf (fun p => (D ω).part o p.1) = (D ω).reaches f i j s q := fun ω => by
    unfold reachesOf Draw.reaches Draw.rxJitter redrawn redrawnM
    rw [arrivesAtRxOfParts_eq f i j s q (hD.shaped ω)]
    dsimp only [Draw.part]
    rw [valueAfter_eq ((hD.shaped ω).rxJitterCount_right j _)]
  have hrch_aem : AEMeasurable (fun ω => (D ω).reaches f i j s q) P :=
    (hreachesOf_m.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1)).congr
      (ae_of_all _ hreachesOf_eq)
  have hrch_ind : IndepFun (fun ω => (D ω).reaches f i j s q) (fun ω => (D ω).hostPaused j) P :=
    (indepFun_parts_of_disjoint hD o hdisj hreachesOf_m
      (φ₂ := fun x : (p : ({Part.hostPaused (R := R) j} : Set (Part H R))) → p.1.Val =>
        (x ⟨.hostPaused j, by simp⟩ : Time → ℝ)) (measurable_pi_apply _)).congr
      (ae_of_all _ hreachesOf_eq) (ae_of_all _ fun _ => rfl)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add (streaming_single_attempt_delay_tail_le hD i j s q b hb le_rfl)
    (measure_backlogM_gt_at_le_zero (episodeProcess_hostPaused hD j)
      (hD.hostPaused_law j).aemeasurable_path hrch_aem hrch_ind b_hostRx)

/-- **Closed-form Cramér–Lundberg + sub-exponential single-attempt delay tail bound** with **zero**
`lossProbability` term. -/
theorem streaming_single_attempt_delay_tail_le_of_subExp [DecidableEq H] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H)
    (s : Time) (q : ℕ) {Δ : ℝ} (b : DelayBudget) (hb : b.Nonneg)
    (hsum : b.sum + f.roundTrip i j ≤ Δ)
    {θ_hi M_hi θ_lp M_lp θ_st M_st θ_ch M_ch θ_tx M_tx θ_own M_own θ_pkt M_pkt θ_rx M_rx : ℝ}
    (hhi : SubExpLaw (f.hostPauseLength i) θ_hi M_hi)
    (hhi_s : f.hostPauseRate i * (M_hi - 1) ≤ θ_hi)
    (hlp : SubExpLaw (f.linkPauseLength i j) θ_lp M_lp)
    (hlp_s : f.linkPauseRate i j * (M_lp - 1) ≤ θ_lp)
    (hst : SubExpLaw (f.stormLaw i) θ_st M_st)
    (hst_s : f.stormRate i * (M_st - 1) ≤ θ_st)
    (hch : SubExpLaw f.channelStormLaw θ_ch M_ch)
    (hch_s : f.channelStormRate * (M_ch - 1) ≤ θ_ch)
    (htx : SubExpLaw (f.txJitterLaw i) θ_tx M_tx)
    (hown : SubExpLaw (f.jitterLaw i j) θ_own M_own)
    (hpkt : SubExpLaw (f.pktJitterLaw i j) θ_pkt M_pkt)
    (hrx : SubExpLaw (f.rxJitterLaw j) θ_rx M_rx) :
    P {ω | delayExceeds f (D ω) i j s q Δ}
      ≤ ENNReal.ofReal (Real.exp (-θ_hi * b.hostTx))
        + ENNReal.ofReal (Real.exp (-θ_lp * b.linkPause))
        + (if 0 < f.stormCoupling i j then
            ENNReal.ofReal (Real.exp (-θ_st * (b.mediumStorm / f.stormCoupling i j))) else 0)
        + (if 0 < f.channelCoupling i j then
            ENNReal.ofReal (Real.exp (-θ_ch * (b.channelStorm / f.channelCoupling i j))) else 0)
        + ENNReal.ofReal (M_tx * Real.exp (-θ_tx * b.txJitter))
        + ENNReal.ofReal (M_own * Real.exp (-θ_own * (b.ownJitter / maxJitterScale f i j)))
        + ENNReal.ofReal (M_pkt * Real.exp (-θ_pkt * b.pktJitter))
        + ENNReal.ofReal (M_rx * Real.exp (-θ_rx * b.rxJitter)) := by
  refine (streaming_single_attempt_delay_tail_le hD i j s q b hb hsum).trans ?_
  have h1 := measure_backlogM_gt_le_of_subExp (episodeProcess_hostPaused hD i) hhi hhi_s 0 hb.hostTx
  have h2 := measure_backlogM_gt_le_of_subExp (episodeProcess_linkPaused hD i j) hlp hlp_s 0
    hb.linkPause
  have h3 : (if 0 < f.stormCoupling i j then
        P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0} else 0)
      ≤ (if 0 < f.stormCoupling i j then
        ENNReal.ofReal (Real.exp (-θ_st * (b.mediumStorm / f.stormCoupling i j))) else 0) := by
    split_ifs with hc
    · exact measure_backlogM_gt_le_of_subExp (episodeProcess_mediumStorm hD i) hst hst_s 0
        (div_nonneg hb.mediumStorm hc.le)
    · exact le_rfl
  have h4 : (if 0 < f.channelCoupling i j then
        P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0} else 0)
      ≤ (if 0 < f.channelCoupling i j then
        ENNReal.ofReal (Real.exp (-θ_ch * (b.channelStorm / f.channelCoupling i j))) else 0) := by
    split_ifs with hc
    · exact measure_backlogM_gt_le_of_subExp (episodeProcess_channelStorm hD) hch hch_s 0
        (div_nonneg hb.channelStorm hc.le)
    · exact le_rfl
  have h5 := subExpLaw_Ioi_le htx b.txJitter
  have h6 := subExpLaw_Ioi_le hown (b.ownJitter / maxJitterScale f i j)
  have h7 := subExpLaw_Ioi_le hpkt b.pktJitter
  have h8 := subExpLaw_Ioi_le hrx b.rxJitter
  gcongr

/-- **Deterministic spacing transfer from send times to `MessageTimes`:** if `s₁ + δ ≤ s₂` and
`d.released i j s₁ - s₁ ≤ B_rel`, all three coordinates of `streamingMsgTimes` are spaced by at
least `max 0 (δ - B_rel)`. -/
theorem spacedBy_streamingMsgTimes_of_released_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) {s₁ s₂ δ B_rel : ℝ} (hδ : 0 ≤ δ) (hs : s₁ + δ ≤ s₂)
    (hrel : d.released i j s₁ - s₁ ≤ B_rel) :
    SpacedBy (streamingMsgTimes f d i j s₁) (streamingMsgTimes f d i j s₂)
      (max 0 (δ - B_rel)) := by
  unfold SpacedBy streamingMsgTimes
  dsimp only
  have hle : s₁ ≤ s₂ := by linarith
  rcases le_total δ B_rel with hlt | hge
  · rw [max_eq_left (sub_nonpos.mpr hlt), add_zero, add_zero, add_zero]
    exact ⟨shaped_released_mono hd i j hle, shaped_leaves_mono hd i hle,
      shaped_channelTime_mono hd i hle⟩
  · rw [max_eq_right (sub_nonneg.mpr hge)]
    have hlv1 : d.leaves i s₁ ≤ d.released i j s₁ := by
      unfold Draw.released; linarith [backlog_nonneg (d.linkPaused i j) (d.leaves i s₁)]
    have hs2 : s₂ ≤ d.leaves i s₂ := by
      unfold Draw.leaves; linarith [backlog_nonneg (d.hostPaused i) s₂]
    have hlv2 : d.leaves i s₂ ≤ d.released i j s₂ := by
      unfold Draw.released; linarith [backlog_nonneg (d.linkPaused i j) (d.leaves i s₂)]
    exact ⟨by linarith, by linarith, by unfold Draw.channelTime; linarith⟩

/-- **Direct bridge from `StreamingWorld.Prior` to
`LossModel.fecArq_block_miss_le_of_episodes`.** -/
theorem streaming_fecArq_miss_le_of_irregular [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {S_sched : Set (Part H R)} [Countable S_sched]
    (hdisjL : Disjoint S_sched (lossParts (R := R) i j))
    (hdisjD : Disjoint S_sched (dropParts (R := R) i j))
    {ι : Type*} {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time}
    (hsend : Measurable sendTimeOf) {pktSeq : ι → ℕ} (hpkt : Function.Injective pktSeq)
    {k r K : ℕ} {sym : Fin (k + r) → ι} (hsym : Function.Injective sym) {ℓ : Fin (k + r)}
    {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) (hown : att 0 = sym ℓ)
    (hnew : ∀ a, 1 ≤ a → a < K → ∀ j', att a ≠ sym j')
    {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) {missed irregular : Set Ω}
    (hreg : ∀ ω ∉ irregular, ∀ a s, 1 ≤ s → a + s < K →
      SpacedBy
        (streamingMsgTimes f (D ω) i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a)))
        (streamingMsgTimes f (D ω) i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att (a + s))))
        (gap s))
    (harq : ∀ ω ∈ missed, ω ∉ irregular → ∀ a < K,
      (D ω).lost f i j
        (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a)) (pktSeq (att a)))
    (hfec : ∀ ω ∈ missed, ω ∉ irregular → ∃ erased : Fin (k + r) → Bool,
      ¬ MdsFecRecoverable erased ∧ ∀ j', erased j' = true →
        (D ω).lost f i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (sym j')) (pktSeq (sym j'))) :
    P missed ≤ P irregular
      + ENNReal.ofReal (attemptsBound K (k + r - 1) r (f.lossProbability i j)
          (lossBound E spec.outage spec.medium spec.channel spec.burst gap)) := by
  have _ := hD.prob
  refine (streamingLossModel hD spec).fecArq_block_miss_le_of_episodes hE
    (aemeasurable_streamingLossPaths hD i j)
    (aemeasurable_streamingMsgTimesM_of_parts hD i j hsend)
    (indepFun_streamingMsgTimesM_lossPaths_of_parts hD i j hdisjL hsend)
    (indepFun_streamingMsgTimesM_lossPaths_dropped_of_parts hD i j hdisjD hsend pktSeq)
    (iIndepFun_dropped_comp hD i j hpkt) (f.lossProbability_nonneg i j)
    (fun x => le_of_eq (measure_dropped_true hD i j (pktSeq x)))
    hsym hatt hown hnew hgap ?_ ?_ ?_
  · intro ω hω a s hs has
    rw [← shaped_streamingMsgTimes_eq_M (hD.shaped ω),
      ← shaped_streamingMsgTimes_eq_M (hD.shaped ω)]
    exact hreg ω hω a s hs has
  · intro ω hm hω a ha
    exact (streaming_lost_iff_episodeLossM_or_drop (hD.shaped ω) i j _ _).mp (harq ω hm hω a ha)
  · intro ω hm hω
    obtain ⟨erased, hnot, her⟩ := hfec ω hm hω
    exact ⟨erased, hnot, fun j' hj' =>
      (streaming_lost_iff_episodeLossM_or_drop (hD.shaped ω) i j _ _).mp (her j' hj')⟩

/-- **Multi-attempt `(k + r, k)` MDS-FEC + `K`-attempt spaced ARQ deadline miss bound in
`StreamingWorld` (`streaming_fecArq_deadline_miss_le`):**
combines `LossModel.fecArq_block_miss_le_of_episodes` with exact per-message userspace observation
delay tails and release-spacing slack `B_rel`. Notice `f.lossProbability i j` appears **only**
inside `attemptsBound` at order `p ^ K` (`p ^ (K + r)` for pure drops). -/
theorem streaming_fecArq_deadline_miss_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {S_sched : Set (Part H R)} [Countable S_sched]
    (hdisjL : Disjoint S_sched (lossParts (R := R) i j))
    (hdisjD : Disjoint S_sched (dropParts (R := R) i j))
    {ι : Type*} {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time}
    (hsend : Measurable sendTimeOf) {pktSeq : ι → ℕ} (hpkt : Function.Injective pktSeq)
    {k r K : ℕ} {sym : Fin (k + r) → ι} (hsym : Function.Injective sym) {ℓ : Fin (k + r)}
    {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) (hown : att 0 = sym ℓ)
    (hnew : ∀ a, 1 ≤ a → a < K → ∀ j', att a ≠ sym j')
    {sendGap : ℕ → ℝ} (hsendGap0 : ∀ s, 0 ≤ sendGap s) {B_rel : ℝ}
    (hsendSpaced : ∀ ω a s, 1 ≤ s → a + s < K →
      sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a) + sendGap s
        ≤ sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att (a + s)))
    (tDead : Ω → Time) (Δ_sym : Fin (k + r) → ℝ) (Δ_att : Fin K → ℝ)
    (hΔ_sym : ∀ ω j', sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (sym j') + Δ_sym j'
      ≤ tDead ω)
    (hΔ_att : ∀ ω (a : Fin K),
      sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a.val) + Δ_att a ≤ tDead ω)
    {missed : Set Ω}
    (hrecArq : ∀ ω (a : Fin K),
      ¬ (D ω).lost f i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a.val))
          (pktSeq (att a.val)) →
      (D ω).observed f i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a.val)) (pktSeq (att a.val))
          ≤ tDead ω →
      ω ∉ missed)
    (hrecFec : ∀ ω,
      MdsFecRecoverable (fun j' : Fin (k + r) => by
        classical
        exact decide ((D ω).lost f i j
            (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (sym j')) (pktSeq (sym j'))
          ∨ tDead ω < (D ω).observed f i j
            (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (sym j')) (pktSeq (sym j')))) →
      ω ∉ missed) :
    let st : Ω → ι → Time := fun ω x => sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) x
    P missed
      ≤ (∑ j' : Fin (k + r),
          P {ω | observedDelayExceeds f (D ω) i j (st ω (sym j')) (pktSeq (sym j')) (Δ_sym j')})
        + (∑ a : Fin K,
          P {ω | observedDelayExceeds f (D ω) i j (st ω (att a.val)) (pktSeq (att a.val))
            (Δ_att a)})
        + (∑ a ∈ (Finset.univ : Finset (Fin K)).filter (fun a => a.val + 1 < K),
            P {ω | B_rel < (D ω).released i j (st ω (att a.val)) - st ω (att a.val)})
        + ENNReal.ofReal (attemptsBound K (k + r - 1) r (f.lossProbability i j)
            (lossBound E spec.outage spec.medium spec.channel spec.burst
              (fun s => max 0 (sendGap s - B_rel)))) := by
  classical
  intro st
  let lateSym : Set Ω := ⋃ j' : Fin (k + r),
    {ω | observedDelayExceeds f (D ω) i j (st ω (sym j')) (pktSeq (sym j')) (Δ_sym j')}
  let lateAtt : Set Ω := ⋃ a : Fin K,
    {ω | observedDelayExceeds f (D ω) i j (st ω (att a.val)) (pktSeq (att a.val)) (Δ_att a)}
  let relBad : Set Ω :=
    ⋃ a ∈ (Finset.univ : Finset (Fin K)).filter (fun a => a.val + 1 < K),
      {ω | B_rel < (D ω).released i j (st ω (att a.val)) - st ω (att a.val)}
  let irregular : Set Ω := (lateSym ∪ lateAtt) ∪ relBad
  have hirr : P irregular ≤ _ :=
    (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans
        (add_le_add (measure_iUnion_fintype_le P _) (measure_iUnion_fintype_le P _)))
      (measure_biUnion_finset_le _ _))
  refine (streaming_fecArq_miss_le_of_irregular hD spec hE hdisjL hdisjD hsend hpkt
    hsym hatt hown hnew (gap := fun s => max 0 (sendGap s - B_rel)) (fun _ => le_max_left _ _)
    (missed := missed) (irregular := irregular) ?_ ?_ ?_).trans (add_le_add hirr le_rfl)
  · intro ω hω a s hs has
    have hnr : ¬ (B_rel < (D ω).released i j (st ω (att a)) - st ω (att a)) := fun hlt =>
      hω (Or.inr (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨a, by omega⟩, by dsimp; omega⟩) hlt))
    exact spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j (hsendGap0 s)
      (hsendSpaced ω a s hs has) (not_lt.mp hnr)
  · intro ω hm hω a ha
    have hnl : ¬ observedDelayExceeds f (D ω) i j (st ω (att a)) (pktSeq (att a)) (Δ_att ⟨a, ha⟩) :=
      fun hlt => hω (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hlt⟩)))
    have hobs : (D ω).observed f i j (st ω (att a)) (pktSeq (att a)) ≤ tDead ω := by
      unfold observedDelayExceeds at hnl; linarith [not_lt.mp hnl, hΔ_att ω ⟨a, ha⟩]
    by_contra hnot; exact hrecArq ω ⟨a, ha⟩ hnot hobs hm
  · intro ω hm hω
    let erased : Fin (k + r) → Bool := fun j' =>
      decide ((D ω).lost f i j (st ω (sym j')) (pktSeq (sym j')))
    refine ⟨erased, fun hok => hrecFec ω ?_ hm, fun j' hj' => of_decide_eq_true hj'⟩
    have heq : (fun j' : Fin (k + r) =>
        decide ((D ω).lost f i j (st ω (sym j')) (pktSeq (sym j'))
          ∨ tDead ω < (D ω).observed f i j (st ω (sym j')) (pktSeq (sym j')))) = erased := by
      funext j'
      have hnl : ¬ observedDelayExceeds f (D ω) i j (st ω (sym j')) (pktSeq (sym j')) (Δ_sym j') :=
        fun hlt => hω (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j', hlt⟩)))
      have hobs : ¬ (tDead ω < (D ω).observed f i j (st ω (sym j')) (pktSeq (sym j'))) := by
        unfold observedDelayExceeds at hnl; linarith [not_lt.mp hnl, hΔ_sym ω j']
      simp [erased, hobs]
    rw [heq]; exact hok

/-- **Pure `K`-attempt spaced ARQ deadline miss bound (`streaming_arq_deadline_miss_le`):**
uses `LossModel.attempts_miss_le_of_episodes` directly (no FEC symbols in the delay union bound),
driving independent packet drops from `p` to `p ^ K`. -/
theorem streaming_arq_deadline_miss_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {S_sched : Set (Part H R)} [Countable S_sched]
    (hdisjL : Disjoint S_sched (lossParts (R := R) i j))
    (hdisjD : Disjoint S_sched (dropParts (R := R) i j))
    {ι : Type*} {sendTimeOf : ((p : S_sched) → p.1.Val) → ι → Time}
    (hsend : Measurable sendTimeOf) {pktSeq : ι → ℕ} (hpkt : Function.Injective pktSeq)
    {K : ℕ} (hK : 1 ≤ K) {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K))
    {sendGap : ℕ → ℝ} (hsendGap0 : ∀ s, 0 ≤ sendGap s) {B_rel : ℝ}
    (hsendSpaced : ∀ ω a s, 1 ≤ s → a + s < K →
      sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a) + sendGap s
        ≤ sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att (a + s)))
    (tDead : Ω → Time) (Δ_att : Fin K → ℝ)
    (hΔ_att : ∀ ω (a : Fin K),
      sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a.val) + Δ_att a ≤ tDead ω)
    {missed : Set Ω}
    (hrecArq : ∀ ω (a : Fin K),
      ¬ (D ω).lost f i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a.val))
          (pktSeq (att a.val)) →
      (D ω).observed f i j
          (sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) (att a.val)) (pktSeq (att a.val))
          ≤ tDead ω →
      ω ∉ missed) :
    let st : Ω → ι → Time := fun ω x => sendTimeOf (fun p => (D ω).part (refOrientation H) p.1) x
    P missed
      ≤ (∑ a : Fin K,
          P {ω | observedDelayExceeds f (D ω) i j (st ω (att a.val)) (pktSeq (att a.val))
            (Δ_att a)})
        + (∑ a ∈ (Finset.univ : Finset (Fin K)).filter (fun a => a.val + 1 < K),
            P {ω | B_rel < (D ω).released i j (st ω (att a.val)) - st ω (att a.val)})
        + ENNReal.ofReal (attemptsBound K 0 0 (f.lossProbability i j)
            (lossBound E spec.outage spec.medium spec.channel spec.burst
              (fun s => max 0 (sendGap s - B_rel)))) := by
  intro st
  have _ := hD.prob
  let lateAtt : Set Ω := ⋃ a : Fin K,
    {ω | observedDelayExceeds f (D ω) i j (st ω (att a.val)) (pktSeq (att a.val)) (Δ_att a)}
  let relBad : Set Ω :=
    ⋃ a ∈ (Finset.univ : Finset (Fin K)).filter (fun a => a.val + 1 < K),
      {ω | B_rel < (D ω).released i j (st ω (att a.val)) - st ω (att a.val)}
  let irregular : Set Ω := lateAtt ∪ relBad
  have hirr : P irregular ≤ _ :=
    (measure_union_le _ _).trans
      (add_le_add (measure_iUnion_fintype_le P _) (measure_biUnion_finset_le _ _))
  refine ((streamingLossModel hD spec).attempts_miss_le_of_episodes hE
    (aemeasurable_streamingLossPaths hD i j)
    (aemeasurable_streamingMsgTimesM_of_parts hD i j hsend)
    (indepFun_streamingMsgTimesM_lossPaths_of_parts hD i j hdisjL hsend)
    (indepFun_streamingMsgTimesM_lossPaths_dropped_of_parts hD i j hdisjD hsend pktSeq)
    (iIndepFun_dropped_comp hD i j hpkt) (f.lossProbability_nonneg i j)
    (fun x => le_of_eq (measure_dropped_true hD i j (pktSeq x)))
    hK hatt (gap := fun s => max 0 (sendGap s - B_rel)) (fun _ => le_max_left _ _)
    (missed := missed) (irregular := irregular) ?_ ?_).trans (add_le_add hirr le_rfl)
  · intro ω hω a s hs has
    have hnr : ¬ (B_rel < (D ω).released i j (st ω (att a)) - st ω (att a)) := fun hlt =>
      hω (Or.inr (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨a, by omega⟩, by dsimp; omega⟩) hlt))
    rw [← shaped_streamingMsgTimes_eq_M (hD.shaped ω),
      ← shaped_streamingMsgTimes_eq_M (hD.shaped ω)]
    exact spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j (hsendGap0 s)
      (hsendSpaced ω a s hs has) (not_lt.mp hnr)
  · intro ω hm hω a ha
    have hnl : ¬ observedDelayExceeds f (D ω) i j (st ω (att a)) (pktSeq (att a)) (Δ_att ⟨a, ha⟩) :=
      fun hlt => hω (Or.inl (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hlt⟩))
    have hobs : (D ω).observed f i j (st ω (att a)) (pktSeq (att a)) ≤ tDead ω := by
      unfold observedDelayExceeds at hnl; linarith [not_lt.mp hnl, hΔ_att ω ⟨a, ha⟩]
    have hlost : (D ω).lost f i j (st ω (att a)) (pktSeq (att a)) := by
      by_contra hnot; exact hrecArq ω ⟨a, ha⟩ hnot hobs hm
    exact (streaming_lost_iff_episodeLossM_or_drop (hD.shaped ω) i j _ _).mp hlost

/-- **Self-contained deterministic-schedule MDS-FEC + `K`-attempt ARQ deadline miss bound**
(`streaming_fecArq_deadline_miss_le_det`): plugs `streaming_single_attempt_observed_delay_tail_le`
directly into `streaming_fecArq_miss_le_of_irregular` with `B_rel = Δ = b.sum + b_hostRx + rtt`
(so no separate release-slack term is needed). -/
theorem streaming_fecArq_deadline_miss_le_det [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hij : i ≠ j)
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {ι : Type*} (sendTime : ι → Time) {pktSeq : ι → ℕ} (hpkt : Function.Injective pktSeq)
    {k r K : ℕ} {sym : Fin (k + r) → ι} (hsym : Function.Injective sym) {ℓ : Fin (k + r)}
    {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio K)) (hown : att 0 = sym ℓ)
    (hnew : ∀ a, 1 ≤ a → a < K → ∀ j', att a ≠ sym j')
    {sendGap : ℕ → ℝ} (hsendGap0 : ∀ s, 0 ≤ sendGap s)
    (hsendSpaced : ∀ a s, 1 ≤ s → a + s < K → sendTime (att a) + sendGap s ≤ sendTime (att (a + s)))
    (tDead : Time) {b_hostRx : ℝ} (b : DelayBudget) (hb : b.Nonneg)
    (hΔ_sym : ∀ j', sendTime (sym j') + (b.sum + b_hostRx + f.roundTrip i j) ≤ tDead)
    (hΔ_att : ∀ a : Fin K, sendTime (att a.val) + (b.sum + b_hostRx + f.roundTrip i j) ≤ tDead)
    {missed : Set Ω}
    (hrecArq : ∀ ω (a : Fin K),
      ¬ (D ω).lost f i j (sendTime (att a.val)) (pktSeq (att a.val)) →
      (D ω).observed f i j (sendTime (att a.val)) (pktSeq (att a.val)) ≤ tDead →
      ω ∉ missed)
    (hrecFec : ∀ ω,
      MdsFecRecoverable (fun j' : Fin (k + r) => by
        classical
        exact decide ((D ω).lost f i j (sendTime (sym j')) (pktSeq (sym j'))
          ∨ tDead < (D ω).observed f i j (sendTime (sym j')) (pktSeq (sym j')))) →
      ω ∉ missed) :
    let Δ := b.sum + b_hostRx + f.roundTrip i j
    let pDelay : ℝ≥0∞ :=
      P {ω | b.hostTx < backlogM ((D ω).hostPaused i) 0}
        + P {ω | b.linkPause < backlogM ((D ω).linkPaused i j) 0}
        + (if 0 < f.stormCoupling i j then
            P {ω | b.mediumStorm / f.stormCoupling i j < backlogM ((D ω).mediumStorm i) 0}
          else 0)
        + (if 0 < f.channelCoupling i j then
            P {ω | b.channelStorm / f.channelCoupling i j < backlogM (D ω).channelStorm 0}
          else 0)
        + (f.txJitterLaw i) (Set.Ioi b.txJitter)
        + (f.jitterLaw i j) (Set.Ioi (b.ownJitter / maxJitterScale f i j))
        + (f.pktJitterLaw i j) (Set.Ioi b.pktJitter)
        + (f.rxJitterLaw j) (Set.Ioi b.rxJitter)
        + P {ω | b_hostRx < backlogM ((D ω).hostPaused j) 0}
    P missed
      ≤ ((k + r + K : ℕ) : ℝ≥0∞) * pDelay
        + ENNReal.ofReal (attemptsBound K (k + r - 1) r (f.lossProbability i j)
            (lossBound E spec.outage spec.medium spec.channel spec.burst
              (fun s => max 0 (sendGap s - Δ)))) := by
  classical
  intro Δ pDelay
  let lateSym : Set Ω := ⋃ j' : Fin (k + r),
    {ω | observedDelayExceeds f (D ω) i j (sendTime (sym j')) (pktSeq (sym j')) Δ}
  let lateAtt : Set Ω := ⋃ a : Fin K,
    {ω | observedDelayExceeds f (D ω) i j (sendTime (att a.val)) (pktSeq (att a.val)) Δ}
  let irregular : Set Ω := lateSym ∪ lateAtt
  have hirr : P irregular ≤ ((k + r + K : ℕ) : ℝ≥0∞) * pDelay := by
    have h1 : P lateSym ≤ ((k + r : ℕ) : ℝ≥0∞) * pDelay :=
      (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun j' _ =>
        streaming_single_attempt_observed_delay_tail_le hD hij (sendTime (sym j'))
          (pktSeq (sym j')) b hb le_rfl).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have h2 : P lateAtt ≤ (K : ℝ≥0∞) * pDelay :=
      (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun a _ =>
        streaming_single_attempt_observed_delay_tail_le hD hij (sendTime (att a.val))
          (pktSeq (att a.val)) b hb le_rfl).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    calc P irregular ≤ P lateSym + P lateAtt := measure_union_le _ _
      _ ≤ ((k + r : ℕ) : ℝ≥0∞) * pDelay + (K : ℝ≥0∞) * pDelay := add_le_add h1 h2
      _ = ((k + r + K : ℕ) : ℝ≥0∞) * pDelay := by push_cast; ring
  refine (streaming_fecArq_miss_le_of_irregular hD spec hE
    (S_sched := (∅ : Set (Part H R))) (Set.empty_disjoint _) (Set.empty_disjoint _)
    (sendTimeOf := fun _ => sendTime) measurable_const hpkt hsym hatt hown hnew
    (gap := fun s => max 0 (sendGap s - Δ)) (fun _ => le_max_left _ _)
    (missed := missed) (irregular := irregular) ?_ ?_ ?_).trans (add_le_add hirr le_rfl)
  · intro ω hω a s hs has
    have hnl : ¬ observedDelayExceeds f (D ω) i j (sendTime (att a)) (pktSeq (att a)) Δ :=
      fun hlt => hω (Or.inr (Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, hlt⟩))
    have hrel : (D ω).released i j (sendTime (att a)) - sendTime (att a) ≤ Δ := by
      unfold observedDelayExceeds at hnl
      have h1 := shaped_released_sub_le_reaches_sub (hD.shaped ω) i j
        (sendTime (att a)) (pktSeq (att a))
      have h2 := reaches_sub_le_observed_sub f (D ω) i j (sendTime (att a)) (pktSeq (att a))
      linarith [not_lt.mp hnl]
    exact spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j (hsendGap0 s)
      (hsendSpaced a s hs has) hrel
  · intro ω hm hω a ha
    have hnl : ¬ observedDelayExceeds f (D ω) i j (sendTime (att a)) (pktSeq (att a)) Δ :=
      fun hlt => hω (Or.inr (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hlt⟩))
    have hobs : (D ω).observed f i j (sendTime (att a)) (pktSeq (att a)) ≤ tDead := by
      unfold observedDelayExceeds at hnl; linarith [not_lt.mp hnl, hΔ_att ⟨a, ha⟩]
    by_contra hnot; exact hrecArq ω ⟨a, ha⟩ hnot hobs hm
  · intro ω hm hω
    let erased : Fin (k + r) → Bool := fun j' =>
      decide ((D ω).lost f i j (sendTime (sym j')) (pktSeq (sym j')))
    refine ⟨erased, fun hok => hrecFec ω ?_ hm, fun j' hj' => of_decide_eq_true hj'⟩
    have heq : (fun j' : Fin (k + r) =>
        decide ((D ω).lost f i j (sendTime (sym j')) (pktSeq (sym j'))
          ∨ tDead < (D ω).observed f i j (sendTime (sym j')) (pktSeq (sym j')))) = erased := by
      funext j'
      have hnl : ¬ observedDelayExceeds f (D ω) i j (sendTime (sym j')) (pktSeq (sym j')) Δ :=
        fun hlt => hω (Or.inl (Set.mem_iUnion.mpr ⟨j', hlt⟩))
      have hobs : ¬ (tDead < (D ω).observed f i j (sendTime (sym j')) (pktSeq (sym j'))) := by
        unfold observedDelayExceeds at hnl; linarith [not_lt.mp hnl, hΔ_sym j']
      simp [erased, hobs]
    rw [heq]; exact hok

end DeliveryBounds

/-! ## Section 3 — Deterministic Decoding & Epoch-Observation Bridge to `Algorithm.lean` -/

section AlgorithmDecodingBridge

variable {H : Type} {R : ℕ}

/-! ### 3.1 MDS-FEC, Direct, and ARQ Frame Recovery into `CodedState.held` and `broughtBlocks` -/

/-- Block `b`'s frame interval `[b * bs, (b + 1) * bs)` is identically slot `b % k` of
`fecGroup k bs (b / k)`. -/
theorem fecGroup_blockFrames_eq (k : ℕ+) (bs b : ℕ) :
    (fecGroup k bs (b / k)).blockFrames ⟨b % k, Nat.mod_lt b k.pos⟩
      = Finset.Ico (b * bs) ((b + 1) * bs) := by
  unfold fecGroup; dsimp only
  have hdiv : b / (k : ℕ) * (k : ℕ) + b % (k : ℕ) = b := by rw [mul_comm]; exact Nat.div_add_mod b k
  rw [hdiv]

/-- **Direct delivery or ARQ retransmission recovery:** whenever systematic symbol `b % k` belongs
to the received symbol set `S` of `fecGroup k bs (b / k)`, every frame of block `b` is recovered. -/
theorem blockFrames_subset_recovered_of_mem_sys (k : ℕ+) (bs b : ℕ) {S : Finset ℕ}
    (hmem : b % (k : ℕ) ∈ S) :
    Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (fecGroup k bs (b / k)).recovered S := by
  rw [← fecGroup_blockFrames_eq k bs b]
  unfold FecGroup.recovered
  split_ifs with hcard
  · exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)
  · intro n hn
    refine Finset.mem_biUnion.mpr
      ⟨b % (k : ℕ), Finset.mem_filter.mpr ⟨hmem, Nat.mod_lt b k.pos⟩, ?_⟩
    simp only [FecGroup.needs, fecGroup, Nat.mod_lt b k.pos, ↓reduceDIte]
    exact hn

/-- **MDS-FEC group recovery:** whenever at least `k` distinct symbols of `fecGroup k bs (b / k)`
have arrived (`k ≤ S.card`), every frame of block `b` is recovered. -/
theorem blockFrames_subset_recovered_of_card_ge (k : ℕ+) (bs b : ℕ) {S : Finset ℕ}
    (hcard : (k : ℕ) ≤ S.card) :
    Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (fecGroup k bs (b / k)).recovered S := by
  rw [← fecGroup_blockFrames_eq k bs b, FecGroup.recovered_of_le hcard]
  exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)

/-- Whenever all frames of block `b` (`bs > 0`) are included in the arriving frame finset `brought`,
block index `b` belongs to `broughtBlocks := ((brought.sort (· ≤ ·)).map (· / bs)).dedup`. -/
theorem mem_broughtBlocks_of_blockFrames_subset {bs b : ℕ} (hbs : 0 < bs) {brought : Finset ℕ}
    (hsub : Finset.Ico (b * bs) ((b + 1) * bs) ⊆ brought) :
    b ∈ ((brought.sort (· ≤ ·)).map fun n => n / bs).dedup := by
  rw [List.mem_dedup, List.mem_map]
  exact ⟨b * bs, (Finset.mem_sort (· ≤ ·)).mpr (hsub (Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩)),
    Nat.mul_div_cancel b hbs⟩

theorem codedState_held_subset_handle [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (st : CodedState H R Msg) (h h' : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    st.held h' ⊆ (st.handle σ w lookahead h t obs).held h' := by
  unfold CodedState.handle; dsimp only
  rw [(CodedState.sendAll_fields w h t _ _ _).1]
  unfold CodedState.observe; dsimp only
  by_cases hh : h' = h
  · subst hh; simp only [Function.update_self]; exact Finset.subset_union_left
  · simp [Function.update_of_ne hh]

theorem codedState_held_subset_step [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) :
    st.held h ⊆ (st.step σ w lookahead).held h := by
  unfold CodedState.step
  cases earliest (st.toState.key w) st.toState.due with
  | none => exact Finset.Subset.refl _
  | some e =>
    cases e with
    | handed b => exact codedState_held_subset_handle σ w lookahead st _ h _ _
    | asked r b => exact codedState_held_subset_handle σ w lookahead st _ h _ _
    | arrival p =>
      dsimp only
      cases st.inFlight[p]? with
      | none => exact Finset.Subset.refl _
      | some m =>
        dsimp only
        exact codedState_held_subset_handle σ w lookahead
          { st with inFlight := st.inFlight.eraseIdx p } m.destination h m.arrival _
    | timer p =>
      dsimp only
      cases st.timers[p]? with
      | none => exact Finset.Subset.refl _
      | some u =>
        dsimp only
        exact codedState_held_subset_handle σ w lookahead
          { st with timers := st.timers.eraseIdx p } u.host h u.time _

theorem codedSolution_held_mono [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (h : H) {n N : ℕ} (hnN : n ≤ N) :
    (σ.states w lookahead n).held h ⊆ (σ.states w lookahead N).held h := by
  induction hnN with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (codedState_held_subset_step σ w lookahead _ h)

/-- **Spec-level arrival decoding theorem (`codedState_blockFrames_subset_held_of_arrival`):**
if step `n` delivers a message `m` to `m.destination` carrying symbol `i` of `fecGroup k bs (b / k)`
such that either `i = b % k` (direct / ARQ) or `k` distinct symbols of the group are now present,
then every frame of block `b` is in `(σ.states w lookahead N).held m.destination` for `N > n`. -/
theorem codedState_blockFrames_subset_held_of_arrival [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (k : ℕ+) (bs b n p : ℕ)
    (m : InFlight H (Msg × CodedSend)) (i : ℕ)
    (he : earliest ((σ.states w lookahead n).toState.key w)
      ((σ.states w lookahead n).toState.due) = some (.arrival p))
    (hp : (σ.states w lookahead n).inFlight[p]? = some m)
    (hsym : m.contents.2 = .fec (fecGroup k bs (b / k)) i)
    (hrec : i = b % (k : ℕ)
      ∨ (k : ℕ) ≤ (insert i ((σ.states w lookahead n).symbols m.destination
          (fecGroup k bs (b / k)))).card)
    {N : ℕ} (hN : n + 1 ≤ N) :
    Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (σ.states w lookahead N).held m.destination := by
  refine Finset.Subset.trans ?_ (codedSolution_held_mono σ w lookahead m.destination hN)
  set st := σ.states w lookahead n
  have hstep : (σ.states w lookahead (n + 1)).held m.destination
      = st.held m.destination ∪ st.brought m := by
    change (st.step σ w lookahead).held m.destination = _
    unfold CodedState.step; rw [he]; dsimp only; rw [hp]; dsimp only [CodedState.handle]
    rw [(CodedState.sendAll_fields w m.destination m.arrival _ _ _).1]
    simp [CodedState.observe, Observation.frames]
  rw [hstep]
  refine Finset.Subset.trans ?_ Finset.subset_union_right
  unfold CodedState.brought; rw [hsym]
  rcases hrec with rfl | hcard
  · exact blockFrames_subset_recovered_of_mem_sys k bs b (Finset.mem_insert_self _ _)
  · exact blockFrames_subset_recovered_of_card_ge k bs b hcard

/-! ### 3.2 Algorithm-level `HostState.held` (`insertHeld`, `addHeld`, `heldAll`) -/

def WellFormedHeld (ranges : List (ℕ × ℕ)) : Prop := ∀ iv ∈ ranges, iv.1 ≤ iv.2
def InHeld (ranges : List (ℕ × ℕ)) (n : ℕ) : Prop := ∃ iv ∈ ranges, iv.1 ≤ n ∧ n ≤ iv.2

theorem wellFormedHeld_insertHeld {ranges : List (ℕ × ℕ)} (hwf : WellFormedHeld ranges) (n : ℕ) :
    WellFormedHeld (insertHeld ranges n) := by
  induction ranges with
  | nil => intro iv hiv; simp only [insertHeld, List.mem_singleton] at hiv; subst hiv; exact le_rfl
  | cons a rest ih =>
    rcases a with ⟨lo, hi⟩
    have hlo : lo ≤ hi := hwf (lo, hi) (List.mem_cons_self ..)
    have hrest : WellFormedHeld rest := fun iv hiv => hwf iv (List.mem_cons_of_mem _ hiv)
    unfold insertHeld
    split_ifs with h1 h2 h3 h4
    · intro iv hiv; rcases List.mem_cons.mp hiv with rfl | hiv'; exact le_rfl; exact hwf iv hiv'
    · intro iv hiv; rcases List.mem_cons.mp hiv with rfl | hiv'; omega; exact hrest iv hiv'
    · exact hwf
    · cases rest with
      | nil => intro iv hiv; simp only [List.mem_singleton] at hiv; subst hiv; omega
      | cons b rest2 =>
        rcases b with ⟨lo2, hi2⟩; dsimp only
        have hlo2 : lo2 ≤ hi2 := hrest (lo2, hi2) (List.mem_cons_self ..)
        have hrest2 : WellFormedHeld rest2 := fun iv hiv => hrest iv (List.mem_cons_of_mem _ hiv)
        split_ifs with h5
        · intro iv hiv; rcases List.mem_cons.mp hiv with rfl | hiv'; omega; exact hrest2 iv hiv'
        · intro iv hiv; rcases List.mem_cons.mp hiv with rfl | hiv'; omega; exact hrest iv hiv'
    · intro iv hiv
      rcases List.mem_cons.mp hiv with rfl | hiv'; exact hlo; exact ih hrest iv hiv'

theorem inHeld_insertHeld_self {ranges : List (ℕ × ℕ)} (hwf : WellFormedHeld ranges) (n : ℕ) :
    InHeld (insertHeld ranges n) n := by
  induction ranges with
  | nil => exact ⟨(n, n), by simp [insertHeld], le_rfl, le_rfl⟩
  | cons a rest ih =>
    rcases a with ⟨lo, hi⟩
    have hlo : lo ≤ hi := hwf (lo, hi) (List.mem_cons_self ..)
    have hrest : WellFormedHeld rest := fun iv hiv => hwf iv (List.mem_cons_of_mem _ hiv)
    unfold insertHeld
    split_ifs with h1 h2 h3 h4
    · exact ⟨(n, n), List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨(n, hi), List.mem_cons_self .., le_rfl, by omega⟩
    · exact ⟨(lo, hi), List.mem_cons_self .., by omega, h3⟩
    · cases rest with
      | nil => exact ⟨(lo, n), List.mem_cons_self .., by omega, le_rfl⟩
      | cons b rest2 =>
        rcases b with ⟨lo2, hi2⟩; dsimp only
        have hlo2 : lo2 ≤ hi2 := hrest (lo2, hi2) (List.mem_cons_self ..)
        split_ifs with h5
        · exact ⟨(lo, hi2), List.mem_cons_self .., by omega, by omega⟩
        · exact ⟨(lo, n), List.mem_cons_self .., by omega, le_rfl⟩
    · obtain ⟨iv, hiv, hle1, hle2⟩ := ih hrest
      exact ⟨iv, List.mem_cons_of_mem _ hiv, hle1, hle2⟩

theorem inHeld_insertHeld_of_inHeld {ranges : List (ℕ × ℕ)} (hwf : WellFormedHeld ranges)
    {m : ℕ} (hm : InHeld ranges m) (n : ℕ) : InHeld (insertHeld ranges n) m := by
  induction ranges with
  | nil => obtain ⟨_, h, _, _⟩ := hm; cases h
  | cons a rest ih =>
    rcases a with ⟨lo, hi⟩
    have hlo : lo ≤ hi := hwf (lo, hi) (List.mem_cons_self ..)
    have hrest : WellFormedHeld rest := fun iv hiv => hwf iv (List.mem_cons_of_mem _ hiv)
    obtain ⟨iv, hiv, h1, h2⟩ := hm
    unfold insertHeld
    split_ifs with hc1 hc2 hc3 hc4
    · exact ⟨iv, List.mem_cons_of_mem _ hiv, h1, h2⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact ⟨(n, hi), List.mem_cons_self .., by omega, h2⟩
      · exact ⟨iv, List.mem_cons_of_mem _ hiv', h1, h2⟩
    · exact ⟨iv, hiv, h1, h2⟩
    · cases rest with
      | nil =>
        rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact ⟨(lo, n), List.mem_cons_self .., h1, by omega⟩
        · cases hiv'
      | cons b rest2 =>
        rcases b with ⟨lo2, hi2⟩; dsimp only
        have hlo2 : lo2 ≤ hi2 := hrest (lo2, hi2) (List.mem_cons_self ..)
        split_ifs with hc5
        · rcases List.mem_cons.mp hiv with rfl | hiv'
          · exact ⟨(lo, hi2), List.mem_cons_self .., h1, by omega⟩
          · rcases List.mem_cons.mp hiv' with rfl | hiv''
            · exact ⟨(lo, hi2), List.mem_cons_self .., by omega, h2⟩
            · exact ⟨iv, List.mem_cons_of_mem _ hiv'', h1, h2⟩
        · rcases List.mem_cons.mp hiv with rfl | hiv'
          · exact ⟨(lo, n), List.mem_cons_self .., h1, by omega⟩
          · exact ⟨iv, List.mem_cons_of_mem _ hiv', h1, h2⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact ⟨(lo, hi), List.mem_cons_self .., h1, h2⟩
      · obtain ⟨iv', hiv', hm1, hm2⟩ := ih hrest ⟨iv, hiv', h1, h2⟩
        exact ⟨iv', List.mem_cons_of_mem _ hiv', hm1, hm2⟩

private theorem foldl_insertHeld_spec (frames : List ℕ) (ranges : List (ℕ × ℕ))
    (hwf : WellFormedHeld ranges) :
    WellFormedHeld (frames.foldl insertHeld ranges)
      ∧ (∀ m, InHeld ranges m → InHeld (frames.foldl insertHeld ranges) m)
      ∧ (∀ n ∈ frames, InHeld (frames.foldl insertHeld ranges) n) := by
  induction frames generalizing ranges with
  | nil => exact ⟨hwf, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | cons a tl ih =>
    obtain ⟨hwf2, hpres, hmem⟩ := ih (insertHeld ranges a) (wellFormedHeld_insertHeld hwf a)
    refine ⟨hwf2, fun m hm => hpres m (inHeld_insertHeld_of_inHeld hwf hm a), fun n hn => ?_⟩
    rcases List.mem_cons.mp hn with rfl | htl
    · exact hpres n (inHeld_insertHeld_self hwf n)
    · exact hmem n htl

theorem inHeld_addHeld_of_mem {cap : ℕ} {ranges : List (ℕ × ℕ)} {frames : List ℕ}
    (hwf : WellFormedHeld ranges) (hcap : (frames.foldl insertHeld ranges).length ≤ cap)
    {n : ℕ} (hn : n ∈ frames) : InHeld (addHeld cap ranges frames) n := by
  unfold addHeld; dsimp only
  rw [Nat.sub_eq_zero_of_le hcap, List.drop_zero]
  exact (foldl_insertHeld_spec frames ranges hwf).2.2 n hn

theorem heldAll_of_inHeld {ranges : List (ℕ × ℕ)} {lo hi : ℕ}
    (hall : ∀ n, lo ≤ n → n ≤ hi → InHeld ranges n) : heldAll ranges lo hi = true := by
  unfold heldAll; rw [List.all_eq_true]; intro d hd
  rw [List.mem_range] at hd; rw [List.any_eq_true]
  obtain ⟨iv, hiv, h1, h2⟩ := hall (lo + d) (Nat.le_add_right lo d) (by omega)
  exact ⟨iv, hiv, decide_eq_true ⟨h1, h2⟩⟩

/-- **Algorithm `stepReceived` held-block theorem:** when `stepReceived` handles an audio message
bringing all frames of block `b` (direct, ARQ, or MDS-FEC) and `held` does not overflow
`p.cacheCap`, `heldAll` holds for the entire block `b`. -/
theorem stepReceived_audio_held_block [DecidableEq H] (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ) (now : ℝ) (origin : H)
    (seq first : ℕ) (capRead tgtLat : ℝ) (fresh : Bool) (info : SyncInfo R ℝ)
    (brought : Finset ℕ) (stamp : ℝ) (b : ℕ)
    (hwf : WellFormedHeld st.held)
    (hcap : ((brought.sort (· ≤ ·)).foldl insertHeld st.held).length ≤ p.cacheCap)
    (hsub : Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) ⊆ brought) :
    let res := stepReceived toNat cfg p h st now origin
      (.audio seq first capRead tgtLat fresh info) (brought.sort (· ≤ ·)) stamp
    heldAll res.state.held (b * cfg.capBlock) ((b + 1) * cfg.capBlock - 1) = true := by
  have hbs : 0 < cfg.capBlock := by unfold ToldConfig.capBlock; omega
  have hpos : 0 < (b + 1) * cfg.capBlock := Nat.mul_pos (Nat.succ_pos b) hbs
  have hheld_eq : (stepReceived toNat cfg p h st now origin
      (.audio seq first capRead tgtLat fresh info) (brought.sort (· ≤ ·)) stamp).state.held
      = addHeld p.cacheCap st.held (brought.sort (· ≤ ·)) := by
    unfold stepReceived; dsimp only; split_ifs
    · rfl
    · unfold receiveAudio applySync; dsimp only; split_ifs <;> rfl
  dsimp only; rw [hheld_eq]
  refine heldAll_of_inHeld fun n hn1 hn2 => inHeld_addHeld_of_mem hwf hcap ?_
  rw [Finset.mem_sort]; exact hsub (Finset.mem_Ico.mpr ⟨hn1, by omega⟩)

/-! ### 3.3 Exact `SpeakerStats` Accounting and `receiveAudio` Delay Recording -/

/-- The delay that `Algorithm.receiveAudio` records for block `s` on speaker `r`: the padded
estimate of the delay of the block, raised to `neededDelay` when the playback of the speaker has
already asked for the block. -/
def effDelayOf [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq : ℕ) (capRead : ℝ) (s : ℕ) (r : Fin R) : ℝ :=
  let capReadS := capRead - ((seq : ℝ) - (s : ℝ)) * cfg.blockDur
  let netDelay := now - offsetFromSender cfg h st now - capReadS
  max (max 0 (netDelay + cfg.speakerLead r + cfg.outBlockDur r + ((p.lookahead : ℕ) : ℝ) / cfg.rate
    + estDelayPad cfg)) (neededDelay cfg p st r s)

/-- Whenever sender-clock arrival time is at most `deadline`, the estimated capture reading is at
least `captureTime`, and the playback of speaker `r` has not yet asked for block `b`, `effDelayOf`
is bounded by
`deadline - captureTime + speakerLead r + outBlockDur r + lookahead / rate + estDelayPad cfg`. -/
theorem effDelayOf_le_of_deadline [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (now : ℝ) (seq b : ℕ) (capRead deadline captureTime : ℝ)
    (r : Fin R)
    (harr : now - offsetFromSender cfg h st now ≤ deadline)
    (hcap : captureTime ≤ capRead - ((seq : ℝ) - (b : ℝ)) * cfg.blockDur)
    (hnn : 0 ≤ deadline - captureTime + cfg.speakerLead r + cfg.outBlockDur r
      + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg)
    (hneed : st.needTop r + ((p.lookahead : ℕ) : ℝ) ≤ ((b * cfg.capBlock : ℕ) : ℝ)) :
    effDelayOf cfg p h st now seq capRead b r
      ≤ deadline - captureTime + cfg.speakerLead r + cfg.outBlockDur r
          + ((p.lookahead : ℕ) : ℝ) / cfg.rate + estDelayPad cfg := by
  unfold effDelayOf neededDelay
  rw [ite_eq_right (not_lt.mpr hneed)]
  exact max_le (max_le hnn (by linarith)) hnn

theorem bucketIdx_eq_some_iff {maxLat d : ℝ} (i : Fin (gridSteps + 1)) :
    bucketIdx maxLat d = some i
      ↔ d ≤ latencyGrid maxLat i
        ∧ ∀ i' : Fin (gridSteps + 1), i' < i → latencyGrid maxLat i' < d := by
  unfold bucketIdx; rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hd, k, hk, hget, hmin⟩
    have hki : k = i.val := by simpa using congrArg Fin.val hget
    refine ⟨of_decide_eq_true hd, fun i' hi' => ?_⟩
    have hfalse := hmin i'.val (by omega)
    have hget' : (List.finRange (gridSteps + 1))[i'.val]'(by
        rw [List.length_finRange]; exact i'.isLt) = i' := by
      ext; simp
    rw [hget'] at hfalse
    simpa [Bool.not_eq_true', decide_eq_false_iff_not, not_le] using hfalse
  · rintro ⟨hle, hmin⟩
    refine ⟨decide_eq_true hle, i.val, by rw [List.length_finRange]; exact i.isLt,
      by ext; simp, fun k hk => ?_⟩
    have hk' : k < gridSteps + 1 := lt_trans hk i.isLt
    have hget : (List.finRange (gridSteps + 1))[k]'(by simp [hk']) = ⟨k, hk'⟩ := by ext; simp
    rw [hget]
    simpa [Bool.not_eq_true', decide_eq_false_iff_not, not_le] using hmin ⟨k, hk'⟩ hk

theorem bucketIdx_eq_none_iff {maxLat d : ℝ} (hmax : 0 ≤ maxLat) :
    bucketIdx maxLat d = none ↔ maxLat < d := by
  unfold bucketIdx; rw [List.find?_eq_none]
  constructor
  · intro hall
    have hlast := hall (Fin.last gridSteps) (List.mem_finRange _)
    rw [latencyGrid_last] at hlast
    exact not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hlast))
  · intro hgt j _
    have hle : latencyGrid maxLat j ≤ maxLat :=
      (latencyGrid_mono hmax (Fin.le_last j)).trans_eq (latencyGrid_last maxLat)
    exact Bool.eq_false_iff.mp (decide_eq_false (not_le.mpr (lt_of_le_of_lt hle hgt)))

theorem bucketIdx_le_of_le {maxLat d : ℝ} {j : Fin (gridSteps + 1)}
    (hd : d ≤ latencyGrid maxLat j) :
    ∃ i : Fin (gridSteps + 1), i ≤ j ∧ bucketIdx maxLat d = some i := by
  cases hb : bucketIdx maxLat d with
  | none =>
    unfold bucketIdx at hb; rw [List.find?_eq_none] at hb
    exact absurd (decide_eq_true hd) (hb j (List.mem_finRange j))
  | some i =>
    refine ⟨i, ?_, rfl⟩
    by_contra hnot; linarith [((bucketIdx_eq_some_iff i).mp hb).2 j (not_le.mp hnot)]

theorem recordRecovered_total (maxLat : ℝ) (s : SpeakerStats) (d : ℝ) :
    (s.recordRecovered maxLat d).total = s.total + 1 := by
  unfold SpeakerStats.recordRecovered; cases bucketIdx maxLat d <;> rfl

theorem recordUnrecovered_total (s : SpeakerStats) : s.recordUnrecovered.total = s.total + 1 := rfl

private theorem foldl_update_speakers {spks : List (Fin R)} (hnodup : spks.Nodup)
    (f : Fin R → SpeakerStats → SpeakerStats) (init : Fin R → SpeakerStats) {r : Fin R}
    (hr : r ∈ spks) :
    (spks.foldl (fun acc r' => Function.update acc r' (f r' (acc r'))) init) r = f r (init r) := by
  induction spks generalizing init with
  | nil => cases hr
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hr with rfl | htl
    · rw [List.foldl_cons]
      have hnot : ∀ l : List (Fin R), r ∉ l → ∀ acc : Fin R → SpeakerStats,
          (l.foldl (fun acc r' => Function.update acc r' (f r' (acc r'))) acc) r = acc r := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons b l' ih' =>
          intro hnr acc
          rw [List.foldl_cons, ih' (fun h => hnr (List.mem_cons_of_mem _ h))]
          exact Function.update_of_ne (fun h => hnr (by rw [h]; exact List.mem_cons_self ..)) _ _
      rw [hnot tl hnodup.1, Function.update_self]
    · rw [List.foldl_cons, ih hnodup.2 _ htl,
        Function.update_of_ne (fun h => hnodup.1 (by rw [← h]; exact htl))]

/-- **Exact `receiveAudio` block-recording theorem (`receiveAudio_records_block`):**
when `st.ready = true`, `r ∈ cfg.speakersOn h`, `0 ≤ p.maxLat`,
`(st.epochStats r).counts.length = gridSteps + 1`, and a newly arriving block `b` is brought
(direct, ARQ, or MDS-FEC), then `b ∈ newlyArrived`, `b ∉ expired`, `counts.length` stays
`gridSteps + 1`, and `(st1.epochStats r).lateCount j` advances by the exact count of late newly
arrived blocks plus `expired.length`. -/
theorem receiveAudio_records_block [DecidableEq H] (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ)
    (capRead tgtLat : ℝ) (brought : List ℕ) {r : Fin R} {b : ℕ}
    (hready : st.ready = true) (hr : r ∈ cfg.speakersOn h) (hmax : 0 ≤ p.maxLat)
    (hlen : (st.epochStats r).counts.length = gridSteps + 1)
    (hb : b ∈ (brought.map fun n => n / cfg.capBlock).dedup)
    (hnew : b ∉ st.rxSeen ∧ ((st.rxMax.map (· + 1)).getD 0 ≤ b ∨ b ∈ st.missing)) :
    let broughtBlocks := (brought.map fun n => n / cfg.capBlock).dedup
    let start := (st.rxMax.map (· + 1)).getD 0
    let maxBrought := broughtBlocks.foldl max seq
    let top := max maxBrought (st.rxMax.getD maxBrought)
    let newlyArrived := broughtBlocks.filter fun s =>
      decide (s ∉ st.rxSeen ∧ (start ≤ s ∨ s ∈ st.missing))
    let seen := (st.rxSeen ++ broughtBlocks).dedup
    let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
    let open1 := sortNat ((st.missing ++ gap).filter fun s => decide (s ∉ seen))
    let effGrace := p.cacheCap - 1
    let expired := open1.filter fun s => decide (s + effGrace ≤ top)
    let st1 := (receiveAudio toNat cfg p h st now seq first capRead tgtLat brought).1
    b ∈ newlyArrived
      ∧ b ∉ expired
      ∧ (st1.epochStats r).counts.length = gridSteps + 1
      ∧ (st1.epochStats r).total = (st.epochStats r).total + newlyArrived.length + expired.length
      ∧ ∀ j : Fin (gridSteps + 1),
          (st1.epochStats r).lateCount j
            = (st.epochStats r).lateCount j
              + (newlyArrived.filter fun s =>
                  decide (latencyGrid p.maxLat j
                    < effDelayOf cfg p h st now seq capRead s r)).length
              + expired.length := by
  intro broughtBlocks start maxBrought top newlyArrived seen gap open1 effGrace
    expired st1
  have hb_new : b ∈ newlyArrived := List.mem_filter.mpr ⟨hb, decide_eq_true hnew⟩
  have hb_seen : b ∈ seen := List.mem_dedup.mpr (List.mem_append_right _ hb)
  have hmem_sortNat : ∀ (l : List ℕ) (x : ℕ), x ∈ sortNat l → x ∈ l := by
    have hins : ∀ (a : ℕ) (m : List ℕ) (x : ℕ), x ∈ insertSortedNat a m → x = a ∨ x ∈ m := by
      intro a m; induction m with
      | nil => intro x hx; exact Or.inl (List.mem_singleton.mp hx)
      | cons y ys ih =>
        intro x hx; unfold insertSortedNat at hx; split_ifs at hx
        · rcases List.mem_cons.mp hx with rfl | h'; exact Or.inl rfl; exact Or.inr h'
        · rcases List.mem_cons.mp hx with rfl | h'
          · exact Or.inr (List.mem_cons_self ..)
          · rcases ih x h' with rfl | h''
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ h'')
    intro l; induction l with
    | nil => intro _ hx; exact hx
    | cons a tl ih =>
      intro x hx
      rcases hins a (sortNat tl) x hx with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih x h')
  have hb_nexp : b ∉ expired := fun hmem =>
    (of_decide_eq_true
      (List.mem_filter.mp (hmem_sortNat _ b (List.mem_filter.mp hmem).1)).2) hb_seen
  have hnodup : (cfg.speakersOn h).Nodup := (List.nodup_finRange R).filter _
  have hfold_arr : ∀ (l : List ℕ) (acc : Fin R → SpeakerStats),
      (acc r).counts.length = gridSteps + 1 →
      let acc' := l.foldl (fun a s =>
        (cfg.speakersOn h).foldl (fun a2 r' =>
          Function.update a2 r' ((a2 r').recordRecovered p.maxLat
            (effDelayOf cfg p h st now seq capRead s r'))) a) acc
      (acc' r).counts.length = gridSteps + 1
        ∧ (acc' r).total = (acc r).total + l.length
        ∧ ∀ j : Fin (gridSteps + 1), (acc' r).lateCount j = (acc r).lateCount j
            + (l.filter fun s =>
                decide (latencyGrid p.maxLat j
                  < effDelayOf cfg p h st now seq capRead s r)).length := by
    intro l; induction l with
    | nil => intro _ ha; exact ⟨ha, by simp, fun _ => by simp⟩
    | cons s tl ih =>
      intro acc ha
      let stepAcc := (cfg.speakersOn h).foldl (fun a2 r' =>
        Function.update a2 r' ((a2 r').recordRecovered p.maxLat
          (effDelayOf cfg p h st now seq capRead s r'))) acc
      have hstep_r : stepAcc r = (acc r).recordRecovered p.maxLat
          (effDelayOf cfg p h st now seq capRead s r) :=
        foldl_update_speakers hnodup
          (fun r' x => x.recordRecovered p.maxLat (effDelayOf cfg p h st now seq capRead s r'))
          acc hr
      obtain ⟨hlen2, htot2, hlate2⟩ :=
        ih stepAcc (by rw [hstep_r, recordRecovered_counts_length, ha])
      refine ⟨hlen2,
        by rw [List.foldl_cons, htot2, hstep_r, recordRecovered_total, List.length_cons]; omega,
        fun j => ?_⟩
      rw [List.foldl_cons, hlate2 j, hstep_r, recordRecovered_lateCount hmax ha, List.filter_cons]
      by_cases hlt : latencyGrid p.maxLat j < effDelayOf cfg p h st now seq capRead s r
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq, List.length_cons]; omega
      · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true]; omega
  have hfold_exp : ∀ (l : List ℕ) (acc : Fin R → SpeakerStats),
      (acc r).counts.length = gridSteps + 1 →
      let acc' := l.foldl (fun a _ =>
        (cfg.speakersOn h).foldl (fun a2 r' =>
          Function.update a2 r' (a2 r').recordUnrecovered) a) acc
      (acc' r).counts.length = gridSteps + 1
        ∧ (acc' r).total = (acc r).total + l.length
        ∧ ∀ j : Fin (gridSteps + 1), (acc' r).lateCount j = (acc r).lateCount j + l.length := by
    intro l; induction l with
    | nil => intro _ ha; exact ⟨ha, by simp, fun _ => by simp⟩
    | cons s tl ih =>
      intro acc ha
      let stepAcc := (cfg.speakersOn h).foldl (fun a2 r' =>
        Function.update a2 r' (a2 r').recordUnrecovered) acc
      have hstep_r : stepAcc r = (acc r).recordUnrecovered :=
        foldl_update_speakers hnodup (fun _ x => x.recordUnrecovered) acc hr
      obtain ⟨hlen2, htot2, hlate2⟩ :=
        ih stepAcc (by rw [hstep_r, recordUnrecovered_counts_length, ha])
      exact ⟨hlen2,
        by rw [List.foldl_cons, htot2, hstep_r, recordUnrecovered_total, List.length_cons]; omega,
        fun j => by
          rw [List.foldl_cons, hlate2 j, hstep_r, recordUnrecovered_lateCount, List.length_cons]
          omega⟩
  have hst1_eq : st1.epochStats = expired.foldl (fun acc _ =>
      (cfg.speakersOn h).foldl (fun acc2 r' =>
        Function.update acc2 r' (acc2 r').recordUnrecovered) acc)
      (newlyArrived.foldl (fun acc s =>
        (cfg.speakersOn h).foldl (fun acc2 r' =>
          Function.update acc2 r' ((acc2 r').recordRecovered p.maxLat
            (effDelayOf cfg p h st now seq capRead s r'))) acc) st.epochStats) := by
    dsimp only [st1, receiveAudio, effDelayOf]; rw [ite_eq_left hready]
  obtain ⟨hlenA, htotA, hlateA⟩ := hfold_arr newlyArrived st.epochStats hlen
  obtain ⟨hlenE, htotE, hlateE⟩ := hfold_exp expired _ hlenA
  exact ⟨hb_new, hb_nexp, by rw [hst1_eq]; exact hlenE, by rw [hst1_eq, htotE, htotA],
    fun j => by rw [hst1_eq, hlateE j, hlateA j]⟩

/-! ### 3.4 Epoch-Observation Bridge to `PolynomialBufferOpt` and `Algorithm.chooseEpochLevels` -/

def recordOutcome (maxLat : ℝ) (s : SpeakerStats) : Option ℝ → SpeakerStats
  | some d => s.recordRecovered maxLat d
  | none => s.recordUnrecovered

def blockLateAt (L : ℝ) : Option ℝ → Bool
  | some d => decide (L < d)
  | none => true

def epochStatsOfList (maxLat : ℝ) (obs : List (Option ℝ)) : SpeakerStats :=
  obs.foldl (recordOutcome maxLat) SpeakerStats.empty

def empMissAt {N : ℕ} (obs : Fin N → Option ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun k : Fin N => blockLateAt x (obs k) = true).card : ℝ) / (N : ℝ)

theorem empMissAt_antitone {N : ℕ} (obs : Fin N → Option ℝ) : Antitone (empMissAt obs) := by
  intro x y hxy; unfold empMissAt
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  exact_mod_cast Finset.card_le_card fun k hk => by
    rw [Finset.mem_filter] at hk ⊢; refine ⟨hk.1, ?_⟩
    cases hok : obs k with
    | none => rfl
    | some d => rw [hok] at hk; exact decide_eq_true (lt_of_le_of_lt hxy (of_decide_eq_true hk.2))

private theorem foldl_recordOutcome_spec {maxLat : ℝ} (hmax : 0 ≤ maxLat)
    (obs : List (Option ℝ)) (s : SpeakerStats) (hlen : s.counts.length = gridSteps + 1) :
    (obs.foldl (recordOutcome maxLat) s).counts.length = gridSteps + 1
      ∧ (obs.foldl (recordOutcome maxLat) s).total = s.total + obs.length
      ∧ ∀ j : Fin (gridSteps + 1), (obs.foldl (recordOutcome maxLat) s).lateCount j
          = s.lateCount j + (obs.filter (blockLateAt (latencyGrid maxLat j))).length := by
  induction obs generalizing s with
  | nil => exact ⟨hlen, by simp, fun _ => by simp⟩
  | cons o tl ih =>
    cases o with
    | some d =>
      obtain ⟨hl2, ht2, hlt2⟩ := ih (s.recordRecovered maxLat d)
        (by rw [recordRecovered_counts_length, hlen])
      refine ⟨hl2,
        by rw [List.foldl_cons, recordOutcome, ht2, recordRecovered_total, List.length_cons]; omega,
        fun j => ?_⟩
      rw [List.foldl_cons, recordOutcome, hlt2 j, recordRecovered_lateCount hmax hlen,
        List.filter_cons, blockLateAt]
      by_cases hlt : latencyGrid maxLat j < d
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq, List.length_cons]; omega
      · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true]; omega
    | none =>
      obtain ⟨hl2, ht2, hlt2⟩ := ih s.recordUnrecovered hlen
      exact ⟨hl2,
        by
          rw [List.foldl_cons, recordOutcome, ht2, recordUnrecovered_total, List.length_cons]
          omega,
        fun j => by
          simp only [List.foldl_cons, recordOutcome, hlt2 j, recordUnrecovered_lateCount,
            List.filter_cons, blockLateAt, ↓reduceIte, List.length_cons]
          omega⟩

theorem epochStatsOfList_counts_length {maxLat : ℝ} (hmax : 0 ≤ maxLat) (obs : List (Option ℝ)) :
    (epochStatsOfList maxLat obs).counts.length = gridSteps + 1 :=
  (foldl_recordOutcome_spec hmax obs SpeakerStats.empty (by simp [SpeakerStats.empty])).1

theorem epochStatsOfList_total {maxLat : ℝ} (hmax : 0 ≤ maxLat) (obs : List (Option ℝ)) :
    (epochStatsOfList maxLat obs).total = obs.length := by
  simpa [epochStatsOfList, SpeakerStats.empty] using
    (foldl_recordOutcome_spec hmax obs SpeakerStats.empty (by simp [SpeakerStats.empty])).2.1

theorem epochStatsOfList_lateCount {maxLat : ℝ} (hmax : 0 ≤ maxLat) (obs : List (Option ℝ))
    (j : Fin (gridSteps + 1)) :
    (epochStatsOfList maxLat obs).lateCount j
      = (obs.filter (blockLateAt (latencyGrid maxLat j))).length := by
  have h := (foldl_recordOutcome_spec hmax obs SpeakerStats.empty
    (by simp [SpeakerStats.empty])).2.2 j
  have h0 : SpeakerStats.empty.lateCount j = 0 := by
    unfold SpeakerStats.empty SpeakerStats.lateCount SpeakerStats.recoveredAbove
      SpeakerStats.countAt
    dsimp only
    rw [zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      split_ifs
      · simp [List.getD_eq_getElem?_getD, i.isLt]
      · rfl
  rwa [h0, zero_add] at h

private theorem length_filter_ofFn {N : ℕ} {α : Type*} (f : Fin N → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length
      = (Finset.univ.filter fun k : Fin N => p (f k) = true).card := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    cases hp : p (f 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, List.length_cons, ih]

/-- **Exact equality between `SpeakerStats.empMissRate`, `empMissAt`, and
`PolynomialBufferOpt.empTailAvg`** for any epoch of `N > 0` block outcomes. -/
theorem epochStatsOfList_empMissRate_eq_empTailAvg {maxLat : ℝ} (hmax : 0 ≤ maxLat)
    {N : ℕ} (hN : 0 < N) (obs : Fin N → Option ℝ) (j : Fin (gridSteps + 1)) :
    (epochStatsOfList maxLat (List.ofFn obs)).empMissRate (K := ℝ) j
        = empMissAt obs (piecewiseGrid maxLat j)
      ∧ (epochStatsOfList maxLat (List.ofFn obs)).empMissRate (K := ℝ) j
        = empTailAvg (fun k j' (_ : Unit) =>
            if blockLateAt (piecewiseGrid maxLat j') (obs k) = true then (1 : ℝ) else 0)
            () j := by
  have htot : (epochStatsOfList maxLat (List.ofFn obs)).total = N := by
    rw [epochStatsOfList_total hmax, List.length_ofFn]
  have hlate : (epochStatsOfList maxLat (List.ofFn obs)).lateCount j
      = (Finset.univ.filter fun k : Fin N =>
          blockLateAt (piecewiseGrid maxLat j) (obs k) = true).card := by
    rw [epochStatsOfList_lateCount hmax, length_filter_ofFn]
    rfl
  have h1 : (epochStatsOfList maxLat (List.ofFn obs)).empMissRate (K := ℝ) j
      = empMissAt obs (piecewiseGrid maxLat j) := by
    unfold SpeakerStats.empMissRate empMissAt; rw [htot, ite_eq_right hN.ne', hlate]
  refine ⟨h1, h1.trans ?_⟩
  unfold empMissAt empTailAvg; rw [Finset.sum_boole, div_eq_inv_mul]

/-- **One-sided dominance by block-miss indicators:** every late/unrecovered block outcome bounded
by `missed k j` bounds `SpeakerStats.empMissRate` by `empTailAvg` of the `missed` indicators. -/
theorem epochStatsOfList_empMissRate_le_indicatorAvg {maxLat : ℝ} (hmax : 0 ≤ maxLat)
    {N : ℕ} (hN : 0 < N) (obs : Fin N → Option ℝ)
    (missed : Fin N → Fin (gridSteps + 1) → Prop) [∀ k j, Decidable (missed k j)]
    (hdom : ∀ k j, blockLateAt (piecewiseGrid maxLat j) (obs k) = true → missed k j)
    (j : Fin (gridSteps + 1)) :
    (epochStatsOfList maxLat (List.ofFn obs)).empMissRate (K := ℝ) j
      ≤ empTailAvg (fun k j' (_ : Unit) => if missed k j' then (1 : ℝ) else 0) () j := by
  rw [(epochStatsOfList_empMissRate_eq_empTailAvg hmax hN obs j).2]
  unfold empTailAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hdom k j h1) h2
  · exact zero_le_one
  · exact le_rfl

private theorem paramsOfTold_maxLat_ge (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) : (8 : ℝ) / 5 ≤ (paramsOfTold m lookahead c u adaptTime).maxLat :=
  le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)

private theorem gridDiscErr_nonneg_of_maxLat (c : Weights) (tgt maxLat : ℝ) :
    0 ≤ gridDiscErr c tgt maxLat (max (1 / 40) ((maxLat - 6 / 5) / 40)) := by
  unfold gridDiscErr
  have hΔ : 0 ≤ max (1 / 40) ((maxLat - 6 / 5) / 40) := le_trans (by norm_num) (le_max_left _ _)
  have h1 : 0 ≤ (c.latency : ℝ) * max (1 / 40) ((maxLat - 6 / 5) / 40) :=
    mul_nonneg c.latency.coe_nonneg hΔ
  have h2 : 0 ≤ 2 * (c.tracking : ℝ) * max (maxLat - tgt) 0
      * max (1 / 40) ((maxLat - 6 / 5) / 40) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c.tracking.coe_nonneg) (le_max_right _ _)) hΔ
  have h3 : 0 ≤ (c.sync : ℝ) * max (1 / 40) ((maxLat - 6 / 5) / 40) ^ 2 / 2 :=
    div_nonneg (mul_nonneg c.sync.coe_nonneg (sq_nonneg _)) (by norm_num)
  linarith

private theorem chooseEpochLevels_emp_opt (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {N : ℕ} (hN : 0 < N) (obs : Fin R → Fin N → Option ℝ) :
    let p := paramsOfTold m lookahead c u adaptTime
    let wEff : ℝ := p.weights.missed + p.weights.discontinuities
    let D_emp : Fin R → ℝ → ℝ := fun r x => wEff * empMissAt (obs r) x
    (8 : ℝ) / 5 ≤ p.maxLat
      ∧ 0 ≤ gridDiscErr c m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
      ∧ chooseEpochLevels (ToldConfig.ofTold m) p
          (fun r => epochStatsOfList p.maxLat (List.ofFn (obs r)))
          = coupledGridOpt c m.targetLatency (piecewiseGrid p.maxLat) D_emp
      ∧ ∀ L_ref : Fin R → ℝ, (∀ r, 0 ≤ L_ref r ∧ L_ref r ≤ p.maxLat) →
          coupledObj R c m.targetLatency D_emp
              (chooseEpochLevels (ToldConfig.ofTold m) p
                fun r => epochStatsOfList p.maxLat (List.ofFn (obs r)))
            ≤ coupledObj R c m.targetLatency D_emp L_ref
              + gridDiscErr c m.targetLatency p.maxLat
                  (max (1 / 40) ((p.maxLat - 6 / 5) / 40)) := by
  intro p wEff D_emp
  have hmax8 : (8 : ℝ) / 5 ≤ p.maxLat := paramsOfTold_maxLat_ge m lookahead c u adaptTime
  have hmax : 0 ≤ p.maxLat := by linarith
  have hwEff : 0 ≤ wEff := by
    have hcb : (0 : ℝ) < ((ToldConfig.ofTold m).capBlock : ℝ) := by
      unfold ToldConfig.capBlock; exact_mod_cast (show 0 < max 1 (m.devBlockSize none) by omega)
    exact add_nonneg (mul_nonneg c.missed.coe_nonneg m.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg m.rate_pos.le hcb.le))
  have hdisc := gridDiscErr_nonneg_of_maxLat c m.targetLatency p.maxLat
  have hchoose := chooseEpochLevels_eq_coupledGridOpt m lookahead c u adaptTime
    (fun r => epochStatsOfList p.maxLat (List.ofFn (obs r)))
    (fun r => epochStatsOfList_counts_length hmax _) D_emp fun r j => by
      dsimp only [D_emp, epochDelayCost, wEff]
      rw [(epochStatsOfList_empMissRate_eq_empTailAvg hmax hN (obs r) j).1]
  refine ⟨hmax8, hdisc, hchoose, fun L_ref hL_ref => ?_⟩
  rw [hchoose]
  exact coupledObj_coupledGridOpt_piecewiseGrid_le c m.targetLatency hmax8
    (fun r _ _ _ _ hxy => mul_le_mul_of_nonneg_left (empMissAt_antitone (obs r) hxy) hwEff)
    L_ref hL_ref

/-- **End-to-end ERM excess-risk bridge for `Algorithm.chooseEpochLevels`** against ANY
continuous reference level vector `L_ref ∈ [0, p.maxLat]^R`. -/
theorem chooseEpochLevels_coupledObj_erm_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {N : ℕ} (hN : 0 < N) (obs : Fin R → Ω → Fin N → Option ℝ)
    (D_true : Fin R → ℝ → ℝ) (L_ref : Fin R → ℝ)
    (hL_ref : ∀ r, 0 ≤ L_ref r ∧ L_ref r ≤ (paramsOfTold m lookahead c u adaptTime).maxLat)
    {ε M_cap p_fail : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M_cap) (hp : 0 ≤ p_fail)
    (hghat_int : Integrable (fun ω =>
      let p := paramsOfTold m lookahead c u adaptTime
      coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p fun r =>
          epochStatsOfList p.maxLat (List.ofFn (obs r ω)))) P)
    (hbound : ∀ L : Fin R → ℝ,
      (∀ r, 0 ≤ L r ∧ L r ≤ (paramsOfTold m lookahead c u adaptTime).maxLat) →
      0 ≤ coupledObj R c m.targetLatency D_true L
        ∧ coupledObj R c m.targetLatency D_true L ≤ M_cap)
    (hbad :
      let p := paramsOfTold m lookahead c u adaptTime
      let D_emp : Ω → Fin R → ℝ → ℝ := fun ω r x =>
        (p.weights.missed + p.weights.discontinuities) * empMissAt (obs r ω) x
      P {ω | (∃ idx : Fin R → Fin (gridSteps + 1),
            ε < coupledObj R c m.targetLatency D_true
                  (fun r => piecewiseGrid p.maxLat (idx r))
                - coupledObj R c m.targetLatency (D_emp ω)
                  (fun r => piecewiseGrid p.maxLat (idx r)))
          ∨ ε < coupledObj R c m.targetLatency (D_emp ω) L_ref
              - coupledObj R c m.targetLatency D_true L_ref}
        ≤ ENNReal.ofReal p_fail) :
    let p := paramsOfTold m lookahead c u adaptTime
    ∫ ω, coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p fun r =>
          epochStatsOfList p.maxLat (List.ofFn (obs r ω))) ∂P
      ≤ coupledObj R c m.targetLatency D_true L_ref
        + gridDiscErr c m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
        + 2 * ε + M_cap * p_fail := by
  intro p
  let D_emp : Ω → Fin R → ℝ → ℝ := fun ω r x =>
    (p.weights.missed + p.weights.discontinuities) * empMissAt (obs r ω) x
  have hsetup := fun ω => chooseEpochLevels_emp_opt m lookahead c u adaptTime hN (fun r => obs r ω)
  have hmax8 : (8 : ℝ) / 5 ≤ p.maxLat := paramsOfTold_maxLat_ge m lookahead c u adaptTime
  have hmax : 0 ≤ p.maxLat := by linarith
  have hdisc := gridDiscErr_nonneg_of_maxLat c m.targetLatency p.maxLat
  let levelOf : Option (Fin R → Fin (gridSteps + 1)) → Fin R → ℝ
    | none => L_ref
    | some idx => fun r => piecewiseGrid p.maxLat (idx r)
  let g_hat : Ω → Option (Fin R → Fin (gridSteps + 1)) := fun ω =>
    some (coupledGridIdx c m.targetLatency (piecewiseGrid p.maxLat) (D_emp ω))
  have hghat_eq : ∀ ω, levelOf (g_hat ω) = chooseEpochLevels (ToldConfig.ofTold m) p
      (fun r => epochStatsOfList p.maxLat (List.ofFn (obs r ω))) := fun ω => (hsetup ω).2.2.1.symm
  have hres := integral_erm_trueObj_le_of_event (P := P)
    (J_true := fun _ i => coupledObj R c m.targetLatency D_true (levelOf i))
    (g_hat := g_hat) (i_ref := fun _ => none)
    (E_bad := {ω | (∃ idx : Fin R → Fin (gridSteps + 1),
          ε < coupledObj R c m.targetLatency D_true
                (fun r => piecewiseGrid p.maxLat (idx r))
              - coupledObj R c m.targetLatency (D_emp ω)
                (fun r => piecewiseGrid p.maxLat (idx r)))
        ∨ ε < coupledObj R c m.targetLatency (D_emp ω) L_ref
            - coupledObj R c m.targetLatency D_true L_ref})
    hdisc hε hM hp (by simpa only [hghat_eq] using hghat_int) (integrable_const _)
    (fun _ => (hbound L_ref hL_ref).1)
    (fun ω => (hbound (levelOf (g_hat ω)) fun r =>
      ⟨piecewiseGrid_nonneg hmax _, piecewiseGrid_le_maxLat hmax _⟩).2)
    (fun ω hnot => by
      simp only [Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
      have h1 :=
        hnot.1 (coupledGridIdx c m.targetLatency (piecewiseGrid p.maxLat) (D_emp ω))
      have h3 := (hsetup ω).2.2.2 L_ref hL_ref
      rw [← hghat_eq ω] at h3
      dsimp only [g_hat, levelOf] at h3 ⊢
      linarith [hnot.2])
    hbad
  simpa only [hghat_eq, levelOf, integral_const, probReal_univ, one_smul] using hres

/-- Direct grid-reference bridge calling `PolynomialBufferOpt.integral_erm_trueObj_le_of_oneSided`
on `Fin R → Fin (gridSteps + 1)`. -/
theorem chooseEpochLevels_coupledObj_erm_le_of_gridRef {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {N : ℕ} (hN : 0 < N) (obs : Fin R → Ω → Fin N → Option ℝ)
    (D_true : Fin R → ℝ → ℝ) (idx_ref : Fin R → Fin (gridSteps + 1))
    {ε M_cap p_fail : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M_cap) (hp : 0 ≤ p_fail)
    (hghat_int : Integrable (fun ω =>
      let p := paramsOfTold m lookahead c u adaptTime
      coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p fun r =>
          epochStatsOfList p.maxLat (List.ofFn (obs r ω)))) P)
    (hbound : ∀ idx : Fin R → Fin (gridSteps + 1),
      let p := paramsOfTold m lookahead c u adaptTime
      0 ≤ coupledObj R c m.targetLatency D_true
            (fun r => piecewiseGrid p.maxLat (idx r))
        ∧ coupledObj R c m.targetLatency D_true
            (fun r => piecewiseGrid p.maxLat (idx r)) ≤ M_cap)
    (hbad :
      let p := paramsOfTold m lookahead c u adaptTime
      let D_emp : Ω → Fin R → ℝ → ℝ := fun ω r x =>
        (p.weights.missed + p.weights.discontinuities) * empMissAt (obs r ω) x
      let J_true : (Fin R → Fin (gridSteps + 1)) → ℝ := fun idx =>
        coupledObj R c m.targetLatency D_true (fun r => piecewiseGrid p.maxLat (idx r))
      let J_emp : Ω → (Fin R → Fin (gridSteps + 1)) → ℝ := fun ω idx =>
        coupledObj R c m.targetLatency (D_emp ω) (fun r => piecewiseGrid p.maxLat (idx r))
      P {ω | (∃ idx, ε < J_true idx - J_emp ω idx)
          ∨ ε < J_emp ω idx_ref - J_true idx_ref}
        ≤ ENNReal.ofReal p_fail) :
    let p := paramsOfTold m lookahead c u adaptTime
    ∫ ω, coupledObj R c m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p fun r =>
          epochStatsOfList p.maxLat (List.ofFn (obs r ω))) ∂P
      ≤ coupledObj R c m.targetLatency D_true
          (fun r => piecewiseGrid p.maxLat (idx_ref r))
        + gridDiscErr c m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
        + 2 * ε + M_cap * p_fail := by
  intro p
  have hmax8 : (8 : ℝ) / 5 ≤ p.maxLat := paramsOfTold_maxLat_ge m lookahead c u adaptTime
  have hmax : 0 ≤ p.maxLat := by linarith
  have hdisc := gridDiscErr_nonneg_of_maxLat c m.targetLatency p.maxLat
  let D_emp : Ω → Fin R → ℝ → ℝ := fun ω r x =>
    (p.weights.missed + p.weights.discontinuities) * empMissAt (obs r ω) x
  have hsetup := fun ω => chooseEpochLevels_emp_opt m lookahead c u adaptTime hN (fun r => obs r ω)
  let g_hat : Ω → Fin R → Fin (gridSteps + 1) := fun ω =>
    coupledGridIdx c m.targetLatency (piecewiseGrid p.maxLat) (D_emp ω)
  have hghat_eq : ∀ ω, (fun r => piecewiseGrid p.maxLat (g_hat ω r))
      = chooseEpochLevels (ToldConfig.ofTold m) p
          (fun r => epochStatsOfList p.maxLat (List.ofFn (obs r ω))) :=
    fun ω => (hsetup ω).2.2.1.symm
  have hL_ref : ∀ r, 0 ≤ piecewiseGrid p.maxLat (idx_ref r)
      ∧ piecewiseGrid p.maxLat (idx_ref r) ≤ p.maxLat := fun r =>
    ⟨piecewiseGrid_nonneg hmax _, piecewiseGrid_le_maxLat hmax _⟩
  let Jt : Ω → (Fin R → Fin (gridSteps + 1)) → ℝ := fun _ idx =>
    coupledObj R c m.targetLatency D_true (fun r => piecewiseGrid p.maxLat (idx r))
  let Je : Ω → (Fin R → Fin (gridSteps + 1)) → ℝ := fun ω idx =>
    coupledObj R c m.targetLatency (D_emp ω) (fun r => piecewiseGrid p.maxLat (idx r))
  have hopt : ∀ ω, Je ω (g_hat ω) ≤ Je ω idx_ref
      + gridDiscErr c m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40)) :=
    fun ω => by dsimp only [Je]; rw [hghat_eq ω]; exact (hsetup ω).2.2.2 _ hL_ref
  have hres := integral_erm_trueObj_le_of_oneSided (P := P) (J_true := Jt) (J_emp := Je)
    (g_hat := g_hat) (i_ref := fun _ => idx_ref)
    hdisc hε hM hp (by simpa only [Jt, hghat_eq] using hghat_int) (integrable_const _)
    hopt (fun _ idx => hbound idx) hbad
  simpa only [Jt, hghat_eq, integral_const, probReal_univ, one_smul] using hres

end AlgorithmDecodingBridge

end Unisono.Solutions.Adaptive
