/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingEndToEndObs
public import Unisono.Spec.Limits
public import Unisono.Solutions.Controller.Combined
public import Unisono.Solutions.Core

/-!
# End-to-end star-topology asymmetry lower bound in `StreamingWorld`

Every star-topology solution (`τ.IsStar m.sender`) communicates only over links
incident to `m.sender`. Shifting host timelines via `Draw.starGaugeShift`—which
shifts every host-indexed disturbance process and clock offset while modifying
only the **star** link splits (`i = m.sender ∨ j = m.sender`) and leaving all
direct receiver-to-receiver splits untouched—leaves every star solution's
playback invariant (`Solution.plays_starGaugeShift_eq`), without any peer-link
polytope constraint.

Consequently, every compared star solution suffers the strictly larger
independent star-only Bayes asymmetry floor `interiorProb m f * starAsymRisk m f c`
directly on `τ.expectedCost` in EVERY member `f : Member m` of `StreamingWorld`
(with all disturbance processes active simultaneously), parametrically in
`m : Told H R`, `f : Member m`, and `c : Weights`:

* `Draw.starGaugeShift`, `Draw.Regular.starGaugeShift`,
  `Solution.plays_starGaugeShift_eq`: star-only gauge transformation on `Draw H R`
  and exact playback invariance for every `τ.IsStar m.sender`.
* `starShiftBox`, `starSplitPrior`, `starFiberMeasure`, `starBayesShift`,
  `starAsymRiskAt`, `starAsymRisk`, `starFiberMeasure_eq_withDensity`: independent
  star-link `Beta(m.pairShape m.sender h, m.pairShape m.sender h)` fiber posterior
  and Bayes asymmetry risk, respecting per-link split shapes (e.g. tight wired
  and loose wireless links in the same deployment).
* `lintegral_starGaugeFiber_le`: master star-only gauge-fiber expectation
  inequality on `interiorOffsets m f`.
* `Compared.star_asymmetry_lower_bound`: end-to-end `expectedCost` lower bound
  `interiorProb m f * starAsymRisk m f c ≤ τ.expectedCost P world lookahead c`
  for every compared star solution in every member `f` of `StreamingWorld`.
* `starAsymRisk_two_speakers` and `starAsymRisk_two_speakers_sync`: exact closed
  forms for two remote speakers with arbitrary per-pair shapes
  `m.pairShape m.sender (m.host 0)`, `m.pairShape m.sender (m.host 1)`, arbitrary
  round-trip times, and arbitrary weights `c : Weights`.
* Direct weight-parametric instantiations on the repository's star solutions
  whenever compared: `fixedDelay_star_asymmetry_lower_bound`,
  `controller_star_asymmetry_lower_bound`,
  `combined_star_asymmetry_lower_bound`, and
  `core_no_peers_star_asymmetry_lower_bound`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Baseline

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## 1. Star-only gauge transformation on `Draw H R` -/

/-- Star-only gauge transformation of a draw `d` by per-host timeline shifts `Δ`:
shifts all host-indexed disturbance processes via `Draw.shiftBy` and host clock
offsets via `Draw.offsetShift`, while modifying `split i j` **only** on star
links (`i = m.sender ∨ j = m.sender`). Direct peer splits stay untouched. -/
def Draw.starGaugeShift [DecidableEq H] (m : Told H R) (f : Member m)
    (Δ : H → ℝ) (d : Draw H R) : Draw H R :=
  let d₁ := d.shiftBy m (fun h => -Δ h)
  { d₁ with
    split := fun i j =>
      if i = m.sender ∨ j = m.sender then d.split i j + (Δ j - Δ i) / f.roundTrip i j
      else d.split i j
    offset := fun h => d.offset h + d.offsetShift f h (Δ h) }

/-- Jointly measurable version of `Draw.starGaugeShift`. -/
def Draw.starGaugeShiftM [DecidableEq H] (m : Told H R) (f : Member m)
    (Δ : H → ℝ) (d : Draw H R) : Draw H R :=
  let d₁ := d.shiftByM m (fun h => -Δ h)
  { d₁ with
    split := fun i j =>
      if i = m.sender ∨ j = m.sender then d.split i j + (Δ j - Δ i) / f.roundTrip i j
      else d.split i j
    offset := fun h => d.offset h + d.clockAdvanceAtM f h (-Δ h) }

theorem measurable_starGaugeShiftM [DecidableEq H] (m : Told H R) (f : Member m) :
    Measurable fun p : Draw H R × (H → ℝ) => Draw.starGaugeShiftM m f p.2 p.1 := by
  have hneg : Measurable fun p : Draw H R × (H → ℝ) => fun h : H => -p.2 h :=
    measurable_pi_iff.mpr fun h => measurable_neg.comp ((measurable_pi_apply h).comp measurable_snd)
  have harg_sh : Measurable fun p : Draw H R × (H → ℝ) => (p.1, fun h : H => -p.2 h) :=
    measurable_fst.prodMk hneg
  have hsh := (measurable_shiftByM m).comp harg_sh
  refine measurable_draw ?_ ?_
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).logRate
        exact measurable_draw_logRate.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).wander
        exact measurable_draw_wander.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).deviceLogRate
        exact measurable_draw_deviceLogRate.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).deviceWander
        exact measurable_draw_deviceWander.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).reportError
        exact measurable_draw_reportError.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).deviceJitter
        exact measurable_draw_deviceJitter.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).jitterCount
        exact measurable_draw_jitterCount.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).jitterLevel
        exact measurable_draw_jitterLevel.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).linkPaused
        exact measurable_draw_linkPaused.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).outage
        exact measurable_draw_outage.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).dropped
        exact measurable_draw_dropped.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).hostPaused
        exact measurable_draw_hostPaused.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).reportQuant
        exact measurable_draw_reportQuant.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).reportOutlier
        exact measurable_draw_reportOutlier.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).txJitterCount
        exact measurable_draw_txJitterCount.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).txJitterLevel
        exact measurable_draw_txJitterLevel.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).rxJitterCount
        exact measurable_draw_rxJitterCount.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).rxJitterLevel
        exact measurable_draw_rxJitterLevel.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).pktJitter
        exact measurable_draw_pktJitter.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).mediumStorm
        exact measurable_draw_mediumStorm.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).stormLoss
        exact measurable_draw_stormLoss.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).channelStorm
        exact measurable_draw_channelStorm.comp hsh)
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hsp : Measurable fun p : Draw H R × (H → ℝ) => p.1.split i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_split)).comp
        measurable_fst
    by_cases hst : i = m.sender ∨ j = m.sender
    · simp only [Draw.starGaugeShiftM, hst, ite_true]
      have hdi : Measurable fun p : Draw H R × (H → ℝ) => p.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      have hdj : Measurable fun p : Draw H R × (H → ℝ) => p.2 j :=
        (measurable_pi_apply j).comp measurable_snd
      exact hsp.add ((hdj.sub hdi).div_const (f.roundTrip i j))
    · simp only [Draw.starGaugeShiftM, hst, ite_false]
      exact hsp
  · refine measurable_pi_iff.mpr fun h => ?_
    have hoff : Measurable fun p : Draw H R × (H → ℝ) => p.1.offset h :=
      ((measurable_pi_apply h).comp measurable_draw_offset).comp measurable_fst
    have hdh : Measurable fun p : Draw H R × (H → ℝ) => -p.2 h :=
      measurable_neg.comp ((measurable_pi_apply h).comp measurable_snd)
    have hca := (measurable_clockAdvanceAtM f h).comp (measurable_fst.prodMk hdh)
    exact hoff.add hca

theorem Draw.starGaugeShiftM_eq_starGaugeShift [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hs : d.Shaped f) (Δ : H → ℝ) :
    Draw.starGaugeShiftM m f Δ d = Draw.starGaugeShift m f Δ d := by
  have hsh := Draw.shiftByM_eq_shiftBy (m := m) (d := d) (fun h => -Δ h)
    hs.wander_continuous hs.deviceWander_continuous hs.reportError_continuous
    hs.jitterCount_right hs.linkPaused_right hs.outage_right hs.hostPaused_right
    hs.txJitterCount_right hs.rxJitterCount_right hs.mediumStorm_right hs.stormLoss_right
    hs.channelStorm_right
  have hoff : (fun h => d.offset h + d.clockAdvanceAtM f h (-Δ h))
      = fun h => d.offset h + d.offsetShift f h (Δ h) := by
    funext h
    rw [Draw.clockAdvanceAtM_eq_offsetShift hs.wander_continuous h (Δ h)]
  unfold Draw.starGaugeShiftM Draw.starGaugeShift
  dsimp only
  rw [hsh, hoff]

private theorem tame_shift_sub {X : Time → ℝ} (ht : GenerativeWorld.Tame X)
    (hmono : Monotone X) (c : Time) :
    GenerativeWorld.Tame (fun u => X (u + c) - X c) := by
  obtain ⟨B, hB⟩ := ht
  refine ⟨⌈max 0 (X c - X 0)⌉₊ + B + ⌈max 0 (-c)⌉₊, fun n => ?_⟩
  set k := ⌈max 0 (-c)⌉₊
  have hk : -c ≤ (k : ℝ) := (le_max_right 0 (-c)).trans (Nat.le_ceil _)
  have hm : -(↑(n + k) : ℝ) ≤ -(n : ℝ) + c := by push_cast; linarith
  have hXm : X (-(↑(n + k) : ℝ)) ≤ X (-(n : ℝ) + c) := hmono hm
  have hBn := hB (n + k)
  have hXc : X c - X 0 ≤ (⌈max 0 (X c - X 0)⌉₊ : ℝ) :=
    (le_max_right 0 _).trans (Nat.le_ceil _)
  have hsub : (X (0 + c) - X c) - (X (-(n : ℝ) + c) - X c) - (n : ℝ)
      = (X c - X 0) + (X 0 - X (-(↑(n + k) : ℝ)) - ↑(n + k))
        + (X (-(↑(n + k) : ℝ)) - X (-(n : ℝ) + c)) + (k : ℝ) := by
    rw [zero_add]; push_cast; ring
  rw [hsub]
  push_cast at hXm hBn ⊢
  linarith

/-- `Draw.starGaugeShift` preserves `Draw.Regular` whenever **only the star splits**
stay in `(0, 1)` (no peer-link polytope constraint). -/
theorem Draw.Regular.starGaugeShift [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ)
    (hsplit : ∀ i j, (i = m.sender ∨ j = m.sender) →
      d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1) :
    (Draw.starGaugeShift m f Δ d).Regular f where
  split_mem i j := by
    dsimp only [Draw.starGaugeShift]
    split_ifs with hst
    · exact hsplit i j hst
    · exact hr.split_mem i j
  logRate_mem h := hr.logRate_mem h
  wander_continuous h k :=
    (hr.wander_continuous h k).comp (continuous_id.add continuous_const)
  deviceLogRate_mem x := hr.deviceLogRate_mem x
  deviceWander_continuous x k :=
    (hr.deviceWander_continuous x k).comp (continuous_id.add continuous_const)
  deviceJitter_nonneg x b := hr.deviceJitter_nonneg x b
  jitter_nonneg i j n := hr.jitter_nonneg i j _
  txJitter_nonneg h n := hr.txJitter_nonneg h _
  rxJitter_nonneg h n := hr.rxJitter_nonneg h _
  pktJitter_nonneg i j q := hr.pktJitter_nonneg i j q
  linkPaused_monotone i j a b hab := by
    dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
    exact sub_le_sub_right (hr.linkPaused_monotone i j (by linarith)) _
  linkPaused_tame i j := tame_shift_sub (hr.linkPaused_tame i j) (hr.linkPaused_monotone i j) (-Δ i)
  hostPaused_monotone h a b hab := by
    dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
    exact sub_le_sub_right (hr.hostPaused_monotone h (by linarith)) _
  hostPaused_tame h := tame_shift_sub (hr.hostPaused_tame h) (hr.hostPaused_monotone h) (-Δ h)

/-- `Draw.starGaugeShift` preserves `Draw.Shaped` whenever only the star splits
stay in `(0, 1)`. -/
theorem Draw.Shaped.starGaugeShift [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hs : d.Shaped f) (Δ : H → ℝ)
    (hsplit : ∀ i j, (i = m.sender ∨ j = m.sender) →
      d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1) :
    (Draw.starGaugeShift m f Δ d).Shaped f := by
  have hright : ∀ (X : Time → ℝ) (c : ℝ),
      (∀ t, ContinuousWithinAt X (Set.Ici t) t) →
      ∀ t, ContinuousWithinAt (fun u => X (u + c) - X c) (Set.Ici t) t := fun X c hX t => by
    have hmaps : Set.MapsTo (fun u : ℝ => u + c) (Set.Ici t) (Set.Ici (t + c)) := fun u hu => by
      simp only [Set.mem_Ici] at hu ⊢; linarith
    have hcont_add : ContinuousWithinAt (fun u : ℝ => u + c) (Set.Ici t) t :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hcomp : ContinuousWithinAt (fun u : ℝ => X (u + c)) (Set.Ici t) t :=
      ContinuousWithinAt.comp (g := X) (f := fun u => u + c) (hX (t + c)) hcont_add hmaps
    exact hcomp.sub continuousWithinAt_const
  exact
    { split_swap := fun i j => by
        dsimp only [Draw.starGaugeShift]
        by_cases hst : i = m.sender ∨ j = m.sender
        · have hst' : j = m.sender ∨ i = m.sender := hst.symm
          rw [ite_eq_left hst, ite_eq_left hst', f.roundTrip_symm j i]
          have hsw := hs.split_swap i j
          have hneg : (Δ i - Δ j) / f.roundTrip i j = -((Δ j - Δ i) / f.roundTrip i j) := by ring
          linarith
        · have hst' : ¬ (j = m.sender ∨ i = m.sender) := fun hji => hst hji.symm
          rw [ite_eq_right hst, ite_eq_right hst']
          exact hs.split_swap i j
      split_mem := fun i j => by
        dsimp only [Draw.starGaugeShift]
        split_ifs with hst
        · exact hsplit i j hst
        · exact hs.split_mem i j
      logRate_mem := hs.logRate_mem
      wander_continuous := fun h k =>
        (hs.wander_continuous h k).comp (continuous_id.add continuous_const)
      deviceLogRate_mem := hs.deviceLogRate_mem
      deviceWander_continuous := fun x k =>
        (hs.deviceWander_continuous x k).comp (continuous_id.add continuous_const)
      reportError_continuous := fun x =>
        (hs.reportError_continuous x).comp (continuous_id.add continuous_const)
      reportQuant_mem := hs.reportQuant_mem
      deviceJitter_nonneg := hs.deviceJitter_nonneg
      txJitterLevel_nonneg := fun h n => hs.txJitterLevel_nonneg h _
      txJitterCount_zero := fun h => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      txJitterCount_monotone := fun h a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.txJitterCount_monotone h (by linarith)) _
      txJitterCount_right := fun h t =>
        hright (d.txJitterCount h) (-Δ h) (hs.txJitterCount_right h) t
      rxJitterLevel_nonneg := fun h n => hs.rxJitterLevel_nonneg h _
      rxJitterCount_zero := fun h => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      rxJitterCount_monotone := fun h a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.rxJitterCount_monotone h (by linarith)) _
      rxJitterCount_right := fun h t =>
        hright (d.rxJitterCount h) (-Δ h) (hs.rxJitterCount_right h) t
      pktJitter_nonneg := hs.pktJitter_nonneg
      jitterLevel_nonneg := fun i j n => hs.jitterLevel_nonneg i j _
      jitterCount_zero := fun i j => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      jitterCount_monotone := fun i j a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.jitterCount_monotone i j (by linarith)) _
      jitterCount_right := fun i j t =>
        hright (d.jitterCount i j) (-Δ i) (hs.jitterCount_right i j) t
      linkPaused_zero := fun i j => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      linkPaused_monotone := fun i j a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.linkPaused_monotone i j (by linarith)) _
      linkPaused_right := fun i j t =>
        hright (d.linkPaused i j) (-Δ i) (hs.linkPaused_right i j) t
      outage_zero := fun i j => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      outage_monotone := fun i j a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.outage_monotone i j (by linarith)) _
      outage_right := fun i j t =>
        hright (d.outage i j) (-Δ i) (hs.outage_right i j) t
      hostPaused_zero := fun h => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      hostPaused_monotone := fun h a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.hostPaused_monotone h (by linarith)) _
      hostPaused_right := fun h t =>
        hright (d.hostPaused h) (-Δ h) (hs.hostPaused_right h) t
      mediumStorm_zero := fun h => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      mediumStorm_monotone := fun h a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.mediumStorm_monotone h (by linarith)) _
      mediumStorm_right := fun h t =>
        hright (d.mediumStorm h) (-Δ h) (hs.mediumStorm_right h) t
      stormLoss_zero := fun i j => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      stormLoss_monotone := fun i j a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.stormLoss_monotone i j (by linarith)) _
      stormLoss_right := fun i j t =>
        hright (d.stormLoss i j) (-Δ i) (hs.stormLoss_right i j) t
      channelStorm_zero := by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      channelStorm_monotone := fun a b hab => by
        dsimp only [Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.channelStorm_monotone (by linarith)) _
      channelStorm_right := fun t =>
        hright d.channelStorm (-Δ m.sender) hs.channelStorm_right t }

/-! ## 2. Exact world components and star playback invariance under `starGaugeShift` -/

theorem hstar_of_starGaugeShift [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ)
    (hsplit : ∀ i j, (i = m.sender ∨ j = m.sender) →
      0 < d.split i j + (Δ j - Δ i) / f.roundTrip i j) :
    ∀ i j s q a, (i = (drawWorld m f hex d hr).sender ∨ j = (drawWorld m f hex d hr).sender) →
      (drawWorld m f hex d hr).network.deliver i j s q = some a →
      s + Δ i < (drawWorld m f hex d hr).network.reach i j s q + Δ j := by
  intro i j s q a hst _
  have hB := drawWorld_builds m f hex d hr
  rw [hB.sender_eq] at hst
  rw [hB.reach]
  have hrx : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := hr.rxJitter_nonneg j _
  unfold Draw.reaches Draw.arrivesAtRx Draw.released Draw.leaves at hrx ⊢
  have hb1 : 0 ≤ GenerativeWorld.backlog (d.hostPaused i) s := backlog_nonneg _ _
  have hb2 : 0 ≤ GenerativeWorld.backlog (d.linkPaused i j)
      (s + GenerativeWorld.backlog (d.hostPaused i) s) := backlog_nonneg _ _
  have hj : 0 ≤ d.jitter i j
      (s + GenerativeWorld.backlog (d.hostPaused i) s
        + GenerativeWorld.backlog (d.linkPaused i j)
            (s + GenerativeWorld.backlog (d.hostPaused i) s)) := hr.jitter_nonneg i j _
  have hsb : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i)
      (s + GenerativeWorld.backlog (d.hostPaused i) s) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling i j
      * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1
      + (if 0 < GenerativeWorld.backlog (d.mediumStorm i)
          (s + GenerativeWorld.backlog (d.hostPaused i) s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0))
      * d.jitter i j
          (s + GenerativeWorld.backlog (d.hostPaused i) s
            + GenerativeWorld.backlog (d.linkPaused i j)
                (s + GenerativeWorld.backlog (d.hostPaused i) s)) := by
    refine mul_nonneg ?_ hj
    have hsf : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i)
        (s + GenerativeWorld.backlog (d.hostPaused i) s)
      then f.stormJitterFactor i j else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg i j
      · exact le_rfl
    have hcf : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
      then f.channelJitterFactor i j else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg i j
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter i (s + GenerativeWorld.backlog (d.hostPaused i) s) :=
    hr.txJitter_nonneg i _
  have hpkt : 0 ≤ d.pktJitter i j q := hr.pktJitter_nonneg i j q
  have hrt : 0 < f.roundTrip i j := f.roundTrip_pos i j
  have hsp : 0 < (d.split i j + (Δ j - Δ i) / f.roundTrip i j) * f.roundTrip i j :=
    mul_pos (hsplit i j hst) hrt
  have hsp' : (d.split i j + (Δ j - Δ i) / f.roundTrip i j) * f.roundTrip i j
      = d.split i j * f.roundTrip i j + (Δ j - Δ i) := by
    field_simp [hrt.ne']
  rw [hsp'] at hsp
  linarith

/-- On every non-network field (`clock`, `source`, `speaker`, `target`) and on
every star link (`i = m.sender ∨ j = m.sender`), `drawWorld` of
`Draw.starGaugeShift m f Δ d` agrees identically with `shiftStarKeepPeers` of
`drawWorld` of `d`. -/
theorem drawWorld_starGaugeShift_parts [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (Δ : H → ℝ) (hΔs : Δ m.sender = 0)
    (hsplit : ∀ i j, (i = m.sender ∨ j = m.sender) →
      d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j, (i = m.sender ∨ j = m.sender) →
      ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ)) :
    let w := drawWorld m f hex d hr
    let w' := drawWorld m f hex (Draw.starGaugeShift m f Δ d)
      (Draw.Regular.starGaugeShift hr Δ hsplit)
    let wS := shiftStarKeepPeers w Δ
      (hstar_of_starGaugeShift hex hr Δ fun i j h => (hsplit i j h).1)
    w'.clock = wS.clock ∧ w'.source = w.source ∧ w'.speaker = wS.speaker ∧ w'.target = w.target ∧
      ∀ i j s q, (i = m.sender ∨ j = m.sender) →
        w'.network.deliver i j s q = wS.network.deliver i j s q
          ∧ w'.network.reach i j s q = wS.network.reach i j s q := by
  intro w w' wS
  set d' := Draw.starGaugeShift m f Δ d
  have hr' : d'.Regular f := Draw.Regular.starGaugeShift hr Δ hsplit
  have hB := drawWorld_builds m f hex d hr
  have hB' := drawWorld_builds m f hex d' hr'
  have hread : ∀ h t, d'.reading f h t = d.reading f h (t - Δ h) := fun h t =>
    d.reading_gaugeShift hr Δ h t
  have hdev : ∀ x t₁ t₂,
      d'.deviceReading f x (t₂ + Δ (m.deviceHost x))
        - d'.deviceReading f x (t₁ + Δ (m.deviceHost x))
        = d.deviceReading f x t₂ - d.deviceReading f x t₁ := fun x t₁ t₂ =>
    d.deviceReading_sub_gaugeShift hr Δ x t₁ t₂
  let wHyb : World H R := { wS with network := w'.network }
  have hBhyb : Builds m f d' wHyb :=
    { rate_eq := hB.rate_eq
      sender_eq := hB.sender_eq
      host_eq := hB.host_eq
      clock := fun h t => by
        change (w.clock h).read (t - Δ h) = d'.reading f h t
        rw [hB.clock h (t - Δ h), hread h t]
      capture_start := by
        change (w.clock w.sender).read (w.source.capture 0 - Δ w.sender) = f.captureStart
        rw [hB.sender_eq, hΔs, sub_zero, ← hB.sender_eq]
        exact hB.capture_start
      capture := fun n => by
        have h1 := hdev none (w.source.capture 0) (w.source.capture n)
        have hdh : m.deviceHost none = m.sender := rfl
        rw [hdh, hΔs, add_zero, add_zero] at h1
        change d'.deviceReading f none (w.source.capture n)
          - d'.deviceReading f none (w.source.capture 0) = (n : ℝ) / m.rate
        rw [h1]
        exact hB.capture n
      capture_first := hB.capture_first
      capture_handed := fun b => by
        have h1 := hB.capture_handed b
        set q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
          + d.deviceJitter none b') b
        have hbl : GenerativeWorld.backlog (d'.hostPaused w.sender) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q := by
          have h0 := backlog_shift_sub (d.hostPaused w.sender) (Δ w.sender) q
          rw [hB.sender_eq, hΔs, add_zero] at h0
          change GenerativeWorld.backlog
              (fun u => d.hostPaused w.sender (u + -Δ w.sender)
                - d.hostPaused w.sender (-Δ w.sender)) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q
          rw [hB.sender_eq, hΔs]
          exact h0
        change w.source.handed b = q + GenerativeWorld.backlog (d'.hostPaused w.sender) q
        rw [hbl]
        exact h1
      capture_reported := fun b => by
        set q := fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
          + d.deviceJitter none b') b
        have hbl : GenerativeWorld.backlog (d'.hostPaused w.sender) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q := by
          have h0 := backlog_shift_sub (d.hostPaused w.sender) (Δ w.sender) q
          rw [hB.sender_eq, hΔs, add_zero] at h0
          change GenerativeWorld.backlog
              (fun u => d.hostPaused w.sender (u + -Δ w.sender)
                - d.hostPaused w.sender (-Δ w.sender)) q
            = GenerativeWorld.backlog (d.hostPaused w.sender) q
          rw [hB.sender_eq, hΔs]
          exact h0
        have hre : d'.totalReportError none b (w.source.capture (w.source.first b))
            = d.totalReportError none b (w.source.capture (w.source.first b)) := by
          unfold Draw.totalReportError
          dsimp only [d', Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep,
            Draw.shiftJitterLevels, Told.deviceHost]
          rw [hΔs, neg_zero, add_zero]
        change w.source.reported b
          = (w.clock w.sender).read (w.source.capture (w.source.first b) - Δ w.sender)
            + d'.totalReportError none b (w.source.capture (w.source.first b))
            + f.pauseReportBias none * GenerativeWorld.backlog (d'.hostPaused w.sender) q
        rw [hB.sender_eq, hΔs, sub_zero, ← hB.sender_eq, hre, hbl]
        exact hB.capture_reported b
      capture_kept := hB.capture_kept
      speaker_start := fun r => by
        change (w.clock (w.host r)).read ((w.speaker r).out 0 + Δ (w.host r) - Δ (w.host r))
          = f.speakerStart (m.device r)
        rw [add_sub_cancel_right]
        exact hB.speaker_start r
      speaker_out := fun r k => by
        change d'.deviceReading f (some (m.device r)) ((w.speaker r).out k + Δ (w.host r))
          - d'.deviceReading f (some (m.device r)) ((w.speaker r).out 0 + Δ (w.host r))
          = (k : ℝ) / m.rate
        have h1 := hdev (some (m.device r)) ((w.speaker r).out 0) ((w.speaker r).out k)
        rw [m.deviceHost_some_device r, ← hB.host_eq] at h1
        rw [h1]
        exact hB.speaker_out r k
      speaker_first := hB.speaker_first
      speaker_asked := fun r b => by
        obtain ⟨ρ, hρ, hq⟩ := hB.speaker_asked r b
        refine ⟨fun b' => ρ b' + Δ (w.host r), fun b' hb' => ?_, ?_⟩
        · have h1 := hdev (some (m.device r)) (ρ b') ((w.speaker r).out ((w.speaker r).first b'))
          rw [m.deviceHost_some_device r, ← hB.host_eq] at h1
          change d'.deviceReading f (some (m.device r))
              ((w.speaker r).out ((w.speaker r).first b') + Δ (w.host r))
            - d'.deviceReading f (some (m.device r)) (ρ b' + Δ (w.host r)) = m.speakerLead r
          rw [h1]
          exact hρ b' hb'
        · dsimp only at hq ⊢
          have hfm :
              fifoMax (fun b' => ρ b' + Δ (w.host r) + d'.deviceJitter (some (m.device r)) b') b
                = fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
                  + Δ (w.host r) := by
            have heq : (fun b' => ρ b' + Δ (w.host r) + d'.deviceJitter (some (m.device r)) b')
                = fun b' => (ρ b' + d.deviceJitter (some (m.device r)) b') + Δ (w.host r) := by
              funext b'; dsimp only [d', Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep,
                Draw.shiftJitterLevels]; ring
            rw [heq, fifoMax_add_const]
          change (w.speaker r).asked b + Δ (w.host r) = _
          rw [hfm]
          have hbl := backlog_shift_sub (d.hostPaused (w.host r)) (Δ (w.host r))
            (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b)
          change (w.speaker r).asked b + Δ (w.host r)
            = fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b + Δ (w.host r)
              + GenerativeWorld.backlog
                  (fun u => d.hostPaused (w.host r) (u + -Δ (w.host r))
                    - d.hostPaused (w.host r) (-Δ (w.host r)))
                  (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
                    + Δ (w.host r))
          rw [hbl, hq]; ring
      speaker_reported := fun r b ρ' hρ' => by
        let ρ : ℕ → Time := fun b' => ρ' b' - Δ (w.host r)
        have hρ : ∀ b' ≤ b,
            d.deviceReading f (some (m.device r)) ((w.speaker r).out ((w.speaker r).first b'))
              - d.deviceReading f (some (m.device r)) (ρ b') = m.speakerLead r := fun b' hb' => by
          have h1 := d.deviceReading_sub_gaugeShift hr Δ (some (m.device r))
            (ρ b') ((w.speaker r).out ((w.speaker r).first b'))
          rw [m.deviceHost_some_device r, ← hB.host_eq] at h1
          have hρ'b : ρ b' + Δ (w.host r) = ρ' b' := sub_add_cancel _ _
          rw [hρ'b] at h1
          rw [← h1]
          exact hρ' b' hb'
        have hfm : fifoMax (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b') b
            = fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
              + Δ (w.host r) := by
          have heq : (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b')
              = fun b' => (ρ b' + d.deviceJitter (some (m.device r)) b') + Δ (w.host r) := by
            funext b'
            dsimp only [ρ, d', Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep,
              Draw.shiftJitterLevels]
            ring
          rw [heq, fifoMax_add_const]
        have hbl : GenerativeWorld.backlog (d'.hostPaused (w.host r))
              (fifoMax (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b') b)
            = GenerativeWorld.backlog (d.hostPaused (w.host r))
                (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b) := by
          rw [hfm]
          exact backlog_shift_sub (d.hostPaused (w.host r)) (Δ (w.host r))
            (fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b)
        have hre : d'.totalReportError (some (m.device r)) b
              ((w.speaker r).out ((w.speaker r).first b) + Δ (w.host r))
            = d.totalReportError (some (m.device r)) b
                ((w.speaker r).out ((w.speaker r).first b)) := by
          unfold Draw.totalReportError
          dsimp only [d', Draw.starGaugeShift, Draw.shiftBy, Draw.shiftIndep,
            Draw.shiftJitterLevels]
          rw [m.deviceHost_some_device r, ← hB.host_eq]
          have harg : (w.speaker r).out ((w.speaker r).first b) + Δ (w.host r) + -Δ (w.host r)
              = (w.speaker r).out ((w.speaker r).first b) := by ring
          rw [harg]
        change (w.speaker r).reported b
          = (w.clock (w.host r)).read ((w.speaker r).out ((w.speaker r).first b) + Δ (w.host r)
              - Δ (w.host r))
            + d'.totalReportError (some (m.device r)) b
                ((w.speaker r).out ((w.speaker r).first b) + Δ (w.host r))
            + f.pauseReportBias (some (m.device r))
              * GenerativeWorld.backlog (d'.hostPaused (w.host r))
                  (fifoMax (fun b' => ρ' b' + d'.deviceJitter (some (m.device r)) b') b)
        rw [add_sub_cancel_right, hre, hbl]
        exact hB.speaker_reported r b ρ hρ
      target_eq := hB.target_eq
      deliver := hB'.deliver
      reach := hB'.reach }
  have hw_eq : wHyb = w' := hBhyb.eq_drawWorld hex hr'
  have hleaves : ∀ i s, d'.leaves i s = d.leaves i (s - Δ i) + Δ i := fun i s => by
    unfold Draw.leaves
    have h1 := backlog_shift_sub (d.hostPaused i) (Δ i) (s - Δ i)
    rw [sub_add_cancel] at h1
    change s + GenerativeWorld.backlog
      (fun u => d.hostPaused i (u + -Δ i) - d.hostPaused i (-Δ i)) s = _
    rw [h1]; ring
  have hrel : ∀ i j s, d'.released i j s = d.released i j (s - Δ i) + Δ i := fun i j s => by
    unfold Draw.released
    rw [hleaves i s]
    have h1 := backlog_shift_sub (d.linkPaused i j) (Δ i) (d.leaves i (s - Δ i))
    change d.leaves i (s - Δ i) + Δ i +
      GenerativeWorld.backlog (fun u => d.linkPaused i j (u + -Δ i) - d.linkPaused i j (-Δ i))
        (d.leaves i (s - Δ i) + Δ i) = _
    rw [h1]; ring
  have hstorm : ∀ i s,
      GenerativeWorld.backlog (d'.mediumStorm i) (d'.leaves i s)
        = GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i (s - Δ i)) := fun i s => by
    rw [hleaves i s]
    exact backlog_shift_sub (d.mediumStorm i) (Δ i) (d.leaves i (s - Δ i))
  have hsloss : ∀ i j s,
      GenerativeWorld.backlog (d'.stormLoss i j) (d'.leaves i s)
        = GenerativeWorld.backlog (d.stormLoss i j) (d.leaves i (s - Δ i)) := fun i j s => by
    rw [hleaves i s]
    exact backlog_shift_sub (d.stormLoss i j) (Δ i) (d.leaves i (s - Δ i))
  have hcht : ∀ i s,
      d'.channelTime f i s = d.channelTime f i (s - Δ i) + Δ m.sender := fun i s => by
    unfold Draw.channelTime
    rw [hleaves i s]
    have hrt : f.roundTrip i m.sender ≠ 0 := (f.roundTrip_pos i m.sender).ne'
    dsimp only [d', Draw.starGaugeShift]
    rw [ite_eq_left (Or.inr rfl)]
    field_simp [hrt]
    ring
  have hchstorm : ∀ i s,
      GenerativeWorld.backlog d'.channelStorm (d'.channelTime f i s)
        = GenerativeWorld.backlog d.channelStorm (d.channelTime f i (s - Δ i)) := fun i s => by
    rw [hcht i s]
    exact backlog_shift_sub d.channelStorm (Δ m.sender) (d.channelTime f i (s - Δ i))
  have harrives : ∀ i j s q, (i = m.sender ∨ j = m.sender) →
      d'.arrivesAtRx f i j s q = d.arrivesAtRx f i j (s - Δ i) q + Δ j := fun i j s q hst => by
    unfold Draw.arrivesAtRx
    dsimp only
    rw [hstorm i s, hchstorm i s, hrel i j s, hleaves i s]
    have hjit : d'.jitter i j (d.released i j (s - Δ i) + Δ i)
        = d.jitter i j (d.released i j (s - Δ i)) :=
      d.jitter_gaugeShift f Δ (hint i j hst) _
    have htx : d'.txJitter i (d.leaves i (s - Δ i) + Δ i)
        = d.txJitter i (d.leaves i (s - Δ i)) :=
      d.txJitter_gaugeShift f Δ (htxint i) _
    have hpkt : d'.pktJitter i j q = d.pktJitter i j q := rfl
    rw [hjit, htx, hpkt]
    have hrt : f.roundTrip i j ≠ 0 := (f.roundTrip_pos i j).ne'
    dsimp only [d', Draw.starGaugeShift]
    rw [ite_eq_left hst]
    field_simp [hrt]
    ring
  have hreaches : ∀ i j s q, (i = m.sender ∨ j = m.sender) →
      d'.reaches f i j s q = d.reaches f i j (s - Δ i) q + Δ j := fun i j s q hst => by
    unfold Draw.reaches
    rw [harrives i j s q hst]
    have hrx : d'.rxJitter j (d.arrivesAtRx f i j (s - Δ i) q + Δ j)
        = d.rxJitter j (d.arrivesAtRx f i j (s - Δ i) q) :=
      d.rxJitter_gaugeShift f Δ (hrxint j) _
    rw [hrx]
    ring
  have hobs : ∀ i j s q, (i = m.sender ∨ j = m.sender) →
      d'.observed f i j s q = d.observed f i j (s - Δ i) q + Δ j := fun i j s q hst => by
    unfold Draw.observed
    rw [hreaches i j s q hst]
    have h1 := backlog_shift_sub (d.hostPaused j) (Δ j) (d.reaches f i j (s - Δ i) q)
    change d.reaches f i j (s - Δ i) q + Δ j +
      GenerativeWorld.backlog (fun u => d.hostPaused j (u + -Δ j) - d.hostPaused j (-Δ j))
        (d.reaches f i j (s - Δ i) q + Δ j) = _
    rw [h1]; ring
  have hlost : ∀ i j s q, d'.lost f i j s q ↔ d.lost f i j (s - Δ i) q := fun i j s q => by
    unfold Draw.lost
    rw [hstorm i s, hchstorm i s, hsloss i j s, hrel i j s]
    have h1 := backlog_shift_sub (d.outage i j) (Δ i) (d.released i j (s - Δ i))
    have h2 : d'.dropped i j q = d.dropped i j q := rfl
    rw [h2]
    change 0 < GenerativeWorld.backlog (fun u => d.outage i j (u + -Δ i) - d.outage i j (-Δ i))
        (d.released i j (s - Δ i) + Δ i) ∨ _ ↔ _
    rw [h1]
  refine ⟨by rw [← hw_eq], by rw [← hw_eq]; rfl, by rw [← hw_eq], by rw [← hw_eq]; rfl,
    fun i j s q hst => ?_⟩
  have hst' : i = w.sender ∨ j = w.sender := hst
  refine ⟨?_, ?_⟩
  · change d'.delivery f i j s q =
      if i = w.sender ∨ j = w.sender then (w.network.deliver i j (s - Δ i) q).map (· + Δ j)
      else w.network.deliver i j s q
    rw [ite_eq_left hst', hB.deliver]
    unfold Draw.delivery
    by_cases hL : d.lost f i j (s - Δ i) q
    · have hL' : d'.lost f i j s q := (hlost i j s q).mpr hL
      simp [hL, hL']
    · have hL' : ¬ d'.lost f i j s q := mt (hlost i j s q).mp hL
      simp [hL, hL', hobs i j s q hst]
  · change d'.reaches f i j s q =
      if i = w.sender ∨ j = w.sender then w.network.reach i j (s - Δ i) q + Δ j
      else w.network.reach i j s q
    rw [ite_eq_left hst', hB.reach, hreaches i j s q hst]

/-- **Every star solution plays identically in `d` and `Draw.starGaugeShift m f Δ d`**
(whenever both runs make progress), with no peer-link split constraint. -/
theorem Solution.plays_starGaugeShift_eq [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) {m : Told H R} {f : Member m}
    (hstar_sol : σ.IsStar m.sender)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (lookahead : ℕ+) (Δ : H → ℝ) (hΔs : Δ m.sender = 0)
    (hsplit : ∀ i j, (i = m.sender ∨ j = m.sender) →
      d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j, (i = m.sender ∨ j = m.sender) →
      ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ))
    (hprog₁ : ∀ T : Time, ∃ n, T < σ.eventTime (drawWorld m f hex d hr) lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < σ.eventTime
      (drawWorld m f hex (Draw.starGaugeShift m f Δ d) (Draw.Regular.starGaugeShift hr Δ hsplit))
        lookahead n) :
    σ.plays (drawWorld m f hex (Draw.starGaugeShift m f Δ d)
        (Draw.Regular.starGaugeShift hr Δ hsplit)) lookahead
      = σ.plays (drawWorld m f hex d hr) lookahead := by
  set w := drawWorld m f hex d hr
  set w' := drawWorld m f hex (Draw.starGaugeShift m f Δ d)
    (Draw.Regular.starGaugeShift hr Δ hsplit)
  have hstar_net := hstar_of_starGaugeShift hex hr Δ fun i j h => (hsplit i j h).1
  set wS := shiftStarKeepPeers w Δ hstar_net
  obtain ⟨hclk, hsrc, hspk, htgt, hnet⟩ :=
    drawWorld_starGaugeShift_parts hex hr Δ hΔs hsplit hint htxint hrxint
  have heq :=
    star_states_eq_of_star_links_eq σ wS w' lookahead hstar_sol rfl rfl hclk hsrc hspk htgt hnet
  have hsrc' : w'.source = wS.source := hsrc
  have hspk' : w'.speaker = wS.speaker := hspk
  have hevEq : ∀ n, σ.eventTime w' lookahead n = σ.eventTime wS lookahead n := fun n => by
    unfold Solution.eventTime
    have hidx : w'.hostIndex = wS.hostIndex := rfl
    have hkey : (σ.states w' lookahead n).key w' = (σ.states wS lookahead n).key wS := by
      funext ev; rw [heq.1 n]; cases ev with
      | handed _ => simp [State.key, hsrc']
      | asked _ _ => simp [State.key, hspk']
      | arrival _ => simp [State.key, hidx]
      | timer _ => rfl
    rw [hkey, heq.1 n]
  have hprogS : ∀ T : Time, ∃ n, T < σ.eventTime wS lookahead n := fun T => by
    obtain ⟨n, hn⟩ := hprog₂ T
    exact ⟨n, by rw [← hevEq n]; exact hn⟩
  rw [heq.2]
  exact σ.plays_shiftStarKeepPeers w lookahead hstar_sol Δ hΔs hstar_net hprog₁ hprogS

/-- **Two-shift playback invariance for star solutions:** if `σ` is a star
solution making progress under two star-only gauge shifts `Δ₀` and `Δ` (with no
progress assumption needed on the unshifted draw `d`), then `σ.plays` is
identical in both shifted worlds. -/
theorem Solution.plays_starGaugeShift_eq_of_two [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) {m : Told H R} {f : Member m}
    (hstar_sol : σ.IsStar m.sender)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (lookahead : ℕ+) (Δ₀ Δ : H → ℝ)
    (hΔ₀s : Δ₀ m.sender = 0) (hΔs : Δ m.sender = 0)
    (hsplit₀ : ∀ i j, (i = m.sender ∨ j = m.sender) →
      d.split i j + (Δ₀ j - Δ₀ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hsplit : ∀ i j, (i = m.sender ∨ j = m.sender) →
      d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint₀ : ∀ i j, (i = m.sender ∨ j = m.sender) →
      ∃ k : ℤ, d.jitterCount i j (-Δ₀ i) = (k : ℝ))
    (hint : ∀ i j, (i = m.sender ∨ j = m.sender) →
      ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint₀ : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ₀ h) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint₀ : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ₀ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ))
    (hprog₀ : ∀ T : Time, ∃ n, T < σ.eventTime
      (drawWorld m f hex (Draw.starGaugeShift m f Δ₀ d) (Draw.Regular.starGaugeShift hr Δ₀ hsplit₀))
        lookahead n)
    (hprog : ∀ T : Time, ∃ n, T < σ.eventTime
      (drawWorld m f hex (Draw.starGaugeShift m f Δ d) (Draw.Regular.starGaugeShift hr Δ hsplit))
        lookahead n) :
    σ.plays (drawWorld m f hex (Draw.starGaugeShift m f Δ d)
        (Draw.Regular.starGaugeShift hr Δ hsplit)) lookahead
      = σ.plays (drawWorld m f hex (Draw.starGaugeShift m f Δ₀ d)
        (Draw.Regular.starGaugeShift hr Δ₀ hsplit₀)) lookahead := by
  set w := drawWorld m f hex d hr
  set w₀ := drawWorld m f hex (Draw.starGaugeShift m f Δ₀ d)
    (Draw.Regular.starGaugeShift hr Δ₀ hsplit₀)
  set w₁ := drawWorld m f hex (Draw.starGaugeShift m f Δ d)
    (Draw.Regular.starGaugeShift hr Δ hsplit)
  set wAux := dropPeerLinks w
  have hstar₀ := hstar_of_starGaugeShift hex hr Δ₀ fun i j h => (hsplit₀ i j h).1
  have hstar₁ := hstar_of_starGaugeShift hex hr Δ fun i j h => (hsplit i j h).1
  have hnetAux₀ : ∀ i j s q a, wAux.network.deliver i j s q = some a →
      s + Δ₀ i < wAux.network.reach i j s q + Δ₀ j := by
    intro i j s q a h
    dsimp only [wAux, dropPeerLinks] at h
    split_ifs at h with hst
    · exact hstar₀ i j s q a hst h
  have hnetAux₁ : ∀ i j s q a, wAux.network.deliver i j s q = some a →
      s + Δ i < wAux.network.reach i j s q + Δ j := by
    intro i j s q a h
    dsimp only [wAux, dropPeerLinks] at h
    split_ifs at h with hst
    · exact hstar₁ i j s q a hst h
  set wAux₀ := wAux.shiftHosts Δ₀ hnetAux₀
  set wAux₁ := wAux.shiftHosts Δ hnetAux₁
  obtain ⟨hclk₀, hsrc₀, hspk₀, htgt₀, hnet₀⟩ :=
    drawWorld_starGaugeShift_parts hex hr Δ₀ hΔ₀s hsplit₀ hint₀ htxint₀ hrxint₀
  obtain ⟨hclk₁, hsrc₁, hspk₁, htgt₁, hnet₁⟩ :=
    drawWorld_starGaugeShift_parts hex hr Δ hΔs hsplit hint htxint hrxint
  have heq₀ := star_states_eq_of_star_links_eq σ wAux₀ w₀ lookahead hstar_sol rfl rfl
    hclk₀ hsrc₀ hspk₀ htgt₀
    (fun i j s q hst => by
      have hst' : i = w.sender ∨ j = w.sender := hst
      obtain ⟨hd, hrc⟩ := hnet₀ i j s q hst
      change w₀.network.deliver i j s q =
        (if i = w.sender ∨ j = w.sender then (w.network.deliver i j (s - Δ₀ i) q).map (· + Δ₀ j)
         else w.network.deliver i j s q) at hd
      change w₀.network.reach i j s q =
        (if i = w.sender ∨ j = w.sender then w.network.reach i j (s - Δ₀ i) q + Δ₀ j
         else w.network.reach i j s q) at hrc
      rw [ite_eq_left hst'] at hd hrc
      refine ⟨?_, ?_⟩
      · simpa [wAux₀, wAux, dropPeerLinks, World.shiftHosts, hst'] using hd
      · simpa [wAux₀, wAux, dropPeerLinks, World.shiftHosts, hst'] using hrc)
  have heq₁ := star_states_eq_of_star_links_eq σ wAux₁ w₁ lookahead hstar_sol rfl rfl
    hclk₁ hsrc₁ hspk₁ htgt₁
    (fun i j s q hst => by
      have hst' : i = w.sender ∨ j = w.sender := hst
      obtain ⟨hd, hrc⟩ := hnet₁ i j s q hst
      change w₁.network.deliver i j s q =
        (if i = w.sender ∨ j = w.sender then (w.network.deliver i j (s - Δ i) q).map (· + Δ j)
         else w.network.deliver i j s q) at hd
      change w₁.network.reach i j s q =
        (if i = w.sender ∨ j = w.sender then w.network.reach i j (s - Δ i) q + Δ j
         else w.network.reach i j s q) at hrc
      rw [ite_eq_left hst'] at hd hrc
      refine ⟨?_, ?_⟩
      · simpa [wAux₁, wAux, dropPeerLinks, World.shiftHosts, hst'] using hd
      · simpa [wAux₁, wAux, dropPeerLinks, World.shiftHosts, hst'] using hrc)
  have hevEq : ∀ (u₁ u₂ : World H R),
      u₂.source = u₁.source → u₂.speaker = u₁.speaker → u₂.hostIndex = u₁.hostIndex →
      (∀ n, σ.states u₂ lookahead n = σ.states u₁ lookahead n) →
      ∀ n, σ.eventTime u₂ lookahead n = σ.eventTime u₁ lookahead n := by
    intro u₁ u₂ hsrc hspk hidx hst n
    unfold Solution.eventTime
    have hkey : (σ.states u₂ lookahead n).key u₂ = (σ.states u₁ lookahead n).key u₁ := by
      funext ev; rw [hst n]; cases ev with
      | handed _ => simp [State.key, hsrc]
      | asked _ _ => simp [State.key, hspk]
      | arrival _ => simp [State.key, hidx]
      | timer _ => rfl
    rw [hkey, hst n]
  have hprogAux₀ : ∀ T : Time, ∃ n, T < σ.eventTime wAux₀ lookahead n := fun T => by
    obtain ⟨n, hn⟩ := hprog₀ T
    exact ⟨n, by rw [← hevEq wAux₀ w₀ hsrc₀ hspk₀ rfl heq₀.1 n]; exact hn⟩
  have hprogAux₁ : ∀ T : Time, ∃ n, T < σ.eventTime wAux₁ lookahead n := fun T => by
    obtain ⟨n, hn⟩ := hprog T
    exact ⟨n, by rw [← hevEq wAux₁ w₁ hsrc₁ hspk₁ rfl heq₁.1 n]; exact hn⟩
  have hcomp := World.shiftHosts_shiftHosts wAux Δ₀ Δ hnetAux₀ hnetAux₁
  have hnet_rel : ∀ i j t q a, wAux₀.network.deliver i j t q = some a →
      t + (Δ i - Δ₀ i) < wAux₀.network.reach i j t q + (Δ j - Δ₀ j) := by
    intro i j t q a ha
    simp only [wAux₀, World.shiftHosts, Option.map_eq_some_iff] at ha ⊢
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    have h1 := hnetAux₁ i j (t - Δ₀ i) q a₀ ha₀
    linarith
  have hrel : wAux₁ = wAux₀.shiftHosts (fun h => Δ h - Δ₀ h) hnet_rel := hcomp.symm
  have hΔrel : Δ wAux₀.sender - Δ₀ wAux₀.sender = 0 := by
    change Δ m.sender - Δ₀ m.sender = 0; rw [hΔs, hΔ₀s, sub_self]
  have hprogAux₁' : ∀ T : Time, ∃ n,
      T < σ.eventTime (wAux₀.shiftHosts (fun h => Δ h - Δ₀ h) hnet_rel) lookahead n := by
    rw [← hrel]; exact hprogAux₁
  have hsh := σ.plays_shiftHosts wAux₀ lookahead (fun h => Δ h - Δ₀ h) hΔrel hnet_rel
    hprogAux₀ hprogAux₁'
  rw [← hrel] at hsh
  rw [heq₁.2, hsh, heq₀.2]

/-! ## 3. Independent star-link fiber posterior and `starAsymRisk` -/

/-- Extract the vector of star-link splits `h ↦ d.split m.sender h.1` for
non-sender hosts `h`. -/
def Draw.starSplits (m : Told H R) (d : Draw H R) (h : NonSender m) : ℝ :=
  d.split m.sender h.1

theorem measurable_starSplits (m : Told H R) :
    Measurable (Draw.starSplits (H := H) (R := R) m) :=
  measurable_pi_iff.mpr fun h =>
    (measurable_pi_apply h.1).comp ((measurable_pi_apply m.sender).comp measurable_draw_split)

/-- The star shift box `∏_{h ≠ sender} (-roundTrip sender h, roundTrip sender h)`. -/
def starShiftBox (m : Told H R) (f : Member m) : Set (NonSender m → ℝ) :=
  shiftBox m f

theorem measurableSet_starShiftBox [Fintype H] (m : Told H R) (f : Member m) :
    MeasurableSet (starShiftBox m f) :=
  measurableSet_shiftBox m f

/-- Independent per-link `Beta(m.pairShape m.sender h, m.pairShape m.sender h)` prior
on star splits `NonSender m → ℝ`. -/
def starSplitPrior [Fintype H] [DecidableEq H] (m : Told H R) : Measure (NonSender m → ℝ) :=
  Measure.pi fun h : NonSender m =>
    betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)

instance starSplitPrior_prob [Fintype H] [DecidableEq H] (m : Told H R) :
    IsProbabilityMeasure (starSplitPrior m) := by
  have _ : ∀ h : NonSender m,
      IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
    fun h => isProbabilityMeasureBeta (m.pairShape_pos m.sender h.1) (m.pairShape_pos m.sender h.1)
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun h : NonSender m =>
    betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)))

/-- Map target star splits `u : NonSender m → ℝ` to the gauge shift
`δ h = (u h - s h) * f.roundTrip m.sender h.1` relative to base splits `s`. -/
def starDeltaOf (m : Told H R) (f : Member m)
    (s u : NonSender m → ℝ) (h : NonSender m) : ℝ :=
  (u h - s h) * f.roundTrip m.sender h.1

/-- `starDeltaOf m f s` as a measurable equivalence `(NonSender m → ℝ) ≃ᵐ (NonSender m → ℝ)`. -/
def starDeltaOfEquiv (m : Told H R) (f : Member m) (s : NonSender m → ℝ) :
    (NonSender m → ℝ) ≃ᵐ (NonSender m → ℝ) where
  toFun := starDeltaOf m f s
  invFun := fun δ h => s h + δ h / f.roundTrip m.sender h.1
  left_inv := fun u => funext fun h => by
    dsimp only [starDeltaOf]
    have hrt : f.roundTrip m.sender h.1 ≠ 0 := (f.roundTrip_pos m.sender h.1).ne'
    field_simp [hrt]; ring
  right_inv := fun δ => funext fun h => by
    dsimp only [starDeltaOf]
    have hrt : f.roundTrip m.sender h.1 ≠ 0 := (f.roundTrip_pos m.sender h.1).ne'
    field_simp [hrt]; ring
  measurable_toFun := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).sub measurable_const).mul_const _
  measurable_invFun := measurable_pi_iff.mpr fun h =>
    measurable_const.add ((measurable_pi_apply h).div_const _)

theorem measurable_starDeltaOf_apply (m : Told H R) (f : Member m) (s : NonSender m → ℝ) :
    Measurable (starDeltaOf m f s) :=
  (starDeltaOfEquiv m f s).measurable

theorem measurable_starDeltaOf (m : Told H R) (f : Member m) :
    Measurable fun p : (NonSender m → ℝ) × (NonSender m → ℝ) => starDeltaOf m f p.1 p.2 :=
  measurable_pi_iff.mpr fun h =>
    (((measurable_pi_apply h).comp measurable_snd).sub
      ((measurable_pi_apply h).comp measurable_fst)).mul_const _

/-- Star-only fiber weight: product over non-sender hosts `h` of
`betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)` on the star
split `(m.sender, h)` only (NO peer-edge factors). -/
def starFiberWeight [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s δ : NonSender m → ℝ) : ℝ≥0∞ :=
  ∏ h : NonSender m,
    betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
      (s h + δ h / f.roundTrip m.sender h.1)

/-- Exact constant star-only partition function `∏_{h ≠ sender} roundTrip sender h`. -/
def starFiberZ [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) : ℝ≥0∞ :=
  ∏ h : NonSender m, ENNReal.ofReal (f.roundTrip m.sender h.1)

/-- Normalized star-only posterior probability measure over gauge shifts given
star splits `s : NonSender m → ℝ`. Equal to
`(starFiberZ m f)⁻¹ • volume.withDensity (starFiberWeight m f s)`
(`starFiberMeasure_eq_withDensity`). -/
def starFiberMeasure [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : NonSender m → ℝ) : Measure (NonSender m → ℝ) :=
  (starSplitPrior m).map (starDeltaOf m f s)

instance starFiberMeasure_prob [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : NonSender m → ℝ) : IsProbabilityMeasure (starFiberMeasure m f s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_starDeltaOf_apply m f s).aemeasurable).mpr
    (starSplitPrior_prob m)

private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ}
    {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (g : Fin n → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, g i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, g i x ∂(μ i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    exact Measure.pi_empty_univ _
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have h1 : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, g i (x i) ∂(Measure.pi μ)
        = ∫⁻ x : ℝ × (Fin n → ℝ),
            g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i)
              ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun x => ?_
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    have hg' : Measurable fun y : Fin n → ℝ => ∏ i : Fin n, g i.succ (y i) :=
      Finset.measurable_prod Finset.univ fun i _ => (hg i.succ).comp (measurable_pi_apply i)
    rw [h1, lintegral_prod_mul (hg 0).aemeasurable hg'.aemeasurable,
      ih (fun i => g i.succ) (fun i => hg i.succ), Fin.prod_univ_succ]

private theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (g : ι → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : ι → ℝ, ∏ i, g i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, g i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  have h1 : ∫⁻ x : ι → ℝ, ∏ i, g i (x i) ∂(Measure.pi μ)
      = ∫⁻ y : Fin (Fintype.card ι) → ℝ, ∏ j, g (e j) (y j)
          ∂(Measure.pi fun j => μ (e j)) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun y => ?_
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [h1, lintegral_fin_nat_prod_eq_prod _ (fun j => hg (e j)),
    e.prod_comp (fun i => ∫⁻ x, g i x ∂(μ i))]

/-- `starFiberMeasure` coincides identically with the normalized product density
of `betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)` on the star
splits `(m.sender, h)` alone. -/
theorem starFiberMeasure_eq_withDensity [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : NonSender m → ℝ) :
    starFiberMeasure m f s = (starFiberZ m f)⁻¹ • volume.withDensity (starFiberWeight m f s) := by
  have _ : ∀ h : NonSender m,
      IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
    fun h => isProbabilityMeasureBeta (m.pairShape_pos m.sender h.1) (m.pairShape_pos m.sender h.1)
  have hcoord : ∀ (h : NonSender m),
      (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)).map
          (fun u : ℝ => (u - s h) * f.roundTrip m.sender h.1)
        = (ENNReal.ofReal (f.roundTrip m.sender h.1))⁻¹
            • volume.withDensity (fun x : ℝ =>
                betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
                  (s h + x / f.roundTrip m.sender h.1)) := by
    intro h
    set a_h := m.pairShape m.sender h.1
    set R_h := f.roundTrip m.sender h.1
    have hRpos : 0 < R_h := f.roundTrip_pos m.sender h.1
    have hφm : Measurable fun u : ℝ => (u - s h) * R_h :=
      (measurable_id.sub measurable_const).mul_const R_h
    have hpdfm : Measurable (betaPDF a_h a_h) :=
      (measurable_betaPDFReal a_h a_h).ennreal_ofReal
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hφm hA, smul_apply, smul_eq_mul,
      withDensity_apply _ hA, betaMeasure, withDensity_apply _ (hφm hA),
      ← lintegral_indicator (hφm hA), ← lintegral_indicator hA]
    let g : ℝ → ℝ≥0∞ := fun u =>
      ((fun u => (u - s h) * R_h) ⁻¹' A).indicator (betaPDF a_h a_h) (u + s h)
    have hgm : Measurable g :=
      (hpdfm.indicator (hφm hA)).comp (measurable_id.add measurable_const)
    have h1' : ∫⁻ x, g (R_h⁻¹ * x) ∂volume
        = ENNReal.ofReal R_h * ∫⁻ u, ((fun u => (u - s h) * R_h) ⁻¹' A).indicator
            (betaPDF a_h a_h) u ∂volume := by
      calc ∫⁻ x, g (R_h⁻¹ * x) ∂volume
          = ∫⁻ y, g y ∂(Measure.map (R_h⁻¹ * ·) volume) :=
            (lintegral_map hgm (measurable_const_mul _)).symm
        _ = ∫⁻ y, g y ∂(ENNReal.ofReal |(R_h⁻¹)⁻¹| • volume) := by
            rw [Real.map_volume_mul_left (inv_ne_zero hRpos.ne')]
        _ = ENNReal.ofReal R_h * ∫⁻ y, g y ∂volume := by
            rw [inv_inv, abs_of_pos hRpos, lintegral_smul_measure, smul_eq_mul]
        _ = ENNReal.ofReal R_h * ∫⁻ u, ((fun u => (u - s h) * R_h) ⁻¹' A).indicator
              (betaPDF a_h a_h) u ∂volume := by
            congr 1
            exact lintegral_add_right_eq_self
              (fun u => ((fun u => (u - s h) * R_h) ⁻¹' A).indicator (betaPDF a_h a_h) u) (s h)
    have hrew : (fun x => g (R_h⁻¹ * x))
        = fun x => A.indicator (fun x => betaPDF a_h a_h (s h + x / R_h)) x := by
      funext x
      have harg : (R_h⁻¹ * x + s h - s h) * R_h = x := by field_simp [hRpos.ne']; ring
      have harg2 : R_h⁻¹ * x + s h = s h + x / R_h := by field_simp [hRpos.ne']; ring
      dsimp only [g]
      by_cases hx : x ∈ A
      · have hx' : R_h⁻¹ * x + s h ∈ (fun u => (u - s h) * R_h) ⁻¹' A := by
          simp only [Set.mem_preimage, harg]; exact hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, harg2]
      · have hx' : R_h⁻¹ * x + s h ∉ (fun u => (u - s h) * R_h) ⁻¹' A := by
          simp only [Set.mem_preimage, harg]; exact hx
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    rw [hrew] at h1'
    rw [h1', ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hRpos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hpi : starFiberMeasure m f s
      = Measure.pi fun h : NonSender m =>
          (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)).map
            (fun u : ℝ => (u - s h) * f.roundTrip m.sender h.1) := by
    unfold starFiberMeasure starSplitPrior starDeltaOf
    exact Measure.pi_map_pi
      (f := fun (h : NonSender m) (u : ℝ) => (u - s h) * f.roundTrip m.sender h.1)
      fun h => ((measurable_id.sub measurable_const).mul_const _).aemeasurable
  rw [hpi]
  have hpdfm : ∀ h : NonSender m,
      Measurable (betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) := fun h =>
    (measurable_betaPDFReal (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)).ennreal_ofReal
  have _ : ∀ h : NonSender m, IsProbabilityMeasure
      ((betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)).map
        (fun u : ℝ => (u - s h) * f.roundTrip m.sender h.1)) :=
    fun h => (Measure.isProbabilityMeasure_map_iff
      ((measurable_id.sub measurable_const).mul_const _).aemeasurable).mpr inferInstance
  refine Measure.pi_eq fun t ht => ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ (MeasurableSet.univ_pi ht),
    ← lintegral_indicator (MeasurableSet.univ_pi ht)]
  have hfactor : ∀ h : NonSender m,
      ((betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)).map
          (fun u : ℝ => (u - s h) * f.roundTrip m.sender h.1)) (t h)
        = (ENNReal.ofReal (f.roundTrip m.sender h.1))⁻¹ *
            ∫⁻ x, (t h).indicator (fun x =>
              betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
                (s h + x / f.roundTrip m.sender h.1)) x ∂volume := fun h => by
    rw [hcoord h, smul_apply, smul_eq_mul, withDensity_apply _ (ht h), lintegral_indicator (ht h)]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  have hZinv : (∏ h : NonSender m, (ENNReal.ofReal (f.roundTrip m.sender h.1))⁻¹)
      = (starFiberZ m f)⁻¹ := by
    unfold starFiberZ
    exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr ENNReal.ofReal_ne_top).symm
  rw [hZinv]
  congr 1
  rw [← lintegral_fintype_prod_eq_prod (μ := fun _ : NonSender m => (volume : Measure ℝ))
    (fun h x => (t h).indicator (fun x =>
      betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
        (s h + x / f.roundTrip m.sender h.1)) x)
    (fun h => ((hpdfm h).comp (measurable_const.add (measurable_id.div_const _))).indicator (ht h))]
  have hvol : (Measure.pi fun _ : NonSender m => (volume : Measure ℝ)) = volume := rfl
  rw [hvol]
  refine lintegral_congr fun δ => ?_
  by_cases hδ : δ ∈ Set.univ.pi t
  · rw [Set.indicator_of_mem hδ]
    unfold starFiberWeight
    exact Finset.prod_congr rfl fun h _ =>
      (Set.indicator_of_mem (hδ h trivial)
        (fun x => betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
          (s h + x / f.roundTrip m.sender h.1))).symm
  · rw [Set.indicator_of_notMem hδ]
    simp only [Set.mem_univ_pi, not_forall] at hδ
    obtain ⟨h, hh⟩ := hδ
    exact (Finset.prod_eq_zero (Finset.mem_univ h) (Set.indicator_of_notMem hh _)).symm

theorem ae_starSplitPrior_mem_Ioo [Fintype H] [DecidableEq H] (m : Told H R) :
    ∀ᵐ u ∂(starSplitPrior m), ∀ h : NonSender m, u h ∈ Set.Ioo (0 : ℝ) 1 := by
  have _ : ∀ h : NonSender m,
      IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)) :=
    fun h => isProbabilityMeasureBeta (m.pairShape_pos m.sender h.1) (m.pairShape_pos m.sender h.1)
  let U : Set (NonSender m → ℝ) := Set.univ.pi fun _ : NonSender m => Set.Ioo (0 : ℝ) 1
  have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hU1 : starSplitPrior m U = 1 := by
    rw [starSplitPrior, Measure.pi_pi]
    refine Finset.prod_eq_one fun h _ => ?_
    rw [← prob_compl_eq_zero_iff measurableSet_Ioo]
    exact GenerativeWorld.betaMeasure_compl_Ioo
      (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
  have hae : ∀ᵐ u ∂(starSplitPrior m), u ∈ U := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hU).mpr hU1
  filter_upwards [hae] with u hu h using hu h trivial

theorem starFiberMeasure_compl_starShiftBox [Fintype H] [DecidableEq H] {m : Told H R}
    {f : Member m} {s : NonSender m → ℝ} (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) :
    starFiberMeasure m f s (starShiftBox m f)ᶜ = 0 := by
  rw [starFiberMeasure, Measure.map_apply (measurable_starDeltaOf_apply m f s)
    (measurableSet_starShiftBox m f).compl]
  have hae := ae_starSplitPrior_mem_Ioo m
  rw [ae_iff] at hae
  refine measure_mono_null (fun u hu => ?_) hae
  intro huIoo
  apply hu
  intro h _
  simp only [starDeltaOf, Set.mem_Ioo]
  have hrt := f.roundTrip_pos m.sender h.1
  have hu1 := huIoo h
  have hs1 := hs h
  constructor <;> nlinarith [hu1.1, hu1.2, hs1.1, hs1.2]

/-! ### Exact moments of the symmetric `Beta(a, a)` distribution -/

/-- For every `a > 0`, the symmetric `Beta(a, a)` law has mean `1 / 2`. -/
theorem integral_id_betaMeasure_symm {a : ℝ} (ha : 0 < a) :
    ∫ x, x ∂(betaMeasure a a) = 1 / 2 := by
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hint : Integrable (fun x : ℝ => x) (betaMeasure a a) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    have hae : ∀ᵐ x ∂(betaMeasure a a), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact GenerativeWorld.betaMeasure_compl_Ioo a a
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hsym : ∫ x, (1 - x) ∂(betaMeasure a a) = ∫ x, x ∂(betaMeasure a a) := by
    conv_rhs => rw [← GenerativeWorld.betaMeasure_map_one_sub a]
    exact (integral_map (measurable_const.sub measurable_id).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul] at hsym
  linarith

/-- For every `a > 0`, the symmetric `Beta(a, a)` law has variance
`1 / (4 * (2 * a + 1))`. -/
theorem integral_centered_sq_betaMeasure_symm {a : ℝ} (ha : 0 < a) :
    ∫ x, (x - 1 / 2) ^ 2 ∂(betaMeasure a a) = 1 / (4 * (2 * a + 1)) := by
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have ha1 : 0 < a + 1 := by linarith
  have hae : ∀ᵐ x ∂(betaMeasure a a), x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact GenerativeWorld.betaMeasure_compl_Ioo a a
  have hratio : ProbabilityTheory.beta (a + 1) (a + 1) / ProbabilityTheory.beta a a
      = a / (2 * (2 * a + 1)) := by
    unfold ProbabilityTheory.beta
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG2a : Real.Gamma (a + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
    have hG2a1 : Real.Gamma (a + a + 1) = (a + a) * Real.Gamma (a + a) :=
      Real.Gamma_add_one (by linarith)
    have hG2a2 : Real.Gamma (a + 1 + (a + 1)) = (a + a + 1) * Real.Gamma (a + a + 1) := by
      rw [show a + 1 + (a + 1) = (a + a + 1) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hGa1, hG2a2, hG2a1]
    have h2a1 : 2 * a + 1 ≠ 0 := by linarith
    have ha2 : a + a ≠ 0 := by linarith
    field_simp [hGa, hG2a, h2a1, ha2, ha.ne']
    ring
  have hmul_pdf : ∀ x : ℝ,
      ENNReal.ofReal (x * (1 - x)) * betaPDF a a x
        = ENNReal.ofReal (a / (2 * (2 * a + 1))) * betaPDF (a + 1) (a + 1) x := by
    intro x
    by_cases hx : 0 < x ∧ x < 1
    · rw [betaPDF_of_pos_lt_one hx.1 hx.2, betaPDF_of_pos_lt_one hx.1 hx.2,
        ← ENNReal.ofReal_mul (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← hratio]
      have hx1 : x * x ^ (a - 1) = x ^ ((a + 1) - 1) := by
        rw [show (a + 1) - 1 = (a - 1) + 1 by ring, Real.rpow_add_one hx.1.ne', mul_comm]
      have h1x : (1 - x) * (1 - x) ^ (a - 1) = (1 - x) ^ ((a + 1) - 1) := by
        rw [show (a + 1) - 1 = (a - 1) + 1 by ring, Real.rpow_add_one (by linarith), mul_comm]
      have hb1 : ProbabilityTheory.beta (a + 1) (a + 1) ≠ 0 :=
        (ProbabilityTheory.beta_pos ha1 ha1).ne'
      have hb0 : ProbabilityTheory.beta a a ≠ 0 := (ProbabilityTheory.beta_pos ha ha).ne'
      calc x * (1 - x) * (1 / ProbabilityTheory.beta a a * x ^ (a - 1) * (1 - x) ^ (a - 1))
          = (1 / ProbabilityTheory.beta a a) * (x * x ^ (a - 1))
              * ((1 - x) * (1 - x) ^ (a - 1)) := by ring
        _ = (1 / ProbabilityTheory.beta a a) * x ^ ((a + 1) - 1) * (1 - x) ^ ((a + 1) - 1) := by
            rw [hx1, h1x]
        _ = ProbabilityTheory.beta (a + 1) (a + 1) / ProbabilityTheory.beta a a
              * (1 / ProbabilityTheory.beta (a + 1) (a + 1)
                * x ^ ((a + 1) - 1) * (1 - x) ^ ((a + 1) - 1)) := by
            field_simp [hb1, hb0]
    · simp only [not_and_or, not_lt] at hx
      rcases hx with hx | hx
      · rw [betaPDF_eq_zero_of_nonpos hx, betaPDF_eq_zero_of_nonpos hx, mul_zero, mul_zero]
      · rw [betaPDF_eq_zero_of_one_le hx, betaPDF_eq_zero_of_one_le hx, mul_zero, mul_zero]
  have hprod_int : Integrable (fun x : ℝ => x * (1 - x)) (betaMeasure a a) := by
    refine Integrable.of_bound
      (measurable_id.mul (measurable_const.sub measurable_id)).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (by linarith [hx.2]))]
    nlinarith [hx.1, hx.2]
  have hprod_eq : ∫ x, x * (1 - x) ∂(betaMeasure a a) = a / (2 * (2 * a + 1)) := by
    have hnn : 0 ≤ᵐ[betaMeasure a a] fun x : ℝ => x * (1 - x) := by
      filter_upwards [hae] with x hx
      exact mul_nonneg hx.1.le (by linarith [hx.2])
    have hlint : ∫⁻ x, ENNReal.ofReal (x * (1 - x)) ∂(betaMeasure a a)
        = ENNReal.ofReal (a / (2 * (2 * a + 1))) := by
      have hfm : Measurable (fun x : ℝ => ENNReal.ofReal (x * (1 - x))) :=
        (measurable_id.mul (measurable_const.sub measurable_id)).ennreal_ofReal
      have hpm : Measurable (betaPDF a a) := (measurable_betaPDFReal a a).ennreal_ofReal
      have hpm1 : Measurable (betaPDF (a + 1) (a + 1)) :=
        (measurable_betaPDFReal (a + 1) (a + 1)).ennreal_ofReal
      rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul volume hpm hfm]
      have hswap : (fun x => betaPDF a a x * ENNReal.ofReal (x * (1 - x)))
          = fun x => ENNReal.ofReal (a / (2 * (2 * a + 1))) * betaPDF (a + 1) (a + 1) x :=
        funext fun x => by rw [mul_comm, hmul_pdf x]
      simp only [Pi.mul_apply]
      rw [hswap, lintegral_const_mul _ hpm1, lintegral_betaPDF_eq_one ha1 ha1, mul_one]
    have hof := ofReal_integral_eq_lintegral_ofReal hprod_int hnn
    rw [hlint] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by positivity)).mp hof
  have hrew : (fun x : ℝ => (x - 1 / 2) ^ 2) = fun x => (1 / 4 : ℝ) - x * (1 - x) :=
    funext fun x => by ring
  rw [hrew, integral_sub (integrable_const _) hprod_int, integral_const, probReal_univ, one_smul,
    hprod_eq]
  have h2a1 : 2 * a + 1 ≠ 0 := by linarith
  field_simp [h2a1]
  ring

/-- Star-only Bayes posterior mean of host `h`'s gauge shift given star splits `s`. -/
def starBayesShift [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : NonSender m → ℝ) (h : H) : ℝ :=
  ∫ δ, extendDelta m δ h ∂(starFiberMeasure m f s)

theorem starBayesShift_sender [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : NonSender m → ℝ) :
    starBayesShift m f s m.sender = 0 := by
  simp [starBayesShift, extendDelta_sender]

/-- Single-frame star-only Bayes asymmetry risk at star split vector `s`. -/
def starAsymRiskAt [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (s : NonSender m → ℝ) : ℝ :=
  ∫ δ, shiftCost c (fun r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r))
    ∂(starFiberMeasure m f s)

/-- Expected star-only Bayes asymmetry risk `J^*_star(m, f, c)`. -/
def starAsymRisk [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (starAsymRiskAt m f c s) ∂(starSplitPrior m)

theorem starBayesShift_of_ne [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : NonSender m → ℝ) {h : H} (hh : h ≠ m.sender) :
    starBayesShift m f s h = (1 / 2 - s ⟨h, hh⟩) * f.roundTrip m.sender h := by
  have _ : ∀ h' : NonSender m,
      IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h'.1)
        (m.pairShape m.sender h'.1)) :=
    fun h' => isProbabilityMeasureBeta (m.pairShape_pos m.sender h'.1)
      (m.pairShape_pos m.sender h'.1)
  set a_h := m.pairShape m.sender h
  have ha_pos : 0 < a_h := m.pairShape_pos m.sender h
  have _ : IsProbabilityMeasure (betaMeasure a_h a_h) := isProbabilityMeasureBeta ha_pos ha_pos
  unfold starBayesShift starFiberMeasure
  change ∫ δ, extendDelta m δ h ∂((starSplitPrior m).map (starDeltaOfEquiv m f s)) = _
  rw [(starDeltaOfEquiv m f s).measurableEmbedding.integral_map]
  have hfun : (fun u : NonSender m → ℝ => extendDelta m (starDeltaOfEquiv m f s u) h)
      = fun u => (u ⟨h, hh⟩ - s ⟨h, hh⟩) * f.roundTrip m.sender h :=
    funext fun u => by rw [extendDelta_of_ne m _ hh]; rfl
  rw [hfun]
  have heval : MeasurePreserving (Function.eval (⟨h, hh⟩ : NonSender m))
      (starSplitPrior m) (betaMeasure a_h a_h) :=
    measurePreserving_eval
      (fun h' : NonSender m => betaMeasure (m.pairShape m.sender h'.1) (m.pairShape m.sender h'.1))
      ⟨h, hh⟩
  have hint_id : Integrable (fun x : ℝ => x) (betaMeasure a_h a_h) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    have hae : ∀ᵐ x ∂(betaMeasure a_h a_h), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact GenerativeWorld.betaMeasure_compl_Ioo a_h a_h
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hcomp : ∫ u, (u ⟨h, hh⟩ - s ⟨h, hh⟩) * f.roundTrip m.sender h ∂(starSplitPrior m)
      = ∫ x, (x - s ⟨h, hh⟩) * f.roundTrip m.sender h ∂(betaMeasure a_h a_h) := by
    have hg : Measurable fun x : ℝ => (x - s ⟨h, hh⟩) * f.roundTrip m.sender h :=
      (measurable_id.sub measurable_const).mul_const _
    rw [← heval.map_eq]
    exact (integral_map (μ := starSplitPrior m) (φ := Function.eval (⟨h, hh⟩ : NonSender m))
      (measurable_pi_apply _).aemeasurable hg.aestronglyMeasurable).symm
  rw [hcomp, integral_mul_const, integral_sub hint_id (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_id_betaMeasure_symm ha_pos]

/-- Because the star splits are independent with no peer-edge coupling,
`starAsymRiskAt m f c s` is **independent of `s`**. -/
theorem starAsymRiskAt_eq_const [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (s : NonSender m → ℝ) :
    starAsymRiskAt m f c s
      = ∫ u, shiftCost c (fun r =>
          if hr : m.host r = m.sender then 0
          else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r))
        ∂(starSplitPrior m) := by
  unfold starAsymRiskAt starFiberMeasure
  change ∫ δ, shiftCost c (fun r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r))
      ∂((starSplitPrior m).map (starDeltaOfEquiv m f s)) = _
  rw [(starDeltaOfEquiv m f s).measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  apply congrArg (shiftCost c)
  funext r
  by_cases hr : m.host r = m.sender
  · simp [hr, extendDelta_sender, starBayesShift_sender]
  · simp only [hr, dite_false]
    rw [extendDelta_of_ne m _ hr, starBayesShift_of_ne m f s hr]
    simp only [starDeltaOfEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, starDeltaOf]
    ring

theorem starAsymRiskAt_eq_ref [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (s : NonSender m → ℝ) :
    starAsymRiskAt m f c s = starAsymRiskAt m f c (fun _ => 1 / 2) := by
  rw [starAsymRiskAt_eq_const, starAsymRiskAt_eq_const]

theorem starAsymRisk_eq_ofReal [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) :
    starAsymRisk m f c = ENNReal.ofReal (starAsymRiskAt m f c (fun _ => 1 / 2)) := by
  unfold starAsymRisk
  simp_rw [starAsymRiskAt_eq_ref m f c]
  rw [lintegral_const, measure_univ, mul_one]

theorem integrable_extendDelta_starFiber [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {s : NonSender m → ℝ}
    (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) (h : H) :
    Integrable (fun δ => extendDelta m δ h) (starFiberMeasure m f s) := by
  refine Integrable.of_bound (measurable_extendDelta m h).aestronglyMeasurable
    (f.roundTrip m.sender h) ?_
  have hae : ∀ᵐ δ ∂(starFiberMeasure m f s), δ ∈ starShiftBox m f := by
    rw [ae_iff]; exact starFiberMeasure_compl_starShiftBox hs
  filter_upwards [hae] with δ hδ
  rw [Real.norm_eq_abs]
  by_cases hh : h = m.sender
  · rw [hh, extendDelta_sender, abs_zero]; exact (f.roundTrip_pos _ _).le
  · rw [extendDelta_of_ne m δ hh]
    exact (abs_lt.mpr (hδ ⟨h, hh⟩ trivial)).le

theorem integrable_extendDelta_sq_starFiber [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {s : NonSender m → ℝ}
    (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) (h₁ h₂ : H) :
    Integrable (fun δ => extendDelta m δ h₁ * extendDelta m δ h₂) (starFiberMeasure m f s) := by
  refine Integrable.of_bound
    (((measurable_extendDelta m h₁).mul (measurable_extendDelta m h₂)).aestronglyMeasurable)
    (f.roundTrip m.sender h₁ * f.roundTrip m.sender h₂) ?_
  have hae : ∀ᵐ δ ∂(starFiberMeasure m f s), δ ∈ starShiftBox m f := by
    rw [ae_iff]; exact starFiberMeasure_compl_starShiftBox hs
  filter_upwards [hae] with δ hδ
  rw [Real.norm_eq_abs, abs_mul]
  have hb : ∀ h, |extendDelta m δ h| ≤ f.roundTrip m.sender h := fun h => by
    by_cases hh : h = m.sender
    · rw [hh, extendDelta_sender, abs_zero]; exact (f.roundTrip_pos _ _).le
    · rw [extendDelta_of_ne m δ hh]; exact (abs_lt.mpr (hδ ⟨h, hh⟩ trivial)).le
  exact mul_le_mul (hb h₁) (hb h₂) (abs_nonneg _) (f.roundTrip_pos _ _).le

/-- **Exact orthogonal Pythagorean separation of `frameCost` on the star fiber.** -/
theorem integral_frameCost_starGaugeShift [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {s : NonSender m → ℝ}
    (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1)
    (c : Weights) (hR : 0 < R) (ℓ : Fin R → ℝ) (t : ℝ) :
    ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂(starFiberMeasure m f s)
      = starAsymRiskAt m f c s
        + frameCost c (fun r => ℓ r + starBayesShift m f s (m.host r)) t := by
  let μ := starFiberMeasure m f s
  let a : Fin R → ℝ := fun r => ℓ r + starBayesShift m f s (m.host r)
  let η : (NonSender m → ℝ) → Fin R → ℝ :=
    fun δ r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r)
  have hη_int : ∀ r, Integrable (fun δ => η δ r) μ := fun r =>
    (integrable_extendDelta_starFiber hs (m.host r)).sub (integrable_const _)
  have hη_zero : ∀ r, ∫ δ, η δ r ∂μ = 0 := fun r => by
    dsimp only [η]
    rw [integral_sub (integrable_extendDelta_starFiber hs (m.host r)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hη_sq_int : ∀ r₁ r₂, Integrable (fun δ => η δ r₁ * η δ r₂) μ := fun r₁ r₂ => by
    have hexp : (fun δ => η δ r₁ * η δ r₂)
        = fun δ => extendDelta m δ (m.host r₁) * extendDelta m δ (m.host r₂)
            - starBayesShift m f s (m.host r₂) * extendDelta m δ (m.host r₁)
            - starBayesShift m f s (m.host r₁) * extendDelta m δ (m.host r₂)
            + starBayesShift m f s (m.host r₁) * starBayesShift m f s (m.host r₂) :=
      funext fun δ => by simp only [η]; ring
    rw [hexp]
    exact (((integrable_extendDelta_sq_starFiber hs _ _).sub
      ((integrable_extendDelta_starFiber hs _).const_mul _)).sub
      ((integrable_extendDelta_starFiber hs _).const_mul _)).add (integrable_const _)
  have hmean_int : Integrable (fun δ => meanFin (η δ)) μ := by
    unfold meanFin
    exact (integrable_finsetSum _ fun r _ => hη_int r).div_const _
  have hmean_zero : ∫ δ, meanFin (η δ) ∂μ = 0 := by
    unfold meanFin
    rw [integral_div, integral_finsetSum _ fun r _ => hη_int r]
    simp [hη_zero]
  have hmean_sq_int : Integrable (fun δ => meanFin (η δ) ^ 2) μ := by
    have hexp : (fun δ => meanFin (η δ) ^ 2)
        = fun δ => (∑ r₁ : Fin R, ∑ r₂ : Fin R, η δ r₁ * η δ r₂) / (R : ℝ) ^ 2 :=
      funext fun δ => by
        unfold meanFin
        rw [div_pow, sq, Finset.sum_mul_sum]
    rw [hexp]
    exact (integrable_finsetSum _ fun r₁ _ =>
      integrable_finsetSum _ fun r₂ _ => hη_sq_int r₁ r₂).div_const _
  have hvar_int : Integrable (fun δ => varFin (η δ)) μ := by
    have hexp : (fun δ => varFin (η δ))
        = fun δ => (∑ r : Fin R, η δ r * η δ r) / (R : ℝ) - meanFin (η δ) ^ 2 :=
      funext fun δ => by
        have h1 := modal_sq_split hR (η δ)
        have hsq : (∑ r : Fin R, η δ r ^ 2) = ∑ r : Fin R, η δ r * η δ r :=
          Finset.sum_congr rfl fun r _ => sq _
        rw [hsq] at h1
        linarith
    rw [hexp]
    exact ((integrable_finsetSum _ fun r _ => hη_sq_int r r).div_const _).sub hmean_sq_int
  have hpt : ∀ δ,
      frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t
        = shiftCost c (η δ) + frameCost c a t
          + 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
              * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ))
          + 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ) := fun δ => by
    have hsplit : (fun r => ℓ r + extendDelta m δ (m.host r)) = fun r => a r + η δ r :=
      funext fun r => by simp only [a, η]; ring
    rw [hsplit]
    unfold frameCost shiftCost
    rw [meanFin_add, modal_sq_split hR (η δ)]
    have hvar_add : varFin (fun r => a r + η δ r)
        = varFin a + varFin (η δ)
          + 2 * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)) := by
      unfold varFin
      rw [meanFin_add]
      have hsum : ∑ r : Fin R, (a r + η δ r - (meanFin a + meanFin (η δ))) ^ 2
          = (∑ r : Fin R, (a r - meanFin a) ^ 2) + (∑ r : Fin R, (η δ r - meanFin (η δ)) ^ 2)
            + 2 * ∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hsum]; ring
    rw [hvar_add]
    ring
  have hshift_int : Integrable (fun δ => shiftCost c (η δ)) μ := by
    have hexp : (fun δ => shiftCost c (η δ))
        = fun δ => ((c.sync : ℝ) + (c.tracking : ℝ)) * varFin (η δ)
            + (c.tracking : ℝ) * meanFin (η δ) ^ 2 :=
      funext fun δ => by unfold shiftCost; rw [modal_sq_split hR (η δ)]; ring
    rw [hexp]
    exact (hvar_int.const_mul _).add (hmean_sq_int.const_mul _)
  have hcross1_int : Integrable (fun δ =>
      (∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)) μ :=
    (integrable_finsetSum _ fun r _ =>
      ((hη_int r).sub hmean_int).const_mul (a r - meanFin a)).div_const _
  have hcross1_zero : ∫ δ,
      (∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ) ∂μ = 0 := by
    rw [integral_div,
      integral_finsetSum (f := fun r δ => (a r - meanFin a) * (η δ r - meanFin (η δ)))
      _ fun r _ => ((hη_int r).sub hmean_int).const_mul (a r - meanFin a)]
    have hterm : ∀ r : Fin R,
        ∫ δ, (a r - meanFin a) * (η δ r - meanFin (η δ)) ∂μ = 0 := fun r => by
      rw [integral_const_mul, integral_sub (hη_int r) hmean_int, hη_zero r, hmean_zero, sub_self,
        mul_zero]
    simp [hterm]
  have heq : (fun δ => frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t)
      = fun δ => shiftCost c (η δ) + frameCost c a t
          + 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
              * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ))
          + 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ) := funext hpt
  have h12 : Integrable (fun δ => shiftCost c (η δ) + frameCost c a t) μ :=
    hshift_int.add (integrable_const _)
  have h3 : Integrable (fun δ => 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
      * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ))) μ :=
    hcross1_int.const_mul _
  have h4 : Integrable (fun δ => 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ)) μ :=
    hmean_int.const_mul _
  change ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ = _
  rw [heq,
    integral_add (f := fun δ => shiftCost c (η δ) + frameCost c a t
      + 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
          * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)))
      (g := fun δ => 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ))
      (h12.add h3) h4,
    integral_add (f := fun δ => shiftCost c (η δ) + frameCost c a t)
      (g := fun δ => 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
          * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)))
      h12 h3,
    integral_add (f := fun δ => shiftCost c (η δ)) (g := fun _ => frameCost c a t)
      hshift_int (integrable_const _),
    integral_const_mul, integral_const_mul, hcross1_zero, hmean_zero,
    integral_const, probReal_univ, one_smul]
  unfold starAsymRiskAt
  ring

/-! ## 4. Master star-only gauge-fiber expectation inequality -/

section StarGaugeFiber

variable [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
private theorem pairOf_ne_pairOf {a b c : H} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairOf a b hab ≠ pairOf a c hac := by
  intro heq
  have hs : s(a, b) = s(a, c) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hbc h2
  · exact hab h2.symm

/-- Star-aligned orientation: orients every star edge with `m.sender` first,
and agrees with `refOrientation H` on every non-star edge. -/
private def starOrientation (m : Told H R) : Orientation H := fun z =>
  let p := refOrientation H z
  if p.1.2 = m.sender then ⟨(p.1.2, p.1.1), by rw [Sym2.eq_swap]; exact p.2⟩
  else p

omit [Fintype H] in
private theorem starOrientation_sender (m : Told H R) (h : NonSender m) :
    (starOrientation m (pairOf m.sender h.1 h.2.symm)).1 = (m.sender, h.1) := by
  unfold starOrientation
  rcases refOrientation_pairOf m.sender h.1 h.2.symm with hp | hp
  · simp [hp, h.2]
  · simp [hp]

private def starPartGroup (m : Told H R) : Part H R → Fin 3
  | .split z =>
      if (refOrientation H z).1.1 = m.sender ∨ (refOrientation H z).1.2 = m.sender then 0 else 2
  | .offset _ => 1
  | _ => 2

private abbrev NonStarRestPart (m : Told H R) := {p : Part H R // starPartGroup m p = 2}

private abbrev NonStarRestDraw (m : Told H R) := (p : NonStarRestPart m) → p.1.Val

omit [Fintype H] in
private theorem starOrientation_eq_ref_of_nonStar (m : Told H R) {z : Edge H}
    (hz : ¬ ((refOrientation H z).1.1 = m.sender ∨ (refOrientation H z).1.2 = m.sender)) :
    starOrientation m z = refOrientation H z := by
  unfold starOrientation
  have h2 : (refOrientation H z).1.2 ≠ m.sender := fun h => hz (Or.inr h)
  simp [h2]

private def assembleStarDraw (m : Told H R) (s : NonSender m → ℝ) (θ : H → ℝ)
    (r : NonStarRestDraw m) : Draw H R where
  split := fun i j =>
    if h : i = j then 1 / 2
    else if hi : i = m.sender then s ⟨j, fun hj => h (hi.trans hj.symm)⟩
    else if hj : j = m.sender then 1 - s ⟨i, hi⟩
    else
      let v : ℝ := r ⟨.split (pairOf i j h), by
        change (if (refOrientation H (pairOf i j h)).1.1 = m.sender ∨
            (refOrientation H (pairOf i j h)).1.2 = m.sender then (0 : Fin 3) else 2) = 2
        rcases refOrientation_pairOf i j h with hp | hp <;> simp [hp, hi, hj]⟩
      if (refOrientation H (pairOf i j h)).1 = (i, j) then v else 1 - v
  offset := θ
  logRate := fun h => r ⟨.logRate h, rfl⟩
  wander := fun h k => r ⟨.wander h k, rfl⟩
  deviceLogRate := fun x => r ⟨.deviceLogRate x, rfl⟩
  deviceWander := fun x k => r ⟨.deviceWander x k, rfl⟩
  reportError := fun x => r ⟨.reportError x, rfl⟩
  deviceJitter := fun x => r ⟨.deviceJitter x, rfl⟩
  jitterCount := fun i j => r ⟨.jitterCount i j, rfl⟩
  jitterLevel := fun i j => r ⟨.jitterLevel i j, rfl⟩
  linkPaused := fun i j => r ⟨.linkPaused i j, rfl⟩
  outage := fun i j => r ⟨.outage i j, rfl⟩
  dropped := fun i j q => r ⟨.dropped i j q, rfl⟩
  hostPaused := fun h => r ⟨.hostPaused h, rfl⟩
  reportQuant := fun x => r ⟨.reportQuant x, rfl⟩
  reportOutlier := fun x => r ⟨.reportOutlier x, rfl⟩
  txJitterCount := fun h => r ⟨.txJitterCount h, rfl⟩
  txJitterLevel := fun h => r ⟨.txJitterLevel h, rfl⟩
  rxJitterCount := fun h => r ⟨.rxJitterCount h, rfl⟩
  rxJitterLevel := fun h => r ⟨.rxJitterLevel h, rfl⟩
  pktJitter := fun i j => r ⟨.pktJitter i j, rfl⟩
  mediumStorm := fun h => r ⟨.mediumStorm h, rfl⟩
  stormLoss := fun i j => r ⟨.stormLoss i j, rfl⟩
  channelStorm := r ⟨.channelStorm, rfl⟩

omit [Fintype H] in
private theorem measurable_assembleStarDraw (m : Told H R) :
    Measurable fun q : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m =>
      assembleStarDraw m q.1 q.2.1 q.2.2 := by
  refine measurable_draw ?_
    (measurable_fst.comp measurable_snd)
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.logRate h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (⟨.wander h k, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨.deviceLogRate x, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (⟨.deviceWander x k, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨.reportError x, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨.deviceJitter x, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (⟨.jitterCount i j, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (⟨.jitterLevel i j, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (⟨.linkPaused i j, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (⟨.outage i j, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun q =>
      (measurable_pi_apply (⟨.dropped i j q, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.hostPaused h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨.reportQuant x, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨.reportOutlier x, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.txJitterCount h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.txJitterLevel h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.rxJitterCount h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.rxJitterLevel h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (⟨.pktJitter i j, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun h =>
      (measurable_pi_apply (⟨.mediumStorm h, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (⟨.stormLoss i j, rfl⟩ : NonStarRestPart m)).comp
        (measurable_snd.comp measurable_snd))
    ((measurable_pi_apply (⟨.channelStorm, rfl⟩ : NonStarRestPart m)).comp
      (measurable_snd.comp measurable_snd))
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  dsimp only [assembleStarDraw]
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_const.sub ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  · exact measurable_const.sub ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))

private def dummyStarDraw (m : Told H R) (r : NonStarRestDraw m) : Draw H R :=
  assembleStarDraw m (fun _ => 1 / 2) (fun _ => 0) r

omit [Fintype H] in
private theorem measurable_dummyStarDraw (m : Told H R) : Measurable (dummyStarDraw m) :=
  (measurable_assembleStarDraw m).comp
    ((measurable_const (a := fun _ : NonSender m => (1 / 2 : ℝ))).prodMk
      ((measurable_const (a := fun _ : H => (0 : ℝ))).prodMk measurable_id))

omit [Fintype H] in
private theorem dummyStarDraw_shiftByM_part_eq (m : Told H R) (d : Draw H R)
    (τ : H → ℝ) (p : NonStarRestPart m) :
    ((dummyStarDraw m
      (fun q : NonStarRestPart m => d.part (starOrientation m) q.1)).shiftByM m τ).part
        (starOrientation m) p.1
      = (d.shiftByM m τ).part (starOrientation m) p.1 := by
  rcases p with ⟨p, hp⟩
  cases p with
  | split z =>
    change (dummyStarDraw m (fun q : NonStarRestPart m => d.part (starOrientation m) q.1)).split
        (starOrientation m z).1.1 (starOrientation m z).1.2
      = d.split (starOrientation m z).1.1 (starOrientation m z).1.2
    have hns : ¬ ((refOrientation H z).1.1 = m.sender ∨ (refOrientation H z).1.2 = m.sender) := by
      intro hst; simp [starPartGroup, hst] at hp
    rw [starOrientation_eq_ref_of_nonStar m hns]
    set i := (refOrientation H z).1.1
    set j := (refOrientation H z).1.2
    have hij : i ≠ j := fun he =>
      z.2 (by rw [← (refOrientation H z).2]; exact Sym2.mk_isDiag_iff.mpr he)
    have hi : i ≠ m.sender := fun h => hns (Or.inl h)
    have hj : j ≠ m.sender := fun h => hns (Or.inr h)
    have hpz : pairOf i j hij = z := Subtype.ext (refOrientation H z).2
    dsimp only [dummyStarDraw, assembleStarDraw]
    rw [dite_eq_right hij, dite_eq_right hi, dite_eq_right hj]
    have hori : (refOrientation H (pairOf i j hij)).1 = (i, j) := by rw [hpz]
    rw [ite_eq_left hori]
    change d.split (starOrientation m (pairOf i j hij)).1.1
        (starOrientation m (pairOf i j hij)).1.2 = d.split i j
    rw [hpz, starOrientation_eq_ref_of_nonStar m hns]
  | offset _ => simp [starPartGroup] at hp
  | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _ | reportError _
  | deviceJitter _ | jitterCount _ _ | jitterLevel _ _ | linkPaused _ _
  | outage _ _ | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _
  | txJitterCount _ | txJitterLevel _ | rxJitterCount _ | rxJitterLevel _
  | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm => rfl

private def starOffShiftM (m : Told H R) (f : Member m) (r : NonStarRestDraw m)
    (δ : NonSender m → ℝ) (h : H) : ℝ :=
  if h = m.sender then 0
  else (dummyStarDraw m r).clockAdvanceAtM f h (-extendDelta m δ h)

omit [Fintype H] in
private theorem measurable_starOffShiftM (m : Told H R) (f : Member m) :
    Measurable fun p : NonStarRestDraw m × (NonSender m → ℝ) => starOffShiftM m f p.1 p.2 := by
  have hfst : Measurable fun p : NonStarRestDraw m × (NonSender m → ℝ) => dummyStarDraw m p.1 :=
    (measurable_dummyStarDraw m).comp
      (measurable_fst (α := NonStarRestDraw m) (β := NonSender m → ℝ))
  refine measurable_pi_iff.mpr fun h => ?_
  by_cases hh : h = m.sender
  · simp only [starOffShiftM, hh, ite_true]; exact measurable_const
  · simp only [starOffShiftM, hh, ite_false]
    have hδ : Measurable fun p : NonStarRestDraw m × (NonSender m → ℝ) => -extendDelta m p.2 h :=
      measurable_neg.comp ((measurable_extendDelta m h).comp
        (measurable_snd (α := NonStarRestDraw m) (β := NonSender m → ℝ)))
    have hres := (measurable_clockAdvanceAtM f h).comp (hfst.prodMk hδ)
    exact hres

private def shiftStarRM (m : Told H R) (δ : NonSender m → ℝ)
    (r : NonStarRestDraw m) : NonStarRestDraw m :=
  fun p => ((dummyStarDraw m r).shiftByM m
    (fun h => -extendDelta m δ h)).part (starOrientation m) p.1

omit [Fintype H] in
private theorem measurable_shiftStarRM (m : Told H R) :
    Measurable fun p : NonStarRestDraw m × (NonSender m → ℝ) => shiftStarRM m p.2 p.1 := by
  have hfst : Measurable fun p : NonStarRestDraw m × (NonSender m → ℝ) => dummyStarDraw m p.1 :=
    (measurable_dummyStarDraw m).comp
      (measurable_fst (α := NonStarRestDraw m) (β := NonSender m → ℝ))
  have hτ : Measurable fun q : NonStarRestDraw m × (NonSender m → ℝ) =>
      fun h : H => -extendDelta m q.2 h :=
    measurable_pi_iff.mpr fun h => ((measurable_extendDelta m h).comp
      (measurable_snd (α := NonStarRestDraw m) (β := NonSender m → ℝ))).neg
  have hsh : Measurable fun q : NonStarRestDraw m × (NonSender m → ℝ) =>
      (dummyStarDraw m q.1).shiftByM m (fun h => -extendDelta m q.2 h) :=
    (measurable_shiftByM m).comp (hfst.prodMk hτ)
  exact measurable_pi_iff.mpr fun p => (measurable_part (starOrientation m) p.1).comp hsh

/-- Uniform offset law on `[-f.offsetRange, f.offsetRange]^H`. -/
private def starOffsetPrior (m : Told H R) (f : Member m) : Measure (H → ℝ) :=
  Measure.pi fun _ : H =>
    (volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
      • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)

omit [Fintype H] [DecidableEq H] in
private theorem isProbabilityMeasure_starOffsetCoord (m : Told H R) (f : Member m) :
    IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) := by
  refine ⟨?_⟩
  have hBpos : 0 < volume (Set.Icc (-f.offsetRange) f.offsetRange) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith [f.offsetRange_pos])
  have hBtop : volume (Set.Icc (-f.offsetRange) f.offsetRange) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hBpos.ne' hBtop

omit [DecidableEq H] in
private theorem starOffsetPrior_eq_restrict (m : Told H R) (f : Member m) :
    starOffsetPrior m f =
      (volume (Set.univ.pi fun _ : H => Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
      • volume.restrict (Set.univ.pi fun _ : H => Set.Icc (-f.offsetRange) f.offsetRange) := by
  let B : Set ℝ := Set.Icc (-f.offsetRange) f.offsetRange
  have _ : ∀ _ : H, IsProbabilityMeasure ((volume B)⁻¹ • volume.restrict B) :=
    fun _ => isProbabilityMeasure_starOffsetCoord m f
  refine Measure.pi_eq fun t ht => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi ht),
    ← Set.pi_inter_distrib, volume_pi_pi, volume_pi_pi]
  have hinv : (∏ _ : H, volume B)⁻¹ = ∏ _ : H, (volume B)⁻¹ := by
    rw [Finset.prod_const, Finset.prod_const, ENNReal.inv_pow]
  rw [hinv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (ht h)]

private theorem lintegral_starOffset_shift_le (m : Told H R) (f : Member m)
    (shift : H → ℝ) (hs : shift m.sender = 0)
    (hb : ∀ h : NonSender m, |shift h.1| ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h.1)
    (g : (H → ℝ) → ℝ≥0∞) :
    ∫⁻ θ in {θ : H → ℝ | ∀ h : NonSender m,
        |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1},
      g (θ + shift) ∂(starOffsetPrior m f)
    ≤ ∫⁻ θ, g θ ∂(starOffsetPrior m f) := by
  let I : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  let Box : Set (H → ℝ) := Set.univ.pi fun _ : H => Set.Icc (-f.offsetRange) f.offsetRange
  have hI : MeasurableSet I := by
    have : I = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [I]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  rw [starOffsetPrior_eq_restrict m f, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Measure.restrict_restrict hI]
  have hsub : (fun θ => θ + shift) '' (I ∩ Box) ⊆ Box := by
    rintro _ ⟨θ, ⟨hθI, hθB⟩, rfl⟩ h _
    simp only [Pi.add_apply, Set.mem_Icc]
    by_cases hh : h = m.sender
    · rw [hh, hs, add_zero]
      exact hθB m.sender trivial
    · have h1 := hθI ⟨h, hh⟩
      have h2 := hb ⟨h, hh⟩
      have h3 : |θ h + shift h| ≤ f.offsetRange := by
        calc |θ h + shift h| ≤ |θ h| + |shift h| := abs_add_le _ _
          _ ≤ (f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h)
              + Real.exp m.clockTolerance * f.roundTrip m.sender h := add_le_add h1 h2
          _ = f.offsetRange := by ring
      exact abs_le.mp h3
  have hmp : MeasurePreserving (· + shift) (volume : Measure (H → ℝ)) volume :=
    measurePreserving_add_right volume shift
  calc ∫⁻ θ in I ∩ Box, g (θ + shift) ∂volume
      = ∫⁻ θ' in (· + shift) '' (I ∩ Box), g θ' ∂volume := by
        have himg : (· + shift) ⁻¹' ((· + shift) '' (I ∩ Box)) = I ∩ Box :=
          Set.preimage_image_eq _ (add_left_injective shift)
        rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight shift) g
          ((· + shift) '' (I ∩ Box)), himg]
    _ ≤ ∫⁻ θ' in Box, g θ' ∂volume := lintegral_mono_set hsub

private def starGaugeBody (m : Told H R) (f : Member m) (F : Draw H R → ℝ≥0∞)
    (s : NonSender m → ℝ) (θ : H → ℝ) (r : NonStarRestDraw m) (u : NonSender m → ℝ) : ℝ≥0∞ :=
  F (assembleStarDraw m u (θ + starOffShiftM m f r (starDeltaOf m f s u))
    (shiftStarRM m (starDeltaOf m f s u) r))

omit [Fintype H] in
private theorem measurable_starGaugeBody_aux (m : Told H R)
    (g : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m → ℝ≥0∞) (hg : Measurable g)
    (d : (NonSender m → ℝ) × (NonSender m → ℝ) → NonSender m → ℝ) (hd : Measurable d)
    (off : NonStarRestDraw m × (NonSender m → ℝ) → H → ℝ) (hoff : Measurable off)
    (shR : NonStarRestDraw m × (NonSender m → ℝ) → NonStarRestDraw m) (hshR : Measurable shR) :
    Measurable fun p : ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) =>
      g (p.2, p.1.2.1 + off (p.1.2.2, d (p.1.1, p.2)), shR (p.1.2.2, d (p.1.1, p.2))) := by
  have hpS : Measurable fun p :
      ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) => p.1.1 :=
    measurable_fst.comp measurable_fst
  have hpθ : Measurable fun p :
      ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hpR : Measurable fun p :
      ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) => p.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hpU : Measurable fun p :
      ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) => p.2 :=
    measurable_snd
  have hδ := hd.comp (hpS.prodMk hpU)
  have hoff' := hoff.comp (hpR.prodMk hδ)
  have hshθ : Measurable fun p :
      ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) =>
      p.1.2.1 + off (p.1.2.2, d (p.1.1, p.2)) :=
    measurable_pi_iff.mpr fun h =>
      ((measurable_pi_apply h).comp hpθ).add ((measurable_pi_apply h).comp hoff')
  have hshR' := hshR.comp (hpR.prodMk hδ)
  exact hg.comp (hpU.prodMk (hshθ.prodMk hshR'))

omit [Fintype H] in
private theorem measurable_starGaugeBody (m : Told H R) (f : Member m)
    {F : Draw H R → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ((NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) =>
      starGaugeBody m f F p.1.1 p.1.2.1 p.1.2.2 p.2 :=
  measurable_starGaugeBody_aux m
    (fun q => F (assembleStarDraw m q.1 q.2.1 q.2.2)) (hF.comp (measurable_assembleStarDraw m))
    (fun q => starDeltaOf m f q.1 q.2) (measurable_starDeltaOf m f)
    (fun q => starOffShiftM m f q.1 q.2) (measurable_starOffShiftM m f)
    (fun q => shiftStarRM m q.2 q.1) (measurable_shiftStarRM m)

private theorem lintegral_starGaugeFiber_product_le (m : Told H R) (f : Member m)
    {F : Draw H R → ℝ≥0∞} (hF : Measurable F)
    {μr : Measure (NonStarRestDraw m)} [IsProbabilityMeasure μr]
    (hshiftRM_mp : ∀ δ : NonSender m → ℝ, μr.map (shiftStarRM m δ) = μr)
    (hGoodR_ae : ∀ᵐ r ∂μr, ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread) :
    ∫⁻ s, ∫⁻ θ, ∫⁻ r,
        {θ : H → ℝ | ∀ h : NonSender m,
          |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}.indicator
          (fun θ => ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)) θ
        ∂μr ∂(starOffsetPrior m f) ∂(starSplitPrior m)
      ≤ ∫⁻ u, ∫⁻ θ, ∫⁻ r, F (assembleStarDraw m u θ r)
          ∂μr ∂(starOffsetPrior m f) ∂(starSplitPrior m) := by
  have _ : ∀ _ : H, IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) :=
    fun _ => isProbabilityMeasure_starOffsetCoord m f
  have _ : IsProbabilityMeasure (starOffsetPrior m f) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : H => _))
  let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIθ : MeasurableSet Iθ := by
    have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [Iθ]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  let GoodR : Set (NonStarRestDraw m) := {r | ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread}
  have hGoodR_meas : MeasurableSet GoodR := by
    have : GoodR = ⋂ h : H,
        {r : NonStarRestDraw m | |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread} := by
      ext r; simp [GoodR]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le
        (measurable_pi_apply (⟨.logRate h, rfl⟩ : NonStarRestPart m)).abs measurable_const
  have hG_meas : Measurable fun q : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m =>
      F (assembleStarDraw m q.1 q.2.1 q.2.2) :=
    hF.comp (measurable_assembleStarDraw m)
  have hGbody_meas := measurable_starGaugeBody m f hF
  let K (u : NonSender m → ℝ) : ℝ≥0∞ :=
    ∫⁻ θ, ∫⁻ r, F (assembleStarDraw m u θ r) ∂μr ∂(starOffsetPrior m f)
  have hstep1 : ∀ s : NonSender m → ℝ, (∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) →
      ∫⁻ θ, ∫⁻ r,
          Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)) θ
          ∂μr ∂(starOffsetPrior m f)
        ≤ ∫⁻ u, K u ∂(starSplitPrior m) := by
    intro s hs
    have hbodys : Measurable fun p : ((H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) =>
        starGaugeBody m f F s p.1.1 p.1.2 p.2 := by
      have harg : Measurable fun p : ((H → ℝ) × NonStarRestDraw m) × (NonSender m → ℝ) =>
          ((s, p.1), p.2) :=
        ((measurable_const (a := s)).prodMk measurable_fst).prodMk measurable_snd
      have hres := hGbody_meas.comp harg
      exact hres
    have hΦs : Measurable fun p : (H → ℝ) × NonStarRestDraw m =>
        Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ p.2 u ∂(starSplitPrior m)) p.1 := by
      have heq : (fun p : (H → ℝ) × NonStarRestDraw m =>
            Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ p.2 u ∂(starSplitPrior m)) p.1)
          = {p : (H → ℝ) × NonStarRestDraw m | p.1 ∈ Iθ}.indicator
              (fun p => ∫⁻ u, starGaugeBody m f F s p.1 p.2 u ∂(starSplitPrior m)) := by
        funext p; by_cases hp : p.1 ∈ Iθ <;> simp [hp]
      rw [heq]
      exact hbodys.lintegral_prod_right'.indicator (hIθ.preimage measurable_fst)
    have hbr : ∀ r : NonStarRestDraw m,
        Measurable fun p : (H → ℝ) × (NonSender m → ℝ) =>
          starGaugeBody m f F s p.1 r p.2 := fun r => by
      have harg : Measurable fun p : (H → ℝ) × (NonSender m → ℝ) => ((p.1, r), p.2) :=
        (measurable_fst.prodMk (measurable_const (a := r))).prodMk measurable_snd
      have hres := hbodys.comp harg
      exact hres
    have hinner : ∀ r : NonStarRestDraw m,
        ∫⁻ θ, Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)) θ
            ∂(starOffsetPrior m f)
          = ∫⁻ θ in Iθ, ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)
              ∂(starOffsetPrior m f) := fun r =>
      lintegral_indicator hIθ _
    have hbound_r : ∀ r ∈ GoodR,
        ∫⁻ θ in Iθ, ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m) ∂(starOffsetPrior m f)
          ≤ ∫⁻ u, ∫⁻ θ, F (assembleStarDraw m u θ (shiftStarRM m (starDeltaOf m f s u) r))
              ∂(starOffsetPrior m f) ∂(starSplitPrior m) := by
      intro r hr
      calc ∫⁻ θ in Iθ, ∫⁻ u, starGaugeBody m f F s θ r u
            ∂(starSplitPrior m) ∂(starOffsetPrior m f)
          = ∫⁻ u, ∫⁻ θ in Iθ, starGaugeBody m f F s θ r u
              ∂(starOffsetPrior m f) ∂(starSplitPrior m) :=
            lintegral_lintegral_swap (hbr r).aemeasurable
        _ ≤ ∫⁻ u, ∫⁻ θ, F (assembleStarDraw m u θ (shiftStarRM m (starDeltaOf m f s u) r))
              ∂(starOffsetPrior m f) ∂(starSplitPrior m) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_starSplitPrior_mem_Ioo m] with u hu
            have hs0 : starOffShiftM m f r (starDeltaOf m f s u) m.sender = 0 := by
              simp [starOffShiftM]
            have hbd : ∀ h : NonSender m,
                |starOffShiftM m f r (starDeltaOf m f s u) h.1|
                  ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h.1 := fun h => by
              simp only [starOffShiftM, h.2, ite_false]
              rw [extendDelta_of_ne m _ h.2]
              have hlog : |(dummyStarDraw m r).logRate h.1| ≤ f.rateSpread := hr h.1
              have h1 := Draw.abs_clockAdvanceAtM_le hlog (-(starDeltaOf m f s u h))
              rw [abs_neg] at h1
              have hrt := f.roundTrip_pos m.sender h.1
              have h2 : |starDeltaOf m f s u h| ≤ f.roundTrip m.sender h.1 := by
                dsimp only [starDeltaOf]
                rw [abs_mul, abs_of_pos hrt]
                have hdiff : |u h - s h| ≤ 1 := abs_le.mpr ⟨by linarith [(hu h).1, (hs h).2],
                  by linarith [(hu h).2, (hs h).1]⟩
                nlinarith
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
            exact lintegral_starOffset_shift_le m f
              (starOffShiftM m f r (starDeltaOf m f s u)) hs0 hbd
              (fun θ => F (assembleStarDraw m u θ (shiftStarRM m (starDeltaOf m f s u) r)))
    have hK_swap : Measurable fun p : NonStarRestDraw m × (NonSender m → ℝ) =>
        ∫⁻ θ, F (assembleStarDraw m p.2 θ (shiftStarRM m (starDeltaOf m f s p.2) p.1))
          ∂(starOffsetPrior m f) := by
      have hG3 : Measurable fun q : (NonStarRestDraw m × (NonSender m → ℝ)) × (H → ℝ) =>
          F (assembleStarDraw m q.1.2 q.2 (shiftStarRM m (starDeltaOf m f s q.1.2) q.1.1)) := by
        have hδ : Measurable fun q : (NonStarRestDraw m × (NonSender m → ℝ)) × (H → ℝ) =>
            starDeltaOf m f s q.1.2 := by
          have harg : Measurable fun q : (NonStarRestDraw m × (NonSender m → ℝ)) × (H → ℝ) =>
              (s, q.1.2) :=
            (measurable_const (a := s)).prodMk (measurable_snd.comp measurable_fst)
          have h := (measurable_starDeltaOf m f).comp harg
          exact h
        have hshR : Measurable fun q : (NonStarRestDraw m × (NonSender m → ℝ)) × (H → ℝ) =>
            shiftStarRM m (starDeltaOf m f s q.1.2) q.1.1 := by
          have harg : Measurable fun q : (NonStarRestDraw m × (NonSender m → ℝ)) × (H → ℝ) =>
              (q.1.1, starDeltaOf m f s q.1.2) :=
            (measurable_fst.comp measurable_fst).prodMk hδ
          have h := (measurable_shiftStarRM m).comp harg
          exact h
        have harg : Measurable fun q : (NonStarRestDraw m × (NonSender m → ℝ)) × (H → ℝ) =>
            (q.1.2, (q.2, shiftStarRM m (starDeltaOf m f s q.1.2) q.1.1)) :=
          (measurable_snd.comp measurable_fst).prodMk (measurable_snd.prodMk hshR)
        have h := hG_meas.comp harg
        exact h
      exact hG3.lintegral_prod_right'
    calc ∫⁻ θ, ∫⁻ r,
            Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)) θ
            ∂μr ∂(starOffsetPrior m f)
        = ∫⁻ r, ∫⁻ θ,
            Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)) θ
            ∂(starOffsetPrior m f) ∂μr :=
          lintegral_lintegral_swap hΦs.aemeasurable
      _ = ∫⁻ r, ∫⁻ θ in Iθ, ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)
            ∂(starOffsetPrior m f) ∂μr :=
          lintegral_congr hinner
      _ = ∫⁻ r in GoodR, ∫⁻ θ in Iθ, ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)
            ∂(starOffsetPrior m f) ∂μr := by
          rw [Measure.restrict_eq_self_of_ae_mem (s := GoodR) hGoodR_ae]
      _ ≤ ∫⁻ r in GoodR, ∫⁻ u, ∫⁻ θ,
            F (assembleStarDraw m u θ (shiftStarRM m (starDeltaOf m f s u) r))
              ∂(starOffsetPrior m f) ∂(starSplitPrior m) ∂μr :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hGoodR_meas hbound_r)
      _ ≤ ∫⁻ r, ∫⁻ u, ∫⁻ θ,
            F (assembleStarDraw m u θ (shiftStarRM m (starDeltaOf m f s u) r))
              ∂(starOffsetPrior m f) ∂(starSplitPrior m) ∂μr :=
          setLIntegral_le_lintegral GoodR _
      _ = ∫⁻ u, ∫⁻ r, ∫⁻ θ,
            F (assembleStarDraw m u θ (shiftStarRM m (starDeltaOf m f s u) r))
              ∂(starOffsetPrior m f) ∂μr ∂(starSplitPrior m) :=
          lintegral_lintegral_swap hK_swap.aemeasurable
      _ = ∫⁻ u, K u ∂(starSplitPrior m) := by
          refine lintegral_congr fun u => ?_
          have hGu_prod : Measurable fun p : NonStarRestDraw m × (H → ℝ) =>
              F (assembleStarDraw m u p.2 p.1) := by
            have harg : Measurable fun p : NonStarRestDraw m × (H → ℝ) => (u, (p.2, p.1)) :=
              (measurable_const (a := u)).prodMk (measurable_snd.prodMk measurable_fst)
            have h := hG_meas.comp harg
            exact h
          have hGu : Measurable fun r : NonStarRestDraw m =>
              ∫⁻ θ, F (assembleStarDraw m u θ r) ∂(starOffsetPrior m f) :=
            hGu_prod.lintegral_prod_right'
          have hsm : Measurable (shiftStarRM m (starDeltaOf m f s u)) :=
            (measurable_shiftStarRM m).comp (measurable_id.prodMk measurable_const)
          rw [← lintegral_map hGu hsm, hshiftRM_mp (starDeltaOf m f s u)]
          exact lintegral_lintegral_swap hGu_prod.aemeasurable
  calc ∫⁻ s, ∫⁻ θ, ∫⁻ r,
          Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F s θ r u ∂(starSplitPrior m)) θ
          ∂μr ∂(starOffsetPrior m f) ∂(starSplitPrior m)
      ≤ ∫⁻ _s, (∫⁻ u, K u ∂(starSplitPrior m)) ∂(starSplitPrior m) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_starSplitPrior_mem_Ioo m] with s hs
        exact hstep1 s hs
    _ = ∫⁻ u, K u ∂(starSplitPrior m) := by rw [lintegral_const, measure_univ, mul_one]

/-- **Master star-only gauge-fiber expectation inequality:**
for every member `f` of `StreamingWorld`, every random world `hD : Prior m f P D`,
and every measurable `F : Draw H R → ℝ≥0∞`, averaging
`F (Draw.starGaugeShift m f (extendDelta m δ) d)` over the independent star-link
posterior `starFiberMeasure` on `interiorOffsets m f` is bounded above by
`∫⁻ ω, F (D ω) ∂P`. -/
theorem lintegral_starGaugeFiber_le {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {F : Draw H R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d)
          ∂(starFiberMeasure m f (Draw.starSplits m d)))
        (D ω) ∂P
      ≤ ∫⁻ ω, F (D ω) ∂P := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := starOrientation m
  let S₀ : Set (Part H R) := {p | starPartGroup m p = 0}
  let S₁ : Set (Part H R) := {p | starPartGroup m p = 1}
  let S₂ : Set (Part H R) := {p | starPartGroup m p = 2}
  let Xs : Ω → NonSender m → ℝ := fun ω => Draw.starSplits m (D ω)
  let Xθ : Ω → H → ℝ := fun ω => (D ω).offset
  let Xr : Ω → NonStarRestDraw m := fun ω p => (D ω).part o p.1
  have hXsm : AEMeasurable Xs P := (measurable_starSplits m).comp_aemeasurable hm
  have hXθm : AEMeasurable Xθ P := measurable_draw_offset.comp_aemeasurable hm
  have hXrm : AEMeasurable Xr P :=
    (measurable_pi_iff.mpr fun p : NonStarRestPart m => measurable_part o p.1).comp_aemeasurable hm
  have hrec : ∀ ω, assembleStarDraw m (Xs ω) (Xθ ω) (Xr ω) = D ω := fun ω => by
    cases hDω : D ω with
    | mk sp off lr w dlr dw re dj jc jl lp out dr hp rq ro txc txl rxc rxl pj =>
      have hsw := hD.split_swap ω
      rw [hDω] at hsw
      have hsp_eq : (assembleStarDraw m (Xs ω) (Xθ ω) (Xr ω)).split = sp := by
        funext i j
        dsimp only [assembleStarDraw, Xs, Xr, Draw.starSplits, o]
        rw [hDω]
        by_cases h : i = j
        · subst h
          rw [dite_eq_left rfl]
          linarith [hsw i i]
        · rw [dite_eq_right h]
          by_cases hi : i = m.sender
          · subst hi; simp
          · rw [dite_eq_right hi]
            by_cases hj : j = m.sender
            · subst hj
              rw [dite_eq_left rfl]
              linarith [hsw i m.sender]
            · rw [dite_eq_right hj]
              have hns : ¬ ((refOrientation H (pairOf i j h)).1.1 = m.sender ∨
                  (refOrientation H (pairOf i j h)).1.2 = m.sender) := by
                rcases refOrientation_pairOf i j h with hp' | hp' <;> simp [hp', hi, hj]
              change (if (refOrientation H (pairOf i j h)).1 = (i, j) then
                sp (starOrientation m (pairOf i j h)).1.1 (starOrientation m (pairOf i j h)).1.2
                else 1 - sp (starOrientation m (pairOf i j h)).1.1
                  (starOrientation m (pairOf i j h)).1.2)
                = sp i j
              rw [starOrientation_eq_ref_of_nonStar m hns]
              rcases refOrientation_pairOf i j h with hp' | hp'
              · simp [hp']
              · have hne : (j, i) ≠ (i, j) := fun he => h (Prod.mk.inj he).1.symm
                simp only [hp', hne, ite_false]
                linarith [hsw i j]
      have hoff_eq : (assembleStarDraw m (Xs ω) (Xθ ω) (Xr ω)).offset = off := by
        change (D ω).offset = off; rw [hDω]
      simp only [assembleStarDraw, Draw.mk.injEq] at hsp_eq hoff_eq ⊢
      refine ⟨hsp_eq, hoff_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp [Xr, Draw.part, hDω])
  let μr : Measure (NonStarRestDraw m) := P.map Xr
  have _ : IsProbabilityMeasure μr := (Measure.isProbabilityMeasure_map_iff hXrm).mpr hprob
  have _ : ∀ _ : H, IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) :=
    fun _ => isProbabilityMeasure_starOffsetCoord m f
  have _ : IsProbabilityMeasure (starOffsetPrior m f) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : H => _))
  have hlaw_s : P.map Xs = starSplitPrior m := by
    have hinj : Function.Injective (fun h : NonSender m =>
        (Part.split (pairOf m.sender h.1 h.2.symm) : Part H R)) := fun a b hab => by
      injection hab with hz
      by_contra hne
      exact pairOf_ne_pairOf a.2.symm b.2.symm (fun he => hne (Subtype.ext he)) hz
    have hind_s : iIndepFun (fun (h : NonSender m) ω =>
        (D ω).part o (.split (pairOf m.sender h.1 h.2.symm))) P :=
      (hD.independent o).precomp hinj
    have hXs_eq : ∀ h : NonSender m, (fun ω => Xs ω h)
        = fun ω => (D ω).part o (.split (pairOf m.sender h.1 h.2.symm)) := fun h => by
      funext ω
      change (D ω).split m.sender h.1
        = (D ω).split (starOrientation m (pairOf m.sender h.1 h.2.symm)).1.1
            (starOrientation m (pairOf m.sender h.1 h.2.symm)).1.2
      rw [starOrientation_sender m h]
    have hind_Xs : iIndepFun (fun (h : NonSender m) ω => Xs ω h) P := by
      convert hind_s using 1; funext h; exact hXs_eq h
    have hmap := hind_Xs.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ h : NonSender m, IsProbabilityMeasure (P.map fun ω => Xs ω h) :=
      fun h => (Measure.isProbabilityMeasure_map_iff (hXsm.eval h)).mpr hprob
    rw [show Xs = fun ω h => Xs ω h from rfl, hmap, Measure.infinitePi_eq_pi, starSplitPrior]
    congr 1; funext h
    exact (hD.split_law m.sender h.1 h.2.symm).map_eq
  have hlaw_θ : P.map Xθ = starOffsetPrior m f := by
    have hind_θ : iIndepFun (fun (h : H) ω => (D ω).part o (.offset h)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_θ.map_fun_eq_infinitePi_map₀ hXθm
    have _ : ∀ h : H, IsProbabilityMeasure (P.map fun ω => (D ω).offset h) :=
      fun h => (Measure.isProbabilityMeasure_map_iff (hXθm.eval h)).mpr hprob
    rw [show Xθ = fun ω h => (D ω).offset h from rfl, hmap, Measure.infinitePi_eq_pi,
      starOffsetPrior]
    congr 1; funext h
    exact (hD.offset_law h).map_eq
  have hind_s_rest : IndepFun Xs (fun ω => (Xθ ω, Xr ω)) P := by
    have hdisj : Disjoint S₀ (S₁ ∪ S₂) := Set.disjoint_left.mpr fun p h0 h12 => by
      rcases h12 with h1 | h2 <;> simp_all [S₀, S₁, S₂]
    have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      fun p => (measurable_part o p).comp_aemeasurable hm
    have hmemS₀ : ∀ h : NonSender m, Part.split (pairOf m.sender h.1 h.2.symm) ∈ S₀ := fun h => by
      change (if (refOrientation H (pairOf m.sender h.1 h.2.symm)).1.1 = m.sender ∨
          (refOrientation H (pairOf m.sender h.1 h.2.symm)).1.2 = m.sender
        then (0 : Fin 3) else 2) = 0
      rcases refOrientation_pairOf m.sender h.1 h.2.symm with hp | hp <;> simp [hp]
    have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (h : NonSender m) =>
        (v ⟨.split (pairOf m.sender h.1 h.2.symm), hmemS₀ h⟩ : ℝ) :=
      measurable_pi_iff.mpr fun h => measurable_pi_apply _
    have hψ : Measurable fun (v : (p : ↑(S₁ ∪ S₂)) → p.1.Val) =>
        ((fun h : H => (v ⟨.offset h, Or.inl rfl⟩ : ℝ)),
         (fun p : NonStarRestPart m => v ⟨p.1, Or.inr p.2⟩)) :=
      (measurable_pi_iff.mpr fun h => measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun p => measurable_pi_apply _)
    have hcomp := h1.comp hφ hψ
    convert hcomp using 1
    · funext ω h
      change (D ω).split m.sender h.1
        = (D ω).split (starOrientation m (pairOf m.sender h.1 h.2.symm)).1.1
            (starOrientation m (pairOf m.sender h.1 h.2.symm)).1.2
      rw [starOrientation_sender m h]
    · rfl
  have hind_θ_r : IndepFun Xθ Xr P := by
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p h1 h2 => by simp_all [S₁, S₂]
    have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      fun p => (measurable_part o p).comp_aemeasurable hm
    have hφ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) => (v ⟨.offset h, rfl⟩ : ℝ) :=
      measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
    exact h1.comp hφ measurable_id
  have hprod_joint : P.map (fun ω => (Xs ω, Xθ ω, Xr ω))
      = (starSplitPrior m).prod ((starOffsetPrior m f).prod μr) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hXsm (hXθm.prodMk hXrm)).mp hind_s_rest
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hXθm hXrm).mp hind_θ_r
    rw [h1, h2, hlaw_s, hlaw_θ]
  have hshiftRM_mp : ∀ δ : NonSender m → ℝ, μr.map (shiftStarRM m δ) = μr := fun δ => by
    have hsm : Measurable (shiftStarRM m δ) :=
      (measurable_shiftStarRM m).comp (measurable_id.prodMk measurable_const)
    have hpoint : ∀ ω, shiftStarRM m δ (Xr ω)
        = fun p : NonStarRestPart m =>
            ((D ω).shiftBy m (fun h => -extendDelta m δ h)).part o p.1 := fun ω => by
      funext p
      rw [show shiftStarRM m δ (Xr ω) p
          = ((dummyStarDraw m (Xr ω)).shiftByM m (fun h => -extendDelta m δ h)).part o p.1 from rfl,
        dummyStarDraw_shiftByM_part_eq m (D ω) _ p,
        Draw.shiftByM_eq_shiftBy _
          (fun h k => hD.wander_continuous ω h k)
          (fun x k => hD.deviceWander_continuous ω x k)
          (fun x => hD.reportError_continuous ω x)
          (fun i j t => (hD.jitterCount_law i j).rightContinuous ω t)
          (fun i j t => (hD.linkPaused_law i j).rightContinuous ω t)
          (fun i j t => (hD.outage_law i j).rightContinuous ω t)
          (fun h t => (hD.hostPaused_law h).rightContinuous ω t)
          (fun h t => (hD.txJitterCount_law h).rightContinuous ω t)
          (fun h t => (hD.rxJitterCount_law h).rightContinuous ω t)
          (fun h t => (hD.mediumStorm_law h).rightContinuous ω t)
          (fun i j t => (hD.stormLoss_law i j).rightContinuous ω t)
          (fun t => hD.channelStorm_law.rightContinuous ω t)]
    have hproj_meas : Measurable fun d : Draw H R => (fun p : NonStarRestPart m => d.part o p.1) :=
      measurable_pi_iff.mpr fun p => measurable_part o p.1
    change (P.map Xr).map (shiftStarRM m δ) = P.map Xr
    rw [AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hXrm]
    have hcomp : shiftStarRM m δ ∘ Xr
        = (fun d : Draw H R => (fun p : NonStarRestPart m => d.part o p.1)) ∘
            (Draw.shiftBy m (fun h => -extendDelta m δ h) ∘ D) := funext hpoint
    have hsh_aem : AEMeasurable (Draw.shiftBy m (fun h => -extendDelta m δ h) ∘ D) P :=
      (measurable_shiftBy m _).comp_aemeasurable hm
    rw [hcomp,
      ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hsh_aem,
      show P.map (Draw.shiftBy m (fun h => -extendDelta m δ h) ∘ D)
        = P.map (fun ω => (D ω).shiftBy m (fun h => -extendDelta m δ h)) from rfl,
      hD.map_shiftBy _,
      AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hm]
    rfl
  have hstar_rec : ∀ ω (u : NonSender m → ℝ),
      let δ := starDeltaOf m f (Xs ω) u
      assembleStarDraw m u (Xθ ω + starOffShiftM m f (Xr ω) δ) (shiftStarRM m δ (Xr ω))
        = Draw.starGaugeShift m f (extendDelta m δ) (D ω) := fun ω u => by
    intro δ
    have hsw := hD.split_swap ω
    have hsh_part : ∀ p : NonStarRestPart m,
        shiftStarRM m δ (Xr ω) p
          = (Draw.starGaugeShift m f (extendDelta m δ) (D ω)).part o p.1 := fun p => by
      rw [show shiftStarRM m δ (Xr ω) p
          = ((dummyStarDraw m (Xr ω)).shiftByM m (fun h => -extendDelta m δ h)).part o p.1 from rfl,
        dummyStarDraw_shiftByM_part_eq m (D ω) _ p,
        Draw.shiftByM_eq_shiftBy _
          (fun h k => hD.wander_continuous ω h k)
          (fun x k => hD.deviceWander_continuous ω x k)
          (fun x => hD.reportError_continuous ω x)
          (fun i j t => (hD.jitterCount_law i j).rightContinuous ω t)
          (fun i j t => (hD.linkPaused_law i j).rightContinuous ω t)
          (fun i j t => (hD.outage_law i j).rightContinuous ω t)
          (fun h t => (hD.hostPaused_law h).rightContinuous ω t)
          (fun h t => (hD.txJitterCount_law h).rightContinuous ω t)
          (fun h t => (hD.rxJitterCount_law h).rightContinuous ω t)
          (fun h t => (hD.mediumStorm_law h).rightContinuous ω t)
          (fun i j t => (hD.stormLoss_law i j).rightContinuous ω t)
          (fun t => hD.channelStorm_law.rightContinuous ω t)]
      rcases p with ⟨p, hp⟩
      cases p with
      | split z =>
        have hns : ¬ ((refOrientation H z).1.1 = m.sender
            ∨ (refOrientation H z).1.2 = m.sender) := by
          intro hst; simp [starPartGroup, hst] at hp
        change (D ω).split (starOrientation m z).1.1 (starOrientation m z).1.2
          = (Draw.starGaugeShift m f (extendDelta m δ) (D ω)).split
              (starOrientation m z).1.1 (starOrientation m z).1.2
        rw [starOrientation_eq_ref_of_nonStar m hns]
        dsimp only [Draw.starGaugeShift]
        rw [ite_eq_right hns]
      | offset _ => simp [starPartGroup] at hp
      | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _ | reportError _
      | deviceJitter _ | jitterCount _ _ | jitterLevel _ _ | linkPaused _ _
      | outage _ _ | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _
      | txJitterCount _ | txJitterLevel _ | rxJitterCount _ | rxJitterLevel _
      | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm => rfl
    have hsp_eq : (assembleStarDraw m u (Xθ ω + starOffShiftM m f (Xr ω) δ)
          (shiftStarRM m δ (Xr ω))).split
        = (Draw.starGaugeShift m f (extendDelta m δ) (D ω)).split := by
      funext i j
      dsimp only [assembleStarDraw, Draw.starGaugeShift]
      by_cases h : i = j
      · subst h
        rw [dite_eq_left rfl]
        have hself : (D ω).split i i = 1 / 2 := by linarith [hsw i i]
        split_ifs <;> simp [hself]
      · rw [dite_eq_right h]
        by_cases hi : i = m.sender
        · subst hi
          rw [dite_eq_left rfl, ite_eq_left (Or.inl rfl), extendDelta_sender,
            extendDelta_of_ne m δ (Ne.symm h), sub_zero]
          dsimp only [δ, starDeltaOf, Xs, Draw.starSplits]
          have hrt : f.roundTrip m.sender j ≠ 0 := (f.roundTrip_pos m.sender j).ne'
          field_simp [hrt]; ring
        · rw [dite_eq_right hi]
          by_cases hj : j = m.sender
          · subst hj
            rw [dite_eq_left rfl, ite_eq_left (Or.inr rfl), extendDelta_sender,
              extendDelta_of_ne m δ hi, zero_sub, f.roundTrip_symm i m.sender]
            dsimp only [δ, starDeltaOf, Xs, Draw.starSplits]
            have hrt : f.roundTrip m.sender i ≠ 0 := (f.roundTrip_pos m.sender i).ne'
            have hsw' : (D ω).split i m.sender = 1 - (D ω).split m.sender i := by
              linarith [hsw i m.sender]
            rw [hsw']
            field_simp [hrt]; ring
          · rw [dite_eq_right hj]
            have hns_ij : ¬ (i = m.sender ∨ j = m.sender) := fun hst => hst.elim hi hj
            rw [ite_eq_right hns_ij]
            have hns : ¬ ((refOrientation H (pairOf i j h)).1.1 = m.sender ∨
                (refOrientation H (pairOf i j h)).1.2 = m.sender) := by
              rcases refOrientation_pairOf i j h with hp' | hp' <;> simp [hp', hi, hj]
            have hpart := hsh_part ⟨.split (pairOf i j h), by simp [starPartGroup, hns]⟩
            change (if (refOrientation H (pairOf i j h)).1 = (i, j) then
                shiftStarRM m δ (Xr ω) ⟨.split (pairOf i j h), _⟩
              else 1 - shiftStarRM m δ (Xr ω) ⟨.split (pairOf i j h), _⟩) = (D ω).split i j
            rw [hpart]
            change (if (refOrientation H (pairOf i j h)).1 = (i, j) then
                (Draw.starGaugeShift m f (extendDelta m δ) (D ω)).split
                  (starOrientation m (pairOf i j h)).1.1 (starOrientation m (pairOf i j h)).1.2
              else 1 - (Draw.starGaugeShift m f (extendDelta m δ) (D ω)).split
                  (starOrientation m (pairOf i j h)).1.1 (starOrientation m (pairOf i j h)).1.2)
              = (D ω).split i j
            rw [starOrientation_eq_ref_of_nonStar m hns]
            dsimp only [Draw.starGaugeShift]
            rw [ite_eq_right hns]
            rcases refOrientation_pairOf i j h with hp' | hp'
            · simp [hp']
            · have hne : (j, i) ≠ (i, j) := fun he => h (Prod.mk.inj he).1.symm
              simp only [hp', hne, ite_false]
              linarith [hsw i j]
    have hoff_eq : Xθ ω + starOffShiftM m f (Xr ω) δ
        = fun h => (D ω).offset h + (D ω).offsetShift f h (extendDelta m δ h) := by
      funext h
      change (D ω).offset h + starOffShiftM m f (Xr ω) δ h = _
      congr 1
      by_cases hh : h = m.sender
      · subst hh
        simp [starOffShiftM, extendDelta_sender, Draw.offsetShift_zero]
      · simp only [starOffShiftM, hh, ite_false]
        have hca_eq : (dummyStarDraw m (Xr ω)).clockAdvanceAtM f h (-extendDelta m δ h)
            = (D ω).clockAdvanceAtM f h (-extendDelta m δ h) := rfl
        rw [hca_eq, Draw.clockAdvanceAtM_eq_offsetShift (fun h' k => hD.wander_continuous ω h' k)]
    cases hst : Draw.starGaugeShift m f (extendDelta m δ) (D ω) with
    | mk sp off lr w dlr dw re dj jc jl lp out dr hp rq ro txc txl rxc rxl pj =>
      have hsp' : (assembleStarDraw m u (Xθ ω + starOffShiftM m f (Xr ω) δ)
          (shiftStarRM m δ (Xr ω))).split = sp := by rw [hsp_eq, hst]
      have hoff' : Xθ ω + starOffShiftM m f (Xr ω) δ = off := by
        rw [hoff_eq]; exact congrArg Draw.offset hst
      simp only [assembleStarDraw, Draw.mk.injEq] at hsp' ⊢
      refine ⟨hsp', hoff', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · funext h; exact (hsh_part ⟨.logRate h, rfl⟩).trans (by rw [hst]; rfl)
      · funext h k; exact (hsh_part ⟨.wander h k, rfl⟩).trans (by rw [hst]; rfl)
      · funext x; exact (hsh_part ⟨.deviceLogRate x, rfl⟩).trans (by rw [hst]; rfl)
      · funext x k; exact (hsh_part ⟨.deviceWander x k, rfl⟩).trans (by rw [hst]; rfl)
      · funext x; exact (hsh_part ⟨.reportError x, rfl⟩).trans (by rw [hst]; rfl)
      · funext x; exact (hsh_part ⟨.deviceJitter x, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j; exact (hsh_part ⟨.jitterCount i j, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j; exact (hsh_part ⟨.jitterLevel i j, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j; exact (hsh_part ⟨.linkPaused i j, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j; exact (hsh_part ⟨.outage i j, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j q; exact (hsh_part ⟨.dropped i j q, rfl⟩).trans (by rw [hst]; rfl)
      · funext h; exact (hsh_part ⟨.hostPaused h, rfl⟩).trans (by rw [hst]; rfl)
      · funext x; exact (hsh_part ⟨.reportQuant x, rfl⟩).trans (by rw [hst]; rfl)
      · funext x; exact (hsh_part ⟨.reportOutlier x, rfl⟩).trans (by rw [hst]; rfl)
      · funext h; exact (hsh_part ⟨.txJitterCount h, rfl⟩).trans (by rw [hst]; rfl)
      · funext h; exact (hsh_part ⟨.txJitterLevel h, rfl⟩).trans (by rw [hst]; rfl)
      · funext h; exact (hsh_part ⟨.rxJitterCount h, rfl⟩).trans (by rw [hst]; rfl)
      · funext h; exact (hsh_part ⟨.rxJitterLevel h, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j; exact (hsh_part ⟨.pktJitter i j, rfl⟩).trans (by rw [hst]; rfl)
      · funext h; exact (hsh_part ⟨.mediumStorm h, rfl⟩).trans (by rw [hst]; rfl)
      · funext i j; exact (hsh_part ⟨.stormLoss i j, rfl⟩).trans (by rw [hst]; rfl)
      · exact (hsh_part ⟨.channelStorm, rfl⟩).trans (by rw [hst]; rfl)
  let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIθ : MeasurableSet Iθ := by
    have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [Iθ]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  let GoodR : Set (NonStarRestDraw m) := {r | ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread}
  have hGoodR_meas : MeasurableSet GoodR := by
    have : GoodR = ⋂ h : H,
        {r : NonStarRestDraw m | |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread} := by
      ext r; simp [GoodR]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le
        (measurable_pi_apply (⟨.logRate h, rfl⟩ : NonStarRestPart m)).abs measurable_const
  have hGoodR_ae : ∀ᵐ r ∂μr, ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread := by
    rw [ae_iff]
    change μr GoodRᶜ = 0
    rw [Measure.map_apply_of_aemeasurable hXrm hGoodR_meas.compl]
    have hreg := hD.ae_regular
    rw [ae_iff] at hreg
    refine measure_mono_null (fun ω hω => ?_) hreg
    intro hr; apply hω; intro h; exact abs_le.mpr (hr.logRate_mem h)
  have hG_meas : Measurable fun q : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m =>
      F (assembleStarDraw m q.1 q.2.1 q.2.2) :=
    hF.comp (measurable_assembleStarDraw m)
  have hGbody_meas := measurable_starGaugeBody m f hF
  let Φ (q : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m) : ℝ≥0∞ :=
    Iθ.indicator (fun θ => ∫⁻ u, starGaugeBody m f F q.1 θ q.2.2 u ∂(starSplitPrior m)) q.2.1
  have hΦ_meas : Measurable Φ := by
    have hset : MeasurableSet {q : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m | q.2.1 ∈ Iθ} :=
      hIθ.preimage (measurable_fst.comp measurable_snd)
    have heq : Φ = {q : (NonSender m → ℝ) × (H → ℝ) × NonStarRestDraw m | q.2.1 ∈ Iθ}.indicator
        (fun q => ∫⁻ u, starGaugeBody m f F q.1 q.2.1 q.2.2 u ∂(starSplitPrior m)) := by
      funext q; by_cases hq : q.2.1 ∈ Iθ <;> simp [Φ, hq]
    rw [heq]
    exact hGbody_meas.lintegral_prod_right'.indicator hset
  have hlhs_eq : ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d)
          ∂(starFiberMeasure m f (Draw.starSplits m d)))
        (D ω) ∂P
      = ∫⁻ s, ∫⁻ θ, ∫⁻ r, Φ (s, θ, r) ∂μr ∂(starOffsetPrior m f) ∂(starSplitPrior m) := by
    have hpt : ∀ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d)
            ∂(starFiberMeasure m f (Draw.starSplits m d)))
          (D ω)
        = Φ (Xs ω, Xθ ω, Xr ω) := fun ω => by
      by_cases hmem : D ω ∈ interiorOffsets m f
      · have hmem' : Xθ ω ∈ Iθ := hmem
        rw [Set.indicator_of_mem hmem]
        simp only [Φ, Set.indicator_of_mem hmem', starFiberMeasure]
        have hFg_meas : Measurable fun δ : NonSender m → ℝ =>
            F (Draw.starGaugeShift m f (extendDelta m δ) (D ω)) := by
          have heq : (fun δ => F (Draw.starGaugeShift m f (extendDelta m δ) (D ω)))
              = fun δ => F (Draw.starGaugeShiftM m f (extendDelta m δ) (D ω)) :=
            funext fun δ => by rw [Draw.starGaugeShiftM_eq_starGaugeShift (hD.shaped ω)]
          rw [heq]
          have hext : Measurable fun δ : NonSender m → ℝ => extendDelta m δ :=
            measurable_pi_iff.mpr fun h => measurable_extendDelta m h
          exact hF.comp ((measurable_starGaugeShiftM m f).comp (measurable_const.prodMk hext))
        rw [lintegral_map hFg_meas (measurable_starDeltaOf_apply m f (Draw.starSplits m (D ω)))]
        refine lintegral_congr fun u => congrArg F (hstar_rec ω u).symm
      · have hmem' : Xθ ω ∉ Iθ := hmem
        rw [Set.indicator_of_notMem hmem]
        simp [Φ, hmem']
    simp_rw [hpt]
    have hX_meas : AEMeasurable (fun ω => (Xs ω, Xθ ω, Xr ω)) P := hXsm.prodMk (hXθm.prodMk hXrm)
    rw [← lintegral_map' hΦ_meas.aemeasurable hX_meas, hprod_joint,
      lintegral_prod _ hΦ_meas.aemeasurable]
    refine lintegral_congr fun s => ?_
    exact lintegral_prod _ (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hrhs_eq : ∫⁻ ω, F (D ω) ∂P
      = ∫⁻ u, ∫⁻ θ, ∫⁻ r, F (assembleStarDraw m u θ r) ∂μr ∂(starOffsetPrior m f)
          ∂(starSplitPrior m) := by
    have hpt : ∀ ω, F (D ω) = F (assembleStarDraw m (Xs ω) (Xθ ω) (Xr ω)) := fun ω =>
      congrArg F (hrec ω).symm
    simp_rw [hpt]
    have hX_meas : AEMeasurable (fun ω => (Xs ω, Xθ ω, Xr ω)) P := hXsm.prodMk (hXθm.prodMk hXrm)
    rw [← lintegral_map' hG_meas.aemeasurable hX_meas, hprod_joint,
      lintegral_prod _ hG_meas.aemeasurable]
    refine lintegral_congr fun u => ?_
    exact lintegral_prod _ (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hlhs_eq, hrhs_eq]
  exact lintegral_starGaugeFiber_product_le m f hF hshiftRM_mp hGoodR_ae

end StarGaugeFiber

/-! ## 5. End-to-end star-only asymmetry lower bound in `StreamingWorld` -/

section StarAsymmetryLower

variable [Fintype H] [DecidableEq H]

theorem abs_starBayesShift_le_maxHostRtt {m : Told H R} {f : Member m} {s : NonSender m → ℝ}
    (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) (h : H) :
    |starBayesShift m f s h| ≤ maxHostRtt m f := by
  have hint := integrable_extendDelta_starFiber (f := f) hs h
  have hae : ∀ᵐ δ ∂(starFiberMeasure m f s), |extendDelta m δ h| ≤ maxHostRtt m f := by
    have hbox : ∀ᵐ δ ∂(starFiberMeasure m f s), δ ∈ starShiftBox m f := by
      rw [ae_iff]; exact starFiberMeasure_compl_starShiftBox hs
    filter_upwards [hbox] with δ hδ using abs_extendDelta_le_maxHostRtt hδ h
  calc |starBayesShift m f s h|
      = |∫ δ, extendDelta m δ h ∂(starFiberMeasure m f s)| := rfl
    _ ≤ ∫ δ, |extendDelta m δ h| ∂(starFiberMeasure m f s) := abs_integral_le_integral_abs
    _ ≤ ∫ _, maxHostRtt m f ∂(starFiberMeasure m f s) :=
        integral_mono_ae hint.abs (integrable_const _) hae
    _ = maxHostRtt m f := by rw [integral_const, probReal_univ, one_smul]

theorem shiftCost_le_maxAsymFrameCost_star {m : Told H R} {f : Member m} {s : NonSender m → ℝ}
    (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) (c : Weights) (hR : 0 < R)
    {δ : NonSender m → ℝ} (hδ : δ ∈ starShiftBox m f) :
    shiftCost c (fun r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r))
      ≤ maxAsymFrameCost m f c := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  let η : Fin R → ℝ := fun r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r)
  have hη : ∀ r, |η r| ≤ 2 * maxHostRtt m f := fun r => by
    have h1 := abs_extendDelta_le_maxHostRtt hδ (m.host r)
    have h2 := abs_starBayesShift_le_maxHostRtt (f := f) hs (m.host r)
    calc |η r| ≤ |extendDelta m δ (m.host r)| + |starBayesShift m f s (m.host r)| := abs_sub _ _
      _ ≤ maxHostRtt m f + maxHostRtt m f := add_le_add h1 h2
      _ = 2 * maxHostRtt m f := by ring
  have hsq : ∀ r, η r ^ 2 ≤ 4 * (maxHostRtt m f) ^ 2 := fun r => by
    have h1 := hη r
    have h2 : |η r| ^ 2 ≤ (2 * maxHostRtt m f) ^ 2 := by
      nlinarith [abs_nonneg (η r), (maxHostRtt_pos m f).le]
    rw [sq_abs] at h2
    linarith
  have hmsq : (∑ r : Fin R, η r ^ 2) / (R : ℝ) ≤ 4 * (maxHostRtt m f) ^ 2 := by
    rw [div_le_iff₀ hRpos]
    calc ∑ r : Fin R, η r ^ 2
        ≤ ∑ _ : Fin R, 4 * (maxHostRtt m f) ^ 2 := Finset.sum_le_sum fun r _ => hsq r
      _ = (R : ℝ) * (4 * (maxHostRtt m f) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * (maxHostRtt m f) ^ 2 * (R : ℝ) := mul_comm _ _
  have hvar : varFin η ≤ 4 * (maxHostRtt m f) ^ 2 := by
    have hsp := modal_sq_split hR η
    nlinarith [sq_nonneg (meanFin η)]
  unfold shiftCost maxAsymFrameCost
  have hcs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have hct : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  nlinarith

omit [Fintype H] in
private theorem measurable_shiftCost_star (m : Told H R) (c : Weights) (b : Fin R → ℝ) :
    Measurable fun δ : NonSender m → ℝ =>
      shiftCost c fun r => extendDelta m δ (m.host r) - b r := by
  unfold shiftCost varFin meanFin
  refine (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
    ((((measurable_extendDelta m _).sub measurable_const).sub
      ((Finset.measurable_sum _ fun r' _ =>
        (measurable_extendDelta m _).sub measurable_const).div_const _)).pow_const 2))
      |>.div_const _)).add
    (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
      ((measurable_extendDelta m _).sub measurable_const).pow_const 2).div_const _))

omit [Fintype H] in
private theorem measurable_frameCost_star (m : Told H R) (c : Weights) (ℓ : Fin R → ℝ) (t : ℝ) :
    Measurable fun δ : NonSender m → ℝ =>
      frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t := by
  unfold frameCost varFin meanFin
  refine (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
    (((measurable_const.add (measurable_extendDelta m _)).sub
      ((Finset.measurable_sum _ fun r' _ =>
        measurable_const.add (measurable_extendDelta m _)).div_const _)).pow_const 2))
      |>.div_const _)).add
    (measurable_const.mul ((((Finset.measurable_sum _ fun r _ =>
      measurable_const.add (measurable_extendDelta m _)).div_const _).sub
        measurable_const).pow_const 2))

theorem starAsymRiskAt_le_maxAsymFrameCost {m : Told H R} {f : Member m} {s : NonSender m → ℝ}
    (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1) (c : Weights) (hR : 0 < R) :
    starAsymRiskAt m f c s ≤ maxAsymFrameCost m f c := by
  have hae : ∀ᵐ δ ∂(starFiberMeasure m f s),
      shiftCost c (fun r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r))
        ≤ maxAsymFrameCost m f c := by
    have hbox : ∀ᵐ δ ∂(starFiberMeasure m f s), δ ∈ starShiftBox m f := by
      rw [ae_iff]; exact starFiberMeasure_compl_starShiftBox hs
    filter_upwards [hbox] with δ hδ using shiftCost_le_maxAsymFrameCost_star hs c hR hδ
  have hint : Integrable (fun δ =>
      shiftCost c (fun r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r)))
      (starFiberMeasure m f s) := by
    refine Integrable.of_bound
      (measurable_shiftCost_star m c
        (fun r => starBayesShift m f s (m.host r))).aestronglyMeasurable
      (maxAsymFrameCost m f c) ?_
    filter_upwards [hae] with δ hδ
    rw [Real.norm_of_nonneg (shiftCost_nonneg c _)]
    exact hδ
  calc starAsymRiskAt m f c s
      ≤ ∫ _, maxAsymFrameCost m f c ∂(starFiberMeasure m f s) :=
        integral_mono_ae hint (integrable_const _) hae
    _ = maxAsymFrameCost m f c := by rw [integral_const, probReal_univ, one_smul]

/-- Capped per-frame star-fiber integral lower bound on a large measurable
subset `Q ⊆ starShiftBox m f`. -/
private theorem starFiber_frame_capped_integral_ge {m : Told H R} {f : Member m}
    {s : NonSender m → ℝ} (hs : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1)
    (c : Weights) (hR : 0 < R) {Q : Set (NonSender m → ℝ)} (hQm : MeasurableSet Q)
    (hQsub : Q ⊆ starShiftBox m f)
    (hα_lt : (starFiberMeasure m f s (starShiftBox m f \ Q)).toReal < 1 / 2)
    (ℓ : Fin R → ℝ) (t : ℝ) :
    ENNReal.ofReal (starAsymRiskAt m f c s
        - 2 * (starFiberMeasure m f s (starShiftBox m f \ Q)).toReal * maxAsymFrameCost m f c)
      ≤ ∫⁻ δ in Q, min (ENNReal.ofReal (10 * maxAsymFrameCost m f c))
          (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t))
          ∂(starFiberMeasure m f s) := by
  let μ := starFiberMeasure m f s
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  let H_hi : Set (NonSender m → ℝ) := starShiftBox m f \ Q
  have hHm : MeasurableSet H_hi := (measurableSet_starShiftBox m f).diff hQm
  set α := (μ H_hi).toReal
  have hbox_meas : μ (starShiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_starShiftBox m f)
    rw [starFiberMeasure_compl_starShiftBox hs, add_zero, measure_univ] at h1
    exact h1
  have hQH_union : Q ∪ H_hi = starShiftBox m f := Set.union_sdiff_cancel hQsub
  have hQH_disj : Disjoint Q H_hi := disjoint_sdiff_self_right
  have hμQ_add : μ Q + μ H_hi = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_hi), ENNReal.toReal_one] at h1
    linarith
  let a : Fin R → ℝ := fun r => ℓ r + starBayesShift m f s (m.host r)
  let η : (NonSender m → ℝ) → Fin R → ℝ :=
    fun δ r => extendDelta m δ (m.host r) - starBayesShift m f s (m.host r)
  have hsplit_a : ∀ δ, (fun r => ℓ r + extendDelta m δ (m.host r)) = fun r => a r + η δ r :=
    fun δ => funext fun r => by simp only [a, η]; ring
  by_cases hbig : frameCost c a t ≤ 4 * C_max
  · have hfc_le : ∀ δ ∈ starShiftBox m f,
        frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t
          ≤ 2 * frameCost c a t + 2 * C_max := fun δ hδ => by
      rw [hsplit_a δ]
      exact (frameCost_add_le c hR a (η δ) t).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (shiftCost_le_maxAsymFrameCost_star hs c hR hδ) zero_le_two))
    have hfc_cap : ∀ δ ∈ Q,
        min (ENNReal.ofReal (10 * C_max))
            (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t))
          = ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t) := by
      intro δ hδ
      refine min_eq_right (ENNReal.ofReal_le_ofReal ?_)
      have h1 := hfc_le δ (hQsub hδ)
      linarith
    have hfc_int : Integrable
        (fun δ => frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t) μ := by
      refine Integrable.of_bound
        (measurable_frameCost_star m c ℓ t).aestronglyMeasurable
        (2 * frameCost c a t + 2 * C_max) ?_
      have hbox : ∀ᵐ δ ∂μ, δ ∈ starShiftBox m f := by
        rw [ae_iff]; exact starFiberMeasure_compl_starShiftBox hs
      filter_upwards [hbox] with δ hδ
      rw [Real.norm_of_nonneg (frameCost_nonneg c _ t)]
      exact hfc_le δ hδ
    have hfull := integral_frameCost_starGaugeShift (f := f) hs c hR ℓ t
    have hpart : ∫ δ in Q, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
        + ∫ δ in H_hi, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
        = ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ := by
      rw [← setIntegral_union hQH_disj hHm hfc_int.integrableOn hfc_int.integrableOn, hQH_union]
      exact (setIntegral_congr_set (ae_eq_univ.mpr (starFiberMeasure_compl_starShiftBox hs))).trans
        setIntegral_univ
    have hH_ub : ∫ δ in H_hi, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
        ≤ α * (2 * frameCost c a t + 2 * C_max) := by
      have h1 : ∫ δ in H_hi, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
          ≤ ∫ _ in H_hi, (2 * frameCost c a t + 2 * C_max) ∂μ :=
        setIntegral_mono_on hfc_int.integrableOn (integrable_const _).integrableOn hHm
          fun δ hδ => hfc_le δ hδ.1
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      exact h1
    have hQ_ge : starAsymRiskAt m f c s - 2 * α * C_max
        ≤ ∫ δ in Q, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ := by
      have hfc_nn : 0 ≤ frameCost c a t := frameCost_nonneg c a t
      have h12 : 0 ≤ (1 - 2 * α) * frameCost c a t := mul_nonneg (by linarith) hfc_nn
      have : ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
          = starAsymRiskAt m f c s + frameCost c a t := hfull
      linarith
    rw [setLIntegral_congr_fun hQm hfc_cap]
    rw [← ofReal_integral_eq_lintegral_ofReal hfc_int.integrableOn
      (Eventually.of_forall fun _ => frameCost_nonneg c _ t)]
    exact ENNReal.ofReal_le_ofReal hQ_ge
  · have hgt : 4 * C_max < frameCost c a t := not_le.mp hbig
    have hpt : ∀ δ ∈ Q, ENNReal.ofReal C_max
        ≤ min (ENNReal.ofReal (10 * C_max))
            (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t)) := by
      intro δ hδ
      refine le_min (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
      have hrev : a = fun r => (a r + η δ r) + (-η δ r) := funext fun r => by ring
      have htri : frameCost c a t
          ≤ 2 * frameCost c (fun r => a r + η δ r) t + 2 * shiftCost c (fun r => -η δ r) := by
        conv_lhs => rw [hrev]
        exact frameCost_add_le c hR (fun r => a r + η δ r) (fun r => -η δ r) t
      rw [shiftCost_neg, ← hsplit_a δ] at htri
      have hsc := shiftCost_le_maxAsymFrameCost_star hs c hR (hQsub hδ)
      linarith
    have hle_Q : ENNReal.ofReal C_max * μ Q
        ≤ ∫⁻ δ in Q, min (ENNReal.ofReal (10 * C_max))
            (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t)) ∂μ := by
      calc ENNReal.ofReal C_max * μ Q
          = ∫⁻ _ in Q, ENNReal.ofReal C_max ∂μ := by rw [setLIntegral_const]
        _ ≤ _ := setLIntegral_mono_ae' hQm (Eventually.of_forall hpt)
    have hbar : starAsymRiskAt m f c s ≤ C_max :=
      starAsymRiskAt_le_maxAsymFrameCost (f := f) hs c hR
    have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
    have hmul_eq : ENNReal.ofReal C_max * μ Q = ENNReal.ofReal ((1 - α) * C_max) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real,
        ← ENNReal.ofReal_mul hC0, mul_comm]
    rw [hmul_eq] at hle_Q
    refine (ENNReal.ofReal_le_ofReal ?_).trans hle_Q
    nlinarith

private def starFrameCapDef (m : Told H R) (f : Member m) (c : Weights)
    (w : World H R) (d : Draw H R) (p : Fin R → ℕ → Option ℝ)
    (δ : NonSender m → ℝ) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact if ∀ r, PlaysFrame (p r) n then
    min (ENNReal.ofReal (10 * maxAsymFrameCost m f c))
      (ENNReal.ofReal (frameCost c
        (fun r => ((w.playTime p r n).getD 0 - d.captureAt f n) + extendDelta m δ (m.host r))
        m.targetLatency))
  else 0

private theorem measurable_starFrameCapDef (m : Told H R) (f : Member m) (c : Weights)
    (w : World H R) (d : Draw H R) (p : Fin R → ℕ → Option ℝ) (n : ℕ) :
    Measurable fun δ : NonSender m → ℝ => starFrameCapDef m f c w d p δ n := by
  classical
  unfold starFrameCapDef
  by_cases hall : ∀ r, PlaysFrame (p r) n
  · simp only [ite_eq_left hall]
    exact measurable_const.min
      ((measurable_frameCost_star m c
        (fun r => (w.playTime p r n).getD 0 - d.captureAt f n) m.targetLatency).ennreal_ofReal)
  · simp only [ite_eq_right hall]
    exact measurable_const

private theorem star_fiber_asym_case2b {m : Told H R} {f : Member m}
    {c : Weights} {d : Draw H R} (hr : d.Regular f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {Q : Set (NonSender m → ℝ)} (hQm : MeasurableSet Q) (hQsub : Q ⊆ starShiftBox m f)
    {p : Fin R → ℕ → Option ℝ}
    {F_cost : (NonSender m → ℝ) → ℝ≥0∞}
    (hα_lt : (starFiberMeasure m f (Draw.starSplits m d) (starShiftBox m f \ Q)).toReal < 1 / 2)
    (hbar_gt : 2 * (starFiberMeasure m f (Draw.starSplits m d) (starShiftBox m f \ Q)).toReal
          * maxAsymFrameCost m f c
        < starAsymRiskAt m f c (Draw.starSplits m d))
    {T : ℕ → ℝ} (hT_pos : ∀ k, 0 < T k) (hT_tendsto : Tendsto T atTop atTop)
    (hT_cap : ∀ k, 2 * |d.captureAt f 0| + 2 / (m.rate * Real.exp (-m.clockTolerance)) ≤ T k)
    (hT_paid : ∀ k,
      (maxAsymFrameCost m f c / (m.rate * Real.exp (-m.clockTolerance)))
          * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ)
        - ((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
          * ∑ r : Fin R,
              (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ)
        ≤ (1 / ((k : ℝ) + 1)) * T k)
    {k₀ : ℕ}
    (hM_ev : ∀ k, k₀ ≤ k →
      ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
        / ENNReal.ofReal (T k) ≤ ENNReal.ofReal (2 * maxAsymFrameCost m f c))
    (hcost_ae : ∀ᵐ δ ∂((starFiberMeasure m f (Draw.starSplits m d)).restrict Q),
      limsup (fun j : ℕ =>
        let k := j + k₀
        ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            starFrameCapDef m f c (drawWorld m f hex d hr) d p δ n
              * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          / ENNReal.ofReal (T k))
        + ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
          / ENNReal.ofReal (T k)) atTop
        ≤ F_cost δ) :
    ENNReal.ofReal (starAsymRiskAt m f c (Draw.starSplits m d)
        - 2 * (starFiberMeasure m f (Draw.starSplits m d) (starShiftBox m f \ Q)).toReal
            * maxAsymFrameCost m f c)
      ≤ ∫⁻ δ in Q, F_cost δ ∂(starFiberMeasure m f (Draw.starSplits m d)) := by
  classical
  let s := Draw.starSplits m d
  let μ := starFiberMeasure m f s
  have hs_ioo : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1 := fun h => hr.split_mem m.sender h.1
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set α := (μ (starShiftBox m f \ Q)).toReal
  set w := drawWorld m f hex d hr
  have hbox_meas : μ (starShiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_starShiftBox m f)
    rw [starFiberMeasure_compl_starShiftBox hs_ioo, add_zero, measure_univ] at h1
    exact h1
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have hQH : μ Q + μ (starShiftBox m f \ Q) = 1 := by
      rw [← measure_union disjoint_sdiff_self_right ((measurableSet_starShiftBox m f).diff hQm),
        Set.union_sdiff_cancel hQsub, hbox_meas]
    have h1 := congrArg ENNReal.toReal hQH
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ _), ENNReal.toReal_one] at h1
    linarith
  let M_seq (k : ℕ) : ℝ≥0∞ :=
    ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
      / ENNReal.ofReal (T k)
  let h_fun (j : ℕ) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
    let k := j + k₀
    ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
        starFrameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
      / ENNReal.ofReal (T k)) + M_seq k
  have hΔt_nn : ∀ n, 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := fun n =>
    le_trans (div_nonneg (Real.exp_pos _).le m.rate_pos.le) (hr.captureAt_succ_sub_bounds n).1
  have hΔt_ub : ∀ n, d.captureAt f (n + 1) - d.captureAt f n ≤ 1 / ρ_lo := fun n => by
    have h1 := (hr.captureAt_succ_sub_bounds n).2
    have h2 : Real.exp m.clockTolerance / m.rate = 1 / ρ_lo := by
      simp only [ρ_lo]; rw [Real.exp_neg]; field_simp
    linarith
  have hh_bound : ∀ j δ, h_fun j δ ≤ ENNReal.ofReal (22 * C_max) := by
    intro j δ
    set k := j + k₀
    have hMle : M_seq k ≤ ENNReal.ofReal (2 * C_max) := hM_ev k (Nat.le_add_left k₀ j)
    have hsum_dt : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          (d.captureAt f (n + 1) - d.captureAt f n)
        = d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 :=
      Finset.sum_range_sub (d.captureAt f) _
    have hcap_ub :
        d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 ≤ 2 * T k := by
      have hTcap : 2 * |d.captureAt f 0| + 2 / ρ_lo ≤ T k := hT_cap k
      by_cases hF0 : Nat.find (hr.capture_unbounded (T k)) = 0
      · rw [hF0, sub_self]; linarith [hT_pos k]
      · have hprev : d.captureAt f (Nat.find (hr.capture_unbounded (T k)) - 1) < T k :=
          not_le.mp (Nat.find_min (hr.capture_unbounded (T k)) (by omega))
        have hstep := hΔt_ub (Nat.find (hr.capture_unbounded (T k)) - 1)
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hF0)] at hstep
        have habs : -d.captureAt f 0 ≤ |d.captureAt f 0| := neg_le_abs _
        have h2div : 2 / ρ_lo = 2 * (1 / ρ_lo) := by ring
        linarith [abs_nonneg (d.captureAt f 0), div_pos zero_lt_one hρlo]
    have hfc_le10 : ∀ n, starFrameCapDef m f c w d p δ n ≤ ENNReal.ofReal (10 * C_max) := by
      intro n
      unfold starFrameCapDef
      split_ifs
      · exact min_le_left _ _
      · exact zero_le
    have hframe_ub : (∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          starFrameCapDef m f c w d p δ n
            * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          / ENNReal.ofReal (T k)
        ≤ ENNReal.ofReal (20 * C_max) := by
      have h1 : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            starFrameCapDef m f c w d p δ n
              * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ ENNReal.ofReal (10 * C_max) * ENNReal.ofReal (2 * T k) := by
        calc _ ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                ENNReal.ofReal (10 * C_max)
                  * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) :=
              Finset.sum_le_sum fun n _ => mul_le_mul_left (hfc_le10 n) _
          _ = ENNReal.ofReal (10 * C_max)
                * ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                    ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := by
              rw [Finset.mul_sum]
          _ = ENNReal.ofReal (10 * C_max)
                * ENNReal.ofReal (d.captureAt f (Nat.find (hr.capture_unbounded (T k)))
                    - d.captureAt f 0) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hΔt_nn n), hsum_dt]
          _ ≤ ENNReal.ofReal (10 * C_max) * ENNReal.ofReal (2 * T k) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap_ub) _
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hT_pos k)).ne' ENNReal.ofReal_ne_top]
      refine h1.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have h22 : ENNReal.ofReal (20 * C_max) + ENNReal.ofReal (2 * C_max)
        = ENNReal.ofReal (22 * C_max) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact (add_le_add hframe_ub hMle).trans_eq h22
  have hh_mean : ∀ j : ℕ,
      ENNReal.ofReal ((starAsymRiskAt m f c s - 2 * α * C_max)
          * (1 - d.captureAt f 0 / T (j + k₀)) - 1 / (((j + k₀ : ℕ) : ℝ) + 1))
        ≤ ∫⁻ δ in Q, h_fun j δ ∂μ := by
    intro j
    set k := j + k₀
    have hTk : 0 < T k := hT_pos k
    have hframe_n : ∀ n : ℕ,
        ENNReal.ofReal (((starAsymRiskAt m f c s - 2 * α * C_max)
            - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
            * (d.captureAt f (n + 1) - d.captureAt f n))
          ≤ ∫⁻ δ in Q, starFrameCapDef m f c w d p δ n
              * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) ∂μ := by
      intro n
      rw [ENNReal.ofReal_mul' (hΔt_nn n), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_left ?_ _
      by_cases hall : ∀ r, PlaysFrame (p r) n
      · have hu0 : ∑ r : Fin R, (unplayedAt (p r) n : ℝ) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [unplayedAt_of (hall r), Nat.cast_zero]
        rw [hu0, mul_zero, sub_zero]
        have hcap_eq : ∀ δ, starFrameCapDef m f c w d p δ n
            = min (ENNReal.ofReal (10 * C_max))
                (ENNReal.ofReal (frameCost c
                  (fun r => ((w.playTime p r n).getD 0 - d.captureAt f n)
                    + extendDelta m δ (m.host r))
                  m.targetLatency)) := fun δ => by
          unfold starFrameCapDef; exact ite_eq_left hall
        simp_rw [hcap_eq]
        exact starFiber_frame_capped_integral_ge hs_ioo c hR hQm hQsub hα_lt
          (fun r => (w.playTime p r n).getD 0 - d.captureAt f n) m.targetLatency
      · push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        have hge1 : (1 : ℝ) ≤ ∑ r : Fin R, (unplayedAt (p r) n : ℝ) := by
          have h1 : (1 : ℝ) = (unplayedAt (p r₀) n : ℝ) := by
            rw [unplayedAt_of_not hr₀, Nat.cast_one]
          rw [h1]
          exact Finset.single_le_sum (f := fun r => (unplayedAt (p r) n : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r₀)
        have hbar_le := starAsymRiskAt_le_maxAsymFrameCost (f := f) hs_ioo c hR
        have hle0 : starAsymRiskAt m f c s - 2 * α * C_max
            - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ) ≤ 0 := by
          nlinarith [ENNReal.toReal_nonneg (a := μ (starShiftBox m f \ Q))]
        rw [ENNReal.ofReal_of_nonpos hle0]
        exact zero_le
    have hsum_meas : ∀ n : ℕ, Measurable fun δ : NonSender m → ℝ =>
        starFrameCapDef m f c w d p δ n
          * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) :=
      fun n => (measurable_starFrameCapDef m f c w d p n).mul measurable_const
    have hsum_frames :
        ENNReal.ofReal ((starAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
            - (C_max / ρ_lo) * ∑ r : Fin R,
                (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ))
          ≤ ∫⁻ δ in Q, ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
              starFrameCapDef m f c w d p δ n
                * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) ∂μ := by
      rw [lintegral_finsetSum _ fun n _ => hsum_meas n]
      have htele : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            (d.captureAt f (n + 1) - d.captureAt f n)
          = d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 :=
        Finset.sum_range_sub (d.captureAt f) _
      have hcap_ge : T k - d.captureAt f 0
          ≤ d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 := by
        linarith [Nat.find_spec (hr.capture_unbounded (T k))]
      have hpen_le : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            (C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
              * (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ (C_max / ρ_lo) * ∑ r : Fin R,
              (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                (C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ)) * (1 / ρ_lo) :=
              Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hΔt_ub n)
                (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
          _ = (C_max / ρ_lo) * ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                ∑ r : Fin R, (unplayedAt (p r) n : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = (C_max / ρ_lo) * ∑ r : Fin R,
                (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ => by rw [neverPlayed_eq_sum, Nat.cast_sum]
      have hreal_le : (starAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
            - (C_max / ρ_lo) * ∑ r : Fin R,
                (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ)
          ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
              ((starAsymRiskAt m f c s - 2 * α * C_max)
                - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
                * (d.captureAt f (n + 1) - d.captureAt f n) := by
        have h1 : ∀ n, ((starAsymRiskAt m f c s - 2 * α * C_max)
              - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
              * (d.captureAt f (n + 1) - d.captureAt f n)
            = (starAsymRiskAt m f c s - 2 * α * C_max) * (d.captureAt f (n + 1) - d.captureAt f n)
              - (C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
                  * (d.captureAt f (n + 1) - d.captureAt f n) := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, htele]
        have := mul_le_mul_of_nonneg_left hcap_ge (sub_nonneg.mpr hbar_gt.le)
        linarith
      exact (ENNReal.ofReal_le_ofReal hreal_le).trans
        ((ofReal_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hframe_n n))
    have hM_int : ENNReal.ofReal (((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
          * ∑ r : Fin R,
              (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ))
        ≤ (∫⁻ _ in Q, M_seq k ∂μ) * ENNReal.ofReal (T k) := by
      rw [setLIntegral_const]
      have hM_mul : M_seq k * μ Q * ENNReal.ofReal (T k)
          = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (missedBefore (p r)
                (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)) * μ Q := by
        simp only [M_seq]
        rw [mul_right_comm,
          ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hTk).ne' ENNReal.ofReal_ne_top]
      rw [hM_mul]
      have hμQ_ge : ENNReal.ofReal (1 / 2) ≤ μ Q := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hcm_eq : (c.missed : ℝ≥0∞) = ENNReal.ofReal (c.missed : ℝ) :=
        ENNReal.ofReal_coe_nnreal.symm
      have hR_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
      have hsum_eq : ∑ r : Fin R,
            (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)
          = ENNReal.ofReal (∑ r : Fin R,
              (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
        exact Finset.sum_congr rfl fun r _ => (ENNReal.ofReal_natCast _).symm
      rw [hcm_eq, hR_eq, hsum_eq]
      refine le_trans ?_ (mul_le_mul_right hμQ_ge _)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le), ← ENNReal.ofReal_mul c.missed.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv]
      exact le_of_eq (by ring)
    have htot_sum :
        ENNReal.ofReal ((starAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
          - (1 / ((k : ℝ) + 1)) * T k)
        ≤ (∫⁻ δ in Q, h_fun j δ ∂μ) * ENNReal.ofReal (T k) := by
      have hpaid := hT_paid k
      have hadd_real : (starAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
            - (1 / ((k : ℝ) + 1)) * T k
          ≤ ((starAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
              - (C_max / ρ_lo) * ∑ r : Fin R,
                  (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ))
            + ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * ∑ r : Fin R,
                (missedBefore (p r)
                  (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ) := by
        linarith
      have hmeas_sum : Measurable fun δ : NonSender m → ℝ =>
          (∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            starFrameCapDef m f c w d p δ n
              * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          / ENNReal.ofReal (T k) :=
        (Finset.measurable_sum _ fun n _ => hsum_meas n).div_const _
      have hsum_div : (∫⁻ δ in Q, h_fun j δ ∂μ) * ENNReal.ofReal (T k)
          = (∫⁻ δ in Q, ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                starFrameCapDef m f c w d p δ n
                  * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) ∂μ)
            + (∫⁻ _ in Q, M_seq k ∂μ) * ENNReal.ofReal (T k) := by
        change (∫⁻ δ in Q,
            ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                starFrameCapDef m f c w d p δ n
                  * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
              / ENNReal.ofReal (T k) + M_seq k) ∂μ) * ENNReal.ofReal (T k) = _
        rw [lintegral_add_left hmeas_sum, add_mul]
        congr 1
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ (Finset.measurable_sum _ fun n _ => hsum_meas n),
          mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hTk).ne' ENNReal.ofReal_ne_top,
          mul_one]
      rw [hsum_div]
      exact (ENNReal.ofReal_le_ofReal hadd_real).trans
        (ENNReal.ofReal_add_le.trans (add_le_add hsum_frames hM_int))
    rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTk).ne' ENNReal.ofReal_ne_top] at htot_sum
    refine le_trans ?_ htot_sum
    rw [← ENNReal.ofReal_div_of_pos hTk]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : ((starAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
          - 1 / ((k : ℝ) + 1) * T k) / T k
        = (starAsymRiskAt m f c s - 2 * α * C_max) * (1 - d.captureAt f 0 / T k)
          - 1 / ((k : ℝ) + 1) := by field_simp [hTk.ne']
    exact hEq.ge
  have hQ_lim : Tendsto (fun j : ℕ =>
        ENNReal.ofReal ((starAsymRiskAt m f c s - 2 * α * C_max)
          * (1 - d.captureAt f 0 / T (j + k₀)) - 1 / (((j + k₀ : ℕ) : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal (starAsymRiskAt m f c s - 2 * α * C_max))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun j : ℕ => d.captureAt f 0 / T (j + k₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hT_tendsto.comp (tendsto_add_atTop_nat k₀))
    have h2 : Tendsto (fun j : ℕ => 1 / (((j + k₀ : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k₀)).atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun j : ℕ =>
          (starAsymRiskAt m f c s - 2 * α * C_max) * (1 - d.captureAt f 0 / T (j + k₀))
            - 1 / (((j + k₀ : ℕ) : ℝ) + 1))
        atTop (𝓝 ((starAsymRiskAt m f c s - 2 * α * C_max) * (1 - 0) - 0)) :=
      ((tendsto_const_nhds (x := starAsymRiskAt m f c s - 2 * α * C_max)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)).sub h2
    simpa only [sub_zero, mul_one] using h3
  have hfatou := limsup_lintegral_le_of_bounded (μ := μ.restrict Q)
    (M := ENNReal.ofReal (22 * C_max)) ENNReal.ofReal_ne_top hh_bound hcost_ae
  refine le_trans ?_ hfatou
  rw [← hQ_lim.limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall hh_mean)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
    (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)

private theorem star_fiber_pointwise_cost_le {m : Told H R} {f : Member m} {c : Weights}
    {d : Draw H R} (hr : d.Regular f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {p : Fin R → ℕ → Option ℝ} {δ : NonSender m → ℝ}
    {wδ : World H R}
    (hsrc_eq : wδ.source = (drawWorld m f hex d hr).source)
    (htgt_eq : wδ.target = (drawWorld m f hex d hr).target)
    (hpt_shift : ∀ r n, wδ.playTime p r n
      = ((drawWorld m f hex d hr).playTime p r n).map (· + extendDelta m δ (m.host r)))
    {T : ℕ → ℝ} (hT_tendsto : Tendsto T atTop atTop) {k₀ : ℕ}
    {M_seq : ℕ → ℝ≥0∞}
    (hM_le : ∀ k, M_seq k ≤ ((c.missed : ℝ≥0∞)
      * wδ.accruedOutputs (fun r i => (missedAt (p r) i : ℝ≥0∞)) (T k)) / ENNReal.ofReal (T k)) :
    limsup (fun j : ℕ =>
      let k := j + k₀
      ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          starFrameCapDef m f c (drawWorld m f hex d hr) d p δ n
            * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
        / ENNReal.ofReal (T k)) + M_seq k) atTop
      ≤ wδ.cost p c := by
  set w := drawWorld m f hex d hr
  have hcap_eq : wδ.source.capture = d.captureAt f := by rw [hsrc_eq]; rfl
  have htgt_n : ∀ n, wδ.target n = m.targetLatency := fun n => by rw [htgt_eq]; rfl
  have hpt_j : ∀ j,
      ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T (j + k₀)))),
          starFrameCapDef m f c w d p δ n
            * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
        / ENNReal.ofReal (T (j + k₀))) + M_seq (j + k₀)
      ≤ ((c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) (T (j + k₀))
          + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) (T (j + k₀))
          + (c.missed : ℝ≥0∞)
              * wδ.accruedOutputs (fun r i => (missedAt (p r) i : ℝ≥0∞)) (T (j + k₀)))
          / ENNReal.ofReal (T (j + k₀)) := by
    intro j
    set k := j + k₀
    have hframe_le : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          starFrameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) (T k)
          + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) (T k) := by
      rw [wδ.accruedFrames_weighted]
      unfold World.accruedFrames
      rw [hcap_eq]
      calc _ ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
              if d.captureAt f n < T k then
                ((c.sync : ℝ≥0∞) * wδ.syncCost p n + (c.tracking : ℝ≥0∞) * wδ.trackingCost p n)
                  * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
              else 0 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hlt : d.captureAt f n < T k :=
              not_le.mp (Nat.find_min (hr.capture_unbounded (T k)) (Finset.mem_range.mp hn))
            rw [ite_eq_left hlt]
            refine mul_le_mul_left ?_ _
            unfold starFrameCapDef
            split_ifs with hall
            · refine (min_le_right _ _).trans ?_
              have hTδ : ∀ r, wδ.playTime p r n
                  = some ((w.playTime p r n).getD 0 + extendDelta m δ (m.host r)) := by
                intro r
                have his : (w.playTime p r n).isSome :=
                  (playTime_isSome_iff (w.speaker r).out (p r) n).mpr (hall r)
                obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
                rw [hpt_shift r n, ht₀]; rfl
              rw [wδ.weighted_frame_modal_split p c hR n hTδ, hcap_eq, htgt_n n]
              have hfun : (fun r => (w.playTime p r n).getD 0
                    + extendDelta m δ (m.host r) - d.captureAt f n)
                  = fun r => ((w.playTime p r n).getD 0 - d.captureAt f n)
                    + extendDelta m δ (m.host r) :=
                funext fun r => by ring
              rw [hfun]; rfl
            · exact zero_le
        _ ≤ _ := sum_le_tsum (Finset.range (Nat.find (hr.capture_unbounded (T k))))
    rw [ENNReal.add_div]
    exact add_le_add (ENNReal.div_le_div_right hframe_le _) (hM_le k)
  refine (Filter.limsup_le_limsup (Eventually.of_forall hpt_j)).trans ?_
  have hTshift : Tendsto (fun j => T (j + k₀)) atTop atTop :=
    hT_tendsto.comp (tendsto_add_atTop_nat k₀)
  refine (limsup_le_longRun (fun t =>
    (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
      + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t
      + (c.missed : ℝ≥0∞) * wδ.accruedOutputs (fun r i => (missedAt (p r) i : ℝ≥0∞)) t)
    hTshift).trans ?_
  unfold World.cost longRun
  refine Filter.limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
    (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
  have h1 : (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
      + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t
      ≤ (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
        + (c.latency : ℝ≥0∞) * wδ.accruedFrames (wδ.latencyCost p) t
        + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t
        + (c.roughness : ℝ≥0∞) * wδ.accruedOutputs (wδ.roughnessCost p) t := by
    calc _ ≤ (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
            + (c.latency : ℝ≥0∞) * wδ.accruedFrames (wδ.latencyCost p) t
            + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t := by
          rw [add_right_comm]; exact le_self_add
      _ ≤ _ := le_self_add
  exact (add_le_add h1 le_rfl).trans le_self_add

omit [DecidableEq H] in
private theorem exists_star_fiber_time_seq {m : Told H R} {f : Member m} {c : Weights}
    {u : ℝ} {d : Draw H R} (hr : d.Regular f)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    {p : Fin R → ℕ → Option ℝ}
    (hp_nn : ∀ r k x, p r k = some x → 0 ≤ x)
    (hp_step : ∀ r k x y, p r k = some x → p r (k + 1) = some y →
      x < y → y < x + 2 → 1 - u ≤ y - x) :
    ∃ T : ℕ → ℝ,
      (∀ k, 0 < T k) ∧
      Tendsto T atTop atTop ∧
      (∀ k, 2 * |d.captureAt f 0| + 2 / (m.rate * Real.exp (-m.clockTolerance)) ≤ T k) ∧
      (∀ k,
        (maxAsymFrameCost m f c / (m.rate * Real.exp (-m.clockTolerance)))
            * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ)
          - ((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
            * ∑ r : Fin R,
                (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ)
          ≤ (1 / ((k : ℝ) + 1)) * T k) := by
  classical
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  set ρ_hi : ℝ := m.rate * Real.exp m.clockTolerance
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hρhi : 0 < ρ_hi := mul_pos m.rate_pos (Real.exp_pos _)
  have hρle : ρ_lo ≤ ρ_hi :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])) m.rate_pos.le
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set τ_max := maxHostRtt m f
  have hτpos : 0 < τ_max := maxHostRtt_pos m f
  let F_cap : ℝ → ℕ := fun T => Nat.find (hr.capture_unbounded T)
  let K_out : Fin R → ℝ → ℕ := fun r T => Nat.find (hr.out_unbounded r (T - τ_max))
  let a_off : ℝ := ρ_hi * |d.captureAt f 0| + 1
    + Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
        (fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max))
  have ha0 : 0 ≤ a_off := by
    have h0 : 0 ≤ ρ_lo * (|d.outAt f ⟨0, hR⟩ 0| + τ_max) := by positivity
    have h1 := h0.trans (Finset.le_sup'
      (f := fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max)) (Finset.mem_univ ⟨0, hR⟩))
    positivity
  have hF_ub : ∀ T, 0 ≤ T → (F_cap T : ℝ) ≤ ρ_hi * T + a_off := by
    intro T _
    by_cases h0 : F_cap T = 0
    · rw [h0, Nat.cast_zero]; positivity
    · have hlt : d.captureAt f (F_cap T - 1) < T :=
        not_le.mp (Nat.find_min (hr.capture_unbounded T) (by change F_cap T - 1 < F_cap T; omega))
      have hlb := (hr.captureAt_bounds (F_cap T - 1)).1
      have h1 : ((F_cap T - 1 : ℕ) : ℝ) < ρ_hi * (T - d.captureAt f 0) := by
        have : ((F_cap T - 1 : ℕ) : ℝ) / ρ_hi < T - d.captureAt f 0 := by linarith
        rwa [div_lt_iff₀ hρhi, mul_comm] at this
      have hcast : ((F_cap T - 1 : ℕ) : ℝ) = (F_cap T : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
      have habs : -d.captureAt f 0 ≤ |d.captureAt f 0| := neg_le_abs _
      have hsup0 : 0 ≤ Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
          (fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max)) :=
        le_trans (by positivity) (Finset.le_sup'
          (f := fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max)) (Finset.mem_univ ⟨0, hR⟩))
      have hmul : ρ_hi * (-d.captureAt f 0) ≤ ρ_hi * |d.captureAt f 0| :=
        mul_le_mul_of_nonneg_left habs hρhi.le
      simp only [a_off]; linarith
  have hK_lb : ∀ r T, 0 ≤ T → ρ_lo * T - a_off ≤ (K_out r T : ℝ) := by
    intro r T _
    have hspec : T - τ_max ≤ d.outAt f r (K_out r T) :=
      Nat.find_spec (hr.out_unbounded r (T - τ_max))
    have hub := (hr.outAt_bounds r (K_out r T)).2
    have h1 : ρ_lo * (T - τ_max - d.outAt f r 0) ≤ (K_out r T : ℝ) := by
      have : T - τ_max - d.outAt f r 0 ≤ (K_out r T : ℝ) / ρ_lo := by linarith
      rwa [le_div_iff₀ hρlo, mul_comm] at this
    have habs : d.outAt f r 0 ≤ |d.outAt f r 0| := le_abs_self _
    have hsup : ρ_lo * (|d.outAt f r 0| + τ_max)
        ≤ Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
            (fun r' : Fin R => ρ_lo * (|d.outAt f r' 0| + τ_max)) :=
      Finset.le_sup' (f := fun r' : Fin R => ρ_lo * (|d.outAt f r' 0| + τ_max)) (Finset.mem_univ r)
    have hmul : ρ_lo * (d.outAt f r 0 + τ_max) ≤ ρ_lo * (|d.outAt f r 0| + τ_max) :=
      mul_le_mul_of_nonneg_left (by linarith) hρlo.le
    simp only [a_off]
    nlinarith [mul_nonneg hρhi.le (abs_nonneg (d.captureAt f 0))]
  have hbudget_paid : 6 * (C_max / ρ_lo) * ρ_hi
      ≤ ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * (1 - u) * ρ_lo := by
    have hexp3 : ρ_lo ^ 2 / ρ_hi = m.rate * Real.exp (-3 * m.clockTolerance) := by
      simp only [ρ_lo, ρ_hi]
      rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      have hsub : Real.exp (2 * -m.clockTolerance) / Real.exp m.clockTolerance
          = Real.exp (-3 * m.clockTolerance) := by
        rw [← Real.exp_sub]; congr 1; ring
      calc m.rate ^ 2 * Real.exp (2 * -m.clockTolerance) / (m.rate * Real.exp m.clockTolerance)
          = m.rate * (Real.exp (2 * -m.clockTolerance) / Real.exp m.clockTolerance) := by
            field_simp [m.rate_pos.ne', (Real.exp_pos _).ne']
        _ = m.rate * Real.exp (-3 * m.clockTolerance) := by rw [hsub]
    have hmissed' : 12 * (R : ℝ) * C_max ≤ (c.missed : ℝ) * (1 - u) * (ρ_lo ^ 2 / ρ_hi) := by
      rw [hexp3]; linarith [hmissed]
    have h1 : 12 * (R : ℝ) * C_max * ρ_hi ≤ (c.missed : ℝ) * (1 - u) * ρ_lo ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hmissed' hρhi.le
      have hsimp : (c.missed : ℝ) * (1 - u) * (ρ_lo ^ 2 / ρ_hi) * ρ_hi
          = (c.missed : ℝ) * (1 - u) * ρ_lo ^ 2 := by field_simp [hρhi.ne']
      linarith
    have h2 : 6 * (C_max / ρ_lo) * ρ_hi * (2 * (R : ℝ) * ρ_lo)
        = 12 * (R : ℝ) * C_max * ρ_hi := by field_simp [hρlo.ne']; ring
    have h3 : ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * (1 - u) * ρ_lo * (2 * (R : ℝ) * ρ_lo)
        = (c.missed : ℝ) * (1 - u) * ρ_lo ^ 2 := by field_simp [hRpos.ne']
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 2 * (R : ℝ) * ρ_lo)
  have hpay_all : ∀ r (K N : ℕ),
      (N : ℝ) ≤ (1 - u) * K - 3 * (missedBefore (p r) (K + 1) : ℝ) →
        neverPlayed (p r) N ≤ firstFrames (p r) + 3 * missedBefore (p r) (K + 1) := fun r K N hN =>
    neverPlayed_le_of_missed (by linarith) (by linarith) (hp_nn r)
      (fun k x y hx hy h1 h2 => by have := hp_step r k x y hx hy h1 h2; linarith) hN
  have hex_T : ∀ k : ℕ, ∃ T : ℝ,
      max (max ((k : ℝ) + 1) (2 * |d.captureAt f 0| + 2 / ρ_lo)) 1 ≤ T ∧
        (C_max / ρ_lo) * ∑ r, (neverPlayed (p r) (F_cap T) : ℝ)
          - ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * ∑ r, (missedBefore (p r) (K_out r T) : ℝ)
          ≤ (1 / ((k : ℝ) + 1)) * T := fun k =>
    exists_time_paid_rates hρlo hρle (by linarith) (by linarith) ha0 (by positivity)
      (div_nonneg hC0 hρlo.le) (fun r N => neverPlayed (p r) N)
      (fun r K => missedBefore (p r) K) (fun r => firstFrames (p r))
      (fun r N => by
        unfold neverPlayed
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N))
      hpay_all hbudget_paid F_cap K_out hF_ub hK_lb (by positivity) _
  choose T hT_ge hT_paid using hex_T
  refine ⟨T, ?_, ?_, ?_, hT_paid⟩
  · exact fun k => lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (hT_ge k))
  · exact tendsto_atTop_mono (fun k => ((le_max_left _ _).trans (le_max_left _ _)).trans (hT_ge k))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · exact fun k => ((le_max_right _ _).trans (le_max_left _ _)).trans (hT_ge k)

private theorem aemeasurable_starFiber_indicator {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {N : Set (Draw H R)} (hNm : MeasurableSet N) :
    AEMeasurable
      (fun ω => (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, N.indicator (fun _ => (1 : ℝ≥0∞))
            (Draw.starGaugeShift m f (extendDelta m δ) d)
          ∂(starFiberMeasure m f (Draw.starSplits m d)))
        (D ω)) P := by
  let indN : Draw H R → ℝ≥0∞ := N.indicator (fun _ => (1 : ℝ≥0∞))
  have hindN_m : Measurable indN := measurable_const.indicator hNm
  let ΦN (d : Draw H R) : ℝ≥0∞ :=
    (interiorOffsets m f).indicator
      (fun d => ∫⁻ u, indN (Draw.starGaugeShiftM m f
          (extendDelta m (starDeltaOf m f (Draw.starSplits m d) u)) d)
        ∂(starSplitPrior m)) d
  have hΦN_meas : Measurable ΦN := by
    have hδ : Measurable fun p : Draw H R × (NonSender m → ℝ) =>
        starDeltaOf m f (Draw.starSplits m p.1) p.2 :=
      (measurable_starDeltaOf m f).comp
        (((measurable_starSplits m).comp measurable_fst).prodMk measurable_snd)
    have hext : Measurable fun p : Draw H R × (NonSender m → ℝ) =>
        extendDelta m (starDeltaOf m f (Draw.starSplits m p.1) p.2) :=
      measurable_pi_iff.mpr fun h => (measurable_extendDelta m h).comp hδ
    have hbody := hindN_m.comp ((measurable_starGaugeShiftM m f).comp (measurable_fst.prodMk hext))
    exact hbody.lintegral_prod_right'.indicator (measurableSet_interiorOffsets m f)
  have hΦN_eq : ∀ ω, ΦN (D ω)
      = (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, indN (Draw.starGaugeShift m f (extendDelta m δ) d)
            ∂(starFiberMeasure m f (Draw.starSplits m d))) (D ω) := fun ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · simp only [ΦN, Set.indicator_of_mem hmem, starFiberMeasure]
      have hsh_m : Measurable fun δ : NonSender m → ℝ =>
          indN (Draw.starGaugeShift m f (extendDelta m δ) (D ω)) := by
        have hrew : (fun δ => indN (Draw.starGaugeShift m f (extendDelta m δ) (D ω)))
            = fun δ => indN (Draw.starGaugeShiftM m f (extendDelta m δ) (D ω)) :=
          funext fun δ => by rw [Draw.starGaugeShiftM_eq_starGaugeShift (hD.shaped ω)]
        rw [hrew]
        have hext : Measurable fun δ : NonSender m → ℝ => extendDelta m δ :=
          measurable_pi_iff.mpr fun h => measurable_extendDelta m h
        exact hindN_m.comp ((measurable_starGaugeShiftM m f).comp (measurable_const.prodMk hext))
      rw [lintegral_map hsh_m (measurable_starDeltaOf_apply m f (Draw.starSplits m (D ω)))]
      refine lintegral_congr fun u => by rw [Draw.starGaugeShiftM_eq_starGaugeShift (hD.shaped ω)]
    · simp only [ΦN, Set.indicator_of_notMem hmem]
  have hfun : (fun ω => (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, indN (Draw.starGaugeShift m f (extendDelta m δ) d)
          ∂(starFiberMeasure m f (Draw.starSplits m d))) (D ω))
      = fun ω => ΦN (D ω) := funext fun ω => (hΦN_eq ω).symm
  change AEMeasurable (fun ω => (interiorOffsets m f).indicator
    (fun d => ∫⁻ δ, indN (Draw.starGaugeShift m f (extendDelta m δ) d)
      ∂(starFiberMeasure m f (Draw.starSplits m d))) (D ω)) P
  rw [hfun]
  exact hΦN_meas.comp_aemeasurable hD.aemeasurable

/-- Per-fiber star-only asymmetry lower bound on a single regular shaped draw. -/
theorem star_fiber_asym_lower_bound {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    {F : Draw H R → ℝ≥0∞} {N : Set (Draw H R)}
    (hFm : Measurable F) (hstar : τ.IsStar m.sender)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hNok : ∀ (d : Draw H R) (hr : d.Regular f), d.Shaped f → d ∉ N →
      τ.cost (drawWorld m f hex d hr) lookahead c = F d
        ∧ τ.WithinStep (drawWorld m f hex d hr) lookahead u)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    {d : Draw H R} (hr : d.Regular f) (hs : d.Shaped f)
    (hint : ∀ i j (t : Time), ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ h (t : Time), ∃ k : ℤ, d.txJitterCount h t = (k : ℝ))
    (hrxint : ∀ h (t : Time), ∃ k : ℤ, d.rxJitterCount h t = (k : ℝ))
    (hae_good : ∀ᵐ δ ∂(starFiberMeasure m f (Draw.starSplits m d)),
      Draw.starGaugeShift m f (extendDelta m δ) d ∉ N) :
    ENNReal.ofReal (starAsymRiskAt m f c (Draw.starSplits m d))
      ≤ ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d)
          ∂(starFiberMeasure m f (Draw.starSplits m d)) := by
  classical
  let s := Draw.starSplits m d
  let μ := starFiberMeasure m f s
  have hs_ioo : ∀ h : NonSender m, s h ∈ Set.Ioo (0 : ℝ) 1 := fun h => hr.split_mem m.sender h.1
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  set B_stall : ℝ := (c.missed : ℝ) * ρ_lo
  have hRge1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hB_ge_12 : 12 * C_max ≤ B_stall := by
    have hcm : (0 : ℝ) ≤ c.missed := c.missed.coe_nonneg
    have h1 : 12 * C_max ≤ 12 * (R : ℝ) * C_max := by nlinarith
    have h2 : (1 - u) * Real.exp (-3 * m.clockTolerance) ≤ Real.exp (-m.clockTolerance) := by
      have he : Real.exp (-3 * m.clockTolerance) ≤ Real.exp (-m.clockTolerance) :=
        Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])
      calc (1 - u) * Real.exp (-3 * m.clockTolerance)
          ≤ 1 * Real.exp (-m.clockTolerance) :=
            mul_le_mul (by linarith) he (Real.exp_pos _).le zero_le_one
        _ = Real.exp (-m.clockTolerance) := one_mul _
    have h3 : (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance) ≤ B_stall := by
      have : (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)
          = (c.missed : ℝ) * m.rate * ((1 - u) * Real.exp (-3 * m.clockTolerance)) := by ring
      rw [this]
      calc _ ≤ (c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hcm m.rate_pos.le)
        _ = B_stall := by ring
    exact h1.trans (hmissed.trans h3)
  have hB0 : 0 ≤ B_stall := by linarith
  have hF_meas : Measurable fun δ : NonSender m → ℝ =>
      F (Draw.starGaugeShift m f (extendDelta m δ) d) := by
    have heq : (fun δ => F (Draw.starGaugeShift m f (extendDelta m δ) d))
        = fun δ => F (Draw.starGaugeShiftM m f (extendDelta m δ) d) :=
      funext fun δ => by rw [Draw.starGaugeShiftM_eq_starGaugeShift hs]
    rw [heq]
    have hext : Measurable fun δ : NonSender m → ℝ => extendDelta m δ :=
      measurable_pi_iff.mpr fun h => measurable_extendDelta m h
    exact hFm.comp ((measurable_starGaugeShiftM m f).comp (measurable_const.prodMk hext))
  let H_raw : Set (NonSender m → ℝ) :=
    {δ | ENNReal.ofReal B_stall ≤ F (Draw.starGaugeShift m f (extendDelta m δ) d)}
  have hHraw_m : MeasurableSet H_raw := measurableSet_le measurable_const hF_meas
  let Q : Set (NonSender m → ℝ) := starShiftBox m f \ H_raw
  have hQm : MeasurableSet Q := (measurableSet_starShiftBox m f).diff hHraw_m
  let H_hi : Set (NonSender m → ℝ) := starShiftBox m f \ Q
  have hH_eq : H_hi = starShiftBox m f ∩ H_raw := by
    ext δ; simp only [H_hi, Q, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hHm : MeasurableSet H_hi := (measurableSet_starShiftBox m f).diff hQm
  set α := (μ H_hi).toReal
  have hH_int : ENNReal.ofReal (α * B_stall)
      ≤ ∫⁻ δ in H_hi, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ := by
    have hle : ∀ δ ∈ H_hi,
        ENNReal.ofReal B_stall ≤ F (Draw.starGaugeShift m f (extendDelta m δ) d) := by
      intro δ hδ; rw [hH_eq] at hδ; exact hδ.2
    calc ENNReal.ofReal (α * B_stall)
        = ENNReal.ofReal B_stall * μ H_hi := by
          rw [mul_comm, ENNReal.ofReal_mul hB0, ENNReal.ofReal_toReal (measure_ne_top μ H_hi)]
      _ = ∫⁻ _ in H_hi, ENNReal.ofReal B_stall ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono_ae' hHm (Eventually.of_forall hle)
  let U_feas : Set (NonSender m → ℝ) :=
    {δ | ∀ h : NonSender m, s h + δ h / f.roundTrip m.sender h.1 ∈ Set.Ioo (0 : ℝ) 1}
  have hU_meas : MeasurableSet U_feas := by
    have heq : U_feas = ⋂ h : NonSender m,
        {δ | s h + δ h / f.roundTrip m.sender h.1 ∈ Set.Ioo (0 : ℝ) 1} := by
      ext δ; simp [U_feas]
    rw [heq]
    exact MeasurableSet.iInter fun h =>
      measurableSet_Ioo.preimage (measurable_const.add ((measurable_pi_apply h).div_const _))
  have hU_ae : ∀ᵐ δ ∂μ, δ ∈ U_feas := by
    rw [ae_iff]
    change μ U_feasᶜ = 0
    rw [show μ U_feasᶜ = (starSplitPrior m) (starDeltaOf m f s ⁻¹' U_feasᶜ) from
      Measure.map_apply (measurable_starDeltaOf_apply m f s) hU_meas.compl]
    have hae := ae_starSplitPrior_mem_Ioo m
    rw [ae_iff] at hae
    refine measure_mono_null (fun u hu => ?_) hae
    intro huIoo
    apply hu
    intro h
    dsimp only [starDeltaOf]
    have hrt : f.roundTrip m.sender h.1 ≠ 0 := (f.roundTrip_pos m.sender h.1).ne'
    have heq : s h + (u h - s h) * f.roundTrip m.sender h.1 / f.roundTrip m.sender h.1 = u h := by
      field_simp [hrt]; ring
    rw [heq]
    exact huIoo h
  have hbox_meas : μ (starShiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_starShiftBox m f)
    rw [starFiberMeasure_compl_starShiftBox hs_ioo, add_zero, measure_univ] at h1
    exact h1
  have hQH_disj : Disjoint Q H_hi := disjoint_sdiff_self_right
  have hQH_union : Q ∪ H_hi = starShiftBox m f := Set.union_sdiff_cancel Set.sdiff_subset
  have hμQ_add : μ Q + μ H_hi = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_hi), ENNReal.toReal_one] at h1
    linarith
  have hsplit_star : ∀ δ ∈ U_feas,
      ∀ i j, (i = m.sender ∨ j = m.sender) →
        d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
          ∈ Set.Ioo (0 : ℝ) 1 := by
    intro δ hδ i j hst
    by_cases hij : i = j
    · subst hij; simpa using hr.split_mem i i
    · rcases hst with rfl | rfl
      · have hj : j ≠ m.sender := Ne.symm hij
        rw [extendDelta_sender, extendDelta_of_ne m δ hj, sub_zero]
        exact hδ ⟨j, hj⟩
      · have hi : i ≠ m.sender := hij
        rw [extendDelta_sender, extendDelta_of_ne m δ hi, zero_sub, f.roundTrip_symm i m.sender]
        have hmem := hδ ⟨i, hi⟩
        have hsw : d.split i m.sender = 1 - d.split m.sender i := by
          linarith [hs.split_swap i m.sender]
        rw [hsw]
        dsimp only [s, Draw.starSplits] at hmem
        have heq : 1 - d.split m.sender i + -δ ⟨i, hi⟩ / f.roundTrip m.sender i
            = 1 - (d.split m.sender i + δ ⟨i, hi⟩ / f.roundTrip m.sender i) := by ring
        rw [heq]
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hbar_le : starAsymRiskAt m f c s ≤ C_max :=
    starAsymRiskAt_le_maxAsymFrameCost (f := f) hs_ioo c hR
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  by_cases hH_suff : 1 / 2 ≤ α ∨ starAsymRiskAt m f c s ≤ 2 * α * C_max
  · have h1 : starAsymRiskAt m f c s ≤ α * B_stall := by
      rcases hH_suff with hα_big | hbar_small <;> nlinarith
    exact (ENNReal.ofReal_le_ofReal h1).trans (hH_int.trans (setLIntegral_le_lintegral H_hi _))
  · push Not at hH_suff
    obtain ⟨hα_lt, hbar_gt⟩ := hH_suff
    have hμQ_pos : 0 < μ Q := by
      by_contra h0
      have hQ0 : μ Q = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hQ0, ENNReal.toReal_zero] at hμQ_real
      linarith
    have hQ_good_ae : ∀ᵐ δ ∂(μ.restrict Q),
        δ ∈ U_feas ∧ Draw.starGaugeShift m f (extendDelta m δ) d ∉ N :=
      ae_restrict_of_ae (hU_ae.and hae_good)
    have hne_Q : ∃ δ₀ ∈ Q, δ₀ ∈ U_feas ∧ Draw.starGaugeShift m f (extendDelta m δ₀) d ∉ N := by
      have hsub : ∀ᵐ δ ∂(μ.restrict Q),
          δ ∈ Q ∧ δ ∈ U_feas ∧ Draw.starGaugeShift m f (extendDelta m δ) d ∉ N :=
        (ae_restrict_mem hQm).and hQ_good_ae
      by_contra hno
      push Not at hno
      rw [ae_iff] at hsub
      have huniv : {δ | ¬ (δ ∈ Q ∧ δ ∈ U_feas ∧ Draw.starGaugeShift m f (extendDelta m δ) d ∉ N)}
          = Set.univ := by
        ext δ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rintro ⟨h1, h2, h3⟩; exact h3 (hno δ h1 h2)
      rw [huniv, Measure.restrict_apply_univ] at hsub
      exact hμQ_pos.ne' hsub
    obtain ⟨δ₀, hδ₀Q, hδ₀U, hδ₀N⟩ := hne_Q
    set w := drawWorld m f hex d hr
    have hhr_δ : ∀ δ ∈ U_feas, (Draw.starGaugeShift m f (extendDelta m δ) d).Regular f :=
      fun δ hδ => Draw.Regular.starGaugeShift hr (extendDelta m δ) (hsplit_star δ hδ)
    have hhs_δ : ∀ δ ∈ U_feas, (Draw.starGaugeShift m f (extendDelta m δ) d).Shaped f :=
      fun δ hδ => Draw.Shaped.starGaugeShift hs (extendDelta m δ) (hsplit_star δ hδ)
    have hprog_of_Q : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : Draw.starGaugeShift m f (extendDelta m δ) d ∉ N),
        ∀ T : Time, ∃ n,
          T < τ.eventTime
                (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU))
                lookahead n := by
      intro δ hδQ hδU hδN
      by_contra hno
      have hcost_ge : ENNReal.ofReal B_stall
          ≤ τ.cost (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU))
              lookahead c :=
        Solution.cost_ge_of_stalled_rates τ
          (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU))
          lookahead c hR hρlo
          (fun r => (Draw.starGaugeShift m f (extendDelta m δ) d).outAt f r 0)
          (fun r k => ((hhr_δ δ hδU).outAt_bounds r k).2)
          (fun r T => (hhr_δ δ hδU).out_unbounded r T)
          (fun r T => (hhr_δ δ hδU).asked_unbounded hex r T)
          hno
      have hFeq := (hNok _ (hhr_δ δ hδU) (hhs_δ δ hδU) hδN).1
      rw [hFeq] at hcost_ge
      exact hδQ.2 hcost_ge
    set w₀ := drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ₀) d) (hhr_δ δ₀ hδ₀U)
    set p := τ.plays w₀ lookahead
    have hprog₀ := hprog_of_Q δ₀ hδ₀Q hδ₀U hδ₀N
    have hstep₀ : τ.WithinStep w₀ lookahead u := (hNok _ (hhr_δ δ₀ hδ₀U) (hhs_δ δ₀ hδ₀U) hδ₀N).2
    have hplays_eq : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : Draw.starGaugeShift m f (extendDelta m δ) d ∉ N),
        τ.plays (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU))
            lookahead = p := fun δ hδQ hδU hδN =>
      Solution.plays_starGaugeShift_eq_of_two τ hstar hex hr lookahead
        (extendDelta m δ₀) (extendDelta m δ) (extendDelta_sender m δ₀) (extendDelta_sender m δ)
        (hsplit_star δ₀ hδ₀U) (hsplit_star δ hδU)
        (fun i j _ => hint i j _) (fun i j _ => hint i j _)
        (fun h => htxint h _) (fun h => htxint h _)
        (fun h => hrxint h _) (fun h => hrxint h _)
        hprog₀ (hprog_of_Q δ hδQ hδU hδN)
    set τ_max := maxHostRtt m f
    obtain ⟨T, hT_pos, hT_tendsto, hT_cap, hT_paid⟩ :=
      exists_star_fiber_time_seq hr hR hu0 hu1 hmissed
      (fun r k x hx => τ.nonneg_of_plays w₀ lookahead hx)
      (fun r k x y hx hy h1 h2 => by
        have := (abs_le.mp (hstep₀ r k x y hx hy h1 h2)).1
        linarith)
    let M_seq : ℕ → ℝ≥0∞ := fun k =>
      ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
        / ENNReal.ofReal (T k)
    have hM_le_cost : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas) (k : ℕ),
        M_seq k ≤ ((c.missed : ℝ≥0∞)
          * (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d)
              (hhr_δ δ hδU)).accruedOutputs
              (fun r j => (missedAt (p r) j : ℝ≥0∞)) (T k))
          / ENNReal.ofReal (T k) := by
      intro δ hδQ hδU k
      refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
      set wδ := drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU)
      obtain ⟨_, _, hspkδ, _, _⟩ := drawWorld_starGaugeShift_parts hex hr (extendDelta m δ)
        (extendDelta_sender m δ) (hsplit_star δ hδU) (fun i j _ => hint i j _)
        (fun h => htxint h _) (fun h => hrxint h _)
      have hout_lt : ∀ r, ∀ j ∈ Finset.range (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))),
          (wδ.speaker r).out j < T k := by
        intro r j hj
        have hj' : d.outAt f r j < T k - τ_max :=
          not_le.mp (Nat.find_min
            (hr.out_unbounded r (T k - maxHostRtt m f)) (Finset.mem_range.mp hj))
        have hsh : (wδ.speaker r).out j = d.outAt f r j + extendDelta m δ (m.host r) := by
          have := congrFun hspkδ r
          rw [this]; rfl
        have hdel : extendDelta m δ (m.host r) ≤ τ_max :=
          (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r))
        linarith
      have hacc := wδ.sum_le_accruedOutputs (fun r j => (missedAt (p r) j : ℝ≥0∞))
        (fun r => Finset.range (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f)))) hout_lt
      simpa only [missedBefore, Nat.cast_sum] using hacc
    by_cases hM_big : ENNReal.ofReal (2 * C_max) ≤ limsup M_seq atTop
    · have hQ_big : ENNReal.ofReal ((1 - α) * (2 * C_max))
          ≤ ∫⁻ δ in Q, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ := by
        have hpt : ∀ᵐ δ ∂(μ.restrict Q),
            ENNReal.ofReal (2 * C_max) ≤ F (Draw.starGaugeShift m f (extendDelta m δ) d) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set wδ := drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU)
          have hFeq := (hNok _ (hhr_δ δ hδU) (hhs_δ δ hδU) hδN).1
          have hp_eq := hplays_eq δ hδQ hδU hδN
          rw [← hFeq, Solution.cost, hp_eq]
          refine hM_big.trans ((Filter.limsup_le_limsup (Eventually.of_forall fun k =>
            hM_le_cost δ hδQ hδU k)).trans ?_)
          refine (limsup_le_longRun (fun t => (c.missed : ℝ≥0∞)
            * wδ.accruedOutputs (fun r j => (missedAt (p r) j : ℝ≥0∞)) t) hT_tendsto).trans ?_
          unfold World.cost longRun
          refine Filter.limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
            (le_add_right le_add_self) _)
            (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
            (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
        calc ENNReal.ofReal ((1 - α) * (2 * C_max))
            = ENNReal.ofReal (2 * C_max) * μ Q := by
              rw [mul_comm, ENNReal.ofReal_mul (by positivity),
                ← hμQ_real, ENNReal.ofReal_toReal (measure_ne_top μ Q)]
          _ = ∫⁻ _ in Q, ENNReal.ofReal (2 * C_max) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ _ := lintegral_mono_ae hpt
      have h1 : starAsymRiskAt m f c s ≤ (1 - α) * (2 * C_max) := by nlinarith
      exact (ENNReal.ofReal_le_ofReal h1).trans (hQ_big.trans (setLIntegral_le_lintegral Q _))
    · have hM_ev : ∀ᶠ k in atTop, M_seq k ≤ ENNReal.ofReal (2 * C_max) :=
        (eventually_lt_of_limsup_lt (not_le.mp hM_big)
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)).mono fun _ hk => hk.le
      rw [Filter.eventually_atTop] at hM_ev
      obtain ⟨k₀, hk₀⟩ := hM_ev
      have hQ_int : ENNReal.ofReal (starAsymRiskAt m f c s - 2 * α * C_max)
          ≤ ∫⁻ δ in Q, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ := by
        refine star_fiber_asym_case2b
          (F_cost := fun δ => F (Draw.starGaugeShift m f (extendDelta m δ) d))
          hr hex hR hQm Set.sdiff_subset hα_lt hbar_gt hT_pos hT_tendsto hT_cap hT_paid hk₀ ?_
        refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
        have hFeq := (hNok _ (hhr_δ δ hδU) (hhs_δ δ hδU) hδN).1
        have hp_eq := hplays_eq δ hδQ hδU hδN
        obtain ⟨_, hsrcδ, hspkδ, htgtδ, _⟩ := drawWorld_starGaugeShift_parts hex hr
          (extendDelta m δ) (extendDelta_sender m δ) (hsplit_star δ hδU)
          (fun i j _ => hint i j _) (fun h => htxint h _) (fun h => hrxint h _)
        have hpt_shift : ∀ r n,
            (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d)
              (hhr_δ δ hδU)).playTime p r n
              = (w.playTime p r n).map (· + extendDelta m δ (m.host r)) := fun r n => by
          have h1 : (drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d)
                (hhr_δ δ hδU)).playTime p r n
              = (shiftStarKeepPeers w (extendDelta m δ)
                  (hstar_of_starGaugeShift hex hr (extendDelta m δ)
                    fun i j h => (hsplit_star δ hδU i j h).1)).playTime p r n := by
            unfold World.playTime; rw [congrFun hspkδ r]
          rw [h1, playTime_shiftStarKeepPeers]
          rfl
        have hle_pt := star_fiber_pointwise_cost_le (c := c) (p := p) (δ := δ)
          (wδ := drawWorld m f hex (Draw.starGaugeShift m f (extendDelta m δ) d) (hhr_δ δ hδU))
          (T := T) (k₀ := k₀) (M_seq := M_seq)
          hr hex hR hsrcδ htgtδ hpt_shift hT_tendsto (hM_le_cost δ hδQ hδU)
        refine hle_pt.trans_eq ?_
        rw [← hp_eq, ← Solution.cost, hFeq]
      have h2α : ENNReal.ofReal (2 * α * C_max)
          ≤ ∫⁻ δ in H_hi, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ :=
        (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hH_int
      have hunion_int : ∫⁻ δ in Q, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ
            + ∫⁻ δ in H_hi, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ
          ≤ ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ := by
        rw [← lintegral_union hHm hQH_disj]
        exact setLIntegral_le_lintegral (Q ∪ H_hi) _
      calc ENNReal.ofReal (starAsymRiskAt m f c s)
          = ENNReal.ofReal ((starAsymRiskAt m f c s - 2 * α * C_max) + 2 * α * C_max) := by
            congr 1; ring
        _ ≤ ENNReal.ofReal (starAsymRiskAt m f c s - 2 * α * C_max)
              + ENNReal.ofReal (2 * α * C_max) := ENNReal.ofReal_add_le
        _ ≤ ∫⁻ δ in Q, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ
              + ∫⁻ δ in H_hi, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ :=
            add_le_add hQ_int h2α
        _ ≤ ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d) ∂μ := hunion_int

/-- **End-to-end star-topology asymmetry lower bound in `StreamingWorld`:**
for every member `f : Member m` of `StreamingWorld` (with all disturbance
processes active simultaneously), every compared star-topology solution `τ`
(`τ.IsStar m.sender`) pays at least `interiorProb m f * starAsymRisk m f c` in
`τ.expectedCost`. -/
theorem Compared.star_asymmetry_lower_bound
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hstar : τ.IsStar m.sender)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * starAsymRisk m f c ≤ τ.expectedCost P world lookahead c := by
  obtain ⟨D, hD, hB⟩ := hW
  have hm := hD.aemeasurable
  obtain ⟨F, N, hFm, hNm, hN0, hFeq, hNok⟩ := exists_measurableNull_of_compared hτ hex
  have hN_fiber_zero :
      ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, N.indicator (fun _ => (1 : ℝ≥0∞))
              (Draw.starGaugeShift m f (extendDelta m δ) d)
            ∂(starFiberMeasure m f (Draw.starSplits m d)))
          (D ω) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    calc _ ≤ ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P :=
          lintegral_starGaugeFiber_le hD (measurable_const.indicator hNm)
      _ = P (D ⁻¹' N) := by
          have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
            measurable_const.indicator hNm
          rw [← lintegral_map' hind_m.aemeasurable hm]
          change ∫⁻ d, N.indicator (1 : Draw H R → ℝ≥0∞) d ∂(P.map D) = _
          rw [lintegral_indicator_one hNm, Measure.map_apply_of_aemeasurable hm hNm]
      _ = 0 := hN0 Ω P D hD
  have hae_N_fiber : ∀ᵐ ω ∂P, D ω ∈ interiorOffsets m f →
      ∀ᵐ δ ∂(starFiberMeasure m f (Draw.starSplits m (D ω))),
        Draw.starGaugeShift m f (extendDelta m δ) (D ω) ∉ N := by
    have hzero :=
      (lintegral_eq_zero_iff' (aemeasurable_starFiber_indicator hD hNm)).mp hN_fiber_zero
    filter_upwards [hzero] with ω hω hmem
    rw [Set.indicator_of_mem hmem] at hω
    have hmeas_ind : Measurable fun δ : NonSender m → ℝ =>
        N.indicator (fun _ => (1 : ℝ≥0∞)) (Draw.starGaugeShift m f (extendDelta m δ) (D ω)) := by
      have heq : (fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
            (Draw.starGaugeShift m f (extendDelta m δ) (D ω)))
          = fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
              (Draw.starGaugeShiftM m f (extendDelta m δ) (D ω)) :=
        funext fun δ => by rw [Draw.starGaugeShiftM_eq_starGaugeShift (hD.shaped ω)]
      rw [heq]
      have hext : Measurable fun δ : NonSender m → ℝ => extendDelta m δ :=
        measurable_pi_iff.mpr fun h => measurable_extendDelta m h
      exact (measurable_const.indicator hNm).comp
        ((measurable_starGaugeShiftM m f).comp (measurable_const.prodMk hext))
    have h0 := (lintegral_eq_zero_iff hmeas_ind).mp hω
    filter_upwards [h0] with δ hδ
    intro hmemN
    rw [Set.indicator_of_mem hmemN] at hδ
    exact one_ne_zero hδ
  have hpoint : ∀ᵐ ω ∂P,
      (interiorOffsets m f).indicator
        (fun _ => starAsymRisk m f c) (D ω)
      ≤ (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d)
            ∂(starFiberMeasure m f (Draw.starSplits m d))) (D ω) := by
    filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
      hD.ae_rxJitterCount_int_all, hae_N_fiber] with ω hr hint htxint hrxint hNfib
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        starAsymRisk_eq_ofReal, ← starAsymRiskAt_eq_ref m f c (Draw.starSplits m (D ω))]
      exact star_fiber_asym_lower_bound hFm hstar hex (fun d hr hs hd =>
        ⟨(hNok d hr hs hd).1, (hNok d hr hs hd).2.1⟩)
        hR hu0 hu1 hmissed hr (hD.shaped ω) hint htxint hrxint (hNfib hmem)
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hlhs : ∫⁻ ω, (interiorOffsets m f).indicator (fun _ => starAsymRisk m f c) (D ω) ∂P
      = interiorProb m f * starAsymRisk m f c := by
    rw [← lintegral_map'
      (measurable_const.indicator (measurableSet_interiorOffsets m f)).aemeasurable hm]
    change ∫⁻ d, (interiorOffsets m f).indicator (fun _ => starAsymRisk m f c) d ∂(P.map D) = _
    rw [lintegral_indicator_const (measurableSet_interiorOffsets m f),
      Measure.map_apply_of_aemeasurable hm (measurableSet_interiorOffsets m f),
      hD.measure_interiorOffsets, mul_comm]
  calc interiorProb m f * starAsymRisk m f c
      = ∫⁻ ω, (interiorOffsets m f).indicator (fun _ => starAsymRisk m f c) (D ω) ∂P := hlhs.symm
    _ ≤ ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (Draw.starGaugeShift m f (extendDelta m δ) d)
            ∂(starFiberMeasure m f (Draw.starSplits m d))) (D ω) ∂P := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ ω, F (D ω) ∂P := lintegral_starGaugeFiber_le hD hFm
    _ = τ.expectedCost P world lookahead c :=
        (lintegral_congr_ae (hFeq Ω P D world hD hB)).symm

end StarAsymmetryLower

/-! ## 6. Closed-form two-speaker star risk & monotonicity -/

section ConcreteStarBounds

/-- Monotonicity of `starAsymRisk` under dropping tracking weight (`syncWeights c`). -/
theorem starAsymRisk_syncWeights_le [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) :
    starAsymRisk m f (syncWeights c) ≤ starAsymRisk m f c := by
  rw [starAsymRisk_eq_ofReal, starAsymRisk_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [starAsymRiskAt_eq_const, starAsymRiskAt_eq_const]
  have hle : ∀ u : NonSender m → ℝ, shiftCost (syncWeights c) (fun r =>
        if hr : m.host r = m.sender then 0
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r))
      ≤ shiftCost c (fun r =>
        if hr : m.host r = m.sender then 0
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r)) := fun u => by
    unfold shiftCost syncWeights
    simp only [NNReal.coe_zero, zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg c.tracking.coe_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)))
  have hint : ∀ c' : Weights, Integrable (fun u : NonSender m → ℝ =>
      shiftCost c' (fun r =>
        if hr : m.host r = m.sender then 0
        else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r)))
      (starSplitPrior m) := fun c' => by
    have hmeas : Measurable fun u : NonSender m → ℝ =>
        shiftCost c' (fun r =>
          if hr : m.host r = m.sender then 0
          else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r)) := by
      have hcoord : ∀ r : Fin R, Measurable fun u : NonSender m → ℝ =>
          if hr : m.host r = m.sender then (0 : ℝ)
          else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r) := fun r => by
        by_cases hr : m.host r = m.sender
        · simp only [hr, dite_true]; exact measurable_const
        · simp only [hr, dite_false]
          exact ((measurable_pi_apply _).sub measurable_const).mul_const _
      unfold shiftCost varFin meanFin
      refine (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
        (((hcoord r).sub
          ((Finset.measurable_sum _ fun r' _ => hcoord r').div_const _)).pow_const 2)).div_const _))
        |>.add (measurable_const.mul
          ((Finset.measurable_sum _ fun r _ => (hcoord r).pow_const 2).div_const _))
    set B := maxHostRtt m f
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (4 * ((c'.sync : ℝ) + (c'.tracking : ℝ)) * B ^ 2) ?_
    filter_upwards [ae_starSplitPrior_mem_Ioo m] with u hu
    rw [Real.norm_of_nonneg (shiftCost_nonneg c' _)]
    set x : Fin R → ℝ := fun r =>
      if hr : m.host r = m.sender then 0
      else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r)
    have hxB : ∀ r, |x r| ≤ B := fun r => by
      dsimp only [x]
      by_cases hr : m.host r = m.sender
      · simp only [hr, dite_true, abs_zero]
        exact (maxHostRtt_pos m f).le
      · simp only [hr, dite_false, abs_mul, abs_of_pos (f.roundTrip_pos _ _)]
        have h1 : |u ⟨m.host r, hr⟩ - 1 / 2| ≤ 1 := by
          have hu1 := hu ⟨m.host r, hr⟩
          exact abs_le.mpr ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
        calc |u ⟨m.host r, hr⟩ - 1 / 2| * f.roundTrip m.sender (m.host r)
            ≤ 1 * f.roundTrip m.sender (m.host r) :=
              mul_le_mul_of_nonneg_right h1 (f.roundTrip_pos _ _).le
          _ = f.roundTrip m.sender (m.host r) := one_mul _
          _ ≤ B := le_maxHostRtt m f (m.host r)
    have hsq : ∀ r, x r ^ 2 ≤ B ^ 2 := fun r => by
      have h1 := hxB r
      have hB0 : 0 ≤ B := (maxHostRtt_pos m f).le
      have h2 : |x r| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x r)]
      rwa [sq_abs] at h2
    have hmsq : (∑ r : Fin R, x r ^ 2) / (R : ℝ) ≤ B ^ 2 := by
      rcases Nat.eq_zero_or_pos R with rfl | hRpos
      · simp; positivity
      · have hR' : (0 : ℝ) < R := by exact_mod_cast hRpos
        rw [div_le_iff₀ hR']
        calc ∑ r : Fin R, x r ^ 2
            ≤ ∑ _ : Fin R, B ^ 2 := Finset.sum_le_sum fun r _ => hsq r
          _ = B ^ 2 * (R : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hvar : varFin x ≤ 4 * B ^ 2 := by
      rcases Nat.eq_zero_or_pos R with rfl | hRpos
      · simp [varFin]; positivity
      · have hsp := modal_sq_split hRpos x
        have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
        nlinarith [sq_nonneg (meanFin x)]
    unfold shiftCost
    have hcs : (0 : ℝ) ≤ c'.sync := c'.sync.coe_nonneg
    have hct : (0 : ℝ) ≤ c'.tracking := c'.tracking.coe_nonneg
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    nlinarith
  exact integral_mono (hint (syncWeights c)) (hint c) hle

theorem starAsymRisk_eq_syncWeights_of_tracking_zero [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (htrk : c.tracking = 0) :
    starAsymRisk m f c = starAsymRisk m f (syncWeights c) := by
  rw [starAsymRisk_eq_ofReal, starAsymRisk_eq_ofReal]
  congr 1
  rw [starAsymRiskAt_eq_const, starAsymRiskAt_eq_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [shiftCost, syncWeights, htrk]

private theorem varFin_two (x : Fin 2 → ℝ) : varFin x = (x 0 - x 1) ^ 2 / 4 := by
  unfold varFin meanFin
  simp [Fin.sum_univ_two]
  ring

/-- **Exact closed-form star-only Bayes risk on two distinct remote speakers:**
for any two-speaker deployment `m : Told H 2` with distinct remote speakers
`m.host 0 ≠ m.host 1`, any member `f : Member m`, and any cost weights
`c : Weights`,
`starAsymRisk m f c = ENNReal.ofReal (((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 16`
`* (R₀² / (2 a₀ + 1) + R₁² / (2 a₁ + 1)))`,
where `Rᵢ = f.roundTrip m.sender (m.host i)` and `aᵢ = m.pairShape m.sender (m.host i)`. -/
theorem starAsymRisk_two_speakers [Fintype H] [DecidableEq H]
    {m : Told H 2} {f : Member m}
    (h01 : m.host 0 ≠ m.host 1) (h0 : m.host 0 ≠ m.sender) (h1 : m.host 1 ≠ m.sender)
    (c : Weights) :
    starAsymRisk m f c
      = ENNReal.ofReal (((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 16
          * (f.roundTrip m.sender (m.host 0) ^ 2
                / (2 * m.pairShape m.sender (m.host 0) + 1)
            + f.roundTrip m.sender (m.host 1) ^ 2
                / (2 * m.pairShape m.sender (m.host 1) + 1))) := by
  have _ : ∀ h' : NonSender m,
      IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h'.1)
        (m.pairShape m.sender h'.1)) :=
    fun h' => isProbabilityMeasureBeta (m.pairShape_pos m.sender h'.1)
      (m.pairShape_pos m.sender h'.1)
  rw [starAsymRisk_eq_ofReal]
  congr 1
  rw [starAsymRiskAt_eq_const]
  let h0' : NonSender m := ⟨m.host 0, h0⟩
  let h1' : NonSender m := ⟨m.host 1, h1⟩
  have h01' : h0' ≠ h1' := fun he => h01 (congrArg Subtype.val he)
  set R₀ := f.roundTrip m.sender (m.host 0)
  set R₁ := f.roundTrip m.sender (m.host 1)
  set a₀ := m.pairShape m.sender (m.host 0)
  set a₁ := m.pairShape m.sender (m.host 1)
  let V0 : (NonSender m → ℝ) → ℝ := fun u => u h0' - 1 / 2
  let V1 : (NonSender m → ℝ) → ℝ := fun u => u h1' - 1 / 2
  have hpt : ∀ u : NonSender m → ℝ,
      shiftCost c (fun r =>
          if hr : m.host r = m.sender then 0
          else (u ⟨m.host r, hr⟩ - 1 / 2) * f.roundTrip m.sender (m.host r))
        = ((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 4
            * (R₀ ^ 2 * V0 u ^ 2 + R₁ ^ 2 * V1 u ^ 2)
          - ((c.sync : ℝ) / 2 * R₀ * R₁) * (V0 u * V1 u) := by
    intro u
    unfold shiftCost
    rw [varFin_two, Fin.sum_univ_two]
    simp only [h0, h1, dite_false, V0, V1, R₀, R₁, h0', h1', Nat.cast_ofNat]
    ring
  have heval : ∀ h' : NonSender m,
      MeasurePreserving (Function.eval h') (starSplitPrior m)
        (betaMeasure (m.pairShape m.sender h'.1) (m.pairShape m.sender h'.1)) :=
    fun h' => measurePreserving_eval
      (fun x : NonSender m =>
        betaMeasure (m.pairShape m.sender x.1) (m.pairShape m.sender x.1)) h'
  have hsq : ∀ h' : NonSender m,
      ∫ u, (u h' - 1 / 2) ^ 2 ∂(starSplitPrior m)
        = 1 / (4 * (2 * m.pairShape m.sender h'.1 + 1)) := fun h' => by
    have h1' : ∫ u, (u h' - 1 / 2) ^ 2 ∂(starSplitPrior m)
        = ∫ x, (x - 1 / 2) ^ 2
            ∂(betaMeasure (m.pairShape m.sender h'.1) (m.pairShape m.sender h'.1)) := by
      have hg : Measurable fun x : ℝ => (x - 1 / 2) ^ 2 :=
        (measurable_id.sub measurable_const).pow_const 2
      rw [← (heval h').map_eq]
      exact (integral_map (μ := starSplitPrior m) (φ := Function.eval h')
        (measurable_pi_apply h').aemeasurable hg.aestronglyMeasurable).symm
    rw [h1', integral_centered_sq_betaMeasure_symm (m.pairShape_pos m.sender h'.1)]
  have hmn : ∀ h' : NonSender m,
      ∫ u, (u h' - 1 / 2) ∂(starSplitPrior m) = 0 := fun h' => by
    have h1' : ∫ u, (u h' - 1 / 2) ∂(starSplitPrior m)
        = ∫ x, (x - 1 / 2)
            ∂(betaMeasure (m.pairShape m.sender h'.1) (m.pairShape m.sender h'.1)) := by
      have hg : Measurable fun x : ℝ => x - 1 / 2 :=
        measurable_id.sub measurable_const
      rw [← (heval h').map_eq]
      exact (integral_map (μ := starSplitPrior m) (φ := Function.eval h')
        (measurable_pi_apply h').aemeasurable hg.aestronglyMeasurable).symm
    have hint_id : Integrable (fun x : ℝ => x)
        (betaMeasure (m.pairShape m.sender h'.1) (m.pairShape m.sender h'.1)) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
      have hae : ∀ᵐ x ∂(betaMeasure (m.pairShape m.sender h'.1)
          (m.pairShape m.sender h'.1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff]; exact GenerativeWorld.betaMeasure_compl_Ioo _ _
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2.le
    rw [h1', integral_sub hint_id (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_id_betaMeasure_symm (m.pairShape_pos m.sender h'.1), sub_self]
  have hind : IndepFun V0 V1 (starSplitPrior m) := by
    have hpi : iIndepFun (fun (h : NonSender m) (u : NonSender m → ℝ) => u h)
        (starSplitPrior m) :=
      iIndepFun_pi
        (μ := fun x : NonSender m =>
          betaMeasure (m.pairShape m.sender x.1) (m.pairShape m.sender x.1))
        (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)
    exact (hpi.indepFun h01').comp
      (measurable_id.sub_const (1 / 2 : ℝ)) (measurable_id.sub_const (1 / 2 : ℝ))
  have hV0m : Measurable V0 := (measurable_pi_apply h0').sub measurable_const
  have hV1m : Measurable V1 := (measurable_pi_apply h1').sub measurable_const
  have hmul : ∫ u, V0 u * V1 u ∂(starSplitPrior m) = 0 := by
    have h1' := hind.integral_mul_eq_mul_integral
      hV0m.aestronglyMeasurable hV1m.aestronglyMeasurable
    simp only [Pi.mul_apply] at h1'
    rw [h1', hmn h0', zero_mul]
  have hb : ∀ h' : NonSender m, ∀ᵐ u ∂(starSplitPrior m), ‖u h' - 1 / 2‖ ≤ 1 := fun h' => by
    filter_upwards [ae_starSplitPrior_mem_Ioo m] with u hu
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hu h').1], by linarith [(hu h').2]⟩
  have hIsq0 : Integrable (fun u => V0 u ^ 2) (starSplitPrior m) := by
    refine Integrable.of_bound (hV0m.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hb h0'] with u hu
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have hIsq1 : Integrable (fun u => V1 u ^ 2) (starSplitPrior m) := by
    refine Integrable.of_bound (hV1m.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hb h1'] with u hu
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have hImul : Integrable (fun u => V0 u * V1 u) (starSplitPrior m) := by
    refine Integrable.of_bound (hV0m.mul hV1m).aestronglyMeasurable 1 ?_
    filter_upwards [hb h0', hb h1'] with u hu0 hu1
    rw [norm_mul]
    exact (mul_le_mul hu0 hu1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hI2 : Integrable (fun u => R₀ ^ 2 * V0 u ^ 2 + R₁ ^ 2 * V1 u ^ 2)
      (starSplitPrior m) :=
    (hIsq0.const_mul _).add (hIsq1.const_mul _)
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_sub (hI2.const_mul _) (hImul.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_add (hIsq0.const_mul _) (hIsq1.const_mul _),
    integral_const_mul, integral_const_mul,
    hsq h0', hsq h1', hmul]
  change ((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 4
      * (R₀ ^ 2 * (1 / (4 * (2 * a₀ + 1))) + R₁ ^ 2 * (1 / (4 * (2 * a₁ + 1))))
    - (c.sync : ℝ) / 2 * R₀ * R₁ * 0
    = ((c.sync : ℝ) + 2 * (c.tracking : ℝ)) / 16
      * (R₀ ^ 2 / (2 * a₀ + 1) + R₁ ^ 2 / (2 * a₁ + 1))
  have h2a₀ : 2 * a₀ + 1 ≠ 0 := by linarith [m.pairShape_pos m.sender (m.host 0)]
  have h2a₁ : 2 * a₁ + 1 ≠ 0 := by linarith [m.pairShape_pos m.sender (m.host 1)]
  field_simp [h2a₀, h2a₁]
  ring

/-- **Exact closed-form star-only Bayes sync risk on two distinct remote speakers:**
parametric in `m : Told H 2`, per-link split shapes `m.pairShape m.sender (m.host i)`,
per-link round-trip times `f.roundTrip m.sender (m.host i)`, and cost weights
`c : Weights`. -/
theorem starAsymRisk_two_speakers_sync [Fintype H] [DecidableEq H]
    {m : Told H 2} {f : Member m}
    (h01 : m.host 0 ≠ m.host 1) (h0 : m.host 0 ≠ m.sender) (h1 : m.host 1 ≠ m.sender)
    (c : Weights) :
    starAsymRisk m f (syncWeights c)
      = ENNReal.ofReal ((c.sync : ℝ) / 16
          * (f.roundTrip m.sender (m.host 0) ^ 2
                / (2 * m.pairShape m.sender (m.host 0) + 1)
            + f.roundTrip m.sender (m.host 1) ^ 2
                / (2 * m.pairShape m.sender (m.host 1) + 1))) := by
  rw [starAsymRisk_two_speakers h01 h0 h1 (syncWeights c)]
  simp [syncWeights]

end ConcreteStarBounds

/-! ## 7. Direct corollaries for the repository's existing star solutions -/

section ExistingStarSolutions

/-- **Fixed-delay baseline (`Unisono.Solutions.FixedDelay.solution`)** suffers
the irreducible star-only asymmetry floor in every member of `StreamingWorld`
whenever compared. -/
theorem fixedDelay_star_asymmetry_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    (p : Unisono.Solutions.FixedDelay.Params H) (hp : p.sender = m.sender)
    (hτ : Compared m f lookahead c u Unisono.Solutions.FixedDelay.Payload
      (Unisono.Solutions.FixedDelay.solution p))
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * starAsymRisk m f c
      ≤ (Unisono.Solutions.FixedDelay.solution p : Solution H R _).expectedCost
          P world lookahead c :=
  Compared.star_asymmetry_lower_bound hτ (hp ▸ fixedDelay_isStar p) hW hex hR hu0 hu1 hmissed

/-- **Star controller (`Unisono.Solutions.Controller.solution`)** suffers the
irreducible star-only asymmetry floor in every member of `StreamingWorld`
whenever compared. -/
theorem controller_star_asymmetry_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    (p : Unisono.Solutions.FixedDelay.Params H) (hp : p.sender = m.sender)
    (clockEst : Unisono.Solutions.Controller.ClockEstimator)
    (deviceEst : Unisono.Solutions.Controller.DeviceEstimator)
    (levelRule : Unisono.Solutions.Controller.LevelRule H R)
    (hτ : Compared m f lookahead c u Unisono.Solutions.Controller.Payload
      (Unisono.Solutions.Controller.solution p clockEst deviceEst levelRule))
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * starAsymRisk m f c
      ≤ (Unisono.Solutions.Controller.solution p clockEst deviceEst levelRule).expectedCost
          P world lookahead c :=
  Compared.star_asymmetry_lower_bound hτ
    (hp ▸ Unisono.Solutions.Controller.isStar p clockEst deviceEst levelRule)
    hW hex hR hu0 hu1 hmissed

/-- **Combined star controller (`Unisono.Solutions.Controller.combined`)**
suffers the irreducible star-only asymmetry floor in every member of
`StreamingWorld` whenever compared. -/
theorem combined_star_asymmetry_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    (p : Unisono.Solutions.FixedDelay.Params H) (hp : p.sender = m.sender)
    (t : Unisono.Solutions.Controller.TimingSettings)
    (q : Unisono.Solutions.Controller.LevelSettings) (share u_f J : ℝ)
    (hτ : Compared m f lookahead c u Unisono.Solutions.Controller.Payload
      (Unisono.Solutions.Controller.combined p t q share u_f J))
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * starAsymRisk m f c
      ≤ (Unisono.Solutions.Controller.combined p t q share u_f J : Solution H R _).expectedCost
          P world lookahead c :=
  Compared.star_asymmetry_lower_bound hτ
    (hp ▸ Unisono.Solutions.Controller.combined_isStar p t q share u_f J)
    hW hex hR hu0 hu1 hmissed

/-- **Production core with no peers (`Unisono.Solutions.Core.solution` with
`∀ h, p.peers h = []`)** suffers the irreducible star-only asymmetry floor in
every member of `StreamingWorld` whenever compared. -/
theorem core_no_peers_star_asymmetry_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    (p : Unisono.Solutions.Core.Params H) (N M K : Aeneas.Std.Usize)
    (hp : p.sender = m.sender) (hno : ∀ h, p.peers h = [])
    (hτ : Compared m f lookahead c u Unisono.Solutions.Core.CoreMsg
      (Unisono.Solutions.Core.solution p N M K))
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * starAsymRisk m f c
      ≤ (Unisono.Solutions.Core.solution p N M K : Solution H R _).expectedCost
          P world lookahead c :=
  Compared.star_asymmetry_lower_bound hτ
    (hp ▸ Unisono.Solutions.Core.isStar_of_no_peers p N M K hno)
    hW hex hR hu0 hu1 hmissed

end ExistingStarSolutions

end Unisono.Solutions.Baseline
