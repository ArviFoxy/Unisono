/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmEpochErm
public import Unisono.Spec.Models.StreamingShift
public import Unisono.Solutions.Optimal.FastArqBounds

/-!
# Unconditional Epoch Mixing Bridge for `StreamingWorld.Prior`

This module discharges the residue-class independence and mixing-failure hypotheses of
`AlgorithmEpochErm` (`measure_oneSided_empMissRate_gt_le`,
`expected_chooseEpochLevels_trueObj_const_le`, and `expected_chooseEpochLevels_trueObj_le`)
unconditionally directly from the 24-part `StreamingWorld.Prior` (including `Part.channelStorm`
and random `Part.split`) via finite-window episode truncation (`m`-dependence coupling).

## Sections
1. **Disjoint-Window Truncated Processes & Exact `iIndepFun`:**
   - `windowPath`, measurability, monotonicity, right-continuity, and the deterministic Lindley
     drain identity `backlogM_windowPath_eq_backlog`.
   - Exact `iIndepFun` of `windowPath` across non-overlapping windows (`iIndepFun_windowPath`).
   - Window-local redrawn jitter (`windowLevelIdx`, `localLevel`, `localRedrawnM`), exact
     `iIndepFun` + joint independence from driving paths (`indepFun_and_iIndepFun_localLevel`),
     and deterministic agreement with `redrawn` after a jump (`localRedrawnM_eq_redrawn`).
   - Full 13-component window bundle `LinkWindowData M_pkt`, exact `iIndepFun_linkWindowData`
     from `StreamingWorld.Prior`, and measurable capped delivery `localCapDelivery`.
2. **Explicit Exponential Mixing-Failure Probability `p_mix`:**
   - `EpisodeMixSpec` (`.quiet` or `.subExp θ M`) and `measure_episodeMixBad_le`.
   - `RedrawMixSpec` (`.constant` or `.active`) and `measure_redrawMixBad_le`.
   - `LinkMixSpec`, `measure_linkMixBad_le`, and deterministic coupling
     `localCapDelivery_eq_trueCapDeliveryM`.
3. **Unconditional Epoch ERM Concentration & Risk Theorems:**
   - Direct discharge of `AlgorithmEpochErm` for fixed splits and (via Fubini over `Part.split`)
     the full unconditional 24-part `StreamingWorld.Prior` (`streaming_oneSided_empMissRate_gt_le`,
     `streaming_epoch_erm_risk_le_fixedSplit`, `streaming_epoch_erm_risk_const_le_fixedSplit`,
     `streaming_epoch_erm_risk_le`, `streaming_epoch_erm_risk_const_le`, and
     `streaming_epoch_erm_risk_stationary_le`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec (Time Weights GenerativeWorld)
open Unisono.Spec.StreamingWorld (Told Member Draw Part Prior redrawn backlog_nonneg
  IsEpisodePath dropLaw dropLaw_true sumLaw_dirac_one measurable_shiftTime
  measurable_draw_split measurable_draw_hostPaused measurable_draw_linkPaused
  measurable_draw_outage measurable_draw_mediumStorm measurable_draw_channelStorm
  measurable_draw_stormLoss measurable_draw_txJitterCount measurable_draw_txJitterLevel
  measurable_draw_jitterCount measurable_draw_jitterLevel measurable_draw_rxJitterCount
  measurable_draw_rxJitterLevel measurable_draw_pktJitter measurable_draw_dropped)
open Unisono.Spec.GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf
  IsBacklog sumLaw pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost levelPenalty

/-! ## Section 1 — Disjoint-Window Truncated Processes & Exact `iIndepFun` -/

section WindowTruncation

/-! ### 1.0 Measurability, episode, and part-independence helpers -/

/-- Measurable redrawn evaluation `level ⌊valueAfter count t⌋`. -/
def evalRedrawnM (count : Time → ℝ) (level : ℤ → ℝ) (t : Time) : ℝ :=
  level ⌊valueAfter count t⌋

private theorem mix_measurable_valueAfter :
    Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

private theorem mix_measurable_backlogM_comp {α : Type*} [MeasurableSpace α]
    {x : α → ℝ → ℝ} {t : α → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable fun a => backlogM (x a) (t a) :=
  Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => backlogM q.1 q.2) (f := fun a => (x a, t a))
    measurable_backlogM (hx.prodMk ht)

private theorem mix_measurable_valueAfter_comp {α : Type*} [MeasurableSpace α]
    {x : α → ℝ → ℝ} {t : α → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable fun a => valueAfter (x a) (t a) :=
  Measurable.comp (g := fun q : (ℝ → ℝ) × ℝ => valueAfter q.1 q.2) (f := fun a => (x a, t a))
    mix_measurable_valueAfter (hx.prodMk ht)

private theorem mix_measurable_evalRedrawnM_comp {α : Type*} [MeasurableSpace α]
    {c : α → Time → ℝ} {l : α → ℤ → ℝ} {t : α → Time}
    (hc : Measurable c) (hl : Measurable l) (ht : Measurable t) :
    Measurable fun a => evalRedrawnM (c a) (l a) (t a) := by
  have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  exact hev.comp (hl.prodMk (Int.measurable_floor.comp (mix_measurable_valueAfter_comp hc ht)))

private theorem mix_backlog_eq_backlogM {X : Time → ℝ} (hmono : Monotone X)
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

private theorem mix_episodeProcess {Ω : Type} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hr : 0 ≤ rate)
    (hX : IsEpisodePath rate μ (fun t ω => X ω t) P) : EpisodeProcess rate μ X P :=
  ⟨inferInstance, hr, hX.zero, hX.monotone, hX.rightContinuous, hX.increments, hX.law⟩

private theorem mix_aemeasurable_part {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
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

private theorem mix_indepFun_parts_of_disjoint {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (o : Orientation H) {S₁ S₂ : Set (Part H R)} (hdisj : Disjoint S₁ S₂)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ₁ : ((p : S₁) → p.1.Val) → α} {φ₂ : ((p : S₂) → p.1.Val) → β}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    IndepFun (fun ω => φ₁ fun p => (D ω).part o p.1)
      (fun ω => φ₂ fun p => (D ω).part o p.1) P := by
  have _ := hD.prob
  exact (iIndepFun.indepFun_set₀ hdisj (hD.independent o) (mix_aemeasurable_part hD o)).comp
    hφ₁ hφ₂

private def mixDropParts {H : Type} {R : ℕ} (i j : H) : Set (Part H R) :=
  Set.range (Part.dropped i j)

/-! ### 1.1 Window-local path truncation and deterministic drain identity -/

/-- Window-local truncation of a cumulative path `X` to `[a, b]`: constant `0` before `a`,
increment `X u - X a` on `[a, b]`, and constant `X b - X a` after `b`. -/
def windowPath (X : Time → ℝ) (a b : Time) (u : Time) : ℝ :=
  X (min (max a u) b) - X a

theorem measurable_windowPath (a b : Time) :
    Measurable fun X : Time → ℝ => windowPath X a b :=
  measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).sub (measurable_pi_apply a)

theorem windowPath_monotone {X : Time → ℝ} (hmono : Monotone X) (a b : Time) :
    Monotone (windowPath X a b) := fun _ _ hxy =>
  sub_le_sub_right (hmono (min_le_min_right b (max_le_max_left a hxy))) (X a)

theorem windowPath_rightContinuous {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {a b : Time} (hab : a ≤ b) (u₀ : Time) :
    ContinuousWithinAt (windowPath X a b) (Set.Ici u₀) u₀ := by
  unfold windowPath
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  by_cases ha : u₀ < a
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (by
      rw [max_eq_left ha.le, min_eq_left hab])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with u hu
    rw [max_eq_left (le_of_lt hu), min_eq_left hab]
  · push Not at ha
    by_cases hb : u₀ < b
    · refine (hright u₀).congr_of_eventuallyEq ?_ (by rw [max_eq_right ha, min_eq_left hb.le])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)] with u hu1 hu2
      rw [max_eq_right (ha.trans hu1), min_eq_left (le_of_lt hu2)]
    · push Not at hb
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (by
        rw [max_eq_right ha, min_eq_right hb])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [max_eq_right (ha.trans hu), min_eq_right (hb.trans hu)]

theorem windowPath_apply_of_mem {X : Time → ℝ} {a b u : Time} (hu : u ∈ Set.Icc a b) :
    windowPath X a b u = X u - X a := by
  unfold windowPath; rw [max_eq_right hu.1, min_eq_left hu.2]

theorem windowPath_apply_of_le {X : Time → ℝ} {a b u : Time} (hab : a ≤ b) (hu : u ≤ a) :
    windowPath X a b u = 0 := by
  unfold windowPath; rw [max_eq_left hu, min_eq_left hab, sub_self]

/-- On any monotone tame path `X`, the backlog candidate set is bounded above at every time `t`. -/
theorem tame_bddAbove_backlog_set {X : Time → ℝ} (hmono : Monotone X) (htame : Tame X) (t : Time) :
    BddAbove {x | ∃ u ≤ t, x = X t - X u - (t - u)} := by
  obtain ⟨B, hB⟩ := htame
  let N : ℕ := ⌈max (-t) 0⌉₊
  refine ⟨max (X t - X (-(N : ℝ))) (X t - X 0 - t + (B : ℝ) + 1), ?_⟩
  rintro x ⟨u, hut, rfl⟩
  by_cases hu : -(N : ℝ) ≤ u
  · have hXu : X (-(N : ℝ)) ≤ X u := hmono hu
    exact le_trans (by linarith) (le_max_left _ _)
  · push Not at hu
    have hu0 : u ≤ 0 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    let n : ℕ := ⌈-u⌉₊
    have hn1 : -u ≤ (n : ℝ) := Nat.le_ceil (-u)
    have hn2 : (n : ℝ) < -u + 1 := Nat.ceil_lt_add_one (neg_nonneg.mpr hu0)
    have hXn : X (-(n : ℝ)) ≤ X u := hmono (by linarith)
    have hBn := hB n
    exact le_trans (by linarith) (le_max_right _ _)

theorem tame_sub_sub_le_backlogM {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : Tame X) {u t : Time}
    (hut : u ≤ t) : X t - X u - (t - u) ≤ backlogM X t := by
  rw [← mix_backlog_eq_backlogM hmono hright t]
  exact le_csSup (tame_bddAbove_backlog_set hmono htame t) ⟨u, hut, rfl⟩

/-- **Deterministic Lindley drain & truncation identity (`backlogM_windowPath_eq_backlog`):**
for any monotone right-continuous tame path `X` and `a ≤ s ≤ t ≤ b`, if
`backlogM X a + (X s - X a) ≤ s - a`, then `backlogM (windowPath X a b) t = backlog X t` for
every `t ∈ [s, b]`. -/
theorem backlogM_windowPath_eq_backlog {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : Tame X)
    {a s t b : Time} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hdrain : backlogM X a + (X s - X a) ≤ s - a) :
    backlogM (windowPath X a b) t = GenerativeWorld.backlog X t := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  let Y := windowPath X a b
  have hYmono : Monotone Y := windowPath_monotone hmono a b
  have hYright : ∀ u, ContinuousWithinAt Y (Set.Ici u) u := windowPath_rightContinuous hright hab
  rw [← mix_backlog_eq_backlogM hYmono hYright t]
  have hbddY : BddAbove {x | ∃ u ≤ t, x = Y t - Y u - (t - u)} := by
    refine ⟨X t - X a, ?_⟩
    rintro x ⟨u, hut, rfl⟩
    have hYt : Y t = X t - X a := windowPath_apply_of_mem ⟨has.trans hst, htb⟩
    have hYu : 0 ≤ Y u := by
      have h0 : Y a = 0 := windowPath_apply_of_le hab le_rfl
      rcases le_total a u with hau | hua
      · exact h0 ▸ hYmono hau
      · show 0 ≤ windowPath X a b u; rw [windowPath_apply_of_le hab hua]
    linarith
  have hbddX := tame_bddAbove_backlog_set hmono htame t
  unfold GenerativeWorld.backlog
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, t, le_rfl, by simp⟩ ?_
    rintro x ⟨u, hut, rfl⟩
    have hYt : Y t = X t - X a := windowPath_apply_of_mem ⟨has.trans hst, htb⟩
    rcases le_total a u with hau | hua
    · have hYu : Y u = X u - X a := windowPath_apply_of_mem ⟨hau, hut.trans htb⟩
      exact le_csSup hbddX ⟨u, hut, by rw [hYt, hYu]; ring⟩
    · have hYu : Y u = 0 := windowPath_apply_of_le hab hua
      have hXa : X t - X a - (t - a) ≤ sSup {x | ∃ v ≤ t, x = X t - X v - (t - v)} :=
        le_csSup hbddX ⟨a, has.trans hst, rfl⟩
      linarith
  · refine csSup_le ⟨0, t, le_rfl, by simp⟩ ?_
    rintro x ⟨u, hut, rfl⟩
    have hYt : Y t = X t - X a := windowPath_apply_of_mem ⟨has.trans hst, htb⟩
    rcases le_total a u with hau | hua
    · have hYu : Y u = X u - X a := windowPath_apply_of_mem ⟨hau, hut.trans htb⟩
      exact le_csSup hbddY ⟨u, hut, by rw [hYt, hYu]; ring⟩
    · have hYs : Y s = X s - X a := windowPath_apply_of_mem ⟨has, hst.trans htb⟩
      have hsupS : Y t - Y s - (t - s) ≤ sSup {x | ∃ v ≤ t, x = Y t - Y v - (t - v)} :=
        le_csSup hbddY ⟨s, hst, rfl⟩
      have huB := tame_sub_sub_le_backlogM hmono hright htame hua
      linarith

theorem backlogM_windowPath_nonneg {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {a b : Time} (hab : a ≤ b) (t : Time) :
    0 ≤ backlogM (windowPath X a b) t :=
  backlogM_nonneg (windowPath_rightContinuous hright hab) t

/-! ### 1.2 Independent increments across non-overlapping windows -/

/-- Regrouping a mutually independent family indexed by `Σ i, κ i` into mutually independent blocks
`i ↦ (j ↦ X i j)`. -/
theorem iIndepFun_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Countable ι] {κ : ι → Type*} [∀ i, Countable (κ i)]
    {β : Type*} [MeasurableSpace β] {X : (i : ι) → κ i → Ω → β}
    (hX : ∀ i j, AEMeasurable (X i j) P)
    (h : iIndepFun (fun p : (Σ i, κ i) => X p.1 p.2) P) :
    iIndepFun (fun (i : ι) ω (j : κ i) => X i j ω) P := by
  have _ : ∀ i j, IsProbabilityMeasure (P.map (X i j)) := fun i j =>
    (Measure.isProbabilityMeasure_map_iff (hX i j)).mpr inferInstance
  have hblock : ∀ i, AEMeasurable (fun ω (j : κ i) => X i j ω) P := fun i =>
    aemeasurable_pi_iff.mpr (hX i)
  have hpairs : AEMeasurable (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) P :=
    aemeasurable_pi_iff.mpr fun p => hX p.1 p.2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hblock]
  have hlaw := (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun p : (Σ i, κ i) => hX p.1 p.2)).mp h
  have hcurry : (fun ω (i : ι) (j : κ i) => X i j ω)
      = (MeasurableEquiv.piCurry (fun _ _ => β)) ∘ (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) := rfl
  have hin : ∀ i, P.map (fun ω (j : κ i) => X i j ω)
      = Measure.infinitePi fun j => P.map (X i j) := fun i =>
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (hX i)).mp
      (h.precomp (g := fun j : κ i => (⟨i, j⟩ : Σ i, κ i)) sigma_mk_injective)
  rw [hcurry, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.piCurry (fun _ _ => β)).measurable.aemeasurable hpairs, hlaw,
    Measure.infinitePi_map_piCurry (X := fun _ _ => β) (fun i j => P.map (X i j))]
  simp only [hin]

private def sortedPts (T : Finset ℝ) (l : ℕ) : ℝ :=
  if h : l < (insert 0 T).card then (insert 0 T).orderEmbOfFin rfl ⟨l, h⟩
  else (insert 0 T).max' (Finset.insert_nonempty 0 T)

private theorem sortedPts_monotone (T : Finset ℝ) : Monotone (sortedPts T) := by
  intro i j hij; unfold sortedPts
  split_ifs with h1 h2 h2
  · exact ((insert 0 T).orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hij)
  · exact Finset.le_max' _ _ (Finset.orderEmbOfFin_mem _ rfl ⟨i, h1⟩)
  · omega
  · exact le_rfl

private def ptIdx (T : Finset ℝ) (x : ℝ) : ℕ := by
  classical
  exact if h : x ∈ insert 0 T then (((insert 0 T).orderIsoOfFin rfl).symm ⟨x, h⟩).val else 0

private theorem sortedPts_ptIdx {T : Finset ℝ} {x : ℝ} (hx : x ∈ insert 0 T) :
    sortedPts T (ptIdx T x) = x := by
  classical
  unfold ptIdx sortedPts; rw [dite_eq_left hx]
  have hlt := (((insert 0 T).orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt
  rw [dite_eq_left hlt]
  have heq :
      (insert 0 T).orderEmbOfFin rfl ⟨(((insert 0 T).orderIsoOfFin rfl).symm ⟨x, hx⟩).val, hlt⟩
      = ((insert 0 T).orderIsoOfFin rfl (((insert 0 T).orderIsoOfFin rfl).symm ⟨x, hx⟩)).val := rfl
  rw [heq, OrderIso.apply_symm_apply]

private theorem ptIdx_mono {T : Finset ℝ} {x y : ℝ} (hx : x ∈ insert 0 T) (hy : y ∈ insert 0 T)
    (hxy : x ≤ y) : ptIdx T x ≤ ptIdx T y := by
  by_contra hlt
  have h1 := sortedPts_monotone T (le_of_lt (not_le.mp hlt))
  rw [sortedPts_ptIdx hx, sortedPts_ptIdx hy] at h1
  have hxy' : x = y := le_antisymm hxy h1; subst hxy'; exact lt_irrefl _ (not_le.mp hlt)

private theorem sub_eq_sum_sortedPts {T : Finset ℝ} (g : ℝ → ℝ) {x y : ℝ}
    (hx : x ∈ insert 0 T) (hy : y ∈ insert 0 T) (hxy : x ≤ y) :
    g y - g x = ∑ l ∈ Finset.Ico (ptIdx T x) (ptIdx T y),
      (g (sortedPts T (l + 1)) - g (sortedPts T l)) := by
  rw [Finset.sum_Ico_eq_sub _ (ptIdx_mono hx hy hxy),
    Finset.sum_range_sub (fun l => g (sortedPts T l)),
    Finset.sum_range_sub (fun l => g (sortedPts T l)),
    sortedPts_ptIdx hx, sortedPts_ptIdx hy]
  ring

/-- **Independent increments across non-overlapping ordered windows (`iIndepFun_windowPath`):**
given an `EpisodeProcess` and non-overlapping windows `[a k, b k]` ordered by an injective
`code : ι → ℕ` (`code k < code k' → b k ≤ a k'`), the full truncated paths
`k ↦ windowPath (X ω) (a k) (b k)` are mutually independent (`iIndepFun`). -/
theorem iIndepFun_windowPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    (hX : EpisodeProcess rate μ X P) {ι : Type*} (code : ι → ℕ)
    (hcode : Function.Injective code) {a b : ι → Time}
    (hab : ∀ k, a k ≤ b k) (hord : ∀ k k', code k < code k' → b k ≤ a k') :
    iIndepFun (fun (k : ι) ω => windowPath (X ω) (a k) (b k)) P := by
  classical
  have hVm : ∀ (k : ι) (u : Time), AEMeasurable (fun ω => windowPath (X ω) (a k) (b k) u) P :=
    fun k u => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  refine iIndepFun.iIndepFun_process₀ hVm fun I J => ?_
  let clamp : ι → Time → Time := fun k u => min (max (a k) u) (b k)
  have hclamp : ∀ k u, a k ≤ clamp k u ∧ clamp k u ≤ b k := fun k u =>
    ⟨le_min (le_max_left _ _) (hab k), min_le_right _ _⟩
  let T : Finset ℝ :=
    I.attach.biUnion fun k => insert (a k) (insert (b k) ((J k).image (clamp k)))
  have hmemT : ∀ (k : I) x, x = a k ∨ x = b k ∨ x ∈ (J k).image (clamp k) → x ∈ insert 0 T := by
    intro k x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_attach _ _, ?_⟩)
    rcases hx with rfl | rfl | hx'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx')
  have haT : ∀ k : I, a k ∈ insert 0 T := fun k => hmemT k _ (Or.inl rfl)
  have hbT : ∀ k : I, b k ∈ insert 0 T := fun k => hmemT k _ (Or.inr (Or.inl rfl))
  have hcT : ∀ (k : I) (u : J k), clamp k u ∈ insert 0 T := fun k u =>
    hmemT k _ (Or.inr (Or.inr (Finset.mem_image_of_mem _ u.2)))
  let G : I → Finset ℕ := fun k => Finset.Ico (ptIdx T (a k)) (ptIdx T (b k))
  have hGdisj : ∀ k k' : I, k ≠ k' → Disjoint (G k) (G k') := by
    intro k k' hne
    have hcne : code k.1 ≠ code k'.1 := fun h => hne (Subtype.ext (hcode h))
    rw [Finset.disjoint_left]; intro l hl hl'
    simp only [G, Finset.mem_Ico] at hl hl'
    rcases lt_or_gt_of_ne hcne with hlt | hlt
    · have := ptIdx_mono (hbT k) (haT k') (hord k k' hlt); omega
    · have := ptIdx_mono (hbT k') (haT k) (hord k' k hlt); omega
  let Δ : ℕ → Ω → ℝ := fun l ω => X ω (sortedPts T (l + 1)) - X ω (sortedPts T l)
  have hΔ : iIndepFun Δ P := hX.increments.nat (sortedPts_monotone T)
  have hΔm : ∀ l, AEMeasurable (Δ l) P := fun l =>
    (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  have hpairs : iIndepFun (fun p : (Σ k : I, {l // l ∈ G k}) => Δ (p.2 : ℕ)) P := by
    refine hΔ.precomp (g := fun p : (Σ k : I, {l // l ∈ G k}) => (p.2 : ℕ)) ?_
    rintro ⟨k, l⟩ ⟨k', l'⟩ h; dsimp only at h
    have hk : k = k' := by
      by_contra hne; exact Finset.disjoint_left.mp (hGdisj k k' hne) l.2 (h ▸ l'.2)
    subst hk; cases Subtype.ext h; rfl
  have hblocks := iIndepFun_blocks (X := fun (k : I) (l : {l // l ∈ G k}) => Δ (l : ℕ))
    (fun _ _ => hΔm _) hpairs
  let ψ : (k : I) → ({l // l ∈ G k} → ℝ) → (J k → ℝ) := fun k v u =>
    ∑ l ∈ (G k).attach, if (l : ℕ) < ptIdx T (clamp k u) then v l else 0
  have hψm : ∀ k, Measurable (ψ k) := fun k => measurable_pi_iff.mpr fun _ =>
    Finset.measurable_sum _ fun _ _ => by
      split_ifs; exact measurable_pi_apply _; exact measurable_const
  have hcomp := hblocks.comp ψ hψm
  have heq : (fun (k : I) => ψ k ∘ fun ω (l : {l // l ∈ G k}) => Δ (l : ℕ) ω)
      = fun (k : I) ω (u : J k) => windowPath (X ω) (a k) (b k) u := by
    funext k ω u; have hcu := hclamp k u
    simp only [Function.comp_apply, ψ, windowPath, clamp]
    rw [sub_eq_sum_sortedPts (X ω) (haT k) (hcT k u) hcu.1,
      Finset.sum_attach (G k) (fun l => if l < ptIdx T (clamp k u) then Δ l ω else 0),
      ← Finset.sum_filter]
    congr 1; have hhi := ptIdx_mono (hcT k u) (hbT k) hcu.2
    ext l; simp only [G, Finset.mem_filter, Finset.mem_Ico]; omega
  rwa [heq] at hcomp

/-! ### 1.3 Pairing independent families & injective random indexing of i.i.d. sequences -/

theorem iIndepFun_prodMk_of_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {β γ : ι → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, MeasurableSpace (γ k)]
    {U : (k : ι) → Ω → β k} {V : (k : ι) → Ω → γ k}
    (hU : ∀ k, Measurable (U k)) (hV : ∀ k, Measurable (V k))
    (hUi : iIndepFun U P) (hVi : iIndepFun V P)
    (hUV : IndepFun (fun ω k => U k ω) (fun ω k => V k ω) P) :
    iIndepFun (fun k ω => (U k ω, V k ω)) P := by
  classical
  have hUle : ∀ k, MeasurableSpace.comap (U k) inferInstance
      ≤ MeasurableSpace.comap (fun ω k => U k ω) inferInstance := fun k => by
    have : U k = (fun u : (k : ι) → β k => u k) ∘ fun ω k => U k ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le
  have hVle : ∀ k, MeasurableSpace.comap (V k) inferInstance
      ≤ MeasurableSpace.comap (fun ω k => V k ω) inferInstance := fun k => by
    have : V k = (fun v : (k : ι) → γ k => v k) ∘ fun ω k => V k ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le
  have hUVi := (IndepFun_iff _ _ _).1 hUV
  have hUi' := (iIndepFun_iff_iIndep _ _ _).1 hUi
  have hVi' := (iIndepFun_iff_iIndep _ _ _).1 hVi
  rw [iIndepFun_iff_iIndep]
  let π : ι → Set (Set Ω) := fun k => {s | ∃ A B, MeasurableSet[MeasurableSpace.comap (U k)
      inferInstance] A ∧ MeasurableSet[MeasurableSpace.comap (V k) inferInstance] B ∧ s = A ∩ B}
  refine iIndepSets.iIndep (fun k => ((hU k).prodMk (hV k)).comap_le) π (fun k => ?_)
    (fun k => ?_) ?_
  · rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩ _
    exact ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB',
      by ext ω; simp only [Set.mem_inter_iff]; tauto⟩
  · erw [MeasurableSpace.comap_prodMk]
    refine le_antisymm (sup_le (fun A hA => MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.inter_univ A).symm⟩)
      (fun B hB => MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter B).symm⟩))
      (MeasurableSpace.generateFrom_le fun _ ⟨A, B, hA, hB, hAB⟩ => hAB ▸ MeasurableSet.inter
        (le_sup_left (a := MeasurableSpace.comap (U k) inferInstance)
          (b := MeasurableSpace.comap (V k) inferInstance) A hA)
        (le_sup_right (a := MeasurableSpace.comap (U k) inferInstance)
          (b := MeasurableSpace.comap (V k) inferInstance) B hB))
  · rw [iIndepSets_iff]; intro S g hg
    choose! A B hA hB hAB using hg
    have hinter : (⋂ k ∈ S, g k) = (⋂ k ∈ S, A k) ∩ ⋂ k ∈ S, B k := by
      ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun k hk => ((hAB k hk) ▸ h k hk).1, fun k hk => ((hAB k hk) ▸ h k hk).2⟩,
        fun ⟨h1, h2⟩ k hk => by rw [hAB k hk]; exact ⟨h1 k hk, h2 k hk⟩⟩
    have hAm : MeasurableSet[MeasurableSpace.comap (fun ω k => U k ω) inferInstance]
        (⋂ k ∈ S, A k) := Finset.measurableSet_biInter S fun k hk => hUle k _ (hA k hk)
    have hBm : MeasurableSet[MeasurableSpace.comap (fun ω k => V k ω) inferInstance]
        (⋂ k ∈ S, B k) := Finset.measurableSet_biInter S fun k hk => hVle k _ (hB k hk)
    rw [hinter, hUVi _ _ hAm hBm, hUi'.meas_biInter hA, hVi'.meas_biInter hB,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k hk => by
      rw [hAB k hk, hUVi _ _ (hUle k _ (hA k hk)) (hVle k _ (hB k hk))]

theorem iIndepFun_prodMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Countable ι] {β γ : ι → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, MeasurableSpace (γ k)]
    {U : (k : ι) → Ω → β k} {V : (k : ι) → Ω → γ k}
    (hU : ∀ k, AEMeasurable (U k) P) (hV : ∀ k, AEMeasurable (V k) P)
    (hUi : iIndepFun U P) (hVi : iIndepFun V P)
    (hUV : IndepFun (fun ω k => U k ω) (fun ω k => V k ω) P) :
    iIndepFun (fun k ω => (U k ω, V k ω)) P := by
  let U' : (k : ι) → Ω → β k := fun k => (hU k).mk (U k)
  let V' : (k : ι) → Ω → γ k := fun k => (hV k).mk (V k)
  have hUe : ∀ k, U k =ᵐ[P] U' k := fun k => (hU k).ae_eq_mk
  have hVe : ∀ k, V k =ᵐ[P] V' k := fun k => (hV k).ae_eq_mk
  have hUfam : (fun ω k => U k ω) =ᵐ[P] fun ω k => U' k ω := by
    filter_upwards [ae_all_iff.2 hUe] with ω hω; exact funext hω
  have hVfam : (fun ω k => V k ω) =ᵐ[P] fun ω k => V' k ω := by
    filter_upwards [ae_all_iff.2 hVe] with ω hω; exact funext hω
  refine (iIndepFun_prodMk_of_measurable (fun k => (hU k).measurable_mk)
    (fun k => (hV k).measurable_mk) (hUi.congr hUe) (hVi.congr hVe)
    (hUV.congr hUfam hVfam)).congr fun k => ?_
  filter_upwards [hUe k, hVe k] with ω h1 h2; exact Prod.ext h1.symm h2.symm

private theorem measure_inter_cylinder_eval_injIndex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι κ β : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable κ] [MeasurableSpace κ] [MeasurableSpace β]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → β} {K : Ω → κ → ι}
    (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P)
    (hY : AEMeasurable Y P) (hK : AEMeasurable K P)
    (hind : IndepFun (fun ω => (Y ω, K ω)) X P) (hinj : ∀ ω, Function.Injective (K ω))
    {A : Set β} (hA : MeasurableSet A) (s : Finset κ) {S : Set ((k : s) → ℝ)}
    (hS : MeasurableSet S) :
    P ((fun ω k => X ω (K ω k)) ⁻¹' cylinder s S ∩ Y ⁻¹' A)
      = P (Y ⁻¹' A) * (Measure.pi fun _ : s => μ) S := by
  classical
  have hXm := hX.aemeasurable
  have hYA : NullMeasurableSet (Y ⁻¹' A) P := hY.nullMeasurable hA
  let E : (s → ι) → Set Ω := fun v => (fun ω (k : s) => K ω k) ⁻¹' {v}
  have hEm : ∀ v, NullMeasurableSet (E v) P := fun v =>
    (aemeasurable_pi_iff.mpr fun k : s => (measurable_pi_apply (k : κ)).comp_aemeasurable hK)
      |>.nullMeasurable (measurableSet_singleton v)
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun v w hvw =>
    Set.disjoint_left.mpr fun ω hv hw => hvw ((Set.mem_singleton_iff.mp hv).symm.trans
      (Set.mem_singleton_iff.mp hw))
  have hcover : (⋃ v, E v) = Set.univ := Set.eq_univ_of_forall fun ω =>
    Set.mem_iUnion.mpr ⟨fun k : s => K ω k, rfl⟩
  let F : (s → ι) → Set (ι → ℝ) := fun v => (fun x : ι → ℝ => fun k : s => x (v k)) ⁻¹' S
  have hFm : ∀ v, MeasurableSet (F v) := fun v =>
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hS
  have hset : (fun ω k => X ω (K ω k)) ⁻¹' cylinder s S ∩ Y ⁻¹' A
      = ⋃ v, (E v ∩ Y ⁻¹' A) ∩ X ⁻¹' F v := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, E, F,
      Set.mem_singleton_iff, mem_cylinder]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun k : s => K ω k, ⟨rfl, h2⟩, h1⟩,
      fun ⟨_, ⟨rfl, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hterm : ∀ v, P ((E v ∩ Y ⁻¹' A) ∩ X ⁻¹' F v)
      = P (E v ∩ Y ⁻¹' A) * (Measure.pi fun _ : s => μ) S := fun v => by
    by_cases hv : Function.Injective v
    · have hGm : MeasurableSet {g : κ → ι | ∀ k : s, g k = v k} := by
        rw [show {g : κ → ι | ∀ k : s, g k = v k} = ⋂ k : s, (fun g : κ → ι => g k) ⁻¹' {v k}
          by ext g; simp]
        exact MeasurableSet.iInter fun k => measurable_pi_apply _ (measurableSet_singleton _)
      have hEpre : E v ∩ Y ⁻¹' A
          = (fun ω => (Y ω, K ω)) ⁻¹' (A ×ˢ {g : κ → ι | ∀ k : s, g k = v k}) := by
        ext ω; simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_prod, Set.mem_ofPred_eq, funext_iff]; tauto
      rw [hEpre, hind.measure_inter_preimage_eq_mul _ _ (hA.prod hGm) (hFm v)]
      congr 1
      rw [← Measure.map_apply_of_aemeasurable hXm (hFm v), hX.map_eq,
        ← Measure.map_apply (f := fun x : ι → ℝ => fun k : s => x (v k))
          (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hS,
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) (f := v) hv,
        Measure.infinitePi_eq_pi]
    · have hempty : E v = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hv fun a b hab =>
        Subtype.ext (hinj ω (by
          have ha : K ω a = v a := congrFun (Set.mem_singleton_iff.mp hω) a
          have hb : K ω b = v b := congrFun (Set.mem_singleton_iff.mp hω) b
          rw [ha, hb, hab]))
      rw [hempty, Set.empty_inter, Set.empty_inter, measure_empty, zero_mul]
  have hpair : Pairwise (Function.onFun Disjoint fun v => E v ∩ Y ⁻¹' A) :=
    hdisj.mono fun _ _ h => h.mono Set.inter_subset_left Set.inter_subset_left
  rw [hset, measure_iUnion₀ ((hpair.mono fun _ _ h => h.mono Set.inter_subset_left
      Set.inter_subset_left).mono fun _ _ h => h.aedisjoint)
    (fun v => ((hEm v).inter hYA).inter (hXm.nullMeasurable (hFm v)))]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hpair.mono fun _ _ h => h.aedisjoint)
    (fun v => (hEm v).inter hYA), ← Set.iUnion_inter, hcover, Set.univ_inter]

private theorem measurable_eval_index {ι κ : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    Measurable fun p : (ι → ℝ) × (κ → ι) => fun k => p.1 (p.2 k) :=
  measurable_pi_iff.mpr fun k =>
    (measurable_from_prod_countable_left (f := fun q : (ι → ℝ) × ι => q.1 q.2)
      fun i => measurable_pi_apply i).comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

theorem hasLaw_eval_injIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable κ] [MeasurableSpace κ]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : Ω → κ → ι}
    (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P) (hK : AEMeasurable K P)
    (hind : IndepFun K X P) (hinj : ∀ ω, Function.Injective (K ω)) :
    HasLaw (fun ω k => X ω (K ω k)) (Measure.infinitePi fun _ : κ => μ) P := by
  have hZ : AEMeasurable (fun ω k => X ω (K ω k)) P :=
    measurable_eval_index.comp_aemeasurable (hX.aemeasurable.prodMk hK)
  refine ⟨hZ, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpi : Set.pi (s : Set κ) t = cylinder s (Set.univ.pi fun k : s => t k) := by
    ext x; simp [mem_cylinder]
  have hind' : IndepFun (fun ω => ((), K ω)) X P :=
    hind.comp (measurable_const.prodMk measurable_id) measurable_id
  have h := measure_inter_cylinder_eval_injIndex hX aemeasurable_const hK hind' hinj
    MeasurableSet.univ s (MeasurableSet.univ_pi fun k => ht k)
  rw [Set.preimage_univ, Set.inter_univ, measure_univ, one_mul, Measure.pi_pi] at h
  rw [Measure.map_apply_of_aemeasurable hZ (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    hpi, h, Finset.prod_coe_sort s (fun k => μ (t k))]

theorem indepFun_eval_injIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ β : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable κ] [MeasurableSpace κ] [MeasurableSpace β]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → β} {K : Ω → κ → ι}
    (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P)
    (hY : AEMeasurable Y P) (hK : AEMeasurable K P)
    (hind : IndepFun (fun ω => (Y ω, K ω)) X P) (hinj : ∀ ω, Function.Injective (K ω)) :
    IndepFun Y (fun ω k => X ω (K ω k)) P := by
  have hZ : AEMeasurable (fun ω k => X ω (K ω k)) P :=
    measurable_eval_index.comp_aemeasurable (hX.aemeasurable.prodMk hK)
  have hlaw := hasLaw_eval_injIndex hX hK (hind.comp measurable_snd measurable_id) hinj
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A C hA hC
  have hYA : NullMeasurableSet (Y ⁻¹' A) P := hY.nullMeasurable hA
  have hmeas : (P.restrict (Y ⁻¹' A)).map (fun ω k => X ω (K ω k))
      = P (Y ⁻¹' A) • P.map (fun ω k => X ω (K ω k)) := by
    refine ext_of_generate_finite (measurableCylinders fun _ : κ => ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro C' hC'
      obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C').1 hC'
      rw [Measure.map_apply_of_aemeasurable hZ.restrict hS.cylinder, Measure.restrict_apply₀' hYA,
        measure_inter_cylinder_eval_injIndex hX hY hK hind hinj hA s hS,
        smul_apply, smul_eq_mul, hlaw.map_eq, cylinder,
        ← Measure.map_apply (Finset.measurable_restrict _) hS, Measure.infinitePi_map_restrict]
    · rw [Measure.map_apply_of_aemeasurable hZ.restrict MeasurableSet.univ,
        Measure.restrict_apply₀' hYA, Set.preimage_univ, Set.univ_inter, smul_apply, smul_eq_mul,
        Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ, measure_univ,
        mul_one]
  have h := congrArg (fun ν : Measure (κ → ℝ) => ν C) hmeas
  rw [Measure.map_apply_of_aemeasurable hZ.restrict hC, Measure.restrict_apply₀' hYA, smul_apply,
    smul_eq_mul, Measure.map_apply_of_aemeasurable hZ hC] at h
  rwa [Set.inter_comm]

/-! ### 1.4 Window-local redrawn jitter (`windowLevelIdx`, `localLevel`, `localRedrawnM`) -/

/-- Random index into a redrawn jitter level sequence `ℤ → ℝ` for window `k` (`[a, b]`) and jump
slot `m : ℕ`. -/
def windowLevelIdx (C : Time → ℝ) (a b : Time) (k m : ℕ) : ℤ :=
  if (m : ℤ) < ⌊C b⌋ - ⌊C a⌋ then ⌊C a⌋ + 1 + (m : ℤ) else -((Nat.pair k m : ℤ) + 1)

theorem measurable_windowLevelIdx (a b : Time) (k m : ℕ) :
    Measurable fun C : Time → ℝ => windowLevelIdx C a b k m := by
  unfold windowLevelIdx
  have h1 : Measurable fun C : Time → ℝ => ⌊C a⌋ :=
    Int.measurable_floor.comp (measurable_pi_apply a)
  have h2 : Measurable fun C : Time → ℝ => ⌊C b⌋ :=
    Int.measurable_floor.comp (measurable_pi_apply b)
  exact Measurable.ite (measurableSet_lt measurable_const (h2.sub h1))
    ((h1.add measurable_const).add measurable_const) measurable_const

theorem windowLevelIdx_injective {C : Time → ℝ} (hmono : Monotone C) (hzero : C 0 = 0)
    {ι : Type*} (code : ι → ℕ) (hcode : Function.Injective code) {a b : ι → Time}
    (ha0 : ∀ k, 0 ≤ a k) (hord : ∀ k k', code k < code k' → b k ≤ a k') :
    Function.Injective fun p : ι × ℕ => windowLevelIdx C (a p.1) (b p.1) (code p.1) p.2 := by
  have hfl0 : ∀ k, (0 : ℤ) ≤ ⌊C (a k)⌋ := fun k =>
    Int.le_floor.mpr (by simpa [hzero] using hmono (ha0 k))
  rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ heq
  dsimp only at heq; unfold windowLevelIdx at heq
  split_ifs at heq with h1 h2 h2
  · have hpos1 := hfl0 k₁; have hpos2 := hfl0 k₂
    have hk : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (hcode h)) with hlt | hlt
      · have := Int.floor_mono (hmono (hord k₁ k₂ hlt)); omega
      · have := Int.floor_mono (hmono (hord k₂ k₁ hlt)); omega
    subst hk; exact Prod.ext rfl (by omega)
  · have := hfl0 k₁; omega
  · have := hfl0 k₂; omega
  · have hpair : Nat.pair (code k₁) m₁ = Nat.pair (code k₂) m₂ := by omega
    have h12 := congrArg Nat.unpair hpair
    rw [Nat.unpair_pair, Nat.unpair_pair] at h12
    exact Prod.ext (hcode (Prod.ext_iff.mp h12).1) (Prod.ext_iff.mp h12).2

/-- Window-local jitter-level sequence for window `k` (`[a, b]`). -/
def localLevel (C : Time → ℝ) (L : ℤ → ℝ) (a b : Time) (k m : ℕ) : ℝ :=
  L (windowLevelIdx C a b k m)

/-- Measurable window-local redrawn jitter evaluation. -/
def localRedrawnM (wC : Time → ℝ) (wL : ℕ → ℝ) (τ : Time) : ℝ :=
  wL (⌊valueAfter wC τ⌋ - 1).toNat

theorem measurable_localRedrawnM_comp {α : Type*} [MeasurableSpace α]
    {wC : α → Time → ℝ} {wL : α → ℕ → ℝ} {τ : α → Time}
    (hwC : Measurable wC) (hwL : Measurable wL) (hτ : Measurable τ) :
    Measurable fun x => localRedrawnM (wC x) (wL x) (τ x) := by
  have hev : Measurable fun q : (ℕ → ℝ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun m => measurable_pi_apply m
  have hidx : Measurable fun x => (⌊valueAfter (wC x) (τ x)⌋ - 1).toNat :=
    (Measurable.of_discrete (f := fun z : ℤ => (z - 1).toNat)).comp
      (Int.measurable_floor.comp (mix_measurable_valueAfter_comp hwC hτ))
  exact hev.comp (hwL.prodMk hidx)

/-- **Deterministic agreement of `localRedrawnM` with `StreamingWorld.redrawn`.** -/
theorem localRedrawnM_eq_redrawn {C : Time → ℝ} {L : ℤ → ℝ} (hmono : Monotone C)
    (hright : ∀ t, ContinuousWithinAt C (Set.Ici t) t) {a s τ b : Time}
    (has : a ≤ s) (hsτ : s ≤ τ) (hτb : τ ≤ b) (hint : ∃ z : ℤ, C a = (z : ℝ))
    (hjump : 1 ≤ C s - C a) (k : ℕ) :
    localRedrawnM (windowPath C a b) (localLevel C L a b k) τ = redrawn C L τ := by
  obtain ⟨z, hz⟩ := hint
  have hab : a ≤ b := has.trans (hsτ.trans hτb)
  have hval : valueAfter (windowPath C a b) τ = C τ - C a := by
    rw [valueAfter_eq (windowPath_rightContinuous hright hab τ),
      windowPath_apply_of_mem ⟨has.trans hsτ, hτb⟩]
  have hfl_a : ⌊C a⌋ = z := by rw [hz, Int.floor_intCast]
  have hfl_τ : ⌊C τ - C a⌋ = ⌊C τ⌋ - z := by
    have : C τ - C a = C τ + ((-z : ℤ) : ℝ) := by rw [hz]; push_cast; ring
    rw [this, Int.floor_add_intCast]; ring
  have hfl_b : ⌊C b - C a⌋ = ⌊C b⌋ - z := by
    have : C b - C a = C b + ((-z : ℤ) : ℝ) := by rw [hz]; push_cast; ring
    rw [this, Int.floor_add_intCast]; ring
  have h1 : (1 : ℤ) ≤ ⌊C τ - C a⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [hmono hsτ])
  have h2 : ⌊C τ - C a⌋ ≤ ⌊C b - C a⌋ :=
    Int.floor_mono (sub_le_sub_right (hmono hτb) (C a))
  unfold localRedrawnM localLevel windowLevelIdx redrawn
  rw [hval, hfl_a]
  have hto : (((⌊C τ - C a⌋ - 1).toNat : ℕ) : ℤ) = ⌊C τ - C a⌋ - 1 :=
    Int.toNat_of_nonneg (by omega)
  have hlt : (((⌊C τ - C a⌋ - 1).toNat : ℕ) : ℤ) < ⌊C b⌋ - z := by omega
  rw [ite_eq_left hlt, hto]
  congr 1; omega

theorem localRedrawnM_nonneg {wC : Time → ℝ} {wL : ℕ → ℝ} (hwL : ∀ m, 0 ≤ wL m) (τ : Time) :
    0 ≤ localRedrawnM wC wL τ := hwL _

theorem indepFun_and_iIndepFun_localLevel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι β : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSpace β]
    {rate : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    {Y : Ω → β} (hC : EpisodeProcess rate (Measure.dirac 1) C P) (hCm : AEMeasurable C P)
    (hL : HasLaw L (Measure.infinitePi fun _ : ℤ => μ) P) (hYm : AEMeasurable Y P)
    (hind : IndepFun (fun ω => (Y ω, C ω)) L P)
    (code : ι → ℕ) (hcode : Function.Injective code) {a b : ι → Time}
    (ha0 : ∀ k, 0 ≤ a k) (hord : ∀ k k', code k < code k' → b k ≤ a k') :
    IndepFun Y (fun ω k => localLevel (C ω) (L ω) (a k) (b k) (code k)) P
      ∧ iIndepFun (fun k ω => localLevel (C ω) (L ω) (a k) (b k) (code k)) P := by
  let K : (Time → ℝ) → (ι × ℕ) → ℤ := fun c p => windowLevelIdx c (a p.1) (b p.1) (code p.1) p.2
  have hKm : Measurable K := measurable_pi_iff.mpr fun p =>
    measurable_windowLevelIdx (a p.1) (b p.1) (code p.1) p.2
  have hinj : ∀ ω, Function.Injective (K (C ω)) := fun ω =>
    windowLevelIdx_injective (hC.monotone ω) (hC.zero ω) code hcode ha0 hord
  have hindK : IndepFun (fun ω => (Y ω, K (C ω))) L P :=
    hind.comp (measurable_fst.prodMk (hKm.comp measurable_snd)) measurable_id
  have hraw_ind := indepFun_eval_injIndex hL hYm (hKm.comp_aemeasurable hCm) hindK hinj
  have hraw_law := hasLaw_eval_injIndex hL (hKm.comp_aemeasurable hCm)
    (hindK.comp measurable_snd measurable_id) hinj
  let curr : ((ι × ℕ) → ℝ) → (ι → ℕ → ℝ) := fun f k m => f (k, m)
  have hcurr_m : Measurable curr :=
    measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun m => measurable_pi_apply (k, m)
  refine ⟨hraw_ind.comp measurable_id hcurr_m, ?_⟩
  have hraw_iind : iIndepFun (fun p : ι × ℕ => fun ω => L ω (K (C ω) p)) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ι × ℕ => μ)
      (fun p => (measurePreserving_eval_infinitePi (fun _ : ι × ℕ => μ) p).hasLaw.fun_comp hraw_law)
      hraw_law.aemeasurable).mpr hraw_law
  have hsig : iIndepFun (fun p : (Σ _ : ι, ℕ) => fun ω => L ω (K (C ω) (p.1, p.2))) P :=
    hraw_iind.precomp (g := fun p : (Σ _ : ι, ℕ) => (p.1, p.2))
      (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl)
  exact iIndepFun_blocks (X := fun (k : ι) (m : ℕ) ω => L ω (K (C ω) (k, m)))
    (fun k m => (measurable_pi_apply (k, m)).comp_aemeasurable hraw_law.aemeasurable) hsig

/-! ### 1.5 Full 13-component window bundle `LinkWindowData` & exact `iIndepFun` from `Prior` -/

/-- The 13-component window-local data on `[a, b]` for link `(i, j)` and `M_pkt` packets. -/
structure LinkWindowData (M_pkt : ℕ) where
  hostI : Time → ℝ
  hostJ : Time → ℝ
  linkP : Time → ℝ
  outage : Time → ℝ
  medSt : Time → ℝ
  chanSt : Time → ℝ
  stLoss : Time → ℝ
  txC : Time → ℝ
  linkC : Time → ℝ
  rxC : Time → ℝ
  txL : ℕ → ℝ
  linkL : ℕ → ℝ
  rxL : ℕ → ℝ
  pktJit : Fin M_pkt → ℝ
  dropped : Fin M_pkt → Bool

abbrev LinkWindowTuple (M_pkt : ℕ) :=
  (((Time → ℝ) × (Time → ℝ)) × ((Time → ℝ) × (Time → ℝ)))
  × (((Time → ℝ) × (Time → ℝ)) × (Time → ℝ))
  × (((Time → ℝ) × (Time → ℝ)) × (Time → ℝ))
  × (((ℕ → ℝ) × (ℕ → ℝ)) × (ℕ → ℝ))
  × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool))

def LinkWindowData.toTuple {M_pkt : ℕ} (w : LinkWindowData M_pkt) : LinkWindowTuple M_pkt :=
  (((w.hostI, w.hostJ), (w.linkP, w.outage)),
   ((w.medSt, w.chanSt), w.stLoss),
   ((w.txC, w.linkC), w.rxC),
   ((w.txL, w.linkL), w.rxL),
   (w.pktJit, w.dropped))

def LinkWindowData.ofTuple {M_pkt : ℕ} (t : LinkWindowTuple M_pkt) : LinkWindowData M_pkt where
  hostI := t.1.1.1
  hostJ := t.1.1.2
  linkP := t.1.2.1
  outage := t.1.2.2
  medSt := t.2.1.1.1
  chanSt := t.2.1.1.2
  stLoss := t.2.1.2
  txC := t.2.2.1.1.1
  linkC := t.2.2.1.1.2
  rxC := t.2.2.1.2
  txL := t.2.2.2.1.1.1
  linkL := t.2.2.2.1.1.2
  rxL := t.2.2.2.1.2
  pktJit := t.2.2.2.2.1
  dropped := t.2.2.2.2.2

instance (M_pkt : ℕ) : MeasurableSpace (LinkWindowData M_pkt) :=
  MeasurableSpace.comap (LinkWindowData.toTuple (M_pkt := M_pkt)) inferInstance

theorem measurable_linkWindowData_toTuple (M_pkt : ℕ) :
    Measurable (LinkWindowData.toTuple (M_pkt := M_pkt)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_linkWindowData_ofTuple (M_pkt : ℕ) :
    Measurable (LinkWindowData.ofTuple (M_pkt := M_pkt)) :=
  measurable_iff_comap_le.mpr <| by
    change MeasurableSpace.comap LinkWindowData.ofTuple
      (MeasurableSpace.comap LinkWindowData.toTuple inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact le_of_eq MeasurableSpace.comap_id

/-- Extract the window-local data on `[a, b]` for directed link `(i, j)` and `pktSeq` from `d`. -/
def linkWindowData {H : Type} {R M_pkt : ℕ} (d : Draw H R) (i j : H)
    (a b : Time) (pktSeq : Fin M_pkt → ℕ) (k : ℕ) : LinkWindowData M_pkt where
  hostI := windowPath (d.hostPaused i) a b
  hostJ := windowPath (d.hostPaused j) a b
  linkP := windowPath (d.linkPaused i j) a b
  outage := windowPath (d.outage i j) a b
  medSt := windowPath (d.mediumStorm i) a b
  chanSt := windowPath d.channelStorm a b
  stLoss := windowPath (d.stormLoss i j) a b
  txC := windowPath (d.txJitterCount i) a b
  linkC := windowPath (d.jitterCount i j) a b
  rxC := windowPath (d.rxJitterCount j) a b
  txL := localLevel (d.txJitterCount i) (d.txJitterLevel i) a b k
  linkL := localLevel (d.jitterCount i j) (d.jitterLevel i j) a b k
  rxL := localLevel (d.rxJitterCount j) (d.rxJitterLevel j) a b k
  pktJit := fun u => d.pktJitter i j (pktSeq u)
  dropped := fun u => d.dropped i j (pktSeq u)

private theorem iIndepFun_pktJitter_blocks {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) {ι : Type*} [Countable ι] (pktSeq : ι → Fin M_pkt → ℕ)
    (hpkt : Function.Injective fun p : ι × Fin M_pkt => pktSeq p.1 p.2) :
    iIndepFun (fun (k : ι) ω (u : Fin M_pkt) => (D ω).pktJitter i j (pktSeq k u)) P := by
  have _ := hD.prob; have _ := f.pktJitterLaw_prob i j
  have hlaw := hD.pktJitter_law i j
  have hall : iIndepFun (fun q : ℕ => fun ω => (D ω).pktJitter i j q) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ => f.pktJitterLaw i j)
      (fun q => (measurePreserving_eval_infinitePi _ q).hasLaw.fun_comp hlaw)
      hlaw.aemeasurable).mpr hlaw
  have hsig : iIndepFun (fun p : (Σ _ : ι, Fin M_pkt) =>
      fun ω => (D ω).pktJitter i j (pktSeq p.1 p.2)) P :=
    hall.precomp (g := fun p : (Σ _ : ι, Fin M_pkt) => pktSeq p.1 p.2)
      (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (hpkt (a₁ := (a1, b1)) (a₂ := (a2, b2)) h)
        subst h1; subst h2; rfl)
  exact iIndepFun_blocks (X := fun (k : ι) (u : Fin M_pkt) ω => (D ω).pktJitter i j (pktSeq k u))
    (fun k u => (measurable_pi_apply (pktSeq k u)).comp_aemeasurable hlaw.aemeasurable) hsig

private theorem iIndepFun_dropped_blocks {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) {ι : Type*} [Countable ι] (pktSeq : ι → Fin M_pkt → ℕ)
    (hpkt : Function.Injective fun p : ι × Fin M_pkt => pktSeq p.1 p.2) :
    iIndepFun (fun (k : ι) ω (u : Fin M_pkt) => (D ω).dropped i j (pktSeq k u)) P := by
  have _ := hD.prob
  have hdrop : iIndepFun (fun q ω => (D ω).dropped i j q) P :=
    (hD.independent (refOrientation H)).precomp (g := Part.dropped i j) fun _ _ h => by injection h
  have hsig : iIndepFun (fun p : (Σ _ : ι, Fin M_pkt) =>
      fun ω => (D ω).dropped i j (pktSeq p.1 p.2)) P :=
    hdrop.precomp (g := fun p : (Σ _ : ι, Fin M_pkt) => pktSeq p.1 p.2)
      (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (hpkt (a₁ := (a1, b1)) (a₂ := (a2, b2)) h)
        subst h1; subst h2; rfl)
  exact iIndepFun_blocks (X := fun (k : ι) (u : Fin M_pkt) ω => (D ω).dropped i j (pktSeq k u))
    (fun k u => (hD.dropped_law i j (pktSeq k u)).aemeasurable) hsig

private theorem adjoin_part_family {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ι : Type*} [Countable ι] {S : Set (Part H R)} {q : Part H R} (hq : q ∉ S)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : ((p : S) → p.1.Val) → ι → α} {ψ : q.Val → ι → β}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hU : ∀ k, AEMeasurable (fun ω => φ (fun p => (D ω).part (refOrientation H) p.1) k) P)
    (hV : ∀ k, AEMeasurable (fun ω => ψ ((D ω).part (refOrientation H) q) k) P)
    (hUi : iIndepFun (fun k ω => φ (fun p => (D ω).part (refOrientation H) p.1) k) P)
    (hVi : iIndepFun (fun k ω => ψ ((D ω).part (refOrientation H) q) k) P) :
    ∃ (φ' : ((p : (insert q S : Set (Part H R))) → p.1.Val) → ι → α × β),
      Measurable φ'
      ∧ (∀ ω k, φ' (fun p => (D ω).part (refOrientation H) p.1) k
          = (φ (fun p => (D ω).part (refOrientation H) p.1) k,
             ψ ((D ω).part (refOrientation H) q) k))
      ∧ (∀ k, AEMeasurable (fun ω => φ' (fun p => (D ω).part (refOrientation H) p.1) k) P)
      ∧ iIndepFun (fun k ω => φ' (fun p => (D ω).part (refOrientation H) p.1) k) P := by
  have _ := hD.prob
  let o := refOrientation H
  let S' : Set (Part H R) := insert q S
  let φ' : ((p : S') → p.1.Val) → ι → α × β := fun x k =>
    (φ (fun p => x ⟨p.1, Set.mem_insert_of_mem q p.2⟩) k, ψ (x ⟨q, Set.mem_insert q S⟩) k)
  have hres : Measurable fun (x : (p : S') → p.1.Val) (p : S) =>
      x ⟨p.1, Set.mem_insert_of_mem q p.2⟩ :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, Set.mem_insert_of_mem q p.2⟩ : S')
  refine ⟨φ', measurable_pi_iff.mpr fun k =>
      ((measurable_pi_apply k).comp (hφ.comp hres)).prodMk
        ((measurable_pi_apply k).comp (hψ.comp
          (measurable_pi_apply (⟨q, Set.mem_insert q S⟩ : S')))),
    fun _ _ => rfl, fun k => (hU k).prodMk (hV k), ?_⟩
  exact iIndepFun_prodMk hU hV hUi hVi
    (mix_indepFun_parts_of_disjoint hD o (Set.disjoint_singleton_right.mpr hq) hφ
      (hψ.comp (measurable_pi_apply (⟨q, Set.mem_singleton q⟩ : ({q} : Set (Part H R))))))

private theorem adjoin_localLevel {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ι : Type*} [Countable ι] [MeasurableSpace ι] {S : Set (Part H R)} {qL : Part H R}
    (hqL : qL ∉ S) {α : Type*} [MeasurableSpace α]
    {φ : ((p : S) → p.1.Val) → ι → α} (hφ : Measurable φ)
    {projC : ((p : S) → p.1.Val) → Time → ℝ} (hprojCm : Measurable projC)
    {projL : qL.Val → ℤ → ℝ} (hprojLm : Measurable projL)
    {rate : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    (hCeq : ∀ ω, projC (fun p => (D ω).part (refOrientation H) p.1) = C ω)
    (hLeq : ∀ ω, projL ((D ω).part (refOrientation H) qL) = L ω)
    (hEpC : EpisodeProcess rate (Measure.dirac 1) C P) (hCm : AEMeasurable C P)
    (hL : HasLaw L (Measure.infinitePi fun _ : ℤ => μ) P)
    (hU : ∀ k, AEMeasurable (fun ω => φ (fun p => (D ω).part (refOrientation H) p.1) k) P)
    (hUi : iIndepFun (fun k ω => φ (fun p => (D ω).part (refOrientation H) p.1) k) P)
    (code : ι → ℕ) (hcode : Function.Injective code) {a b : ι → Time}
    (ha0 : ∀ k, 0 ≤ a k) (hord : ∀ k k', code k < code k' → b k ≤ a k') :
    ∃ (φ' : ((p : (insert qL S : Set (Part H R))) → p.1.Val) → ι → α × (ℕ → ℝ)),
      Measurable φ'
      ∧ (∀ ω k, φ' (fun p => (D ω).part (refOrientation H) p.1) k
          = (φ (fun p => (D ω).part (refOrientation H) p.1) k,
             localLevel (C ω) (L ω) (a k) (b k) (code k)))
      ∧ (∀ k, AEMeasurable (fun ω => φ' (fun p => (D ω).part (refOrientation H) p.1) k) P)
      ∧ iIndepFun (fun k ω => φ' (fun p => (D ω).part (refOrientation H) p.1) k) P := by
  have _ := hD.prob
  let o := refOrientation H
  let S' : Set (Part H R) := insert qL S
  have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  have hindCL : IndepFun (fun ω => (fun k => φ (fun p => (D ω).part o p.1) k, C ω)) L P :=
    (mix_indepFun_parts_of_disjoint hD o (Set.disjoint_singleton_right.mpr hqL)
      (hφ.prodMk hprojCm)
      (hprojLm.comp (measurable_pi_apply (⟨qL, Set.mem_singleton qL⟩ : ({qL} : Set (Part H R))))))
    |>.congr (ae_of_all _ fun ω => Prod.ext rfl (hCeq ω)) (ae_of_all _ fun ω => hLeq ω)
  obtain ⟨hloc_ind, hloc_iind⟩ := indepFun_and_iIndepFun_localLevel hEpC hCm hL
    (aemeasurable_pi_iff.mpr hU) hindCL code hcode ha0 hord
  have haeL : ∀ k, AEMeasurable (fun ω => localLevel (C ω) (L ω) (a k) (b k) (code k)) P :=
    fun k => aemeasurable_pi_iff.mpr fun m => hev.comp_aemeasurable
      (hL.aemeasurable.prodMk
        ((measurable_windowLevelIdx (a k) (b k) (code k) m).comp_aemeasurable hCm))
  let res : ((p : S') → p.1.Val) → ((p : S) → p.1.Val) :=
    fun x p => x ⟨p.1, Set.mem_insert_of_mem qL p.2⟩
  have hres : Measurable res :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, Set.mem_insert_of_mem qL p.2⟩ : S')
  let φ' : ((p : S') → p.1.Val) → ι → α × (ℕ → ℝ) := fun x k =>
    (φ (res x) k, localLevel (projC (res x)) (projL (x ⟨qL, Set.mem_insert qL S⟩))
      (a k) (b k) (code k))
  have hφ'm : Measurable φ' := measurable_pi_iff.mpr fun k =>
    ((measurable_pi_apply k).comp (hφ.comp hres)).prodMk
      (measurable_pi_iff.mpr fun m => hev.comp
        ((hprojLm.comp (measurable_pi_apply (⟨qL, Set.mem_insert qL S⟩ : S'))).prodMk
          ((measurable_windowLevelIdx (a k) (b k) (code k) m).comp (hprojCm.comp hres))))
  have hφ'eq : ∀ ω k, φ' (fun p => (D ω).part (refOrientation H) p.1) k
      = (φ (fun p => (D ω).part (refOrientation H) p.1) k,
         localLevel (C ω) (L ω) (a k) (b k) (code k)) :=
    fun ω k => by dsimp only [φ', res]; rw [hCeq ω, hLeq ω]
  refine ⟨φ', hφ'm, hφ'eq, fun k => ?_, ?_⟩
  · exact ((hU k).prodMk (haeL k)).congr (ae_of_all _ fun ω => (hφ'eq ω k).symm)
  · exact (iIndepFun_prodMk hU haeL hUi hloc_iind hloc_ind).congr fun k =>
      ae_of_all _ fun ω => (hφ'eq ω k).symm

/-- **Exact `iIndepFun` of the full 13-component window bundle `linkWindowData`** directly from
`StreamingWorld.Prior` (handling both `i ≠ j` and `i = j` and all 7 episode processes including
`Part.channelStorm`). -/
theorem iIndepFun_linkWindowData {H : Type} [DecidableEq H] {R M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i j : H) {ι : Type*} [Countable ι] [MeasurableSpace ι]
    (code : ι → ℕ) (hcode : Function.Injective code) {a b : ι → Time}
    (ha0 : ∀ k, 0 ≤ a k) (hab : ∀ k, a k ≤ b k)
    (hord : ∀ k k', code k < code k' → b k ≤ a k')
    (pktSeq : ι → Fin M_pkt → ℕ)
    (hpkt : Function.Injective fun p : ι × Fin M_pkt => pktSeq p.1 p.2) :
    iIndepFun (fun (k : ι) ω => linkWindowData (D ω) i j (a k) (b k) (pktSeq k) (code k)) P := by
  have _ := hD.prob; have _ := f.txJitterLaw_prob i
  have _ := f.jitterLaw_prob i j; have _ := f.rxJitterLaw_prob j
  let o := refOrientation H
  let S_h : Set (Part H R) := {.hostPaused i, .hostPaused j}
  let φ_h : ((p : S_h) → p.1.Val) → ι → (Time → ℝ) × (Time → ℝ) := fun x k =>
    (windowPath (x ⟨.hostPaused i, by simp [S_h]⟩) (a k) (b k),
     windowPath (x ⟨.hostPaused j, by simp [S_h]⟩) (a k) (b k))
  have hm_win : ∀ k : ι, Measurable (fun x : Time → ℝ => windowPath x (a k) (b k)) :=
    fun k => measurable_windowPath (a k) (b k)
  have hm_win_pi : Measurable (fun (x : Time → ℝ) (k : ι) => windowPath x (a k) (b k)) :=
    measurable_pi_iff.mpr hm_win
  have hφ_h_m : Measurable φ_h := measurable_pi_iff.mpr fun k =>
    ((hm_win k).comp (measurable_pi_apply (⟨.hostPaused i, by simp [S_h]⟩ : S_h))).prodMk
      ((hm_win k).comp (measurable_pi_apply (⟨.hostPaused j, by simp [S_h]⟩ : S_h)))
  have hae_hi : ∀ k, AEMeasurable (fun ω => windowPath ((D ω).hostPaused i) (a k) (b k)) P :=
    fun k => (hm_win k).comp_aemeasurable (hD.hostPaused_law i).aemeasurable_path
  have hae_hj : ∀ k, AEMeasurable (fun ω => windowPath ((D ω).hostPaused j) (a k) (b k)) P :=
    fun k => (hm_win k).comp_aemeasurable (hD.hostPaused_law j).aemeasurable_path
  have hi_h : iIndepFun (fun k ω => φ_h (fun p => (D ω).part o p.1) k) P := by
    by_cases hij : i = j
    · subst hij
      exact (iIndepFun_windowPath (mix_episodeProcess (f.hostPauseRate_nonneg i)
        (hD.hostPaused_law i)) code hcode hab hord).comp (fun _ x => (x, x))
        (fun _ => measurable_id.prodMk measurable_id)
    · have hdisj : Disjoint ({Part.hostPaused (R := R) i} : Set (Part H R)) {.hostPaused j} := by
        rw [Set.disjoint_singleton]; intro h; injection h with h'; exact hij h'
      exact iIndepFun_prodMk hae_hi hae_hj
        (iIndepFun_windowPath (mix_episodeProcess (f.hostPauseRate_nonneg i) (hD.hostPaused_law i))
          code hcode hab hord)
        (iIndepFun_windowPath (mix_episodeProcess (f.hostPauseRate_nonneg j) (hD.hostPaused_law j))
          code hcode hab hord)
        (mix_indepFun_parts_of_disjoint hD o hdisj
          (φ₁ := fun x k => windowPath (x ⟨.hostPaused i, by simp⟩) (a k) (b k))
          (φ₂ := fun x k => windowPath (x ⟨.hostPaused j, by simp⟩) (a k) (b k))
          (measurable_pi_iff.mpr fun k =>
            (hm_win k).comp (measurable_pi_apply
              (⟨.hostPaused i, Set.mem_singleton _⟩ :
                ({Part.hostPaused (R := R) i} : Set (Part H R)))))
          (measurable_pi_iff.mpr fun k =>
            (hm_win k).comp (measurable_pi_apply
              (⟨.hostPaused j, Set.mem_singleton _⟩ :
                ({Part.hostPaused (R := R) j} : Set (Part H R))))))
  have hEpTx := mix_episodeProcess (f.txJitterRate_nonneg i) (hD.txJitterCount_law i)
  have hEpLk := mix_episodeProcess (f.jitterRate_pos i j).le (hD.jitterCount_law i j)
  have hEpRx := mix_episodeProcess (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j)
  obtain ⟨φ1, hφ1m, hφ1eq, hae1, hi1⟩ := adjoin_part_family hD (q := Part.linkPaused i j)
    (by simp [S_h]) hφ_h_m hm_win_pi (fun k => (hae_hi k).prodMk (hae_hj k))
    (fun k => (hm_win k).comp_aemeasurable (hD.linkPaused_law i j).aemeasurable_path) hi_h
    (iIndepFun_windowPath (mix_episodeProcess (f.linkPauseRate_nonneg i j) (hD.linkPaused_law i j))
      code hcode hab hord)
  obtain ⟨φ2, hφ2m, hφ2eq, hae2, hi2⟩ := adjoin_part_family hD (q := Part.outage i j)
    (by simp [S_h]) hφ1m hm_win_pi hae1
    (fun k => (hm_win k).comp_aemeasurable (hD.outage_law i j).aemeasurable_path) hi1
    (iIndepFun_windowPath (mix_episodeProcess (f.outageRate_nonneg i j) (hD.outage_law i j))
      code hcode hab hord)
  obtain ⟨φ3, hφ3m, hφ3eq, hae3, hi3⟩ := adjoin_part_family hD (q := Part.mediumStorm i)
    (by simp [S_h]) hφ2m hm_win_pi hae2
    (fun k => (hm_win k).comp_aemeasurable (hD.mediumStorm_law i).aemeasurable_path) hi2
    (iIndepFun_windowPath (mix_episodeProcess (f.stormRate_nonneg i) (hD.mediumStorm_law i))
      code hcode hab hord)
  obtain ⟨φ4, hφ4m, hφ4eq, hae4, hi4⟩ := adjoin_part_family hD (q := Part.channelStorm)
    (by simp [S_h]) hφ3m hm_win_pi hae3
    (fun k => (hm_win k).comp_aemeasurable hD.channelStorm_law.aemeasurable_path) hi3
    (iIndepFun_windowPath (mix_episodeProcess f.channelStormRate_nonneg hD.channelStorm_law)
      code hcode hab hord)
  obtain ⟨φ5, hφ5m, hφ5eq, hae5, hi5⟩ := adjoin_part_family hD (q := Part.stormLoss i j)
    (by simp [S_h]) hφ4m hm_win_pi hae4
    (fun k => (hm_win k).comp_aemeasurable (hD.stormLoss_law i j).aemeasurable_path) hi4
    (iIndepFun_windowPath (mix_episodeProcess (f.stormLossRate_nonneg i j) (hD.stormLoss_law i j))
      code hcode hab hord)
  obtain ⟨φ6, hφ6m, hφ6eq, hae6, hi6⟩ := adjoin_part_family hD (q := Part.txJitterCount i)
    (by simp [S_h]) hφ5m hm_win_pi hae5
    (fun k => (hm_win k).comp_aemeasurable (hD.txJitterCount_law i).aemeasurable_path) hi5
    (iIndepFun_windowPath hEpTx code hcode hab hord)
  obtain ⟨φ7, hφ7m, hφ7eq, hae7, hi7⟩ := adjoin_part_family hD (q := Part.jitterCount i j)
    (by simp [S_h]) hφ6m hm_win_pi hae6
    (fun k => (hm_win k).comp_aemeasurable (hD.jitterCount_law i j).aemeasurable_path) hi6
    (iIndepFun_windowPath hEpLk code hcode hab hord)
  obtain ⟨φ8, hφ8m, hφ8eq, hae8, hi8⟩ := adjoin_part_family hD (q := Part.rxJitterCount j)
    (by simp [S_h]) hφ7m hm_win_pi hae7
    (fun k => (hm_win k).comp_aemeasurable (hD.rxJitterCount_law j).aemeasurable_path) hi7
    (iIndepFun_windowPath hEpRx code hcode hab hord)
  let ψ_pkt : (ℕ → ℝ) → ι → Fin M_pkt → ℝ := fun g k u => g (pktSeq k u)
  have hψ_pkt_m : Measurable ψ_pkt :=
    measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun u => measurable_pi_apply (pktSeq k u)
  obtain ⟨φ9, hφ9m, hφ9eq, hae9, hi9⟩ := adjoin_part_family hD (q := Part.pktJitter i j)
    (by simp [S_h]) hφ8m hψ_pkt_m hae8
    (fun k => aemeasurable_pi_iff.mpr fun u =>
      (measurable_pi_apply (pktSeq k u)).comp_aemeasurable (hD.pktJitter_law i j).aemeasurable) hi8
    (iIndepFun_pktJitter_blocks hD i j pktSeq hpkt)
  let S_base : Set (Part H R) :=
    insert (.pktJitter i j) (insert (.rxJitterCount j) (insert (.jitterCount i j)
      (insert (.txJitterCount i) (insert (.stormLoss i j) (insert .channelStorm
        (insert (.mediumStorm i) (insert (.outage i j) (insert (.linkPaused i j) S_h))))))))
  have hdisj_drop : Disjoint S_base (mixDropParts (R := R) i j) := by
    rw [Set.disjoint_left]; rintro p hp ⟨q, rfl⟩; simp [S_base, S_h] at hp
  let φ_drop : ((p : mixDropParts (R := R) i j) → p.1.Val) → ι → Fin M_pkt → Bool :=
    fun x k u => x ⟨.dropped i j (pktSeq k u), ⟨pktSeq k u, rfl⟩⟩
  have hφ_drop_m : Measurable φ_drop := measurable_pi_iff.mpr fun k =>
    measurable_pi_iff.mpr fun u =>
      measurable_pi_apply (⟨.dropped i j (pktSeq k u), ⟨pktSeq k u, rfl⟩⟩ : mixDropParts i j)
  have hae_drop : ∀ k, AEMeasurable (fun ω (u : Fin M_pkt) => (D ω).dropped i j (pktSeq k u)) P :=
    fun k => aemeasurable_pi_iff.mpr fun u => (hD.dropped_law i j (pktSeq k u)).aemeasurable
  let S_B : Set (Part H R) := S_base ∪ mixDropParts (R := R) i j
  let φB : ((p : S_B) → p.1.Val) → ι → _ := fun x k =>
    (φ9 (fun p => x ⟨p.1, Or.inl p.2⟩) k, φ_drop (fun p => x ⟨p.1, Or.inr p.2⟩) k)
  have hres1 : Measurable fun (x : (p : S_B) → p.1.Val) (p : S_base) => x ⟨p.1, Or.inl p.2⟩ :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, Or.inl p.2⟩ : S_B)
  have hres2 : Measurable fun (x : (p : S_B) → p.1.Val) (p : mixDropParts (R := R) i j) =>
      x ⟨p.1, Or.inr p.2⟩ :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, Or.inr p.2⟩ : S_B)
  have hφBm : Measurable φB := measurable_pi_iff.mpr fun k =>
    ((measurable_pi_apply k).comp (hφ9m.comp hres1)).prodMk
      ((measurable_pi_apply k).comp (hφ_drop_m.comp hres2))
  have hiB : iIndepFun (fun k ω => φB (fun p => (D ω).part o p.1) k) P :=
    iIndepFun_prodMk hae9 hae_drop hi9 (iIndepFun_dropped_blocks hD i j pktSeq hpkt)
      (mix_indepFun_parts_of_disjoint hD o hdisj_drop hφ9m hφ_drop_m)
  obtain ⟨φT, hφTm, hφTeq, haeT, hiT⟩ := adjoin_localLevel hD (qL := Part.txJitterLevel i)
    (by simp [S_B, S_base, S_h, mixDropParts])
    hφBm (measurable_pi_apply (⟨.txJitterCount i, Or.inl (by simp [S_base])⟩ : S_B))
    measurable_id (fun _ => rfl) (fun _ => rfl) hEpTx (hD.txJitterCount_law i).aemeasurable_path
    (hD.txJitterLevel_law i) (fun k => (hae9 k).prodMk (hae_drop k)) hiB code hcode ha0 hord
  let S_B1 : Set (Part H R) := insert (.txJitterLevel i) S_B
  obtain ⟨φL, hφLm, hφLeq, haeL, hiL⟩ := adjoin_localLevel hD (qL := Part.jitterLevel i j)
    (by simp [S_B, S_base, S_h, mixDropParts])
    hφTm (measurable_pi_apply
      (⟨.jitterCount i j, Set.mem_insert_of_mem _ (Or.inl (by simp [S_base]))⟩ : S_B1))
    measurable_id (fun _ => rfl) (fun _ => rfl) hEpLk (hD.jitterCount_law i j).aemeasurable_path
    (hD.jitterLevel_law i j) haeT hiT code hcode ha0 hord
  let S_B2 : Set (Part H R) := insert (.jitterLevel i j) S_B1
  obtain ⟨φR, _, hφReq, _, hiR⟩ := adjoin_localLevel hD (qL := Part.rxJitterLevel j)
    (by simp [S_B, S_base, S_h, mixDropParts])
    hφLm (measurable_pi_apply (⟨.rxJitterCount j,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl (by simp [S_base])))⟩ : S_B2))
    measurable_id (fun _ => rfl) (fun _ => rfl) hEpRx (hD.rxJitterCount_law j).aemeasurable_path
    (hD.rxJitterLevel_law j) haeL hiL code hcode ha0 hord
  refine (hiR.comp (fun _ z =>
    let b0 := z.1.1.1; let d9 := b0.1; let wHost := d9.1.1.1.1.1.1.1.1.1
    LinkWindowData.ofTuple
      (((wHost.1, wHost.2), (d9.1.1.1.1.1.1.1.1.2, d9.1.1.1.1.1.1.1.2)),
       ((d9.1.1.1.1.1.1.2, d9.1.1.1.1.1.2), d9.1.1.1.1.2),
       ((d9.1.1.1.2, d9.1.1.2), d9.1.2),
       ((z.1.1.2, z.1.2), z.2),
       (d9.2, b0.2))) (fun _ =>
    (measurable_linkWindowData_ofTuple M_pkt).comp (by fun_prop))).congr
    fun k => ae_of_all _ fun ω => ?_
  dsimp only [Function.comp_apply]
  simp only [hφReq, hφLeq, hφTeq, φB, hφ9eq, hφ8eq, hφ7eq, hφ6eq, hφ5eq, hφ4eq, hφ3eq,
    hφ2eq, hφ1eq]
  rfl

/-! ### 1.6 Measurable capped delivery (`trueCapDeliveryM`, `localCapDelivery`) -/

/-- Measurable capped packet delivery delay (`none` if lost or `obs ≥ s_blk + L_cap`, else
`some (obs - s_blk)`) with fixed link propagation `c_link` and channel-frame shift `c_ch`. -/
def trueCapDeliveryM {H : Type} {R : ℕ} {m : Told H R} (f : Member m) (c_link c_ch : ℝ)
    (d : Draw H R) (i j : H) (s_blk s : Time) (q : ℕ) (L_cap : ℝ) : Option ℝ := by
  classical
  let lv := s + backlogM (d.hostPaused i) s
  let rel := lv + backlogM (d.linkPaused i j) lv
  let ct := lv + c_ch
  let sb := backlogM (d.mediumStorm i) lv
  let chb := backlogM d.channelStorm ct
  let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  let arr := rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) lv + c_link
    + jScale * evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) rel
    + d.pktJitter i j q
  let rch := arr + evalRedrawnM (d.rxJitterCount j) (d.rxJitterLevel j) arr
  let obs := rch + backlogM (d.hostPaused j) rch
  let lost : Prop := 0 < backlogM (d.outage i j) rel
    ∨ (d.dropped i j q = true
      ∨ ((0 < sb ∨ 0 < chb) ∧ 0 < backlogM (d.stormLoss i j) lv))
  exact if lost ∨ s_blk + L_cap ≤ obs then none else some (obs - s_blk)

/-- Window-local capped packet delivery delay computed purely from `w : LinkWindowData M_pkt`. -/
def localCapDelivery {H : Type} {R M_pkt : ℕ} {m : Told H R} (f : Member m) (c_link c_ch : ℝ)
    (i j : H) (w : LinkWindowData M_pkt) (s_blk s : Time) (u : Fin M_pkt) (L_cap : ℝ) :
    Option ℝ := by
  classical
  let T := s_blk + L_cap
  let lv := min (s + backlogM w.hostI s) T
  let rel := min (lv + backlogM w.linkP lv) T
  let sb := backlogM w.medSt lv
  let chb := backlogM w.chanSt (lv + c_ch)
  let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  let arr := min (rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + localRedrawnM w.txC w.txL lv + c_link
    + jScale * localRedrawnM w.linkC w.linkL rel + w.pktJit u) T
  let rch := min (arr + localRedrawnM w.rxC w.rxL arr) T
  let obs := min (rch + backlogM w.hostJ rch) T
  let lost : Prop := 0 < backlogM w.outage rel
    ∨ (w.dropped u = true ∨ ((0 < sb ∨ 0 < chb) ∧ 0 < backlogM w.stLoss lv))
  exact if lost ∨ T ≤ obs then none else some (obs - s_blk)

/-- On every shaped draw `d.Shaped f`, `trueCapDeliveryM` with the draw's actual propagation splits
coincides with capping `Draw.lost` / `Draw.observed` at `s_blk + L_cap`. -/
theorem trueCapDeliveryM_eq_real {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (i j : H) (s_blk s : Time) (q : ℕ) (L_cap : ℝ) :
    trueCapDeliveryM f (d.split i j * f.roundTrip i j) (d.split i m.sender * f.roundTrip i m.sender)
        d i j s_blk s q L_cap
      = by
        classical
        exact if d.lost f i j s q ∨ s_blk + L_cap ≤ d.observed f i j s q
          then none else some (d.observed f i j s q - s_blk) := by
  classical
  have hlv : s + backlogM (d.hostPaused i) s = d.leaves i s := by
    unfold Draw.leaves
    rw [mix_backlog_eq_backlogM (hd.hostPaused_monotone i) (hd.hostPaused_right i)]
  have hrel : d.leaves i s + backlogM (d.linkPaused i j) (d.leaves i s) = d.released i j s := by
    unfold Draw.released
    rw [mix_backlog_eq_backlogM (hd.linkPaused_monotone i j) (hd.linkPaused_right i j)]
  have hct : d.leaves i s + d.split i m.sender * f.roundTrip i m.sender = d.channelTime f i s := rfl
  have hsb : backlogM (d.mediumStorm i) (d.leaves i s)
      = GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) :=
    (mix_backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i) _).symm
  have hchb : backlogM d.channelStorm (d.channelTime f i s)
      = GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) :=
    (mix_backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right _).symm
  have htx : evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) (d.leaves i s)
      = d.txJitter i (d.leaves i s) := by
    unfold evalRedrawnM Draw.txJitter redrawn; rw [valueAfter_eq (hd.txJitterCount_right i _)]
  have hown : evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) (d.released i j s)
      = d.jitter i j (d.released i j s) := by
    unfold evalRedrawnM Draw.jitter redrawn; rw [valueAfter_eq (hd.jitterCount_right i j _)]
  have harr : d.released i j s + f.stormCoupling i j * backlogM (d.mediumStorm i) (d.leaves i s)
        + f.channelCoupling i j * backlogM d.channelStorm (d.channelTime f i s)
        + evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) (d.leaves i s)
        + d.split i j * f.roundTrip i j
        + (1 + (if 0 < backlogM (d.mediumStorm i) (d.leaves i s)
            then f.stormJitterFactor i j else 0)
          + (if 0 < backlogM d.channelStorm (d.channelTime f i s)
            then f.channelJitterFactor i j else 0))
          * evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) (d.released i j s)
        + d.pktJitter i j q = d.arrivesAtRx f i j s q := by
    unfold Draw.arrivesAtRx; dsimp only; rw [hsb, hchb, htx, hown]
  have hrch : d.arrivesAtRx f i j s q
        + evalRedrawnM (d.rxJitterCount j) (d.rxJitterLevel j) (d.arrivesAtRx f i j s q)
      = d.reaches f i j s q := by
    unfold Draw.reaches Draw.rxJitter evalRedrawnM redrawn
    rw [valueAfter_eq (hd.rxJitterCount_right j _)]
  have hobs : d.reaches f i j s q + backlogM (d.hostPaused j) (d.reaches f i j s q)
      = d.observed f i j s q := by
    unfold Draw.observed
    rw [mix_backlog_eq_backlogM (hd.hostPaused_monotone j) (hd.hostPaused_right j)]
  have hlost : (0 < backlogM (d.outage i j) (d.released i j s)
        ∨ (d.dropped i j q = true
          ∨ ((0 < backlogM (d.mediumStorm i) (d.leaves i s)
              ∨ 0 < backlogM d.channelStorm (d.channelTime f i s))
            ∧ 0 < backlogM (d.stormLoss i j) (d.leaves i s))))
      ↔ d.lost f i j s q := by
    unfold Draw.lost
    rw [hsb, hchb, ← mix_backlog_eq_backlogM (hd.outage_monotone i j) (hd.outage_right i j),
      ← mix_backlog_eq_backlogM (hd.stormLoss_monotone i j) (hd.stormLoss_right i j)]
  unfold trueCapDeliveryM; dsimp only
  simp only [hlv, hrel, hct, harr, hrch, hobs, hlost]

/-- Joint measurability of `localCapDelivery` in `(c_link, w)`. -/
theorem measurable_localCapDelivery {H : Type} {R M_pkt : ℕ} {m : Told H R} (f : Member m)
    (c_ch : ℝ) (i j : H) (s_blk s : Time) (u : Fin M_pkt) (L_cap : ℝ) :
    Measurable fun q : ℝ × LinkWindowData M_pkt =>
      localCapDelivery f q.1 c_ch i j q.2 s_blk s u L_cap := by
  classical
  have htup : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.toTuple :=
    (measurable_linkWindowData_toTuple M_pkt).comp measurable_snd
  have hhostI : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.hostI :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.1.1.1).comp htup
  have hhostJ : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.hostJ :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.1.1.2).comp htup
  have hlinkP : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.linkP :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.1.2.1).comp htup
  have hout : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.outage :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.1.2.2).comp htup
  have hmed : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.medSt :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.1.1.1).comp htup
  have hchan : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.chanSt :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.1.1.2).comp htup
  have hstl : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.stLoss :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.1.2).comp htup
  have htxC : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.txC :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.1.1.1).comp htup
  have hlkC : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.linkC :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.1.1.2).comp htup
  have hrxC : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.rxC :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.1.2).comp htup
  have htxL : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.txL :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.2.1.1.1).comp htup
  have hlkL : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.linkL :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.2.1.1.2).comp htup
  have hrxL : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.rxL :=
    (by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.2.1.2).comp htup
  have hpkt : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.pktJit u :=
    (measurable_pi_apply u).comp
      ((by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.2.2.1).comp htup)
  have hdrop : Measurable fun q : ℝ × LinkWindowData M_pkt => q.2.dropped u :=
    (measurable_pi_apply u).comp
      ((by fun_prop : Measurable fun t : LinkWindowTuple M_pkt => t.2.2.2.2.2).comp htup)
  let T := s_blk + L_cap
  let lv : ℝ × LinkWindowData M_pkt → Time := fun q => min (s + backlogM q.2.hostI s) T
  have hlv : Measurable lv :=
    (measurable_const.add
      (mix_measurable_backlogM_comp hhostI measurable_const)).min measurable_const
  let rel : ℝ × LinkWindowData M_pkt → Time := fun q => min (lv q + backlogM q.2.linkP (lv q)) T
  have hrel : Measurable rel :=
    (hlv.add (mix_measurable_backlogM_comp hlinkP hlv)).min measurable_const
  let sb : ℝ × LinkWindowData M_pkt → ℝ := fun q => backlogM q.2.medSt (lv q)
  have hsb : Measurable sb := mix_measurable_backlogM_comp hmed hlv
  let chb : ℝ × LinkWindowData M_pkt → ℝ := fun q => backlogM q.2.chanSt (lv q + c_ch)
  have hchb : Measurable chb := mix_measurable_backlogM_comp hchan (hlv.add measurable_const)
  let jS : ℝ × LinkWindowData M_pkt → ℝ := fun q =>
    1 + (if 0 < sb q then f.stormJitterFactor i j else 0)
      + (if 0 < chb q then f.channelJitterFactor i j else 0)
  have hjS : Measurable jS :=
    (measurable_const.add (Measurable.ite (measurableSet_lt measurable_const hsb)
      measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const)
  let arr : ℝ × LinkWindowData M_pkt → Time := fun q =>
    min (rel q + f.stormCoupling i j * sb q + f.channelCoupling i j * chb q
      + localRedrawnM q.2.txC q.2.txL (lv q) + q.1
      + jS q * localRedrawnM q.2.linkC q.2.linkL (rel q) + q.2.pktJit u) T
  have harr : Measurable arr :=
    (((((((hrel.add (hsb.const_mul _)).add (hchb.const_mul _)).add
      (measurable_localRedrawnM_comp htxC htxL hlv)).add measurable_fst).add
      (hjS.mul (measurable_localRedrawnM_comp hlkC hlkL hrel))).add hpkt).min measurable_const)
  let rch : ℝ × LinkWindowData M_pkt → Time := fun q =>
    min (arr q + localRedrawnM q.2.rxC q.2.rxL (arr q)) T
  have hrch : Measurable rch :=
    (harr.add (measurable_localRedrawnM_comp hrxC hrxL harr)).min measurable_const
  let obs : ℝ × LinkWindowData M_pkt → Time := fun q => min (rch q + backlogM q.2.hostJ (rch q)) T
  have hobs : Measurable obs :=
    (hrch.add (mix_measurable_backlogM_comp hhostJ hrch)).min measurable_const
  have houtM := mix_measurable_backlogM_comp hout hrel
  have hstlM := mix_measurable_backlogM_comp hstl hlv
  have hcond : MeasurableSet {q : ℝ × LinkWindowData M_pkt |
      (0 < backlogM q.2.outage (rel q)
        ∨ (q.2.dropped u = true
          ∨ ((0 < sb q ∨ 0 < chb q) ∧ 0 < backlogM q.2.stLoss (lv q))))
      ∨ T ≤ obs q} :=
    ((measurableSet_lt measurable_const houtM).union
      ((measurableSet_eq_fun hdrop measurable_const).union
        (((measurableSet_lt measurable_const hsb).union
          (measurableSet_lt measurable_const hchb)).inter
          (measurableSet_lt measurable_const hstlM)))).union
      (measurableSet_le measurable_const hobs)
  unfold localCapDelivery
  exact Measurable.ite hcond measurable_const
    (Unisono.Spec.StreamingWorld.RunMeasurable.measurable_some.comp (hobs.sub measurable_const))

end WindowTruncation

/-! ## Section 2 — Explicit Exponential Mixing-Failure Probability `p_mix` -/

section MixingFailureBounds

/-! ### 2.1 Single-process episode and redraw mixing specifications -/

/-- Explicit mixing-decay specification for an episode process with arrival rate `rate` and length
law `μ`: either `.quiet` (`rate = 0`, zero mixing failure) or `.subExp θ M` with strict Cramér
stability `rate * (M - 1) < θ`, giving exponential drain tail `exp (-(θ - rate * (M - 1)) * W)`. -/
inductive EpisodeMixSpec (rate : ℝ) (μ : Measure ℝ) : Type where
  | quiet (hzero : rate = 0)
  | subExp (θ M : ℝ) (hsub : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ)

def EpisodeMixSpec.failProb {rate : ℝ} {μ : Measure ℝ} : EpisodeMixSpec rate μ → ℝ → ℝ
  | .quiet _ => fun _ => 0
  | .subExp θ M _ _ => fun W => Real.exp (-(θ - rate * (M - 1)) * W)

theorem EpisodeMixSpec.failProb_nonneg {rate : ℝ} {μ : Measure ℝ}
    (spec : EpisodeMixSpec rate μ) (W : ℝ) : 0 ≤ spec.failProb W := by
  cases spec with
  | quiet _ => exact le_rfl
  | subExp _ _ _ _ => exact (Real.exp_pos _).le

/-- Bad mixing event for an episode process `X` on guard window `[a, s]`. -/
def episodeMixBad {Ω : Type*} (X : Ω → Time → ℝ) (a s : Time) : Set Ω :=
  {ω | ¬ Tame (X ω) ∨ s - a < backlogM (X ω) a + (X ω s - X ω a)}

private theorem ae_eq_zero_of_episode_rate_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess 0 μ X P) :
    ∀ᵐ ω ∂P, ∀ t, X ω t = 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂P, X ω (n : ℝ) - X ω (-(n : ℝ)) = 0 := fun n => by
    have hlaw := hX.law (-(n : ℝ)) (n : ℝ) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [zero_mul, Real.toNNReal_zero, GenerativeWorld.pauseLaw_zero] at hlaw
    exact hlaw.ae_eq_of_dirac
  filter_upwards [ae_all_iff.mpr hn] with ω hω t
  obtain ⟨n, hnt⟩ := exists_nat_ge |t|
  have h1 := hX.monotone ω (neg_le_of_abs_le hnt)
  have h2 := hX.monotone ω (le_of_abs_le hnt)
  have h3 := hX.monotone ω (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) n))
  have h4 := hX.monotone ω (Nat.cast_nonneg (α := ℝ) n)
  rw [hX.zero ω] at h3 h4; linarith [hω n]

/-- **Single-episode exponential drain-failure bound (`measure_episodeMixBad_le`).** -/
theorem measure_episodeMixBad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess rate μ X P)
    (spec : EpisodeMixSpec rate μ) {a s : Time} (has : a ≤ s) :
    P (episodeMixBad X a s) ≤ ENNReal.ofReal (spec.failProb (s - a)) := by
  have _ := hX.prob
  cases spec with
  | quiet hzero =>
    dsimp only [EpisodeMixSpec.failProb]
    subst hzero
    have hae : ∀ᵐ ω ∂P, ω ∉ episodeMixBad X a s := by
      filter_upwards [ae_eq_zero_of_episode_rate_zero hX] with ω hω
      simp only [episodeMixBad, Set.mem_ofPred_eq, not_or, not_not, not_lt]
      refine ⟨⟨0, fun n => by simp [hω]⟩, ?_⟩
      have hbm : backlogM (X ω) a = 0 := by
        rw [backlogM_eq_iSup (hX.rightContinuous ω) a]
        have heq : (fun q : {q : ℚ // 0 ≤ q} => X ω a - X ω (a - (q : ℚ)) - (q : ℚ))
            = fun q : {q : ℚ // 0 ≤ q} => -((q : ℚ) : ℝ) :=
          funext fun q => by simp only [hω, sub_self, zero_sub]
        rw [heq]
        have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
        refine le_antisymm (ciSup_le fun q =>
          neg_nonpos.mpr (by exact_mod_cast q.2)) ?_
        have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => -((q : ℚ) : ℝ)) :=
          ⟨0, by rintro _ ⟨q, rfl⟩; exact neg_nonpos.mpr (by exact_mod_cast q.2)⟩
        simpa using le_ciSup hbdd ⟨0, le_rfl⟩
      rw [hbm, hω s, hω a]; linarith
    have hzeroE : P (episodeMixBad X a s) = 0 := by
      rw [show episodeMixBad X a s = {ω | ¬ ω ∉ episodeMixBad X a s} by ext; simp]
      exact ae_iff.mp hae
    rw [hzeroE]; exact zero_le
  | subExp θ M hsub hstab =>
    dsimp only [EpisodeMixSpec.failProb]
    have htame0 : P {ω | ¬ Tame (X ω)} = 0 := ae_iff.mp (ae_tame_of_subExp hX hsub hstab)
    have htail := measure_backlog_add_inc_gt_le_of_subExp hX hsub hstab.le a
      (sub_nonneg.mpr has) (s - a)
    rw [add_sub_cancel] at htail
    have hunion : episodeMixBad X a s
        = {ω | ¬ Tame (X ω)} ∪ {ω | s - a < backlogM (X ω) a + (X ω s - X ω a)} := rfl
    calc P (episodeMixBad X a s)
        ≤ P {ω | ¬ Tame (X ω)} + P {ω | s - a < backlogM (X ω) a + (X ω s - X ω a)} := by
          rw [hunion]; exact measure_union_le _ _
      _ = P {ω | s - a < backlogM (X ω) a + (X ω s - X ω a)} := by rw [htame0, zero_add]
      _ ≤ ENNReal.ofReal (Real.exp (rate * (s - a) * (M - 1) - θ * (s - a))) := htail
      _ = ENNReal.ofReal (Real.exp (-(θ - rate * (M - 1)) * (s - a))) := by congr 2; ring

/-- Explicit mixing specification for a redrawn jitter process `(count, level)`. -/
inductive RedrawMixSpec (rate : ℝ) (μ : Measure ℝ) : Type where
  | constant (v : ℝ) (hdirac : μ = Measure.dirac v)
  | active

def RedrawMixSpec.failProb {rate : ℝ} {μ : Measure ℝ} : RedrawMixSpec rate μ → ℝ → ℝ
  | .constant _ _ => fun _ => 0
  | .active => fun W => Real.exp (-(rate * W))

theorem RedrawMixSpec.failProb_nonneg {rate : ℝ} {μ : Measure ℝ}
    (spec : RedrawMixSpec rate μ) (W : ℝ) : 0 ≤ spec.failProb W := by
  cases spec with
  | constant _ _ => exact le_rfl
  | active => exact (Real.exp_pos _).le

/-- Bad mixing event for a redrawn jitter process `(C, L)` on guard window `(a, s]`. -/
def redrawMixBad {Ω : Type*} {rate : ℝ} {μ : Measure ℝ} (spec : RedrawMixSpec rate μ)
    (C : Ω → Time → ℝ) (L : Ω → ℤ → ℝ) (a s : Time) : Set Ω :=
  match spec with
  | .constant v _ => {ω | ∃ z : ℤ, L ω z ≠ v}
  | .active => {ω | (¬ ∃ z : ℤ, C ω a = (z : ℝ)) ∨ C ω s - C ω a < 1}

theorem measure_no_jump_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ}
    {C : Ω → Time → ℝ} (hC : EpisodeProcess rate (Measure.dirac 1) C P)
    {a s : Time} (has : a ≤ s) :
    P {ω | C ω s - C ω a < 1} = ENNReal.ofReal (Real.exp (-(rate * (s - a)))) := by
  have hlaw := hC.law a s has
  change P ((fun ω => C ω s - C ω a) ⁻¹' Set.Iio 1) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio, hlaw.map_eq,
    pauseLaw, Measure.sum_apply _ measurableSet_Iio]
  have hterm : ∀ n : ℕ, (poissonMeasure (Real.toNNReal (rate * (s - a))) {n} •
      sumLaw (Measure.dirac 1) n) (Set.Iio (1 : ℝ))
      = if n = 0 then ENNReal.ofReal (Real.exp (-(rate * (s - a)))) else 0 := fun n => by
    rw [smul_apply, smul_eq_mul, sumLaw_dirac_one, Measure.dirac_apply' _ measurableSet_Iio]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Iio (1 : ℝ) by norm_num),
        Pi.one_apply, mul_one, ↓reduceIte, poissonMeasure_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one,
        Real.coe_toNNReal _ (mul_nonneg hC.rate_nonneg (sub_nonneg.mpr has))]
    | succ k =>
      have hnot : ¬ (((k + 1 : ℕ) : ℝ) ∈ Set.Iio (1 : ℝ)) := by
        simp only [Set.mem_Iio, not_lt]; exact_mod_cast Nat.succ_pos k
      rw [Set.indicator_of_notMem hnot, mul_zero]; simp
  simp_rw [hterm, tsum_ite_eq]

/-- **Single-redraw exponential failure bound (`measure_redrawMixBad_le`).** -/
theorem measure_redrawMixBad_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    (hC : EpisodeProcess rate (Measure.dirac 1) C P)
    (hL : HasLaw L (Measure.infinitePi fun _ : ℤ => μ) P)
    (spec : RedrawMixSpec rate μ) {a s : Time} (has : a ≤ s) :
    P (redrawMixBad spec C L a s) ≤ ENNReal.ofReal (spec.failProb (s - a)) := by
  have _ := hC.prob
  cases spec with
  | constant v hdirac =>
    dsimp only [RedrawMixSpec.failProb]
    have hz : ∀ z : ℤ, ∀ᵐ ω ∂P, L ω z = v := fun z => by
      have h1 := (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) z).hasLaw.fun_comp hL
      rw [hdirac] at h1; exact h1.ae_eq_of_dirac
    have hae : ∀ᵐ ω ∂P,
        ω ∉ redrawMixBad (RedrawMixSpec.constant (rate := rate) v hdirac) C L a s := by
      filter_upwards [ae_all_iff.mpr hz] with ω hω
      simp only [redrawMixBad, Set.mem_ofPred_eq, not_exists, not_not]; exact hω
    have hzeroE :
        P (redrawMixBad (RedrawMixSpec.constant (rate := rate) v hdirac) C L a s) = 0 := by
      rw [show redrawMixBad (RedrawMixSpec.constant (rate := rate) v hdirac) C L a s
          = {ω | ¬ ω ∉ redrawMixBad (RedrawMixSpec.constant (rate := rate) v hdirac) C L a s} by
        ext; simp]
      exact ae_iff.mp hae
    rw [hzeroE]; exact zero_le
  | active =>
    dsimp only [RedrawMixSpec.failProb]
    have hEp : IsEpisodePath rate (Measure.dirac 1) (fun t ω => C ω t) P :=
      ⟨hC.zero, hC.monotone, hC.rightContinuous, hC.increments, hC.law⟩
    have hint0 : P {ω | ¬ ∃ z : ℤ, C ω a = (z : ℝ)} = 0 := ae_iff.mp (hEp.ae_int_at_dirac_one a)
    have hunion : redrawMixBad (RedrawMixSpec.active (rate := rate) (μ := μ)) C L a s
        = {ω | ¬ ∃ z : ℤ, C ω a = (z : ℝ)} ∪ {ω | C ω s - C ω a < 1} := rfl
    calc P (redrawMixBad (RedrawMixSpec.active (rate := rate) (μ := μ)) C L a s)
        ≤ P {ω | ¬ ∃ z : ℤ, C ω a = (z : ℝ)} + P {ω | C ω s - C ω a < 1} := by
          rw [hunion]; exact measure_union_le _ _
      _ = ENNReal.ofReal (Real.exp (-(rate * (s - a)))) := by
          rw [hint0, zero_add, measure_no_jump_eq hC has]

theorem localRedrawnM_eq_redrawn_of_not_bad {Ω : Type*} {rate : ℝ} {μ : Measure ℝ}
    {spec : RedrawMixSpec rate μ} {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ} {ω : Ω}
    (hmono : Monotone (C ω)) (hright : ∀ t, ContinuousWithinAt (C ω) (Set.Ici t) t)
    {a s τ b : Time} (has : a ≤ s) (hsτ : s ≤ τ) (hτb : τ ≤ b)
    (hgood : ω ∉ redrawMixBad spec C L a s) (k : ℕ) :
    localRedrawnM (windowPath (C ω) a b) (localLevel (C ω) (L ω) a b k) τ
      = redrawn (C ω) (L ω) τ := by
  cases spec with
  | constant v _ =>
    simp only [redrawMixBad, Set.mem_ofPred_eq, not_exists, not_not] at hgood
    unfold localRedrawnM localLevel redrawn; rw [hgood, hgood]
  | active =>
    simp only [redrawMixBad, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hgood
    exact localRedrawnM_eq_redrawn hmono hright has hsτ hτb hgood.1 hgood.2 k

/-! ### 2.2 Full link mixing specification & deterministic window-coupling theorem -/

/-- Complete mixing specification for all 7 episode processes and 3 redrawn jitter processes on
directed link `(i, j)`. -/
structure LinkMixSpec {H : Type} {R : ℕ} (m : Told H R) (f : Member m) (i j : H) where
  hostI : EpisodeMixSpec (f.hostPauseRate i) (f.hostPauseLength i)
  hostJ : EpisodeMixSpec (f.hostPauseRate j) (f.hostPauseLength j)
  linkP : EpisodeMixSpec (f.linkPauseRate i j) (f.linkPauseLength i j)
  outage : EpisodeMixSpec (f.outageRate i j) (f.outageLength i j)
  medSt : EpisodeMixSpec (f.stormRate i) (f.stormLaw i)
  chanSt : EpisodeMixSpec f.channelStormRate f.channelStormLaw
  stLoss : EpisodeMixSpec (f.stormLossRate i j) (f.stormLossLaw i j)
  txJit : RedrawMixSpec (f.txJitterRate i) (f.txJitterLaw i)
  ownJit : RedrawMixSpec (f.jitterRate i j) (f.jitterLaw i j)
  rxJit : RedrawMixSpec (f.rxJitterRate j) (f.rxJitterLaw j)

/-- Explicit single-block exponential mixing-failure probability on guard window width `W`. -/
def LinkMixSpec.blockFailProb {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {i j : H}
    (spec : LinkMixSpec m f i j) (W : ℝ) : ℝ :=
  spec.hostI.failProb W + spec.hostJ.failProb W + spec.linkP.failProb W
    + spec.outage.failProb W + spec.medSt.failProb W + spec.chanSt.failProb W
    + spec.stLoss.failProb W + spec.txJit.failProb W + spec.ownJit.failProb W
    + spec.rxJit.failProb W

theorem LinkMixSpec.blockFailProb_nonneg {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    {i j : H} (spec : LinkMixSpec m f i j) (W : ℝ) : 0 ≤ spec.blockFailProb W := by
  unfold LinkMixSpec.blockFailProb
  have h1 := spec.hostI.failProb_nonneg W; have h2 := spec.hostJ.failProb_nonneg W
  have h3 := spec.linkP.failProb_nonneg W; have h4 := spec.outage.failProb_nonneg W
  have h5 := spec.medSt.failProb_nonneg W; have h6 := spec.chanSt.failProb_nonneg W
  have h7 := spec.stLoss.failProb_nonneg W; have h8 := spec.txJit.failProb_nonneg W
  have h9 := spec.ownJit.failProb_nonneg W; have h10 := spec.rxJit.failProb_nonneg W
  linarith

/-- Single-block mixing-failure event on directed link `(i, j)` for guard window `[a, s]`. -/
def linkMixBad {H : Type} {R : ℕ} {Ω : Type} {m : Told H R} {f : Member m} {i j : H}
    (spec : LinkMixSpec m f i j) (D : Ω → Draw H R) (a s : Time) : Set Ω :=
  episodeMixBad (fun ω => (D ω).hostPaused i) a s
    ∪ episodeMixBad (fun ω => (D ω).hostPaused j) a s
    ∪ episodeMixBad (fun ω => (D ω).linkPaused i j) a s
    ∪ episodeMixBad (fun ω => (D ω).outage i j) a s
    ∪ episodeMixBad (fun ω => (D ω).mediumStorm i) a s
    ∪ episodeMixBad (fun ω => (D ω).channelStorm) a s
    ∪ episodeMixBad (fun ω => (D ω).stormLoss i j) a s
    ∪ redrawMixBad spec.txJit (fun ω => (D ω).txJitterCount i) (fun ω => (D ω).txJitterLevel i) a s
    ∪ redrawMixBad spec.ownJit (fun ω => (D ω).jitterCount i j) (fun ω => (D ω).jitterLevel i j) a s
    ∪ redrawMixBad spec.rxJit (fun ω => (D ω).rxJitterCount j) (fun ω => (D ω).rxJitterLevel j) a s

/-- **Single-block exponential mixing-failure bound (`measure_linkMixBad_le`).** -/
theorem measure_linkMixBad_le {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {i j : H} (spec : LinkMixSpec m f i j) {a s : Time} (has : a ≤ s) :
    P (linkMixBad spec D a s) ≤ ENNReal.ofReal (spec.blockFailProb (s - a)) := by
  have _ := hD.prob; have _ := f.txJitterLaw_prob i
  have _ := f.jitterLaw_prob i j; have _ := f.rxJitterLaw_prob j
  have h1 := measure_episodeMixBad_le
    (mix_episodeProcess (f.hostPauseRate_nonneg i) (hD.hostPaused_law i)) spec.hostI has
  have h2 := measure_episodeMixBad_le
    (mix_episodeProcess (f.hostPauseRate_nonneg j) (hD.hostPaused_law j)) spec.hostJ has
  have h3 := measure_episodeMixBad_le
    (mix_episodeProcess (f.linkPauseRate_nonneg i j) (hD.linkPaused_law i j)) spec.linkP has
  have h4 := measure_episodeMixBad_le
    (mix_episodeProcess (f.outageRate_nonneg i j) (hD.outage_law i j)) spec.outage has
  have h5 := measure_episodeMixBad_le
    (mix_episodeProcess (f.stormRate_nonneg i) (hD.mediumStorm_law i)) spec.medSt has
  have h6 := measure_episodeMixBad_le
    (mix_episodeProcess f.channelStormRate_nonneg hD.channelStorm_law) spec.chanSt has
  have h7 := measure_episodeMixBad_le
    (mix_episodeProcess (f.stormLossRate_nonneg i j) (hD.stormLoss_law i j)) spec.stLoss has
  have h8 := measure_redrawMixBad_le
    (mix_episodeProcess (f.txJitterRate_nonneg i) (hD.txJitterCount_law i))
    (hD.txJitterLevel_law i) spec.txJit has
  have h9 := measure_redrawMixBad_le
    (mix_episodeProcess (f.jitterRate_pos i j).le (hD.jitterCount_law i j))
    (hD.jitterLevel_law i j) spec.ownJit has
  have h10 := measure_redrawMixBad_le
    (mix_episodeProcess (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j))
    (hD.rxJitterLevel_law j) spec.rxJit has
  have hunion : P (linkMixBad spec D a s)
      ≤ ENNReal.ofReal (spec.hostI.failProb (s - a)) + ENNReal.ofReal (spec.hostJ.failProb (s - a))
        + ENNReal.ofReal (spec.linkP.failProb (s - a))
        + ENNReal.ofReal (spec.outage.failProb (s - a))
        + ENNReal.ofReal (spec.medSt.failProb (s - a))
        + ENNReal.ofReal (spec.chanSt.failProb (s - a))
        + ENNReal.ofReal (spec.stLoss.failProb (s - a))
        + ENNReal.ofReal (spec.txJit.failProb (s - a))
        + ENNReal.ofReal (spec.ownJit.failProb (s - a))
        + ENNReal.ofReal (spec.rxJit.failProb (s - a)) := by
    unfold linkMixBad
    refine (measure_union_le _ _).trans (add_le_add ?_ h10)
    refine (measure_union_le _ _).trans (add_le_add ?_ h9)
    refine (measure_union_le _ _).trans (add_le_add ?_ h8)
    refine (measure_union_le _ _).trans (add_le_add ?_ h7)
    refine (measure_union_le _ _).trans (add_le_add ?_ h6)
    refine (measure_union_le _ _).trans (add_le_add ?_ h5)
    refine (measure_union_le _ _).trans (add_le_add ?_ h4)
    refine (measure_union_le _ _).trans (add_le_add ?_ h3)
    exact (measure_union_le _ _).trans (add_le_add h1 h2)
  refine hunion.trans_eq ?_
  unfold LinkMixSpec.blockFailProb
  have n1 := spec.hostI.failProb_nonneg (s - a); have n2 := spec.hostJ.failProb_nonneg (s - a)
  have n3 := spec.linkP.failProb_nonneg (s - a); have n4 := spec.outage.failProb_nonneg (s - a)
  have n5 := spec.medSt.failProb_nonneg (s - a); have n6 := spec.chanSt.failProb_nonneg (s - a)
  have n7 := spec.stLoss.failProb_nonneg (s - a); have n8 := spec.txJit.failProb_nonneg (s - a)
  have n9 := spec.ownJit.failProb_nonneg (s - a); have n10 := spec.rxJit.failProb_nonneg (s - a)
  rw [← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (by linarith) n3,
    ← ENNReal.ofReal_add (by linarith) n4, ← ENNReal.ofReal_add (by linarith) n5,
    ← ENNReal.ofReal_add (by linarith) n6, ← ENNReal.ofReal_add (by linarith) n7,
    ← ENNReal.ofReal_add (by linarith) n8, ← ENNReal.ofReal_add (by linarith) n9,
    ← ENNReal.ofReal_add (by linarith) n10]

private theorem min_add_min_cap {T x x' g g' : ℝ} (hx : x' = min x T) (hg : 0 ≤ g) (hg' : 0 ≤ g')
    (heq : x < T → g' = g) : min (x' + g') T = min (x + g) T := by
  subst hx; rcases lt_or_ge x T with h | h
  · rw [min_eq_left h.le, heq h]
  · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]

/-- **Deterministic coupling theorem (`localCapDelivery_eq_trueCapDeliveryM`):**
outside `linkMixBad spec D a s_blk`, the window-local capped delivery delay `localCapDelivery`
agrees identically with `trueCapDeliveryM` for EVERY packet `(s, pktSeq u)` in the block. -/
theorem localCapDelivery_eq_trueCapDeliveryM {H : Type} {R M_pkt : ℕ} {Ω : Type}
    {m : Told H R} {f : Member m} {i j : H} {spec : LinkMixSpec m f i j}
    {D : Ω → Draw H R} {ω : Ω} (hd : (D ω).Shaped f)
    {c_link c_ch a s_blk s b L_cap : Time} (hc_link : 0 ≤ c_link) (hc_ch : 0 ≤ c_ch)
    (ha : a ≤ s_blk) (hs1 : s_blk ≤ s) (hs2 : s ≤ s_blk + L_cap) (hb : s_blk + L_cap + c_ch ≤ b)
    (hgood : ω ∉ linkMixBad spec D a s_blk) (pktSeq : Fin M_pkt → ℕ) (u : Fin M_pkt) (k : ℕ) :
    localCapDelivery f c_link c_ch i j (linkWindowData (D ω) i j a b pktSeq k) s_blk s u L_cap
      = trueCapDeliveryM f c_link c_ch (D ω) i j s_blk s (pktSeq u) L_cap := by
  classical
  simp only [linkMixBad, Set.mem_union, not_or] at hgood
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨gHI, gHJ⟩, gLP⟩, gOut⟩, gMS⟩, gCS⟩, gSL⟩, gTx⟩, gOwn⟩, gRx⟩ := hgood
  simp only [episodeMixBad, Set.mem_ofPred_eq, not_or, not_not, not_lt] at gHI gHJ gLP gOut
  simp only [episodeMixBad, Set.mem_ofPred_eq, not_or, not_not, not_lt] at gMS gCS gSL
  set d := D ω
  set T := s_blk + L_cap
  have hTb : T ≤ b := by linarith
  have hab : a ≤ b := ha.trans ((hs1.trans hs2).trans hTb)
  have hwin_eq : ∀ {X : Time → ℝ}, Monotone X → (∀ t, ContinuousWithinAt X (Set.Ici t) t) →
      Tame X → backlogM X a + (X s_blk - X a) ≤ s_blk - a →
      ∀ t, s_blk ≤ t → t ≤ b → backlogM (windowPath X a b) t = backlogM X t :=
    fun hmo hrc htm hdr t ht1 ht2 => by
      rw [backlogM_windowPath_eq_backlog hmo hrc htm ha ht1 ht2 hdr,
        mix_backlog_eq_backlogM hmo hrc]
  set lv := s + backlogM (d.hostPaused i) s
  set rel := lv + backlogM (d.linkPaused i j) lv
  set sb := backlogM (d.mediumStorm i) lv
  set chb := backlogM d.channelStorm (lv + c_ch)
  set jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  set txJ := evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) lv
  set ownJ := evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) rel
  set travel := f.stormCoupling i j * sb + f.channelCoupling i j * chb + txJ + c_link
    + jScale * ownJ + d.pktJitter i j (pktSeq u)
  set arr := rel + f.stormCoupling i j * sb + f.channelCoupling i j * chb + txJ + c_link
    + jScale * ownJ + d.pktJitter i j (pktSeq u)
  set rxJ := evalRedrawnM (d.rxJitterCount j) (d.rxJitterLevel j) arr
  set rch := arr + rxJ
  set obs := rch + backlogM (d.hostPaused j) rch
  set w := linkWindowData d i j a b pktSeq k
  set lvL := min (s + backlogM w.hostI s) T
  set relL := min (lvL + backlogM w.linkP lvL) T
  set sbL := backlogM w.medSt lvL
  set chbL := backlogM w.chanSt (lvL + c_ch)
  set jScaleL := 1 + (if 0 < sbL then f.stormJitterFactor i j else 0)
    + (if 0 < chbL then f.channelJitterFactor i j else 0)
  set txJL := localRedrawnM w.txC w.txL lvL
  set ownJL := localRedrawnM w.linkC w.linkL relL
  set travelL := f.stormCoupling i j * sbL + f.channelCoupling i j * chbL + txJL + c_link
    + jScaleL * ownJL + w.pktJit u
  set arrL := min (relL + f.stormCoupling i j * sbL + f.channelCoupling i j * chbL + txJL + c_link
    + jScaleL * ownJL + w.pktJit u) T
  set rxJL := localRedrawnM w.rxC w.rxL arrL
  set rchL := min (arrL + rxJL) T
  set obsL := min (rchL + backlogM w.hostJ rchL) T
  have hbm_hi : 0 ≤ backlogM (d.hostPaused i) s := backlogM_nonneg (hd.hostPaused_right i) s
  have hbm_lp : 0 ≤ backlogM (d.linkPaused i j) lv := backlogM_nonneg (hd.linkPaused_right i j) lv
  have hbm_sb : 0 ≤ sb := backlogM_nonneg (hd.mediumStorm_right i) lv
  have hbm_chb : 0 ≤ chb := backlogM_nonneg hd.channelStorm_right _
  have hbm_hj : 0 ≤ backlogM (d.hostPaused j) rch := backlogM_nonneg (hd.hostPaused_right j) rch
  have htx_nn : 0 ≤ txJ := hd.txJitterLevel_nonneg i _
  have hown_nn : 0 ≤ ownJ := hd.jitterLevel_nonneg i j _
  have hrx_nn : 0 ≤ rxJ := hd.rxJitterLevel_nonneg j _
  have hjS_nn : 0 ≤ jScale := by
    dsimp only [jScale]
    have ha' : (0 : ℝ) ≤ if 0 < sb then f.stormJitterFactor i j else 0 := by
      split_ifs; exact f.stormJitterFactor_nonneg i j; exact le_rfl
    have hc' : (0 : ℝ) ≤ if 0 < chb then f.channelJitterFactor i j else 0 := by
      split_ifs; exact f.channelJitterFactor_nonneg i j; exact le_rfl
    linarith
  have htr_nn : 0 ≤ travel := by
    have := f.stormCoupling_nonneg i j; have := f.channelCoupling_nonneg i j
    have := hd.pktJitter_nonneg i j (pktSeq u); dsimp only [travel]; nlinarith
  have hbm_lpL : 0 ≤ backlogM w.linkP lvL :=
    backlogM_windowPath_nonneg (hd.linkPaused_right i j) hab _
  have hbm_sbL : 0 ≤ sbL := backlogM_windowPath_nonneg (hd.mediumStorm_right i) hab _
  have hbm_chbL : 0 ≤ chbL := backlogM_windowPath_nonneg hd.channelStorm_right hab _
  have hbm_hjL : 0 ≤ backlogM w.hostJ rchL :=
    backlogM_windowPath_nonneg (hd.hostPaused_right j) hab _
  have htxL_nn : 0 ≤ txJL := localRedrawnM_nonneg (fun _ => hd.txJitterLevel_nonneg i _) _
  have hownL_nn : 0 ≤ ownJL := localRedrawnM_nonneg (fun _ => hd.jitterLevel_nonneg i j _) _
  have hrxL_nn : 0 ≤ rxJL := localRedrawnM_nonneg (fun _ => hd.rxJitterLevel_nonneg j _) _
  have hjSL_nn : 0 ≤ jScaleL := by
    dsimp only [jScaleL]
    have ha' : (0 : ℝ) ≤ if 0 < sbL then f.stormJitterFactor i j else 0 := by
      split_ifs; exact f.stormJitterFactor_nonneg i j; exact le_rfl
    have hc' : (0 : ℝ) ≤ if 0 < chbL then f.channelJitterFactor i j else 0 := by
      split_ifs; exact f.channelJitterFactor_nonneg i j; exact le_rfl
    linarith
  have htrL_nn : 0 ≤ travelL := by
    have := f.stormCoupling_nonneg i j; have := f.channelCoupling_nonneg i j
    have := hd.pktJitter_nonneg i j (pktSeq u)
    dsimp only [travelL, w, linkWindowData]; nlinarith
  have harr_eq : arr = rel + travel := by dsimp only [arr, travel]; ring
  have harrL_eq : arrL = min (relL + travelL) T := by
    dsimp only [arrL, travelL]; congr 1; ring
  have hslv : s_blk ≤ lv := by dsimp only [lv]; linarith
  have hlvrel : lv ≤ rel := by dsimp only [rel]; linarith
  have hrelarr : rel ≤ arr := by rw [harr_eq]; linarith
  have harrrch : arr ≤ rch := by dsimp only [rch]; linarith
  have hrchobs : rch ≤ obs := by dsimp only [obs]; linarith
  have e_lv : lvL = min lv T := by
    dsimp only [lvL, lv, w, linkWindowData]
    rw [hwin_eq (hd.hostPaused_monotone i) (hd.hostPaused_right i)
      gHI.1 gHI.2 s hs1 (hs2.trans hTb)]
  have e_rel : relL = min rel T := by
    refine min_add_min_cap e_lv hbm_lp hbm_lpL fun hlt => ?_
    have hlvEq : lvL = lv := by rw [e_lv, min_eq_left hlt.le]
    rw [hlvEq]
    exact hwin_eq (hd.linkPaused_monotone i j) (hd.linkPaused_right i j) gLP.1 gLP.2 lv
      hslv (hlt.le.trans hTb)
  have e_arr : arrL = min arr T := by
    rw [harrL_eq, harr_eq]
    refine min_add_min_cap e_rel htr_nn htrL_nn fun hlt => ?_
    have hlvT : lv ≤ T := hlvrel.trans hlt.le
    have hlvEq : lvL = lv := by rw [e_lv, min_eq_left hlvT]
    have hrelEq : relL = rel := by rw [e_rel, min_eq_left hlt.le]
    have hsbEq : sbL = sb := by
      dsimp only [sbL, sb, w, linkWindowData]; rw [hlvEq]
      exact hwin_eq (hd.mediumStorm_monotone i) (hd.mediumStorm_right i) gMS.1 gMS.2 lv
        hslv (hlvT.trans hTb)
    have hchbEq : chbL = chb := by
      dsimp only [chbL, chb, w, linkWindowData]; rw [hlvEq]
      exact hwin_eq hd.channelStorm_monotone hd.channelStorm_right gCS.1 gCS.2 (lv + c_ch)
        (by linarith) (by linarith)
    have htxEq : txJL = txJ := by
      dsimp only [txJL, txJ, w, linkWindowData]; rw [hlvEq]
      rw [localRedrawnM_eq_redrawn_of_not_bad
        (C := fun ω => (D ω).txJitterCount i) (L := fun ω => (D ω).txJitterLevel i)
        (hd.txJitterCount_monotone i) (hd.txJitterCount_right i) ha hslv (hlvT.trans hTb) gTx k]
      unfold evalRedrawnM redrawn; rw [valueAfter_eq (hd.txJitterCount_right i lv)]
    have hownEq : ownJL = ownJ := by
      dsimp only [ownJL, ownJ, w, linkWindowData]; rw [hrelEq]
      rw [localRedrawnM_eq_redrawn_of_not_bad
        (C := fun ω => (D ω).jitterCount i j) (L := fun ω => (D ω).jitterLevel i j)
        (hd.jitterCount_monotone i j) (hd.jitterCount_right i j)
        ha (hslv.trans hlvrel) (hlt.le.trans hTb) gOwn k]
      unfold evalRedrawnM redrawn; rw [valueAfter_eq (hd.jitterCount_right i j rel)]
    dsimp only [travelL, travel, jScaleL, jScale, w, linkWindowData]
    rw [hsbEq, hchbEq, htxEq, hownEq]
  have e_rch : rchL = min rch T := by
    refine min_add_min_cap e_arr hrx_nn hrxL_nn fun hlt => ?_
    have harrEq : arrL = arr := by rw [e_arr, min_eq_left hlt.le]
    dsimp only [rxJL, rxJ, w, linkWindowData]; rw [harrEq]
    rw [localRedrawnM_eq_redrawn_of_not_bad
      (C := fun ω => (D ω).rxJitterCount j) (L := fun ω => (D ω).rxJitterLevel j)
      (hd.rxJitterCount_monotone j) (hd.rxJitterCount_right j)
      ha (hslv.trans (hlvrel.trans hrelarr)) (hlt.le.trans hTb) gRx k]
    unfold evalRedrawnM redrawn; rw [valueAfter_eq (hd.rxJitterCount_right j arr)]
  have e_obs : obsL = min obs T := by
    refine min_add_min_cap e_rch hbm_hj hbm_hjL fun hlt => ?_
    have hrchEq : rchL = rch := by rw [e_rch, min_eq_left hlt.le]
    rw [hrchEq]
    exact hwin_eq (hd.hostPaused_monotone j) (hd.hostPaused_right j) gHJ.1 gHJ.2 rch
      (hslv.trans (hlvrel.trans (hrelarr.trans harrrch))) (hlt.le.trans hTb)
  change (if (0 < backlogM w.outage relL
            ∨ (w.dropped u = true ∨ ((0 < sbL ∨ 0 < chbL) ∧ 0 < backlogM w.stLoss lvL)))
          ∨ T ≤ obsL then none else some (obsL - s_blk))
      = if (0 < backlogM (d.outage i j) rel
            ∨ (d.dropped i j (pktSeq u) = true
              ∨ ((0 < sb ∨ 0 < chb) ∧ 0 < backlogM (d.stormLoss i j) lv)))
          ∨ T ≤ obs then none else some (obs - s_blk)
  rcases le_or_gt T obs with hge | hlt
  · have hobsL : obsL = T := by rw [e_obs, min_eq_right hge]
    rw [hobsL, ite_eq_left (Or.inr le_rfl), ite_eq_left (Or.inr hge)]
  · have hobsL : obsL = obs := by rw [e_obs, min_eq_left hlt.le]
    have hrelT : rel ≤ T := (hrelarr.trans (harrrch.trans hrchobs)).trans hlt.le
    have hlvT : lv ≤ T := hlvrel.trans hrelT
    have hlvEq : lvL = lv := by rw [e_lv, min_eq_left hlvT]
    have hrelEq : relL = rel := by rw [e_rel, min_eq_left hrelT]
    have houtEq : backlogM w.outage relL = backlogM (d.outage i j) rel := by
      rw [hrelEq]; exact hwin_eq (hd.outage_monotone i j) (hd.outage_right i j) gOut.1 gOut.2 rel
        (hslv.trans hlvrel) (hrelT.trans hTb)
    have hsbEq : sbL = sb := by
      dsimp only [sbL, sb, w, linkWindowData]; rw [hlvEq]
      exact hwin_eq (hd.mediumStorm_monotone i) (hd.mediumStorm_right i) gMS.1 gMS.2 lv
        hslv (hlvT.trans hTb)
    have hchbEq : chbL = chb := by
      dsimp only [chbL, chb, w, linkWindowData]; rw [hlvEq]
      exact hwin_eq hd.channelStorm_monotone hd.channelStorm_right gCS.1 gCS.2 (lv + c_ch)
        (by linarith) (by linarith)
    have hstlEq : backlogM w.stLoss lvL = backlogM (d.stormLoss i j) lv := by
      rw [hlvEq]; exact hwin_eq (hd.stormLoss_monotone i j) (hd.stormLoss_right i j) gSL.1 gSL.2 lv
        hslv (hlvT.trans hTb)
    rw [hobsL, houtEq, hsbEq, hchbEq, hstlEq]; rfl

end MixingFailureBounds

/-! ## Section 3 — Unconditional Epoch ERM Concentration & Risk Theorems -/

section UnconditionalEpochErm

/-! ### 3.1 Real-valued late indicators, capping invariance, and `SpeakerStats` measurability -/

/-- Cap a block delivery delay at `L_cap`: delays `≥ L_cap` become `none`. -/
def capOption (L_cap : ℝ) : Option ℝ → Option ℝ
  | none => none
  | some d => if L_cap ≤ d then none else some d

/-- Continuous-threshold late indicator on `Option ℝ`: `1` for `none` or `some d` with `x < d`,
and `0` for `some d` with `d ≤ x`. -/
def blockLateReal (x : ℝ) : Option ℝ → ℝ
  | none => 1
  | some d => if x < d then 1 else 0

theorem blockLateReal_piecewiseGrid_eq_blockLateInd (maxLat : ℝ) (o : Option ℝ)
    (j : Fin (gridSteps + 1)) :
    blockLateReal (piecewiseGrid maxLat j) o = blockLateInd maxLat o j := by
  cases o <;> simp only [blockLateReal, blockLateInd, latencyGrid_eq_piecewiseGrid]; rfl

theorem blockLateReal_mem_Icc (x : ℝ) (o : Option ℝ) :
    blockLateReal x o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => simp [blockLateReal]
  | some d => simp only [blockLateReal]; split_ifs <;> simp

theorem blockLateReal_antitone (o : Option ℝ) : Antitone fun x => blockLateReal x o := by
  intro x y hxy; cases o with
  | none => exact le_rfl
  | some d => simp only [blockLateReal]; split_ifs <;> linarith

theorem measurable_blockLateReal (x : ℝ) : Measurable (blockLateReal x) := by
  rw [show blockLateReal x = fun o : Option ℝ => o.elim (1 : ℝ) (fun d => if x < d then 1 else 0)
    by funext o; cases o <;> rfl]
  exact Unisono.Spec.StreamingWorld.RunMeasurable.measurable_option_elim measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      measurable_const measurable_const) measurable_id

theorem blockLateReal_capOption_eq {x L_cap : ℝ} (h : x < L_cap) (o : Option ℝ) :
    blockLateReal x (capOption L_cap o) = blockLateReal x o := by
  cases o with
  | none => rfl
  | some d =>
    simp only [capOption]; by_cases hd : L_cap ≤ d
    · rw [ite_eq_left hd]; simp only [blockLateReal, ite_eq_left (lt_of_lt_of_le h hd)]
    · rw [ite_eq_right hd]

theorem recordBlockObs_capOption {maxLat L_cap : ℝ} (hmax : 0 ≤ maxLat) (hcap : maxLat < L_cap)
    (s : SpeakerStats) (o : Option ℝ) :
    recordBlockObs maxLat s (capOption L_cap o) = recordBlockObs maxLat s o := by
  cases o with
  | none => rfl
  | some d =>
    simp only [capOption]; by_cases hd : L_cap ≤ d
    · rw [ite_eq_left hd]
      have hnone : bucketIdx maxLat d = none := by
        unfold bucketIdx; rw [List.find?_eq_none]
        intro j _; simp only [decide_eq_true_eq, not_le]
        rw [latencyGrid_eq_piecewiseGrid]
        have hle : piecewiseGrid maxLat j ≤ maxLat := piecewiseGrid_le_maxLat hmax j
        linarith
      simp only [recordBlockObs, SpeakerStats.recordRecovered, hnone,
        SpeakerStats.recordUnrecovered]
    · rw [ite_eq_right hd]

/-- Capping block observations strictly above `maxLat` leaves `statsOfEpochObs maxLat` literally
identical as a `SpeakerStats` value. -/
theorem statsOfEpochObs_map_capOption {maxLat L_cap : ℝ} (hmax : 0 ≤ maxLat)
    (hcap : maxLat < L_cap) (obs : List (Option ℝ)) :
    statsOfEpochObs maxLat (obs.map (capOption L_cap)) = statsOfEpochObs maxLat obs := by
  unfold statsOfEpochObs; rw [List.foldl_map]
  have h : ∀ (l : List (Option ℝ)) (s : SpeakerStats),
      l.foldl (fun a b => recordBlockObs maxLat a (capOption L_cap b)) s
        = l.foldl (recordBlockObs maxLat) s := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro s; rw [List.foldl_cons, List.foldl_cons, recordBlockObs_capOption hmax hcap, ih]
  exact h obs SpeakerStats.empty

theorem measurable_statsOfEpochObs (maxLat : ℝ) (N : ℕ) :
    Measurable fun obs : Fin N → Option ℝ => statsOfEpochObs maxLat (List.ofFn obs) := by
  have hrec : Measurable fun p : SpeakerStats × Option ℝ => recordBlockObs maxLat p.1 p.2 := by
    rw [show (fun p : SpeakerStats × Option ℝ => recordBlockObs maxLat p.1 p.2)
        = fun p => p.2.elim p.1.recordUnrecovered (fun d => p.1.recordRecovered maxLat d) by
      funext ⟨s, o⟩; cases o <;> rfl]
    exact Unisono.Spec.StreamingWorld.RunMeasurable.measurable_option_elim
      ((Measurable.of_discrete (f := SpeakerStats.recordUnrecovered)).comp measurable_fst)
      (measurable_speakerStats_recordRecovered maxLat
        (measurable_fst.comp measurable_fst) measurable_snd) measurable_snd
  have hfold : ∀ (n : ℕ), Measurable fun p : SpeakerStats × (Fin n → Option ℝ) =>
      (List.ofFn p.2).foldl (recordBlockObs maxLat) p.1 := by
    intro n; induction n with
    | zero => simpa using measurable_fst
    | succ n ih =>
      have heq : (fun p : SpeakerStats × (Fin (n + 1) → Option ℝ) =>
            (List.ofFn p.2).foldl (recordBlockObs maxLat) p.1)
          = fun p => (List.ofFn (fun k : Fin n => p.2 k.succ)).foldl (recordBlockObs maxLat)
              (recordBlockObs maxLat p.1 (p.2 0)) := by
        funext ⟨s, f⟩; rw [List.ofFn_succ, List.foldl_cons]
      rw [heq]
      exact ih.comp
        ((hrec.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
          (measurable_pi_iff.mpr fun k => (measurable_pi_apply k.succ).comp measurable_snd))
  exact (hfold N).comp (measurable_const.prodMk measurable_id)

/-! ### 3.2 Deterministic sender channel offset, realized split vector, and epoch schedules -/

/-- Deterministic channel-frame offset `(1 / 2) * f.roundTrip m.sender m.sender` at the sender. -/
def senderChannelOffset {H : Type} {R : ℕ} {m : Told H R} (f : Member m) : ℝ :=
  (1 / 2 : ℝ) * f.roundTrip m.sender m.sender

theorem senderChannelOffset_nonneg {H : Type} {R : ℕ} {m : Told H R} (f : Member m) :
    0 ≤ senderChannelOffset f :=
  mul_nonneg (by norm_num) (f.roundTrip_pos m.sender m.sender).le

theorem split_self_eq_half {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (ω : Ω) (h : H) : (D ω).split h h = 1 / 2 := by
  linarith [hD.split_swap ω h h]

/-- Realized one-way link propagation delay vector `r ↦ d.split m.sender (m.host r) * rtt`. -/
def speakerSplitDelay {H : Type} {R : ℕ} {m : Told H R} (f : Member m) (d : Draw H R)
    (r : Fin R) : ℝ :=
  d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)

theorem speakerSplitDelay_nonneg {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (r : Fin R) : 0 ≤ speakerSplitDelay f d r :=
  mul_nonneg (hd.split_mem m.sender (m.host r)).1.le (f.roundTrip_pos m.sender (m.host r)).le

/-- Multi-packet epoch transmission schedule and measurable block decoder for `R` speakers, `N`
blocks per epoch, and `M_pkt` transmitted packets per block (covering single-packet, `K`-attempt
ARQ, and `(k + r, k)` MDS-FEC + `K`-attempt ARQ). -/
structure EpochSchedule (R N M_pkt : ℕ) where
  s_blk : Fin N → Time
  sendTime : Fin R → Fin N → Fin M_pkt → Time
  pktSeq : Fin R → Fin N → Fin M_pkt → ℕ
  decode : (Fin M_pkt → Option ℝ) → Option ℝ
  decode_measurable : Measurable decode
  pktSeq_inj : ∀ r, Function.Injective fun p : Fin N × Fin M_pkt => pktSeq r p.1 p.2

/-- Single-packet (uncoded) epoch schedule specialization (`M_pkt = 1`, `decode v = v 0`). -/
def EpochSchedule.singlePacket {R N : ℕ} (s_blk : Fin N → Time) (pktSeq : Fin R → Fin N → ℕ)
    (hpkt : ∀ r, Function.Injective (pktSeq r)) : EpochSchedule R N 1 where
  s_blk := s_blk
  sendTime := fun _ k _ => s_blk k
  pktSeq := fun r k _ => pktSeq r k
  decode := fun v => v 0
  decode_measurable := measurable_pi_apply 0
  pktSeq_inj := fun r p₁ p₂ h => Prod.ext (hpkt r h) (Subsingleton.elim p₁.2 p₂.2)

/-- Window-spacing condition ensuring that every residue class modulo `mres + 1` has strictly
non-overlapping mixing windows `[s_blk k - W, s_blk k + L_cap + senderChannelOffset f]`. -/
structure EpochSchedule.WellSpaced {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (mres : ℕ) (W L_cap : Time) : Prop where
  W_nonneg : 0 ≤ W
  L_cap_nonneg : 0 ≤ L_cap
  s_blk_ge : ∀ k, W ≤ sch.s_blk k
  sendTime_mem : ∀ r k u,
    sch.s_blk k ≤ sch.sendTime r k u ∧ sch.sendTime r k u ≤ sch.s_blk k + L_cap
  sep : ∀ k₁ k₂ : Fin N, k₁.val + (mres + 1) ≤ k₂.val →
    sch.s_blk k₁ + L_cap + senderChannelOffset f ≤ sch.s_blk k₂ - W

/-- Capped decoded block delivery outcome under fixed link propagation vector `c_link`. -/
def trueBlockObs {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (d : Draw H R)
    (r : Fin R) (k : Fin N) (L_cap : ℝ) : Option ℝ :=
  sch.decode fun u =>
    trueCapDeliveryM f (c_link r) (senderChannelOffset f) d m.sender (m.host r)
      (sch.s_blk k) (sch.sendTime r k u) (sch.pktSeq r k u) L_cap

/-- Realized capped decoded block delivery outcome (using the draw's actual `Part.split`). -/
def realBlockObs {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (d : Draw H R) (r : Fin R) (k : Fin N) (L_cap : ℝ) :
    Option ℝ :=
  trueBlockObs f sch (speakerSplitDelay f d) d r k L_cap

/-- Window-local decoded block delivery outcome as a pure function of `w : LinkWindowData M_pkt`. -/
def localBlockObsOfWin {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (r : Fin R) (k : Fin N) (L_cap : ℝ)
    (w : LinkWindowData M_pkt) : Option ℝ :=
  sch.decode fun u =>
    localCapDelivery f (c_link r) (senderChannelOffset f) m.sender (m.host r) w
      (sch.s_blk k) (sch.sendTime r k u) u L_cap

/-- Window-local decoded block delivery outcome on `[s_blk k - W, s_blk k + L_cap + c_ch]`. -/
def localBlockObs {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (d : Draw H R)
    (r : Fin R) (k : Fin N) (W L_cap : Time) : Option ℝ :=
  localBlockObsOfWin f sch c_link r k L_cap
    (linkWindowData d m.sender (m.host r) (sch.s_blk k - W)
      (sch.s_blk k + L_cap + senderChannelOffset f) (sch.pktSeq r k) k.val)

/-- Per-speaker epoch `SpeakerStats` under fixed link propagation vector `c_link`. -/
def epochStatsOfSplit {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (maxLat : ℝ) (c_link : Fin R → ℝ) (d : Draw H R)
    (L_cap : ℝ) (r : Fin R) : SpeakerStats :=
  statsOfEpochObs maxLat (List.ofFn fun k => trueBlockObs f sch c_link d r k L_cap)

/-- Realized per-speaker epoch `SpeakerStats` on the draw's actual `Part.split`. -/
def realEpochStats {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (maxLat : ℝ) (d : Draw H R) (L_cap : ℝ) (r : Fin R) :
    SpeakerStats :=
  epochStatsOfSplit f sch maxLat (speakerSplitDelay f d) d L_cap r

/-- Realized-split-conditioned true epoch miss curve `r, x ↦ N⁻¹ ∑_k P[block k late at x | c]`. -/
def condEpochMissAt {H : Type} {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (P : Measure Ω) (D : Ω → Draw H R) (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (L_cap : ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ω, blockLateReal x (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P

/-- Unconditional marginal epoch miss curve of the full 24-part `StreamingWorld.Prior` (averaging
over random `Part.split`). -/
def marginalEpochMissAt {H : Type} {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (P : Measure Ω) (D : Ω → Draw H R) (f : Member m)
    (sch : EpochSchedule R N M_pkt) (L_cap : ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ω, blockLateReal x (realBlockObs f sch (D ω) r k L_cap) ∂P

/-- Uncapped real packet delivery outcome directly from `Draw.lost` and `Draw.observed`. -/
def uncappedPacketObs {H : Type} {R : ℕ} {m : Told H R} (f : Member m) (d : Draw H R)
    (r : Fin R) (s_blk s : Time) (q : ℕ) : Option ℝ := by
  classical
  exact if d.lost f m.sender (m.host r) s q then none
    else some (d.observed f m.sender (m.host r) s q - s_blk)

/-- Exact identity connecting `realEpochStats` to uncapped `Draw.lost`/`Draw.observed` whenever
`maxLat < L_cap` and `sch.decode` is cap-invariant at `L_cap`. -/
theorem realEpochStats_eq_uncapped {H : Type} {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (sch : EpochSchedule R N M_pkt) {maxLat L_cap : ℝ} (hmax : 0 ≤ maxLat) (hcap : maxLat < L_cap)
    (hdec : ∀ v : Fin M_pkt → Option ℝ,
      capOption L_cap (sch.decode fun u => capOption L_cap (v u)) = capOption L_cap (sch.decode v))
    (ω : Ω) (r : Fin R) :
    realEpochStats f sch maxLat (D ω) L_cap r
      = statsOfEpochObs maxLat (List.ofFn fun k =>
          sch.decode fun u => uncappedPacketObs f (D ω) r (sch.s_blk k)
            (sch.sendTime r k u) (sch.pktSeq r k u)) := by
  classical
  have hch : (D ω).split m.sender m.sender * f.roundTrip m.sender m.sender
      = senderChannelOffset f := by
    rw [split_self_eq_half hD ω m.sender]; rfl
  have hpkt : ∀ k u, trueCapDeliveryM f (speakerSplitDelay f (D ω) r) (senderChannelOffset f)
        (D ω) m.sender (m.host r) (sch.s_blk k) (sch.sendTime r k u) (sch.pktSeq r k u) L_cap
      = capOption L_cap (uncappedPacketObs f (D ω) r (sch.s_blk k)
          (sch.sendTime r k u) (sch.pktSeq r k u)) := fun k u => by
    have h1 := trueCapDeliveryM_eq_real (hD.shaped ω) m.sender (m.host r) (sch.s_blk k)
      (sch.sendTime r k u) (sch.pktSeq r k u) L_cap
    rw [hch] at h1; unfold speakerSplitDelay uncappedPacketObs; rw [h1]
    by_cases hl : (D ω).lost f m.sender (m.host r) (sch.sendTime r k u) (sch.pktSeq r k u)
    · simp [hl, capOption]
    · simp only [hl, false_or, ↓reduceIte, capOption]
      by_cases hle : L_cap ≤ (D ω).observed f m.sender (m.host r) (sch.sendTime r k u)
          (sch.pktSeq r k u) - sch.s_blk k
      · rw [ite_eq_left (by linarith), ite_eq_left hle]
      · rw [ite_eq_right (by linarith), ite_eq_right hle]
  unfold realEpochStats epochStatsOfSplit
  rw [← statsOfEpochObs_map_capOption hmax hcap,
    ← statsOfEpochObs_map_capOption hmax hcap
      (obs := List.ofFn fun k => sch.decode fun u => uncappedPacketObs f (D ω) r
        (sch.s_blk k) (sch.sendTime r k u) (sch.pktSeq r k u))]
  congr 1; simp only [List.map_ofFn]; congr 1; funext k
  simp only [Function.comp_apply, trueBlockObs, hpkt, hdec]

/-! ### 3.3 Non-split network bundle `NetDraw` & joint measurability -/

private structure NetDraw (R N M_pkt : ℕ) where
  hostS : Time → ℝ
  hostR : Fin R → Time → ℝ
  linkP : Fin R → Time → ℝ
  outage : Fin R → Time → ℝ
  medSt : Time → ℝ
  chanSt : Time → ℝ
  stLoss : Fin R → Time → ℝ
  txC : Time → ℝ
  txL : ℤ → ℝ
  lkC : Fin R → Time → ℝ
  lkL : Fin R → ℤ → ℝ
  rxC : Fin R → Time → ℝ
  rxL : Fin R → ℤ → ℝ
  pktJit : Fin R → ℕ → ℝ
  dropped : Fin R → Fin N → Fin M_pkt → Bool

private abbrev NetDrawTuple (R N M_pkt : ℕ) :=
  ((Time → ℝ) × (Fin R → Time → ℝ) × (Fin R → Time → ℝ) × (Fin R → Time → ℝ))
  × ((Time → ℝ) × (Time → ℝ) × (Fin R → Time → ℝ))
  × (((Time → ℝ) × (ℤ → ℝ)) × ((Fin R → Time → ℝ) × (Fin R → ℤ → ℝ)))
  × (((Fin R → Time → ℝ) × (Fin R → ℤ → ℝ))
    × ((Fin R → ℕ → ℝ) × (Fin R → Fin N → Fin M_pkt → Bool)))

private def NetDraw.toTuple {R N M_pkt : ℕ} (nd : NetDraw R N M_pkt) : NetDrawTuple R N M_pkt :=
  ((nd.hostS, nd.hostR, nd.linkP, nd.outage),
   (nd.medSt, nd.chanSt, nd.stLoss),
   ((nd.txC, nd.txL), (nd.lkC, nd.lkL)),
   ((nd.rxC, nd.rxL), (nd.pktJit, nd.dropped)))

private def NetDraw.ofTuple {R N M_pkt : ℕ} (t : NetDrawTuple R N M_pkt) : NetDraw R N M_pkt where
  hostS := t.1.1
  hostR := t.1.2.1
  linkP := t.1.2.2.1
  outage := t.1.2.2.2
  medSt := t.2.1.1
  chanSt := t.2.1.2.1
  stLoss := t.2.1.2.2
  txC := t.2.2.1.1.1
  txL := t.2.2.1.1.2
  lkC := t.2.2.1.2.1
  lkL := t.2.2.1.2.2
  rxC := t.2.2.2.1.1
  rxL := t.2.2.2.1.2
  pktJit := t.2.2.2.2.1
  dropped := t.2.2.2.2.2

private instance (R N M_pkt : ℕ) : MeasurableSpace (NetDraw R N M_pkt) :=
  MeasurableSpace.comap (NetDraw.toTuple (R := R) (N := N) (M_pkt := M_pkt)) inferInstance

private theorem measurable_netDraw_ofTuple (R N M_pkt : ℕ) :
    Measurable (NetDraw.ofTuple (R := R) (N := N) (M_pkt := M_pkt)) :=
  measurable_iff_comap_le.mpr <| by
    change MeasurableSpace.comap NetDraw.ofTuple
      (MeasurableSpace.comap NetDraw.toTuple inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact le_of_eq MeasurableSpace.comap_id

private theorem measurable_netDraw_iff {α : Type} [MeasurableSpace α] {R N M_pkt : ℕ}
    {g : α → NetDraw R N M_pkt} :
    Measurable g ↔ Measurable fun a => (g a).toTuple := by
  rw [measurable_iff_comap_le, measurable_iff_comap_le]
  change MeasurableSpace.comap g (MeasurableSpace.comap NetDraw.toTuple inferInstance) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp]; rfl

private def netDrawOfDraw {H : Type} {R N M_pkt : ℕ} (m : Told H R)
    (sch : EpochSchedule R N M_pkt) (d : Draw H R) : NetDraw R N M_pkt where
  hostS := d.hostPaused m.sender
  hostR := fun r => d.hostPaused (m.host r)
  linkP := fun r => d.linkPaused m.sender (m.host r)
  outage := fun r => d.outage m.sender (m.host r)
  medSt := d.mediumStorm m.sender
  chanSt := d.channelStorm
  stLoss := fun r => d.stormLoss m.sender (m.host r)
  txC := d.txJitterCount m.sender
  txL := d.txJitterLevel m.sender
  lkC := fun r => d.jitterCount m.sender (m.host r)
  lkL := fun r => d.jitterLevel m.sender (m.host r)
  rxC := fun r => d.rxJitterCount (m.host r)
  rxL := fun r => d.rxJitterLevel (m.host r)
  pktJit := fun r => d.pktJitter m.sender (m.host r)
  dropped := fun r k u => d.dropped m.sender (m.host r) (sch.pktSeq r k u)

private theorem measurable_netDrawOfDraw {H : Type} {R N M_pkt : ℕ} (m : Told H R)
    (sch : EpochSchedule R N M_pkt) :
    Measurable (netDrawOfDraw m sch) := by
  rw [measurable_netDraw_iff]
  let i := m.sender
  have h1 : Measurable fun d : Draw H R => d.hostPaused i :=
    (measurable_pi_apply i).comp measurable_draw_hostPaused
  have h2 : Measurable fun d : Draw H R => fun r' => d.hostPaused (m.host r') :=
    measurable_pi_iff.mpr fun r' =>
      (measurable_pi_apply (m.host r')).comp measurable_draw_hostPaused
  have h3 : Measurable fun d : Draw H R => fun r' => d.linkPaused i (m.host r') :=
    measurable_pi_iff.mpr fun r' => (measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply i).comp measurable_draw_linkPaused)
  have h4 : Measurable fun d : Draw H R => fun r' => d.outage i (m.host r') :=
    measurable_pi_iff.mpr fun r' => (measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply i).comp measurable_draw_outage)
  have h5 : Measurable fun d : Draw H R => d.mediumStorm i :=
    (measurable_pi_apply i).comp measurable_draw_mediumStorm
  have h6 : Measurable fun d : Draw H R => d.channelStorm :=
    measurable_draw_channelStorm
  have h7 : Measurable fun d : Draw H R => fun r' => d.stormLoss i (m.host r') :=
    measurable_pi_iff.mpr fun r' => (measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply i).comp measurable_draw_stormLoss)
  have h8 : Measurable fun d : Draw H R => d.txJitterCount i :=
    (measurable_pi_apply i).comp measurable_draw_txJitterCount
  have h9 : Measurable fun d : Draw H R => d.txJitterLevel i :=
    (measurable_pi_apply i).comp measurable_draw_txJitterLevel
  have h10 : Measurable fun d : Draw H R => fun r' => d.jitterCount i (m.host r') :=
    measurable_pi_iff.mpr fun r' => (measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply i).comp measurable_draw_jitterCount)
  have h11 : Measurable fun d : Draw H R => fun r' => d.jitterLevel i (m.host r') :=
    measurable_pi_iff.mpr fun r' => (measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply i).comp measurable_draw_jitterLevel)
  have h12 : Measurable fun d : Draw H R => fun r' => d.rxJitterCount (m.host r') :=
    measurable_pi_iff.mpr fun r' =>
      (measurable_pi_apply (m.host r')).comp measurable_draw_rxJitterCount
  have h13 : Measurable fun d : Draw H R => fun r' => d.rxJitterLevel (m.host r') :=
    measurable_pi_iff.mpr fun r' =>
      (measurable_pi_apply (m.host r')).comp measurable_draw_rxJitterLevel
  have h14 : Measurable fun d : Draw H R => fun r' => d.pktJitter i (m.host r') :=
    measurable_pi_iff.mpr fun r' => (measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply i).comp measurable_draw_pktJitter)
  have h15 : Measurable fun d : Draw H R =>
      fun r' k u => d.dropped i (m.host r') (sch.pktSeq r' k u) :=
    measurable_pi_iff.mpr fun r' => measurable_pi_iff.mpr fun k =>
      measurable_pi_iff.mpr fun u => (measurable_pi_apply (sch.pktSeq r' k u)).comp
        ((measurable_pi_apply (m.host r')).comp
          ((measurable_pi_apply i).comp measurable_draw_dropped))
  exact (h1.prodMk (h2.prodMk (h3.prodMk h4))).prodMk
    ((h5.prodMk (h6.prodMk h7)).prodMk
      (((h8.prodMk h9).prodMk (h10.prodMk h11)).prodMk
        ((h12.prodMk h13).prodMk (h14.prodMk h15))))

private def trueCapDeliveryMOfNet {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (nd : NetDraw R N M_pkt)
    (r : Fin R) (k : Fin N) (u : Fin M_pkt) (L_cap : ℝ) : Option ℝ := by
  classical
  let s_blk := sch.s_blk k; let s := sch.sendTime r k u; let q := sch.pktSeq r k u
  let lv := s + backlogM nd.hostS s
  let rel := lv + backlogM (nd.linkP r) lv
  let sb := backlogM nd.medSt lv
  let chb := backlogM nd.chanSt (lv + senderChannelOffset f)
  let jScale := 1 + (if 0 < sb then f.stormJitterFactor m.sender (m.host r) else 0)
    + (if 0 < chb then f.channelJitterFactor m.sender (m.host r) else 0)
  let arr := rel + f.stormCoupling m.sender (m.host r) * sb
    + f.channelCoupling m.sender (m.host r) * chb + evalRedrawnM nd.txC nd.txL lv + c_link r
    + jScale * evalRedrawnM (nd.lkC r) (nd.lkL r) rel + nd.pktJit r q
  let rch := arr + evalRedrawnM (nd.rxC r) (nd.rxL r) arr
  let obs := rch + backlogM (nd.hostR r) rch
  let lost : Prop := 0 < backlogM (nd.outage r) rel
    ∨ (nd.dropped r k u = true ∨ ((0 < sb ∨ 0 < chb) ∧ 0 < backlogM (nd.stLoss r) lv))
  exact if lost ∨ s_blk + L_cap ≤ obs then none else some (obs - s_blk)

private theorem trueCapDeliveryMOfNet_eq {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (d : Draw H R)
    (r : Fin R) (k : Fin N) (u : Fin M_pkt) (L_cap : ℝ) :
    trueCapDeliveryMOfNet f sch c_link (netDrawOfDraw m sch d) r k u L_cap
      = trueCapDeliveryM f (c_link r) (senderChannelOffset f) d m.sender (m.host r)
          (sch.s_blk k) (sch.sendTime r k u) (sch.pktSeq r k u) L_cap := rfl

private theorem trueBlockObs_eq_net {H : Type} {R N M_pkt : ℕ} {m : Told H R} (f : Member m)
    (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (d : Draw H R)
    (r : Fin R) (k : Fin N) (L_cap : ℝ) :
    trueBlockObs f sch c_link d r k L_cap
      = sch.decode fun u =>
          trueCapDeliveryMOfNet f sch c_link (netDrawOfDraw m sch d) r k u L_cap := rfl

private theorem measurable_trueCapDeliveryMOfNet {H : Type} {R N M_pkt : ℕ} {m : Told H R}
    (f : Member m) (sch : EpochSchedule R N M_pkt) (r : Fin R) (k : Fin N) (u : Fin M_pkt)
    (L_cap : ℝ) :
    Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt =>
      trueCapDeliveryMOfNet f sch q.1 q.2 r k u L_cap := by
  classical
  have htup : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.toTuple :=
    (Measurable.of_comap_le le_rfl).comp measurable_snd
  have hhostS : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.hostS :=
    (by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.1.1).comp htup
  have hhostR : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.hostR r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.1.2.1).comp htup)
  have hlinkP : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.linkP r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.1.2.2.1).comp htup)
  have hout : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.outage r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.1.2.2.2).comp htup)
  have hmed : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.medSt :=
    (by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.1.1).comp htup
  have hchan : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.chanSt :=
    (by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.1.2.1).comp htup
  have hstl : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.stLoss r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.1.2.2).comp htup)
  have htxC : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.txC :=
    (by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.1.1.1).comp htup
  have htxL : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.txL :=
    (by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.1.1.2).comp htup
  have hlkC : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.lkC r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.1.2.1).comp htup)
  have hlkL : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.lkL r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.1.2.2).comp htup)
  have hrxC : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.rxC r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.2.1.1).comp htup)
  have hrxL : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.rxL r :=
    (measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.2.1.2).comp htup)
  have hpkt : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt =>
      q.2.pktJit r (sch.pktSeq r k u) :=
    (measurable_pi_apply (sch.pktSeq r k u)).comp ((measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.2.2.1).comp htup))
  have hdrop : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.2.dropped r k u :=
    (measurable_pi_apply u).comp ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp
      ((by fun_prop : Measurable fun t : NetDrawTuple R N M_pkt => t.2.2.2.2.2).comp htup)))
  have hcr : Measurable fun q : (Fin R → ℝ) × NetDraw R N M_pkt => q.1 r :=
    (measurable_pi_apply r).comp measurable_fst
  let s := sch.sendTime r k u
  let lv : (Fin R → ℝ) × NetDraw R N M_pkt → Time := fun q => s + backlogM q.2.hostS s
  have hlv : Measurable lv :=
    measurable_const.add (mix_measurable_backlogM_comp hhostS measurable_const)
  let rel : (Fin R → ℝ) × NetDraw R N M_pkt → Time := fun q => lv q + backlogM (q.2.linkP r) (lv q)
  have hrel : Measurable rel := hlv.add (mix_measurable_backlogM_comp hlinkP hlv)
  let sb : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ := fun q => backlogM q.2.medSt (lv q)
  have hsb : Measurable sb := mix_measurable_backlogM_comp hmed hlv
  let chb : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ :=
    fun q => backlogM q.2.chanSt (lv q + senderChannelOffset f)
  have hchb : Measurable chb := mix_measurable_backlogM_comp hchan (hlv.add measurable_const)
  let jS : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ := fun q =>
    1 + (if 0 < sb q then f.stormJitterFactor m.sender (m.host r) else 0)
      + (if 0 < chb q then f.channelJitterFactor m.sender (m.host r) else 0)
  have hjS : Measurable jS :=
    (measurable_const.add (Measurable.ite (measurableSet_lt measurable_const hsb)
      measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const)
  let arr : (Fin R → ℝ) × NetDraw R N M_pkt → Time := fun q =>
    rel q + f.stormCoupling m.sender (m.host r) * sb q
      + f.channelCoupling m.sender (m.host r) * chb q + evalRedrawnM q.2.txC q.2.txL (lv q) + q.1 r
      + jS q * evalRedrawnM (q.2.lkC r) (q.2.lkL r) (rel q) + q.2.pktJit r (sch.pktSeq r k u)
  have harr : Measurable arr :=
    ((((((hrel.add (hsb.const_mul _)).add (hchb.const_mul _)).add
      (mix_measurable_evalRedrawnM_comp htxC htxL hlv)).add hcr).add
      (hjS.mul (mix_measurable_evalRedrawnM_comp hlkC hlkL hrel))).add hpkt)
  let rch : (Fin R → ℝ) × NetDraw R N M_pkt → Time :=
    fun q => arr q + evalRedrawnM (q.2.rxC r) (q.2.rxL r) (arr q)
  have hrch : Measurable rch := harr.add (mix_measurable_evalRedrawnM_comp hrxC hrxL harr)
  let obs : (Fin R → ℝ) × NetDraw R N M_pkt → Time :=
    fun q => rch q + backlogM (q.2.hostR r) (rch q)
  have hobs : Measurable obs := hrch.add (mix_measurable_backlogM_comp hhostR hrch)
  have houtM := mix_measurable_backlogM_comp hout hrel
  have hstlM := mix_measurable_backlogM_comp hstl hlv
  have hcond : MeasurableSet {q : (Fin R → ℝ) × NetDraw R N M_pkt |
      (0 < backlogM (q.2.outage r) (rel q)
        ∨ (q.2.dropped r k u = true
          ∨ ((0 < sb q ∨ 0 < chb q) ∧ 0 < backlogM (q.2.stLoss r) (lv q))))
      ∨ sch.s_blk k + L_cap ≤ obs q} :=
    ((measurableSet_lt measurable_const houtM).union
      ((measurableSet_eq_fun hdrop measurable_const).union
        (((measurableSet_lt measurable_const hsb).union
          (measurableSet_lt measurable_const hchb)).inter
          (measurableSet_lt measurable_const hstlM)))).union
      (measurableSet_le measurable_const hobs)
  unfold trueCapDeliveryMOfNet
  exact Measurable.ite hcond measurable_const
    (Unisono.Spec.StreamingWorld.RunMeasurable.measurable_some.comp (hobs.sub measurable_const))

private theorem aemeasurable_and_indepFun_split_netDraw {H : Type} [DecidableEq H]
    {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt) :
    AEMeasurable (fun ω => speakerSplitDelay f (D ω)) P
      ∧ AEMeasurable (fun ω => netDrawOfDraw m sch (D ω)) P
      ∧ IndepFun (fun ω => speakerSplitDelay f (D ω)) (fun ω => netDrawOfDraw m sch (D ω)) P := by
  let o := refOrientation H
  let S_sp : Set (Part H R) := {p | ∃ z, p = .split z}
  let S_net : Set (Part H R) := S_spᶜ
  let φ_sp : ((p : S_sp) → p.1.Val) → Fin R → ℝ := fun x r =>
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
        exact measurable_pi_apply (⟨.split _, ⟨_, rfl⟩⟩ : S_sp)
      · simp only [ite_eq_right ho]
        exact measurable_const.sub (measurable_pi_apply (⟨.split _, ⟨_, rfl⟩⟩ : S_sp))
  have hφ_sp_eq : ∀ ω, φ_sp (fun p => (D ω).part o p.1) = speakerSplitDelay f (D ω) := fun ω => by
    funext r; unfold φ_sp speakerSplitDelay; congr 1
    by_cases h : m.sender = m.host r
    · rw [dite_eq_left h, h, split_self_eq_half hD ω]
    · rw [dite_eq_right h]
      set z := pairOf m.sender (m.host r) h
      rcases Sym2.eq_iff.mp (o z).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1]; dsimp only [Draw.part]; rw [h1, h2]
      · have hne : (o z).1.1 ≠ m.sender := by rw [h1]; exact Ne.symm h
        rw [ite_eq_right hne]; dsimp only [Draw.part]; rw [h1, h2]
        linarith [hD.split_swap ω m.sender (m.host r)]
  let φ_net : ((p : S_net) → p.1.Val) → NetDraw R N M_pkt := fun x =>
    { hostS := x ⟨.hostPaused m.sender, by rintro ⟨_, h⟩; cases h⟩
      hostR := fun r => x ⟨.hostPaused (m.host r), by rintro ⟨_, h⟩; cases h⟩
      linkP := fun r => x ⟨.linkPaused m.sender (m.host r), by rintro ⟨_, h⟩; cases h⟩
      outage := fun r => x ⟨.outage m.sender (m.host r), by rintro ⟨_, h⟩; cases h⟩
      medSt := x ⟨.mediumStorm m.sender, by rintro ⟨_, h⟩; cases h⟩
      chanSt := x ⟨.channelStorm, by rintro ⟨_, h⟩; cases h⟩
      stLoss := fun r => x ⟨.stormLoss m.sender (m.host r), by rintro ⟨_, h⟩; cases h⟩
      txC := x ⟨.txJitterCount m.sender, by rintro ⟨_, h⟩; cases h⟩
      txL := x ⟨.txJitterLevel m.sender, by rintro ⟨_, h⟩; cases h⟩
      lkC := fun r => x ⟨.jitterCount m.sender (m.host r), by rintro ⟨_, h⟩; cases h⟩
      lkL := fun r => x ⟨.jitterLevel m.sender (m.host r), by rintro ⟨_, h⟩; cases h⟩
      rxC := fun r => x ⟨.rxJitterCount (m.host r), by rintro ⟨_, h⟩; cases h⟩
      rxL := fun r => x ⟨.rxJitterLevel (m.host r), by rintro ⟨_, h⟩; cases h⟩
      pktJit := fun r => x ⟨.pktJitter m.sender (m.host r), by rintro ⟨_, h⟩; cases h⟩
      dropped := fun r k u => x ⟨.dropped m.sender (m.host r) (sch.pktSeq r k u),
        by rintro ⟨_, h⟩; cases h⟩ }
  have hφ_net_m : Measurable φ_net := by
    have hp : ∀ (q : Part H R) (hq : q ∈ S_net),
        Measurable fun x : (p : S_net) → p.1.Val => x ⟨q, hq⟩ :=
      fun q hq => measurable_pi_apply (⟨q, hq⟩ : S_net)
    have htup : Measurable fun x : (p : S_net) → p.1.Val => (φ_net x).toTuple :=
      (((hp _ _).prodMk ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
        ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
          (measurable_pi_iff.mpr fun _ => hp _ _)))).prodMk
        (((hp _ _).prodMk ((hp _ _).prodMk (measurable_pi_iff.mpr fun _ => hp _ _))).prodMk
          ((((hp _ _).prodMk (hp _ _)).prodMk
            ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
              (measurable_pi_iff.mpr fun _ => hp _ _))).prodMk
            (((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
              (measurable_pi_iff.mpr fun _ => hp _ _)).prodMk
              ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
                (measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ =>
                  measurable_pi_iff.mpr fun _ => hp _ _))))))
    exact (measurable_netDraw_ofTuple R N M_pkt).comp htup
  have hsp_ae : AEMeasurable (fun ω => speakerSplitDelay f (D ω)) P :=
    aemeasurable_pi_iff.mpr fun r => by
      have h : (fun ω => speakerSplitDelay f (D ω) r)
          = fun ω => φ_sp (fun p => (D ω).part o p.1) r :=
        funext fun ω => (congrFun (hφ_sp_eq ω) r).symm
      rw [h]; unfold φ_sp; refine AEMeasurable.mul_const ?_ _
      by_cases hne : m.sender = m.host r
      · simp only [dite_eq_left hne]; exact aemeasurable_const
      · simp only [dite_eq_right hne]
        by_cases ho : (o (pairOf m.sender (m.host r) hne)).1.1 = m.sender
        · simp only [ite_eq_left ho]; exact mix_aemeasurable_part hD o _
        · simp only [ite_eq_right ho]; exact aemeasurable_const.sub (mix_aemeasurable_part hD o _)
  have hnet_ae : AEMeasurable (fun ω => netDrawOfDraw m sch (D ω)) P := by
    have h1 := (hD.hostPaused_law m.sender).aemeasurable_path
    have h2 := aemeasurable_pi_iff.mpr fun r => (hD.hostPaused_law (m.host r)).aemeasurable_path
    have h3 := aemeasurable_pi_iff.mpr fun r =>
      (hD.linkPaused_law m.sender (m.host r)).aemeasurable_path
    have h4 := aemeasurable_pi_iff.mpr fun r =>
      (hD.outage_law m.sender (m.host r)).aemeasurable_path
    have h5 := (hD.mediumStorm_law m.sender).aemeasurable_path
    have h6 := hD.channelStorm_law.aemeasurable_path
    have h7 := aemeasurable_pi_iff.mpr fun r =>
      (hD.stormLoss_law m.sender (m.host r)).aemeasurable_path
    have h8 := (hD.txJitterCount_law m.sender).aemeasurable_path
    have h9 := (hD.txJitterLevel_law m.sender).aemeasurable
    have h10 := aemeasurable_pi_iff.mpr fun r =>
      (hD.jitterCount_law m.sender (m.host r)).aemeasurable_path
    have h11 := aemeasurable_pi_iff.mpr fun r =>
      (hD.jitterLevel_law m.sender (m.host r)).aemeasurable
    have h12 := aemeasurable_pi_iff.mpr fun r => (hD.rxJitterCount_law (m.host r)).aemeasurable_path
    have h13 := aemeasurable_pi_iff.mpr fun r => (hD.rxJitterLevel_law (m.host r)).aemeasurable
    have h14 := aemeasurable_pi_iff.mpr fun r => (hD.pktJitter_law m.sender (m.host r)).aemeasurable
    have h15 := aemeasurable_pi_iff.mpr fun r => aemeasurable_pi_iff.mpr fun k =>
      aemeasurable_pi_iff.mpr fun u =>
        (hD.dropped_law m.sender (m.host r) (sch.pktSeq r k u)).aemeasurable
    have hpt : AEMeasurable (fun ω => (netDrawOfDraw m sch (D ω)).toTuple) P :=
      ((h1.prodMk (h2.prodMk (h3.prodMk h4))).prodMk
        ((h5.prodMk (h6.prodMk h7)).prodMk
          (((h8.prodMk h9).prodMk (h10.prodMk h11)).prodMk
            ((h12.prodMk h13).prodMk (h14.prodMk h15)))))
    exact (measurable_netDraw_ofTuple R N M_pkt).comp_aemeasurable hpt
  refine ⟨hsp_ae, hnet_ae, ?_⟩
  exact (mix_indepFun_parts_of_disjoint hD o (S₁ := S_sp) (S₂ := S_net) disjoint_compl_right
    hφ_sp_m hφ_net_m).congr (ae_of_all _ hφ_sp_eq) (ae_of_all _ fun _ => rfl)

/-! ### 3.4 Epoch mixing-failure rate, residue-class independence, and fixed-split ERM bounds -/

/-- Sum of per-speaker single-block mixing-failure probabilities on guard window width `W`. -/
def epochLinkMixRate {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)) (W : ℝ) : ℝ :=
  ∑ r : Fin R, (spec r).blockFailProb W

/-- Union-bound epoch mixing-failure probability over all `R` speakers and `N` blocks. -/
def epochMixProb {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)) (N : ℕ) (W : ℝ) : ℝ :=
  (N : ℝ) * epochLinkMixRate spec W

theorem epochLinkMixRate_nonneg {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)) (W : ℝ) :
    0 ≤ epochLinkMixRate spec W :=
  Finset.sum_nonneg fun r _ => (spec r).blockFailProb_nonneg W

theorem epochMixProb_nonneg {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)) (N : ℕ) (W : ℝ) :
    0 ≤ epochMixProb spec N W :=
  mul_nonneg (Nat.cast_nonneg N) (epochLinkMixRate_nonneg spec W)

/-- Bad mixing event for an entire `N`-block epoch across all `R` speakers. -/
def epochMixBad {H : Type} {R N M_pkt : ℕ} {Ω : Type} {m : Told H R} {f : Member m}
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)) (D : Ω → Draw H R)
    (sch : EpochSchedule R N M_pkt) (W : Time) : Set Ω :=
  ⋃ r : Fin R, ⋃ k : Fin N, linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k)

theorem measure_epochMixBad_le {H : Type} {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)) (sch : EpochSchedule R N M_pkt)
    {W : Time} (hW : 0 ≤ W) :
    P (epochMixBad spec D sch W) ≤ ENNReal.ofReal (epochMixProb spec N W) := by
  have h1 : P (epochMixBad spec D sch W)
      ≤ ∑ r : Fin R, ∑ _k : Fin N, ENNReal.ofReal ((spec r).blockFailProb W) :=
    (measure_iUnion_fintype_le _ _).trans <| Finset.sum_le_sum fun r _ =>
      (measure_iUnion_fintype_le _ _).trans <| Finset.sum_le_sum fun k _ => by
        simpa only [sub_sub_cancel] using
          measure_linkMixBad_le hD (spec r) (a := sch.s_blk k - W) (s := sch.s_blk k) (by linarith)
  refine h1.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun r _ => (spec r).blockFailProb_nonneg W),
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  rfl

private theorem measurable_snd_of_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : α × β → γ} (hg : Measurable g) (a : α) :
    Measurable fun b => g (a, b) :=
  hg.comp (measurable_const.prodMk measurable_id)

private theorem measurable_localBlockObsOfWin {H : Type} {R N M_pkt : ℕ} {m : Told H R}
    (f : Member m) (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ)
    (r : Fin R) (k : Fin N) (L_cap : ℝ) :
    Measurable (localBlockObsOfWin f sch c_link r k L_cap) := by
  unfold localBlockObsOfWin
  exact sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
    measurable_snd_of_prod
      (measurable_localCapDelivery f (senderChannelOffset f) m.sender (m.host r)
        (sch.s_blk k) (sch.sendTime r k u) u L_cap) (c_link r))

/-- Exact residue-class independence of the window-local block late indicators directly from
`StreamingWorld.Prior` (no mixing assumption). -/
theorem iIndepFun_localBlockMiss_residueClass {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt)
    {mres : ℕ} {W L_cap : Time} (hws : sch.WellSpaced f mres W L_cap)
    (c_link : Fin R → ℝ) (maxLat : ℝ) (r : Fin R) (j : Fin (gridSteps + 1))
    (b : Fin (mres + 1)) :
    iIndepFun (fun k : {k : Fin N // residueClass mres k = b} =>
      fun ω => blockLateInd maxLat (localBlockObs f sch c_link (D ω) r k.1 W L_cap) j) P := by
  let ι := {k : Fin N // residueClass mres k = b}
  let code : ι → ℕ := fun k => k.1.val
  have hcode : Function.Injective code := fun k₁ k₂ h => Subtype.ext (Fin.ext h)
  have hord : ∀ k₁ k₂ : ι, code k₁ < code k₂ →
      sch.s_blk k₁.1 + L_cap + senderChannelOffset f ≤ sch.s_blk k₂.1 - W := by
    intro k₁ k₂ hlt
    dsimp only [code] at hlt
    have hm1 : k₁.1.val % (mres + 1) = b.val := congrArg Fin.val k₁.2
    have hm2 : k₂.1.val % (mres + 1) = b.val := congrArg Fin.val k₂.2
    have hd1 : (mres + 1) * (k₁.1.val / (mres + 1)) + b.val = k₁.1.val := by
      rw [← hm1]; exact Nat.div_add_mod _ _
    have hd2 : (mres + 1) * (k₂.1.val / (mres + 1)) + b.val = k₂.1.val := by
      rw [← hm2]; exact Nat.div_add_mod _ _
    have hdiv : k₁.1.val / (mres + 1) + 1 ≤ k₂.1.val / (mres + 1) := by
      by_contra hge; push Not at hge
      have hmul : (mres + 1) * (k₂.1.val / (mres + 1)) ≤ (mres + 1) * (k₁.1.val / (mres + 1)) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hge)
      omega
    have hstep : k₁.1.val + (mres + 1) ≤ k₂.1.val := by
      have hmul : (mres + 1) * (k₁.1.val / (mres + 1) + 1)
          ≤ (mres + 1) * (k₂.1.val / (mres + 1)) := Nat.mul_le_mul_left _ hdiv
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
  have hbl : Measurable fun o : Option ℝ => blockLateInd maxLat o j := by
    rw [show (fun o => blockLateInd maxLat o j) = blockLateReal (piecewiseGrid maxLat j)
      by funext o; exact (blockLateReal_piecewiseGrid_eq_blockLateInd maxLat o j).symm]
    exact measurable_blockLateReal _
  exact hwin.comp (fun k w => blockLateInd maxLat (localBlockObsOfWin f sch c_link r k.1 L_cap w) j)
    fun k => hbl.comp (measurable_localBlockObsOfWin f sch c_link r k.1 L_cap)

/-! ### 3.5 Fixed-split concentration & ERM risk bounds directly from `Prior` -/

private theorem aemeasurable_linkWindowData {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) (a b : Time) (pktSeq : Fin M_pkt → ℕ) (k : ℕ) :
    AEMeasurable (fun ω => linkWindowData (D ω) i j a b pktSeq k) P := by
  have hm := measurable_windowPath a b
  have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  have hloc : ∀ {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}, AEMeasurable C P → AEMeasurable L P →
      AEMeasurable (fun ω => localLevel (C ω) (L ω) a b k) P := fun hC hL =>
    aemeasurable_pi_iff.mpr fun n =>
      hev.comp_aemeasurable (hL.prodMk ((measurable_windowLevelIdx a b k n).comp_aemeasurable hC))
  have g1 := ((hm.comp_aemeasurable (hD.hostPaused_law i).aemeasurable_path).prodMk
      (hm.comp_aemeasurable (hD.hostPaused_law j).aemeasurable_path)).prodMk
    ((hm.comp_aemeasurable (hD.linkPaused_law i j).aemeasurable_path).prodMk
      (hm.comp_aemeasurable (hD.outage_law i j).aemeasurable_path))
  have g2 := ((hm.comp_aemeasurable (hD.mediumStorm_law i).aemeasurable_path).prodMk
      (hm.comp_aemeasurable hD.channelStorm_law.aemeasurable_path)).prodMk
    (hm.comp_aemeasurable (hD.stormLoss_law i j).aemeasurable_path)
  have g3 := ((hm.comp_aemeasurable (hD.txJitterCount_law i).aemeasurable_path).prodMk
      (hm.comp_aemeasurable (hD.jitterCount_law i j).aemeasurable_path)).prodMk
    (hm.comp_aemeasurable (hD.rxJitterCount_law j).aemeasurable_path)
  have g4 :=
    ((hloc (hD.txJitterCount_law i).aemeasurable_path (hD.txJitterLevel_law i).aemeasurable).prodMk
      (hloc (hD.jitterCount_law i j).aemeasurable_path
        (hD.jitterLevel_law i j).aemeasurable)).prodMk
    (hloc (hD.rxJitterCount_law j).aemeasurable_path (hD.rxJitterLevel_law j).aemeasurable)
  have g5 := (aemeasurable_pi_iff.mpr fun u =>
      (measurable_pi_apply (pktSeq u)).comp_aemeasurable (hD.pktJitter_law i j).aemeasurable).prodMk
    (aemeasurable_pi_iff.mpr fun u => (hD.dropped_law i j (pktSeq u)).aemeasurable)
  exact (measurable_linkWindowData_ofTuple M_pkt).comp_aemeasurable
    (g1.prodMk (g2.prodMk (g3.prodMk (g4.prodMk g5))))

private theorem aemeasurable_localBlockMiss {H : Type} {R N M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ)
    (maxLat W L_cap : ℝ) (r : Fin R) (k : Fin N) (j : Fin (gridSteps + 1)) :
    AEMeasurable (fun ω =>
      blockLateInd maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j) P := by
  have hbl : Measurable fun o : Option ℝ => blockLateInd maxLat o j := by
    rw [show (fun o => blockLateInd maxLat o j) = blockLateReal (piecewiseGrid maxLat j)
      by funext o; exact (blockLateReal_piecewiseGrid_eq_blockLateInd maxLat o j).symm]
    exact measurable_blockLateReal _
  exact (hbl.comp (measurable_localBlockObsOfWin f sch c_link r k L_cap)).comp_aemeasurable
    (aemeasurable_linkWindowData hD m.sender (m.host r)
      (sch.s_blk k - W) (sch.s_blk k + L_cap + senderChannelOffset f) (sch.pktSeq r k) k.val)

private theorem aemeasurable_trueBlockObs {H : Type} [DecidableEq H] {R N M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ)
    (L_cap : ℝ) (r : Fin R) (k : Fin N) :
    AEMeasurable (fun ω => trueBlockObs f sch c_link (D ω) r k L_cap) P := by
  have hnet := (aemeasurable_and_indepFun_split_netDraw hD sch).2.1
  have heq : (fun ω => trueBlockObs f sch c_link (D ω) r k L_cap)
      = (fun nd => sch.decode fun u => trueCapDeliveryMOfNet f sch c_link nd r k u L_cap)
        ∘ fun ω => netDrawOfDraw m sch (D ω) :=
    funext fun ω => trueBlockObs_eq_net f sch c_link (D ω) r k L_cap
  rw [heq]
  exact (sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
    (measurable_trueCapDeliveryMOfNet f sch r k u L_cap).comp
      (measurable_const.prodMk measurable_id))).comp_aemeasurable hnet

private theorem integrable_of_aemeasurable_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P)
    (h01 : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) : Integrable g P :=
  (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (h01 ω).1]; exact (h01 ω).2)

private theorem localBlockObs_eq_trueBlockObs_of_not_bad {H : Type} {R N M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D)
    {spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)}
    {sch : EpochSchedule R N M_pkt} {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    {r : Fin R} {k : Fin N} {ω : Ω}
    (hgood : ω ∉ linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k)) :
    localBlockObs f sch c_link (D ω) r k W L_cap = trueBlockObs f sch c_link (D ω) r k L_cap := by
  unfold localBlockObs localBlockObsOfWin trueBlockObs; congr 1; funext u
  exact localCapDelivery_eq_trueCapDeliveryM (hD.shaped ω) (hc r) (senderChannelOffset_nonneg f)
    (by linarith [hws.W_nonneg]) (hws.sendTime_mem r k u).1 (hws.sendTime_mem r k u).2 le_rfl
    hgood (sch.pktSeq r k) u k.val

private theorem abs_meanTailAvg_local_sub_cond_le {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    (maxLat : ℝ) (r : Fin R) (j : Fin (gridSteps + 1)) :
    |meanTailAvg P (fun k j' ω =>
        blockLateInd maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j') j
      - condEpochMissAt P D f sch c_link L_cap r (piecewiseGrid maxLat j)|
      ≤ (spec r).blockFailProb W := by
  have _ := hD.prob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set fLoc : Fin N → Ω → ℝ := fun k ω =>
    blockLateInd maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j
  set fTru : Fin N → Ω → ℝ := fun k ω =>
    blockLateReal (piecewiseGrid maxLat j) (trueBlockObs f sch c_link (D ω) r k L_cap)
  have hterm : ∀ k : Fin N, |∫ ω, fLoc k ω ∂P - ∫ ω, fTru k ω ∂P| ≤ (spec r).blockFailProb W :=
    fun k => by
      set E := linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k)
      have hLocI : Integrable (fLoc k) P := integrable_of_aemeasurable_Icc
        (aemeasurable_localBlockMiss hD sch c_link maxLat W L_cap r k j)
        fun ω => blockLateInd_mem_Icc maxLat _ j
      have hTruI : Integrable (fTru k) P := integrable_of_aemeasurable_Icc
        ((measurable_blockLateReal _).comp_aemeasurable
          (aemeasurable_trueBlockObs hD sch c_link L_cap r k))
        fun ω => blockLateReal_mem_Icc _ _
      have hEm : MeasurableSet (toMeasurable P E) := measurableSet_toMeasurable P E
      have hindI : Integrable ((toMeasurable P E).indicator (fun _ : Ω => (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hEm
      have hpt : ∀ ω, |fLoc k ω - fTru k ω| ≤ (toMeasurable P E).indicator (fun _ => (1 : ℝ)) ω :=
        fun ω => by
          by_cases hω : ω ∈ toMeasurable P E
          · rw [Set.indicator_of_mem hω]
            have h1 := blockLateInd_mem_Icc maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j
            have h2 := blockLateReal_mem_Icc (piecewiseGrid maxLat j)
              (trueBlockObs f sch c_link (D ω) r k L_cap)
            exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          · rw [Set.indicator_of_notMem hω]
            have hgood : ω ∉ E := fun hE => hω (subset_toMeasurable P E hE)
            have heq : fLoc k ω = fTru k ω := by
              dsimp only [fLoc, fTru]
              rw [localBlockObs_eq_trueBlockObs_of_not_bad hD hws hc hgood,
                blockLateReal_piecewiseGrid_eq_blockLateInd]
            rw [heq, sub_self, abs_zero]
      have hmeasE : P E ≤ ENNReal.ofReal ((spec r).blockFailProb W) := by
        simpa only [sub_sub_cancel] using measure_linkMixBad_le hD (spec r)
          (a := sch.s_blk k - W) (s := sch.s_blk k) (by linarith [hws.W_nonneg])
      calc |∫ ω, fLoc k ω ∂P - ∫ ω, fTru k ω ∂P|
          = |∫ ω, (fLoc k ω - fTru k ω) ∂P| := by rw [integral_sub hLocI hTruI]
        _ ≤ ∫ ω, |fLoc k ω - fTru k ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (toMeasurable P E).indicator (fun _ => (1 : ℝ)) ω ∂P :=
            integral_mono (hLocI.sub hTruI).abs hindI hpt
        _ = P.real (toMeasurable P E) := by
            rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one]
        _ = P.real E := by simp only [Measure.real, measure_toMeasurable]
        _ ≤ (spec r).blockFailProb W :=
            ENNReal.toReal_le_of_le_ofReal ((spec r).blockFailProb_nonneg W) hmeasE
  unfold meanTailAvg condEpochMissAt
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * |∑ k : Fin N, (∫ ω, fLoc k ω ∂P - ∫ ω, fTru k ω ∂P)|
      ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |∫ ω, fLoc k ω ∂P - ∫ ω, fTru k ω ∂P| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (spec r).blockFailProb W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
    _ = (spec r).blockFailProb W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

private theorem condEpochMissAt_mem_Icc {H : Type} {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R}
    (hN : 0 < N) (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (L_cap : ℝ)
    (r : Fin R) (x : ℝ)
    (hInt : ∀ k, Integrable (fun ω =>
      blockLateReal x (trueBlockObs f sch c_link (D ω) r k L_cap)) P) :
    condEpochMissAt P D f sch c_link L_cap r x ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold condEpochMissAt
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      integral_nonneg fun ω => (blockLateReal_mem_Icc x _).1), ?_⟩
  calc (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ω, blockLateReal x (trueBlockObs f sch c_link (D ω) r k L_cap) ∂P
      ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          (integral_mono (hInt k) (integrable_const (1 : ℝ))
            fun ω => (blockLateReal_mem_Icc x _).2).trans_eq (by simp)) (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [hNpos.ne']

private theorem condEpochMissAt_antitone {H : Type} [DecidableEq H] {R N M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt) (c_link : Fin R → ℝ) (L_cap : ℝ)
    (r : Fin R) : Antitone (condEpochMissAt P D f sch c_link L_cap r) := by
  have _ := hD.prob
  intro x y hxy; unfold condEpochMissAt
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    integral_mono
      (integrable_of_aemeasurable_Icc ((measurable_blockLateReal y).comp_aemeasurable
        (aemeasurable_trueBlockObs hD sch c_link L_cap r k)) fun ω => blockLateReal_mem_Icc y _)
      (integrable_of_aemeasurable_Icc ((measurable_blockLateReal x).comp_aemeasurable
        (aemeasurable_trueBlockObs hD sch c_link L_cap r k)) fun ω => blockLateReal_mem_Icc x _)
      fun ω => blockLateReal_antitone _ hxy) (by positivity)

private theorem epochStatsOfSplit_eq_empTailAvg_off_bad {H : Type} {R N M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    {maxLat : ℝ} (hmax : 0 ≤ maxLat) {ω : Ω} (hgood : ω ∉ epochMixBad spec D sch W)
    (r : Fin R) (j : Fin (gridSteps + 1)) :
    (epochStatsOfSplit f sch maxLat c_link (D ω) L_cap r).empMissRate j
      = empTailAvg (fun k j' ω' =>
          blockLateInd maxLat (localBlockObs f sch c_link (D ω') r k W L_cap) j') ω j := by
  unfold epochStatsOfSplit
  rw [statsOfEpochObs_empMissRate_eq_empTailAvg hN hmax
    (fun k ω' => trueBlockObs f sch c_link (D ω') r k L_cap) ω j]
  unfold empTailAvg; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hgk : ω ∉ linkMixBad (spec r) D (sch.s_blk k - W) (sch.s_blk k) := fun hbad =>
    hgood (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨k, hbad⟩⟩)
  dsimp only; rw [localBlockObs_eq_trueBlockObs_of_not_bad hD hws hc hgk]

/-- **Unconditional fixed-split one-sided empirical miss-rate concentration directly from
`StreamingWorld.Prior`** (zero assumed mixing or residue-class independence hypotheses). -/
theorem streaming_oneSided_empMissRate_gt_le {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    {maxLat : ℝ} (hmax : 0 ≤ maxLat) (j_ref : Fin R → Fin (gridSteps + 1))
    {ε : ℝ} (hε : 0 ≤ ε) :
    let stats := fun ω => epochStatsOfSplit f sch maxLat c_link (D ω) L_cap
    let p_true := condEpochMissAt P D f sch c_link L_cap
    P {ω | (∃ r j, ε + epochLinkMixRate spec W
              < p_true r (piecewiseGrid maxLat j) - (stats ω r).empMissRate j)
        ∨ (∃ r, ε + epochLinkMixRate spec W
          < (stats ω r).empMissRate (j_ref r) - p_true r (piecewiseGrid maxLat (j_ref r)))}
      ≤ ENNReal.ofReal (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε) := by
  have _ := hD.prob
  let miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ := fun r k j ω =>
    blockLateInd maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j
  have hmean : ∀ r j,
      |meanTailAvg P (miss r) j - condEpochMissAt P D f sch c_link L_cap r
        (piecewiseGrid maxLat j)| ≤ epochLinkMixRate spec W := fun r j =>
    (abs_meanTailAvg_local_sub_cond_le hD hN spec sch hws hc maxLat r j).trans
      (Finset.single_le_sum (f := fun r' => (spec r').blockFailProb W)
        (fun r' _ => (spec r').blockFailProb_nonneg W) (Finset.mem_univ r))
  exact measure_oneSided_empMissRate_gt_le hN mres maxLat miss
    (fun r k j => aemeasurable_localBlockMiss hD sch c_link maxLat W L_cap r k j)
    (fun r k j ω => blockLateInd_mem_Icc maxLat _ j)
    (fun r j b => iIndepFun_localBlockMiss_residueClass hD sch hws c_link maxLat r j b)
    (fun ω => epochStatsOfSplit f sch maxLat c_link (D ω) L_cap)
    (condEpochMissAt P D f sch c_link L_cap) j_ref (epochMixBad spec D sch W)
    (epochMixProb_nonneg spec N W) hε (measure_epochMixBad_le hD spec sch hws.W_nonneg)
    (fun r j => by linarith [(abs_le.mp (hmean r j)).1])
    (fun r => by linarith [(abs_le.mp (hmean r (j_ref r))).2])
    (fun ω hgood r j => (epochStatsOfSplit_eq_empTailAvg_off_bad hD hN spec sch hws hc hmax
      hgood r j).ge)
    (fun ω hgood r => (epochStatsOfSplit_eq_empTailAvg_off_bad hD hN spec sch hws hc hmax
      hgood r (j_ref r)).le)

private theorem integrable_chooseEpochLevels_obj {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt)
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ) (c_link : Fin R → ℝ) (L_cap : ℝ)
    (D_cur : Fin R → ℝ → ℝ) :
    let p := paramsOfTold m lookahead cw u adaptTime
    Integrable (fun ω => coupledObj R cw m.targetLatency D_cur
      (chooseEpochLevels (ToldConfig.ofTold m) p
        (epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap))) P := by
  have _ := hD.prob
  intro p
  have hst_ae : AEMeasurable (fun ω => epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap) P :=
    aemeasurable_pi_iff.mpr fun r =>
      (measurable_statsOfEpochObs p.maxLat N).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun k => aemeasurable_trueBlockObs hD sch c_link L_cap r k)
  let idx : Ω → Fin R → Fin (gridSteps + 1) := fun ω =>
    coupledIdx (epochLevelCost (ToldConfig.ofTold m) p
      (epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap))
  have hidx : ∀ r, AEMeasurable (fun ω => idx ω r) P := fun r =>
    ((Measurable.of_discrete (f := fun s : Fin R → SpeakerStats =>
      coupledIdx (epochLevelCost (ToldConfig.ofTold m) p s) r))).comp_aemeasurable hst_ae
  have heq : (fun ω => coupledObj R cw m.targetLatency D_cur
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap)))
      = fun ω => coupledObj R cw m.targetLatency D_cur
          (fun r => piecewiseGrid p.maxLat (idx ω r)) := by
    funext ω; congr 1
    rw [chooseEpochLevels_eq_coupledIdx (ToldConfig.ofTold m) p
      (epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap)
      fun r => statsOfEpochObs_counts_length _ _]
    funext r; rw [latencyGrid_eq_piecewiseGrid]
  rw [heq]
  exact integrable_coupledObj_of_grid_aemeasurable cw m.targetLatency p.maxLat D_cur idx hidx

/-- **Unconditional fixed-split Epoch ERM excess-risk bound at a constant level `L₀`** directly
from `StreamingWorld.Prior` (zero `c.sync * Δ²` discretization cost, zero mixing assumptions). -/
theorem streaming_epoch_erm_risk_const_le_fixedSplit {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ)
    (L₀ : ℝ) (hL0 : 0 ≤ L₀) (hL1 : L₀ ≤ (paramsOfTold m lookahead cw u adaptTime).maxLat)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_true := fun r x => epochDelayWeight p * condEpochMissAt P D f sch c_link L_cap r x
    let M_cap := gridObjCap cw m.targetLatency p.maxLat (epochDelayWeight p)
    ∫ ω, coupledObj R cw m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap)) ∂P
      ≤ coupledObj R cw m.targetLatency D_true (fun _ => L₀)
        + levelSlopeBound cw m.targetLatency p.maxLat * piecewiseStepBound p.maxLat L₀
        + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
        + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε) := by
  have _ := hD.prob
  intro p D_true M_cap
  have hmax := paramsOfTold_maxLat_pos m lookahead cw u adaptTime
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead cw u adaptTime
  let miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ := fun r k j ω =>
    blockLateInd p.maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j
  have hIcc : ∀ r x, condEpochMissAt P D f sch c_link L_cap r x ∈ Set.Icc (0 : ℝ) 1 := fun r x =>
    condEpochMissAt_mem_Icc hN sch c_link L_cap r x fun k =>
      integrable_of_aemeasurable_Icc ((measurable_blockLateReal x).comp_aemeasurable
        (aemeasurable_trueBlockObs hD sch c_link L_cap r k)) fun ω => blockLateReal_mem_Icc x _
  have hmean : ∀ r j,
      |meanTailAvg P (miss r) j - condEpochMissAt P D f sch c_link L_cap r
        (piecewiseGrid p.maxLat j)| ≤ epochLinkMixRate spec W := fun r j =>
    (abs_meanTailAvg_local_sub_cond_le hD hN spec sch hws hc p.maxLat r j).trans
      (Finset.single_le_sum (f := fun r' => (spec r').blockFailProb W)
        (fun r' _ => (spec r').blockFailProb_nonneg W) (Finset.mem_univ r))
  exact expected_chooseEpochLevels_trueObj_const_le P hR hN mres m lookahead cw u adaptTime
    (fun ω => epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap)
    (fun _ _ => statsOfEpochObs_counts_length _ _) miss
    (fun r k j => aemeasurable_localBlockMiss hD sch c_link p.maxLat W L_cap r k j)
    (fun r k j ω => blockLateInd_mem_Icc p.maxLat _ j)
    (fun r j b => iIndepFun_localBlockMiss_residueClass hD sch hws c_link p.maxLat r j b)
    (condEpochMissAt P D f sch c_link L_cap) (fun r x _ => (hIcc r x).1)
    (fun r => (condEpochMissAt_antitone hD sch c_link L_cap r).antitoneOn _)
    L₀ hL0 hL1 (epochMixBad spec D sch W) (epochMixProb_nonneg spec N W) hε
    (epochLinkMixRate_nonneg spec W) (gridObjCap_nonneg cw m.targetLatency hmax.le hw)
    (measure_epochMixBad_le hD spec sch hws.W_nonneg)
    (fun r j => by linarith [(abs_le.mp (hmean r j)).1])
    (fun r j => by linarith [(abs_le.mp (hmean r j)).2])
    (fun ω hg r j => (epochStatsOfSplit_eq_empTailAvg_off_bad hD hN spec sch hws hc hmax.le
      hg r j).ge)
    (fun ω hg r j => (epochStatsOfSplit_eq_empTailAvg_off_bad hD hN spec sch hws hc hmax.le
      hg r j).le)
    (fun ω => coupledObj_le_gridObjCap cw m.targetLatency hmax.le hw
      (chooseEpochLevels_mem_Icc _ _ hmax.le _)
      (fun r => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hIcc r _).2 hw))
    (integrable_chooseEpochLevels_obj hD sch lookahead cw u adaptTime c_link L_cap D_true)

/-- **Unconditional fixed-split Epoch ERM excess-risk bound for general speaker-dependent `L_star`**
directly from `StreamingWorld.Prior` (zero mixing assumptions). -/
theorem streaming_epoch_erm_risk_le_fixedSplit {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) {c_link : Fin R → ℝ} (hc : ∀ r, 0 ≤ c_link r)
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ)
    (L_star : Fin R → ℝ)
    (hL_star : ∀ r, 0 ≤ L_star r ∧ L_star r ≤ (paramsOfTold m lookahead cw u adaptTime).maxLat)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_true := fun r x => epochDelayWeight p * condEpochMissAt P D f sch c_link L_cap r x
    let M_cap := gridObjCap cw m.targetLatency p.maxLat (epochDelayWeight p)
    ∫ ω, coupledObj R cw m.targetLatency D_true
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap)) ∂P
      ≤ coupledObj R cw m.targetLatency D_true L_star
        + gridDiscErr cw m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
        + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
        + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε) := by
  have _ := hD.prob
  intro p D_true M_cap
  have hmax := paramsOfTold_maxLat_pos m lookahead cw u adaptTime
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead cw u adaptTime
  let miss : Fin R → Fin N → Fin (gridSteps + 1) → Ω → ℝ := fun r k j ω =>
    blockLateInd p.maxLat (localBlockObs f sch c_link (D ω) r k W L_cap) j
  have hIcc : ∀ r x, condEpochMissAt P D f sch c_link L_cap r x ∈ Set.Icc (0 : ℝ) 1 := fun r x =>
    condEpochMissAt_mem_Icc hN sch c_link L_cap r x fun k =>
      integrable_of_aemeasurable_Icc ((measurable_blockLateReal x).comp_aemeasurable
        (aemeasurable_trueBlockObs hD sch c_link L_cap r k)) fun ω => blockLateReal_mem_Icc x _
  have hmean : ∀ r j,
      |meanTailAvg P (miss r) j - condEpochMissAt P D f sch c_link L_cap r
        (piecewiseGrid p.maxLat j)| ≤ epochLinkMixRate spec W := fun r j =>
    (abs_meanTailAvg_local_sub_cond_le hD hN spec sch hws hc p.maxLat r j).trans
      (Finset.single_le_sum (f := fun r' => (spec r').blockFailProb W)
        (fun r' _ => (spec r').blockFailProb_nonneg W) (Finset.mem_univ r))
  exact expected_chooseEpochLevels_trueObj_le P hR hN mres m lookahead cw u adaptTime
    (fun ω => epochStatsOfSplit f sch p.maxLat c_link (D ω) L_cap)
    (fun _ _ => statsOfEpochObs_counts_length _ _) miss
    (fun r k j => aemeasurable_localBlockMiss hD sch c_link p.maxLat W L_cap r k j)
    (fun r k j ω => blockLateInd_mem_Icc p.maxLat _ j)
    (fun r j b => iIndepFun_localBlockMiss_residueClass hD sch hws c_link p.maxLat r j b)
    (condEpochMissAt P D f sch c_link L_cap) (fun r x _ => (hIcc r x).1)
    (fun r => (condEpochMissAt_antitone hD sch c_link L_cap r).antitoneOn _)
    L_star hL_star (epochMixBad spec D sch W) (epochMixProb_nonneg spec N W) hε
    (epochLinkMixRate_nonneg spec W) (gridObjCap_nonneg cw m.targetLatency hmax.le hw)
    (measure_epochMixBad_le hD spec sch hws.W_nonneg)
    (fun r j => by linarith [(abs_le.mp (hmean r j)).1])
    (fun r j => by linarith [(abs_le.mp (hmean r j)).2])
    (fun ω hg r j => (epochStatsOfSplit_eq_empTailAvg_off_bad hD hN spec sch hws hc hmax.le
      hg r j).ge)
    (fun ω hg r j => (epochStatsOfSplit_eq_empTailAvg_off_bad hD hN spec sch hws hc hmax.le
      hg r j).le)
    (fun ω => coupledObj_le_gridObjCap cw m.targetLatency hmax.le hw
      (chooseEpochLevels_mem_Icc _ _ hmax.le _)
      (fun r => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hIcc r _).2 hw))
    (integrable_chooseEpochLevels_obj hD sch lookahead cw u adaptTime c_link L_cap D_true)

/-! ### 3.6 Full unconditional 24-part ERM risk (integrating over random `Part.split` by Fubini) -/

private theorem integral_comp_prod_eq_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hAB : IndepFun A B P) {F : α × β → ℝ} (hF : Measurable F) {M : ℝ}
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M) :
    ∫ ω, F (A ω, B ω) ∂P = ∫ a, (∫ ω, F (a, B ω) ∂P) ∂(P.map A) := by
  have _ : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB).mpr inferInstance
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA hB).mp hAB
  have hF_int : Integrable F ((P.map A).prod (P.map B)) :=
    (integrable_const M).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (hFb p).1]; exact (hFb p).2)
  rw [← integral_map (hA.prodMk hB) hF.aestronglyMeasurable, hmap, integral_prod F hF_int]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hslice : Measurable fun y : β => F (a, y) := hF.comp (measurable_const.prodMk measurable_id)
  exact integral_map hB hslice.aestronglyMeasurable

private theorem integrable_integral_slice_of_bounded {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    {F : α × β → ℝ} (hF : Measurable F) {M : ℝ} (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M) :
    Integrable (fun a => ∫ ω, F (a, B ω) ∂P) (P.map A) := by
  have _ : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB).mpr inferInstance
  have hcm : Measurable fun a => ∫ ω, F (a, B ω) ∂P := by
    have heq : (fun a => ∫ ω, F (a, B ω) ∂P) = fun a => ∫ b, F (a, b) ∂(P.map B) := funext fun a =>
      (integral_map hB (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
    rw [heq]; exact hF.stronglyMeasurable.integral_prod_right'.measurable
  exact (integrable_const M).mono' hcm.aestronglyMeasurable (Eventually.of_forall fun a => by
    have h0 : 0 ≤ ∫ ω, F (a, B ω) ∂P := integral_nonneg fun ω => (hFb (a, B ω)).1
    have hslice : AEMeasurable (fun ω => F (a, B ω)) P :=
      (hF.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hB
    have h1 : ∫ ω, F (a, B ω) ∂P ≤ M :=
      (integral_mono
        ((integrable_const M).mono' hslice.aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hFb _).1]; exact (hFb _).2))
        (integrable_const M) fun ω => (hFb _).2).trans_eq (by simp)
    rw [Real.norm_of_nonneg h0]; exact h1)

private theorem measurable_condEpochMissAt {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt)
    (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    Measurable fun c : Fin R → ℝ => condEpochMissAt P D f sch c L_cap r x := by
  have _ := hD.prob
  have hnet := (aemeasurable_and_indepFun_split_netDraw hD sch).2.1
  have _ : IsProbabilityMeasure (P.map fun ω => netDrawOfDraw m sch (D ω)) :=
    (Measure.isProbabilityMeasure_map_iff hnet).mpr inferInstance
  unfold condEpochMissAt
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun k _ => ?_) _
  let F : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ := fun q =>
    blockLateReal x (sch.decode fun u => trueCapDeliveryMOfNet f sch q.1 q.2 r k u L_cap)
  have hFm : Measurable F := (measurable_blockLateReal x).comp (sch.decode_measurable.comp
    (measurable_pi_iff.mpr fun u => measurable_trueCapDeliveryMOfNet f sch r k u L_cap))
  have heq : (fun c => ∫ ω, blockLateReal x (trueBlockObs f sch c (D ω) r k L_cap) ∂P)
      = fun c => ∫ nd, F (c, nd) ∂(P.map fun ω => netDrawOfDraw m sch (D ω)) := by
    funext c
    simp_rw [trueBlockObs_eq_net]
    have hslice : Measurable fun nd => F (c, nd) := hFm.comp (measurable_const.prodMk measurable_id)
    exact (integral_map hnet hslice.aestronglyMeasurable).symm
  rw [heq]
  exact hFm.stronglyMeasurable.integral_prod_right'.measurable

private theorem integral_condEpochMissAt_eq_marginal {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (sch : EpochSchedule R N M_pkt)
    (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    ∫ c, condEpochMissAt P D f sch c L_cap r x ∂(P.map fun ω => speakerSplitDelay f (D ω))
      = marginalEpochMissAt P D f sch L_cap r x := by
  have _ := hD.prob
  obtain ⟨hsp, hnet, hind⟩ := aemeasurable_and_indepFun_split_netDraw hD sch
  have _ : IsProbabilityMeasure (P.map fun ω => speakerSplitDelay f (D ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsp).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map fun ω => netDrawOfDraw m sch (D ω)) :=
    (Measure.isProbabilityMeasure_map_iff hnet).mpr inferInstance
  unfold condEpochMissAt marginalEpochMissAt
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    let F : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ := fun q =>
      blockLateReal x (sch.decode fun u => trueCapDeliveryMOfNet f sch q.1 q.2 r k u L_cap)
    have hFm : Measurable F := (measurable_blockLateReal x).comp (sch.decode_measurable.comp
      (measurable_pi_iff.mpr fun u => measurable_trueCapDeliveryMOfNet f sch r k u L_cap))
    simp_rw [realBlockObs, trueBlockObs_eq_net]
    exact (integral_comp_prod_eq_of_indepFun hsp hnet hind hFm
      (M := 1) fun _ => blockLateReal_mem_Icc x _).symm
  · intro k _
    let F : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ := fun q =>
      blockLateReal x (sch.decode fun u => trueCapDeliveryMOfNet f sch q.1 q.2 r k u L_cap)
    have hFm : Measurable F := (measurable_blockLateReal x).comp (sch.decode_measurable.comp
      (measurable_pi_iff.mpr fun u => measurable_trueCapDeliveryMOfNet f sch r k u L_cap))
    have hcm : Measurable fun c =>
        ∫ ω, blockLateReal x (trueBlockObs f sch c (D ω) r k L_cap) ∂P := by
      have heq : (fun c => ∫ ω, blockLateReal x (trueBlockObs f sch c (D ω) r k L_cap) ∂P)
          = fun c => ∫ nd, F (c, nd) ∂(P.map fun ω => netDrawOfDraw m sch (D ω)) := by
        funext c; simp_rw [trueBlockObs_eq_net]
        have hslice : Measurable fun nd => F (c, nd) :=
          hFm.comp (measurable_const.prodMk measurable_id)
        exact (integral_map hnet hslice.aestronglyMeasurable).symm
      rw [heq]; exact hFm.stronglyMeasurable.integral_prod_right'.measurable
    exact (integrable_const (1 : ℝ)).mono' hcm.aestronglyMeasurable
      (Eventually.of_forall fun c => by
      have h0 : 0 ≤ ∫ ω, blockLateReal x (trueBlockObs f sch c (D ω) r k L_cap) ∂P :=
        integral_nonneg fun ω => (blockLateReal_mem_Icc x _).1
      have h1 : ∫ ω, blockLateReal x (trueBlockObs f sch c (D ω) r k L_cap) ∂P ≤ 1 :=
        (integral_mono
          (integrable_of_aemeasurable_Icc ((measurable_blockLateReal x).comp_aemeasurable
            (aemeasurable_trueBlockObs hD sch c L_cap r k)) fun ω => blockLateReal_mem_Icc x _)
          (integrable_const (1 : ℝ)) fun ω => (blockLateReal_mem_Icc x _).2).trans_eq (by simp)
      rw [Real.norm_of_nonneg h0]; exact h1)

private theorem measurable_coupledObj_of_grid {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {R : ℕ} (cw : Weights) (targetLat maxLat : ℝ)
    (D_c : α → Fin R → ℝ → ℝ) (idx : α × β → Fin R → Fin (gridSteps + 1))
    (hD_c : ∀ r (j : Fin (gridSteps + 1)),
      Measurable fun a => D_c a r (piecewiseGrid maxLat j))
    (hidx : Measurable idx) :
    Measurable fun q : α × β =>
      coupledObj R cw targetLat (fun _ _ => 0) (fun r => piecewiseGrid maxLat (idx q r))
      + (R : ℝ)⁻¹ * ∑ r : Fin R, D_c q.1 r (piecewiseGrid maxLat (idx q r)) := by
  have h1 : Measurable fun q : α × β =>
      coupledObj R cw targetLat (fun _ _ => 0) (fun r => piecewiseGrid maxLat (idx q r)) :=
    (Measurable.of_discrete (f := fun j : Fin R → Fin (gridSteps + 1) =>
      coupledObj R cw targetLat (fun _ _ => 0)
        (fun r => piecewiseGrid maxLat (j r)))).comp hidx
  have h2 : Measurable fun q : α × β =>
      (R : ℝ)⁻¹ * ∑ r : Fin R, D_c q.1 r (piecewiseGrid maxLat (idx q r)) :=
    Measurable.const_mul (Finset.measurable_sum Finset.univ fun r _ =>
      (measurable_from_prod_countable_left (f := fun a : α × Fin (gridSteps + 1) =>
        D_c a.1 r (piecewiseGrid maxLat a.2)) (fun j => hD_c r j)).comp
        (measurable_fst.prodMk ((measurable_pi_apply r).comp hidx))) _
  exact h1.add h2

private theorem unconditional_fubini_step {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (sch : EpochSchedule R N M_pkt) (lookahead : ℕ+) (cw : Weights) (u adaptTime L_cap : ℝ)
    (L_ref : Fin R → ℝ) (slack : ℝ)
    (hslice : ∀ c : Fin R → ℝ, (∀ r, 0 ≤ c r) →
      let p := paramsOfTold m lookahead cw u adaptTime
      let D_c := fun r x => epochDelayWeight p * condEpochMissAt P D f sch c L_cap r x
      ∫ ω, coupledObj R cw m.targetLatency D_c
          (chooseEpochLevels (ToldConfig.ofTold m) p
            (epochStatsOfSplit f sch p.maxLat c (D ω) L_cap)) ∂P
        ≤ coupledObj R cw m.targetLatency D_c L_ref + slack) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_cond := fun c r x => epochDelayWeight p * condEpochMissAt P D f sch c L_cap r x
    let D_marg := fun r x => epochDelayWeight p * marginalEpochMissAt P D f sch L_cap r x
    ∫ ω, coupledObj R cw m.targetLatency (D_cond (speakerSplitDelay f (D ω)))
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (realEpochStats f sch p.maxLat (D ω) L_cap)) ∂P
      ≤ coupledObj R cw m.targetLatency D_marg L_ref + slack := by
  have _ := hD.prob
  intro p D_cond D_marg
  have hmax := paramsOfTold_maxLat_pos m lookahead cw u adaptTime
  have hw := epochDelayWeight_paramsOfTold_nonneg m lookahead cw u adaptTime
  obtain ⟨hsp, hnet, hind⟩ := aemeasurable_and_indepFun_split_netDraw hD sch
  have _ : IsProbabilityMeasure (P.map fun ω => speakerSplitDelay f (D ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsp).mpr inferInstance
  let statsOf : (Fin R → ℝ) × NetDraw R N M_pkt → Fin R → SpeakerStats := fun q r =>
    statsOfEpochObs p.maxLat (List.ofFn fun k =>
      sch.decode fun v => trueCapDeliveryMOfNet f sch q.1 q.2 r k v L_cap)
  have hst_eq : ∀ c ω, statsOf (c, netDrawOfDraw m sch (D ω))
      = epochStatsOfSplit f sch p.maxLat c (D ω) L_cap := fun _ _ => rfl
  have hstM : Measurable statsOf := measurable_pi_iff.mpr fun r =>
    (measurable_statsOfEpochObs p.maxLat N).comp (measurable_pi_iff.mpr fun k =>
      sch.decode_measurable.comp (measurable_pi_iff.mpr fun v =>
        measurable_trueCapDeliveryMOfNet f sch r k v L_cap))
  let idxOf : (Fin R → ℝ) × NetDraw R N M_pkt → Fin R → Fin (gridSteps + 1) := fun q =>
    coupledIdx (epochLevelCost (ToldConfig.ofTold m) p (statsOf q))
  have hidxM : Measurable idxOf :=
    (Measurable.of_discrete (f := fun s : Fin R → SpeakerStats =>
      coupledIdx (epochLevelCost (ToldConfig.ofTold m) p s))).comp hstM
  let H_fn : (Fin R → ℝ) × NetDraw R N M_pkt → ℝ := fun q =>
    coupledObj R cw m.targetLatency (D_cond q.1)
      (chooseEpochLevels (ToldConfig.ofTold m) p (statsOf q))
  have hH_eq : H_fn = fun q =>
      coupledObj R cw m.targetLatency (fun _ _ => 0)
        (fun r => piecewiseGrid p.maxLat (idxOf q r))
      + (R : ℝ)⁻¹ * ∑ r : Fin R, D_cond q.1 r (piecewiseGrid p.maxLat (idxOf q r)) := by
    funext q; dsimp only [H_fn]; rw [coupledObj_eq_zero_add_delay]
    have hch : chooseEpochLevels (ToldConfig.ofTold m) p (statsOf q)
        = fun r => piecewiseGrid p.maxLat (idxOf q r) := by
      rw [chooseEpochLevels_eq_coupledIdx (ToldConfig.ofTold m) p (statsOf q)
        fun r => statsOfEpochObs_counts_length _ _]
      funext r; rw [latencyGrid_eq_piecewiseGrid]
    rw [hch]
  have hH_m : Measurable H_fn := by
    rw [hH_eq]
    exact measurable_coupledObj_of_grid cw m.targetLatency p.maxLat D_cond idxOf
      (fun r j => measurable_const.mul (measurable_condEpochMissAt hD sch L_cap r _)) hidxM
  have hIcc : ∀ c r x, condEpochMissAt P D f sch c L_cap r x ∈ Set.Icc (0 : ℝ) 1 := fun c r x =>
    condEpochMissAt_mem_Icc hN sch c L_cap r x fun k =>
      integrable_of_aemeasurable_Icc ((measurable_blockLateReal x).comp_aemeasurable
        (aemeasurable_trueBlockObs hD sch c L_cap r k)) fun ω => blockLateReal_mem_Icc x _
  let M_cap := gridObjCap cw m.targetLatency p.maxLat (epochDelayWeight p)
  have hHb : ∀ q, 0 ≤ H_fn q ∧ H_fn q ≤ M_cap := fun q =>
    ⟨coupledObj_nonneg cw m.targetLatency (fun r => (chooseEpochLevels_mem_Icc _ _ hmax.le _ r).1)
        (fun r => mul_nonneg hw (hIcc q.1 r _).1),
     coupledObj_le_gridObjCap cw m.targetLatency hmax.le hw
        (chooseEpochLevels_mem_Icc _ _ hmax.le _)
        (fun r => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hIcc q.1 r _).2 hw)⟩
  have hfub := integral_comp_prod_eq_of_indepFun hsp hnet hind hH_m hHb
  have hlhs_int := integrable_integral_slice_of_bounded hsp hnet hH_m hHb
  have hD_int : ∀ r, Integrable (fun c => epochDelayWeight p
      * condEpochMissAt P D f sch c L_cap r (L_ref r))
      (P.map fun ω => speakerSplitDelay f (D ω)) := fun r =>
    (integrable_const (epochDelayWeight p)).mono'
      (measurable_const.mul
        (measurable_condEpochMissAt hD sch L_cap r (L_ref r))).aestronglyMeasurable
      (Eventually.of_forall fun c => by
        rw [Real.norm_of_nonneg (mul_nonneg hw (hIcc c r (L_ref r)).1)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hIcc c r (L_ref r)).2 hw)
  have hobj_eq : (fun c => coupledObj R cw m.targetLatency (D_cond c) L_ref)
      = fun c => coupledObj R cw m.targetLatency (fun _ _ => 0) L_ref
          + (R : ℝ)⁻¹ * ∑ r : Fin R, D_cond c r (L_ref r) :=
    funext fun c => coupledObj_eq_zero_add_delay R cw m.targetLatency (D_cond c) L_ref
  have hobj_int : Integrable (fun c => coupledObj R cw m.targetLatency (D_cond c) L_ref)
      (P.map fun ω => speakerSplitDelay f (D ω)) := by
    rw [hobj_eq]
    exact (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun r _ => hD_int r).const_mul _)
  have hae_nn : ∀ᵐ c ∂(P.map fun ω => speakerSplitDelay f (D ω)), ∀ r, 0 ≤ c r := by
    have hS : MeasurableSet {c : Fin R → ℝ | ∀ r, 0 ≤ c r} := by
      rw [show {c : Fin R → ℝ | ∀ r, 0 ≤ c r}
          = ⋂ r : Fin R, (fun c : Fin R → ℝ => c r) ⁻¹' Set.Ici 0
        by ext c; simp]
      exact MeasurableSet.iInter fun r => measurable_pi_apply r measurableSet_Ici
    exact (ae_map_iff hsp hS).mpr (ae_of_all _ fun ω r => speakerSplitDelay_nonneg (hD.shaped ω) r)
  have hrhs_eq : ∫ c, (coupledObj R cw m.targetLatency (D_cond c) L_ref + slack)
        ∂(P.map fun ω => speakerSplitDelay f (D ω))
      = coupledObj R cw m.targetLatency D_marg L_ref + slack := by
    rw [integral_add hobj_int (integrable_const slack), integral_const, probReal_univ, one_smul]
    congr 1; rw [hobj_eq, coupledObj_eq_zero_add_delay R cw m.targetLatency D_marg L_ref]
    rw [integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun r _ => hD_int r).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hD_int r]
    congr 2; refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, integral_condEpochMissAt_eq_marginal hD sch L_cap r (L_ref r)]
  have hlhs_eq : (fun ω => coupledObj R cw m.targetLatency (D_cond (speakerSplitDelay f (D ω)))
        (chooseEpochLevels (ToldConfig.ofTold m) p (realEpochStats f sch p.maxLat (D ω) L_cap)))
      = fun ω => H_fn (speakerSplitDelay f (D ω), netDrawOfDraw m sch (D ω)) :=
    funext fun ω => by dsimp only [H_fn]; rw [hst_eq]; rfl
  rw [hlhs_eq, hfub]
  calc ∫ c, (∫ ω, H_fn (c, netDrawOfDraw m sch (D ω)) ∂P)
          ∂(P.map fun ω => speakerSplitDelay f (D ω))
      ≤ ∫ c, (coupledObj R cw m.targetLatency (D_cond c) L_ref + slack)
          ∂(P.map fun ω => speakerSplitDelay f (D ω)) :=
        integral_mono_ae hlhs_int (hobj_int.add (integrable_const slack))
          (hae_nn.mono fun c hc => by
            simpa only [H_fn, hst_eq] using hslice c hc)
    _ = coupledObj R cw m.targetLatency D_marg L_ref + slack := hrhs_eq

/-- **Unconditional 24-part `StreamingWorld.Prior` Epoch ERM risk bound (including random
`Part.split` and `Part.channelStorm`, zero `[Countable H]` assumption, zero mixing assumptions)**
for any speaker-dependent comparator `L_star ∈ [0, p.maxLat]^R`. -/
theorem streaming_epoch_erm_risk_le {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap)
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ)
    (L_star : Fin R → ℝ)
    (hL_star : ∀ r, 0 ≤ L_star r ∧ L_star r ≤ (paramsOfTold m lookahead cw u adaptTime).maxLat)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_cond := fun c r x => epochDelayWeight p * condEpochMissAt P D f sch c L_cap r x
    let D_marg := fun r x => epochDelayWeight p * marginalEpochMissAt P D f sch L_cap r x
    let M_cap := gridObjCap cw m.targetLatency p.maxLat (epochDelayWeight p)
    ∫ ω, coupledObj R cw m.targetLatency (D_cond (speakerSplitDelay f (D ω)))
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (realEpochStats f sch p.maxLat (D ω) L_cap)) ∂P
      ≤ coupledObj R cw m.targetLatency D_marg L_star
        + gridDiscErr cw m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
        + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
        + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε) := by
  intro p D_cond D_marg M_cap
  have h := unconditional_fubini_step hD hN sch lookahead cw u adaptTime L_cap L_star
    (gridDiscErr cw m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
      + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
      + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε))
    fun c hc => by
      linarith [streaming_epoch_erm_risk_le_fixedSplit hD hR hN spec sch hws hc lookahead cw u
        adaptTime L_star hL_star hε]
  linarith

/-- **Unconditional 24-part `StreamingWorld.Prior` Epoch ERM risk bound at a constant level `L₀`**
(including random `Part.split` and `Part.channelStorm`, zero `c.sync * Δ²` penalty). -/
theorem streaming_epoch_erm_risk_const_le {H : Type} [DecidableEq H] {R N M_pkt : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap)
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ)
    (L₀ : ℝ) (hL0 : 0 ≤ L₀) (hL1 : L₀ ≤ (paramsOfTold m lookahead cw u adaptTime).maxLat)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_cond := fun c r x => epochDelayWeight p * condEpochMissAt P D f sch c L_cap r x
    let D_marg := fun r x => epochDelayWeight p * marginalEpochMissAt P D f sch L_cap r x
    let M_cap := gridObjCap cw m.targetLatency p.maxLat (epochDelayWeight p)
    ∫ ω, coupledObj R cw m.targetLatency (D_cond (speakerSplitDelay f (D ω)))
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (realEpochStats f sch p.maxLat (D ω) L_cap)) ∂P
      ≤ coupledObj R cw m.targetLatency D_marg (fun _ => L₀)
        + levelSlopeBound cw m.targetLatency p.maxLat * piecewiseStepBound p.maxLat L₀
        + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
        + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε) := by
  intro p D_cond D_marg M_cap
  have h := unconditional_fubini_step hD hN sch lookahead cw u adaptTime L_cap (fun _ => L₀)
    (levelSlopeBound cw m.targetLatency p.maxLat * piecewiseStepBound p.maxLat L₀
      + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
      + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε))
    fun c hc => by
      linarith [streaming_epoch_erm_risk_const_le_fixedSplit hD hR hN spec sch hws hc lookahead cw u
        adaptTime L₀ hL0 hL1 hε]
  linarith

/-! ### 3.7 Stationary single-block miss curve via `StreamingShift.Prior.map_shiftTime` -/

/-- Stationary single-block marginal miss rate at time `0` with relative packet offsets `pktOff`
and canonical sequence indices `u ↦ u.val`. -/
def stationaryBlockMissAt {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (P : Measure Ω) (D : Ω → Draw H R) (f : Member m)
    (pktOff : Fin R → Fin M_pkt → Time) (decode : (Fin M_pkt → Option ℝ) → Option ℝ)
    (L_cap : ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  ∫ ω, blockLateReal x (decode fun u =>
    trueCapDeliveryM f (speakerSplitDelay f (D ω) r) (senderChannelOffset f) (D ω)
      m.sender (m.host r) 0 (pktOff r u) u.val L_cap) ∂P

private theorem backlogM_shift_sub {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (ℓ t : Time) : backlogM (fun u => X (u + ℓ) - X ℓ) t = backlogM X (t + ℓ) := by
  have hrc : ∀ u, ContinuousWithinAt (fun v => X (v + ℓ) - X ℓ) (Set.Ici u) u := fun u =>
    ((hright (u + ℓ)).comp (f := fun v => v + ℓ)
      (continuousWithinAt_id.add continuousWithinAt_const)
      (fun v hv => by simp only [Set.mem_Ici] at hv ⊢; linarith)).sub continuousWithinAt_const
  rw [backlogM_eq_iSup hrc t, backlogM_eq_iSup hright (t + ℓ)]
  congr 1; funext q
  rw [show t - ((q : ℚ) : ℝ) + ℓ = t + ℓ - ((q : ℚ) : ℝ) by ring]; ring

private theorem evalRedrawnM_shift {C : Time → ℝ} {L : ℤ → ℝ}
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

private theorem trueCapDeliveryM_shiftTime {H : Type} {R : ℕ} {m : Told H R} {f : Member m}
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
    rw [backlogM_shift_sub (hd.hostPaused_right i) ℓ s_off, hs]; ring
  set lv0 := s_off + backlogM ((d.shiftTime m ℓ).hostPaused i) s_off
  set lv := (ℓ + s_off) + backlogM (d.hostPaused i) (ℓ + s_off)
  have hrel : lv0 + backlogM ((d.shiftTime m ℓ).linkPaused i j) lv0 + ℓ
      = lv + backlogM (d.linkPaused i j) lv := by
    change lv0 + backlogM (fun u => d.linkPaused i j (u + ℓ) - d.linkPaused i j ℓ) lv0 + ℓ = _
    rw [backlogM_shift_sub (hd.linkPaused_right i j) ℓ lv0, hlv]; linarith [hlv]
  set rel0 := lv0 + backlogM ((d.shiftTime m ℓ).linkPaused i j) lv0
  set rel := lv + backlogM (d.linkPaused i j) lv
  have hsb : backlogM ((d.shiftTime m ℓ).mediumStorm i) lv0 = backlogM (d.mediumStorm i) lv := by
    change backlogM (fun u => d.mediumStorm i (u + ℓ) - d.mediumStorm i ℓ) lv0 = _
    rw [backlogM_shift_sub (hd.mediumStorm_right i) ℓ lv0, hlv]
  have hchb : backlogM (d.shiftTime m ℓ).channelStorm (lv0 + c_ch)
      = backlogM d.channelStorm (lv + c_ch) := by
    change backlogM (fun u => d.channelStorm (u + ℓ) - d.channelStorm ℓ) (lv0 + c_ch) = _
    rw [backlogM_shift_sub hd.channelStorm_right ℓ (lv0 + c_ch),
      show lv0 + c_ch + ℓ = lv + c_ch by linarith]
  have htx :
      evalRedrawnM ((d.shiftTime m ℓ).txJitterCount i) ((d.shiftTime m ℓ).txJitterLevel i) lv0
      = evalRedrawnM (d.txJitterCount i) (d.txJitterLevel i) lv := by
    change evalRedrawnM (fun u => d.txJitterCount i (u + ℓ) - d.txJitterCount i ℓ)
      (fun n => d.txJitterLevel i (n + ⌊d.txJitterCount i ℓ⌋)) lv0 = _
    rw [evalRedrawnM_shift (hd.txJitterCount_right i) hTx lv0, hlv]
  have hown :
      evalRedrawnM ((d.shiftTime m ℓ).jitterCount i j) ((d.shiftTime m ℓ).jitterLevel i j) rel0
      = evalRedrawnM (d.jitterCount i j) (d.jitterLevel i j) rel := by
    change evalRedrawnM (fun u => d.jitterCount i j (u + ℓ) - d.jitterCount i j ℓ)
      (fun n => d.jitterLevel i j (n + ⌊d.jitterCount i j ℓ⌋)) rel0 = _
    rw [evalRedrawnM_shift (hd.jitterCount_right i j) hLk rel0, hrel]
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
    rw [evalRedrawnM_shift (hd.rxJitterCount_right j) hRx arr0, harr]
  set rch0 := arr0 + evalRedrawnM ((d.shiftTime m ℓ).rxJitterCount j)
    ((d.shiftTime m ℓ).rxJitterLevel j) arr0
  set rch := arr + evalRedrawnM (d.rxJitterCount j) (d.rxJitterLevel j) arr
  have hrch : rch0 + ℓ = rch := by dsimp only [rch0, rch]; linarith [harr, hrx]
  have hobs : rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0 + ℓ
      = rch + backlogM (d.hostPaused j) rch := by
    change rch0 + backlogM (fun u => d.hostPaused j (u + ℓ) - d.hostPaused j ℓ) rch0 + ℓ = _
    rw [backlogM_shift_sub (hd.hostPaused_right j) ℓ rch0, hrch]; linarith [hrch]
  have hout : backlogM ((d.shiftTime m ℓ).outage i j) rel0 = backlogM (d.outage i j) rel := by
    change backlogM (fun u => d.outage i j (u + ℓ) - d.outage i j ℓ) rel0 = _
    rw [backlogM_shift_sub (hd.outage_right i j) ℓ rel0, hrel]
  have hstl : backlogM ((d.shiftTime m ℓ).stormLoss i j) lv0 = backlogM (d.stormLoss i j) lv := by
    change backlogM (fun u => d.stormLoss i j (u + ℓ) - d.stormLoss i j ℓ) lv0 = _
    rw [backlogM_shift_sub (hd.stormLoss_right i j) ℓ lv0, hlv]
  unfold trueCapDeliveryM; dsimp only
  have hobs0 : rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0 - 0
      = rch + backlogM (d.hostPaused j) rch - ℓ := by linarith [hobs]
  have hcap : (0 + L_cap ≤ rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0)
      ↔ (ℓ + L_cap ≤ rch + backlogM (d.hostPaused j) rch) := by
    constructor <;> intro h <;> linarith [hobs]
  change (if (0 < backlogM ((d.shiftTime m ℓ).outage i j) rel0
            ∨ ((d.shiftTime m ℓ).dropped i j q = true
              ∨ ((0 < sb0 ∨ 0 < chb0) ∧ 0 < backlogM ((d.shiftTime m ℓ).stormLoss i j) lv0)))
          ∨ 0 + L_cap ≤ rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0
        then none else some (rch0 + backlogM ((d.shiftTime m ℓ).hostPaused j) rch0 - 0)) = _
  rw [hout, hsb, hchb, hstl, hobs0]; simp only [hcap]; rfl

private theorem map_pktSeq_eq_finVal {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i j : H) {q : Fin M_pkt → ℕ} (hq : Function.Injective q) :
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
        (fun ω (u : Fin M_pkt) => (D ω).dropped i j (seq u)) P := fun seq =>
    mix_indepFun_parts_of_disjoint hD o (S₁ := {.pktJitter i j}) (S₂ := mixDropParts i j)
      (by rw [Set.disjoint_singleton_left]; rintro ⟨_, h⟩; cases h)
      (φ₁ := fun x u => x ⟨.pktJitter i j, Set.mem_singleton _⟩ (seq u))
      (φ₂ := fun x u => x ⟨.dropped i j (seq u), ⟨seq u, rfl⟩⟩)
      (measurable_pi_iff.mpr fun u => (measurable_pi_apply (seq u)).comp
        (measurable_pi_apply (⟨.pktJitter i j, Set.mem_singleton _⟩ :
          ({Part.pktJitter i j} : Set (Part H R)))))
      (measurable_pi_iff.mpr fun u =>
        measurable_pi_apply (⟨.dropped i j (seq u), ⟨seq u, rfl⟩⟩ : mixDropParts i j))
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

private def netDrawWithPkt {R M_pkt : ℕ} (nd : NetDraw R 1 M_pkt) (pj : Fin M_pkt → ℝ)
    (dr : Fin M_pkt → Bool) : NetDraw R 1 M_pkt :=
  { nd with
    pktJit := fun _ n => if h : n < M_pkt then pj ⟨n, h⟩ else 0
    dropped := fun _ _ u => dr u }

private theorem measurable_netDrawWithPkt (R M_pkt : ℕ) :
    Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      netDrawWithPkt q.1 q.2.1 q.2.2 := by
  have htup : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      q.1.toTuple := (Measurable.of_comap_le le_rfl).comp measurable_fst
  have hpj : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      fun (_ : Fin R) (n : ℕ) => if h : n < M_pkt then q.2.1 ⟨n, h⟩ else 0 :=
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun n => by
      by_cases h : n < M_pkt
      · simp only [dite_eq_left h]
        exact (measurable_pi_apply (⟨n, h⟩ : Fin M_pkt)).comp (measurable_fst.comp measurable_snd)
      · simp only [dite_eq_right h]; exact measurable_const
  have hdr : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      fun (_ : Fin R) (_ : Fin 1) (u : Fin M_pkt) => q.2.2 u :=
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_snd.comp measurable_snd
  have h1 : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      q.1.toTuple.1 := (by fun_prop : Measurable fun t : NetDrawTuple R 1 M_pkt => t.1).comp htup
  have h2 : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      q.1.toTuple.2.1 :=
    (by fun_prop : Measurable fun t : NetDrawTuple R 1 M_pkt => t.2.1).comp htup
  have h3 : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      q.1.toTuple.2.2.1 :=
    (by fun_prop : Measurable fun t : NetDrawTuple R 1 M_pkt => t.2.2.1).comp htup
  have h4 : Measurable fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
      q.1.toTuple.2.2.2.1 :=
    (by fun_prop : Measurable fun t : NetDrawTuple R 1 M_pkt => t.2.2.2.1).comp htup
  exact (measurable_netDraw_ofTuple R 1 M_pkt).comp
    (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (hpj.prodMk hdr)))))

/-- Under a time-shift-invariant block schedule (`sendTime r k u = s_blk k + pktOff r u`), the
unconditional marginal epoch miss curve equals the stationary single-block miss rate at time `0`. -/
theorem marginalEpochMissAt_eq_stationary {H : Type} [DecidableEq H] [Countable H]
    {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hN : 0 < N)
    (sch : EpochSchedule R N M_pkt) (pktOff : Fin R → Fin M_pkt → Time)
    (hshift : ∀ r k u, sch.sendTime r k u = sch.s_blk k + pktOff r u)
    (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    marginalEpochMissAt P D f sch L_cap r x
      = stationaryBlockMissAt P D f pktOff sch.decode L_cap r x := by
  have _ := hD.prob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let i := m.sender; let j := m.host r
  let schFin : EpochSchedule R 1 M_pkt :=
    { s_blk := fun _ => 0, sendTime := fun r' _ u => pktOff r' u
      pktSeq := fun _ _ u => u.val, decode := sch.decode
      decode_measurable := sch.decode_measurable
      pktSeq_inj := fun _ p₁ p₂ h => Prod.ext (Subsingleton.elim _ _) (Fin.ext h) }
  let evalBlk : ((Fin R → ℝ) × NetDraw R 1 M_pkt) × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) → ℝ :=
    fun q => blockLateReal x (sch.decode fun u =>
      trueCapDeliveryMOfNet f schFin q.1.1 (netDrawWithPkt q.1.2 q.2.1 q.2.2) r 0 u L_cap)
  have heval_m : Measurable evalBlk :=
    (measurable_blockLateReal x).comp (sch.decode_measurable.comp (measurable_pi_iff.mpr fun u =>
      (measurable_trueCapDeliveryMOfNet f schFin r 0 u L_cap).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_netDrawWithPkt R M_pkt).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
  have heval_eq : ∀ (d : Draw H R) (seq : Fin M_pkt → ℕ),
      evalBlk ((speakerSplitDelay f d, netDrawOfDraw m schFin d),
          (fun u => d.pktJitter i j (seq u), fun u => d.dropped i j (seq u)))
        = blockLateReal x (sch.decode fun u =>
            trueCapDeliveryM f (speakerSplitDelay f d r) (senderChannelOffset f) d i j
              0 (pktOff r u) (seq u) L_cap) := fun d seq => by
    dsimp only [evalBlk]; congr 2; funext u
    unfold trueCapDeliveryMOfNet trueCapDeliveryM
    dsimp only [netDrawWithPkt, netDrawOfDraw, schFin, i, j]
    simp only [u.isLt, ↓reduceDIte, Fin.eta]
  have hterm : ∀ k : Fin N,
      ∫ ω, blockLateReal x (realBlockObs f sch (D ω) r k L_cap) ∂P
        = stationaryBlockMissAt P D f pktOff sch.decode L_cap r x := fun k => by
    let ℓ := sch.s_blk k
    let g0 : Draw H R → ℝ := fun d => blockLateReal x (sch.decode fun u =>
      trueCapDeliveryM f (speakerSplitDelay f d r) (senderChannelOffset f) d i j
        0 (pktOff r u) (sch.pktSeq r k u) L_cap)
    have hbase_draw : Measurable fun d : Draw H R =>
        (speakerSplitDelay f d, netDrawOfDraw m schFin d) :=
      (measurable_pi_iff.mpr fun r' => ((measurable_pi_apply (m.host r')).comp
        ((measurable_pi_apply i).comp measurable_draw_split)).mul_const _).prodMk
        (measurable_netDrawOfDraw m schFin)
    have hg0_m : Measurable g0 := by
      have hg0_eq : g0 = fun d => evalBlk ((speakerSplitDelay f d, netDrawOfDraw m schFin d),
          (fun u => d.pktJitter i j (sch.pktSeq r k u),
           fun u => d.dropped i j (sch.pktSeq r k u))) := funext fun d => (heval_eq d _).symm
      rw [hg0_eq]
      exact heval_m.comp (hbase_draw.prodMk
        ((measurable_pi_iff.mpr fun u => (measurable_pi_apply (sch.pktSeq r k u)).comp
          ((measurable_pi_apply j).comp
            ((measurable_pi_apply i).comp measurable_draw_pktJitter))).prodMk
         (measurable_pi_iff.mpr fun u => (measurable_pi_apply (sch.pktSeq r k u)).comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_dropped)))))
    have hae_shift : (fun ω => g0 ((D ω).shiftTime m ℓ))
        =ᵐ[P] fun ω => blockLateReal x (realBlockObs f sch (D ω) r k L_cap) := by
      filter_upwards [(hD.txJitterCount_law i).ae_int_at_dirac_one ℓ,
        (hD.jitterCount_law i j).ae_int_at_dirac_one ℓ,
        (hD.rxJitterCount_law j).ae_int_at_dirac_one ℓ] with ω hTx hLk hRx
      dsimp only [g0, realBlockObs, trueBlockObs]
      congr 2; funext u; rw [hshift r k u]
      exact trueCapDeliveryM_shiftTime (hD.shaped ω) i j ℓ (pktOff r u) (sch.pktSeq r k u)
        (speakerSplitDelay f (D ω) r) (senderChannelOffset f) L_cap hTx hLk hRx
    have hstep1 : ∫ ω, blockLateReal x (realBlockObs f sch (D ω) r k L_cap) ∂P
        = ∫ ω, g0 (D ω) ∂P := by
      rw [← integral_congr_ae hae_shift]
      calc ∫ ω, g0 ((D ω).shiftTime m ℓ) ∂P
          = ∫ d, g0 d ∂(P.map fun ω => (D ω).shiftTime m ℓ) :=
            (integral_map ((measurable_shiftTime m ℓ).comp_aemeasurable hD.aemeasurable)
              hg0_m.aestronglyMeasurable).symm
        _ = ∫ d, g0 d ∂(P.map D) := by rw [hD.map_shiftTime ℓ]
        _ = ∫ ω, g0 (D ω) ∂P := integral_map hD.aemeasurable hg0_m.aestronglyMeasurable
    rw [hstep1]
    -- Step 2: replace `sch.pktSeq r k` by `Fin.val` via independence of `S_pkt` from `S_pktᶜ`.
    let o := refOrientation H
    let S_pkt : Set (Part H R) := {.pktJitter i j} ∪ mixDropParts i j
    let S_rest : Set (Part H R) := S_pktᶜ
    let baseNoPkt : Draw H R → (Fin R → ℝ) × NetDraw R 1 M_pkt := fun d =>
      (speakerSplitDelay f d,
        netDrawWithPkt (netDrawOfDraw m schFin d) (fun _ => 0) (fun _ => false))
    have hbase_eq : ∀ (d : Draw H R) (seq : Fin M_pkt → ℕ),
        evalBlk (baseNoPkt d, (fun u => d.pktJitter i j (seq u), fun u => d.dropped i j (seq u)))
          = blockLateReal x (sch.decode fun u =>
              trueCapDeliveryM f (speakerSplitDelay f d r) (senderChannelOffset f) d i j
                0 (pktOff r u) (seq u) L_cap) := fun d seq => by
      simpa only [baseNoPkt, evalBlk, netDrawWithPkt] using heval_eq d seq
    have hbase_ae : AEMeasurable (fun ω => baseNoPkt (D ω)) P :=
      (aemeasurable_and_indepFun_split_netDraw hD schFin).1.prodMk
        (Measurable.comp_aemeasurable
          (g := fun q : NetDraw R 1 M_pkt × ((Fin M_pkt → ℝ) × (Fin M_pkt → Bool)) =>
            netDrawWithPkt q.1 q.2.1 q.2.2)
          (f := fun ω => (netDrawOfDraw m schFin (D ω),
            ((fun _ : Fin M_pkt => (0 : ℝ)), (fun _ : Fin M_pkt => false))))
          (measurable_netDrawWithPkt R M_pkt)
          ((aemeasurable_and_indepFun_split_netDraw hD schFin).2.1.prodMk aemeasurable_const))
    have hind_seq : ∀ seq : Fin M_pkt → ℕ, IndepFun (fun ω => baseNoPkt (D ω))
        (fun ω => (fun u => (D ω).pktJitter i j (seq u),
          fun u => (D ω).dropped i j (seq u))) P := fun seq => by
      have hp : ∀ (p : Part H R) (hp : p ∈ S_rest),
          Measurable fun x : (p : S_rest) → p.1.Val => x ⟨p, hp⟩ :=
        fun p hp => measurable_pi_apply (⟨p, hp⟩ : S_rest)
      let φ_sp : ((p : S_rest) → p.1.Val) → Fin R → ℝ := fun x r' =>
        (if h : m.sender = m.host r' then (1 / 2 : ℝ)
          else let z := pairOf m.sender (m.host r') h
            if (o z).1.1 = m.sender then x ⟨.split z, by rintro (h' | ⟨_, h'⟩) <;> cases h'⟩
            else 1 - x ⟨.split z, by rintro (h' | ⟨_, h'⟩) <;> cases h'⟩)
          * f.roundTrip m.sender (m.host r')
      have hφ_sp_m : Measurable φ_sp := measurable_pi_iff.mpr fun r' => by
        refine Measurable.mul_const ?_ _
        by_cases h : m.sender = m.host r'
        · simp only [dite_eq_left h]; exact measurable_const
        · simp only [dite_eq_right h]
          by_cases ho : (o (pairOf m.sender (m.host r') h)).1.1 = m.sender
          · simp only [ite_eq_left ho]; exact hp _ _
          · simp only [ite_eq_right ho]; exact measurable_const.sub (hp _ _)
      let φ_nd : ((p : S_rest) → p.1.Val) → NetDraw R 1 M_pkt := fun x =>
        { hostS := x ⟨.hostPaused m.sender, by rintro (h | ⟨_, h⟩) <;> cases h⟩
          hostR := fun r' => x ⟨.hostPaused (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          linkP := fun r' =>
            x ⟨.linkPaused m.sender (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          outage := fun r' => x ⟨.outage m.sender (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          medSt := x ⟨.mediumStorm m.sender, by rintro (h | ⟨_, h⟩) <;> cases h⟩
          chanSt := x ⟨.channelStorm, by rintro (h | ⟨_, h⟩) <;> cases h⟩
          stLoss := fun r' =>
            x ⟨.stormLoss m.sender (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          txC := x ⟨.txJitterCount m.sender, by rintro (h | ⟨_, h⟩) <;> cases h⟩
          txL := x ⟨.txJitterLevel m.sender, by rintro (h | ⟨_, h⟩) <;> cases h⟩
          lkC := fun r' => x ⟨.jitterCount m.sender (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          lkL := fun r' => x ⟨.jitterLevel m.sender (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          rxC := fun r' => x ⟨.rxJitterCount (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          rxL := fun r' => x ⟨.rxJitterLevel (m.host r'), by rintro (h | ⟨_, h⟩) <;> cases h⟩
          pktJit := fun _ n => if _ : n < M_pkt then 0 else 0
          dropped := fun _ _ _ => false }
      have hφ_nd_m : Measurable φ_nd := measurable_netDraw_iff.mpr <|
        ((hp _ _).prodMk ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
          ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
            (measurable_pi_iff.mpr fun _ => hp _ _)))).prodMk
          (((hp _ _).prodMk ((hp _ _).prodMk (measurable_pi_iff.mpr fun _ => hp _ _))).prodMk
            ((((hp _ _).prodMk (hp _ _)).prodMk
              ((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
                (measurable_pi_iff.mpr fun _ => hp _ _))).prodMk
              (((measurable_pi_iff.mpr fun _ => hp _ _).prodMk
                (measurable_pi_iff.mpr fun _ => hp _ _)).prodMk
                (measurable_const.prodMk measurable_const))))
      let φ_s : ((p : S_pkt) → p.1.Val) → (Fin M_pkt → ℝ) × (Fin M_pkt → Bool) := fun x =>
        (fun u => x ⟨.pktJitter i j, Or.inl rfl⟩ (seq u),
         fun u => x ⟨.dropped i j (seq u), Or.inr ⟨seq u, rfl⟩⟩)
      have hφ_s_m : Measurable φ_s :=
        (measurable_pi_iff.mpr fun u => (measurable_pi_apply (seq u)).comp
          (measurable_pi_apply (⟨.pktJitter i j, Or.inl rfl⟩ : S_pkt))).prodMk
        (measurable_pi_iff.mpr fun u =>
          measurable_pi_apply (⟨.dropped i j (seq u), Or.inr ⟨seq u, rfl⟩⟩ : S_pkt))
      refine (mix_indepFun_parts_of_disjoint hD o (S₁ := S_rest) (S₂ := S_pkt)
        disjoint_compl_left (hφ_sp_m.prodMk hφ_nd_m) hφ_s_m).congr
        (ae_of_all _ fun ω => Prod.ext (by
          funext r'; dsimp only [φ_sp, baseNoPkt]; unfold speakerSplitDelay; congr 1
          by_cases h : m.sender = m.host r'
          · rw [dite_eq_left h, h, split_self_eq_half hD ω]
          · rw [dite_eq_right h]; set z := pairOf m.sender (m.host r') h
            rcases Sym2.eq_iff.mp (o z).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [ite_eq_left h1]; dsimp only [Draw.part]; rw [h1, h2]
            · have hne : (o z).1.1 ≠ m.sender := by rw [h1]; exact Ne.symm h
              rw [ite_eq_right hne]; dsimp only [Draw.part]; rw [h1, h2]
              linarith [hD.split_swap ω m.sender (m.host r')]) rfl) (ae_of_all _ fun _ => rfl)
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
        map_pktSeq_eq_finVal hD i j hq_inj]
    have h1 := integral_map (hbase_ae.prodMk (hae_s (sch.pktSeq r k))) heval_m.aestronglyMeasurable
    have h2 := integral_map (hbase_ae.prodMk (hae_s Fin.val)) heval_m.aestronglyMeasurable
    rw [hprod_eq] at h1
    have h12 := h1.symm.trans h2
    simp_rw [hbase_eq] at h12
    exact h12
  unfold marginalEpochMissAt
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hNpos.ne']

/-- **Stationary unconditional 24-part `StreamingWorld.Prior` Epoch ERM risk bound** via
`StreamingShift.Prior.map_shiftTime`: when `sendTime r k u = s_blk k + pktOff r u`, the comparator
objective is evaluated directly at the time-invariant single-block stationary miss curve
`stationaryBlockMissAt`. -/
theorem streaming_epoch_erm_risk_stationary_le {H : Type} [DecidableEq H] [Countable H]
    {R N M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R) (hN : 0 < N)
    (spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r))
    (sch : EpochSchedule R N M_pkt) {mres : ℕ} {W L_cap : Time}
    (hws : sch.WellSpaced f mres W L_cap) (pktOff : Fin R → Fin M_pkt → Time)
    (hshift : ∀ r k u, sch.sendTime r k u = sch.s_blk k + pktOff r u)
    (lookahead : ℕ+) (cw : Weights) (u adaptTime : ℝ)
    (L_star : Fin R → ℝ)
    (hL_star : ∀ r, 0 ≤ L_star r ∧ L_star r ≤ (paramsOfTold m lookahead cw u adaptTime).maxLat)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let p := paramsOfTold m lookahead cw u adaptTime
    let D_cond := fun c r x => epochDelayWeight p * condEpochMissAt P D f sch c L_cap r x
    let D_stat := fun r x =>
      epochDelayWeight p * stationaryBlockMissAt P D f pktOff sch.decode L_cap r x
    let M_cap := gridObjCap cw m.targetLatency p.maxLat (epochDelayWeight p)
    ∫ ω, coupledObj R cw m.targetLatency (D_cond (speakerSplitDelay f (D ω)))
        (chooseEpochLevels (ToldConfig.ofTold m) p
          (realEpochStats f sch p.maxLat (D ω) L_cap)) ∂P
      ≤ coupledObj R cw m.targetLatency D_stat L_star
        + gridDiscErr cw m.targetLatency p.maxLat (max (1 / 40) ((p.maxLat - 6 / 5) / 40))
        + 2 * (epochDelayWeight p * (ε + epochLinkMixRate spec W))
        + M_cap * (epochMixProb spec N W + epochErmHoeffdingBound R N mres ε) := by
  intro p D_cond D_stat M_cap
  have h := streaming_epoch_erm_risk_le hD hR hN spec sch hws lookahead cw u adaptTime L_star
    hL_star hε
  dsimp only at h
  have hstat :
      (fun r x => epochDelayWeight p * marginalEpochMissAt P D f sch L_cap r x) = D_stat := by
    funext r x; dsimp only [D_stat]
    rw [marginalEpochMissAt_eq_stationary hD hN sch pktOff hshift L_cap r x]
  rwa [hstat] at h

end UnconditionalEpochErm

end Unisono.Solutions.Adaptive
