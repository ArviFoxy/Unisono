/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound
public import Unisono.Solutions.Adaptive.UnifiedCondLaw
public import Unisono.Solutions.Adaptive.UnifiedNoArqBound
public import Unisono.Solutions.Adaptive.UnifiedStarBound
public import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Unisono.Spec.Models.UnifiedWorldGauge

/-!
# Headline Bayes Optimality, Conditional Optimality, and Baseline Separations on `UnifiedWorld`

Assembles the **one and only** unified hierarchical Bayesian model `UnifiedWorld` and the **one
and only** zero-leakage blind adaptive coded algorithm `unifiedSolution` into end-to-end formally
proved optimality and baseline-separation theorems:

1. **Combined end-to-end Bayes oracle lower bound (`Section 1`):**
   - `unifiedGaugeFloor dep c u`: canonical Graph-Laplacian peer-mesh asymmetry floor over remote
     hosts, proved strictly positive (`unifiedGaugeFloor_pos_of_tracking`, `_of_sync`) and valid
     for **every** path-measurable `WithinStep u` coded solution (**zero `CarriesFramesOn`
     restriction** — covers star, peer-to-peer, and arbitrary multi-hop relaying).
   - `unifiedBayesFloor dep c u := max (unifiedNonGaugeFloor dep c u) (unifiedGaugeFloor dep c u)`:
     combines receiver hardware xruns, causal remote outage/pause delivery, and Graph-Laplacian
     peer-mesh asymmetry into a single strictly positive (`unifiedBayesFloor_pos`) oracle floor.
2. **Mute-rate & gap-rate sharp upper bounds + formal refutation of `Silence` (`Section 2`):**
   - `unifiedSharpCeiling`: sharp mute-rate-parameterized cost ceiling derived directly from
     `UnifiedTailBound.unifiedSolution_accruedOutputs_missed_le` and `_disc_le`.
   - `unifiedSolution_avgExpectedCost_le_of_muteRate`: upgrades any proved long-run mute-rate
     bound `μ` into `σ.avgExpectedCost ≤ unifiedSharpCeiling ... μ`.
   - `unifiedSolution_strictly_beats_silence_of_muteRate` and
     `silence_not_unifiedOptimalWithin_of_muteRate`: whenever `2 * U < silenceFloor`, proves BOTH
     `UnifiedOptimalWithin dep lookahead c u (U - F) (unifiedSolution ...)` AND
     `¬ UnifiedOptimalWithin dep lookahead c u (U - F) CodedSolution.silence`, formally ruling out
     vacuity.
   - `unifiedSolution_accruedOutputs_missed_le_of_gaps`: zero-`(exp (2κ) - 1 + u)`-floor
     missed-sample bound vanishing linearly with mute count and resume-gap count.
3. **Unconditional integrated & per-hyperparameter conditional optimality (`Section 3`):**
   - `unifiedSolution_unifiedOptimalWithin`: unconditional `UnifiedOptimalWithin` for **every**
     finite `dep : Deployment H R`, every `lookahead`, `c`, `0 ≤ u < 1`, `0 < adaptTime`, and
     `ermWindow`, with explicit finite gap `unifiedOptimalGap < ⊤` against `unifiedNonGaugeFloor`.
   - `unifiedSolution_cond_avgExpectedCost_le_ae` and
     `unifiedSolution_unifiedConditionalOptimalWithin_ae`: via an exact second-moment dyadic
     Borel–Cantelli law for regime-switched `targetLatencyAt`, proves a finite conditional ceiling
     and `UnifiedConditionalOptimalWithin` for `hyperMeasure`-a.e. `θ : HyperSpace H R`,
     specializing directly to the four positive-mass deployment regime slices `wiredLanSlice`,
     `hybridSlice`, `wifiSlice`, and `congestedWifiSlice`.
4. **Baseline separation summary (`Section 4`):**
   - Packages the unconditional lower-bound barriers on `UnifiedWorld` for `Silence`,
     `TargetBlind` (`FixedDelay`), `NoArq` (`UnifiedHandoverOnly`), and `Star`, together with
     strict `<` separation theorems from proved sharp upper bounds.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

/-! ## Section 1: Combined End-to-End Bayes Oracle Lower Bound on `UnifiedWorld` -/

section CombinedBayesFloor

/-- Canonical host-time gauge shift assigning unit shift to `dep.host r` and zero to all other
hosts (fixing `dep.sender` whenever `dep.host r ≠ dep.sender`). -/
def canonicalRemoteShift [DecidableEq H] (dep : Deployment H R) (r : Fin R) : H → ℝ :=
  fun h => if h = dep.host r then 1 else 0

theorem canonicalRemoteShift_sender [DecidableEq H] (dep : Deployment H R) {r : Fin R}
    (hrem : dep.host r ≠ dep.sender) :
    canonicalRemoteShift dep r dep.sender = 0 := by
  unfold canonicalRemoteShift
  exact ite_eq_right (Ne.symm hrem)

theorem shiftCost_canonicalRemoteShift_pos_of_tracking [DecidableEq H] (dep : Deployment H R)
    {c : Weights} (ht : 0 < (c.tracking : ℝ)) (r₀ : Fin R) :
    0 < shiftCost c (fun r => canonicalRemoteShift dep r₀ (dep.host r)) := by
  unfold shiftCost
  have hsync_nn : 0 ≤ (c.sync : ℝ) * varFin (fun r => canonicalRemoteShift dep r₀ (dep.host r)) :=
    by
    refine mul_nonneg c.sync.coe_nonneg ?_
    unfold varFin
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := Fin.pos r₀
    exact_mod_cast this
  have hsum_ge : (1 : ℝ) ≤ ∑ r : Fin R, (canonicalRemoteShift dep r₀ (dep.host r)) ^ 2 := by
    calc (1 : ℝ) = (canonicalRemoteShift dep r₀ (dep.host r₀)) ^ 2 := by
            simp [canonicalRemoteShift]
      _ ≤ ∑ r : Fin R, (canonicalRemoteShift dep r₀ (dep.host r)) ^ 2 :=
            Finset.single_le_sum
              (f := fun r : Fin R => (canonicalRemoteShift dep r₀ (dep.host r)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ r₀)
  have htrk_pos : 0 < (c.tracking : ℝ)
      * ((∑ r : Fin R, (canonicalRemoteShift dep r₀ (dep.host r)) ^ 2) / (R : ℝ)) :=
    mul_pos ht (div_pos (by linarith) hR_pos)
  linarith

theorem shiftCost_canonicalRemoteShift_pos_of_sync [DecidableEq H] (dep : Deployment H R)
    {c : Weights} (hs : 0 < (c.sync : ℝ)) {r₀ r₁ : Fin R} (hne : dep.host r₁ ≠ dep.host r₀) :
    0 < shiftCost c (fun r => canonicalRemoteShift dep r₀ (dep.host r)) := by
  unfold shiftCost
  have htrk_nn : 0 ≤ (c.tracking : ℝ)
      * ((∑ r : Fin R, (canonicalRemoteShift dep r₀ (dep.host r)) ^ 2) / (R : ℝ)) :=
    mul_nonneg c.tracking.coe_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := Fin.pos r₀
    exact_mod_cast this
  set x : Fin R → ℝ := fun r => canonicalRemoteShift dep r₀ (dep.host r)
  have hx0 : x r₀ = 1 := by simp [x, canonicalRemoteShift]
  have hx1 : x r₁ = 0 := by simp [x, canonicalRemoteShift, hne]
  have hvar_pos : 0 < varFin x := by
    unfold varFin
    refine div_pos ?_ hR_pos
    have hpair : (x r₀ - meanFin x) ^ 2 + (x r₁ - meanFin x) ^ 2
        ≤ ∑ r : Fin R, (x r - meanFin x) ^ 2 := by
      have hne_r : r₀ ≠ r₁ := fun h => hne (by rw [h])
      have hsub : ({r₀, r₁} : Finset (Fin R)) ⊆ Finset.univ := Finset.subset_univ _
      calc (x r₀ - meanFin x) ^ 2 + (x r₁ - meanFin x) ^ 2
          = ∑ r ∈ ({r₀, r₁} : Finset (Fin R)), (x r - meanFin x) ^ 2 := by
              rw [Finset.sum_pair hne_r]
        _ ≤ ∑ r : Fin R, (x r - meanFin x) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hpos_pair : 0 < (x r₀ - meanFin x) ^ 2 + (x r₁ - meanFin x) ^ 2 := by
      rw [hx0, hx1]
      nlinarith [sq_nonneg (2 * meanFin x - 1)]
    linarith
  linarith [mul_pos hs hvar_pos]

/-- **Integrated Graph-Laplacian peer-mesh asymmetry floor on `UnifiedWorld`:** supremum over all
remote speakers' canonical single-host gauge shifts. Holds for **every** path-measurable
`WithinStep u` coded solution with **zero** `CarriesFramesOn` restriction. -/
def unifiedGaugeFloor [Fintype H] [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u : ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun r : Fin R =>
    if dep.host r ≠ dep.sender then
      ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
          (canonicalRemoteShift dep r)) ∂staticHyperMeasure
    else 0

theorem unifiedGaugeFloor_pos_of_tracking [Fintype H] [DecidableEq H] (dep : Deployment H R)
    {c : Weights} {u : ℝ} (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender) (hu1 : u < 1)
    (hm : 0 < (c.missed : ℝ)) (ht : 0 < (c.tracking : ℝ)) :
    0 < unifiedGaugeFloor dep c u := by
  obtain ⟨r₀, hr₀⟩ := hrem
  have h1 := unified_longRun_gaugeAsym_floor_pos dep c hu1 (canonicalRemoteShift dep r₀) hm
    (shiftCost_canonicalRemoteShift_pos_of_tracking dep ht r₀)
  refine lt_of_lt_of_le h1 ?_
  unfold unifiedGaugeFloor
  have hle := Finset.le_sup (f := fun r : Fin R =>
    if dep.host r ≠ dep.sender then
      ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
          (canonicalRemoteShift dep r)) ∂staticHyperMeasure
    else 0) (Finset.mem_univ r₀)
  rw [ite_eq_left hr₀] at hle
  exact hle

theorem unifiedGaugeFloor_pos_of_sync [Fintype H] [DecidableEq H] (dep : Deployment H R)
    {c : Weights} {u : ℝ} {r₀ r₁ : Fin R} (hrem : dep.host r₀ ≠ dep.sender)
    (hne : dep.host r₁ ≠ dep.host r₀) (hu1 : u < 1)
    (hm : 0 < (c.missed : ℝ)) (hs : 0 < (c.sync : ℝ)) :
    0 < unifiedGaugeFloor dep c u := by
  have h1 := unified_longRun_gaugeAsym_floor_pos dep c hu1 (canonicalRemoteShift dep r₀) hm
    (shiftCost_canonicalRemoteShift_pos_of_sync dep hs hne)
  refine lt_of_lt_of_le h1 ?_
  unfold unifiedGaugeFloor
  have hle := Finset.le_sup (f := fun r : Fin R =>
    if dep.host r ≠ dep.sender then
      ∫⁻ θ_s, ENNReal.ofReal
        (gaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c u
          (canonicalRemoteShift dep r)) ∂staticHyperMeasure
    else 0) (Finset.mem_univ r₀)
  rw [ite_eq_left hrem] at hle
  exact hle

/-- **Universal Graph-Laplacian asymmetry lower bound on `UnifiedWorld` (no `CarriesFramesOn`):**
valid for EVERY path-measurable `WithinStep u` coded solution (star, peer-to-peer, or arbitrary
multi-hop relaying). -/
theorem unifiedGaugeFloor_le_leastExpectedCost [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (τ : CodedSolution H R Msg)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedGaugeFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  unfold unifiedGaugeFloor
  refine Finset.sup_le fun r _ => ?_
  split_ifs with hrem
  · exact unified_longRun_gaugeAsym_lower dep hR lookahead c hu0 hu1
      (canonicalRemoteShift dep r) (canonicalRemoteShift_sender dep hrem) τ hacc hstep
  · exact zero_le

/-- **Combined end-to-end Bayes oracle lower bound on `UnifiedWorld`:** combines the non-gauge
floor (receiver hardware xruns + causal remote outage/pause delivery) with the Graph-Laplacian
peer-mesh asymmetry floor. -/
def unifiedBayesFloor [Fintype H] [DecidableEq H] (dep : Deployment H R) (c : Weights)
    (u : ℝ) : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u) (unifiedGaugeFloor dep c u)

theorem unifiedBayesFloor_pos [Fintype H] [DecidableEq H] (dep : Deployment H R) {c : Weights}
    (u : ℝ) (hR : 0 < R) (hm : 0 < c.missed) :
    0 < unifiedBayesFloor dep c u :=
  lt_of_lt_of_le (unifiedNonGaugeFloor_pos dep u hR hm) (le_max_left _ _)

theorem unifiedBayesFloor_le_leastExpectedCost [Fintype H] [DecidableEq H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (τ : CodedSolution H R Msg)
    (hcmp : UnifiedCompared dep lookahead c u Msg τ)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω)) :
    unifiedBayesFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c :=
  max_le hcmp.nonGaugeFloor_le_leastExpectedCost
    (unifiedGaugeFloor_le_leastExpectedCost dep hR lookahead c hu0 hu1 τ hacc hcmp.withinStep)

end CombinedBayesFloor

/-! ## Section 2: Sharp Mute-Rate & Gap-Rate Ceilings + Formal Refutation of `Silence` -/

section SharpMuteAndGapCeilings

variable [DecidableEq H]

/-- **Sharp mute-rate-parameterized cost ceiling for `unifiedSolution` on `UnifiedWorld`:**
replaces the worst-case mute fraction `1` in `unifiedTailCeiling` by an explicit long-run mute
fraction `μ ≥ 0`, reducing the `c.missed` coefficient from `exp (2κ) + 3 + u` to
`exp (2κ) - 1 + u + 4 * μ` and the `c.discontinuities` coefficient from `1` to `μ`. -/
def unifiedSharpCeiling (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * rOut)
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 4 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

omit [DecidableEq H] in
theorem unifiedSharpCeiling_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) :
    unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ < ⊤ := by
  unfold unifiedSharpCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top


/-- **Sharp mute-rate-parameterized integrated cost upper bound for `unifiedSolution`:**
given ANY proved bound `μ` on the long-run expected muted-sample rate of `unifiedSolution` on
`UnifiedWorld`, upgrades `UnifiedTailBound` into
`σ.avgExpectedCost ≤ unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ`. -/
theorem unifiedSolution_avgExpectedCost_le_of_muteRate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) {μ : ℝ} (_hμ0 : 0 ≤ μ)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate))) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
  have hrough_nn : 0 ≤ unifiedRoughCap dep u := by
    unfold unifiedRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
    ∂unifiedMeasure
  set fTgt : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T ∂unifiedMeasure
  set fSpan : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
  have h_out_mono : Monotone fOut := fun T₁ T₂ h12 => lintegral_mono fun p => by
    unfold World.accruedOutputs
    gcongr with r _ k
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
    · exact zero_le
    · exact le_rfl
  have h_tgt_mono : Monotone fTgt := fun T₁ T₂ h12 => lintegral_mono fun p => by
    unfold World.accruedFrames
    gcongr with n
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
    · exact zero_le
    · exact le_rfl
  have h_span_mono : Monotone fSpan := fun T₁ T₂ h12 =>
    ENNReal.ofReal_le_ofReal (by linarith)
  have hspan_longRun : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound h_span_mono
      (C := ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      ENNReal.ofReal_ne_top fun N => ?_
    dsimp only [fSpan]
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, one_mul]
  have htgt_longRun : longRun fTgt ≤ ENNReal.ofReal unifiedTargetSqMoment := by
    refine longRun_le_of_nat_bound h_tgt_mono
      (C := ENNReal.ofReal unifiedTargetSqMoment
        * ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    refine (unifiedWorld_accruedFrames_target_sq_lintegral_le dep ((N : ℝ) + 1)).trans_eq ?_
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, mul_add]
  have hout_longRun : longRun fOut ≤ ENNReal.ofReal rOut := by
    refine longRun_le_of_nat_bound h_out_mono
      (C := ENNReal.ofReal (11 * rOut + 1)) ENNReal.ofReal_ne_top fun N => ?_
    dsimp only [fOut]
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
              ∂unifiedMeasure
          ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
              ∂unifiedMeasure := lintegral_mono fun p => by
                unfold World.accruedOutputs; gcongr with r _
                exact unifiedWorld_outCount_le dep p r hT_nn
        _ = ∫⁻ θ, (∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
              ∂dynMeasure) ∂hyperMeasure := by
                unfold unifiedMeasure
                refine MeasureTheory.lintegral_prod _ (Measurable.aemeasurable ?_)
                refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
                change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r))))) + 1)
                fun_prop
        _ ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
              ∂hyperMeasure := by
                refine lintegral_mono fun θ => ?_
                rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                  lintegral_finsetSum _ fun r _ => by
                    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
                    fun_prop]
                have hper : ∀ r : Fin R,
                    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                      ∂dynMeasure
                    ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                  intro r
                  have hrew : ∀ ω : DynSpace H R,
                      ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                      = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ENNReal.ofReal
                          (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
                    intro ω
                    have h1 : rOut * (((N : ℝ) + 1)
                          + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                        = rOut * (N : ℝ) + (rOut + 1)
                          + rOut
                            * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
                      ring
                    rw [h1,
                      ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                      ENNReal.ofReal_add (by positivity) (by linarith),
                      ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn,
                      ENNReal.ofReal_natCast]
                  simp_rw [hrew]
                  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                          (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                          ∂dynMeasure
                      ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                          gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                    _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                          rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                            ← ENNReal.ofReal_add (by linarith) (by linarith)]
                          congr 2; ring
                calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                        ∂dynMeasure
                    ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                        (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                        gcongr with r _; exact hper r
                  _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                          ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [lintegral_const, measure_univ, mul_one]
  set C0 : ℝ≥0∞ := ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))
  -- Pointwise-in-`T` upper bound on the integrated `accruedCost`.
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
        ∂unifiedMeasure
      ≤ ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
          + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
          + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)) * fSpan T
        + ((c.tracking : ℝ≥0∞) * ENNReal.ofReal 2) * fTgt T
        + ((c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
          + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)) * fOut T
        + ((c.missed : ℝ≥0∞) * ENNReal.ofReal 4 + (c.discontinuities : ℝ≥0∞)) * fMute T
        + ((c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)) := by
    intro T hT_nn
    have hm_out : Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
      have hts : (fun p : UnifiedSpace H R =>
            ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
              if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0 :=
        funext fun _ => tsum_eq_iSup_sum
      rw [hts]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
        Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) measurable_const measurable_const
    have hm_tgt : Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
      unfold World.accruedFrames
      have hts : (fun p : UnifiedSpace H R =>
            ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
              ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
                * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n)
            else 0)
          = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
              if (unifiedWorld dep p).source.capture n < T then
                ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
                  * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
              else 0 := funext fun _ => tsum_eq_iSup_sum
      rw [hts]
      refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
      refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
        measurable_const) ?_ measurable_const
      exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
        ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
          ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
        ≤ ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
            + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
            + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)) * fSpan T
          + ((c.tracking : ℝ≥0∞) * ENNReal.ofReal 2)
              * (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
          + ((c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
            + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u))
              * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          + ((c.missed : ℝ≥0∞) * ENNReal.ofReal 4 + (c.discontinuities : ℝ≥0∞))
              * (unifiedWorld dep p).accruedOutputs
                  (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                    then (1 : ℝ≥0∞) else 0) T
          + ((c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)) := by
      intro p
      set w := unifiedWorld dep p
      set plays := σ.plays w lookahead
      unfold World.accruedCost
      have hsync : w.accruedFrames (w.syncCost plays) T
          ≤ ENNReal.ofReal ((2 * L) ^ 2) * fSpan T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, ENNReal.ofReal ((2 * L) ^ 2)
                * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                refine tsum_le_tsum fun n => ?_
                split_ifs
                · gcongr; exact unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
                · simp
          _ = ENNReal.ofReal ((2 * L) ^ 2) * (∑' n, if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
                ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal ((2 * L) ^ 2) * fSpan T := by
                gcongr; exact unifiedWorld_frameSpan_le dep p T
      have hlat : w.accruedFrames (w.latencyCost plays) T ≤ ENNReal.ofReal L * fSpan T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.latencyCost plays n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                refine tsum_le_tsum fun n => ?_
                split_ifs
                · gcongr; exact unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n
                · simp
          _ = ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
                ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal L * fSpan T := by gcongr; exact unifiedWorld_frameSpan_le dep p T
      have htrk : w.accruedFrames (w.trackingCost plays) T
          ≤ ENNReal.ofReal (2 * L ^ 2) * fSpan T
            + ENNReal.ofReal 2
              * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.trackingCost plays n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
                  ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal 2 * (if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) := by
                refine tsum_le_tsum fun n => ?_
                split_ifs
                · calc w.trackingCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal (2 * L ^ 2)
                          + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                          exact unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow
                            p n
                    _ = _ := by rw [add_mul, mul_assoc]
                · simp
          _ = ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
              + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
      have hrough : w.accruedOutputs (w.roughnessCost plays) T
          ≤ ENNReal.ofReal (unifiedRoughCap dep u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
        gcongr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k => ?_
        split_ifs
        · rw [mul_one]
          exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
            (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
            (fun r' k' x' hx' => codedSolution_plays_nonneg σ w lookahead r' k' hx') r k
        · simp
      have hmiss := unifiedSolution_accruedOutputs_missed_le dep lookahead c hu0 hu1 ha.le
        ermWindow p hT_nn
      have hdisc := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime
        ermWindow p hT_nn
      calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
          ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2) * fSpan T)
            + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * fSpan T)
            + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * fSpan T
                + ENNReal.ofReal 2
                  * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
            + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
                * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                  * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                + ENNReal.ofReal 4
                  * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                + C0)
            + (c.discontinuities : ℝ≥0∞)
                * (w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                  + 1) := by gcongr
        _ = _ := by ring
    set A0 : ℝ≥0∞ := ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)) * fSpan T
    set A1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
    set A2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
      + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
    set A3 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal 4 + (c.discontinuities : ℝ≥0∞)
    set A4 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
    have hA1_top : A1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hA2_top : A2 ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
    have hA3_top : A3 ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
    have hm01 : Measurable fun p : UnifiedSpace H R =>
        A0 + A1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T :=
      measurable_const.add (measurable_const.mul hm_tgt)
    have hm012 : Measurable fun p : UnifiedSpace H R =>
        (A0 + A1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
        + A2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T :=
      hm01.add (measurable_const.mul hm_out)
    calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
            ∂unifiedMeasure
        ≤ ∫⁻ p, (((A0 + A1 * (unifiedWorld dep p).accruedFrames
              (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
            + A2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + A3 * (unifiedWorld dep p).accruedOutputs
              (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T
            + A4) ∂unifiedMeasure := lintegral_mono hpt
      _ = A0 + A1 * fTgt T + A2 * fOut T + A3 * fMute T + A4 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hm012, lintegral_add_left hm01,
              lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hA1_top, lintegral_const_mul' _ _ hA2_top,
              lintegral_const_mul' _ _ hA3_top]
  set B0 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
  set B3 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal 4 + (c.discontinuities : ℝ≥0∞)
  set B4 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
  have hB0_top : B0 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB1_top : B1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB2_top : B2 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB3_top : B3 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hB4_top : B4 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hconst_zero : longRun (fun _ => B4) = 0 :=
    le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB4_top fun _ => by simp) zero_le
  have havg_le : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  calc σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4) := havg_le
    _ ≤ longRun (fun T => B0 * fSpan T) + longRun (fun T => B1 * fTgt T)
          + longRun (fun T => B2 * fOut T) + longRun (fun T => B3 * fMute T)
          + longRun (fun _ => B4) := by
          have h1 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T) (fun _ => B4)
          have h2 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T) (fun T => B3 * fMute T)
          have h3 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T) (fun T => B2 * fOut T)
          have h4 := longRun_add_le (fun T => B0 * fSpan T) (fun T => B1 * fTgt T)
          exact h1.trans (add_le_add
            (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl)) le_rfl)) le_rfl)
    _ ≤ B0 * longRun fSpan + B1 * longRun fTgt + B2 * longRun fOut + B3 * longRun fMute + 0 := by
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB0_top fSpan
          · exact longRun_const_mul_le hB1_top fTgt
          · exact longRun_const_mul_le hB2_top fOut
          · exact longRun_const_mul_le hB3_top fMute
    _ ≤ B0 * 1 + B1 * ENNReal.ofReal unifiedTargetSqMoment + B2 * ENNReal.ofReal rOut
          + B3 * ENNReal.ofReal (μ * rOut) + 0 := by
          gcongr
    _ = unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ := by
          unfold unifiedSharpCeiling
          dsimp only [B0, B1, B2, B3, L, rOut]
          rw [mul_one, add_zero, ENNReal.ofReal_mul hrough_nn, ENNReal.ofReal_mul hα_nn]
          ring

/-- **Strict separation beating `CodedSolution.silence` from a proved mute-rate bound:**
whenever `unifiedSharpCeiling ... μ < silenceFloor`, `unifiedSolution` strictly beats
`CodedSolution.silence` on `UnifiedWorld`. -/
theorem unifiedSolution_strictly_beats_silence_of_muteRate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hR : 0 < R)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hstrict : unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      < (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c :=
  lt_of_le_of_lt
    (unifiedSolution_avgExpectedCost_le_of_muteRate dep lookahead c hu0 hu1 ha ermWindow hμ0 hmute)
    (lt_of_lt_of_le hstrict (unified_silence_leastExpectedCost_ge dep lookahead c hR))

/-- **Parametric non-triviality & formal refutation of `CodedSolution.silence` on `UnifiedWorld`:**
given a long-run muted-sample rate bound `hmute` with `2 * U < silenceFloor` (where
`U = unifiedSharpCeiling ... μ` and `F = unifiedNonGaugeFloor dep c u`), `unifiedSolution`
satisfies `UnifiedOptimalWithin dep lookahead c u (U - F)` while `CodedSolution.silence` fails the
same certificate. Zero-hypothesis instantiations discharging `hmute` on local deployments live in
`UnifiedLocalPlay.lean`, `UnifiedSeparations.lean`, and `UnifiedCondSeparation.lean`. -/
theorem unifiedSolution_nonTrivial_optimal_refutes_silence [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hR : 0 < R)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (h2lt : 2 * unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U := unifiedSharpCeiling dep lookahead c u adaptTime ermWindow μ
    let F := unifiedNonGaugeFloor dep c u
    UnifiedOptimalWithin dep lookahead c u (U - F)
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro U F
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hU : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    unifiedSolution_avgExpectedCost_le_of_muteRate dep lookahead c hu0 hu1 ha ermWindow hμ0 hmute
  have hopt : UnifiedOptimalWithin dep lookahead c u (U - F) σ :=
    unifiedOptimalWithin_of_bounds dep lookahead c u hcmp hU
      (fun _ _ hτ => hτ.nonGaugeFloor_le_leastExpectedCost) le_add_tsub
  refine ⟨hopt, fun hsil => ?_⟩
  have hle := hsil.2 (Msg H R ℝ) σ hcmp
  have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c :=
    (unified_silence_leastExpectedCost_ge dep lookahead c hR).trans
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
  have hσ_least : σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans hU
  have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) ≤ 2 * U :=
    calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c := hsf
      _ ≤ σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c + (U - F) := hle
      _ ≤ U + U := add_le_add hσ_least tsub_le_self
      _ = 2 * U := (two_mul U).symm
  exact not_lt_of_ge h2 h2lt

/-- **Tight mute-rate-parameterized cost ceiling for `unifiedSolution` on `UnifiedWorld`:**
combines the exact speaker-pair `syncCost` factor `2 * (R - 1) / R * L ^ 2`, the anti-windup
tight roughness rate `unifiedTightRoughRate`, and the `2 * μ` missed-sample coefficient. -/
def unifiedTightCeiling [Fintype H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow μ)
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 2 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

/-- **Local tight mute-rate-parameterized cost ceiling for `unifiedSolution` on `UnifiedWorld`:**
replaces `unifiedHardLatencyCap` by the tighter `unifiedLocalHardLatencyCap` (`≈ 22.5 s`) on
local deployments (`∀ r, dep.host r = dep.sender`). -/
def unifiedLocalTightCeiling [Fintype H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) : ℝ≥0∞ :=
  let L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow μ)
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 2 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

private theorem unifiedSolution_avgExpectedCost_le_tight_aux [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {μ L : ℝ} (hμ0 : 0 ≤ μ)
    (hsync_pt : ∀ p n, (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays (unifiedWorld dep p)
          lookahead) n
      ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2))
    (hlat_pt : ∀ p n, (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays (unifiedWorld dep p)
          lookahead) n
      ≤ ENNReal.ofReal L)
    (htrk_pt : ∀ p n, (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays (unifiedWorld dep p)
          lookahead) n
      ≤ ENNReal.ofReal (2 * L ^ 2)
          + ENNReal.ofReal 2 * ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2))
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate))) :
    let rOut := dep.rate * Real.exp maxClockLogRate
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
        + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
        + (c.tracking : ℝ≥0∞)
            * (ENNReal.ofReal (2 * L ^ 2)
              + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
        + (c.roughness : ℝ≥0∞)
            * ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow μ)
        + (c.missed : ℝ≥0∞)
            * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
              + ENNReal.ofReal 2 * ENNReal.ofReal (μ * rOut))
        + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut) := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set Lh := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hu1 : u < 1 := by linarith
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
    ∂unifiedMeasure
  set fRough : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
    ∂unifiedMeasure
  set fTgt : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T ∂unifiedMeasure
  set fSpan : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
  have h_out_mono : Monotone fOut := fun T₁ T₂ h12 => lintegral_mono fun p => by
    unfold World.accruedOutputs; gcongr with r _ k
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
    · exact zero_le
    · exact le_rfl
  have h_tgt_mono : Monotone fTgt := fun T₁ T₂ h12 => lintegral_mono fun p => by
    unfold World.accruedFrames; gcongr with n
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
    · exact zero_le
    · exact le_rfl
  have hspan_longRun : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun T₁ T₂ h12 => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      ENNReal.ofReal_ne_top fun N => ?_
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, one_mul]
  have htgt_longRun : longRun fTgt ≤ ENNReal.ofReal unifiedTargetSqMoment := by
    refine longRun_le_of_nat_bound h_tgt_mono
      (C := ENNReal.ofReal unifiedTargetSqMoment
        * ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    refine (unifiedWorld_accruedFrames_target_sq_lintegral_le dep ((N : ℝ) + 1)).trans_eq ?_
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, mul_add]
  have hout_longRun : longRun fOut ≤ ENNReal.ofReal rOut := by
    refine longRun_le_of_nat_bound h_out_mono
      (C := ENNReal.ofReal (11 * rOut + 1)) ENNReal.ofReal_ne_top fun N => ?_
    dsimp only [fOut]
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
              ∂unifiedMeasure
          ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
              ∂unifiedMeasure := lintegral_mono fun p => by
                unfold World.accruedOutputs; gcongr with r _
                exact unifiedWorld_outCount_le dep p r hT_nn
        _ = ∫⁻ θ, (∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
              ∂dynMeasure) ∂hyperMeasure := by
                unfold unifiedMeasure
                refine MeasureTheory.lintegral_prod _ (Measurable.aemeasurable ?_)
                refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
                change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r))))) + 1)
                fun_prop
        _ ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
              ∂hyperMeasure := by
                refine lintegral_mono fun θ => ?_
                rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                  lintegral_finsetSum _ fun r _ => by
                    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
                    fun_prop]
                have hper : ∀ r : Fin R,
                    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                      ∂dynMeasure
                    ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                  intro r
                  have hrew : ∀ ω : DynSpace H R,
                      ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                      = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ENNReal.ofReal
                          (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
                    intro ω
                    have h1 : rOut * (((N : ℝ) + 1)
                          + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                        = rOut * (N : ℝ) + (rOut + 1)
                          + rOut
                            * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
                      ring
                    rw [h1,
                      ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                      ENNReal.ofReal_add (by positivity) (by linarith),
                      ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn,
                      ENNReal.ofReal_natCast]
                  simp_rw [hrew]
                  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                          (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                          ∂dynMeasure
                      ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                          gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                    _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                          rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                            ← ENNReal.ofReal_add (by linarith) (by linarith)]
                          congr 2; ring
                calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                        ∂dynMeasure
                    ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                        (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                        gcongr with r _; exact hper r
                  _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                          ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [lintegral_const, measure_univ, mul_one]
  have hrough_longRun : longRun fRough
      ≤ ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow μ) :=
    unifiedSolution_roughness_longRun_le dep lookahead c hu0 hu1 ha ermWindow hμ0 hmute
  set C0 : ℝ≥0∞ := ENNReal.ofReal (1 + rOut * (Lh + Real.exp maxClockLogRate / dep.rate))
  set B0 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B2 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
  set B3 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal 2 + (c.discontinuities : ℝ≥0∞)
  set B4 : ℝ≥0∞ := (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
  have hB0_top : B0 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB1_top : B1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB2_top : B2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB3_top : B3 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hB4_top : B4 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
        ∂unifiedMeasure
      ≤ B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T
        + (c.roughness : ℝ≥0∞) * fRough T + B4 := by
    intro T hT_nn
    have hm_out : Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
      have hts : (fun p : UnifiedSpace H R =>
            ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
              if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0 :=
        funext fun _ => tsum_eq_iSup_sum
      rw [hts]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
        Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) measurable_const measurable_const
    have hm_tgt : Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
      unfold World.accruedFrames
      have hts : (fun p : UnifiedSpace H R =>
            ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
              ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
                * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n)
            else 0)
          = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
              if (unifiedWorld dep p).source.capture n < T then
                ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
                  * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
              else 0 := funext fun _ => tsum_eq_iSup_sum
      rw [hts]
      refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
      refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
        measurable_const) ?_ measurable_const
      exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
        ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
          ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
    have hm_mute : Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
          T := by
      classical
      let : MeasurableSpace H := ⊤
      have : MeasurableSingletonClass H := ⟨fun _ => trivial⟩
      obtain ⟨S, G, hS, _, hSG⟩ := measurable_codedPlays_of_world
        (unifiedWorld_measurableWorld dep)
        (unifiedSolution_codedMeasurable dep lookahead c u adaptTime ermWindow) lookahead
      unfold World.accruedOutputs
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
      have hts : (fun p : UnifiedSpace H R => ∑' k : ℕ,
            if ((unifiedWorld dep p).speaker r).out k < T then
              (if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) else 0)
          = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
              if ((unifiedWorld dep p).speaker r).out k < T then
                (if p ∈ (S r k)ᶜ then (1 : ℝ≥0∞) else 0) else 0 := funext fun p => by
        rw [tsum_eq_iSup_sum]
        refine iSup_congr fun s => Finset.sum_congr rfl fun k _ => ?_
        have heq : (σ.plays (unifiedWorld dep p) lookahead r k = none) ↔ p ∈ (S r k)ᶜ := by
          rw [hSG p r k]; simp [StreamingWorld.playsSG]
        by_cases hlt : ((unifiedWorld dep p).speaker r).out k < T
        · simp [hlt, heq]
        · simp [hlt]
      rw [hts]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
        Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) (Measurable.ite (hS r k).compl measurable_const measurable_const)
          measurable_const
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
        ≤ (((B0 * fSpan T
            + B1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
            + B2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B3 * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T)
          + (c.roughness : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
              ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          + B4 := by
      intro p; set w := unifiedWorld dep p; set plays := σ.plays w lookahead
      unfold World.accruedCost
      have hsync : w.accruedFrames (w.syncCost plays) T
          ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * fSpan T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
                * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
                tsum_le_tsum fun n => by
                  split_ifs
                  · gcongr; exact hsync_pt p n
                  · simp
          _ = ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
                * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
                ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * fSpan T := by
                gcongr; exact unifiedWorld_frameSpan_le dep p T
      have hlat : w.accruedFrames (w.latencyCost plays) T ≤ ENNReal.ofReal L * fSpan T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.latencyCost plays n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
                tsum_le_tsum fun n => by
                  split_ifs
                  · gcongr; exact hlat_pt p n
                  · simp
          _ = ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
                ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal L * fSpan T := by gcongr; exact unifiedWorld_frameSpan_le dep p T
      have htrk : w.accruedFrames (w.trackingCost plays) T
          ≤ ENNReal.ofReal (2 * L ^ 2) * fSpan T
            + ENNReal.ofReal 2
              * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.trackingCost plays n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
                  ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal 2 * (if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                tsum_le_tsum fun n => by
                  split_ifs
                  · calc w.trackingCost plays n
                          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                        ≤ (ENNReal.ofReal (2 * L ^ 2)
                            + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                            gcongr; exact htrk_pt p n
                      _ = _ := by rw [add_mul, mul_assoc]
                  · simp
          _ = ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
              + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
      have hmiss := unifiedSolution_accruedOutputs_missed_le_tight dep lookahead c hu0 hu2 ha.le
        ermWindow p hT_nn
      have hdisc := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime
        ermWindow p hT_nn
      calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
          ≤ (c.sync : ℝ≥0∞)
                * (ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * fSpan T)
            + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * fSpan T)
            + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * fSpan T
                + ENNReal.ofReal 2
                  * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
            + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                  * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                + ENNReal.ofReal 2
                  * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                + C0)
            + (c.discontinuities : ℝ≥0∞)
                * (w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                  + 1) := by gcongr
        _ = _ := by dsimp only [B0, B1, B2, B3, B4]; ring
    have hm01 : Measurable fun p : UnifiedSpace H R =>
        B0 * fSpan T + B1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T :=
      measurable_const.add (measurable_const.mul hm_tgt)
    have hm012 : Measurable fun p : UnifiedSpace H R =>
        (B0 * fSpan T + B1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
        + B2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T :=
      hm01.add (measurable_const.mul hm_out)
    have hm0123 : Measurable fun p : UnifiedSpace H R =>
        ((B0 * fSpan T + B1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
        + B2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
        + B3 * (unifiedWorld dep p).accruedOutputs
            (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
              then (1 : ℝ≥0∞) else 0) T :=
      hm012.add (measurable_const.mul hm_mute)
    calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
            ∂unifiedMeasure
        ≤ ∫⁻ p, ((((B0 * fSpan T + B1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
              + B2 * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
              + B3 * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T)
            + (c.roughness : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
                ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
            + B4) ∂unifiedMeasure := lintegral_mono hpt
      _ = B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T
            + (c.roughness : ℝ≥0∞) * fRough T + B4 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_add_left hm0123, lintegral_add_left hm012, lintegral_add_left hm01,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ hB1_top, lintegral_const_mul' _ _ hB2_top,
            lintegral_const_mul' _ _ hB3_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have hconst_zero : longRun (fun _ => B4) = 0 :=
    le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB4_top fun _ => by simp) zero_le
  have havg_le : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T
          + (c.roughness : ℝ≥0∞) * fRough T + B4) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  calc σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T
            + (c.roughness : ℝ≥0∞) * fRough T + B4) := havg_le
    _ ≤ longRun (fun T => B0 * fSpan T) + longRun (fun T => B1 * fTgt T)
          + longRun (fun T => B2 * fOut T) + longRun (fun T => B3 * fMute T)
          + longRun (fun T => (c.roughness : ℝ≥0∞) * fRough T) + longRun (fun _ => B4) := by
          have h1 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T
            + B3 * fMute T + (c.roughness : ℝ≥0∞) * fRough T) (fun _ => B4)
          have h2 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T
            + B3 * fMute T) (fun T => (c.roughness : ℝ≥0∞) * fRough T)
          have h3 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T)
            (fun T => B3 * fMute T)
          have h4 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T) (fun T => B2 * fOut T)
          have h5 := longRun_add_le (fun T => B0 * fSpan T) (fun T => B1 * fTgt T)
          exact h1.trans (add_le_add (h2.trans (add_le_add
            (h3.trans (add_le_add (h4.trans (add_le_add h5 le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ B0 * longRun fSpan + B1 * longRun fTgt + B2 * longRun fOut + B3 * longRun fMute
          + (c.roughness : ℝ≥0∞) * longRun fRough + 0 := by
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB0_top fSpan
          · exact longRun_const_mul_le hB1_top fTgt
          · exact longRun_const_mul_le hB2_top fOut
          · exact longRun_const_mul_le hB3_top fMute
          · exact longRun_const_mul_le ENNReal.coe_ne_top fRough
    _ ≤ B0 * 1 + B1 * ENNReal.ofReal unifiedTargetSqMoment + B2 * ENNReal.ofReal rOut
          + B3 * ENNReal.ofReal (μ * rOut)
          + (c.roughness : ℝ≥0∞)
              * ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow μ)
          + 0 := by gcongr
    _ = _ := by
          dsimp only [B0, B1, B2, B3, rOut]
          rw [mul_one, add_zero, ENNReal.ofReal_mul hα_nn]; ring

/-- **Tight mute-rate-parameterized integrated cost upper bound (`unifiedTightCeiling`)** for
arbitrary finite topologies (`0 ≤ u ≤ 1 / 2`, `0 < adaptTime`). -/
theorem unifiedSolution_avgExpectedCost_le_tight [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate))) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedTightCeiling dep lookahead c u adaptTime ermWindow μ :=
  unifiedSolution_avgExpectedCost_le_tight_aux dep lookahead c hu0 hu2 ha ermWindow hμ0
    (fun p n => unifiedSolution_syncCost_le_tight dep lookahead c u ha.le ermWindow p n)
    (fun p n => unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n)
    (fun p n => unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow p n) hmute

/-- **Local tight mute-rate-parameterized integrated cost upper bound (`unifiedLocalTightCeiling`)**
for local deployments (`∀ r, dep.host r = dep.sender`, `0 ≤ u ≤ 1 / 2`, `0 < adaptTime`). -/
theorem unifiedSolution_avgExpectedCost_le_local_tight [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate))) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow μ :=
  unifiedSolution_avgExpectedCost_le_tight_aux dep lookahead c hu0 hu2 ha ermWindow hμ0
    (fun p n =>
      unifiedSolution_local_syncCost_le_tight dep lookahead c u ha.le ermWindow hlocal p n)
    (fun p n => unifiedSolution_local_latencyCost_le dep lookahead c u ha.le ermWindow hlocal p n)
    (fun p n => unifiedSolution_local_trackingCost_le dep lookahead c u ha.le ermWindow hlocal p n)
    hmute

/-- **Non-triviality & formal refutation of `CodedSolution.silence` via `unifiedTightCeiling`**
(arbitrary finite deployments, supporting ALL-6-NONZERO weights). -/
theorem unifiedSolution_nonTrivial_optimal_refutes_silence_tight [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hR : 0 < R)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (h2lt : 2 * unifiedTightCeiling dep lookahead c u adaptTime ermWindow μ
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U := unifiedTightCeiling dep lookahead c u adaptTime ermWindow μ
    let F := unifiedNonGaugeFloor dep c u
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c
        < (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F)
          (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro U F
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hU : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    unifiedSolution_avgExpectedCost_le_tight dep lookahead c hu0 hu2 ha ermWindow hμ0 hmute
  have hopt : UnifiedOptimalWithin dep lookahead c u (U - F) σ :=
    unifiedOptimalWithin_of_bounds dep lookahead c u hcmp hU
      (fun _ _ hτ => hτ.nonGaugeFloor_le_leastExpectedCost) le_add_tsub
  have h1lt : U < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) :=
    lt_of_le_of_lt (by
      have : (1 : ℝ≥0∞) * U ≤ 2 * U := mul_le_mul_of_nonneg_right (by norm_num) zero_le
      rwa [one_mul] at this) h2lt
  refine ⟨lt_of_le_of_lt hU (lt_of_lt_of_le h1lt (unified_silence_leastExpectedCost_ge dep lookahead
      c hR)), hopt, fun hsil => ?_⟩
  have hle := hsil.2 (Msg H R ℝ) σ hcmp
  have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c :=
    (unified_silence_leastExpectedCost_ge dep lookahead c hR).trans
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
  have hσ_least : σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans hU
  have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) ≤ 2 * U :=
    calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c := hsf
      _ ≤ σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c + (U - F) := hle
      _ ≤ U + U := add_le_add hσ_least tsub_le_self
      _ = 2 * U := (two_mul U).symm
  exact not_lt_of_ge h2 h2lt

/-- **Non-triviality & formal refutation of `CodedSolution.silence` via `unifiedLocalTightCeiling`**
(local deployments, supporting ALL-6-NONZERO weights including active `c.sync > 0`). -/
theorem unifiedSolution_nonTrivial_optimal_refutes_silence_local_tight [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hR : 0 < R)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (h2lt : 2 * unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow μ
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U := unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow μ
    let F := unifiedNonGaugeFloor dep c u
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c
        < (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F)
          (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro U F
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hU : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    unifiedSolution_avgExpectedCost_le_local_tight dep lookahead c hu0 hu2 ha ermWindow hμ0 hlocal
      hmute
  have hopt : UnifiedOptimalWithin dep lookahead c u (U - F) σ :=
    unifiedOptimalWithin_of_bounds dep lookahead c u hcmp hU
      (fun _ _ hτ => hτ.nonGaugeFloor_le_leastExpectedCost) le_add_tsub
  have h1lt : U < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) :=
    lt_of_le_of_lt (by
      have : (1 : ℝ≥0∞) * U ≤ 2 * U := mul_le_mul_of_nonneg_right (by norm_num) zero_le
      rwa [one_mul] at this) h2lt
  refine ⟨lt_of_le_of_lt hU (lt_of_lt_of_le h1lt (unified_silence_leastExpectedCost_ge dep lookahead
      c hR)), hopt, fun hsil => ?_⟩
  have hle := hsil.2 (Msg H R ℝ) σ hcmp
  have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
          unifiedMeasure (unifiedWorld dep) lookahead c :=
    (unified_silence_leastExpectedCost_ge dep lookahead c hR).trans
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
  have hσ_least : σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans hU
  have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) ≤ 2 * U :=
    calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            unifiedMeasure (unifiedWorld dep) lookahead c := hsf
      _ ≤ σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c + (U - F) := hle
      _ ≤ U + U := add_le_add hσ_least tsub_le_self
      _ = 2 * U := (two_mul U).symm
  exact not_lt_of_ge h2 h2lt

/-- **Zero-`(exp (2κ) - 1 + u)`-floor missed-sample bound for `unifiedSolution` (`gap` form):**
on every continuous step `missedAt = 0` identically (`missedAt_eq_zero_of_continuous_withinStep`),
so total missed samples up to `K` vanish linearly with the muted-sample count and the resume-gap
count! -/
theorem unifiedSolution_sum_missedAt_le_of_gaps (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 ≤ adaptTime)
    (ermWindow : ℕ) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ Real.exp (2 * maxClockLogRate)
          * (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
        + (2 + dep.rate * Real.exp maxClockLogRate
            * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate)))
          * (((Finset.range K).filter fun k =>
              (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card : ℝ) := by
  set w := unifiedWorld dep p
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set plays := σ.plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set Cgap : ℝ := 2 + dep.rate * Real.exp maxClockLogRate
    * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate))
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hCgap_nn : 0 ≤ Cgap := by
    dsimp only [Cgap]
    have : 0 ≤ dep.rate * Real.exp maxClockLogRate
        * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate)) :=
      mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        (add_nonneg (by linarith)
          (mul_nonneg (by norm_num) (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)))
    linarith
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  -- Track the active muted run length `tailNone` since the last played sample `kₘ`.
  have hmain : ∀ M : ℕ,
      let Nnone := ((Finset.range M).filter fun k => plays r k = none).card
      let Ngap := ((Finset.range M).filter fun k =>
        (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card
      (∀ k < M, plays r k = none) ∧ (∑ k ∈ Finset.range M, (missedAt (plays r) k : ℝ)) = (Nnone : ℝ)
      ∨ ∃ (kₘ : ℕ) (xₘ : ℝ),
          kₘ < M ∧ plays r kₘ = some xₘ
          ∧ (∀ j, kₘ < j → j < M → plays r j = none)
          ∧ (∑ k ∈ Finset.range M, (missedAt (plays r) k : ℝ))
              + (Real.exp (2 * maxClockLogRate) - 1) * (((M - 1 - kₘ : ℕ) : ℝ))
              ≤ Real.exp (2 * maxClockLogRate) * (Nnone : ℝ) + Cgap * (Ngap : ℝ) := by
    intro M
    induction M with
    | zero => left; exact ⟨fun _ h => by omega, by simp⟩
    | succ M ih =>
        have hnone_succ : ((Finset.range (M + 1)).filter fun k => plays r k = none).card
            = ((Finset.range M).filter fun k => plays r k = none).card
              + if plays r M = none then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs
          · rw [Finset.card_insert_of_notMem (by simp)]
          · rfl
        have hgap_succ : ((Finset.range (M + 1)).filter fun k =>
              (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card
            = ((Finset.range M).filter fun k =>
              (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card
              + if (plays r M).isSome ∧ 0 < M ∧ plays r (M - 1) = none then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs
          · rw [Finset.card_insert_of_notMem (by simp)]
          · rfl
        rcases ih with ⟨hall, hsum⟩ | ⟨kₘ, xₘ, hmM, hxm, htail, hpot⟩
        · cases hM : plays r M with
          | none =>
              left
              refine ⟨fun k hk => ?_, ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                · exact hall k hlt
                · exact hM
              · rw [Finset.sum_range_succ, hsum, hnone_succ, ite_eq_left hM]
                have hmM' : missedAt (plays r) M = 1 := by simp [missedAt, hM]
                rw [hmM']; push_cast; ring
          | some y =>
              right
              have hM_ne : plays r M ≠ none := by simp [hM]
              have hmM' : missedAt (plays r) M = 0 := by
                unfold missedAt; rw [hM]; dsimp only
                have hno : ¬ ∃ j < M, (plays r j).isSome := by
                  rintro ⟨j, hj, hjs⟩; rw [hall j hj] at hjs; simp at hjs
                simp [hno]
              refine ⟨M, y, Nat.lt_succ_self M, hM, fun _ h1 h2 => by omega, ?_⟩
              rw [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
                Finset.sum_range_succ, hsum, hmM', Nat.cast_zero, add_zero, hnone_succ,
                ite_eq_right hM_ne, add_zero]
              have h1 : (((Finset.range M).filter fun k => plays r k = none).card : ℝ)
                  ≤ Real.exp (2 * maxClockLogRate)
                    * (((Finset.range M).filter fun k => plays r k = none).card : ℝ) :=
                le_mul_of_one_le_left (Nat.cast_nonneg _) he2_ge1
              have h2 : 0 ≤ Cgap * (((Finset.range (M + 1)).filter fun k =>
                  (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card : ℝ) :=
                mul_nonneg hCgap_nn (Nat.cast_nonneg _)
              linarith
        · cases hM : plays r M with
          | none =>
              right
              have hmM' : missedAt (plays r) M = 1 := by simp [missedAt, hM]
              have hcond_f : ¬ ((plays r M).isSome ∧ 0 < M ∧ plays r (M - 1) = none) := by
                simp [hM]
              have hdiff : M + 1 - 1 - kₘ = (M - 1 - kₘ) + 1 := by omega
              refine ⟨kₘ, xₘ, by omega, hxm, ?_, ?_⟩
              · intro j h1 h2
                rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
                · exact htail j h1 hlt
                · exact hM
              · rw [Finset.sum_range_succ, hmM', hnone_succ, ite_eq_left hM, hgap_succ,
                  ite_eq_right hcond_f, add_zero, hdiff]
                push_cast
                linarith
          | some y =>
              right
              have hM_ne : plays r M ≠ none := by simp [hM]
              by_cases hcont : kₘ + 1 = M
              · have hstep := unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
                  lookahead r hxm (hcont ▸ hM)
                have hmM' : missedAt (plays r) M = 0 :=
                  hcont ▸ missedAt_eq_zero_of_continuous_withinStep hu1 hxm (hcont ▸ hM) hstep
                have hcond_f : ¬ ((plays r M).isSome ∧ 0 < M ∧ plays r (M - 1) = none) := by
                  rintro ⟨_, _, hp⟩
                  have heq : M - 1 = kₘ := by omega
                  rw [heq, hxm] at hp; cases hp
                refine ⟨M, y, Nat.lt_succ_self M, hM, fun _ h1 h2 => by omega, ?_⟩
                rw [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
                  Finset.sum_range_succ, hmM', Nat.cast_zero, add_zero, hnone_succ,
                  ite_eq_right hM_ne, add_zero, hgap_succ, ite_eq_right hcond_f, add_zero]
                have hzero_tail : M - 1 - kₘ = 0 := by omega
                rw [hzero_tail, Nat.cast_zero, mul_zero, add_zero] at hpot
                exact hpot
              · have hgap_lt : kₘ + 1 < M := by omega
                have hcond_t : (plays r M).isSome ∧ 0 < M ∧ plays r (M - 1) = none :=
                  ⟨by simp [hM], by omega, htail (M - 1) (by omega) (by omega)⟩
                have hfg : Nat.findGreatest (fun j => (plays r j).isSome) (M - 1) = kₘ := by
                  refine le_antisymm ?_ (Nat.le_findGreatest (by omega) (by simp [hxm]))
                  by_contra hgt
                  push Not at hgt
                  have hle : Nat.findGreatest (fun j => (plays r j).isSome) (M - 1) ≤ M - 1 :=
                    Nat.findGreatest_le (M - 1)
                  have hspec := Nat.findGreatest_spec (P := fun j => (plays r j).isSome)
                    (n := M - 1) (m := kₘ) (by omega) (by simp [hxm])
                  have hnone := htail (Nat.findGreatest (fun j => (plays r j).isSome) (M - 1)) hgt
                    (by omega)
                  rw [hnone] at hspec; simp at hspec
                have hex : ∃ j < M, (plays r j).isSome := ⟨kₘ, hmM, by simp [hxm]⟩
                have hmM_eq : missedAt (plays r) M
                    = (⌊y - xₘ - 1⌋ - ((M - 1 - kₘ : ℕ) : ℤ)).toNat + ⌊1 - (y - xₘ)⌋.toNat := by
                  unfold missedAt; rw [hM]; dsimp only
                  rw [ite_eq_left hex, hfg, hxm]
                obtain ⟨hxm0, hlm_lo, _, hlm_hi⟩ :=
                  unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxm
                obtain ⟨hy0, hly_lo, _, hly_hi⟩ :=
                  unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hM
                have hres := missedAt_resume_le_of_latency dep p r hmM hxm0 hy0
                have hlag_diff :
                    |((w.speaker r).out kₘ - w.captured xₘ) - ((w.speaker r).out M - w.captured y)|
                      ≤ 2 * L + 2 * (Real.exp maxClockLogRate / dep.rate) := by
                  rw [abs_le]
                  constructor <;> linarith
                have hres_bd : (missedAt (plays r) M : ℝ)
                    ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((M : ℝ) - (kₘ : ℝ))
                      + (Cgap - 1) := by
                  rw [hmM_eq]
                  have hmul := mul_le_mul_of_nonneg_left hlag_diff
                    (mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le)
                  dsimp only [Cgap]
                  linarith
                have hM_sub : (M : ℝ) - (kₘ : ℝ) = ((M - 1 - kₘ : ℕ) : ℝ) + 1 := by
                  have h1 : M - 1 - kₘ + 1 + kₘ = M := by omega
                  have h2 : (((M - 1 - kₘ + 1 + kₘ : ℕ) : ℝ)) = (M : ℝ) := by exact_mod_cast h1
                  push_cast at h2
                  linarith
                have he2_le2 : Real.exp (2 * maxClockLogRate) - 1 ≤ 1 := by
                  have h1 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
                    have hneg : 1 - 2 * maxClockLogRate ≤ Real.exp (-(2 * maxClockLogRate)) := by
                      linarith [Real.add_one_le_exp (-(2 * maxClockLogRate))]
                    have hpos : (1 / 2 : ℝ) ≤ 1 - 2 * maxClockLogRate := by
                      unfold maxClockLogRate; norm_num
                    have hinv : Real.exp (2 * maxClockLogRate)
                        ≤ (Real.exp (-(2 * maxClockLogRate)))⁻¹ := by
                      rw [Real.exp_neg, inv_inv]
                    calc Real.exp (2 * maxClockLogRate)
                        ≤ (1 - 2 * maxClockLogRate)⁻¹ :=
                          hinv.trans (inv_anti₀ (by linarith) hneg)
                      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
                      _ = 2 := by norm_num
                  linarith
                refine ⟨M, y, Nat.lt_succ_self M, hM, fun _ h1 h2 => by omega, ?_⟩
                rw [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
                  Finset.sum_range_succ, hnone_succ, ite_eq_right hM_ne, add_zero, hgap_succ,
                  ite_eq_left hcond_t]
                have htail_eq : (Real.exp (2 * maxClockLogRate) - 1) * ((M : ℝ) - (kₘ : ℝ))
                    = (Real.exp (2 * maxClockLogRate) - 1) * ((M - 1 - kₘ : ℕ) : ℝ)
                      + (Real.exp (2 * maxClockLogRate) - 1) := by rw [hM_sub]; ring
                push_cast
                linarith
  rcases hmain K with ⟨_, hsum⟩ | ⟨kₘ, _, _, _, _, hpot⟩
  · have h1 : (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
        ≤ Real.exp (2 * maxClockLogRate)
          * (((Finset.range K).filter fun k => plays r k = none).card : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) he2_ge1
    have h2 : 0 ≤ Cgap * (((Finset.range K).filter fun k =>
        (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card : ℝ) :=
      mul_nonneg hCgap_nn (Nat.cast_nonneg _)
    linarith
  · have hnn : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * (((K - 1 - kₘ : ℕ) : ℝ)) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith

end SharpMuteAndGapCeilings

/-! ## Section 3: Unconditional Integrated & Per-Hyperparameter Conditional Optimality -/

section IntegratedAndConditionalOptimality

variable [DecidableEq H]

/-- Explicit finite integrated optimality gap of `unifiedSolution` on `UnifiedWorld` relative to
the proved non-gauge Bayes oracle floor `unifiedNonGaugeFloor`. -/
def unifiedOptimalGap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ≥0∞ :=
  unifiedTailCeiling dep lookahead c u adaptTime ermWindow - unifiedNonGaugeFloor dep c u

theorem unifiedOptimalGap_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    unifiedOptimalGap dep lookahead c u adaptTime ermWindow < ⊤ :=
  lt_of_le_of_lt tsub_le_self (unifiedTailCeiling_lt_top dep lookahead c u adaptTime ermWindow)

/-- **Universal finite-gap integrated optimality of `unifiedSolution` on `UnifiedWorld`:**
holds for **every** finite deployment topology `dep : Deployment H R`, every `lookahead`, `c`,
`0 ≤ u < 1`, `0 < adaptTime`, and `ermWindow`, with **zero** extra hypotheses and an explicit
finite worst-case margin `unifiedOptimalGap < ⊤`. Because `unifiedTailCeiling` bounds arbitrary
topologies without a closed-loop mute-rate bound, this universal margin exceeds the cost of
`CodedSolution.silence`; zero-hypothesis silence-refuting optimality certificates live in
`UnifiedLocalPlay.lean`, `UnifiedSeparations.lean`, and `UnifiedCondSeparation.lean`. -/
theorem unifiedSolution_unifiedOptimalWithin [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) :
    UnifiedOptimalWithin dep lookahead c u
      (unifiedOptimalGap dep lookahead c u adaptTime ermWindow)
      (unifiedSolution dep lookahead c u adaptTime ermWindow) :=
  unifiedOptimalWithin_of_bounds dep lookahead c u
    (unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow)
    (unifiedSolution_avgExpectedCost_le dep lookahead c hu0 hu1 ha ermWindow)
    (fun _ _ hτ => hτ.nonGaugeFloor_le_leastExpectedCost)
    le_add_tsub


/-- **Baseline separation package on `UnifiedWorld`:**
collects the unconditional strictly positive lower-bound barriers for all four canonical baselines
(`Silence`, `TargetBlind`/`FixedDelay`, `NoArq`/`UnifiedHandoverOnly`, and `Star`) on the single
unified model `UnifiedWorld`. -/
theorem unified_all_baseline_lower_bounds [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hR : 0 < R) (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender)
    (hm : 0 < c.missed) (ht : 0 < c.tracking) :
    (0 < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ∧ ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
          ≤ (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
              unifiedMeasure (unifiedWorld dep) lookahead c)
    ∧ (0 < unifiedTargetBlindFloor dep c u
      ∧ ∀ (Msg : Type) (τ : CodedSolution H R Msg), TargetBlind τ →
          (∀ T : Time, Measurable fun p : UnifiedSpace H R =>
            (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T) →
          (∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) →
          unifiedTargetBlindFloor dep c u
            ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c)
    ∧ (0 < unifiedNoArqMissedFloor dep c u
      ∧ ∀ (Msg : Type) (τ : CodedSolution H R Msg), UnifiedHandoverOnly dep τ →
          (∀ T : Time, Measurable fun p : UnifiedSpace H R =>
            (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T) →
          (∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) →
          unifiedNoArqMissedFloor dep c u
            ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c)
    ∧ (0 < unifiedStarGaugeFloor dep c u
      ∧ ∀ (Msg : Type) (τ : CodedSolution H R Msg), τ.IsStar dep.sender →
          (∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
            ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
              (PathSample.buildWorld θ ω hreg dep).accruedCost
                (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1)
                = F (θ, ω)) →
          (∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) →
          unifiedStarGaugeFloor dep c u
            ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c) := by
  have hm_r : (0 : ℝ) < (c.missed : ℝ) := NNReal.coe_pos.mpr hm
  have ht_r : (0 : ℝ) < (c.tracking : ℝ) := NNReal.coe_pos.mpr ht
  refine ⟨⟨ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hm_r dep.rate_pos) (Real.exp_pos _)),
      unified_silence_leastExpectedCost_ge dep lookahead c hR⟩,
    ⟨unifiedTargetBlindFloor_pos dep hR ht hm hu1,
      fun _ τ htb hm_a hst =>
        unified_targetBlind_leastExpectedCost_ge dep τ lookahead c hu0 hu1 htb hm_a hst⟩,
    ⟨unifiedNoArqMissedFloor_pos dep hrem hm hu1,
      fun _ τ hho hm_a hst =>
        unified_noArq_outage_missed_lower_bound dep τ lookahead c hu0 hu1 hho hm_a hst⟩,
    ⟨unifiedStarGaugeFloor_pos_of_tracking dep hrem hu1 hm_r ht_r,
      fun _ τ hstar hacc hst =>
        unifiedStarGaugeFloor_le_leastExpectedCost dep hR lookahead c hu0 hu1 τ hstar hacc hst⟩⟩

/-- **Positive-mass regime-slice coverage summary on `UnifiedWorld`:** all four realistic
deployment regimes (`wiredLanSlice`, `hybridSlice`, `wifiSlice`, `congestedWifiSlice`) are
Borel measurable and carry strictly positive `hyperMeasure` mass for arbitrary finite topologies. -/
theorem unifiedWorld_four_regimes_pos [Fintype H] :
    (MeasurableSet (wiredLanSlice (H := H) (R := R))
      ∧ 0 < hyperMeasure (wiredLanSlice (H := H) (R := R)))
    ∧ (MeasurableSet (hybridSlice (H := H) (R := R))
      ∧ 0 < hyperMeasure (hybridSlice (H := H) (R := R)))
    ∧ (MeasurableSet (wifiSlice (H := H) (R := R))
      ∧ 0 < hyperMeasure (wifiSlice (H := H) (R := R)))
    ∧ (MeasurableSet (congestedWifiSlice (H := H) (R := R))
      ∧ 0 < hyperMeasure (congestedWifiSlice (H := H) (R := R))) :=
  ⟨⟨measurableSet_wiredLanSlice, hyperMeasure_wiredLanSlice_pos⟩,
    ⟨measurableSet_hybridSlice, hyperMeasure_hybridSlice_pos⟩,
    ⟨measurableSet_wifiSlice, hyperMeasure_wifiSlice_pos⟩,
    ⟨measurableSet_congestedWifiSlice, hyperMeasure_congestedWifiSlice_pos⟩⟩

end IntegratedAndConditionalOptimality

end Unisono.Solutions.Adaptive.Unified
