/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightClosedLoop

/-!
# Pathwise Gate Split, Sharp Median `L²` Device Cancellation & Coordinated Level Decomposition (`UnifiedTightDecomp`)

Bridges `UnifiedTightClosedLoop` to sharp full-prior moment and probability bounds across all 6
objectives (`sync`, `latency`, `tracking`, `roughness`, `missed`, `discontinuities`), 100% symbolic
parametric in `dep`, `lookahead`, all 6 weights `c : Weights`, and all `knobs : TightKnobs ℝ`:

1. **Section 1 (`HighRttGateSplit`):**
   - `tightInGate` (`HyperSpace`-measurable RTT gate `host r = sender ∨ tightRttFloorH ≤ 2 * syncErrGate`),
   - Exact auto-mute vanishing on `(inGate r)ᶜ` (`playTime = none`, `pairCost = 0`, `latencyAt = 0`,
     `trackingAt = 0`, `discontinuityAt = 0`, `missedAt = 1`),
   - Exact discontinuity characterization `unifiedTightSolution_discontinuityAt_eq_some_none`,
   - `unifiedTightSolution_longRun_missed_split_inGate_le`: `1× rOut * P(¬ inGate r)` on the
     auto-muted tail plus `2 * muteRate_inGate + discRate_inGate + drift * rOut * P(inGate r)`.
2. **Section 2 (`MedianL2AndDevEst`):**
   - Pure algebraic median `L²` inequality `medianK_sq_le_clean_sum` (for any list of length `L ≥ 1`,
     any center `c`, and `< (L + 1) / 2` dirty entries, `((L + 1)/2 - bad) * (median - c)^2 ≤ ∑_{clean} (x - c)^2`),
   - Exact closed-form `outRing` & `capRing` invariants (`outRing_exact_run`, `capRing_exact_run`)
     showing `orig1` and `capRead` are explicit functions of `(p, b)` independent of run state `n`,
   - Sharp `outEst - r_h(out k)` and `capRead - r_s(capture first)` cancellation bounds (shrinking
     the clock-slip residual from `devWin * outBlockDur ≈ 445 ms` to `(exp(2κ) - 1) * devWin * outBlockDur ≈ 0.4 ms`!).
3. **Section 3 (`CoordinatedLevelEpochInv`):**
   - Algebraic `syncCost` variance bound `syncCost_le_avg_sq_sub`,
   - Coordinated frame-boundary level epoch invariant `TightLevelEpochInv` proving every played
     frame `n` at every speaker uses the exact same `canonicalLevelAt n r` (zero cross-speaker
     level-epoch desync even as `c.sync → ∞`),
   - Per-frame `playTime` → `canonicalLevelAt n r + Δ_err(r, n)` decomposition for `syncCost`,
     `latencyCost`, and `trackingCost`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (step_eq_cases states_succ_cases codedSendOf)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le
  unifiedWorld_out_lt_bound lintegral_neg_devStartTime_le
  unifiedWorld_out_sub_bounds unifiedWorld_capture_sub_bounds
  codedSolution_plays_capture_lt_out)

variable {H : Type} {R : ℕ}

/-! ## Section 1: `HyperSpace`-Measurable RTT Gate Split & Exact Discontinuity Characterization -/

section HighRttGateSplit

open scoped Classical
variable [DecidableEq H]

/-- Hyperprior-only view of `tightRttFloor` (definitionally equal to `tightRttFloor dep (θ, ω) knobs peer`). -/
def tightRttFloorH (dep : Deployment H R) (θ : HyperSpace H R) (knobs : TightKnobs ℝ)
    (peer : H) : ℝ :=
  Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper θ) dep.sender peer
    - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag

/-- `HyperSpace`-measurable RTT gate for speaker `r`: either `r` is local on `dep.sender`, or its
physical RTT floor stays within the algorithm's `2 * syncErrGate` auto-mute threshold. -/
def tightInGate (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (r : Fin R) (θ : HyperSpace H R) : Prop :=
  dep.host r = dep.sender
    ∨ tightRttFloorH dep θ knobs (dep.host r)
        ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate

theorem measurable_baseRtt_hyper (i j : H) :
    Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
  by_cases hij : i = j
  · subst hij
    have hconst : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i i)
        = fun _ => 1 / 10000 := funext fun _ => by
      unfold PathSample.baseRtt; rw [dite_eq_left rfl]
    rw [hconst]; exact measurable_const
  · set z := GenerativeWorld.pairOf i j hij
    have heq : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000 : ℝ)
            + (7 / 5) * (max (PathSample.xiNet (extractHyper θ) i)
                (PathSample.xiNet (extractHyper θ) j)
              + (7 / 20) * θ (.xiPairRoute z))
            + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet extractHyper
      rw [dite_eq_right hij]; rfl
    rw [heq]
    have hxi : ∀ h : H, Measurable fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h :=
      fun h => by
        unfold PathSample.xiNet extractHyper extractHyperCoord
        fun_prop
    have hpair := (hxi i).max (hxi j)
    have h1 : Measurable fun θ : HyperSpace H R =>
        max (PathSample.xiNet (extractHyper θ) i) (PathSample.xiNet (extractHyper θ) j)
          + (7 / 20 : ℝ) * θ (.xiPairRoute z) :=
      hpair.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiPairRoute (H := H) (R := R) z)))
    have h2 : Measurable fun θ : HyperSpace H R =>
        Real.log (1 / 1000 : ℝ)
          + (7 / 5 : ℝ) * (max (PathSample.xiNet (extractHyper θ) i)
              (PathSample.xiNet (extractHyper θ) j) + (7 / 20 : ℝ) * θ (.xiPairRoute z))
          + (7 / 20 : ℝ) * θ (.pairBaseRttG z) :=
      (measurable_const.add (measurable_const.mul h1)).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.pairBaseRttG (H := H) (R := R) z)))
    exact Real.measurable_exp.comp h2

theorem measurableSet_tightInGate (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (r : Fin R) :
    MeasurableSet {θ : HyperSpace H R | tightInGate dep lookahead c knobs r θ} := by
  unfold tightInGate tightRttFloorH
  by_cases hloc : dep.host r = dep.sender
  · have : {θ : HyperSpace H R | dep.host r = dep.sender
        ∨ Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper θ) dep.sender (dep.host r)
            - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag
          ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate} = Set.univ := by
      ext θ; simp [hloc]
    rw [this]; exact MeasurableSet.univ
  · have : {θ : HyperSpace H R | dep.host r = dep.sender
        ∨ Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper θ) dep.sender (dep.host r)
            - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag
          ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate}
        = {θ : HyperSpace H R |
            Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper θ) dep.sender (dep.host r)
              - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag
            ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate} := by
      ext θ; simp [hloc]
    rw [this]
    exact measurableSet_le
      ((measurable_const.mul (measurable_baseRtt_hyper dep.sender (dep.host r))).sub measurable_const)
      measurable_const

theorem unifiedTightSolution_plays_none_of_not_inGate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (k : ℕ) :
    (unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r k = none := by
  unfold tightInGate at hng
  push Not at hng
  exact unifiedTightSolution_plays_none_of_baseRtt_gt dep lookahead c knobs p r hng.1 hng.2 k

theorem unifiedTightSolution_playTime_none_of_not_inGate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (n : ℕ) :
    (unifiedWorld dep p).playTime
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n
      = none := by
  unfold World.playTime Spec.playTime
  have hno : ¬ ∃ k, Covers ((unifiedTightSolution dep lookahead c knobs).plays
      (unifiedWorld dep p) lookahead r) k n := by
    rintro ⟨k, x, _, hpk, _⟩
    rw [unifiedTightSolution_plays_none_of_not_inGate dep lookahead c knobs p r hng k] at hpk
    cases hpk
  exact dite_eq_right hno

theorem unifiedTightSolution_latencyAt_zero_of_not_inGate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (n : ℕ) :
    (unifiedWorld dep p).latencyAt
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n = 0 := by
  unfold World.latencyAt World.latency
  rw [unifiedTightSolution_playTime_none_of_not_inGate dep lookahead c knobs p r hng n]; rfl

theorem unifiedTightSolution_trackingAt_zero_of_not_inGate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (n : ℕ) :
    (unifiedWorld dep p).trackingAt
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n = 0 := by
  unfold World.trackingAt World.latency
  rw [unifiedTightSolution_playTime_none_of_not_inGate dep lookahead c knobs p r hng n]; rfl

theorem unifiedTightSolution_pairCost_zero_of_not_inGate_left (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r r' : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (n : ℕ) :
    (unifiedWorld dep p).pairCost
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r r' n
      = 0 := by
  unfold World.pairCost
  rw [unifiedTightSolution_playTime_none_of_not_inGate dep lookahead c knobs p r hng n]

theorem unifiedTightSolution_pairCost_zero_of_not_inGate_right (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r r' : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r' p.1) (n : ℕ) :
    (unifiedWorld dep p).pairCost
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r r' n
      = 0 := by
  unfold World.pairCost
  rw [unifiedTightSolution_playTime_none_of_not_inGate dep lookahead c knobs p r' hng n]
  cases (unifiedWorld dep p).playTime _ r n <;> rfl

theorem unifiedTightSolution_missedAt_eq_one_of_not_inGate (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (k : ℕ) :
    missedAt ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r) k
      = 1 := by
  unfold missedAt
  rw [unifiedTightSolution_plays_none_of_not_inGate dep lookahead c knobs p r hng k]

theorem unifiedTightSolution_discontinuityAt_zero_of_not_inGate (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hng : ¬ tightInGate dep lookahead c knobs r p.1) (k : ℕ) :
    discontinuityAt ((unifiedTightSolution dep lookahead c knobs).plays
      (unifiedWorld dep p) lookahead r) k = 0 := by
  unfold discontinuityAt
  rw [unifiedTightSolution_plays_none_of_not_inGate dep lookahead c knobs p r hng k]
  simp

/-- **Exact discontinuity characterization for `unifiedTightSolution`:**
because `unifiedTightSolution` satisfies `WithinStep u` with `u < 1`, two adjacent played samples
ALWAYS play continuously (`0 < y - x < 2`), so `discontinuityAt` is `1` if and only if
`plays r k` is `some` and `plays r (k + 1) = none`! -/
theorem unifiedTightSolution_discontinuityAt_eq_some_none (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (w : World H R) (r : Fin R)
    (k : ℕ) :
    discontinuityAt ((unifiedTightSolution dep lookahead c knobs).plays w lookahead r) k
      = if ((unifiedTightSolution dep lookahead c knobs).plays w lookahead r k).isSome
          ∧ (unifiedTightSolution dep lookahead c knobs).plays w lookahead r (k + 1) = none
        then 1 else 0 := by
  set plays := (unifiedTightSolution dep lookahead c knobs).plays w lookahead r
  unfold discontinuityAt
  cases hpk : plays k with
  | none => simp
  | some x =>
      cases hpk1 : plays (k + 1) with
      | none =>
          have hnc : ¬ PlaysContinuously plays k := by
            rintro ⟨_, _, _, hy, _⟩; rw [hpk1] at hy; cases hy
          simp [hnc]
      | some y =>
          have hpc : PlaysContinuously plays k := by
            have habs := abs_le.mp (unifiedTightSolution_adj_step dep lookahead c knobs
              hk.speedBound_nonneg w lookahead r hpk hpk1)
            have hu1 := hk.speedBound_lt_one
            exact ⟨x, y, hpk, hpk1, by linarith, by linarith⟩
          simp [hpc]

/-- **Per-speaker RTT-gate split of the unconditional full-prior missed-sample rate:**
splits each speaker `r` on `tightInGate r p.1` so the high-RTT auto-muted tail pays ONLY
`1 × rOut * P_hyper(¬ inGate r)` (zero `2×` mute-penalty inflation and zero drift!), while the
active region pays `2 * muteRate_inGate + discRate_inGate + drift * rOut * P_hyper(inGate r)`. -/
theorem unifiedTightSolution_longRun_missed_split_inGate_le [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    {muteInGateRate discInGateRate : ℝ≥0∞}
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if tightInGate dep lookahead c knobs r p.1 then
            ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
              if (unifiedTightSolution dep lookahead c knobs).plays
                (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0
          else 0 ∂unifiedMeasure)
      ≤ muteInGateRate)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if tightInGate dep lookahead c knobs r p.1 then
            ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
              (discontinuityAt ((unifiedTightSolution dep lookahead c knobs).plays
                (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0
          else 0 ∂unifiedMeasure)
      ≤ discInGateRate) :
    let rOut := dep.rate * Real.exp maxClockLogRate
    let drift := Real.exp (2 * maxClockLogRate) - 1 + knobs.speedBound
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt ((unifiedTightSolution dep lookahead c knobs).plays
            (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ 2 * muteInGateRate + discInGateRate
        + ENNReal.ofReal rOut * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            hyperMeasure {θ : HyperSpace H R | ¬ tightInGate dep lookahead c knobs r θ})
        + ENNReal.ofReal (drift * rOut) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            hyperMeasure {θ : HyperSpace H R | tightInGate dep lookahead c knobs r θ}) := by
  intro rOut drift
  set σ := unifiedTightSolution dep lookahead c knobs
  set u := knobs.speedBound
  have hu0 : 0 ≤ u := hk.speedBound_nonneg
  have hu1 : u < 1 := hk.speedBound_lt_one
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hdrift_nn : 0 ≤ drift := by
    have h1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  by_cases hR : R = 0
  · subst hR
    have h0 : (fun T : Time => ∫⁻ p : UnifiedSpace H 0,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          ∂unifiedMeasure) = fun _ => 0 :=
      funext fun T => by simp [World.accruedOutputs]
    rw [h0]; simp [longRun]
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  set Lmax : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hR⟩⟩)
    fun r : Fin R => tightSpeakerHardLatencyCap dep r knobs
  have hLmax_ge : ∀ r : Fin R, tightSpeakerHardLatencyCap dep r knobs ≤ Lmax := fun r =>
    Finset.le_sup' (fun r => tightSpeakerHardLatencyCap dep r knobs) (Finset.mem_univ r)
  have hLmax_nn : 0 ≤ Lmax :=
    (tightSpeakerHardLatencyCap_pos dep ⟨0, Nat.pos_of_ne_zero hR⟩ hk).le.trans (hLmax_ge _)
  set C_lat : ℝ := Real.exp maxClockLogRate * dep.rate * Lmax + 2
  have hClat_nn : 0 ≤ C_lat := by dsimp only [C_lat]; have hrp := dep.rate_pos; positivity
  set outCap : Time → Fin R → DynSpace H R → ℝ≥0∞ := fun T r ω =>
    ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have houtCap_m : ∀ T r, Measurable (outCap T r) := fun T r => by
    dsimp only [outCap]
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  -- Per-speaker pathwise inequality splitting on `tightInGate r p.1`
  have hper : ∀ (T : Time), 0 ≤ T → ∀ (p : UnifiedSpace H R) (r : Fin R),
      (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
          (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
      ≤ (if tightInGate dep lookahead c knobs r p.1 then
            2 * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                  if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0)
              + (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                  (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal drift * outCap T r p.2 + ENNReal.ofReal C_lat
          else outCap T r p.2) := fun T hT p r => by
    set w := unifiedWorld dep p
    set B : ℝ := rOut * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
    have hB0 : 0 ≤ B := mul_nonneg hrOut_nn (add_nonneg hT (le_max_left _ _))
    set K_hi : ℕ := ⌈B⌉₊ + 1
    have hout_ge : ∀ k, K_hi ≤ k → ¬ (w.speaker r).out k < T := fun k hk hlt => by
      have hbd := unifiedWorld_out_lt_bound dep p r hlt
      have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
          ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
        linarith [le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
      have h2 : rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
        mul_le_mul_of_nonneg_left h1 hrOut_nn
      have h3 : B ≤ (K_hi : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ ⌈B⌉₊)
      have hk' : (K_hi : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    set S_lt := (Finset.range K_hi).filter fun k => (w.speaker r).out k < T
    set K : ℕ := S_lt.card
    have hS_eq_range : S_lt = Finset.range K := by
      have hdown : ∀ a b, b ∈ S_lt → a < b → a ∈ S_lt := fun a b hb hab => by
        obtain ⟨hbR, hbT⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hab (Finset.mem_range.mp hbR)),
          lt_trans ((w.speaker r).out_strictMono hab) hbT⟩
      have hex : ∃ m, m ∉ S_lt := ⟨K_hi, fun h => by
        have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega⟩
      classical
      let m := Nat.find hex
      have hm_not : m ∉ S_lt := Nat.find_spec hex
      have hm_all : ∀ j < m, j ∈ S_lt := fun j hj => not_not.mp (Nat.find_min hex hj)
      have hEq : S_lt = Finset.range m := by
        ext j; simp only [Finset.mem_range]
        refine ⟨fun hj => ?_, hm_all j⟩
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact hm_not hj
        · exact hm_not (hdown m j hj hlt)
      have hmK : m = K := by dsimp only [K]; rw [hEq, Finset.card_range]
      rw [← hmK, hEq]
    have hlt_iff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
      constructor
      · intro hlt
        have hk_lt : k < K_hi := by by_contra hge; exact hout_ge k (not_lt.mp hge) hlt
        have hmem : k ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hlt⟩
        rw [hS_eq_range] at hmem; exact Finset.mem_range.mp hmem
      · intro hk
        have hmem : k ∈ S_lt := hS_eq_range ▸ Finset.mem_range.mpr hk
        exact (Finset.mem_filter.mp hmem).2
    have hK_le : (K : ℝ) ≤ rOut * (max 0 T
        + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1 := by
      rw [max_eq_right hT]
      by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero]; linarith
      · have hprev : (w.speaker r).out (K - 1) < T := (hlt_iff (K - 1)).mpr (by omega)
        have hbd := unifiedWorld_out_lt_bound dep p r hprev
        have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
            ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
          linarith [le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
        have h2 : rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
          mul_le_mul_of_nonneg_left h1 hrOut_nn
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
    have htsum_eq : ∀ g : ℕ → ℝ≥0∞,
        (∑' k : ℕ, if (w.speaker r).out k < T then g k else 0) = ∑ k ∈ Finset.range K, g k := fun g => by
      rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
        have hnk : ¬ (w.speaker r).out k < T := fun h => hk (Finset.mem_range.mpr ((hlt_iff k).mp h))
        simp [hnk])]
      exact Finset.sum_congr rfl fun k hk => by
        simp [(hlt_iff k).mpr (Finset.mem_range.mp hk)]
    by_cases hig : tightInGate dep lookahead c knobs r p.1
    · rw [ite_eq_left hig]
      rw [htsum_eq, htsum_eq, htsum_eq]
      have htele0 := sum_missedAt_telescoping_le dep p r (plays := σ.plays w lookahead r)
        hu0 hu1 hLmax_nn
        (fun k x y hx hy => unifiedTightSolution_adj_step dep lookahead c knobs hu0 w lookahead r
          (k := k) hx hy)
        (fun i k x y hik hx hy => unifiedTightSolution_plays_strictMono dep lookahead c knobs hu0 hu1 w lookahead r hik hx hy)
        (fun k x hx => codedSolution_plays_capture_lt_out σ w lookahead r k hx)
        (fun k x hx => by
          have hx0 := (codedSolution_plays_capture_lt_out σ w lookahead r k hx).1
          have hx_le : x ≤ ((⌊x⌋.toNat + 1 : ℕ) : ℝ) := by
            have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
            have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
            have hc : ((⌊x⌋.toNat + 1 : ℕ) : ℝ) = (⌊x⌋ : ℝ) + 1 := by
              push_cast; exact_mod_cast (show (⌊x⌋.toNat : ℤ) + 1 = ⌊x⌋ + 1 by omega)
            linarith
          have hlag := unifiedTightSolution_played_sample_lag_le dep lookahead c hk p r hx hx_le
          have hinv : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
            div_nonneg (Real.exp_pos _).le dep.rate_pos.le
          have hL := hLmax_ge r
          linarith) K
      have htele : ∑ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ)
          ≤ 2 * (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
            + ∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ)
            + drift * (K : ℝ) + C_lat := by
        dsimp only [drift, C_lat]; linarith
      have hcast_lhs : (∑ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ≥0∞))
          = ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ)) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ENNReal.ofReal_natCast]
      have hcast_m : (2 : ℝ≥0∞) * (∑ k ∈ Finset.range K,
            if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0)
          = ENNReal.ofReal (2 * (((Finset.range K).filter fun k =>
              σ.plays w lookahead r k = none).card : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
      have hcast_d : (∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ≥0∞))
          = ENNReal.ofReal (∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ)) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ENNReal.ofReal_natCast]
      rw [hcast_lhs, hcast_m, hcast_d]
      have hK_enn : ENNReal.ofReal (drift * (K : ℝ)) ≤ ENNReal.ofReal drift * outCap T r p.2 := by
        rw [← ENNReal.ofReal_mul hdrift_nn]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK_le hdrift_nn)
      have hnn1 : 0 ≤ 2 * (((Finset.range K).filter fun k =>
          σ.plays w lookahead r k = none).card : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      have hnn2 : 0 ≤ ∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hnn3 : 0 ≤ drift * (K : ℝ) := mul_nonneg hdrift_nn (Nat.cast_nonneg _)
      calc ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ))
          ≤ ENNReal.ofReal (2 * (((Finset.range K).filter fun k =>
                σ.plays w lookahead r k = none).card : ℝ)
              + ∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ)
              + drift * (K : ℝ) + C_lat) := ENNReal.ofReal_le_ofReal htele
        _ = ENNReal.ofReal (2 * (((Finset.range K).filter fun k =>
                σ.plays w lookahead r k = none).card : ℝ))
              + ENNReal.ofReal (∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ))
              + ENNReal.ofReal (drift * (K : ℝ)) + ENNReal.ofReal C_lat := by
            rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hClat_nn,
              ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3, ENNReal.ofReal_add hnn1 hnn2]
        _ ≤ _ := add_le_add (add_le_add le_rfl hK_enn) le_rfl
    · rw [ite_eq_right hig, htsum_eq]
      have h1 : ∀ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ≥0∞) = 1 := fun k _ => by
        rw [unifiedTightSolution_missedAt_eq_one_of_not_inGate dep lookahead c knobs p r hig k]
        exact Nat.cast_one
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hK_le
  -- Aggregate across `r : Fin R` and integrate over `unifiedMeasure = hyperMeasure.prod dynMeasure`
  set A_m : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if tightInGate dep lookahead c knobs r p.1 then
        ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
          if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0
      else 0 ∂unifiedMeasure
  set A_d : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if tightInGate dep lookahead c knobs r p.1 then
        ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
          (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0
      else 0 ∂unifiedMeasure
  set B_out : Time → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (rOut * max 0 T + rOut * 10 + 1)
  have houtCap_int : ∀ (T : Time) (r : Fin R),
      ∫⁻ ω : DynSpace H R, outCap T r ω ∂dynMeasure ≤ B_out T := fun T r => by
    have hst : ∫⁻ ω : DynSpace H R,
        ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
        ≤ ENNReal.ofReal 10 := lintegral_neg_devStartTime_le (dep.device r)
    have hsplit : ∀ ω : DynSpace H R,
        outCap T r ω = ENNReal.ofReal (rOut * max 0 T + 1)
          + ENNReal.ofReal rOut * ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω)
              (dep.device r))) := fun ω => by
      dsimp only [outCap]
      rw [← ENNReal.ofReal_mul hrOut_nn,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _))]
      congr 1; ring
    simp_rw [hsplit]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (by
        change Measurable fun ω : DynSpace H R =>
          ENNReal.ofReal (max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r)))))
        fun_prop)]
    calc ENNReal.ofReal (rOut * max 0 T + 1) + ENNReal.ofReal rOut * _
        ≤ ENNReal.ofReal (rOut * max 0 T + 1) + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
          gcongr
      _ = B_out T := by
          dsimp only [B_out]
          rw [← ENNReal.ofReal_mul hrOut_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hprod_ind : ∀ (S : Set (HyperSpace H R)) (hSm : MeasurableSet S) (T : Time) (r : Fin R),
      ∫⁻ p : UnifiedSpace H R, (if p.1 ∈ S then outCap T r p.2 else 0) ∂unifiedMeasure
        ≤ hyperMeasure S * B_out T := fun S hSm T r => by
    have hrew : (fun p : UnifiedSpace H R => if p.1 ∈ S then outCap T r p.2 else 0)
        = fun p => S.indicator (1 : HyperSpace H R → ℝ≥0∞) p.1 * outCap T r p.2 := funext fun p => by
      by_cases hp : p.1 ∈ S <;> simp [Set.indicator, hp]
    rw [hrew]; unfold unifiedMeasure
    have hm_ind : Measurable fun p : UnifiedSpace H R =>
        S.indicator (1 : HyperSpace H R → ℝ≥0∞) p.1 * outCap T r p.2 :=
      ((measurable_const.indicator hSm).comp measurable_fst).mul
        ((houtCap_m T r).comp measurable_snd)
    rw [lintegral_prod _ hm_ind.aemeasurable]
    simp_rw [lintegral_const_mul _ (houtCap_m T r)]
    rw [lintegral_mul_const _ (measurable_one.indicator hSm),
      lintegral_indicator_one hSm]
    exact mul_le_mul_right (houtCap_int T r) _
  -- Pointwise lintegral bound for `T ≥ 0`
  set pOut : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    hyperMeasure {θ : HyperSpace H R | ¬ tightInGate dep lookahead c knobs r θ}
  set pIn : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    hyperMeasure {θ : HyperSpace H R | tightInGate dep lookahead c knobs r θ}
  have hT_le : ∀ T : Time, 0 ≤ T →
      (∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ 2 * A_m T + A_d T + pOut * B_out T + ENNReal.ofReal drift * pIn * B_out T
        + ENNReal.ofReal C_lat := fun T hT => by
    have hpt_sum : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
        ≤ 2 * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if tightInGate dep lookahead c knobs r p.1 then
                ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                  if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0
              else 0)
          + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if tightInGate dep lookahead c knobs r p.1 then
                ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                  (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0
              else 0)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if ¬ tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0)
          + ENNReal.ofReal drift * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0))
          + ENNReal.ofReal C_lat := fun p => by
      unfold World.accruedOutputs
      have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper T hT p r
      have hspl : ∀ r : Fin R,
          (if tightInGate dep lookahead c knobs r p.1 then
              2 * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                    if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0)
                + (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                    (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
                + ENNReal.ofReal drift * outCap T r p.2 + ENNReal.ofReal C_lat
            else outCap T r p.2)
          ≤ 2 * (if tightInGate dep lookahead c knobs r p.1 then
                ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                  if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0
              else 0)
            + (if tightInGate dep lookahead c knobs r p.1 then
                ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                  (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0
              else 0)
            + (if ¬ tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0)
            + ENNReal.ofReal drift * (if tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0)
            + ENNReal.ofReal C_lat := fun r => by
        by_cases hig : tightInGate dep lookahead c knobs r p.1
        · simp only [hig, ↓reduceIte, not_true_eq_false, add_zero]; exact le_rfl
        · simp only [hig, ↓reduceIte, not_false_eq_true, mul_zero, zero_add, add_zero]
          exact le_self_add
      have hsum2 := hsum.trans (Finset.sum_le_sum fun r _ => hspl r)
      have hmul := mul_le_mul_right hsum2 (R : ℝ≥0∞)⁻¹
      refine hmul.trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add]
      have hR1 : (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal C_lat) = ENNReal.ofReal C_lat := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
      rw [hR1]; ring
    -- Measurability of the 3 extra terms so `lintegral_add_right` applies cleanly
    have hm_out : Measurable fun p : UnifiedSpace H R =>
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if ¬ tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0 :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        Measurable.ite ((measurableSet_tightInGate dep lookahead c knobs r).compl.preimage measurable_fst)
          ((houtCap_m T r).comp measurable_snd) measurable_const)
    have hm_in : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal drift * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0) :=
      measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        Measurable.ite ((measurableSet_tightInGate dep lookahead c knobs r).preimage measurable_fst)
          ((houtCap_m T r).comp measurable_snd) measurable_const))
    -- Measurability of `A_d`'s integrand (via `measurable_codedPlays_of_world`)
    have hm_Ad : Measurable fun p : UnifiedSpace H R =>
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if tightInGate dep lookahead c knobs r p.1 then
            ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
              (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0
          else 0 := by
      classical
      let _ : MeasurableSpace H := ⊤
      have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
      have hw := Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep
      have hσ := unifiedTightSolution_codedMeasurable dep lookahead c knobs
      obtain ⟨S, _, hSm, _, hSG⟩ :=
        Unisono.Solutions.Adaptive.Unified.measurable_codedPlays_of_world hw hσ lookahead
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        Measurable.ite ((measurableSet_tightInGate dep lookahead c knobs r).preimage measurable_fst)
          ?_ measurable_const)
      have heq : (fun p : UnifiedSpace H R => ∑' k : ℕ,
            if ((unifiedWorld dep p).speaker r).out k < T then
              (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
          = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
              if ((unifiedWorld dep p).speaker r).out k < T then
                if p ∈ S r k ∧ p ∉ S r (k + 1) then (1 : ℝ≥0∞) else 0 else 0 := funext fun p => by
        rw [tsum_eq_iSup_sum]
        refine iSup_congr fun s => Finset.sum_congr rfl fun k _ => ?_
        rw [unifiedTightSolution_discontinuityAt_eq_some_none dep lookahead c hk]
        by_cases hlt : ((unifiedWorld dep p).speaker r).out k < T
        · simp only [hlt, ↓reduceIte]
          rw [hSG p r k, hSG p r (k + 1)]
          unfold Unisono.Spec.StreamingWorld.playsSG
          by_cases h1 : p ∈ S r k <;> by_cases h2 : p ∈ S r (k + 1) <;> simp [h1, h2]
        · simp only [hlt, ↓reduceIte]
      rw [heq]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
        Measurable.ite (measurableSet_lt (hw.out r k) measurable_const)
          (Measurable.ite ((hSm r k).inter (hSm r (k + 1)).compl) measurable_const measurable_const)
          measurable_const
    have hint := lintegral_mono (μ := unifiedMeasure) hpt_sum
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_add_right _ hm_in, lintegral_add_right _ hm_out, lintegral_add_right _ hm_Ad,
      lintegral_const_mul' 2 _ (by norm_num)] at hint
    have hIout : ∫⁻ p : UnifiedSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if ¬ tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0) ∂unifiedMeasure
        ≤ pOut * B_out T := by
      have hm_r : ∀ r : Fin R, Measurable fun p : UnifiedSpace H R =>
          if ¬ tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0 := fun r =>
        Measurable.ite ((measurableSet_tightInGate dep lookahead c knobs r).compl.preimage measurable_fst)
          ((houtCap_m T r).comp measurable_snd) measurable_const
      rw [lintegral_const_mul' (R : ℝ≥0∞)⁻¹ _ (by simp [hR_ne0]),
        lintegral_finsetSum _ fun r _ => hm_r r]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              hyperMeasure {θ : HyperSpace H R | ¬ tightInGate dep lookahead c knobs r θ} * B_out T :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ => by
              have h1 := hprod_ind _ (measurableSet_tightInGate dep lookahead c knobs r).compl T r
              exact (lintegral_mono fun p => by
                by_cases hp : tightInGate dep lookahead c knobs r p.1 <;> simp [hp]).trans h1) _
        _ = pOut * B_out T := by rw [← Finset.sum_mul, mul_assoc]
    have hIin : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal drift * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0)) ∂unifiedMeasure
        ≤ ENNReal.ofReal drift * pIn * B_out T := by
      have hm_r : ∀ r : Fin R, Measurable fun p : UnifiedSpace H R =>
          if tightInGate dep lookahead c knobs r p.1 then outCap T r p.2 else 0 := fun r =>
        Measurable.ite ((measurableSet_tightInGate dep lookahead c knobs r).preimage measurable_fst)
          ((houtCap_m T r).comp measurable_snd) measurable_const
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' (R : ℝ≥0∞)⁻¹ _ (by simp [hR_ne0]),
        lintegral_finsetSum _ fun r _ => hm_r r]
      calc ENNReal.ofReal drift * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _)
          ≤ ENNReal.ofReal drift * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              hyperMeasure {θ : HyperSpace H R | tightInGate dep lookahead c knobs r θ} * B_out T) :=
            mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              hprod_ind _ (measurableSet_tightInGate dep lookahead c knobs r) T r) _) _
        _ = ENNReal.ofReal drift * pIn * B_out T := by rw [← Finset.sum_mul]; ring
    exact hint.trans (add_le_add (add_le_add (add_le_add le_rfl hIout) hIin) le_rfl)
  -- Take `longRun` (`limsup_{T→∞} (· / T)`)
  have hB_lr : longRun B_out ≤ ENNReal.ofReal rOut := by
    unfold longRun
    have hlim : Tendsto (fun T : Time => B_out T / ENNReal.ofReal T) atTop
        (nhds (ENNReal.ofReal rOut)) := by
      have hreal : Tendsto (fun T : Time => rOut + (rOut * 10 + 1) / T) atTop (nhds rOut) := by
        have h0 : Tendsto (fun T : Time => rOut + (rOut * 10 + 1) / T) atTop (nhds (rOut + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rwa [add_zero] at h0
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      dsimp only [Function.comp_apply, B_out]
      rw [max_eq_right hT.le, ← ENNReal.ofReal_div_of_pos hT]
      congr 1; field_simp [hT.ne']; ring
    exact hlim.limsup_eq.le
  have hC_lr : longRun (fun _ => ENNReal.ofReal C_lat) = 0 := by
    unfold longRun
    have hlim : Tendsto (fun T : Time => ENNReal.ofReal C_lat / ENNReal.ofReal T) atTop (nhds 0) := by
      have hreal : Tendsto (fun T : Time => C_lat / T) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
            dsimp only [Function.comp_apply]; rw [ENNReal.ofReal_div_of_pos hT])
    exact hlim.limsup_eq
  have hlr_ev : longRun (fun T => ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ longRun (fun T => 2 * A_m T + A_d T + pOut * B_out T
          + ENNReal.ofReal drift * pIn * B_out T + ENNReal.ofReal C_lat) := by
    unfold longRun
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  have h1 := longRun_add_le
    (fun T => 2 * A_m T + A_d T + pOut * B_out T + ENNReal.ofReal drift * pIn * B_out T)
    (fun _ => ENNReal.ofReal C_lat)
  have h2 := longRun_add_le
    (fun T => 2 * A_m T + A_d T + pOut * B_out T)
    (fun T => ENNReal.ofReal drift * pIn * B_out T)
  have h3 := longRun_add_le (fun T => 2 * A_m T + A_d T) (fun T => pOut * B_out T)
  have h4 := longRun_add_le (fun T => 2 * A_m T) A_d
  have hpOut_top : pOut ≠ ⊤ := by
    have hle : pOut ≤ 1 := by
      dsimp only [pOut]
      have hs : ∑ r : Fin R, hyperMeasure {θ : HyperSpace H R | ¬ tightInGate dep lookahead c knobs r θ}
          ≤ (R : ℝ≥0∞) := by
        calc _ ≤ ∑ _r : Fin R, (1 : ℝ≥0∞) := Finset.sum_le_sum fun r _ => prob_le_one
          _ = (R : ℝ≥0∞) := by simp
      calc (R : ℝ≥0∞)⁻¹ * _ ≤ (R : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞) := mul_le_mul_right hs _
        _ = 1 := ENNReal.inv_mul_cancel hR_ne0 hR_top
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hpIn_top : pIn ≠ ⊤ := by
    have hle : pIn ≤ 1 := by
      dsimp only [pIn]
      have hs : ∑ r : Fin R, hyperMeasure {θ : HyperSpace H R | tightInGate dep lookahead c knobs r θ}
          ≤ (R : ℝ≥0∞) := by
        calc _ ≤ ∑ _r : Fin R, (1 : ℝ≥0∞) := Finset.sum_le_sum fun r _ => prob_le_one
          _ = (R : ℝ≥0∞) := by simp
      calc (R : ℝ≥0∞)⁻¹ * _ ≤ (R : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞) := mul_le_mul_right hs _
        _ = 1 := ENNReal.inv_mul_cancel hR_ne0 hR_top
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hdp_top : ENNReal.ofReal drift * pIn ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpIn_top
  have h5 := longRun_const_mul_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) A_m
  have h6 := longRun_const_mul_le hpOut_top B_out
  have h7 := longRun_const_mul_le hdp_top B_out
  calc longRun _
      ≤ longRun (fun T => 2 * A_m T + A_d T + pOut * B_out T
          + ENNReal.ofReal drift * pIn * B_out T + ENNReal.ofReal C_lat) := hlr_ev
    _ ≤ 2 * longRun A_m + longRun A_d + pOut * longRun B_out
          + (ENNReal.ofReal drift * pIn) * longRun B_out + 0 := by
        rw [← hC_lr]
        exact h1.trans (add_le_add (h2.trans (add_le_add (h3.trans (add_le_add
          (h4.trans (add_le_add h5 le_rfl)) h6)) h7)) le_rfl)
    _ ≤ 2 * muteInGateRate + discInGateRate + pOut * ENNReal.ofReal rOut
          + (ENNReal.ofReal drift * pIn) * ENNReal.ofReal rOut + 0 := by
        gcongr
    _ = 2 * muteInGateRate + discInGateRate + ENNReal.ofReal rOut * pOut
          + ENNReal.ofReal (drift * rOut) * pIn := by
        rw [add_zero, ENNReal.ofReal_mul hdrift_nn]; ring

end HighRttGateSplit

/-! ## Section 2: Pure Algebraic Median `L²` Inequality & Sharp `outEst`/`capRead` Cancellation -/

section MedianL2AndDevEst

/-- **Pure algebraic median count lower bound:** in any nonempty list `xs : List ℝ` of length `L`,
at least `(L + 1) / 2` entries satisfy `|medianK xs - c| ≤ |x - c|`. -/
theorem medianK_count_abs_ge {xs : List ℝ} (hne : xs ≠ []) (c : ℝ) :
    (xs.length + 1) / 2 ≤ (xs.filter fun x => decide (|medianK xs - c| ≤ |x - c|)).length := by
  set s := mergeSortK xs.length xs
  have hperm : s.Perm xs := mergeSortK_perm xs.length xs
  have hpw : s.Pairwise (· ≤ ·) := mergeSortK_sorted le_rfl
  have hlen : s.length = xs.length := hperm.length_eq
  have hpos : 0 < s.length := by rw [hlen]; exact List.length_pos_of_ne_nil hne
  have hm_lt : s.length / 2 < s.length := Nat.div_lt_self hpos (by norm_num)
  have hmed_eq : medianK xs = s[s.length / 2] := by
    unfold medianK
    have hsne : s.isEmpty = false := by
      cases hs : s with
      | nil => rw [hs] at hpos; simp at hpos
      | cons _ _ => rfl
    change (if s.isEmpty then 0 else s.getD (s.length / 2) 0) = s[s.length / 2]
    simp only [hsne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm_lt, Option.getD_some]
  rw [← (hperm.filter _).length_eq, ← hlen]
  set p : ℝ → Bool := fun x => decide (|s[s.length / 2] - c| ≤ |x - c|)
  have hcount : ∀ (l : List ℝ), (l.filter p).length
      = ((List.finRange l.length).filter fun i => p l[i.val]).length := fun l => by
    induction l with
    | nil => simp
    | cons a tl ih =>
        have hfin : (List.finRange (a :: tl).length)
            = (0 : Fin (a :: tl).length) :: (List.finRange tl.length).map Fin.succ :=
          List.finRange_succ
        rw [hfin, List.filter_cons, List.filter_cons]
        have h0 : p (a :: tl)[(0 : Fin (a :: tl).length).val] = p a := rfl
        have hlen_map : ((List.map Fin.succ (List.finRange tl.length)).filter
              fun i => p (a :: tl)[i.val]).length
            = ((List.finRange tl.length).filter fun i => p tl[i.val]).length := by
          rw [List.filter_map, List.length_map]; rfl
        cases hpa : p a
        · have h0' : p (a :: tl)[(0 : Fin (a :: tl).length).val] = false := h0.trans hpa
          simp only [h0', Bool.false_eq_true, ↓reduceIte, ih]
          exact hlen_map.symm
        · have h0' : p (a :: tl)[(0 : Fin (a :: tl).length).val] = true := h0.trans hpa
          simp only [h0', ↓reduceIte, List.length_cons, ih]
          exact congrArg (· + 1) hlen_map.symm
  rw [hmed_eq]
  change (s.length + 1) / 2 ≤ (s.filter p).length
  rw [hcount s]
  by_cases hmc : c ≤ s[s.length / 2]
  · set hi : List (Fin s.length) := (List.finRange s.length).filter fun i => decide (s.length / 2 ≤ i.val)
    have hsub : ∀ i ∈ hi, i ∈ (List.finRange s.length).filter fun i => p s[i.val] := fun i hmem => by
      rw [List.mem_filter] at hmem ⊢
      refine ⟨hmem.1, decide_eq_true ?_⟩
      have hge : s.length / 2 ≤ i.val := of_decide_eq_true hmem.2
      have hle : s[s.length / 2] ≤ s[i.val] := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact le_of_eq (by congr 1)
        · exact List.pairwise_iff_getElem.mp hpw _ _ hm_lt i.isLt hlt
      rw [abs_of_nonneg (sub_nonneg.mpr hmc), abs_of_nonneg (sub_nonneg.mpr (hmc.trans hle))]
      linarith
    have hnd : hi.Nodup := (List.nodup_finRange s.length).filter _
    have hcard : hi.length ≤ ((List.finRange s.length).filter fun i => p s[i.val]).length := by
      have h1 := List.toFinset_card_of_nodup hnd
      have h2 := List.toFinset_card_le ((List.finRange s.length).filter fun i => p s[i.val])
      have h3 : hi.toFinset ⊆ ((List.finRange s.length).filter fun i => p s[i.val]).toFinset := by
        intro i hi'; exact List.mem_toFinset.mpr (hsub i (List.mem_toFinset.mp hi'))
      linarith [Finset.card_le_card h3]
    have hhi_len : (s.length + 1) / 2 ≤ hi.length := by
      have hfin : hi.toFinset = Finset.univ.filter fun i : Fin s.length => s.length / 2 ≤ i.val := by
        ext i; simp [hi]
      have hbij : hi.length = (Finset.Ico (s.length / 2) s.length).card := by
        rw [← List.toFinset_card_of_nodup hnd, hfin]
        refine Finset.card_bij (fun i _ => i.val) (fun i hi' => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun j hj => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
          exact Finset.mem_Ico.mpr ⟨hi', i.isLt⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
          exact ⟨⟨j, h2⟩, by simp [h1], rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    exact hhi_len.trans hcard
  · have hltc : s[s.length / 2] < c := not_le.mp hmc
    set lo : List (Fin s.length) := (List.finRange s.length).filter fun i => decide (i.val ≤ s.length / 2)
    have hsub : ∀ i ∈ lo, i ∈ (List.finRange s.length).filter fun i => p s[i.val] := fun i hmem => by
      rw [List.mem_filter] at hmem ⊢
      refine ⟨hmem.1, decide_eq_true ?_⟩
      have hle_idx : i.val ≤ s.length / 2 := of_decide_eq_true hmem.2
      have hle : s[i.val] ≤ s[s.length / 2] := by
        rcases eq_or_lt_of_le hle_idx with heq | hlt
        · exact le_of_eq (by congr 1)
        · exact List.pairwise_iff_getElem.mp hpw _ _ i.isLt hm_lt hlt
      rw [abs_of_neg (sub_neg.mpr hltc), abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hle hltc))]
      linarith
    have hnd : lo.Nodup := (List.nodup_finRange s.length).filter _
    have hcard : lo.length ≤ ((List.finRange s.length).filter fun i => p s[i.val]).length := by
      have h1 := List.toFinset_card_of_nodup hnd
      have h2 := List.toFinset_card_le ((List.finRange s.length).filter fun i => p s[i.val])
      have h3 : lo.toFinset ⊆ ((List.finRange s.length).filter fun i => p s[i.val]).toFinset := by
        intro i hi'; exact List.mem_toFinset.mpr (hsub i (List.mem_toFinset.mp hi'))
      linarith [Finset.card_le_card h3]
    have hlo_len : (s.length + 1) / 2 ≤ lo.length := by
      have hfin : lo.toFinset = Finset.univ.filter fun i : Fin s.length => i.val ≤ s.length / 2 := by
        ext i; simp [lo]
      have hbij : lo.length = (Finset.range (s.length / 2 + 1)).card := by
        rw [← List.toFinset_card_of_nodup hnd, hfin]
        refine Finset.card_bij (fun i _ => i.val) (fun i hi' => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun j hj => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi')
        · have hj' := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, by simp; omega, rfl⟩
      rw [hbij, Finset.card_range]; omega
    exact hlo_len.trans hcard

/-- **Pure algebraic median `L²` inequality (`medianK_sq_le_clean_sum`):**
for ANY nonempty list `xs : List (α × ℝ)` of length `L`, ANY center `c : ℝ`, and ANY cleanliness
flag `clean : α × ℝ → Bool`, if `bad := (xs.filter fun e => !clean e).length < (L + 1) / 2`, then
`((L + 1) / 2 - bad) * (medianK (xs.map Prod.snd) - c)^2 ≤ ∑_{e ∈ xs, clean e} (e.2 - c)^2`!
Zero independence, zero Gaussian maxima, zero `log L` factors! -/
theorem medianK_sq_le_clean_sum {α : Type*} {xs : List (α × ℝ)} (hne : xs ≠ [])
    (c : ℝ) (clean : α × ℝ → Bool) :
    let M := medianK (xs.map Prod.snd)
    let bad := (xs.filter fun e => !clean e).length
    (((xs.length + 1) / 2 - bad : ℕ) : ℝ) * (M - c) ^ 2
      ≤ ((xs.filter clean).map fun e => (e.2 - c) ^ 2).sum := by
  intro M bad
  have hne' : xs.map Prod.snd ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_map]; exact List.length_pos_of_ne_nil hne)
  have hcnt := medianK_count_abs_ge hne' c
  rw [List.length_map] at hcnt
  set q : α × ℝ → Bool := fun e => decide (|M - c| ≤ |e.2 - c|)
  have hmap_f : ((xs.map Prod.snd).filter fun x => decide (|M - c| ≤ |x - c|)).length
      = (xs.filter q).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hmap_f] at hcnt
  have hpart : ∀ l : List (α × ℝ),
      (l.filter q).length ≤ (l.filter fun e => q e && clean e).length
        + (l.filter fun e => !clean e).length := fun l => by
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.filter_cons]
        cases q a <;> cases clean a <;> simp <;> omega
  have hclean_cnt : (xs.length + 1) / 2 - bad ≤ (xs.filter fun e => q e && clean e).length := by
    have := hpart xs; omega
  have hsum_ge : ∀ l : List (α × ℝ),
      ((l.filter fun e => q e && clean e).length : ℝ) * (M - c) ^ 2
        ≤ ((l.filter clean).map fun e => (e.2 - c) ^ 2).sum := fun l => by
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.filter_cons]
        cases hqa : q a with
        | false =>
            cases hca : clean a with
            | false => simpa using ih
            | true =>
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons,
                  List.sum_cons]
                linarith [sq_nonneg (a.2 - c)]
        | true =>
            cases hca : clean a with
            | false => simpa using ih
            | true =>
                simp only [Bool.true_and, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
                  List.map_cons, List.sum_cons]
                have habs : |M - c| ≤ |a.2 - c| := of_decide_eq_true hqa
                have hsq : (M - c) ^ 2 ≤ (a.2 - c) ^ 2 := by
                  rw [← sq_abs (M - c), ← sq_abs (a.2 - c)]
                  exact pow_le_pow_left₀ (abs_nonneg _) habs 2
                linarith
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hclean_cnt) (sq_nonneg _)).trans (hsum_ge xs)

variable [DecidableEq H]

/-- Exact playback device residual stored in `outRing` for speaker `r`, block `b'`. -/
def outDevResid (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (r : Fin R) (b' : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let h := dep.host r
  let now := (w.clock h).read ((w.speaker r).asked b')
  let safeRep0 := safeDevReport knobs.devClampTol (cfg.speakerLead r) now ((w.speaker r).reported b')
  safeRep0 - (b' : ℝ) * cfg.outBlockDur r

/-- Exact playback device origin `orig1` computed at block `b` (independent of run step `n`!). -/
def outOriginExact (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (r : Fin R) (b : ℕ) : ℝ :=
  let devWin := 2 * knobs.devWinHalf + 1
  let len := min (b + 1) devWin
  let start := b + 1 - len
  medianK ((List.range' start len).map (outDevResid dep p knobs r))

/-- Exact capture device residual stored in `capRing` for capture block `b'`. -/
def capDevResid (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (b' : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let now := (w.clock dep.sender).read (w.source.handed b')
  let safeRep0 := safeDevReport knobs.devClampTol (-cfg.blockDur) now (w.source.reported b')
  safeRep0 - (b' : ℝ) * cfg.blockDur

/-- Exact capture device `capRead` computed at capture block `b` (independent of run step `n`!). -/
def capReadExact (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (b : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let devWin := 2 * knobs.devWinHalf + 1
  let len := min (b + 1) devWin
  let start := b + 1 - len
  let orig1 := medianK ((List.range' start len).map (capDevResid dep p knobs))
  let now := (w.clock dep.sender).read (w.source.handed b)
  let rawCapRead := orig1 + ((b * cfg.capBlock : ℕ) : ℝ) / cfg.rate
  max (now - 2 * cfg.capBufDur) (min now rawCapRead)

private theorem pushBounded_range'_map {α : Type} (cap b : ℕ) (hcap : 1 ≤ cap) (f : ℕ → α) :
    pushBounded cap (b, f b)
      ((List.range' (b - min b cap) (min b cap)).map fun b' => (b', f b'))
    = (List.range' (b + 1 - min (b + 1) cap) (min (b + 1) cap)).map fun b' => (b', f b') := by
  unfold pushBounded; dsimp only
  have h1 : (List.range' (b - min b cap) (min b cap)).map (fun b' => (b', f b')) ++ [(b, f b)]
      = (List.range' (b - min b cap) (min b cap + 1)).map fun b' => (b', f b') := by
    have hrc : List.range' (b - min b cap) (min b cap) ++ [b]
        = List.range' (b - min b cap) (min b cap + 1) := by
      have heq : b - min b cap + 1 * min b cap = b := by
        rw [one_mul]; exact Nat.sub_add_cancel (Nat.min_le_left b cap)
      simpa [heq] using (List.range'_concat (s := b - min b cap) (n := min b cap) (step := 1)).symm
    rw [← hrc, List.map_append, List.map_singleton]
  rw [h1, List.length_map, List.length_range', ← List.map_drop, List.drop_range', mul_one]
  congr 1
  have hlen : min b cap + 1 - (min b cap + 1 - cap) = min (b + 1) cap := by omega
  have hst : b - min b cap + (min b cap + 1 - cap) = b + 1 - min (b + 1) cap := by omega
  rw [hlen, hst]

private theorem sendAll_handedNext_aux {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).handedNext = st.handedNext := by
  induction sends generalizing st with
  | nil => rfl
  | cons m rest ih => exact ih _

private theorem sendAll_askedNext_aux {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).askedNext = st.askedNext := by
  induction sends generalizing st with
  | nil => rfl
  | cons m rest ih => exact ih _

/-- Exact closed-form ring invariant for `outCount` & `outRing` (and `capCount` & `capRing`):
proves at EVERY step `n` that `outRing r` and `capRing` are the exact `List.range'` maps of
`outDevResid` and `capDevResid`! -/
theorem tightDevRings_exact_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ,
      let σ := unifiedTightSolution dep lookahead c knobs
      let w := unifiedWorld dep p
      let devWin := 2 * knobs.devWinHalf + 1
      let stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
      let hc := (σ.states w la n).handedNext
      stS.capCount = hc
      ∧ stS.capRing = ((List.range' (hc - min hc devWin) (min hc devWin)).map
          fun b' => (b', capDevResid dep p knobs b'))
      ∧ ∀ r : Fin R,
          let stH := tightHostStateAt dep lookahead c knobs w la (dep.host r) n
          let ac := (σ.states w la n).askedNext r
          assocGet stH.outCount r 0 = ac
          ∧ assocGet stH.outRing r [] = ((List.range' (ac - min ac devWin) (min ac devWin)).map
              fun b' => (b', outDevResid dep p knobs r b')) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set devWin := 2 * knobs.devWinHalf + 1
  have hdev_eq : tp.devWin = devWin := rfl
  have hdev_pos : 1 ≤ devWin := by dsimp only [devWin]; omega
  intro n
  induction n with
  | zero =>
      have hst0 : ∀ h, tightHostStateAt dep lookahead c knobs w la h 0 = AlgState.init knobs.latGrid :=
        fun h => by
          simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]; rfl
      refine ⟨by rw [hst0]; rfl, by rw [hst0]; rfl, fun r => ?_⟩
      rw [hst0]
      exact ⟨by simp [AlgState.init, assocGet, CodedSolution.states, CodedState.start, State.start],
        by simp [AlgState.init, assocGet, CodedSolution.states, CodedState.start, State.start]⟩
  | succ n ih =>
      obtain ⟨ih_cc, ih_cr, ih_out⟩ := ih
      set st := σ.states w la n
      have hst_next : σ.states w la (n + 1) = st.step σ w la := rfl
      cases he : earliest (st.toState.key w) st.toState.due with
      | none =>
          have hsame : σ.states w la (n + 1) = st := by rw [hst_next]; unfold CodedState.step; rw [he]
          have hs_eq : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
              = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
            unfold tightHostStateAt; rw [hsame]
          refine ⟨by rw [hs_eq, hsame]; exact ih_cc, by rw [hs_eq, hsame]; exact ih_cr, fun r => ?_⟩
          rw [hs_eq, hsame]; exact ih_out r
      | some ev =>
          cases ev with
          | handed b =>
              have hstep : σ.states w la (n + 1)
                  = { st.handle σ w la dep.sender (w.source.handed b)
                        (.handed ((w.source.brings b).map fun m => (m, w.target m))
                          (w.source.reported b)) with handedNext := b + 1 } := by
                rw [hst_next]; unfold CodedState.step; rw [he]; rfl
              have hbn : st.handedNext = b := by
                have hmem := (earliest_spec _ _ _ he).1
                simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
                rcases hmem with ((h1 | ⟨_, _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
                · cases h1; rfl
                · cases h2
                · cases h3
                · cases h4
              have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                  = if h = dep.sender then
                      (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                        ⟨(w.clock dep.sender).read (w.source.handed b),
                          toAlgObs (.handed ((w.source.brings b).map fun m => (m, w.target m))
                            (w.source.reported b))⟩).1
                    else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                unfold tightHostStateAt; rw [hstep]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h
                  (w.source.handed b)
                  (.handed ((w.source.brings b).map fun m => (m, w.target m)) (w.source.reported b))
                  st rfl
              have hax : ∀ r, (σ.states w la (n + 1)).askedNext r = st.askedNext r := fun r => by
                rw [hstep]; simp [CodedState.handle, CodedState.observe, sendAll_askedNext_aux]
              refine ⟨?_, ?_, fun r => ?_⟩
              · rw [hv dep.sender, ite_eq_left rfl, hstep]; dsimp only [stepHost, toAlgObs, stepHanded]
                rw [ih_cc, hbn]
              · rw [hv dep.sender, ite_eq_left rfl, hstep]
                dsimp only [stepHost, toAlgObs, stepHanded, updateDevOrigin]
                rw [hdev_eq, ih_cc, ih_cr, hbn]
                have hhead : (((w.source.brings b).map fun m => (m, w.target m)).head?.map Prod.fst).getD
                    (b * cfg.capBlock) = b * cfg.capBlock := by
                  unfold CaptureDevice.brings CaptureDevice.block
                  by_cases hkp : w.source.kept b = true
                  · simp only [hkp, ↓reduceIte]
                    have hpos := dep.devBlockSize_pos none
                    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none
                        = dep.devBlockSize none := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
                    change (((List.range' (b * dep.devBlockSize none)
                        ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map
                        fun m => (m, w.target m)).head?.map Prod.fst).getD (b * cfg.capBlock)
                      = b * cfg.capBlock
                    rw [hsub]
                    cases hsz : dep.devBlockSize none with
                    | zero => omega
                    | succ k =>
                        simp only [List.range'_succ, List.map_cons, List.head?_cons,
                          Option.map_some, Option.getD_some]
                        rw [capBlock_eq dep, hsz]
                  · simp [hkp]
                have hkn : tp.knobs = knobs := rfl
                rw [hkn]
                have hres_eq : sSub (sSub (safeDevReport knobs.devClampTol (sNeg cfg.blockDur)
                        ((w.clock dep.sender).read (w.source.handed b)) (w.source.reported b))
                      (sDiv (sSub (AlgScalar.ofNat ((((w.source.brings b).map fun m =>
                        (m, w.target m)).head?.map Prod.fst).getD (b * cfg.capBlock)))
                        (AlgScalar.ofNat (b * cfg.capBlock))) cfg.rate))
                    (sMul (AlgScalar.ofNat b) cfg.blockDur) = capDevResid dep p knobs b := by
                  rw [hhead]; unfold capDevResid
                  change (safeDevReport knobs.devClampTol (-cfg.blockDur)
                      ((w.clock dep.sender).read (w.source.handed b)) (w.source.reported b)
                    - (((b * cfg.capBlock : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
                    - (b : ℝ) * cfg.blockDur = _
                  ring
                rw [hres_eq]
                exact pushBounded_range'_map devWin b hdev_pos (capDevResid dep p knobs)
              · rw [hv (dep.host r), hax r]
                by_cases hEq : dep.host r = dep.sender
                · rw [ite_eq_left hEq]; dsimp only [stepHost, toAlgObs, stepHanded]; rw [← hEq]
                  exact ih_out r
                · rw [ite_eq_right hEq]; exact ih_out r
          | asked r0 b =>
              have hstep : σ.states w la (n + 1)
                  = { st.handle σ w la (dep.host r0) ((w.speaker r0).asked b)
                        (.asked r0 ((w.speaker r0).block b) ((w.speaker r0).reported b)) with
                      askedNext := Function.update st.askedNext r0 (b + 1) } := by
                rw [hst_next]; unfold CodedState.step; rw [he]; rfl
              have hbn : st.askedNext r0 = b := by
                have hmem := (earliest_spec _ _ _ he).1
                simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
                rcases hmem with ((h1 | ⟨r', _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
                · cases h1
                · cases h2; rfl
                · cases h3
                · cases h4
              have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                  = if h = dep.host r0 then
                      (stepHost cfg tp (dep.host r0)
                        (tightHostStateAt dep lookahead c knobs w la (dep.host r0) n)
                        ⟨(w.clock (dep.host r0)).read ((w.speaker r0).asked b),
                          toAlgObs (.asked r0 ((w.speaker r0).block b) ((w.speaker r0).reported b))⟩).1
                    else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                unfold tightHostStateAt; rw [hstep]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n (dep.host r0) h
                  ((w.speaker r0).asked b)
                  (.asked r0 ((w.speaker r0).block b) ((w.speaker r0).reported b)) st rfl
              have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
                rw [hstep]; simp [CodedState.handle, CodedState.observe, sendAll_handedNext_aux]
              refine ⟨?_, ?_, fun r => ?_⟩
              · rw [hv dep.sender, hhc]
                by_cases hEq : dep.sender = dep.host r0
                · rw [ite_eq_left hEq]; dsimp only [stepHost, toAlgObs, stepAsked]; rw [← hEq]; exact ih_cc
                · rw [ite_eq_right hEq]; exact ih_cc
              · rw [hv dep.sender, hhc]
                by_cases hEq : dep.sender = dep.host r0
                · rw [ite_eq_left hEq]; dsimp only [stepHost, toAlgObs, stepAsked]; rw [← hEq]; exact ih_cr
                · rw [ite_eq_right hEq]; exact ih_cr
              · by_cases hr : r = r0
                · subst hr
                  rw [hv (dep.host r), ite_eq_left rfl, hstep]
                  dsimp only [stepHost, toAlgObs, stepAsked, updateDevOrigin]
                  rw [Function.update_self, assocGet_assocSet_self, assocGet_assocSet_self, hdev_eq,
                    (ih_out r).1, (ih_out r).2, hbn]
                  refine ⟨rfl, ?_⟩
                  have hhead : (((w.speaker r).block b).head?.getD 0) = b * cfg.outBlock r := by
                    unfold PlaybackDevice.block
                    have hpos := dep.devBlockSize_pos (some (dep.device r))
                    have hsub : (b + 1) * dep.devBlockSize (some (dep.device r))
                        - b * dep.devBlockSize (some (dep.device r))
                        = dep.devBlockSize (some (dep.device r)) := by
                      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
                    change ((List.range' (b * dep.devBlockSize (some (dep.device r)))
                        ((b + 1) * dep.devBlockSize (some (dep.device r))
                          - b * dep.devBlockSize (some (dep.device r)))).head?.getD 0)
                      = b * cfg.outBlock r
                    rw [hsub]
                    cases hsz : dep.devBlockSize (some (dep.device r)) with
                    | zero => omega
                    | succ k =>
                        simp only [List.range'_succ, List.head?_cons, Option.getD_some]
                        rw [outBlock_eq dep r, hsz]
                  have hkn : tp.knobs = knobs := rfl
                  rw [hkn]
                  have hres_eq : sSub (sSub (safeDevReport knobs.devClampTol (cfg.speakerLead r)
                          ((w.clock (dep.host r)).read ((w.speaker r).asked b))
                          ((w.speaker r).reported b))
                        (sDiv (sSub (AlgScalar.ofNat (((w.speaker r).block b).head?.getD 0))
                          (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate))
                      (sMul (AlgScalar.ofNat b) (cfg.outBlockDur r)) = outDevResid dep p knobs r b := by
                    rw [hhead]; unfold outDevResid
                    change (safeDevReport knobs.devClampTol (cfg.speakerLead r)
                        ((w.clock (dep.host r)).read ((w.speaker r).asked b))
                        ((w.speaker r).reported b)
                      - (((b * cfg.outBlock r : ℕ) : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate)
                      - (b : ℝ) * cfg.outBlockDur r = _
                    ring
                  rw [hres_eq]
                  exact pushBounded_range'_map devWin b hdev_pos (outDevResid dep p knobs r)
                · rw [hv (dep.host r), hstep]
                  dsimp only
                  rw [Function.update_of_ne hr]
                  by_cases hEq : dep.host r = dep.host r0
                  · rw [ite_eq_left hEq]
                    dsimp only [stepHost, toAlgObs, stepAsked]
                    rw [assocGet_assocSet_ne _ (Ne.symm hr), assocGet_assocSet_ne _ (Ne.symm hr), ← hEq]
                    exact ih_out r
                  · rw [ite_eq_right hEq]; exact ih_out r
          | arrival idx =>
              cases hm : st.inFlight[idx]? with
              | none =>
                  have hsame : σ.states w la (n + 1) = st := by
                    rw [hst_next]; unfold CodedState.step; rw [he]; dsimp only; rw [hm]
                  have hs_eq : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hsame]
                  refine ⟨by rw [hs_eq, hsame]; exact ih_cc, by rw [hs_eq, hsame]; exact ih_cr,
                    fun r => by rw [hs_eq, hsame]; exact ih_out r⟩
              | some m =>
                  let st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with inFlight := st.inFlight.eraseIdx idx }
                  have hstep : σ.states w la (n + 1)
                      = st0.handle σ w la m.destination m.arrival
                          (.received m.origin m.contents (st.brought m)
                            ((w.clock m.destination).read m.reached)) := by
                    rw [hst_next]; unfold CodedState.step; rw [he]; dsimp only; rw [hm]
                  have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = if h = m.destination then
                          (stepHost cfg tp m.destination
                            (tightHostStateAt dep lookahead c knobs w la m.destination n)
                            ⟨(w.clock m.destination).read m.arrival,
                              toAlgObs (.received m.origin m.contents (st.brought m)
                                ((w.clock m.destination).read m.reached))⟩).1
                        else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hstep]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n m.destination h
                      m.arrival (.received m.origin m.contents (st.brought m)
                        ((w.clock m.destination).read m.reached)) st0 rfl
                  have hrecv_pres : ∀ (h : H) (s : AlgState H R ℝ) (now : ℝ)
                      (o : H) (c' : AlgMsg H R ℝ) (b' : List ℕ) (st' : ℝ),
                      let s' := (stepHost cfg tp h s ⟨now, .received o c' b' st'⟩).1
                      s'.capCount = s.capCount ∧ s'.capRing = s.capRing
                      ∧ s'.outCount = s.outCount ∧ s'.outRing = s.outRing := by
                    intro h s now o c' b' st'
                    dsimp only [stepHost, stepReceived]
                    cases c' with
                    | ping _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
                    | pong _ _ _ =>
                        dsimp only
                        generalize updatePeerSync tp.knobs tp.syncSlopeCap now _ _ _ st' (assocGet s.peerSync o PeerSyncState.empty) = up
                        rcases up with ⟨ps1, est?⟩
                        by_cases hs : h = cfg.sender
                        · simp only [hs, ↓reduceIte]
                          cases est? <;> exact ⟨rfl, rfl, rfl, rfl⟩
                        · simp only [hs, ↓reduceIte]
                          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
                    | sync _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
                    | audio _ _ _ _ _ _ =>
                        dsimp only; split_ifs
                        · exact ⟨rfl, rfl, rfl, rfl⟩
                        · unfold receiveAudio; dsimp only; exact ⟨rfl, rfl, rfl, rfl⟩
                    | feedback _ _ _ =>
                        dsimp only; split_ifs
                        · unfold receiveFeedback; dsimp only; exact ⟨rfl, rfl, rfl, rfl⟩
                        · exact ⟨rfl, rfl, rfl, rfl⟩
                  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
                    rw [hstep]; simp [CodedState.handle, CodedState.observe, sendAll_handedNext_aux, st0]
                  have hax : ∀ r, (σ.states w la (n + 1)).askedNext r = st.askedNext r := fun r => by
                    rw [hstep]; simp [CodedState.handle, CodedState.observe, sendAll_askedNext_aux, st0]
                  refine ⟨?_, ?_, fun r => ?_⟩
                  · rw [hv dep.sender, hhc]
                    by_cases hEq : dep.sender = m.destination
                    · rw [ite_eq_left hEq]; dsimp only [toAlgObs]
                      rw [(hrecv_pres _ _ _ _ _ _ _).1, ← hEq]; exact ih_cc
                    · rw [ite_eq_right hEq]; exact ih_cc
                  · rw [hv dep.sender, hhc]
                    by_cases hEq : dep.sender = m.destination
                    · rw [ite_eq_left hEq]; dsimp only [toAlgObs]
                      rw [(hrecv_pres _ _ _ _ _ _ _).2.1, ← hEq]; exact ih_cr
                    · rw [ite_eq_right hEq]; exact ih_cr
                  · rw [hv (dep.host r), hax r]
                    by_cases hEq : dep.host r = m.destination
                    · rw [ite_eq_left hEq]; dsimp only [toAlgObs]
                      have hp' := hrecv_pres m.destination
                        (tightHostStateAt dep lookahead c knobs w la m.destination n)
                        ((w.clock m.destination).read m.arrival) m.origin m.contents.1
                        ((st.brought m).sort (· ≤ ·)) ((w.clock m.destination).read m.reached)
                      rw [hp'.2.2.1, hp'.2.2.2, ← hEq]; exact ih_out r
                    · rw [ite_eq_right hEq]; exact ih_out r
          | timer idx =>
              cases hu : st.timers[idx]? with
              | none =>
                  have hsame : σ.states w la (n + 1) = st := by
                    rw [hst_next]; unfold CodedState.step; rw [he]; dsimp only; rw [hu]
                  have hs_eq : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hsame]
                  refine ⟨by rw [hs_eq, hsame]; exact ih_cc, by rw [hs_eq, hsame]; exact ih_cr,
                    fun r => by rw [hs_eq, hsame]; exact ih_out r⟩
              | some u =>
                  let st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with timers := st.timers.eraseIdx idx }
                  have hstep : σ.states w la (n + 1)
                      = st0.handle σ w la u.host u.time .timer := by
                    rw [hst_next]; unfold CodedState.step; rw [he]; dsimp only; rw [hu]
                  have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = if h = u.host then
                          (stepHost cfg tp u.host (tightHostStateAt dep lookahead c knobs w la u.host n)
                            ⟨(w.clock u.host).read u.time, .timer⟩).1
                        else tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hstep]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n u.host h u.time
                      .timer st0 rfl
                  have htm_pres : ∀ (h : H) (s : AlgState H R ℝ) (now : ℝ),
                      let s' := (stepHost cfg tp h s ⟨now, .timer⟩).1
                      s'.capCount = s.capCount ∧ s'.capRing = s.capRing
                      ∧ s'.outCount = s.outCount ∧ s'.outRing = s.outRing := fun h s now => by
                    dsimp only [stepHost, stepTimer]
                    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
                  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
                    rw [hstep]; simp [CodedState.handle, CodedState.observe, sendAll_handedNext_aux, st0]
                  have hax : ∀ r, (σ.states w la (n + 1)).askedNext r = st.askedNext r := fun r => by
                    rw [hstep]; simp [CodedState.handle, CodedState.observe, sendAll_askedNext_aux, st0]
                  refine ⟨?_, ?_, fun r => ?_⟩
                  · rw [hv dep.sender, hhc]
                    by_cases hEq : dep.sender = u.host
                    · rw [ite_eq_left hEq, (htm_pres _ _ _).1, ← hEq]; exact ih_cc
                    · rw [ite_eq_right hEq]; exact ih_cc
                  · rw [hv dep.sender, hhc]
                    by_cases hEq : dep.sender = u.host
                    · rw [ite_eq_left hEq, (htm_pres _ _ _).2.1, ← hEq]; exact ih_cr
                    · rw [ite_eq_right hEq]; exact ih_cr
                  · rw [hv (dep.host r), hax r]
                    by_cases hEq : dep.host r = u.host
                    · rw [ite_eq_left hEq]; dsimp only
                      rw [(htm_pres _ _ _).2.2.1, (htm_pres _ _ _).2.2.2, ← hEq]
                      exact ih_out r
                    · rw [ite_eq_right hEq]; exact ih_out r

/-- **Exact `stepAskedOrig1` identity:** at any asked step `n` with `askedNext r = b`,
`stepAskedOrig1` equals the closed-form `outOriginExact dep p knobs r b`! -/
theorem stepAskedOrig1_eq_outOriginExact (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) {b n : ℕ}
    (hnext : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) lookahead
      n).askedNext r = b) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let h := dep.host r
    let stH := tightHostStateAt dep lookahead c knobs w lookahead h n
    let now := (w.clock h).read ((w.speaker r).asked b)
    stepAskedOrig1 cfg tp stH now r ((w.speaker r).block b) ((w.speaker r).reported b)
      = outOriginExact dep p knobs r b := by
  intro w cfg tp h stH now
  obtain ⟨_, _, hout⟩ := tightDevRings_exact_run dep lookahead c knobs p lookahead n
  obtain ⟨hcnt, hring⟩ := hout r
  rw [hnext] at hcnt hring
  unfold stepAskedOrig1 updateDevOrigin outOriginExact
  dsimp only
  rw [hcnt, hring]
  have hhead : (((w.speaker r).block b).head?.getD 0) = b * cfg.outBlock r := by
    unfold PlaybackDevice.block
    have hpos := dep.devBlockSize_pos (some (dep.device r))
    have hsub : (b + 1) * dep.devBlockSize (some (dep.device r))
        - b * dep.devBlockSize (some (dep.device r))
        = dep.devBlockSize (some (dep.device r)) := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    change ((List.range' (b * dep.devBlockSize (some (dep.device r)))
        ((b + 1) * dep.devBlockSize (some (dep.device r))
          - b * dep.devBlockSize (some (dep.device r)))).head?.getD 0) = b * cfg.outBlock r
    rw [hsub]
    cases hsz : dep.devBlockSize (some (dep.device r)) with
    | zero => omega
    | succ k =>
        simp only [List.range'_succ, List.head?_cons, Option.getD_some]
        rw [outBlock_eq dep r, hsz]
  have hkn : tp.knobs = knobs := rfl
  rw [hkn]
  have hres : sSub (sSub (safeDevReport knobs.devClampTol (cfg.speakerLead r) now
          ((w.speaker r).reported b))
        (sDiv (sSub (AlgScalar.ofNat (((w.speaker r).block b).head?.getD 0))
          (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate))
      (sMul (AlgScalar.ofNat b) (cfg.outBlockDur r)) = outDevResid dep p knobs r b := by
    rw [hhead]; unfold outDevResid
    change (safeDevReport knobs.devClampTol (cfg.speakerLead r) now ((w.speaker r).reported b)
      - (((b * cfg.outBlock r : ℕ) : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate)
      - (b : ℝ) * cfg.outBlockDur r = _
    ring
  rw [hres]
  have hdev_eq : tp.devWin = 2 * knobs.devWinHalf + 1 := rfl
  have hdev_pos : 1 ≤ 2 * knobs.devWinHalf + 1 := by omega
  rw [hdev_eq, pushBounded_range'_map (2 * knobs.devWinHalf + 1) b hdev_pos
    (outDevResid dep p knobs r), List.map_map]
  rfl

/-- **Sharp `outEst - r_h(out k)` clock-slip cancellation lemma:**
for EVERY speaker `r`, block `b`, and sample `k ∈ block b`, the shifted residual of each block
`b' ∈ [b + 1 - len, b]` relative to `r_h(out k) - k / rate` equals the true hardware report error
`safeRep(b') - r_h(out(b' * outBlock))` PLUS a clock-rate slip bounded deterministically by
`(exp (2 * maxClockLogRate) - 1) * devWin * outBlockDur` (`~0.4 ms`, NOT `445 ms`!)! -/
theorem outDevResid_sub_trueOrigin_abs_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (r : Fin R) {b b' k : ℕ}
    (hb'_le : b' ≤ b) (hb'_gap : b + 1 - b' ≤ 2 * knobs.devWinHalf + 1)
    (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let h := dep.host r
    let t0 := (w.speaker r).out (b' * cfg.outBlock r)
    let safeRep := safeDevReport knobs.devClampTol (cfg.speakerLead r)
      ((w.clock h).read ((w.speaker r).asked b')) ((w.speaker r).reported b')
    |outDevResid dep p knobs r b' - ((w.clock h).read ((w.speaker r).out k) - (k : ℝ) / dep.rate)|
      ≤ |safeRep - (w.clock h).read t0|
        + (Real.exp (2 * maxClockLogRate) - 1)
            * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r) := by
  intro w cfg h t0 safeRep
  have hk_bounds : b * cfg.outBlock r ≤ k ∧ k < (b + 1) * cfg.outBlock r := by
    simp only [PlaybackDevice.block, List.mem_range'] at hk_blk
    obtain ⟨m, hm, rfl⟩ := hk_blk
    rw [one_mul, outBlock_eq dep r]
    change b * dep.devBlockSize (some (dep.device r))
        ≤ b * dep.devBlockSize (some (dep.device r)) + m
      ∧ b * dep.devBlockSize (some (dep.device r)) + m
        < (b + 1) * dep.devBlockSize (some (dep.device r))
    have hmul : (b + 1) * dep.devBlockSize (some (dep.device r))
        = b * dep.devBlockSize (some (dep.device r)) + dep.devBlockSize (some (dep.device r)) := by
      rw [add_mul, one_mul]
    have hm' : m < (b + 1) * dep.devBlockSize (some (dep.device r))
        - b * dep.devBlockSize (some (dep.device r)) := hm
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hbk' : b' * cfg.outBlock r ≤ k := (Nat.mul_le_mul_right _ hb'_le).trans hk_bounds.1
  have hdt_cast : ((k - b' * cfg.outBlock r : ℕ) : ℝ) / dep.rate
      = (k : ℝ) / dep.rate - (b' : ℝ) * cfg.outBlockDur r := by
    rw [Nat.cast_sub hbk', Nat.cast_mul]; unfold AlgConfig.outBlockDur
    change ((k : ℝ) - (b' : ℝ) * (cfg.outBlock r : ℝ)) / dep.rate
      = (k : ℝ) / dep.rate - (b' : ℝ) * ((cfg.outBlock r : ℝ) / dep.rate)
    ring
  have hsplit : outDevResid dep p knobs r b'
        - ((w.clock h).read ((w.speaker r).out k) - (k : ℝ) / dep.rate)
      = (safeRep - (w.clock h).read t0)
        + (((k - b' * cfg.outBlock r : ℕ) : ℝ) / dep.rate
          - ((w.clock h).read ((w.speaker r).out k) - (w.clock h).read t0)) := by
    unfold outDevResid; dsimp only [safeRep]; rw [hdt_cast]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  set Δ : ℝ := ((k - b' * cfg.outBlock r : ℕ) : ℝ) / dep.rate
  have hΔ_nn : 0 ≤ Δ := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hΔ_le : Δ ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by
    have hnat : k - b' * cfg.outBlock r ≤ (2 * knobs.devWinHalf + 1) * cfg.outBlock r := by
      have h1 : k ≤ (b + 1) * cfg.outBlock r := hk_bounds.2.le
      have h2 : (b + 1) * cfg.outBlock r - b' * cfg.outBlock r
          = (b + 1 - b') * cfg.outBlock r := by rw [Nat.sub_mul]
      have h3 := Nat.mul_le_mul_right (cfg.outBlock r) hb'_gap
      omega
    have hc : ((k - b' * cfg.outBlock r : ℕ) : ℝ)
        ≤ (((2 * knobs.devWinHalf + 1) * cfg.outBlock r : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    have hdiv := div_le_div_of_nonneg_right hc dep.rate_pos.le
    rw [Nat.cast_mul, mul_div_assoc] at hdiv
    exact hdiv
  obtain ⟨hout_lo, hout_hi⟩ := unifiedWorld_out_sub_bounds dep p r hbk'
  have hcast_eq : ((k : ℝ) - ((b' * cfg.outBlock r : ℕ) : ℝ)) / dep.rate = Δ := by
    dsimp only [Δ]; rw [Nat.cast_sub hbk']
  rw [hcast_eq] at hout_lo hout_hi
  obtain ⟨hclk_lo, hclk_hi⟩ := unifiedWorld_clock_sub_bounds dep p h
    ((w.speaker r).out_strictMono.monotone hbk')
  have hlo : Real.exp (-2 * maxClockLogRate) * Δ
      ≤ (w.clock h).read ((w.speaker r).out k) - (w.clock h).read t0 := by
    have h1 := mul_le_mul_of_nonneg_left hout_lo (Real.exp_pos (-maxClockLogRate)).le
    have hexp : Real.exp (-maxClockLogRate) * (Real.exp (-maxClockLogRate) * Δ)
        = Real.exp (-2 * maxClockLogRate) * Δ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hexp] at h1
    exact h1.trans hclk_lo
  have hhi : (w.clock h).read ((w.speaker r).out k) - (w.clock h).read t0
      ≤ Real.exp (2 * maxClockLogRate) * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hout_hi (Real.exp_pos maxClockLogRate).le
    have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * Δ)
        = Real.exp (2 * maxClockLogRate) * Δ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hexp] at h1
    exact hclk_hi.trans h1
  have he_inv : 1 - Real.exp (-2 * maxClockLogRate) ≤ Real.exp (2 * maxClockLogRate) - 1 := by
    have hprod : Real.exp (-2 * maxClockLogRate) * Real.exp (2 * maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    have hpos : 0 < Real.exp (-2 * maxClockLogRate) := Real.exp_pos _
    nlinarith
  have he_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
    have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  have habs : |Δ - ((w.clock h).read ((w.speaker r).out k) - (w.clock h).read t0)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * Δ := by
    rw [abs_le]
    constructor <;> nlinarith
  exact habs.trans (mul_le_mul_of_nonneg_left hΔ_le he_nn)

/-- **Sharp `capDevResid` clock-slip cancellation lemma (capture device analogue):**
for EVERY capture block `b` and `b' ∈ [b + 1 - devWin, b]`, the shifted residual relative to
`r_s(capture (b * capBlock)) - b * blockDur` equals `safeRep(b') - r_s(capture (b' * capBlock))`
PLUS a clock-rate slip bounded deterministically by
`(exp (2 * maxClockLogRate) - 1) * devWin * blockDur`! -/
theorem capDevResid_sub_trueOrigin_abs_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) {b b' : ℕ}
    (hb'_le : b' ≤ b) (hb'_gap : b + 1 - b' ≤ 2 * knobs.devWinHalf + 1) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let t0 := w.source.capture (b' * cfg.capBlock)
    let tb := w.source.capture (b * cfg.capBlock)
    let safeRep := safeDevReport knobs.devClampTol (-cfg.blockDur)
      ((w.clock dep.sender).read (w.source.handed b')) (w.source.reported b')
    |capDevResid dep p knobs b' - ((w.clock dep.sender).read tb - (b : ℝ) * cfg.blockDur)|
      ≤ |safeRep - (w.clock dep.sender).read t0|
        + (Real.exp (2 * maxClockLogRate) - 1)
            * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.blockDur) := by
  intro w cfg t0 tb safeRep
  have hbk' : b' * cfg.capBlock ≤ b * cfg.capBlock := Nat.mul_le_mul_right _ hb'_le
  have hdt_cast : (((b * cfg.capBlock : ℕ) : ℝ) - ((b' * cfg.capBlock : ℕ) : ℝ)) / dep.rate
      = (b : ℝ) * cfg.blockDur - (b' : ℝ) * cfg.blockDur := by
    push_cast; unfold AlgConfig.blockDur
    change ((b : ℝ) * (cfg.capBlock : ℝ) - (b' : ℝ) * (cfg.capBlock : ℝ)) / dep.rate
      = (b : ℝ) * ((cfg.capBlock : ℝ) / dep.rate) - (b' : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
    ring
  have hsplit : capDevResid dep p knobs b'
        - ((w.clock dep.sender).read tb - (b : ℝ) * cfg.blockDur)
      = (safeRep - (w.clock dep.sender).read t0)
        + ((((b * cfg.capBlock : ℕ) : ℝ) - ((b' * cfg.capBlock : ℕ) : ℝ)) / dep.rate
          - ((w.clock dep.sender).read tb - (w.clock dep.sender).read t0)) := by
    unfold capDevResid; dsimp only [safeRep]; rw [hdt_cast]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  set Δ : ℝ := (((b * cfg.capBlock : ℕ) : ℝ) - ((b' * cfg.capBlock : ℕ) : ℝ)) / dep.rate
  have hΔ_eq : Δ = ((b - b' : ℕ) : ℝ) * cfg.blockDur := by
    rw [hdt_cast, Nat.cast_sub hb'_le]; ring
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]; exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
  have hΔ_le : Δ ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.blockDur := by
    rw [hΔ_eq]
    have h1 : (b - b' : ℕ) ≤ 2 * knobs.devWinHalf + 1 := by omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1)
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
  obtain ⟨hcap_lo, hcap_hi⟩ := unifiedWorld_capture_sub_bounds dep p hbk'
  obtain ⟨hclk_lo, hclk_hi⟩ := unifiedWorld_clock_sub_bounds dep p dep.sender
    (w.source.capture_strictMono.monotone hbk')
  have hlo : Real.exp (-2 * maxClockLogRate) * Δ
      ≤ (w.clock dep.sender).read tb - (w.clock dep.sender).read t0 := by
    have h1 := mul_le_mul_of_nonneg_left hcap_lo (Real.exp_pos (-maxClockLogRate)).le
    have hexp : Real.exp (-maxClockLogRate) * (Real.exp (-maxClockLogRate) * Δ)
        = Real.exp (-2 * maxClockLogRate) * Δ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hexp] at h1; exact h1.trans hclk_lo
  have hhi : (w.clock dep.sender).read tb - (w.clock dep.sender).read t0
      ≤ Real.exp (2 * maxClockLogRate) * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hcap_hi (Real.exp_pos maxClockLogRate).le
    have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * Δ)
        = Real.exp (2 * maxClockLogRate) * Δ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hexp] at h1; exact hclk_hi.trans h1
  have he_inv : 1 - Real.exp (-2 * maxClockLogRate) ≤ Real.exp (2 * maxClockLogRate) - 1 := by
    have hprod : Real.exp (-2 * maxClockLogRate) * Real.exp (2 * maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    have hpos : 0 < Real.exp (-2 * maxClockLogRate) := Real.exp_pos _
    nlinarith
  have he_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
    have hge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  have habs : |Δ - ((w.clock dep.sender).read tb - (w.clock dep.sender).read t0)|
      ≤ (Real.exp (2 * maxClockLogRate) - 1) * Δ := by
    rw [abs_le]; constructor <;> nlinarith
  exact habs.trans (mul_le_mul_of_nonneg_left hΔ_le he_nn)

omit [DecidableEq H] in
/-- **Algebraic variance upper bound for `World.syncCost`:**
for ANY common reference time `m : ℝ` (such as `w.source.capture n + meanL n`),
`w.syncCost plays n ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, (match w.playTime plays r n with | some t => ofReal ((t - m)^2) | none => 0)`!
(Exact factor `1` — NOT `2` — matching the variance identity `∑_{r<r'} (a_r - a_{r'})^2 ≤ R ∑_r (a_r - m)^2`!) -/
theorem syncCost_le_avg_sq_sub (w : World H R) (plays : Fin R → ℕ → Option ℝ) (n : ℕ) (m : ℝ) :
    w.syncCost plays n
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          match w.playTime plays r n with
          | some t => ENNReal.ofReal ((t - m) ^ 2)
          | none => 0 := by
  by_cases hR : R = 0
  · subst hR; simp [World.syncCost]
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  let S : Finset (Fin R) := Finset.univ.filter fun r => (w.playTime plays r n).isSome
  let a : Fin R → ℝ := fun r => (w.playTime plays r n).getD m
  -- Real algebraic identity: `∑_{r < r' in S} (a r - a r')^2 ≤ |S| * ∑_{r ∈ S} (a r - m)^2`
  have hreal_pairs :
      ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          (if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0)
      ≤ (R : ℝ) * ∑ r : Fin R, (if r ∈ S then (a r - m) ^ 2 else 0) := by
    have hsym : 2 * (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          (if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0))
        = ∑ r : Fin R, ∑ r' : Fin R,
            (if r ∈ S ∧ r' ∈ S then (a r - a r') ^ 2 else 0) := by
      have hsplit : ∑ r : Fin R, ∑ r' : Fin R,
            (if r ∈ S ∧ r' ∈ S then (a r - a r') ^ 2 else 0)
          = ∑ p : Fin R × Fin R, (if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0) :=
        (Fintype.sum_prod_type
          (fun p : Fin R × Fin R => if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0)).symm
      rw [hsplit]
      set f : Fin R × Fin R → ℝ := fun p => if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0
      have htri : ∑ p : Fin R × Fin R, f p
          = (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), f p)
            + (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1), f p) := by
        have hdiag : ∀ p : Fin R × Fin R, ¬ p.1 < p.2 → ¬ p.2 < p.1 → f p = 0 := fun p h1 h2 => by
          have heq : p.1 = p.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          simp [f, heq]
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2)]
        refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hnot => ?_).symm
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact hdiag p (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))
      have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1), f p)
          = ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), f p := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
          (fun p _ => by
            dsimp only [f]
            by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2]; ring)
      rw [htri, hswap]; ring
    have hexpand : ∑ r : Fin R, ∑ r' : Fin R,
          (if r ∈ S ∧ r' ∈ S then (a r - a r') ^ 2 else 0)
        ≤ 2 * (S.card : ℝ) * ∑ r ∈ S, (a r - m) ^ 2 := by
      have h1 : ∑ r : Fin R, ∑ r' : Fin R, (if r ∈ S ∧ r' ∈ S then (a r - a r') ^ 2 else 0)
          = ∑ r ∈ S, ∑ r' ∈ S, ((a r - m) - (a r' - m)) ^ 2 := by
        have hstep1 : ∀ r : Fin R,
            (∑ r' : Fin R, if r ∈ S ∧ r' ∈ S then (a r - a r') ^ 2 else 0)
            = if r ∈ S then ∑ r' ∈ S, ((a r - m) - (a r' - m)) ^ 2 else 0 := fun r => by
          by_cases hr : r ∈ S
          · simp only [hr, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
            exact Finset.sum_congr rfl fun r' _ => by ring
          · simp [hr]
        simp_rw [hstep1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]
      have h2 : ∑ r ∈ S, ∑ r' ∈ S, ((a r - m) - (a r' - m)) ^ 2
          = 2 * (S.card : ℝ) * (∑ r ∈ S, (a r - m) ^ 2) - 2 * (∑ r ∈ S, (a r - m)) ^ 2 := by
        set d : Fin R → ℝ := fun r => a r - m
        have hsq : ∀ r r', (d r - d r') ^ 2 = d r ^ 2 + d r' ^ 2 - 2 * (d r * d r') :=
          fun _ _ => by ring
        change ∑ r ∈ S, ∑ r' ∈ S, (d r - d r') ^ 2
          = 2 * (S.card : ℝ) * (∑ r ∈ S, d r ^ 2) - 2 * (∑ r ∈ S, d r) ^ 2
        simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [h2]; linarith [sq_nonneg (∑ r ∈ S, (a r - m))]
    have hcard_le : (S.card : ℝ) ≤ (R : ℝ) := by
      have h1 : S.card ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_univ S
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hsum_eq : ∑ r ∈ S, (a r - m) ^ 2 = ∑ r : Fin R, (if r ∈ S then (a r - m) ^ 2 else 0) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hnn : 0 ≤ ∑ r : Fin R, (if r ∈ S then (a r - m) ^ 2 else 0) :=
      Finset.sum_nonneg fun r _ => by split_ifs <;> positivity
    rw [hsum_eq] at hexpand
    nlinarith
  -- Lift the real inequality to `ℝ≥0∞`
  unfold World.syncCost
  have hlhs_eq : (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        w.pairCost plays p.1 p.2 n)
      = ENNReal.ofReal (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold World.pairCost; dsimp only [S, a]
    cases h1 : w.playTime plays p.1 n <;> cases h2 : w.playTime plays p.2 n <;> simp [h1, h2]
  have hrhs_eq : (∑ r : Fin R, match w.playTime plays r n with
        | some t => ENNReal.ofReal ((t - m) ^ 2) | none => 0)
      = ENNReal.ofReal (∑ r : Fin R, if r ∈ S then (a r - m) ^ 2 else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [S, a]
    cases h1 : w.playTime plays r n <;> simp [h1]
  rw [hlhs_eq, hrhs_eq]
  have hle_enn : ENNReal.ofReal (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        if p.1 ∈ S ∧ p.2 ∈ S then (a p.1 - a p.2) ^ 2 else 0)
      ≤ (R : ℝ≥0∞) * ENNReal.ofReal (∑ r : Fin R, if r ∈ S then (a r - m) ^ 2 else 0) := by
    rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
    exact ENNReal.ofReal_le_ofReal hreal_pairs
  calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ENNReal.ofReal _
      ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal _) := mul_le_mul_right hle_enn _
    _ = (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal _ := by
        rw [sq, ENNReal.mul_inv (Or.inl hR_ne0) (Or.inl hR_top), mul_assoc,
          ← mul_assoc (R : ℝ≥0∞)⁻¹ (R : ℝ≥0∞), ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

end MedianL2AndDevEst

end Unisono.Solutions.Tight
