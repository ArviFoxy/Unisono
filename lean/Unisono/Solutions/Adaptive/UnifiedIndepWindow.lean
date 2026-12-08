/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceBound
public import Unisono.Solutions.Adaptive.UnifiedSliceFloors

/-!
# Linear-Tail Zero-Floor Gap-Window Cost Ceilings on `UnifiedWorld`

Combines `UnifiedSliceBound`'s zero-floor gap-based missed-sample decomposition with
`UnifiedSliceFloors`'s `TargetBaseIndependent` linear-in-`p_bad` bad-environment target² bound and
exponential-Markov large-target tail bound to eliminate the `√p_bad` Cauchy–Schwarz loss in
`c.tracking` completely!

## Main Results
- `unifiedIndepGapWindowCeiling`: zero-floor gap-window cost ceiling whose tracking error scales
  **linearly** in `p_bad`
  (`(e2 * p_bad + tailM / L_cap^2) * (2 * L^2) + 2 * (e2 * p_bad * M_2 + tailM)`)
  rather than `√p_bad`.
- `unifiedSolution_avgExpectedCost_le_indepGapWindow_prod`: holds under ANY target-base-independent
  product measure `μ_h.prod dynMeasure` (including full-prior `unifiedMeasure` and every
  positive-mass `TargetBaseIndependent` / static hyperparameter slice).
- `unifiedSolution_avgExpectedCost_le_indepGapWindow_slice` and
  `unifiedSolution_avgExpectedCost_le_indepGapWindow`: direct slice and full-prior specializations.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Linear-tail zero-floor gap-window cost ceiling on `UnifiedWorld`:**
replaces `UnifiedSliceBound.unifiedGapWindowCeiling`'s `2 * √(e2 * p_bad * M_4)` tracking penalty
with the sharp `TargetBaseIndependent` linear-in-`p_bad` + exponential-tail bound
`2 * (e2 * p_bad * M_2 + targetSqTailMoment L_cap lam)`. -/
def unifiedIndepGapWindowCeiling (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ)
    (L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let e2 := Real.exp (2 * maxClockLogRate)
  let Cgap := 2 + rOut * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate))
  let tailM := targetSqTailMoment L_cap lam
  let p_eff := e2 * p_bad + tailM / L_cap ^ 2
  (c.sync : ℝ≥0∞) * ENNReal.ofReal (S_good + p_eff * (2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + p_eff * L)
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (T_good + p_eff * (2 * L ^ 2)
        + 2 * (e2 * p_bad * unifiedTargetPowMoment 2 + tailM))
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
          + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip
          + unifiedJumpRoughCap dep u * lamDisc)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (e2 * μ * rOut + Cgap * lamGap)
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc

omit [DecidableEq H] in
theorem unifiedIndepGapWindowCeiling_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ)
    (L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ) :
    unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
        L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc < ⊤ := by
  unfold unifiedIndepGapWindowCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

private theorem measurable_accruedFrames_of_meas (dep : Deployment H R)
    {g : ℕ → UnifiedSpace H R → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames (fun n => g n p) T := by
  unfold World.accruedFrames
  have hts : (fun p : UnifiedSpace H R =>
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          g n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
        else 0)
      = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
          if (unifiedWorld dep p).source.capture n < T then
            g n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
          else 0 := funext fun _ => tsum_eq_iSup_sum
  rw [hts]
  refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
  have hc0 := (unifiedWorld_measurableWorld dep).capture n
  have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
  exact Measurable.ite (measurableSet_lt hc0 measurable_const)
    ((hg n).mul (hc1.sub hc0).ennreal_ofReal) measurable_const

omit [DecidableEq H] in
private theorem measurable_maxDevWanderLipSq_i (dep : Deployment H R) :
    Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
  have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
      hostWanderLip (extractHyper θ) h := fun h => by
    unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    change Measurable fun θ : HyperSpace H R =>
      2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.hostWanderTimeG h k))
    fun_prop
  have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
      ownDevWanderLip (extractHyper θ) x := fun x => by
    unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    change Measurable fun θ : HyperSpace H R =>
      2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.devWanderTimeG x k))
    fun_prop
  unfold maxDevWanderLipSq devWanderLip
  exact (Finset.measurable_sum Finset.univ fun r _ =>
    (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2).ennreal_ofReal

private theorem measurable_outputs_terms_i [Countable H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (T : Time) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    Measurable (fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T)
      ∧ Measurable (fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
            then (1 : ℝ≥0∞) else 0) T)
      ∧ Measurable (fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T)
      ∧ Measurable (fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T)
      ∧ Measurable (fun p : UnifiedSpace H R =>
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
          * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) := by
  intro σ
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  classical
  obtain ⟨S, G, hSm, hGm, hSG⟩ := measurable_codedPlays_of_world
    (unifiedWorld_measurableWorld dep)
    (unifiedSolution_codedMeasurable dep lookahead c u adaptTime ermWindow) lookahead
  have hacc : ∀ {f : Fin R → ℕ → UnifiedSpace H R → ℝ≥0∞},
      (∀ r k, Measurable (f r k)) →
      Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs (fun r k => f r k p) T := fun {f} hf => by
    unfold World.accruedOutputs
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    have hts : (fun p : UnifiedSpace H R =>
          ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then f r k p else 0)
        = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
            if ((unifiedWorld dep p).speaker r).out k < T then f r k p else 0 :=
      funext fun _ => tsum_eq_iSup_sum
    rw [hts]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
      Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
        measurable_const) (hf r k) measurable_const
  refine ⟨hacc fun r k => ?_, hacc fun r k => ?_, hacc fun r k => ?_, hacc fun r k => ?_,
    ((measurable_maxDevWanderLipSq_i dep).comp measurable_fst).mul
      (hacc fun _ _ => measurable_const)⟩
  · have heq : (fun p : UnifiedSpace H R =>
          paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k)
        = fun p => if p ∈ S r k ∩ S r (k + 1) ∩ S r (k + 2) then
            ENNReal.ofReal (((G r (k + 2) p - G r (k + 1) p)
              - (G r (k + 1) p - G r k p)) ^ 2) else 0 := funext fun p => by
      unfold paceChangeSq
      rw [hSG p r k, hSG p r (k + 1), hSG p r (k + 2)]
      unfold StreamingWorld.playsSG
      by_cases h0 : p ∈ S r k <;> by_cases h1 : p ∈ S r (k + 1) <;>
        by_cases h2 : p ∈ S r (k + 2) <;> simp [h0, h1, h2]
    rw [heq]
    exact Measurable.ite (((hSm r k).inter (hSm r (k + 1))).inter (hSm r (k + 2)))
      ((((hGm r (k + 2)).sub (hGm r (k + 1))).sub
        ((hGm r (k + 1)).sub (hGm r k))).pow_const 2).ennreal_ofReal
      measurable_const
  · have heq : (fun p : UnifiedSpace H R =>
          if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
        = fun p => if p ∈ (S r k)ᶜ then (1 : ℝ≥0∞) else 0 := funext fun p => by
      rw [hSG p r k]; unfold StreamingWorld.playsSG
      by_cases h0 : p ∈ S r k <;> simp [h0]
    rw [heq]; exact Measurable.ite (hSm r k).compl measurable_const measurable_const
  · cases k with
    | zero =>
        have hz : (fun p : UnifiedSpace H R =>
            resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) 0) = fun _ => 0 :=
          funext fun _ => by simp [resumeGapAt]
        rw [hz]; exact measurable_const
    | succ k' =>
        have hg_eq : (fun p : UnifiedSpace H R =>
              resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) (k' + 1))
            = fun p => if p ∈ S r (k' + 1) ∩ (S r k')ᶜ then (1 : ℝ≥0∞) else 0 :=
          funext fun p => by
            unfold resumeGapAt
            rw [hSG p r (k' + 1), Nat.add_sub_cancel, hSG p r k']
            unfold StreamingWorld.playsSG
            by_cases h1 : p ∈ S r (k' + 1) <;> by_cases h0 : p ∈ S r k' <;> simp [h1, h0]
        rw [hg_eq]
        exact Measurable.ite ((hSm r (k' + 1)).inter (hSm r k').compl) measurable_const
          measurable_const
  · have hd_eq : (fun p : UnifiedSpace H R =>
          (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞))
        = fun p => if p ∈ S r k ∩ (S r (k + 1)
            ∩ {q | G r k q < G r (k + 1) q}
            ∩ {q | G r (k + 1) q < G r k q + 2})ᶜ then (1 : ℝ≥0∞) else 0 := funext fun p => by
      unfold discontinuityAt PlaysContinuously
      rw [hSG p r k, hSG p r (k + 1)]
      unfold StreamingWorld.playsSG
      by_cases h0 : p ∈ S r k <;> by_cases h1 : p ∈ S r (k + 1)
      · by_cases hlt1 : G r k p < G r (k + 1) p <;>
          by_cases hlt2 : G r (k + 1) p < G r k p + 2 <;> simp [h0, h1, hlt1, hlt2]
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]
    rw [hd_eq]
    have hset : MeasurableSet (S r k ∩ (S r (k + 1)
        ∩ {q | G r k q < G r (k + 1) q}
        ∩ {q | G r (k + 1) q < G r k q + 2})ᶜ) :=
      (hSm r k).inter ((((hSm r (k + 1)).inter
          (measurableSet_lt (hGm r k) (hGm r (k + 1)))).inter
        (measurableSet_lt (hGm r (k + 1)) ((hGm r k).add measurable_const))).compl)
    exact Measurable.ite hset measurable_const measurable_const

private theorem badEnv_span_lintegral_prod_le_i (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad)
    {T : Time} (hT : 0 ≤ T) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p) T
        ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) * ENNReal.ofReal T
        + ENNReal.ofReal (2 * Real.exp maxClockLogRate * p_bad / dep.rate) := by
  set N : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ + 1
  have hrp : 0 < dep.rate := dep.rate_pos
  have hm_pre : ∀ n, MeasurableSet {q : UnifiedSpace H R | B_nt n (splitTargetEquiv q).2} :=
    fun n => (hmB n).preimage (measurable_snd.comp splitTargetEquiv.measurable)
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p) T
      ≤ ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p := by
    intro p
    unfold World.accruedFrames
    have hsupp : ∀ n : ℕ, n ∉ Finset.range N →
        (if (unifiedWorld dep p).source.capture n < T then
          Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0) = 0 := fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      have hge : ¬ (unifiedWorld dep p).source.capture n < T := fun hlt => by
        have hbd := unifiedWorld_capture_lt_bound dep p hlt
        have hN : dep.rate * Real.exp maxClockLogRate * T ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [hge]
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_le_sum fun n _ => ?_
    have hdt : (unifiedWorld dep p).source.capture (n + 1) - (unifiedWorld dep p).source.capture n
        ≤ Real.exp maxClockLogRate / dep.rate := by
      have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
      have hc : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
      rw [hc, mul_one_div] at h; exact h
    by_cases hB : B_nt n (splitTargetEquiv p).2
    · have hind : Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p = 1 :=
        Set.indicator_of_mem hB _
      rw [hind, mul_one, one_mul]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal hdt
      · exact zero_le
    · have hind : Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p = 0 :=
        Set.indicator_of_notMem hB _
      simp [hind]
  calc ∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p) T
          ∂(μ_h.prod dynMeasure)
      ≤ ∫⁻ p, (∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p)
          ∂(μ_h.prod dynMeasure) := lintegral_mono hpt
    _ = ∑ n ∈ Finset.range N, ∫⁻ p,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p
          ∂(μ_h.prod dynMeasure) :=
          lintegral_finsetSum _ fun n _ =>
            measurable_const.mul (measurable_const.indicator (hm_pre n))
    _ = ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * (μ_h.prod dynMeasure) {q | B_nt n (splitTargetEquiv q).2} := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; exact lintegral_indicator_one (hm_pre n)
    _ ≤ ∑ _n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal p_bad :=
          Finset.sum_le_sum fun n _ => mul_le_mul_right (hbad n) _
    _ = (N : ℝ≥0∞)
          * (ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal p_bad) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) * ENNReal.ofReal T
          + ENNReal.ofReal (2 * Real.exp maxClockLogRate * p_bad / dep.rate) := by
          have hN_le : (N : ℝ) ≤ dep.rate * Real.exp maxClockLogRate * T + 2 := by
            have h1 := (Nat.ceil_lt_add_one (show 0 ≤ dep.rate * Real.exp maxClockLogRate * T by
              positivity)).le
            have h2 : (N : ℝ) = (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ) + 1 := by
              dsimp only [N]; push_cast; rfl
            linarith
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (N : ℝ) * (Real.exp maxClockLogRate / dep.rate * p_bad)
              ≤ (dep.rate * Real.exp maxClockLogRate * T + 2)
                  * (Real.exp maxClockLogRate / dep.rate * p_bad) :=
                mul_le_mul_of_nonneg_right hN_le (by positivity)
            _ = Real.exp (2 * maxClockLogRate) * p_bad * T
                  + 2 * Real.exp maxClockLogRate * p_bad / dep.rate := by
                rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring,
                  Real.exp_add]
                field_simp [hrp.ne']

private theorem lipOut_longRun_le_i (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    {M_lip : ℝ} (hM0 : 0 ≤ M_lip)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂μ_h
      ≤ ENNReal.ofReal M_lip) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
          * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (M_lip * (dep.rate * Real.exp maxClockLogRate)) := by
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hrp : 0 < dep.rate := dep.rate_pos
  have hrOut_nn : 0 ≤ rOut := by positivity
  have hm_lip := measurable_maxDevWanderLipSq_i dep
  have hmono : Monotone fun T => ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
        * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂(μ_h.prod dynMeasure) :=
    fun _ _ h => lintegral_mono fun _ => mul_le_mul_right (World.accruedOutputs_monotone _ _ h) _
  refine longRun_le_of_nat_bound hmono (C := ENNReal.ofReal (M_lip * (11 * rOut + 1)))
    ENNReal.ofReal_ne_top fun N => ?_
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hpt : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
          * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
        ≤ ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
          * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) := by
      intro p; gcongr; unfold World.accruedOutputs; gcongr with r _
      exact unifiedWorld_outCount_le dep p r (by positivity)
    have hm_prod : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
          * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) := by
      refine (hm_lip.comp measurable_fst).mul (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun r _ => ?_))
      change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
        + max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r))))) + 1)
      fun_prop
    calc ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
            ∂(μ_h.prod dynMeasure)
        ≤ ∫⁻ p, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
            ∂(μ_h.prod dynMeasure) := lintegral_mono hpt
      _ = ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
            ∂dynMeasure) ∂μ_h := MeasureTheory.lintegral_prod _ hm_prod.aemeasurable
      _ ≤ ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂μ_h := by
            refine lintegral_mono fun θ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
              lintegral_finsetSum _ fun r _ => by
                change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
                fun_prop]
            have hper : ∀ r : Fin R,
                ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                  ∂dynMeasure
                ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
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
                      + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
                  ring
                rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                  ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul hrOut_nn,
                  ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
              simp_rw [hrew]
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              calc _ ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                    + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                      gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                _ = _ := by
                      have hm : ENNReal.ofReal rOut * ENNReal.ofReal 10
                          = ENNReal.ofReal (10 * rOut) := by
                        rw [← ENNReal.ofReal_mul hrOut_nn]; congr 1; ring
                      rw [add_assoc, hm, ← ENNReal.ofReal_add (by linarith) (by linarith)]
                      congr 2; ring
            calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                    (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                    gcongr with r _; exact hper r
              _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
      _ = (∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂μ_h)
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
            lintegral_mul_const _ hm_lip
      _ ≤ ENNReal.ofReal M_lip
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by gcongr
      _ = ENNReal.ofReal (M_lip * rOut) * (N : ℝ≥0∞)
            + ENNReal.ofReal (M_lip * (11 * rOut + 1)) := by
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]

private theorem pointwise_frame_bounds_i (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u adaptTime L_cap S_good L_good T_good : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ)
    (hLcap : 0 < L_cap) (hL0 : 0 ≤ L_good)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (p : UnifiedSpace H R) (T : Time)
    (hgood_sync : ∀ n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    let fSpan := ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
    let bInd := fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p
    let bTgt2 := fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
    let tTgt2 := fun n => Set.indicator {q | L_cap < (unifiedWorld dep q).target n}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
    w.accruedFrames (w.syncCost plays) T
        ≤ ENNReal.ofReal S_good * fSpan
          + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames bInd T
          + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * w.accruedFrames tTgt2 T
      ∧ w.accruedFrames (w.latencyCost plays) T
        ≤ ENNReal.ofReal L_good * fSpan
          + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
          + ENNReal.ofReal L * w.accruedFrames bInd T
          + ENNReal.ofReal (L / L_cap ^ 2) * w.accruedFrames tTgt2 T
      ∧ w.accruedFrames (w.trackingCost plays) T
        ≤ ENNReal.ofReal T_good * fSpan
          + ENNReal.ofReal (2 * L ^ 2) * w.accruedFrames bInd T
          + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * w.accruedFrames tTgt2 T
          + ENNReal.ofReal 2 * w.accruedFrames bTgt2 T := by
  intro w plays L fSpan bInd bTgt2 tTgt2
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hLcap2_pos : 0 < L_cap ^ 2 := sq_pos_of_pos hLcap
  have hsplit_one : ∀ n : ℕ, ¬ (¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap) →
      (1 : ℝ≥0∞) ≤ bInd n + ENNReal.ofReal (1 / L_cap ^ 2) * tTgt2 n := fun n hnot => by
    by_cases hB : B_nt n (splitTargetEquiv p).2
    · have hb : bInd n = 1 := Set.indicator_of_mem hB _
      rw [hb]; exact le_add_right le_rfl
    · have hgt : L_cap < w.target n := lt_of_not_ge fun hle => hnot ⟨hB, hle⟩
      have ht : tTgt2 n = ENNReal.ofReal ((w.target n) ^ 2) := Set.indicator_of_mem hgt _
      have hge1 : (1 : ℝ≥0∞)
          ≤ ENNReal.ofReal (1 / L_cap ^ 2) * ENNReal.ofReal ((w.target n) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by
          rw [one_div_mul_eq_div, one_le_div hLcap2_pos]; nlinarith)
      rw [ht]; exact hge1.trans (le_add_left le_rfl)
  have hsplit_t2 : ∀ n : ℕ, ¬ (¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap) →
      ENNReal.ofReal ((w.target n) ^ 2) ≤ bTgt2 n + tTgt2 n := fun n hnot => by
    by_cases hB : B_nt n (splitTargetEquiv p).2
    · have hb : bTgt2 n = ENNReal.ofReal ((w.target n) ^ 2) := Set.indicator_of_mem hB _
      rw [hb]; exact le_add_right le_rfl
    · have hgt : L_cap < w.target n := lt_of_not_ge fun hle => hnot ⟨hB, hle⟩
      have ht : tTgt2 n = ENNReal.ofReal ((w.target n) ^ 2) := Set.indicator_of_mem hgt _
      rw [ht]; exact le_add_left le_rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold World.accruedFrames
    calc ∑' n, (if w.source.capture n < T then
            w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, ((ENNReal.ofReal S_good * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal ((2 * L) ^ 2) * (if w.source.capture n < T then
              bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
            + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * (if w.source.capture n < T then
              tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
            tsum_le_tsum fun n => by
              split_ifs with hlt
              · by_cases hG : ¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap
                · have h1 := hgood_sync n hG.1 hG.2
                  exact (mul_le_mul_left h1 _).trans
                    ((le_add_right le_rfl).trans (le_add_right le_rfl))
                · have h1 := unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
                  have h2 := hsplit_one n hG
                  have hmul : ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (1 / L_cap ^ 2)
                      = ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) := by
                    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
                  have hpt : w.syncCost plays n
                      ≤ ENNReal.ofReal ((2 * L) ^ 2) * bInd n
                        + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * tTgt2 n := by
                    calc w.syncCost plays n ≤ ENNReal.ofReal ((2 * L) ^ 2) * 1 := by
                          simpa [mul_one] using h1
                      _ ≤ ENNReal.ofReal ((2 * L) ^ 2)
                            * (bInd n + ENNReal.ofReal (1 / L_cap ^ 2) * tTgt2 n) :=
                          mul_le_mul_right h2 _
                      _ = _ := by rw [mul_add, ← mul_assoc, hmul]
                  calc w.syncCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal ((2 * L) ^ 2) * bInd n
                          + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * tTgt2 n)
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                          mul_le_mul_left hpt _
                    _ = ENNReal.ofReal ((2 * L) ^ 2)
                          * (bInd n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n))
                        + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2)
                          * (tTgt2 n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [add_mul, mul_assoc, mul_assoc]
                    _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl
              · simp
      _ = ENNReal.ofReal S_good * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal ((2 * L) ^ 2) * (∑' n, if w.source.capture n < T then
              bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * (∑' n, if w.source.capture n < T then
              tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
              ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
  · unfold World.accruedFrames
    calc ∑' n, (if w.source.capture n < T then
            w.latencyCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, (((ENNReal.ofReal L_good * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (if w.source.capture n < T then ENNReal.ofReal (w.target n)
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
            + ENNReal.ofReal L * (if w.source.capture n < T then
              bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
            + ENNReal.ofReal (L / L_cap ^ 2) * (if w.source.capture n < T then
              tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
            tsum_le_tsum fun n => by
              split_ifs with hlt
              · by_cases hG : ¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap
                · have h1 := hgood_lat n hG.1 hG.2
                  have hpos : 0 ≤ w.target n :=
                    (PathSample.targetLatencyAt_pos (extractHyper p.1) (w.source.capture n)).le
                  rw [ENNReal.ofReal_add hL0 hpos] at h1
                  have h2 : w.latencyCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ ENNReal.ofReal L_good
                          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                        + ENNReal.ofReal (w.target n)
                          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                    rw [← add_mul]; gcongr
                  exact h2.trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
                · have h1 := unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n
                  have h2 := hsplit_one n hG
                  have hmul : ENNReal.ofReal L * ENNReal.ofReal (1 / L_cap ^ 2)
                      = ENNReal.ofReal (L / L_cap ^ 2) := by
                    rw [← ENNReal.ofReal_mul hL_pos.le, mul_one_div]
                  have hpt : w.latencyCost plays n
                      ≤ ENNReal.ofReal L * bInd n + ENNReal.ofReal (L / L_cap ^ 2) * tTgt2 n := by
                    calc w.latencyCost plays n ≤ ENNReal.ofReal L * 1 := by
                          simpa [mul_one] using h1
                      _ ≤ ENNReal.ofReal L * (bInd n + ENNReal.ofReal (1 / L_cap ^ 2) * tTgt2 n) :=
                          mul_le_mul_right h2 _
                      _ = _ := by rw [mul_add, ← mul_assoc, hmul]
                  calc w.latencyCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal L * bInd n + ENNReal.ofReal (L / L_cap ^ 2) * tTgt2 n)
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                          mul_le_mul_left hpt _
                    _ = ENNReal.ofReal L
                          * (bInd n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n))
                        + ENNReal.ofReal (L / L_cap ^ 2)
                          * (tTgt2 n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [add_mul, mul_assoc, mul_assoc]
                    _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl
              · simp
      _ = ENNReal.ofReal L_good * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + (∑' n, if w.source.capture n < T then ENNReal.ofReal (w.target n)
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
              bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal (L / L_cap ^ 2) * (∑' n, if w.source.capture n < T then
              tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            rw [tsum_add, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
              ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
  · unfold World.accruedFrames
    calc ∑' n, (if w.source.capture n < T then
            w.trackingCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        ≤ ∑' n, (((ENNReal.ofReal T_good * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
              bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
            + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * (if w.source.capture n < T then
              tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
            + ENNReal.ofReal 2 * (if w.source.capture n < T then
              bTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
            tsum_le_tsum fun n => by
              split_ifs with hlt
              · by_cases hG : ¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap
                · have h1 := hgood_trk n hG.1 hG.2
                  exact (mul_le_mul_left h1 _).trans
                    (((le_add_right le_rfl).trans (le_add_right le_rfl)).trans
                      (le_add_right le_rfl))
                · have h1 := unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow p n
                  have h2 := hsplit_one n hG
                  have h3 := hsplit_t2 n hG
                  have hmul : ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (1 / L_cap ^ 2)
                      = ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2) := by
                    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
                  have hpt : w.trackingCost plays n
                      ≤ ENNReal.ofReal (2 * L ^ 2) * bInd n
                        + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * tTgt2 n
                        + ENNReal.ofReal 2 * bTgt2 n := by
                    calc w.trackingCost plays n
                        ≤ ENNReal.ofReal (2 * L ^ 2) * 1
                            + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
                          simpa [mul_one] using h1
                      _ ≤ ENNReal.ofReal (2 * L ^ 2)
                              * (bInd n + ENNReal.ofReal (1 / L_cap ^ 2) * tTgt2 n)
                            + ENNReal.ofReal 2 * (bTgt2 n + tTgt2 n) :=
                          add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h3 _)
                      _ = ENNReal.ofReal (2 * L ^ 2) * bInd n
                            + (ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2) + ENNReal.ofReal 2) * tTgt2 n
                            + ENNReal.ofReal 2 * bTgt2 n := by
                          rw [mul_add, mul_add, ← mul_assoc, hmul]; ring
                      _ = _ := by
                          rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
                  calc w.trackingCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal (2 * L ^ 2) * bInd n
                          + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * tTgt2 n
                          + ENNReal.ofReal 2 * bTgt2 n)
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                          mul_le_mul_left hpt _
                    _ = ENNReal.ofReal (2 * L ^ 2)
                          * (bInd n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n))
                        + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2)
                          * (tTgt2 n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n))
                        + ENNReal.ofReal 2
                          * (bTgt2 n * ENNReal.ofReal
                              (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
                    _ ≤ _ := add_le_add (add_le_add (le_add_left le_rfl) le_rfl) le_rfl
              · simp
      _ = ENNReal.ofReal T_good * (∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
              bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * (∑' n, if w.source.capture n < T then
              tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
              bTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
            rw [tsum_add, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
              ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T

private theorem badEnv_longRun_le_i (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  set f : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p) T
    ∂(μ_h.prod dynMeasure)
  have hmono : Monotone f := fun _ _ h => lintegral_mono fun _ => World.accruedFrames_monotone _ _ h
  refine longRun_le_of_nat_bound hmono
    (C := ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad
      + 2 * Real.exp maxClockLogRate * p_bad / dep.rate))
    ENNReal.ofReal_ne_top fun N => ?_
  refine (badEnv_span_lintegral_prod_le_i dep hmB hp0 hbad (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast, mul_add,
    ENNReal.ofReal_one, mul_one, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem badEnv_tgt2_longRun_le_i (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2}
            (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad * unifiedTargetPowMoment 2) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  have hM2_pos : 0 < unifiedTargetPowMoment 2 := unifiedTargetPowMoment_pos 2
  obtain ⟨μ_nth, _, hmap⟩ := hind
  have hmp := measurePreserving_splitTargetEquiv_prod hmap
  have hBp : ∀ n, (μ_nth.prod dynMeasure) {q | B_nt n q} ≤ ENNReal.ofReal p_bad := fun n => by
    have heq : (μ_h.prod dynMeasure) {p | B_nt n (splitTargetEquiv p).2}
        = (μ_nth.prod dynMeasure) {q | B_nt n q} := by
      have hpre : {p : UnifiedSpace H R | B_nt n (splitTargetEquiv p).2}
          = splitTargetEquiv ⁻¹' (Set.univ ×ˢ {q | B_nt n q}) := by ext p; simp
      rw [hpre, hmp.measure_preimage (MeasurableSet.univ.prod (hmB n)).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul]
    rw [← heq]; exact hbad n
  set f : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2}
        (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
    ∂(μ_h.prod dynMeasure)
  have hmono : Monotone f := fun _ _ h => lintegral_mono fun _ => World.accruedFrames_monotone _ _ h
  refine longRun_le_of_nat_bound hmono
    (C := ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad * unifiedTargetPowMoment 2
      * (1 + Real.exp maxClockLogRate / dep.rate)))
    ENNReal.ofReal_ne_top fun N => ?_
  have h1 := unifiedWorld_accruedFrames_target_sq_badEnv_prod_le dep hmap
    (fun n => {q | B_nt n q}) hmB hp0 hBp ((N : ℝ) + 1) (by positivity)
  have h1' : f ((N : ℝ) + 1) ≤ ENNReal.ofReal (unifiedTargetPowMoment 2
      * Real.exp (2 * maxClockLogRate) * p_bad
      * ((N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate)) := by
    have heq_set : ∀ n, splitTargetEquiv ⁻¹' (Set.univ ×ˢ {q : NonTargetSpace H R | B_nt n q})
        = {q : UnifiedSpace H R | B_nt n (splitTargetEquiv q).2} := fun n => by ext p; simp
    simpa only [f, heq_set] using h1
  refine h1'.trans_eq ?_
  rw [show unifiedTargetPowMoment 2 * Real.exp (2 * maxClockLogRate) * p_bad
        * ((N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate)
      = Real.exp (2 * maxClockLogRate) * p_bad * unifiedTargetPowMoment 2 * (N : ℝ)
        + Real.exp (2 * maxClockLogRate) * p_bad * unifiedTargetPowMoment 2
          * (1 + Real.exp maxClockLogRate / dep.rate) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private theorem tail_tgt2_longRun_le_i (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h) {L_cap lam : ℝ} (hLcap : 0 < L_cap) (hlam : 0 < lam) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | L_cap < (unifiedWorld dep q).target n}
            (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (targetSqTailMoment L_cap lam) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  have htail_pos : 0 < targetSqTailMoment L_cap lam := targetSqTailMoment_pos hLcap
  set f : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => Set.indicator {q | L_cap < (unifiedWorld dep q).target n}
        (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
    ∂(μ_h.prod dynMeasure)
  have hmono : Monotone f := fun _ _ h => lintegral_mono fun _ => World.accruedFrames_monotone _ _ h
  refine longRun_le_of_nat_bound hmono
    (C := ENNReal.ofReal (targetSqTailMoment L_cap lam * (1 + Real.exp maxClockLogRate / dep.rate)))
    ENNReal.ofReal_ne_top fun N => ?_
  have h1 := unifiedWorld_accruedFrames_target_sq_tail_prod_le dep hind hLcap hlam.le ((N : ℝ) + 1)
  refine h1.trans_eq ?_
  rw [show targetSqTailMoment L_cap lam * ((N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate)
      = targetSqTailMoment L_cap lam * (N : ℝ)
        + targetSqTailMoment L_cap lam * (1 + Real.exp maxClockLogRate / dep.rate) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul htail_pos.le,
    ENNReal.ofReal_natCast]

private theorem tgt1_longRun_le_i (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (unifiedTargetPowMoment 1) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  have hs0_nn : 0 ≤ Real.exp maxClockLogRate / dep.rate := by positivity
  set f : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
    ∂(μ_h.prod dynMeasure)
  have hmono : Monotone f := fun _ _ h => lintegral_mono fun _ => World.accruedFrames_monotone _ _ h
  refine longRun_le_of_nat_bound hmono
    (C := ENNReal.ofReal (unifiedTargetPowMoment 1)
      * ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
  have h1 := unifiedWorld_accruedFrames_target_pow_lintegral_prod_le dep hind 1 ((N : ℝ) + 1)
  simp only [pow_one] at h1
  refine h1.trans_eq ?_
  rw [show (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
      = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) by ring,
    ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, mul_add]

/-- **Linear-tail zero-floor gap-window cost ceiling under ANY target-base-independent measure
`μ_h.prod dynMeasure`:** for any non-target-base bad-environment event `B_nt` of uniform probability
`≤ p_bad` and target cap `L_cap > 0` (`lam > 0`), `unifiedSolution`'s average expected cost is at
most `unifiedIndepGapWindowCeiling`. -/
theorem unifiedSolution_avgExpectedCost_le_indepGapWindow_prod [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h)
    {L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hLcap : 0 < L_cap) (hlam : 0 < lam)
    (hM0 : 0 ≤ M_lip) (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hdisc0 : 0 ≤ lamDisc)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂μ_h
      ≤ ENNReal.ofReal M_lip)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        (μ_h.prod dynMeasure) (unifiedWorld dep) lookahead c
      ≤ unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set P := μ_h.prod dynMeasure
  have : IsProbabilityMeasure P := inferInstance
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  set e2 := Real.exp (2 * maxClockLogRate)
  set s0 := Real.exp maxClockLogRate / dep.rate
  set Cgap : ℝ := 2 + rOut * (2 * L + 2 * s0)
  set tailM := targetSqTailMoment L_cap lam
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrp : 0 < dep.rate := dep.rate_pos
  have hrOut_nn : 0 ≤ rOut := by positivity
  have hs0_nn : 0 ≤ s0 := by positivity
  have hCgap_nn : 0 ≤ Cgap := by positivity
  have he2_pos : 0 < e2 := Real.exp_pos _
  have htail_pos : 0 < tailM := targetSqTailMoment_pos hLcap
  have hM2_pos : 0 < unifiedTargetPowMoment 2 := unifiedTargetPowMoment_pos 2
  -- Define the `longRun` terms.
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + s0)
  set bInd : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p
  set bTgt2 : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | B_nt n (splitTargetEquiv q).2}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
  set tTgt2 : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | L_cap < (unifiedWorld dep q).target n}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
  set fBad : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => bInd n p) T ∂P
  set fBT2 : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => bTgt2 n p) T ∂P
  set fTT2 : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => tTgt2 n p) T ∂P
  set fTgt1 : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames
    (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T ∂P
  set fPace : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T ∂P
  set fLipOut : Time → ℝ≥0∞ := fun T => ∫⁻ p,
    ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
      * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂P
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T ∂P
  set fGap : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T ∂P
  set fDisc : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂P
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + s0)) ENNReal.ofReal_ne_top fun N => ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, one_mul]
  have hbad_lr : longRun fBad ≤ ENNReal.ofReal (e2 * p_bad) :=
    badEnv_longRun_le_i dep hmB hp0 hbad
  have hbt2_lr : longRun fBT2 ≤ ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2) :=
    badEnv_tgt2_longRun_le_i dep hind hmB hp0 hbad
  have htt2_lr : longRun fTT2 ≤ ENNReal.ofReal tailM :=
    tail_tgt2_longRun_le_i dep hind hLcap hlam
  have htgt1_lr : longRun fTgt1 ≤ ENNReal.ofReal (unifiedTargetPowMoment 1) :=
    tgt1_longRun_le_i dep hind
  have hlip_lr : longRun fLipOut ≤ ENNReal.ofReal (M_lip * rOut) :=
    lipOut_longRun_le_i dep hM0 hlip
  -- Coefficients for linear combination of the 11 terms.
  set B_span : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal S_good
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L_good
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good
  set B_bad : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B_tt2 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal (L / L_cap ^ 2)
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2)
  set B_bt2 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B_tgt1 : ℝ≥0∞ := (c.latency : ℝ≥0∞)
  set B_pace : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
    * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
  set B_lip : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
    * ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
  set B_mute : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal e2
  set B_gap : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal Cgap
  set B_disc : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
    + (c.discontinuities : ℝ≥0∞)
  set B_const : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
  have hB_span_top : B_span ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB_bad_top : B_bad ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB_tt2_top : B_tt2 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB_bt2_top : B_bt2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_tgt1_top : B_tgt1 ≠ ⊤ := ENNReal.coe_ne_top
  have hB_pace_top : B_pace ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_lip_top : B_lip ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_mute_top : B_mute ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_gap_top : B_gap ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_disc_top : B_disc ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hB_const_top : B_const ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  -- Horizon-`T` integrated bound.
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂P
      ≤ B_span * fSpan T + B_bad * fBad T + B_tt2 * fTT2 T + B_bt2 * fBT2 T + B_tgt1 * fTgt1 T
        + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
        + B_gap * fGap T + B_disc * fDisc T + B_const := by
    intro T _hT_nn
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
        ≤ B_span * fSpan T
          + B_bad * (unifiedWorld dep p).accruedFrames (fun n => bInd n p) T
          + B_tt2 * (unifiedWorld dep p).accruedFrames (fun n => tTgt2 n p) T
          + B_bt2 * (unifiedWorld dep p).accruedFrames (fun n => bTgt2 n p) T
          + B_tgt1 * (unifiedWorld dep p).accruedFrames
              (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
          + B_pace * (unifiedWorld dep p).accruedOutputs
              (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
          + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
              * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
          + B_mute * (unifiedWorld dep p).accruedOutputs
              (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T
          + B_gap * (unifiedWorld dep p).accruedOutputs
              (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T
          + B_disc * (unifiedWorld dep p).accruedOutputs
              (fun r k => (discontinuityAt
                (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          + B_const := fun p => by
      set w := unifiedWorld dep p
      set plays := σ.plays w lookahead
      obtain ⟨hsync, hlat, htrk⟩ := pointwise_frame_bounds_i dep lookahead c ha ermWindow hLcap
        hL0 p T (hgood_sync p) (hgood_lat p) (hgood_trk p)
      have hrough : w.accruedOutputs (w.roughnessCost plays) T
          ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * w.accruedOutputs (paceChangeSq plays) T
            + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
              * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + ENNReal.ofReal (unifiedJumpRoughCap dep u)
              * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1) := by
        have h1 := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
          (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
          (fun r k x y hx hy => by
            have hst := unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
              lookahead r hx hy
            obtain ⟨ha', hb'⟩ := abs_le.mp hst
            exact ⟨by linarith, by linarith⟩)
          (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
        refine h1.trans_eq ?_
        congr 2; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
      have hmiss := unifiedSolution_accruedOutputs_missed_le_of_gaps dep lookahead c hu0 hu1
        ha.le ermWindow p T
      unfold World.accruedCost
      calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
          ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good * fSpan T
                + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames (fun n => bInd n p) T
                + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * w.accruedFrames (fun n => tTgt2 n p) T)
            + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good * fSpan T
                + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
                + ENNReal.ofReal L * w.accruedFrames (fun n => bInd n p) T
                + ENNReal.ofReal (L / L_cap ^ 2) * w.accruedFrames (fun n => tTgt2 n p) T)
            + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal T_good * fSpan T
                + ENNReal.ofReal (2 * L ^ 2) * w.accruedFrames (fun n => bInd n p) T
                + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2)
                  * w.accruedFrames (fun n => tTgt2 n p) T
                + ENNReal.ofReal 2 * w.accruedFrames (fun n => bTgt2 n p) T)
            + (c.roughness : ℝ≥0∞)
                * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                    * w.accruedOutputs (paceChangeSq plays) T
                  + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                    * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                      * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
                  + ENNReal.ofReal (unifiedJumpRoughCap dep u)
                    * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1))
            + (c.missed : ℝ≥0∞)
                * (ENNReal.ofReal e2
                    * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                  + ENNReal.ofReal Cgap * w.accruedOutputs (fun r k => resumeGapAt (plays r) k) T)
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T := by gcongr
        _ = _ := by
            dsimp only [B_span, B_bad, B_tt2, B_bt2, B_tgt1, B_pace, B_lip, B_mute, B_gap,
              B_disc, B_const]
            ring
    obtain ⟨hm_pace, hm_mute, hm_gap, hm_disc, hm_lip⟩ :=
      measurable_outputs_terms_i dep lookahead c u adaptTime ermWindow T
    have hm_pre : ∀ n, MeasurableSet {q : UnifiedSpace H R | B_nt n (splitTargetEquiv q).2} :=
      fun n => (hmB n).preimage (measurable_snd.comp splitTargetEquiv.measurable)
    have hm_bad := measurable_accruedFrames_of_meas dep
      (fun n => (measurable_const (a := (1 : ℝ≥0∞))).indicator (hm_pre n)) T
    have hm_tt2 := measurable_accruedFrames_of_meas dep
      (fun n => (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.indicator
        (measurableSet_lt (measurable_const (a := L_cap))
          ((unifiedWorld_measurableWorld dep).target n))) T
    have hm_bt2 := measurable_accruedFrames_of_meas dep
      (fun n => (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.indicator
        (hm_pre n)) T
    have hm_tgt1 := measurable_accruedFrames_of_meas dep
      (fun n => ((unifiedWorld_measurableWorld dep).target n).ennreal_ofReal) T
    calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂P
        ≤ ∫⁻ p, (B_span * fSpan T
            + B_bad * (unifiedWorld dep p).accruedFrames (fun n => bInd n p) T
            + B_tt2 * (unifiedWorld dep p).accruedFrames (fun n => tTgt2 n p) T
            + B_bt2 * (unifiedWorld dep p).accruedFrames (fun n => bTgt2 n p) T
            + B_tgt1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
            + B_pace * (unifiedWorld dep p).accruedOutputs
                (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
            + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B_mute * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T
            + B_gap * (unifiedWorld dep p).accruedOutputs
                (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T
            + B_disc * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt
                  (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + B_const) ∂P := lintegral_mono hpt
      _ = B_span * fSpan T + B_bad * fBad T + B_tt2 * fTT2 T + B_bt2 * fBT2 T + B_tgt1 * fTgt1 T
            + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
            + B_gap * fGap T + B_disc * fDisc T + B_const := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_right _ (hm_disc.const_mul B_disc),
              lintegral_add_right _ (hm_gap.const_mul B_gap),
              lintegral_add_right _ (hm_mute.const_mul B_mute),
              lintegral_add_right _ (hm_lip.const_mul B_lip),
              lintegral_add_right _ (hm_pace.const_mul B_pace),
              lintegral_add_right _ (hm_tgt1.const_mul B_tgt1),
              lintegral_add_right _ (hm_bt2.const_mul B_bt2),
              lintegral_add_right _ (hm_tt2.const_mul B_tt2),
              lintegral_add_right _ (hm_bad.const_mul B_bad),
              lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hB_bad_top, lintegral_const_mul' _ _ hB_tt2_top,
              lintegral_const_mul' _ _ hB_bt2_top, lintegral_const_mul' _ _ hB_tgt1_top,
              lintegral_const_mul' _ _ hB_pace_top, lintegral_const_mul' _ _ hB_lip_top,
              lintegral_const_mul' _ _ hB_mute_top, lintegral_const_mul' _ _ hB_gap_top,
              lintegral_const_mul' _ _ hB_disc_top]
  have hconst_zero : longRun (fun _ => B_const) = 0 :=
    le_antisymm
      (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB_const_top fun _ => by simp) zero_le
  have havg_le : σ.avgExpectedCost P (unifiedWorld dep) lookahead c
      ≤ longRun (fun T => B_span * fSpan T + B_bad * fBad T + B_tt2 * fTT2 T + B_bt2 * fBT2 T
          + B_tgt1 * fTgt1 T + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
          + B_gap * fGap T + B_disc * fDisc T + B_const) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  have hsplit_lr : longRun (fun T => B_span * fSpan T + B_bad * fBad T + B_tt2 * fTT2 T
          + B_bt2 * fBT2 T + B_tgt1 * fTgt1 T + B_pace * fPace T + B_lip * fLipOut T
          + B_mute * fMute T + B_gap * fGap T + B_disc * fDisc T + B_const)
      ≤ longRun (fun T => B_span * fSpan T) + longRun (fun T => B_bad * fBad T)
        + longRun (fun T => B_tt2 * fTT2 T) + longRun (fun T => B_bt2 * fBT2 T)
        + longRun (fun T => B_tgt1 * fTgt1 T) + longRun (fun T => B_pace * fPace T)
        + longRun (fun T => B_lip * fLipOut T) + longRun (fun T => B_mute * fMute T)
        + longRun (fun T => B_gap * fGap T) + longRun (fun T => B_disc * fDisc T)
        + longRun (fun _ => B_const) := by
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact longRun_add_le _ _
  have hlip_prod : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
        * ENNReal.ofReal (M_lip * rOut)
      = ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [rOut]
    rw [show 12 * maxClockLogRate = 11 * maxClockLogRate + maxClockLogRate by ring, Real.exp_add]
    field_simp [hrp.ne']
  have hjump_nn : 0 ≤ unifiedJumpRoughCap dep u := unifiedJumpRoughCap_nonneg dep u
  calc σ.avgExpectedCost P (unifiedWorld dep) lookahead c
      ≤ _ := havg_le.trans hsplit_lr
    _ ≤ B_span * longRun fSpan + B_bad * longRun fBad + B_tt2 * longRun fTT2
          + B_bt2 * longRun fBT2 + B_tgt1 * longRun fTgt1 + B_pace * longRun fPace
          + B_lip * longRun fLipOut + B_mute * longRun fMute + B_gap * longRun fGap
          + B_disc * longRun fDisc + 0 := by
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB_span_top fSpan
          · exact longRun_const_mul_le hB_bad_top fBad
          · exact longRun_const_mul_le hB_tt2_top fTT2
          · exact longRun_const_mul_le hB_bt2_top fBT2
          · exact longRun_const_mul_le hB_tgt1_top fTgt1
          · exact longRun_const_mul_le hB_pace_top fPace
          · exact longRun_const_mul_le hB_lip_top fLipOut
          · exact longRun_const_mul_le hB_mute_top fMute
          · exact longRun_const_mul_le hB_gap_top fGap
          · exact longRun_const_mul_le hB_disc_top fDisc
    _ ≤ B_span * 1 + B_bad * ENNReal.ofReal (e2 * p_bad) + B_tt2 * ENNReal.ofReal tailM
          + B_bt2 * ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2)
          + B_tgt1 * ENNReal.ofReal (unifiedTargetPowMoment 1)
          + B_pace * ENNReal.ofReal P_rate + B_lip * ENNReal.ofReal (M_lip * rOut)
          + B_mute * ENNReal.ofReal (μ * rOut) + B_gap * ENNReal.ofReal lamGap
          + B_disc * ENNReal.ofReal lamDisc + 0 := by gcongr
    _ = unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc := by
          unfold unifiedIndepGapWindowCeiling
          dsimp only [B_span, B_bad, B_tt2, B_bt2, B_tgt1, B_pace, B_lip, B_mute, B_gap, B_disc,
            L, rOut, e2, Cgap, s0, tailM]
          rw [mul_one, add_zero]
          have hM1_nn : 0 ≤ unifiedTargetPowMoment 1 := (unifiedTargetPowMoment_pos 1).le
          have hM2_nn : 0 ≤ unifiedTargetPowMoment 2 := (unifiedTargetPowMoment_pos 2).le
          have htail_nn : 0 ≤ tailM := (targetSqTailMoment_pos hLcap).le
          have hS : ENNReal.ofReal S_good
                + ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (e2 * p_bad)
                + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * ENNReal.ofReal tailM
              = ENNReal.ofReal (S_good + (e2 * p_bad + tailM / L_cap ^ 2) * (2 * L) ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add hS0 (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          have hLa : ENNReal.ofReal L_good + ENNReal.ofReal (unifiedTargetPowMoment 1)
                + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad)
                + ENNReal.ofReal (L / L_cap ^ 2) * ENNReal.ofReal tailM
              = ENNReal.ofReal (L_good + unifiedTargetPowMoment 1
                + (e2 * p_bad + tailM / L_cap ^ 2) * L) := by
            rw [← ENNReal.ofReal_mul hL_pos.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add hL0 hM1_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          have hTr : ENNReal.ofReal T_good
                + ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (e2 * p_bad)
                + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * ENNReal.ofReal tailM
                + ENNReal.ofReal 2 * ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2)
              = ENNReal.ofReal (T_good + (e2 * p_bad + tailM / L_cap ^ 2) * (2 * L ^ 2)
                + 2 * (e2 * p_bad * unifiedTargetPowMoment 2 + tailM)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add hT0 (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          have hRo : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                  * ENNReal.ofReal P_rate
                + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                  * ENNReal.ofReal (M_lip * rOut)
                + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc
              = ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
                + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip
                + unifiedJumpRoughCap dep u * lamDisc) := by
            rw [hlip_prod, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hjump_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hMi : ENNReal.ofReal e2 * ENNReal.ofReal (μ * rOut)
                + ENNReal.ofReal Cgap * ENNReal.ofReal lamGap
              = ENNReal.ofReal (e2 * μ * rOut + Cgap * lamGap) := by
            rw [← ENNReal.ofReal_mul he2_pos.le, ← ENNReal.ofReal_mul hCgap_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          calc _ = (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good
                      + ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (e2 * p_bad)
                      + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * ENNReal.ofReal tailM)
                  + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good
                      + ENNReal.ofReal (unifiedTargetPowMoment 1)
                      + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad)
                      + ENNReal.ofReal (L / L_cap ^ 2) * ENNReal.ofReal tailM)
                  + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal T_good
                      + ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (e2 * p_bad)
                      + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * ENNReal.ofReal tailM
                      + ENNReal.ofReal 2 * ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2))
                  + (c.roughness : ℝ≥0∞)
                      * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                          * ENNReal.ofReal P_rate
                        + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                            / dep.rate)
                          * ENNReal.ofReal (M_lip * rOut)
                        + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc)
                  + (c.missed : ℝ≥0∞) * (ENNReal.ofReal e2 * ENNReal.ofReal (μ * rOut)
                      + ENNReal.ofReal Cgap * ENNReal.ofReal lamGap)
                  + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc := by ring
            _ = _ := by rw [hS, hLa, hTr, hRo, hMi]

/-- Specialization of `unifiedSolution_avgExpectedCost_le_indepGapWindow_prod` to any positive-mass
`TargetBaseIndependent` hyperparameter slice `E ⊆ HyperSpace H R` (including every static box!). -/
theorem unifiedSolution_avgExpectedCost_le_indepGapWindow_slice [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {E : Set (HyperSpace H R)} (hE : TargetBaseIndependent E) (hpos : 0 < hyperMeasure E)
    {L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hLcap : 0 < L_cap) (hlam : 0 < lam)
    (hM0 : 0 ≤ M_lip) (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hdisc0 : 0 ≤ lamDisc)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
        ∂(hyperSliceMeasure E) ≤ ENNReal.ofReal M_lip)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    (hbad : ∀ n, sliceMeasure E {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂(sliceMeasure E))
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂(sliceMeasure E))
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂(sliceMeasure E))
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂(sliceMeasure E))
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        (sliceMeasure E) (unifiedWorld dep) lookahead c
      ≤ unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc := by
  have : IsProbabilityMeasure (hyperSliceMeasure E) :=
    isProbabilityMeasure_hyperSliceMeasure hpos
  exact unifiedSolution_avgExpectedCost_le_indepGapWindow_prod dep lookahead c hu0 hu1 ha ermWindow
    (hasIndepTargetBase_hyperSliceMeasure hE hpos) hLcap hlam hM0 hS0 hL0 hT0 hp0 hP0 hμ0 hgap0
    hdisc0 hlip hmB hbad hgood_sync hgood_lat hgood_trk hpace hmute hgap hdisc

/-- Specialization of `unifiedSolution_avgExpectedCost_le_indepGapWindow_prod` to the full
hierarchical prior `unifiedMeasure`. -/
theorem unifiedSolution_avgExpectedCost_le_indepGapWindow [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {L_cap lam S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hLcap : 0 < L_cap) (hlam : 0 < lam)
    (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hdisc0 : 0 ≤ lamDisc)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    (hbad : ∀ n, unifiedMeasure {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam ((R : ℝ) / 10 ^ 10) S_good L_good T_good p_bad P_rate μ lamGap lamDisc :=
  unifiedSolution_avgExpectedCost_le_indepGapWindow_prod dep lookahead c hu0 hu1 ha ermWindow
    hasIndepTargetBase_hyperMeasure hLcap hlam (by positivity)
    hS0 hL0 hT0 hp0 hP0 hμ0 hgap0 hdisc0 (lintegral_maxDevWanderLipSq_le dep)
    hmB hbad hgood_sync hgood_lat hgood_trk hpace hmute hgap hdisc

/-! ## L2-Majorant Tracking Variant and Static-Box Specialization -/

/-- **General measurable-majorant frame-span `longRun` bound:**
if `G : ℕ → UnifiedSpace H R → ℝ≥0∞` is measurable with uniform expectation `∫⁻ p, G n p ∂P ≤ M`,
then `longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => G n p) T ∂P)`
`≤ exp (2 * maxClockLogRate) * M`. -/
theorem measMajorant_span_longRun_le (dep : Deployment H R)
    {P : Measure (UnifiedSpace H R)}
    {G : ℕ → UnifiedSpace H R → ℝ≥0∞} (hmG : ∀ n, Measurable (G n))
    {M_good : ℝ} (hM0 : 0 ≤ M_good)
    (hG_int : ∀ n, ∫⁻ p : UnifiedSpace H R, G n p ∂P ≤ ENNReal.ofReal M_good) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun n => G n p) T ∂P)
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * M_good) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  have hT_le : ∀ {T : Time}, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedFrames (fun n => G n p) T ∂P
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * M_good) * ENNReal.ofReal T
          + ENNReal.ofReal (2 * Real.exp maxClockLogRate * M_good / dep.rate) := by
    intro T hT
    set N : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ + 1
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames (fun n => G n p) T
          ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * G n p := by
      intro p
      unfold World.accruedFrames
      have hsupp : ∀ n : ℕ, n ∉ Finset.range N →
          (if (unifiedWorld dep p).source.capture n < T then
            G n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
          else 0) = 0 := fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        have hge : ¬ (unifiedWorld dep p).source.capture n < T := fun hlt => by
          have hbd := unifiedWorld_capture_lt_bound dep p hlt
          have hN : dep.rate * Real.exp maxClockLogRate * T ≤ (N : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        simp [hge]
      rw [tsum_eq_sum hsupp]
      refine Finset.sum_le_sum fun n _ => ?_
      have hdt : (unifiedWorld dep p).source.capture (n + 1) - (unifiedWorld dep p).source.capture n
          ≤ Real.exp maxClockLogRate / dep.rate := by
        have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
        have hc : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
        rw [hc, mul_one_div] at h; exact h
      split_ifs
      · rw [mul_comm (G n p)]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdt) _
      · exact zero_le
    calc ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => G n p) T ∂P
        ≤ ∫⁻ p, (∑ n ∈ Finset.range N,
            ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * G n p) ∂P :=
          lintegral_mono hpt
      _ = ∑ n ∈ Finset.range N,
            ∫⁻ p, ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * G n p ∂P :=
          lintegral_finsetSum _ fun n _ => measurable_const.mul (hmG n)
      _ = ∑ n ∈ Finset.range N,
            ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ∫⁻ p, G n p ∂P := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∑ _n ∈ Finset.range N,
            ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal M_good :=
          Finset.sum_le_sum fun n _ => mul_le_mul_right (hG_int n) _
      _ = (N : ℝ≥0∞)
            * (ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal M_good) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * M_good) * ENNReal.ofReal T
            + ENNReal.ofReal (2 * Real.exp maxClockLogRate * M_good / dep.rate) := by
          have hN_le : (N : ℝ) ≤ dep.rate * Real.exp maxClockLogRate * T + 2 := by
            have h1 := (Nat.ceil_lt_add_one (show 0 ≤ dep.rate * Real.exp maxClockLogRate * T by
              positivity)).le
            have h2 : (N : ℝ) = (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ) + 1 := by
              push_cast [N]; ring
            linarith
          have hexp2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
              = Real.exp (2 * maxClockLogRate) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul : (N : ℝ) * (Real.exp maxClockLogRate / dep.rate * M_good)
              ≤ (dep.rate * Real.exp maxClockLogRate * T + 2)
                * (Real.exp maxClockLogRate / dep.rate * M_good) :=
            mul_le_mul_of_nonneg_right hN_le (by positivity)
          have hsimp : (dep.rate * Real.exp maxClockLogRate * T + 2)
                * (Real.exp maxClockLogRate / dep.rate * M_good)
              = Real.exp (2 * maxClockLogRate) * M_good * T
                + 2 * Real.exp maxClockLogRate * M_good / dep.rate := by
            have hne : dep.rate ≠ 0 := hrp.ne'
            calc _ = (dep.rate * Real.exp maxClockLogRate * T)
                    * (Real.exp maxClockLogRate / dep.rate * M_good)
                  + 2 * (Real.exp maxClockLogRate / dep.rate * M_good) := by ring
              _ = (Real.exp maxClockLogRate * Real.exp maxClockLogRate) * M_good * T
                  + 2 * Real.exp maxClockLogRate * M_good / dep.rate := by field_simp [hne]
              _ = _ := by rw [hexp2]
          linarith
  set f : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedFrames (fun n => G n p) T ∂P
  have hmono : Monotone f := fun _ _ h => lintegral_mono fun _ => World.accruedFrames_monotone _ _ h
  refine longRun_le_of_nat_bound hmono
    (C := ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * M_good
      + 2 * Real.exp maxClockLogRate * M_good / dep.rate))
    ENNReal.ofReal_ne_top fun N => ?_
  refine (hT_le (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast, mul_add,
    ENNReal.ofReal_one, mul_one, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem pointwise_tracking_bound_l2 (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u adaptTime L_cap : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hLcap : 0 < L_cap)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    {G_trk : ℕ → UnifiedSpace H R → ℝ≥0∞}
    (p : UnifiedSpace H R) (T : Time)
    (hgood_trk : ∀ n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ G_trk n p) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    let bInd := fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p
    let bTgt2 := fun n => Set.indicator {q | B_nt n (splitTargetEquiv q).2}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
    let tTgt2 := fun n => Set.indicator {q | L_cap < (unifiedWorld dep q).target n}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
    w.accruedFrames (w.trackingCost plays) T
      ≤ w.accruedFrames (fun n => G_trk n p) T
        + ENNReal.ofReal (2 * L ^ 2) * w.accruedFrames bInd T
        + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * w.accruedFrames tTgt2 T
        + ENNReal.ofReal 2 * w.accruedFrames bTgt2 T := by
  intro w plays L bInd bTgt2 tTgt2
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hLcap2_pos : 0 < L_cap ^ 2 := sq_pos_of_pos hLcap
  have hsplit_one : ∀ n : ℕ, ¬ (¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap) →
      (1 : ℝ≥0∞) ≤ bInd n + ENNReal.ofReal (1 / L_cap ^ 2) * tTgt2 n := fun n hnot => by
    by_cases hB : B_nt n (splitTargetEquiv p).2
    · rw [show bInd n = 1 from Set.indicator_of_mem hB _]; exact le_add_right le_rfl
    · have hgt : L_cap < w.target n := lt_of_not_ge fun hle => hnot ⟨hB, hle⟩
      have ht : tTgt2 n = ENNReal.ofReal ((w.target n) ^ 2) := Set.indicator_of_mem hgt _
      have hge1 : (1 : ℝ≥0∞)
          ≤ ENNReal.ofReal (1 / L_cap ^ 2) * ENNReal.ofReal ((w.target n) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by
          rw [one_div_mul_eq_div, one_le_div hLcap2_pos]; nlinarith)
      rw [ht]; exact hge1.trans (le_add_left le_rfl)
  have hsplit_t2 : ∀ n : ℕ, ¬ (¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap) →
      ENNReal.ofReal ((w.target n) ^ 2) ≤ bTgt2 n + tTgt2 n := fun n hnot => by
    by_cases hB : B_nt n (splitTargetEquiv p).2
    · rw [show bTgt2 n = ENNReal.ofReal ((w.target n) ^ 2) from Set.indicator_of_mem hB _]
      exact le_add_right le_rfl
    · have hgt : L_cap < w.target n := lt_of_not_ge fun hle => hnot ⟨hB, hle⟩
      rw [show tTgt2 n = ENNReal.ofReal ((w.target n) ^ 2) from Set.indicator_of_mem hgt _]
      exact le_add_left le_rfl
  unfold World.accruedFrames
  calc ∑' n, (if w.source.capture n < T then
          w.trackingCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
        else 0)
      ≤ ∑' n, ((if w.source.capture n < T then
            G_trk n p * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
            bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * (if w.source.capture n < T then
            tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal 2 * (if w.source.capture n < T then
            bTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) := by
          refine tsum_le_tsum fun n => ?_
          split_ifs with hlt
          · by_cases hgd : ¬ B_nt n (splitTargetEquiv p).2 ∧ w.target n ≤ L_cap
            · exact (mul_le_mul_left (hgood_trk n hgd.1 hgd.2) _).trans
                (le_add_right (le_add_right (le_add_right le_rfl)))
            · have h1 := unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow p n
              have h2 := hsplit_one n hgd
              have h3 := hsplit_t2 n hgd
              have hmul : ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (1 / L_cap ^ 2)
                  = ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              have hpt : w.trackingCost plays n
                  ≤ ENNReal.ofReal (2 * L ^ 2) * bInd n
                    + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * tTgt2 n
                    + ENNReal.ofReal 2 * bTgt2 n := by
                calc w.trackingCost plays n
                    ≤ ENNReal.ofReal (2 * L ^ 2) * 1
                        + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
                      simpa only [mul_one] using h1
                  _ ≤ ENNReal.ofReal (2 * L ^ 2)
                          * (bInd n + ENNReal.ofReal (1 / L_cap ^ 2) * tTgt2 n)
                        + ENNReal.ofReal 2 * (bTgt2 n + tTgt2 n) :=
                      add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h3 _)
                  _ = ENNReal.ofReal (2 * L ^ 2) * bInd n
                        + (ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2) + ENNReal.ofReal 2) * tTgt2 n
                        + ENNReal.ofReal 2 * bTgt2 n := by
                      rw [mul_add, mul_add, ← mul_assoc, hmul]; ring
                  _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
              calc w.trackingCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                  ≤ (ENNReal.ofReal (2 * L ^ 2) * bInd n
                      + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * tTgt2 n
                      + ENNReal.ofReal 2 * bTgt2 n)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                      mul_le_mul_left hpt _
                _ = ENNReal.ofReal (2 * L ^ 2)
                      * (bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n))
                    + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2)
                      * (tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n))
                    + ENNReal.ofReal 2
                      * (bTgt2 n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)) :=
                      by rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
                _ ≤ _ := add_le_add (add_le_add (le_add_left le_rfl) le_rfl) le_rfl
          · simp
    _ = (∑' n, if w.source.capture n < T then
            G_trk n p * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
            bInd n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * (∑' n, if w.source.capture n < T then
            tTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
            bTgt2 n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
          rw [tsum_add, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]

/-- **L2-majorant linear-tail gap-window cost ceiling on `μ_h.prod dynMeasure`:**
accepts a measurable tracking-cost majorant `G_trk` on the good event with uniform expected value
`≤ T_good` (e.g., from `condMeasure_devReport_median_sq_le`), producing
`unifiedIndepGapWindowCeiling` with `exp (2 * maxClockLogRate) * T_good` in the `T_good` slot! -/
theorem unifiedSolution_avgExpectedCost_le_indepGapWindow_prod_l2 [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h)
    {L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hLcap : 0 < L_cap) (hlam : 0 < lam)
    (hM0 : 0 ≤ M_lip) (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hdisc0 : 0 ≤ lamDisc)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂μ_h
      ≤ ENNReal.ofReal M_lip)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | B_nt n (splitTargetEquiv p).2} ≤ ENNReal.ofReal p_bad)
    {G_trk : ℕ → UnifiedSpace H R → ℝ≥0∞} (hmG : ∀ n, Measurable (G_trk n))
    (hG_int : ∀ n, ∫⁻ p : UnifiedSpace H R, G_trk n p ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal T_good)
    (hgood_sync : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ G_trk n p)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        (μ_h.prod dynMeasure) (unifiedWorld dep) lookahead c
      ≤ unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam M_lip S_good L_good (Real.exp (2 * maxClockLogRate) * T_good)
          p_bad P_rate μ lamGap lamDisc := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set P : Measure (UnifiedSpace H R) := μ_h.prod dynMeasure
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut : ℝ := dep.rate * Real.exp maxClockLogRate
  set e2 : ℝ := Real.exp (2 * maxClockLogRate)
  set s0 : ℝ := Real.exp maxClockLogRate / dep.rate
  set Cgap : ℝ := 2 + rOut * (2 * L + 2 * s0)
  set tailM := targetSqTailMoment L_cap lam
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrp : 0 < dep.rate := dep.rate_pos
  have hrOut_nn : 0 ≤ rOut := by positivity
  have hs0_nn : 0 ≤ s0 := by positivity
  have hCgap_nn : 0 ≤ Cgap := by positivity
  have he2_pos : 0 < e2 := Real.exp_pos _
  have htail_pos : 0 < tailM := targetSqTailMoment_pos hLcap
  have hM2_pos : 0 < unifiedTargetPowMoment 2 := unifiedTargetPowMoment_pos 2
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + s0)
  set bInd : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | B_nt n (splitTargetEquiv q).2} (fun _ => (1 : ℝ≥0∞)) p
  set bTgt2 : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | B_nt n (splitTargetEquiv q).2}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
  set tTgt2 : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | L_cap < (unifiedWorld dep q).target n}
      (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p
  set fGtrk : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => G_trk n p) T ∂P
  set fBad : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => bInd n p) T ∂P
  set fBT2 : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => bTgt2 n p) T ∂P
  set fTT2 : Time → ℝ≥0∞ := fun T =>
    ∫⁻ p, (unifiedWorld dep p).accruedFrames (fun n => tTgt2 n p) T ∂P
  set fTgt1 : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames
    (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T ∂P
  set fPace : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T ∂P
  set fLipOut : Time → ℝ≥0∞ := fun T => ∫⁻ p,
    ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
      * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂P
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T ∂P
  set fGap : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T ∂P
  set fDisc : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂P
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + s0)) ENNReal.ofReal_ne_top fun N => ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, one_mul]
  have hgtrk_lr : longRun fGtrk ≤ ENNReal.ofReal (e2 * T_good) :=
    measMajorant_span_longRun_le dep hmG hT0 hG_int
  have hbad_lr : longRun fBad ≤ ENNReal.ofReal (e2 * p_bad) :=
    badEnv_longRun_le_i dep hmB hp0 hbad
  have hbt2_lr : longRun fBT2 ≤ ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2) :=
    badEnv_tgt2_longRun_le_i dep hind hmB hp0 hbad
  have htt2_lr : longRun fTT2 ≤ ENNReal.ofReal tailM :=
    tail_tgt2_longRun_le_i dep hind hLcap hlam
  have htgt1_lr : longRun fTgt1 ≤ ENNReal.ofReal (unifiedTargetPowMoment 1) :=
    tgt1_longRun_le_i dep hind
  have hlip_lr : longRun fLipOut ≤ ENNReal.ofReal (M_lip * rOut) :=
    lipOut_longRun_le_i dep hM0 hlip
  set B_span : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal S_good
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L_good
  set B_gtrk : ℝ≥0∞ := (c.tracking : ℝ≥0∞)
  set B_bad : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B_tt2 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal (L / L_cap ^ 2)
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2)
  set B_bt2 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B_tgt1 : ℝ≥0∞ := (c.latency : ℝ≥0∞)
  set B_pace : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
    * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
  set B_lip : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
    * ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
  set B_mute : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal e2
  set B_gap : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal Cgap
  set B_disc : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
    + (c.discontinuities : ℝ≥0∞)
  set B_const : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
  have hB_span_top : B_span ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
     ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB_gtrk_top : B_gtrk ≠ ⊤ := ENNReal.coe_ne_top
  have hB_bad_top : B_bad ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
     ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB_tt2_top : B_tt2 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
     ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB_bt2_top : B_bt2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_tgt1_top : B_tgt1 ≠ ⊤ := ENNReal.coe_ne_top
  have hB_pace_top : B_pace ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_lip_top : B_lip ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_mute_top : B_mute ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_gap_top : B_gap ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB_disc_top : B_disc ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
  have hB_const_top : B_const ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂P
        ≤ B_span * fSpan T + B_gtrk * fGtrk T + B_bad * fBad T + B_tt2 * fTT2 T + B_bt2 * fBT2 T
          + B_tgt1 * fTgt1 T + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
          + B_gap * fGap T + B_disc * fDisc T + B_const := by
    intro T _
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ≤ B_span * fSpan T
            + B_gtrk * (unifiedWorld dep p).accruedFrames (fun n => G_trk n p) T
            + B_bad * (unifiedWorld dep p).accruedFrames (fun n => bInd n p) T
            + B_tt2 * (unifiedWorld dep p).accruedFrames (fun n => tTgt2 n p) T
            + B_bt2 * (unifiedWorld dep p).accruedFrames (fun n => bTgt2 n p) T
            + B_tgt1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
            + B_pace * (unifiedWorld dep p).accruedOutputs
                (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
            + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B_mute * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T
            + B_gap * (unifiedWorld dep p).accruedOutputs
                (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T
            + B_disc * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt
                  (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + B_const := by
      intro p
      set w := unifiedWorld dep p
      set plays := σ.plays w lookahead
      obtain ⟨hsync, hlat, _⟩ := pointwise_frame_bounds_i dep lookahead c ha ermWindow hLcap
        hL0 p T (hgood_sync p) (hgood_lat p)
        (T_good := 2 * L ^ 2 + 2 * L_cap ^ 2) (fun n _ hle => by
          have ht := unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow p n
          have hsq : (w.target n) ^ 2 ≤ L_cap ^ 2 := by
            have h0 : 0 ≤ w.target n :=
              (PathSample.targetLatencyAt_pos (extractHyper p.1) (w.source.capture n)).le
            nlinarith
          refine ht.trans ?_
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith))
      have htrk := pointwise_tracking_bound_l2 dep lookahead c ha ermWindow hLcap p T (hgood_trk p)
      have hrough : w.accruedOutputs (w.roughnessCost plays) T
          ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * w.accruedOutputs (paceChangeSq plays) T
            + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
              * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + ENNReal.ofReal (unifiedJumpRoughCap dep u)
              * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1) := by
        have h1 := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
          (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
          (fun r k x y hx hy => by
            have hst := unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
              lookahead r hx hy
            obtain ⟨ha', hb'⟩ := abs_le.mp hst
            exact ⟨by linarith, by linarith⟩)
          (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
        refine h1.trans_eq ?_
        congr 2; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
      have hmiss := unifiedSolution_accruedOutputs_missed_le_of_gaps dep lookahead c hu0 hu1
        ha.le ermWindow p T
      unfold World.accruedCost
      calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
          ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good * fSpan T
                + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames (fun n => bInd n p) T
                + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * w.accruedFrames (fun n => tTgt2 n p) T)
            + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good * fSpan T
                + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
                + ENNReal.ofReal L * w.accruedFrames (fun n => bInd n p) T
                + ENNReal.ofReal (L / L_cap ^ 2) * w.accruedFrames (fun n => tTgt2 n p) T)
            + (c.tracking : ℝ≥0∞) * (w.accruedFrames (fun n => G_trk n p) T
                + ENNReal.ofReal (2 * L ^ 2) * w.accruedFrames (fun n => bInd n p) T
                + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2)
                  * w.accruedFrames (fun n => tTgt2 n p) T
                + ENNReal.ofReal 2 * w.accruedFrames (fun n => bTgt2 n p) T)
            + (c.roughness : ℝ≥0∞)
                * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                    * w.accruedOutputs (paceChangeSq plays) T
                  + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                    * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                      * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
                  + ENNReal.ofReal (unifiedJumpRoughCap dep u)
                    * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1))
            + (c.missed : ℝ≥0∞)
                * (ENNReal.ofReal e2
                    * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                  + ENNReal.ofReal Cgap * w.accruedOutputs (fun r k => resumeGapAt (plays r) k) T)
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T := by gcongr
        _ = _ := by
            dsimp only [B_span, B_gtrk, B_bad, B_tt2, B_bt2, B_tgt1, B_pace, B_lip, B_mute, B_gap,
              B_disc, B_const]
            ring
    obtain ⟨hm_pace, hm_mute, hm_gap, hm_disc, hm_lip⟩ :=
      measurable_outputs_terms_i dep lookahead c u adaptTime ermWindow T
    have hm_pre : ∀ n, MeasurableSet {q : UnifiedSpace H R | B_nt n (splitTargetEquiv q).2} :=
      fun n => (hmB n).preimage (measurable_snd.comp splitTargetEquiv.measurable)
    have hm_gtrk := measurable_accruedFrames_of_meas dep hmG T
    have hm_bad := measurable_accruedFrames_of_meas dep
      (fun n => (measurable_const (a := (1 : ℝ≥0∞))).indicator (hm_pre n)) T
    have hm_tt2 := measurable_accruedFrames_of_meas dep
      (fun n => (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.indicator
        (measurableSet_lt (measurable_const (a := L_cap))
          ((unifiedWorld_measurableWorld dep).target n))) T
    have hm_bt2 := measurable_accruedFrames_of_meas dep
      (fun n => (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.indicator
        (hm_pre n)) T
    have hm_tgt1 := measurable_accruedFrames_of_meas dep
      (fun n => ((unifiedWorld_measurableWorld dep).target n).ennreal_ofReal) T
    calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂P
        ≤ ∫⁻ p, (B_span * fSpan T
            + B_gtrk * (unifiedWorld dep p).accruedFrames (fun n => G_trk n p) T
            + B_bad * (unifiedWorld dep p).accruedFrames (fun n => bInd n p) T
            + B_tt2 * (unifiedWorld dep p).accruedFrames (fun n => tTgt2 n p) T
            + B_bt2 * (unifiedWorld dep p).accruedFrames (fun n => bTgt2 n p) T
            + B_tgt1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
            + B_pace * (unifiedWorld dep p).accruedOutputs
                (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
            + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B_mute * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T
            + B_gap * (unifiedWorld dep p).accruedOutputs
                (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T
            + B_disc * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt
                  (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + B_const) ∂P := lintegral_mono hpt
      _ = B_span * fSpan T + B_gtrk * fGtrk T + B_bad * fBad T + B_tt2 * fTT2 T + B_bt2 * fBT2 T
            + B_tgt1 * fTgt1 T + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
            + B_gap * fGap T + B_disc * fDisc T + B_const := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_right _ (hm_disc.const_mul B_disc),
              lintegral_add_right _ (hm_gap.const_mul B_gap),
              lintegral_add_right _ (hm_mute.const_mul B_mute),
              lintegral_add_right _ (hm_lip.const_mul B_lip),
              lintegral_add_right _ (hm_pace.const_mul B_pace),
              lintegral_add_right _ (hm_tgt1.const_mul B_tgt1),
              lintegral_add_right _ (hm_bt2.const_mul B_bt2),
              lintegral_add_right _ (hm_tt2.const_mul B_tt2),
              lintegral_add_right _ (hm_bad.const_mul B_bad),
              lintegral_add_right _ (hm_gtrk.const_mul B_gtrk),
              lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hB_gtrk_top,
              lintegral_const_mul' _ _ hB_bad_top, lintegral_const_mul' _ _ hB_tt2_top,
              lintegral_const_mul' _ _ hB_bt2_top, lintegral_const_mul' _ _ hB_tgt1_top,
              lintegral_const_mul' _ _ hB_pace_top, lintegral_const_mul' _ _ hB_lip_top,
              lintegral_const_mul' _ _ hB_mute_top, lintegral_const_mul' _ _ hB_gap_top,
              lintegral_const_mul' _ _ hB_disc_top]
  have hconst_zero : longRun (fun _ => B_const) = 0 :=
    le_antisymm
      (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB_const_top fun _ => by simp) zero_le
  have havg_le : σ.avgExpectedCost P (unifiedWorld dep) lookahead c
      ≤ longRun (fun T => B_span * fSpan T + B_gtrk * fGtrk T + B_bad * fBad T + B_tt2 * fTT2 T
          + B_bt2 * fBT2 T + B_tgt1 * fTgt1 T + B_pace * fPace T + B_lip * fLipOut T
          + B_mute * fMute T + B_gap * fGap T + B_disc * fDisc T + B_const) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  have hsplit_lr : longRun (fun T => B_span * fSpan T + B_gtrk * fGtrk T + B_bad * fBad T
          + B_tt2 * fTT2 T + B_bt2 * fBT2 T + B_tgt1 * fTgt1 T + B_pace * fPace T
          + B_lip * fLipOut T + B_mute * fMute T + B_gap * fGap T + B_disc * fDisc T + B_const)
      ≤ longRun (fun T => B_span * fSpan T) + longRun (fun T => B_gtrk * fGtrk T)
        + longRun (fun T => B_bad * fBad T) + longRun (fun T => B_tt2 * fTT2 T)
        + longRun (fun T => B_bt2 * fBT2 T) + longRun (fun T => B_tgt1 * fTgt1 T)
        + longRun (fun T => B_pace * fPace T) + longRun (fun T => B_lip * fLipOut T)
        + longRun (fun T => B_mute * fMute T) + longRun (fun T => B_gap * fGap T)
        + longRun (fun T => B_disc * fDisc T) + longRun (fun _ => B_const) := by
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact longRun_add_le _ _
  have hlip_prod : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
      * ENNReal.ofReal (M_lip * rOut)
      = ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp12 : Real.exp (11 * maxClockLogRate) * Real.exp maxClockLogRate
        = Real.exp (12 * maxClockLogRate) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : dep.rate ≠ 0 := hrp.ne'
    dsimp only [rOut]
    calc 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
          * (M_lip * (dep.rate * Real.exp maxClockLogRate))
        = 200 * (1 + u) ^ 2 * (Real.exp (11 * maxClockLogRate) * Real.exp maxClockLogRate)
          * M_lip := by field_simp [hne]
      _ = _ := by rw [hexp12]
  have hjump_nn : 0 ≤ unifiedJumpRoughCap dep u := unifiedJumpRoughCap_nonneg dep u
  calc σ.avgExpectedCost P (unifiedWorld dep) lookahead c
      ≤ B_span * longRun fSpan + B_gtrk * longRun fGtrk + B_bad * longRun fBad
          + B_tt2 * longRun fTT2 + B_bt2 * longRun fBT2 + B_tgt1 * longRun fTgt1
          + B_pace * longRun fPace + B_lip * longRun fLipOut + B_mute * longRun fMute
          + B_gap * longRun fGap + B_disc * longRun fDisc + 0 := by
          refine havg_le.trans (hsplit_lr.trans ?_)
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB_span_top fSpan
          · exact longRun_const_mul_le hB_gtrk_top fGtrk
          · exact longRun_const_mul_le hB_bad_top fBad
          · exact longRun_const_mul_le hB_tt2_top fTT2
          · exact longRun_const_mul_le hB_bt2_top fBT2
          · exact longRun_const_mul_le hB_tgt1_top fTgt1
          · exact longRun_const_mul_le hB_pace_top fPace
          · exact longRun_const_mul_le hB_lip_top fLipOut
          · exact longRun_const_mul_le hB_mute_top fMute
          · exact longRun_const_mul_le hB_gap_top fGap
          · exact longRun_const_mul_le hB_disc_top fDisc
    _ ≤ B_span * 1 + B_gtrk * ENNReal.ofReal (e2 * T_good) + B_bad * ENNReal.ofReal (e2 * p_bad)
          + B_tt2 * ENNReal.ofReal tailM
          + B_bt2 * ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2)
          + B_tgt1 * ENNReal.ofReal (unifiedTargetPowMoment 1)
          + B_pace * ENNReal.ofReal P_rate + B_lip * ENNReal.ofReal (M_lip * rOut)
          + B_mute * ENNReal.ofReal (μ * rOut) + B_gap * ENNReal.ofReal lamGap
          + B_disc * ENNReal.ofReal lamDisc + 0 := by gcongr
    _ = unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam M_lip S_good L_good (e2 * T_good) p_bad P_rate μ lamGap lamDisc := by
          unfold unifiedIndepGapWindowCeiling
          dsimp only [B_span, B_gtrk, B_bad, B_tt2, B_bt2, B_tgt1, B_pace, B_lip, B_mute, B_gap,
            B_disc, L, rOut, e2, Cgap, s0, tailM]
          rw [mul_one, add_zero]
          have hM1_nn : 0 ≤ unifiedTargetPowMoment 1 := (unifiedTargetPowMoment_pos 1).le
          have hM2_nn : 0 ≤ unifiedTargetPowMoment 2 := (unifiedTargetPowMoment_pos 2).le
          have htail_nn : 0 ≤ tailM := (targetSqTailMoment_pos hLcap).le
          have hS : ENNReal.ofReal S_good
                + ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (e2 * p_bad)
                + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * ENNReal.ofReal tailM
              = ENNReal.ofReal (S_good + (e2 * p_bad + tailM / L_cap ^ 2) * (2 * L) ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add hS0 (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          have hLa : ENNReal.ofReal L_good + ENNReal.ofReal (unifiedTargetPowMoment 1)
                + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad)
                + ENNReal.ofReal (L / L_cap ^ 2) * ENNReal.ofReal tailM
              = ENNReal.ofReal (L_good + unifiedTargetPowMoment 1
                + (e2 * p_bad + tailM / L_cap ^ 2) * L) := by
            rw [← ENNReal.ofReal_mul hL_pos.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add hL0 hM1_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          have hTr : ENNReal.ofReal (e2 * T_good)
                + ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (e2 * p_bad)
                + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * ENNReal.ofReal tailM
                + ENNReal.ofReal 2 * ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2)
              = ENNReal.ofReal (e2 * T_good + (e2 * p_bad + tailM / L_cap ^ 2) * (2 * L ^ 2)
                + 2 * (e2 * p_bad * unifiedTargetPowMoment 2 + tailM)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          have hRo : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                  * ENNReal.ofReal P_rate
                + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                  * ENNReal.ofReal (M_lip * rOut)
                + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc
              = ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
                + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip
                + unifiedJumpRoughCap dep u * lamDisc) := by
            rw [hlip_prod, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hjump_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hMi : ENNReal.ofReal e2 * ENNReal.ofReal (μ * rOut)
                + ENNReal.ofReal Cgap * ENNReal.ofReal lamGap
              = ENNReal.ofReal (e2 * μ * rOut + Cgap * lamGap) := by
            rw [← ENNReal.ofReal_mul he2_pos.le, ← ENNReal.ofReal_mul hCgap_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          calc _ = (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good
                      + ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (e2 * p_bad)
                      + ENNReal.ofReal ((2 * L) ^ 2 / L_cap ^ 2) * ENNReal.ofReal tailM)
                  + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good
                      + ENNReal.ofReal (unifiedTargetPowMoment 1)
                      + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad)
                      + ENNReal.ofReal (L / L_cap ^ 2) * ENNReal.ofReal tailM)
                  + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (e2 * T_good)
                      + ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (e2 * p_bad)
                      + ENNReal.ofReal (2 * L ^ 2 / L_cap ^ 2 + 2) * ENNReal.ofReal tailM
                      + ENNReal.ofReal 2 * ENNReal.ofReal (e2 * p_bad * unifiedTargetPowMoment 2))
                  + (c.roughness : ℝ≥0∞)
                      * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                          * ENNReal.ofReal P_rate
                        + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                            / dep.rate)
                          * ENNReal.ofReal (M_lip * rOut)
                        + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc)
                  + (c.missed : ℝ≥0∞) * (ENNReal.ofReal e2 * ENNReal.ofReal (μ * rOut)
                      + ENNReal.ofReal Cgap * ENNReal.ofReal lamGap)
                  + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc := by ring
            _ = _ := by rw [hS, hLa, hTr, hRo, hMi]

/-- Specialization of `unifiedSolution_avgExpectedCost_le_indepGapWindow_prod_l2` to any
positive-mass measurable static box `E_s ⊆ StaticHyperSpace H R`. -/
theorem unifiedSolution_avgExpectedCost_le_indepGapWindow_staticBox_l2 [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    {L_cap lam M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hLcap : 0 < L_cap) (hlam : 0 < lam)
    (hM0 : 0 ≤ M_lip) (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hdisc0 : 0 ≤ lamDisc)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
        ∂(hyperSliceMeasure (staticHyperSlice E_s)) ≤ ENNReal.ofReal M_lip)
    {B_nt : ℕ → NonTargetSpace H R → Prop}
    (hmB : ∀ n, MeasurableSet {q | B_nt n q})
    (hbad : ∀ n, sliceMeasure (staticHyperSlice E_s) {p | B_nt n (splitTargetEquiv p).2}
      ≤ ENNReal.ofReal p_bad)
    {G_trk : ℕ → UnifiedSpace H R → ℝ≥0∞} (hmG : ∀ n, Measurable (G_trk n))
    (hG_int : ∀ n, ∫⁻ p : UnifiedSpace H R, G_trk n p ∂(sliceMeasure (staticHyperSlice E_s))
      ≤ ENNReal.ofReal T_good)
    (hgood_sync : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, ¬ B_nt n (splitTargetEquiv p).2 → (unifiedWorld dep p).target n ≤ L_cap →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ G_trk n p)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂(sliceMeasure (staticHyperSlice E_s)))
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂(sliceMeasure (staticHyperSlice E_s)))
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂(sliceMeasure (staticHyperSlice E_s)))
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
        ∂(sliceMeasure (staticHyperSlice E_s)))
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        (sliceMeasure (staticHyperSlice E_s)) (unifiedWorld dep) lookahead c
      ≤ unifiedIndepGapWindowCeiling dep lookahead c u adaptTime ermWindow
          L_cap lam M_lip S_good L_good (Real.exp (2 * maxClockLogRate) * T_good)
          p_bad P_rate μ lamGap lamDisc := by
  have hpos' : 0 < hyperMeasure (staticHyperSlice E_s) := by
    rwa [hyperMeasure_staticHyperSlice hE_s]
  have : IsProbabilityMeasure (hyperSliceMeasure (staticHyperSlice E_s)) :=
    isProbabilityMeasure_hyperSliceMeasure hpos'
  exact unifiedSolution_avgExpectedCost_le_indepGapWindow_prod_l2 dep lookahead c hu0 hu1 ha
    ermWindow (hasIndepTargetBase_hyperSliceMeasure (targetBaseIndependent_staticHyperSlice hE_s)
      hpos') hLcap hlam hM0 hS0 hL0 hT0 hp0 hP0 hμ0 hgap0 hdisc0 hlip hmB hbad hmG hG_int
    hgood_sync hgood_lat hgood_trk hpace hmute hgap hdisc

end Unisono.Solutions.Adaptive.Unified
