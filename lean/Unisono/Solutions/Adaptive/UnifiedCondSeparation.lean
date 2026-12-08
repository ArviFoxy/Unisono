/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSeparations

/-!
# Zero-Hypothesis Integrated and Per-Hyperparameter Poisson-Restart Optimality on `UnifiedWorld`

Establishes zero-hypothesis, all-6-nonzero finite-horizon Poisson-restart optimality certificates
and formal refutation of `CodedSolution.silence` on the **single** unified model `UnifiedWorld`,
both integrated over `unifiedMeasure` and conditionally per hyperparameter realization `θ` under
`dynMeasure` (with NO assumed per-`θ` mute-rate hypothesis):

1. **Per-hyperparameter Poisson-restart cost and exact Tonelli identity (`Section 1`):**
   - `codedCondRestartExpectedCost`: expected renewal cost under `dynMeasure` at fixed `θ`.
   - `measurable_codedCondRestartExpectedCost`: strict measurability in `θ` for every
     `UnifiedCompared` solution (using countable jump sets of monotone accrued costs).
   - `lintegral_codedCondRestartExpectedCost_eq`: exact Tonelli identity
     `∫⁻ θ, codedCondRestartExpectedCost ... θ ∂hyperMeasure = codedRestartExpectedCost ...`.
2. **Strictly positive integrated and per-`θ` Poisson-restart Bayes oracle floors (`Section 2`):**
   - `unifiedCondRestartRxFloor dep c lam θ` and `unifiedRestartRxFloor dep c lam`: unconditional
     receiver hardware xrun lower bounds valid for **every** `CodedSolution` `τ` (zero extra
     hypotheses), finite everywhere, and strictly positive (`> 0`) for `hyperMeasure`-a.e. `θ`
     (and unconditionally `> 0` for the integrated floor) whenever `0 < R`, `0 < c.missed`, and
     `0 < lam`.
   - `unified_cond_silence_restartExpectedCost_ge`: exact per-`θ` `Silence` floor
     `c.missed * dep.rate * exp (-maxClockLogRate)` valid for **every** `θ` and **every** `lam > 0`.
3. **Zero-hypothesis integrated and per-`θ` conditional optimality & silence refutation
   (`Section 3`):**
   - `UnifiedRestartOptimalWithin` and `UnifiedCondRestartOptimalWithin`.
   - Parametric local theorems (`unifiedSolution_local_restart_optimal_refutes_silence`,
     `unifiedSolution_local_cond_restart_beats_silence_halfPrior`,
     `unifiedSolution_local_cond_restart_optimal_refutes_silence`): whenever `2 * U < S_sil`,
     there exists `lam₀ > 0` such that for every `0 < lam ≤ lam₀`:
     - Integrated optimality with strictly tightened gap `U_lam - F_lam < U_lam` refuting `Silence`;
     - Pointwise per-`θ` beating of `Silence` on a measurable set `S_beat` with
       `1 / 2 < hyperMeasure S_beat` (over half of the continuous Bayesian hyperprior);
     - Per-`θ` conditional optimality against `0 < unifiedCondRestartRxFloor dep c lam θ < ⊤` on a
       positive-mass measurable set `S_refute` (`0 < hyperMeasure S_refute`), formally refuting
       `CodedSolution.silence` on the exact same per-`θ` certificate.
   - Concrete all-6-nonzero (`c = ⟨1, 1 / 5000, 1, 1, 1, 1⟩`) zero-hypothesis witnesses for both
     single-speaker (`R = 1`) and two-speaker (`R = 2`, active `c.sync = 1`) `48 kHz` deployments.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Per-Hyperparameter Poisson-Restart Cost and Exact Tonelli Identity -/

section CondRestartDefs

variable [DecidableEq H]

/-- Conditional-on-`θ` expected Poisson-restart cost of a coded solution `σ` under `dynMeasure`
at restart rate `lam > 0`. -/
def codedCondRestartExpectedCost {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (lam : ℝ) (σ : CodedSolution H R Msg) (θ : HyperSpace H R) : ℝ≥0∞ :=
  ∫⁻ ω : DynSpace H R,
    codedRestartCost σ (Sample.buildWorld θ ω dep) lookahead c lam ∂dynMeasure

/-- Integrated Poisson-restart optimality within margin `ε` over `UnifiedCompared` at rate `lam`.
-/
def UnifiedRestartOptimalWithin [Fintype H] {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u lam : ℝ) (ε : ℝ≥0∞) (σ : CodedSolution H R Msg) : Prop :=
  UnifiedCompared dep lookahead c u Msg σ ∧
    ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), UnifiedCompared dep lookahead c u Msg' τ →
      codedRestartExpectedCost dep lookahead c lam σ
        ≤ codedRestartExpectedCost dep lookahead c lam τ + ε

/-- Per-hyperparameter conditional Poisson-restart optimality within margin `ε θ` on `S` over
`UnifiedCompared` at rate `lam`. -/
def UnifiedCondRestartOptimalWithin [Fintype H] {Msg : Type} (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u lam : ℝ) (S : Set (HyperSpace H R))
    (ε : HyperSpace H R → ℝ≥0∞) (σ : CodedSolution H R Msg) : Prop :=
  UnifiedCompared dep lookahead c u Msg σ ∧
    ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), UnifiedCompared dep lookahead c u Msg' τ →
      ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
        codedCondRestartExpectedCost dep lookahead c lam σ θ
          ≤ codedCondRestartExpectedCost dep lookahead c lam τ θ + ε θ

omit [DecidableEq H] in
private theorem measurable_renewalCost_of_monotone {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    {F : Ω → Time → ℝ≥0∞} (hmono : ∀ ω, Monotone (F ω))
    (hmeas : ∀ t : Time, Measurable fun ω => F ω t) :
    Measurable fun ω => renewalCost lam (F ω) := by
  let lo : Ω × Time → ℝ≥0∞ := fun p => ⨆ q : ℚ, if (q : ℝ) < p.2 then F p.1 q else 0
  have hlo : Measurable lo := Measurable.iSup fun q =>
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hmeas q).comp measurable_fst) measurable_const
  have hlo_le : ∀ ω t, lo (ω, t) ≤ F ω t := fun ω t =>
    iSup_le fun q => by
      dsimp only; split_ifs with hq
      · exact hmono ω hq.le
      · exact zero_le
  have hcont_eq : ∀ ω t, ContinuousAt (F ω) t → lo (ω, t) = F ω t := fun ω t hc => by
    refine le_antisymm (hlo_le ω t) (le_of_forall_lt fun a ha => ?_)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds ha))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - ε < t by linarith)
    have hlt : a < F ω q := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    refine hlt.trans_le (le_iSup_of_le q ?_)
    dsimp only; rw [ite_eq_left hq2]
  have hrew : (fun ω => renewalCost lam (F ω))
      = fun ω => ENNReal.ofReal lam * ∫⁻ t,
          ENNReal.ofReal (lam * Real.exp (-lam * t)) * lo (ω, t)
          ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
    funext ω
    unfold renewalCost; congr 1
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ContinuousAt (F ω) t := by
      have h0 : volume {t : ℝ | ¬ ContinuousAt (F ω) t} = 0 :=
        (hmono ω).countable_not_continuousAt.measure_zero volume
      exact Measure.restrict_le_self.absolutelyContinuous (ae_iff.mpr h0)
    filter_upwards [hae] with t ht
    rw [hcont_eq ω t ht]
  rw [hrew]
  exact measurable_const.mul
    (((measurable_expDensity lam).comp measurable_snd).mul hlo).lintegral_prod_right'

/-- Strict measurability of `codedRestartCost` on `UnifiedSpace` for any `UnifiedCompared`
solution. -/
theorem measurable_codedRestartCost {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (lam : ℝ) (τ : CodedSolution H R Msg)
    (hcmp : UnifiedCompared dep lookahead c u Msg τ) :
    Measurable fun p : UnifiedSpace H R =>
      codedRestartCost τ (unifiedWorld dep p) lookahead c lam :=
  measurable_renewalCost_of_monotone (fun _ => World.accruedCost_monotone _ _ _)
    (fun t => hcmp.measurableAccrued t)

/-- Strict measurability of `codedCondRestartExpectedCost` on `HyperSpace` for any
`UnifiedCompared` solution. -/
theorem measurable_codedCondRestartExpectedCost {Msg : Type} (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (lam : ℝ) (τ : CodedSolution H R Msg)
    (hcmp : UnifiedCompared dep lookahead c u Msg τ) :
    Measurable (codedCondRestartExpectedCost dep lookahead c lam τ) :=
  (measurable_codedRestartCost dep lookahead c lam τ hcmp).lintegral_prod_right'

/-- **Exact Tonelli identity relating conditional and integrated Poisson-restart cost:**
for every `UnifiedCompared` solution `τ` and every `lam : ℝ`, integrating
`codedCondRestartExpectedCost ... τ θ` over `hyperMeasure` recovers `codedRestartExpectedCost`. -/
theorem lintegral_codedCondRestartExpectedCost_eq {Msg : Type} (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (lam : ℝ) (τ : CodedSolution H R Msg)
    (hcmp : UnifiedCompared dep lookahead c u Msg τ) :
    ∫⁻ θ : HyperSpace H R, codedCondRestartExpectedCost dep lookahead c lam τ θ ∂hyperMeasure
      = codedRestartExpectedCost dep lookahead c lam τ := by
  unfold codedRestartExpectedCost codedCondRestartExpectedCost unifiedMeasure
  exact (MeasureTheory.lintegral_prod _
    (measurable_codedRestartCost dep lookahead c lam τ hcmp).aemeasurable).symm

end CondRestartDefs

/-! ## Section 2: Unconditional Integrated and Per-`θ` Poisson-Restart Bayes Oracle Floors -/

section RestartFloors

variable [DecidableEq H]

omit [DecidableEq H] in
private theorem renewalCost_ge_of_eval {lam t₀ : ℝ} (hlam : 0 < lam) (ht₀ : 0 ≤ t₀)
    {f : Time → ℝ≥0∞} (hf : Monotone f) :
    ENNReal.ofReal (lam * Real.exp (-lam * t₀)) * f t₀ ≤ renewalCost lam f := by
  rw [renewalCost_eq_lintegral_expSessionMeasure hf.measurable]
  calc ENNReal.ofReal (lam * Real.exp (-lam * t₀)) * f t₀
      = ENNReal.ofReal lam * (f t₀ * expSessionMeasure lam (Set.Ici t₀)) := by
          rw [expSessionMeasure_Ici hlam ht₀, ENNReal.ofReal_mul hlam.le]; ring
    _ = ENNReal.ofReal lam * ∫⁻ _t in Set.Ici t₀, f t₀ ∂(expSessionMeasure lam) := by
          rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal lam * ∫⁻ t in Set.Ici t₀, f t ∂(expSessionMeasure lam) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ici fun _ ht => hf ht) _
    _ ≤ ENNReal.ofReal lam * ∫⁻ t, f t ∂(expSessionMeasure lam) :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _

omit [DecidableEq H] in
private theorem x_mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  exact h1

/-- Per-hyperparameter conditional Poisson-restart receiver hardware xrun Bayes oracle floor on
`UnifiedWorld`. -/
def unifiedCondRestartRxFloor (dep : Deployment H R) (c : Weights) (lam : ℝ)
    (θ : HyperSpace H R) : ℝ≥0∞ :=
  ⨆ (M₀ : ℕ) (n : ℕ),
    ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
      * ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω)
        ∂dynMeasure

/-- Integrated Poisson-restart receiver hardware xrun Bayes oracle floor on `UnifiedWorld`. -/
def unifiedRestartRxFloor (dep : Deployment H R) (c : Weights) (lam : ℝ) : ℝ≥0∞ :=
  ⨆ (M₀ : ℕ) (n : ℕ),
    ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
      * ∫⁻ p : UnifiedSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p
        ∂unifiedMeasure

omit [DecidableEq H] in
theorem unifiedCondRestartRxFloor_le (dep : Deployment H R) (c : Weights) (lam : ℝ)
    (θ : HyperSpace H R) :
    unifiedCondRestartRxFloor dep c lam θ
      ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) := by
  set B : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))
  refine iSup_le fun M₀ => iSup_le fun n => ?_
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have ht_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcoef : ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1)) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr ?_
    simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      x_mul_exp_neg_le_one (lam * ((n : ℝ) + 1))
  have hpt : ∀ ω : DynSpace H R,
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω) ≤ B := fun ω => by
    have havg : (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B = B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R), one_mul]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) (fun _ => ht_pos) r 0 (θ, ω)) _
      _ = B := havg
  calc ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
        * ∫⁻ ω, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω) ∂dynMeasure
      ≤ 1 * ∫⁻ _ω : DynSpace H R, B ∂dynMeasure := mul_le_mul' hcoef (lintegral_mono hpt)
    _ = B := by rw [one_mul, lintegral_const, measure_univ, mul_one]

omit [DecidableEq H] in
theorem unifiedCondRestartRxFloor_lt_top (dep : Deployment H R) (c : Weights) (lam : ℝ)
    (θ : HyperSpace H R) :
    unifiedCondRestartRxFloor dep c lam θ < ⊤ :=
  lt_of_le_of_lt (unifiedCondRestartRxFloor_le dep c lam θ)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

omit [DecidableEq H] in
theorem unifiedRestartRxFloor_le (dep : Deployment H R) (c : Weights) (lam : ℝ) :
    unifiedRestartRxFloor dep c lam
      ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) := by
  set B : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))
  refine iSup_le fun M₀ => iSup_le fun n => ?_
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have ht_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcoef : ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1)) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr ?_
    simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      x_mul_exp_neg_le_one (lam * ((n : ℝ) + 1))
  have hpt : ∀ p : UnifiedSpace H R,
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p ≤ B := fun p => by
    have havg : (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B = B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R), one_mul]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) (fun _ => ht_pos) r 0 p) _
      _ = B := havg
  calc ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
        * ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p ∂unifiedMeasure
      ≤ 1 * ∫⁻ _p : UnifiedSpace H R, B ∂unifiedMeasure := mul_le_mul' hcoef (lintegral_mono hpt)
    _ = B := by rw [one_mul, lintegral_const, measure_univ, mul_one]

omit [DecidableEq H] in
theorem unifiedRestartRxFloor_lt_top (dep : Deployment H R) (c : Weights) (lam : ℝ) :
    unifiedRestartRxFloor dep c lam < ⊤ :=
  lt_of_le_of_lt (unifiedRestartRxFloor_le dep c lam)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

private theorem rxObs_mul_le_codedRestartCost {Msg : Type} (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {lam : ℝ} (hlam : 0 < lam) (M₀ n : ℕ) (τ : CodedSolution H R Msg)
    (p : UnifiedSpace H R) :
    ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
        * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p)
      ≤ codedRestartCost τ (unifiedWorld dep p) lookahead c lam := by
  set t₀ : ℝ := (n : ℝ) + 1
  have ht₀ : 0 < t₀ := by positivity
  have h1 : ENNReal.ofReal t₀ * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun _ => t₀) r 0 p)
      ≤ (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t₀ := by
    have hmiss : ENNReal.ofReal t₀ * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          rxSpeakerObs dep c (M₀ : ℝ) (fun _ => t₀) r 0 p)
        ≤ (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
            (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) t₀ := by
      unfold World.accruedOutputs
      rw [mul_left_comm (ENNReal.ofReal t₀) (R : ℝ≥0∞)⁻¹,
        mul_left_comm (c.missed : ℝ≥0∞) (R : ℝ≥0∞)⁻¹]
      refine mul_le_mul_right ?_ _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hr := rxSpeakerObs_le_speaker_missed dep c (M₀ : ℝ) (fun _ => t₀) τ lookahead r 0 p
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht₀).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hr
      simpa only [mul_comm] using hr
    refine hmiss.trans ?_
    unfold World.accruedCost
    exact le_add_self.trans (le_add_right le_rfl)
  calc ENNReal.ofReal (lam * Real.exp (-lam * t₀) * t₀)
        * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) (fun _ => t₀) r 0 p)
      = ENNReal.ofReal (lam * Real.exp (-lam * t₀))
          * (ENNReal.ofReal t₀ * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              rxSpeakerObs dep c (M₀ : ℝ) (fun _ => t₀) r 0 p)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hlam.le (Real.exp_pos _).le), mul_assoc]
    _ ≤ ENNReal.ofReal (lam * Real.exp (-lam * t₀))
          * (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c t₀ :=
          mul_le_mul_right h1 _
    _ ≤ codedRestartCost τ (unifiedWorld dep p) lookahead c lam :=
          renewalCost_ge_of_eval hlam ht₀.le (World.accruedCost_monotone _ _ _)

/-- **Unconditional per-`θ` Poisson-restart Bayes lower bound on `UnifiedWorld`:**
holds for EVERY `θ`, EVERY `lam > 0`, EVERY `Msg`, and EVERY `CodedSolution` `τ` (with zero
measurability, `WithinStep`, or budget assumptions). -/
theorem unifiedCondRestartRxFloor_le_codedCondRestartExpectedCost {Msg : Type}
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {lam : ℝ} (hlam : 0 < lam)
    (θ : HyperSpace H R) (τ : CodedSolution H R Msg) :
    unifiedCondRestartRxFloor dep c lam θ
      ≤ codedCondRestartExpectedCost dep lookahead c lam τ θ := by
  refine iSup_le fun M₀ => iSup_le fun n => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => rxObs_mul_le_codedRestartCost dep lookahead c hlam M₀ n τ (θ, ω)

/-- **Unconditional integrated Poisson-restart Bayes lower bound on `UnifiedWorld`:**
holds for EVERY `lam > 0`, EVERY `Msg`, and EVERY `CodedSolution` `τ` (zero assumptions). -/
theorem unifiedRestartRxFloor_le_codedRestartExpectedCost {Msg : Type}
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {lam : ℝ} (hlam : 0 < lam)
    (τ : CodedSolution H R Msg) :
    unifiedRestartRxFloor dep c lam ≤ codedRestartExpectedCost dep lookahead c lam τ := by
  refine iSup_le fun M₀ => iSup_le fun n => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun p => rxObs_mul_le_codedRestartCost dep lookahead c hlam M₀ n τ p

omit [DecidableEq H] in
/-- **Almost-everywhere strict positivity of the per-`θ` Poisson-restart Bayes oracle floor:**
whenever `0 < R`, `0 < c.missed`, and `0 < lam`, `0 < unifiedCondRestartRxFloor dep c lam θ < ⊤`
for `hyperMeasure`-a.e. `θ`. -/
theorem unifiedCondRestartRxFloor_pos_ae (dep : Deployment H R) {c : Weights}
    (hR : 0 < R) (hm : 0 < c.missed) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      0 < unifiedCondRestartRxFloor dep c lam θ
        ∧ unifiedCondRestartRxFloor dep c lam θ < ⊤ := by
  filter_upwards [unifiedCondRxFloor_pos_ae dep hR hm] with θ hpos
  refine ⟨?_, unifiedCondRestartRxFloor_lt_top dep c lam θ⟩
  unfold unifiedCondRxFloor at hpos
  obtain ⟨M₀, hM₀⟩ := lt_iSup_iff.mp hpos
  by_contra hnot
  have hzero : unifiedCondRestartRxFloor dep c lam θ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hall : ∀ n : ℕ, ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c (M₀ : ℝ) (fun k : ℕ => (k : ℝ) + 1) r n (θ, ω) ∂dynMeasure = 0 := by
    intro n
    have hle : ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
        * ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω) ∂dynMeasure ≤ 0 := by
      rw [← hzero]
      exact le_iSup_of_le M₀ (le_iSup_of_le n le_rfl)
    have hcoef_pos :
        0 < ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hlam (Real.exp_pos _)) (by positivity))
    have hmul0 := mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)
    have hint0 : ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω) ∂dynMeasure = 0 :=
      hmul0.resolve_left hcoef_pos.ne'
    have heq : ∀ ω r, rxSpeakerObs dep c (M₀ : ℝ) (fun k : ℕ => (k : ℝ) + 1) r n (θ, ω)
        = rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω) := fun _ _ => rfl
    simpa only [heq] using hint0
  simp only [hall, limsup_const] at hM₀
  exact lt_irrefl 0 hM₀

omit [DecidableEq H] in
/-- **Strict positivity of the integrated Poisson-restart Bayes oracle floor:**
whenever `0 < R`, `0 < c.missed`, and `0 < lam`, `0 < unifiedRestartRxFloor dep c lam < ⊤`. -/
theorem unifiedRestartRxFloor_pos (dep : Deployment H R) {c : Weights}
    (hR : 0 < R) (hm : 0 < c.missed) {lam : ℝ} (hlam : 0 < lam) :
    0 < unifiedRestartRxFloor dep c lam ∧ unifiedRestartRxFloor dep c lam < ⊤ := by
  refine ⟨?_, unifiedRestartRxFloor_lt_top dep c lam⟩
  by_contra hnot
  have hzero : unifiedRestartRxFloor dep c lam = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hterm0 : ∀ M₀ n : ℕ, ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 (θ, ω) ∂dynMeasure = 0 := by
    intro M₀ n
    have hle : ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1))
        * ∫⁻ p : UnifiedSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p ∂unifiedMeasure ≤ 0 := by
      rw [← hzero]; exact le_iSup_of_le M₀ (le_iSup_of_le n le_rfl)
    have hcoef_pos :
        0 < ENNReal.ofReal (lam * Real.exp (-lam * ((n : ℝ) + 1)) * ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hlam (Real.exp_pos _)) (by positivity))
    have hint0 : ∫⁻ p : UnifiedSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p ∂unifiedMeasure = 0 :=
      (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left hcoef_pos.ne'
    have hm_obs : Measurable fun p : UnifiedSpace H R =>
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0 p :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        measurable_rxSpeakerObs dep c (M₀ : ℝ) (fun _ => (n : ℝ) + 1) r 0)
    unfold unifiedMeasure at hint0
    rw [MeasureTheory.lintegral_prod _ hm_obs.aemeasurable] at hint0
    exact (lintegral_eq_zero_iff hm_obs.lintegral_prod_right').mp hint0
  have hae_zero : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      unifiedCondRestartRxFloor dep c lam θ = 0 := by
    filter_upwards [ae_all_iff.mpr fun M₀ => ae_all_iff.mpr fun n => hterm0 M₀ n] with θ hθ
    unfold unifiedCondRestartRxFloor
    simp only [hθ, mul_zero, iSup_const]
  have hae_false : ∀ᵐ _θ : HyperSpace H R ∂hyperMeasure, False := by
    filter_upwards [unifiedCondRestartRxFloor_pos_ae dep hR hm hlam, hae_zero] with θ hpos hz
    exact hpos.1.ne' hz
  have h0 : (hyperMeasure : Measure (HyperSpace H R)) Set.univ = 0 := by
    have h := ae_iff.mp hae_false; simp at h
  rw [measure_univ] at h0; exact one_ne_zero h0

omit [DecidableEq H] in
private theorem cs_lintegral_max_sub_devStartTime_ge (d : Fin R) (t : Time) :
    ENNReal.ofReal t
      ≤ ∫⁻ ω : DynSpace H R, ENNReal.ofReal (max 0 (t - PathSample.devStartTime (extractDyn ω) d))
          ∂dynMeasure := by
  have hlaw : Measure.map (fun ω : DynSpace H R => ω (.devStartG d)) dynMeasure
      = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi dynCoordLaw (.devStartG d)).map_eq
  have hsymm : Measure.map (fun g : ℝ => -g) (gaussianReal 0 1) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  set f : ℝ → ℝ≥0∞ := fun g => ENNReal.ofReal (max 0 (t - (1 / 4) * g))
  have hf_m : Measurable f := by unfold f; fun_prop
  have hmap : ∫⁻ ω : DynSpace H R,
        ENNReal.ofReal (max 0 (t - PathSample.devStartTime (extractDyn ω) d)) ∂dynMeasure
      = ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
    have h1 := lintegral_map hf_m (measurable_pi_apply (DynCoord.devStartG (H := H) (R := R) d))
      (μ := dynMeasure)
    rw [hlaw] at h1; exact h1.symm
  have hneg : ∫⁻ g : ℝ, f (-g) ∂(gaussianReal 0 1) = ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
    have h1 := lintegral_map hf_m measurable_neg (μ := gaussianReal 0 1)
    rw [hsymm] at h1; exact h1.symm
  have hpair : ∀ g : ℝ, ENNReal.ofReal (2 * t) ≤ f g + f (-g) := fun g => by
    dsimp only [f]
    rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t - (1 / 4) * g ≤ max 0 (t - (1 / 4) * g) := le_max_right _ _
    have h2 : t - (1 / 4) * (-g) ≤ max 0 (t - (1 / 4) * (-g)) := le_max_right _ _
    linarith
  have h2 : ENNReal.ofReal 2 * ENNReal.ofReal t
      ≤ ENNReal.ofReal 2 * ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by
    calc ENNReal.ofReal 2 * ENNReal.ofReal t
        = ENNReal.ofReal (2 * t) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ = ∫⁻ _g : ℝ, ENNReal.ofReal (2 * t) ∂(gaussianReal 0 1) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ g : ℝ, (f g + f (-g)) ∂(gaussianReal 0 1) := lintegral_mono hpair
      _ = (∫⁻ g : ℝ, f g ∂(gaussianReal 0 1)) + ∫⁻ g : ℝ, f (-g) ∂(gaussianReal 0 1) :=
            lintegral_add_left hf_m _
      _ = (∫⁻ g : ℝ, f g ∂(gaussianReal 0 1)) + ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by rw [hneg]
      _ = ENNReal.ofReal 2 * ∫⁻ g : ℝ, f g ∂(gaussianReal 0 1) := by rw [← two_mul]; norm_num
  rw [hmap]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr two_pos).ne'
    ENNReal.ofReal_ne_top).mp h2

private theorem cs_outCount_ge (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (t : Time) :
    ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)
        * max 0 (t - PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      ≤ ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0 := by
  set w := unifiedWorld dep p
  set s := PathSample.devStartTime (extractDyn p.2) (dep.device r)
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρ_pos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
  by_cases hst : t ≤ s
  · rw [max_eq_left (by linarith), mul_zero, ENNReal.ofReal_zero]; exact zero_le
  · push Not at hst
    set X : ℝ := ρ * (t - s)
    have hX_pos : 0 < X := mul_pos hρ_pos (sub_pos.mpr hst)
    set M : ℕ := ⌈X⌉₊
    have hlt_all : ∀ k ∈ Finset.range M, (w.speaker r).out k < t := fun k hk => by
      have hk_lt : (k : ℝ) < X := by
        have hk1 : k + 1 ≤ M := Finset.mem_range.mp hk
        have hlt_ceil : (M : ℝ) - 1 < X := by linarith [Nat.ceil_lt_add_one hX_pos.le]
        have hcast : (k : ℝ) ≤ (M : ℝ) - 1 := by
          have : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk1
          linarith
        linarith
      have hsub := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le k)).2
      rw [unifiedWorld_out_zero, Nat.cast_zero, sub_zero] at hsub
      have hmul : Real.exp maxClockLogRate * ((k : ℝ) / dep.rate) < t - s := by
        have h1 : Real.exp maxClockLogRate * (X / dep.rate) = t - s := by
          dsimp only [X, ρ]
          have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
            rw [← Real.exp_add]; simp
          field_simp [dep.rate_pos.ne']
          linarith [show Real.exp maxClockLogRate
                * (dep.rate * Real.exp (-maxClockLogRate) * (t - s))
              = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
                * dep.rate * (t - s) by ring, hexp]
        have hdiv : (k : ℝ) / dep.rate < X / dep.rate := div_lt_div_of_pos_right hk_lt dep.rate_pos
        linarith [mul_lt_mul_of_pos_left hdiv (Real.exp_pos maxClockLogRate)]
      change (w.speaker r).out k < t; dsimp only [s] at hmul; linarith
    rw [max_eq_right (sub_pos.mpr hst).le]
    calc ENNReal.ofReal X ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil X)
      _ = (M : ℝ≥0∞) := ENNReal.ofReal_natCast M
      _ = ∑ k ∈ Finset.range M, if (w.speaker r).out k < t then (1 : ℝ≥0∞) else 0 := by
            rw [Finset.sum_congr rfl fun k hk => ite_eq_left (hlt_all k hk),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑' k : ℕ, if (w.speaker r).out k < t then (1 : ℝ≥0∞) else 0 :=
            sum_le_tsum (Finset.range M)

private theorem cs_silence_accruedCost_eq (w : World H R) (lookahead : ℕ+) (c : Weights)
    (t : Time) :
    w.accruedCost ((CodedSolution.silence : CodedSolution H R Unit).plays w lookahead) c t
      = (c.missed : ℝ≥0∞) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) t := by
  have hpl : (CodedSolution.silence : CodedSolution H R Unit).plays w lookahead
      = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none w lookahead r k
  rw [hpl]; unfold World.accruedCost
  have hpt0 : ∀ r n, w.playTime (fun _ _ => none) r n = none := fun r n => by
    unfold World.playTime playTime; simp
  have hs : w.accruedFrames (w.syncCost (fun _ _ => none)) t = 0 := by
    unfold World.accruedFrames World.syncCost World.pairCost; simp [hpt0]
  have hl : w.accruedFrames (w.latencyCost (fun _ _ => none)) t = 0 := by
    unfold World.accruedFrames World.latencyCost World.latencyAt World.latency; simp [hpt0]
  have ht : w.accruedFrames (w.trackingCost (fun _ _ => none)) t = 0 := by
    unfold World.accruedFrames World.trackingCost World.trackingAt World.latency; simp [hpt0]
  have hr : w.accruedOutputs (w.roughnessCost (fun _ _ => none)) t = 0 := by
    unfold World.accruedOutputs World.roughnessCost World.speed; simp
  have hd : w.accruedOutputs (fun r k => (discontinuityAt (fun _ => none) k : ℝ≥0∞)) t = 0 := by
    unfold World.accruedOutputs discontinuityAt; simp
  have hm : (fun (_ : Fin R) k => (missedAt (fun _ => none) k : ℝ≥0∞))
      = fun _ _ => (1 : ℝ≥0∞) := funext fun _ => funext fun _ => by simp [missedAt]
  rw [hs, hl, ht, hr, hd, hm]; simp

private theorem cs_measurable_silence_accruedCost (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (θ : HyperSpace H R) (t : Time) :
    Measurable fun ω : DynSpace H R =>
      (Sample.buildWorld θ ω dep).accruedCost
        ((CodedSolution.silence : CodedSolution H R Unit).plays
          (Sample.buildWorld θ ω dep) lookahead) c t := by
  simp_rw [cs_silence_accruedCost_eq]
  have hpair : Measurable (fun ω : DynSpace H R => ((θ, ω) : UnifiedSpace H R)) :=
    measurable_const.prodMk measurable_id
  have hm_prod : Measurable fun p : UnifiedSpace H R =>
      (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) t := by
    refine measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun r _ => ?_))
    have hts : (fun p : UnifiedSpace H R =>
          ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0)
        = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
            if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0 :=
      funext fun _ => tsum_eq_iSup_sum
    rw [hts]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
      Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
        measurable_const) measurable_const measurable_const
  have hrew : (fun ω : DynSpace H R =>
        (c.missed : ℝ≥0∞) * (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) t)
      = (fun p : UnifiedSpace H R =>
          (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) t)
        ∘ fun ω : DynSpace H R => ((θ, ω) : UnifiedSpace H R) :=
    funext fun _ => by dsimp only [Function.comp_apply, unifiedWorld]
  rw [hrew]
  exact hm_prod.comp hpair

private theorem cs_lintegral_finsetSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Exact per-`θ` Poisson-restart lower bound for `CodedSolution.silence` on `UnifiedWorld`:**
for EVERY finite topology with `0 < R`, EVERY hyperparameter realization `θ`, and EVERY restart
rate `lam > 0`, `Silence` pays at least `c.missed * dep.rate * exp (-maxClockLogRate)`. -/
theorem unified_cond_silence_restartExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) (θ : HyperSpace H R) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ codedCondRestartExpectedCost dep lookahead c lam
          (CodedSolution.silence : CodedSolution H R Unit) θ := by
  have _ := expSessionMeasure_isProbabilityMeasure hlam
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρ_nn : 0 ≤ ρ := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hexp_ge : ∀ t > 0,
      ENNReal.ofReal ((c.missed : ℝ) * ρ) * ENNReal.ofReal t
        ≤ ∫⁻ ω : DynSpace H R,
            (Sample.buildWorld θ ω dep).accruedCost
              ((CodedSolution.silence : CodedSolution H R Unit).plays
                (Sample.buildWorld θ ω dep) lookahead) c t ∂dynMeasure := by
    intro t _ht
    have hpt : ∀ ω : DynSpace H R,
        (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (ρ * max 0 (t - PathSample.devStartTime (extractDyn ω) (dep.device r))))
        ≤ (Sample.buildWorld θ ω dep).accruedCost
            ((CodedSolution.silence : CodedSolution H R Unit).plays
              (Sample.buildWorld θ ω dep) lookahead) c t := fun ω => by
      rw [cs_silence_accruedCost_eq]
      gcongr; unfold World.accruedOutputs; gcongr with r _
      exact cs_outCount_ge dep (θ, ω) r t
    have hint_ge : (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
        ≤ ∫⁻ ω : DynSpace H R,
            (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (ρ * max 0
                (t - PathSample.devStartTime (extractDyn ω) (dep.device r)))) ∂dynMeasure := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
        cs_lintegral_finsetSum Finset.univ fun r _ => by
          change Measurable fun ω : DynSpace H R =>
            ENNReal.ofReal (ρ * max 0 (t - (1 / 4 : ℝ) * ω (.devStartG (dep.device r))))
          fun_prop]
      have hper : ∀ r : Fin R,
          ENNReal.ofReal ρ * ENNReal.ofReal t
          ≤ ∫⁻ ω : DynSpace H R, ENNReal.ofReal (ρ * max 0
              (t - PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure := by
        intro r
        have hrew : ∀ ω : DynSpace H R,
            ENNReal.ofReal (ρ * max 0 (t - PathSample.devStartTime (extractDyn ω) (dep.device r)))
            = ENNReal.ofReal ρ * ENNReal.ofReal
                (max 0 (t - PathSample.devStartTime (extractDyn ω) (dep.device r))) :=
          fun _ => ENNReal.ofReal_mul hρ_nn
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (cs_lintegral_max_sub_devStartTime_ge (dep.device r) t) _
      calc (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ * ENNReal.ofReal t
          = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              (ENNReal.ofReal ρ * ENNReal.ofReal t)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc (R : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul, mul_assoc]
        _ ≤ _ := by gcongr with r _; exact hper r
    have heq_coef : ENNReal.ofReal ((c.missed : ℝ) * ρ) = (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ := by
      rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [heq_coef]
    exact hint_ge.trans (lintegral_mono hpt)
  unfold codedCondRestartExpectedCost codedRestartCost
  rw [lintegral_renewalCost_eq hlam (fun _ => World.accruedCost_monotone _ _ _)
    (fun t => (cs_measurable_silence_accruedCost dep lookahead c θ t).aemeasurable)]
  have heq_mul : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      = ENNReal.ofReal ((c.missed : ℝ) * ρ) := by dsimp only [ρ]; congr 1; ring
  rw [heq_mul]
  calc ENNReal.ofReal ((c.missed : ℝ) * ρ)
      = ENNReal.ofReal lam * (ENNReal.ofReal ((c.missed : ℝ) * ρ) * ENNReal.ofReal (1 / lam)) := by
          rw [mul_left_comm (ENNReal.ofReal lam), ← ENNReal.ofReal_mul hlam.le,
            mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one]
    _ = ENNReal.ofReal lam * ∫⁻ t, (ENNReal.ofReal ((c.missed : ℝ) * ρ) * ENNReal.ofReal t)
          ∂(expSessionMeasure lam) := by
          rw [lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_id_expSessionMeasure hlam]
    _ ≤ ENNReal.ofReal lam * ∫⁻ t,
          (∫⁻ ω : DynSpace H R, (Sample.buildWorld θ ω dep).accruedCost
            ((CodedSolution.silence : CodedSolution H R Unit).plays
              (Sample.buildWorld θ ω dep) lookahead) c t ∂dynMeasure)
          ∂(expSessionMeasure lam) :=
          mul_le_mul_right (lintegral_expSessionMeasure_mono hexp_ge) _

end RestartFloors

/-! ## Section 3: Zero-Hypothesis Integrated and Per-`θ` Restart Optimality & Refutation -/

section CondRestartSeparations

variable [Fintype H] [DecidableEq H]

private theorem two_mul_sub_eq_add_sub {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hba : b ≤ a) :
    a + (a - b) = 2 * a - b := by
  have h2a : 2 * a ≠ ⊤ := ENNReal.mul_ne_top (by simp) ha
  have hb2a : b ≤ 2 * a := hba.trans (by rw [two_mul]; exact le_self_add)
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.sub_ne_top ha⟩) (ENNReal.sub_ne_top h2a)).mp (by
      rw [ENNReal.toReal_add ha (ENNReal.sub_ne_top ha),
        ENNReal.toReal_sub_of_le hba ha, ENNReal.toReal_sub_of_le hb2a h2a,
        ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      ring)

/-- **Parametric zero-hypothesis integrated & per-`θ` Poisson-restart optimality and `Silence`
refutation on local `UnifiedWorld`:** whenever `2 * unifiedLocalTightCeiling ... (1 / 16) < S_sil`
and `0 < c.missed`, there exists `lam₀ > 0` such that for EVERY `0 < lam ≤ lam₀`:
1. Integrated optimality (`UnifiedRestartOptimalWithin`) against the strictly positive integrated
   Bayes oracle floor `0 < unifiedRestartRxFloor dep c lam < ⊤`, formally refuting `Silence`;
2. Pointwise per-`θ` strict beating of `Silence` on a measurable hyperparameter set `S_beat` with
   `1 / 2 < hyperMeasure S_beat` (more than half of the continuous Bayesian hyperprior);
3. Per-`θ` conditional optimality (`UnifiedCondRestartOptimalWithin`) on a positive-mass measurable
   hyperparameter set `S_refute` (`0 < hyperMeasure S_refute`) against the strictly positive
   per-`θ` Bayes oracle floor `0 < unifiedCondRestartRxFloor dep c lam θ < ⊤` a.e., formally
   refuting `CodedSolution.silence` on the exact same per-`θ` certificate — with ZERO assumed
   per-`θ` mute-rate hypothesis. -/
theorem unifiedSolution_local_restart_full_package {dep : Deployment H R} {lookahead : ℕ+}
    {c : Weights} {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (hK : LocalKnobsContract knobs)
    (hm : 0 < c.missed)
    (h2lt : 2 * unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let σ := unifiedSolution dep lookahead c u knobs
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      let F_int := unifiedRestartRxFloor dep c lam
      let F_cond := unifiedCondRestartRxFloor dep c lam
      (∃ U_lam : ℝ≥0∞, U_lam < ⊤ ∧ 0 < F_int ∧ F_int < ⊤ ∧ U_lam - F_int < U_lam
        ∧ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam - F_int) σ
        ∧ ¬ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam - F_int)
            (CodedSolution.silence : CodedSolution H R Unit))
      ∧ (∃ S_beat : Set (HyperSpace H R), MeasurableSet S_beat
          ∧ (1 / 2 : ℝ≥0∞) < hyperMeasure S_beat
          ∧ ∀ θ ∈ S_beat,
              codedCondRestartExpectedCost dep lookahead c lam σ θ
                < codedCondRestartExpectedCost dep lookahead c lam
                    (CodedSolution.silence : CodedSolution H R Unit) θ)
      ∧ (∃ (S_refute : Set (HyperSpace H R)) (M : ℝ≥0∞),
          MeasurableSet S_refute ∧ 0 < hyperMeasure S_refute ∧ M < ⊤
          ∧ (∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
              0 < F_cond θ ∧ F_cond θ < ⊤ ∧ M - F_cond θ < M)
          ∧ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute (fun θ => M - F_cond θ) σ
          ∧ ¬ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute
              (fun θ => M - F_cond θ) (CodedSolution.silence : CodedSolution H R Unit)) := by
  intro σ
  set U := unifiedLocalTightCeiling dep lookahead c u knobs (1 / 16)
  set S_sil := ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
  obtain ⟨B, hB_top, hrest⟩ := unifiedSolution_local_tight_restartExpectedCost_le hC hw hK
  have hS_ne : S_sil ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2U_ne : 2 * U ≠ ⊤ := ne_top_of_lt (h2lt.trans hS_ne.lt_top)
  have hU_ne : U ≠ ⊤ := fun h => h2U_ne (by simp [h])
  have h2U_lt_S : 2 * U.toReal < S_sil.toReal := by
    have h := (ENNReal.toReal_lt_toReal h2U_ne hS_ne).mpr h2lt
    rwa [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  have hS_pos : 0 < S_sil.toReal := by
    have hcm : (0 : ℝ) < (c.missed : ℝ) := by exact_mod_cast hm
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hcm.le dep.rate_pos.le) (Real.exp_pos _).le)]
    exact mul_pos (mul_pos hcm dep.rate_pos) (Real.exp_pos _)
  set lam₀ : ℝ := (S_sil.toReal - 2 * U.toReal) / (8 * (B.toReal + 1))
  have hden_pos : 0 < 8 * (B.toReal + 1) := by linarith [ENNReal.toReal_nonneg (a := B)]
  have hlam₀_pos : 0 < lam₀ := div_pos (sub_pos.mpr h2U_lt_S) hden_pos
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hC.hu_nonneg hK.hvalid.adaptTime_pos
  refine ⟨lam₀, hlam₀_pos, fun {lam} hlam hlam_le => ?_⟩
  intro F_int F_cond
  set U_lam : ℝ≥0∞ := U + ENNReal.ofReal lam * B
  have hUlam_ne : U_lam ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hU_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top.ne⟩
  have hlamB_le : lam * B.toReal ≤ (S_sil.toReal - 2 * U.toReal) / 8 := by
    have h1 : lam * B.toReal ≤ lam₀ * (B.toReal + 1) :=
      mul_le_mul hlam_le (by linarith) ENNReal.toReal_nonneg hlam₀_pos.le
    have h2 : lam₀ * (B.toReal + 1) = (S_sil.toReal - 2 * U.toReal) / 8 := by
      dsimp only [lam₀]; field_simp [show B.toReal + 1 ≠ 0 by linarith]
    linarith
  have hUlam_r : U_lam.toReal ≤ U.toReal + (S_sil.toReal - 2 * U.toReal) / 8 := by
    rw [ENNReal.toReal_add hU_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
    linarith
  have h2Ulam_lt_S : 2 * U_lam < S_sil := by
    have h2ne : 2 * U_lam ≠ ⊤ := ENNReal.mul_ne_top (by simp) hUlam_ne
    rw [← ENNReal.toReal_lt_toReal h2ne hS_ne, ENNReal.toReal_mul,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    linarith
  have hcost_le : codedRestartExpectedCost dep lookahead c lam σ ≤ U_lam := hrest hlam
  have hFint := unifiedRestartRxFloor_pos dep hC.hR hm hlam
  have hFint_le : F_int ≤ U_lam :=
    (unifiedRestartRxFloor_le_codedRestartExpectedCost dep lookahead c hlam σ).trans hcost_le
  have hUlam_pos : 0 < U_lam := lt_of_lt_of_le hFint.1 hFint_le
  -- Part 1: Integrated Poisson-restart optimality & Silence refutation.
  have hPart1 : ∃ U_lam' : ℝ≥0∞, U_lam' < ⊤ ∧ 0 < F_int ∧ F_int < ⊤ ∧ U_lam' - F_int < U_lam'
      ∧ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam' - F_int) σ
      ∧ ¬ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam' - F_int)
          (CodedSolution.silence : CodedSolution H R Unit) := by
    refine ⟨U_lam, hUlam_ne.lt_top, hFint.1, hFint.2,
      ENNReal.sub_lt_self hUlam_ne hUlam_pos.ne' hFint.1.ne', ?_, ?_⟩
    · refine ⟨hcmp, fun _ τ _ => ?_⟩
      calc codedRestartExpectedCost dep lookahead c lam σ
          ≤ U_lam := hcost_le
        _ ≤ F_int + (U_lam - F_int) := le_add_tsub
        _ ≤ codedRestartExpectedCost dep lookahead c lam τ + (U_lam - F_int) :=
            add_le_add (unifiedRestartRxFloor_le_codedRestartExpectedCost dep lookahead c hlam τ)
              le_rfl
    · intro hsil
      have h1 := hsil.2 (Msg H R ℝ) σ hcmp
      have h2 : S_sil ≤ 2 * U_lam - F_int :=
        calc S_sil
            ≤ codedRestartExpectedCost dep lookahead c lam
                (CodedSolution.silence : CodedSolution H R Unit) :=
              unified_silence_restartExpectedCost_ge dep lookahead c hC.hR hlam
          _ ≤ codedRestartExpectedCost dep lookahead c lam σ + (U_lam - F_int) := h1
          _ ≤ U_lam + (U_lam - F_int) := add_le_add hcost_le le_rfl
          _ = 2 * U_lam - F_int := two_mul_sub_eq_add_sub hUlam_ne hFint_le
      exact not_lt_of_ge (h2.trans tsub_le_self) h2Ulam_lt_S
  -- Part 2: Pointwise per-θ beating of Silence on > 1/2 of the continuous hyperprior.
  have hm_cond : Measurable (codedCondRestartExpectedCost dep lookahead c lam σ) :=
    measurable_codedCondRestartExpectedCost dep lookahead c lam σ hcmp
  have hint_cond : ∫⁻ θ, codedCondRestartExpectedCost dep lookahead c lam σ θ ∂hyperMeasure
      ≤ U_lam := by
    rw [lintegral_codedCondRestartExpectedCost_eq dep lookahead c lam σ hcmp]; exact hcost_le
  have hPart2 : ∃ S_beat : Set (HyperSpace H R), MeasurableSet S_beat
      ∧ (1 / 2 : ℝ≥0∞) < hyperMeasure S_beat
      ∧ ∀ θ ∈ S_beat, codedCondRestartExpectedCost dep lookahead c lam σ θ
          < codedCondRestartExpectedCost dep lookahead c lam
              (CodedSolution.silence : CodedSolution H R Unit) θ := by
    let S_beat : Set (HyperSpace H R) :=
      {θ | codedCondRestartExpectedCost dep lookahead c lam σ θ < S_sil}
    have hm_Sb : MeasurableSet S_beat := measurableSet_lt hm_cond measurable_const
    have hcompl : S_beatᶜ = {θ | S_sil ≤ codedCondRestartExpectedCost dep lookahead c lam σ θ} := by
      ext θ; simp [S_beat]
    have hmarkov : S_sil * hyperMeasure S_beatᶜ ≤ U_lam := by
      rw [hcompl]
      exact (mul_meas_ge_le_lintegral₀ hm_cond.aemeasurable S_sil).trans hint_cond
    have hcompl_lt : hyperMeasure S_beatᶜ < (1 / 2 : ℝ≥0∞) := by
      have hmul_lt : S_sil * hyperMeasure S_beatᶜ < S_sil * (1 / 2 : ℝ≥0∞) := by
        have hU_lt_half : U_lam < S_sil * (1 / 2 : ℝ≥0∞) := by
          have hhalf_ne : S_sil * (1 / 2 : ℝ≥0∞) ≠ ⊤ :=
            ENNReal.mul_ne_top hS_ne (by simp)
          rw [← ENNReal.toReal_lt_toReal hUlam_ne hhalf_ne, ENNReal.toReal_mul,
            show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
          linarith
        exact lt_of_le_of_lt hmarkov hU_lt_half
      by_contra hge; push Not at hge
      exact not_le_of_gt hmul_lt (mul_le_mul_right hge S_sil)
    have hSb_gt : (1 / 2 : ℝ≥0∞) < hyperMeasure S_beat := by
      have hsum : hyperMeasure S_beat + hyperMeasure S_beatᶜ = 1 := by
        rw [measure_add_measure_compl hm_Sb, measure_univ]
      have hne_c : hyperMeasure S_beatᶜ ≠ ⊤ := measure_ne_top _ _
      have hne_b : hyperMeasure S_beat ≠ ⊤ := measure_ne_top _ _
      have h1 : (hyperMeasure S_beat).toReal + (hyperMeasure S_beatᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add hne_b hne_c, hsum]; simp
      have h2 : (hyperMeasure S_beatᶜ).toReal < 1 / 2 := by
        have := (ENNReal.toReal_lt_toReal hne_c (by simp)).mpr hcompl_lt
        simpa using this
      rw [← ENNReal.toReal_lt_toReal (by simp) hne_b]
      have : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
      linarith
    refine ⟨S_beat, hm_Sb, hSb_gt, fun θ hθ =>
      lt_of_lt_of_le hθ (unified_cond_silence_restartExpectedCost_ge dep lookahead c hC.hR hlam θ)⟩
  -- Part 3: Per-θ conditional optimality against 0 < F_cond θ < ⊤ refuting Silence.
  have hPart3 : ∃ (S_refute : Set (HyperSpace H R)) (M : ℝ≥0∞),
      MeasurableSet S_refute ∧ 0 < hyperMeasure S_refute ∧ M < ⊤
      ∧ (∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
          0 < F_cond θ ∧ F_cond θ < ⊤ ∧ M - F_cond θ < M)
      ∧ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute (fun θ => M - F_cond θ) σ
      ∧ ¬ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute
          (fun θ => M - F_cond θ) (CodedSolution.silence : CodedSolution H R Unit) := by
    set Mr : ℝ := (U.toReal + S_sil.toReal / 2) / 2
    have hMr_pos : 0 < Mr := by
      dsimp only [Mr]; linarith [ENNReal.toReal_nonneg (a := U)]
    set M : ℝ≥0∞ := ENNReal.ofReal Mr
    have hM_ne : M ≠ ⊤ := ENNReal.ofReal_ne_top
    have hM_pos : 0 < M := ENNReal.ofReal_pos.mpr hMr_pos
    have hUlam_lt_M : U_lam < M := by
      rw [← ENNReal.toReal_lt_toReal hUlam_ne hM_ne, ENNReal.toReal_ofReal hMr_pos.le]
      dsimp only [Mr]; linarith
    have h2M_lt_S : 2 * M < S_sil := by
      have h2M_ne : 2 * M ≠ ⊤ := ENNReal.mul_ne_top (by simp) hM_ne
      rw [← ENNReal.toReal_lt_toReal h2M_ne hS_ne, ENNReal.toReal_mul,
        show (2 : ℝ≥0∞).toReal = 2 by norm_num, ENNReal.toReal_ofReal hMr_pos.le]
      dsimp only [Mr]; linarith
    let S_refute : Set (HyperSpace H R) :=
      {θ | codedCondRestartExpectedCost dep lookahead c lam σ θ ≤ M}
    have hm_Sr : MeasurableSet S_refute := measurableSet_le hm_cond measurable_const
    have hcompl_sub : S_refuteᶜ
        ⊆ {θ | M ≤ codedCondRestartExpectedCost dep lookahead c lam σ θ} := fun θ hθ => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_refute, not_le] at hθ ⊢
      exact hθ.le
    have hmarkov : M * hyperMeasure S_refuteᶜ ≤ U_lam :=
      (mul_le_mul_right (measure_mono hcompl_sub) M).trans
        ((mul_meas_ge_le_lintegral₀ hm_cond.aemeasurable M).trans hint_cond)
    have hcompl_lt1 : hyperMeasure S_refuteᶜ < 1 := by
      have hmul_lt : M * hyperMeasure S_refuteᶜ < M * 1 := by
        rw [mul_one]; exact lt_of_le_of_lt hmarkov hUlam_lt_M
      by_contra hge; push Not at hge
      exact not_le_of_gt hmul_lt (mul_le_mul_right hge M)
    have hSr_pos : 0 < hyperMeasure S_refute := by
      by_contra h0
      have hzero : hyperMeasure S_refute = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hsum : hyperMeasure S_refute + hyperMeasure S_refuteᶜ = 1 := by
        rw [measure_add_measure_compl hm_Sr, measure_univ]
      rw [hzero, zero_add] at hsum
      exact hcompl_lt1.ne hsum
    have hF_ae : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
        0 < F_cond θ ∧ F_cond θ < ⊤ ∧ M - F_cond θ < M := by
      filter_upwards [unifiedCondRestartRxFloor_pos_ae dep hC.hR hm hlam] with θ hθ
      exact ⟨hθ.1, hθ.2, ENNReal.sub_lt_self hM_ne hM_pos.ne' hθ.1.ne'⟩
    have hopt : UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute
        (fun θ => M - F_cond θ) σ := by
      refine ⟨hcmp, fun _ τ _ => Eventually.of_forall fun θ hθ => ?_⟩
      calc codedCondRestartExpectedCost dep lookahead c lam σ θ
          ≤ M := hθ
        _ ≤ F_cond θ + (M - F_cond θ) := le_add_tsub
        _ ≤ codedCondRestartExpectedCost dep lookahead c lam τ θ + (M - F_cond θ) :=
            add_le_add (unifiedCondRestartRxFloor_le_codedCondRestartExpectedCost dep lookahead c
              hlam θ τ) le_rfl
    refine ⟨S_refute, M, hm_Sr, hSr_pos, hM_ne.lt_top, hF_ae, hopt, fun hsil => ?_⟩
    have hle_ae := hsil.2 (Msg H R ℝ) σ hcmp
    have hcomb : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∉ S_refute := by
      filter_upwards [hle_ae] with θ hle_θ hθS
      have hF_le_M : F_cond θ ≤ M :=
        (unifiedCondRestartRxFloor_le_codedCondRestartExpectedCost dep lookahead c hlam θ σ).trans
          hθS
      have h2 : S_sil ≤ 2 * M - F_cond θ :=
        calc S_sil
            ≤ codedCondRestartExpectedCost dep lookahead c lam
                (CodedSolution.silence : CodedSolution H R Unit) θ :=
              unified_cond_silence_restartExpectedCost_ge dep lookahead c hC.hR hlam θ
          _ ≤ codedCondRestartExpectedCost dep lookahead c lam σ θ + (M - F_cond θ) := hle_θ hθS
          _ ≤ M + (M - F_cond θ) := add_le_add hθS le_rfl
          _ = 2 * M - F_cond θ := two_mul_sub_eq_add_sub hM_ne hF_le_M
      exact not_lt_of_ge (h2.trans tsub_le_self) h2M_lt_S
    have hzero : hyperMeasure S_refute = 0 := by
      have h := ae_iff.mp hcomb; simpa only [not_not, Set.ofPred_mem_eq] using h
    exact hSr_pos.ne' hzero
  exact ⟨hPart1, hPart2, hPart3⟩

/-- **Zero-hypothesis all-6-nonzero integrated & per-`θ` Poisson-restart optimality and `Silence`
refutation on `48 kHz` single-speaker local audio (`R = 1`):**
with all 6 objective weights strictly positive (`c = ⟨1, 1 / 5000, 1, 1, 1, 1⟩`), delivers:
1. Integrated `UnifiedRestartOptimalWithin` against `0 < unifiedRestartRxFloor < ⊤` refuting
   `Silence`;
2. Pointwise per-`θ` strict beating of `Silence` on `1 / 2 < hyperMeasure S_beat`;
3. Per-`θ` `UnifiedCondRestartOptimalWithin` on positive-mass `S_refute` against
   `0 < unifiedCondRestartRxFloor θ < ⊤` a.e., formally refuting `Silence` — with zero extra
   hypotheses. -/
theorem exists_local_all6_restart_full_package_singleSpeaker {knobs : UnifiedKnobs ℝ}
    (hK : LocalKnobsContract knobs) (hcd_hi : knobs.clampDur ≤ 1 / 2) :
    let dep := localAudioWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u knobs
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      let F_int := unifiedRestartRxFloor dep c lam
      let F_cond := unifiedCondRestartRxFloor dep c lam
      (∃ U_lam : ℝ≥0∞, U_lam < ⊤ ∧ 0 < F_int ∧ F_int < ⊤ ∧ U_lam - F_int < U_lam
        ∧ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam - F_int) σ
        ∧ ¬ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam - F_int)
            (CodedSolution.silence : CodedSolution Unit 1 Unit))
      ∧ (∃ S_beat : Set (HyperSpace Unit 1), MeasurableSet S_beat
          ∧ (1 / 2 : ℝ≥0∞) < hyperMeasure S_beat
          ∧ ∀ θ ∈ S_beat,
              codedCondRestartExpectedCost dep lookahead c lam σ θ
                < codedCondRestartExpectedCost dep lookahead c lam
                    (CodedSolution.silence : CodedSolution Unit 1 Unit) θ)
      ∧ (∃ (S_refute : Set (HyperSpace Unit 1)) (M : ℝ≥0∞),
          MeasurableSet S_refute ∧ 0 < hyperMeasure S_refute ∧ M < ⊤
          ∧ (∀ᵐ θ : HyperSpace Unit 1 ∂hyperMeasure,
              0 < F_cond θ ∧ F_cond θ < ⊤ ∧ M - F_cond θ < M)
          ∧ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute (fun θ => M - F_cond θ) σ
          ∧ ¬ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute
              (fun θ => M - F_cond θ) (CodedSolution.silence : CodedSolution Unit 1 Unit)) := by
  intro dep lookahead c u σ
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;> (dsimp [dep, localAudioWitnessDep, lookahead]; norm_num)
  exact unifiedSolution_local_restart_full_package hC allSixLocalWeights_ok hK
    (by dsimp [c, allSixLocalWeights]; norm_num)
    (unifiedLocalTightCeiling_all6_lt_half_silence dep (by decide) (by decide) rfl
      (fun _ => rfl) (fun _ => rfl) rfl hK hcd_hi)

/-- **Zero-hypothesis all-6-nonzero integrated & per-`θ` Poisson-restart optimality and `Silence`
refutation on `48 kHz` TWO-SPEAKER local audio (`R = 2`, active `c.sync = 1`):**
delivers the exact same three zero-hypothesis all-6-nonzero certificates (integrated optimality
refuting `Silence`, `> 1 / 2` prior mass per-`θ` beating of `Silence`, and positive-mass per-`θ`
conditional optimality against `0 < unifiedCondRestartRxFloor θ < ⊤` refuting `Silence`) with
active inter-speaker sync weight `c.sync = 1`. -/
theorem exists_local_all6_restart_full_package_twoSpeaker {knobs : UnifiedKnobs ℝ}
    (hK : LocalKnobsContract knobs) (hcd_hi : knobs.clampDur ≤ 1 / 2) :
    let dep := localTwoSpeakerWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u knobs
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      let F_int := unifiedRestartRxFloor dep c lam
      let F_cond := unifiedCondRestartRxFloor dep c lam
      (∃ U_lam : ℝ≥0∞, U_lam < ⊤ ∧ 0 < F_int ∧ F_int < ⊤ ∧ U_lam - F_int < U_lam
        ∧ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam - F_int) σ
        ∧ ¬ UnifiedRestartOptimalWithin dep lookahead c u lam (U_lam - F_int)
            (CodedSolution.silence : CodedSolution Unit 2 Unit))
      ∧ (∃ S_beat : Set (HyperSpace Unit 2), MeasurableSet S_beat
          ∧ (1 / 2 : ℝ≥0∞) < hyperMeasure S_beat
          ∧ ∀ θ ∈ S_beat,
              codedCondRestartExpectedCost dep lookahead c lam σ θ
                < codedCondRestartExpectedCost dep lookahead c lam
                    (CodedSolution.silence : CodedSolution Unit 2 Unit) θ)
      ∧ (∃ (S_refute : Set (HyperSpace Unit 2)) (M : ℝ≥0∞),
          MeasurableSet S_refute ∧ 0 < hyperMeasure S_refute ∧ M < ⊤
          ∧ (∀ᵐ θ : HyperSpace Unit 2 ∂hyperMeasure,
              0 < F_cond θ ∧ F_cond θ < ⊤ ∧ M - F_cond θ < M)
          ∧ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute (fun θ => M - F_cond θ) σ
          ∧ ¬ UnifiedCondRestartOptimalWithin dep lookahead c u lam S_refute
              (fun θ => M - F_cond θ) (CodedSolution.silence : CodedSolution Unit 2 Unit)) := by
  intro dep lookahead c u σ
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;>
      (dsimp [dep, localTwoSpeakerWitnessDep, lookahead]; norm_num)
  exact unifiedSolution_local_restart_full_package hC allSixLocalWeights_ok hK
    (by dsimp [c, allSixLocalWeights]; norm_num)
    (unifiedLocalTightCeiling_all6_lt_half_silence dep (by decide) (by decide) rfl
      (fun _ => rfl) (fun _ => rfl) rfl hK hcd_hi)

end CondRestartSeparations

end Unisono.Solutions.Adaptive.Unified
