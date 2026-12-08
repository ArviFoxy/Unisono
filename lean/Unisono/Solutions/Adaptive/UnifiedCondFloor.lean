/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLower
public import Unisono.Solutions.Adaptive.UnifiedCondLaw

/-!
# Strictly Positive Per-Hyperparameter Conditional Bayes Floor on `UnifiedWorld`

Defines the per-hyperparameter conditional receiver hardware xrun Bayes oracle floor
`unifiedCondRxFloor dep c θ` on `UnifiedWorld` and proves:

1. **Unconditional per-`θ` Bayes lower bound (`unifiedCondRxFloor_le_leastExpectedCost`):**
   for every `θ : HyperSpace H R` and every `CodedSolution H R Msg` `τ` (with zero extra
   hypotheses), `unifiedCondRxFloor dep c θ ≤ τ.leastExpectedCost dynMeasure ...`.
2. **Almost-everywhere strict positivity (`unifiedCondRxFloor_pos_ae`):**
   whenever `0 < R` and `0 < c.missed`, `0 < unifiedCondRxFloor dep c θ` (and `< ⊤`) for
   `hyperMeasure`-almost-every `θ : HyperSpace H R`, via elementary fresh-regime slot coupling,
   pairwise-independent Chebyshev inequalities, and Borel–Cantelli.
3. **Upgraded `UnifiedConditionalOptimalWithin` with strictly positive per-`θ` floor:**
   certifies `unifiedSolution` with strictly tightened margin `U θ - unifiedCondRxFloor dep c θ`
   for both the unconditional `unifiedCondCeiling` and any sharp mute-rate ceiling
   `unifiedCondSharpCeiling ... (μ θ)`, including formal refutation of `CodedSolution.silence`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## 1. Definition, finiteness, and unconditional per-`θ` Bayes lower bound -/

section CondFloorDef

/-- Per-hyperparameter conditional receiver hardware xrun Bayes oracle floor on `UnifiedWorld`. -/
def unifiedCondRxFloor (dep : Deployment H R) (c : Weights) (θ : HyperSpace H R) : ℝ≥0∞ :=
  ⨆ M₀ : ℕ, limsup (fun n : ℕ => ∫⁻ ω : DynSpace H R,
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c (M₀ : ℝ) (fun k : ℕ => (k : ℝ) + 1) r n (θ, ω)
    ∂dynMeasure) atTop

private theorem avg_fin_const_local {R : ℕ} (hR : 0 < R) (b : ℝ≥0∞) :
    (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, b = b := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R), one_mul]

/-- Universal finite upper bound on `unifiedCondRxFloor dep c θ` for every `θ`. -/
theorem unifiedCondRxFloor_le (dep : Deployment H R) (c : Weights) (θ : HyperSpace H R) :
    unifiedCondRxFloor dep c θ
      ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) := by
  set B : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))
  refine iSup_le fun M₀ => ?_
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hTpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hpt : ∀ ω : DynSpace H R,
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        rxSpeakerObs dep c (M₀ : ℝ) (fun k : ℕ => (k : ℝ) + 1) r n (θ, ω) ≤ B := fun ω => by
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (M₀ : ℝ) (fun k : ℕ => (k : ℝ) + 1) r n (θ, ω)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ =>
            rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) hTpos r n (θ, ω)) _
      _ = B := avg_fin_const_local hR B
  calc ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          rxSpeakerObs dep c (M₀ : ℝ) (fun k : ℕ => (k : ℝ) + 1) r n (θ, ω) ∂dynMeasure
      ≤ ∫⁻ _ω : DynSpace H R, B ∂dynMeasure := lintegral_mono hpt
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- `unifiedCondRxFloor dep c θ` is strictly finite for every `θ : HyperSpace H R`. -/
theorem unifiedCondRxFloor_lt_top (dep : Deployment H R) (c : Weights) (θ : HyperSpace H R) :
    unifiedCondRxFloor dep c θ < ⊤ :=
  lt_of_le_of_lt (unifiedCondRxFloor_le dep c θ)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

/-- **Unconditional per-`θ` Bayes lower bound on `UnifiedWorld`:**
for EVERY hyperparameter realization `θ : HyperSpace H R`, EVERY message type `Msg`, and EVERY
`CodedSolution H R Msg` `τ` (with no measurability, `CarriesFramesOn`, `WithinStep`, or budget
hypotheses required), `unifiedCondRxFloor dep c θ` lower-bounds `τ`'s conditional-on-`θ`
`leastExpectedCost` under `dynMeasure`. -/
theorem unifiedCondRxFloor_le_leastExpectedCost [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (θ : HyperSpace H R) {Msg : Type}
    (τ : CodedSolution H R Msg) :
    unifiedCondRxFloor dep c θ
      ≤ τ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedCondRxFloor]
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  set B : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate))
  have hB_ne_top : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine iSup_le fun M₀ => ?_
  let obs : ℕ → DynSpace H R → ℝ≥0∞ := fun n ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (θ, ω)
  have hbdd : ∀ n ω, obs n ω ≤ B := fun n ω => by
    dsimp only [obs]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (θ, ω)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ =>
            rxSpeakerObs_le_bound dep c (Nat.cast_nonneg M₀) hTpos r n (θ, ω)) _
      _ = B := avg_fin_const_local hR B
  have hpart : ∀ ω tn,
      (c.missed : ℝ≥0∞) * (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => (missedAt (τ.plays (Sample.buildWorld θ ω dep) lookahead r) k : ℝ≥0∞)) tn
        ≤ (Sample.buildWorld θ ω dep).accruedCost
            (τ.plays (Sample.buildWorld θ ω dep) lookahead) c tn := fun ω tn => by
    unfold World.accruedCost
    exact le_add_self.trans (le_add_right le_rfl)
  have hpath : ∀ᵐ ω ∂dynMeasure, ∀ n, obs n ω
      ≤ ((c.missed : ℝ≥0∞) * (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => (missedAt (τ.plays (Sample.buildWorld θ ω dep) lookahead r) k : ℝ≥0∞)) (T n))
        / ENNReal.ofReal (T n) := by
    refine Eventually.of_forall fun ω n => ?_
    set w := Sample.buildWorld θ ω dep
    set plays := τ.plays w lookahead
    have hsum_le : ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (θ, ω)
        ≤ ∑ r : Fin R, ((c.missed : ℝ≥0∞) * (∑' k : ℕ, if (w.speaker r).out k < T n
            then (missedAt (plays r) k : ℝ≥0∞) else 0)) / ENNReal.ofReal (T n) :=
      Finset.sum_le_sum fun r _ => rxSpeakerObs_le_speaker_missed dep c (M₀ : ℝ) T τ lookahead r n
        (θ, ω)
    dsimp only [obs]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxSpeakerObs dep c (M₀ : ℝ) T r n (θ, ω)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ((c.missed : ℝ≥0∞) * (∑' k : ℕ, if (w.speaker r).out k < T n
            then (missedAt (plays r) k : ℝ≥0∞) else 0)) / ENNReal.ofReal (T n) :=
          mul_le_mul_right hsum_le _
      _ = ((c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n))
            / ENNReal.ofReal (T n) := by
          unfold World.accruedOutputs
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
  exact τ.limsup_lintegral_le_leastExpectedCost_of_part (P := dynMeasure)
    (world := fun ω => Sample.buildWorld θ ω dep) (lookahead := lookahead) (c := c)
    hT hB_ne_top hbdd hpart hpath

end CondFloorDef

/-! ## 2. Fresh-regime slot independence, Chebyshev, and Borel–Cantelli on `HyperSpace` -/

section FreshSlotAE

/-- Elementary Chebyshev lower-tail bound for a finite sum of pairwise-independent events `E i`
of common probability `p ∈ (0, 1]`. -/
private theorem chebyshev_pairwise_indep_lower
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [DecidableEq ι] (s : Finset ι) (E : ι → Set α) (hEm : ∀ i ∈ s, MeasurableSet (E i))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hprob : ∀ i ∈ s, μ (E i) = ENNReal.ofReal p)
    (hindep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (E i ∩ E j) = μ (E i) * μ (E j)) :
    μ {x | (∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x) < (p / 2) * (s.card : ℝ)}
      ≤ ENNReal.ofReal (4 / (p * (s.card : ℝ))) := by
  by_cases hs : s = ∅
  · subst hs
    have hempty : {x : α | (0 : ℝ) < (p / 2) * 0} = ∅ := by ext x; simp
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, hempty, measure_empty, zero_le]
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hs)
  let A : Set α := {x | (∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x) < (p / 2) * (s.card : ℝ)}
  have hX_meas : Measurable fun x : α => ∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x :=
    Finset.measurable_sum s fun i hi => measurable_const.indicator (hEm i hi)
  have hAm : MeasurableSet A := measurableSet_lt hX_meas measurable_const
  let f : ι → α → ℝ := fun i x => (E i).indicator (fun _ => (1 : ℝ)) x - p
  have hf_meas : ∀ i ∈ s, Measurable (f i) := fun i hi =>
    (measurable_const.indicator (hEm i hi)).sub measurable_const
  have hf_bdd : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ 1 := fun i _ x => by
    rw [Real.norm_eq_abs]; dsimp only [f]
    by_cases hx : x ∈ E i
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (by linarith)]; linarith
    · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_pos hp0]; exact hp1
  have hreal_prob : ∀ i ∈ s, μ.real (E i) = p := fun i hi => by
    rw [Measure.real, hprob i hi, ENNReal.toReal_ofReal hp0.le]
  have hpair_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ := fun i hi j hj =>
    Integrable.of_bound ((hf_meas i hi).mul (hf_meas j hj)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        calc ‖f i x‖ * ‖f j x‖ ≤ 1 * 1 := mul_le_mul (hf_bdd i hi x) (hf_bdd j hj x)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hpair_val : ∀ i ∈ s, ∀ j ∈ s,
      ∫ x, f i x * f j x ∂μ = if i = j then p * (1 - p) else 0 := fun i hi j hj => by
    have hrew : (fun x => f i x * f j x)
        = fun x => ((E i ∩ E j).indicator (fun _ => (1 : ℝ)) x
            - p * (E i).indicator (fun _ => (1 : ℝ)) x)
            - p * (E j).indicator (fun _ => (1 : ℝ)) x + p * p := funext fun x => by
      dsimp only [f]
      by_cases hxi : x ∈ E i <;> by_cases hxj : x ∈ E j
      · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxj,
          Set.indicator_of_mem (⟨hxi, hxj⟩ : x ∈ E i ∩ E j)]; ring
      · rw [Set.indicator_of_mem hxi, Set.indicator_of_notMem hxj,
          Set.indicator_of_notMem (fun h : x ∈ E i ∩ E j => hxj h.2)]; ring
      · rw [Set.indicator_of_notMem hxi, Set.indicator_of_mem hxj,
          Set.indicator_of_notMem (fun h : x ∈ E i ∩ E j => hxi h.1)]; ring
      · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxj,
          Set.indicator_of_notMem (fun h : x ∈ E i ∩ E j => hxi h.1)]; ring
    have hIij : Integrable (fun x => (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x) μ :=
      (integrable_const (1 : ℝ)).indicator ((hEm i hi).inter (hEm j hj))
    have hIi : Integrable (fun x => p * (E i).indicator (fun _ => (1 : ℝ)) x) μ :=
      ((integrable_const (1 : ℝ)).indicator (hEm i hi)).const_mul p
    have hIj : Integrable (fun x => p * (E j).indicator (fun _ => (1 : ℝ)) x) μ :=
      ((integrable_const (1 : ℝ)).indicator (hEm j hj)).const_mul p
    have hsub1 : Integrable (fun x => (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x
        - p * (E i).indicator (fun _ => (1 : ℝ)) x) μ := hIij.sub hIi
    have hsub2 : Integrable (fun x => ((E i ∩ E j).indicator (fun _ => (1 : ℝ)) x
        - p * (E i).indicator (fun _ => (1 : ℝ)) x)
        - p * (E j).indicator (fun _ => (1 : ℝ)) x) μ := hsub1.sub hIj
    have hind1 : ∀ T : Set α, MeasurableSet T →
        ∫ a, T.indicator (fun _ => (1 : ℝ)) a ∂μ = μ.real T := fun T hT => by
      simpa [smul_eq_mul] using integral_indicator_const (1 : ℝ) hT
    rw [hrew, integral_add hsub2 (integrable_const _),
      integral_sub hsub1 hIj, integral_sub hIij hIi,
      integral_const_mul, integral_const_mul,
      hind1 _ ((hEm i hi).inter (hEm j hj)),
      hind1 _ (hEm i hi), hind1 _ (hEm j hj),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hreal_prob i hi, hreal_prob j hj]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Set.inter_self, hreal_prob i hi]; ring
    · rw [ite_eq_right hij, Measure.real, hindep i hi j hj hij, hprob i hi, hprob j hj,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le]; ring
  have hint_sum : ∀ (t : Finset ι) (g : ι → α → ℝ),
      (∀ a ∈ t, Integrable (g a) μ) → Integrable (fun x => ∑ a ∈ t, g a x) μ := by
    intro t g hg
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
    | insert a t ha ih =>
      have hfun : (fun x => ∑ b ∈ insert a t, g b x) = fun x => g a x + ∑ b ∈ t, g b x :=
        funext fun x => Finset.sum_insert ha
      rw [hfun]
      exact (hg a (Finset.mem_insert_self a t)).add
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  have hint_eq_sum : ∀ (t : Finset ι) (g : ι → α → ℝ),
      (∀ a ∈ t, Integrable (g a) μ) →
      ∫ x, (∑ a ∈ t, g a x) ∂μ = ∑ a ∈ t, ∫ x, g a x ∂μ := by
    intro t g hg
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hfun : (fun x => ∑ b ∈ insert a t, g b x) = fun x => g a x + ∑ b ∈ t, g b x :=
        funext fun x => Finset.sum_insert ha
      have h_int_a : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
      have h_int_t : Integrable (fun x => ∑ b ∈ t, g b x) μ :=
        hint_sum t g fun b hb => hg b (Finset.mem_insert_of_mem hb)
      rw [hfun, Finset.sum_insert ha, integral_add h_int_a h_int_t,
        ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]
  have hsum_sq_int : Integrable (fun x => (∑ i ∈ s, f i x) ^ 2) μ := by
    have hrew : (fun x => (∑ i ∈ s, f i x) ^ 2) = fun x => ∑ i ∈ s, ∑ j ∈ s, f i x * f j x :=
      funext fun x => by rw [sq, Finset.sum_mul_sum]
    rw [hrew]
    exact hint_sum s (fun i x => ∑ j ∈ s, f i x * f j x) fun i hi =>
      hint_sum s (fun j x => f i x * f j x) fun j hj => hpair_int i hi j hj
  have hvar_eq : ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ = (s.card : ℝ) * (p * (1 - p)) := by
    have hrew : (fun x => (∑ i ∈ s, f i x) ^ 2) = fun x => ∑ i ∈ s, ∑ j ∈ s, f i x * f j x :=
      funext fun x => by rw [sq, Finset.sum_mul_sum]
    rw [hrew, hint_eq_sum s (fun i x => ∑ j ∈ s, f i x * f j x) fun i hi =>
      hint_sum s (fun j x => f i x * f j x) fun j hj => hpair_int i hi j hj]
    have hinner : ∀ i ∈ s, ∫ x, (∑ j ∈ s, f i x * f j x) ∂μ = p * (1 - p) := fun i hi => by
      rw [hint_eq_sum s (fun j x => f i x * f j x) fun j hj => hpair_int i hi j hj]
      calc ∑ j ∈ s, ∫ x, f i x * f j x ∂μ
          = ∑ j ∈ s, if i = j then p * (1 - p) else 0 :=
            Finset.sum_congr rfl fun j hj => hpair_val i hi j hj
        _ = p * (1 - p) := by simp [hi]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hvar_le : ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ ≤ p * (s.card : ℝ) := by
    rw [hvar_eq]
    have h1 : p * (1 - p) ≤ p := by nlinarith
    nlinarith [hs_pos]
  have hmarkov : ((p / 2) * (s.card : ℝ)) ^ 2 * μ.real A ≤ p * (s.card : ℝ) := by
    calc ((p / 2) * (s.card : ℝ)) ^ 2 * μ.real A
        = ∫ _x in A, ((p / 2) * (s.card : ℝ)) ^ 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in A, (∑ i ∈ s, f i x) ^ 2 ∂μ := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hsum_sq_int.integrableOn
            hAm fun x hx => ?_
          have hfx : ∑ i ∈ s, f i x
              = (∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x) - p * (s.card : ℝ) := by
            simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hlt : ∑ i ∈ s, f i x < -((p / 2) * (s.card : ℝ)) := by
            have hx' : (∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x) < (p / 2) * (s.card : ℝ) :=
              hx
            linarith
          have hpos : 0 < (p / 2) * (s.card : ℝ) := by positivity
          nlinarith
      _ ≤ ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ :=
          setIntegral_le_integral hsum_sq_int (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ p * (s.card : ℝ) := hvar_le
  have hden_pos : 0 < ((p / 2) * (s.card : ℝ)) ^ 2 := by positivity
  have hreal_le : μ.real A ≤ 4 / (p * (s.card : ℝ)) := by
    have h1 := (le_div_iff₀' hden_pos).mpr hmarkov
    have h2 : p * (s.card : ℝ) / ((p / 2) * (s.card : ℝ)) ^ 2 = 4 / (p * (s.card : ℝ)) := by
      field_simp [hp0.ne', hs_pos.ne']; ring
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Fresh-regime switch-free slot event on `Cells`: at least one switch occurs in
`[2q * L₀, (2q + 1) * L₀]` and zero switches occur in `[(2q + 1) * L₀, (2q + 2) * L₀]`. -/
def freshSlotEvent (L₀ lam : ℝ) (q : ℕ) : Set Cells :=
  {sw : Cells |
    1 ≤ pausedPath sw (lam * (((2 * q + 1 : ℕ) : ℝ) * L₀))
          - pausedPath sw (lam * (((2 * q : ℕ) : ℝ) * L₀))
    ∧ pausedPath sw (lam * (((2 * q + 2 : ℕ) : ℝ) * L₀))
        - pausedPath sw (lam * (((2 * q + 1 : ℕ) : ℝ) * L₀)) = 0}

private theorem measurableSet_freshSlotEvent (L₀ lam : ℝ) (q : ℕ) :
    MeasurableSet (freshSlotEvent L₀ lam q) :=
  (measurableSet_le measurable_const
    ((measurable_pausedPath _).sub (measurable_pausedPath _))).inter
  (((measurable_pausedPath _).sub (measurable_pausedPath _)) (measurableSet_singleton 0))

private theorem freshSlot_regime_strictMono {L₀ lam : ℝ} (hL₀ : 0 < L₀) (hlam : 0 < lam)
    {sw : Cells} {q₁ q₂ : ℕ} (hq : q₁ < q₂)
    (h1 : sw ∈ freshSlotEvent L₀ lam q₁) (h2 : sw ∈ freshSlotEvent L₀ lam q₂) :
    ⌊pausedPath sw (lam * (((2 * q₁ + 1 : ℕ) : ℝ) * L₀))⌋
      < ⌊pausedPath sw (lam * (((2 * q₂ + 1 : ℕ) : ℝ) * L₀))⌋ := by
  have heq1 : pausedPath sw (lam * (((2 * q₁ + 2 : ℕ) : ℝ) * L₀))
      = pausedPath sw (lam * (((2 * q₁ + 1 : ℕ) : ℝ) * L₀)) := sub_eq_zero.mp h1.2
  have hle_t : lam * (((2 * q₁ + 2 : ℕ) : ℝ) * L₀) ≤ lam * (((2 * q₂ : ℕ) : ℝ) * L₀) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL₀.le) hlam.le
    exact_mod_cast (show 2 * q₁ + 2 ≤ 2 * q₂ by omega)
  have hmono : pausedPath sw (lam * (((2 * q₁ + 1 : ℕ) : ℝ) * L₀))
      ≤ pausedPath sw (lam * (((2 * q₂ : ℕ) : ℝ) * L₀)) := by
    rw [← heq1]; exact pausedPath_monotone sw hle_t
  have hstep : pausedPath sw (lam * (((2 * q₁ + 1 : ℕ) : ℝ) * L₀)) + 1
      ≤ pausedPath sw (lam * (((2 * q₂ + 1 : ℕ) : ℝ) * L₀)) := by linarith [h2.1]
  have hfl : ⌊pausedPath sw (lam * (((2 * q₁ + 1 : ℕ) : ℝ) * L₀))⌋ + 1
      ≤ ⌊pausedPath sw (lam * (((2 * q₂ + 1 : ℕ) : ℝ) * L₀))⌋ := by
    rw [← Int.floor_add_one]; exact Int.floor_mono hstep
  omega

private theorem pauseLaw_dirac_one_zero_pos (r : ℝ≥0) :
    0 < pauseLaw r (Measure.dirac (1 : ℝ)) {0} := by
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  refine lt_of_lt_of_le ?_
    (le_tsum (f := fun n : ℕ => (poissonMeasure r {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0)
  rw [smul_apply, smul_eq_mul, sumLaw, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
    mul_one, poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private theorem pauseLaw_dirac_one_Ici_one_pos {r : ℝ≥0} (hr : 0 < r) :
    0 < pauseLaw r (Measure.dirac (1 : ℝ)) (Set.Ici 1) := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ici]
  refine lt_of_lt_of_le ?_
    (le_tsum (f := fun n : ℕ =>
      (poissonMeasure r {n} • sumLaw (Measure.dirac (1 : ℝ)) n) (Set.Ici 1)) 1)
  have hsum1 : sumLaw (Measure.dirac (1 : ℝ)) 1 = Measure.dirac (1 : ℝ) := by simp [sumLaw]
  rw [smul_apply, smul_eq_mul, hsum1,
    Measure.dirac_apply_of_mem (Set.mem_Ici.mpr (le_refl (1 : ℝ))), mul_one,
    poissonMeasure_singleton]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (NNReal.coe_pos.mpr hr))

private theorem pauseLaw_dirac_one_isProb (r : ℝ≥0) :
    IsProbabilityMeasure (pauseLaw r (Measure.dirac (1 : ℝ))) := by
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp)
    (show (0 : ℝ) ≤ (r : ℝ) from r.coe_nonneg)
  have hr : Real.toNNReal (((1 : ℝ≥0) : ℝ) * ((r : ℝ) - 0)) = r := by
    simp [Real.toNNReal_coe]
  rw [hr] at hlaw
  refine ⟨?_⟩
  have hm : Measurable fun sw : Cells => pausedPath sw (r : ℝ) - pausedPath sw 0 :=
    (measurable_pausedPath (r : ℝ)).sub (measurable_pausedPath 0)
  have hmap : Measure.map (fun sw : Cells => pausedPath sw (r : ℝ) - pausedPath sw 0)
      (cellsLaw 1 (Measure.dirac (1 : ℝ))) = pauseLaw r (Measure.dirac (1 : ℝ)) := hlaw.map_eq
  rw [← hmap, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

private def freshSlotProb (Δ : ℝ) : ℝ :=
  (pauseLaw (Real.toNNReal Δ) (Measure.dirac (1 : ℝ)) (Set.Ici 1)
    * pauseLaw (Real.toNNReal Δ) (Measure.dirac (1 : ℝ)) {0}).toReal

private theorem freshSlotProb_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < freshSlotProb Δ := by
  have hr : 0 < Real.toNNReal Δ := Real.toNNReal_pos.mpr hΔ
  have _ : IsProbabilityMeasure (pauseLaw (Real.toNNReal Δ) (Measure.dirac (1 : ℝ))) :=
    pauseLaw_dirac_one_isProb _
  unfold freshSlotProb
  refine ENNReal.toReal_pos ?_ (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  exact (ENNReal.mul_pos (pauseLaw_dirac_one_Ici_one_pos hr).ne'
    (pauseLaw_dirac_one_zero_pos _).ne').ne'

private theorem freshSlotProb_le_one (Δ : ℝ) : freshSlotProb Δ ≤ 1 := by
  have _ : IsProbabilityMeasure (pauseLaw (Real.toNNReal Δ) (Measure.dirac (1 : ℝ))) :=
    pauseLaw_dirac_one_isProb _
  unfold freshSlotProb
  have hle : pauseLaw (Real.toNNReal Δ) (Measure.dirac (1 : ℝ)) (Set.Ici 1)
      * pauseLaw (Real.toNNReal Δ) (Measure.dirac (1 : ℝ)) {0} ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul' prob_le_one prob_le_one
      _ = 1 := one_mul 1
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private theorem cellsLaw_freshSlotEvent_eq {L₀ lam : ℝ} (hL₀ : 0 < L₀) (hlam : 0 < lam) (q : ℕ) :
    cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam q)
      = ENNReal.ofReal (freshSlotProb (lam * L₀)) := by
  set μ := cellsLaw 1 (Measure.dirac (1 : ℝ))
  let t : Fin 3 → ℝ := ![lam * (((2 * q : ℕ) : ℝ) * L₀),
    lam * (((2 * q + 1 : ℕ) : ℝ) * L₀), lam * (((2 * q + 2 : ℕ) : ℝ) * L₀)]
  have ht : Monotone t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try exact le_rfl
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL₀.le) hlam.le
      exact_mod_cast Nat.le_succ (2 * q)
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL₀.le) hlam.le
      exact_mod_cast (show 2 * q ≤ 2 * q + 2 by omega)
    · exact absurd hab (by decide)
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL₀.le) hlam.le
      exact_mod_cast Nat.le_succ (2 * q + 1)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  have hind := hasIndepIncrements_pausedPath 1 (Measure.dirac (1 : ℝ)) (by simp) 2 t ht
  let sets : Fin 2 → Set ℝ := ![Set.Ici 1, {0}]
  have hsm : ∀ i : Fin 2, MeasurableSet (sets i) := fun i => by
    fin_cases i
    · exact measurableSet_Ici
    · exact measurableSet_singleton 0
  have hpre : freshSlotEvent L₀ lam q
      = ⋂ i ∈ (Finset.univ : Finset (Fin 2)),
          (fun sw : Cells => pausedPath sw (t i.succ) - pausedPath sw (t i.castSucc))
            ⁻¹' sets i := by
    ext sw
    simp only [freshSlotEvent, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Fin.forall_fin_two, Set.mem_preimage, sets, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two,
      Fin.castSucc_one, Set.mem_Ici, Set.mem_singleton_iff]
    rfl
  rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) Finset.univ (fun i _ => hsm i),
    Fin.prod_univ_two]
  have hlaw0 := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp)
    (ht (Fin.castSucc_lt_succ (i := (0 : Fin 2))).le)
  have hlaw1 := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp)
    (ht (Fin.castSucc_lt_succ (i := (1 : Fin 2))).le)
  have hspan0 : ((1 : ℝ≥0) : ℝ) * (t (0 : Fin 2).succ - t (0 : Fin 2).castSucc) = lam * L₀ := by
    simp only [t, NNReal.coe_one, one_mul, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  have hspan1 : ((1 : ℝ≥0) : ℝ) * (t (1 : Fin 2).succ - t (1 : Fin 2).castSucc) = lam * L₀ := by
    simp only [t, NNReal.coe_one, one_mul, Fin.succ_one_eq_two, Fin.castSucc_one]
    change lam * (((2 * q + 2 : ℕ) : ℝ) * L₀) - lam * (((2 * q + 1 : ℕ) : ℝ) * L₀) = lam * L₀
    push_cast; ring
  rw [hspan0] at hlaw0; rw [hspan1] at hlaw1
  have hm0 : μ ((fun sw : Cells => pausedPath sw (t (0 : Fin 2).succ)
        - pausedPath sw (t (0 : Fin 2).castSucc)) ⁻¹' Set.Ici 1)
      = pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ)) (Set.Ici 1) := by
    have hmeas : Measurable fun sw : Cells =>
        pausedPath sw (t (0 : Fin 2).succ) - pausedPath sw (t (0 : Fin 2).castSucc) :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hmap : Measure.map (fun sw : Cells =>
        pausedPath sw (t (0 : Fin 2).succ) - pausedPath sw (t (0 : Fin 2).castSucc)) μ
        = pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ)) := hlaw0.map_eq
    rw [← hmap, Measure.map_apply hmeas measurableSet_Ici]
  have hm1 : μ ((fun sw : Cells => pausedPath sw (t (1 : Fin 2).succ)
        - pausedPath sw (t (1 : Fin 2).castSucc)) ⁻¹' {0})
      = pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ)) {0} := by
    have hmeas : Measurable fun sw : Cells =>
        pausedPath sw (t (1 : Fin 2).succ) - pausedPath sw (t (1 : Fin 2).castSucc) :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hmap : Measure.map (fun sw : Cells =>
        pausedPath sw (t (1 : Fin 2).succ) - pausedPath sw (t (1 : Fin 2).castSucc)) μ
        = pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ)) := hlaw1.map_eq
    rw [← hmap, Measure.map_apply hmeas (measurableSet_singleton 0)]
  change μ ((fun sw : Cells => pausedPath sw (t (0 : Fin 2).succ)
        - pausedPath sw (t (0 : Fin 2).castSucc)) ⁻¹' Set.Ici 1)
      * μ ((fun sw : Cells => pausedPath sw (t (1 : Fin 2).succ)
        - pausedPath sw (t (1 : Fin 2).castSucc)) ⁻¹' {0}) = _
  rw [hm0, hm1]
  have _ : IsProbabilityMeasure (pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ))) :=
    pauseLaw_dirac_one_isProb _
  unfold freshSlotProb
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]

private theorem cellsLaw_freshSlotEvent_indep {L₀ lam : ℝ} (hL₀ : 0 < L₀) (hlam : 0 < lam)
    {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam q₁ ∩ freshSlotEvent L₀ lam q₂)
      = cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam q₁)
        * cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam q₂) := by
  suffices hlt : ∀ a b : ℕ, a < b →
      cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam a ∩ freshSlotEvent L₀ lam b)
        = cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam a)
          * cellsLaw 1 (Measure.dirac (1 : ℝ)) (freshSlotEvent L₀ lam b) by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt q₁ q₂ h
    · rw [Set.inter_comm, mul_comm]; exact hlt q₂ q₁ h
  intro a b hab
  set μ := cellsLaw 1 (Measure.dirac (1 : ℝ))
  let pts : Fin 6 → ℕ := ![2 * a, 2 * a + 1, 2 * a + 2, 2 * b, 2 * b + 1, 2 * b + 2]
  have hpts_mono : Monotone pts := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    fin_cases i <;> fin_cases j <;>
      simp [pts] at hij' ⊢ <;> omega
  let t : Fin 6 → ℝ := fun i => lam * ((pts i : ℝ) * L₀)
  have ht : Monotone t := fun i j hij =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hpts_mono hij) hL₀.le)
      hlam.le
  have hind := hasIndepIncrements_pausedPath 1 (Measure.dirac (1 : ℝ)) (by simp) 5 t ht
  let sets : Fin 5 → Set ℝ := ![Set.Ici 1, {0}, Set.univ, Set.Ici 1, {0}]
  have hsm : ∀ i : Fin 5, MeasurableSet (sets i) := fun i => by
    fin_cases i
    · exact measurableSet_Ici
    · exact measurableSet_singleton 0
    · exact MeasurableSet.univ
    · exact measurableSet_Ici
    · exact measurableSet_singleton 0
  have hpre : freshSlotEvent L₀ lam a ∩ freshSlotEvent L₀ lam b
      = ⋂ i ∈ (Finset.univ : Finset (Fin 5)),
          (fun sw : Cells => pausedPath sw (t i.succ) - pausedPath sw (t i.castSucc))
            ⁻¹' sets i := by
    ext sw
    simp only [freshSlotEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Finset.mem_univ, forall_true_left, Fin.forall_fin_succ, Fin.isValue, Set.mem_preimage,
      IsEmpty.forall_iff, and_true, sets, t, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Fin.succ_one_eq_two, Fin.castSucc_one, Set.mem_Ici, Set.mem_singleton_iff]
    tauto
  rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) Finset.univ (fun i _ => hsm i),
    Fin.prod_univ_five]
  have hmeas_i : ∀ (i : Fin 5) (S : Set ℝ) (hSm : MeasurableSet S)
      (hdiff : ((1 : ℝ≥0) : ℝ) * (t i.succ - t i.castSucc) = lam * L₀),
      μ ((fun sw : Cells => pausedPath sw (t i.succ) - pausedPath sw (t i.castSucc)) ⁻¹' S)
        = pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ)) S := fun i S hSm hdiff => by
    have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp)
      (ht (Fin.castSucc_lt_succ (i := i)).le)
    rw [hdiff] at hlaw
    have hmeas : Measurable fun sw : Cells =>
        pausedPath sw (t i.succ) - pausedPath sw (t i.castSucc) :=
      (measurable_pausedPath _).sub (measurable_pausedPath _)
    have hmap : Measure.map (fun sw : Cells =>
        pausedPath sw (t i.succ) - pausedPath sw (t i.castSucc)) μ
        = pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ)) := hlaw.map_eq
    rw [← hmap, Measure.map_apply hmeas hSm]
  have hd0 : ((1 : ℝ≥0) : ℝ) * (t (0 : Fin 5).succ - t (0 : Fin 5).castSucc) = lam * L₀ := by
    simp only [t, pts, NNReal.coe_one, one_mul, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
  have hd1 : ((1 : ℝ≥0) : ℝ) * (t (1 : Fin 5).succ - t (1 : Fin 5).castSucc) = lam * L₀ := by
    simp only [t, pts, NNReal.coe_one, one_mul, Fin.succ_one_eq_two, Fin.castSucc_one]
    change lam * (((2 * a + 2 : ℕ) : ℝ) * L₀) - lam * (((2 * a + 1 : ℕ) : ℝ) * L₀) = lam * L₀
    push_cast; ring
  have hd3 : ((1 : ℝ≥0) : ℝ) * (t (3 : Fin 5).succ - t (3 : Fin 5).castSucc) = lam * L₀ := by
    simp only [t, pts, NNReal.coe_one, one_mul]
    change lam * (((2 * b + 1 : ℕ) : ℝ) * L₀) - lam * (((2 * b : ℕ) : ℝ) * L₀) = lam * L₀
    push_cast; ring
  have hd4 : ((1 : ℝ≥0) : ℝ) * (t (4 : Fin 5).succ - t (4 : Fin 5).castSucc) = lam * L₀ := by
    simp only [t, pts, NNReal.coe_one, one_mul]
    change lam * (((2 * b + 2 : ℕ) : ℝ) * L₀) - lam * (((2 * b + 1 : ℕ) : ℝ) * L₀) = lam * L₀
    push_cast; ring
  have hm2 : μ ((fun sw : Cells => pausedPath sw (t (2 : Fin 5).succ)
        - pausedPath sw (t (2 : Fin 5).castSucc)) ⁻¹' sets 2) = 1 := by
    have : sets 2 = Set.univ := rfl
    rw [this, Set.preimage_univ, measure_univ]
  change μ ((fun sw : Cells => pausedPath sw (t (0 : Fin 5).succ)
        - pausedPath sw (t (0 : Fin 5).castSucc)) ⁻¹' Set.Ici 1)
      * μ ((fun sw : Cells => pausedPath sw (t (1 : Fin 5).succ)
        - pausedPath sw (t (1 : Fin 5).castSucc)) ⁻¹' {0})
      * μ ((fun sw : Cells => pausedPath sw (t (2 : Fin 5).succ)
        - pausedPath sw (t (2 : Fin 5).castSucc)) ⁻¹' sets 2)
      * μ ((fun sw : Cells => pausedPath sw (t (3 : Fin 5).succ)
        - pausedPath sw (t (3 : Fin 5).castSucc)) ⁻¹' Set.Ici 1)
      * μ ((fun sw : Cells => pausedPath sw (t (4 : Fin 5).succ)
        - pausedPath sw (t (4 : Fin 5).castSucc)) ⁻¹' {0}) = _
  rw [hmeas_i 0 (Set.Ici 1) measurableSet_Ici hd0,
    hmeas_i 1 {0} (measurableSet_singleton 0) hd1, hm2, mul_one,
    hmeas_i 3 (Set.Ici 1) measurableSet_Ici hd3,
    hmeas_i 4 {0} (measurableSet_singleton 0) hd4,
    cellsLaw_freshSlotEvent_eq hL₀ hlam a, cellsLaw_freshSlotEvent_eq hL₀ hlam b]
  have _ : IsProbabilityMeasure (pauseLaw (Real.toNNReal (lam * L₀)) (Measure.dirac (1 : ℝ))) :=
    pauseLaw_dirac_one_isProb _
  unfold freshSlotProb
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  ring

private theorem tsum_ofReal_div_two_pow_ne_top {C : ℝ} (hC : 0 ≤ C) :
    (∑' k : ℕ, ENNReal.ofReal (C / ((2 ^ k : ℕ) : ℝ))) ≠ ⊤ := by
  have hrew : ∀ k : ℕ, C / ((2 ^ k : ℕ) : ℝ) = C * ((1 / 2 : ℝ) ^ k) := fun k => by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_eq_mul_inv]
  simp_rw [hrew]
  have hs : Summable fun k : ℕ => C * ((1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_ne_top

open scoped Classical in
/-- Almost surely under `cellsLaw 1 (Measure.dirac 1)`, a positive fraction
`freshSlotProb (lam * L₀) / 2` of dyadic slots `q < 2^k` lie in `freshSlotEvent L₀ lam q`. -/
private theorem ae_cellsLaw_freshSlot_count {L₀ lam : ℝ} (hL₀ : 0 < L₀) (hlam : 0 < lam) :
    ∀ᵐ sw : Cells ∂cellsLaw 1 (Measure.dirac (1 : ℝ)),
      ∀ᶠ k : ℕ in atTop,
        (freshSlotProb (lam * L₀) / 2) * ((2 ^ k : ℕ) : ℝ)
          ≤ (((Finset.range (2 ^ k)).filter (fun q => sw ∈ freshSlotEvent L₀ lam q)).card : ℝ) := by
  set p := freshSlotProb (lam * L₀)
  have hp0 : 0 < p := freshSlotProb_pos (mul_pos hlam hL₀)
  have hp1 : p ≤ 1 := freshSlotProb_le_one (lam * L₀)
  let bad : ℕ → Set Cells := fun k =>
    {sw : Cells | (∑ q ∈ Finset.range (2 ^ k),
        (freshSlotEvent L₀ lam q).indicator (fun _ => (1 : ℝ)) sw) < (p / 2) * ((2 ^ k : ℕ) : ℝ)}
  have hbad_le : ∀ k : ℕ,
      cellsLaw 1 (Measure.dirac (1 : ℝ)) (bad k)
        ≤ ENNReal.ofReal ((4 / p) / ((2 ^ k : ℕ) : ℝ)) := fun k => by
    have h := chebyshev_pairwise_indep_lower (Finset.range (2 ^ k)) (freshSlotEvent L₀ lam)
      (fun q _ => measurableSet_freshSlotEvent L₀ lam q) hp0 hp1
      (fun q _ => cellsLaw_freshSlotEvent_eq hL₀ hlam q)
      (fun q₁ _ q₂ _ hne => cellsLaw_freshSlotEvent_indep hL₀ hlam hne)
    simpa only [Finset.card_range, div_div] using h
  have htsum : (∑' k : ℕ, cellsLaw 1 (Measure.dirac (1 : ℝ)) (bad k)) ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_ofReal_div_two_pow_ne_top (div_nonneg (by norm_num) hp0.le))
      (tsum_le_tsum hbad_le)
  filter_upwards [ae_eventually_notMem htsum] with sw hsw
  refine hsw.mono fun k hk => ?_
  have hge : (p / 2) * ((2 ^ k : ℕ) : ℝ)
      ≤ ∑ q ∈ Finset.range (2 ^ k), (freshSlotEvent L₀ lam q).indicator (fun _ => (1 : ℝ)) sw :=
    not_lt.mp hk
  have hcard : (∑ q ∈ Finset.range (2 ^ k),
        (freshSlotEvent L₀ lam q).indicator (fun _ => (1 : ℝ)) sw)
      = (((Finset.range (2 ^ k)).filter (fun q => sw ∈ freshSlotEvent L₀ lam q)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : sw ∈ freshSlotEvent L₀ lam q
    · rw [Set.indicator_of_mem hq, ite_eq_left hq, Nat.cast_one]
    · rw [Set.indicator_of_notMem hq, ite_eq_right hq, Nat.cast_zero]
  rw [← hcard]; exact hge

private theorem cf_gaussianReal_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Icc a b) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  set M := max |a| |b|
  have hpos : ∀ x ∈ Set.Icc a b,
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2)) ≤ gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    have hxM : |x| ≤ M := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1),
        hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have hsq : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxM 2
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hle : ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2))
        * volume (Set.Icc a b)
      ≤ ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x := by
    calc _ = ∫⁻ _ in Set.Icc a b,
            ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2)) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hpos
  refine lt_of_lt_of_le ?_ hle
  rw [Real.volume_Icc]
  have hc : 0 < (√(2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2) / 2) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private def gaussNonnegProb : ℝ := (gaussianReal 0 1 (Set.Ici (0 : ℝ))).toReal

private theorem gaussNonnegProb_pos : 0 < gaussNonnegProb := by
  unfold gaussNonnegProb
  have hpos : 0 < gaussianReal 0 1 (Set.Ici (0 : ℝ)) :=
    lt_of_lt_of_le (cf_gaussianReal_Icc_pos (show (0 : ℝ) < 1 by norm_num))
      (measure_mono fun x hx => hx.1)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

private theorem gaussNonnegProb_le_one : gaussNonnegProb ≤ 1 := by
  unfold gaussNonnegProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private theorem gaussianReal_Ici_zero_eq :
    gaussianReal 0 1 (Set.Ici (0 : ℝ)) = ENNReal.ofReal gaussNonnegProb := by
  unfold gaussNonnegProb
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Under `Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)`, any two distinct coordinates
`m₁ ≠ m₂` have independent `{0 ≤ z m}` events. -/
private theorem infinitePi_gauss_indep_Ici {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂) :
    let μ : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1
    μ ({z | 0 ≤ z m₁} ∩ {z | 0 ≤ z m₂}) = μ {z | 0 ≤ z m₁} * μ {z | 0 ≤ z m₂} := by
  intro μ
  let e := splitPiEquiv (fun m : ℤ => m = m₁) (fun _ : ℤ => ℝ)
  have hmp := measurePreserving_splitPiEquiv (fun m : ℤ => m = m₁)
    (fun _ : ℤ => gaussianReal 0 1)
  let μ₁ : Measure ({m : ℤ // m = m₁} → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  let μ₂ : Measure ({m : ℤ // m ≠ m₁} → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  have _ : IsProbabilityMeasure μ₁ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μ₂ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let S₁ : Set ({m : ℤ // m = m₁} → ℝ) := {u | 0 ≤ u ⟨m₁, rfl⟩}
  let S₂ : Set ({m : ℤ // m ≠ m₁} → ℝ) := {v | 0 ≤ v ⟨m₂, hne.symm⟩}
  have hS₁m : MeasurableSet S₁ :=
    measurableSet_Ici.preimage (measurable_pi_apply (⟨m₁, rfl⟩ : {m : ℤ // m = m₁}))
  have hS₂m : MeasurableSet S₂ :=
    measurableSet_Ici.preimage (measurable_pi_apply (⟨m₂, hne.symm⟩ : {m : ℤ // m ≠ m₁}))
  have hpre1 : e ⁻¹' (S₁ ×ˢ Set.univ) = {z : ℤ → ℝ | 0 ≤ z m₁} := by
    ext z; simp [e, splitPiEquiv, S₁]
  have hpre2 : e ⁻¹' (Set.univ ×ˢ S₂) = {z : ℤ → ℝ | 0 ≤ z m₂} := by
    ext z; simp [e, splitPiEquiv, S₂]
  have hpre12 : e ⁻¹' (S₁ ×ˢ S₂) = {z : ℤ → ℝ | 0 ≤ z m₁} ∩ {z : ℤ → ℝ | 0 ≤ z m₂} := by
    ext z; simp [e, splitPiEquiv, S₁, S₂]
  rw [← hpre12, ← hpre1, ← hpre2,
    hmp.measure_preimage (hS₁m.prod hS₂m).nullMeasurableSet,
    hmp.measure_preimage (hS₁m.prod MeasurableSet.univ).nullMeasurableSet,
    hmp.measure_preimage (MeasurableSet.univ.prod hS₂m).nullMeasurableSet,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

open scoped Classical in
/-- Conditioning on any `sw : Cells` that hits a positive fraction of fresh slots, almost surely
over the independent Gaussian regime parameters `z : ℤ → ℝ`, a positive fraction of fresh slots
also have `0 ≤ z (m_q)`. -/
private theorem ae_gaussPi_goodFresh_count {L₀ lam : ℝ} (hL₀ : 0 < L₀) (hlam : 0 < lam)
    {sw : Cells}
    (hsw : ∀ᶠ k : ℕ in atTop,
      (freshSlotProb (lam * L₀) / 2) * ((2 ^ k : ℕ) : ℝ)
        ≤ (((Finset.range (2 ^ k)).filter (fun q => sw ∈ freshSlotEvent L₀ lam q)).card : ℝ)) :
    ∀ᵐ z : ℤ → ℝ ∂(Measure.infinitePi fun _ : ℤ => gaussianReal 0 1),
      ∀ᶠ k : ℕ in atTop,
        (gaussNonnegProb * freshSlotProb (lam * L₀) / 4) * ((2 ^ k : ℕ) : ℝ)
          ≤ (((Finset.range (2 ^ k)).filter fun q =>
                sw ∈ freshSlotEvent L₀ lam q
                  ∧ 0 ≤ z ⌊pausedPath sw (lam * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋).card : ℝ) := by
  set μZ : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1
  have _ : IsProbabilityMeasure μZ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  set pSw := freshSlotProb (lam * L₀)
  have hpSw : 0 < pSw := freshSlotProb_pos (mul_pos hlam hL₀)
  set pG := gaussNonnegProb
  have hpG0 : 0 < pG := gaussNonnegProb_pos
  have hpG1 : pG ≤ 1 := gaussNonnegProb_le_one
  let s : ℕ → Finset ℕ := fun k =>
    (Finset.range (2 ^ k)).filter (fun q => sw ∈ freshSlotEvent L₀ lam q)
  let mOf : ℕ → ℤ := fun q => ⌊pausedPath sw (lam * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋
  let EZ : ℕ → Set (ℤ → ℝ) := fun q => {z | 0 ≤ z (mOf q)}
  let bad : ℕ → Set (ℤ → ℝ) := fun k =>
    {z | (∑ q ∈ s k, (EZ q).indicator (fun _ => (1 : ℝ)) z) < (pG / 2) * ((s k).card : ℝ)}
  have hbad_le : ∀ k : ℕ, μZ (bad k) ≤ ENNReal.ofReal (4 / (pG * ((s k).card : ℝ))) := fun k => by
    refine chebyshev_pairwise_indep_lower (s k) EZ
      (fun q _ => measurableSet_Ici.preimage (measurable_pi_apply (mOf q))) hpG0 hpG1 ?_ ?_
    · intro q _
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 1) (mOf q)
      have hpre : (fun z : ℤ → ℝ => z (mOf q)) ⁻¹' Set.Ici 0 = EZ q := rfl
      rw [← hpre, hmp.measure_preimage measurableSet_Ici.nullMeasurableSet,
        gaussianReal_Ici_zero_eq]
    · intro q₁ hq₁ q₂ hq₂ hne
      have h1 : sw ∈ freshSlotEvent L₀ lam q₁ := (Finset.mem_filter.mp hq₁).2
      have h2 : sw ∈ freshSlotEvent L₀ lam q₂ := (Finset.mem_filter.mp hq₂).2
      have hmne : mOf q₁ ≠ mOf q₂ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (freshSlot_regime_strictMono hL₀ hlam hlt h1 h2).ne
        · exact (freshSlot_regime_strictMono hL₀ hlam hgt h2 h1).ne'
      exact infinitePi_gauss_indep_Ici hmne
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hsw
  have htail_le : ∀ k : ℕ, μZ (bad (k + K₀))
      ≤ ENNReal.ofReal ((8 / (pG * pSw)) / ((2 ^ k : ℕ) : ℝ)) := fun k => by
    refine (hbad_le (k + K₀)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard_ge : (pSw / 2) * ((2 ^ (k + K₀) : ℕ) : ℝ) ≤ ((s (k + K₀)).card : ℝ) :=
      hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have h2ge : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ (k + K₀) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k K₀)
    have hcard_ge' : (pSw / 2) * ((2 ^ k : ℕ) : ℝ) ≤ ((s (k + K₀)).card : ℝ) := by
      nlinarith
    have hpos_l : 0 < pG * ((pSw / 2) * ((2 ^ k : ℕ) : ℝ)) := by positivity
    have hle_den : pG * ((pSw / 2) * ((2 ^ k : ℕ) : ℝ)) ≤ pG * ((s (k + K₀)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_ge' hpG0.le
    calc 4 / (pG * ((s (k + K₀)).card : ℝ))
        ≤ 4 / (pG * ((pSw / 2) * ((2 ^ k : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos_l hle_den
      _ = (8 / (pG * pSw)) / ((2 ^ k : ℕ) : ℝ) := by
          have h2pos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hpG0.ne', hpSw.ne', h2pos]; ring
  have htsum_shift : (∑' k : ℕ, μZ (bad (k + K₀))) ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_ofReal_div_two_pow_ne_top (by positivity)) (tsum_le_tsum htail_le)
  filter_upwards [ae_eventually_notMem htsum_shift] with z hz
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hz
  refine Filter.eventually_atTop.mpr ⟨K₀ + K₁, fun k hk => ?_⟩
  have hnotbad : z ∉ bad ((k - K₀) + K₀) := hK₁ (k - K₀) (by omega)
  have hkeq : (k - K₀) + K₀ = k := Nat.sub_add_cancel (by omega)
  rw [hkeq] at hnotbad
  have hge1 : (pG / 2) * ((s k).card : ℝ)
      ≤ ∑ q ∈ s k, (EZ q).indicator (fun _ => (1 : ℝ)) z := not_lt.mp hnotbad
  have hge2 : (pSw / 2) * ((2 ^ k : ℕ) : ℝ) ≤ ((s k).card : ℝ) := hK₀ k (by omega)
  have hcard : (∑ q ∈ s k, (EZ q).indicator (fun _ => (1 : ℝ)) z)
      = (((Finset.range (2 ^ k)).filter fun q =>
            sw ∈ freshSlotEvent L₀ lam q ∧ 0 ≤ z (mOf q)).card : ℝ) := by
    have hfilt : (s k).filter (fun q => 0 ≤ z (mOf q))
        = (Finset.range (2 ^ k)).filter fun q =>
            sw ∈ freshSlotEvent L₀ lam q ∧ 0 ≤ z (mOf q) := by
      ext q; simp [s, Finset.mem_filter, and_assoc]
    rw [← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : 0 ≤ z (mOf q)
    · rw [Set.indicator_of_mem (show z ∈ EZ q from hq), ite_eq_left hq, Nat.cast_one]
    · rw [Set.indicator_of_notMem (show z ∉ EZ q from hq), ite_eq_right hq, Nat.cast_zero]
  have hmul : (pG * pSw / 4) * ((2 ^ k : ℕ) : ℝ) ≤ (pG / 2) * ((s k).card : ℝ) := by
    nlinarith
  rw [← hcard]; exact hmul.trans hge1

/-- Projection of `HyperSpace H R` onto the three independent coordinates governing host `h`'s
regime switches and device `x`'s baseline callback-jitter regime parameters. -/
private def hostSwitchRegimeProj (h : H) (x : Option (Fin R)) (θ : HyperSpace H R) :
    ℝ × Cells × (ℤ → ℝ) :=
  (θ (.swHostRateG h), θ (.swHostCells h), fun m => θ (.devRegimeParam x 0 m))

private theorem measurePreserving_hostSwitchRegimeProj (h : H) (x : Option (Fin R)) :
    MeasurePreserving (hostSwitchRegimeProj (H := H) (R := R) h x) hyperMeasure
      ((gaussianReal 0 1).prod ((cellsLaw 1 (Measure.dirac (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1))) := by
  classical
  let e₁ := splitPiEquiv (fun c : HyperCoord H R => c = .swHostRateG h)
    (HyperCoord.Val (H := H) (R := R))
  have hmp₁ := measurePreserving_splitPiEquiv (fun c : HyperCoord H R => c = .swHostRateG h)
    (hyperCoordLaw (H := H) (R := R))
  let R₁ := {c : HyperCoord H R // c ≠ .swHostRateG h}
  have hne_cells : (HyperCoord.swHostCells (R := R) h) ≠ .swHostRateG h := by simp
  let cCells : R₁ := ⟨.swHostCells h, hne_cells⟩
  let e₂ := splitPiEquiv (fun c : R₁ => c = cCells) (fun c : R₁ => c.1.Val)
  have hmp₂ := measurePreserving_splitPiEquiv (fun c : R₁ => c = cCells)
    (fun c : R₁ => hyperCoordLaw c.1)
  have hev₁ : MeasurePreserving
      (fun u : (c : {c : HyperCoord H R // c = .swHostRateG h}) → c.1.Val =>
        u ⟨.swHostRateG h, rfl⟩)
      (Measure.infinitePi fun c : {c : HyperCoord H R // c = .swHostRateG h} =>
        hyperCoordLaw c.1) (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun c : {c : HyperCoord H R // c = .swHostRateG h} =>
      hyperCoordLaw c.1) ⟨.swHostRateG h, rfl⟩
  have hev₂ : MeasurePreserving
      (fun u : (c : {c : R₁ // c = cCells}) → c.1.1.Val => u ⟨cCells, rfl⟩)
      (Measure.infinitePi fun c : {c : R₁ // c = cCells} => hyperCoordLaw c.1.1)
      (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
    measurePreserving_eval_infinitePi (fun c : {c : R₁ // c = cCells} => hyperCoordLaw c.1.1)
      ⟨cCells, rfl⟩
  let R₂ := {c : R₁ // c ≠ cCells}
  let ι : ℤ → R₂ := fun m =>
    ⟨⟨.devRegimeParam x 0 m, by simp⟩, fun h => by
      have := congrArg Subtype.val h; simp [cCells] at this⟩
  have hι_inj : Function.Injective ι := fun m₁ m₂ hm => by
    have := congrArg (fun c : R₂ => c.1.1) hm
    simpa [ι] using this
  let P₃ : R₂ → Prop := fun c => ∃ m : ℤ, ι m = c
  let e₃ := splitPiEquiv P₃ (fun c : R₂ => c.1.1.Val)
  have hmp₃ := measurePreserving_splitPiEquiv P₃ (fun c : R₂ => hyperCoordLaw c.1.1)
  let eqZ : ℤ ≃ {c : R₂ // P₃ c} :=
    { toFun := fun m => ⟨ι m, ⟨m, rfl⟩⟩
      invFun := fun c => Classical.choose c.2
      left_inv := fun m => hι_inj (Classical.choose_spec (⟨m, rfl⟩ : P₃ (ι m)))
      right_inv := fun c => Subtype.ext (Classical.choose_spec c.2) }
  have hmpZ : MeasurePreserving
      (fun u : (c : {c : R₂ // P₃ c}) → c.1.1.1.Val => fun m : ℤ =>
        show ℝ from u (eqZ m))
      (Measure.infinitePi fun c : {c : R₂ // P₃ c} => hyperCoordLaw c.1.1.1)
      (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) := by
    have hmeas : Measurable (fun u : (c : {c : R₂ // P₃ c}) → c.1.1.1.Val =>
        fun m : ℤ => (show ℝ from u (eqZ m))) :=
      Measurable.of_eval fun m => measurable_pi_apply (eqZ m)
    refine ⟨hmeas, ?_⟩
    refine Measure.eq_infinitePi _ fun s t htm => ?_
    rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun _ _ => htm _)]
    have hpre : (fun u : (c : {c : R₂ // P₃ c}) → c.1.1.1.Val => fun m : ℤ =>
          (show ℝ from u (eqZ m))) ⁻¹' Set.pi (↑s) t
        = Set.pi (↑(s.image eqZ)) (fun c =>
            cast (by rcases c with ⟨c, m, rfl⟩; rfl) (t (eqZ.symm c))) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro hu c ⟨m, hm, rfl⟩
        have h1 := hu m hm
        have h2 : eqZ.symm (eqZ m) = m := eqZ.symm_apply_apply m
        simpa [h2] using h1
      · intro hu m hm
        have h1 := hu (eqZ m) ⟨m, hm, rfl⟩
        have h2 : eqZ.symm (eqZ m) = m := eqZ.symm_apply_apply m
        simpa [h2] using h1
    rw [hpre, Measure.infinitePi_pi _ fun c _ => by
      rcases c with ⟨c, m, rfl⟩
      exact htm (eqZ.symm ⟨ι m, ⟨m, rfl⟩⟩)]
    rw [Finset.prod_image (fun a _ b _ h => eqZ.injective h)]
    refine Finset.prod_congr rfl fun m _ => ?_
    have h2 : eqZ.symm (eqZ m) = m := eqZ.symm_apply_apply m
    rw [h2]
    simp [eqZ, ι, hyperCoordLaw]
  have hmp_R₂ : MeasurePreserving
      (fun u : (c : R₂) → c.1.1.Val => fun m : ℤ => (show ℝ from u (ι m)))
      (Measure.infinitePi fun c : R₂ => hyperCoordLaw c.1.1)
      (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) :=
    (hmpZ.comp MeasureTheory.measurePreserving_fst).comp hmp₃
  have hmp_R₁ : MeasurePreserving
      (fun u : (c : R₁) → c.1.Val => (u cCells, fun m : ℤ => (show ℝ from u (ι m).1)))
      (Measure.infinitePi fun c : R₁ => hyperCoordLaw c.1)
      ((cellsLaw 1 (Measure.dirac (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)) :=
    (hev₂.prod hmp_R₂).comp hmp₂
  exact (hev₁.prod hmp_R₁).comp hmp₁

open scoped Classical in
/-- **Core `hyperMeasure`-a.e. positive density of fresh switch-free good-regime slots:**
for any host `h`, device `x`, and slot length `L₀ > 0`, for `hyperMeasure`-a.e. `θ`, there exists
`c_θ > 0` such that eventually in `k`, at least `c_θ * 2^k` slots `q < 2^k` are switch-free in
`[(2q + 1) L₀, (2q + 2) L₀]` and have non-negative callback-jitter parameter `0 ≤ θ (.devRegimeParam
x 0 (hostRegime θ h ((2q + 1) L₀)))`. -/
private theorem ae_hyperMeasure_goodFresh_density (h : H) (x : Option (Fin R)) {L₀ : ℝ}
    (hL₀ : 0 < L₀) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure,
      ∃ cθ : ℝ, 0 < cθ ∧ ∀ᶠ k : ℕ in atTop,
        cθ * ((2 ^ k : ℕ) : ℝ)
          ≤ (((Finset.range (2 ^ k)).filter fun q =>
                θ (.swHostCells h) ∈ freshSlotEvent L₀
                    (PathSample.hostSwRate (extractHyper θ) h) q
                  ∧ 0 ≤ θ (.devRegimeParam x 0
                      (PathSample.hostRegime (extractHyper θ) h
                        (((2 * q + 1 : ℕ) : ℝ) * L₀)))).card : ℝ) := by
  let μG : Measure ℝ := gaussianReal 0 1
  let μSw : Measure Cells := cellsLaw 1 (Measure.dirac (1 : ℝ))
  let μZ : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1
  have _ : IsProbabilityMeasure μG := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have _ : IsProbabilityMeasure μSw :=
    inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  have _ : IsProbabilityMeasure μZ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let lamOf : ℝ → ℝ := fun g => PathSample.logNorm (Real.log (1 / 300)) 1 g
  have hlam_m : Measurable lamOf := by
    unfold lamOf PathSample.logNorm
    exact Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id))
  let cnt : ℕ → ℝ × Cells × (ℤ → ℝ) → ℝ := fun k p =>
    ∑ q ∈ Finset.range (2 ^ k),
      if p.2.1 ∈ freshSlotEvent L₀ (lamOf p.1) q
          ∧ 0 ≤ p.2.2 ⌊pausedPath p.2.1 (lamOf p.1 * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋
      then (1 : ℝ) else 0
  have hcnt_m : ∀ k, Measurable (cnt k) := fun k => by
    refine Finset.measurable_sum _ fun q _ => ?_
    have hlam_p : Measurable fun p : ℝ × Cells × (ℤ → ℝ) => lamOf p.1 :=
      hlam_m.comp measurable_fst
    have hsw_p : Measurable fun p : ℝ × Cells × (ℤ → ℝ) => p.2.1 :=
      measurable_fst.comp measurable_snd
    have hz_p : Measurable fun p : ℝ × Cells × (ℤ → ℝ) => p.2.2 :=
      measurable_snd.comp measurable_snd
    have hpp : ∀ c : ℝ, Measurable fun p : ℝ × Cells × (ℤ → ℝ) =>
        pausedPath p.2.1 (lamOf p.1 * c) := fun c =>
      measurable_pausedPath_uncurry.comp (hsw_p.prodMk (hlam_p.mul measurable_const))
    have hE1 : MeasurableSet {p : ℝ × Cells × (ℤ → ℝ) | p.2.1 ∈ freshSlotEvent L₀ (lamOf p.1) q} :=
      (measurableSet_le measurable_const ((hpp _).sub (hpp _))).inter
        (((hpp _).sub (hpp _)) (measurableSet_singleton 0))
    have hfl_m : Measurable fun p : ℝ × Cells × (ℤ → ℝ) =>
        ⌊pausedPath p.2.1 (lamOf p.1 * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋ :=
      Int.measurable_floor.comp (hpp _)
    have hE2 : MeasurableSet {p : ℝ × Cells × (ℤ → ℝ) |
        0 ≤ p.2.2 ⌊pausedPath p.2.1 (lamOf p.1 * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋} := by
      have hunion : {p : ℝ × Cells × (ℤ → ℝ) |
            0 ≤ p.2.2 ⌊pausedPath p.2.1 (lamOf p.1 * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋}
          = ⋃ m : ℤ, ({p | ⌊pausedPath p.2.1 (lamOf p.1 * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋ = m}
              ∩ {p | 0 ≤ p.2.2 m}) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hm, h⟩ => by rwa [hm]⟩
      rw [hunion]
      exact MeasurableSet.iUnion fun m => (hfl_m (measurableSet_singleton m)).inter
        (measurableSet_Ici.preimage ((measurable_pi_apply m).comp hz_p))
    exact Measurable.ite (hE1.inter hE2) measurable_const measurable_const
  let Good : Set (ℝ × Cells × (ℤ → ℝ)) :=
    ⋃ m : ℕ, ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k),
      {p | (1 / ((m : ℝ) + 1)) * ((2 ^ k : ℕ) : ℝ) ≤ cnt k p}
  have hGood_m : MeasurableSet Good :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun K =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (hcnt_m k)
  have hGood_ae : ∀ᵐ p ∂(μG.prod (μSw.prod μZ)), p ∈ Good := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Cells × (ℤ → ℝ) => p ∈ Good) hGood_m]
    refine Eventually.of_forall fun g => ?_
    have hGood_g_m : MeasurableSet {q : Cells × (ℤ → ℝ) | (g, q) ∈ Good} :=
      hGood_m.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.ae_prod_iff_ae_ae (p := fun q : Cells × (ℤ → ℝ) => (g, q) ∈ Good) hGood_g_m]
    have hlam_pos : 0 < lamOf g := PathSample.logNorm_pos _ _ _
    filter_upwards [ae_cellsLaw_freshSlot_count hL₀ hlam_pos] with sw hsw
    filter_upwards [ae_gaussPi_goodFresh_count hL₀ hlam_pos hsw] with z hz
    set c₀ := gaussNonnegProb * freshSlotProb (lamOf g * L₀) / 4
    have hc₀ : 0 < c₀ := div_pos (mul_pos gaussNonnegProb_pos
      (freshSlotProb_pos (mul_pos hlam_pos hL₀))) (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / c₀)
    have hm_le : 1 / ((m : ℝ) + 1) ≤ c₀ := by
      have hm1 : 1 / c₀ < (m : ℝ) + 1 := by linarith
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
        (by have := (div_lt_iff₀ hc₀).mp hm1; linarith)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hz
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨K,
      Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk => ?_⟩⟩
    have hcnt_eq : cnt k (g, sw, z)
        = (((Finset.range (2 ^ k)).filter fun q =>
            sw ∈ freshSlotEvent L₀ (lamOf g) q
              ∧ 0 ≤ z ⌊pausedPath sw (lamOf g * (((2 * q + 1 : ℕ) : ℝ) * L₀))⌋).card : ℝ) := by
      dsimp only [cnt]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [Set.mem_ofPred_eq, hcnt_eq]
    exact (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _)).trans (hK k hk)
  have hmp := measurePreserving_hostSwitchRegimeProj (H := H) (R := R) h x
  have hpull : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, hostSwitchRegimeProj h x θ ∈ Good := by
    have hmap : Measure.map (hostSwitchRegimeProj (H := H) (R := R) h x) hyperMeasure
        = μG.prod (μSw.prod μZ) := hmp.map_eq
    rw [← hmap] at hGood_ae
    exact (ae_map_iff hmp.measurable.aemeasurable hGood_m).mp hGood_ae
  filter_upwards [hpull] with θ hθ
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hθ
  obtain ⟨K, hK⟩ := Set.mem_iUnion.mp hm
  refine ⟨1 / ((m : ℝ) + 1), by positivity, Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩⟩
  have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hK k) hk
  have hcnt_eq : cnt k (hostSwitchRegimeProj h x θ)
      = (((Finset.range (2 ^ k)).filter fun q =>
          θ (.swHostCells h) ∈ freshSlotEvent L₀ (PathSample.hostSwRate (extractHyper θ) h) q
            ∧ 0 ≤ θ (.devRegimeParam x 0
                (PathSample.hostRegime (extractHyper θ) h
                  (((2 * q + 1 : ℕ) : ℝ) * L₀)))).card : ℝ) := by
    dsimp only [cnt, hostSwitchRegimeProj]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => by
      change (if θ (.swHostCells h) ∈ freshSlotEvent L₀ (PathSample.hostSwRate (extractHyper θ) h) q
            ∧ 0 ≤ θ (.devRegimeParam x 0
                (PathSample.hostRegime (extractHyper θ) h (((2 * q + 1 : ℕ) : ℝ) * L₀)))
          then (1 : ℝ) else 0) = _
      split_ifs <;> simp
  rw [← hcnt_eq]
  exact hmem

end FreshSlotAE

/-! ## 3. Deterministic slot hitting, `devCbExp` peeling, and `unifiedCondRxFloor_pos_ae` -/

section PositivityAE

/-- Positive-measure startup band on `DynSpace H R`: all device start offsets lie in `[-1, 1]`. -/
private def startBandDyn (_dep : Deployment H R) : Set (DynSpace H R) :=
  {ω : DynSpace H R | ∀ d : Fin R, ω (.devStartG d) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)}

private theorem measurableSet_startBandDyn (dep : Deployment H R) :
    MeasurableSet (startBandDyn dep) := by
  have heq : startBandDyn dep
      = ⋂ d : Fin R, {ω : DynSpace H R | ω (.devStartG d) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)} := by
    ext ω; simp [startBandDyn]
  rw [heq]
  exact MeasurableSet.iInter fun d =>
    measurableSet_Icc.preimage (measurable_pi_apply (DynCoord.devStartG d))

private theorem dynMeasure_startBandDyn_pos (dep : Deployment H R) :
    0 < dynMeasure (startBandDyn dep) := by
  classical
  have hsub : ∀ s : Finset (Fin R),
      dynMeasure {ω : DynSpace H R |
          ∀ d ∈ s, ω (.devStartG d) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)}
        = (gaussianReal 0 1 (Set.Icc (-1 / 10 : ℝ) (1 / 10))) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      let A : Set (DynSpace H R) :=
        {ω | ∀ d ∈ s, ω (.devStartG d) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)}
      let B : Set (DynSpace H R) :=
        {ω | ω (.devStartG a) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)}
      have hAB : {ω : DynSpace H R |
            ∀ d ∈ insert a s, ω (.devStartG d) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)} = B ∩ A := by
        ext ω; simp [A, B, Finset.mem_insert]
      let e := splitPiEquiv (fun c : DynCoord H R => c = .devStartG a)
        (DynCoord.Val (H := H) (R := R))
      have hmp := measurePreserving_splitPiEquiv (fun c : DynCoord H R => c = .devStartG a)
        (dynCoordLaw (H := H) (R := R))
      let μ₁ := Measure.infinitePi fun c : {c : DynCoord H R // c = .devStartG a} =>
        dynCoordLaw c.1
      let μ₂ := Measure.infinitePi fun c : {c : DynCoord H R // c ≠ .devStartG a} =>
        dynCoordLaw c.1
      have _ : IsProbabilityMeasure μ₁ :=
        inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
      have _ : IsProbabilityMeasure μ₂ :=
        inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
      let S₁ : Set ((c : {c : DynCoord H R // c = .devStartG a}) → c.1.Val) :=
        {u | u ⟨.devStartG a, rfl⟩ ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)}
      let S₂ : Set ((c : {c : DynCoord H R // c ≠ .devStartG a}) → c.1.Val) :=
        {v | ∀ d : Fin R, ∀ hd : d ∈ s,
          v ⟨.devStartG d, fun h => ha (by
            have h' : d = a := by simpa using h
            rwa [← h'])⟩ ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)}
      have hS₁m : MeasurableSet S₁ :=
        measurableSet_Icc.preimage (measurable_pi_apply (⟨.devStartG a, rfl⟩ :
          {c : DynCoord H R // c = .devStartG a}))
      have hS₂m : MeasurableSet S₂ := by
        have : S₂ = ⋂ d : Fin R, ⋂ hd : d ∈ s,
            {v : (c : {c : DynCoord H R // c ≠ .devStartG a}) → c.1.Val |
              v ⟨.devStartG d, fun h => ha (by
                have h' : d = a := by simpa using h
                rwa [← h'])⟩ ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)} := by
          ext v; simp [S₂]
        rw [this]
        exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun hd =>
          measurableSet_Icc.preimage (measurable_pi_apply _)
      have hpreB : e ⁻¹' (S₁ ×ˢ Set.univ) = B := by ext ω; simp [e, splitPiEquiv, S₁, B]
      have hpreA : e ⁻¹' (Set.univ ×ˢ S₂) = A := by ext ω; simp [e, splitPiEquiv, S₂, A]
      have hpreBA : e ⁻¹' (S₁ ×ˢ S₂) = B ∩ A := by ext ω; simp [e, splitPiEquiv, S₁, S₂, B, A]
      have hprod : dynMeasure (B ∩ A) = dynMeasure B * dynMeasure A := by
        have h1 : dynMeasure (B ∩ A) = μ₁ S₁ * μ₂ S₂ := by
          rw [← hpreBA]
          dsimp only [dynMeasure, e, μ₁, μ₂]
          rw [hmp.measure_preimage (hS₁m.prod hS₂m).nullMeasurableSet, Measure.prod_prod]
        have h2 : dynMeasure B = μ₁ S₁ := by
          rw [← hpreB]
          dsimp only [dynMeasure, e, μ₁]
          rw [hmp.measure_preimage (hS₁m.prod MeasurableSet.univ).nullMeasurableSet,
            Measure.prod_prod, measure_univ, mul_one]
        have h3 : dynMeasure A = μ₂ S₂ := by
          rw [← hpreA]
          dsimp only [dynMeasure, e, μ₂]
          rw [hmp.measure_preimage (MeasurableSet.univ.prod hS₂m).nullMeasurableSet,
            Measure.prod_prod, measure_univ, one_mul]
        rw [h1, h2, h3]
      have hB_eq : dynMeasure B = gaussianReal 0 1 (Set.Icc (-1 / 10 : ℝ) (1 / 10)) := by
        have hmpB := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R))
          (.devStartG a)
        exact hmpB.measure_preimage measurableSet_Icc.nullMeasurableSet
      rw [hAB, hprod, hB_eq, ih, Finset.card_insert_of_notMem ha, pow_succ']
  have heq : startBandDyn dep
      = {ω : DynSpace H R | ∀ d ∈ (Finset.univ : Finset (Fin R)),
          ω (.devStartG d) ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)} := by
    ext ω; simp [startBandDyn]
  rw [heq, hsub Finset.univ]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (cf_gaussianReal_Icc_pos (by norm_num)).ne')

private theorem requestAt_eq_of_eq_non_cbExp (dep : Deployment H R) (r : Fin R) (b : ℕ)
    (θ : HyperSpace H R) {ω₁ ω₂ : DynSpace H R}
    (h : ∀ c : DynCoord H R, c ≠ .devCbExp (some (dep.device r)) b → ω₁ c = ω₂ c) :
    PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b
      = PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b := by
  have hlog : PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₁) dep (some (dep.device r))
      = PathSample.devLogRateAt (extractHyper θ) (extractDyn ω₂) dep (some (dep.device r)) := by
    funext t
    unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
    have h1 : extractDyn ω₁ (.hostLogRateG (PathSample.devHost dep (some (dep.device r))))
        = extractDyn ω₂ (.hostLogRateG (PathSample.devHost dep (some (dep.device r)))) :=
      congrArg (extractDynCoord _) (h _ (by simp))
    have h2 : ∀ k : Fin 2,
        extractDyn ω₁ (.hostWanderGP (PathSample.devHost dep (some (dep.device r))) k)
          = extractDyn ω₂ (.hostWanderGP (PathSample.devHost dep (some (dep.device r))) k) :=
      fun k => congrArg (extractDynCoord _) (h _ (by simp))
    have h3 : extractDyn ω₁ (.devLogRateG (some (dep.device r)))
        = extractDyn ω₂ (.devLogRateG (some (dep.device r))) :=
      congrArg (extractDynCoord _) (h _ (by simp))
    have h4 : ∀ k : Fin 2,
        extractDyn ω₁ (.devWanderGP (some (dep.device r)) k)
          = extractDyn ω₂ (.devWanderGP (some (dep.device r)) k) :=
      fun k => congrArg (extractDynCoord _) (h _ (by simp))
    simp only [h1, h2, h3, h4]
  have hst : PathSample.devStartTime (extractDyn ω₁) (dep.device r)
      = PathSample.devStartTime (extractDyn ω₂) (dep.device r) := by
    unfold PathSample.devStartTime
    exact congrArg (fun v => (1 / 4 : ℝ) * v) (h (.devStartG (dep.device r)) (by simp))
  unfold PathSample.requestAt PathSample.devTimeOf
  rw [hlog, hst]

private theorem unitExp_Ici_ge_local {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.exp (-a)) ≤ unitExp (Set.Ici a) := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
  have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
    unfold unitExp expMeasure gammaMeasure
    rw [withDensity_apply _ measurableSet_Iic]
    have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
    simp only [ha, ↓reduceIte, one_mul] at h
    exact h
  have hIoi : unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
    rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, hIic, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    congr 1; ring
  exact hIoi.symm.le.trans (measure_mono Set.Ioi_subset_Ici_self)

private theorem measurableSet_goodBlockDyn (dep : Deployment H R) (θ : HyperSpace H R)
    (r : Fin R) (b : ℕ) :
    MeasurableSet {ω ∈ startBandDyn dep |
      0 ≤ θ (.devRegimeParam (some (dep.device r)) 0
        (PathSample.hostRegime (extractHyper θ) (dep.host r)
          (PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r b)))} := by
  have hreq_m : Measurable fun ω : DynSpace H R =>
      PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r b :=
    @Measurable.of_uncurry_left (HyperSpace H R) (DynSpace H R) ℝ _ _ _
      (fun θ' ω => PathSample.requestAt (extractHyper θ') (extractDyn ω) dep r b)
      (measurable_requestAt dep r b) θ
  have hreg_m : Measurable fun ω : DynSpace H R =>
      PathSample.hostRegime (extractHyper θ) (dep.host r)
        (PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r b) := by
    unfold PathSample.hostRegime regimeIdx
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      (measurable_const.prodMk (measurable_const.mul hreq_m)))
  have hpar_m : Measurable fun ω : DynSpace H R =>
      θ (.devRegimeParam (some (dep.device r)) 0
        (PathSample.hostRegime (extractHyper θ) (dep.host r)
          (PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r b))) :=
    (measurable_of_countable (fun m : ℤ => θ (.devRegimeParam (some (dep.device r)) 0 m))).comp
      hreg_m
  exact (measurableSet_startBandDyn dep).inter (measurableSet_Ici.preimage hpar_m)

/-- Conditional-on-`θ` peeling of the independent coordinate
`DynCoord.devCbExp (some (dep.device r)) b` under `dynMeasure` for blocks whose host regime has
non-negative parameter `0 ≤ θ (.devRegimeParam x 0 m)`. -/
private theorem dynMeasure_goodBlock_inter_rxSuff (dep : Deployment H R) (θ : HyperSpace H R)
    (r : Fin R) (b : ℕ) :
    let x := some (dep.device r)
    let h := dep.host r
    let G : Set (DynSpace H R) := {ω ∈ startBandDyn dep |
      0 ≤ θ (.devRegimeParam x 0 (PathSample.hostRegime (extractHyper θ) h
        (PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r b)))}
    let thr := Real.exp maxClockLogRate * dep.speakerLead r
    let p₀ := ENNReal.ofReal (Real.exp (-thr / rxCbScaleLo (θ (.xiHostOs h)) 0))
    dynMeasure G * p₀ ≤ dynMeasure (G ∩ {ω : DynSpace H R | (θ, ω) ∈ rxSuffEvent dep r b 0}) := by
  classical
  intro x h G thr p₀
  let cExp : DynCoord H R := .devCbExp x b
  let E : Set (DynSpace H R) := {ω : DynSpace H R | thr / rxCbScaleLo (θ (.xiHostOs h)) 0 ≤ ω cExp}
  have hsub : G ∩ E ⊆ G ∩ {ω : DynSpace H R | (θ, ω) ∈ rxSuffEvent dep r b 0} := by
    rintro ω ⟨hωG, hωE⟩
    refine ⟨hωG, ?_⟩
    set m := PathSample.hostRegime (extractHyper θ) h
      (PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r b)
    have hpar_nn : 0 ≤ θ (.devRegimeParam x 0 m) := hωG.2
    have hscale_le : rxCbScaleLo (θ (.xiHostOs h)) 0
        ≤ rxCbScaleLo (θ (.xiHostOs h)) (θ (.devRegimeParam x 0 m)) := by
      unfold rxCbScaleLo
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have hthr_nn : 0 ≤ thr := mul_nonneg (Real.exp_pos _).le (dep.speakerLead_pos r).le
    have he_nn : 0 ≤ ω cExp :=
      (div_nonneg hthr_nn (rxCbScaleLo_pos _ 0).le).trans hωE
    have hmul : thr ≤ rxCbScaleLo (θ (.xiHostOs h)) 0 * ω cExp :=
      (div_le_iff₀' (rxCbScaleLo_pos _ 0)).mp hωE
    change Real.exp maxClockLogRate * (dep.speakerLead r + ((0 : ℕ) : ℝ) / dep.rate)
      ≤ rxCbScaleLo (θ (.xiHostOs h)) (θ (.devRegimeParam x 0 m)) * max 0 (ω cExp)
    rw [Nat.cast_zero, zero_div, add_zero, max_eq_right he_nn]
    exact hmul.trans (mul_le_mul_of_nonneg_right hscale_le he_nn)
  have hGm : MeasurableSet G := measurableSet_goodBlockDyn dep θ r b
  have hEm : MeasurableSet E := measurableSet_Ici.preimage (measurable_pi_apply cExp)
  let e := splitPiEquiv (fun c : DynCoord H R => c = cExp) (DynCoord.Val (H := H) (R := R))
  have hmp := measurePreserving_splitPiEquiv (fun c : DynCoord H R => c = cExp)
    (dynCoordLaw (H := H) (R := R))
  let μ₁ := Measure.infinitePi fun c : {c : DynCoord H R // c = cExp} => dynCoordLaw c.1
  let μ₂ := Measure.infinitePi fun c : {c : DynCoord H R // c ≠ cExp} => dynCoordLaw c.1
  have _ : IsProbabilityMeasure μ₁ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μ₂ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hne_dyn : Nonempty (DynSpace H R) := by
    by_contra hne
    have h0 : dynMeasure (H := H) (R := R) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  let ω₀ : DynSpace H R := Classical.arbitrary (DynSpace H R)
  let S₁ : Set ((c : {c : DynCoord H R // c = cExp}) → c.1.Val) :=
    {u | thr / rxCbScaleLo (θ (.xiHostOs h)) 0 ≤ u ⟨cExp, rfl⟩}
  let S₂ : Set ((c : {c : DynCoord H R // c ≠ cExp}) → c.1.Val) :=
    {v | e.symm ((e ω₀).1, v) ∈ G}
  have hS₁m : MeasurableSet S₁ :=
    measurableSet_Ici.preimage (measurable_pi_apply (⟨cExp, rfl⟩ : {c : DynCoord H R // c = cExp}))
  have hS₂m : MeasurableSet S₂ :=
    hGm.preimage (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hG_inv : ∀ ω₁ ω₂ : DynSpace H R, (∀ c, c ≠ cExp → ω₁ c = ω₂ c) → (ω₁ ∈ G ↔ ω₂ ∈ G) := by
    intro ω₁ ω₂ heq
    have hband : ω₁ ∈ startBandDyn dep ↔ ω₂ ∈ startBandDyn dep := by
      simp only [startBandDyn, Set.mem_ofPred_eq]
      exact forall_congr' fun d => by rw [heq (.devStartG d) (by simp [cExp])]
    have hreq : PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b
        = PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b :=
      requestAt_eq_of_eq_non_cbExp dep r b θ heq
    show (ω₁ ∈ startBandDyn dep ∧ 0 ≤ θ (.devRegimeParam x 0 (PathSample.hostRegime
        (extractHyper θ) h (PathSample.requestAt (extractHyper θ) (extractDyn ω₁) dep r b)))) ↔
      (ω₂ ∈ startBandDyn dep ∧ 0 ≤ θ (.devRegimeParam x 0 (PathSample.hostRegime
        (extractHyper θ) h (PathSample.requestAt (extractHyper θ) (extractDyn ω₂) dep r b))))
    rw [hband, hreq]
  have hpreE : e ⁻¹' (S₁ ×ˢ Set.univ) = E := by ext ω; simp [e, splitPiEquiv, S₁, E]
  have hpreG : e ⁻¹' (Set.univ ×ˢ S₂) = G := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, S₂, Set.mem_ofPred_eq]
    exact hG_inv (e.symm ((e ω₀).1, (e ω).2)) ω fun c hc => by
      change (if hc' : c = cExp then ω₀ c else ω c) = ω c
      exact dite_eq_right hc
  have hpreGE : e ⁻¹' (S₁ ×ˢ S₂) = G ∩ E := by
    ext ω
    have h1 : (e ω).1 ∈ S₁ ↔ ω ∈ E := by
      have := Set.ext_iff.mp hpreE ω
      simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true] using this
    have h2 : (e ω).2 ∈ S₂ ↔ ω ∈ G := by
      have := Set.ext_iff.mp hpreG ω
      simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and] using this
    exact ⟨fun ⟨ha, hb⟩ => ⟨h2.mp hb, h1.mp ha⟩, fun ⟨hb, ha⟩ => ⟨h1.mpr ha, h2.mpr hb⟩⟩
  have hprod : dynMeasure (G ∩ E) = dynMeasure G * dynMeasure E := by
    have h1 : dynMeasure (G ∩ E) = μ₁ S₁ * μ₂ S₂ := by
      rw [← hpreGE]
      dsimp only [dynMeasure, e, μ₁, μ₂]
      rw [hmp.measure_preimage (hS₁m.prod hS₂m).nullMeasurableSet, Measure.prod_prod]
    have h2 : dynMeasure G = μ₂ S₂ := by
      rw [← hpreG]
      dsimp only [dynMeasure, e, μ₂]
      rw [hmp.measure_preimage (MeasurableSet.univ.prod hS₂m).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul]
    have h3 : dynMeasure E = μ₁ S₁ := by
      rw [← hpreE]
      dsimp only [dynMeasure, e, μ₁]
      rw [hmp.measure_preimage (hS₁m.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, measure_univ, mul_one]
    rw [h1, h2, h3, mul_comm]
  have hE_ge : p₀ ≤ dynMeasure E := by
    have hmpE := measurePreserving_eval_infinitePi (dynCoordLaw (H := H) (R := R)) cExp
    have hE_eq : dynMeasure E = unitExp (Set.Ici (thr / rxCbScaleLo (θ (.xiHostOs h)) 0)) :=
      hmpE.measure_preimage measurableSet_Ici.nullMeasurableSet
    rw [hE_eq]
    have hnn : 0 ≤ thr / rxCbScaleLo (θ (.xiHostOs h)) 0 :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (dep.speakerLead_pos r).le)
        (rxCbScaleLo_pos _ 0).le
    have hneg : -(thr / rxCbScaleLo (θ (.xiHostOs h)) 0) = -thr / rxCbScaleLo (θ (.xiHostOs h)) 0 :=
      (neg_div _ _).symm
    dsimp only [p₀]
    rw [← hneg]
    exact unitExp_Ici_ge_local hnn
  calc dynMeasure G * p₀
      ≤ dynMeasure G * dynMeasure E := mul_le_mul_right hE_ge _
    _ = dynMeasure (G ∩ E) := hprod.symm
    _ ≤ dynMeasure (G ∩ {ω : DynSpace H R | (θ, ω) ∈ rxSuffEvent dep r b 0}) := measure_mono hsub

/-- **Almost-everywhere strict positivity of `unifiedCondRxFloor`:**
whenever `0 < R` and `0 < c.missed`, `0 < unifiedCondRxFloor dep c θ` for `hyperMeasure`-a.e.
`θ : HyperSpace H R`. -/
theorem unifiedCondRxFloor_pos_ae (dep : Deployment H R) {c : Weights}
    (hR : 0 < R) (hm : 0 < c.missed) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, 0 < unifiedCondRxFloor dep c θ := by
  classical
  let r₀ : Fin R := ⟨0, hR⟩
  let h := dep.host r₀
  let x := some (dep.device r₀)
  let B := dep.devBlockSize x
  have hB : 0 < B := dep.devBlockSize_pos x
  let L₀ : ℝ := 2 * Real.exp maxClockLogRate * ((B : ℝ) / dep.rate)
  have hL₀ : 0 < L₀ := mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (div_pos (by exact_mod_cast hB) dep.rate_pos)
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hTpos : ∀ n, 0 < T n := fun n => by positivity
  let C_start : ℝ := 1 + Real.exp maxClockLogRate * dep.speakerLead r₀
    + 2 * Real.exp (-2 * maxClockLogRate)
    + Real.exp (-maxClockLogRate) * (((B : ℝ) + 1) / dep.rate)
  have hCs_pos : 0 < C_start := by
    have h1 : 0 < Real.exp maxClockLogRate * dep.speakerLead r₀ :=
      mul_pos (Real.exp_pos _) (dep.speakerLead_pos r₀)
    have h2 : 0 < 2 * Real.exp (-2 * maxClockLogRate) := mul_pos (by norm_num) (Real.exp_pos _)
    have h3 : 0 < Real.exp (-maxClockLogRate) * (((B : ℝ) + 1) / dep.rate) :=
      mul_pos (Real.exp_pos _) (div_pos (by positivity) dep.rate_pos)
    linarith
  let nk : ℕ → ℕ := fun k =>
    ⌈Real.exp (2 * maxClockLogRate) * (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start)⌉₊
  have hnk_top : Tendsto nk atTop atTop := by
    have hreal : Tendsto (fun k : ℕ =>
        Real.exp (2 * maxClockLogRate) * (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start)) atTop atTop := by
      have hpow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun k => Nat.lt_two_pow_self.le) tendsto_id)
      have hmul : Tendsto (fun k : ℕ => ((2 * (2 ^ k) : ℕ) : ℝ) * L₀) atTop atTop := by
        have hrew : (fun k : ℕ => ((2 * (2 ^ k) : ℕ) : ℝ) * L₀)
            = fun k => (2 * L₀) * ((2 ^ k : ℕ) : ℝ) := funext fun k => by push_cast; ring
        rw [hrew]
        exact Tendsto.const_mul_atTop (by linarith) hpow
      exact Tendsto.const_mul_atTop (Real.exp_pos _) (tendsto_atTop_add_const_right _ C_start hmul)
    exact tendsto_nat_ceil_atTop.comp hreal
  let Qmin : ℕ := ⌈1 / L₀⌉₊
  let C_T : ℝ := Real.exp (2 * maxClockLogRate) * (2 * L₀ + 1) + 1
  have hCT_pos : 0 < C_T := by
    have : 0 < Real.exp (2 * maxClockLogRate) * (2 * L₀ + 1) :=
      mul_pos (Real.exp_pos _) (by linarith)
    linarith
  filter_upwards [ae_hyperMeasure_goodFresh_density (H := H) (R := R) h x hL₀] with θ hθ
  obtain ⟨cθ, hcθ, hgood_ev⟩ := hθ
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hgood_ev
  set thr := Real.exp maxClockLogRate * dep.speakerLead r₀
  set p₀ := ENNReal.ofReal (Real.exp (-thr / rxCbScaleLo (θ (.xiHostOs h)) 0))
  have hp₀_pos : 0 < p₀ := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  set δ : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ((c.missed : ℝ≥0∞) * p₀ * dynMeasure (startBandDyn dep)
    * ENNReal.ofReal ((cθ / 2) / C_T))
  have hδ_pos : 0 < δ := by
    have h1 : (R : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top R)
    have h2 : (c.missed : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hm.ne'
    have h3 : ENNReal.ofReal ((cθ / 2) / C_T) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos (half_pos hcθ) hCT_pos)).ne'
    exact ENNReal.mul_pos h1 (ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos h2 hp₀_pos.ne').ne'
      (dynMeasure_startBandDyn_pos dep).ne').ne' h3).ne'
  -- Pick `K₁` large enough that `2^k` dominates `C_start + 2` and `2 * Qmin / cθ`.
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun k => Nat.lt_two_pow_self.le) tendsto_id)).eventually_ge_atTop
      (max (C_start + 2) (2 * (Qmin : ℝ) / cθ)))
  set K := max K₀ K₁
  have hsub_ge : ∀ k ≥ K, δ ≤ ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c (1 : ℝ) T r (nk k) (θ, ω) ∂dynMeasure := by
    intro k hk
    have hk0 : K₀ ≤ k := (le_max_left K₀ K₁).trans hk
    have hk1 : K₁ ≤ k := (le_max_right K₀ K₁).trans hk
    have h2k_Cs : C_start + 2 ≤ ((2 ^ k : ℕ) : ℝ) := (le_max_left _ _).trans (hK₁ k hk1)
    have h2k_Q : 2 * (Qmin : ℝ) / cθ ≤ ((2 ^ k : ℕ) : ℝ) := (le_max_right _ _).trans (hK₁ k hk1)
    set n := nk k
    set N := rxBlockCount dep (1 : ℝ) T n r₀
    -- Upper bound `T n ≤ C_T * 2^k`.
    have hTn_le : T n ≤ C_T * ((2 ^ k : ℕ) : ℝ) := by
      have hceil : (n : ℝ) < Real.exp (2 * maxClockLogRate)
          * (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2k_ge : C_start ≤ ((2 ^ k : ℕ) : ℝ) := by linarith
      have h2k_ge2 : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by linarith [hCs_pos]
      have hmul : (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start)
          ≤ (2 * L₀ + 1) * ((2 ^ k : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
      have hexp := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (2 * maxClockLogRate)).le
      dsimp only [T, C_T]; linarith
    -- Lower bound `Real.exp (-2 * maxClockLogRate) * T n - C_start ≥ 2 * 2^k * L₀`.
    have hTn_ge : ((2 * (2 ^ k) : ℕ) : ℝ) * L₀
        ≤ Real.exp (-2 * maxClockLogRate) * T n - C_start := by
      have hceil : Real.exp (2 * maxClockLogRate) * (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start)
          ≤ (n : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_left hceil (Real.exp_pos (-2 * maxClockLogRate)).le
      have hexp : Real.exp (-2 * maxClockLogRate) * Real.exp (2 * maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      have h1 : ((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start
          ≤ Real.exp (-2 * maxClockLogRate) * (n : ℝ) := by
        calc ((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start
            = (Real.exp (-2 * maxClockLogRate) * Real.exp (2 * maxClockLogRate))
              * (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start) := by rw [hexp, one_mul]
          _ = Real.exp (-2 * maxClockLogRate)
              * (Real.exp (2 * maxClockLogRate)
                * (((2 * (2 ^ k) : ℕ) : ℝ) * L₀ + C_start)) := by ring
          _ ≤ Real.exp (-2 * maxClockLogRate) * (n : ℝ) := hmul
      dsimp only [T]
      have : 0 < Real.exp (-2 * maxClockLogRate) := Real.exp_pos _
      linarith
    -- Define the set of usable good fresh slots `Qgood` (`q < 2^k` and `q ≥ Qmin`).
    let Qall : Finset ℕ := (Finset.range (2 ^ k)).filter fun q =>
      θ (.swHostCells h) ∈ freshSlotEvent L₀ (PathSample.hostSwRate (extractHyper θ) h) q
        ∧ 0 ≤ θ (.devRegimeParam x 0
            (PathSample.hostRegime (extractHyper θ) h (((2 * q + 1 : ℕ) : ℝ) * L₀)))
    let Qgood : Finset ℕ := Qall.filter (fun q => Qmin ≤ q)
    have hQgood_ge : (cθ / 2) * ((2 ^ k : ℕ) : ℝ) ≤ (Qgood.card : ℝ) := by
      have hQall_ge : cθ * ((2 ^ k : ℕ) : ℝ) ≤ (Qall.card : ℝ) := hK₀ k hk0
      have hbad_sub : Qall.filter (fun q => ¬ Qmin ≤ q) ⊆ Finset.range Qmin := by
        intro q hq
        rw [Finset.mem_range]
        exact not_le.mp (Finset.mem_filter.mp hq).2
      have hbad_card : (Qall.filter (fun q => ¬ Qmin ≤ q)).card ≤ Qmin :=
        (Finset.card_le_card hbad_sub).trans (by simp)
      have hsplit : Qgood.card + (Qall.filter (fun q => ¬ Qmin ≤ q)).card = Qall.card :=
        Finset.card_filter_add_card_filter_not (s := Qall) (p := fun q => Qmin ≤ q)
      have hQmin_le : (Qmin : ℝ) ≤ (cθ / 2) * ((2 ^ k : ℕ) : ℝ) := by
        have := (div_le_iff₀ hcθ).mp h2k_Q
        linarith
      have hsplitR : (Qgood.card : ℝ) + ((Qall.filter (fun q => ¬ Qmin ≤ q)).card : ℝ)
          = (Qall.card : ℝ) := by exact_mod_cast hsplit
      have hbadR : ((Qall.filter (fun q => ¬ Qmin ≤ q)).card : ℝ) ≤ (Qmin : ℝ) := by
        exact_mod_cast hbad_card
      linarith
    -- Deterministic slot hitting: for every `ω ∈ startBandDyn dep`, at least `Qgood.card` blocks
    -- `b < N` have `0 ≤ θ (.devRegimeParam x 0 (hostRegime θ h (requestAt θ ω dep r₀ b)))`.
    let Gb : ℕ → Set (DynSpace H R) := fun b =>
      {ω ∈ startBandDyn dep |
        0 ≤ θ (.devRegimeParam x 0 (PathSample.hostRegime (extractHyper θ) h
          (PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r₀ b)))}
    have hhit : ∀ ω ∈ startBandDyn dep,
        (Qgood.card : ℝ≥0∞)
          ≤ ∑ b ∈ Finset.range N, (Gb b).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω hω
      set req : ℕ → Time := fun b =>
        PathSample.requestAt (extractHyper θ) (extractDyn ω) dep r₀ b
      have hreg := extractRegular θ ω
      have hst_bd : -1 ≤ PathSample.devStartTime (extractDyn ω) (dep.device r₀)
          ∧ PathSample.devStartTime (extractDyn ω) (dep.device r₀) ≤ 1 := by
        have hI := hω (dep.device r₀)
        unfold PathSample.devStartTime
        change -1 ≤ (1 / 4 : ℝ) * ω (.devStartG (dep.device r₀))
          ∧ (1 / 4 : ℝ) * ω (.devStartG (dep.device r₀)) ≤ 1
        constructor <;> linarith [hI.1, hI.2]
      have hreq0_bounds :
          PathSample.devStartTime (extractDyn ω) (dep.device r₀)
              - Real.exp maxClockLogRate * dep.speakerLead r₀ ≤ req 0
            ∧ req 0 ≤ PathSample.devStartTime (extractDyn ω) (dep.device r₀) := by
        have hb := devTimeOf_sub_bounds (extractHyper θ) (extractDyn ω) hreg dep x
          (PathSample.devStartTime (extractDyn ω) (dep.device r₀))
          (show -dep.speakerLead r₀ ≤ 0 by linarith [dep.speakerLead_pos r₀])
        rw [devTimeOf_zero (extractHyper θ) (extractDyn ω) hreg dep x, zero_sub, neg_neg] at hb
        have hreq0 : PathSample.devTimeOf (extractHyper θ) (extractDyn ω) dep x
            (PathSample.devStartTime (extractDyn ω) (dep.device r₀)) (-dep.speakerLead r₀)
            = req 0 := by
          unfold req PathSample.requestAt; simp [x]
        rw [hreq0] at hb
        have hpos : 0 ≤ Real.exp (-maxClockLogRate) * dep.speakerLead r₀ :=
          mul_nonneg (Real.exp_pos _).le (dep.speakerLead_pos r₀).le
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      have hreq_step : ∀ b : ℕ, 0 < req (b + 1) - req b ∧ req (b + 1) - req b ≤ L₀ / 2 :=
        fun b => by
        have hle : (((b * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀)
            ≤ ((((b + 1) * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀) := by
          refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ dep.rate_pos.le) _
          exact_mod_cast Nat.mul_le_mul_right B (Nat.le_succ b)
        have hb := devTimeOf_sub_bounds (extractHyper θ) (extractDyn ω) hreg dep x
          (PathSample.devStartTime (extractDyn ω) (dep.device r₀)) hle
        have hdiff : ((((b + 1) * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀)
            - (((b * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀) = (B : ℝ) / dep.rate := by
          have : ((b + 1) * B : ℕ) = b * B + B := by ring
          rw [this]; push_cast; ring
        rw [hdiff] at hb
        have hpos : 0 < Real.exp (-maxClockLogRate) * ((B : ℝ) / dep.rate) :=
          mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast hB) dep.rate_pos)
        exact ⟨lt_of_lt_of_le hpos hb.1, by
          have hL2 : L₀ / 2 = Real.exp maxClockLogRate * ((B : ℝ) / dep.rate) := by
            dsimp only [L₀]; ring
          rw [hL2]; exact hb.2⟩
      have hreq_mono : StrictMono req :=
        strictMono_nat_of_lt_succ fun b => sub_pos.mp (hreq_step b).1
      have hreqN_ge : ((2 * (2 ^ k) : ℕ) : ℝ) * L₀ ≤ req N := by
        have hle0N : (-dep.speakerLead r₀)
            ≤ (((N * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀) := by
          linarith [div_nonneg (Nat.cast_nonneg (N * B)) dep.rate_pos.le]
        have hb := (devTimeOf_sub_bounds (extractHyper θ) (extractDyn ω) hreg dep x
          (PathSample.devStartTime (extractDyn ω) (dep.device r₀)) hle0N).1
        have hdiff : (((N * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀) - (-dep.speakerLead r₀)
            = ((N * B : ℕ) : ℝ) / dep.rate := by ring
        rw [hdiff] at hb
        have hreq0_eq : PathSample.devTimeOf (extractHyper θ) (extractDyn ω) dep x
            (PathSample.devStartTime (extractDyn ω) (dep.device r₀)) (-dep.speakerLead r₀)
            = req 0 := by unfold req PathSample.requestAt; simp [x]
        rw [hreq0_eq] at hb
        have hNB_ge : (T n - 2) * (dep.rate * Real.exp (-maxClockLogRate)) - ((B : ℝ) + 1)
            ≤ ((N * B : ℕ) : ℝ) := by
          set X := max 0 (T n - 1 - 1) * (dep.rate * Real.exp (-maxClockLogRate))
          have hdiv : (⌊X⌋₊ : ℝ) < ((N * B : ℕ) : ℝ) + (B : ℝ) := by
            have hlt : ⌊X⌋₊ < (⌊X⌋₊ / B) * B + B := Nat.lt_div_mul_add hB
            exact_mod_cast hlt
          have hfl : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
          have hX_ge : (T n - 2) * (dep.rate * Real.exp (-maxClockLogRate)) ≤ X := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
            linarith [le_max_right (0 : ℝ) (T n - 1 - 1)]
          linarith
        have hdiv_ge : Real.exp (-maxClockLogRate) * (T n - 2) - ((B : ℝ) + 1) / dep.rate
            ≤ ((N * B : ℕ) : ℝ) / dep.rate := by
          have := div_le_div_of_nonneg_right hNB_ge dep.rate_pos.le
          have hsimp : ((T n - 2) * (dep.rate * Real.exp (-maxClockLogRate)) - ((B : ℝ) + 1))
                / dep.rate
              = Real.exp (-maxClockLogRate) * (T n - 2) - ((B : ℝ) + 1) / dep.rate := by
            field_simp [dep.rate_pos.ne']
          linarith
        have hmul_ge := mul_le_mul_of_nonneg_left hdiv_ge (Real.exp_pos (-maxClockLogRate)).le
        have hexp2 : Real.exp (-maxClockLogRate) * Real.exp (-maxClockLogRate)
            = Real.exp (-2 * maxClockLogRate) := by
          rw [← Real.exp_add]; congr 1; ring
        have hcalc : Real.exp (-maxClockLogRate)
              * (Real.exp (-maxClockLogRate) * (T n - 2) - ((B : ℝ) + 1) / dep.rate)
            = Real.exp (-2 * maxClockLogRate) * T n - 2 * Real.exp (-2 * maxClockLogRate)
              - Real.exp (-maxClockLogRate) * (((B : ℝ) + 1) / dep.rate) := by
          rw [mul_sub, ← mul_assoc, hexp2]; ring
        have hreqN_eq : PathSample.devTimeOf (extractHyper θ) (extractDyn ω) dep x
            (PathSample.devStartTime (extractDyn ω) (dep.device r₀))
            (((N * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r₀) = req N := rfl
        rw [hreqN_eq] at hb
        dsimp only [C_start] at hTn_ge
        linarith [hst_bd.1, hreq0_bounds.1]
      -- For every `q ∈ Qgood`, find a block `b < N` inside `[((2q + 1) L₀), ((2q + 2) L₀))`.
      have hex_b : ∀ q ∈ Qgood, ∃ b < N,
          ((2 * q + 1 : ℕ) : ℝ) * L₀ ≤ req b ∧ req b < ((2 * q + 2 : ℕ) : ℝ) * L₀
            ∧ ω ∈ Gb b := by
        intro q hq
        have hqAll : q ∈ Qall := (Finset.mem_filter.mp hq).1
        have hqMin : Qmin ≤ q := (Finset.mem_filter.mp hq).2
        have hqLt : q < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hqAll).1
        have hqProp := (Finset.mem_filter.mp hqAll).2
        have hlow_ge1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) * L₀ := by
          have h1 : 1 / L₀ ≤ (Qmin : ℝ) := Nat.le_ceil _
          have h2 : (Qmin : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : Qmin ≤ 2 * q + 1)
          have := mul_le_mul_of_nonneg_right (h1.trans h2) hL₀.le
          rwa [div_mul_cancel₀ _ hL₀.ne'] at this
        have hhi_le : ((2 * q + 2 : ℕ) : ℝ) * L₀ ≤ req N := by
          have hq2 : ((2 * q + 2 : ℕ) : ℝ) ≤ ((2 * (2 ^ k) : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * q + 2 ≤ 2 * (2 ^ k) by omega)
          exact (mul_le_mul_of_nonneg_right hq2 hL₀.le).trans hreqN_ge
        have hlow_lt_hi : ((2 * q + 1 : ℕ) : ℝ) * L₀ < ((2 * q + 2 : ℕ) : ℝ) * L₀ := by
          refine mul_lt_mul_of_pos_right ?_ hL₀
          exact_mod_cast Nat.lt_succ_self (2 * q + 1)
        have hex : ∃ b : ℕ, ((2 * q + 1 : ℕ) : ℝ) * L₀ ≤ req b :=
          ⟨N, hlow_lt_hi.le.trans hhi_le⟩
        set b := Nat.find hex
        have hb_ge : ((2 * q + 1 : ℕ) : ℝ) * L₀ ≤ req b := Nat.find_spec hex
        have hb_lt_hi : req b < ((2 * q + 2 : ℕ) : ℝ) * L₀ := by
          cases hb0 : b with
          | zero =>
            rw [hb0] at hb_ge
            have : req 0 ≤ 1 := hreq0_bounds.2.trans hst_bd.2
            linarith
          | succ b' =>
            have hprev : req b' < ((2 * q + 1 : ℕ) : ℝ) * L₀ :=
              not_le.mp (Nat.find_min hex (show b' < b by omega))
            have hst := (hreq_step b').2
            have hadd : ((2 * q + 2 : ℕ) : ℝ) * L₀ = ((2 * q + 1 : ℕ) : ℝ) * L₀ + L₀ := by
              push_cast; ring
            linarith
        have hb_lt_N : b < N := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (hhi_le.trans (hreq_mono.monotone hge)) hb_lt_hi
        -- Monotonicity of `hostRegime` on the switch-free slot fixes the regime at `req b`.
        have hreg_eq : PathSample.hostRegime (extractHyper θ) h (req b)
            = PathSample.hostRegime (extractHyper θ) h (((2 * q + 1 : ℕ) : ℝ) * L₀) := by
          have hlam_nn : 0 ≤ PathSample.hostSwRate (extractHyper θ) h :=
            (PathSample.logNorm_pos _ _ _).le
          have hsw_eq : extractHyper θ (.swHostCells h)
                (PathSample.hostSwRate (extractHyper θ) h * (((2 * q + 2 : ℕ) : ℝ) * L₀))
              = extractHyper θ (.swHostCells h)
                (PathSample.hostSwRate (extractHyper θ) h * (((2 * q + 1 : ℕ) : ℝ) * L₀)) :=
            sub_eq_zero.mp hqProp.1.2
          have hlo := regimeIdx_mono (hreg.swHost_mono h) hlam_nn hb_ge
          have hhi := regimeIdx_mono (hreg.swHost_mono h) hlam_nn hb_lt_hi.le
          have hend : PathSample.hostRegime (extractHyper θ) h (((2 * q + 2 : ℕ) : ℝ) * L₀)
              = PathSample.hostRegime (extractHyper θ) h (((2 * q + 1 : ℕ) : ℝ) * L₀) := by
            unfold PathSample.hostRegime regimeIdx; rw [hsw_eq]
          exact le_antisymm (hhi.trans hend.le) hlo
        refine ⟨b, hb_lt_N, hb_ge, hb_lt_hi, hω, ?_⟩
        rw [hreg_eq]; exact hqProp.2
      choose f hf using fun q : {q // q ∈ Qgood} => hex_b q.1 q.2
      have hf_inj : Set.InjOn (fun q => if hq : q ∈ Qgood then f ⟨q, hq⟩ else 0) ↑Qgood := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hq1' : q₁ ∈ Qgood := hq₁
        have hq2' : q₂ ∈ Qgood := hq₂
        dsimp only at heq
        rw [dite_eq_left hq1', dite_eq_left hq2'] at heq
        have h1 := hf ⟨q₁, hq₁⟩
        have h2 := hf ⟨q₂, hq₂⟩
        rw [heq] at h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((2 * q₁ + 2 : ℕ) : ℝ) * L₀ ≤ ((2 * q₂ + 1 : ℕ) : ℝ) * L₀ := by
            refine mul_le_mul_of_nonneg_right ?_ hL₀.le
            exact_mod_cast (show 2 * q₁ + 2 ≤ 2 * q₂ + 1 by omega)
          linarith [h1.2.2.1, h2.2.1]
        · have hle : ((2 * q₂ + 2 : ℕ) : ℝ) * L₀ ≤ ((2 * q₁ + 1 : ℕ) : ℝ) * L₀ := by
            refine mul_le_mul_of_nonneg_right ?_ hL₀.le
            exact_mod_cast (show 2 * q₂ + 2 ≤ 2 * q₁ + 1 by omega)
          linarith [h2.2.2.1, h1.2.1]
      let g : ℕ → ℕ := fun q => if hq : q ∈ Qgood then f ⟨q, hq⟩ else 0
      have hsub_img : Qgood.image g ⊆ (Finset.range N).filter (fun b => ω ∈ Gb b) := by
        intro b hb
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
        dsimp only [g]; rw [dite_eq_left hq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hf ⟨q, hq⟩).1, (hf ⟨q, hq⟩).2.2.2⟩
      have hcard_le : Qgood.card ≤ ((Finset.range N).filter (fun b => ω ∈ Gb b)).card := by
        calc Qgood.card = (Qgood.image g).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ ((Finset.range N).filter (fun b => ω ∈ Gb b)).card := Finset.card_le_card hsub_img
      have hsum_eq : ∑ b ∈ Finset.range N, (Gb b).indicator (fun _ => (1 : ℝ≥0∞)) ω
          = (((Finset.range N).filter (fun b => ω ∈ Gb b)).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hmem : ω ∈ Gb b
        · rw [Set.indicator_of_mem hmem, ite_eq_left hmem, Nat.cast_one]
        · rw [Set.indicator_of_notMem hmem, ite_eq_right hmem, Nat.cast_zero]
      rw [hsum_eq]
      exact_mod_cast hcard_le
    -- Integrate over `dynMeasure` using `dynMeasure_goodBlock_inter_rxSuff`.
    have hGb_m : ∀ b : ℕ, MeasurableSet (Gb b) := fun b =>
      measurableSet_goodBlockDyn dep θ r₀ b
    have hsum_Gb : dynMeasure (startBandDyn dep) * (Qgood.card : ℝ≥0∞)
        ≤ ∑ b ∈ Finset.range N, dynMeasure (Gb b) := by
      have hlhs : dynMeasure (startBandDyn dep) * (Qgood.card : ℝ≥0∞)
          = ∫⁻ _ω in startBandDyn dep, (Qgood.card : ℝ≥0∞) ∂dynMeasure := by
        rw [setLIntegral_const, mul_comm]
      rw [hlhs]
      calc ∫⁻ _ω in startBandDyn dep, (Qgood.card : ℝ≥0∞) ∂dynMeasure
          ≤ ∫⁻ ω in startBandDyn dep,
              ∑ b ∈ Finset.range N, (Gb b).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂dynMeasure :=
            setLIntegral_mono' (measurableSet_startBandDyn dep) hhit
        _ ≤ ∫⁻ ω, ∑ b ∈ Finset.range N, (Gb b).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂dynMeasure :=
            setLIntegral_le_lintegral _ _
        _ = ∑ b ∈ Finset.range N,
              ∫⁻ ω, (Gb b).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂dynMeasure :=
            lintegral_finsetSum _ fun b _ => measurable_const.indicator (hGb_m b)
        _ = ∑ b ∈ Finset.range N, dynMeasure (Gb b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [lintegral_indicator_const (hGb_m b), one_mul]
    have hr₀_int : (c.missed : ℝ≥0∞) * p₀ * dynMeasure (startBandDyn dep)
          * ENNReal.ofReal ((cθ / 2) / C_T)
        ≤ ∫⁻ ω : DynSpace H R, rxSpeakerObs dep c (1 : ℝ) T r₀ n (θ, ω) ∂dynMeasure := by
      let Eb : ℕ → Set (DynSpace H R) := fun b =>
        Gb b ∩ {ω : DynSpace H R | (θ, ω) ∈ rxSuffEvent dep r₀ b 0}
      have hEb_m : ∀ b : ℕ, MeasurableSet (Eb b) := fun b =>
        (hGb_m b).inter ((measurableSet_rxSuffEvent dep r₀ b 0).preimage
          (measurable_const.prodMk measurable_id))
      have hpt_le : ∀ ω : DynSpace H R,
          ((c.missed : ℝ≥0∞) / ENNReal.ofReal (T n))
              * ∑ b ∈ Finset.range N, (Eb b).indicator (fun _ => (1 : ℝ≥0∞)) ω
            ≤ rxSpeakerObs dep c (1 : ℝ) T r₀ n (θ, ω) := fun ω => by
        by_cases hband : ω ∈ startBandDyn dep
        · have hsg : (θ, ω) ∈ startGoodSet dep (1 : ℝ) := fun r => by
            unfold PathSample.devStartTime
            change (1 / 4 : ℝ) * ω (.devStartG (dep.device r)) ≤ 1
            linarith [(hband (dep.device r)).2]
          unfold rxSpeakerObs
          rw [Set.indicator_of_mem hsg, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          refine mul_le_mul_left (mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _) _
          refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
              (rxSuffEvent dep r₀ b j).indicator (fun _ => (1 : ℝ≥0∞)) (θ, ω))
            (fun _ _ => zero_le) (Finset.mem_range.mpr hB))
          by_cases hmem : ω ∈ Eb b
          · have hrx : (θ, ω) ∈ rxSuffEvent dep r₀ b 0 := hmem.2
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hrx]
          · rw [Set.indicator_of_notMem hmem]; exact zero_le
        · have hzero : ∑ b ∈ Finset.range N, (Eb b).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 :=
            Finset.sum_eq_zero fun b _ =>
              Set.indicator_of_notMem (fun h' : ω ∈ Eb b => hband h'.1.1) _
          rw [hzero, mul_zero]; exact zero_le
      have hratio : ENNReal.ofReal ((cθ / 2) / C_T)
          ≤ (Qgood.card : ℝ≥0∞) / ENNReal.ofReal (T n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (hTpos n)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        calc (cθ / 2) / C_T
            = ((cθ / 2) * ((2 ^ k : ℕ) : ℝ)) / (C_T * ((2 ^ k : ℕ) : ℝ)) := by
              field_simp [hCT_pos.ne', h2k_pos.ne']
          _ ≤ (Qgood.card : ℝ) / T n :=
              div_le_div₀ (Nat.cast_nonneg _) hQgood_ge (hTpos n) hTn_le
      calc (c.missed : ℝ≥0∞) * p₀ * dynMeasure (startBandDyn dep) * ENNReal.ofReal ((cθ / 2) / C_T)
          ≤ (c.missed : ℝ≥0∞) * p₀ * dynMeasure (startBandDyn dep)
              * ((Qgood.card : ℝ≥0∞) / ENNReal.ofReal (T n)) := mul_le_mul_right hratio _
        _ = ((c.missed : ℝ≥0∞) / ENNReal.ofReal (T n))
              * ((dynMeasure (startBandDyn dep) * (Qgood.card : ℝ≥0∞)) * p₀) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ ((c.missed : ℝ≥0∞) / ENNReal.ofReal (T n))
              * ((∑ b ∈ Finset.range N, dynMeasure (Gb b)) * p₀) :=
              mul_le_mul_right (mul_le_mul_left hsum_Gb _) _
        _ = ((c.missed : ℝ≥0∞) / ENNReal.ofReal (T n))
              * ∑ b ∈ Finset.range N, (dynMeasure (Gb b) * p₀) := by rw [Finset.sum_mul]
        _ ≤ ((c.missed : ℝ≥0∞) / ENNReal.ofReal (T n))
              * ∑ b ∈ Finset.range N, dynMeasure (Eb b) :=
              mul_le_mul_right (Finset.sum_le_sum fun b _ =>
                dynMeasure_goodBlock_inter_rxSuff dep θ r₀ b) _
        _ = ∫⁻ ω : DynSpace H R, ((c.missed : ℝ≥0∞) / ENNReal.ofReal (T n))
              * ∑ b ∈ Finset.range N, (Eb b).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂dynMeasure := by
              rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.coe_ne_top
                    (ENNReal.ofReal_pos.mpr (hTpos n)).ne'),
                lintegral_finsetSum _ fun b _ => measurable_const.indicator (hEb_m b)]
              congr 1; refine Finset.sum_congr rfl fun b _ => ?_
              rw [lintegral_indicator_const (hEb_m b), one_mul]
        _ ≤ ∫⁻ ω : DynSpace H R, rxSpeakerObs dep c (1 : ℝ) T r₀ n (θ, ω) ∂dynMeasure :=
              lintegral_mono hpt_le
    calc δ = (R : ℝ≥0∞)⁻¹ * ((c.missed : ℝ≥0∞) * p₀ * dynMeasure (startBandDyn dep)
              * ENNReal.ofReal ((cθ / 2) / C_T)) := rfl
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∫⁻ ω : DynSpace H R, rxSpeakerObs dep c (1 : ℝ) T r₀ n (θ, ω)
            ∂dynMeasure := mul_le_mul_right hr₀_int _
      _ = ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * rxSpeakerObs dep c (1 : ℝ) T r₀ n (θ, ω)
            ∂dynMeasure :=
            (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))).symm
      _ ≤ ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            rxSpeakerObs dep c (1 : ℝ) T r n (θ, ω) ∂dynMeasure :=
            lintegral_mono fun ω => mul_le_mul_right (Finset.single_le_sum
              (f := fun r => rxSpeakerObs dep c (1 : ℝ) T r n (θ, ω))
              (fun _ _ => zero_le) (Finset.mem_univ r₀)) _
  -- Since `nk k → ∞`, `δ` is frequently achieved, hence `δ ≤ limsup ≤ unifiedCondRxFloor`.
  have hfreq : ∃ᶠ n : ℕ in atTop, δ ≤ ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c (1 : ℝ) T r n (θ, ω) ∂dynMeasure := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hnk_top.eventually_ge_atTop M)
    exact ⟨nk (max K K₂), hK₂ (max K K₂) (le_max_right K K₂),
      hsub_ge (max K K₂) (le_max_left K K₂)⟩
  have hls : δ ≤ limsup (fun n : ℕ => ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c (1 : ℝ) T r n (θ, ω) ∂dynMeasure) atTop :=
    le_limsup_of_frequently_le hfreq (by isBoundedDefault)
  have hls' : δ ≤ limsup (fun n : ℕ => ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c ((1 : ℕ) : ℝ) T r n (θ, ω) ∂dynMeasure) atTop := by
    simpa only [Nat.cast_one] using hls
  exact lt_of_lt_of_le hδ_pos (hls'.trans (le_iSup (fun M₀ : ℕ =>
    limsup (fun n : ℕ => ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      rxSpeakerObs dep c (M₀ : ℝ) T r n (θ, ω) ∂dynMeasure) atTop) 1))

end PositivityAE

/-! ## 4. Upgraded `UnifiedConditionalOptimalWithin` with strictly positive per-`θ` floor -/

section ConditionalOptimalityPosFloor

private theorem unifiedCondCeiling_pos [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {c : Weights} (hm : 0 < c.missed) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (θ : HyperSpace H R) :
    0 < unifiedCondCeiling dep lookahead c u adaptTime ermWindow θ := by
  unfold unifiedCondCeiling
  have hterm : 0 < (c.missed : ℝ≥0∞)
      * ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) + 3 + u)
          * (dep.rate * Real.exp maxClockLogRate)) := by
    refine ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hm.ne') (ENNReal.ofReal_pos.mpr ?_).ne'
    exact mul_pos (by linarith [Real.exp_pos (2 * maxClockLogRate)])
      (mul_pos dep.rate_pos (Real.exp_pos _))
  exact lt_of_lt_of_le hterm (le_add_self.trans (le_add_right le_rfl))

private theorem unifiedCondSharpCeiling_pos [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {c : Weights} (hm : 0 < c.missed) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (θ : HyperSpace H R) (μ : ℝ) :
    0 < unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ μ := by
  unfold unifiedCondSharpCeiling
  have hexp_gt1 : 1 < Real.exp (2 * maxClockLogRate) :=
    Real.one_lt_exp_iff.mpr (by unfold maxClockLogRate; norm_num)
  have hterm : 0 < (c.missed : ℝ≥0∞)
      * ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u)
          * (dep.rate * Real.exp maxClockLogRate)) := by
    refine ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hm.ne') (ENNReal.ofReal_pos.mpr ?_).ne'
    exact mul_pos (by linarith) (mul_pos dep.rate_pos (Real.exp_pos _))
  exact lt_of_lt_of_le hterm
    ((mul_le_mul_right (le_add_right le_rfl) _).trans (le_add_self.trans (le_add_right le_rfl)))

/-- **Upgraded unconditional `UnifiedConditionalOptimalWithin` with strictly positive per-`θ` Bayes
oracle floor:** for `hyperMeasure`-a.e. `θ`, `0 < unifiedCondRxFloor dep c θ < ⊤`, the margin
`U θ - unifiedCondRxFloor dep c θ` is strictly smaller than `U θ`, and `unifiedSolution` achieves
`UnifiedConditionalOptimalWithin` with that tightened margin on every slice `S`. -/
theorem unifiedSolution_unifiedConditionalOptimalWithin_posFloor_ae [DecidableEq H] [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hR : 0 < R) (hm : 0 < c.missed)
    (S : Set (HyperSpace H R)) :
    let U := unifiedCondCeiling dep lookahead c u adaptTime ermWindow
    let F := unifiedCondRxFloor dep c
    (∀ᵐ θ : HyperSpace H R ∂hyperMeasure, 0 < F θ ∧ F θ < ⊤ ∧ U θ - F θ < U θ)
      ∧ UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)
          (unifiedSolution dep lookahead c u adaptTime ermWindow) := by
  intro U F
  have hpos_ae := unifiedCondRxFloor_pos_ae dep hR hm
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos_ae] with θ hFpos
    have hFtop : F θ < ⊤ := unifiedCondRxFloor_lt_top dep c θ
    have hUpos : 0 < U θ := unifiedCondCeiling_pos dep lookahead hm hu0 adaptTime ermWindow θ
    have hUtop : U θ < ⊤ := unifiedCondCeiling_lt_top dep lookahead c u adaptTime ermWindow θ
    exact ⟨hFpos, hFtop, ENNReal.sub_lt_self hUtop.ne hUpos.ne' hFpos.ne'⟩
  · exact unifiedConditionalOptimalWithin_of_bounds dep lookahead c u
      (unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow)
      ((unifiedSolution_cond_avgExpectedCost_le_ae dep lookahead c hu0 hu1 ha ermWindow).mono
        fun _ h _ => h)
      (fun _ τ _ => Eventually.of_forall fun θ _ =>
        unifiedCondRxFloor_le_leastExpectedCost dep lookahead c θ τ)
      (fun θ _ => le_add_tsub)

/-- **Upgraded sharp `UnifiedConditionalOptimalWithin` with strictly positive per-`θ` Bayes oracle
floor:** given any conditional mute-rate bound `μ` on a slice `S`, certifies `unifiedSolution` with
strictly tightened gap `unifiedCondSharpCeiling ... θ (μ θ) - unifiedCondRxFloor dep c θ < U θ`
against the strictly positive per-`θ` floor `unifiedCondRxFloor dep c θ`. -/
theorem unifiedSolution_unifiedConditionalOptimalWithin_sharp_posFloor_ae [DecidableEq H]
    [Fintype H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hR : 0 < R)
    (hm : 0 < c.missed) (S : Set (HyperSpace H R)) (μ : HyperSpace H R → ℝ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate))) :
    let U : HyperSpace H R → ℝ≥0∞ :=
      fun θ => unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
    let F := unifiedCondRxFloor dep c
    (∀ᵐ θ : HyperSpace H R ∂hyperMeasure, 0 < F θ ∧ F θ < ⊤ ∧ U θ - F θ < U θ)
      ∧ UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)
          (unifiedSolution dep lookahead c u adaptTime ermWindow) := by
  intro U F
  have hpos_ae := unifiedCondRxFloor_pos_ae dep hR hm
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos_ae] with θ hFpos
    have hFtop : F θ < ⊤ := unifiedCondRxFloor_lt_top dep c θ
    have hUpos : 0 < U θ :=
      unifiedCondSharpCeiling_pos dep lookahead hm hu0 adaptTime ermWindow θ (μ θ)
    have hUtop : U θ < ⊤ :=
      unifiedCondSharpCeiling_lt_top dep lookahead c u adaptTime ermWindow θ (μ θ)
    exact ⟨hFpos, hFtop, ENNReal.sub_lt_self hUtop.ne hUpos.ne' hFpos.ne'⟩
  · exact unifiedConditionalOptimalWithin_of_bounds dep lookahead c u
      (unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow)
      (unifiedSolution_cond_avgExpectedCost_le_of_muteRate_ae dep lookahead c hu0 hu1 ha ermWindow
        S μ hmute)
      (fun _ τ _ => Eventually.of_forall fun θ _ =>
        unifiedCondRxFloor_le_leastExpectedCost dep lookahead c θ τ)
      (fun θ _ => le_add_tsub)

/-- **Non-triviality & refutation of `CodedSolution.silence` with strictly positive per-`θ` floor:**
on any positive-mass slice `S` (`0 < hyperMeasure S`), whenever `2 * U θ - F θ < silenceFloor` a.e.
on `S` (in particular whenever `2 * U θ < silenceFloor` a.e. on `S`), `unifiedSolution` satisfies
`UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)` against the strictly
positive per-`θ` floor `F θ = unifiedCondRxFloor dep c θ > 0`, while **`CodedSolution.silence`
PROVABLY FAILS** the exact same conditional optimality certificate. -/
theorem unifiedSolution_cond_nonTrivial_optimal_posFloor_refutes_silence [DecidableEq H]
    [Fintype H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hR : 0 < R)
    (hm : 0 < c.missed) (S : Set (HyperSpace H R)) (hS_pos : 0 < hyperMeasure S)
    (μ : HyperSpace H R → ℝ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate)))
    (h2lt : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      2 * unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
          - unifiedCondRxFloor dep c θ
        < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U : HyperSpace H R → ℝ≥0∞ :=
      fun θ => unifiedCondSharpCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
    let F := unifiedCondRxFloor dep c
    (∀ᵐ θ : HyperSpace H R ∂hyperMeasure, 0 < F θ ∧ F θ < ⊤ ∧ U θ - F θ < U θ)
      ∧ UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)
          (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro U F
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hU := unifiedSolution_cond_avgExpectedCost_le_of_muteRate_ae dep lookahead c hu0 hu1 ha
    ermWindow S μ hmute
  obtain ⟨hpos, hopt⟩ := unifiedSolution_unifiedConditionalOptimalWithin_sharp_posFloor_ae dep
    lookahead c hu0 hu1 ha ermWindow hR hm S μ hmute
  refine ⟨hpos, hopt, fun hsil => ?_⟩
  have hle_ae := hsil.2 (Msg H R ℝ) σ hcmp
  have hcomb : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∉ S := by
    filter_upwards [hU, h2lt, hle_ae] with θ hU_θ h2lt_θ hle_θ hθS
    have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c :=
      (unified_cond_silence_leastExpectedCost_ge dep lookahead c hR θ).trans
        (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
    have hσ_least : σ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep)
        lookahead c ≤ U θ :=
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans (hU_θ hθS)
    have hF_le_U : F θ ≤ U θ :=
      (unifiedCondRxFloor_le_leastExpectedCost dep lookahead c θ σ).trans hσ_least
    have hsum_eq : U θ + (U θ - F θ) = 2 * U θ - F θ := by
      have hU_top : U θ ≠ ⊤ :=
        (unifiedCondSharpCeiling_lt_top dep lookahead c u adaptTime ermWindow θ (μ θ)).ne
      have hF_top : F θ ≠ ⊤ := (unifiedCondRxFloor_lt_top dep c θ).ne
      have h2U_top : 2 * U θ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hU_top
      have hUF_le : F θ ≤ 2 * U θ :=
        hF_le_U.trans (by rw [two_mul]; exact le_self_add)
      exact (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨hU_top, ENNReal.sub_ne_top hU_top⟩)
        (ENNReal.sub_ne_top h2U_top)).mp (by
        rw [ENNReal.toReal_add hU_top (ENNReal.sub_ne_top hU_top),
          ENNReal.toReal_sub_of_le hF_le_U hU_top,
          ENNReal.toReal_sub_of_le hUF_le h2U_top,
          ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
        ring)
    have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ 2 * U θ - F θ :=
      calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
          ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
              dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c := hsf
        _ ≤ σ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep)
              lookahead c + (U θ - F θ) := hle_θ hθS
        _ ≤ U θ + (U θ - F θ) := add_le_add hσ_least le_rfl
        _ = 2 * U θ - F θ := hsum_eq
    exact not_lt_of_ge h2 (h2lt_θ hθS)
  have hS_zero : hyperMeasure S = 0 := by
    have h := ae_iff.mp hcomb
    simpa only [not_not, Set.ofPred_mem_eq] using h
  exact hS_pos.ne' hS_zero

end ConditionalOptimalityPosFloor

end Unisono.Solutions.Adaptive.Unified
