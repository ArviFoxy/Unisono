/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.CostDecompV2
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Spec.Models.StreamingShift

/-!
# Upper bounds on the expected cost from stationary bounds per second

The expected cost `∫ limsup_N A_N / N` cannot be bounded above from the expected
accrued costs at fixed horizons alone (`limsup_expectedAverage_le`). This file
bounds it above when what a playback accrues per second is bounded by observables
of a stationary sequence, using the maximal ergodic inequality: for a map `T` that
preserves the law of the draw, the expected limit superior of the averages of an
observable along the orbit is at most its expectation
(`lintegral_orbitAverage_le`). No ergodicity, mixing or rate that holds outcome by
outcome is assumed.

* **Stationary bounds per second** (`expectedCost_le_of_stationary_accrual`): if the
  speakers play at levels `L + δ ω` with shifts of mean zero and latencies within
  `η ω` of them, and what the deviations and the output samples accrue in the
  first `N` seconds is at most a transient plus `∑ j, ∑ i < N, Γ j ((T j)^[i] (D ω))`
  for maps `T j` that preserve the law of `D`, then the expected cost is at most the
  expected cost of the shifts, plus `coupledObj` of `L`, plus `∑ j, E[Γ j (D ω)]`.
  In the streaming model the uniform time shifts `Draw.shiftTime` preserve the law
  of the draw (`streaming_measurePreserving_shiftTime`), which gives
  `expectedCost_le_of_stationary`.
* **Delivery in the streaming model**: its pause and outage paths are episode
  processes of `FastArqBounds` (`streaming_hostPaused_episode`,
  `streaming_linkPaused_episode`, `streaming_outage_episode`), so their backlogs
  have sub-exponential tails (`streaming_hostPause_backlog_tail`,
  `streaming_linkPause_backlog_tail`, `streaming_outage_backlog_tail`); the drops of
  distinct messages of a link are independent (`streaming_iIndepFun_dropped`,
  `streaming_all_dropped_le`); a delivery that fails only through large backlogs
  or drops of all its copies fails with probability at most the sum of these tails
  (`streaming_delivery_miss_prob_le_of_subExp`).
* **Missed samples and discontinuities over a horizon, by the gaps**
  (`missed_and_disc_le_of_gaps`, `accrued_missed_disc_le_of_gaps`): a playback that
  plays its reference position or nothing, with a reference that advances by
  `1 ± δ` frames per output sample, `δ < 1`, misses at most `(1 + δ)` samples per
  output sample that plays nothing plus `δ` per start of a gap, and has at most one
  discontinuity per start of a gap.

What this file does not show. The observables `Γ j` and the transient are
hypotheses about a solution, to be shown for it. Observables evaluated on draws
shifted in time see the sequences indexed by blocks and messages from their first
index, while the run at second `i` uses the indices current at second `i`, which
are random; a bound per second through `Draw.shiftTime` therefore cannot depend on
those sequences, and a shift of those indices by a fixed number does not fix this.
The changes of speed of a playback are not related here to the regulator of
`Unisono.Solutions.Optimal.LqrPlayout`, and no protocol is shown to fail only
through the events of `streaming_delivery_miss_prob_le_of_subExp`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Averages along orbits -/

section Orbits

/-- The limit superior of the averages over `N + 1` terms is at most that over all
numbers of terms. -/
theorem limsup_succ_average_le {α : Type*} (T : α → α) (Γ : α → ℝ≥0∞) (x : α) :
    limsup (fun N : ℕ => (∑ i ∈ Finset.range (N + 1), Γ (T^[i] x)) / ((N + 1 : ℕ) : ℝ≥0∞))
        atTop
      ≤ limsup (fun n : ℕ => (∑ i ∈ Finset.range n, Γ (T^[i] x)) / n) atTop :=
  (tendsto_add_atTop_nat 1).limsup_comp_le_limsup
    (u := fun n : ℕ => (∑ i ∈ Finset.range n, Γ (T^[i] x)) / n)

/-- The limit superior of a sum of two sequences is at most the sum of their limits
superior. -/
theorem limsup_add_le_nat (u v : ℕ → ℝ≥0∞) :
    limsup (fun N => u N + v N) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add
    (iSup₂_mono' (f := fun k (_ : k ≥ max i j) => u k) (g := fun k (_ : k ≥ i) => u k)
      fun k hk => ⟨k, (le_max_left i j).trans hk, le_rfl⟩)
    (iSup₂_mono' (f := fun k (_ : k ≥ max i j) => v k) (g := fun k (_ : k ≥ j) => v k)
      fun k hk => ⟨k, (le_max_right i j).trans hk, le_rfl⟩)⟩]
  exact iInf_mono fun n => iSup₂_le fun i hi =>
    add_le_add (le_iSup₂ (f := fun i (_ : i ≥ n) => u i) i hi)
      (le_iSup₂ (f := fun i (_ : i ≥ n) => v i) i hi)

/-- The limit superior of a finite sum is at most the sum of the limits superior. -/
theorem limsup_finset_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    limsup (fun N => ∑ j ∈ s, u j N) atTop ≤ ∑ j ∈ s, limsup (u j) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (limsup_add_le_nat (u j) (fun N => ∑ j ∈ s, u j N)).trans (add_le_add le_rfl ih)

/-- The limit superior of the averages of an observable along an orbit. -/
def orbitAverage {α : Type*} (T : α → α) (Γ : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  limsup (fun n : ℕ => (∑ i ∈ Finset.range n, Γ (T^[i] x)) / n) atTop

/-- The orbit average of a measurable observable along a measurable map is
measurable. -/
theorem measurable_orbitAverage {α : Type*} [MeasurableSpace α] {T : α → α} {Γ : α → ℝ≥0∞}
    (hT : Measurable T) (hΓ : Measurable Γ) : Measurable (orbitAverage T Γ) :=
  Measurable.limsup fun _n =>
    (Finset.measurable_sum _ fun i _ => hΓ.comp (hT.iterate i)).div_const _

/-- **The mean of the orbit averages is at most the mean (maximal ergodic
inequality).** For a map that preserves the law of `D`, the expected limit
superior of the averages of `Γ` along the orbit of `D ω` is at most the expectation
of `Γ (D ω)`. -/
theorem lintegral_orbitAverage_le {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Δ} (hD : AEMeasurable D P) {T : Δ → Δ}
    (hT : MeasurePreserving T (P.map D) (P.map D)) {Γ : Δ → ℝ≥0∞} (hΓ : Measurable Γ) :
    ∫⁻ ω, orbitAverage T Γ (D ω) ∂P ≤ ∫⁻ ω, Γ (D ω) ∂P := by
  have _ : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD).mpr inferInstance
  have hmain : ∫⁻ x, orbitAverage T Γ x ∂(P.map D) ≤ ∫⁻ x, Γ x ∂(P.map D) :=
    Unisono.Spec.lintegral_limsup_average_le hT hΓ
  rw [lintegral_map' (measurable_orbitAverage hT.measurable hΓ).aemeasurable hD,
    lintegral_map' hΓ.aemeasurable hD] at hmain
  exact hmain

end Orbits

/-! ## The expected cost from stationary bounds per second -/

section Stationary

/-- **The expected cost from stationary bounds per second.** Let the speakers play
at the levels `L + δ ω`, where the shifts `δ` have mean zero, with latencies within
`η ω` of those levels, at the target latency `L_tgt`, and let the capture time of
the frames before `T` exceed `T` by a bounded amount. Suppose that what the
deviations and the output samples accrue in the first `N` seconds is at most a
transient `B ω < ⊤` plus, for each `j` of a finite set, the sum over the seconds
`i < N` of an observable `Γ j` of `(T j)^[i] (D ω)`, where `T j` preserves the law of
`D`. Then the expected cost is at most the expected cost of the shifts, plus the
cost `coupledObj` of the levels `L`, plus the expectations of the observables. No
rate that holds outcome by outcome is assumed: the maximal ergodic inequality
(`lintegral_orbitAverage_le`) bounds the averages along the orbits in mean. -/
theorem expectedCost_le_of_stationary_accrual {Ω Δ : Type} [MeasurableSpace Ω]
    [MeasurableSpace Δ] (P : Measure Ω) [IsProbabilityMeasure P] {D : Ω → Δ}
    (hD : AEMeasurable D P) {J : Type} (s : Finset J) {T : J → Δ → Δ}
    (hT : ∀ j ∈ s, MeasurePreserving (T j) (P.map D) (P.map D)) {Γ : J → Δ → ℝ≥0∞}
    (hΓ : ∀ j ∈ s, Measurable (Γ j)) (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ)
    (δ : Ω → Fin R → ℝ) (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ)
    (η : Ω → Fin R → ℕ → ℝ)
    (hlat : ∀ ω, LatencyWithin (world ω) (plays ω) (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (htgt : ∀ ω n, (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∃ a : ℝ, ∀ T ≥ 0, frameSpan (world ω) T ≤ ENNReal.ofReal (T + a))
    (hrest : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedFrames (fun n =>
          ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) N
        + outputAccrued (world ω) (plays ω) c N
        ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N, Γ j ((T j)^[i] (D ω)) + B)
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
        + ∑ j ∈ s, ∫⁻ ω, Γ j (D ω) ∂P := by
  set base : Ω → ℝ := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r)
    with hbase
  have hbase0 : ∀ ω, 0 ≤ base ω := fun ω => coupledObj_zero_nonneg c L_tgt _ (hlev ω)
  have hNpos : ∀ N : ℕ, (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := fun N => by positivity
  -- Outcome by outcome, the cost is at most the base plus the orbit averages.
  have hpath : ∀ᵐ ω ∂P, (world ω).cost (plays ω) c
      ≤ ENNReal.ofReal (base ω) + ∑ j ∈ s, orbitAverage (T j) (Γ j) (D ω) := by
    filter_upwards [hspan, hrest] with ω ⟨a, ha⟩ ⟨B, hB, hrestω⟩
    set a' := max a 0 with ha'
    set F1 : ℕ → ℝ≥0∞ := fun N =>
      ENNReal.ofReal (base ω * ((((N + 1 : ℕ) : ℝ) + a') / ((N + 1 : ℕ) : ℝ))) with hF1
    set F2 : ℕ → ℝ≥0∞ := fun N => ∑ j ∈ s,
      (∑ i ∈ Finset.range (N + 1), Γ j ((T j)^[i] (D ω))) / ((N + 1 : ℕ) : ℝ≥0∞) with hF2
    set F3 : ℕ → ℝ≥0∞ := fun N => B / ((N + 1 : ℕ) : ℝ≥0∞) with hF3
    have hbound : ∀ N : ℕ, (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ)
        / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) ≤ F1 N + (F2 N + F3 N) := by
      intro N
      have hs : frameSpan (world ω) ((N + 1 : ℕ) : ℝ)
          ≤ ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + a') :=
        (ha _ (Nat.cast_nonneg _)).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left a 0]))
      have hacc : (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ)
          ≤ ENNReal.ofReal (base ω) * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + a')
            + (∑ j ∈ s, ∑ i ∈ Finset.range (N + 1), Γ j ((T j)^[i] (D ω)) + B) := by
        rw [accruedCost_eq]
        refine (add_le_add (frameCost_accrued_le hR c (hlat ω) (hlev ω) (hη0 ω) (htgt ω) _)
          le_rfl).trans ?_
        rw [add_assoc]
        exact add_le_add (mul_le_mul_right hs _) (hrestω (N + 1))
      have hZ : ENNReal.ofReal ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ≥0∞) :=
        ENNReal.ofReal_natCast _
      calc (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ) / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
          ≤ (ENNReal.ofReal (base ω) * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + a')
            + (∑ j ∈ s, ∑ i ∈ Finset.range (N + 1), Γ j ((T j)^[i] (D ω)) + B))
              / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := ENNReal.div_le_div_right hacc _
        _ = F1 N + (F2 N + F3 N) := by
          rw [ENNReal.add_div, ENNReal.add_div, ← ENNReal.ofReal_mul (hbase0 ω),
            ← ENNReal.ofReal_div_of_pos (hNpos N), mul_div_assoc, hZ]
          simp only [hF1, hF2, hF3, div_eq_mul_inv, Finset.sum_mul]
    have hlim1 : Tendsto F1 atTop (𝓝 (ENNReal.ofReal (base ω))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h0 : Tendsto (fun N : ℕ => a' / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have heq : ∀ N : ℕ, (((N + 1 : ℕ) : ℝ) + a') / ((N + 1 : ℕ) : ℝ)
          = 1 + a' / ((N + 1 : ℕ) : ℝ) := fun N => by
        field_simp [(hNpos N).ne']
      simp only [heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul (base ω)
    have hlim3 : Tendsto F3 atTop (𝓝 0) := by
      have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [hF3, div_eq_mul_inv] using ENNReal.Tendsto.const_mul h (Or.inr hB)
    have hF2le : limsup F2 atTop ≤ ∑ j ∈ s, orbitAverage (T j) (Γ j) (D ω) :=
      (limsup_finset_sum_le s _).trans (Finset.sum_le_sum fun j _ =>
        limsup_succ_average_le (T j) (Γ j) (D ω))
    rw [cost_eq_limsup_nat]
    calc limsup (fun N : ℕ => (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ)
          / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) atTop
        ≤ limsup (fun N => F1 N + (F2 N + F3 N)) atTop :=
          limsup_le_limsup (Eventually.of_forall hbound)
      _ ≤ limsup F1 atTop + (limsup F2 atTop + limsup F3 atTop) :=
          (limsup_add_le_nat _ _).trans (add_le_add le_rfl (limsup_add_le_nat _ _))
      _ ≤ ENNReal.ofReal (base ω) + (∑ j ∈ s, orbitAverage (T j) (Γ j) (D ω) + 0) := by
          rw [hlim1.limsup_eq, hlim3.limsup_eq]
          exact add_le_add le_rfl (add_le_add hF2le le_rfl)
      _ = ENNReal.ofReal (base ω) + ∑ j ∈ s, orbitAverage (T j) (Γ j) (D ω) := by rw [add_zero]
  have hbint : Integrable base P := integrable_coupledObj_shift hR c L_tgt L hint hshift
  have hFm : ∀ j ∈ s, AEMeasurable (fun ω => orbitAverage (T j) (Γ j) (D ω)) P := fun j hj =>
    (measurable_orbitAverage (hT j hj).measurable (hΓ j hj)).comp_aemeasurable hD
  calc ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (base ω) + ∑ j ∈ s, orbitAverage (T j) (Γ j) (D ω)) ∂P :=
        lintegral_mono_ae hpath
    _ = ∫⁻ ω, ENNReal.ofReal (base ω) ∂P
          + ∑ j ∈ s, ∫⁻ ω, orbitAverage (T j) (Γ j) (D ω) ∂P := by
        rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal (base ω))
          (ENNReal.measurable_ofReal.comp_aemeasurable hbint.aestronglyMeasurable.aemeasurable),
          lintegral_finsetSum' s hFm]
    _ ≤ ENNReal.ofReal (∫ ω, base ω ∂P) + ∑ j ∈ s, ∫⁻ ω, Γ j (D ω) ∂P :=
        add_le_add (le_of_eq (ofReal_integral_eq_lintegral_ofReal hbint
          (Eventually.of_forall hbase0)).symm)
          (Finset.sum_le_sum fun j hj => lintegral_orbitAverage_le hD (hT j hj) (hΓ j hj))
    _ = ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
          + ∑ j ∈ s, ∫⁻ ω, Γ j (D ω) ∂P := by
        rw [hbase, expected_frameCost_unbiased_split P hR c L_tgt L δ hint hshift hmean]

/-- A uniform time shift of the draws preserves their law under the streaming prior. -/
theorem streaming_measurePreserving_shiftTime [DecidableEq H] [Countable H] {Ω : Type}
    [MeasurableSpace Ω] {m : StreamingWorld.Told H R} {f : StreamingWorld.Member m}
    {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R} (hD : StreamingWorld.Prior m f P D)
    (ℓ : ℝ) : MeasurePreserving (StreamingWorld.Draw.shiftTime m ℓ) (P.map D) (P.map D) := by
  refine ⟨StreamingWorld.measurable_shiftTime m ℓ, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable
    (StreamingWorld.measurable_shiftTime m ℓ).aemeasurable hD.aemeasurable]
  exact hD.map_shiftTime ℓ

/-- **The expected cost in the streaming model from stationary bounds per second.**
`expectedCost_le_of_stationary_accrual` for the worlds built from the draws of the
streaming prior, with the observables evaluated on the draws shifted in time:
what the deviations and the output samples accrue in the first `N` seconds is at
most a transient plus, for each `j`, the sum over `i < N` of `Γ j` of the draw
shifted by `i` steps of `ℓ j` seconds. The target latency is the told one. -/
theorem expectedCost_le_of_stationary [DecidableEq H] [Countable H] {Ω : Type}
    [MeasurableSpace Ω] {m : StreamingWorld.Told H R} {f : StreamingWorld.Member m}
    {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R} (hD : StreamingWorld.Prior m f P D)
    {world : Ω → World H R} (hB : ∀ ω, StreamingWorld.Builds m f (D ω) (world ω)) {J : Type}
    (s : Finset J) (ℓ : J → ℝ) {Γ : J → StreamingWorld.Draw H R → ℝ≥0∞}
    (hΓ : ∀ j ∈ s, Measurable (Γ j)) (hR : 0 < R) (c : Weights) (L : Fin R → ℝ)
    (δ : Ω → Fin R → ℝ) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (hlat : ∀ ω, LatencyWithin (world ω) (plays ω) (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (hspan : ∀ᵐ ω ∂P, ∃ a : ℝ, ∀ T ≥ 0, frameSpan (world ω) T ≤ ENNReal.ofReal (T + a))
    (hrest : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedFrames (fun n => ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r)
          m.targetLatency (η ω) n)) N
        + outputAccrued (world ω) (plays ω) c N
        ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N,
            Γ j ((StreamingWorld.Draw.shiftTime m (ℓ j))^[i] (D ω)) + B)
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P
          + coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ∑ j ∈ s, ∫⁻ ω, Γ j (D ω) ∂P :=
  have _ : IsProbabilityMeasure P := hD.prob
  expectedCost_le_of_stationary_accrual P hD.aemeasurable s
    (T := fun j => StreamingWorld.Draw.shiftTime m (ℓ j))
    (fun j _ => streaming_measurePreserving_shiftTime hD (ℓ j)) hΓ hR c m.targetLatency L δ
    world plays η hlat hlev hη0 (fun ω n => (hB ω).target_eq n) hspan hrest hint hshift hmean

end Stationary

/-! ## Delivery in the streaming model: backlog tails and independent drops -/

section Delivery

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- A compound-Poisson episode path of the streaming model is an episode process of
`FastArqBounds`. -/
theorem episodeProcess_of_isEpisodePath [IsProbabilityMeasure P] {rate : ℝ} (hrate : 0 ≤ rate)
    {F : Measure ℝ} {X : Time → Ω → ℝ} (hX : StreamingWorld.IsEpisodePath rate F X P) :
    EpisodeProcess rate F (fun ω t => X t ω) P :=
  ⟨inferInstance, hrate, hX.zero, hX.monotone, hX.rightContinuous, hX.increments, hX.law⟩

/-- The paused time of a host of the streaming prior is an episode process. -/
theorem streaming_hostPaused_episode (hD : StreamingWorld.Prior m f P D) (h : H) :
    EpisodeProcess (f.hostPauseRate h) (f.hostPauseLength h) (fun ω => (D ω).hostPaused h) P :=
  have _ := hD.prob
  episodeProcess_of_isEpisodePath (f.hostPauseRate_nonneg h) (hD.hostPaused_law h)

/-- The paused time of a link of the streaming prior is an episode process. -/
theorem streaming_linkPaused_episode (hD : StreamingWorld.Prior m f P D) (i j : H) :
    EpisodeProcess (f.linkPauseRate i j) (f.linkPauseLength i j)
      (fun ω => (D ω).linkPaused i j) P :=
  have _ := hD.prob
  episodeProcess_of_isEpisodePath (f.linkPauseRate_nonneg i j) (hD.linkPaused_law i j)

/-- The outage time of a link of the streaming prior is an episode process. -/
theorem streaming_outage_episode (hD : StreamingWorld.Prior m f P D) (i j : H) :
    EpisodeProcess (f.outageRate i j) (f.outageLength i j) (fun ω => (D ω).outage i j) P :=
  have _ := hD.prob
  episodeProcess_of_isEpisodePath (f.outageRate_nonneg i j) (hD.outage_law i j)

/-- Sub-exponential tails, with exponent `θ` and moment bound `M`, of the lengths of
the pauses of the hosts and links and of the outages of the links of a member. -/
structure MemberSubExp (f : StreamingWorld.Member m) (θ M : ℝ) : Prop where
  /-- The lengths of the pauses of each host. -/
  host : ∀ h, SubExpLaw (f.hostPauseLength h) θ M
  /-- The lengths of the pauses of each link. -/
  link : ∀ i j, SubExpLaw (f.linkPauseLength i j) θ M
  /-- The lengths of the outages of each link. -/
  outage : ∀ i j, SubExpLaw (f.outageLength i j) θ M

/-- Cramér stability of a member: the rate of the episodes times `M - 1` is at
most `θ`, for every host pause, link pause and outage. -/
structure MemberStable (f : StreamingWorld.Member m) (θ M : ℝ) : Prop where
  /-- Host pauses. -/
  host : ∀ h, f.hostPauseRate h * (M - 1) ≤ θ
  /-- Link pauses. -/
  link : ∀ i j, f.linkPauseRate i j * (M - 1) ≤ θ
  /-- Outages. -/
  outage : ∀ i j, f.outageRate i j * (M - 1) ≤ θ

/-- **Backlog tails in the streaming model.** At every true time `t`, the backlog of
the pauses of a host exceeds `B ≥ 0` with probability at most `exp (-θ B)`. -/
theorem streaming_hostPause_backlog_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (h : H) (t : ℝ) {B : ℝ}
    (hB : 0 ≤ B) :
    P {ω | B < backlogM ((D ω).hostPaused h) t} ≤ ENNReal.ofReal (Real.exp (-θ * B)) :=
  measure_backlogM_gt_le_of_subExp (streaming_hostPaused_episode hD h) (hsub.host h) (hst.host h)
    t hB

/-- The backlog of the pauses of a link exceeds `B ≥ 0` with probability at most
`exp (-θ B)`. -/
theorem streaming_linkPause_backlog_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t : ℝ) {B : ℝ}
    (hB : 0 ≤ B) :
    P {ω | B < backlogM ((D ω).linkPaused i j) t} ≤ ENNReal.ofReal (Real.exp (-θ * B)) :=
  measure_backlogM_gt_le_of_subExp (streaming_linkPaused_episode hD i j) (hsub.link i j)
    (hst.link i j) t hB

/-- The backlog of the outages of a link exceeds `B ≥ 0` with probability at most
`exp (-θ B)`. -/
theorem streaming_outage_backlog_tail (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (i j : H) (t : ℝ) {B : ℝ}
    (hB : 0 ≤ B) :
    P {ω | B < backlogM ((D ω).outage i j) t} ≤ ENNReal.ofReal (Real.exp (-θ * B)) :=
  measure_backlogM_gt_le_of_subExp (streaming_outage_episode hD i j) (hsub.outage i j)
    (hst.outage i j) t hB

/-- **The drops of distinct messages on a link are independent.** -/
theorem streaming_iIndepFun_dropped (hD : StreamingWorld.Prior m f P D) (i j : H) {n : ℕ}
    {q : Fin n → ℕ} (hq : Function.Injective q) :
    iIndepFun (fun k ω => (D ω).dropped i j (q k)) P :=
  (hD.independent (GenerativeWorld.refOrientation H)).precomp
    (g := fun k : Fin n => StreamingWorld.Part.dropped i j (q k))
    fun _ _ hab => hq (StreamingWorld.Part.dropped.inj hab).2.2

/-- A message is dropped with the loss probability of its link. -/
theorem streaming_dropped_prob (hD : StreamingWorld.Prior m f P D) (i j : H) (q : ℕ) :
    P {ω | (D ω).dropped i j q = true} = ENNReal.ofReal (f.lossProbability i j) := by
  have hlaw := hD.dropped_law i j q
  rw [show {ω | (D ω).dropped i j q = true} = (fun ω => (D ω).dropped i j q) ⁻¹' {true} from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton true),
    hlaw.map_eq]
  exact StreamingWorld.dropLaw_true _

/-- **Every one of `n` distinct messages on a link is dropped with probability at
most `p ^ n`**, for the loss probability `p` of the link. -/
theorem streaming_all_dropped_le (hD : StreamingWorld.Prior m f P D) (i j : H) {n : ℕ}
    {q : Fin n → ℕ} (hq : Function.Injective q) :
    P (⋂ k : Fin n, {ω | (D ω).dropped i j (q k) = true})
      ≤ ENNReal.ofReal (f.lossProbability i j ^ n) :=
  have _ := hD.prob
  indep_all_drops_le (f.lossProbability_nonneg i j) (streaming_iIndepFun_dropped hD i j hq)
    fun k => (streaming_dropped_prob hD i j (q k)).le

/-- **A delivery that can fail only through backlogs or drops.** Let a message from
host `a` to host `b` be missed only if, at true time `t`, the backlog of the pauses
of `a`, of the link, of `b` or of the outages of the link exceeds `B₁`, `B₂`, `B₃` or
`B₄`, or every one of `n` copies of it, sent as distinct messages of the link, is
dropped. Then it is missed with probability at most
`exp (-θ B₁) + exp (-θ B₂) + exp (-θ B₃) + exp (-θ B₄) + p ^ n`. Which events a
protocol's delivery can fail through, at which times, is the hypothesis `hrec`. -/
theorem streaming_delivery_miss_prob_le_of_subExp (hD : StreamingWorld.Prior m f P D)
    {θ M : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (a b : H) (t : ℝ)
    {B₁ B₂ B₃ B₄ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄) {n : ℕ}
    {q : Fin n → ℕ} (hq : Function.Injective q) {missed : Set Ω}
    (hrec : ∀ ω, backlogM ((D ω).hostPaused a) t ≤ B₁ → backlogM ((D ω).linkPaused a b) t ≤ B₂ →
      backlogM ((D ω).hostPaused b) t ≤ B₃ → backlogM ((D ω).outage a b) t ≤ B₄ →
      (∃ k, (D ω).dropped a b (q k) = false) → ω ∉ missed) :
    P missed ≤ ENNReal.ofReal (Real.exp (-θ * B₁)) + ENNReal.ofReal (Real.exp (-θ * B₂))
      + ENNReal.ofReal (Real.exp (-θ * B₃)) + ENNReal.ofReal (Real.exp (-θ * B₄))
      + ENNReal.ofReal (f.lossProbability a b ^ n) := by
  have hcover : missed ⊆ {ω | B₁ < backlogM ((D ω).hostPaused a) t}
      ∪ {ω | B₂ < backlogM ((D ω).linkPaused a b) t}
      ∪ {ω | B₃ < backlogM ((D ω).hostPaused b) t}
      ∪ {ω | B₄ < backlogM ((D ω).outage a b) t}
      ∪ ⋂ k : Fin n, {ω | (D ω).dropped a b (q k) = true} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, not_or, not_lt,
      not_forall, Bool.not_eq_true] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨k, hk⟩⟩ := hnot
    exact hrec ω h1 h2 h3 h4 ⟨k, hk⟩ hω
  refine (measure_mono hcover).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_all_dropped_le hD a b hq))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_outage_backlog_tail hD hsub hst a b t hB₄))
  refine (measure_union_le _ _).trans (add_le_add ?_
    (streaming_hostPause_backlog_tail hD hsub hst b t hB₃))
  exact (measure_union_le _ _).trans (add_le_add
    (streaming_hostPause_backlog_tail hD hsub hst a t hB₁)
    (streaming_linkPause_backlog_tail hD hsub hst a b t hB₂))

end Delivery

/-! ## Missed samples and discontinuities over a horizon -/

section Horizon

/-- A playback follows the reference positions `x` when every output sample plays
its reference position or nothing of the source. -/
def Follows (plays : ℕ → Option ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k, plays k = none ∨ plays k = some (x k)

/-- The reference positions advance by between `1 - δ` and `1 + δ` frames per output
sample. -/
def StepsWithin (x : ℕ → ℝ) (δ : ℝ) : Prop := ∀ k, |x (k + 1) - x k - 1| ≤ δ

/-- The number of output samples before `K` that play nothing of the source. -/
def noneCount (plays : ℕ → Option ℝ) (K : ℕ) : ℕ :=
  ((Finset.range K).filter fun k => plays k = none).card

/-- The number of starts of gaps before `K`: output samples that play the source and
are followed by one that does not. -/
def gapStartCount (plays : ℕ → Option ℝ) (K : ℕ) : ℕ :=
  ((Finset.range K).filter fun k => (plays k).isSome ∧ plays (k + 1) = none).card

/-- The last output sample before `K` that plays the source, if there is one. -/
def lastPlayed (plays : ℕ → Option ℝ) : ℕ → Option ℕ
  | 0 => none
  | K + 1 => if (plays K).isSome then some K else lastPlayed plays K

/-- The number of output samples before `K` that resume playback after a gap. -/
def resumeCount (plays : ℕ → Option ℝ) (K : ℕ) : ℕ :=
  ((Finset.range K).filter fun k =>
    (plays k).isSome ∧ ∃ j, lastPlayed plays k = some j ∧ j + 1 < k).card

/-- The last output sample before `K` that plays the source does, and every later
one before `K` plays nothing of the source. -/
theorem lastPlayed_some {plays : ℕ → Option ℝ} :
    ∀ {K j : ℕ}, lastPlayed plays K = some j →
      j < K ∧ (plays j).isSome ∧ ∀ i, j < i → i < K → plays i = none
  | 0, _, h => by simp [lastPlayed] at h
  | K + 1, j, h => by
    simp only [lastPlayed] at h
    split_ifs at h with hK
    · cases h
      exact ⟨Nat.lt_succ_self K, hK, fun i h1 h2 => by omega⟩
    · obtain ⟨h1, h2, h3⟩ := lastPlayed_some h
      refine ⟨Nat.lt_succ_of_lt h1, h2, fun i hi1 hi2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi | rfl
      · exact h3 i hi1 hi
      · simpa using hK

/-- If no output sample before `K` plays the source, every one plays nothing of
it. -/
theorem lastPlayed_none {plays : ℕ → Option ℝ} :
    ∀ {K : ℕ}, lastPlayed plays K = none → ∀ i < K, plays i = none
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | K + 1, h, i, hi => by
    simp only [lastPlayed] at h
    split_ifs at h with hK
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact lastPlayed_none h i hi
    · simpa using hK

/-- A reference that advances by `1 ± δ` frames per sample advances by
`n (1 ± δ)` over `n` samples. -/
theorem steps_bounds {x : ℕ → ℝ} {δ : ℝ} (hx : StepsWithin x δ) (j : ℕ) :
    ∀ n : ℕ, (n : ℝ) * (1 - δ) ≤ x (j + n) - x j ∧ x (j + n) - x j ≤ (n : ℝ) * (1 + δ)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := steps_bounds hx j n
    have h3 := abs_le.mp (hx (j + n))
    rw [show j + (n + 1) = j + n + 1 by ring]
    push_cast
    constructor <;> nlinarith [h3.1, h3.2]

/-- **The missed samples of a playback that follows its reference.** If the
reference advances by `1 ± δ` frames per output sample with `δ < 1`, the missed
samples counted before `K` are at most `(1 + δ)` times the output samples that play
nothing of the source, plus `δ` times the resumptions after gaps: continuous steps
count none, and a resumption after a gap of `g` samples counts at most
`(g + 1) δ`. -/
theorem sum_missedAt_le {plays : ℕ → Option ℝ} {x : ℕ → ℝ} {δ : ℝ} (hf : Follows plays x)
    (hx : StepsWithin x δ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (missedAt plays k : ℝ)
      ≤ (1 + δ) * noneCount plays K + δ * resumeCount plays K := by
  -- The open gap after the last sample that played the source.
  let gap : ℕ → ℕ := fun K => match lastPlayed plays K with
    | none => 0
    | some j => K - 1 - j
  suffices h : ∀ K, ∑ k ∈ Finset.range K, (missedAt plays k : ℝ) + δ * gap K
      ≤ (1 + δ) * noneCount plays K + δ * resumeCount plays K by
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hδ0 (Nat.cast_nonneg _))) (h K)
  intro K
  induction K with
  | zero => simp [gap, lastPlayed, noneCount, resumeCount]
  | succ K ih =>
    have hnone : noneCount plays (K + 1)
        = noneCount plays K + if plays K = none then 1 else 0 := by
      simp only [noneCount, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hres : resumeCount plays (K + 1) = resumeCount plays K
        + if ((plays K).isSome ∧ ∃ j, lastPlayed plays K = some j ∧ j + 1 < K) then 1 else 0 := by
      simp only [resumeCount, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [Finset.sum_range_succ, hnone, hres]
    rcases hf K with hK | hK
    · -- A sample that plays nothing of the source counts one.
      have hc1 : (if plays K = none then 1 else 0) = 1 := by simp [hK]
      have hc2 : (if ((plays K).isSome ∧ ∃ j, lastPlayed plays K = some j ∧ j + 1 < K)
          then 1 else 0) = 0 := by simp [hK]
      have hl1 : lastPlayed plays (K + 1) = lastPlayed plays K := by simp [lastPlayed, hK]
      have hgap : (gap (K + 1) : ℝ) ≤ gap K + 1 := by
        rcases hl : lastPlayed plays K with _ | j
        · simp [gap, hl1, hl]
        · obtain ⟨hjK, -, -⟩ := lastPlayed_some hl
          have hsub : K + 1 - 1 - j = (K - 1 - j) + 1 := by omega
          simp only [gap, hl1, hl, hsub]
          push_cast
          linarith
      rw [hc1, hc2, missedAt_none plays hK]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hgap hδ0]
    · -- A sample that plays its reference position.
      have hsome : (plays K).isSome := by simp [hK]
      have hc1 : (if plays K = none then 1 else 0) = 0 := by simp [hK]
      have hgap0 : gap (K + 1) = 0 := by
        simp [gap, lastPlayed, hsome]
      rw [hc1, hgap0]
      rcases hl : lastPlayed plays K with _ | j
      · -- No earlier sample played the source: nothing is missed.
        have hm : missedAt plays K = 0 := by
          have hno : ¬ ∃ j < K, (plays j).isSome := fun ⟨j, hj, hjs⟩ => by
            simp [lastPlayed_none hl j hj] at hjs
          simp [missedAt, hK, hno]
        have hgK : gap K = 0 := by simp [gap, hl]
        simp only [reduceCtorEq, false_and, exists_false, and_false, ↓reduceIte, hm]
        rw [hgK] at ih
        push_cast at ih ⊢
        linarith
      · obtain ⟨hjK, hjs, hbetween⟩ := lastPlayed_some hl
        have hjx : plays j = some (x j) := by
          rcases hf j with h | h
          · simp [h] at hjs
          · exact h
        have hgK : gap K = K - 1 - j := by simp [gap, hl]
        have hform := missedAt_after plays hjK hjx hK hbetween
        obtain ⟨hlo, hhi⟩ := steps_bounds hx j (K - j)
        rw [show j + (K - j) = K by omega] at hlo hhi
        have hKj : ((K - j : ℕ) : ℝ) = ((K - 1 - j : ℕ) : ℝ) + 1 := by
          rw [show K - j = (K - 1 - j) + 1 by omega]
          push_cast
          ring
        rw [hKj] at hlo hhi
        rw [hgK] at ih
        set g := K - 1 - j with hg
        have hsecond : ⌊1 - (x K - x j)⌋.toNat = 0 := by
          refine Int.toNat_eq_zero.mpr ?_
          rw [← Int.lt_add_one_iff, zero_add, Int.floor_lt]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) g]
        by_cases hg0 : g = 0
        · -- A continuous step: nothing is missed.
          have hfirst : (⌊x K - x j - 1⌋ - ((g : ℕ) : ℤ)).toNat = 0 := by
            refine Int.toNat_eq_zero.mpr ?_
            rw [hg0, Nat.cast_zero, sub_zero, ← Int.lt_add_one_iff, zero_add, Int.floor_lt]
            push_cast
            rw [hg0, Nat.cast_zero, zero_add, one_mul] at hhi
            linarith
          have hm : missedAt plays K = 0 := by rw [hform, hfirst, hsecond]
          have hlt : ¬ (j + 1 < K) := by omega
          simp only [Option.some.injEq, exists_eq_left', hsome, true_and, hlt, ↓reduceIte, hm]
          rw [hg0] at ih
          push_cast at ih ⊢
          linarith
        · -- A resumption after a gap of `g ≥ 1` samples counts at most `(g + 1) δ`.
          have hm : (missedAt plays K : ℝ) ≤ ((g : ℝ) + 1) * δ := by
            rw [hform, hsecond, add_zero]
            refine toNat_cast_le (by positivity) ?_
            have := Int.floor_le (x K - x j - 1)
            push_cast
            nlinarith
          have hlt : j + 1 < K := by omega
          simp only [Option.some.injEq, exists_eq_left', hsome, true_and, hlt, ↓reduceIte]
          push_cast at ih ⊢
          nlinarith

/-- Every resumption after a gap before `K` follows a start of a gap before `K`. -/
theorem resumeCount_le_gapStartCount (plays : ℕ → Option ℝ) (K : ℕ) :
    resumeCount plays K ≤ gapStartCount plays K := by
  classical
  refine Finset.card_le_card_of_injOn (fun k => ((lastPlayed plays k).getD 0)) ?_ ?_
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
    obtain ⟨hkK, -, j, hj, hlt⟩ := hk
    obtain ⟨hjk, hjs, hbetween⟩ := lastPlayed_some hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, hj, Option.getD_some]
    exact ⟨by omega, hjs, hbetween (j + 1) (by omega) hlt⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk₁ hk₂
    obtain ⟨-, hs₁, j₁, hj₁, -⟩ := hk₁
    obtain ⟨-, hs₂, j₂, hj₂, -⟩ := hk₂
    simp only [hj₁, hj₂, Option.getD_some] at heq
    subst heq
    obtain ⟨h₁, -, hb₁⟩ := lastPlayed_some hj₁
    obtain ⟨h₂, -, hb₂⟩ := lastPlayed_some hj₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · simp [hb₂ k₁ h₁ hlt] at hs₁
    · simp [hb₁ k₂ h₂ hlt] at hs₂

/-- **The discontinuities of a playback that follows its reference.** If the
reference advances by `1 ± δ` frames per output sample with `δ < 1`, the
discontinuities counted before `K` are at most the starts of gaps before `K`:
every step between two samples that play the source is continuous. -/
theorem sum_discontinuityAt_le {plays : ℕ → Option ℝ} {x : ℕ → ℝ} {δ : ℝ}
    (hf : Follows plays x) (hx : StepsWithin x δ) (hδ : δ < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, discontinuityAt plays k ≤ gapStartCount plays K := by
  classical
  rw [gapStartCount, Finset.card_filter]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold discontinuityAt
  split_ifs with h1 h2 <;> try omega
  exfalso
  obtain ⟨hsome, hncont⟩ := h1
  have hk1 : plays (k + 1) ≠ none := fun h => h2 ⟨hsome, h⟩
  rcases hf k with hk | hk
  · simp [hk] at hsome
  rcases hf (k + 1) with hk' | hk'
  · exact hk1 hk'
  have := abs_le.mp (hx k)
  exact hncont ⟨x k, x (k + 1), hk, hk', by linarith, by linarith⟩

/-- **Missed samples and discontinuities over a horizon, by the gaps.** For a
playback that follows a reference advancing by `1 ± δ` frames per output sample,
`δ < 1`, the missed samples before `K` are at most `(1 + δ)` times the samples that
play nothing of the source plus `δ` times the starts of gaps, and the
discontinuities at most the starts of gaps. -/
theorem missed_and_disc_le_of_gaps {plays : ℕ → Option ℝ} {x : ℕ → ℝ} {δ : ℝ}
    (hf : Follows plays x) (hx : StepsWithin x δ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (missedAt plays k : ℝ)
        ≤ (1 + δ) * noneCount plays K + δ * gapStartCount plays K
      ∧ ∑ k ∈ Finset.range K, discontinuityAt plays k ≤ gapStartCount plays K :=
  ⟨(sum_missedAt_le hf hx hδ0 hδ K).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast resumeCount_le_gapStartCount plays K) hδ0)),
    sum_discontinuityAt_le hf hx hδ K⟩

/-- A sum over the output samples that leave before `T` is a sum over the first `K`
output samples, when those are exactly the ones that leave before `T`. -/
theorem tsum_ite_lt_eq_sum {out : ℕ → Time} {T : Time} {K : ℕ} (hK : ∀ k, out k < T ↔ k < K)
    (g : ℕ → ℝ≥0∞) : (∑' k, if out k < T then g k else 0) = ∑ k ∈ Finset.range K, g k := by
  rw [tsum_eq_sum (s := Finset.range K) fun k hk => by
    rw [ite_eq_right (by rw [hK]; simpa using hk)]]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hK k).mpr (Finset.mem_range.mp hk))

/-- **Missed samples and discontinuities accrued up to `T`, by the gaps.** If each
speaker `r` follows a reference advancing by `1 ± δ` frames per output sample,
`δ < 1`, and its output samples that leave before `T` are its first `K r`, then the
missed samples accrued up to `T` are at most the mean over the speakers of
`(1 + δ)` times their samples that play nothing of the source plus `δ` times their
starts of gaps, and the discontinuities at most the mean of their starts of
gaps. -/
theorem accrued_missed_disc_le_of_gaps (hR : 0 < R) (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) (x : Fin R → ℕ → ℝ) {δ : ℝ}
    (hf : ∀ r, Follows (plays r) (x r)) (hx : ∀ r, StepsWithin (x r) δ) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1) {T : Time} (K : Fin R → ℕ) (hK : ∀ r k, (w.speaker r).out k < T ↔ k < K r) :
    w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, ((1 + δ) * noneCount (plays r) (K r)
          + δ * gapStartCount (plays r) (K r)))
      ∧ w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, (gapStartCount (plays r) (K r) : ℝ)) := by
  have hinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hR), ENNReal.ofReal_natCast]
  have hR0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg R)
  have hnat : ∀ (r : Fin R) (g : ℕ → ℕ), ∑ k ∈ Finset.range (K r), ((g k : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal (∑ k ∈ Finset.range (K r), (g k : ℝ)) := fun r g => by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ENNReal.ofReal_natCast]
  unfold World.accruedOutputs
  simp only [fun r => tsum_ite_lt_eq_sum (hK r), hnat, hinv]
  constructor
  · rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun k _ =>
      Nat.cast_nonneg _, ← ENNReal.ofReal_mul hR0]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => (missed_and_disc_le_of_gaps (hf r) (hx r) hδ0 hδ (K r)).1)
      hR0)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun k _ =>
      Nat.cast_nonneg _, ← ENNReal.ofReal_mul hR0]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => ?_) hR0)
    exact_mod_cast (missed_and_disc_le_of_gaps (hf r) (hx r) hδ0 hδ (K r)).2

end Horizon

end Unisono.Solutions.Optimal.V2
