/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Restarts
public import Unisono.Spec.CodedTransport
public import Unisono.Spec.Models.GenerativeLimit

/-!
# The average expected cost

When the world is random there are two ways to turn the cost accrued until a
horizon into one number.

* `Solution.expectedCost` of `Unisono.Spec.Objectives` takes the long-run
  average in every outcome and then the mean: the mean of the limit superior
  of the cost accrued per second.
* `Solution.avgExpectedCost` of this file takes the mean at every horizon and
  then the long-run average: the limit superior of the mean cost accrued per
  second. This is the average-cost criterion of stochastic control.

Neither is at most the other in general. When the cost accrued per second is
bounded, the reverse Fatou lemma gives that the average expected cost is at
most the expected cost.

A lower bound for the average expected cost needs, at horizons that grow
without bound, a quantity of the outcome that is at most the cost accrued
until the horizon. An upper bound needs the mean of the cost accrued until
every horizon, which is a sum of probabilities of events at single times; it
needs no law of large numbers.

* `Solution.avgExpectedCost`, `CodedSolution.avgExpectedCost`: the criterion.
* `toCoded_avgExpectedCost_eq`: a solution and the coded solution made from it
  have the same average expected cost.
* `Solution.leastExpectedCost`, `CodedSolution.leastExpectedCost`: the smaller
  of the expected cost and the average expected cost. A lower bound of it is a
  lower bound under both criteria.
* `Solution.limsup_lintegral_le_leastExpectedCost` and its coded twin: bounded
  quantities of the outcome that are at most what accrues until horizons give
  a lower bound under both criteria.
* `limsup_lintegral_le_longRun_lintegral`: from quantities bounded by what
  accrues until horizons to a lower bound of the long-run average of the
  means.
* `longRun_lintegral_le_of_nat`: an upper bound of the means at whole numbers
  of seconds bounds the long-run average of the means.
-/

@[expose] public noncomputable section

namespace Unisono.Spec

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

section Criterion

variable {Msg : Type} [DecidableEq H]

/-- **The average expected cost of a solution** when the world is `world ω`
with `ω` drawn from `P`: the long-run average of the mean of the cost accrued
until the horizon. -/
def Solution.avgExpectedCost {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c T ∂P

/-- **The average expected cost of a coded solution**, as
`Solution.avgExpectedCost`. -/
def CodedTransport.CodedSolution.avgExpectedCost {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (world : Ω → World H R) (σ : CodedTransport.CodedSolution H R Msg)
    (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c T ∂P

/-- A solution and the coded solution made from it have the same average
expected cost in every random world. -/
theorem CodedTransport.toCoded_avgExpectedCost_eq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+)
    (c : Weights) :
    σ.toCoded.avgExpectedCost P world lookahead c = σ.avgExpectedCost P world lookahead c := by
  simp only [CodedTransport.CodedSolution.avgExpectedCost, Solution.avgExpectedCost,
    CodedTransport.toCoded_plays_eq]

end Criterion

/-! ## Bounds of the long-run average of means -/

/-- The limit superior of a sum of two sequences is at most the sum of their
limits superior. -/
theorem limsup_add_le_of_nat (u v : ℕ → ℝ≥0∞) :
    limsup (fun N => u N + v N) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add
    (biSup_mono fun k hk => le_trans (le_max_left i j) hk)
    (biSup_mono fun k hk => le_trans (le_max_right i j) hk)⟩]
  exact iInf_mono fun n => iSup₂_le fun i hi =>
    add_le_add (le_iSup₂ (f := fun i (_ : i ≥ n) => u i) i hi)
      (le_iSup₂ (f := fun i (_ : i ≥ n) => v i) i hi)

/-- **From bounds at horizons to the long-run average of the means.** Let the
horizons `T n` grow without bound, and in almost every outcome let `obs n` be
at most what accrues until `T n`, per second, plus a number `e n`. Then the
limit superior of the means of `obs n` is at most the long-run average of the
mean of what accrues, plus the limit superior of `e n`. Nothing is assumed
measurable. -/
theorem limsup_lintegral_le_longRun_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (acc : Ω → Time → ℝ≥0∞) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {obs : ℕ → Ω → ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, ∀ n, obs n ω ≤ acc ω (T n) / ENNReal.ofReal (T n) + e n) :
    limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
      ≤ longRun (fun t => ∫⁻ ω, acc ω t ∂P) + limsup e atTop := by
  have h1 : ∀ᶠ n in atTop, ∫⁻ ω, obs n ω ∂P
      ≤ (∫⁻ ω, acc ω (T n) ∂P) / ENNReal.ofReal (T n) + e n := by
    filter_upwards [hT.eventually_gt_atTop 0] with n hn
    have hne : (ENNReal.ofReal (T n))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hn).ne'
    calc ∫⁻ ω, obs n ω ∂P
        ≤ ∫⁻ ω, (acc ω (T n) / ENNReal.ofReal (T n) + e n) ∂P :=
          lintegral_mono_ae (hpath.mono fun ω hω => hω n)
      _ = ∫⁻ ω, acc ω (T n) / ENNReal.ofReal (T n) ∂P + e n := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = (∫⁻ ω, acc ω (T n) ∂P) / ENNReal.ofReal (T n) + e n := by
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ hne]
  refine (limsup_le_limsup h1).trans ?_
  refine (limsup_add_le_of_nat _ _).trans (add_le_add ?_ le_rfl)
  unfold longRun
  exact limsup_le_limsup_of_le
    (u := fun t : Time => (∫⁻ ω, acc ω t ∂P) / ENNReal.ofReal t) hT

/-- **The long-run average of the means from their bound at whole numbers of
seconds.** Let what accrues grow with the horizon. If the mean of what
accrues until `N + 1` seconds is at most `B * N + C` for every whole number
`N`, with `C` finite, the long-run average of the means is at most `B`. -/
theorem longRun_lintegral_le_of_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (acc : Ω → Time → ℝ≥0∞) (hmono : ∀ ω, Monotone (acc ω)) {B C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ N : ℕ, ∫⁻ ω, acc ω ((N : ℝ) + 1) ∂P ≤ B * (N : ℝ≥0∞) + C) :
    longRun (fun t => ∫⁻ ω, acc ω t ∂P) ≤ B := by
  refine longRun_le hC 0 fun T hT => ?_
  have h1 : T ≤ (⌊T⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one T).le
  calc ∫⁻ ω, acc ω T ∂P ≤ ∫⁻ ω, acc ω ((⌊T⌋₊ : ℝ) + 1) ∂P :=
        lintegral_mono fun ω => hmono ω h1
    _ ≤ B * (⌊T⌋₊ : ℝ≥0∞) + C := h _
    _ ≤ B * ENNReal.ofReal T + C := by
        refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le hT)

/-! ## Lower bounds under both criteria -/

/-- **From bounded quantities at horizons to both criteria.** Let the horizons
`T n` grow without bound. Let `obs n` be at most a finite number `M`
everywhere, and in almost every outcome at most what accrues until `T n`, per
second, plus a number `e n`. Then the limit superior of the means of `obs n`
is at most the limit superior of `e n` plus the smaller of: the mean of the
long-run average of what accrues, and the long-run average of the mean of
what accrues. Nothing is assumed measurable. -/
theorem limsup_lintegral_le_min_of_horizons {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (acc : Ω → Time → ℝ≥0∞) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {obs : ℕ → Ω → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hbound : ∀ n ω, obs n ω ≤ M)
    {e : ℕ → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, ∀ n, obs n ω ≤ acc ω (T n) / ENNReal.ofReal (T n) + e n) :
    limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
      ≤ min (∫⁻ ω, longRun (acc ω) ∂P) (longRun fun t => ∫⁻ ω, acc ω t ∂P)
        + limsup e atTop := by
  rw [← min_add_add_right]
  refine le_min ?_ (limsup_lintegral_le_longRun_lintegral acc hT hpath)
  have hcost : ∀ᵐ ω ∂P, limsup (fun n => obs n ω) atTop
      ≤ longRun (acc ω) + limsup e atTop := by
    filter_upwards [hpath] with ω hω
    refine (limsup_le_limsup (Eventually.of_forall hω)).trans ?_
    exact (limsup_add_le_of_nat _ _).trans (add_le_add (limsup_le_longRun _ hT) le_rfl)
  refine (limsup_lintegral_le_of_bounded (μ := P) hM hbound hcost).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

section Least

variable {Msg : Type} [DecidableEq H]

/-- **The smaller of the two costs of a solution in a random world**: of its
expected cost and its average expected cost. -/
def Solution.leastExpectedCost {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  min (σ.expectedCost P world lookahead c) (σ.avgExpectedCost P world lookahead c)

/-- **The smaller of the two costs of a coded solution**, as
`Solution.leastExpectedCost`. -/
def CodedTransport.CodedSolution.leastExpectedCost {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (world : Ω → World H R) (σ : CodedTransport.CodedSolution H R Msg)
    (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  min (σ.expectedCost P world lookahead c) (σ.avgExpectedCost P world lookahead c)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
  {lookahead : ℕ+} {c : Weights}

theorem Solution.leastExpectedCost_le_expectedCost (σ : Solution H R Msg) :
    σ.leastExpectedCost P world lookahead c ≤ σ.expectedCost P world lookahead c :=
  min_le_left _ _

theorem Solution.leastExpectedCost_le_avgExpectedCost (σ : Solution H R Msg) :
    σ.leastExpectedCost P world lookahead c ≤ σ.avgExpectedCost P world lookahead c :=
  min_le_right _ _

theorem CodedTransport.CodedSolution.leastExpectedCost_le_expectedCost
    (σ : CodedTransport.CodedSolution H R Msg) :
    σ.leastExpectedCost P world lookahead c ≤ σ.expectedCost P world lookahead c :=
  min_le_left _ _

theorem CodedTransport.CodedSolution.leastExpectedCost_le_avgExpectedCost
    (σ : CodedTransport.CodedSolution H R Msg) :
    σ.leastExpectedCost P world lookahead c ≤ σ.avgExpectedCost P world lookahead c :=
  min_le_right _ _

/-- A solution and the coded solution made from it have the same smaller
cost in every random world. -/
theorem CodedTransport.toCoded_leastExpectedCost_eq (σ : Solution H R Msg) :
    σ.toCoded.leastExpectedCost P world lookahead c
      = σ.leastExpectedCost P world lookahead c := by
  simp only [CodedTransport.CodedSolution.leastExpectedCost, Solution.leastExpectedCost,
    CodedTransport.toCoded_expectedCost_eq, CodedTransport.toCoded_avgExpectedCost_eq]

/-- **A lower bound under both criteria from bounded quantities at
horizons**, for a solution: `limsup_lintegral_le_min_of_horizons` with the
cost accrued by the solution. -/
theorem Solution.limsup_lintegral_le_leastExpectedCost [IsProbabilityMeasure P]
    (σ : Solution H R Msg) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {obs : ℕ → Ω → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hbound : ∀ n ω, obs n ω ≤ M)
    {e : ℕ → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
        + e n) :
    limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
      ≤ σ.leastExpectedCost P world lookahead c + limsup e atTop :=
  limsup_lintegral_le_min_of_horizons
    (fun ω => (world ω).accruedCost (σ.plays (world ω) lookahead) c) hT hM hbound hpath

/-- **A lower bound under both criteria from bounded quantities at
horizons**, for a coded solution. -/
theorem CodedTransport.CodedSolution.limsup_lintegral_le_leastExpectedCost
    [IsProbabilityMeasure P] (σ : CodedTransport.CodedSolution H R Msg) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {obs : ℕ → Ω → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbound : ∀ n ω, obs n ω ≤ M) {e : ℕ → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
        + e n) :
    limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
      ≤ σ.leastExpectedCost P world lookahead c + limsup e atTop :=
  limsup_lintegral_le_min_of_horizons
    (fun ω => (world ω).accruedCost (σ.plays (world ω) lookahead) c) hT hM hbound hpath

/-- `Solution.limsup_lintegral_le_leastExpectedCost` when the quantities are at
most a part `part` of the cost accrued, with nothing added. -/
theorem Solution.limsup_lintegral_le_leastExpectedCost_of_part [IsProbabilityMeasure P]
    (σ : Solution H R Msg) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {obs : ℕ → Ω → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hbound : ∀ n ω, obs n ω ≤ M)
    {part : Ω → Time → ℝ≥0∞}
    (hpart : ∀ ω t, part ω t ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c t)
    (hpath : ∀ᵐ ω ∂P, ∀ n, obs n ω ≤ part ω (T n) / ENNReal.ofReal (T n)) :
    limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop ≤ σ.leastExpectedCost P world lookahead c := by
  have h := σ.limsup_lintegral_le_leastExpectedCost (c := c) (lookahead := lookahead)
    (world := world) hT hM hbound (e := fun _ => 0)
    (hpath.mono fun ω hω n => by
      rw [add_zero]
      exact (hω n).trans (ENNReal.div_le_div_right (hpart ω _) _))
  rwa [limsup_const, add_zero] at h

/-- `CodedSolution.limsup_lintegral_le_leastExpectedCost` when the quantities
are at most a part `part` of the cost accrued, with nothing added. -/
theorem CodedTransport.CodedSolution.limsup_lintegral_le_leastExpectedCost_of_part
    [IsProbabilityMeasure P] (σ : CodedTransport.CodedSolution H R Msg) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {obs : ℕ → Ω → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbound : ∀ n ω, obs n ω ≤ M) {part : Ω → Time → ℝ≥0∞}
    (hpart : ∀ ω t, part ω t ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c t)
    (hpath : ∀ᵐ ω ∂P, ∀ n, obs n ω ≤ part ω (T n) / ENNReal.ofReal (T n)) :
    limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop ≤ σ.leastExpectedCost P world lookahead c := by
  have h := σ.limsup_lintegral_le_leastExpectedCost (c := c) (lookahead := lookahead)
    (world := world) hT hM hbound (e := fun _ => 0)
    (hpath.mono fun ω hω n => by
      rw [add_zero]
      exact (hω n).trans (ENNReal.div_le_div_right (hpart ω _) _))
  rwa [limsup_const, add_zero] at h

end Least

end Unisono.Spec
