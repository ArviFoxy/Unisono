/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunMaster
public import Unisono.Solutions.Adaptive.DeliveryAgeTail
public import Unisono.Solutions.Adaptive.RandomHorizon

/-!
# From a long-run rate of the accrued cost to the expected cost

`HasHybridRate` bounds the expectation of the limit superior of the averages of a process over
whole seconds. The cost of a playback is the limit superior of the averages of its accrued cost.

* `coded_expectedCost_le_of_hasHybridRate`: a rate of the accrued cost bounds the expected cost.
* `coded_expectedCost_le_of_aligned_hasHybridRate`: so does a rate of the cost accrued from
  true time `0`, if what accrues before is finite.
* `cost_le_of_horizon_rates`, `coded_expectedCost_le_of_horizon_rates`: the cost, and the
  expected cost, when what accrues in the first `N` seconds is at most a weighted sum of costs
  of events up to a horizon `K N` that runs ahead of `N` by a sublinear amount, plus a sublinear
  term.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {Ω : Type} [MeasurableSpace Ω]
  {Msg : Type} {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- **A long-run rate of the accrued cost bounds the expected cost**
(`coded_expectedCost_le_of_hasHybridRate`). -/
theorem coded_expectedCost_le_of_hasHybridRate (hD : Prior m f P D)
    (σ : CodedSolution H R Msg) (la : ℕ+) (c : Weights) {r : ℝ≥0∞}
    (h : HasHybridRate m P D
      (fun ω N => (world ω).accruedCost (σ.plays (world ω) la) c (N : ℝ)) r) :
    σ.expectedCost P world la c ≤ r := by
  obtain ⟨U, -, hpath, hint⟩ := h.exists_ae_rate hD
  refine le_trans (lintegral_mono_ae ?_) hint
  filter_upwards [hpath] with ω hω
  refine le_trans (le_of_eq ?_) hω
  show (world ω).cost (σ.plays (world ω) la) c = _
  rw [cost_eq_limsup_nat]
  simp only [ENNReal.ofReal_natCast]

/-- **A long-run rate of the cost accrued from true time `0` bounds the expected cost**
(`coded_expectedCost_le_of_aligned_hasHybridRate`), if what accrues before is finite. -/
theorem coded_expectedCost_le_of_aligned_hasHybridRate (hD : Prior m f P D)
    (σ : CodedSolution H R Msg) (la : ℕ+) (c : Weights) {r : ℝ≥0∞}
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (σ.plays (world ω) la) c 0 ≠ ⊤)
    (h : HasHybridRate m P D
      (fun ω N => (world ω).alignedAccruedCost (σ.plays (world ω) la) c 0 (N : ℝ)) r) :
    σ.expectedCost P world la c ≤ r := by
  refine coded_expectedCost_le_of_hasHybridRate hD σ la c (h.of_ae_le ?_)
  filter_upwards [hfin] with ω hω
  refine ⟨_, hω, fun N => le_of_eq ?_⟩
  have h1 := World.accruedCost_add_alignedAccruedCost (world ω) (σ.plays (world ω) la) c
    (t₀ := 0) (t := (N : ℝ)) (Nat.cast_nonneg N)
  rw [zero_add] at h1
  rw [← h1, add_comm]

omit [DecidableEq H] [Countable H] in
/-- **The cost from costs of events up to horizons** (`cost_le_of_horizon_rates`). Let what
accrues in the first `N` seconds be at most the sum over `j` of `a j` times the first `K j N`
costs `Y j n`, plus `Z N`. If `Z N / N` tends to zero, the horizon `K j N` is at most
`(ρ j + η) N` plus a constant for every `η > 0`, and the costs `Y j` have long-run average at
most `U j < ∞`, then the cost is at most the sum of `a j * ρ j * U j`. -/
theorem cost_le_of_horizon_rates {w : World H R} {plays : Fin R → ℕ → Option ℝ} {c : Weights}
    {J : Type} (sJ : Finset J) (a : J → ℝ≥0∞) (ha : ∀ j ∈ sJ, a j ≠ ⊤) (Y : J → ℕ → ℝ≥0∞)
    (K : J → ℕ → ℕ) (ρ : J → ℝ) (hρ : ∀ j ∈ sJ, 0 ≤ ρ j) (Z : ℕ → ℝ≥0∞) (U : J → ℝ≥0∞)
    (hU : ∀ j ∈ sJ, U j ≠ ⊤)
    (hacc : ∀ N : ℕ, w.accruedCost plays c (N : ℝ)
      ≤ ∑ j ∈ sJ, a j * ∑ n ∈ Finset.range (K j N), Y j n + Z N)
    (hZ : limsup (fun N : ℕ => Z N / (N : ℝ≥0∞)) atTop = 0)
    (hK : ∀ j ∈ sJ, ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ N, (K j N : ℝ) ≤ (ρ j + η) * N + b)
    (hY : ∀ j ∈ sJ, limsup (fun N : ℕ => (∑ n ∈ Finset.range N, Y j n) / (N : ℝ≥0∞)) atTop
      ≤ U j) :
    w.cost plays c ≤ ∑ j ∈ sJ, a j * (ENNReal.ofReal (ρ j) * U j) := by
  rw [cost_eq_limsup_nat]
  have hbound : ∀ N : ℕ, w.accruedCost plays c ((N + 1 : ℕ) : ℝ)
        / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
      ≤ ∑ j ∈ sJ, a j * ((∑ n ∈ Finset.range (K j (N + 1)), Y j n) / ((N + 1 : ℕ) : ℝ≥0∞))
        + Z (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞) := fun N => by
    rw [ENNReal.ofReal_natCast]
    refine (ENNReal.div_le_div_right (hacc (N + 1)) _).trans (le_of_eq ?_)
    rw [ENNReal.add_div]
    congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  refine (limsup_le_limsup (Eventually.of_forall hbound)).trans ?_
  refine (limsup_add_le_nat _ _).trans ?_
  have hZ' : limsup (fun N : ℕ => Z (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop = 0 :=
    le_antisymm ((limsup_succ_div_le Z).trans hZ.le) zero_le
  rw [hZ', add_zero]
  refine (limsup_finset_sum_le sJ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [ENNReal.limsup_const_mul_of_ne_top (ha j hj)]
  exact mul_le_mul' le_rfl
    ((limsup_succ_div_le fun N => ∑ n ∈ Finset.range (K j N), Y j n).trans
      (limsup_avg_le_of_horizon (hρ j hj) (fun N => le_rfl) (hK j hj) (hU j hj) (hY j hj)))

omit [Countable H] in
/-- **The expected cost from costs of events up to horizons**
(`coded_expectedCost_le_of_horizon_rates`). Let almost surely what accrues in the first `N`
seconds be at most the sum over `j` of `a j` times the first `K j ω N` costs `Y j n ω`, plus
`Z ω N`, with `Z ω N / N` tending to zero and the horizon `K j ω N` at most `(ρ j + η) N` plus a
constant for every `η > 0`. If almost surely the costs `Y j` have long-run average at most
`U j ω < ∞`, then the expected cost is at most the sum of `a j * ρ j` times the mean of `U j`.
The horizons count samples, blocks or records, of which `ρ j` come up per second, up to the
time by which the first `N` seconds are settled. -/
theorem coded_expectedCost_le_of_horizon_rates [IsProbabilityMeasure P]
    (σ : CodedSolution H R Msg) (la : ℕ+) (c : Weights) {J : Type} (sJ : Finset J)
    (a : J → ℝ≥0∞) (ha : ∀ j ∈ sJ, a j ≠ ⊤) (Y : J → ℕ → Ω → ℝ≥0∞) (K : J → Ω → ℕ → ℕ)
    (ρ : J → ℝ) (hρ : ∀ j ∈ sJ, 0 ≤ ρ j) (Z : Ω → ℕ → ℝ≥0∞) (U : J → Ω → ℝ≥0∞)
    (hUm : ∀ j ∈ sJ, AEMeasurable (U j) P) (hU : ∀ j ∈ sJ, ∀ᵐ ω ∂P, U j ω ≠ ⊤)
    (hacc : ∀ᵐ ω ∂P, ∀ N : ℕ, (world ω).accruedCost (σ.plays (world ω) la) c (N : ℝ)
      ≤ ∑ j ∈ sJ, a j * ∑ n ∈ Finset.range (K j ω N), Y j n ω + Z ω N)
    (hZ : ∀ᵐ ω ∂P, limsup (fun N : ℕ => Z ω N / (N : ℝ≥0∞)) atTop = 0)
    (hK : ∀ j ∈ sJ, ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η →
      ∃ b : ℝ, ∀ N, (K j ω N : ℝ) ≤ (ρ j + η) * N + b)
    (hY : ∀ j ∈ sJ, ∀ᵐ ω ∂P,
      limsup (fun N : ℕ => (∑ n ∈ Finset.range N, Y j n ω) / (N : ℝ≥0∞)) atTop ≤ U j ω) :
    σ.expectedCost P world la c
      ≤ ∑ j ∈ sJ, a j * (ENNReal.ofReal (ρ j) * ∫⁻ ω, U j ω ∂P) := by
  have hpath : ∀ᵐ ω ∂P, σ.cost (world ω) la c
      ≤ ∑ j ∈ sJ, a j * (ENNReal.ofReal (ρ j) * U j ω) := by
    filter_upwards [hacc, hZ, (Filter.eventually_all_finset sJ).2 hK,
      (Filter.eventually_all_finset sJ).2 hY, (Filter.eventually_all_finset sJ).2 hU]
      with ω h1 h2 h3 h4 h5
    exact cost_le_of_horizon_rates sJ a ha (fun j n => Y j n ω) (fun j => K j ω) ρ hρ (Z ω)
      (fun j => U j ω) h5 h1 h2 h3 h4
  refine (lintegral_mono_ae hpath).trans (le_of_eq ?_)
  rw [lintegral_finsetSum' sJ fun j hj => ((hUm j hj).const_mul _).const_mul (a j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [lintegral_const_mul'' (a j) ((hUm j hj).const_mul _),
    lintegral_const_mul'' _ (hUm j hj)]

end Unisono.Solutions.Adaptive
