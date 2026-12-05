/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunRate

/-!
# Sequences that grow at most linearly, and the cost they bound

A bound of what a playback accrues in its first `N` seconds is a real expression in counts of
events: blocks captured, records made, samples with some property. This file gives the calculus
that turns long-run rates of the counts into a bound of the long-run cost.

* `GrowthRateLe A U`: for every `η > 0` there is `b` with `A n ≤ (U + η) n + b` for all `n`.
  For `A ≥ 0` this says that the limit superior of `A n / n` is at most `U`
  (`GrowthRateLe.of_limsup_le`, `GrowthRateLe.limsup_ofReal_div_le`).
* It is kept by sums, by multiples with a factor that is not negative, by the positive part, and
  by composition with an index that itself grows at most linearly (`GrowthRateLe.add`,
  `GrowthRateLe.sum`, `GrowthRateLe.const_mul`, `GrowthRateLe.max_zero`, `GrowthRateLe.comp`).
  Bounded sequences and sequences of the order of a square root have rate `0`
  (`GrowthRateLe.of_le_const`, `GrowthRateLe.of_le_sqrt`).
* `cost_le_of_growthRateLe`, `cost_le_of_aligned_growthRateLe`: if what accrues in the first `N`
  seconds is at most `G N`, and `G` has rate at most `g`, the cost is at most `g`.
* `coded_expectedCost_le_of_ae_cost_le`: a bound of the cost that holds almost surely bounds the
  expected cost by its mean.

What this file does not show: any rate of a count of a run.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

/-- **A sequence that grows at most at rate `U`** (`GrowthRateLe`): for every `η > 0` it stays
below `(U + η) n` plus a constant. -/
def GrowthRateLe (A : ℕ → ℝ) (U : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ n : ℕ, A n ≤ (U + η) * n + b

namespace GrowthRateLe

variable {A B : ℕ → ℝ} {U V : ℝ}

theorem mono_fun (h : GrowthRateLe A U) (hle : ∀ n, B n ≤ A n) : GrowthRateLe B U :=
  fun η hη => by
    obtain ⟨b, hb⟩ := h η hη
    exact ⟨b, fun n => (hle n).trans (hb n)⟩

theorem mono (h : GrowthRateLe A U) (hU : U ≤ V) : GrowthRateLe A V := fun η hη => by
  obtain ⟨b, hb⟩ := h η hη
  refine ⟨b, fun n => (hb n).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

/-- A sequence that is bounded above has rate `0`. -/
theorem of_le_const {b : ℝ} (h : ∀ n, A n ≤ b) : GrowthRateLe A 0 := fun η hη =>
  ⟨b, fun n => (h n).trans (by
    have h1 := mul_nonneg hη.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith)⟩

theorem const (b : ℝ) : GrowthRateLe (fun _ => b) 0 := of_le_const fun _ => le_rfl

theorem natCast_mul (c : ℝ) : GrowthRateLe (fun n => c * n) c := fun η hη =>
  ⟨0, fun n => by
    have h1 := mul_nonneg hη.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith⟩

theorem add (hA : GrowthRateLe A U) (hB : GrowthRateLe B V) :
    GrowthRateLe (fun n => A n + B n) (U + V) := fun η hη => by
  obtain ⟨b, hb⟩ := hA (η / 2) (half_pos hη)
  obtain ⟨b', hb'⟩ := hB (η / 2) (half_pos hη)
  refine ⟨b + b', fun n => ?_⟩
  have h1 := hb n
  have h2 := hb' n
  show A n + B n ≤ (U + V + η) * n + (b + b')
  linarith

theorem const_mul {c : ℝ} (hc : 0 ≤ c) (h : GrowthRateLe A U) :
    GrowthRateLe (fun n => c * A n) (c * U) := fun η hη => by
  obtain ⟨t, ht0, htη⟩ : ∃ t : ℝ, 0 < t ∧ c * t ≤ η := by
    have hc1 : 0 < c + 1 := by linarith
    refine ⟨η / (c + 1), div_pos hη hc1, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ hc1]
    nlinarith
  obtain ⟨b, hb⟩ := h t ht0
  refine ⟨c * b, fun n => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hb n) hc
  have h3 := mul_le_mul_of_nonneg_right htη (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  show c * A n ≤ (c * U + η) * n + c * b
  linarith

theorem sum {ι : Type*} (s : Finset ι) {A : ι → ℕ → ℝ} {U : ι → ℝ}
    (h : ∀ i ∈ s, GrowthRateLe (A i) (U i)) :
    GrowthRateLe (fun n => ∑ i ∈ s, A i n) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The positive part of a sequence of rate at most `U ≥ 0` has rate at most `U`. -/
theorem max_zero (hU : 0 ≤ U) (h : GrowthRateLe A U) :
    GrowthRateLe (fun n => max 0 (A n)) U := fun η hη => by
  obtain ⟨b, hb⟩ := h η hη
  refine ⟨max b 0, fun n => max_le ?_ ((hb n).trans (by linarith [le_max_left b 0]))⟩
  have h1 := mul_nonneg (add_nonneg hU hη.le) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith [le_max_right b 0]

/-- A sequence of the order of the square root of its index has rate `0`. -/
theorem of_le_sqrt {a b : ℝ} (h : ∀ n : ℕ, A n ≤ a * Real.sqrt n + b) : GrowthRateLe A 0 :=
  fun η hη => by
    refine ⟨a ^ 2 / (4 * η) + b, fun n => (h n).trans ?_⟩
    have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have key : a * Real.sqrt n ≤ η * Real.sqrt n ^ 2 + a ^ 2 / (4 * η) := by
      rw [← sub_nonneg]
      have e : η * Real.sqrt n ^ 2 + a ^ 2 / (4 * η) - a * Real.sqrt n
          = (2 * η * Real.sqrt n - a) ^ 2 / (4 * η) := by
        field_simp
        ring
      rw [e]
      positivity
    rw [hs] at key
    linarith

/-- **A count taken up to an index that grows at most linearly** (`GrowthRateLe.comp`): if `A`
has rate at most `U ≥ 0` and the index `K N` has rate at most `ρ ≥ 0`, then `A (K N)` has rate
at most `ρ U`. -/
theorem comp {K : ℕ → ℕ} {ρ : ℝ} (hU : 0 ≤ U) (hρ : 0 ≤ ρ) (hA : GrowthRateLe A U)
    (hK : GrowthRateLe (fun N => (K N : ℝ)) ρ) :
    GrowthRateLe (fun N => A (K N)) (ρ * U) := fun η hη => by
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (U + ρ + 1) ≤ η := by
    have hpos : 0 < U + ρ + 1 := by linarith
    refine ⟨min 1 (η / (U + ρ + 1)), lt_min one_pos (div_pos hη hpos), min_le_left _ _, ?_⟩
    calc min 1 (η / (U + ρ + 1)) * (U + ρ + 1) ≤ η / (U + ρ + 1) * (U + ρ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = η := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨b₁, hb₁⟩ := hA ε hε0
  obtain ⟨b₂, hb₂⟩ := hK ε hε0
  refine ⟨(U + ε) * b₂ + b₁, fun N => ?_⟩
  have h1 := hb₁ (K N)
  have h2 := mul_le_mul_of_nonneg_left (hb₂ N) (add_nonneg hU hε0.le)
  have h3 : (U + ε) * (ρ + ε) ≤ ρ * U + η := by
    nlinarith [mul_le_mul_of_nonneg_left hε1 hε0.le]
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  show A (K N) ≤ (ρ * U + η) * N + ((U + ε) * b₂ + b₁)
  linarith

/-- **The product of two sequences from their squares** (`GrowthRateLe.mul_of_sq`): if the
square of `A` has rate at most `U` and the square of `B` has rate `0`, then `A B` has rate `0`. -/
theorem mul_of_sq {A B : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (hA : GrowthRateLe (fun n => A n ^ 2) U)
    (hB : GrowthRateLe (fun n => B n ^ 2) 0) : GrowthRateLe (fun n => A n * B n) 0 :=
  fun η hη => by
    have hU1 : 0 < U + 1 := by linarith
    obtain ⟨t, ht0, htU⟩ : ∃ t : ℝ, 0 < t ∧ t * (U + 1) = η :=
      ⟨η / (U + 1), div_pos hη hU1, div_mul_cancel₀ _ hU1.ne'⟩
    obtain ⟨b₁, hb₁⟩ := hA 1 one_pos
    obtain ⟨b₂, hb₂⟩ := hB (t * η) (mul_pos ht0 hη)
    refine ⟨(t ^ 2 * b₁ + b₂) / (2 * t), fun n => ?_⟩
    have h1 : A n ^ 2 ≤ (U + 1) * n + b₁ := hb₁ n
    have h2 : B n ^ 2 ≤ (0 + t * η) * n + b₂ := hb₂ n
    have h3 : 2 * t * (A n * B n) ≤ t ^ 2 * A n ^ 2 + B n ^ 2 := by
      nlinarith [sq_nonneg (t * A n - B n)]
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    have e2 : t ^ 2 * ((U + 1) * n + b₁) = t * η * n + t ^ 2 * b₁ := by
      rw [← htU]
      ring
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * t)
    have e : 2 * t * ((0 + η) * n + (t ^ 2 * b₁ + b₂) / (2 * t))
        = 2 * t * η * n + t ^ 2 * b₁ + b₂ := by
      field_simp
      ring
    rw [e]
    linarith

/-- A sequence whose square has a finite rate has rate `0`. -/
theorem of_sq {A : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (hA : GrowthRateLe (fun n => A n ^ 2) U) :
    GrowthRateLe A 0 :=
  (mul_of_sq (B := fun _ => 1) hU hA
    ((const (1 : ℝ)).mono_fun fun _ => le_of_eq (one_pow 2))).mono_fun
    fun n => le_of_eq (mul_one (A n)).symm

/-- A bound of the limit superior of `A n / n` gives the rate. -/
theorem of_limsup_le (hU : 0 ≤ U)
    (h : limsup (fun n : ℕ => ENNReal.ofReal (A n) / (n : ℝ≥0∞)) atTop ≤ ENNReal.ofReal U) :
    GrowthRateLe A U := fun η hη => by
  have hlt : limsup (fun n : ℕ => ENNReal.ofReal (A n) / (n : ℝ≥0∞)) atTop
      < ENNReal.ofReal (U + η) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
  refine ⟨∑ i ∈ Finset.range (n₀ + 1), |A i|, fun n => ?_⟩
  have hb : 0 ≤ ∑ i ∈ Finset.range (n₀ + 1), |A i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hUn : 0 ≤ (U + η) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  rcases Nat.lt_or_ge n (n₀ + 1) with hlt' | hge
  · have h1 := Finset.single_le_sum (f := fun i => |A i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 hlt')
    linarith [le_abs_self (A n)]
  · have h1 := hn₀ n (by omega)
    have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [ENNReal.div_lt_iff (Or.inl hne) (Or.inl (ENNReal.natCast_ne_top n))] at h1
    have h2 : ENNReal.ofReal (A n) ≤ ENNReal.ofReal ((U + η) * n) := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast]
      exact h1.le
    have h3 := (ENNReal.ofReal_le_ofReal_iff hUn).1 h2
    linarith

/-- The rate bounds the limit superior of `A n / n`. -/
theorem limsup_ofReal_div_le (h : GrowthRateLe A U) :
    limsup (fun n : ℕ => ENNReal.ofReal (A n) / (n : ℝ≥0∞)) atTop ≤ ENNReal.ofReal U := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  obtain ⟨b, hb⟩ := h ((ε : ℝ) / 2) hε2
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal b / (n : ℝ≥0∞)) atTop (nhds 0) := by
    have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal b)
      ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.ofReal_ne_top)
    simpa [div_eq_mul_inv] using h0
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (A n) / (n : ℝ≥0∞)
      ≤ ENNReal.ofReal (U + (ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) := by
    filter_upwards [htend.eventually_lt_const (ENNReal.ofReal_pos.2 hε2), eventually_ge_atTop 1]
      with n hn hn1
    have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    calc ENNReal.ofReal (A n) / (n : ℝ≥0∞)
        ≤ (ENNReal.ofReal ((U + (ε : ℝ) / 2) * n) + ENNReal.ofReal b) / (n : ℝ≥0∞) :=
          ENNReal.div_le_div_right
            ((ENNReal.ofReal_le_ofReal (hb n)).trans ENNReal.ofReal_add_le) _
      _ = ENNReal.ofReal (U + (ε : ℝ) / 2) + ENNReal.ofReal b / (n : ℝ≥0∞) := by
          rw [ENNReal.add_div, ENNReal.ofReal_mul' (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
            ENNReal.mul_div_cancel_right hne (ENNReal.natCast_ne_top n)]
      _ ≤ ENNReal.ofReal (U + (ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
          add_le_add le_rfl hn.le
  refine (limsup_le_of_le (h := hev)).trans ?_
  calc ENNReal.ofReal (U + (ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)
      ≤ ENNReal.ofReal U + ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
        add_le_add ENNReal.ofReal_add_le le_rfl
    _ = ENNReal.ofReal U + ε := by
        rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves,
          ENNReal.ofReal_coe_nnreal]

end GrowthRateLe

variable {H : Type} {R : ℕ}

/-- **The cost from a bound of what accrues** (`cost_le_of_growthRateLe`): if what accrues in the
first `N` seconds is at most `G N`, and `G` has rate at most `g`, the cost is at most `g`. -/
theorem cost_le_of_growthRateLe {w : World H R} {plays : Fin R → ℕ → Option ℝ} {c : Weights}
    {G : ℕ → ℝ} {g : ℝ}
    (hacc : ∀ N : ℕ, w.accruedCost plays c (N : ℝ) ≤ ENNReal.ofReal (G N))
    (hG : GrowthRateLe G g) : w.cost plays c ≤ ENNReal.ofReal g := by
  rw [cost_eq_limsup_nat]
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun N => ?_))
    ((limsup_succ_div_le fun n => ENNReal.ofReal (G n)).trans hG.limsup_ofReal_div_le)
  rw [ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (hacc (N + 1)) _

/-- **The cost from a bound of what accrues from true time `0`**
(`cost_le_of_aligned_growthRateLe`), if what accrues before is finite. -/
theorem cost_le_of_aligned_growthRateLe {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    {c : Weights} {G : ℕ → ℝ} {g : ℝ} (hg : 0 ≤ g) (hfin : w.accruedCost plays c 0 ≠ ⊤)
    (hacc : ∀ N : ℕ, w.alignedAccruedCost plays c 0 (N : ℝ) ≤ ENNReal.ofReal (G N))
    (hG : GrowthRateLe G g) : w.cost plays c ≤ ENNReal.ofReal g := by
  refine cost_le_of_growthRateLe (G := fun N => (w.accruedCost plays c 0).toReal + max 0 (G N))
    (fun N => ?_) (((GrowthRateLe.const _).add (hG.max_zero hg)).mono (by rw [zero_add]))
  have h1 := World.accruedCost_add_alignedAccruedCost w plays c (t₀ := 0) (t := (N : ℝ))
    (Nat.cast_nonneg N)
  rw [zero_add] at h1
  rw [← h1, ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_left _ _),
    ENNReal.ofReal_toReal hfin]
  exact add_le_add le_rfl ((hacc N).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))

/-- **The expected cost from rates that hold almost surely**
(`coded_expectedCost_le_of_ae_cost_le`): if almost surely the cost is at most `g ω`, the
expected cost is at most the mean of `g`. -/
theorem coded_expectedCost_le_of_ae_cost_le [DecidableEq H] {Ω Msg : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R} (σ : CodedSolution H R Msg)
    (la : ℕ+) (c : Weights) {g : Ω → ℝ}
    (h : ∀ᵐ ω ∂P, σ.cost (world ω) la c ≤ ENNReal.ofReal (g ω)) :
    σ.expectedCost P world la c ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P :=
  lintegral_mono_ae h

end Unisono.Solutions.Adaptive
