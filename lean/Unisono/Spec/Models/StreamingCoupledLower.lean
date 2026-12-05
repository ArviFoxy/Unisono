/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingEndToEndLower
public import Mathlib.Analysis.MeanInequalities

/-!
# Causal packet-loss lower bounds and blind-transmission infrastructure in `StreamingWorld`

Provides the causal single-packet `f.lossProbability` lower-bound foundations (imported by the
companion coupled end-to-end lower-bound module):

1. **Exact convex blind-repetition drop floor (`lossBlindFloor`)**: piecewise-linear lower
   envelope `(1 - θ) p^k + θ p^(k+1)` with discrete Jensen `avg_pow_ge_lossBlindFloor`,
   supporting-line inequality `lossLine_le_pow`, and `rpow_le_lossBlindFloor`.
2. **Unconditional capacity-overload loss floor**: `lossCapacityFloor`,
   `Compared.loss_capacity_lower_bound`, and `Compared.loss_capacity_lower_bound_speaker`
   for arbitrary `c : Weights` and `u ∈ [0, 1)`.
3. **Gauge-invariant shortest feedback cycle and causal 1-RTT blind-transmission bound**:
   `minCycleRtt`, `minCycleRttOfSplits`, `minCycleRtt_gaugeShift`, `lowBufTimeSG`,
   `blindSlackSG`, `blindMissedCap`, `exists_measurableSG_budget_of_compared`, and
   `lintegral_lowBufTimeSG_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame)

variable {H : Type} {R : ℕ}

/-! ## 1. Exact convex blind-repetition drop floor (`lossBlindFloor`) -/

/-- Exact convex piecewise-linear lower envelope of `k ↦ p ^ k` at mean copy
budget `B ≥ 0`: linearly interpolates between `p ^ ⌊B⌋₊` and `p ^ (⌊B⌋₊ + 1)`. -/
def lossBlindFloor (p B : ℝ) : ℝ :=
  let k := ⌊B⌋₊
  (1 - (B - (k : ℝ))) * p ^ k + (B - (k : ℝ)) * p ^ (k + 1)

/-- Supporting affine line of `m ↦ p ^ m` anchored at integer `k₀` with slope
`-p ^ k₀ * (1 - p)`. -/
def lossLine (p : ℝ) (k₀ : ℕ) (x : ℝ) : ℝ :=
  p ^ k₀ - p ^ k₀ * (1 - p) * (x - (k₀ : ℝ))

/-- Generalized subgradient intercept `p ^ (k + 1) + d * (k + 1)` at kink `k + 1`
for slope `-d` with `p ^ (k + 1) * (1 - p) ≤ d ≤ p ^ k * (1 - p)`. -/
def lossSubA (p : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  p ^ (k + 1) + d * ((k + 1 : ℕ) : ℝ)

/-- Generalized supporting line `lossSubA p k d - d * x` through `(k + 1, p ^ (k + 1))`. -/
def lossSubLine (p : ℝ) (k : ℕ) (d x : ℝ) : ℝ :=
  lossSubA p k d - d * x

theorem lossLine_floor_eq (p B : ℝ) :
    lossLine p ⌊B⌋₊ B = lossBlindFloor p B := by
  unfold lossLine lossBlindFloor
  dsimp only
  ring

theorem lossSubLine_eq_lossLine (p : ℝ) (k : ℕ) (x : ℝ) :
    lossSubLine p k (p ^ k * (1 - p)) x = lossLine p k x := by
  unfold lossSubLine lossSubA lossLine
  push_cast
  ring

theorem lossBlindFloor_nonneg {p B : ℝ} (hp0 : 0 ≤ p) (hB : 0 ≤ B) :
    0 ≤ lossBlindFloor p B := by
  unfold lossBlindFloor
  dsimp only
  have h1 : 0 ≤ B - (⌊B⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hB)
  have h2 : 0 ≤ 1 - (B - (⌊B⌋₊ : ℝ)) := by linarith [Nat.lt_floor_add_one B]
  exact add_nonneg (mul_nonneg h2 (pow_nonneg hp0 _)) (mul_nonneg h1 (pow_nonneg hp0 _))

theorem lossBlindFloor_zero_left {B : ℝ} (hB : 1 ≤ B) :
    lossBlindFloor 0 B = 0 := by
  unfold lossBlindFloor
  dsimp only
  have hk : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hB)
  have hk0 : ⌊B⌋₊ ≠ 0 := by omega
  rw [zero_pow hk0, zero_pow (Nat.succ_ne_zero _)]
  ring

theorem lossBlindFloor_le_one {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : 0 ≤ B) :
    lossBlindFloor p B ≤ 1 := by
  unfold lossBlindFloor
  dsimp only
  have h1 : 0 ≤ B - (⌊B⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hB)
  have h2 : 0 ≤ 1 - (B - (⌊B⌋₊ : ℝ)) := by linarith [Nat.lt_floor_add_one B]
  have hp_k : p ^ ⌊B⌋₊ ≤ 1 := pow_le_one₀ hp0 hp1
  have hp_k1 : p ^ (⌊B⌋₊ + 1) ≤ 1 := pow_le_one₀ hp0 hp1
  nlinarith

theorem rpow_le_lossBlindFloor {p B : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1) (hB : 0 ≤ B) :
    p ^ B ≤ lossBlindFloor p B := by
  unfold lossBlindFloor
  dsimp only
  set k := ⌊B⌋₊
  set θ := B - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hB)
  have hθ1 : 0 ≤ 1 - θ := by linarith [Nat.lt_floor_add_one B]
  have hsum : (1 - θ) + θ = 1 := by ring
  have hB_eq : B = (k : ℝ) + θ := by dsimp only [θ]; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hθ1 hθ0 (zero_le_one : (0 : ℝ) ≤ 1)
    hp0.le hsum
  rw [Real.one_rpow, one_mul, mul_one] at ham
  have hpk : 0 ≤ p ^ k := pow_nonneg hp0.le k
  calc p ^ B = p ^ ((k : ℝ) + θ) := by rw [hB_eq]
    _ = p ^ (k : ℝ) * p ^ θ := Real.rpow_add hp0 _ _
    _ = p ^ k * p ^ θ := by rw [Real.rpow_natCast]
    _ ≤ p ^ k * ((1 - θ) + θ * p) := mul_le_mul_of_nonneg_left ham hpk
    _ = (1 - θ) * p ^ k + θ * p ^ (k + 1) := by ring

private theorem bernoulli_sub_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ d : ℕ, 1 - (d : ℝ) * (1 - p) ≤ p ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := bernoulli_sub_le_pow hp0 hp1 d
    have h1 : p * (1 - (d : ℝ) * (1 - p)) ≤ p * p ^ d :=
      mul_le_mul_of_nonneg_left ih hp0
    have h2 : 0 ≤ (d : ℝ) * (1 - p) ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)
    rw [pow_succ']
    push_cast
    linarith

private theorem pow_mul_one_add_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ d : ℕ, p ^ d * (1 + (d : ℝ) * (1 - p)) ≤ 1
  | 0 => by simp
  | d + 1 => by
    have ih := pow_mul_one_add_le_one hp0 hp1 d
    have hstep : p * (1 + ((d + 1 : ℕ) : ℝ) * (1 - p)) ≤ 1 + (d : ℝ) * (1 - p) := by
      have hsq : 0 ≤ ((d + 1 : ℕ) : ℝ) * (1 - p) ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      push_cast at hsq ⊢
      linarith
    have hpd : 0 ≤ p ^ d := pow_nonneg hp0 d
    calc p ^ (d + 1) * (1 + ((d + 1 : ℕ) : ℝ) * (1 - p))
        = p ^ d * (p * (1 + ((d + 1 : ℕ) : ℝ) * (1 - p))) := by rw [pow_succ]; ring
      _ ≤ p ^ d * (1 + (d : ℝ) * (1 - p)) := mul_le_mul_of_nonneg_left hstep hpd
      _ ≤ 1 := ih

theorem lossLine_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k₀ m : ℕ) :
    lossLine p k₀ (m : ℝ) ≤ p ^ m := by
  unfold lossLine
  rcases le_total k₀ m with hkm | hmk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hb := bernoulli_sub_le_pow hp0 hp1 d
    have hpk : 0 ≤ p ^ k₀ := pow_nonneg hp0 k₀
    have hmul := mul_le_mul_of_nonneg_left hb hpk
    rw [pow_add]
    push_cast
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have hb := pow_mul_one_add_le_one hp0 hp1 d
    have hpm : 0 ≤ p ^ m := pow_nonneg hp0 m
    have hmul := mul_le_mul_of_nonneg_left hb hpm
    rw [pow_add]
    push_cast
    linarith

theorem lossLine_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k₀ : ℕ) :
    Antitone (lossLine p k₀) := by
  intro x y hxy
  unfold lossLine
  have hc : 0 ≤ p ^ k₀ * (1 - p) := mul_nonneg (pow_nonneg hp0 k₀) (sub_nonneg.mpr hp1)
  nlinarith

theorem lossBlindFloor_antitone_B {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    AntitoneOn (lossBlindFloor p) (Set.Ici 0) := by
  intro B₁ hB₁ B₂ hB₂ h12
  rw [← lossLine_floor_eq p B₁, ← lossLine_floor_eq p B₂]
  set k₁ := ⌊B₁⌋₊
  set k₂ := ⌊B₂⌋₊
  have h1 : lossLine p k₂ B₂ ≤ lossLine p k₂ B₁ := lossLine_antitone hp0 hp1 k₂ h12
  have h2 : lossLine p k₂ (k₁ : ℝ) ≤ p ^ k₁ := lossLine_le_pow hp0 hp1 k₂ k₁
  have h3 : lossLine p k₂ ((k₁ + 1 : ℕ) : ℝ) ≤ p ^ (k₁ + 1) := lossLine_le_pow hp0 hp1 k₂ (k₁ + 1)
  have hθ0 : 0 ≤ B₁ - (k₁ : ℝ) := sub_nonneg.mpr (Nat.floor_le hB₁)
  have hθ1 : 0 ≤ 1 - (B₁ - (k₁ : ℝ)) := by linarith [Nat.lt_floor_add_one B₁]
  have haff : lossLine p k₂ B₁
      = (1 - (B₁ - (k₁ : ℝ))) * lossLine p k₂ (k₁ : ℝ)
        + (B₁ - (k₁ : ℝ)) * lossLine p k₂ ((k₁ + 1 : ℕ) : ℝ) := by
    unfold lossLine; push_cast; ring
  have hcvx : lossLine p k₂ B₁ ≤ lossBlindFloor p B₁ := by
    rw [haff]
    unfold lossBlindFloor
    dsimp only
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hθ1) (mul_le_mul_of_nonneg_left h3 hθ0)
  rw [lossLine_floor_eq p B₁]
  exact h1.trans hcvx

theorem lossSubLine_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) {d : ℝ}
    (hd_lo : p ^ (k + 1) * (1 - p) ≤ d) (hd_hi : d ≤ p ^ k * (1 - p)) (m : ℕ) :
    lossSubLine p k d (m : ℝ) ≤ p ^ m := by
  unfold lossSubLine lossSubA
  rcases le_or_gt m k with hmk | hkm
  · have h1 := lossLine_le_pow hp0 hp1 k m
    unfold lossLine at h1
    have hdiff : 0 ≤ ((k + 1 : ℕ) : ℝ) - (m : ℝ) := by
      have : m ≤ k + 1 := Nat.le_succ_of_le hmk
      have hcast : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hstep : d * (((k + 1 : ℕ) : ℝ) - (m : ℝ))
        ≤ p ^ k * (1 - p) * (((k + 1 : ℕ) : ℝ) - (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hd_hi hdiff
    have heq : p ^ (k + 1) + p ^ k * (1 - p) * (((k + 1 : ℕ) : ℝ) - (m : ℝ))
        = p ^ k - p ^ k * (1 - p) * ((m : ℝ) - (k : ℝ)) := by
      rw [pow_succ]; push_cast; ring
    linarith
  · have h1 := lossLine_le_pow hp0 hp1 (k + 1) m
    unfold lossLine at h1
    have hdiff : 0 ≤ (m : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      have hle : k + 1 ≤ m := hkm
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
      linarith
    have hstep : p ^ (k + 1) * (1 - p) * ((m : ℝ) - ((k + 1 : ℕ) : ℝ))
        ≤ d * ((m : ℝ) - ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hd_lo hdiff
    linarith

/-- **Exact discrete Jensen inequality for `lossBlindFloor`:** for any nonempty
finite family of integer copy counts `k : Fin N → ℕ` whose average is at most `B`,
the average drop probability `(∑ i, p ^ k i) / N` is at least `lossBlindFloor p B`. -/
theorem avg_pow_ge_lossBlindFloor {N : ℕ} (hN : 0 < N) {p B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hB : 0 ≤ B)
    (k : Fin N → ℕ) (havg : (∑ i : Fin N, (k i : ℝ)) / (N : ℝ) ≤ B) :
    lossBlindFloor p B ≤ (∑ i : Fin N, p ^ (k i)) / (N : ℝ) := by
  set k₀ := ⌊B⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hline : lossBlindFloor p B ≤ lossLine p k₀ ((∑ i : Fin N, (k i : ℝ)) / (N : ℝ)) := by
    rw [← lossLine_floor_eq p B]
    exact lossLine_antitone hp0 hp1 k₀ havg
  have hsum_aff : lossLine p k₀ ((∑ i : Fin N, (k i : ℝ)) / (N : ℝ))
      = (∑ i : Fin N, lossLine p k₀ (k i : ℝ)) / (N : ℝ) := by
    unfold lossLine
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hNne]
  have hmono : (∑ i : Fin N, lossLine p k₀ (k i : ℝ)) / (N : ℝ)
      ≤ (∑ i : Fin N, p ^ (k i)) / (N : ℝ) :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => lossLine_le_pow hp0 hp1 k₀ (k i)) hNpos.le
  exact hline.trans (hsum_aff.le.trans hmono)

/-- Finset version of `avg_pow_ge_lossBlindFloor` for arbitrary nonempty `s : Finset ℕ`. -/
theorem sum_pow_ge_lossBlindFloor {s : Finset ℕ} (hs : s.Nonempty) {p B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hB : 0 ≤ B)
    (k : ℕ → ℕ) (havg : (∑ n ∈ s, (k n : ℝ)) / (s.card : ℝ) ≤ B) :
    (s.card : ℝ) * lossBlindFloor p B ≤ ∑ n ∈ s, p ^ (k n) := by
  set k₀ := ⌊B⌋₊
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hline : lossBlindFloor p B ≤ lossLine p k₀ ((∑ n ∈ s, (k n : ℝ)) / (s.card : ℝ)) := by
    rw [← lossLine_floor_eq p B]
    exact lossLine_antitone hp0 hp1 k₀ havg
  have hsum_aff : (s.card : ℝ) * lossLine p k₀ ((∑ n ∈ s, (k n : ℝ)) / (s.card : ℝ))
      = ∑ n ∈ s, lossLine p k₀ (k n : ℝ) := by
    unfold lossLine
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hcard_ne]
  calc (s.card : ℝ) * lossBlindFloor p B
      ≤ (s.card : ℝ) * lossLine p k₀ ((∑ n ∈ s, (k n : ℝ)) / (s.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hline hcard_pos.le
    _ = ∑ n ∈ s, lossLine p k₀ (k n : ℝ) := hsum_aff
    _ ≤ ∑ n ∈ s, p ^ (k n) := Finset.sum_le_sum fun n _ => lossLine_le_pow hp0 hp1 k₀ (k n)

/-! ## 2. Packet-drop resampling, step potential, and capacity-overload loss floor -/

/-- Replace the independent packet-drop sequence on directed link `(s, h)` with `b : ℕ → Bool`. -/
def Draw.withDrops [DecidableEq H] (s h : H) (d : Draw H R) (b : ℕ → Bool) : Draw H R :=
  { d with dropped := fun i j q => if i = s ∧ j = h then b q else d.dropped i j q }

/-- Product Bernoulli`(p)` probability measure on `ℕ → Bool`. -/
def dropSeqLaw (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => dropLaw p

private theorem mp_infinitePi_const {ν : Measure Bool} [IsProbabilityMeasure ν] (q : ℕ) :
    MeasurePreserving (fun b : ℕ → Bool => b q) (Measure.infinitePi fun _ : ℕ => ν) ν :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => ν) q

private theorem iIndepFun_infinitePi_const {ν : Measure Bool} [IsProbabilityMeasure ν] :
    iIndepFun (fun (q : ℕ) (b : ℕ → Bool) => b q) (Measure.infinitePi fun _ : ℕ => ν) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)

theorem dropSeqLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (dropSeqLaw p) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (dropLaw p) := fun _ => dropLaw_prob h0 h1
  unfold dropSeqLaw
  infer_instance

theorem measurePreserving_eval_dropSeqLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (q : ℕ) :
    MeasurePreserving (fun b : ℕ → Bool => b q) (dropSeqLaw p) (dropLaw p) :=
  @mp_infinitePi_const (dropLaw p) (dropLaw_prob h0 h1) q

theorem iIndepFun_eval_dropSeqLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    iIndepFun (fun (q : ℕ) (b : ℕ → Bool) => b q) (dropSeqLaw p) :=
  @iIndepFun_infinitePi_const (dropLaw p) (dropLaw_prob h0 h1)

/-- Every function out of the finite Boolean cube `Fin q → Bool` is automatically measurable. -/
theorem measurable_of_fin_bool {q : ℕ} {β : Type*} [MeasurableSpace β]
    (f : (Fin q → Bool) → β) : Measurable f := by
  classical
  intro s _
  have hpre : f ⁻¹' s
    = ⋃ v ∈ (Finset.univ.filter fun v : Fin q → Bool => f v ∈ s), ({v} : Set _) := by
    ext v; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ => MeasurableSet.singleton v

/-- Any function `g : (ℕ → Bool) → ℝ≥0∞` depending only on the first `q` coordinates
is automatically measurable and independent of coordinate `q` under `dropSeqLaw p`. -/
theorem measurable_and_lintegral_prefix_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : ℕ) (g : (ℕ → Bool) → ℝ≥0∞)
    (hpre : ∀ b₁ b₂ : ℕ → Bool, (∀ i < q, b₁ i = b₂ i) → g b₁ = g b₂) :
    Measurable g ∧
    ∫⁻ b, (if b q = false then g b else 0) ∂(dropSeqLaw p)
      = ENNReal.ofReal (1 - p) * ∫⁻ b, g b ∂(dropSeqLaw p) := by
  let μb : Measure (ℕ → Bool) := dropSeqLaw p
  have hμb_prob : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
  let pad : (Fin q → Bool) → (ℕ → Bool) := fun v i =>
    if hi : i < q then v ⟨i, hi⟩ else false
  let gFin : (Fin q → Bool) → ℝ≥0∞ := fun v => g (pad v)
  have hg_eq : ∀ b, g b = gFin (fun i : Fin q => b i) := fun b =>
    hpre b (pad fun i : Fin q => b i) fun i hi => by simp [pad, hi]
  have hg_meas : Measurable g := by
    have heq : g = gFin ∘ (fun (b : ℕ → Bool) (i : Fin q) => b i) := funext hg_eq
    rw [heq]
    exact (measurable_of_fin_bool gFin).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)
  refine ⟨hg_meas, ?_⟩
  have hind_all : iIndepFun (fun (i : ℕ) (b : ℕ → Bool) => b i) μb :=
    iIndepFun_eval_dropSeqLaw hp0 hp1
  have hdisj : Disjoint (Set.Iio q) ({q} : Set ℕ) := by
    rw [Set.disjoint_singleton_right]; exact lt_irrefl q
  have hind_set := hind_all.indepFun_set₀ hdisj (fun i => (measurable_pi_apply i).aemeasurable)
  let proj : ((i : Set.Iio q) → Bool) → (Fin q → Bool) := fun v j => v ⟨j.1, j.2⟩
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨j.1, j.2⟩ : Set.Iio q)
  have hind_proj : IndepFun (fun (b : ℕ → Bool) (j : Fin q) => b j.1) (fun b : ℕ
    → Bool => b q) μb := by
    have hcomp := hind_set.comp hproj (measurable_pi_apply (⟨q, rfl⟩ : ({q} : Set ℕ)))
    exact hcomp
  have hq_meas : μb ((fun b : ℕ → Bool => b q) ⁻¹' {false}) = ENNReal.ofReal (1 - p) := by
    have hmp := measurePreserving_eval_dropSeqLaw hp0 hp1 q
    rw [hmp.measure_preimage (MeasurableSet.singleton false).nullMeasurableSet]
    simp [dropLaw]
  have hE_m : ∀ v : Fin q → Bool, MeasurableSet ((fun (b : ℕ
    → Bool) (j : Fin q) => b j.1) ⁻¹' {v}) :=
    fun v => (measurable_pi_iff.mpr fun j : Fin q => measurable_pi_apply j.1)
      (MeasurableSet.singleton v)
  have hsum_g : ∀ b : ℕ → Bool,
      g b = ∑ v : Fin q → Bool,
        ((fun (b' : ℕ → Bool) (j : Fin q) => b' j.1) ⁻¹' {v}).indicator (fun _ => gFin v) b := by
    intro b
    rw [Finset.sum_eq_single (fun i : Fin q => b i)]
    · simp [hg_eq b]
    · intro v _ hv
      have hne : (fun i : Fin q => b i) ≠ v := Ne.symm hv
      simp [Set.indicator, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_gf : ∀ b : ℕ → Bool,
      (if b q = false then g b else 0) = ∑ v : Fin q → Bool,
        (((fun (b' : ℕ → Bool) (j : Fin q) => b' j.1) ⁻¹' {v})
          ∩ ((fun b' : ℕ → Bool => b' q) ⁻¹' {false})).indicator (fun _ => gFin v) b := by
    intro b
    by_cases hbq : b q = false
    · rw [ite_eq_left hbq, hsum_g b]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : (fun i : Fin q => b i) = v <;> simp [Set.indicator, hbq, hv]
    · rw [ite_eq_right hbq]
      symm
      exact Finset.sum_eq_zero fun v _ => by simp [Set.indicator, hbq]
  change ∫⁻ b, (if b q = false then g b else 0) ∂μb = ENNReal.ofReal (1 - p) * ∫⁻ b, g b ∂μb
  simp_rw [hsum_gf, hsum_g]
  rw [lintegral_finsetSum Finset.univ fun v _ =>
        measurable_const.indicator ((hE_m v).inter
          ((measurable_pi_apply q) (MeasurableSet.singleton false))),
      lintegral_finsetSum Finset.univ fun v _ => measurable_const.indicator (hE_m v),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lintegral_indicator_const ((hE_m v).inter
        ((measurable_pi_apply q) (MeasurableSet.singleton false))),
      lintegral_indicator_const (hE_m v),
      hind_proj.measure_inter_preimage_eq_mul {v} {false}
        (MeasurableSet.singleton v) (MeasurableSet.singleton false),
      hq_meas]
  ring

theorem Draw.Regular.withDrops [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (s h : H) (b : ℕ → Bool) :
    (d.withDrops s h b).Regular f where
  split_mem := hd.split_mem
  logRate_mem := hd.logRate_mem
  wander_continuous := hd.wander_continuous
  deviceLogRate_mem := hd.deviceLogRate_mem
  deviceWander_continuous := hd.deviceWander_continuous
  deviceJitter_nonneg := hd.deviceJitter_nonneg
  jitter_nonneg := hd.jitter_nonneg
  txJitter_nonneg := hd.txJitter_nonneg
  rxJitter_nonneg := hd.rxJitter_nonneg
  pktJitter_nonneg := hd.pktJitter_nonneg
  linkPaused_monotone := hd.linkPaused_monotone
  linkPaused_tame := hd.linkPaused_tame
  hostPaused_monotone := hd.hostPaused_monotone
  hostPaused_tame := hd.hostPaused_tame

theorem Draw.Shaped.withDrops [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hs : d.Shaped f) (s h : H) (b : ℕ → Bool) :
    (d.withDrops s h b).Shaped f where
  split_swap := hs.split_swap
  split_mem := hs.split_mem
  logRate_mem := hs.logRate_mem
  wander_continuous := hs.wander_continuous
  deviceLogRate_mem := hs.deviceLogRate_mem
  deviceWander_continuous := hs.deviceWander_continuous
  reportError_continuous := hs.reportError_continuous
  reportQuant_mem := hs.reportQuant_mem
  deviceJitter_nonneg := hs.deviceJitter_nonneg
  txJitterLevel_nonneg := hs.txJitterLevel_nonneg
  txJitterCount_zero := hs.txJitterCount_zero
  txJitterCount_monotone := hs.txJitterCount_monotone
  txJitterCount_right := hs.txJitterCount_right
  rxJitterLevel_nonneg := hs.rxJitterLevel_nonneg
  rxJitterCount_zero := hs.rxJitterCount_zero
  rxJitterCount_monotone := hs.rxJitterCount_monotone
  rxJitterCount_right := hs.rxJitterCount_right
  pktJitter_nonneg := hs.pktJitter_nonneg
  jitterLevel_nonneg := hs.jitterLevel_nonneg
  jitterCount_zero := hs.jitterCount_zero
  jitterCount_monotone := hs.jitterCount_monotone
  jitterCount_right := hs.jitterCount_right
  linkPaused_zero := hs.linkPaused_zero
  linkPaused_monotone := hs.linkPaused_monotone
  linkPaused_right := hs.linkPaused_right
  outage_zero := hs.outage_zero
  outage_monotone := hs.outage_monotone
  outage_right := hs.outage_right
  hostPaused_zero := hs.hostPaused_zero
  hostPaused_monotone := hs.hostPaused_monotone
  hostPaused_right := hs.hostPaused_right
  mediumStorm_zero := hs.mediumStorm_zero
  mediumStorm_monotone := hs.mediumStorm_monotone
  mediumStorm_right := hs.mediumStorm_right
  stormLoss_zero := hs.stormLoss_zero
  stormLoss_monotone := hs.stormLoss_monotone
  stormLoss_right := hs.stormLoss_right
  channelStorm_zero := hs.channelStorm_zero
  channelStorm_monotone := hs.channelStorm_monotone
  channelStorm_right := hs.channelStorm_right

theorem measurable_withDrops [DecidableEq H] (s h : H) :
    Measurable fun p : Draw H R × (ℕ → Bool) => p.1.withDrops s h p.2 := by
  refine measurable_draw (g := fun p : Draw H R × (ℕ → Bool) => p.1.withDrops s h p.2)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_split.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_offset.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_logRate.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_wander.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_deviceLogRate.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_deviceWander.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_reportError.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_deviceJitter.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_jitterCount.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_jitterLevel.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_linkPaused.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_outage.comp measurable_fst)
    ?_
    (by dsimp only [Draw.withDrops]; exact measurable_draw_hostPaused.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_reportQuant.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_reportOutlier.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_txJitterCount.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_txJitterLevel.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_rxJitterCount.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_rxJitterLevel.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_pktJitter.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_mediumStorm.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_stormLoss.comp measurable_fst)
    (by dsimp only [Draw.withDrops]; exact measurable_draw_channelStorm.comp measurable_fst)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun q => ?_
  by_cases hij : i = s ∧ j = h
  · have heq : (fun p : Draw H R × (ℕ → Bool) => (p.1.withDrops s h p.2).dropped i j q)
        = fun p => p.2 q := funext fun p => by simp [Draw.withDrops, hij]
    rw [heq]
    exact (measurable_pi_apply q).comp measurable_snd
  · have heq : (fun p : Draw H R × (ℕ → Bool) => (p.1.withDrops s h p.2).dropped i j q)
        = fun p => p.1.dropped i j q := funext fun p => by simp [Draw.withDrops, hij]
    rw [heq]
    exact (measurable_pi_apply q).comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_draw_dropped.comp measurable_fst)))

/-- Exact law preservation when resampling the packet-drop sequence on link `(s, h)`
from `dropSeqLaw (f.lossProbability s h)` independently of `D`. -/
theorem Prior.map_withDrops [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (s h : H) :
    (P.prod (dropSeqLaw (f.lossProbability s h))).map
      (fun x : Ω × (ℕ → Bool) => (D x.1).withDrops s h x.2) = P.map D := by
  classical
  have hprob := hD.prob
  have hp0 : 0 ≤ f.lossProbability s h := f.lossProbability_nonneg s h
  have hp1 : f.lossProbability s h ≤ 1 := (f.lossProbability_lt_one s h).le
  let μb : Measure (ℕ → Bool) := dropSeqLaw (f.lossProbability s h)
  have hμb_prob : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
  have hm := hD.aemeasurable
  let o := refOrientation H
  let D' : Ω × (ℕ → Bool) → Draw H R := fun x => (D x.1).withDrops s h x.2
  have hm' : AEMeasurable D' (P.prod μb) :=
    (measurable_withDrops s h).comp_aemeasurable
      ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable)
  let X : (p : Part H R) → Ω × (ℕ → Bool) → p.Val := fun p x => (D' x).part o p
  have hXm : AEMeasurable (fun x (p : Part H R) => X p x) (P.prod μb) :=
    (measurable_pi_iff.mpr fun p => measurable_part o p).comp_aemeasurable hm'
  have hD_parts : AEMeasurable (fun ω (p : Part H R) => (D ω).part o p) P :=
    (measurable_pi_iff.mpr fun p => measurable_part o p).comp_aemeasurable hm
  have hpart_law : ∀ p : Part H R,
      (P.prod μb).map (X p) = P.map (fun ω => (D ω).part o p) := fun p => by
    by_cases hsh : ∃ q : ℕ, p = .dropped s h q
    · obtain ⟨q, rfl⟩ := hsh
      have heq : X (.dropped s h q) = (fun b : ℕ → Bool => b q) ∘ Prod.snd := by
        funext x; simp [X, D', Draw.part, Draw.withDrops]
      rw [heq, ← Measure.map_map (measurable_pi_apply q) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      have hproj : μb.map (fun b : ℕ → Bool => b q) = dropLaw (f.lossProbability s h) :=
        (measurePreserving_eval_dropSeqLaw hp0 hp1 q).map_eq
      rw [hproj]
      exact (hD.dropped_law s h q).map_eq.symm
    · have heq : X p = (fun ω => (D ω).part o p) ∘ Prod.fst := by
        funext x
        cases p with
        | dropped i j q =>
          have hij : ¬ (i = s ∧ j = h) := fun ⟨hi, hj⟩ => hsh ⟨q, by rw [hi, hj]⟩
          simp [X, D', Draw.part, Draw.withDrops, hij]
        | _ => rfl
      rw [heq, ← AEMeasurable.map_map_of_aemeasurable
        (by rw [Measure.map_fst_prod, measure_univ, one_smul]
            exact (measurable_part o p).comp_aemeasurable hm) measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
  -- Prove joint independence of `X` on `P.prod μb` via finite-set factorization.
  have hind : iIndepFun X (P.prod μb) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let isDropSH : Part H R → Prop := fun p =>
      match p with | .dropped i j _ => i = s ∧ j = h | _ => False
    let S₁ : Finset (Part H R) := S.filter fun p => ¬ isDropSH p
    let S₂ : Finset (Part H R) := S.filter isDropSH
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : S₁ ∪ S₂ = S := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      tauto
    let E₁ : Set Ω := ⋂ p ∈ S₁, (fun ω => (D ω).part o p) ⁻¹' sets p
    have hS₁_eq : ∀ p ∈ S₁,
        X p ⁻¹' sets p = ((fun ω => (D ω).part o p) ⁻¹' sets p) ×ˢ Set.univ := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      ext ⟨ω, b⟩
      have hXeq : X p (ω, b) = (D ω).part o p := by
        cases p with
        | dropped i j q =>
          simp only [isDropSH] at hp'
          simp only [X, D', Draw.part, Draw.withDrops, ite_eq_right hp']
        | _ => rfl
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hXeq]
    have hS₂_sub : ∀ p ∈ S₂, ∃ q : ℕ, p = .dropped s h q := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      cases p with
      | dropped i j q =>
        simp only [isDropSH] at hp'
        exact ⟨q, by rw [hp'.1, hp'.2]⟩
      | _ => exact False.elim hp'
    let E₂' : Set (ℕ → Bool) := ⋂ p ∈ S₂, {b : ℕ → Bool | ∀ (q : ℕ) (hq : p = .dropped s h q),
      b q ∈ hq ▸ sets p}
    have hS₂_eq : ∀ p ∈ S₂, X p ⁻¹' sets p = Set.univ ×ˢ
        {b : ℕ → Bool | ∀ (q : ℕ) (hq : p = .dropped s h q), b q ∈ hq ▸ sets p} := by
      intro p hp
      obtain ⟨q, rfl⟩ := hS₂_sub p hp
      ext ⟨ω, b⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq,
        X, D', Draw.part, Draw.withDrops, true_and, ite_true]
      exact ⟨fun hb q' hq => by cases hq; exact hb, fun hb => hb q rfl⟩
    have hinter_eq : (⋂ p ∈ S, X p ⁻¹' sets p) = E₁ ×ˢ E₂' := by
      rw [← hunion]
      ext ⟨ω, b⟩
      simp only [Set.mem_iInter, Set.mem_prod, E₁, E₂']
      constructor
      · intro h
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · have := h p (Finset.mem_union_left S₂ hp)
          rw [hS₁_eq p hp] at this; exact this.1
        · have := h p (Finset.mem_union_right S₁ hp)
          rw [hS₂_eq p hp] at this; exact this.2
      · rintro ⟨h1, h2⟩ p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · rw [hS₁_eq p hp1]; exact ⟨h1 p hp1, trivial⟩
        · rw [hS₂_eq p hp2]; exact ⟨trivial, h2 p hp2⟩
    rw [hinter_eq, Measure.prod_prod]
    have hP1 : P E₁ = ∏ p ∈ S₁, P ((fun ω => (D ω).part o p) ⁻¹' sets p) := by
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o)) S₁
        (fun p hp => hsets p (Finset.mem_filter.mp hp).1)
    have hP2 : μb E₂' = ∏ p ∈ S₂, (P.prod μb) (X p ⁻¹' sets p) := by
      let qs : Finset ℕ := S₂.biUnion fun p => match p with | .dropped _ _ q => {q} | _ => ∅
      let tq : ℕ → Set Bool := fun q =>
        if hmem : Part.dropped (H := H) (R := R) s h q ∈ S₂
        then sets (.dropped s h q) else Set.univ
      have hE2_eq : E₂' = ⋂ q ∈ qs, (fun b : ℕ → Bool => b q) ⁻¹' tq q := by
        ext b
        simp only [E₂', qs, tq, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
          Finset.mem_biUnion]
        constructor
        · intro hb q ⟨p, hp, hqp⟩
          obtain ⟨q', rfl⟩ := hS₂_sub p hp
          simp only [Finset.mem_singleton] at hqp
          subst hqp
          rw [dite_eq_left hp]
          exact hb (.dropped s h q) hp q rfl
        · intro hb p hp q hq
          subst hq
          have := hb q ⟨.dropped s h q, hp, by simp⟩
          rwa [dite_eq_left hp] at this
      have hind_b : iIndepFun (fun (q : ℕ) (b : ℕ → Bool) => b q) μb :=
        iIndepFun_eval_dropSeqLaw hp0 hp1
      have htq_m : ∀ q ∈ qs, MeasurableSet (tq q) := fun q _ => by
        dsimp only [tq]
        split_ifs with hm2
        · exact hsets (.dropped s h q) (Finset.mem_filter.mp hm2).1
        · exact MeasurableSet.univ
      rw [hE2_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_b) qs htq_m]
      refine Finset.prod_bij (fun q _ => Part.dropped (H := H) (R := R) s h q) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_biUnion] at hq
        obtain ⟨p, hp, hqp⟩ := hq
        obtain ⟨q', rfl⟩ := hS₂_sub p hp
        simp only [Finset.mem_singleton] at hqp
        rwa [hqp]
      · intro q₁ _ q₂ _ heq; injection heq
      · intro p hp
        obtain ⟨q, rfl⟩ := hS₂_sub p hp
        exact ⟨q, Finset.mem_biUnion.mpr ⟨.dropped s h q, hp, by simp⟩, rfl⟩
      · intro q hq
        have hp : Part.dropped (H := H) (R := R) s h q ∈ S₂ := by
          rw [Finset.mem_biUnion] at hq
          obtain ⟨p, hp, hqp⟩ := hq
          obtain ⟨q', rfl⟩ := hS₂_sub p hp
          simp only [Finset.mem_singleton] at hqp
          rwa [hqp]
        dsimp only [tq]; rw [dite_eq_left hp]
        have hpre : X (.dropped s h q) ⁻¹' sets (.dropped s h q)
            = Set.univ ×ˢ ((fun b : ℕ → Bool => b q) ⁻¹' sets (.dropped s h q)) := by
          ext ⟨ω, b⟩; simp [X, D', Draw.part, Draw.withDrops]
        rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    rw [hP1, hP2, ← hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hS₁_eq p hp, Measure.prod_prod, measure_univ, mul_one]
  have hparts_eq : (P.prod μb).map (fun x (p : Part H R) => X p x)
      = P.map (fun ω (p : Part H R) => (D ω).part o p) := by
    rw [hind.map_fun_eq_infinitePi_map₀ hXm, (hD.independent o).map_fun_eq_infinitePi_map₀ hD_parts]
    congr 1; funext p; exact hpart_law p
  have h1 : D = Draw.ofParts ∘ fun ω => (D ω).part o :=
    funext fun ω => (Draw.ofParts_eq (D ω) (hD.split_swap ω)).symm
  have h2 : D' = Draw.ofParts ∘ fun x p => X p x :=
    funext fun x => (Draw.ofParts_eq (D' x) (hD.split_swap x.1)).symm
  show (P.prod μb).map D' = P.map D
  rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable measurable_ofParts.aemeasurable hXm,
    ← AEMeasurable.map_map_of_aemeasurable measurable_ofParts.aemeasurable hD_parts, hparts_eq]

/-! ### Prefix causal invariance for packet drops on `(s, h)` -/

/-- Two worlds that agree everywhere except `network.deliver s h _ q` for `q ≥ q₀`
have identical `State` as long as `sentCount s h ≤ q₀`, and emit the exact same
`q₀`-th message on `(s, h)` (send time and frame set). -/
private theorem sendAll_eq_of_prefix [DecidableEq H] {Msg : Type}
    (w₁ w₂ : World H R) (s h : H) (q₀ : ℕ)
    (hdel : ∀ i j t q, (i ≠ s ∨ j ≠ h ∨ q < q₀) →
      w₁.network.deliver i j t q = w₂.network.deliver i j t q)
    (hreach : ∀ i j t q, w₁.network.reach i j t q = w₂.network.reach i j t q)
    {st : State H R Msg} {u : H} {t : Time} {held : Finset ℕ}
    {sends : List (H × Msg × Finset ℕ)}
    (hle : (st.sendAll w₁ u t held sends).sentCount s h ≤ q₀) :
    st.sendAll w₁ u t held sends = st.sendAll w₂ u t held sends := by
  induction sends generalizing st with
  | nil => rfl
  | cons msg rest ih =>
    simp only [State.sendAll, List.foldl_cons] at hle ⊢
    have hmono_sc : ∀ (st' : State H R Msg) (l : List (H × Msg × Finset ℕ)),
        st'.sentCount s h ≤ (st'.sendAll w₁ u t held l).sentCount s h := by
      intro st' l
      induction l generalizing st' with
      | nil => exact le_rfl
      | cons m' l' ihl =>
        simp only [State.sendAll, List.foldl_cons]
        have hstep : st'.sentCount s h
          ≤ (st'.send w₁ u t m'.1 m'.2.1 (m'.2.2.filter (· ∈ held))).sentCount s h := by
          unfold State.send
          dsimp only
          by_cases hu : u = s
          · subst hu
            by_cases hj : m'.1 = h
            · subst hj; simp
            · simp [Ne.symm hj]
          · simp [Ne.symm hu]
        exact hstep.trans (ihl _)
    have hstep_le : (st.send w₁ u t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held))).sentCount s h ≤ q₀ :=
      (hmono_sc _ rest).trans hle
    have hsend_eq : st.send w₁ u t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held))
        = st.send w₂ u t msg.1 msg.2.1 (msg.2.2.filter (· ∈ held)) := by
      unfold State.send
      have hcond : u ≠ s ∨ msg.1 ≠ h ∨ st.sentCount u msg.1 < q₀ := by
        by_cases hu : u = s
        · by_cases hj : msg.1 = h
          · right; right
            subst hu; subst hj
            have : st.sentCount u msg.1 + 1 ≤ q₀ := by simpa [State.send] using hstep_le
            omega
          · exact Or.inr (Or.inl hj)
        · exact Or.inl hu
      rw [hdel u msg.1 t (st.sentCount u msg.1) hcond, hreach u msg.1 t (st.sentCount u msg.1)]
    rw [← hsend_eq]
    exact ih hle

/-- In any state, `sendAll` produces identical `sent` and `sentCount` across worlds
`w₁` and `w₂` (the `sent` record depends only on the send list, not on delivery outcomes). -/
private theorem sendAll_sent_prefix_eq [DecidableEq H] {Msg : Type}
    (w₁ w₂ : World H R)
    {st : State H R Msg} {u : H} {t : Time} {held : Finset ℕ}
    {sends : List (H × Msg × Finset ℕ)} :
    (st.sendAll w₁ u t held sends).sent = (st.sendAll w₂ u t held sends).sent
      ∧ (st.sendAll w₁ u t held sends).sentCount = (st.sendAll w₂ u t held sends).sentCount := by
  have hgen : ∀ (st₁ st₂ : State H R Msg),
      st₁.sent = st₂.sent → st₁.sentCount = st₂.sentCount →
      (st₁.sendAll w₁ u t held sends).sent = (st₂.sendAll w₂ u t held sends).sent
        ∧ (st₁.sendAll w₁ u t held sends).sentCount
          = (st₂.sendAll w₂ u t held sends).sentCount := by
    induction sends with
    | nil => intro st₁ st₂ hs hsc; exact ⟨hs, hsc⟩
    | cons msg rest ih =>
      intro st₁ st₂ hs hsc
      simp only [State.sendAll, List.foldl_cons]
      refine ih _ _ ?_ ?_
      · simp [State.send, hs]
      · simp [State.send, hsc]
  exact hgen st st rfl rfl

/-- Exact prefix invariance of `Solution.states` when two worlds agree on all
clocks, devices, reaches, and all deliveries except `(s, h, q)` for `q ≥ q₀`. -/
theorem states_eq_of_deliver_prefix [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w₁ w₂ : World H R) (lookahead : ℕ+) (s h : H) (q₀ : ℕ)
    (hsrc : w₁.source = w₂.source) (hspk : w₁.speaker = w₂.speaker)
    (hclk : w₁.clock = w₂.clock) (hsnd : w₁.sender = w₂.sender)
    (hhst : w₁.host = w₂.host) (htgt : w₁.target = w₂.target)
    (hdel : ∀ i j t q, (i ≠ s ∨ j ≠ h ∨ q < q₀) →
      w₁.network.deliver i j t q = w₂.network.deliver i j t q)
    (hreach : ∀ i j t q, w₁.network.reach i j t q = w₂.network.reach i j t q) :
    ∀ n : ℕ, (σ.states w₁ lookahead n).sentCount s h ≤ q₀ →
      σ.states w₁ lookahead n = σ.states w₂ lookahead n := by
  have hhi : w₁.hostIndex = w₂.hostIndex := by
    funext x; unfold World.hostIndex; rw [hsnd, hhst]
  have hkey : ∀ st : State H R Msg, st.key w₁ = st.key w₂ := fun st => by
    funext d; cases d <;> simp [State.key, hsrc, hspk, hhi]
  have hsc_mono : ∀ (st : State H R Msg),
      st.sentCount s h ≤ (st.step σ w₁ lookahead).sentCount s h := by
    intro st
    have hsend_mono : ∀ (st' : State H R Msg) (u : H) (t : Time) (held : Finset ℕ)
        (l : List (H × Msg × Finset ℕ)),
        st'.sentCount s h ≤ (st'.sendAll w₁ u t held l).sentCount s h := by
      intro st' u t held l
      induction l generalizing st' with
      | nil => exact le_rfl
      | cons m l' ihl =>
        simp only [State.sendAll, List.foldl_cons]
        have h1 : st'.sentCount s h
          ≤ (st'.send w₁ u t m.1 m.2.1 (m.2.2.filter (· ∈ held))).sentCount s h := by
          unfold State.send; dsimp only
          by_cases hu : u = s
          · subst hu
            by_cases hj : m.1 = h
            · subst hj; simp
            · simp [Ne.symm hj]
          · simp [Ne.symm hu]
        exact h1.trans (ihl _)
    have hhandle_mono : ∀ (st' : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
        st'.sentCount s h ≤ (st'.handle σ w₁ lookahead u t obs).sentCount s h := by
      intro st' u t obs
      unfold State.handle; dsimp only
      exact hsend_mono { st' with
        views := Function.update st'.views u
          (st'.views u ++ [{ reading := (w₁.clock u).read t, observation := obs }])
        held := Function.update st'.held u (st'.held u ∪ obs.frames) } u t _ _
    unfold State.step
    cases earliest (st.key w₁) st.due with
    | none => exact le_rfl
    | some d =>
      cases d with
      | handed b => dsimp only; exact hhandle_mono _ _ _ _
      | asked r b => dsimp only; exact hhandle_mono _ _ _ _
      | arrival p =>
        dsimp only
        cases st.inFlight[p]? with
        | none => exact le_rfl
        | some m =>
            dsimp only
            exact hhandle_mono { st with inFlight := st.inFlight.eraseIdx p } _ _ _
      | timer p =>
        dsimp only
        cases st.timers[p]? with
        | none => exact le_rfl
        | some u => dsimp only; exact hhandle_mono { st with timers := st.timers.eraseIdx p } _ _ _
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hle
    have hle_n : (σ.states w₁ lookahead n).sentCount s h ≤ q₀ :=
      (hsc_mono (σ.states w₁ lookahead n)).trans hle
    have heq_n := ih hle_n
    show (σ.states w₁ lookahead n).step σ w₁ lookahead
      = (σ.states w₂ lookahead n).step σ w₂ lookahead
    rw [← heq_n]
    set st := σ.states w₁ lookahead n
    have hhandle_eq : ∀ (st' : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
        (st'.handle σ w₁ lookahead u t obs).sentCount s h ≤ q₀ →
        st'.handle σ w₁ lookahead u t obs = st'.handle σ w₂ lookahead u t obs := by
      intro st' u t obs hle'
      unfold State.handle at hle' ⊢
      dsimp only at hle' ⊢
      have hsend := sendAll_eq_of_prefix w₁ w₂ s h q₀ hdel hreach hle'
      rw [hsend, hclk, hspk]
    change (st.step σ w₁ lookahead).sentCount s h ≤ q₀ at hle
    unfold State.step at hle ⊢
    rw [hkey st]
    cases he : earliest (st.key w₂) st.due with
    | none => rfl
    | some d =>
      rw [← hkey st] at he
      rw [he] at hle
      dsimp only at hle ⊢
      cases d with
      | handed b =>
        dsimp only at hle ⊢
        rw [hsnd, hsrc, htgt]
        have h1 := hhandle_eq st w₂.sender (w₂.source.handed b)
          (.handed ((w₂.source.brings b).map fun n => (n, w₂.target n)) (w₂.source.reported b))
          (by rw [← hsnd, ← hsrc, ← htgt]; exact hle)
        rw [h1]
      | asked r b =>
        dsimp only at hle ⊢
        rw [hhst, hspk]
        have h1 := hhandle_eq st (w₂.host r) ((w₂.speaker r).asked b)
          (.asked r ((w₂.speaker r).block b) ((w₂.speaker r).reported b))
          (by rw [← hhst, ← hspk]; exact hle)
        rw [h1]
      | arrival p =>
        dsimp only at hle ⊢
        cases hm : st.inFlight[p]? with
        | none => rfl
        | some msg =>
          rw [hm] at hle
          dsimp only at hle ⊢
          rw [hclk]
          exact hhandle_eq _ _ _ _ (by rw [← hclk]; exact hle)
      | timer p =>
        dsimp only at hle ⊢
        cases hu : st.timers[p]? with
        | none => rfl
        | some tm =>
          rw [hu] at hle
          dsimp only at hle ⊢
          exact hhandle_eq _ _ _ _ hle

/-- The `(s, h)`-filtered `sent` list grows by appending entries in exact
correspondence with `sentCount s h`. -/
private theorem length_sent_filter_eq_sentCount [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (s h : H) :
    ∀ n : ℕ, ((σ.states w lookahead n).sent.filter fun x =>
        x.origin = s ∧ x.destination = h).length = (σ.states w lookahead n).sentCount s h := by
  have hsend : ∀ (st : State H R Msg) (u : H) (t : Time) (held : Finset ℕ)
      (l : List (H × Msg × Finset ℕ)),
      (st.sent.filter fun x => x.origin = s ∧ x.destination = h).length = st.sentCount s h →
      ((st.sendAll w u t held l).sent.filter fun x => x.origin = s ∧ x.destination = h).length
        = (st.sendAll w u t held l).sentCount s h := by
    intro st u t held l
    induction l generalizing st with
    | nil => intro h0; exact h0
    | cons m l' ihl =>
      intro h0
      simp only [State.sendAll, List.foldl_cons]
      refine ihl _ ?_
      unfold State.send
      simp only [List.filter_append, List.length_append, h0]
      by_cases hu : u = s
      · subst hu
        by_cases hj : m.1 = h
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · simp [Ne.symm hu, hu]
  have hhandle : ∀ (st : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
      (st.sent.filter fun x => x.origin = s ∧ x.destination = h).length = st.sentCount s h →
      ((st.handle σ w lookahead u t obs).sent.filter fun x =>
          x.origin = s ∧ x.destination = h).length
        = (st.handle σ w lookahead u t obs).sentCount s h := by
    intro st u t obs h0; unfold State.handle; dsimp only; exact hsend _ _ _ _ _ h0
  intro n
  induction n with
  | zero => simp [Solution.states, State.start]
  | succ n ih =>
    set st := σ.states w lookahead n
    show ((st.step σ w lookahead).sent.filter fun x => x.origin = s ∧ x.destination = h).length
      = (st.step σ w lookahead).sentCount s h
    unfold State.step
    cases earliest (st.key w) st.due with
    | none => dsimp only; exact ih
    | some d =>
      dsimp only
      cases d with
      | handed b => dsimp only; exact hhandle st _ _ _ ih
      | asked r b => dsimp only; exact hhandle st _ _ _ ih
      | arrival p =>
        dsimp only
        cases st.inFlight[p]? with
        | none => dsimp only; exact ih
        | some msg =>
          dsimp only
          exact hhandle { st with inFlight := st.inFlight.eraseIdx p } _ _ _ ih
      | timer p =>
        dsimp only
        cases st.timers[p]? with
        | none => dsimp only; exact ih
        | some tm =>
          dsimp only
          exact hhandle { st with timers := st.timers.eraseIdx p } _ _ _ ih

/-- The `sent` list grows strictly by appending at every step. -/
private theorem sent_prefix_step [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (st : State H R Msg) :
    st.sent <+: (st.step σ w lookahead).sent := by
  have hsend : ∀ (st' : State H R Msg) (u : H) (t : Time) (held : Finset ℕ)
      (l : List (H × Msg × Finset ℕ)), st'.sent <+: (st'.sendAll w u t held l).sent := by
    intro st' u t held l
    induction l generalizing st' with
    | nil => exact List.prefix_rfl
    | cons m l' ihl =>
      simp only [State.sendAll, List.foldl_cons]
      have h1 : st'.sent <+: (st'.send w u t m.1 m.2.1 (m.2.2.filter (· ∈ held))).sent := by
        unfold State.send; exact List.prefix_append _ _
      exact h1.trans (ihl _)
  have hhandle : ∀ (st' : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
      st'.sent <+: (st'.handle σ w lookahead u t obs).sent := by
    intro st' u t obs; unfold State.handle; dsimp only
    exact hsend { st' with
      views := Function.update st'.views u
        (st'.views u ++ [{ reading := (w.clock u).read t, observation := obs }])
      held := Function.update st'.held u (st'.held u ∪ obs.frames) } u t _ _
  unfold State.step
  cases earliest (st.key w) st.due with
  | none => exact List.prefix_rfl
  | some d =>
    cases d with
    | handed b => dsimp only; exact hhandle st _ _ _
    | asked r b => dsimp only; exact hhandle st _ _ _
    | arrival p =>
      dsimp only
      cases st.inFlight[p]? with
      | none => exact List.prefix_rfl
      | some msg =>
        dsimp only
        exact hhandle { st with inFlight := st.inFlight.eraseIdx p } _ _ _
    | timer p =>
      dsimp only
      cases st.timers[p]? with
      | none => exact List.prefix_rfl
      | some tm =>
        dsimp only
        exact hhandle { st with timers := st.timers.eraseIdx p } _ _ _

/-- `q`-th message sent on `(s, h)` across the entire run, if it is ever sent. -/
def nthSentOn [DecidableEq H] {Msg : Type} (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+) (s h : H) (q : ℕ) : Option (Sent H) := by
  classical
  exact if hex : ∃ n : ℕ, q < (σ.states w lookahead n).sentCount s h then
    ((σ.states w lookahead (Nat.find hex)).sent.filter fun x =>
      x.origin = s ∧ x.destination = h)[q]?
  else none

/-- Prefix invariance of `nthSentOn`: the `q₀`-th message sent on `(s, h)` (both
its existence and its `(time, frames)` record) depends ONLY on deliveries for `q < q₀`. -/
theorem nthSentOn_eq_of_deliver_prefix [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w₁ w₂ : World H R) (lookahead : ℕ+) (s h : H) (q₀ : ℕ)
    (hsrc : w₁.source = w₂.source) (hspk : w₁.speaker = w₂.speaker)
    (hclk : w₁.clock = w₂.clock) (hsnd : w₁.sender = w₂.sender)
    (hhst : w₁.host = w₂.host) (htgt : w₁.target = w₂.target)
    (hdel : ∀ i j t q, (i ≠ s ∨ j ≠ h ∨ q < q₀) →
      w₁.network.deliver i j t q = w₂.network.deliver i j t q)
    (hreach : ∀ i j t q, w₁.network.reach i j t q = w₂.network.reach i j t q) :
    nthSentOn σ w₁ lookahead s h q₀ = nthSentOn σ w₂ lookahead s h q₀ := by
  classical
  have hhi : w₁.hostIndex = w₂.hostIndex := by
    funext x; unfold World.hostIndex; rw [hsnd, hhst]
  have hkey : ∀ st : State H R Msg, st.key w₁ = st.key w₂ := fun st => by
    funext d; cases d <;> simp [State.key, hsrc, hspk, hhi]
  -- At any state `st`, stepping in `w₁` vs `w₂` produces the exact same `sent` and `sentCount`.
  have hstep_sent : ∀ st : State H R Msg,
      (st.step σ w₁ lookahead).sent = (st.step σ w₂ lookahead).sent
        ∧ (st.step σ w₁ lookahead).sentCount = (st.step σ w₂ lookahead).sentCount := by
    intro st
    have hhandle_s : ∀ (st' : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
        (st'.handle σ w₁ lookahead u t obs).sent = (st'.handle σ w₂ lookahead u t obs).sent
          ∧ (st'.handle σ w₁ lookahead u t obs).sentCount
            = (st'.handle σ w₂ lookahead u t obs).sentCount := by
      intro st' u t obs
      unfold State.handle; dsimp only; rw [hclk]
      exact sendAll_sent_prefix_eq w₁ w₂
    unfold State.step
    rw [hkey st]
    cases earliest (st.key w₂) st.due with
    | none => exact ⟨rfl, rfl⟩
    | some d =>
      cases d with
      | handed b =>
        dsimp only; rw [hsnd, hsrc, htgt]; exact hhandle_s _ _ _ _
      | asked r b =>
        dsimp only; rw [hhst, hspk]; exact hhandle_s _ _ _ _
      | arrival p =>
        dsimp only
        cases st.inFlight[p]? with
        | none => exact ⟨rfl, rfl⟩
        | some msg => dsimp only; rw [hclk]; exact hhandle_s _ _ _ _
      | timer p =>
        dsimp only
        cases st.timers[p]? with
        | none => exact ⟨rfl, rfl⟩
        | some tm => dsimp only; exact hhandle_s _ _ _ _
  have hfirst_iff : ∀ n : ℕ,
      ((∀ m < n, (σ.states w₁ lookahead m).sentCount s h ≤ q₀)
        ∧ q₀ < (σ.states w₁ lookahead n).sentCount s h)
      ↔ ((∀ m < n, (σ.states w₂ lookahead m).sentCount s h ≤ q₀)
        ∧ q₀ < (σ.states w₂ lookahead n).sentCount s h) := by
    intro n
    have hdir : ∀ (wa wb : World H R),
        wa.source = wb.source → wa.speaker = wb.speaker → wa.clock = wb.clock →
        wa.sender = wb.sender → wa.host = wb.host → wa.target = wb.target →
        (∀ i j t q, (i ≠ s ∨ j ≠ h
          ∨ q < q₀) → wa.network.deliver i j t q = wb.network.deliver i j t q) →
        (∀ i j t q, wa.network.reach i j t q = wb.network.reach i j t q) →
        (∀ st : State H R Msg, (st.step σ wa lookahead).sentCount
          = (st.step σ wb lookahead).sentCount) →
        ((∀ m < n, (σ.states wa lookahead m).sentCount s h ≤ q₀)
          ∧ q₀ < (σ.states wa lookahead n).sentCount s h) →
        ((∀ m < n, (σ.states wb lookahead m).sentCount s h ≤ q₀)
          ∧ q₀ < (σ.states wb lookahead n).sentCount s h) := by
      intro wa wb hs1 hs2 hs3 hs4 hs5 hs6 hd hr hsc ⟨hmin, hgt⟩
      have heq_lt : ∀ m < n, σ.states wa lookahead m = σ.states wb lookahead m := fun m hm =>
        states_eq_of_deliver_prefix σ wa wb lookahead s h q₀ hs1 hs2 hs3 hs4 hs5 hs6 hd hr m
          (hmin m hm)
      refine ⟨fun m hm => by rw [← heq_lt m hm]; exact hmin m hm, ?_⟩
      cases n with
      | zero => simp [Solution.states, State.start] at hgt
      | succ k =>
        have hk := heq_lt k (Nat.lt_succ_self k)
        show q₀ < ((σ.states wb lookahead k).step σ wb lookahead).sentCount s h
        rw [← hk, ← hsc (σ.states wa lookahead k)]
        exact hgt
    exact ⟨hdir w₁ w₂ hsrc hspk hclk hsnd hhst htgt hdel hreach (fun st => (hstep_sent st).2),
      hdir w₂ w₁ hsrc.symm hspk.symm hclk.symm hsnd.symm hhst.symm htgt.symm
        (fun i j t q hc => (hdel i j t q hc).symm) (fun i j t q => (hreach i j t q).symm)
        (fun st => (hstep_sent st).2.symm)⟩
  unfold nthSentOn
  by_cases h1 : ∃ n : ℕ, q₀ < (σ.states w₁ lookahead n).sentCount s h
  · set n₀ := Nat.find h1
    have hn₀_spec : q₀ < (σ.states w₁ lookahead n₀).sentCount s h := Nat.find_spec h1
    have hn₀_min : ∀ m < n₀, (σ.states w₁ lookahead m).sentCount s h ≤ q₀ :=
      fun m hm => not_lt.mp (Nat.find_min h1 hm)
    have h2_both := (hfirst_iff n₀).mp ⟨hn₀_min, hn₀_spec⟩
    have h2 : ∃ n : ℕ, q₀ < (σ.states w₂ lookahead n).sentCount s h := ⟨n₀, h2_both.2⟩
    have hfind2 : Nat.find h2 = n₀ :=
      (Nat.find_eq_iff h2).mpr ⟨h2_both.2, fun m hm => not_lt.mpr (h2_both.1 m hm)⟩
    rw [dite_eq_left h1, dite_eq_left h2, hfind2]
    change ((σ.states w₁ lookahead n₀).sent.filter _)[q₀]?
      = ((σ.states w₂ lookahead n₀).sent.filter _)[q₀]?
    cases hn₀_eq : n₀ with
    | zero =>
      rw [hn₀_eq] at hn₀_spec
      simp [Solution.states, State.start] at hn₀_spec
    | succ k =>
      have hk_eq := states_eq_of_deliver_prefix σ w₁ w₂ lookahead s h q₀ hsrc hspk hclk hsnd hhst
        htgt hdel hreach k (hn₀_min k (by omega))
      have hsent_eq : (σ.states w₁ lookahead (k + 1)).sent
        = (σ.states w₂ lookahead (k + 1)).sent := by
        show ((σ.states w₁ lookahead k).step σ w₁ lookahead).sent
          = ((σ.states w₂ lookahead k).step σ w₂ lookahead).sent
        rw [← hk_eq]
        exact (hstep_sent (σ.states w₁ lookahead k)).1
      rw [hsent_eq]
  · have h2 : ¬ ∃ n : ℕ, q₀ < (σ.states w₂ lookahead n).sentCount s h := by
      intro hex2
      set n₀ := Nat.find hex2
      have hn₀ := (hfirst_iff n₀).mpr ⟨fun m hm => not_lt.mp (Nat.find_min hex2 hm),
        Nat.find_spec hex2⟩
      exact h1 ⟨n₀, hn₀.2⟩
    rw [dite_eq_right h1, dite_eq_right h2]

/-! ### Linking frames held by `m.host r ≠ m.sender` to non-dropped messages on `(m.sender,
  m.host r)` -/

/-- Every frame held at `h ≠ w.sender` by step `n` arrived in some non-dropped
message sent from `w.sender` to `h` at time `< eventTime n` with index `q < sentCount`.
Consequently, the total number of distinct frames held at `h` at step `n` is at
most the sum of `Sent.frames` over non-dropped messages sent on `(w.sender, h)`
before `t_cut` whenever every message sent at or after `t_cut` arrives at or after `t_cut`. -/
private theorem card_held_le_sum_delivered_frames [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {h : H} (hh : h ≠ m.sender) {T : Time} :
    ∀ n : ℕ,
      let w := drawWorld m f hex d hd
      let st := σ.states w lookahead n
      let t_cut := d.captureAt f 0
      -- Frames held at `h` at step `n` (when `eventTime ≤ T` or restricted to frames in `held`)
      -- Wait: bound `card (held h ∩ {frames})` at ANY step `n` whose handled events are `< T`!
      (∀ i < n, σ.eventTime w lookahead i < T) →
      ((st.held h).card : ℝ) ≤
        ∑ q ∈ Finset.range (st.sentCount m.sender h),
          match ((st.sent.filter fun x => x.origin = m.sender ∧ x.destination = h)[q]?) with
          | some s_rec =>
              if t_cut ≤ s_rec.time ∧ s_rec.time < T ∧ d.dropped m.sender h q = false
              then (s_rec.frames : ℝ) else 0
          | none => 0 := by
  classical
  set w := drawWorld m f hex d hd
  set s := m.sender
  set t_cut := d.captureAt f 0
  -- Track the invariant across `n`: every frame in `st.held h` PLUS every frame in any
  -- `msg ∈ st.inFlight` with `msg.destination = h ∧ msg.origin = s` is accounted for by
  -- non-dropped messages sent on `(s, h)` with send time in `[t_cut, T)`!
  -- Actually, track directly the `Finset ℕ` of frames ever injected into `inFlight` on `(s, h)`!
  -- At each `send w s t h contents frames` (at step `i < n`), `frames ⊆ held s`, so if `frames ≠
  -- ∅`,
  -- `s` already holds some frame, which forces `t ≥ handed 0 ≥ captureAt 0 = t_cut`!
  -- And `t = eventTime i < T`! And if `dropped s h q = true`, `deliver = none`, so 0 frames enter
  -- `inFlight`!
  have hcap0_le_handed : ∀ b : ℕ, t_cut ≤ w.source.handed b := fun b => by
    have h0 : t_cut ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) :=
      (hd.deviceTime_strict none _).monotone (by
        rw [Nat.cast_zero, zero_div]
        exact div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
    exact h0.trans (w.source.handed_after b)
  -- Helper: any frame ever in `st.held u` or `msg.frames` (`msg ∈ st.inFlight`) requires
  -- that at least one capture block was already handed over, so `t_cut ≤ eventTime`!
  have hheld_nonempty_time : ∀ k : ℕ,
      ((∃ u : H, (σ.states w lookahead k).held u ≠ ∅)
        ∨ (∃ msg ∈ (σ.states w lookahead k).inFlight, msg.frames ≠ ∅)) →
      ∃ j < k, t_cut ≤ σ.eventTime w lookahead j := by
    intro k
    induction k with
    | zero =>
      rintro (⟨u, hu⟩ | ⟨msg, hm, _⟩)
      · exact absurd rfl hu
      · simp [Solution.states, State.start] at hm
    | succ k ih =>
      intro hne
      by_cases hprev : (∃ u : H, (σ.states w lookahead k).held u ≠ ∅)
          ∨ (∃ msg ∈ (σ.states w lookahead k).inFlight, msg.frames ≠ ∅)
      · obtain ⟨j, hjk, hj⟩ := ih hprev
        exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
      · push Not at hprev
        -- At step `k`, every host held `∅` and every `inFlight` message had `frames = ∅`.
        -- So the ONLY way `k + 1` has a nonempty `held` or `inFlight.frames` is a `.handed b`
        -- event!
        refine ⟨k, Nat.lt_succ_self k, ?_⟩
        set st := σ.states w lookahead k
        have hsend_empty : ∀ (st' : State H R Msg) (u : H) (t : Time)
            (l : List (H × Msg × Finset ℕ)),
            (∀ v, st'.held v = ∅) → (∀ msg ∈ st'.inFlight, msg.frames = ∅) →
            (∀ v, (st'.sendAll w u t ∅ l).held v = ∅)
              ∧ (∀ msg ∈ (st'.sendAll w u t ∅ l).inFlight, msg.frames = ∅) := by
          intro st' u t l
          induction l generalizing st' with
          | nil => intro h1 h2; exact ⟨h1, h2⟩
          | cons p l' ihl =>
            intro h1 h2
            simp only [State.sendAll, List.foldl_cons]
            refine ihl _ h1 ?_
            intro msg hmsg
            unfold State.send at hmsg
            dsimp only at hmsg
            cases hdel : w.network.deliver u p.1 t (st'.sentCount u p.1) with
            | none =>
              rw [hdel] at hmsg; dsimp only at hmsg; exact h2 msg hmsg
            | some a =>
              rw [hdel] at hmsg; dsimp only at hmsg
              rw [List.mem_append, List.mem_singleton] at hmsg
              rcases hmsg with hmem | rfl
              · exact h2 msg hmem
              · simp
        have hhandle_empty : ∀ (st' : State H R Msg) (u : H) (t : Time)
            (obs : Observation H R Msg),
            obs.frames = ∅ →
            (∀ v, st'.held v = ∅) → (∀ msg ∈ st'.inFlight, msg.frames = ∅) →
            (∀ v, (st'.handle σ w lookahead u t obs).held v = ∅)
              ∧ (∀ msg ∈ (st'.handle σ w lookahead u t obs).inFlight, msg.frames = ∅) := by
          intro st' u t obs hobs h1 h2
          unfold State.handle; dsimp only
          have hheld_eq : st'.held u ∪ obs.frames = ∅ := by rw [h1 u, hobs, Finset.empty_union]
          rw [hheld_eq]
          have hupd : ∀ v, Function.update st'.held u ∅ v = ∅ := fun v => by
            by_cases hv : v = u <;> simp [hv, h1]
          exact hsend_empty _ u t _ hupd h2
        unfold Solution.eventTime
        change (∃ u : H, (st.step σ w lookahead).held u ≠ ∅)
          ∨ (∃ msg ∈ (st.step σ w lookahead).inFlight, msg.frames ≠ ∅) at hne
        unfold State.step at hne
        cases he : earliest (st.key w) st.due with
        | none =>
          rw [he] at hne
          dsimp only at hne
          rcases hne with ⟨u, hu⟩ | ⟨msg, hm, hf⟩
          · exact absurd (hprev.1 u) hu
          · exact absurd (hprev.2 msg hm) hf
        | some d0 =>
          rw [he] at hne
          dsimp only at hne
          cases d0 with
          | handed b =>
            exact hcap0_le_handed b
          | asked r b =>
            dsimp only at hne
            have h0 := hhandle_empty st (w.host r) ((w.speaker r).asked b)
              (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) rfl hprev.1 hprev.2
            rcases hne with ⟨u, hu⟩ | ⟨msg, hm, hf⟩
            · exact absurd (h0.1 u) hu
            · exact absurd (h0.2 msg hm) hf
          | arrival p =>
            dsimp only at hne
            cases hp : st.inFlight[p]? with
            | none =>
              rw [hp] at hne; dsimp only at hne
              rcases hne with ⟨u, hu⟩ | ⟨msg, hm, hf⟩
              · exact absurd (hprev.1 u) hu
              · exact absurd (hprev.2 msg hm) hf
            | some msg0 =>
              rw [hp] at hne; dsimp only at hne
              have hmem0 : msg0 ∈ st.inFlight := List.mem_of_getElem? hp
              have hfr0 : msg0.frames = ∅ := hprev.2 msg0 hmem0
              have herase : ∀ msg ∈ st.inFlight.eraseIdx p, msg.frames = ∅ := fun msg hm =>
                hprev.2 msg (List.mem_of_mem_eraseIdx hm)
              have h0 := hhandle_empty { st with inFlight := st.inFlight.eraseIdx p }
                msg0.destination msg0.arrival
                (.received msg0.origin msg0.contents msg0.frames
                  ((w.clock msg0.destination).read msg0.reached)) hfr0 hprev.1 herase
              rcases hne with ⟨u, hu⟩ | ⟨msg, hm, hf⟩
              · exact absurd (h0.1 u) hu
              · exact absurd (h0.2 msg hm) hf
          | timer p =>
            dsimp only at hne
            cases hp : st.timers[p]? with
            | none =>
              rw [hp] at hne; dsimp only at hne
              rcases hne with ⟨u, hu⟩ | ⟨msg, hm, hf⟩
              · exact absurd (hprev.1 u) hu
              · exact absurd (hprev.2 msg hm) hf
            | some tm =>
              rw [hp] at hne; dsimp only at hne
              have h0 := hhandle_empty { st with timers := st.timers.eraseIdx p }
                tm.host tm.time .timer rfl hprev.1 hprev.2
              rcases hne with ⟨u, hu⟩ | ⟨msg, hm, hf⟩
              · exact absurd (h0.1 u) hu
              · exact absurd (h0.2 msg hm) hf
  -- Define total frame-pool `pool st := st.held h ∪ (st.inFlight.filter (dest = h)).biUnion frames`
  let inFlightFrames : List (InFlight H Msg) → Finset ℕ :=
    fun l => l.foldr (fun msg acc => if msg.destination = h then msg.frames ∪ acc else acc) ∅
  have hiff_append : ∀ l₁ l₂, inFlightFrames (l₁ ++ l₂)
    = inFlightFrames l₁ ∪ inFlightFrames l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [inFlightFrames]
    | cons a l ih =>
      simp only [List.cons_append, inFlightFrames, List.foldr_cons] at ih ⊢
      split_ifs
      · rw [ih, Finset.union_assoc]
      · exact ih
  have hiff_erase : ∀ (l : List (InFlight H Msg)) (p : ℕ) (msg : InFlight H Msg),
      l[p]? = some msg →
      (if msg.destination = h then msg.frames else ∅) ∪ inFlightFrames (l.eraseIdx p)
        = inFlightFrames l := by
    intro l p
    induction l generalizing p with
    | nil => intro msg hm; simp at hm
    | cons a l ih =>
      intro msg hm
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
        subst hm
        simp only [List.eraseIdx_zero, List.tail_cons, inFlightFrames, List.foldr_cons]
        split_ifs <;> simp
      | succ p =>
        simp only [List.getElem?_cons_succ] at hm
        simp only [List.eraseIdx_cons_succ, inFlightFrames, List.foldr_cons]
        have hrec := ih p msg hm
        dsimp only [inFlightFrames] at hrec
        by_cases ha : a.destination = h <;> by_cases hd : msg.destination = h <;>
          simp only [ha, hd, ite_true, ite_false, Finset.empty_union] at hrec ⊢
        · rw [← hrec]; ext x; simp only [Finset.mem_union]; tauto
        · exact congrArg (a.frames ∪ ·) hrec
        · rw [← hrec]
        · exact hrec
  let rhsOf : State H R Msg → ℝ := fun st =>
    ∑ q ∈ Finset.range (st.sentCount s h),
      match ((st.sent.filter fun x => x.origin = s ∧ x.destination = h)[q]?) with
      | some s_rec =>
          if t_cut ≤ s_rec.time ∧ s_rec.time < T ∧ d.dropped s h q = false
          then (s_rec.frames : ℝ) else 0
      | none => 0
  have hinv : ∀ n : ℕ, (∀ i < n, σ.eventTime w lookahead i < T) →
      (((σ.states w lookahead n).held h
        ∪ inFlightFrames (σ.states w lookahead n).inFlight).card : ℝ)
        ≤ rhsOf (σ.states w lookahead n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [Solution.states, State.start, inFlightFrames, rhsOf]
    | succ n ih =>
      intro hlt
      have hih := ih fun i hi => hlt i (Nat.lt_succ_of_lt hi)
      have htn_lt : σ.eventTime w lookahead n < T := hlt n (Nat.lt_succ_self n)
      set st := σ.states w lookahead n
      have hlen_st := length_sent_filter_eq_sentCount σ w lookahead s h n
      have hsendAll : ∀ (st' : State H R Msg) (u : H) (t : Time) (held : Finset ℕ)
          (l : List (H × Msg × Finset ℕ)),
          (st'.sent.filter fun x => x.origin = s ∧ x.destination = h).length = st'.sentCount s h →
          ((st'.held h ∪ inFlightFrames st'.inFlight).card : ℝ) ≤ rhsOf st' →
          (∀ p ∈ l, ¬ (u = s ∨ p.1 = s) → p.2.2 = ∅) →
          t < T → (held ≠ ∅ → t_cut ≤ t) →
          (((st'.sendAll w u t held l).held h
              ∪ inFlightFrames (st'.sendAll w u t held l).inFlight).card : ℝ)
            ≤ rhsOf (st'.sendAll w u t held l) := by
        intro st' u t held l
        induction l generalizing st' with
        | nil => intro _ h0 _ _ _; exact h0
        | cons msg rest ihl =>
          intro hlen h0 hcf htT htcut
          simp only [State.sendAll, List.foldl_cons]
          have hcf_msg := hcf msg (List.mem_cons_self ..)
          have hcf_rest : ∀ p ∈ rest, ¬ (u = s ∨ p.1 = s) → p.2.2 = ∅ :=
            fun p hp => hcf p (List.mem_cons_of_mem _ hp)
          set fr := msg.2.2.filter (· ∈ held)
          set st1 := st'.send w u t msg.1 msg.2.1 fr
          have hlen1 : (st1.sent.filter fun x => x.origin = s ∧ x.destination = h).length
              = st1.sentCount s h := by
            unfold st1 State.send
            simp only [List.filter_append, List.length_append, hlen]
            by_cases hu : u = s
            · subst hu
              by_cases hj : msg.1 = h
              · subst hj; simp
              · simp [hj, Ne.symm hj]
            · simp [Ne.symm hu, hu]
          refine ihl st1 hlen1 ?_ hcf_rest htT htcut
          -- Compare `st1` vs `st'`:
          by_cases hush : u = s ∧ msg.1 = h
          · rcases hush with ⟨hu_eq, hj_eq⟩
            subst hu_eq
            set q := st'.sentCount s h
            have hsc1 : st1.sentCount s h = q + 1 := by simp [st1, State.send, q, hj_eq]
            have hrhs1 : rhsOf st1 = rhsOf st'
                + (if t_cut ≤ t ∧ t < T ∧ d.dropped s h q = false then (fr.card : ℝ) else 0) := by
              unfold rhsOf
              rw [hsc1, Finset.sum_range_succ]
              have hfilt : st1.sent.filter (fun x => x.origin = s ∧ x.destination = h)
                  = (st'.sent.filter fun x => x.origin = s ∧ x.destination = h)
                    ++ [⟨t, s, h, fr.card⟩] := by
                simp [st1, State.send, hj_eq]
              rw [hfilt]
              congr 1
              · refine Finset.sum_congr rfl fun j hj => ?_
                have hjlt : j < (st'.sent.filter fun x => x.origin = s
                  ∧ x.destination = h).length := by
                  rw [hlen]; exact Finset.mem_range.mp hj
                rw [List.getElem?_append_left hjlt]
              · have heq_len : (st'.sent.filter fun x => x.origin = s
                ∧ x.destination = h).length = q := hlen
                rw [List.getElem?_append_right (le_of_eq heq_len), heq_len, Nat.sub_self]
                simp
            rw [hrhs1]
            -- Check whether `deliver s h t q` succeeded!
            by_cases hdrop : d.dropped s h q = true
            · have hdel_none : w.network.deliver s h t q = none := by
                show d.delivery f s h t q = none
                unfold Draw.delivery Draw.lost
                rw [ite_eq_left (Or.inr (Or.inl hdrop))]
              have hpool_eq : st1.held h ∪ inFlightFrames st1.inFlight
                  = st'.held h ∪ inFlightFrames st'.inFlight := by
                unfold st1 State.send; dsimp only
                rw [hj_eq, show st'.sentCount s h = q from rfl, hdel_none]
              rw [hpool_eq]
              have hnn : (0 : ℝ) ≤ if t_cut ≤ t ∧ t < T ∧ d.dropped s h q = false
                  then (fr.card : ℝ) else 0 := by split_ifs <;> positivity
              linarith
            · have hdrop_f : d.dropped s h q = false := Bool.eq_false_iff.mpr hdrop
              have hpool_sub : st1.held h ∪ inFlightFrames st1.inFlight
                  ⊆ (st'.held h ∪ inFlightFrames st'.inFlight) ∪ fr := by
                unfold st1 State.send
                dsimp only
                rw [hj_eq]
                cases w.network.deliver s h t (st'.sentCount s h) with
                | none => exact Finset.subset_union_left
                | some a =>
                  rw [hiff_append]
                  simp only [inFlightFrames, List.foldr_cons, List.foldr_nil, ite_true,
                    Finset.union_empty]
                  intro x hx
                  simp only [Finset.mem_union] at hx ⊢
                  tauto
              have hcard_le : ((st1.held h ∪ inFlightFrames st1.inFlight).card : ℝ)
                  ≤ ((st'.held h ∪ inFlightFrames st'.inFlight).card : ℝ) + (fr.card : ℝ) := by
                have h1 : (st1.held h ∪ inFlightFrames st1.inFlight).card
                    ≤ (st'.held h ∪ inFlightFrames st'.inFlight).card + fr.card :=
                  (Finset.card_le_card hpool_sub).trans (Finset.card_union_le _ _)
                exact_mod_cast h1
              by_cases hfr0 : fr = ∅
              · rw [hfr0, Finset.card_empty, Nat.cast_zero, add_zero] at hcard_le
                have hnn : (0 : ℝ) ≤ if t_cut ≤ t ∧ t < T ∧ d.dropped s h q = false
                    then (fr.card : ℝ) else 0 := by split_ifs <;> positivity
                linarith
              · have hheld_ne : held ≠ ∅ := by
                  intro hE; apply hfr0; simp [fr, hE]
                have hcond : t_cut ≤ t ∧ t < T ∧ d.dropped s h q = false :=
                  ⟨htcut hheld_ne, htT, hdrop_f⟩
                rw [ite_eq_left hcond]
                linarith
          · -- Not `(s, h)`: `rhsOf` is unchanged and `pool` is unchanged!
            have hsc_eq : st1.sentCount s h = st'.sentCount s h := by
              unfold st1 State.send; dsimp only
              by_cases hu : u = s
              · subst hu
                have hj : msg.1 ≠ h := fun h' => hush ⟨rfl, h'⟩
                simp [Ne.symm hj]
              · simp [Ne.symm hu]
            have hfilt_eq : st1.sent.filter (fun x => x.origin = s ∧ x.destination = h)
                = st'.sent.filter (fun x => x.origin = s ∧ x.destination = h) := by
              unfold st1 State.send; simp [List.filter_append, hush]
            have hrhs_eq : rhsOf st1 = rhsOf st' := by
              unfold rhsOf; rw [hsc_eq, hfilt_eq]
            rw [hrhs_eq]
            have hpool_eq : st1.held h ∪ inFlightFrames st1.inFlight
                = st'.held h ∪ inFlightFrames st'.inFlight := by
              unfold st1 State.send; dsimp only
              cases w.network.deliver u msg.1 t (st'.sentCount u msg.1) with
              | none => rfl
              | some a =>
                rw [hiff_append]
                simp only [inFlightFrames, List.foldr_cons, List.foldr_nil]
                by_cases hmh : msg.1 = h
                · rw [hmh]
                  have hu_ne : u ≠ s := fun h' => hush ⟨h', hmh⟩
                  have hfr_e : msg.2.2 = ∅ :=
                    hcf_msg (by rintro (rfl | h2); exact hu_ne rfl; exact hh (hmh.symm.trans h2))
                  simp [fr, hfr_e]
                · simp [hmh]
            rw [hpool_eq]; exact h0
      -- Now apply `hsendAll` to the single event processed at step `n`!
      have hhandle_step : ∀ (st' : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
          (st'.sent.filter fun x => x.origin = s ∧ x.destination = h).length = st'.sentCount s h →
          (((st'.held h ∪ (if u
            = h then obs.frames else ∅)) ∪ inFlightFrames st'.inFlight).card : ℝ)
            ≤ rhsOf st' →
          t < T → (st'.held u ∪ obs.frames ≠ ∅ → t_cut ≤ t) →
          (((st'.handle σ w lookahead u t obs).held h
              ∪ inFlightFrames (st'.handle σ w lookahead u t obs).inFlight).card : ℝ)
            ≤ rhsOf (st'.handle σ w lookahead u t obs) := by
        intro st' u t obs hlen' hpool' htT htcut
        unfold State.handle; dsimp only
        have hheld_h : Function.update st'.held u (st'.held u ∪ obs.frames) h
            = st'.held h ∪ (if u = h then obs.frames else ∅) := by
          by_cases huh : u = h
          · subst huh; simp
          · simp [Ne.symm huh, huh]
        refine hsendAll _ u t (st'.held u ∪ obs.frames) _ hlen' ?_
          (fun p hp hnot => by
            by_contra hne
            exact hnot (hframes u _ p.1 p.2.1 p.2.2 hp (Finset.ne_empty_iff_nonempty.mp hne)))
          htT htcut
        dsimp only [rhsOf]
        rwa [hheld_h]
      have htcut_of_prev : ∀ u : H, st.held u ≠ ∅ → t_cut ≤ σ.eventTime w lookahead n :=
        fun u hu => by
        obtain ⟨j, hjn, hj⟩ := hheld_nonempty_time n (Or.inl ⟨u, hu⟩)
        exact hj.trans (σ.eventTime_mono w lookahead hjn.le)
      show (((st.step σ w lookahead).held h
        ∪ inFlightFrames (st.step σ w lookahead).inFlight).card : ℝ)
        ≤ rhsOf (st.step σ w lookahead)
      unfold State.step
      unfold Solution.eventTime at htn_lt htcut_of_prev
      cases he : earliest (st.key w) st.due with
      | none => exact hih
      | some d0 =>
        rw [he] at htn_lt htcut_of_prev
        cases d0 with
        | handed b =>
          dsimp only [State.key] at htn_lt htcut_of_prev ⊢
          have hhne : w.sender ≠ h := hh.symm
          refine hhandle_step st w.sender (w.source.handed b) _ hlen_st ?_ htn_lt ?_
          · rw [ite_eq_right hhne, Finset.union_empty]; exact hih
          · intro _; exact hcap0_le_handed b
        | asked r b =>
          dsimp only [State.key] at htn_lt htcut_of_prev ⊢
          refine hhandle_step st (w.host r) ((w.speaker r).asked b) _ hlen_st ?_ htn_lt ?_
          · simp only [Observation.frames, ite_self, Finset.union_empty]; exact hih
          · intro hne; simp only [Observation.frames, Finset.union_empty] at hne
            exact htcut_of_prev (w.host r) hne
        | arrival p =>
          dsimp only [State.key] at htn_lt htcut_of_prev ⊢
          cases hp : st.inFlight[p]? with
          | none => exact hih
          | some msg =>
            rw [hp] at htn_lt htcut_of_prev
            dsimp only [Option.map_some, Option.getD_some] at htn_lt htcut_of_prev ⊢
            have hpool_eq : (st.held h ∪ (if msg.destination = h then msg.frames else ∅))
                  ∪ inFlightFrames (st.inFlight.eraseIdx p)
                = st.held h ∪ inFlightFrames st.inFlight := by
              rw [Finset.union_assoc, hiff_erase st.inFlight p msg hp]
            refine hhandle_step _ msg.destination msg.arrival
              (.received msg.origin msg.contents msg.frames _) hlen_st ?_ htn_lt ?_
            · dsimp only [Observation.frames]; rw [hpool_eq]; exact hih
            · intro hne
              dsimp only [Observation.frames] at hne
              by_cases hu : st.held msg.destination ≠ ∅
              · exact htcut_of_prev msg.destination hu
              · push Not at hu
                rw [hu, Finset.empty_union] at hne
                obtain ⟨j, hjn, hj⟩ := hheld_nonempty_time n
                  (Or.inr ⟨msg, List.mem_of_getElem? hp, hne⟩)
                have hm := σ.eventTime_mono w lookahead hjn.le
                unfold Solution.eventTime at hm
                rw [he] at hm; dsimp only [State.key] at hm
                rw [hp] at hm; dsimp only [Option.map_some, Option.getD_some] at hm
                exact hj.trans hm
        | timer p =>
          dsimp only [State.key] at htn_lt htcut_of_prev ⊢
          cases hp : st.timers[p]? with
          | none => exact hih
          | some tm =>
            rw [hp] at htn_lt htcut_of_prev
            dsimp only [Option.map_some, Option.getD_some] at htn_lt htcut_of_prev ⊢
            refine hhandle_step _ tm.host tm.time .timer hlen_st ?_ htn_lt ?_
            · simp only [Observation.frames, ite_self, Finset.union_empty]; exact hih
            · intro hne; simp only [Observation.frames, Finset.union_empty] at hne
              exact htcut_of_prev tm.host hne
  intro n
  dsimp only
  intro hlt
  have h1 : ((σ.states w lookahead n).held h).card
      ≤ ((σ.states w lookahead n).held h ∪ inFlightFrames (σ.states w lookahead n).inFlight).card :=
    Finset.card_le_card Finset.subset_union_left
  exact (by exact_mod_cast h1 : (((σ.states w lookahead n).held h).card : ℝ) ≤ _).trans (hinv n hlt)

/-- Measurable set of source frames touched (`|n - x| < 1`) by `playsSG` on speaker `r`
before sample `K`. -/
def playedFramesSG (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : ℕ) (d : Draw H R) : Finset ℕ := by
  classical
  exact (Finset.range K).biUnion fun k =>
    if d ∈ S r k then Finset.Icc (⌊G r k d⌋₊) (⌈G r k d⌉₊) else ∅

/-- Measurable count of distinct source frames actually played (within `< 1` of a
played position) by speaker `r` before `K d`. -/
def playedFramesCardSG (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) (d : Draw H R) : ℝ≥0∞ :=
  ((playedFramesSG S G r (K d) d).card : ℝ≥0∞)

theorem mem_playedFramesSG_of_dist_lt_one {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ} {r : Fin R} {K k : ℕ} {d : Draw H R}
    (hk : k < K) (hS : d ∈ S r k) (hG0 : 0 ≤ G r k d) {n : ℕ}
    (hdist : |(n : ℝ) - G r k d| < 1) :
    n ∈ playedFramesSG S G r K d := by
  classical
  unfold playedFramesSG
  rw [Finset.mem_biUnion]
  refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
  rw [ite_eq_left hS, Finset.mem_Icc]
  rw [abs_lt] at hdist
  have hfl := Nat.floor_le hG0
  have hcl := Nat.le_ceil (G r k d)
  have h1' : ⌊G r k d⌋₊ ≤ n := by
    by_contra hlt'; push Not at hlt'
    have : (n : ℝ) + 1 ≤ (⌊G r k d⌋₊ : ℝ) := by exact_mod_cast hlt'
    linarith
  have h2' : n ≤ ⌈G r k d⌉₊ := by
    by_contra hgt; push Not at hgt
    have : (⌈G r k d⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
    linarith
  exact ⟨h1', h2'⟩

theorem measurable_playedFramesCardSG {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) {K : Draw H R → ℕ} (hKm : Measurable K) :
    Measurable (playedFramesCardSG S G r K) := by
  classical
  have hceil_m : Measurable (Nat.ceil : ℝ → ℕ) := by
    refine measurable_to_countable' fun n => ?_
    cases n with
    | zero =>
      have hpre : (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Set.Iic 0 := by
        ext x; simp
      rw [hpre]; exact measurableSet_Iic
    | succ m =>
      have hpre : (Nat.ceil : ℝ → ℕ) ⁻¹' {m + 1} = Set.Ioc (m : ℝ) (m + 1 : ℝ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · intro h
          have hle : x ≤ ((m + 1 : ℕ) : ℝ) := by rw [← h]; exact Nat.le_ceil x
          have hgt : (m : ℝ) < x := by
            by_contra hle'; push Not at hle'
            have : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr hle'
            omega
          exact ⟨hgt, by push_cast at hle; exact hle⟩
        · rintro ⟨h1, h2⟩
          have hle : ⌈x⌉₊ ≤ m + 1 := Nat.ceil_le.mpr (by push_cast; exact h2)
          have hge : m + 1 ≤ ⌈x⌉₊ := by
            by_contra hlt; push Not at hlt
            have hx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
            have hm : (⌈x⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
            linarith
          omega
      rw [hpre]; exact measurableSet_Ioc
  have hfix : ∀ M : ℕ, Measurable fun d : Draw H R => ((playedFramesSG S G r M d).card : ℝ≥0∞) := by
    intro M
    have hfl : ∀ k, Measurable fun d : Draw H R => ⌊G r k d⌋₊ := fun k =>
      Nat.measurable_floor.comp (hGm r k)
    have hcl : ∀ k, Measurable fun d : Draw H R => ⌈G r k d⌉₊ := fun k =>
      hceil_m.comp (hGm r k)
    have hset : ∀ k, Measurable fun d : Draw H R =>
        (if d ∈ S r k then Finset.Icc (⌊G r k d⌋₊) (⌈G r k d⌉₊) else (∅ : Finset ℕ)) := by
      intro k
      refine Measurable.ite (hSm r k) ?_ measurable_const
      exact (Measurable.of_discrete (f := fun p : ℕ × ℕ => Finset.Icc p.1 p.2)).comp
        ((hfl k).prodMk (hcl k))
    have hbi : Measurable fun d : Draw H R => playedFramesSG S G r M d := by
      have hgen : ∀ s : Finset ℕ, Measurable fun d : Draw H R =>
          s.biUnion fun k => if d ∈ S r k then Finset.Icc (⌊G r k d⌋₊) (⌈G r k d⌉₊) else ∅ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have heq : (fun d : Draw H R => (insert a s).biUnion fun k =>
                if d ∈ S r k then Finset.Icc (⌊G r k d⌋₊) (⌈G r k d⌉₊) else ∅)
              = fun d => (if d ∈ S r a then Finset.Icc (⌊G r a d⌋₊) (⌈G r a d⌉₊) else ∅)
                ∪ s.biUnion fun k =>
                  if d ∈ S r k then Finset.Icc (⌊G r k d⌋₊) (⌈G r k d⌉₊) else ∅ :=
            funext fun d => Finset.biUnion_insert
          rw [heq]
          exact (Measurable.of_discrete (f := fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2)).comp
            ((hset a).prodMk ih)
      exact hgen (Finset.range M)
    exact (Measurable.of_discrete (f := fun A : Finset ℕ => (A.card : ℝ≥0∞))).comp hbi
  -- Compose with `K : Draw H R → ℕ`:
  intro s hs
  have hpre : playedFramesCardSG S G r K ⁻¹' s
      = ⋃ M : ℕ, (K ⁻¹' {M}) ∩ ((fun d => ((playedFramesSG S G r M d).card : ℝ≥0∞)) ⁻¹' s) := by
    ext d; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      playedFramesCardSG]
    exact ⟨fun hd => ⟨K d, rfl, hd⟩, fun ⟨M, hM, hd⟩ => hM ▸ hd⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun M => (hKm (measurableSet_singleton M)).inter (hfix M hs)

/-- **Capacity-overload step potential (`capMissedWeight`):** exact weight `w`
such that `w * ((1 - u) * K - #D - 2) ≤ c.missed * missedBefore + c.discontinuities * discBefore`
for EVERY playback `plays` satisfying `WithinStep u` and every frame set `D` containing all
frames within `< 1` of played positions. Equals `c.missed` whenever `c.missed
  ≤ c.discontinuities`. -/
def capMissedWeight (c : Weights) (u : ℝ) : ℝ :=
  min (c.missed : ℝ) (((c.missed : ℝ) + (c.discontinuities : ℝ)) / (2 - u))

theorem capMissedWeight_nonneg (c : Weights) {u : ℝ} (hu1 : u < 1) :
    0 ≤ capMissedWeight c u := by
  unfold capMissedWeight
  exact le_min c.missed.coe_nonneg
    (div_nonneg (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg) (by linarith))

theorem capMissedWeight_le_missed (c : Weights) (u : ℝ) :
    capMissedWeight c u ≤ (c.missed : ℝ) :=
  min_le_left _ _

theorem capMissedWeight_eq_missed_of_le (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hle : (c.missed : ℝ) ≤ (c.discontinuities : ℝ)) :
    capMissedWeight c u = (c.missed : ℝ) := by
  unfold capMissedWeight
  refine min_eq_left ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith [c.missed.coe_nonneg]

/-- Helper: count of integers `n ∈ [⌈M⌉₊, ⌈y⌉₊)` missing from `D` when `M` and `y`
both have all neighbors within `< 1` in `D`. -/
private theorem card_missing_Ico_le {D : Finset ℕ} {M y : ℝ} (hM0 : 0 ≤ M) (_hMy : M < y)
    (hMD : ∀ n : ℕ, |(n : ℝ) - M| < 1 → n ∈ D)
    (hyD : ∀ n : ℕ, |(n : ℝ) - y| < 1 → n ∈ D) :
    (((Finset.Ico ⌈M⌉₊ ⌈y⌉₊).filter (· ∉ D)).card : ℝ) ≤ max (y - M - 1) 0 := by
  classical
  set S := (Finset.Ico ⌈M⌉₊ ⌈y⌉₊).filter (· ∉ D)
  by_cases hlt2 : y - M < 2
  · have hE : S = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      have hge : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hn.1.1)
      have hlt : (n : ℝ) < y := (Nat.lt_ceil).mp hn.1.2
      have h1 : 1 ≤ (n : ℝ) - M := by
        by_contra h; push Not at h
        exact hn.2 (hMD n (by rw [abs_of_nonneg (by linarith)]; linarith))
      have h2 : 1 ≤ y - (n : ℝ) := by
        by_contra h; push Not at h
        exact hn.2 (hyD n (by rw [abs_of_neg (by linarith)]; linarith))
      linarith
    rw [hE, Finset.card_empty, Nat.cast_zero]
    exact le_max_right _ _
  · push Not at hlt2
    set a := ⌈M + 1⌉₊
    set b := ⌊y - 1⌋₊
    have hsub : S ⊆ Finset.Icc a b := fun n hn => by
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      have hge : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hn.1.1)
      have hlt : (n : ℝ) < y := (Nat.lt_ceil).mp hn.1.2
      have h1 : M + 1 ≤ (n : ℝ) := by
        by_contra h; push Not at h
        exact hn.2 (hMD n (by rw [abs_of_nonneg (by linarith)]; linarith))
      have h2 : (n : ℝ) ≤ y - 1 := by
        by_contra h; push Not at h
        exact hn.2 (hyD n (by rw [abs_of_neg (by linarith)]; linarith))
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩
    rcases le_or_gt a b with hab | hba
    · have hcard : S.card ≤ b + 1 - a := by
        calc S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
          _ = b + 1 - a := Nat.card_Icc a b
      have hca : (S.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
        have h1 : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
        exact h1
      have ha_ge : M + 1 ≤ (a : ℝ) := Nat.le_ceil (M + 1)
      have hb_le : (b : ℝ) ≤ y - 1 := Nat.floor_le (by linarith)
      exact hca.trans (le_trans (by linarith) (le_max_left _ _))
    · have hE : S = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
        have := Finset.mem_Icc.mp (hsub hn); omega
      rw [hE, Finset.card_empty, Nat.cast_zero]
      exact le_max_right _ _

/-- **Exact one-bit-piggybank step potential inequality:** for every playback `plays`,
every `u ∈ [0, 1)`, every `K : ℕ`, and every frame set `D` containing all frames within
`< 1` of played positions `< K`:
`capMissedWeight c u * ((1 - u) * K - #D - 2)
  ≤ c.missed * missedBefore + c.discontinuities * discBefore`. -/
theorem step_potential_le_delivered_add_missed {plays : ℕ → Option ℝ} {D : Finset ℕ}
    {K : ℕ} {c : Weights} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : ∀ k < K, ∀ x, plays k = some x → 0 ≤ x)
    (hD : ∀ k < K, ∀ x, plays k = some x → ∀ n : ℕ, |(n : ℝ) - x| < 1 → n ∈ D)
    (hstep : ∀ k, k + 1 < K → ∀ x y, plays k = some x → plays (k + 1) = some y →
      x < y → y < x + 2 → x + (1 - u) ≤ y) :
    capMissedWeight c u * ((1 - u) * (K : ℝ) - (D.card : ℝ) - 2)
      ≤ (c.missed : ℝ) * (missedBefore plays K : ℝ)
        + (c.discontinuities : ℝ) * (∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ)) := by
  classical
  set s := 1 - u
  set w := capMissedWeight c u
  set wM := (c.missed : ℝ)
  set wD := (c.discontinuities : ℝ)
  have hs0 : 0 < s := sub_pos.mpr hu1
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hw0 : 0 ≤ w := capMissedWeight_nonneg c hu1
  have hw_le_wM : w ≤ wM := min_le_left _ _
  have hw_le_div : (1 + s) * w ≤ wM + wD := by
    have h1 : w ≤ (wM + wD) / (2 - u) := min_le_right _ _
    have h2 : (2 - u) * w ≤ wM + wD := by rwa [le_div_iff₀ (by linarith), mul_comm] at h1
    have heq : 1 + s = 2 - u := by dsimp only [s]; ring
    rwa [heq]
  have h2sw : 2 * s * w ≤ wM + wD := by nlinarith
  have hsw : s * w ≤ wM := by nlinarith
  -- Potential `Φ k` for `0 ≤ k ≤ K` (charging `discontinuityAt (j)` at step `j + 1`!):
  let discBefore : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k - 1), (discontinuityAt plays j : ℝ)
  let inGap : ℕ → ℝ := fun k =>
    if (lastPlayed plays k).isSome ∧ 0 < trailing plays k then 1 else 0
  let Φ : ℕ → ℝ := fun k =>
    w * (((D ∩ Finset.range ⌈maxPlayed plays k⌉₊).card : ℝ)
        + ((lastPlayed plays k).getD 0 - (⌈maxPlayed plays k⌉₊ : ℝ))
        - s * inGap k)
      + wM * (missedBefore plays k : ℝ) + wD * discBefore k
  -- Helper: when `(lastPlayed plays k).isSome`, `maxPlayed plays k` is attained at some `j < k`.
  have hmax_attained : ∀ k ≤ K, (lastPlayed plays k).isSome →
      ∃ j < k, plays j = some (maxPlayed plays k) := by
    intro k
    induction k with
    | zero => intro _ h; simp [lastPlayed] at h
    | succ k ih =>
      intro hk hsome
      cases hpk : plays k with
      | none =>
        rw [lastPlayed_succ_none hpk] at hsome
        obtain ⟨j, hjk, hj⟩ := ih (Nat.le_of_succ_le hk) hsome
        rw [maxPlayed_succ_none hpk]
        exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
      | some x =>
        rw [maxPlayed_succ_some hpk]
        cases hl : lastPlayed plays k with
        | none =>
          have hnone := eq_none_of_lastPlayed_none hl
          rw [maxPlayed_of_none hnone, max_eq_left (hpos k hk x hpk)]
          exact ⟨k, Nat.lt_succ_self k, hpk⟩
        | some _ =>
          obtain ⟨j, hjk, hj⟩ := ih (Nat.le_of_succ_le hk) (by rw [hl]; rfl)
          rcases le_total (maxPlayed plays k) x with hle | hle
          · rw [max_eq_left hle]; exact ⟨k, Nat.lt_succ_self k, hpk⟩
          · rw [max_eq_right hle]; exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
  -- Prove `w * s * k - w * (1 + s) * (if (lastPlayed plays k).isSome then 1 else 0) ≤ Φ k` for all
  -- `k ≤ K`!
  have hpot : ∀ k ≤ K,
      w * s * (k : ℝ) - (if (lastPlayed plays k).isSome then w * (1 + s) else 0) ≤ Φ k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [Φ, discBefore, inGap, lastPlayed, maxPlayed, trailing, missedBefore]
    | succ k ih =>
      intro hkK
      have hih := ih (Nat.le_of_succ_le hkK)
      have hdisc_mono : discBefore k ≤ discBefore (k + 1) := by
        dsimp only [discBefore]
        rcases k with _ | k'
        · simp
        · simp only [Nat.add_sub_cancel]
          rw [Finset.sum_range_succ]
          linarith [Nat.cast_nonneg (α := ℝ) (discontinuityAt plays k')]
      have hdisc_succ : ∀ k', discBefore (k' + 1 + 1)
        = discBefore (k' + 1) + (discontinuityAt plays k' : ℝ) := by
        intro k'; dsimp only [discBefore]; simp only [Nat.add_sub_cancel];
          exact Finset.sum_range_succ _ _
      cases hpk : plays k with
      | none =>
        have hmiss : (missedBefore plays (k + 1) : ℝ) = (missedBefore plays k : ℝ) + 1 := by
          rw [missedBefore_succ, Nat.cast_add]; simp [missedAt, hpk]
        have htr : trailing plays (k + 1) = trailing plays k + 1 := trailing_succ_none hpk
        have hdw : wD * discBefore k ≤ wD * discBefore (k + 1) :=
          mul_le_mul_of_nonneg_left hdisc_mono c.discontinuities.coe_nonneg
        cases hl : lastPlayed plays k with
        | none =>
          have hig0 : inGap k = 0 := by dsimp only [inGap]; rw [hl]; simp
          have hig1 : inGap (k + 1) = 0 := by
            dsimp only [inGap]; rw [lastPlayed_succ_none hpk, hl]; simp
          dsimp only [Φ] at hih ⊢
          rw [lastPlayed_succ_none hpk, maxPlayed_succ_none hpk, hmiss, hig1, hl]
          rw [hl, hig0] at hih
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hih ⊢
          push_cast at hih ⊢
          nlinarith
        | some x =>
          have hig1 : inGap (k + 1) = 1 := by
            dsimp only [inGap]; rw [lastPlayed_succ_none hpk, hl, htr]; simp
          by_cases htr0 : trailing plays k = 0
          · have hk1 : 1 ≤ k := by
              by_contra h; have hk0 : k = 0 := by omega
              subst hk0; simp [lastPlayed] at hl
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hprev_some : (plays k').isSome := by
              have h1 := isSome_before_trailing plays (k' + 1) (by omega)
              rw [htr0] at h1; simpa using h1
            have hnotc : ¬ PlaysContinuously plays k' := by
              rintro ⟨_, y', _, hy', _, _⟩; rw [hpk] at hy'; exact absurd hy' (by simp)
            have hdisc1 : discontinuityAt plays k' = 1 := by
              unfold discontinuityAt; rw [ite_eq_left ⟨hprev_some, hnotc⟩]
            have hdeq : discBefore (k' + 1 + 1) = discBefore (k' + 1) + 1 := by
              rw [hdisc_succ, hdisc1, Nat.cast_one]
            have hig0 : inGap (k' + 1) = 0 := by dsimp only [inGap]; rw [htr0]; simp
            dsimp only [Φ] at hih ⊢
            rw [lastPlayed_succ_none hpk, maxPlayed_succ_none hpk, hmiss, hig1, hdeq]
            rw [hig0] at hih
            rw [hl] at hih ⊢
            simp only [Option.isSome_some, ite_true] at hih ⊢
            push_cast at hih ⊢
            nlinarith
          · have hig0 : inGap k = 1 := by
              dsimp only [inGap]; rw [hl, ite_eq_left ⟨rfl, Nat.pos_of_ne_zero htr0⟩]
            dsimp only [Φ] at hih ⊢
            rw [lastPlayed_succ_none hpk, maxPlayed_succ_none hpk, hmiss, hig1, hl]
            rw [hl, hig0] at hih
            simp only [Option.isSome_some, ite_true] at hih ⊢
            push_cast at hih ⊢
            nlinarith
      | some y =>
        have htr1 : trailing plays (k + 1) = 0 := trailing_succ_some hpk
        have hig1 : inGap (k + 1) = 0 := by dsimp only [inGap]; rw [htr1]; simp
        have hdw : wD * discBefore k ≤ wD * discBefore (k + 1) :=
          mul_le_mul_of_nonneg_left hdisc_mono c.discontinuities.coe_nonneg
        have hy0 : 0 ≤ y := hpos k hkK y hpk
        cases hl : lastPlayed plays k with
        | none =>
          -- First played sample!
          have hnone := eq_none_of_lastPlayed_none hl
          have hM0 : maxPlayed plays k = 0 := maxPlayed_of_none hnone
          have hM1 : maxPlayed plays (k + 1) = y := by
            rw [maxPlayed_succ_some hpk, hM0, max_eq_left hy0]
          have hmiss : missedBefore plays (k + 1) = missedBefore plays k := by
            rw [missedBefore_succ]; have : missedAt plays k = 0 := by
              unfold missedAt; rw [hpk]; dsimp only; rw [ite_eq_right]
              rintro ⟨j, hjk, hj⟩; rw [hnone j hjk] at hj; simp at hj
            omega
          have hceil_lt : (⌈y⌉₊ : ℝ) - y < 1 := by
            have := Nat.ceil_lt_add_one hy0; linarith
          have hig0 : inGap k = 0 := by dsimp only [inGap]; rw [hl]; simp
          dsimp only [Φ] at hih ⊢
          rw [lastPlayed_succ_some hpk, hM1, hmiss, hig1]
          rw [hl, hM0, hig0] at hih
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false,
            ite_true,
            Option.getD_none, Option.getD_some, Nat.ceil_zero, Finset.range_zero,
            Finset.inter_empty, Finset.card_empty, Nat.cast_zero, sub_self, zero_add,
            mul_zero, sub_zero] at hih ⊢
          have hcard_nn : (0 : ℝ) ≤ w * ((D ∩ Finset.range ⌈y⌉₊).card : ℝ) :=
            mul_nonneg hw0 (Nat.cast_nonneg _)
          have hy_lb : -w ≤ w * (y - (⌈y⌉₊ : ℝ)) := by nlinarith
          push_cast at hih ⊢
          linarith
        | some x =>
          have hmiss_eq : (missedBefore plays (k + 1) : ℝ)
              = (missedBefore plays k : ℝ) + (missedAt plays k : ℝ) := by
            rw [missedBefore_succ, Nat.cast_add]
          have hM_le_ge : 0 ≤ maxPlayed plays k := maxPlayed_nonneg plays k
          have hx_le_M : x ≤ maxPlayed plays k := by
            obtain ⟨_, hpx⟩ := lastPlayed_some hl
            exact le_maxPlayed hpx (by omega)
          -- Compute change in `D_count + (lastPlayed - ⌈M⌉₊)` in ALL subcases!
          have hD_step : ∀ (hMlt : maxPlayed plays k < y),
              ((D ∩ Finset.range ⌈maxPlayed plays (k + 1)⌉₊).card : ℝ)
                + (y - (⌈maxPlayed plays (k + 1)⌉₊ : ℝ))
                - (((D ∩ Finset.range ⌈maxPlayed plays k⌉₊).card : ℝ)
                  + (x - (⌈maxPlayed plays k⌉₊ : ℝ)))
              ≥ (y - x) - max (y - maxPlayed plays k - 1) 0 := by
            intro hMlt
            obtain ⟨jM, hjM, hpM⟩ := hmax_attained k (Nat.le_of_succ_le hkK) (by rw [hl]; rfl)
            have hM1 : maxPlayed plays (k + 1) = y := by
              rw [maxPlayed_succ_some hpk, max_eq_left hMlt.le]
            rw [hM1]
            have hceil_le : ⌈maxPlayed plays k⌉₊ ≤ ⌈y⌉₊ := Nat.ceil_mono hMlt.le
            have hsplit_D : (D ∩ Finset.range ⌈y⌉₊).card
                = (D ∩ Finset.range ⌈maxPlayed plays k⌉₊).card
                  + ((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D)).card := by
              have hdisj : Disjoint (D ∩ Finset.range ⌈maxPlayed plays k⌉₊)
                  ((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D)) := by
                rw [Finset.disjoint_left]
                intro n h1 h2
                rw [Finset.mem_inter, Finset.mem_range] at h1
                rw [Finset.mem_filter, Finset.mem_Ico] at h2
                omega
              have hun : D ∩ Finset.range ⌈y⌉₊
                  = (D ∩ Finset.range ⌈maxPlayed plays k⌉₊)
                    ∪ (Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D) := by
                ext n
                simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_union,
                  Finset.mem_filter, Finset.mem_Ico]
                by_cases hn : n ∈ D
                · simp only [hn, true_and, and_true]; constructor <;> intro h <;> omega
                · simp [hn]
              rw [hun, Finset.card_union_of_disjoint hdisj]
            have hpart_Ico : ((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D)).card
                + ((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∉ D)).card
                = ⌈y⌉₊ - ⌈maxPlayed plays k⌉₊ := by
              rw [Finset.card_filter_add_card_filter_not, Nat.card_Ico]
            have hmiss_bd := card_missing_Ico_le hM_le_ge hMlt
              (hD jM (lt_trans hjM hkK) _ hpM) (hD k hkK y hpk)
            have hcast1 : ((D ∩ Finset.range ⌈y⌉₊).card : ℝ)
                = ((D ∩ Finset.range ⌈maxPlayed plays k⌉₊).card : ℝ)
                  + (((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D)).card : ℝ) := by
              exact_mod_cast hsplit_D
            have hcast2 : (((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D)).card : ℝ)
                + (((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∉ D)).card : ℝ)
                = (⌈y⌉₊ : ℝ) - (⌈maxPlayed plays k⌉₊ : ℝ) := by
              have h0 : (((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∈ D)).card
                    + ((Finset.Ico ⌈maxPlayed plays k⌉₊ ⌈y⌉₊).filter (· ∉ D)).card : ℝ)
                  = ((⌈y⌉₊ - ⌈maxPlayed plays k⌉₊ : ℕ) : ℝ) := by exact_mod_cast hpart_Ico
              rw [Nat.cast_sub hceil_le] at h0; exact h0
            linarith
          -- Split on `y ≤ x` vs `x < y`:
          rcases le_or_gt y x with hyx | hxy
          · -- Backward jump / repeat (`y ≤ x`): `maxPlayed` unchanged!
            have hM1 : maxPlayed plays (k + 1) = maxPlayed plays k := by
              rw [maxPlayed_succ_some hpk, max_eq_right (hyx.trans hx_le_M)]
            have hma_ge : x - y ≤ (missedAt plays k : ℝ) ∧ (1 : ℝ) ≤ (missedAt plays k : ℝ) := by
              rw [missedAt_of_lastPlayed hpk hl]
              push_cast
              have h1 : (0 : ℝ) ≤ ((⌊y - x - 1⌋ - (trailing plays k : ℤ)).toNat : ℝ) :=
                Nat.cast_nonneg _
              have hfl_ge1 : (1 : ℤ) ≤ ⌊1 - (y - x)⌋ := Int.le_floor.mpr (by push_cast; linarith)
              have htoNat_eq : ((⌊1 - (y - x)⌋.toNat : ℕ) : ℝ) = ((⌊1 - (y - x)⌋ : ℤ) : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg (by omega)
              have hfl_lt := Int.lt_floor_add_one (1 - (y - x))
              have h1_le : (1 : ℝ) ≤ ((⌊1 - (y - x)⌋ : ℤ) : ℝ) := by exact_mod_cast hfl_ge1
              rw [htoNat_eq]
              exact ⟨by linarith, by linarith⟩
            by_cases htr0 : trailing plays k = 0
            · -- `trailing = 0`, so `plays (k - 1) = some x` and `discontinuityAt (k - 1) = 1`!
              have hk1 : 1 ≤ k := by
                by_contra h; have hk0 : k = 0 := by omega
                subst hk0; simp [lastPlayed] at hl
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              have hprev_some : (plays k').isSome := by
                have h1 := isSome_before_trailing plays (k' + 1) (by omega)
                rw [htr0] at h1; simpa using h1
              have hprev_eq : plays k' = some x := by
                obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hprev_some
                have h1 := lastPlayed_succ_some hz
                rw [hl, Option.some.injEq] at h1; rw [h1]; exact hz
              have hnotc : ¬ PlaysContinuously plays k' := by
                rintro ⟨x', y', hx', hy', hlt, _⟩
                rw [hprev_eq, Option.some.injEq] at hx'
                rw [hpk, Option.some.injEq] at hy'
                linarith
              have hdisc1 : discontinuityAt plays k' = 1 := by
                unfold discontinuityAt; rw [ite_eq_left ⟨hprev_some, hnotc⟩]
              have hdeq : discBefore (k' + 1 + 1) = discBefore (k' + 1) + 1 := by
                rw [hdisc_succ, hdisc1, Nat.cast_one]
              have hig0 : inGap (k' + 1) = 0 := by dsimp only [inGap]; rw [htr0]; simp
              dsimp only [Φ] at hih ⊢
              rw [lastPlayed_succ_some hpk, hM1, hmiss_eq, hig1, hdeq]
              rw [hl, hig0] at hih
              simp only [Option.isSome_some, ite_true, Option.getD_some, mul_zero,
                sub_zero] at hih ⊢
              push_cast at hih ⊢
              have hma_split : w * (x - y) + (wM - w) * 1 ≤ wM * (missedAt plays (k' + 1) : ℝ) := by
                have h1 : w * (x - y) ≤ w * (missedAt plays (k' + 1) : ℝ) :=
                  mul_le_mul_of_nonneg_left hma_ge.1 hw0
                have h2 : (wM - w) * 1 ≤ (wM - w) * (missedAt plays (k' + 1) : ℝ) :=
                  mul_le_mul_of_nonneg_left hma_ge.2 (sub_nonneg.mpr hw_le_wM)
                linarith
              linarith [hih, hma_split, hw_le_div]
            · -- `trailing > 0`: `inGap` drops from `1` to `0`, releasing `+ w * s`!
              have hig0 : inGap k = 1 := by
                dsimp only [inGap]; rw [hl, ite_eq_left ⟨rfl, Nat.pos_of_ne_zero htr0⟩]
              dsimp only [Φ] at hih ⊢
              rw [lastPlayed_succ_some hpk, hM1, hmiss_eq, hig1]
              rw [hl, hig0] at hih
              simp only [Option.isSome_some, ite_true, Option.getD_some, mul_zero, sub_zero,
                mul_one] at hih ⊢
              have hma1 : w * (x - y) ≤ wM * (missedAt plays k : ℝ) :=
                (mul_le_mul_of_nonneg_left hma_ge.1 hw0).trans
                  (mul_le_mul_of_nonneg_right hw_le_wM (Nat.cast_nonneg _))
              push_cast at hih ⊢
              linarith
          · -- Forward move `x < y`:
            have hD_gain :
                ((D ∩ Finset.range ⌈maxPlayed plays (k + 1)⌉₊).card : ℝ)
                  + (y - (⌈maxPlayed plays (k + 1)⌉₊ : ℝ))
                  - (((D ∩ Finset.range ⌈maxPlayed plays k⌉₊).card : ℝ)
                    + (x - (⌈maxPlayed plays k⌉₊ : ℝ)))
                ≥ min (y - x) 1 := by
              rcases le_or_gt y (maxPlayed plays k) with hyM | hMy
              · have hM1 : maxPlayed plays (k + 1) = maxPlayed plays k := by
                  rw [maxPlayed_succ_some hpk, max_eq_right hyM]
                rw [hM1]
                linarith [min_le_left (y - x) 1]
              · have h1 := hD_step hMy
                rcases le_total (y - maxPlayed plays k - 1) 0 with hle | hge
                · rw [max_eq_right hle, sub_zero] at h1
                  exact (min_le_left _ _).trans h1
                · rw [max_eq_left hge] at h1
                  have h2 : 1 ≤ (y - x) - (y - maxPlayed plays k - 1) := by linarith
                  exact (min_le_right _ _).trans (h2.trans h1)
            by_cases htr0 : trailing plays k = 0
            · -- `trailing = 0`: `plays (k - 1) = some x`!
              have hk1 : 1 ≤ k := by
                by_contra h; have hk0 : k = 0 := by omega
                subst hk0; simp [lastPlayed] at hl
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              have hprev_eq : plays k' = some x := by
                have h1 := isSome_before_trailing plays (k' + 1) (by omega)
                rw [htr0] at h1
                obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (by simpa using h1)
                have h2 := lastPlayed_succ_some hz
                rw [hl, Option.some.injEq] at h2; rw [h2]; exact hz
              have hstep_ge : s ≤ min (y - x) 1 := by
                refine le_min ?_ hs1
                by_cases hlt2 : y < x + 2
                · linarith [hstep k' hkK x y hprev_eq hpk hxy hlt2]
                · linarith
              have hig0 : inGap (k' + 1) = 0 := by dsimp only [inGap]; rw [htr0]; simp
              dsimp only [Φ] at hih ⊢
              rw [lastPlayed_succ_some hpk, hmiss_eq, hig1]
              rw [hl, hig0] at hih
              simp only [Option.isSome_some, ite_true, Option.getD_some, mul_zero,
                sub_zero] at hih ⊢
              have hma_nn : 0 ≤ wM * (missedAt plays (k' + 1) : ℝ) :=
                mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _)
              have hw_step : w * s
                ≤ w * (((D ∩ Finset.range ⌈maxPlayed plays (k' + 1 + 1)⌉₊).card : ℝ)
                  + (y - (⌈maxPlayed plays (k' + 1 + 1)⌉₊ : ℝ))
                  - (((D ∩ Finset.range ⌈maxPlayed plays (k' + 1)⌉₊).card : ℝ)
                    + (x - (⌈maxPlayed plays (k' + 1)⌉₊ : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hstep_ge.trans hD_gain) hw0
              push_cast at hih ⊢
              linarith
            · -- `trailing > 0`: `inGap` drops `1 → 0` (`+ w * s`), and `min (y - x) 1 ≥ 0`!
              have hig0 : inGap k = 1 := by
                dsimp only [inGap]; rw [hl, ite_eq_left ⟨rfl, Nat.pos_of_ne_zero htr0⟩]
              have hmin0 : 0 ≤ min (y - x) 1 := le_min (by linarith) zero_le_one
              dsimp only [Φ] at hih ⊢
              rw [lastPlayed_succ_some hpk, hmiss_eq, hig1]
              rw [hl, hig0] at hih
              simp only [Option.isSome_some, ite_true, Option.getD_some, mul_zero, sub_zero,
                mul_one] at hih ⊢
              have hma_nn : 0 ≤ wM * (missedAt plays k : ℝ) :=
                mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _)
              have hw_nn : 0 ≤ w * (((D ∩ Finset.range ⌈maxPlayed plays (k + 1)⌉₊).card : ℝ)
                  + (y - (⌈maxPlayed plays (k + 1)⌉₊ : ℝ))
                  - (((D ∩ Finset.range ⌈maxPlayed plays k⌉₊).card : ℝ)
                    + (x - (⌈maxPlayed plays k⌉₊ : ℝ)))) :=
                mul_nonneg hw0 (hmin0.trans hD_gain)
              push_cast at hih ⊢
              linarith
  -- Evaluate `hpot` at `k = K` and upper-bound `Φ K`!
  have hK := hpot K le_rfl
  have hD_le : ((D ∩ Finset.range ⌈maxPlayed plays K⌉₊).card : ℝ) ≤ (D.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hlast_le : (lastPlayed plays K).getD 0 ≤ (⌈maxPlayed plays K⌉₊ : ℝ) := by
    have h1 : (lastPlayed plays K).getD 0 ≤ maxPlayed plays K := by
      cases hl : lastPlayed plays K with
      | none => simp [maxPlayed_nonneg]
      | some z =>
        obtain ⟨_, hpz⟩ := lastPlayed_some hl
        simp only [Option.getD_some]
        exact le_maxPlayed hpz (by omega)
    exact h1.trans (Nat.le_ceil _)
  have hig_nn : 0 ≤ inGap K := by dsimp only [inGap]; split_ifs <;> norm_num
  have hdisc_le : discBefore K ≤ ∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ) := by
    dsimp only [discBefore]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le K 1))
      fun _ _ _ => Nat.cast_nonneg _
  have hif_le : (if (lastPlayed plays K).isSome then w * (1 + s) else 0) ≤ w * 2 := by
    split_ifs <;> nlinarith
  dsimp only [Φ] at hK
  have hΦ_le : Φ K ≤ w * (D.card : ℝ) + wM * (missedBefore plays K : ℝ)
      + wD * (∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ)) := by
    dsimp only [Φ]
    have h1 : w * (((D ∩ Finset.range ⌈maxPlayed plays K⌉₊).card : ℝ)
          + ((lastPlayed plays K).getD 0 - (⌈maxPlayed plays K⌉₊ : ℝ)) - s * inGap K)
        ≤ w * (D.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hw0
    have h2 : wD * discBefore K
        ≤ wD * (∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ)) :=
      mul_le_mul_of_nonneg_left hdisc_le c.discontinuities.coe_nonneg
    linarith
  linarith

/-! ### `Fin q → Bool` measurability + Tonelli bound on expected delivered frames -/

/-- Expected delivered-frame upper bound on a fixed draw `d₁` when integrating over
the independent packet-drop sequence `b ~ dropSeqLaw p`. -/
private theorem lintegral_playedFramesCard_withDrops_le [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ : Draw H R} (hd₁ : d₁.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (_hSm : ∀ r k, MeasurableSet (S r k)) (_hGm : ∀ r k, Measurable (G r k))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {T : Time} (_hT : d₁.captureAt f 0 < T)
    (hae_ok : ∀ᵐ b ∂(dropSeqLaw (f.lossProbability m.sender (m.host r))),
      (∀ r' k, σ.plays (drawWorld m f hex (d₁.withDrops m.sender (m.host r) b)
          (hd₁.withDrops m.sender (m.host r) b)) lookahead r' k
        = playsSG S G (d₁.withDrops m.sender (m.host r) b) r' k)
      ∧ σ.WithinBudget (drawWorld m f hex (d₁.withDrops m.sender (m.host r) b)
          (hd₁.withDrops m.sender (m.host r) b)) lookahead m.messages m.frames) :
    let s := m.sender
    let h := m.host r
    let p := f.lossProbability s h
    ∫⁻ b, playedFramesCardSG S G r (fun d => outSampleFromM m f d r T) (d₁.withDrops s h b)
        ∂(dropSeqLaw p)
      ≤ ENNReal.ofReal ((1 - p) * (⌈T - d₁.captureAt f 0⌉₊ : ℝ) * (m.frames : ℝ)) := by
  classical
  set s := m.sender
  set h := m.host r
  set p := f.lossProbability s h
  have hp0 : 0 ≤ p := f.lossProbability_nonneg s h
  have hp1 : p ≤ 1 := (f.lossProbability_lt_one s h).le
  set μb : Measure (ℕ → Bool) := dropSeqLaw p
  have hμb_prob : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
  set t_cut := d₁.captureAt f 0
  set K := outSampleFromM m f d₁ r T
  -- Note `d₁.withDrops s h b` has the exact same `captureAt`, `outAt`, `source`, `speaker`,
  -- `clock`, `reach` for every `b`!
  let wOf : (ℕ → Bool) → World H R := fun b =>
    drawWorld m f hex (d₁.withDrops s h b) (hd₁.withDrops s h b)
  -- For each `q : ℕ`, define `a q b` = frame count of `q`-th message on `(s, h)` if sent in
  -- `[t_cut, T)`.
  let a : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun q b =>
    match nthSentOn σ (wOf b) lookahead s h q with
    | some rec => if t_cut ≤ rec.time ∧ rec.time < T then (rec.frames : ℝ≥0∞) else 0
    | none => 0
  -- Key Fact 1: `a q b` depends ONLY on `fun i : Fin q => b i`, so it is automatically measurable
  -- AND independent of `b q`!
  have ha_prefix : ∀ (q : ℕ) (b₁ b₂ : ℕ → Bool),
      (∀ i < q, b₁ i = b₂ i) → a q b₁ = a q b₂ := by
    intro q b₁ b₂ hpre
    dsimp only [a]
    have hnth : nthSentOn σ (wOf b₁) lookahead s h q = nthSentOn σ (wOf b₂) lookahead s h q := by
      refine nthSentOn_eq_of_deliver_prefix σ (wOf b₁) (wOf b₂) lookahead s h q
        ?_ ?_ ?_ rfl rfl rfl ?_ ?_
      · -- `source` identical (`withDrops` does not change `source`!)
        rfl
      · rfl
      · rfl
      · intro i j t q' hc
        show (d₁.withDrops s h b₁).delivery f i j t q' = (d₁.withDrops s h b₂).delivery f i j t q'
        unfold Draw.delivery Draw.lost Draw.observed Draw.reaches Draw.arrivesAtRx Draw.released
          Draw.channelTime Draw.leaves Draw.txJitter Draw.rxJitter Draw.jitter Draw.withDrops
        dsimp only
        rcases hc with hi | hj | hlt
        · simp [hi]
        · simp [hj]
        · by_cases hij : i = s ∧ j = h
          · simp [hij, hpre q' hlt]
          · simp [hij]
      · intro i j t q'
        rfl
    rw [hnth]
  have ha_meas : ∀ q, Measurable (a q) := fun q =>
    (measurable_and_lintegral_prefix_false hp0 hp1 q (a q) (ha_prefix q)).1
  have ha_indep : ∀ q : ℕ,
      ∫⁻ b, (if b q = false then a q b else 0) ∂μb
        = ENNReal.ofReal (1 - p) * ∫⁻ b, a q b ∂μb := fun q =>
    (measurable_and_lintegral_prefix_false hp0 hp1 q (a q) (ha_prefix q)).2
  -- Key Fact 3: For a.e. `b`, `playedFramesCardSG ≤ ∑' q, (if b q = false then a q b else 0)`
  -- AND `∑' q, a q b ≤ ENNReal.ofReal (⌈T - t_cut⌉₊ * m.frames)`!
  have hae_bd : ∀ᵐ b ∂μb,
      playedFramesCardSG S G r (fun d => outSampleFromM m f d r T) (d₁.withDrops s h b)
        ≤ ∑' q : ℕ, (if b q = false then a q b else 0) := by
    filter_upwards [hae_ok] with b ⟨hplays_b, _⟩
    set d := d₁.withDrops s h b
    set w := wOf b
    have hK_eq : outSampleFromM m f d r T = K := rfl
    rw [playedFramesCardSG, hK_eq]
    -- Find a single step `N_st` that covers all played samples `k < K`!
    let activeK : Finset ℕ := (Finset.range K).filter fun k => (σ.plays w lookahead r k).isSome
    have hstep_each : ∀ k ∈ activeK, ∃ n : ℕ,
        (∀ i < n, σ.eventTime w lookahead i < T)
        ∧ ∀ x, σ.plays w lookahead r k = some x →
            ∀ m' : ℕ, |(m' : ℝ) - x| < 1 → m' ∈ (σ.states w lookahead n).held h := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk.2
      obtain ⟨blk, step, hkb, hasked_le, hearly, hheld⟩ :=
        exists_asked_of_plays_some σ w lookahead hx
      have hout_lt_T : (w.speaker r).out k < T :=
        outAt_lt_of_lt_outSampleFromM (hd₁.withDrops s h b) r T hk.1
      have hout_gt : (w.speaker r).asked blk < (w.speaker r).out k := by
        by_contra hle
        have hnone := σ.plays_eq_none_of_out_le w lookahead hkb (not_lt.mp hle)
        rw [hx] at hnone; exact absurd hnone (by simp)
      refine ⟨step, fun i hi => ?_, fun x' hx' m' hm' => ?_⟩
      · have hm := σ.eventTime_mono w lookahead hi.le
        have hst : σ.eventTime w lookahead step = (w.speaker r).asked blk := by
          unfold Solution.eventTime; rw [hearly]; rfl
        linarith
      · rw [hx, Option.some.injEq] at hx'; subst hx'
        have hp := σ.plays_of_asked_step_of_lt w lookahead hasked_le hearly hkb hout_gt
        rw [hx, hheld] at hp
        unfold playable at hp; simp only at hp
        split_ifs at hp with hok
        have hla : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by exact_mod_cast lookahead.pos
        exact hok.2 m' (lt_of_lt_of_le hm' hla)
    -- Take `N_max := max` of all these `step` indices over `k ∈ activeK`!
    choose stepOf hstepOf using hstep_each
    let N_max : ℕ := activeK.attach.sup fun p => stepOf p.1 p.2
    have hN_lt : ∀ i < N_max, σ.eventTime w lookahead i < T := by
      intro i hi
      by_cases hne : activeK.attach.Nonempty
      · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup activeK.attach hne fun p => stepOf p.1 p.2
        change N_max = stepOf p.1 p.2 at hp
        rw [hp] at hi
        exact (hstepOf p.1 p.2).1 i hi
      · dsimp only [N_max] at hi
        rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hi
        simp at hi
    have hsub_held : playedFramesSG S G r K d ⊆ (σ.states w lookahead N_max).held h := by
      intro n hn
      unfold playedFramesSG at hn
      rw [Finset.mem_biUnion] at hn
      obtain ⟨k, hk, hnk⟩ := hn
      rw [Finset.mem_range] at hk
      by_cases hSk : d ∈ S r k
      · rw [ite_eq_left hSk, Finset.mem_Icc] at hnk
        have hplay_k : σ.plays w lookahead r k = some (G r k d) := by
          rw [hplays_b r k]; unfold playsSG; rw [ite_eq_left hSk]
        have hkA : k ∈ activeK := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simp [hplay_k]⟩
        have hG0 : 0 ≤ G r k d := σ.nonneg_of_plays w lookahead hplay_k
        have hfl := Nat.floor_le hG0
        have hlt1 := Nat.lt_floor_add_one (G r k d)
        have hcl_lt := Nat.ceil_lt_add_one hG0
        have hcl_ge := Nat.le_ceil (G r k d)
        have hdist : |(n : ℝ) - G r k d| < 1 := by
          have hn_ge : (⌊G r k d⌋₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk.1
          have hn_le : (n : ℝ) ≤ (⌈G r k d⌉₊ : ℝ) := by exact_mod_cast hnk.2
          rw [abs_lt]; constructor <;> linarith
        have hmem_step := (hstepOf k hkA).2 (G r k d) hplay_k n hdist
        have hle_N : stepOf k hkA ≤ N_max :=
          Finset.le_sup (f := fun p : {x // x ∈ activeK} => stepOf p.1 p.2)
            (Finset.mem_attach activeK ⟨k, hkA⟩)
        exact σ.held_mono w lookahead h hle_N hmem_step
      · rw [ite_eq_right hSk] at hnk; exact absurd hnk (Finset.notMem_empty _)
    have hcard_le_real := (show ((playedFramesSG S G r K d).card : ℝ)
        ≤ (((σ.states w lookahead N_max).held h).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub_held).trans
      (card_held_le_sum_delivered_frames hex
        (hd₁.withDrops s h b) σ lookahead hframes hr N_max hN_lt)
    have hcard_enn : ((playedFramesSG S G r K d).card : ℝ≥0∞)
        ≤ ∑ q ∈ Finset.range ((σ.states w lookahead N_max).sentCount s h),
            if b q = false then a q b else 0 := by
      rw [← ENNReal.ofReal_natCast]
      refine (ENNReal.ofReal_le_ofReal hcard_le_real).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun q _ => by split <;> [split_ifs <;> positivity;
        exact le_rfl]]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqlt : q < (σ.states w lookahead N_max).sentCount s h := Finset.mem_range.mp hq
      -- Show `nthSentOn σ w lookahead s h q` equals the `q`-th element of `sent.filter` at `N_max`!
      have hnth_eq : nthSentOn σ w lookahead s h q
          = ((σ.states w lookahead N_max).sent.filter fun x => x.origin = s
            ∧ x.destination = h)[q]? := by
        unfold nthSentOn
        have hex_q : ∃ n, q < (σ.states w lookahead n).sentCount s h := ⟨N_max, hqlt⟩
        rw [dite_eq_left hex_q]
        have hfind_le : Nat.find hex_q ≤ N_max := Nat.find_min' hex_q hqlt
        have hpref : ∀ a b, a
          ≤ b → (σ.states w lookahead a).sent <+: (σ.states w lookahead b).sent := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => exact List.prefix_rfl
          | succ b _ ih => exact ih.trans (sent_prefix_step σ w lookahead _)
        have hfp := (hpref (Nat.find hex_q) N_max hfind_le).filter fun x => x.origin = s
          ∧ x.destination = h
        obtain ⟨rest, hrest⟩ := hfp
        have hlen_find : ((σ.states w lookahead (Nat.find hex_q)).sent.filter
            fun x => x.origin = s ∧ x.destination = h).length > q := by
          rw [length_sent_filter_eq_sentCount]; exact Nat.find_spec hex_q
        rw [← hrest, List.getElem?_append_left hlen_find]
      dsimp only [a]
      rw [hnth_eq]
      cases ((σ.states w lookahead N_max).sent.filter fun x => x.origin = s
        ∧ x.destination = h)[q]? with
      | none => simp
      | some rec =>
        dsimp only
        have hdb : d.dropped s h q = b q := by simp [d, Draw.withDrops]
        have hcap_eq : d.captureAt f 0 = t_cut := rfl
        rw [hdb, hcap_eq]
        by_cases hbq : b q = false
        · rw [ite_eq_left hbq]
          by_cases hc : t_cut ≤ rec.time ∧ rec.time < T
          · rw [ite_eq_left ⟨hc.1, hc.2, hbq⟩, ite_eq_left hc, ENNReal.ofReal_natCast]
          · rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.1⟩), ite_eq_right hc, ENNReal.ofReal_zero]
        · rw [ite_eq_right hbq, ite_eq_right (fun h' => hbq h'.2.2), ENNReal.ofReal_zero]
    exact hcard_enn.trans (sum_le_tsum _)
  -- Key Fact 4: For a.e. `b`, `∑' q, a q b ≤ ENNReal.ofReal (⌈T - t_cut⌉₊ * m.frames)` by
  -- `WithinBudget`!
  have hae_bud : ∀ᵐ b ∂μb,
      ∑' q : ℕ, a q b ≤ ENNReal.ofReal ((⌈T - t_cut⌉₊ : ℝ) * (m.frames : ℝ)) := by
    filter_upwards [hae_ok] with b ⟨_, hbud_b⟩
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun Q => ?_
    set w := wOf b
    -- Find a single step `N_Q` covering every `q < Q` with `nthSentOn = some _`.
    let activeQ : Finset ℕ :=
      (Finset.range Q).filter fun q => ∃ n, q < (σ.states w lookahead n).sentCount s h
    let N_Q : ℕ := activeQ.sup fun q =>
      if hex : ∃ n, q < (σ.states w lookahead n).sentCount s h then Nat.find hex else 0
    have hsum_le_st : ∑ q ∈ Finset.range Q, a q b
        ≤ (((((σ.states w lookahead N_Q).sent.filter fun x =>
            x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time
              ∧ x.time < T).map Sent.frames).sum : ℕ) : ℝ≥0∞) := by
      -- Map each `q ∈ Finset.range Q` with `a q b ≠ 0` injectively to indices of `sent.filter`.
      let L := (σ.states w lookahead N_Q).sent.filter fun x => x.origin = s ∧ x.destination = h
      have hterm : ∀ q ∈ Finset.range Q, a q b
          ≤ match L[q]? with
            | some rec => if t_cut ≤ rec.time ∧ rec.time < T then (rec.frames : ℝ≥0∞) else 0
            | none => 0 := by
        intro q hq
        dsimp only [a]
        unfold nthSentOn
        by_cases hex : ∃ n, q < (σ.states w lookahead n).sentCount s h
        · rw [dite_eq_left hex]
          have hqA : q ∈ activeQ := Finset.mem_filter.mpr ⟨hq, hex⟩
          have hle_N : Nat.find hex ≤ N_Q := by
            have h1 := Finset.le_sup (f := fun q' =>
              if h' : ∃ n, q' < (σ.states w lookahead n).sentCount s h then Nat.find h' else 0) hqA
            rwa [dite_eq_left hex] at h1
          have hpref : ∀ a b, a
            ≤ b → (σ.states w lookahead a).sent <+: (σ.states w lookahead b).sent := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => exact List.prefix_rfl
            | succ b _ ih => exact ih.trans (sent_prefix_step σ w lookahead _)
          obtain ⟨rest, hrest⟩ := (hpref (Nat.find hex) N_Q hle_N).filter fun x =>
            x.origin = s ∧ x.destination = h
          have hlen_find : ((σ.states w lookahead (Nat.find hex)).sent.filter
              fun x => x.origin = s ∧ x.destination = h).length > q := by
            rw [length_sent_filter_eq_sentCount]; exact Nat.find_spec hex
          have heqL : ((σ.states w lookahead (Nat.find hex)).sent.filter
              fun x => x.origin = s ∧ x.destination = h)[q]? = L[q]? := by
            dsimp only [L]; rw [← hrest, List.getElem?_append_left hlen_find]
          rw [heqL]
        · rw [dite_eq_right hex]; exact zero_le
      refine (Finset.sum_le_sum hterm).trans ?_
      -- Bound the sum over `q < Q` by the sum over `q < L.length`, which equals the filtered list
      -- sum!
      have hsub_L : ∑ q ∈ Finset.range Q,
            (match L[q]? with
             | some rec => if t_cut ≤ rec.time ∧ rec.time < T then (rec.frames : ℝ≥0∞) else 0
             | none => 0)
          ≤ ∑ q ∈ Finset.range L.length,
            (match L[q]? with
             | some rec => if t_cut ≤ rec.time ∧ rec.time < T then (rec.frames : ℝ≥0∞) else 0
             | none => 0) := by
        rcases le_total Q L.length with hQL | hLQ
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono hQL)
        · rw [← Finset.sum_subset (Finset.range_mono hLQ)]
          intro q _ hnot
          have hge : L.length ≤ q := not_lt.mp (by simpa using hnot)
          rw [List.getElem?_eq_none hge]
      refine hsub_L.trans_eq ?_
      -- Induction on any list `l : List (Sent H)`:
      have hlist_sum : ∀ l : List (Sent H),
          ∑ q ∈ Finset.range l.length,
            (match l[q]? with
             | some rec => if t_cut ≤ rec.time ∧ rec.time < T then (rec.frames : ℝ≥0∞) else 0
             | none => 0)
          = (((l.filter fun x => t_cut ≤ x.time ∧ x.time < T).map Sent.frames).sum : ℝ≥0∞) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, Finset.sum_range_succ']
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ih, List.filter_cons]
          by_cases hc : t_cut ≤ x.time ∧ x.time < T
          · simp [hc, add_comm]
          · simp [hc]
      have hfilt_and : L.filter (fun x => t_cut ≤ x.time ∧ x.time < T)
          = (σ.states w lookahead N_Q).sent.filter fun x =>
              x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time ∧ x.time < T := by
        dsimp only [L]
        rw [List.filter_filter]
        congr 1; funext x
        by_cases h1 : x.origin = s <;> by_cases h2 : x.destination = h <;>
          by_cases h3 : t_cut ≤ x.time <;> by_cases h4 : x.time < T <;>
          simp [h1, h2, h3, h4]
      rw [hlist_sum L, hfilt_and]
    refine hsum_le_st.trans ?_
    -- Partition `[t_cut, T)` into `M := ⌈T - t_cut⌉₊` unit intervals `[t_cut + j, t_cut + j + 1)`!
    set M := ⌈T - t_cut⌉₊
    have hM_ge : T ≤ t_cut + (M : ℝ) := by linarith [Nat.le_ceil (T - t_cut)]
    have hpart_list : ∀ (l : List (Sent H)) (K_m : ℕ),
        ((l.filter fun x => x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time
          ∧ x.time < t_cut + (K_m : ℝ)).map Sent.frames).sum
          ≤ ∑ j ∈ Finset.range K_m,
            ((l.filter fun x => x.origin = s ∧ x.destination = h
              ∧ t_cut + (j : ℝ) ≤ x.time ∧ x.time < t_cut + (j : ℝ) + 1).map Sent.frames).sum := by
      intro l K_m
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hc : x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time ∧ x.time < t_cut + (K_m : ℝ)
        · rw [decide_eq_true hc]; simp only [ite_true, List.map_cons, List.sum_cons]
          set j₀ := ⌊x.time - t_cut⌋₊
          have hj₀_lt : j₀ < K_m :=
            (Nat.floor_lt (by linarith [hc.2.2.1])).mpr (by linarith [hc.2.2.2])
          have hj₀_mem : j₀ ∈ Finset.range K_m := Finset.mem_range.mpr hj₀_lt
          have hxj₀ : x.origin = s ∧ x.destination = h
              ∧ t_cut + (j₀ : ℝ) ≤ x.time ∧ x.time < t_cut + (j₀ : ℝ) + 1 :=
            ⟨hc.1, hc.2.1, by linarith [Nat.floor_le (by linarith [hc.2.2.1] : 0 ≤ x.time - t_cut)],
              by linarith [Nat.lt_floor_add_one (x.time - t_cut)]⟩
          have hstep_sum : x.frames
                + ∑ j ∈ Finset.range K_m,
                    ((xs.filter fun y => y.origin = s ∧ y.destination = h
                      ∧ t_cut + (j : ℝ) ≤ y.time
                        ∧ y.time < t_cut + (j : ℝ) + 1).map Sent.frames).sum
              ≤ ∑ j ∈ Finset.range K_m,
                  (((if decide (x.origin = s ∧ x.destination = h
                        ∧ t_cut + (j : ℝ) ≤ x.time ∧ x.time < t_cut + (j : ℝ) + 1) = true
                      then x :: xs.filter fun y => y.origin = s ∧ y.destination = h
                        ∧ t_cut + (j : ℝ) ≤ y.time ∧ y.time < t_cut + (j : ℝ) + 1
                      else xs.filter fun y => y.origin = s ∧ y.destination = h
                        ∧ t_cut + (j : ℝ) ≤ y.time
                          ∧ y.time < t_cut + (j : ℝ) + 1).map Sent.frames).sum) := by
            rw [← Finset.add_sum_erase _ _ hj₀_mem, ← Finset.add_sum_erase _ _ hj₀_mem]
            rw [decide_eq_true hxj₀]; simp only [ite_true, List.map_cons, List.sum_cons, add_assoc]
            refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · simp only [List.map_cons, List.sum_cons]; omega
            · exact le_rfl
          exact (Nat.add_le_add_left ih x.frames).trans hstep_sum
        · rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ite_false]
          refine ih.trans (Finset.sum_le_sum fun j _ => ?_)
          split_ifs
          · simp only [List.map_cons, List.sum_cons]; omega
          · exact le_rfl
    have hmono_T : (((σ.states w lookahead N_Q).sent.filter fun x =>
            x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time ∧ x.time < T).map Sent.frames).sum
        ≤ (((σ.states w lookahead N_Q).sent.filter fun x =>
            x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time
              ∧ x.time < t_cut + (M : ℝ)).map Sent.frames).sum := by
      have hgen : ∀ l : List (Sent H),
          ((l.filter fun x => x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time
            ∧ x.time < T).map Sent.frames).sum
          ≤ ((l.filter fun x => x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time
            ∧ x.time < t_cut + (M : ℝ)).map Sent.frames).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases h1 : x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time ∧ x.time < T
          · have h2 : x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time
            ∧ x.time < t_cut + (M : ℝ) :=
              ⟨h1.1, h1.2.1, h1.2.2.1, lt_of_lt_of_le h1.2.2.2 hM_ge⟩
            rw [decide_eq_true h1, decide_eq_true h2]
            simp only [ite_true, List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left ih _
          · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ite_false]
            split_ifs
            · simp only [List.map_cons, List.sum_cons]; omega
            · exact ih
      exact hgen _
    have hbud_sum : ∑ j ∈ Finset.range M,
          (((σ.states w lookahead N_Q).sent.filter fun x => x.origin = s ∧ x.destination = h
            ∧ t_cut + (j : ℝ) ≤ x.time ∧ x.time < t_cut + (j : ℝ) + 1).map Sent.frames).sum
        ≤ M * m.frames := by
      calc _ ≤ ∑ _ ∈ Finset.range M, m.frames :=
            Finset.sum_le_sum fun j _ => (hbud_b N_Q s h (t_cut + (j : ℝ))).2
        _ = M * m.frames := by simp
    have hnat : (((σ.states w lookahead N_Q).sent.filter fun x =>
            x.origin = s ∧ x.destination = h ∧ t_cut ≤ x.time ∧ x.time < T).map Sent.frames).sum
        ≤ M * m.frames := hmono_T.trans ((hpart_list _ M).trans hbud_sum)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ← Nat.cast_mul]
    exact_mod_cast hnat
  -- Combine Facts 2, 3, 4 via Tonelli (`lintegral_tsum`)!
  calc ∫⁻ b, playedFramesCardSG S G r (fun d => outSampleFromM m f d r T) (d₁.withDrops s h b) ∂μb
      ≤ ∫⁻ b, ∑' q : ℕ, (if b q = false then a q b else 0) ∂μb := lintegral_mono_ae hae_bd
    _ = ∑' q : ℕ, ∫⁻ b, (if b q = false then a q b else 0) ∂μb :=
        lintegral_tsum fun q => (Measurable.ite
          (measurableSet_eq_fun (measurable_pi_apply q) measurable_const)
          (ha_meas q) measurable_const).aemeasurable
    _ = ∑' q : ℕ, ENNReal.ofReal (1 - p) * ∫⁻ b, a q b ∂μb := by simp_rw [ha_indep]
    _ = ENNReal.ofReal (1 - p) * ∑' q : ℕ, ∫⁻ b, a q b ∂μb := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 - p) * ∫⁻ b, ∑' q : ℕ, a q b ∂μb := by
        rw [lintegral_tsum fun q => (ha_meas q).aemeasurable]
    _ ≤ ENNReal.ofReal (1 - p) * ∫⁻ _, ENNReal.ofReal ((⌈T - t_cut⌉₊ : ℝ) * (m.frames : ℝ)) ∂μb :=
        mul_le_mul_right (lintegral_mono_ae hae_bud) _
    _ = ENNReal.ofReal ((1 - p) * (⌈T - t_cut⌉₊ : ℝ) * (m.frames : ℝ)) := by
        rw [lintegral_const, measure_univ, mul_one,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), mul_assoc]

/-- Per-speaker unconditional capacity-overload missed-sample rate floor:
`max 0 ((1 - u) * m.rate * exp (-κ) - (1 - p) * m.frames)` for remote speakers, `0` for local. -/
def lossCapacityRate [DecidableEq H] (m : Told H R) (f : Member m) (u : ℝ) (r : Fin R) : ℝ :=
  if m.host r = m.sender then 0
  else max 0 ((1 - u) * m.rate * Real.exp (-m.clockTolerance)
    - (1 - f.lossProbability m.sender (m.host r)) * (m.frames : ℝ))

/-- Speaker-averaged unconditional capacity-overload loss floor (valid for every
`c : Weights` and `u ∈ [0, 1)`, even when `c.latency = c.tracking = 0`). -/
def lossCapacityFloor [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (u : ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (capMissedWeight c u * lossCapacityRate m f u r)

/-- **Unconditional capacity-overload packet-loss lower bound across all speakers:**
for every `f : Member m`, every compared solution `τ`, arbitrary `c : Weights`
(even `c.latency = c.tracking = 0`), and every `u ∈ [0, 1)`,
`lossCapacityFloor m f c u ≤ τ.leastExpectedCost P world lookahead c`. -/
theorem Compared.loss_capacity_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    lossCapacityFloor m f c u ≤ τ.leastExpectedCost P world lookahead c := by
  classical
  obtain ⟨D, hD, hB⟩ := hW
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_compared hτ hex
  obtain ⟨Nb, hNbm, hNb0, hNb_ok⟩ := exists_measurableNull_of_almostSurely hex hτ.withinBudget
  let N_all : Set (Draw H R) := N ∪ Nb
  have hNall_m : MeasurableSet N_all := hNm.union hNbm
  have hNall_0 : P (D ⁻¹' N_all) = 0 := measure_union_null (hN0 Ω P D hD) (hNb0 Ω P D hD)
  have hNall_ae : ∀ᵐ ω ∂P, D ω ∉ N_all := by
    rw [ae_iff]
    have hset : {ω | ¬ D ω ∉ N_all} = D ⁻¹' N_all := by ext ω; simp
    rw [hset]; exact hNall_0
  set w := capMissedWeight c u
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set rate_hi := m.rate * Real.exp m.clockTolerance
  set t0 := allStartMax m f hR
  have hw0 : 0 ≤ w := capMissedWeight_nonneg c hu1
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  let T : ℕ → ℝ := fun n => t0 + (n : ℝ) + 2
  have hT_pos : ∀ n, 1 < T n := fun n => by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hT_tendsto : Tendsto T atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) ≤ T n := fun n => by dsimp only [T]; linarith
    exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  set M_bd : ℝ := w * (1 - u) * (1 + rate_hi * (1 + t0)) + 1
  have hM_nn : 0 ≤ M_bd := by
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
    have hrhi : 0 ≤ rate_hi := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
    dsimp only [M_bd]
    exact add_nonneg (mul_nonneg (mul_nonneg hw0 h1u)
      (add_nonneg zero_le_one (mul_nonneg hrhi (add_nonneg zero_le_one ht0_nn)))) zero_le_one
  -- Speaker-averaged observable combining all speakers at the exact same horizon `T n`!
  let obsR : Fin R → ℕ → Draw H R → ℝ≥0∞ := fun r n d =>
    if m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0 then 0
    else min (ENNReal.ofReal (M_bd * T n))
      (ENNReal.ofReal (w * max ((1 - u) * (outSampleFromM m f d r (T n) : ℝ)
        - ((playedFramesSG S G r (outSampleFromM m f d r (T n)) d).card : ℝ) - 2) 0))
  have hobsR_meas : ∀ r n, Measurable (obsR r n) := fun r n => by
    dsimp only [obsR]
    split_ifs
    · exact measurable_const
    · have hK := measurable_outSampleFromM f r (t := fun _ => T n) measurable_const
      have hK_r : Measurable fun d : Draw H R => (outSampleFromM m f d r (T n) : ℝ) :=
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hK
      have hcard_r : Measurable fun d : Draw H R =>
          ((playedFramesSG S G r (outSampleFromM m f d r (T n)) d).card : ℝ) := by
        have h1 := measurable_playedFramesCardSG hSm hGm r hK
        have heq : (fun d : Draw H R =>
          ((playedFramesSG S G r (outSampleFromM m f d r (T n)) d).card : ℝ))
            = fun d => (playedFramesCardSG S G r (fun d' =>
              outSampleFromM m f d' r (T n)) d).toReal :=
          funext fun d => by simp [playedFramesCardSG]
        rw [heq]; exact ENNReal.measurable_toReal.comp h1
      exact measurable_const.min (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((((measurable_const.mul hK_r).sub hcard_r).sub measurable_const).max
          measurable_const)))
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, obsR r n (D ω)) / ENNReal.ofReal (T n)
  have hobs_bd : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := fun n ω => by
    dsimp only [obs]
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hM_nn]
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, obsR r n (D ω)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (M_bd * T n) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => by
            dsimp only [obsR]; split_ifs; exact zero_le; exact min_le_left _ _) _
      _ = ENNReal.ofReal (M_bd * T n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  -- Pointwise a.s. `limsup_n obs n ω ≤ τ.cost (world ω) lookahead c`:
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (τ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n) := by
    filter_upwards [hD.ae_regular, hNall_ae] with ω hd hnot
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs (fun hN => hnot (Or.inl hN))
    let wld := world ω
    let plays := τ.plays wld lookahead
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.missed : ℝ≥0∞) * wld.accruedOutputs (fun r' k => (missedAt (plays r') k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞)
            * wld.accruedOutputs (fun r' k => (discontinuityAt (plays r') k : ℝ≥0∞)) t
    have hpt : ∀ n, obs n ω ≤ costNum (T n) / ENNReal.ofReal (T n) := fun n => by
      dsimp only [obs, costNum]
      refine ENNReal.div_le_div_right ?_ _
      have hper : ∀ r : Fin R, obsR r n (D ω)
          ≤ (c.missed : ℝ≥0∞) * (∑' k,
            if (wld.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞)
                * (∑' k, if (wld.speaker r).out k
                  < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) := by
        intro r
        dsimp only [obsR]
        split_ifs
        · exact zero_le
        · refine (min_le_right _ _).trans ?_
          set K := outSampleFromM m f (D ω) r (T n)
          have hplays_r : ∀ k, plays r k = playsSG S G (D ω) r k := fun k => by
            dsimp only [plays, wld]; rw [hw_eq]; exact hok.1 r k
          have hpos_r : ∀ k < K, ∀ x, plays r k = some x → 0 ≤ x := fun k _ x hx =>
            τ.nonneg_of_plays wld lookahead hx
          have hD_r : ∀ k < K, ∀ x, plays r k = some x →
              ∀ m' : ℕ, |(m' : ℝ) - x| < 1 → m' ∈ playedFramesSG S G r K (D ω) := by
            intro k hk x hx m' hm'
            rw [hplays_r k] at hx
            by_cases hSk : D ω ∈ S r k
            · simp only [playsSG, hSk, ite_true, Option.some.injEq] at hx
              subst hx
              exact mem_playedFramesSG_of_dist_lt_one hk hSk
                (hpos_r k hk _ (by rw [hplays_r k]; simp [playsSG, hSk])) hm'
            · simp [playsSG, hSk] at hx
          have hstep_r : ∀ k, k + 1 < K → ∀ x y, plays r k = some x → plays r (k + 1) = some y →
              x < y → y < x + 2 → x + (1 - u) ≤ y := fun k _ x y hx hy h1 h2 => by
            have hws := hok.2.1 r k x y (by rwa [← hw_eq]) (by rwa [← hw_eq]) h1 h2
            linarith [abs_le.mp hws]
          have hpot := step_potential_le_delivered_add_missed (c := c) hu0 hu1 hpos_r hD_r hstep_r
          have hmax_le : w * max ((1 - u)
            * (K : ℝ) - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0
              ≤ (c.missed : ℝ) * (missedBefore (plays r) K : ℝ)
                + (c.discontinuities : ℝ) * (∑ k ∈ Finset.range K,
                  (discontinuityAt (plays r) k : ℝ)) := by
            rcases le_total ((1 - u)
              * (K : ℝ) - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0 with hle | hge
            · rw [max_eq_right hle, mul_zero]
              exact add_nonneg (mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _))
                (mul_nonneg c.discontinuities.coe_nonneg (Finset.sum_nonneg fun _ _ =>
                  Nat.cast_nonneg _))
            · rw [max_eq_left hge]; exact hpot
          have hmiss_sum : (missedBefore (plays r) K : ℝ≥0∞)
              ≤ ∑' k, if (wld.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
            have hmb : ∀ j, ∑ k ∈ Finset.range j, (missedAt (plays r) k : ℝ≥0∞)
                = (missedBefore (plays r) j : ℝ≥0∞) := by
              intro j; induction j with
              | zero => simp [missedBefore]
              | succ j ih => rw [Finset.sum_range_succ, missedBefore_succ, Nat.cast_add, ih]
            rw [← hmb K]
            calc _ = ∑ k ∈ Finset.range K,
                    (if (wld.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
                  Finset.sum_congr rfl fun k hk => (ite_eq_left (by
                    dsimp only [wld]; rw [hw_eq]
                    exact outAt_lt_of_lt_outSampleFromM hd r (T n) (Finset.mem_range.mp hk))).symm
              _ ≤ _ := sum_le_tsum _
          have hdisc_sum : (∑ k ∈ Finset.range K, (discontinuityAt (plays r) k : ℝ≥0∞))
              ≤ ∑' k, if (wld.speaker r).out k
                < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0 := by
            calc _ = ∑ k ∈ Finset.range K,
                    (if (wld.speaker r).out k
                      < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) :=
                  Finset.sum_congr rfl fun k hk => (ite_eq_left (by
                    dsimp only [wld]; rw [hw_eq]
                    exact outAt_lt_of_lt_outSampleFromM hd r (T n) (Finset.mem_range.mp hk))).symm
              _ ≤ _ := sum_le_tsum _
          refine (ENNReal.ofReal_le_ofReal hmax_le).trans ?_
          rw [ENNReal.ofReal_add (mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _))
            (mul_nonneg c.discontinuities.coe_nonneg (Finset.sum_nonneg fun _ _ =>
              Nat.cast_nonneg _)),
            ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul c.discontinuities.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
          simp_rw [ENNReal.ofReal_natCast]
          exact add_le_add (mul_le_mul_right hmiss_sum _) (mul_le_mul_right hdisc_sum _)
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, obsR r n (D ω)
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ((c.missed : ℝ≥0∞) * (∑' k,
                if (wld.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + (c.discontinuities : ℝ≥0∞)
                  * (∑' k, if (wld.speaker r).out k
                    < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ => hper r) _
        _ = (c.missed : ℝ≥0∞) * wld.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
            + (c.discontinuities : ℝ≥0∞)
                * wld.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (T n) := by
            unfold World.accruedOutputs
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
              mul_left_comm (R : ℝ≥0∞)⁻¹, mul_left_comm (R : ℝ≥0∞)⁻¹]
    have hpart : ∀ t, costNum t
        ≤ (world ω).accruedCost (τ.plays (world ω) lookahead) c t := fun t => by
      dsimp only [costNum, wld, plays]
      unfold World.accruedCost
      exact add_le_add (le_add_left le_rfl) le_rfl
    exact fun n => (hpt n).trans (ENNReal.div_le_div_right (hpart _) _)
  -- Per-speaker expectation bound at each `n`:
  let lhsR : Fin R → ℕ → ℝ≥0∞ := fun r n =>
    if m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0 then 0
    else ENNReal.ofReal ((w * (1 - u) * (ρ_lo * (T n - t0) - 1)) / T n)
  let penR : Fin R → ℕ → ℝ≥0∞ := fun r n =>
    if m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0 then 0
    else ENNReal.ofReal ((w * ((1 - f.lossProbability m.sender (m.host r))
      * (T n + t0 + 1) * (m.frames : ℝ)) + 2 * w) / T n)
  have hper_int : ∀ r n, lhsR r n
    ≤ (∫⁻ ω, obsR r n (D ω) ∂P) / ENNReal.ofReal (T n) + penR r n := by
    intro r n
    dsimp only [lhsR, penR, obsR]
    by_cases hskip : m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0
    · rw [ite_eq_left hskip, ite_eq_left hskip]; exact zero_le
    · rw [ite_eq_right hskip, ite_eq_right hskip]; simp_rw [ite_eq_right hskip]
      have hloc : m.host r ≠ m.sender := fun h' => hskip (Or.inl h')
      set s := m.sender
      set h := m.host r
      set p := f.lossProbability s h
      have hp0 : 0 ≤ p := f.lossProbability_nonneg s h
      have hp1 : p ≤ 1 := (f.lossProbability_lt_one s h).le
      let μb : Measure (ℕ → Bool) := dropSeqLaw p
      have : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
      have hNprod : (P.prod μb) ({x : Ω × (ℕ → Bool) | (D x.1).withDrops s h x.2 ∈ N_all}) = 0 := by
        have hpre : {x : Ω × (ℕ → Bool) | (D x.1).withDrops s h x.2 ∈ N_all}
            = (fun x : Ω × (ℕ → Bool) => (D x.1).withDrops s h x.2) ⁻¹' N_all := rfl
        have hD'm : AEMeasurable (fun x : Ω × (ℕ
          → Bool) => (D x.1).withDrops s h x.2) (P.prod μb) :=
          (measurable_withDrops s h).comp_aemeasurable
            ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
              measurable_snd.aemeasurable)
        rw [hpre, ← Measure.map_apply_of_aemeasurable hD'm hNall_m, hD.map_withDrops s h,
          Measure.map_apply_of_aemeasurable hm hNall_m, hNall_0]
      have hNfib_ae : ∀ᵐ ω ∂P, ∀ᵐ b ∂μb, (D ω).withDrops s h b ∉ N_all := by
        have hae_prod : ∀ᵐ x ∂(P.prod μb), (D x.1).withDrops s h x.2 ∉ N_all := by
          rw [ae_iff]
          have hset : {x : Ω × (ℕ → Bool) | ¬ (D x.1).withDrops s h x.2 ∉ N_all}
              = {x : Ω × (ℕ → Bool) | (D x.1).withDrops s h x.2 ∈ N_all} := by ext x; simp
          rw [hset]; exact hNprod
        exact Measure.ae_ae_of_ae_prod hae_prod
      have hcard_int : ∫⁻ ω,
        playedFramesCardSG S G r (fun d => outSampleFromM m f d r (T n)) (D ω) ∂P
          ≤ ENNReal.ofReal ((1 - p) * (T n + t0 + 1) * (m.frames : ℝ)) := by
        set fcard : Draw H R → ℝ≥0∞ :=
          playedFramesCardSG S G r (fun d => outSampleFromM m f d r (T n))
        have hfcard_m : Measurable fcard :=
          measurable_playedFramesCardSG hSm hGm r (measurable_outSampleFromM f r measurable_const)
        have hD'm : AEMeasurable (fun x : Ω × (ℕ
          → Bool) => (D x.1).withDrops s h x.2) (P.prod μb) :=
          (measurable_withDrops s h).comp_aemeasurable
            ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
              measurable_snd.aemeasurable)
        have hfub : ∫⁻ ω, fcard (D ω) ∂P = ∫⁻ ω, (∫⁻ b, fcard ((D ω).withDrops s h b) ∂μb) ∂P := by
          rw [← lintegral_map' hfcard_m.aemeasurable hm, ← hD.map_withDrops s h,
            lintegral_map' hfcard_m.aemeasurable hD'm]
          exact lintegral_prod (fun x => fcard ((D x.1).withDrops s h x.2))
            (hfcard_m.comp_aemeasurable hD'm)
        rw [hfub]
        have hae_inner : ∀ᵐ ω ∂P,
            ∫⁻ b, fcard ((D ω).withDrops s h b) ∂μb
              ≤ ENNReal.ofReal ((1 - p) * (T n + t0 + 1) * (m.frames : ℝ)) := by
          filter_upwards [hD.ae_regular, hNall_ae, hNfib_ae] with ω hd hnot hfib
          have hs := hD.shaped ω
          have hoff := (hNok (D ω) hd hs (fun hN => hnot (Or.inl hN))).2.2.2
          have hcap0_abs : |(D ω).captureAt f 0| ≤ t0 := by
            have h0 : (D ω).captureAt f 0 = (D ω).timeOf f m.sender f.captureStart := by
              unfold Draw.captureAt; rw [Nat.cast_zero, zero_div, hd.deviceTime_zero]
            have h1 : |(D ω).captureAt f 0| ≤ capBlock0Max m f := by
              rw [h0]
              have ht := hd.abs_timeOf_le (hoff s) f.captureStart
              unfold capBlock0Max
              have hnn : 0 ≤ Real.exp m.clockTolerance
                  * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
                mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
              linarith
            exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
          have hcap0_lt : (D ω).captureAt f 0 < T n := by
            dsimp only [T]; linarith [le_abs_self ((D ω).captureAt f 0), Nat.cast_nonneg (α := ℝ) n]
          have hfib_ok : ∀ᵐ b ∂μb,
              (∀ r' k, τ.plays (drawWorld m f hex ((D ω).withDrops s h b) (hd.withDrops s h b))
                  lookahead r' k = playsSG S G ((D ω).withDrops s h b) r' k)
              ∧ τ.WithinBudget (drawWorld m f hex ((D ω).withDrops s h b) (hd.withDrops s h b))
                  lookahead m.messages m.frames := by
            filter_upwards [hfib] with b hb
            refine ⟨(hNok _ (hd.withDrops s h b) (hs.withDrops s h b) (fun hN => hb (Or.inl hN))).1,
              hNb_ok _ (hd.withDrops s h b) (hs.withDrops s h b) (fun hNb => hb (Or.inr hNb))⟩
          refine (lintegral_playedFramesCard_withDrops_le hex hd τ lookahead hSm hGm
            hτ.carriesFrames hloc hcap0_lt hfib_ok).trans (ENNReal.ofReal_le_ofReal ?_)
          have hceil_le : (⌈T n - (D ω).captureAt f 0⌉₊ : ℝ) ≤ T n + t0 + 1 := by
            have hlt := Nat.ceil_lt_add_one (show 0 ≤ T n - (D ω).captureAt f 0 by linarith)
            linarith [neg_le_abs ((D ω).captureAt f 0)]
          have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil_le h1p)
            (Nat.cast_nonneg _)
        calc _ ≤ ∫⁻ _, ENNReal.ofReal ((1 - p) * (T n + t0 + 1) * (m.frames : ℝ)) ∂P :=
              lintegral_mono_ae hae_inner
          _ = ENNReal.ofReal ((1 - p) * (T n + t0 + 1) * (m.frames : ℝ)) := by
              rw [lintegral_const, measure_univ, mul_one]
      have hae_pt : ∀ᵐ ω ∂P,
          ENNReal.ofReal (w * (1 - u) * (ρ_lo * (T n - t0) - 1))
            ≤ min (ENNReal.ofReal (M_bd * T n))
                (ENNReal.ofReal (w * max ((1 - u) * (outSampleFromM m f (D ω) r (T n) : ℝ)
                  - ((playedFramesSG S G r (outSampleFromM m f (D ω) r (T n)) (D ω)).card : ℝ)
                    - 2) 0))
              + ENNReal.ofReal w * playedFramesCardSG S G r (fun d =>
                outSampleFromM m f d r (T n)) (D ω)
              + ENNReal.ofReal (2 * w) := by
        filter_upwards [hD.ae_regular, hNall_ae] with ω hd hnot
        have hs := hD.shaped ω
        have hoff := (hNok (D ω) hd hs (fun hN => hnot (Or.inl hN))).2.2.2
        have hout0_abs : |(D ω).outAt f r 0| ≤ t0 :=
          (hd.abs_outAt_zero_le_speakerStartMax r (hoff h)).trans
            ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
              ((le_max_right _ _).trans (le_max_left _ _)))
        set K := outSampleFromM m f (D ω) r (T n)
        have hK_ge : ρ_lo * (T n - t0) - 1 ≤ (K : ℝ) := by
          have hTle : T n ≤ (D ω).outAt f r K := le_outAt_outSampleFromM hd r (T n)
          have hbd := (hd.outAt_bounds r K).2
          have h1 : T n - t0 ≤ (K : ℝ) / ρ_lo := by
            have hdiv : (K : ℝ) / ρ_lo = Real.exp m.clockTolerance * (K : ℝ) / m.rate := by
              dsimp only [ρ_lo]; rw [Real.exp_neg]; field_simp [m.rate_pos.ne']
            linarith [le_abs_self ((D ω).outAt f r 0)]
          have hρpos : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
          have h2 : ρ_lo * (T n - t0) ≤ (K : ℝ) := by
            have := (le_div_iff₀ hρpos).mp h1; linarith
          linarith
        have hrhi_nn : 0 ≤ rate_hi := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
        have hTn_nn : 0 ≤ T n := (zero_lt_one.trans (hT_pos n)).le
        have hK_le : (K : ℝ) ≤ 1 + rate_hi * (T n + t0) := by
          by_cases hK0 : K = 0
          · rw [hK0, Nat.cast_zero]
            have : 0 ≤ rate_hi * (T n + t0) := mul_nonneg hrhi_nn (add_nonneg hTn_nn ht0_nn)
            linarith
          · have hprev := outAt_lt_of_lt_outSampleFromM hd r (T n) (show K - 1 < K by omega)
            have hbd := (hd.outAt_bounds r (K - 1)).1
            have h1 : ((K - 1 : ℕ) : ℝ) / rate_hi ≤ T n + t0 := by
              have hdiv : ((K - 1 : ℕ) : ℝ) / rate_hi
                  = Real.exp (-m.clockTolerance) * ((K - 1 : ℕ) : ℝ) / m.rate := by
                dsimp only [rate_hi]; rw [Real.exp_neg]; field_simp [m.rate_pos.ne']
              linarith [neg_le_abs ((D ω).outAt f r 0)]
            have hrpos : 0 < rate_hi := mul_pos m.rate_pos (Real.exp_pos _)
            have h2 : ((K - 1 : ℕ) : ℝ) ≤ rate_hi * (T n + t0) := by
              have := (div_le_iff₀ hrpos).mp h1; linarith
            have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.pos_of_ne_zero hK0), Nat.cast_one]
            linarith
        have hmin_eq : min (ENNReal.ofReal (M_bd * T n))
              (ENNReal.ofReal (w * max ((1 - u) * (K : ℝ)
                - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0))
            = ENNReal.ofReal (w * max ((1 - u) * (K : ℝ)
                - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0) := by
          refine min_eq_right (ENNReal.ofReal_le_ofReal ?_)
          have hTn1 : 1 < T n := hT_pos n
          have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
          have hmax_bd : max ((1 - u) * (K : ℝ) - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0
              ≤ (1 - u) * (1 + rate_hi * (T n + t0)) := by
            refine max_le ?_ (mul_nonneg h1u (add_nonneg zero_le_one
              (mul_nonneg hrhi_nn (add_nonneg hTn_nn ht0_nn))))
            have hcard0 : (0 : ℝ) ≤ ((playedFramesSG S G r K (D ω)).card : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hprod : w * max ((1 - u) * (K : ℝ) - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0
              ≤ w * (1 - u) * (1 + rate_hi * (T n + t0)) := by
            calc _ ≤ w * ((1 - u) * (1 + rate_hi * (T n + t0))) :=
              mul_le_mul_of_nonneg_left hmax_bd hw0
              _ = _ := by ring
          have hT_scale : 1 + rate_hi * (T n + t0) ≤ (1 + rate_hi * (1 + t0)) * T n := by
            nlinarith [mul_nonneg hrhi_nn ht0_nn]
          dsimp only [M_bd]; nlinarith [mul_nonneg hw0 h1u]
        rw [hmin_eq]
        have hpf : ENNReal.ofReal w * playedFramesCardSG S G r (fun d =>
          outSampleFromM m f d r (T n)) (D ω)
            = ENNReal.ofReal (w * ((playedFramesSG S G r K (D ω)).card : ℝ)) := by
          unfold playedFramesCardSG
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hw0]
        rw [hpf, ← ENNReal.ofReal_add (mul_nonneg hw0 (le_max_right _ _))
          (mul_nonneg hw0 (Nat.cast_nonneg _)),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hw0 (le_max_right _ _))
            (mul_nonneg hw0 (Nat.cast_nonneg _))) (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : w * ((1 - u) * (K : ℝ) - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2)
            ≤ w * max ((1 - u) * (K : ℝ) - ((playedFramesSG S G r K (D ω)).card : ℝ) - 2) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hw0
        have h2 : w * (1 - u) * (ρ_lo * (T n - t0) - 1) ≤ w * (1 - u) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hK_ge (mul_nonneg hw0 (sub_nonneg.mpr hu1.le))
        linarith
      have hobsR_am : AEMeasurable (fun ω => min (ENNReal.ofReal (M_bd * T n))
          (ENNReal.ofReal (w * max ((1 - u) * (outSampleFromM m f (D ω) r (T n) : ℝ)
            - ((playedFramesSG S G r (outSampleFromM m f (D ω) r (T n)) (D ω)).card : ℝ)
              - 2) 0))) P := by
        have h1 := (hobsR_meas r n).comp_aemeasurable hm
        have heq : (fun ω => obsR r n (D ω)) = fun ω => min (ENNReal.ofReal (M_bd * T n))
            (ENNReal.ofReal (w * max ((1 - u) * (outSampleFromM m f (D ω) r (T n) : ℝ)
              - ((playedFramesSG S G r (outSampleFromM m f (D ω) r (T n)) (D ω)).card : ℝ)
                - 2) 0)) :=
          funext fun ω => by dsimp only [obsR]; rw [ite_eq_right hskip]
        rwa [← heq]
      have hstep1 := lintegral_mono_ae hae_pt
      rw [lintegral_const, measure_univ, mul_one,
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_add_left' hobsR_am, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hstep1
      have hstep2 : ENNReal.ofReal (w * (1 - u) * (ρ_lo * (T n - t0) - 1))
          ≤ (∫⁻ ω, min (ENNReal.ofReal (M_bd * T n))
                (ENNReal.ofReal (w * max ((1 - u) * (outSampleFromM m f (D ω) r (T n) : ℝ)
                  - ((playedFramesSG S G r (outSampleFromM m f (D ω) r (T n)) (D ω)).card : ℝ)
                    - 2) 0)) ∂P)
            + ENNReal.ofReal (w * ((1 - p) * (T n + t0 + 1) * (m.frames : ℝ)) + 2 * w) := by
        refine hstep1.trans ?_
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        have hmul := mul_le_mul_right hcard_int (ENNReal.ofReal w)
        rw [← ENNReal.ofReal_mul hw0] at hmul
        refine (add_le_add hmul le_rfl).trans_eq ?_
        rw [← ENNReal.ofReal_add (mul_nonneg hw0 (by
          have := zero_lt_one.trans (hT_pos n); have : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity))
          (by linarith)]
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hdiv := ENNReal.div_le_div_right hstep2 (ENNReal.ofReal (T n))
      rwa [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0,
        ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
  -- Average `hper_int` over `r : Fin R`, pass to `limsup`, apply Reverse Fatou, and cancel!
  have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (c := c) hT_tendsto
    (M := ENNReal.ofReal M_bd) ENNReal.ofReal_ne_top hobs_bd (fun _ _ => le_rfl) hcost_ae
  have hstep_n : ∀ n,
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsR r n
        ≤ (∫⁻ ω, obs n ω ∂P) + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penR r n := by
    intro n
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_int r n
    rw [Finset.sum_add_distrib] at hsum
    have hmul := mul_le_mul_right hsum (R : ℝ≥0∞)⁻¹
    rw [mul_add] at hmul
    refine hmul.trans_eq ?_
    congr 1
    dsimp only [obs]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
      lintegral_finsetSum' Finset.univ (f := fun r ω => obsR r n (D ω))
        (fun r _ => (hobsR_meas r n).comp_aemeasurable hm),
      ← Finset.sum_mul, mul_assoc]
  let lhsLim : Fin R → ℝ≥0∞ := fun r =>
    if m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0 then 0
    else ENNReal.ofReal (w * (1 - u) * ρ_lo)
  let penLim : Fin R → ℝ≥0∞ := fun r =>
    if m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0 then 0
    else ENNReal.ofReal (w * ((1 - f.lossProbability m.sender (m.host r)) * (m.frames : ℝ)))
  have hlim_lhs : Tendsto (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsR r n) atTop
      (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsLim r)) := by
    refine ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun r _ => ?_)
      (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')))
    dsimp only [lhsR, lhsLim]
    split_ifs
    · exact tendsto_const_nhds
    · refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hrew : ∀ n, w * (1 - u) * (ρ_lo * (T n - t0) - 1) / T n
          = w * (1 - u) * ρ_lo - (w * (1 - u) * (ρ_lo * t0 + 1)) / T n := fun n => by
        have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp [hne]; ring
      simp_rw [hrew]
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
  have hlim_pen : Tendsto (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penR r n) atTop
      (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penLim r)) := by
    refine ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun r _ => ?_)
      (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')))
    dsimp only [penR, penLim]
    split_ifs
    · exact tendsto_const_nhds
    · refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hrew : ∀ n, (w * ((1 - f.lossProbability m.sender (m.host r))
            * (T n + t0 + 1) * (m.frames : ℝ)) + 2 * w) / T n
          = w * ((1 - f.lossProbability m.sender (m.host r)) * (m.frames : ℝ))
            + (w * ((1 - f.lossProbability m.sender (m.host r))
                * (t0 + 1) * (m.frames : ℝ)) + 2 * w) / T n := fun n => by
        have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp [hne]; ring
      simp_rw [hrew]
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
  have hlimsup_add : ∀ u₁ u₂ : ℕ → ℝ≥0∞,
      limsup (fun n => u₁ n + u₂ n) atTop ≤ limsup u₁ atTop + limsup u₂ atTop := fun u₁ u₂ => by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
      Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
    refine le_iInf fun n₁ => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun n₂ => ?_
    exact iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
      add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
        (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))
  have hcomb : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsLim r
      ≤ τ.leastExpectedCost P world lookahead c + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penLim r := by
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsLim r
        = limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsR r n) atTop := hlim_lhs.limsup_eq.symm
      _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P) + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penR r n) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hstep_n)
            (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
            (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
      _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
            + limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penR r n) atTop := hlimsup_add _ _
      _ = limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penLim r := by
          rw [hlim_pen.limsup_eq]
      _ ≤ _ := add_le_add hrf le_rfl
  have hpen_fin : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penLim r ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => by dsimp only [penLim]; split_ifs <;> simp)
  rw [← ENNReal.add_le_add_iff_right hpen_fin]
  have hlhs_eq : lossCapacityFloor m f c u + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, penLim r
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, lhsLim r := by
    unfold lossCapacityFloor
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [lhsLim, penLim]
    by_cases hskip : m.host r = m.sender ∨ lossCapacityRate m f u r ≤ 0
    · rw [ite_eq_left hskip, ite_eq_left hskip, add_zero]
      have h0 : w * lossCapacityRate m f u r ≤ 0 := by
        rcases hskip with hloc | hle
        · unfold lossCapacityRate; rw [ite_eq_left hloc, mul_zero]
        · exact mul_nonpos_of_nonneg_of_nonpos hw0 hle
      exact ENNReal.ofReal_eq_zero.mpr h0
    · rw [ite_eq_right hskip, ite_eq_right hskip]
      have hloc : m.host r ≠ m.sender := fun h' => hskip (Or.inl h')
      have hpos_r : 0 < lossCapacityRate m f u r := not_le.mp fun hle => hskip (Or.inr hle)
      unfold lossCapacityRate at hpos_r ⊢
      rw [ite_eq_right hloc] at hpos_r ⊢
      have hΔpos : 0 < (1 - u) * ρ_lo - (1 - f.lossProbability m.sender (m.host r))
        * (m.frames : ℝ) := by
        by_contra hle; push Not at hle
        dsimp only [ρ_lo] at hle
        rw [show (1 - u) * m.rate * Real.exp (-m.clockTolerance)
            = (1 - u) * (m.rate * Real.exp (-m.clockTolerance)) by ring] at hpos_r
        rw [max_eq_left hle] at hpos_r; exact lt_irrefl 0 hpos_r
      rw [show (1 - u) * m.rate * Real.exp (-m.clockTolerance) = (1 - u) * ρ_lo by
          dsimp only [ρ_lo]; ring,
        max_eq_right hΔpos.le,
        ← ENNReal.ofReal_add (mul_nonneg hw0 hΔpos.le)
          (mul_nonneg hw0 (mul_nonneg (sub_nonneg.mpr (f.lossProbability_lt_one _ _).le)
            (Nat.cast_nonneg _)))]
      congr 1; ring
  rw [hlhs_eq]
  exact hcomb

/-- Per-speaker corollary of `Compared.loss_capacity_lower_bound`. -/
theorem Compared.loss_capacity_lower_bound_speaker [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (r : Fin R) :
    (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (capMissedWeight c u * lossCapacityRate m f u r)
      ≤ τ.leastExpectedCost P world lookahead c := by
  refine (mul_le_mul_right ?_ (R : ℝ≥0∞)⁻¹).trans
    (hτ.loss_capacity_lower_bound hW hex hR hu0 hu1)
  exact Finset.single_le_sum (f := fun r' =>
    ENNReal.ofReal (capMissedWeight c u * lossCapacityRate m f u r'))
    (fun _ _ => zero_le) (Finset.mem_univ r)

/-! ## 3. Gauge-invariant shortest feedback cycle `minCycleRtt`, multi-hop causality, and causal
blind-transmission loss floor (`lossBlindCausalFloor`) -/

/-! ### 3A. Shortest-path forward delay and gauge-invariant `minCycleRtt` -/

/-- Minimum one-way forward delay from host `i` to host `j` under split matrix `splitFn`:
`splitFn i j * f.roundTrip i j`. -/
def fwdDelayOf (m : Told H R) (f : Member m) (splitFn : H → H → ℝ) (i j : H) : ℝ :=
  splitFn i j * f.roundTrip i j

/-- Minimum one-way forward delay from host `i` to host `j` in draw `d`. -/
def fwdDelay (m : Told H R) (f : Member m) (d : Draw H R) (i j : H) : ℝ :=
  fwdDelayOf m f d.split i j

/-- Reconstruct a split matrix from an edge-split vector `s : Edge H → ℝ` (setting diagonal
entries to `1 / 2`). On every shaped draw `d`, agrees with `d.split i j` for all `i ≠ j`. -/
def splitFromEdge [DecidableEq H] (s : Edge H → ℝ) (i j : H) : ℝ :=
  if hij : i = j then 1 / 2
  else
    let z := pairOf i j hij
    if (refOrientation H z).1.1 = i then s z else 1 - s z

theorem splitFromEdge_eq_split [DecidableEq H] {d : Draw H R}
    (hswap : ∀ i j, d.split i j + d.split j i = 1) {i j : H} (hij : i ≠ j) :
    splitFromEdge d.edgeSplits i j = d.split i j := by
  unfold splitFromEdge Draw.edgeSplits
  rw [dite_eq_right hij]
  dsimp only
  rcases refOrientation_pairOf i j hij with hp | hp
  · rw [hp]; simp
  · rw [hp]; dsimp only
    have hne : j ≠ i := hij.symm
    rw [ite_eq_right hne]
    linarith [hswap i j]

theorem splitFromEdge_add_symm [DecidableEq H] (s : Edge H → ℝ) (i j : H) :
    splitFromEdge s i j + splitFromEdge s j i = 1 := by
  by_cases hij : i = j
  · subst hij; simp [splitFromEdge]; norm_num
  · unfold splitFromEdge
    have hji : j ≠ i := Ne.symm hij
    rw [dite_eq_right hij, dite_eq_right hji]
    dsimp only
    have hpair : pairOf j i hji = pairOf i j hij := by
      apply Subtype.ext; exact Sym2.eq_swap
    rw [hpair]
    rcases refOrientation_pairOf i j hij with hp | hp
    · rw [hp]; simp [hij]
    · rw [hp]; simp [hji]

theorem splitFromEdge_mem_Ioo [DecidableEq H] {s : Edge H → ℝ}
    (hs : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1) (i j : H) :
    splitFromEdge s i j ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold splitFromEdge
  by_cases hij : i = j
  · rw [dite_eq_left hij]; constructor <;> norm_num
  · rw [dite_eq_right hij]; dsimp only
    have h := hs (pairOf i j hij)
    split_ifs
    · exact h
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem measurable_splitFromEdge [DecidableEq H] (i j : H) :
    Measurable fun s : Edge H → ℝ => splitFromEdge s i j := by
  unfold splitFromEdge
  by_cases hij : i = j
  · simp only [hij, dite_true]; exact measurable_const
  · simp only [hij, dite_false]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const.sub (measurable_pi_apply _)

/-- Bellman-Ford shortest-path distance in at most `k + 1` hops (with `0` for `u = v` at `k =
0`). -/
def minHopDist [Fintype H] [DecidableEq H] (cost : H → H → ℝ) : ℕ → H → H → ℝ
  | 0, u, v => if u = v then 0 else cost u v
  | k + 1, u, v =>
      min (minHopDist cost k u v)
        (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ fun w => minHopDist cost k u w + cost w v)

/-- Shortest directed-path delay from `u` to `v` under edge-weight matrix `cost`. -/
def minPathDelay [Fintype H] [DecidableEq H] (cost : H → H → ℝ) (u v : H) : ℝ :=
  minHopDist cost (Fintype.card H) u v

/-- Gauge-invariant shortest feedback cycle time for link `(s, h)`:
forward delay `s → h` plus shortest directed return path `h →* s` through any peer relays. -/
def minCycleRtt [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (d : Draw H R)
    (s h : H) : ℝ :=
  fwdDelay m f d s h + minPathDelay (fwdDelay m f d) h s

/-- Edge-split-only version of `minCycleRtt`, measurable on `Edge H → ℝ`. -/
def minCycleRttOfSplits [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (u v : H) : ℝ :=
  fwdDelayOf m f (splitFromEdge s) u v + minPathDelay (fwdDelayOf m f (splitFromEdge s)) v u

theorem minHopDist_nonneg [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) : ∀ k u v, 0 ≤ minHopDist cost k u v
  | 0, u, v => by unfold minHopDist; split_ifs; exact le_rfl; exact hc u v
  | k + 1, u, v => by
    unfold minHopDist
    refine le_min (minHopDist_nonneg hc k u v) ?_
    exact Finset.le_inf' _ _ fun w _ => add_nonneg (minHopDist_nonneg hc k u w) (hc w v)

theorem minHopDist_antitone [Fintype H] [DecidableEq H] (cost : H → H → ℝ) (u v : H) :
    ∀ {k₁ k₂}, k₁ ≤ k₂ → minHopDist cost k₂ u v ≤ minHopDist cost k₁ u v := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact (min_le_left _ _).trans ih

theorem minHopDist_self [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) (k : ℕ) (u : H) :
    minHopDist cost k u u = 0 := by
  refine le_antisymm ?_ (minHopDist_nonneg hc k u u)
  calc minHopDist cost k u u ≤ minHopDist cost 0 u u := minHopDist_antitone cost u u (Nat.zero_le k)
    _ = 0 := by simp [minHopDist]

theorem minHopDist_le_cost [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) (k : ℕ) (u v : H) :
    minHopDist cost k u v ≤ cost u v := by
  refine (minHopDist_antitone cost u v (Nat.zero_le k)).trans ?_
  unfold minHopDist; split_ifs; exact hc u v; exact le_rfl

theorem minHopDist_pos_of_ne [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 < cost i j) : ∀ k u v, u ≠ v → 0 < minHopDist cost k u v
  | 0, u, v, huv => by unfold minHopDist; rw [ite_eq_right huv]; exact hc u v
  | k + 1, u, v, huv => by
    unfold minHopDist
    refine lt_min (minHopDist_pos_of_ne hc k u v huv) ?_
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf'
      (⟨u, Finset.mem_univ u⟩ : (Finset.univ : Finset H).Nonempty)
      (fun w => minHopDist cost k u w + cost w v)
    rw [hw]
    exact add_pos_of_nonneg_of_pos (minHopDist_nonneg (fun i j => (hc i j).le) k u w) (hc w v)

theorem minHopDist_step_le [Fintype H] [DecidableEq H] (cost : H → H → ℝ) (k : ℕ) (u w v : H) :
    minHopDist cost (k + 1) u v ≤ minHopDist cost k u w + cost w v :=
  (min_le_right _ _).trans (Finset.inf'_le (fun x => minHopDist cost k u x + cost x v)
    (Finset.mem_univ w))

/-- Weight of a directed walk `u → l[0] → ... → l.last` (empty list means `u = v` with weight
`0`). -/
private def walkWeight (cost : H → H → ℝ) : H → List H → ℝ
  | _, [] => 0
  | u, w :: ws => cost u w + walkWeight cost w ws

private theorem walkWeight_nonneg {cost : H → H → ℝ} (hc : ∀ i j, 0 ≤ cost i j) :
    ∀ u l, 0 ≤ walkWeight cost u l
  | _, [] => le_rfl
  | u, w :: ws => add_nonneg (hc u w) (walkWeight_nonneg hc w ws)

private theorem walkWeight_append (cost : H → H → ℝ) :
    ∀ (u : H) (l₁ l₂ : List H),
      walkWeight cost u (l₁ ++ l₂) = walkWeight cost u l₁ + walkWeight cost (l₁.getLastD u) l₂
  | u, [], l₂ => by simp [walkWeight]
  | u, [w], l₂ => by simp [walkWeight]
  | u, w :: w' :: ws, l₂ => by
    simp only [List.cons_append, walkWeight]
    have ih := walkWeight_append cost w (w' :: ws) l₂
    have hlast : (w :: w' :: ws).getLastD u = (w' :: ws).getLastD w := rfl
    have h1 : cost w w' + walkWeight cost w' (ws ++ l₂)
      = walkWeight cost w ((w' :: ws) ++ l₂) := rfl
    have h2 : cost w w' + walkWeight cost w' ws = walkWeight cost w (w' :: ws) := rfl
    rw [h1, ih, ← h2, hlast]; ring

/-- Every walk of length `≤ k + 1` from `u` to `v` has weight `≥ minHopDist cost k u v`. -/
private theorem minHopDist_le_walkWeight [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) :
    ∀ (k : ℕ) (u : H) (l : List H), l.length ≤ k + 1 →
      minHopDist cost k u (l.getLastD u) ≤ walkWeight cost u l := by
  intro k
  induction k with
  | zero =>
    intro u l hl
    cases l with
    | nil => simp [walkWeight, minHopDist]
    | cons w ws =>
      cases ws with
      | nil =>
        simp only [List.getLastD_cons, List.getLastD_nil, walkWeight, add_zero]
        exact minHopDist_le_cost hc 0 u w
      | cons _ _ => simp at hl
  | succ k ih =>
    intro u l hl
    cases l using List.reverseRecOn with
    | nil =>
      simp only [List.getLastD_nil, walkWeight]
      rw [minHopDist_self hc]
    | append_singleton l' v =>
      have hlen : l'.length ≤ k + 1 := by simp at hl; omega
      have hlast : (l' ++ [v]).getLastD u = v := by simp
      rw [hlast, walkWeight_append]
      simp only [walkWeight, add_zero]
      exact (minHopDist_step_le cost k u (l'.getLastD u) v).trans
        (add_le_add (ih u l' hlen) le_rfl)

/-- Every `minHopDist cost k u v` is achieved by some walk of length `≤ k + 1`. -/
private theorem exists_walk_eq_minHopDist [Fintype H] [DecidableEq H] (cost : H → H → ℝ) :
    ∀ (k : ℕ) (u v : H), ∃ l : List H,
      l.length ≤ k + 1 ∧ l.getLastD u = v ∧ walkWeight cost u l = minHopDist cost k u v := by
  intro k
  induction k with
  | zero =>
    intro u v
    unfold minHopDist
    by_cases huv : u = v
    · subst huv; exact ⟨[], by simp, rfl, by simp [walkWeight]⟩
    · rw [ite_eq_right huv]; exact ⟨[v], by simp, rfl, by simp [walkWeight]⟩
  | succ k ih =>
    intro u v
    unfold minHopDist
    rcases le_total (minHopDist cost k u v)
        (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ fun w => minHopDist cost k u w
          + cost w v) with h | h
    · rw [min_eq_left h]
      obtain ⟨l, hl, hlast, hw⟩ := ih u v
      exact ⟨l, hl.trans (Nat.le_succ _), hlast, hw⟩
    · rw [min_eq_right h]
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf'
        (⟨u, Finset.mem_univ u⟩ : (Finset.univ : Finset H).Nonempty)
        (fun w => minHopDist cost k u w + cost w v)
      rw [hw]
      obtain ⟨l, hl, hlast, hwl⟩ := ih u w
      refine ⟨l ++ [v], by simp; omega, by simp, ?_⟩
      rw [walkWeight_append, hlast, hwl]
      simp [walkWeight]

private theorem getLastD_append_cons {α : Type} :
    ∀ (l₁ : List α) (a : α) (l₂ : List α) (d : α), (l₁ ++ a :: l₂).getLastD d = l₂.getLastD a
  | [], _, _, _ => by simp only [List.nil_append, List.getLastD_cons]
  | x :: xs, a, l₂, _ => by
    simp only [List.cons_append, List.getLastD_cons]
    exact getLastD_append_cons xs a l₂ x

/-- Cycle removal on a walk with `≥ Fintype.card H` edges produces a walk with `< Fintype.card H`
edges and no larger weight. -/
private theorem shorten_walk [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) :
    ∀ (m : ℕ) (u : H) (l : List H), l.length ≤ m →
      ∃ l' : List H, l'.length < Fintype.card H ∧ l'.getLastD u = l.getLastD u
        ∧ walkWeight cost u l' ≤ walkWeight cost u l := by
  intro m
  induction m with
  | zero =>
    intro u l hl
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst hl0
    exact ⟨[], Fintype.card_pos_iff.mpr ⟨u⟩, rfl, le_rfl⟩
  | succ m ih =>
    intro u l hl
    by_cases hlt : l.length < Fintype.card H
    · exact ⟨l, hlt, rfl, le_rfl⟩
    · have hnotnodup : ¬ (u :: l).Nodup := by
        intro hnd
        have hcard := hnd.length_le_card
        simp only [List.length_cons] at hcard
        omega
      have hdup : ∃ (a : H) (p q r : List H), u :: l = p ++ a :: (q ++ a :: r) := by
        have hgen : ∀ (L : List H), ¬ L.Nodup → ∃ a p q r, L = p ++ a :: (q ++ a :: r) := by
          intro L
          induction L with
          | nil => intro h; exact absurd List.nodup_nil h
          | cons x xs ihL =>
            intro h
            rw [List.nodup_cons] at h
            by_cases hx : x ∈ xs
            · obtain ⟨q, r, hqr⟩ := List.append_of_mem hx
              exact ⟨x, [], q, r, by simp [hqr]⟩
            · obtain ⟨a, p, q, r, hpqr⟩ := ihL (fun hnd => h ⟨hx, hnd⟩)
              exact ⟨a, x :: p, q, r, by simp [hpqr]⟩
        exact hgen (u :: l) hnotnodup
      obtain ⟨a, p, q, r, hdecomp⟩ := hdup
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        have hlen_r : r.length ≤ m := by simp at hl; omega
        have hlast_eq : (q ++ u :: r).getLastD u = r.getLastD u := getLastD_append_cons q u r u
        have hw_le : walkWeight cost u r ≤ walkWeight cost u (q ++ u :: r) := by
          rw [walkWeight_append]
          simp only [walkWeight]
          have h1 : 0 ≤ walkWeight cost u q := walkWeight_nonneg hc u q
          have h2 : 0 ≤ cost (q.getLastD u) u := hc _ _
          linarith
        obtain ⟨l', hl', hlast', hw'⟩ := ih u r hlen_r
        exact ⟨l', hl', hlast'.trans hlast_eq.symm, hw'.trans hw_le⟩
      | cons u' p' =>
        simp only [List.cons_append, List.cons.injEq] at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        set l1 : List H := p' ++ a :: r
        have hlen_l1 : l1.length ≤ m := by
          dsimp only [l1]
          simp only [List.length_append, List.length_cons] at hl ⊢
          omega
        have hlast_eq : (p' ++ a :: (q ++ a :: r)).getLastD u = l1.getLastD u := by
          dsimp only [l1]
          rw [getLastD_append_cons, getLastD_append_cons, getLastD_append_cons]
        have hw_le : walkWeight cost u l1 ≤ walkWeight cost u (p' ++ a :: (q ++ a :: r)) := by
          dsimp only [l1]
          rw [walkWeight_append, walkWeight_append]
          simp only [walkWeight]
          rw [walkWeight_append]
          simp only [walkWeight]
          have h1 : 0 ≤ walkWeight cost a q := walkWeight_nonneg hc a q
          have h2 : 0 ≤ cost (q.getLastD a) a := hc _ _
          linarith
        obtain ⟨l', hl', hlast', hw'⟩ := ih u l1 hlen_l1
        exact ⟨l', hl', hlast'.trans hlast_eq.symm, hw'.trans hw_le⟩

/-- Bellman-Ford convergence: `minHopDist` stabilizes by `Fintype.card H` hops. -/
theorem minHopDist_card_succ_eq [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) (u v : H) :
    minHopDist cost (Fintype.card H + 1) u v = minHopDist cost (Fintype.card H) u v := by
  refine le_antisymm (minHopDist_antitone cost u v (Nat.le_succ _)) ?_
  obtain ⟨l, hl, hlast, hw⟩ := exists_walk_eq_minHopDist cost (Fintype.card H + 1) u v
  obtain ⟨l', hl', hlast', hw'⟩ := shorten_walk hc (Fintype.card H + 2) u l hl
  rw [← hw]
  refine le_trans ?_ hw'
  have hv' : l'.getLastD u = v := hlast'.trans hlast
  rw [← hv']
  exact minHopDist_le_walkWeight hc (Fintype.card H) u l' (by omega)

/-- Exact triangle inequality for `minPathDelay` under nonnegative edge weights. -/
theorem minPathDelay_triangle [Fintype H] [DecidableEq H] {cost : H → H → ℝ}
    (hc : ∀ i j, 0 ≤ cost i j) (u i j : H) :
    minPathDelay cost u j ≤ minPathDelay cost u i + cost i j := by
  unfold minPathDelay
  rw [← minHopDist_card_succ_eq hc u j]
  exact minHopDist_step_le cost (Fintype.card H) u i j

/-- Exact gauge shift of `minHopDist`: shifting edge weights by `Δ j - Δ i` shifts every
`minHopDist` by `Δ v - Δ u`. -/
theorem minHopDist_gaugeShift [Fintype H] [DecidableEq H] {cost cost' : H → H → ℝ}
    (Δ : H → ℝ) (hshift : ∀ i j, cost' i j = cost i j + Δ j - Δ i) :
    ∀ k u v, minHopDist cost' k u v = minHopDist cost k u v + Δ v - Δ u
  | 0, u, v => by
    unfold minHopDist
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv, ite_eq_right huv, hshift u v]
  | k + 1, u, v => by
    unfold minHopDist
    rw [minHopDist_gaugeShift Δ hshift k u v]
    have hinf : (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ fun w => minHopDist cost' k u w
      + cost' w v)
        = (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ fun w => minHopDist cost k u w + cost w v)
          + Δ v - Δ u := by
      have hpt : ∀ w, minHopDist cost' k u w + cost' w v
          = (minHopDist cost k u w + cost w v) + (Δ v - Δ u) := fun w => by
        rw [minHopDist_gaugeShift Δ hshift k u w, hshift w v]; ring
      have hfold : ∀ (s : Finset H) (hs : s.Nonempty) (g : H → ℝ) (c : ℝ),
          s.inf' hs (fun w => g w + c) = s.inf' hs g + c := by
        intro s hs g c
        refine le_antisymm ?_ ?_
        · obtain ⟨w, hw, hweq⟩ := Finset.exists_mem_eq_inf' hs g
          rw [hweq]; exact Finset.inf'_le (fun w => g w + c) hw
        · refine Finset.le_inf' hs _ fun w hw => ?_
          exact add_le_add (Finset.inf'_le g hw) le_rfl
      have heq := hfold Finset.univ ⟨u, Finset.mem_univ u⟩
        (fun w => minHopDist cost k u w + cost w v) (Δ v - Δ u)
      have hcongr : (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ fun w => minHopDist cost' k u w
        + cost' w v)
          = Finset.univ.inf' ⟨u, Finset.mem_univ u⟩
              (fun w => (minHopDist cost k u w + cost w v) + (Δ v - Δ u)) := by
        congr 1; funext w; exact hpt w
      rw [hcongr, heq]; ring
    rw [hinf]
    rcases le_total (minHopDist cost k u v)
        (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩ fun w => minHopDist cost k u w
          + cost w v) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]

/-- **`minCycleRtt` is identically gauge-invariant** under `Draw.gaugeShift m f Δ`. -/
theorem minCycleRtt_gaugeShift [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (d : Draw H R) (Δ : H → ℝ) (s h : H) :
    minCycleRtt m f (d.gaugeShift m f Δ) s h = minCycleRtt m f d s h := by
  have hshift : ∀ i j, fwdDelay m f (d.gaugeShift m f Δ) i j
      = fwdDelay m f d i j + Δ j - Δ i := fun i j => by
    unfold fwdDelay fwdDelayOf Draw.gaugeShift
    dsimp only
    have hrt : f.roundTrip i j ≠ 0 := (f.roundTrip_pos i j).ne'
    field_simp [hrt]; ring
  unfold minCycleRtt minPathDelay
  rw [hshift s h, minHopDist_gaugeShift Δ hshift (Fintype.card H) h s]
  ring

theorem fwdDelay_pos {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f) (i j : H) :
    0 < fwdDelay m f d i j := by
  unfold fwdDelay fwdDelayOf
  exact mul_pos (hd.split_mem i j).1 (f.roundTrip_pos i j)

theorem fwdDelayOf_splitFromEdge_pos [DecidableEq H] {m : Told H R} {f : Member m}
    {s : Edge H → ℝ} (hs : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1) (i j : H) :
    0 < fwdDelayOf m f (splitFromEdge s) i j := by
  unfold fwdDelayOf
  exact mul_pos (splitFromEdge_mem_Ioo hs i j).1 (f.roundTrip_pos i j)

theorem minCycleRtt_pos [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (s h : H) :
    0 < minCycleRtt m f d s h := by
  unfold minCycleRtt minPathDelay
  have h1 := fwdDelay_pos hd s h
  have h2 := minHopDist_nonneg (fun i j => (fwdDelay_pos hd i j).le) (Fintype.card H) h s
  linarith

theorem minCycleRtt_le_totalRoundTrip [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Regular f) {s h : H} (hswap : d.split s h + d.split h s = 1) :
    minCycleRtt m f d s h ≤ f.totalRoundTrip s h := by
  unfold minCycleRtt minPathDelay Member.totalRoundTrip
  have h1 := minHopDist_le_cost (fun i j => (fwdDelay_pos hd i j).le) (Fintype.card H) h s
  unfold fwdDelay fwdDelayOf at h1 ⊢
  rw [f.roundTrip_symm h s] at h1
  nlinarith [f.roundTrip_pos s h]

/-- Whenever `|H| ≤ 2`, `minCycleRtt m f d s h = f.totalRoundTrip s h` for `s ≠ h`. -/
theorem minCycleRtt_eq_totalRoundTrip_of_card_le_two [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (hcard : Fintype.card H ≤ 2) {s h : H}
    (hswap : d.split s h + d.split h s = 1) (hsh : s ≠ h) :
    minCycleRtt m f d s h = f.totalRoundTrip s h := by
  refine le_antisymm (minCycleRtt_le_totalRoundTrip hd hswap) ?_
  have hc : ∀ i j, 0 ≤ fwdDelay m f d i j := fun i j => (fwdDelay_pos hd i j).le
  have hall : ∀ w : H, w = s ∨ w = h := by
    intro w
    by_contra hne
    push Not at hne
    have h3 : ({s, h, w} : Finset H).card ≤ Fintype.card H := Finset.card_le_univ _
    have hcard3 : ({s, h, w} : Finset H).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hsh, hne.1.symm]),
        Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton]
    omega
  have hge_k : ∀ k, fwdDelay m f d h s ≤ minHopDist (fwdDelay m f d) k h s := by
    intro k
    induction k with
    | zero => unfold minHopDist; rw [ite_eq_right hsh.symm]
    | succ k ih =>
      unfold minHopDist
      refine le_min ih (Finset.le_inf' _ _ fun w _ => ?_)
      rcases hall w with rfl | rfl
      · linarith [hc w w]
      · rw [minHopDist_self hc k w, zero_add]
  unfold minCycleRtt minPathDelay Member.totalRoundTrip
  have h1 := hge_k (Fintype.card H)
  unfold fwdDelay fwdDelayOf at h1 ⊢
  rw [f.roundTrip_symm h s] at h1
  nlinarith [f.roundTrip_pos s h]

/-- Whenever `fwdDelay` satisfies the triangle inequality, `minCycleRtt = f.totalRoundTrip`. -/
theorem minCycleRtt_eq_totalRoundTrip_of_triangle [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (htri : ∀ i j k, fwdDelay m f d i k ≤ fwdDelay m f d i j + fwdDelay m f d j k)
    {s h : H} (hswap : d.split s h + d.split h s = 1) (hsh : s ≠ h) :
    minCycleRtt m f d s h = f.totalRoundTrip s h := by
  refine le_antisymm (minCycleRtt_le_totalRoundTrip hd hswap) ?_
  have hc : ∀ i j, 0 ≤ fwdDelay m f d i j := fun i j => (fwdDelay_pos hd i j).le
  have hge_k : ∀ k u v, u ≠ v → fwdDelay m f d u v ≤ minHopDist (fwdDelay m f d) k u v := by
    intro k
    induction k with
    | zero => intro u v huv; unfold minHopDist; rw [ite_eq_right huv]
    | succ k ih =>
      intro u v huv
      unfold minHopDist
      refine le_min (ih u v huv) (Finset.le_inf' _ _ fun w _ => ?_)
      by_cases huw : u = w
      · subst huw; rw [minHopDist_self hc k u, zero_add]
      · exact (htri u w v).trans (add_le_add (ih u w huw) le_rfl)
  unfold minCycleRtt minPathDelay Member.totalRoundTrip
  have h1 := hge_k (Fintype.card H) h s hsh.symm
  unfold fwdDelay fwdDelayOf at h1 ⊢
  rw [f.roundTrip_symm h s] at h1
  nlinarith [f.roundTrip_pos s h]

/-- Two nonnegative cost matrices agreeing on all off-diagonal entries `i ≠ j` have identical
`minHopDist` for all `k, u, v`. -/
theorem minHopDist_congr_offdiag [Fintype H] [DecidableEq H] {c₁ c₂ : H → H → ℝ}
    (hc1 : ∀ i j, 0 ≤ c₁ i j) (hc2 : ∀ i j, 0 ≤ c₂ i j)
    (heq : ∀ i j, i ≠ j → c₁ i j = c₂ i j) :
    ∀ k u v, minHopDist c₁ k u v = minHopDist c₂ k u v := by
  intro k
  induction k with
  | zero =>
    intro u v
    unfold minHopDist
    by_cases huv : u = v
    · simp [huv]
    · rw [ite_eq_right huv, ite_eq_right huv, heq u v huv]
  | succ k ih =>
    intro u v
    unfold minHopDist
    have hle : ∀ (a b : H → H → ℝ), (∀ i j, 0 ≤ a i j) → (∀ i j, 0 ≤ b i j) →
        (∀ i j, i ≠ j → a i j = b i j) →
        (∀ x y, minHopDist a k x y = minHopDist b k x y) →
        min (minHopDist a k u v) (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩
          fun w => minHopDist a k u w + a w v)
          ≤ min (minHopDist b k u v) (Finset.univ.inf' ⟨u, Finset.mem_univ u⟩
              fun w => minHopDist b k u w + b w v) := by
      intro a b _ hb hab hih
      refine le_min ((min_le_left _ _).trans_eq (hih u v)) ?_
      refine Finset.le_inf' _ _ fun w _ => ?_
      by_cases hwv : w = v
      · subst hwv
        exact (min_le_left _ _).trans (by rw [hih u w]; linarith [hb w w])
      · exact (min_le_right _ _).trans ((Finset.inf'_le
          (fun x => minHopDist a k u x + a x v) (Finset.mem_univ w)).trans_eq
            (by rw [hih u w, hab w v hwv]))
    exact le_antisymm (hle c₁ c₂ hc1 hc2 heq ih)
      (hle c₂ c₁ hc2 hc1 (fun i j hij => (heq i j hij).symm) (fun x y => (ih x y).symm))

theorem minCycleRtt_eq_ofSplits [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Regular f) (hswap : ∀ i j, d.split i j + d.split j i = 1)
    {s h : H} (hsh : s ≠ h) :
    minCycleRtt m f d s h = minCycleRttOfSplits m f d.edgeSplits s h := by
  have heq_ne : ∀ i j, i ≠ j →
      fwdDelay m f d i j = fwdDelayOf m f (splitFromEdge d.edgeSplits) i j := fun i j hij => by
    unfold fwdDelay fwdDelayOf
    rw [splitFromEdge_eq_split hswap hij]
  have hhs : ∀ z : Edge H, d.edgeSplits z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hd.split_mem _ _
  have hc1 : ∀ i j, 0 ≤ fwdDelay m f d i j := fun i j => (fwdDelay_pos hd i j).le
  have hc2 : ∀ i j, 0 ≤ fwdDelayOf m f (splitFromEdge d.edgeSplits) i j := fun i j =>
    (fwdDelayOf_splitFromEdge_pos hhs i j).le
  unfold minCycleRtt minCycleRttOfSplits minPathDelay
  rw [heq_ne s h hsh, minHopDist_congr_offdiag hc1 hc2 heq_ne]

theorem measurable_minHopDist [Fintype H] [DecidableEq H] {α : Type*} [MeasurableSpace α]
    {cost : α → H → H → ℝ} (hm : ∀ i j, Measurable fun a => cost a i j) :
    ∀ k u v, Measurable fun a => minHopDist (cost a) k u v
  | 0, u, v => by
    unfold minHopDist
    by_cases huv : u = v
    · simp only [huv, ite_true]; exact measurable_const
    · simp only [huv, ite_false]; exact hm u v
  | k + 1, u, v => by
    unfold minHopDist
    refine (measurable_minHopDist hm k u v).min ?_
    have hinf : ∀ (s : Finset H) (hs : s.Nonempty) (g : α → H → ℝ),
        (∀ w, Measurable fun a => g a w) → Measurable fun a => s.inf' hs (g a) := by
      intro s hs g hg
      induction s using Finset.cons_induction with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | cons x s hx ih =>
        by_cases hse : s.Nonempty
        · have hrew : (fun a => (Finset.cons x s hx).inf' hs (g a))
              = fun a => min (g a x) (s.inf' hse (g a)) := by
            funext a; rw [Finset.inf'_cons hse]
          rw [hrew]; exact (hg x).min (ih hse)
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
          subst hs0
          have hrew : (fun a => (Finset.cons x ∅ hx).inf' hs (g a)) = fun a => g a x := by
            funext a; simp
          rw [hrew]; exact hg x
    exact hinf Finset.univ ⟨u, Finset.mem_univ u⟩
      (fun a w => minHopDist (cost a) k u w + cost a w v)
      (fun w => (measurable_minHopDist hm k u w).add (hm w v))

theorem measurable_minCycleRttOfSplits [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u v : H) :
    Measurable fun s : Edge H → ℝ => minCycleRttOfSplits m f s u v := by
  have hm : ∀ i j, Measurable fun s : Edge H → ℝ => fwdDelayOf m f (splitFromEdge s) i j :=
    fun i j => (measurable_splitFromEdge i j).mul measurable_const
  unfold minCycleRttOfSplits minPathDelay
  exact (hm u v).add (measurable_minHopDist hm (Fintype.card H) v u)

theorem measurable_minCycleRtt [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u v : H) :
    Measurable fun d : Draw H R => minCycleRtt m f d u v := by
  have hm : ∀ i j, Measurable fun d : Draw H R => fwdDelay m f d i j := fun i j =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_split)).mul
      measurable_const
  unfold minCycleRtt minPathDelay
  exact (hm u v).add (measurable_minHopDist hm (Fintype.card H) v u)

/-! ### 3B. Tight causality and multi-hop causal invariance -/

/-- Any delivered message on `(i, j)` sent at `u` arrives at least `u + fwdDelay i j` later. -/
theorem deliver_ge_add_fwdDelay [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {i j : H} {u a : Time} {q : ℕ}
    (ha : (drawWorld m f hex d hd).network.deliver i j u q = some a) :
    u + fwdDelay m f d i j ≤ a := by
  have hdel : d.delivery f i j u q = some a := ha
  unfold Draw.delivery at hdel
  classical
  by_cases hlost : d.lost f i j u q
  · rw [ite_eq_left hlost] at hdel; exact absurd hdel (by simp)
  · rw [ite_eq_right hlost, Option.some.injEq] at hdel
    subst hdel
    have h1 : u ≤ d.leaves i u := by
      unfold Draw.leaves
      linarith [(GenerativeWorld.isBacklog_backlog (hd.hostPaused_tame i)
        (hd.hostPaused_monotone i) u).nonneg]
    have h2 : d.leaves i u ≤ d.released i j u := by
      unfold Draw.released
      linarith [(GenerativeWorld.isBacklog_backlog (hd.linkPaused_tame i j)
        (hd.linkPaused_monotone i j) (d.leaves i u)).nonneg]
    have hrx : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j u q) := hd.rxJitter_nonneg j _
    have harr_le : d.arrivesAtRx f i j u q ≤ d.reaches f i j u q := by
      unfold Draw.reaches; linarith
    have htx : 0 ≤ d.txJitter i (d.leaves i u) := hd.txJitter_nonneg i _
    have hjit : 0 ≤ d.jitter i j (d.released i j u) := hd.jitter_nonneg i j _
    have hsb : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u) :=
      mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
    have hchb : 0 ≤ f.channelCoupling i j
        * GenerativeWorld.backlog d.channelStorm (d.channelTime f i u) :=
      mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
    have hjs : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u)
            then f.stormJitterFactor i j else 0)
          + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i u)
            then f.channelJitterFactor i j else 0))
        * d.jitter i j (d.released i j u) := by
      refine mul_nonneg ?_ hjit
      have hsf : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u)
          then f.stormJitterFactor i j else 0 := by
        split_ifs
        · exact f.stormJitterFactor_nonneg i j
        · exact le_rfl
      have hcf : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i u)
          then f.channelJitterFactor i j else 0 := by
        split_ifs
        · exact f.channelJitterFactor_nonneg i j
        · exact le_rfl
      linarith
    have hpkt := hd.pktJitter_nonneg i j q
    have h3 : d.released i j u + fwdDelay m f d i j ≤ d.reaches f i j u q := by
      unfold Draw.arrivesAtRx at harr_le
      dsimp only at harr_le
      unfold fwdDelay fwdDelayOf
      linarith
    have h4 : d.reaches f i j u q ≤ d.observed f i j u q := hd.reaches_le_observed i j u q
    linarith

/-- Tight causality on any remote speaker `r`:
`captureAt ⌊x⌋₊ + fwdDelay s (host r) < outAt r k`. -/
theorem captureAt_add_fwdDelay_lt_outAt [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {k : ℕ} {x : ℝ}
    (hplay : σ.plays (drawWorld m f hex d hd) lookahead r k = some x) :
    d.captureAt f ⌊x⌋₊ + fwdDelay m f d m.sender (m.host r) < d.outAt f r k := by
  by_contra hle
  push Not at hle
  have hx0 : 0 ≤ x := plays_nonneg_streaming hex hd σ lookahead hframes hr hplay
  set c := ⌊x⌋₊ / m.devBlockSize none
  have hc_le : ⌊x⌋₊ ≤ (c + 1) * m.devBlockSize none - 1 := by
    have hlt : ⌊x⌋₊ < c * m.devBlockSize none + m.devBlockSize none :=
      Nat.lt_div_mul_add (m.devBlockSize_pos none)
    have hmul : (c + 1) * m.devBlockSize none = c * m.devBlockSize none + m.devBlockSize none := by
      ring
    omega
  have ht0_le : d.captureAt f ⌊x⌋₊ ≤ (drawWorld m f hex d hd).source.handed c := by
    have h1 : d.captureAt f ⌊x⌋₊ ≤ d.captureAt f ((c + 1) * m.devBlockSize none - 1) :=
      (hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hc_le) m.rate_pos.le)
    exact h1.trans ((drawWorld m f hex d hd).source.handed_after c)
  have hquiet : ∀ u q a, d.captureAt f ⌊x⌋₊ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a →
      d.captureAt f ⌊x⌋₊ + fwdDelay m f d m.sender (m.host r) ≤ a := fun u q a hu ha => by
    linarith [deliver_ge_add_fwdDelay hex hd ha]
  have hx_le := le_P_of_out_le_quiet hex hd σ lookahead hframes hr hquiet ht0_le hle hplay
  have hcm : ((c * m.devBlockSize none : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ (m.devBlockSize none)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hla : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by exact_mod_cast lookahead.pos
  linarith

private theorem sendListArrivals_congr_deliver [DecidableEq H] {Msg : Type}
    (w₁ w₂ : World H R) (i h : H) (t s : Time) (held : Finset ℕ) (q : ℕ)
    (sends : List (H × Msg × Finset ℕ))
    (hclk : w₁.clock = w₂.clock)
    (hreach : ∀ u q', w₁.network.reach i h u q' = w₂.network.reach i h u q')
    (hdel : ∀ q', q ≤ q' → q' < (sendListArrivals w₁ i h t s held q sends).1 →
      w₁.network.deliver i h s q' = w₂.network.deliver i h s q') :
    sendListArrivals w₁ i h t s held q sends = sendListArrivals w₂ i h t s held q sends := by
  have hgen : ∀ (l : List (H × Msg × Finset ℕ)) (q₀ : ℕ) (evs : List (Event H R Msg)),
      (∀ q', q₀ ≤ q' →
        q' < (l.foldl (fun acc (x : H × Msg × Finset ℕ) =>
          if x.1 = h then
            let evs' := match w₁.network.deliver i h s acc.1 with
              | some a => if a = t then
                  acc.2 ++ [⟨(w₁.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                    ((w₁.clock h).read (w₁.network.reach i h s acc.1))⟩]
                else acc.2
              | none => acc.2
            (acc.1 + 1, evs')
          else acc) (q₀, evs)).1 →
        w₁.network.deliver i h s q' = w₂.network.deliver i h s q') →
      l.foldl (fun acc (x : H × Msg × Finset ℕ) =>
        if x.1 = h then
          let evs' := match w₁.network.deliver i h s acc.1 with
            | some a => if a = t then
                acc.2 ++ [⟨(w₁.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                  ((w₁.clock h).read (w₁.network.reach i h s acc.1))⟩]
              else acc.2
            | none => acc.2
          (acc.1 + 1, evs')
        else acc) (q₀, evs)
      = l.foldl (fun acc (x : H × Msg × Finset ℕ) =>
        if x.1 = h then
          let evs' := match w₂.network.deliver i h s acc.1 with
            | some a => if a = t then
                acc.2 ++ [⟨(w₂.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                  ((w₂.clock h).read (w₂.network.reach i h s acc.1))⟩]
              else acc.2
            | none => acc.2
          (acc.1 + 1, evs')
        else acc) (q₀, evs) := by
    intro l
    have hmono : ∀ (l' : List (H × Msg × Finset ℕ)) (q₁ : ℕ) (e₁ : List (Event H R Msg)),
        q₁ ≤ (l'.foldl (fun acc (x : H × Msg × Finset ℕ) =>
          if x.1 = h then
            let evs' := match w₁.network.deliver i h s acc.1 with
              | some a => if a = t then
                  acc.2 ++ [⟨(w₁.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                    ((w₁.clock h).read (w₁.network.reach i h s acc.1))⟩]
                else acc.2
              | none => acc.2
            (acc.1 + 1, evs')
          else acc) (q₁, e₁)).1 := by
      intro l'
      induction l' with
      | nil => intro q₁ _; exact le_rfl
      | cons x xs ihx =>
        intro q₁ e₁
        simp only [List.foldl_cons]
        split_ifs
        · exact (Nat.le_succ q₁).trans (ihx (q₁ + 1) _)
        · exact ihx q₁ e₁
    induction l with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro q₀ evs hdel'
      simp only [List.foldl_cons] at hdel' ⊢
      by_cases hx : x.1 = h
      · simp only [hx, ite_true] at hdel' ⊢
        set evs1 : List (Event H R Msg) := match w₁.network.deliver i h s q₀ with
          | some a => if a = t then
              evs ++ [⟨(w₁.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                ((w₁.clock h).read (w₁.network.reach i h s q₀))⟩]
            else evs
          | none => evs
        have hlt : q₀ < (xs.foldl (fun acc (y : H × Msg × Finset ℕ) =>
            if y.1 = h then
              let evs' := match w₁.network.deliver i h s acc.1 with
                | some a => if a = t then
                    acc.2 ++ [⟨(w₁.clock h).read t, .received i y.2.1 (y.2.2.filter (· ∈ held))
                      ((w₁.clock h).read (w₁.network.reach i h s acc.1))⟩]
                  else acc.2
                | none => acc.2
              (acc.1 + 1, evs')
            else acc) (q₀ + 1, evs1)).1 :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self q₀) (hmono xs (q₀ + 1) evs1)
        have hdq := hdel' q₀ le_rfl hlt
        have hevs1 : evs1 = match w₂.network.deliver i h s q₀ with
            | some a => if a = t then
                evs ++ [⟨(w₂.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                  ((w₂.clock h).read (w₂.network.reach i h s q₀))⟩]
              else evs
            | none => evs := by
          dsimp only [evs1]; rw [hdq, hclk, hreach s q₀]
        rw [← hevs1]
        exact ih (q₀ + 1) evs1 fun q' hq1 hq2 => hdel' q' (by omega) hq2
      · simp only [hx, ite_false] at hdel' ⊢
        exact ih q₀ evs hdel'
  exact hgen sends q [] hdel

private theorem sentArrivalsFromView_congr_deliver [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w₁ w₂ : World H R) (i h : H) (t : Time)
    (view : List (Event H R Msg))
    (hclk : w₁.clock = w₂.clock)
    (hreach : ∀ u q', w₁.network.reach i h u q' = w₂.network.reach i h u q')
    (hdel : ∀ u q', q' < (sentArrivalsFromView σ w₁ i h t view).1 →
      w₁.network.deliver i h u q' = w₂.network.deliver i h u q') :
    sentArrivalsFromView σ w₁ i h t view = sentArrivalsFromView σ w₂ i h t view := by
  have hmono_aux : ∀ (pfx rest : List (Event H R Msg)) (q : ℕ) (evs : List (Event H R Msg)),
      q ≤ (sentArrivalsAux σ w₁ i h t pfx rest q evs).1 := by
    intro pfx rest
    induction rest generalizing pfx with
    | nil => intro q _; exact le_rfl
    | cons e rest ih =>
      intro q evs
      simp only [sentArrivalsAux]
      cases (w₁.clock i).timeAt e.reading with
      | none => exact ih (pfx ++ [e]) q evs
      | some s =>
        have hstep : q ≤ (sendListArrivals w₁ i h t s (heldOfView (pfx ++ [e])) q
            (σ i (pfx ++ [e])).sends).1 := by
          have h1 : ∀ (l : List (H × Msg × Finset ℕ)) (q₀ : ℕ) (e₀ : List (Event H R Msg)),
              q₀ ≤ (l.foldl (fun acc (x : H × Msg × Finset ℕ) =>
                if x.1 = h then
                  let evs' := match w₁.network.deliver i h s acc.1 with
                    | some a => if a = t then
                        acc.2 ++ [⟨(w₁.clock h).read t, .received i x.2.1
                          (x.2.2.filter (· ∈ heldOfView (pfx ++ [e])))
                          ((w₁.clock h).read (w₁.network.reach i h s acc.1))⟩]
                      else acc.2
                    | none => acc.2
                  (acc.1 + 1, evs')
                else acc) (q₀, e₀)).1 := by
            intro l; induction l with
            | nil => intro q₀ _; exact le_rfl
            | cons x xs ihx =>
              intro q₀ e₀; simp only [List.foldl_cons]
              split_ifs
              · exact (Nat.le_succ q₀).trans (ihx (q₀ + 1) _)
              · exact ihx q₀ e₀
          exact h1 _ q []
        exact hstep.trans (ih (pfx ++ [e]) _ _)
  have hgen : ∀ (pfx rest : List (Event H R Msg)) (q : ℕ) (evs : List (Event H R Msg)),
      (∀ u q', q ≤ q' → q' < (sentArrivalsAux σ w₁ i h t pfx rest q evs).1 →
        w₁.network.deliver i h u q' = w₂.network.deliver i h u q') →
      sentArrivalsAux σ w₁ i h t pfx rest q evs
        = sentArrivalsAux σ w₂ i h t pfx rest q evs := by
    intro pfx rest
    induction rest generalizing pfx with
    | nil => intro _ _ _; rfl
    | cons e rest ih =>
      intro q evs hdel'
      simp only [sentArrivalsAux] at hdel' ⊢
      rw [← hclk]
      cases hta : (w₁.clock i).timeAt e.reading with
      | none =>
        rw [hta] at hdel'
        exact ih (pfx ++ [e]) q evs hdel'
      | some s =>
        rw [hta] at hdel'
        dsimp only at hdel' ⊢
        set res := sendListArrivals w₁ i h t s (heldOfView (pfx ++ [e])) q (σ i (pfx ++ [e])).sends
        have hres_le : res.1
          ≤ (sentArrivalsAux σ w₁ i h t (pfx ++ [e]) rest res.1 (evs ++ res.2)).1 :=
          hmono_aux (pfx ++ [e]) rest res.1 (evs ++ res.2)
        have hsl : sendListArrivals w₁ i h t s (heldOfView (pfx ++ [e])) q (σ i (pfx ++ [e])).sends
            = sendListArrivals w₂ i h t s (heldOfView (pfx ++ [e])) q (σ i (pfx ++ [e])).sends :=
          sendListArrivals_congr_deliver w₁ w₂ i h t s _ q _ hclk hreach fun q' hq1 hq2 =>
            hdel' s q' hq1 (lt_of_lt_of_le hq2 hres_le)
        rw [← hsl]
        have hq_le : q ≤ res.1 := by
          have h1 : ∀ (l : List (H × Msg × Finset ℕ)) (q₀ : ℕ) (e₀ : List (Event H R Msg)),
              q₀ ≤ (l.foldl (fun acc (x : H × Msg × Finset ℕ) =>
                if x.1 = h then
                  let evs' := match w₁.network.deliver i h s acc.1 with
                    | some a => if a = t then
                        acc.2 ++ [⟨(w₁.clock h).read t, .received i x.2.1
                          (x.2.2.filter (· ∈ heldOfView (pfx ++ [e])))
                          ((w₁.clock h).read (w₁.network.reach i h s acc.1))⟩]
                      else acc.2
                    | none => acc.2
                  (acc.1 + 1, evs')
                else acc) (q₀, e₀)).1 := by
            intro l; induction l with
            | nil => intro q₀ _; exact le_rfl
            | cons x xs ihx =>
              intro q₀ e₀; simp only [List.foldl_cons]
              split_ifs
              · exact (Nat.le_succ q₀).trans (ihx (q₀ + 1) _)
              · exact ihx q₀ e₀
          exact h1 _ q []
        exact ih (pfx ++ [e]) res.1 (evs ++ res.2) fun u q' hq1 hq2 =>
          hdel' u q' (hq_le.trans hq1) hq2
  exact hgen [] view 0 [] fun u q' _ hq2 => hdel u q' hq2

private theorem sendListArrivals_nil_of_no_deliver_local [DecidableEq H] {Msg : Type}
    (v : World H R) (i h : H) (t s : Time) (held : Finset ℕ) (q : ℕ)
    (sends : List (H × Msg × Finset ℕ))
    (hno : ∀ q', v.network.deliver i h s q' ≠ some t) :
    (sendListArrivals v i h t s held q sends).2 = [] := by
  have hgen : ∀ (l : List (H × Msg × Finset ℕ)) (q₀ : ℕ) (evs : List (Event H R Msg)),
      (l.foldl (fun acc (x : H × Msg × Finset ℕ) =>
        if x.1 = h then
          let evs' := match v.network.deliver i h s acc.1 with
            | some a => if a = t then
                acc.2 ++ [⟨(v.clock h).read t, .received i x.2.1 (x.2.2.filter (· ∈ held))
                  ((v.clock h).read (v.network.reach i h s acc.1))⟩]
              else acc.2
            | none => acc.2
          (acc.1 + 1, evs')
        else acc) (q₀, evs)).2 = evs := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro q₀ evs
      simp only [List.foldl_cons]
      by_cases hx : x.1 = h
      · simp only [hx, ite_true]
        cases hd : v.network.deliver i h s q₀ with
        | none => exact ih (q₀ + 1) evs
        | some a =>
          have hne : a ≠ t := fun hEq => hno q₀ (hEq ▸ hd)
          simp only [hne, ite_false]
          exact ih (q₀ + 1) evs
      · simp only [hx, ite_false]
        exact ih q₀ evs
  exact hgen sends q []

private theorem sentArrivalsFromView_append_no_deliver_local [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (v : World H R) (i h : H) (t : Time)
    (view extra : List (Event H R Msg))
    (hno : ∀ e ∈ extra, ∀ s, (v.clock i).timeAt e.reading = some s →
      ∀ q, v.network.deliver i h s q ≠ some t) :
    (sentArrivalsFromView σ v i h t (view ++ extra)).2
      = (sentArrivalsFromView σ v i h t view).2 := by
  have haux_append : ∀ (pfx l₁ l₂ : List (Event H R Msg)) (q : ℕ) (evs : List (Event H R Msg)),
      sentArrivalsAux σ v i h t pfx (l₁ ++ l₂) q evs
        = let res := sentArrivalsAux σ v i h t pfx l₁ q evs
          sentArrivalsAux σ v i h t (pfx ++ l₁) l₂ res.1 res.2 := by
    intro pfx l₁ l₂
    induction l₁ generalizing pfx with
    | nil => intro q evs; simp [sentArrivalsAux]
    | cons e rest ih =>
      intro q evs
      simp only [List.cons_append, sentArrivalsAux]
      cases (v.clock i).timeAt e.reading with
      | none => simpa [List.append_assoc] using ih (pfx ++ [e]) q evs
      | some s => simpa [List.append_assoc] using ih (pfx ++ [e]) _ _
  have haux_noop : ∀ (pfx l : List (Event H R Msg)) (q : ℕ) (evs : List (Event H R Msg)),
      (∀ e ∈ l, ∀ s, (v.clock i).timeAt e.reading = some s →
        ∀ q', v.network.deliver i h s q' ≠ some t) →
      (sentArrivalsAux σ v i h t pfx l q evs).2 = evs := by
    intro pfx l
    induction l generalizing pfx with
    | nil => intro _ _ _; rfl
    | cons e rest ih =>
      intro q evs hno'
      simp only [sentArrivalsAux]
      cases hta : (v.clock i).timeAt e.reading with
      | none => exact ih (pfx ++ [e]) q evs (fun x hx => hno' x (List.mem_cons_of_mem _ hx))
      | some s =>
        dsimp only
        rw [sendListArrivals_nil_of_no_deliver_local v i h t s _ q _
            (hno' e List.mem_cons_self s hta), List.append_nil]
        exact ih (pfx ++ [e]) _ evs (fun x hx => hno' x (List.mem_cons_of_mem _ hx))
  unfold sentArrivalsFromView
  rw [haux_append [] view extra 0 []]
  exact haux_noop ([] ++ view) extra _ _ hno

private theorem list_prefix_eq_of_not_mem_local {α : Type} {l₁ l₂ l₁' l₂' : List α} {e : α}
    (h1 : e ∉ l₁) (h1' : e ∉ l₁') (heq : l₁ ++ e :: l₂ = l₁' ++ e :: l₂') : l₁ = l₁' := by
  induction l₁ generalizing l₁' with
  | nil =>
    cases l₁' with
    | nil => rfl
    | cons a rest =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) h1'
  | cons a rest ih =>
    cases l₁' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) h1
    | cons b rest' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      congr 1
      exact ih (fun hm => h1 (List.mem_cons_of_mem _ hm))
        (fun hm => h1' (List.mem_cons_of_mem _ hm)) hrest

/-- **Multi-hop causal invariance before shortest-path arrival cut:**
Suppose two non-Zeno worlds `w₁, w₂` agree on everything except deliveries on link `(s, h)` for
sequence numbers `q ≥ q₀`, where `q₀` is the number of sends on `(s, h)` strictly before `t₀` in
`w₁`. Suppose every delivered message on `(i, j)` experiences delay `≥ cost i j > 0`.
Define `cut v := t₀ + cost s h + minPathDelay cost h v`.
Then for every host `v : H` and every `t ≤ cut v`, `views v` strictly before `t` agrees identically
in `w₁` and `w₂` (and for `t < cut v`, `views v` through `t` agrees identically as well). -/
theorem views_eq_before_cut [Fintype H] [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w₁ w₂ : World H R) (lookahead : ℕ+)
    (s h : H) (t₀ : Time) (cost : H → H → ℝ) (hcost_pos : ∀ i j, 0 < cost i j)
    (hsrc : w₁.source = w₂.source) (hspk : w₁.speaker = w₂.speaker)
    (hclk : w₁.clock = w₂.clock) (hsnd : w₁.sender = w₂.sender)
    (hhst : w₁.host = w₂.host) (htgt : w₁.target = w₂.target)
    (hreach : ∀ i j t q, w₁.network.reach i j t q = w₂.network.reach i j t q)
    (hdly₁ : ∀ i j u q a, w₁.network.deliver i j u q = some a → u + cost i j ≤ a)
    (hdly₂ : ∀ i j u q a, w₂.network.deliver i j u q = some a → u + cost i j ≤ a)
    (hprog₁ : ∀ T : Time, ∃ n, T < σ.eventTime w₁ lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < σ.eventTime w₂ lookahead n)
    (hdel : ∀ i j t q,
      (i ≠ s ∨ j ≠ h ∨ q < (σ.states w₁ lookahead
        (Nat.find (let ⟨n, hn⟩ := hprog₁ t₀; ⟨n, hn.le⟩))).sentCount s h) →
      w₁.network.deliver i j t q = w₂.network.deliver i j t q) :
    let firstGe (v : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime v lookahead n) (t : Time) : ℕ :=
      Nat.find (let ⟨n, hn⟩ := hp t; ⟨n, hn.le⟩)
    let firstGt (v : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime v lookahead n) (t : Time) : ℕ :=
      Nat.find (hp t)
    let cut (v : H) : Time := t₀ + cost s h + minPathDelay cost h v
    (∀ v t, t ≤ cut v →
      (σ.states w₁ lookahead (firstGe w₁ hprog₁ t)).views v
        = (σ.states w₂ lookahead (firstGe w₂ hprog₂ t)).views v)
    ∧ (∀ v t, t < cut v →
      (σ.states w₁ lookahead (firstGt w₁ hprog₁ t)).views v
        = (σ.states w₂ lookahead (firstGt w₂ hprog₂ t)).views v) := by
  classical
  intro firstGe firstGt cut
  have hGe_spec : ∀ v hp t, t ≤ σ.eventTime v lookahead (firstGe v hp t) :=
    fun v hp t => Nat.find_spec (let ⟨n, hn⟩ := hp t; ⟨n, hn.le⟩)
  have hGe_lt : ∀ v hp t k, k < firstGe v hp t → σ.eventTime v lookahead k < t :=
    fun v hp t k hk => not_le.mp (Nat.find_min (let ⟨n, hn⟩ := hp t; ⟨n, hn.le⟩) hk)
  have hGt_spec : ∀ v hp t, t < σ.eventTime v lookahead (firstGt v hp t) :=
    fun v hp t => Nat.find_spec (hp t)
  have hGt_le : ∀ v hp t k, k < firstGt v hp t → σ.eventTime v lookahead k ≤ t :=
    fun v hp t k hk => not_lt.mp (Nat.find_min (hp t) hk)
  have hGe_le_Gt : ∀ v hp t, firstGe v hp t ≤ firstGt v hp t := fun v hp t =>
    Nat.find_min' (let ⟨n, hn⟩ := hp t; ⟨n, hn.le⟩) (hGt_spec v hp t).le
  have hcost_nn : ∀ i j, 0 ≤ cost i j := fun i j => (hcost_pos i j).le
  have hcut_tri : ∀ i v, cut v ≤ cut i + cost i v := fun i v => by
    dsimp only [cut]
    linarith [minPathDelay_triangle hcost_nn h i v]
  have hcut_h : cut h = t₀ + cost s h := by
    dsimp only [cut, minPathDelay]
    rw [minHopDist_self hcost_nn, add_zero]
  set q₀ := (σ.states w₁ lookahead (firstGe w₁ hprog₁ t₀)).sentCount s h
  have hhi : w₁.hostIndex = w₂.hostIndex := by
    funext x; unfold World.hostIndex; rw [hsnd, hhst]
  set Tmax : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ cut
  have hcut_le_Tmax : ∀ v, cut v ≤ Tmax := fun v => Finset.le_sup' cut (Finset.mem_univ v)
  let M₁ := firstGt w₁ hprog₁ Tmax
  let M₂ := firstGt w₂ hprog₂ Tmax
  let S : Finset ℝ :=
    (((Finset.range M₁).image fun k => σ.eventTime w₁ lookahead k)
      ∪ ((Finset.range M₂).image fun k => σ.eventTime w₂ lookahead k)).filter (· ≤ Tmax)
  have hgap : ∀ (v : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime v lookahead n)
      (hM : ∀ i, σ.eventTime v lookahead i ≤ Tmax → σ.eventTime v lookahead i ∈ S)
      (a b : Time) (u : H), a < b → b ≤ Tmax → (∀ x ∈ S, ¬ (a < x ∧ x < b)) →
      (σ.states v lookahead (firstGe v hp b)).views u
        = (σ.states v lookahead (firstGt v hp a)).views u := by
    intro v hp hM a b u hab hbT hnone
    have hle_step : firstGt v hp a ≤ firstGe v hp b := by
      by_contra hlt
      linarith [hGe_spec v hp b, hGt_le v hp a _ (not_le.mp hlt)]
    obtain ⟨l, hl, hev⟩ := σ.views_append v lookahead hle_step u
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons e _ =>
        exfalso
        obtain ⟨i, hi1, hi2, stime, obs, hhi', _⟩ := hev e (by simp)
        have hsi : σ.eventTime v lookahead i = stime := σ.handled_time v lookahead hhi'
        have hsa : a < stime :=
          lt_of_lt_of_le (hGt_spec v hp a) (hsi ▸ σ.eventTime_mono v lookahead hi1)
        have hsb : stime < b := hsi ▸ hGe_lt v hp b i hi2
        exact hnone stime (hsi ▸ hM i (hsi ▸ le_trans hsb.le hbT)) ⟨hsa, hsb⟩
    rw [hl, hl_nil, List.append_nil]
  have hzero : ∀ (v : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime v lookahead n)
      (hM : ∀ i, σ.eventTime v lookahead i ≤ Tmax → σ.eventTime v lookahead i ∈ S)
      (t : Time) (u : H), t ≤ Tmax → S.filter (· < t) = ∅ →
      (σ.states v lookahead (firstGe v hp t)).views u = [] := by
    intro v hp hM t u htT hempty
    obtain ⟨l, hl, hev⟩ := σ.views_append v lookahead (Nat.zero_le (firstGe v hp t)) u
    simp only [Solution.states, State.start, List.nil_append] at hl
    cases l with
    | nil => exact hl
    | cons e _ =>
      exfalso
      obtain ⟨i, _, hi2, stime, obs, hhi', _⟩ := hev e (by simp)
      have hsi : σ.eventTime v lookahead i = stime := σ.handled_time v lookahead hhi'
      have hst : stime < t := hsi ▸ hGe_lt v hp t i hi2
      have hmem : stime ∈ S.filter (· < t) :=
        Finset.mem_filter.mpr ⟨hsi ▸ hM i (hsi ▸ le_trans hst.le htT), hst⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  have hnotS_eq : ∀ (v : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime v lookahead n)
      (hM : ∀ i, σ.eventTime v lookahead i ≤ Tmax → σ.eventTime v lookahead i ∈ S)
      (t : Time) (u : H), t ≤ Tmax → t ∉ S →
      (σ.states v lookahead (firstGt v hp t)).views u
        = (σ.states v lookahead (firstGe v hp t)).views u := by
    intro v hp hM t u htT hnot
    obtain ⟨l, hl, hev⟩ := σ.views_append v lookahead (hGe_le_Gt v hp t) u
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons e _ =>
        exfalso
        obtain ⟨i, hi1, hi2, stime, obs, hhi', _⟩ := hev e (by simp)
        have hsi : σ.eventTime v lookahead i = stime := σ.handled_time v lookahead hhi'
        have hge : t ≤ stime := le_trans (hGe_spec v hp t) (hsi ▸ σ.eventTime_mono v lookahead hi1)
        have hle : stime ≤ t := hsi ▸ hGt_le v hp t i hi2
        have hteq : stime = t := le_antisymm hle hge
        exact hnot (hteq ▸ hsi ▸ hM i (hsi ▸ hteq.le.trans htT))
    rw [hl, hl_nil, List.append_nil]
  have hM₁ : ∀ i, σ.eventTime w₁ lookahead i ≤ Tmax → σ.eventTime w₁ lookahead i ∈ S := by
    intro i hi
    have hiM : i < M₁ := by
      by_contra hge
      have := lt_of_lt_of_le (hGt_spec w₁ hprog₁ Tmax) (σ.eventTime_mono w₁ lookahead
        (not_lt.mp hge))
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiM, rfl⟩), hi⟩
  have hM₂ : ∀ i, σ.eventTime w₂ lookahead i ≤ Tmax → σ.eventTime w₂ lookahead i ∈ S := by
    intro i hi
    have hiM : i < M₂ := by
      by_contra hge
      have := lt_of_lt_of_le (hGt_spec w₂ hprog₂ Tmax) (σ.eventTime_mono w₂ lookahead
        (not_lt.mp hge))
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiM, rfl⟩), hi⟩
  -- Strong induction on `(S.filter (· < t)).card` proving BOTH `firstGe` (for `t ≤ cut v`)
  -- and `firstGt` (for `t < cut v`) simultaneously!
  have hind : ∀ k : ℕ,
      (∀ v t, t ≤ cut v → (S.filter (· < t)).card ≤ k →
        (σ.states w₁ lookahead (firstGe w₁ hprog₁ t)).views v
          = (σ.states w₂ lookahead (firstGe w₂ hprog₂ t)).views v)
      ∧ (∀ v t, t < cut v → (S.filter (· < t)).card ≤ k →
        (σ.states w₁ lookahead (firstGt w₁ hprog₁ t)).views v
          = (σ.states w₂ lookahead (firstGt w₂ hprog₂ t)).views v) := by
    intro k
    induction k with
    | zero =>
      have hge0 : ∀ v t, t ≤ cut v → (S.filter (· < t)).card ≤ 0 →
          (σ.states w₁ lookahead (firstGe w₁ hprog₁ t)).views v
            = (σ.states w₂ lookahead (firstGe w₂ hprog₂ t)).views v := by
        intro v t htv hc
        have hemp : S.filter (· < t) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
        rw [hzero w₁ hprog₁ hM₁ t v (htv.trans (hcut_le_Tmax v)) hemp,
          hzero w₂ hprog₂ hM₂ t v (htv.trans (hcut_le_Tmax v)) hemp]
      refine ⟨hge0, fun v t htv hc => ?_⟩
      have hemp : S.filter (· < t) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      rw [σ.views_eq_append_remAll w₁ lookahead v t (hGe_le_Gt w₁ hprog₁ t)
            (hGe_spec w₁ hprog₁ t) (hGt_spec w₁ hprog₁ t) (hGt_le w₁ hprog₁ t),
          σ.views_eq_append_remAll w₂ lookahead v t (hGe_le_Gt w₂ hprog₂ t)
            (hGe_spec w₂ hprog₂ t) (hGt_spec w₂ hprog₂ t) (hGt_le w₂ hprog₂ t),
          hge0 v t htv.le hc]
      congr 1
      -- At `t` with `S.filter (· < t) = ∅`, NO arrivals or timers can be pending in either world!
      set n₁ := firstGe w₁ hprog₁ t
      set n₂ := firstGe w₂ hprog₂ t
      have hH_eq : remHanded w₁ v t (σ.states w₁ lookahead n₁)
          = remHanded w₂ v t (σ.states w₂ lookahead n₂) := by
        by_cases hvs : v = w₁.sender
        · subst hvs
          have hnext : ∀ (w : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime w lookahead n),
              w.source = w₁.source →
              ∀ b, b < (σ.states w lookahead (firstGe w hp t)).handedNext
                ↔ w₁.source.handed b < t := by
            intro w hp hsrc' b
            constructor
            · intro hb
              obtain ⟨j, hj, _, hearly⟩ := σ.exists_handed_step w lookahead hb
              have hjt : σ.eventTime w lookahead j = w₁.source.handed b := by
                simp only [Solution.eventTime, hearly, State.key, hsrc']
              rw [← hjt]; exact hGe_lt w hp t j hj
            · intro hb
              apply σ.lt_handedNext w lookahead
              rw [hsrc']; exact lt_of_lt_of_le hb (hGe_spec w hp t)
          have heq_next : (σ.states w₁ lookahead n₁).handedNext
              = (σ.states w₂ lookahead n₂).handedNext := by
            have h1 := hnext w₁ hprog₁ rfl
            have h2 := hnext w₂ hprog₂ hsrc.symm
            apply le_antisymm
            · by_contra hlt; exact lt_irrefl _ ((h2 _).mpr ((h1 _).mp (not_le.mp hlt)))
            · by_contra hlt; exact lt_irrefl _ ((h1 _).mpr ((h2 _).mp (not_le.mp hlt)))
          rw [remHanded_sender w₁ t, hsnd, remHanded_sender w₂ t, heq_next]
          unfold remHandedFrom
          rw [hsrc, hclk, hsnd, htgt]
        · have hv2 : v ≠ w₂.sender := by rwa [← hsnd]
          simp [remHanded, hvs, hv2]
      have hQ_eq : remAsked w₁ v t (σ.states w₁ lookahead n₁)
          = remAsked w₂ v t (σ.states w₂ lookahead n₂) := by
        unfold remAsked
        refine congrArg (fun F => (List.range R).flatMap F) (funext fun idx => ?_)
        by_cases hidx : idx < R
        · simp only [hidx, ↓reduceDIte]
          set r : Fin R := ⟨idx, hidx⟩
          by_cases hr : w₁.host r = v
          · have hr2 : w₂.host r = v := by rw [← hhst]; exact hr
            simp only [hr, hr2, ↓reduceIte]
            have hnext : ∀ (w : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime w lookahead n),
                w.speaker = w₁.speaker →
                ∀ b, b < (σ.states w lookahead (firstGe w hp t)).askedNext r
                  ↔ (w₁.speaker r).asked b < t := by
              intro w hp hsp' b
              constructor
              · intro hb
                obtain ⟨j, hj, _, hearly⟩ := σ.exists_asked_step w lookahead hb
                have hjt : σ.eventTime w lookahead j = (w₁.speaker r).asked b := by
                  simp only [Solution.eventTime, hearly, State.key, hsp']
                rw [← hjt]; exact hGe_lt w hp t j hj
              · intro hb
                apply σ.lt_askedNext w lookahead
                rw [hsp']; exact lt_of_lt_of_le hb (hGe_spec w hp t)
            have heq_next : (σ.states w₁ lookahead n₁).askedNext r
                = (σ.states w₂ lookahead n₂).askedNext r := by
              have h1 := hnext w₁ hprog₁ rfl
              have h2 := hnext w₂ hprog₂ hspk.symm
              apply le_antisymm
              · by_contra hlt; exact lt_irrefl _ ((h2 _).mpr ((h1 _).mp (not_le.mp hlt)))
              · by_contra hlt; exact lt_irrefl _ ((h1 _).mpr ((h2 _).mp (not_le.mp hlt)))
            rw [heq_next]
            unfold remAskedFrom
            rw [hspk, hclk, hhst]
          · have hr2 : w₂.host r ≠ v := by rw [← hhst]; exact hr
            simp only [hr, hr2, ↓reduceIte]
        · simp only [hidx, ↓reduceDIte]
      have hA_eq : remArrivals w₁ v t (σ.states w₁ lookahead n₁)
          = remArrivals w₂ v t (σ.states w₂ lookahead n₂) := by
        have hOriginEq : ∀ i : H,
            filterOriginArrivals w₁ i v t (σ.states w₁ lookahead n₁).inFlight
              = filterOriginArrivals w₂ i v t (σ.states w₂ lookahead n₂).inFlight := fun i => by
          rw [(σ.inFlight_origin_at_eq w₁ lookahead i v t (hGe_lt w₁ hprog₁ t)).2,
            (σ.inFlight_origin_at_eq w₂ lookahead i v t (hGe_lt w₂ hprog₂ t)).2,
            hzero w₁ hprog₁ hM₁ t i (htv.le.trans (hcut_le_Tmax v)) hemp,
            hzero w₂ hprog₂ hM₂ t i (htv.le.trans (hcut_le_Tmax v)) hemp]
          rfl
        unfold remArrivals
        refine List.flatMap_congr fun idx _ => ?_
        by_cases hex : ∃ i : H, w₁.hostIndex i = idx
        · obtain ⟨i, rfl⟩ := hex
          have h1 : (σ.states w₁ lookahead n₁).inFlight.filterMap (fun m =>
                if w₁.hostIndex m.origin = w₁.hostIndex i ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₁.clock v).read t, .received m.origin m.contents m.frames
                    ((w₁.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none)
              = filterOriginArrivals w₁ i v t (σ.states w₁ lookahead n₁).inFlight := by
            unfold filterOriginArrivals
            refine List.filterMap_congr rfl fun x _ => ?_
            by_cases ho : x.origin = i
            · simp [ho]
            · have hx : w₁.hostIndex x.origin ≠ w₁.hostIndex i := fun hx =>
                ho (w₁.hostIndex_injective hx)
              simp [ho, hx]
          have h2 : (σ.states w₂ lookahead n₂).inFlight.filterMap (fun m =>
                if w₂.hostIndex m.origin = w₁.hostIndex i ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₂.clock v).read t, .received m.origin m.contents m.frames
                    ((w₂.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none)
              = filterOriginArrivals w₂ i v t (σ.states w₂ lookahead n₂).inFlight := by
            unfold filterOriginArrivals
            refine List.filterMap_congr rfl fun x _ => ?_
            by_cases ho : x.origin = i
            · simp [ho, hhi]
            · have hx : w₂.hostIndex x.origin ≠ w₁.hostIndex i := fun hx =>
                ho (w₁.hostIndex_injective (by rw [← hhi] at hx; exact hx))
              simp [ho, hx]
          rw [h1, h2, hOriginEq i]
        · have hnone : ∀ x : InFlight H Msg, w₁.hostIndex x.origin ≠ idx :=
            fun x hx => hex ⟨x.origin, hx⟩
          have e1 : (σ.states w₁ lookahead n₁).inFlight.filterMap (fun m =>
                if w₁.hostIndex m.origin = idx ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₁.clock v).read t, .received m.origin m.contents m.frames
                    ((w₁.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none) = [] := by
            rw [List.filterMap_eq_nil_iff]; intro x _; simp [hnone x]
          have e2 : (σ.states w₂ lookahead n₂).inFlight.filterMap (fun m =>
                if w₂.hostIndex m.origin = idx ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₂.clock v).read t, .received m.origin m.contents m.frames
                    ((w₂.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none) = [] := by
            rw [List.filterMap_eq_nil_iff]; intro x _; rw [← hhi]; simp [hnone x]
          rw [e1, e2]
      have hT_eq : remTimers w₁ v t (σ.states w₁ lookahead n₁)
          = remTimers w₂ v t (σ.states w₂ lookahead n₂) := by
        unfold remTimers
        rw [σ.timers_countP_at_eq w₁ lookahead v t (hGe_lt w₁ hprog₁ t),
          σ.timers_countP_at_eq w₂ lookahead v t (hGe_lt w₂ hprog₂ t),
          hclk, hge0 v t htv.le hc]
      unfold remAll
      rw [hH_eq, hQ_eq, hA_eq, hT_eq]
    | succ k ih =>
      -- Step 1: prove `firstGe` at every `t ≤ cut v` with `(S.filter (· < t)).card ≤ k + 1`.
      have hge_step : ∀ v t, t ≤ cut v → (S.filter (· < t)).card ≤ k + 1 →
          (σ.states w₁ lookahead (firstGe w₁ hprog₁ t)).views v
            = (σ.states w₂ lookahead (firstGe w₂ hprog₂ t)).views v := by
        intro v t htv hc
        by_cases hne : (S.filter (· < t)).Nonempty
        · let a := (S.filter (· < t)).max' hne
          have ha_mem : a ∈ S.filter (· < t) := Finset.max'_mem _ hne
          have ha_lt : a < t := (Finset.mem_filter.mp ha_mem).2
          have hsub : S.filter (· < a) ⊂ S.filter (· < t) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
            · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 ha_lt⟩
            · have : a ∈ S.filter (· < a) := heq ▸ ha_mem
              exact lt_irrefl a (Finset.mem_filter.mp this).2
          have hcard_a : (S.filter (· < a)).card ≤ k := by
            have := Finset.card_lt_card hsub; omega
          have hno_bt : ∀ x ∈ S, ¬ (a < x ∧ x < t) := fun x hx ⟨h1, h2⟩ =>
            not_le.mpr h1 (Finset.le_max' (S.filter (· < t)) x (Finset.mem_filter.mpr ⟨hx, h2⟩))
          rw [hgap w₁ hprog₁ hM₁ a t v ha_lt (htv.trans (hcut_le_Tmax v)) hno_bt,
            hgap w₂ hprog₂ hM₂ a t v ha_lt (htv.trans (hcut_le_Tmax v)) hno_bt]
          exact ih.2 v a (lt_of_lt_of_le ha_lt htv) hcard_a
        · have hemp : S.filter (· < t) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hzero w₁ hprog₁ hM₁ t v (htv.trans (hcut_le_Tmax v)) hemp,
            hzero w₂ hprog₂ hM₂ t v (htv.trans (hcut_le_Tmax v)) hemp]
      -- Step 2: prove `firstGt` at every `t < cut v` with `(S.filter (· < t)).card ≤ k + 1`.
      refine ⟨hge_step, fun v t htv hc => ?_⟩
      rw [σ.views_eq_append_remAll w₁ lookahead v t (hGe_le_Gt w₁ hprog₁ t)
            (hGe_spec w₁ hprog₁ t) (hGt_spec w₁ hprog₁ t) (hGt_le w₁ hprog₁ t),
          σ.views_eq_append_remAll w₂ lookahead v t (hGe_le_Gt w₂ hprog₂ t)
            (hGe_spec w₂ hprog₂ t) (hGt_spec w₂ hprog₂ t) (hGt_le w₂ hprog₂ t),
          hge_step v t htv.le hc]
      congr 1
      set n₁ := firstGe w₁ hprog₁ t
      set n₂ := firstGe w₂ hprog₂ t
      have hH_eq : remHanded w₁ v t (σ.states w₁ lookahead n₁)
          = remHanded w₂ v t (σ.states w₂ lookahead n₂) := by
        by_cases hvs : v = w₁.sender
        · subst hvs
          have hnext : ∀ (w : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime w lookahead n),
              w.source = w₁.source →
              ∀ b, b < (σ.states w lookahead (firstGe w hp t)).handedNext
                ↔ w₁.source.handed b < t := by
            intro w hp hsrc' b
            constructor
            · intro hb
              obtain ⟨j, hj, _, hearly⟩ := σ.exists_handed_step w lookahead hb
              have hjt : σ.eventTime w lookahead j = w₁.source.handed b := by
                simp only [Solution.eventTime, hearly, State.key, hsrc']
              rw [← hjt]; exact hGe_lt w hp t j hj
            · intro hb
              apply σ.lt_handedNext w lookahead
              rw [hsrc']; exact lt_of_lt_of_le hb (hGe_spec w hp t)
          have heq_next : (σ.states w₁ lookahead n₁).handedNext
              = (σ.states w₂ lookahead n₂).handedNext := by
            have h1 := hnext w₁ hprog₁ rfl
            have h2 := hnext w₂ hprog₂ hsrc.symm
            apply le_antisymm
            · by_contra hlt; exact lt_irrefl _ ((h2 _).mpr ((h1 _).mp (not_le.mp hlt)))
            · by_contra hlt; exact lt_irrefl _ ((h1 _).mpr ((h2 _).mp (not_le.mp hlt)))
          rw [remHanded_sender w₁ t, hsnd, remHanded_sender w₂ t, heq_next]
          unfold remHandedFrom
          rw [hsrc, hclk, hsnd, htgt]
        · have hv2 : v ≠ w₂.sender := by rwa [← hsnd]
          simp [remHanded, hvs, hv2]
      have hQ_eq : remAsked w₁ v t (σ.states w₁ lookahead n₁)
          = remAsked w₂ v t (σ.states w₂ lookahead n₂) := by
        unfold remAsked
        refine congrArg (fun F => (List.range R).flatMap F) (funext fun idx => ?_)
        by_cases hidx : idx < R
        · simp only [hidx, ↓reduceDIte]
          set r : Fin R := ⟨idx, hidx⟩
          by_cases hr : w₁.host r = v
          · have hr2 : w₂.host r = v := by rw [← hhst]; exact hr
            simp only [hr, hr2, ↓reduceIte]
            have hnext : ∀ (w : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime w lookahead n),
                w.speaker = w₁.speaker →
                ∀ b, b < (σ.states w lookahead (firstGe w hp t)).askedNext r
                  ↔ (w₁.speaker r).asked b < t := by
              intro w hp hsp' b
              constructor
              · intro hb
                obtain ⟨j, hj, _, hearly⟩ := σ.exists_asked_step w lookahead hb
                have hjt : σ.eventTime w lookahead j = (w₁.speaker r).asked b := by
                  simp only [Solution.eventTime, hearly, State.key, hsp']
                rw [← hjt]; exact hGe_lt w hp t j hj
              · intro hb
                apply σ.lt_askedNext w lookahead
                rw [hsp']; exact lt_of_lt_of_le hb (hGe_spec w hp t)
            have heq_next : (σ.states w₁ lookahead n₁).askedNext r
                = (σ.states w₂ lookahead n₂).askedNext r := by
              have h1 := hnext w₁ hprog₁ rfl
              have h2 := hnext w₂ hprog₂ hspk.symm
              apply le_antisymm
              · by_contra hlt; exact lt_irrefl _ ((h2 _).mpr ((h1 _).mp (not_le.mp hlt)))
              · by_contra hlt; exact lt_irrefl _ ((h1 _).mpr ((h2 _).mp (not_le.mp hlt)))
            rw [heq_next]
            unfold remAskedFrom
            rw [hspk, hclk, hhst]
          · have hr2 : w₂.host r ≠ v := by rw [← hhst]; exact hr
            simp only [hr, hr2, ↓reduceIte]
        · simp only [hidx, ↓reduceDIte]
      have hA_eq : remArrivals w₁ v t (σ.states w₁ lookahead n₁)
          = remArrivals w₂ v t (σ.states w₂ lookahead n₂) := by
        have hOriginEq : ∀ i : H,
            filterOriginArrivals w₁ i v t (σ.states w₁ lookahead n₁).inFlight
              = filterOriginArrivals w₂ i v t (σ.states w₂ lookahead n₂).inFlight := by
          intro i
          rw [(σ.inFlight_origin_at_eq w₁ lookahead i v t (hGe_lt w₁ hprog₁ t)).2,
            (σ.inFlight_origin_at_eq w₂ lookahead i v t (hGe_lt w₂ hprog₂ t)).2]
          set ts := t - cost i v
          have hts_lt_t : ts < t := by dsimp only [ts]; linarith [hcost_pos i v]
          have hts_lt_cut : ts < cut i := by
            dsimp only [ts]; linarith [hcut_tri i v]
          -- Truncate both views to `firstGt ts` (messages sent strictly after `ts` arrive `> t`!).
          have htrunc : ∀ (w : World H R) (hp : ∀ T, ∃ n, T < σ.eventTime w lookahead n)
              (hdly : ∀ i' j' u q a, w.network.deliver i' j' u q = some a → u + cost i' j' ≤ a),
              (sentArrivalsFromView σ w i v t ((σ.states w lookahead (firstGe w hp t)).views i)).2
                = (sentArrivalsFromView σ w i v t
                    ((σ.states w lookahead (firstGt w hp ts)).views i)).2 := by
            intro w hp hdly
            have hle_step : firstGt w hp ts ≤ firstGe w hp t := by
              by_contra hgt
              linarith [hGe_spec w hp t, hGt_le w hp ts _ (not_le.mp hgt)]
            obtain ⟨extra, hextra, hev⟩ := σ.views_append w lookahead hle_step i
            rw [hextra]
            refine sentArrivalsFromView_append_no_deliver_local σ w i v t _ extra
              fun e he stime hta q hdel' => ?_
            obtain ⟨j, hj1, _, s', obs, hhj, rfl⟩ := hev e he
            have hse : stime = s' := (w.clock i).strictMono.injective (Clock.read_timeAt hta)
            subst hse
            have hs_gt : ts < stime := lt_of_lt_of_le (hGt_spec w hp ts)
              ((σ.handled_time w lookahead hhj) ▸ σ.eventTime_mono w lookahead hj1)
            have hdelay := hdly i v stime q t hdel'
            dsimp only [ts] at hs_gt
            linarith
          rw [htrunc w₁ hprog₁ hdly₁, htrunc w₂ hprog₂ hdly₂]
          -- Show `views i` at `firstGt ts` agrees in `w₁` and `w₂`!
          have hviews_ts : (σ.states w₁ lookahead (firstGt w₁ hprog₁ ts)).views i
              = (σ.states w₂ lookahead (firstGt w₂ hprog₂ ts)).views i := by
            by_cases htsS : ts ∈ S
            · have hsub : S.filter (· < ts) ⊂ S.filter (· < t) := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
                · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hts_lt_t⟩
                · have : ts ∈ S.filter (· < ts) := heq ▸ Finset.mem_filter.mpr ⟨htsS, hts_lt_t⟩
                  exact lt_irrefl ts (Finset.mem_filter.mp this).2
              have hcard_ts : (S.filter (· < ts)).card ≤ k := by
                have := Finset.card_lt_card hsub; omega
              exact ih.2 i ts hts_lt_cut hcard_ts
            · have hcard_ts : (S.filter (· < ts)).card ≤ k + 1 :=
                (Finset.card_le_card fun x hx => by
                  rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hts_lt_t⟩).trans hc
              rw [hnotS_eq w₁ hprog₁ hM₁ ts i (hts_lt_cut.le.trans (hcut_le_Tmax i)) htsS,
                hnotS_eq w₂ hprog₂ hM₂ ts i (hts_lt_cut.le.trans (hcut_le_Tmax i)) htsS]
              exact hge_step i ts hts_lt_cut.le hcard_ts
          rw [← hviews_ts]
          -- Show `deliver i v u q` agrees for all `q` queried up to `firstGt w₁ ts`!
          refine congrArg Prod.snd (sentArrivalsFromView_congr_deliver σ w₁ w₂ i v t _ hclk
            (fun u q' => hreach i v u q') fun u q' hq' => ?_)
          by_cases hish : i = s ∧ v = h
          · obtain ⟨his, hvh⟩ := hish
            have hts_lt_t0 : ts < t₀ :=
              by dsimp only [ts]; rw [his, hvh]; linarith [hcut_h, hvh ▸ htv]
            have hstep_le : firstGt w₁ hprog₁ ts ≤ firstGe w₁ hprog₁ t₀ := by
              by_contra hgt
              linarith [hGe_spec w₁ hprog₁ t₀, hGt_le w₁ hprog₁ ts _ (not_le.mp hgt)]
            have hcnt_eq : (sentArrivalsFromView σ w₁ i v t
                ((σ.states w₁ lookahead (firstGt w₁ hprog₁ ts)).views i)).1
                = (σ.states w₁ lookahead (firstGt w₁ hprog₁ ts)).sentCount i v := by
              have hlt_ts : ∀ j < firstGt w₁ hprog₁ ts, σ.eventTime w₁ lookahead j < t :=
                fun j hj =>
                lt_of_le_of_lt (hGt_le w₁ hprog₁ ts j hj) hts_lt_t
              exact (σ.inFlight_origin_at_eq w₁ lookahead i v t hlt_ts).1.symm
            have hsc_mono : ∀ n₁ n₂, n₁ ≤ n₂ →
                (σ.states w₁ lookahead n₁).sentCount s h
                  ≤ (σ.states w₁ lookahead n₂).sentCount s h := by
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => exact le_rfl
              | succ b hab' ihb =>
                refine ihb.trans ?_
                set st := σ.states w₁ lookahead b
                have hsend_m : ∀ (st' : State H R Msg) (u' : H) (t' : Time) (held' : Finset ℕ)
                    (l : List (H × Msg × Finset ℕ)),
                    st'.sentCount s h ≤ (st'.sendAll w₁ u' t' held' l).sentCount s h := by
                  intro st' u' t' held' l
                  induction l generalizing st' with
                  | nil => exact le_rfl
                  | cons m' l' ihl =>
                    simp only [State.sendAll, List.foldl_cons]
                    have h1 : st'.sentCount s h
                        ≤ (st'.send w₁ u' t' m'.1 m'.2.1 (m'.2.2.filter
                          (· ∈ held'))).sentCount s h := by
                      unfold State.send; dsimp only
                      by_cases hu' : u' = s
                      · subst hu'; by_cases hj' : m'.1 = h
                        · subst hj'; simp
                        · simp [Ne.symm hj']
                      · simp [Ne.symm hu']
                    exact h1.trans (ihl _)
                have hhandle_m : ∀ (st' : State H R Msg) (u' : H) (t' : Time)
                  (obs : Observation H R Msg),
                    st'.sentCount s h ≤ (st'.handle σ w₁ lookahead u' t' obs).sentCount s h := by
                  intro st' u' t' obs; unfold State.handle; dsimp only
                  exact hsend_m { st' with
                    views := Function.update st'.views u'
                      (st'.views u' ++ [⟨(w₁.clock u').read t', obs⟩])
                    held := Function.update st'.held u' (st'.held u' ∪ obs.frames) } u' t' _ _
                change st.sentCount s h ≤ (st.step σ w₁ lookahead).sentCount s h
                unfold State.step
                cases earliest (st.key w₁) st.due with
                | none => exact le_rfl
                | some ev =>
                  cases ev with
                  | handed _ => dsimp only; exact hhandle_m _ _ _ _
                  | asked _ _ => dsimp only; exact hhandle_m _ _ _ _
                  | arrival p =>
                    dsimp only
                    cases st.inFlight[p]? with
                    | none => exact le_rfl
                    | some _ =>
                        dsimp only
                        exact hhandle_m { st with inFlight := st.inFlight.eraseIdx p } _ _ _
                  | timer p =>
                    dsimp only
                    cases st.timers[p]? with
                    | none => exact le_rfl
                    | some _ =>
                        dsimp only
                        exact hhandle_m { st with timers := st.timers.eraseIdx p } _ _ _
            rw [hcnt_eq, his, hvh] at hq'
            rw [his, hvh]
            exact hdel s h u q' (Or.inr (Or.inr (lt_of_lt_of_le hq' (hsc_mono _ _ hstep_le))))
          · rw [not_and_or] at hish
            exact hdel i v u q' (hish.imp id Or.inl)
        unfold remArrivals
        refine List.flatMap_congr fun idx _ => ?_
        by_cases hex : ∃ i : H, w₁.hostIndex i = idx
        · obtain ⟨i, rfl⟩ := hex
          have h1 : (σ.states w₁ lookahead n₁).inFlight.filterMap (fun m =>
                if w₁.hostIndex m.origin = w₁.hostIndex i ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₁.clock v).read t, .received m.origin m.contents m.frames
                    ((w₁.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none)
              = filterOriginArrivals w₁ i v t (σ.states w₁ lookahead n₁).inFlight := by
            unfold filterOriginArrivals
            refine List.filterMap_congr rfl fun x _ => ?_
            by_cases ho : x.origin = i
            · simp [ho]
            · have hx : w₁.hostIndex x.origin ≠ w₁.hostIndex i := fun hx =>
                ho (w₁.hostIndex_injective hx)
              simp [ho, hx]
          have h2 : (σ.states w₂ lookahead n₂).inFlight.filterMap (fun m =>
                if w₂.hostIndex m.origin = w₁.hostIndex i ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₂.clock v).read t, .received m.origin m.contents m.frames
                    ((w₂.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none)
              = filterOriginArrivals w₂ i v t (σ.states w₂ lookahead n₂).inFlight := by
            unfold filterOriginArrivals
            refine List.filterMap_congr rfl fun x _ => ?_
            by_cases ho : x.origin = i
            · simp [ho, hhi]
            · have hx : w₂.hostIndex x.origin ≠ w₁.hostIndex i := fun hx =>
                ho (w₁.hostIndex_injective (by rw [← hhi] at hx; exact hx))
              simp [ho, hx]
          rw [h1, h2, hOriginEq i]
        · have hnone : ∀ x : InFlight H Msg, w₁.hostIndex x.origin ≠ idx :=
            fun x hx => hex ⟨x.origin, hx⟩
          have e1 : (σ.states w₁ lookahead n₁).inFlight.filterMap (fun m =>
                if w₁.hostIndex m.origin = idx ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₁.clock v).read t, .received m.origin m.contents m.frames
                    ((w₁.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none) = [] := by
            rw [List.filterMap_eq_nil_iff]; intro x _; simp [hnone x]
          have e2 : (σ.states w₂ lookahead n₂).inFlight.filterMap (fun m =>
                if w₂.hostIndex m.origin = idx ∧ m.destination = v ∧ m.arrival = t then
                  some (⟨(w₂.clock v).read t, .received m.origin m.contents m.frames
                    ((w₂.clock m.destination).read m.reached)⟩ : Event H R Msg)
                else none) = [] := by
            rw [List.filterMap_eq_nil_iff]; intro x _; rw [← hhi]; simp [hnone x]
          rw [e1, e2]
      have hT_eq : remTimers w₁ v t (σ.states w₁ lookahead n₁)
          = remTimers w₂ v t (σ.states w₂ lookahead n₂) := by
        unfold remTimers
        rw [σ.timers_countP_at_eq w₁ lookahead v t (hGe_lt w₁ hprog₁ t),
          σ.timers_countP_at_eq w₂ lookahead v t (hGe_lt w₂ hprog₂ t),
          hclk, hge_step v t htv.le hc]
      unfold remAll
      rw [hH_eq, hQ_eq, hA_eq, hT_eq]
  exact ⟨fun v t htv => (hind (S.filter (· < t)).card).1 v t htv le_rfl,
    fun v t htv => (hind (S.filter (· < t)).card).2 v t htv le_rfl⟩

/-- Corollary of `views_eq_before_cut`: if two non-Zeno worlds agree on `views h` strictly before
`t_cut` (and share `speaker`, `clock`, `host`), then `σ.plays` agrees on every speaker `r` at host
`h` for every output sample `k` with `(w₁.speaker r).out k ≤ t_cut`. -/
theorem plays_eq_of_views_eq_before [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w₁ w₂ : World H R) (lookahead : ℕ+)
    (hspk : w₁.speaker = w₂.speaker) (hclk : w₁.clock = w₂.clock) (hhst : w₁.host = w₂.host)
    (hprog₁ : ∀ T : Time, ∃ n, T < σ.eventTime w₁ lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < σ.eventTime w₂ lookahead n)
    {r : Fin R} {t_cut : Time}
    (hviews : ∀ t < t_cut,
      (σ.states w₁ lookahead (Nat.find (hprog₁ t))).views (w₁.host r)
        = (σ.states w₂ lookahead (Nat.find (hprog₂ t))).views (w₂.host r))
    {k : ℕ} (hk : (w₁.speaker r).out k ≤ t_cut) :
    σ.plays w₁ lookahead r k = σ.plays w₂ lookahead r k := by
  classical
  have hex_b : ∃ b, k < (w₁.speaker r).first (b + 1) := by
    refine ⟨k, ?_⟩
    have hle : k + 1 ≤ (w₁.speaker r).first (k + 1) := (w₁.speaker r).first_strictMono.id_le (k + 1)
    omega
  let b := Nat.find hex_b
  have hb_hi : k < (w₁.speaker r).first (b + 1) := Nat.find_spec hex_b
  have hb_lo : (w₁.speaker r).first b ≤ k := by
    cases hb0 : b with
    | zero => rw [(w₁.speaker r).first_zero]; exact Nat.zero_le k
    | succ b' =>
      have := Nat.find_min hex_b (show b' < b by omega)
      omega
  have hk_mem : k ∈ (w₁.speaker r).block b := by
    unfold PlaybackDevice.block
    rw [List.mem_range'_1]
    have := (w₁.speaker r).first_strictMono (Nat.lt_succ_self b)
    omega
  set t := (w₁.speaker r).asked b
  by_cases hlt_out : t < (w₁.speaker r).out k
  · have ht_lt : t < t_cut := lt_of_lt_of_le hlt_out hk
    set h := w₁.host r
    have hlt1 : b < (σ.states w₁ lookahead (Nat.find (hprog₁ t))).askedNext r :=
      σ.lt_askedNext w₁ lookahead (Nat.find_spec (hprog₁ t))
    obtain ⟨na, hna_lt, hna_b, hna_early⟩ := σ.exists_asked_step w₁ lookahead hlt1
    have hlt2 : b < (σ.states w₂ lookahead (Nat.find (hprog₂ t))).askedNext r := by
      apply σ.lt_askedNext w₂ lookahead
      rw [← hspk]; exact Nat.find_spec (hprog₂ t)
    obtain ⟨na', hna'_lt, hna'_b, hna'_early⟩ := σ.exists_asked_step w₂ lookahead hlt2
    set ev : Event H R Msg :=
      ⟨(w₁.clock h).read t, .asked r ((w₁.speaker r).block b) ((w₁.speaker r).reported b)⟩
    have hsplit1 : ∃ l₂, (σ.states w₁ lookahead (Nat.find (hprog₁ t))).views h
        = (σ.states w₁ lookahead na).views h ++ ev :: l₂ := by
      obtain ⟨l₂, hl₂, _⟩ := σ.views_append w₁ lookahead (Nat.succ_le_of_lt hna_lt) h
      refine ⟨l₂, ?_⟩
      rw [hl₂, σ.views_succ w₁ lookahead na h, σ.handled_of_asked w₁ lookahead hna_early]
      simp [ev, h, t]
    have hsplit2 : ∃ l₂', (σ.states w₂ lookahead (Nat.find (hprog₂ t))).views (w₂.host r)
        = (σ.states w₂ lookahead na').views (w₂.host r) ++ ev :: l₂' := by
      obtain ⟨l₂', hl₂', _⟩ := σ.views_append w₂ lookahead (Nat.succ_le_of_lt hna'_lt) (w₂.host r)
      refine ⟨l₂', ?_⟩
      rw [hl₂', σ.views_succ w₂ lookahead na' (w₂.host r),
        σ.handled_of_asked w₂ lookahead hna'_early]
      simp [ev, h, t, hclk, hspk, hhst]
    have hnot1 : ev ∉ (σ.states w₁ lookahead na).views h := by
      intro hmem
      obtain ⟨i, hi, _, _, hhi', heq⟩ := σ.handled_of_mem_views w₁ lookahead hmem
      simp only [ev, Event.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      have hearly_i := σ.handled_asked w₁ lookahead hhi'
      have hh2 := σ.handled_of_asked w₁ lookahead hearly_i
      rw [hhi'] at hh2
      have hblk := (Observation.asked.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj hh2)).2).2).2.1
      have hb_eq : (σ.states w₁ lookahead i).askedNext r = b :=
        ((w₁.speaker r).block_injective hblk).symm
      have hsucc := σ.askedNext_succ w₁ lookahead hearly_i
      have hmono := σ.askedNext_mono w₁ lookahead r (Nat.lt_iff_add_one_le.mp hi)
      simp only at hmono; omega
    have hnot2 : ev ∉ (σ.states w₂ lookahead na').views (w₂.host r) := by
      intro hmem
      obtain ⟨i, hi, _, _, hhi', heq⟩ := σ.handled_of_mem_views w₂ lookahead hmem
      simp only [ev, Event.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      have hearly_i := σ.handled_asked w₂ lookahead hhi'
      have hh2 := σ.handled_of_asked w₂ lookahead hearly_i
      rw [hhi'] at hh2
      have hblk := (Observation.asked.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj hh2)).2).2).2.1
      have hb_eq : (σ.states w₂ lookahead i).askedNext r = b := by
        rw [← hspk] at hblk; exact ((w₁.speaker r).block_injective hblk).symm
      have hsucc := σ.askedNext_succ w₂ lookahead hearly_i
      have hmono := σ.askedNext_mono w₂ lookahead r (Nat.lt_iff_add_one_le.mp hi)
      simp only at hmono; omega
    obtain ⟨l₂, hl₂⟩ := hsplit1
    obtain ⟨l₂', hl₂'⟩ := hsplit2
    have hveq : (σ.states w₁ lookahead na).views h
      = (σ.states w₂ lookahead na').views (w₂.host r) := by
      have hall := hviews t ht_lt
      rw [hl₂, hl₂'] at hall
      exact list_prefix_eq_of_not_mem_local hnot1 hnot2 hall
    have hheq : (σ.states w₁ lookahead na).held h
      = (σ.states w₂ lookahead na').held (w₂.host r) := by
      rw [σ.held_eq_heldOfView w₁ lookahead na h,
        σ.held_eq_heldOfView w₂ lookahead na' (w₂.host r), hveq]
    have hp1 := σ.plays_of_asked_step w₁ lookahead hna_b hna_early hk_mem
    have hp2 := σ.plays_of_asked_step w₂ lookahead hna'_b hna'_early (by rwa [← hspk])
    rw [hp1, hp2]
    have hcond : (w₁.speaker r).asked b < (w₁.speaker r).out k
        ↔ (w₂.speaker r).asked b < (w₂.speaker r).out k := by rw [hspk]
    simp only [hcond, ← hhst, ← hspk, ← hclk]
    split_ifs
    · have hheq' : (σ.states w₁ lookahead na).held (w₁.host r)
          = (σ.states w₂ lookahead na').held (w₁.host r) := by rwa [← hhst] at hheq
      have hveq' : (σ.states w₁ lookahead na).views (w₁.host r)
          = (σ.states w₂ lookahead na').views (w₁.host r) := by rwa [← hhst] at hveq
      rw [hheq', hveq']
    · rfl
  · have hle_out : (w₁.speaker r).out k ≤ t := not_lt.mp hlt_out
    have hp1 := σ.plays_eq_none_of_out_le w₁ lookahead hk_mem hle_out
    have hp2 := σ.plays_eq_none_of_out_le w₂ lookahead (by rwa [← hspk]) (by rwa [← hspk])
    rw [hp1, hp2]

/-- Pure view-based reconstruction of all messages sent on link `(s, h)` from host `s`'s view:
returns the list of `(seqNum, sendTime, sentFrames)` in send order, together with total count. -/
def sentOnLinkFromViewAux [DecidableEq H] {Msg : Type} (σ : Solution H R Msg) (w : World H R)
    (s h : H) : List (Event H R Msg) → List (Event H R Msg) → ℕ → List (ℕ × Time × Finset ℕ) →
    ℕ × List (ℕ × Time × Finset ℕ)
  | _, [], q, acc => (q, acc)
  | pfx, e :: rest, q, acc =>
      let pfx' := pfx ++ [e]
      let held := heldOfView pfx'
      match (w.clock s).timeAt e.reading with
      | none => sentOnLinkFromViewAux σ w s h pfx' rest q acc
      | some t =>
          let res := (σ s pfx').sends.foldl
            (fun (st : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
              if x.1 = h then (st.1 + 1, st.2 ++ [(st.1, t, x.2.2.filter (· ∈ held))]) else st)
            (q, acc)
          sentOnLinkFromViewAux σ w s h pfx' rest res.1 res.2

def sentOnLinkFromView [DecidableEq H] {Msg : Type} (σ : Solution H R Msg) (w : World H R)
    (s h : H) (view : List (Event H R Msg)) : ℕ × List (ℕ × Time × Finset ℕ) :=
  sentOnLinkFromViewAux σ w s h [] view 0 []

private theorem sentOnLinkFromViewAux_concat [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (s h : H)
    (pfx l : List (Event H R Msg)) (e : Event H R Msg)
    (q : ℕ) (acc : List (ℕ × Time × Finset ℕ)) :
    sentOnLinkFromViewAux σ w s h pfx (l ++ [e]) q acc
      = let r := sentOnLinkFromViewAux σ w s h pfx l q acc
        let pfx' := pfx ++ l ++ [e]
        let held := heldOfView pfx'
        match (w.clock s).timeAt e.reading with
        | none => r
        | some t =>
            (σ s pfx').sends.foldl
              (fun (st : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
                if x.1 = h then (st.1 + 1, st.2 ++ [(st.1, t, x.2.2.filter (· ∈ held))]) else st)
              r := by
  induction l generalizing pfx q acc with
  | nil => simp [sentOnLinkFromViewAux]
  | cons a rest ih =>
    simp only [List.cons_append, sentOnLinkFromViewAux]
    cases (w.clock s).timeAt a.reading with
    | none => simpa [List.append_assoc] using ih (pfx ++ [a]) q acc
    | some t => simpa [List.append_assoc] using ih (pfx ++ [a]) _ _

private theorem sentOnLinkFromView_concat [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (s h : H)
    (view : List (Event H R Msg)) (e : Event H R Msg) :
    sentOnLinkFromView σ w s h (view ++ [e])
      = let r := sentOnLinkFromView σ w s h view
        let held := heldOfView (view ++ [e])
        match (w.clock s).timeAt e.reading with
        | none => r
        | some t =>
            (σ s (view ++ [e])).sends.foldl
              (fun (st : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
                if x.1 = h then (st.1 + 1, st.2 ++ [(st.1, t, x.2.2.filter (· ∈ held))]) else st)
              r := by
  unfold sentOnLinkFromView
  simpa using sentOnLinkFromViewAux_concat σ w s h [] view e 0 []

/-- Every frame `n` held by host `h` at step `N` (when `h ≠ s` and `σ.CarriesFramesOn` star links)
must have been carried by some non-dropped send `(q, t, F)` in `sentOnLinkFromView` at step `N`
with `t + cost s h ≤ eventTime (N - 1)` (in fact, delivered before `eventTime`). -/
theorem held_frame_mem_sentOnLink_of_views [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (h : H)
    (hhs : h ≠ w.sender)
    (hframes : σ.CarriesFramesOn fun u dst => u = w.sender ∨ dst = w.sender) :
    ∀ (N : ℕ),
      (σ.states w lookahead N).sentCount w.sender h
        = (sentOnLinkFromView σ w w.sender h ((σ.states w lookahead N).views w.sender)).1
      ∧ (∀ n ∈ (σ.states w lookahead N).held h,
          ∃ q t F a, (q, t, F) ∈ (sentOnLinkFromView σ w w.sender h
              ((σ.states w lookahead N).views w.sender)).2
            ∧ n ∈ F ∧ w.network.deliver w.sender h t q = some a
            ∧ (∃ i < N, σ.eventTime w lookahead i = a))
      ∧ (∀ msg ∈ (σ.states w lookahead N).inFlight,
          msg.destination = h → ∀ n ∈ msg.frames,
            ∃ q t F, (q, t, F) ∈ (sentOnLinkFromView σ w w.sender h
                ((σ.states w lookahead N).views w.sender)).2
              ∧ n ∈ F ∧ w.network.deliver w.sender h t q = some msg.arrival) := by
  intro N
  induction N with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · intro n hn; simp [Solution.states, State.start] at hn
    · intro msg hm; simp [Solution.states, State.start] at hm
  | succ N ih =>
    obtain ⟨ih_cnt, ih_held, ih_inf⟩ := ih
    set st := σ.states w lookahead N
    have htimeAt_read : ∀ (u : H) (t : Time), (w.clock u).timeAt ((w.clock u).read t) = some t := by
      intro u t
      classical
      unfold Clock.timeAt
      have hex : ∃ x, (w.clock u).read x = (w.clock u).read t := ⟨t, rfl⟩
      rw [dite_eq_left hex, Option.some.injEq]
      exact (w.clock u).strictMono.injective (Classical.choose_spec hex)
    have hsend_fold : ∀ (st₀ : State H R Msg) (u : H) (t : Time) (held_u : Finset ℕ)
        (l : List (H × Msg × Finset ℕ)) (r0 : ℕ × List (ℕ × Time × Finset ℕ)),
        (u = w.sender → st₀.sentCount w.sender h = r0.1) →
        (∀ msg ∈ st₀.inFlight, msg.destination = h → ∀ n ∈ msg.frames,
          ∃ q t' F, (q, t', F) ∈ r0.2 ∧ n ∈ F
            ∧ w.network.deliver w.sender h t' q = some msg.arrival) →
        (∀ x ∈ l, x.1 = h → x.2.2 ≠ ∅ → u = w.sender) →
        let r1 := if u = w.sender then
            l.foldl (fun (acc : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
              if x.1 = h then (acc.1
                + 1, acc.2 ++ [(acc.1, t, x.2.2.filter (· ∈ held_u))]) else acc)
              r0
          else r0
        (st₀.sendAll w u t held_u l).sentCount w.sender h = (if u
          = w.sender then r1.1 else st₀.sentCount w.sender h)
        ∧ (∀ p ∈ r0.2, p ∈ r1.2)
        ∧ (∀ msg ∈ (st₀.sendAll w u t held_u l).inFlight, msg.destination = h → ∀ n ∈ msg.frames,
            ∃ q t' F, (q, t', F) ∈ r1.2 ∧ n ∈ F
              ∧ w.network.deliver w.sender h t' q = some msg.arrival) := by
      intro st₀ u t held_u l
      induction l generalizing st₀ with
      | nil =>
        intro r0 hr0 hinf _
        dsimp only [State.sendAll, List.foldl_nil]
        by_cases hu : u = w.sender
        · simp [hu, hr0 hu]; exact hinf
        · simp [hu]; exact hinf
      | cons x xs ihs =>
        intro r0 hr0 hinf hcar
        simp only [State.sendAll, List.foldl_cons]
        set st1 := st₀.send w u t x.1 x.2.1 (x.2.2.filter (· ∈ held_u))
        set r0' := if u = w.sender then
            (if x.1 = h then (r0.1 + 1, r0.2 ++ [(r0.1, t, x.2.2.filter (· ∈ held_u))]) else r0)
          else r0
        have hr0'_sub : ∀ p ∈ r0.2, p ∈ r0'.2 := fun p hp => by
          dsimp only [r0']
          split_ifs <;> simp [hp]
        have hr0'_cnt : u = w.sender → st1.sentCount w.sender h = r0'.1 := fun hu => by
          subst hu
          dsimp only [st1, r0', State.send]
          simp only [ite_true]
          by_cases hx : x.1 = h
          · subst hx; simp [hr0 rfl]
          · simp [hx, Function.update_of_ne (Ne.symm hx), hr0 rfl]
        have hinf1 : ∀ msg ∈ st1.inFlight, msg.destination = h → ∀ n ∈ msg.frames,
            ∃ q t' F, (q, t', F) ∈ r0'.2 ∧ n ∈ F
              ∧ w.network.deliver w.sender h t' q = some msg.arrival := by
          intro msg hmsg hdest n hn
          dsimp only [st1, State.send] at hmsg
          cases hd : w.network.deliver u x.1 t (st₀.sentCount u x.1) with
          | none =>
            rw [hd] at hmsg
            obtain ⟨q, t', F, hmem, hnF, hdel⟩ := hinf msg hmsg hdest n hn
            exact ⟨q, t', F, hr0'_sub _ hmem, hnF, hdel⟩
          | some a =>
            rw [hd] at hmsg
            rw [List.mem_append, List.mem_singleton] at hmsg
            rcases hmsg with hmem0 | rfl
            · obtain ⟨q, t', F, hmem, hnF, hdel⟩ := hinf msg hmem0 hdest n hn
              exact ⟨q, t', F, hr0'_sub _ hmem, hnF, hdel⟩
            · dsimp only at hdest hn
              subst hdest
              have hne : x.2.2 ≠ ∅ := by
                intro hemp; simp [hemp] at hn
              have hu : u = w.sender := hcar x List.mem_cons_self rfl hne
              subst hu
              refine ⟨r0.1, t, x.2.2.filter (· ∈ held_u), ?_, hn, ?_⟩
              · simp [r0']
              · rw [← hr0 rfl]; exact hd
        have hres := ihs st1 r0' hr0'_cnt hinf1 (fun y hy => hcar y (List.mem_cons_of_mem _ hy))
        dsimp only at hres ⊢
        have hr1_eq : (if u = w.sender then
              xs.foldl (fun (acc : ℕ × List (ℕ × Time × Finset ℕ)) (y : H × Msg × Finset ℕ) =>
                if y.1 = h then (acc.1
                  + 1, acc.2 ++ [(acc.1, t, y.2.2.filter (· ∈ held_u))]) else acc)
                r0'
            else r0')
            = (if u = w.sender then
              (x :: xs).foldl (fun (acc : ℕ × List (ℕ × Time × Finset ℕ))
                (y : H × Msg × Finset ℕ) =>
                if y.1 = h then (acc.1
                  + 1, acc.2 ++ [(acc.1, t, y.2.2.filter (· ∈ held_u))]) else acc)
                r0
            else r0) := by
          by_cases hu : u = w.sender <;> simp [hu, r0']
        rw [hr1_eq] at hres
        refine ⟨?_, fun p hp => hres.2.1 p (hr0'_sub p hp), hres.2.2⟩
        change (st1.sendAll w u t held_u xs).sentCount w.sender h = _
        rw [hres.1]
        by_cases hu : u = w.sender
        · simp [hu]
        · simp only [hu, ite_false]
          dsimp only [st1, State.send]
          simp [Function.update_of_ne (Ne.symm hu)]
    have hhandle : ∀ (st₀ : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
        st₀.views w.sender = st.views w.sender →
        st₀.sentCount w.sender h = st.sentCount w.sender h →
        st₀.held w.sender = heldOfView (st.views w.sender) →
        (∀ n ∈ st₀.held h, ∃ q t' F a, (q, t',
          F) ∈ (sentOnLinkFromView σ w w.sender h (st.views w.sender)).2
          ∧ n ∈ F ∧ w.network.deliver w.sender h t' q = some a
            ∧ (∃ i < N, σ.eventTime w lookahead i = a)) →
        (u = h → ∀ n ∈ obs.frames, ∃ q t' F a, (q, t',
          F) ∈ (sentOnLinkFromView σ w w.sender h (st.views w.sender)).2
          ∧ n ∈ F ∧ w.network.deliver w.sender h t' q = some a ∧ σ.eventTime w lookahead N = a) →
        (∀ msg ∈ st₀.inFlight, msg.destination = h → ∀ n ∈ msg.frames,
          ∃ q t' F, (q, t', F) ∈ (sentOnLinkFromView σ w w.sender h (st.views w.sender)).2
            ∧ n ∈ F ∧ w.network.deliver w.sender h t' q = some msg.arrival) →
        let st1 := st₀.handle σ w lookahead u t obs
        st1.sentCount w.sender h = (sentOnLinkFromView σ w w.sender h (st1.views w.sender)).1
        ∧ (∀ n ∈ st1.held h, ∃ q t' F a, (q, t',
          F) ∈ (sentOnLinkFromView σ w w.sender h (st1.views w.sender)).2
            ∧ n ∈ F ∧ w.network.deliver w.sender h t' q = some a
            ∧ (∃ i < N + 1, σ.eventTime w lookahead i = a))
        ∧ (∀ msg ∈ st1.inFlight, msg.destination = h → ∀ n ∈ msg.frames,
            ∃ q t' F, (q, t', F) ∈ (sentOnLinkFromView σ w w.sender h (st1.views w.sender)).2
              ∧ n ∈ F ∧ w.network.deliver w.sender h t' q = some msg.arrival) := by
      intro st₀ u t obs hv_eq hsc_eq hhs_eq hh_ok hobs_ok hinf_ok
      dsimp only [State.handle]
      set st_pre : State H R Msg := { st₀ with
        views := Function.update st₀.views u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])
        held := Function.update st₀.held u (st₀.held u ∪ obs.frames) }
      have hcar : ∀ x ∈ (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends,
          x.1 = h → x.2.2 ≠ ∅ → u = w.sender := fun x hx hxh hne => by
        have hcf := hframes u _ x.1 x.2.1 x.2.2 hx (Finset.ne_empty_iff_nonempty.mp hne)
        rcases hcf with hu | hdst
        · exact hu
        · rw [hxh] at hdst; exact absurd hdst hhs
      have hsf := hsend_fold st_pre u t (st₀.held u ∪ obs.frames)
        (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends
        (sentOnLinkFromView σ w w.sender h (st.views w.sender))
        (fun _ => hsc_eq.trans ih_cnt) hinf_ok hcar
      have hviews_s : (st_pre.sendAll w u t (st₀.held u ∪ obs.frames)
            (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends).views w.sender
          = if u = w.sender then st.views w.sender ++ [⟨(w.clock w.sender).read t, obs⟩]
            else st.views w.sender := by
        rw [State.sendAll_views]
        dsimp only [st_pre]
        by_cases hu : u = w.sender
        · subst hu; simp [hv_eq]
        · simp [hu, Function.update_of_ne (Ne.symm hu), hv_eq]
      have hsolv_eq : sentOnLinkFromView σ w w.sender h
            ((st_pre.sendAll w u t (st₀.held u ∪ obs.frames)
              (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends).views w.sender)
          = (if u = w.sender then
              (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends.foldl
                (fun (acc : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
                  if x.1 = h then (acc.1
                    + 1, acc.2 ++ [(acc.1, t, x.2.2.filter (· ∈ st₀.held u ∪ obs.frames))])
                  else acc)
                (sentOnLinkFromView σ w w.sender h (st.views w.sender))
            else sentOnLinkFromView σ w w.sender h (st.views w.sender)) := by
        rw [hviews_s]
        by_cases hu : u = w.sender
        · subst hu
          simp only [ite_true]
          rw [sentOnLinkFromView_concat, htimeAt_read]
          have hh' : heldOfView (st.views w.sender ++ [⟨(w.clock w.sender).read t, obs⟩])
              = st₀.held w.sender ∪ obs.frames := by
            rw [heldOfView_concat, hhs_eq]
          rw [hh', hv_eq]
        · simp [hu]
      rw [hsolv_eq]
      refine ⟨?_, ?_, hsf.2.2⟩
      · rw [hsf.1]
        by_cases hu : u = w.sender
        · simp [hu]
        · simp [hu, st_pre, hsc_eq, ih_cnt]
      · intro n hn
        rw [State.sendAll_held] at hn
        dsimp only [st_pre] at hn
        by_cases huh : u = h
        · subst huh
          simp only [Function.update_self, Finset.mem_union] at hn
          rcases hn with hn0 | hn_obs
          · obtain ⟨q, t', F, a, hmem, hnF, hdel, i, hi, hti⟩ := hh_ok n hn0
            exact ⟨q, t', F, a, hsf.2.1 _ hmem, hnF, hdel, i, Nat.lt_succ_of_lt hi, hti⟩
          · obtain ⟨q, t', F, a, hmem, hnF, hdel, htN⟩ := hobs_ok rfl n hn_obs
            exact ⟨q, t', F, a, hsf.2.1 _ hmem, hnF, hdel, N, Nat.lt_succ_self N, htN⟩
        · simp only [Function.update_of_ne (Ne.symm huh)] at hn
          obtain ⟨q, t', F, a, hmem, hnF, hdel, i, hi, hti⟩ := hh_ok n hn
          exact ⟨q, t', F, a, hsf.2.1 _ hmem, hnF, hdel, i, Nat.lt_succ_of_lt hi, hti⟩
    have hhs_st : st.held w.sender = heldOfView (st.views w.sender) :=
      σ.held_eq_heldOfView w lookahead N w.sender
    change (st.step σ w lookahead).sentCount w.sender h
        = (sentOnLinkFromView σ w w.sender h ((st.step σ w lookahead).views w.sender)).1
      ∧ (∀ n ∈ (st.step σ w lookahead).held h,
          ∃ q t F a, (q, t, F) ∈ (sentOnLinkFromView σ w w.sender h
              ((st.step σ w lookahead).views w.sender)).2
            ∧ n ∈ F ∧ w.network.deliver w.sender h t q = some a
            ∧ (∃ i < N + 1, σ.eventTime w lookahead i = a))
      ∧ (∀ msg ∈ (st.step σ w lookahead).inFlight,
          msg.destination = h → ∀ n ∈ msg.frames,
            ∃ q t F, (q, t, F) ∈ (sentOnLinkFromView σ w w.sender h
                ((st.step σ w lookahead).views w.sender)).2
              ∧ n ∈ F ∧ w.network.deliver w.sender h t q = some msg.arrival)
    unfold State.step
    cases he : earliest (st.key w) st.due with
    | none =>
      refine ⟨ih_cnt, fun n hn => ?_, ih_inf⟩
      obtain ⟨q, t, F, a, h1, h2, h3, i, hi, h4⟩ := ih_held n hn
      exact ⟨q, t, F, a, h1, h2, h3, i, Nat.lt_succ_of_lt hi, h4⟩
    | some d =>
      dsimp only
      cases d with
      | handed b =>
        exact hhandle st w.sender (w.source.handed b) _ rfl rfl hhs_st ih_held
          (fun hEq => absurd hEq.symm hhs) ih_inf
      | asked r b =>
        exact hhandle st (w.host r) ((w.speaker r).asked b)
          (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
          rfl rfl hhs_st ih_held (fun _ _ hn => by simp [Observation.frames] at hn) ih_inf
      | arrival p =>
        dsimp only
        cases hm : st.inFlight[p]? with
        | none =>
          dsimp only
          refine ⟨ih_cnt, fun n hn => ?_, ih_inf⟩
          obtain ⟨q, t, F, a, h1, h2, h3, i, hi, h4⟩ := ih_held n hn
          exact ⟨q, t, F, a, h1, h2, h3, i, Nat.lt_succ_of_lt hi, h4⟩
        | some msg =>
          dsimp only
          have hmem_msg : msg ∈ st.inFlight := List.mem_of_getElem? hm
          have hev_N : σ.eventTime w lookahead N = msg.arrival := by
            unfold Solution.eventTime; rw [he]; simp only [State.key]
            change (Option.map InFlight.arrival st.inFlight[p]?).getD 0 = msg.arrival
            rw [hm]; rfl
          exact hhandle { st with inFlight := st.inFlight.eraseIdx p } msg.destination msg.arrival
            (.received msg.origin msg.contents msg.frames
              ((w.clock msg.destination).read msg.reached))
            rfl rfl hhs_st ih_held
            (fun hdest n hn => by
              simp only [Observation.frames] at hn
              obtain ⟨q, t', F, h1, h2, h3⟩ := ih_inf msg hmem_msg hdest n hn
              exact ⟨q, t', F, msg.arrival, h1, h2, h3, hev_N⟩)
            (fun msg' hm' => ih_inf msg' (List.mem_of_mem_eraseIdx hm'))
      | timer p =>
        dsimp only
        cases hu : st.timers[p]? with
        | none =>
          dsimp only
          refine ⟨ih_cnt, fun n hn => ?_, ih_inf⟩
          obtain ⟨q, t, F, a, h1, h2, h3, i, hi, h4⟩ := ih_held n hn
          exact ⟨q, t, F, a, h1, h2, h3, i, Nat.lt_succ_of_lt hi, h4⟩
        | some tm =>
          dsimp only
          exact hhandle { st with timers := st.timers.eraseIdx p } tm.host tm.time .timer
            rfl rfl hhs_st ih_held (fun _ _ hn => by simp [Observation.frames] at hn) ih_inf

/-- Budget link for `sentOnLinkFromView`: the sum of `F.card` over entries `(q, t, F)` in
`sentOnLinkFromView` with `t ∈ [t_lo, t_hi)` equals the corresponding sum of `Sent.frames` over
`st.sent` filtered to `(s, h)` and `t ∈ [t_lo, t_hi)`. -/
theorem sentOnLinkFromView_card_sum_eq [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (s h : H)
    (P : Time → Prop) [DecidablePred P] :
    ∀ N : ℕ,
      let st := σ.states w lookahead N
      (((sentOnLinkFromView σ w s h (st.views s)).2.filter fun x => P x.2.1).map
          fun x => x.2.2.card).sum
        = ((st.sent.filter fun x => x.origin = s ∧ x.destination = h ∧ P x.time).map
            Sent.frames).sum := by
  intro N
  have htimeAt_read : ∀ (u : H) (t : Time), (w.clock u).timeAt ((w.clock u).read t) = some t := by
    intro u t
    classical
    unfold Clock.timeAt
    have hex : ∃ x, (w.clock u).read x = (w.clock u).read t := ⟨t, rfl⟩
    rw [dite_eq_left hex, Option.some.injEq]
    exact (w.clock u).strictMono.injective (Classical.choose_spec hex)
  have hsend_step : ∀ (st₀ : State H R Msg) (u : H) (t : Time) (held_u : Finset ℕ)
      (l : List (H × Msg × Finset ℕ)) (r0 : ℕ × List (ℕ × Time × Finset ℕ)),
      ((r0.2.filter fun x => P x.2.1).map fun x => x.2.2.card).sum
        = ((st₀.sent.filter fun x => x.origin = s ∧ x.destination = h ∧ P x.time).map
            Sent.frames).sum →
      let r1 := if u = s then
          l.foldl (fun (acc : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
            if x.1 = h then (acc.1 + 1, acc.2 ++ [(acc.1, t, x.2.2.filter (· ∈ held_u))]) else acc)
            r0
        else r0
      ((r1.2.filter fun x => P x.2.1).map fun x => x.2.2.card).sum
        = (((st₀.sendAll w u t held_u l).sent.filter fun x =>
            x.origin = s ∧ x.destination = h ∧ P x.time).map Sent.frames).sum := by
    intro st₀ u t held_u l
    induction l generalizing st₀ with
    | nil =>
      intro r0 hr0
      dsimp only [State.sendAll, List.foldl_nil]
      split_ifs <;> exact hr0
    | cons x xs ihs =>
      intro r0 hr0
      simp only [State.sendAll, List.foldl_cons]
      set st1 := st₀.send w u t x.1 x.2.1 (x.2.2.filter (· ∈ held_u))
      set r0' := if u = s then
          (if x.1 = h then (r0.1 + 1, r0.2 ++ [(r0.1, t, x.2.2.filter (· ∈ held_u))]) else r0)
        else r0
      have hr0' : ((r0'.2.filter fun y => P y.2.1).map fun y => y.2.2.card).sum
          = ((st1.sent.filter fun y => y.origin = s ∧ y.destination = h ∧ P y.time).map
              Sent.frames).sum := by
        have hst1_sent : st1.sent = st₀.sent
            ++ [{ time := t, origin := u, destination := x.1,
                  frames := (x.2.2.filter (· ∈ held_u)).card }] := rfl
        rw [hst1_sent, List.filter_append, List.map_append, List.sum_append]
        by_cases hus : u = s
        · subst hus
          by_cases hxh : x.1 = h
          · subst hxh
            dsimp only [r0']
            simp only [ite_true, List.filter_append, List.map_append, List.sum_append, hr0]
            congr 1
            by_cases hPt : P t <;> simp [hPt]
          · dsimp only [r0']
            simp only [ite_true, hxh, ite_false, hr0]
            simp [hxh]
        · dsimp only [r0']
          simp only [hus, ite_false, hr0]
          simp [hus]
      have hres := ihs st1 r0' hr0'
      have heq : (if u = s then
            xs.foldl (fun (acc : ℕ × List (ℕ × Time × Finset ℕ)) (y : H × Msg × Finset ℕ) =>
              if y.1 = h then (acc.1
                + 1, acc.2 ++ [(acc.1, t, y.2.2.filter (· ∈ held_u))]) else acc)
              r0'
          else r0')
          = (if u = s then
            (x :: xs).foldl (fun (acc : ℕ × List (ℕ × Time × Finset ℕ)) (y : H × Msg × Finset ℕ) =>
              if y.1 = h then (acc.1
                + 1, acc.2 ++ [(acc.1, t, y.2.2.filter (· ∈ held_u))]) else acc)
              r0
          else r0) := by
        by_cases hus : u = s <;> simp [hus, r0']
      rwa [heq] at hres
  induction N with
  | zero => simp [Solution.states, State.start, sentOnLinkFromView, sentOnLinkFromViewAux]
  | succ N ih =>
    set st := σ.states w lookahead N
    have hhandle : ∀ (st₀ : State H R Msg) (u : H) (t : Time) (obs : Observation H R Msg),
        st₀.views s = st.views s → st₀.sent = st.sent →
        st₀.held s = heldOfView (st.views s) →
        (((sentOnLinkFromView σ w s h ((st₀.handle σ w lookahead u t obs).views s)).2.filter
            fun x => P x.2.1).map fun x => x.2.2.card).sum
          = (((st₀.handle σ w lookahead u t obs).sent.filter fun x =>
              x.origin = s ∧ x.destination = h ∧ P x.time).map Sent.frames).sum := by
      intro st₀ u t obs hvs hsent hhs'
      dsimp only [State.handle]
      set st_pre : State H R Msg := { st₀ with
        views := Function.update st₀.views u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])
        held := Function.update st₀.held u (st₀.held u ∪ obs.frames) }
      have hsf := hsend_step st_pre u t (st₀.held u ∪ obs.frames)
        (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends
        (sentOnLinkFromView σ w s h (st.views s)) (by dsimp only [st_pre]; rw [hsent]; exact ih)
      have hviews_s : (st_pre.sendAll w u t (st₀.held u ∪ obs.frames)
            (σ u (st₀.views u ++ [⟨(w.clock u).read t, obs⟩])).sends).views s
          = if u = s then st.views s ++ [⟨(w.clock s).read t, obs⟩] else st.views s := by
        rw [State.sendAll_views]; dsimp only [st_pre]
        by_cases hus : u = s
        · subst hus; simp [hvs]
        · simp [hus, Function.update_of_ne (Ne.symm hus), hvs]
      rw [hviews_s]
      by_cases hus : u = s
      · subst hus
        simp only [ite_true] at hsf ⊢
        rw [sentOnLinkFromView_concat, htimeAt_read]
        have hh' : heldOfView (st.views u ++ [⟨(w.clock u).read t, obs⟩])
            = st₀.held u ∪ obs.frames := by rw [heldOfView_concat, hhs']
        rw [hh']
        dsimp only
        rw [hvs] at hsf
        convert hsf
      · simp only [hus, ite_false] at hsf ⊢
        exact hsf
    have hhs_st : st.held s = heldOfView (st.views s) := σ.held_eq_heldOfView w lookahead N s
    change (((sentOnLinkFromView σ w s h ((st.step σ w lookahead).views s)).2.filter
        fun x => P x.2.1).map fun x => x.2.2.card).sum
      = (((st.step σ w lookahead).sent.filter fun x =>
          x.origin = s ∧ x.destination = h ∧ P x.time).map Sent.frames).sum
    unfold State.step
    cases earliest (st.key w) st.due with
    | none => exact ih
    | some d =>
      dsimp only
      cases d with
      | handed b => exact hhandle st w.sender (w.source.handed b) _ rfl rfl hhs_st
      | asked r b => exact hhandle st (w.host r) ((w.speaker r).asked b) _ rfl rfl hhs_st
      | arrival p =>
        dsimp only
        cases st.inFlight[p]? with
        | none => exact ih
        | some msg =>
          dsimp only
          exact hhandle { st with inFlight := st.inFlight.eraseIdx p } msg.destination msg.arrival
            _ rfl rfl hhs_st
      | timer p =>
        dsimp only
        cases st.timers[p]? with
        | none => exact ih
        | some tm =>
          dsimp only
          exact hhandle { st with timers := st.timers.eraseIdx p } tm.host tm.time .timer
            rfl rfl hhs_st

/-! ### 3C. Causal 1-RTT blind-transmission loss floor -/

/-! #### 3C.1 Deterministic untouched-frame, interval-progress, and Vitali packing bounds -/

/-- Frame `n` is touched before output sample `K` if some sample `j < K` plays a position
within strictly less than `1` frame of `n`. -/
def TouchedBefore (plays : ℕ → Option ℝ) (K n : ℕ) : Prop :=
  ∃ j < K, ∃ x : ℝ, plays j = some x ∧ |x - (n : ℝ)| < 1

/-- Frames `n` with `n + 1 ≤ maxPlayed plays K` that were never touched before sample `K`. -/
def untouchedPassed (plays : ℕ → Option ℝ) (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊maxPlayed plays K⌋₊ + 1)).filter fun n =>
    (n : ℝ) + 1 ≤ maxPlayed plays K ∧ ¬ TouchedBefore plays K n

/-- Exact 1-for-1 jump bound: every untouched frame strictly passed by `maxPlayed` plus
the current trailing silence length is paid by `firstFrames + missedBefore`. -/
theorem card_untouched_le_firstFrames_add_missed (plays : ℕ → Option ℝ)
    (hnn : ∀ k x, plays k = some x → 0 ≤ x) (K : ℕ) :
    (untouchedPassed plays K).card + trailing plays K
      ≤ firstFrames plays + missedBefore plays K := by
  classical
  induction K with
  | zero =>
    have hemp : untouchedPassed plays 0 = ∅ := by
      unfold untouchedPassed
      rw [Finset.filter_eq_empty_iff]
      intro n _ h
      have h0 : maxPlayed plays 0 = 0 := rfl
      rw [h0] at h
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [h.1]
    simp [hemp, trailing, missedBefore]
  | succ K ih =>
    cases hK : plays K with
    | none =>
      have hmp : maxPlayed plays (K + 1) = maxPlayed plays K := by
        simp [maxPlayed, hK]
      have hsub : untouchedPassed plays (K + 1) ⊆ untouchedPassed plays K := by
        intro n hn
        unfold untouchedPassed at hn ⊢
        rw [Finset.mem_filter] at hn ⊢
        rw [hmp] at hn
        refine ⟨hn.1, hn.2.1, fun ⟨j, hj, x, hpx, hax⟩ =>
          hn.2.2 ⟨j, Nat.lt_succ_of_lt hj, x, hpx, hax⟩⟩
      have hcard := Finset.card_le_card hsub
      rw [trailing_succ_none hK, missedBefore_succ, missedAt_of_none hK]
      omega
    | some y =>
      rw [trailing_succ_some hK, add_zero, missedBefore_succ]
      have hy0 : 0 ≤ y := hnn K y hK
      cases hl : lastPlayed plays K with
      | none =>
        have hnone_lt : ∀ j < K, plays j = none := eq_none_of_lastPlayed_none hl
        have hex : ∃ k, (plays k).isSome := ⟨K, by simp [hK]⟩
        have hfind : Nat.find hex = K := by
          refine le_antisymm (Nat.find_min' hex (by simp [hK])) ?_
          by_contra hlt
          have := hnone_lt (Nat.find hex) (not_le.mp hlt)
          have hs := Nat.find_spec hex
          rw [this] at hs; simp at hs
        have hff : firstFrames plays = ⌊y⌋₊ + 1 := by
          unfold firstFrames
          rw [dite_eq_left hex, hfind, hK]; rfl
        have hmp : maxPlayed plays (K + 1) = y := by
          have h0 : maxPlayed plays K = 0 := by
            clear hfind hff hex hK y hy0 ih
            induction K with
            | zero => rfl
            | succ m ihm =>
              have hm : plays m = none := hnone_lt m (Nat.lt_succ_self m)
              have hlt : ∀ j < m, plays j = none := fun j hj =>
                hnone_lt j (Nat.lt_succ_of_lt hj)
              rw [lastPlayed_succ_none hm] at hl
              simpa [maxPlayed, hm] using ihm hl hlt
          simp [maxPlayed, hK, h0, hy0]
        have hsub : untouchedPassed plays (K + 1) ⊆ Finset.range (⌊y⌋₊ + 1) := by
          unfold untouchedPassed; rw [hmp]; exact Finset.filter_subset _ _
        have hcard : (untouchedPassed plays (K + 1)).card ≤ ⌊y⌋₊ + 1 := by
          simpa using Finset.card_le_card hsub
        omega
      | some x =>
        obtain ⟨htr, hlast⟩ := lastPlayed_some hl
        have hx_le_mp : x ≤ maxPlayed plays K := le_maxPlayed hlast (by omega)
        rcases le_or_gt y (maxPlayed plays K) with hy_le | hy_gt
        · have hmp : maxPlayed plays (K + 1) = maxPlayed plays K := by
            simp [maxPlayed, hK, hy_le]
          have hsub : untouchedPassed plays (K + 1) ⊆ untouchedPassed plays K := by
            intro n hn
            unfold untouchedPassed at hn ⊢
            rw [Finset.mem_filter] at hn ⊢
            rw [hmp] at hn
            refine ⟨hn.1, hn.2.1, fun ⟨j, hj, z, hpz, haz⟩ =>
              hn.2.2 ⟨j, Nat.lt_succ_of_lt hj, z, hpz, haz⟩⟩
          have hcard := Finset.card_le_card hsub
          omega
        · have hmp : maxPlayed plays (K + 1) = y := by
            simp [maxPlayed, hK, hy_gt.le]
          set D := untouchedPassed plays (K + 1) \ untouchedPassed plays K
          have hcard_split : (untouchedPassed plays (K + 1)).card
              ≤ (untouchedPassed plays K).card + D.card := by
            have hsub : untouchedPassed plays (K + 1) ⊆ untouchedPassed plays K ∪ D := by
              intro n hn
              by_cases hmem : n ∈ untouchedPassed plays K
              · exact Finset.mem_union_left _ hmem
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn, hmem⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hD_le : D.card ≤ trailing plays K + missedAt plays K := by
            by_cases hne : D.Nonempty
            · set a := D.min' hne
              set b := D.max' hne
              have haD : a ∈ D := Finset.min'_mem D hne
              have hbD : b ∈ D := Finset.max'_mem D hne
              have hab : a ≤ b := Finset.min'_le D b hbD
              have hD_sub : D ⊆ Finset.Icc a b := fun n hn =>
                Finset.mem_Icc.mpr ⟨Finset.min'_le D n hn, Finset.le_max' D n hn⟩
              have hD_card : D.card ≤ b - a + 1 := by
                have := Finset.card_le_card hD_sub
                rw [Nat.card_Icc] at this; omega
              have ha_in : a ∈ untouchedPassed plays (K + 1) := (Finset.mem_sdiff.mp haD).1
              have ha_out : a ∉ untouchedPassed plays K := (Finset.mem_sdiff.mp haD).2
              have hb_in : b ∈ untouchedPassed plays (K + 1) := (Finset.mem_sdiff.mp hbD).1
              have ha_ntK1 : ¬ TouchedBefore plays (K + 1) a := by
                unfold untouchedPassed at ha_in; exact (Finset.mem_filter.mp ha_in).2.2
              have ha_ntK : ¬ TouchedBefore plays K a := fun ⟨j, hj, z, hpz, haz⟩ =>
                ha_ntK1 ⟨j, Nat.lt_succ_of_lt hj, z, hpz, haz⟩
              have ha_gt_mp : maxPlayed plays K < (a : ℝ) + 1 := by
                by_contra hle
                push Not at hle
                apply ha_out
                unfold untouchedPassed
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_range.mpr ?_, hle, ha_ntK⟩
                have hmp_nn : 0 ≤ maxPlayed plays K := maxPlayed_nonneg plays K
                have ha_le_fl : a ≤ ⌊maxPlayed plays K⌋₊ :=
                  (Nat.le_floor_iff hmp_nn).mpr (by linarith)
                omega
              have ha_far_x : 1 ≤ |x - (a : ℝ)| := by
                by_contra hlt
                exact ha_ntK ⟨K - 1 - trailing plays K, by omega, x, hlast, not_le.mp hlt⟩
              have hx1_le_a : x + 1 ≤ (a : ℝ) := by
                have hxa : x - (a : ℝ) < 1 := by linarith
                rcases le_or_gt 0 (x - (a : ℝ)) with hnn' | hneg'
                · rw [abs_of_nonneg hnn'] at ha_far_x; linarith
                · rw [abs_of_neg hneg'] at ha_far_x; linarith
              have hb1_le_y : (b : ℝ) + 1 ≤ y := by
                unfold untouchedPassed at hb_in
                rw [hmp] at hb_in
                exact (Finset.mem_filter.mp hb_in).2.1
              have hba_real : ((b - a + 1 : ℕ) : ℝ) ≤ y - x - 1 := by
                rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
                linarith
              have hba_int : ((b - a + 1 : ℕ) : ℤ) ≤ ⌊y - x - 1⌋ :=
                Int.le_floor.mpr (by exact_mod_cast hba_real)
              have hmiss := missedAt_of_lastPlayed hK hl
              omega
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              exact Nat.zero_le _
          omega

/-- Monotone interval-progress bound: whenever `plays k₀ = some x₀` and `k₀ ≤ k₁`,
the net progress shortfall `s * (k₁ - k₀) - (maxPlayed (k₁ + 1) - x₀)` is paid by
`(1 + 2 * s) * (missedBefore (k₁ + 1) - missedBefore (k₀ + 1))`. -/
theorem interval_progress_le_missed {plays : ℕ → Option ℝ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y →
      x < y → y < x + 2 → x + s ≤ y)
    {k₀ k₁ : ℕ} {x₀ : ℝ} (hk₀ : plays k₀ = some x₀) (hle : k₀ ≤ k₁) :
    s * ((k₁ : ℝ) - k₀) - (maxPlayed plays (k₁ + 1) - x₀)
      ≤ (1 + 2 * s) * ((missedBefore plays (k₁ + 1) : ℝ) - missedBefore plays (k₀ + 1)) := by
  let Ψ : ℕ → ℝ := fun j =>
    (lastPlayed plays (j + 1)).getD 0
      + (1 + 2 * s) * (missedBefore plays (j + 1) : ℝ)
      - (if 0 < trailing plays (j + 1) then s else 0)
      - s * (j : ℝ)
  have hstep : ∀ j, (lastPlayed plays (j + 1)).isSome → Ψ j ≤ Ψ (j + 1) := by
    intro j hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    dsimp only [Ψ]
    rw [hx, Option.getD_some, missedBefore_succ (K := j + 1)]
    cases hp : plays (j + 1) with
    | none =>
      rw [lastPlayed_succ_none hp, hx, Option.getD_some,
        trailing_succ_none hp, missedAt_of_none hp]
      have hposT : 0 < trailing plays (j + 1) + 1 := Nat.succ_pos _
      rw [ite_eq_left hposT]
      have hind_nn : 0 ≤ if 0 < trailing plays (j + 1) then s else 0 := by
        split_ifs <;> linarith
      push_cast
      linarith
    | some y =>
      rw [lastPlayed_succ_some hp, Option.getD_some, trailing_succ_some hp]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hmiss := missedAt_of_lastPlayed hp hx
      have hmiss_nn : (0 : ℝ) ≤ (missedAt plays (j + 1) : ℝ) := Nat.cast_nonneg _
      have hind_nn : 0 ≤ if 0 < trailing plays (j + 1) then s else 0 := by
        split_ifs <;> linarith
      push_cast
      by_cases hge2 : x + 2 ≤ y
      · nlinarith
      · by_cases hle0 : y ≤ x
        · have hfl_ge1 : (1 : ℤ) ≤ ⌊1 - (y - x)⌋ := Int.le_floor.mpr (by push_cast; linarith)
          have hfl_gt : -(y - x) < (⌊1 - (y - x)⌋ : ℝ) := by
            linarith [Int.lt_floor_add_one (1 - (y - x))]
          have hm_ge_fl : (⌊1 - (y - x)⌋ : ℝ) ≤ (missedAt plays (j + 1) : ℝ) := by
            rw [hmiss]; push_cast
            have h1 : (⌊1 - (y - x)⌋ : ℝ) = ((⌊1 - (y - x)⌋.toNat : ℕ) : ℝ) := by
              exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
            linarith [Nat.cast_nonneg (α := ℝ) ((⌊y - x - 1⌋ - (trailing plays (j + 1) : ℤ)).toNat)]
          have hm_ge1 : (1 : ℝ) ≤ (missedAt plays (j + 1) : ℝ) := by
            exact le_trans (by exact_mod_cast hfl_ge1) hm_ge_fl
          nlinarith
        · push Not at hge2 hle0
          by_cases hT0 : 0 < trailing plays (j + 1)
          · rw [ite_eq_left hT0]
            nlinarith
          · have hT_eq : trailing plays (j + 1) = 0 := Nat.eq_zero_of_not_pos hT0
            obtain ⟨_, hlast⟩ := lastPlayed_some hx
            rw [hT_eq] at hlast
            have hj_eq : j + 1 - 1 - 0 = j := by omega
            rw [hj_eq] at hlast
            have hstep_s : x + s ≤ y := hslow j x y hlast hp hle0 hge2
            nlinarith
  have hmono : ∀ m, k₀ ≤ m → (lastPlayed plays (m + 1)).isSome ∧ Ψ k₀ ≤ Ψ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      exact ⟨by rw [lastPlayed_succ_some hk₀]; rfl, le_rfl⟩
    | succ m hm' ih =>
      have hsome' : (lastPlayed plays (m + 1 + 1)).isSome := by
        cases hp : plays (m + 1) with
        | none => rw [lastPlayed_succ_none hp]; exact ih.1
        | some y => rw [lastPlayed_succ_some hp]; rfl
      exact ⟨hsome', ih.2.trans (hstep m ih.1)⟩
  obtain ⟨hsome1, hΨ⟩ := hmono k₁ hle
  obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp hsome1
  have hx₁_le : x₁ ≤ maxPlayed plays (k₁ + 1) := by
    obtain ⟨htr, hlast⟩ := lastPlayed_some hx₁
    exact le_maxPlayed hlast (by omega)
  dsimp only [Ψ] at hΨ
  rw [lastPlayed_succ_some hk₀, Option.getD_some, trailing_succ_some hk₀, hx₁, Option.getD_some]
    at hΨ
  simp only [lt_self_iff_false, ↓reduceIte] at hΨ
  have hind_nn : 0 ≤ if 0 < trailing plays (k₁ + 1) then s else 0 := by
    split_ifs <;> linarith
  linarith

/-- Greedy left-to-right Vitali packing on `Finset ℕ`: extracts a subset `P ⊆ E` whose
elements are pairwise separated by strictly more than `L`, with `E.card ≤ (L + 1) * P.card`. -/
private theorem greedy_vitali_pack (E : Finset ℕ) (L : ℕ) :
    ∃ P ⊆ E, (∀ a ∈ P, ∀ b ∈ P, a < b → a + L < b) ∧ E.card ≤ (L + 1) * P.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hne : E.Nonempty
    · set m := E.min' hne
      have hmE : m ∈ E := Finset.min'_mem E hne
      set E' := E.filter fun x => m + L < x
      have hE'_sub : E' ⊆ E := Finset.filter_subset _ _
      have hm_not : m ∉ E' := by
        intro hm'; have := (Finset.mem_filter.mp hm').2; omega
      have hE'_lt : E'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hE'_sub, fun heq => hm_not (heq ▸ hmE)⟩)
      obtain ⟨P', hP'_sub, hP'_sep, hP'_card⟩ := ih E'.card hE'_lt E' rfl
      refine ⟨insert m P', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmE
        · exact hE'_sub (hP'_sub hx')
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · omega
          · exact (Finset.mem_filter.mp (hP'_sub hb')).2
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · have := Finset.min'_le E a (hE'_sub (hP'_sub ha')); omega
          · exact hP'_sep a ha' b hb' hab
      · have hm_not_P' : m ∉ P' := fun hm' => hm_not (hP'_sub hm')
        rw [Finset.card_insert_of_notMem hm_not_P']
        have hdiff_sub : E \ E' ⊆ Finset.Icc m (m + L) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          refine Finset.mem_Icc.mpr ⟨Finset.min'_le E x hx.1, ?_⟩
          by_contra hgt
          exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, not_le.mp hgt⟩)
        have hdiff_card : (E \ E').card ≤ L + 1 := by
          have := Finset.card_le_card hdiff_sub
          rwa [Nat.card_Icc, show m + L + 1 - m = L + 1 by omega] at this
        have hsplit : E.card = E'.card + (E \ E').card := by
          have := Finset.card_sdiff_add_card_eq_card hE'_sub; omega
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hcard ⊢
      exact ⟨∅, Finset.Subset.refl _, fun _ h => by simp at h, by simp [← hcard]⟩

/-- Pre-cover low-buffer threshold below which an untouched frame over `R_cyc` forces
`Ω(m.rate * R_cyc)` missed samples. -/
def blindBufThreshold (m : Told H R) (u α R_cyc : ℝ) : ℝ :=
  α * (1 - u) * Real.exp (-(2 * m.clockTolerance)) * R_cyc
    - (2 + Real.exp (2 * m.clockTolerance)) / (m.rate * Real.exp m.clockTolerance)

/-- Effective sample-time low-buffer threshold incorporating the `M_gap` sample-to-frame
shift `2 * (⌊exp(2κ)⌋₊ + 1) * Δ₀`. -/
def blindBufThresholdEff (m : Told H R) (u α R_cyc : ℝ) : ℝ :=
  blindBufThreshold m u α R_cyc
    - 2 * ((⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1 : ℕ) : ℝ)
      * (Real.exp m.clockTolerance / m.rate)

theorem blindBufThresholdEff_le (m : Told H R) (u α R_cyc : ℝ) :
    blindBufThresholdEff m u α R_cyc ≤ blindBufThreshold m u α R_cyc := by
  unfold blindBufThresholdEff
  have h1 : (0 : ℝ) ≤ 2 * ((⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1 : ℕ) : ℝ)
      * (Real.exp m.clockTolerance / m.rate) := by
    have := m.rate_pos; positivity
  linarith

/-- Vitali-packing missed-sample yield per untouched low-buffer frame in case `E₂`. -/
def blindVitaliCoeff (m : Told H R) (u α R_cyc : ℝ) : ℝ :=
  ((1 - α) * (1 - u) * m.rate * Real.exp (-m.clockTolerance) * R_cyc)
    / ((1 + 2 * (1 - u)) * (R_cyc * m.rate * Real.exp m.clockTolerance + 2))

/-- Combined missed-sample yield per untouched low-buffer frame across both `E₁` (skipped
or replayed frames) and `E₂` (Vitali-packed stalls). -/
def blindDropToMissCoeff (m : Told H R) (u α R_cyc : ℝ) : ℝ :=
  1 / ((1 + 4 * (2 + 1 / (1 - u))) + 1 / blindVitaliCoeff m u α R_cyc)

/-- Net missed-sample yield per unit low-buffer time after absorbing the non-`GoodStep`
sample-to-frame cover overhead `M_gap * 2 * (2 + 1 / (1 - u))`. -/
def blindEffCoeff (m : Told H R) (u α R_cyc : ℝ) : ℝ :=
  1 / (1 / blindDropToMissCoeff m u α R_cyc
    + ((⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 + 1 / (1 - u))))

theorem blindVitaliCoeff_pos (m : Told H R) {u α R_cyc : ℝ}
    (hu1 : u < 1) (hα1 : α < 1) (hR : 0 < R_cyc) :
    0 < blindVitaliCoeff m u α R_cyc := by
  unfold blindVitaliCoeff
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrate : 0 < m.rate := m.rate_pos
  positivity

theorem blindDropToMissCoeff_pos (m : Told H R) {u α R_cyc : ℝ}
    (hu1 : u < 1) (hα1 : α < 1) (hR : 0 < R_cyc) :
    0 < blindDropToMissCoeff m u α R_cyc := by
  unfold blindDropToMissCoeff
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hv : 0 < blindVitaliCoeff m u α R_cyc := blindVitaliCoeff_pos m hu1 hα1 hR
  positivity

theorem blindDropToMissCoeff_le_inv13 (m : Told H R) {u α R_cyc : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α < 1) (hR : 0 < R_cyc) :
    blindDropToMissCoeff m u α R_cyc ≤ 1 / 13 := by
  unfold blindDropToMissCoeff
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hinv : 1 ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ h1u]; linarith
  have hv : 0 < 1 / blindVitaliCoeff m u α R_cyc :=
    div_pos zero_lt_one (blindVitaliCoeff_pos m hu1 hα1 hR)
  have hden : 13 ≤ (1 + 4 * (2 + 1 / (1 - u))) + 1 / blindVitaliCoeff m u α R_cyc := by linarith
  exact one_div_le_one_div_of_le (by norm_num) hden

theorem blindEffCoeff_pos (m : Told H R) {u α R_cyc : ℝ}
    (hu1 : u < 1) (hα1 : α < 1) (hR : 0 < R_cyc) :
    0 < blindEffCoeff m u α R_cyc := by
  unfold blindEffCoeff
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hc : 0 < blindDropToMissCoeff m u α R_cyc := blindDropToMissCoeff_pos m hu1 hα1 hR
  positivity

theorem blindEffCoeff_le_dropToMiss (m : Told H R) {u α R_cyc : ℝ}
    (hu1 : u < 1) (hα1 : α < 1) (hR : 0 < R_cyc) :
    blindEffCoeff m u α R_cyc ≤ blindDropToMissCoeff m u α R_cyc := by
  unfold blindEffCoeff
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hc : 0 < blindDropToMissCoeff m u α R_cyc := blindDropToMissCoeff_pos m hu1 hα1 hR
  have hinv_pos : 0 < 1 / blindDropToMissCoeff m u α R_cyc := div_pos zero_lt_one hc
  have hge : 1 / blindDropToMissCoeff m u α R_cyc
      ≤ 1 / blindDropToMissCoeff m u α R_cyc
        + ((⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 + 1 / (1 - u))) := by
    have : 0 ≤ ((⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 + 1 / (1 - u))) := by
      positivity
    linarith
  simpa [one_div_one_div] using one_div_le_one_div_of_le hinv_pos hge

theorem measurable_blindBufThresholdEff (m : Told H R) (u α : ℝ) :
    Measurable fun R_cyc : ℝ => blindBufThresholdEff m u α R_cyc := by
  unfold blindBufThresholdEff blindBufThreshold
  exact ((measurable_const.mul measurable_id).sub measurable_const).sub measurable_const

theorem measurable_blindEffCoeff (m : Told H R) (u α : ℝ) :
    Measurable fun R_cyc : ℝ => blindEffCoeff m u α R_cyc := by
  unfold blindEffCoeff blindDropToMissCoeff blindVitaliCoeff
  have hv : Measurable fun R_cyc : ℝ =>
      ((1 - α) * (1 - u) * m.rate * Real.exp (-m.clockTolerance) * R_cyc)
        / ((1 + 2 * (1 - u)) * (R_cyc * m.rate * Real.exp m.clockTolerance + 2)) :=
    (measurable_const.mul measurable_id).div
      (measurable_const.mul (((measurable_id.mul measurable_const).mul measurable_const).add
        measurable_const))
  have hc : Measurable fun R_cyc : ℝ =>
      1 / ((1 + 4 * (2 + 1 / (1 - u))) + 1 / (((1 - α) * (1 - u) * m.rate
        * Real.exp (-m.clockTolerance) * R_cyc)
        / ((1 + 2 * (1 - u)) * (R_cyc * m.rate * Real.exp m.clockTolerance + 2)))) :=
    measurable_const.div (measurable_const.add (measurable_const.div hv))
  exact measurable_const.div ((measurable_const.div hc).add measurable_const)

/-- Deterministic causal blind-miss bound: every set `E ⊆ Ico N₀ N₁` of frames whose pre-arrival
buffer is below `blindBufThreshold m u α R_cyc` and that remain untouched through
`t_n + δ_fwd + R_cyc` satisfies
`blindDropToMissCoeff * E.card ≤ (firstFrames + 2) + missedBefore (K_T + 1)`. -/
theorem card_blindMiss_le_missedBefore [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    {r : Fin R} {plays : ℕ → Option ℝ} {u α : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α < 1)
    (hnn : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y →
      x < y → y < x + 2 → x + (1 - u) ≤ y)
    {N₀ N₁ K_T : ℕ} {E : Finset ℕ}
    (hE_sub : E ⊆ Finset.Ico N₀ N₁)
    (hN₀_gt : d.outAt f r 0 < d.captureAt f N₀ + fwdDelay m f d m.sender (m.host r))
    (hK_T : ∀ n ∈ E,
      outSampleFromM m f d r (d.captureAt f n + fwdDelay m f d m.sender (m.host r)
        + minCycleRtt m f d m.sender (m.host r)) ≤ K_T)
    (hE_good : ∀ n ∈ E,
      let δ_fwd := fwdDelay m f d m.sender (m.host r)
      let R_cyc := minCycleRtt m f d m.sender (m.host r)
      let k_pre := outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
      let k_end := outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
      (∃ x, plays k_pre = some x ∧ bufAtM m f d r k_pre x < blindBufThreshold m u α R_cyc)
        ∧ ¬ TouchedBefore plays (k_end + 1) n) :
    blindDropToMissCoeff m u α (minCycleRtt m f d m.sender (m.host r)) * (E.card : ℝ)
      ≤ ((firstFrames plays + 2 : ℕ) : ℝ) + (missedBefore plays (K_T + 1) : ℝ) := by
  classical
  set s_h := m.sender
  set h := m.host r
  set δ_fwd := fwdDelay m f d s_h h
  set R_cyc := minCycleRtt m f d s_h h
  set B_thr := blindBufThreshold m u α R_cyc
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set p₀ := Real.exp (-m.clockTolerance) / m.rate
  set s := 1 - u
  have hs0 : 0 < s := sub_pos.mpr hu1
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hR_pos : 0 < R_cyc := minCycleRtt_pos hd s_h h
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos _) m.rate_pos
  let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
  let k_end : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
  set E₁ := E.filter fun n : ℕ => (n : ℝ) + 1 ≤ maxPlayed plays (k_end n + 1)
  set E₂ := E.filter fun n : ℕ => ¬ ((n : ℝ) + 1 ≤ maxPlayed plays (k_end n + 1))
  have hE_card : E.card = E₁.card + E₂.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- Helper: `outAt` and `captureAt` step-difference bounds.
  have hout_diff_ub : ∀ a b : ℕ, a ≤ b →
      d.outAt f r b - d.outAt f r a ≤ ((b - a : ℕ) : ℝ) * Δ₀ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab' ih =>
      have hstep := (hd.outAt_succ_sub_bounds r b).2
      have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        rw [show b + 1 - a = (b - a) + 1 by omega]; push_cast; ring
      rw [hcast]; linarith
  have hcap_diff_lb : ∀ a b : ℕ, a ≤ b →
      ((b - a : ℕ) : ℝ) * p₀ ≤ d.captureAt f b - d.captureAt f a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab' ih =>
      have hstep := (hd.captureAt_succ_sub_bounds b).1
      have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        rw [show b + 1 - a = (b - a) + 1 by omega]; push_cast; ring
      rw [hcast]; linarith
  -- Bound `E₁.card`: split by `¬ TouchedBefore plays K_T n` vs replayed at some `j < K_T`.
  have hE₁_le : (E₁.card : ℝ)
      ≤ ((firstFrames plays + 2 : ℕ) : ℝ)
        + (1 + 4 * (2 + 1 / s)) * (missedBefore plays (K_T + 1) : ℝ) := by
    set E₁a := E₁.filter fun n : ℕ => ¬ TouchedBefore plays K_T n
    set E₁b := E₁.filter fun n : ℕ => TouchedBefore plays K_T n
    have hE₁_split : E₁.card = E₁a.card + E₁b.card := by
      have h := Finset.card_filter_add_card_filter_not (s := E₁)
        (p := fun n : ℕ => TouchedBefore plays K_T n)
      dsimp only [E₁a, E₁b]; omega
    have hE₁a_sub : E₁a ⊆ untouchedPassed plays K_T := by
      intro n hn
      have hn1 : n ∈ E₁ := (Finset.mem_filter.mp hn).1
      have hnt : ¬ TouchedBefore plays K_T n := (Finset.mem_filter.mp hn).2
      have hnE : n ∈ E := (Finset.mem_filter.mp hn1).1
      have hmp_le : (n : ℝ) + 1 ≤ maxPlayed plays (k_end n + 1) := (Finset.mem_filter.mp hn1).2
      have hke_pos : 1 ≤ outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) := by
        have hnN₀ : N₀ ≤ n := (Finset.mem_Ico.mp (hE_sub hnE)).1
        have hcap_m : d.captureAt f N₀ ≤ d.captureAt f n := by
          have := hcap_diff_lb N₀ n hnN₀
          have : (0 : ℝ) ≤ ((n - N₀ : ℕ) : ℝ) * p₀ := by positivity
          linarith
        exact (outSampleFromM_bounds hd r (by linarith)).1
      have hke_le_KT : k_end n + 1 ≤ K_T := by
        have h1 := hK_T n hnE; dsimp only [k_end]; omega
      have hmp_KT : (n : ℝ) + 1 ≤ maxPlayed plays K_T :=
        hmp_le.trans (maxPlayed_mono plays hke_le_KT)
      unfold untouchedPassed
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr ?_, hmp_KT, hnt⟩
      have hmp_nn : 0 ≤ maxPlayed plays K_T := maxPlayed_nonneg plays K_T
      have hle_fl : n ≤ ⌊maxPlayed plays K_T⌋₊ := (Nat.le_floor_iff hmp_nn).mpr (by linarith)
      omega
    have hE₁a_card : E₁a.card ≤ firstFrames plays + missedBefore plays (K_T + 1) := by
      have h1 := Finset.card_le_card hE₁a_sub
      have h2 := card_untouched_le_firstFrames_add_missed plays hnn K_T
      have h3 : missedBefore plays K_T ≤ missedBefore plays (K_T + 1) :=
        missedBefore_mono plays (Nat.le_succ K_T)
      omega
    -- Every `n ∈ E₁b` is touched at some `j < K_T` with `¬ GoodStep plays j`, and `n ∈ {⌊y⌋₊,
    -- ⌊y⌋₊+1}`.
    set Bad := (Finset.range K_T).filter fun j => ¬ GoodStep plays j
    have hE₁b_sub : E₁b ⊆ Bad.biUnion fun j =>
        match plays j with | some y => {⌊y⌋₊, ⌊y⌋₊ + 1} | none => ∅ := by
      intro n hn
      have hn1 : n ∈ E₁ := (Finset.mem_filter.mp hn).1
      obtain ⟨j, hj, y, hpy, hay⟩ := (Finset.mem_filter.mp hn).2
      have hnE : n ∈ E := (Finset.mem_filter.mp hn1).1
      have hmp_le : (n : ℝ) + 1 ≤ maxPlayed plays (k_end n + 1) := (Finset.mem_filter.mp hn1).2
      have hnt_end := (hE_good n hnE).2
      have hke_le_j : k_end n + 1 ≤ j := by
        by_contra hlt
        exact hnt_end ⟨j, not_le.mp hlt, y, hpy, hay⟩
      have hy_lt_mp : y < maxPlayed plays j := by
        have h1 : y < (n : ℝ) + 1 := by linarith [(abs_lt.mp hay).2]
        exact h1.trans_le (hmp_le.trans (maxPlayed_mono plays hke_le_j))
      have hnotG : ¬ GoodStep plays j := by
        intro hG
        obtain ⟨_, z, _, hz, _, _, hmp_lt⟩ := hG.2.1
        have hj1 : j - 1 + 1 = j := by omega
        rw [hj1, hpy] at hz
        cases hz
        rw [hj1] at hmp_lt
        linarith
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hnotG⟩, ?_⟩
      rw [hpy]
      have hy0 : 0 ≤ y := hnn j y hpy
      have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      have hlt_fl : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h1 : (n : ℝ) < (⌊y⌋₊ : ℝ) + 2 := by linarith [(abs_lt.mp hay).1]
      have h2 : (⌊y⌋₊ : ℝ) < (n : ℝ) + 1 := by linarith [(abs_lt.mp hay).2]
      have hn1' : n < ⌊y⌋₊ + 2 := by exact_mod_cast h1
      have hn2' : ⌊y⌋₊ < n + 1 := by exact_mod_cast h2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hE₁b_card : E₁b.card ≤ 2 * Bad.card := by
      let f_pair : ℕ → Finset ℕ := fun j =>
        match plays j with | some y => {⌊y⌋₊, ⌊y⌋₊ + 1} | none => ∅
      calc E₁b.card
          ≤ (Bad.biUnion f_pair).card := Finset.card_le_card hE₁b_sub
        _ ≤ ∑ j ∈ Bad, (f_pair j).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Bad, 2 := Finset.sum_le_sum fun j _ => by
            dsimp only [f_pair]
            cases plays j with
            | none => simp
            | some y => exact Finset.card_le_two
        _ = 2 * Bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hBad_le := card_not_goodStep_le hs0 hnn hslow K_T
    have h1 : (E₁a.card : ℝ) ≤ (firstFrames plays : ℝ) + (missedBefore plays (K_T + 1) : ℝ) := by
      exact_mod_cast hE₁a_card
    have h2 : (E₁b.card : ℝ) ≤ 2 * (Bad.card : ℝ) := by exact_mod_cast hE₁b_card
    rw [hE₁_split]; push_cast
    linarith
  -- Bound `E₂.card` via `greedy_vitali_pack` + `interval_progress_le_missed`!
  have hE₂_le : blindVitaliCoeff m u α R_cyc * (E₂.card : ℝ)
      ≤ (missedBefore plays (K_T + 1) : ℝ) := by
    set L : ℕ := ⌈R_cyc * m.rate * Real.exp m.clockTolerance⌉₊
    obtain ⟨P, hP_sub, hP_sep, hP_card⟩ := greedy_vitali_pack E₂ L
    -- Each `n ∈ E₂` yields `(1 - α) * s * m.rate * exp(-κ) * R_cyc / (1 + 2*s)` missed samples
    -- in `[k_pre n + 1, k_end n + 1)`.
    have hper_n : ∀ n ∈ E₂,
        ((1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc) / (1 + 2 * s)
          ≤ (missedBefore plays (k_end n + 1) : ℝ) - missedBefore plays (k_pre n + 1) := by
      intro n hn₂
      have hnE : n ∈ E := (Finset.mem_filter.mp hn₂).1
      have hmp_lt : maxPlayed plays (k_end n + 1) < (n : ℝ) + 1 :=
        lt_of_not_ge (Finset.mem_filter.mp hn₂).2
      obtain ⟨⟨x₀, hx₀, hbuf_lt⟩, _⟩ := hE_good n hnE
      have hnN₀ : N₀ ≤ n := (Finset.mem_Ico.mp (hE_sub hnE)).1
      have hcap_ge : d.captureAt f N₀ ≤ d.captureAt f n := by
        have := hcap_diff_lb N₀ n hnN₀
        have : (0 : ℝ) ≤ ((n - N₀ : ℕ) : ℝ) * p₀ := by positivity
        linarith
      have hpre_b := outSampleFromM_bounds hd r (t := d.captureAt f n + δ_fwd) (by linarith)
      have hend_b := outSampleFromM_bounds hd r (t := d.captureAt f n + δ_fwd + R_cyc)
        (by linarith)
      have hpre_eq : k_pre n + 1 = outSampleFromM m f d r (d.captureAt f n + δ_fwd) := by
        dsimp only [k_pre]; have := hpre_b.1; omega
      have hend_eq : k_end n + 1 = outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) := by
        dsimp only [k_end]; have := hend_b.1; omega
      have hk_le : k_pre n ≤ k_end n := by
        have h1 : outSampleFromM m f d r (d.captureAt f n + δ_fwd)
            ≤ outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) := by
          by_contra hgt
          have hlt := outAt_lt_of_lt_outSampleFromM hd r (d.captureAt f n + δ_fwd) (not_le.mp hgt)
          have hge := le_outAt_outSampleFromM hd r (d.captureAt f n + δ_fwd + R_cyc)
          linarith
        dsimp only [k_pre, k_end]; omega
      -- Step count lower bound: `k_end n - k_pre n ≥ R_cyc * m.rate * exp(-κ) - 1`.
      have hout_pre_lt : d.outAt f r (k_pre n) < d.captureAt f n + δ_fwd := hpre_b.2.1
      have hout_pre_ge : d.captureAt f n + δ_fwd - Δ₀ ≤ d.outAt f r (k_pre n) := hpre_b.2.2.1
      have hout_end_ge : d.captureAt f n + δ_fwd + R_cyc - Δ₀ ≤ d.outAt f r (k_end n) :=
        hend_b.2.2.1
      have hdiff_k : R_cyc - Δ₀ ≤ ((k_end n : ℝ) - k_pre n) * Δ₀ := by
        have h1 := hout_diff_ub (k_pre n) (k_end n) hk_le
        rw [Nat.cast_sub hk_le] at h1
        linarith
      have hk_gap : R_cyc * m.rate * Real.exp (-m.clockTolerance) - 1
          ≤ (k_end n : ℝ) - k_pre n := by
        have h1 := (div_le_iff₀ hΔ₀).mpr hdiff_k
        have hrew : (R_cyc - Δ₀) / Δ₀ = R_cyc * m.rate * Real.exp (-m.clockTolerance) - 1 := by
          dsimp only [Δ₀]
          rw [sub_div, div_self hΔ₀.ne']
          have hexp : (Real.exp m.clockTolerance)⁻¹ = Real.exp (-m.clockTolerance) :=
            (Real.exp_neg _).symm
          rw [div_div_eq_mul_div, div_eq_mul_inv, hexp]
        linarith
      -- Position gap upper bound: `maxPlayed (k_end n + 1) - x₀ < B_thr * m.rate * exp κ + exp(2κ)
      -- + 1`.
      have hδ_ge : d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ δ_fwd := by
        dsimp only [δ_fwd, fwdDelay, fwdDelayOf, s_h, h]
        exact le_rfl
      have hbuf_ge : d.outAt f r (k_pre n) - d.captureAt f ⌊x₀⌋₊ - δ_fwd
          ≤ bufAtM m f d r (k_pre n) x₀ := by
        unfold bufAtM
        rw [Draw.outAtM_eq hd, Draw.captureAtM_eq hd]
        exact (by linarith : _ ≤ d.outAt f r (k_pre n) - d.captureAt f ⌊x₀⌋₊
          - d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)).trans (le_max_left _ _)
      have hcap_gap : d.captureAt f n - d.captureAt f ⌊x₀⌋₊ < B_thr + Δ₀ := by linarith
      have hx₀_nn : 0 ≤ x₀ := hnn (k_pre n) x₀ hx₀
      have hB_pos : 0 < B_thr + Δ₀ := by
        have h0 : 0 ≤ bufAtM m f d r (k_pre n) x₀ := bufAtM_nonneg m f d r (k_pre n) x₀
        linarith
      have hnx₀ : (n : ℝ) - x₀ ≤ B_thr * m.rate * Real.exp m.clockTolerance
          + Real.exp (2 * m.clockTolerance) := by
        rcases le_or_gt n ⌊x₀⌋₊ with hle_fl | hgt_fl
        · have h1 : (n : ℝ) ≤ x₀ := (by exact_mod_cast hle_fl : (n : ℝ) ≤ ⌊x₀⌋₊).trans
            (Nat.floor_le hx₀_nn)
          have h2 : 0 ≤ B_thr * m.rate * Real.exp m.clockTolerance
              + Real.exp (2 * m.clockTolerance) := by
            have h3 : (B_thr + Δ₀) * (m.rate * Real.exp m.clockTolerance)
                = B_thr * m.rate * Real.exp m.clockTolerance + Real.exp (2 * m.clockTolerance) := by
              dsimp only [Δ₀]
              have hne : m.rate ≠ 0 := m.rate_pos.ne'
              have he2 : Real.exp m.clockTolerance * Real.exp m.clockTolerance
                  = Real.exp (2 * m.clockTolerance) := by
                rw [← Real.exp_add]; congr 1; ring
              field_simp [hne]; linarith
            have : 0 ≤ (B_thr + Δ₀) * (m.rate * Real.exp m.clockTolerance) := by
              have := m.rate_pos; positivity
            linarith
          linarith
        · have h1 := hcap_diff_lb ⌊x₀⌋₊ n hgt_fl.le
          rw [Nat.cast_sub hgt_fl.le] at h1
          have h2 : ((n : ℝ) - ⌊x₀⌋₊) < (B_thr + Δ₀) / p₀ :=
            (lt_div_iff₀ hp₀).mpr (by linarith)
          have hrew : (B_thr + Δ₀) / p₀
              = B_thr * m.rate * Real.exp m.clockTolerance + Real.exp (2 * m.clockTolerance) := by
            dsimp only [Δ₀, p₀]
            have hne : m.rate ≠ 0 := m.rate_pos.ne'
            have hinv : (Real.exp (-m.clockTolerance))⁻¹ = Real.exp m.clockTolerance := by
              rw [Real.exp_neg, inv_inv]
            have he2 : Real.exp m.clockTolerance * Real.exp m.clockTolerance
                = Real.exp (2 * m.clockTolerance) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [div_div_eq_mul_div, div_eq_mul_inv, hinv]
            field_simp [hne]; linarith
          have hfl := Nat.floor_le hx₀_nn
          linarith
      have hprog := interval_progress_le_missed hs0 hs1 hslow hx₀ hk_le
      have hB_exp : B_thr * m.rate * Real.exp m.clockTolerance
          = α * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc
            - (2 + Real.exp (2 * m.clockTolerance)) := by
        dsimp only [B_thr, blindBufThreshold, s]
        have hne : m.rate * Real.exp m.clockTolerance ≠ 0 :=
          (mul_pos m.rate_pos (Real.exp_pos _)).ne'
        have he : Real.exp (-(2 * m.clockTolerance)) * Real.exp m.clockTolerance
            = Real.exp (-m.clockTolerance) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hne]
        calc α * (1 - u) * Real.exp (-(2 * m.clockTolerance)) * R_cyc
              * (m.rate * Real.exp m.clockTolerance) - (2 + Real.exp (2 * m.clockTolerance))
            = α * (1 - u) * m.rate * (Real.exp (-(2 * m.clockTolerance))
                * Real.exp m.clockTolerance) * R_cyc - (2 + Real.exp (2 * m.clockTolerance)) := by
              ring
          _ = _ := by rw [he]
      have hnum_le : (1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc
          ≤ (1 + 2 * s) * ((missedBefore plays (k_end n + 1) : ℝ)
            - missedBefore plays (k_pre n + 1)) := by
        have hsk := mul_le_mul_of_nonneg_left hk_gap hs0.le
        linarith
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    -- Disjoint interval telescoping over the Vitali-packed subset `P ⊆ E₂`:
    have htele_P : ∀ Q : Finset ℕ, Q ⊆ E₂ →
        (∀ a ∈ Q, ∀ b ∈ Q, a < b → a + L < b) →
        ∑ a ∈ Q, ((missedBefore plays (k_end a + 1) : ℝ) - missedBefore plays (k_pre a + 1))
          ≤ (missedBefore plays (K_T + 1) : ℝ) := by
      intro Q hQ_sub hQ_sep
      -- General finite telescoping on sorted/inductive subsets bounded by `hi`:
      have haux : ∀ (S : Finset ℕ) (hi : ℕ), S ⊆ E₂ →
          (∀ a ∈ S, ∀ b ∈ S, a < b → a + L < b) →
          (∀ a ∈ S, k_end a + 1 ≤ hi) →
          ∑ a ∈ S, ((missedBefore plays (k_end a + 1) : ℝ) - missedBefore plays (k_pre a + 1))
            ≤ (missedBefore plays hi : ℝ) := by
        intro S
        induction hS : S.card using Nat.strong_induction_on generalizing S with
        | ind sz ihsz =>
          intro hi hS_sub hS_sep hS_hi
          by_cases hne : S.Nonempty
          · set b := S.max' hne
            have hbS : b ∈ S := Finset.max'_mem S hne
            set S' := S.erase b
            have hS'_card : S'.card < sz := by
              rw [← hS]; exact Finset.card_erase_lt_of_mem hbS
            have hS'_sub : S' ⊆ E₂ := (Finset.erase_subset b S).trans hS_sub
            have hS'_sep : ∀ x ∈ S', ∀ y ∈ S', x < y → x + L < y := fun x hx y hy hxy =>
              hS_sep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
            have hS'_hi : ∀ x ∈ S', k_end x + 1 ≤ k_pre b + 1 := by
              intro x hx
              have hxS : x ∈ S := Finset.mem_of_mem_erase hx
              have hxb : x < b := lt_of_le_of_ne (Finset.le_max' S x hxS)
                (Finset.ne_of_mem_erase hx)
              have hsep : x + L < b := hS_sep x hxS b hbS hxb
              have hcap_sep : R_cyc ≤ d.captureAt f b - d.captureAt f x := by
                have h1 := hcap_diff_lb x b hxb.le
                have h2 : R_cyc * m.rate * Real.exp m.clockTolerance ≤ ((b - x : ℕ) : ℝ) := by
                  have hL : R_cyc * m.rate * Real.exp m.clockTolerance ≤ (L : ℝ) := Nat.le_ceil _
                  have hbx : (L : ℝ) ≤ ((b - x : ℕ) : ℝ) :=
                    by exact_mod_cast (show L ≤ b - x by omega)
                  linarith
                have h3 : R_cyc = (R_cyc * m.rate * Real.exp m.clockTolerance) * p₀ := by
                  dsimp only [p₀]
                  have hne' : m.rate ≠ 0 := m.rate_pos.ne'
                  have he : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                  calc R_cyc = R_cyc * (m.rate / m.rate) * 1 := by rw [div_self hne']; ring
                    _ = R_cyc * (m.rate / m.rate)
                          * (Real.exp m.clockTolerance * Real.exp (-m.clockTolerance)) := by
                        rw [he]
                    _ = _ := by ring
                have h4 := mul_le_mul_of_nonneg_right h2 hp₀.le
                linarith
              have hout_ord : outSampleFromM m f d r (d.captureAt f x + δ_fwd + R_cyc)
                  ≤ outSampleFromM m f d r (d.captureAt f b + δ_fwd) := by
                by_contra hgt
                have h1 := outAt_lt_of_lt_outSampleFromM hd r (d.captureAt f x + δ_fwd + R_cyc)
                  (not_le.mp hgt)
                have h2 := le_outAt_outSampleFromM hd r (d.captureAt f b + δ_fwd)
                linarith
              have hnxN₀ : N₀ ≤ x :=
                (Finset.mem_Ico.mp (hE_sub (Finset.mem_filter.mp (hS_sub hxS)).1)).1
              have hnbN₀ : N₀ ≤ b := hnxN₀.trans hxb.le
              have hcx : d.captureAt f N₀ ≤ d.captureAt f x := by
                have := hcap_diff_lb N₀ x hnxN₀
                have : (0 : ℝ) ≤ ((x - N₀ : ℕ) : ℝ) * p₀ := by positivity
                linarith
              have hcb : d.captureAt f N₀ ≤ d.captureAt f b := by
                have := hcap_diff_lb N₀ b hnbN₀
                have : (0 : ℝ) ≤ ((b - N₀ : ℕ) : ℝ) * p₀ := by positivity
                linarith
              have hx1 := (outSampleFromM_bounds hd r (t := d.captureAt f x + δ_fwd + R_cyc)
                (by linarith)).1
              have hb1 := (outSampleFromM_bounds hd r (t := d.captureAt f b + δ_fwd)
                (by linarith)).1
              dsimp only [k_end, k_pre]; omega
            have hih := ihsz S'.card hS'_card S' rfl (k_pre b + 1) hS'_sub hS'_sep hS'_hi
            have hb_hi : k_end b + 1 ≤ hi := hS_hi b hbS
            have hmono_mb : (missedBefore plays (k_end b + 1) : ℝ)
              ≤ (missedBefore plays hi : ℝ) := by
              exact_mod_cast missedBefore_mono plays hb_hi
            rw [← Finset.add_sum_erase S _ hbS]
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact Nat.cast_nonneg _
      refine haux Q (K_T + 1) hQ_sub hQ_sep fun a ha => ?_
      have haE : a ∈ E := (Finset.mem_filter.mp (hQ_sub ha)).1
      have haN₀ : N₀ ≤ a := (Finset.mem_Ico.mp (hE_sub haE)).1
      have hca : d.captureAt f N₀ ≤ d.captureAt f a := by
        have := hcap_diff_lb N₀ a haN₀
        have : (0 : ℝ) ≤ ((a - N₀ : ℕ) : ℝ) * p₀ := by positivity
        linarith
      have h1 := (outSampleFromM_bounds hd r (t := d.captureAt f a + δ_fwd + R_cyc) (by linarith)).1
      have h2 := hK_T a haE
      dsimp only [k_end]; omega
    have hsum_P : (P.card : ℝ)
          * (((1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc) / (1 + 2 * s))
        ≤ (missedBefore plays (K_T + 1) : ℝ) := by
      calc _ = ∑ _ ∈ P, (((1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc) / (1
        + 2 * s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ P, ((missedBefore plays (k_end a + 1) : ℝ) - missedBefore plays (k_pre a + 1)) :=
            Finset.sum_le_sum fun a ha => hper_n a (hP_sub ha)
        _ ≤ _ := htele_P P hP_sub hP_sep
    have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ R_cyc * m.rate * Real.exp m.clockTolerance + 2 := by
      have h1 : (L : ℝ) < R_cyc * m.rate * Real.exp m.clockTolerance + 1 :=
        Nat.ceil_lt_add_one (by have := m.rate_pos; positivity)
      push_cast; linarith
    have hP_lb : (E₂.card : ℝ) / (R_cyc * m.rate * Real.exp m.clockTolerance + 2)
      ≤ (P.card : ℝ) := by
      have hE₂R : (E₂.card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * (P.card : ℝ) := by exact_mod_cast hP_card
      have hpos_den : 0 < R_cyc * m.rate * Real.exp m.clockTolerance + 2 := by
        have := m.rate_pos; positivity
      rw [div_le_iff₀ hpos_den]
      nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have hnum_nn : 0
      ≤ ((1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc) / (1 + 2 * s) := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have := m.rate_pos; positivity
    calc blindVitaliCoeff m u α R_cyc * (E₂.card : ℝ)
        = ((E₂.card : ℝ) / (R_cyc * m.rate * Real.exp m.clockTolerance + 2))
            * (((1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc) / (1 + 2 * s)) := by
          unfold blindVitaliCoeff; dsimp only [s]
          have h1 : 1 + 2 * (1 - u) ≠ 0 := by linarith
          have h2 : R_cyc * m.rate * Real.exp m.clockTolerance + 2 ≠ 0 := by
            have := m.rate_pos; positivity
          field_simp [h1, h2]
      _ ≤ (P.card : ℝ)
            * (((1 - α) * s * m.rate * Real.exp (-m.clockTolerance) * R_cyc) / (1 + 2 * s)) :=
          mul_le_mul_of_nonneg_right hP_lb hnum_nn
      _ ≤ _ := hsum_P
  -- Combine `E₁` and `E₂`!
  have hv_pos : 0 < blindVitaliCoeff m u α R_cyc := blindVitaliCoeff_pos m hu1 hα1 hR_pos
  have hE₂_div : (E₂.card : ℝ)
    ≤ (1 / blindVitaliCoeff m u α R_cyc) * (missedBefore plays (K_T + 1) : ℝ) := by
    have h1 : (E₂.card : ℝ) ≤ (missedBefore plays (K_T + 1) : ℝ) / blindVitaliCoeff m u α R_cyc :=
      (le_div_iff₀ hv_pos).mpr (by linarith)
    linarith [show (missedBefore plays (K_T + 1) : ℝ) / blindVitaliCoeff m u α R_cyc
      = (1 / blindVitaliCoeff m u α R_cyc) * (missedBefore plays (K_T + 1) : ℝ) by ring]
  have hsum_E : (E.card : ℝ)
      ≤ ((firstFrames plays + 2 : ℕ) : ℝ)
        + ((1 + 4 * (2 + 1 / s)) + 1 / blindVitaliCoeff m u α R_cyc)
          * (missedBefore plays (K_T + 1) : ℝ) := by
    rw [hE_card, Nat.cast_add]; linarith
  have hden_ge1 : 1 ≤ (1 + 4 * (2 + 1 / s)) + 1 / blindVitaliCoeff m u α R_cyc := by
    have h1 : 0 < 1 / s := div_pos zero_lt_one hs0
    have h2 : 0 < 1 / blindVitaliCoeff m u α R_cyc := div_pos zero_lt_one hv_pos
    linarith
  have hc_pos : 0 < blindDropToMissCoeff m u α R_cyc := blindDropToMissCoeff_pos m hu1 hα1 hR_pos
  have hc_le1 : blindDropToMissCoeff m u α R_cyc ≤ 1 := by
    unfold blindDropToMissCoeff; dsimp only [s] at hden_ge1
    exact (div_le_one (by linarith)).mpr hden_ge1
  have hmul := mul_le_mul_of_nonneg_left hsum_E hc_pos.le
  have hcan : blindDropToMissCoeff m u α R_cyc
        * ((1 + 4 * (2 + 1 / s)) + 1 / blindVitaliCoeff m u α R_cyc) = 1 := by
    unfold blindDropToMissCoeff; dsimp only [s]
    exact one_div_mul_cancel (by linarith)
  have hff_le : blindDropToMissCoeff m u α R_cyc * ((firstFrames plays + 2 : ℕ) : ℝ)
      ≤ ((firstFrames plays + 2 : ℕ) : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (firstFrames plays + 2)]
  nlinarith

/-! #### 3C.2 Exact sample-time to frame-count cover via `MeasureTheory.volume` -/

/-- Exact sample-time to frame-count cover (zero rate-ratio loss!):
total `Δt_k` of played samples `k < K` with `bufAtM < blindBufThresholdEff` is bounded by
the capture-time sum over frames `n ∈ Ico N₀ N₁` whose `k_pre n` has `bufAtM < blindBufThreshold`,
plus the non-`GoodStep` cover error `M_gap * Δ₀ * 2 * (2 + 1 / (1 - u)) * missedBefore (K + 1)`
plus a fixed `O(1)` startup constant. -/
theorem sum_lowBuf_le_lowPre_time [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    {r : Fin R} {plays : ℕ → Option ℝ} {u α : ℝ}
    (hu1 : u < 1)
    (hnn : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y →
      x < y → y < x + 2 → x + (1 - u) ≤ y)
    {N₀ N₁ K : ℕ}
    (hN₀_gt : d.outAt f r 0 < d.captureAt f N₀ + fwdDelay m f d m.sender (m.host r))
    (hK_le : d.outAt f r K ≤ d.captureAt f N₁ + fwdDelay m f d m.sender (m.host r)) :
    let δ_fwd := fwdDelay m f d m.sender (m.host r)
    let R_cyc := minCycleRtt m f d m.sender (m.host r)
    let B_thr := blindBufThreshold m u α R_cyc
    let B_eff := blindBufThresholdEff m u α R_cyc
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
    let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
    (∑ k ∈ Finset.range K,
      if ∃ x, plays k = some x ∧ bufAtM m f d r k x < B_eff then
        ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
      else 0)
      ≤ (∑ n ∈ Finset.Ico N₀ N₁,
          if ∃ x, plays (k_pre n) = some x ∧ bufAtM m f d r (k_pre n) x < B_thr then
            ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
          else 0)
        + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
            * (missedBefore plays (K + 1) : ℝ≥0∞)
        + ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
            + (2 * (M_gap : ℝ) + 1) * Δ₀) := by
  classical
  dsimp only
  set s_h := m.sender
  set h := m.host r
  set δ_fwd := fwdDelay m f d s_h h
  set R_cyc := minCycleRtt m f d s_h h
  set B_thr := blindBufThreshold m u α R_cyc
  set B_eff := blindBufThresholdEff m u α R_cyc
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set p₀ := Real.exp (-m.clockTolerance) / m.rate
  set M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hs0 : 0 < 1 - u := sub_pos.mpr hu1
  have hout_mono : Monotone (d.outAt f r) := fun a b hab =>
    (hd.deviceTime_strict (some (m.device r)) _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast hab) m.rate_pos.le)
  have hcap_mono : Monotone (d.captureAt f) := fun a b hab =>
    (hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast hab) m.rate_pos.le)
  have hout_diff_lb : ∀ a b : ℕ, a ≤ b →
      ((b - a : ℕ) : ℝ) * p₀ ≤ d.outAt f r b - d.outAt f r a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab' ih =>
      have hstep := (hd.outAt_succ_sub_bounds r b).1
      have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        rw [show b + 1 - a = (b - a) + 1 by omega]; push_cast; ring
      rw [hcast]; linarith
  -- Partition `S_low` into:
  -- 1. `S_start`: `k < M_gap ∨ d.outAt f r k < d.captureAt f N₀ + δ_fwd`,
  -- 2. `S_bad`: not in `S_start`, and some `j ∈ Ico (k - M_gap) k` fails `GoodStep`,
  -- 3. `S_good`: remaining `k` (all `j ∈ Ico (k - M_gap) k` satisfy `GoodStep`).
  set S_low := (Finset.range K).filter fun k =>
    ∃ x, plays k = some x ∧ bufAtM m f d r k x < B_eff
  set S_start := S_low.filter fun k =>
    k < M_gap ∨ d.outAt f r k < d.captureAt f N₀ + δ_fwd
  set S_rest := S_low.filter fun k =>
    ¬ (k < M_gap ∨ d.outAt f r k < d.captureAt f N₀ + δ_fwd)
  set S_bad := S_rest.filter fun k =>
    ∃ j ∈ Finset.Ico (k - M_gap) k, ¬ GoodStep plays j
  set S_good := S_rest.filter fun k =>
    ∀ j ∈ Finset.Ico (k - M_gap) k, GoodStep plays j
  have hsum_split : (∑ k ∈ Finset.range K,
        if ∃ x, plays k = some x ∧ bufAtM m f d r k x < B_eff then
          ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k) else 0)
      = (∑ k ∈ S_good, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
        + (∑ k ∈ S_bad, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
        + (∑ k ∈ S_start, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)) := by
    rw [← Finset.sum_filter]
    have h1 := (Finset.sum_filter_add_sum_filter_not S_low
      (fun k => k < M_gap ∨ d.outAt f r k < d.captureAt f N₀ + δ_fwd)
      (fun k => ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))).symm
    have h2 : ∑ k ∈ S_rest, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
        = (∑ k ∈ S_bad, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
          + (∑ k ∈ S_good, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)) := by
      have h := (Finset.sum_filter_add_sum_filter_not S_rest
        (fun k => ∃ j ∈ Finset.Ico (k - M_gap) k, ¬ GoodStep plays j)
        (fun k => ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))).symm
      rw [h]; congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [S_good, Finset.mem_filter, not_exists, not_and, not_not]
    rw [h1, h2]; ring
  -- 1) Bound `S_start`:
  have hS_start_le : (∑ k ∈ S_start, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
      ≤ ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
          + ((M_gap : ℝ) + 1) * Δ₀) := by
    set S_s1 := S_start.filter fun k => k < M_gap
    set S_s2 := S_start.filter fun k => ¬ (k < M_gap)
    have hsplit : ∑ k ∈ S_start, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
        = (∑ k ∈ S_s1, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
          + (∑ k ∈ S_s2, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hs1_le : ∑ k ∈ S_s1, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
        ≤ ENNReal.ofReal ((M_gap : ℝ) * Δ₀) := by
      have hsub : S_s1 ⊆ Finset.range M_gap := fun k hk =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      calc _ ≤ ∑ _ ∈ S_s1, ENNReal.ofReal Δ₀ :=
            Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal (hd.outAt_succ_sub_bounds r k).2
        _ = (S_s1.card : ℝ≥0∞) * ENNReal.ofReal Δ₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_gap : ℝ≥0∞) * ENNReal.ofReal Δ₀ :=
            mul_le_mul_left
              (by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)) _
        _ = ENNReal.ofReal ((M_gap : ℝ) * Δ₀) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hs2_le : ∑ k ∈ S_s2, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
        ≤ ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0 + Δ₀) := by
      by_cases hne : S_s2.Nonempty
      · set km := S_s2.max' hne
        have hkm : km ∈ S_s2 := Finset.max'_mem S_s2 hne
        have hkm_lt : d.outAt f r km < d.captureAt f N₀ + δ_fwd := by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hkm).1).2
          have h2 := (Finset.mem_filter.mp hkm).2
          exact h1.resolve_left h2
        have hsub : S_s2 ⊆ Finset.range (km + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_s2 k hk))
        have hnn_dt : ∀ k, 0 ≤ d.outAt f r (k + 1) - d.outAt f r k := fun k =>
          hp₀.le.trans (hd.outAt_succ_sub_bounds r k).1
        calc _ ≤ ∑ k ∈ Finset.range (km + 1), ENNReal.ofReal (d.outAt f r (k
          + 1) - d.outAt f r k) :=
              Finset.sum_le_sum_of_subset hsub
          _ = ENNReal.ofReal (∑ k ∈ Finset.range (km + 1), (d.outAt f r (k + 1) - d.outAt f r k)) :=
              (ENNReal.ofReal_sum_of_nonneg fun k _ => hnn_dt k).symm
          _ = ENNReal.ofReal (d.outAt f r (km + 1) - d.outAt f r 0) := by
              rw [Finset.sum_range_sub (d.outAt f r) (km + 1)]
          _ ≤ ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0 + Δ₀) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hstep := (hd.outAt_succ_sub_bounds r km).2
              have hmx : d.captureAt f N₀ + δ_fwd - d.outAt f r 0
                  ≤ max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0 := le_max_left _ _
              linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact zero_le
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal ((M_gap : ℝ) * Δ₀)
            + ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0 + Δ₀) :=
          add_le_add hs1_le hs2_le
      _ = ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
            + ((M_gap : ℝ) + 1) * Δ₀) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- 2) Bound `S_bad`:
  have hS_bad_le : (∑ k ∈ S_bad, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
      ≤ ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
          * (missedBefore plays (K + 1) : ℝ≥0∞)
        + ENNReal.ofReal ((M_gap : ℝ) * Δ₀) := by
    set Bad := (Finset.range K).filter fun j => ¬ GoodStep plays j
    have hsub : S_bad ⊆ Bad.biUnion fun j => Finset.Ioc j (j + M_gap) := by
      intro k hk
      have hk_rest : k ∈ S_rest := (Finset.mem_filter.mp hk).1
      have hk_K : k < K :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk_rest).1).1
      obtain ⟨j, hj_ico, hnotG⟩ := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_Ico] at hj_ico
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj_ico.2.trans hk_K), hnotG⟩, ?_⟩
      rw [Finset.mem_Ioc]
      exact ⟨hj_ico.2, by omega⟩
    have hcard_bad : S_bad.card ≤ M_gap * Bad.card := by
      calc S_bad.card
          ≤ (Bad.biUnion fun j => Finset.Ioc j (j + M_gap)).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Bad, (Finset.Ioc j (j + M_gap)).card := Finset.card_biUnion_le
        _ = ∑ _ ∈ Bad, M_gap := Finset.sum_congr rfl fun j _ => by
            rw [Nat.card_Ioc]; omega
        _ = M_gap * Bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hBad_le := card_not_goodStep_le hs0 hnn hslow K
    calc ∑ k ∈ S_bad, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
        ≤ ∑ _ ∈ S_bad, ENNReal.ofReal Δ₀ :=
          Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal (hd.outAt_succ_sub_bounds r k).2
      _ = ENNReal.ofReal ((S_bad.card : ℝ) * Δ₀) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u)))
            * (missedBefore plays (K + 1) : ℝ) + (M_gap : ℝ) * Δ₀) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (S_bad.card : ℝ) ≤ (M_gap : ℝ) * (Bad.card : ℝ) := by exact_mod_cast hcard_bad
          have h2 : (M_gap : ℝ) * (Bad.card : ℝ) * Δ₀
              ≤ (M_gap : ℝ) * (1 + 2 * (2 + 1 / (1 - u)) * (missedBefore plays (K
                + 1) : ℝ)) * Δ₀ := by
            have h3 : 0 ≤ (M_gap : ℝ) * Δ₀ := by positivity
            nlinarith
          nlinarith
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  -- 3) Bound `S_good` via `MeasureTheory.volume` on disjoint `Set.Ico` intervals!
  set GoodPre := (Finset.Ico N₀ N₁).filter fun n =>
    ∃ x, plays (k_pre n) = some x ∧ bufAtM m f d r (k_pre n) x < B_thr
  have hS_good_le : (∑ k ∈ S_good, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k))
      ≤ ∑ n ∈ GoodPre, ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := by
    -- Helper: one `GoodStep` changes `bufAtM` downward by at most `2 * Δ₀`.
    have hbuf_step : ∀ j x y, GoodStep plays j → plays j = some x → plays (j + 1) = some y →
        bufAtM m f d r j x ≤ bufAtM m f d r (j + 1) y + 2 * Δ₀ := by
      intro j x y hG hx hy
      obtain ⟨x', y', hx', hy', _, hy2, _⟩ := hG.2.2
      rw [hx] at hx'; cases hx'
      rw [hy] at hy'; cases hy'
      have hx0 : 0 ≤ x := hnn j x hx
      have hy0 : 0 ≤ y := hnn (j + 1) y hy
      have hfl2 : ⌊y⌋₊ ≤ ⌊x⌋₊ + 2 := by
        have h1 : (⌊y⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by
          linarith [Nat.floor_le hy0, Nat.lt_floor_add_one x]
        have h2 : ⌊y⌋₊ < ⌊x⌋₊ + 3 := by exact_mod_cast h1
        omega
      have hcap_le2 : d.captureAt f ⌊y⌋₊ - d.captureAt f ⌊x⌋₊ ≤ 2 * Δ₀ := by
        have h1 : d.captureAt f ⌊y⌋₊ ≤ d.captureAt f (⌊x⌋₊ + 2) := hcap_mono hfl2
        have h2 := (hd.captureAt_succ_sub_bounds ⌊x⌋₊).2
        have h3 := (hd.captureAt_succ_sub_bounds (⌊x⌋₊ + 1)).2
        linarith
      have hout_inc : 0 ≤ d.outAt f r (j + 1) - d.outAt f r j :=
        hp₀.le.trans (hd.outAt_succ_sub_bounds r j).1
      set δ_sp := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
      unfold bufAtM
      rw [Draw.outAtM_eq hd, Draw.outAtM_eq hd, Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
      have hle_max : d.outAt f r (j + 1) - d.captureAt f ⌊y⌋₊ - δ_sp
          ≤ max (d.outAt f r (j + 1) - d.captureAt f ⌊y⌋₊ - δ_sp) 0 := le_max_left _ _
      have h0_max : 0 ≤ max (d.outAt f r (j + 1) - d.captureAt f ⌊y⌋₊ - δ_sp) 0 := le_max_right _ _
      exact max_le (by linarith) (by linarith)
    have hbuf_chain : ∀ a k : ℕ, a ≤ k →
        (∀ j ∈ Finset.Ico a k, GoodStep plays j) →
        ∀ xk, plays k = some xk →
        ∃ xa, plays a = some xa
          ∧ bufAtM m f d r a xa ≤ bufAtM m f d r k xk + ((k - a : ℕ) : ℝ) * (2 * Δ₀) := by
      intro a k hak
      induction k, hak using Nat.le_induction with
      | base =>
        intro _ xk hxk; exact ⟨xk, hxk, by simp⟩
      | succ k hak' ih =>
        intro hG xk1 hxk1
        have hGk : GoodStep plays k := hG k (Finset.mem_Ico.mpr ⟨hak', Nat.lt_succ_self k⟩)
        obtain ⟨xk, _, hpxk, _, _, _, _⟩ := hGk.2.2
        have hstep := hbuf_step k xk xk1 hGk hpxk hxk1
        obtain ⟨xa, hpxa, hchain⟩ := ih (fun j hj => hG j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)) xk hpxk
        refine ⟨xa, hpxa, ?_⟩
        have hcast : ((k + 1 - a : ℕ) : ℝ) = ((k - a : ℕ) : ℝ) + 1 := by
          rw [show k + 1 - a = (k - a) + 1 by omega]; push_cast; ring
        rw [hcast]; linarith
    -- Set inclusion of disjoint `Set.Ico` unions:
    have hcover : (⋃ k ∈ S_good, Set.Ico (d.outAt f r k) (d.outAt f r (k + 1)))
        ⊆ ⋃ n ∈ GoodPre, Set.Ico (d.captureAt f n + δ_fwd) (d.captureAt f (n + 1) + δ_fwd) := by
      intro t ht
      simp only [Set.mem_iUnion, Set.mem_Ico] at ht ⊢
      obtain ⟨k, hk_good, htk_lo, htk_hi⟩ := ht
      have hk_rest : k ∈ S_rest := (Finset.mem_filter.mp hk_good).1
      have hk_G : ∀ j ∈ Finset.Ico (k - M_gap) k, GoodStep plays j :=
        (Finset.mem_filter.mp hk_good).2
      have hk_low : k ∈ S_low := (Finset.mem_filter.mp hk_rest).1
      have hk_notStart : ¬ (k < M_gap ∨ d.outAt f r k < d.captureAt f N₀ + δ_fwd) :=
        (Finset.mem_filter.mp hk_rest).2
      have hk_geM : M_gap ≤ k := not_lt.mp (fun h => hk_notStart (Or.inl h))
      have hk_geN₀ : d.captureAt f N₀ + δ_fwd ≤ d.outAt f r k :=
        not_lt.mp (fun h => hk_notStart (Or.inr h))
      have hk_ltK : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk_low).1
      obtain ⟨xk, hpxk, hbufk⟩ := (Finset.mem_filter.mp hk_low).2
      have ht_lo : d.captureAt f N₀ + δ_fwd ≤ t := hk_geN₀.trans htk_lo
      have ht_hi : t < d.captureAt f N₁ + δ_fwd :=
        htk_hi.trans_le ((hout_mono (Nat.succ_le_of_lt hk_ltK)).trans hK_le)
      -- Pick the unique `n ∈ Ico N₀ N₁` with `captureAt n + δ_fwd ≤ t < captureAt (n + 1) + δ_fwd`.
      have hex_n : ∃ n', t < d.captureAt f n' + δ_fwd := ⟨N₁, ht_hi⟩
      set n1 := Nat.find hex_n
      have hn1_spec : t < d.captureAt f n1 + δ_fwd := Nat.find_spec hex_n
      have hn1_gt_N₀ : N₀ < n1 := by
        by_contra hle
        have := hcap_mono (not_lt.mp hle); linarith
      have hn1_le_N₁ : n1 ≤ N₁ := Nat.find_min' hex_n ht_hi
      set n := n1 - 1
      have hn_eq : n + 1 = n1 := by omega
      have hn_mem : n ∈ Finset.Ico N₀ N₁ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have htn_lo : d.captureAt f n + δ_fwd ≤ t := by
        have := Nat.find_min hex_n (show n < n1 by omega); linarith
      have htn_hi : t < d.captureAt f (n + 1) + δ_fwd := by rwa [hn_eq]
      -- Show `n ∈ GoodPre`!
      have hcn_ge : d.captureAt f N₀ ≤ d.captureAt f n := hcap_mono (Finset.mem_Ico.mp hn_mem).1
      have hpre_b := outSampleFromM_bounds hd r (t := d.captureAt f n + δ_fwd) (by linarith)
      have hpre_eq : k_pre n + 1 = outSampleFromM m f d r (d.captureAt f n + δ_fwd) := by
        dsimp only [k_pre]; have := hpre_b.1; omega
      have hpre_lt : d.outAt f r (k_pre n) < d.captureAt f n + δ_fwd := hpre_b.2.1
      have hpre_ge : d.captureAt f n + δ_fwd ≤ d.outAt f r (k_pre n + 1) := by
        rw [hpre_eq]; exact le_outAt_outSampleFromM hd r (d.captureAt f n + δ_fwd)
      have hkp_le_k : k_pre n ≤ k := by
        by_contra hgt
        have := hout_mono (Nat.succ_le_of_lt (not_le.mp hgt)); linarith
      have hn_gp : n ∈ GoodPre := by
        refine Finset.mem_filter.mpr ⟨hn_mem, ?_⟩
        rcases eq_or_lt_of_le hkp_le_k with heq | hlt
        · rw [heq]
          exact ⟨xk, hpxk, hbufk.trans_le (blindBufThresholdEff_le m u α R_cyc)⟩
        · have hdiff_lt : d.outAt f r k - d.outAt f r (k_pre n + 1) < Δ₀ := by
            have hcs := (hd.captureAt_succ_sub_bounds n).2
            linarith
          have hlb := hout_diff_lb (k_pre n + 1) k (Nat.succ_le_of_lt hlt)
          have hsub_lt : ((k - (k_pre n + 1) : ℕ) : ℝ) < Real.exp (2 * m.clockTolerance) := by
            have h1 : ((k - (k_pre n + 1) : ℕ) : ℝ) < Δ₀ / p₀ :=
              (lt_div_iff₀ hp₀).mpr (by linarith)
            have hratio : Δ₀ / p₀ = Real.exp (2 * m.clockTolerance) := by
              dsimp only [Δ₀, p₀]
              have hne : m.rate ≠ 0 := m.rate_pos.ne'
              have he : Real.exp m.clockTolerance / Real.exp (-m.clockTolerance)
                  = Real.exp (2 * m.clockTolerance) := by
                rw [← Real.exp_sub]; congr 1; ring
              rw [div_div_div_cancel_right₀ hne, he]
            linarith
          have hsub_nat : k - (k_pre n + 1) < M_gap := by
            have hfl : (Real.exp (2 * m.clockTolerance)) < (M_gap : ℝ) := by
              dsimp only [M_gap]; push_cast; exact Nat.lt_floor_add_one _
            exact_mod_cast hsub_lt.trans hfl
          have hkp_ge : k - M_gap ≤ k_pre n := by omega
          have hG_sub : ∀ j ∈ Finset.Ico (k_pre n) k, GoodStep plays j := fun j hj =>
            hk_G j (Finset.mem_Ico.mpr ⟨hkp_ge.trans (Finset.mem_Ico.mp hj).1,
              (Finset.mem_Ico.mp hj).2⟩)
          obtain ⟨xa, hpxa, hchain⟩ := hbuf_chain (k_pre n) k hkp_le_k hG_sub xk hpxk
          have hdiff_leM : ((k - k_pre n : ℕ) : ℝ) ≤ (M_gap : ℝ) := by
            exact_mod_cast (show k - k_pre n ≤ M_gap by omega)
          have hlt_thr : bufAtM m f d r (k_pre n) xa < B_thr := by
            have hBeff : B_eff = B_thr - 2 * (M_gap : ℝ) * Δ₀ := rfl
            nlinarith [hΔ₀]
          exact ⟨xa, hpxa, hlt_thr⟩
      exact ⟨n, hn_gp, htn_lo, htn_hi⟩
    -- Take `MeasureTheory.volume` of both sides!
    have hdisj : Set.PairwiseDisjoint (S_good : Set ℕ)
        (fun k => Set.Ico (d.outAt f r k) (d.outAt f r (k + 1))) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro t hta htb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have := hout_mono (Nat.succ_le_of_lt hlt); linarith [hta.2, htb.1]
      · have := hout_mono (Nat.succ_le_of_lt hgt); linarith [htb.2, hta.1]
    have hvol_lhs : volume (⋃ k ∈ S_good, Set.Ico (d.outAt f r k) (d.outAt f r (k + 1)))
        = ∑ k ∈ S_good, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k) := by
      rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_Ico]
      refine Finset.sum_congr rfl fun k _ => Real.volume_Ico
    have hvol_rhs : volume (⋃ n ∈ GoodPre,
          Set.Ico (d.captureAt f n + δ_fwd) (d.captureAt f (n + 1) + δ_fwd))
        ≤ ∑ n ∈ GoodPre, ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := by
      calc _ ≤ ∑ n ∈ GoodPre, volume (Set.Ico (d.captureAt f n + δ_fwd)
              (d.captureAt f (n + 1) + δ_fwd)) := measure_biUnion_finset_le _ _
        _ = ∑ n ∈ GoodPre, ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Real.volume_Ico]; congr 1; ring
    rw [← hvol_lhs]
    exact (measure_mono hcover).trans hvol_rhs
  -- Assemble all three parts!
  have hgp_eq : ∑ n ∈ GoodPre, ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
      = ∑ n ∈ Finset.Ico N₀ N₁,
          if ∃ x, plays (k_pre n) = some x ∧ bufAtM m f d r (k_pre n) x < B_thr then
            ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0 :=
    Finset.sum_filter _ _
  rw [hsum_split, ← hgp_eq]
  have hconst_add : ENNReal.ofReal ((M_gap : ℝ) * Δ₀)
        + ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
            + ((M_gap : ℝ) + 1) * Δ₀)
      = ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
          + (2 * (M_gap : ℝ) + 1) * Δ₀) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc _ ≤ (∑ n ∈ GoodPre, ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          + (ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
              * (missedBefore plays (K + 1) : ℝ≥0∞)
            + ENNReal.ofReal ((M_gap : ℝ) * Δ₀))
          + ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
              + ((M_gap : ℝ) + 1) * Δ₀) :=
        add_le_add (add_le_add hS_good_le hS_bad_le) hS_start_le
    _ = (∑ n ∈ GoodPre, ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
              * (missedBefore plays (K + 1) : ℝ≥0∞)
          + (ENNReal.ofReal ((M_gap : ℝ) * Δ₀)
              + ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
                  + ((M_gap : ℝ) + 1) * Δ₀)) := by ring
    _ = _ := by rw [hconst_add]

/-! #### 3C.3 Stopping-index cylinder expectation on the drop fiber -/

/-- Measurable event that speaker `r` stops playing forever. -/
def SpeakerStallSet (S : Fin R → ℕ → Set (Draw H R)) (r : Fin R) : Set (Draw H R) :=
  {d | ∃ K₀ : ℕ, ∀ k ≥ K₀, d ∉ S r k}

theorem measurableSet_speakerStallSet {S : Fin R → ℕ → Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (r : Fin R) :
    MeasurableSet (SpeakerStallSet S r) := by
  have heq : SpeakerStallSet S r = ⋃ K₀ : ℕ, ⋂ k ≥ K₀, (S r k)ᶜ := by
    ext d; simp [SpeakerStallSet]
  rw [heq]
  exact MeasurableSet.iUnion fun K₀ =>
    MeasurableSet.biInter (Set.to_countable _) fun k _ => (hSm r k).compl

/-- Outside `SpeakerStallSet S r`, every world whose playback agrees with `playsSG S G` on
speaker `r` is strictly non-Zeno (`∀ T, ∃ step, T < eventTime step`). -/
theorem nonZeno_of_notMem_speakerStallSet [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {r : Fin R}
    (hplays : ∀ k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (hnot : d ∉ SpeakerStallSet S r) :
    ∀ T : Time, ∃ step, T < σ.eventTime (drawWorld m f hex d hd) lookahead step := by
  intro T
  by_contra hno
  push Not at hno
  set w := drawWorld m f hex d hd
  obtain ⟨b₀, hb₀⟩ := hd.asked_unbounded hex r T
  apply hnot
  refine ⟨(w.speaker r).first b₀, fun k hk => ?_⟩
  have hnone := σ.plays_eq_none_of_stalled w lookahead hno r hb₀ hk
  have hsg := hplays k
  rw [hnone] at hsg
  intro hSk; simp [playsSG, hSk] at hsg

/-- `sentOnLinkFromView` depends only on `w.clock s`. -/
private theorem sentOnLinkFromView_congr_clock [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w₁ w₂ : World H R) (s h : H)
    (hclk : w₁.clock s = w₂.clock s) (view : List (Event H R Msg)) :
    sentOnLinkFromView σ w₁ s h view = sentOnLinkFromView σ w₂ s h view := by
  have haux : ∀ pfx l q acc,
      sentOnLinkFromViewAux σ w₁ s h pfx l q acc = sentOnLinkFromViewAux σ w₂ s h pfx l q acc := by
    intro pfx l
    induction l generalizing pfx with
    | nil => intro q acc; rfl
    | cons e rest ih =>
      intro q acc
      simp only [sentOnLinkFromViewAux, hclk]
      cases (w₂.clock s).timeAt e.reading with
      | none => exact ih (pfx ++ [e]) q acc
      | some t => exact ih (pfx ++ [e]) _ _
  exact haux [] view 0 []

/-- Appending two view segments composes `sentOnLinkFromViewAux`. -/
private theorem sentOnLinkFromViewAux_append [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (s h : H)
    (pfx l₁ l₂ : List (Event H R Msg)) (q : ℕ) (acc : List (ℕ × Time × Finset ℕ)) :
    sentOnLinkFromViewAux σ w s h pfx (l₁ ++ l₂) q acc
      = let r := sentOnLinkFromViewAux σ w s h pfx l₁ q acc
        sentOnLinkFromViewAux σ w s h (pfx ++ l₁) l₂ r.1 r.2 := by
  induction l₁ generalizing pfx q acc with
  | nil => simp [sentOnLinkFromViewAux]
  | cons e rest ih =>
    simp only [List.cons_append, sentOnLinkFromViewAux]
    cases (w.clock s).timeAt e.reading with
    | none => simpa [List.append_assoc] using ih (pfx ++ [e]) q acc
    | some t => simpa [List.append_assoc] using ih (pfx ++ [e]) _ _

/-- Structural invariant of `sentOnLinkFromViewAux`: appends a suffix whose sequence numbers
form `List.range' q suf.length` and whose entries come from events in `l` with frame sets
contained in `heldOfView pfx'`. -/
private theorem sentOnLinkFromViewAux_struct [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (s h : H)
    (pfx l : List (Event H R Msg)) (q : ℕ) (acc : List (ℕ × Time × Finset ℕ)) :
    ∃ suf : List (ℕ × Time × Finset ℕ),
      (sentOnLinkFromViewAux σ w s h pfx l q acc).2 = acc ++ suf
      ∧ (sentOnLinkFromViewAux σ w s h pfx l q acc).1 = q + suf.length
      ∧ suf.map Prod.fst = List.range' q suf.length
      ∧ ∀ x ∈ suf, ∃ e ∈ l, ∃ pfx', pfx' <+: pfx ++ l
          ∧ (w.clock s).timeAt e.reading = some x.2.1 ∧ x.2.2 ⊆ heldOfView pfx' := by
  have hfold : ∀ (sends : List (H × Msg × Finset ℕ)) (t : Time) (held : Finset ℕ)
      (q0 : ℕ) (acc0 : List (ℕ × Time × Finset ℕ)),
      ∃ suf : List (ℕ × Time × Finset ℕ),
        let r := sends.foldl
          (fun (st : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
            if x.1 = h then (st.1 + 1, st.2 ++ [(st.1, t, x.2.2.filter (· ∈ held))]) else st)
          (q0, acc0)
        r.2 = acc0 ++ suf ∧ r.1 = q0 + suf.length
        ∧ suf.map Prod.fst = List.range' q0 suf.length
        ∧ ∀ x ∈ suf, x.2.1 = t ∧ x.2.2 ⊆ held := by
    intro sends t held
    induction sends with
    | nil =>
      intro q0 acc0
      exact ⟨[], by simp, by simp, by simp, fun _ hx => by simp at hx⟩
    | cons m rest ih =>
      intro q0 acc0
      simp only [List.foldl_cons]
      by_cases hmh : m.1 = h
      · rw [ite_eq_left hmh]
        obtain ⟨suf, h2, h1, hmap, hmem⟩ := ih (q0 + 1) (acc0 ++ [(q0, t, m.2.2.filter (· ∈ held))])
        refine ⟨(q0, t, m.2.2.filter (· ∈ held)) :: suf, ?_, ?_, ?_, ?_⟩
        · simpa [List.append_assoc] using h2
        · simp [h1]; omega
        · simp [List.range'_succ, hmap]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · refine ⟨rfl, fun n hn => (Finset.mem_filter.mp hn).2⟩
          · exact hmem x hx'
      · rw [ite_eq_right hmh]
        exact ih q0 acc0
  induction l generalizing pfx q acc with
  | nil =>
    exact ⟨[], by simp [sentOnLinkFromViewAux], by simp [sentOnLinkFromViewAux],
      by simp, fun _ hx => by simp at hx⟩
  | cons e rest ih =>
    simp only [sentOnLinkFromViewAux]
    cases ht : (w.clock s).timeAt e.reading with
    | none =>
      obtain ⟨suf, h2, h1, hmap, hmem⟩ := ih (pfx ++ [e]) q acc
      refine ⟨suf, h2, h1, hmap, fun x hx => ?_⟩
      obtain ⟨e', he', pfx', hpfx', ht', hsub'⟩ := hmem x hx
      exact ⟨e', List.mem_cons_of_mem e he', pfx', by simpa [List.append_assoc] using hpfx',
        ht', hsub'⟩
    | some t =>
      dsimp only
      obtain ⟨suf₁, h1_2, h1_1, h1_map, h1_mem⟩ :=
        hfold (σ s (pfx ++ [e])).sends t (heldOfView (pfx ++ [e])) q acc
      set res := (σ s (pfx ++ [e])).sends.foldl
        (fun (st : ℕ × List (ℕ × Time × Finset ℕ)) (x : H × Msg × Finset ℕ) =>
          if x.1 = h then (st.1
            + 1, st.2 ++ [(st.1, t, x.2.2.filter (· ∈ heldOfView (pfx ++ [e])))])
          else st)
        (q, acc)
      obtain ⟨suf₂, h2_2, h2_1, h2_map, h2_mem⟩ := ih (pfx ++ [e]) res.1 res.2
      refine ⟨suf₁ ++ suf₂, ?_, ?_, ?_, ?_⟩
      · rw [h2_2, h1_2, List.append_assoc]
      · rw [h2_1, h1_1, List.length_append]; omega
      · rw [List.map_append, h1_map, h2_map, h1_1, List.length_append,
          show q + suf₁.length = q + 1 * suf₁.length by ring, ← List.range'_append]
      · intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · obtain ⟨hxt, hxh⟩ := h1_mem x hx₁
          refine ⟨e, List.mem_cons_self, pfx ++ [e], ⟨rest, by simp [List.append_assoc]⟩,
            hxt.symm ▸ ht, hxh⟩
        · obtain ⟨e', he', pfx', hpfx', ht', hsub'⟩ := h2_mem x hx₂
          exact ⟨e', List.mem_cons_of_mem e he', pfx', by simpa [List.append_assoc] using hpfx',
            ht', hsub'⟩

private theorem sentOnLinkFromView_nodup_fst [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (s h : H) (view : List (Event H R Msg)) :
    ((sentOnLinkFromView σ w s h view).2.map Prod.fst).Nodup := by
  obtain ⟨suf, h2, _, hmap, _⟩ := sentOnLinkFromViewAux_struct σ w s h [] view 0 []
  unfold sentOnLinkFromView
  rw [h2, List.nil_append, hmap]
  exact List.nodup_range'

/-- If `n` is captured at or after `t₀` and every event in `(σ.states w lookahead N).views s`
occurred strictly before `t₀`, no send recorded in `sentOnLinkFromView` at step `N` can carry
frame `n`. -/
private theorem not_mem_sentOnLink_of_capture_ge [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (h : H)
    (hframes : σ.CarriesFramesOn fun u dst => u = m.sender ∨ dst = m.sender)
    {N n : ℕ} {t₀ : Time} (ht₀ : t₀ ≤ d.captureAt f n)
    (hN_lt : ∀ i < N, σ.eventTime (drawWorld m f hex d hd) lookahead i < t₀) :
    ∀ x ∈ (sentOnLinkFromView σ (drawWorld m f hex d hd) m.sender h
        ((σ.states (drawWorld m f hex d hd) lookahead N).views m.sender)).2,
      n ∉ x.2.2 := by
  set w := drawWorld m f hex d hd
  intro x hx hn
  obtain ⟨suf, h2, _, _, hmem⟩ :=
    sentOnLinkFromViewAux_struct σ w m.sender h [] ((σ.states w lookahead N).views m.sender) 0 []
  unfold sentOnLinkFromView at hx
  rw [h2, List.nil_append] at hx
  obtain ⟨_, _, pfx', hpfx', _, hsub⟩ := hmem x hx
  rw [List.nil_append] at hpfx'
  have hheld_sub : heldOfView pfx' ⊆ heldOfView ((σ.states w lookahead N).views m.sender) := by
    have hmono : ∀ l₁ l₂ : List (Event H R Msg), heldOfView l₁ ⊆ heldOfView (l₁ ++ l₂) := by
      intro l₁ l₂
      induction l₂ using List.reverseRecOn with
      | nil => simp
      | append_singleton l e ih =>
        rw [← List.append_assoc, heldOfView_concat]
        exact ih.trans Finset.subset_union_left
    obtain ⟨rest, hrest⟩ := hpfx'
    rw [← hrest]
    exact hmono pfx' rest
  have hn_held : n ∈ (σ.states w lookahead N).held m.sender := by
    rw [σ.held_eq_heldOfView w lookahead N m.sender]
    exact hheld_sub (hsub hn)
  obtain ⟨e, he, hne⟩ := (σ.mem_held_iff w lookahead N m.sender n).mp hn_held
  obtain ⟨i, hi, t, obs, hi', rfl⟩ := σ.handled_of_mem_views w lookahead he
  set c := n / m.devBlockSize none
  have hmem_blk : n ∈ w.source.block c := by
    unfold CaptureDevice.block
    rw [List.mem_range'_1]
    have h1 : w.source.first c = c * m.devBlockSize none := rfl
    have h2 : w.source.first (c + 1) = (c + 1) * m.devBlockSize none := rfl
    rw [h1, h2]
    have hdiv : c * m.devBlockSize none ≤ n := Nat.div_mul_le_self n (m.devBlockSize none)
    have hlt : n < c * m.devBlockSize none + m.devBlockSize none :=
      Nat.lt_div_mul_add (m.devBlockSize_pos none)
    have hmul : (c + 1) * m.devBlockSize none = c * m.devBlockSize none + m.devBlockSize none := by
      ring
    omega
  have hinv := (σ.frame_times_of_earliest w lookahead (E := fun _ T => T)
    (fun _ _ _ _ ha _ hT => hT.trans (w.network.after _ _ _ _ _ ha).le)
    (fun _ _ => le_rfl) hframes hmem_blk N).1 i hi m.sender t obs hi' hne
  have hhanded_le : w.source.handed c ≤ t := by simpa using hinv
  have hcap_le_handed : d.captureAt f n ≤ w.source.handed c := by
    have hc_last : n ≤ (c + 1) * m.devBlockSize none - 1 := by
      have hlt : n < c * m.devBlockSize none + m.devBlockSize none :=
        Nat.lt_div_mul_add (m.devBlockSize_pos none)
      have hmul : (c + 1) * m.devBlockSize none
          = c * m.devBlockSize none + m.devBlockSize none := by ring
      omega
    have h1 : d.captureAt f n ≤ d.captureAt f ((c + 1) * m.devBlockSize none - 1) :=
      (hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hc_last) m.rate_pos.le)
    exact h1.trans (w.source.handed_after c)
  have ht_eq : σ.eventTime w lookahead i = t := σ.handled_time w lookahead hi'
  have ht_lt : t < t₀ := ht_eq ▸ hN_lt i hi
  linarith

/-- Any entry `(q', t', F')` of `sentOnLinkFromView` at step `N` with `t' < t_cut` already
appears in `sentOnLinkFromView` at `firstGe t_cut` (where `firstGe` is the first step with
`eventTime ≥ t_cut`). -/
private theorem mem_sentOnLink_before_of_time_lt [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (s h : H)
    {N N₁ : ℕ} {t_cut : Time}
    (hN₁_ge : t_cut ≤ σ.eventTime w lookahead N₁)
    {x : ℕ × Time × Finset ℕ}
    (hx : x ∈ (sentOnLinkFromView σ w s h ((σ.states w lookahead N).views s)).2)
    (hxt : x.2.1 < t_cut) :
    x ∈ (sentOnLinkFromView σ w s h ((σ.states w lookahead N₁).views s)).2 := by
  have htimeAt_read : ∀ t : Time, (w.clock s).timeAt ((w.clock s).read t) = some t := by
    classical
    intro t
    unfold Clock.timeAt
    have hex : ∃ u, (w.clock s).read u = (w.clock s).read t := ⟨t, rfl⟩
    rw [dite_eq_left hex, Option.some.injEq]
    exact (w.clock s).strictMono.injective (Classical.choose_spec hex)
  rcases le_or_gt N N₁ with hle | hgt
  · obtain ⟨l, hl, _⟩ := σ.views_append w lookahead hle s
    unfold sentOnLinkFromView at hx ⊢
    rw [hl, sentOnLinkFromViewAux_append]
    obtain ⟨suf, h2, _, _, _⟩ := sentOnLinkFromViewAux_struct σ w s h
      ([] ++ (σ.states w lookahead N).views s) l _ _
    rw [h2]
    exact List.mem_append_left suf hx
  · obtain ⟨l, hl, hev⟩ := σ.views_append w lookahead hgt.le s
    unfold sentOnLinkFromView at hx ⊢
    rw [hl, sentOnLinkFromViewAux_append] at hx
    obtain ⟨suf, h2, _, _, hmem⟩ := sentOnLinkFromViewAux_struct σ w s h
      ([] ++ (σ.states w lookahead N₁).views s) l _ _
    rw [h2] at hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hx₁
    · exfalso
      obtain ⟨e, he, _, _, hte, _⟩ := hmem x hx₂
      obtain ⟨i, hi1, _, stime, obs, hhi', rfl⟩ := hev e he
      rw [htimeAt_read] at hte
      cases hte
      have hsi : σ.eventTime w lookahead i = x.2.1 := σ.handled_time w lookahead hhi'
      have hmono := σ.eventTime_mono w lookahead hi1
      linarith

/-- Product measure of a prefix cylinder intersected with an independent future drop set
under `dropSeqLaw p`. -/
private theorem measure_cyl_inter_dropAll {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : ℕ) (v : Fin q → Bool) (Q : Finset ℕ) (hQ : ∀ i ∈ Q, q ≤ i) :
    dropSeqLaw p {b : ℕ → Bool | (∀ i : Fin q, b i.1 = v i) ∧ ∀ i ∈ Q, b i = true}
      = (ENNReal.ofReal p) ^ Q.card * dropSeqLaw p {b : ℕ → Bool | ∀ i : Fin q, b i.1 = v i} := by
  classical
  let μb : Measure (ℕ → Bool) := dropSeqLaw p
  have hind := iIndepFun_eval_dropSeqLaw hp0 hp1
  have hdisj : Disjoint (Finset.range q) Q := Finset.disjoint_left.mpr fun i hi1 hi2 => by
    have := Finset.mem_range.mp hi1
    have := hQ i hi2
    omega
  let sets : ℕ → Set Bool := fun i =>
    if hi : i < q then {v ⟨i, hi⟩} else {true}
  have hsets_m : ∀ i, MeasurableSet (sets i) := fun i => by
    dsimp only [sets]; split_ifs <;> exact MeasurableSet.singleton _
  have hcyl_eq : {b : ℕ → Bool | ∀ i : Fin q, b i.1 = v i}
      = ⋂ i ∈ Finset.range q, (fun b : ℕ → Bool => b i) ⁻¹' sets i := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range]
    constructor
    · intro hb i hi; dsimp only [sets]; rw [dite_eq_left hi]; exact hb ⟨i, hi⟩
    · intro hb i; have := hb i.1 i.2; dsimp only [sets] at this; rwa [dite_eq_left i.2] at this
  have hboth_eq : {b : ℕ → Bool | (∀ i : Fin q, b i.1 = v i) ∧ ∀ i ∈ Q, b i = true}
      = ⋂ i ∈ Finset.range q ∪ Q, (fun b : ℕ → Bool => b i) ⁻¹' sets i := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_union,
      Finset.mem_range]
    constructor
    · rintro ⟨hb1, hb2⟩ i (hi | hi)
      · dsimp only [sets]; rw [dite_eq_left hi]; exact hb1 ⟨i, hi⟩
      · have hge : q ≤ i := hQ i hi
        dsimp only [sets]; rw [dite_eq_right (by omega)]; exact hb2 i hi
    · intro hb
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have := hb i.1 (Or.inl i.2); dsimp only [sets] at this; rwa [dite_eq_left i.2] at this
      · have := hb i (Or.inr hi); have hge := hQ i hi
        dsimp only [sets] at this; rwa [dite_eq_right (by omega)] at this
  have htrue : ∀ i, μb ((fun b : ℕ → Bool => b i) ⁻¹' {true}) = ENNReal.ofReal p := fun i => by
    have hmp := measurePreserving_eval_dropSeqLaw hp0 hp1 i
    rw [hmp.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet]
    simp [dropLaw]
  change μb _ = (ENNReal.ofReal p) ^ Q.card * μb _
  rw [hboth_eq, hcyl_eq,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.range q ∪ Q) (fun i _ =>
      hsets_m i),
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.range q) (fun i _ => hsets_m i),
    Finset.prod_union hdisj, mul_comm]
  congr 1
  have hprodQ : ∏ i ∈ Q, μb ((fun b : ℕ → Bool => b i) ⁻¹' sets i)
      = ∏ _ ∈ Q, ENNReal.ofReal p := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hge := hQ i hi
    dsimp only [sets]; rw [dite_eq_right (by omega)]; exact htrue i
  rw [hprodQ, Finset.prod_const]

/-- Measurable version of `firstFrames (playsSG S G d r)` in `ℝ≥0∞`. -/
def firstFramesSG (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ, if d ∈ S r k ∧ ∀ j < k, d ∉ S r j then (⌊G r k d⌋₊ + 1 : ℝ≥0∞) else 0

theorem measurable_firstFramesSG {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (r : Fin R) :
    Measurable (firstFramesSG S G r) := by
  classical
  have hterm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      if d ∈ S r k ∧ ∀ j < k, d ∉ S r j then (⌊G r k d⌋₊ + 1 : ℝ≥0∞) else 0 := fun k => by
    have hset : MeasurableSet {d : Draw H R | d ∈ S r k ∧ ∀ j < k, d ∉ S r j} := by
      have heq : {d : Draw H R | d ∈ S r k ∧ ∀ j < k, d ∉ S r j}
          = S r k ∩ ⋂ j < k, (S r j)ᶜ := by ext d; simp
      rw [heq]
      exact (hSm r k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hSm r j).compl)
    have hfl : Measurable fun d : Draw H R => (⌊G r k d⌋₊ + 1 : ℝ≥0∞) :=
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
        (Nat.measurable_floor.comp (hGm r k))).add measurable_const
    exact Measurable.ite hset hfl measurable_const
  have heq : firstFramesSG S G r
      = fun d => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          if d ∈ S r k ∧ ∀ j < k, d ∉ S r j then (⌊G r k d⌋₊ + 1 : ℝ≥0∞) else 0 :=
    funext fun d => by unfold firstFramesSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ => hterm k

theorem firstFramesSG_eq (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (d : Draw H R) :
    firstFramesSG S G r d = (firstFrames (playsSG S G d r) : ℝ≥0∞) := by
  classical
  unfold firstFramesSG firstFrames
  by_cases hex : ∃ k, (playsSG S G d r k).isSome
  · rw [dite_eq_left hex]
    set k₀ := Nat.find hex
    have hk₀_s : (playsSG S G d r k₀).isSome := Nat.find_spec hex
    have hSk₀ : d ∈ S r k₀ := by by_contra h; simp [playsSG, h] at hk₀_s
    have hmin : ∀ j < k₀, d ∉ S r j := fun j hj hSj =>
      Nat.find_min hex hj (by simp [playsSG, hSj])
    have huniq : ∀ k, (d ∈ S r k ∧ ∀ j < k, d ∉ S r j) ↔ k = k₀ := fun k => by
      constructor
      · rintro ⟨hSk, hjk⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin k hlt hSk
        · exact hjk k₀ hgt hSk₀
      · rintro rfl; exact ⟨hSk₀, hmin⟩
    rw [tsum_eq_single k₀ (fun k hne => ite_eq_right (mt (huniq k).mp hne)),
      ite_eq_left ⟨hSk₀, hmin⟩]
    simp [playsSG, hSk₀]
  · rw [dite_eq_right hex, Nat.cast_zero]
    have h0 : ∀ k, ¬ (d ∈ S r k ∧ ∀ j < k, d ∉ S r j) := fun k ⟨hSk, _⟩ =>
      hex ⟨k, by simp [playsSG, hSk]⟩
    simp [h0]

/-- **Single-frame stopping-index cylinder expectation bound on the drop fiber:**
for a fixed regular draw `d`, remote speaker `r` (`m.host r ≠ m.sender`), frame `n` with
`d.outAt f r 0 < d.captureAt f n + δ_fwd`, and subgradient index `k₀ : ℕ`, there exists a
measurable step function `K_step : (ℕ → Bool) → ℝ≥0∞` (vanishing on `StallB ∪ N_b`, and
bounded on non-stalled `b ∉ N_b` by the number of sends on `(s, h)` in `[t_lo, t_hi)` carrying
frame `n`) such that:
```
A * μb (GoodPre_b \ StallB)
  ≤ μb StallB + μb ((GoodPre_b \ StallB) ∩ Untouched_b) + d_sub * ∫⁻ b, K_step b ∂μb
```
with `A = p ^ k₀ * (1 + k₀ * (1 - p))` and `d_sub = p ^ k₀ * (1 - p)` — requiring **zero**
measurability assumptions on `σ` or `Msg`! -/
private theorem blindFiber_frame_expectation_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun u dst => u = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} (hr : m.host r ≠ m.sender)
    {N_b : Set (ℕ → Bool)} (hNbm : MeasurableSet N_b)
    (hNb0 : dropSeqLaw (f.lossProbability m.sender (m.host r)) N_b = 0)
    (hNb_ok : ∀ b ∉ N_b, ∀ r' k,
      σ.plays (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
        (hd.withDrops m.sender (m.host r) b)) lookahead r' k
        = playsSG S G (d.withDrops m.sender (m.host r) b) r' k)
    {B_thr t_lo t_hi : ℝ} {n k₀ : ℕ}
    (ht_lo : t_lo ≤ d.captureAt f n)
    (ht_hi : d.captureAt f n + minCycleRtt m f d m.sender (m.host r) ≤ t_hi)
    (hN₀_gt : d.outAt f r 0 < d.captureAt f n + fwdDelay m f d m.sender (m.host r)) :
    let s := m.sender
    let h := m.host r
    let p := f.lossProbability s h
    let μb := dropSeqLaw p
    let δ_fwd := fwdDelay m f d s h
    let R_cyc := minCycleRtt m f d s h
    let k_pre := outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
    let k_end := outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
    let GoodPre_b : Set (ℕ → Bool) :=
      {b | d.withDrops s h b ∈ S r k_pre
        ∧ bufAtM m f d r k_pre (G r k_pre (d.withDrops s h b)) < B_thr}
    let Untouched_b : Set (ℕ → Bool) :=
      {b | ∀ j < k_end + 1, d.withDrops s h b ∈ S r j → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
    let StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
    let A : ℝ := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
    let d_sub : ℝ := p ^ k₀ * (1 - p)
    ∃ K_step : (ℕ → Bool) → ℝ≥0∞,
      Measurable K_step
      ∧ (∀ b (hnb : b ∉ N_b) (hnot : b ∉ StallB),
          let w := drawWorld m f hex (d.withDrops s h b) (hd.withDrops s h b)
          let hp := nonZeno_of_notMem_speakerStallSet hex (hd.withDrops s h b) σ lookahead
            (hNb_ok b hnb r) hnot
          let N_hi := Nat.find (let ⟨step, hst⟩ := hp t_hi; ⟨step, hst.le⟩)
          K_step b ≤ (((sentOnLinkFromView σ w s h ((σ.states w lookahead N_hi).views s)).2.filter
            fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length : ℝ≥0∞))
      ∧ (∀ b ∈ StallB ∪ N_b, K_step b = 0)
      ∧ ENNReal.ofReal A * μb (GoodPre_b \ StallB)
          ≤ μb StallB + μb ((GoodPre_b \ StallB) ∩ Untouched_b)
            + ENNReal.ofReal d_sub * ∫⁻ b, K_step b ∂μb := by
  classical
  dsimp only
  set s := m.sender
  set h := m.host r
  set p := f.lossProbability s h
  set μb : Measure (ℕ → Bool) := dropSeqLaw p
  set δ_fwd := fwdDelay m f d s h
  set R_cyc := minCycleRtt m f d s h
  set t_n := d.captureAt f n
  set k_pre := outSampleFromM m f d r (t_n + δ_fwd) - 1
  set k_end := outSampleFromM m f d r (t_n + δ_fwd + R_cyc) - 1
  set GoodPre_b : Set (ℕ → Bool) :=
    {b | d.withDrops s h b ∈ S r k_pre
      ∧ bufAtM m f d r k_pre (G r k_pre (d.withDrops s h b)) < B_thr}
  set Untouched_b : Set (ℕ → Bool) :=
    {b | ∀ j < k_end + 1, d.withDrops s h b ∈ S r j → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  set A : ℝ := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
  set d_sub : ℝ := p ^ k₀ * (1 - p)
  have hp0 : 0 ≤ p := f.lossProbability_nonneg s h
  have hp1 : p ≤ 1 := (f.lossProbability_lt_one s h).le
  have hA0 : 0 ≤ A := by
    have : 0 ≤ p ^ k₀ := pow_nonneg hp0 k₀
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  have hd_nn : 0 ≤ d_sub := mul_nonneg (pow_nonneg hp0 k₀) (sub_nonneg.mpr hp1)
  have hR_pos : 0 < R_cyc := minCycleRtt_pos hd s h
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  have hStall_m : MeasurableSet StallB :=
    (measurableSet_speakerStallSet hSm r).preimage hwith_m
  have hBad_m : MeasurableSet (StallB ∪ N_b) := hStall_m.union hNbm
  have hGP_m : MeasurableSet GoodPre_b := by
    have heq : GoodPre_b = (fun b => d.withDrops s h b) ⁻¹' S r k_pre
        ∩ {b | bufAtM m f d r k_pre (G r k_pre (d.withDrops s h b)) < B_thr} := rfl
    rw [heq]
    refine ((hSm r k_pre).preimage hwith_m).inter ?_
    have hbm : Measurable fun b : ℕ → Bool =>
        bufAtM m f d r k_pre (G r k_pre (d.withDrops s h b)) := by
      unfold bufAtM
      have hcap : Measurable fun b : ℕ → Bool =>
          d.captureAtM f ⌊G r k_pre (d.withDrops s h b)⌋₊ :=
        (Measurable.of_discrete (f := fun k : ℕ => d.captureAtM f k)).comp
          (Nat.measurable_floor.comp ((hGm r k_pre).comp hwith_m))
      exact ((measurable_const.sub hcap).sub measurable_const).max measurable_const
    exact measurableSet_lt hbm measurable_const
  have hUnt_m : MeasurableSet Untouched_b := by
    have heq : Untouched_b = ⋂ j ∈ Finset.range (k_end + 1),
        (((fun b => d.withDrops s h b) ⁻¹' S r j)ᶜ
          ∪ {b | 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}) := by
      ext b; simp [Untouched_b, imp_iff_not_or]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      ((hSm r j).preimage hwith_m).compl.union
        (measurableSet_le measurable_const (((hGm r j).comp hwith_m).sub measurable_const).abs)
  -- Helper shorthand for `drawWorld` on drop sequence `b` and `firstGe`.
  let wOf : (ℕ → Bool) → World H R := fun b =>
    drawWorld m f hex (d.withDrops s h b) (hd.withDrops s h b)
  let Active : Set (ℕ → Bool) := GoodPre_b \ (StallB ∪ N_b)
  have hAct_m : MeasurableSet Active := hGP_m.diff hBad_m
  have hprog_of : ∀ {b}, b ∉ StallB ∪ N_b
    → ∀ T : Time, ∃ step, T < σ.eventTime (wOf b) lookahead step :=
    fun hb => nonZeno_of_notMem_speakerStallSet hex (hd.withDrops s h _) σ lookahead
      (hNb_ok _ (fun h' => hb (Or.inr h')) r) (fun h' => hb (Or.inl h'))
  let firstGe : ∀ (b : ℕ → Bool), b ∉ StallB ∪ N_b → Time → ℕ := fun b hb t =>
    Nat.find (let ⟨step, hst⟩ := hprog_of hb t; ⟨step, hst.le⟩)
  let q0Of : ∀ (b : ℕ → Bool), b ∉ StallB ∪ N_b → ℕ := fun b hb =>
    (σ.states (wOf b) lookahead (firstGe b hb t_n)).sentCount s h
  let LviewOf : ∀ (b : ℕ → Bool), b ∉ StallB ∪ N_b → List (ℕ × Time × Finset ℕ) := fun b hb =>
    (sentOnLinkFromView σ (wOf b) s h
      ((σ.states (wOf b) lookahead (firstGe b hb (t_n + R_cyc))).views s)).2
  let QblindOf : ∀ (b : ℕ → Bool), b ∉ StallB ∪ N_b → Finset ℕ := fun b hb =>
    (((LviewOf b hb).filter fun x => n ∈ x.2.2).map Prod.fst).toFinset
  -- Key causal invariance lemma between any two non-stalled `b₁, b₂` agreeing below `q0Of b₁`:
  have hpair_eq : ∀ {b₁ b₂ : ℕ → Bool} (hb₁ : b₁ ∉ StallB ∪ N_b) (hb₂ : b₂ ∉ StallB ∪ N_b),
      (∀ q < q0Of b₁ hb₁, b₁ q = b₂ q) →
      q0Of b₁ hb₁ = q0Of b₂ hb₂
        ∧ LviewOf b₁ hb₁ = LviewOf b₂ hb₂
        ∧ (b₁ ∈ GoodPre_b ↔ b₂ ∈ GoodPre_b) := by
    intro b₁ b₂ hb₁ hb₂ hpref
    have hsrc : (wOf b₁).source = (wOf b₂).source := rfl
    have hspk : (wOf b₁).speaker = (wOf b₂).speaker := rfl
    have hclk : (wOf b₁).clock = (wOf b₂).clock := rfl
    have hsnd : (wOf b₁).sender = (wOf b₂).sender := rfl
    have hhst : (wOf b₁).host = (wOf b₂).host := rfl
    have htgt : (wOf b₁).target = (wOf b₂).target := rfl
    have hreach : ∀ i j t q, (wOf b₁).network.reach i j t q = (wOf b₂).network.reach i j t q := by
      intro i j t q; rfl
    have hdel : ∀ i j t q, (i ≠ s ∨ j ≠ h ∨ q < q0Of b₁ hb₁) →
        (wOf b₁).network.deliver i j t q = (wOf b₂).network.deliver i j t q := by
      intro i j t q hcond
      show (d.withDrops s h b₁).delivery f i j t q = (d.withDrops s h b₂).delivery f i j t q
      unfold Draw.delivery Draw.lost Draw.observed Draw.reaches Draw.arrivesAtRx Draw.released
        Draw.channelTime Draw.leaves Draw.txJitter Draw.rxJitter Draw.jitter Draw.withDrops
      dsimp only
      rcases hcond with hi | hj | hlt
      · simp [hi]
      · simp [hj]
      · by_cases hij : i = s ∧ j = h
        · simp [hij, hpref q hlt]
        · simp [hij]
    have hcost_pos : ∀ i j, 0 < fwdDelay m f d i j := fun i j => fwdDelay_pos hd i j
    have hdly₁ : ∀ i j u q a, (wOf b₁).network.deliver i j u q = some a →
        u + fwdDelay m f d i j ≤ a := fun _ _ _ _ _ ha =>
      deliver_ge_add_fwdDelay hex (hd.withDrops s h b₁) ha
    have hdly₂ : ∀ i j u q a, (wOf b₂).network.deliver i j u q = some a →
        u + fwdDelay m f d i j ≤ a := fun _ _ _ _ _ ha =>
      deliver_ge_add_fwdDelay hex (hd.withDrops s h b₂) ha
    have hvc := views_eq_before_cut σ (wOf b₁) (wOf b₂) lookahead s h t_n (fwdDelay m f d)
      hcost_pos hsrc hspk hclk hsnd hhst htgt hreach hdly₁ hdly₂
      (hprog_of hb₁) (hprog_of hb₂) hdel
    have hcut_s : t_n + fwdDelay m f d s h + minPathDelay (fwdDelay m f d) h s = t_n + R_cyc := by
      dsimp only [R_cyc, minCycleRtt]; ring
    have hvs_tn : (σ.states (wOf b₁) lookahead (firstGe b₁ hb₁ t_n)).views s
        = (σ.states (wOf b₂) lookahead (firstGe b₂ hb₂ t_n)).views s :=
      hvc.1 s t_n (by dsimp only; rw [hcut_s]; linarith)
    have hvs_cyc : (σ.states (wOf b₁) lookahead (firstGe b₁ hb₁ (t_n + R_cyc))).views s
        = (σ.states (wOf b₂) lookahead (firstGe b₂ hb₂ (t_n + R_cyc))).views s :=
      hvc.1 s (t_n + R_cyc) (by dsimp only; rw [hcut_s])
    have hq_eq : q0Of b₁ hb₁ = q0Of b₂ hb₂ := by
      change (σ.states (wOf b₁) lookahead (firstGe b₁ hb₁ t_n)).sentCount (wOf b₁).sender h
        = (σ.states (wOf b₂) lookahead (firstGe b₂ hb₂ t_n)).sentCount (wOf b₂).sender h
      rw [(held_frame_mem_sentOnLink_of_views σ (wOf b₁) lookahead h hr hframes _).1,
        (held_frame_mem_sentOnLink_of_views σ (wOf b₂) lookahead h hr hframes _).1]
      change (sentOnLinkFromView σ (wOf b₁) s h
          ((σ.states (wOf b₁) lookahead (firstGe b₁ hb₁ t_n)).views s)).1
        = (sentOnLinkFromView σ (wOf b₂) s h
          ((σ.states (wOf b₂) lookahead (firstGe b₂ hb₂ t_n)).views s)).1
      rw [hvs_tn, sentOnLinkFromView_congr_clock σ (wOf b₁) (wOf b₂) s h rfl]
    have hL_eq : LviewOf b₁ hb₁ = LviewOf b₂ hb₂ := by
      dsimp only [LviewOf]
      rw [hvs_cyc, sentOnLinkFromView_congr_clock σ (wOf b₁) (wOf b₂) s h rfl]
    have hcut_h : t_n + fwdDelay m f d s h + minPathDelay (fwdDelay m f d) h h = t_n + δ_fwd := by
      unfold minPathDelay
      rw [minHopDist_self (fun i j => (hcost_pos i j).le), add_zero]
    have hk_pre_le : ((wOf b₁).speaker r).out k_pre ≤ t_n + δ_fwd := by
      have h1 := (outSampleFromM_bounds hd r hN₀_gt).2.1
      exact h1.le
    have hplays_kpre : σ.plays (wOf b₁) lookahead r k_pre = σ.plays (wOf b₂) lookahead r k_pre :=
      plays_eq_of_views_eq_before σ (wOf b₁) (wOf b₂) lookahead hspk hclk hhst
        (hprog_of hb₁) (hprog_of hb₂) (fun t ht => hvc.2 h t (by dsimp only; rwa [hcut_h]))
        hk_pre_le
    have hsg_eq : playsSG S G (d.withDrops s h b₁) r k_pre
      = playsSG S G (d.withDrops s h b₂) r k_pre := by
      rw [← hNb_ok b₁ (fun h' => hb₁ (Or.inr h')) r k_pre,
        ← hNb_ok b₂ (fun h' => hb₂ (Or.inr h')) r k_pre, hplays_kpre]
    have hgp_iff : b₁ ∈ GoodPre_b ↔ b₂ ∈ GoodPre_b := by
      simp only [GoodPre_b, Set.mem_ofPred_eq]
      by_cases h1 : d.withDrops s h b₁ ∈ S r k_pre
      · by_cases h2 : d.withDrops s h b₂ ∈ S r k_pre
        · simp only [playsSG, h1, h2, ↓reduceIte, Option.some.injEq] at hsg_eq
          simp [h1, h2, hsg_eq]
        · simp [playsSG, h1, h2] at hsg_eq
      · by_cases h2 : d.withDrops s h b₂ ∈ S r k_pre
        · simp [playsSG, h1, h2] at hsg_eq
        · simp [h1, h2]
    exact ⟨hq_eq, hL_eq, hgp_iff⟩
  -- Define the countable family of active prefix cylinders `Cyl p.1 p.2` for `p ∈ ActPairs`.
  let Cyl : (Σ q : ℕ, Fin q → Bool) → Set (ℕ → Bool) := fun p =>
    {b | ∀ i : Fin p.1, b i.1 = p.2 i}
  have hCyl_m : ∀ p, MeasurableSet (Cyl p) := fun p => by
    have heq : Cyl p = ⋂ i : Fin p.1, (fun b : ℕ → Bool => b i.1) ⁻¹' {p.2 i} := by
      ext b; simp [Cyl]
    rw [heq]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) (MeasurableSet.singleton _)
  let ActSet : Set (Σ q : ℕ, Fin q → Bool) :=
    {p | ∃ (b : ℕ → Bool) (hb : b ∈ Active), q0Of b hb.2 = p.1 ∧ ∀ i : Fin p.1, b i.1 = p.2 i}
  have hAct_cover : Active ⊆ ⋃ p ∈ ActSet, Cyl p := by
    intro b hb
    refine Set.mem_iUnion₂.mpr ⟨⟨q0Of b hb.2, fun i => b i.1⟩, ⟨b, hb, rfl, fun _ => rfl⟩,
      fun _ => rfl⟩
  have hAct_sub : ∀ p ∈ ActSet, Cyl p \ (StallB ∪ N_b) ⊆ Active := by
    rintro p ⟨b₀, hb₀, hq₀, hv₀⟩ b ⟨hb_cyl, hb_not⟩
    have hpref : ∀ q < q0Of b₀ hb₀.2, b₀ q = b q := fun q hq => by
      have hq' : q < p.1 := hq₀ ▸ hq
      rw [hv₀ ⟨q, hq'⟩, hb_cyl ⟨q, hq'⟩]
    exact ⟨(hpair_eq hb₀.2 hb_not hpref).2.2.mp hb₀.1, hb_not⟩
  have hAct_disj : ActSet.PairwiseDisjoint Cyl := by
    rintro ⟨q₁, v₁⟩ ⟨b₁, hb₁, hq₁, hv₁⟩ ⟨q₂, v₂⟩ ⟨b₂, hb₂, hq₂, hv₂⟩ hne
    dsimp only at hq₁ hv₁ hq₂ hv₂
    rw [Function.onFun, Set.disjoint_left]
    intro b hbc₁ hbc₂
    dsimp only [Cyl] at hbc₁ hbc₂
    apply hne
    rcases le_total q₁ q₂ with h12 | h21
    · have hpref : ∀ q < q0Of b₁ hb₁.2, b₁ q = b₂ q := fun q hq => by
        have hq' : q < q₁ := hq₁ ▸ hq
        rw [hv₁ ⟨q, hq'⟩, ← hbc₁ ⟨q, hq'⟩, hbc₂ ⟨q, lt_of_lt_of_le hq' h12⟩,
          ← hv₂ ⟨q, lt_of_lt_of_le hq' h12⟩]
      have heq_q : q₁ = q₂ := by
        have := (hpair_eq hb₁.2 hb₂.2 hpref).1
        omega
      subst heq_q
      congr 1; funext i; rw [← hbc₁ i, hbc₂ i]
    · have hpref : ∀ q < q0Of b₂ hb₂.2, b₂ q = b₁ q := fun q hq => by
        have hq' : q < q₂ := hq₂ ▸ hq
        rw [hv₂ ⟨q, hq'⟩, ← hbc₂ ⟨q, hq'⟩, hbc₁ ⟨q, lt_of_lt_of_le hq' h21⟩,
          ← hv₁ ⟨q, lt_of_lt_of_le hq' h21⟩]
      have heq_q : q₂ = q₁ := by
        have := (hpair_eq hb₂.2 hb₁.2 hpref).1
        omega
      subst heq_q
      congr 1; funext i; rw [← hbc₁ i, hbc₂ i]
  -- Pick a canonical witness `wit p` and blind-set cardinality `Kv p` for each `p : ActSet`.
  let wit : (p : ActSet) → ℕ → Bool := fun p => Classical.choose p.2
  have hwit_spec : ∀ p : ActSet, ∃ hb : wit p ∈ Active,
      q0Of (wit p) hb.2 = p.1.1 ∧ ∀ i : Fin p.1.1, wit p i.1 = p.1.2 i :=
    fun p => Classical.choose_spec p.2
  let witAct : ∀ p : ActSet, wit p ∈ Active := fun p => (hwit_spec p).1
  let Qv : ActSet → Finset ℕ := fun p => QblindOf (wit p) (witAct p).2
  -- On every `p : ActSet`, all `q' ∈ Qv p` satisfy `p.1.1 ≤ q'`.
  have hQv_ge : ∀ p : ActSet, ∀ q' ∈ Qv p, p.1.1 ≤ q' := by
    intro p q' hq'
    set b₀ := wit p
    have hb₀ : b₀ ∈ Active := witAct p
    have hq₀ : q0Of b₀ hb₀.2 = p.1.1 := (hwit_spec p).2.1
    rw [← hq₀]
    dsimp only [Qv, QblindOf] at hq'
    rw [List.mem_toFinset, List.mem_map] at hq'
    obtain ⟨x, hx_filt, rfl⟩ := hq'
    rw [List.mem_filter] at hx_filt
    have hx_L : x ∈ LviewOf b₀ hb₀.2 := hx_filt.1
    have hn_x : n ∈ x.2.2 := by simpa using hx_filt.2
    -- `firstGe t_n ≤ firstGe (t_n + R_cyc)`, and `n` cannot appear before `firstGe t_n`!
    have hle_step : firstGe b₀ hb₀.2 t_n ≤ firstGe b₀ hb₀.2 (t_n + R_cyc) := by
      refine Nat.find_min' _ ?_
      have := Nat.find_spec (let ⟨step, hst⟩ := hprog_of hb₀.2 (t_n + R_cyc); ⟨step, hst.le⟩)
      linarith
    obtain ⟨l, hl, _⟩ := σ.views_append (wOf b₀) lookahead hle_step s
    have hnot_pre : x ∉ (sentOnLinkFromView σ (wOf b₀) s h
        ((σ.states (wOf b₀) lookahead (firstGe b₀ hb₀.2 t_n)).views s)).2 := fun hmem =>
      not_mem_sentOnLink_of_capture_ge hex (hd.withDrops s h b₀) σ lookahead h hframes
        le_rfl (fun i hi => not_le.mp (Nat.find_min _ hi)) x hmem hn_x
    have hq_eq_sent : q0Of b₀ hb₀.2
        = (sentOnLinkFromView σ (wOf b₀) s h
            ((σ.states (wOf b₀) lookahead (firstGe b₀ hb₀.2 t_n)).views s)).1 :=
      (held_frame_mem_sentOnLink_of_views σ (wOf b₀) lookahead h hr hframes _).1
    rw [hq_eq_sent]
    dsimp only [LviewOf, sentOnLinkFromView] at hx_L hnot_pre ⊢
    rw [hl, sentOnLinkFromViewAux_append] at hx_L
    obtain ⟨suf, h2, _, hmap, _⟩ := sentOnLinkFromViewAux_struct σ (wOf b₀) s h
      ([] ++ (σ.states (wOf b₀) lookahead (firstGe b₀ hb₀.2 t_n)).views s) l _ _
    rw [h2] at hx_L
    rcases List.mem_append.mp hx_L with hx₁ | hx₂
    · exact absurd hx₁ hnot_pre
    · have hmem_fst : x.1 ∈ suf.map Prod.fst := List.mem_map_of_mem hx₂
      rw [hmap, List.mem_range'] at hmem_fst
      obtain ⟨k', _, hk'⟩ := hmem_fst
      omega
  -- On every `c : ActSet`, if `b ∈ Cyl c \ (StallB ∪ N_b)` has all `q' ∈ Qv c` dropped,
  -- then `b ∈ Untouched_b`!
  have hDrop_untouched : ∀ c : ActSet, ∀ b ∈ Cyl c.1 \ (StallB ∪ N_b),
      (∀ q' ∈ Qv c, b q' = true) → b ∈ Untouched_b := by
    intro c b ⟨hb_cyl, hb_not⟩ hdrop
    set b₀ := wit c
    have hb₀ : b₀ ∈ Active := witAct c
    have hpref : ∀ q < q0Of b₀ hb₀.2, b₀ q = b q := fun q hq => by
      have hq' : q < c.1.1 := (hwit_spec c).2.1 ▸ hq
      have hbc : b q = c.1.2 ⟨q, hq'⟩ := hb_cyl ⟨q, hq'⟩
      rw [hbc]; exact (hwit_spec c).2.2 ⟨q, hq'⟩
    have hL_eq : LviewOf b₀ hb₀.2 = LviewOf b hb_not := (hpair_eq hb₀.2 hb_not hpref).2.1
    intro j hj hSj
    by_contra hlt
    push Not at hlt
    have hplay_j : σ.plays (wOf b) lookahead r j = some (G r j (d.withDrops s h b)) := by
      rw [hNb_ok b (fun h' => hb_not (Or.inr h')) r j]; simp [playsSG, hSj]
    set x := G r j (d.withDrops s h b)
    obtain ⟨blk, step, hkb, hasked_le, hearly, hheld⟩ :=
      exists_asked_of_plays_some σ (wOf b) lookahead hplay_j
    have hout_gt : ((wOf b).speaker r).asked blk < ((wOf b).speaker r).out j := by
      by_contra hle
      have hnone := σ.plays_eq_none_of_out_le (wOf b) lookahead hkb (not_lt.mp hle)
      rw [hplay_j] at hnone; exact absurd hnone (by simp)
    have hn_held : n ∈ (σ.states (wOf b) lookahead step).held h := by
      have hp := σ.plays_of_asked_step_of_lt (wOf b) lookahead hasked_le hearly hkb hout_gt
      rw [hplay_j, hheld] at hp
      unfold playable at hp; simp only at hp
      split_ifs at hp with hok
      have hla : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by exact_mod_cast lookahead.pos
      exact hok.2 n (by rw [abs_sub_comm]; linarith)
    obtain ⟨q', t', F', a, hx_step, hnF', hdel_a, i, hi_lt, hev_i⟩ :=
      (held_frame_mem_sentOnLink_of_views σ (wOf b) lookahead h hr hframes step).2.1 n hn_held
    have ha_lt : a < t_n + δ_fwd + R_cyc := by
      have h1 : a ≤ σ.eventTime (wOf b) lookahead step :=
        hev_i ▸ σ.eventTime_mono (wOf b) lookahead hi_lt.le
      have h2 : σ.eventTime (wOf b) lookahead step = ((wOf b).speaker r).asked blk := by
        unfold Solution.eventTime; rw [hearly]; rfl
      have h3 : ((wOf b).speaker r).out j < t_n + δ_fwd + R_cyc := by
        have hke_b := outSampleFromM_bounds hd r (t := t_n + δ_fwd + R_cyc) (by linarith)
        have hke_eq : k_end + 1 = outSampleFromM m f d r (t_n + δ_fwd + R_cyc) := by
          dsimp only [k_end]; have := hke_b.1; omega
        exact outAt_lt_of_lt_outSampleFromM hd r (t_n + δ_fwd + R_cyc) (by omega)
      linarith
    have ht'_lt : t' < t_n + R_cyc := by
      have hdly := deliver_ge_add_fwdDelay hex (hd.withDrops s h b) hdel_a
      change t' + δ_fwd ≤ a at hdly
      linarith
    have hx_L : (q', t', F') ∈ LviewOf b hb_not :=
      mem_sentOnLink_before_of_time_lt σ (wOf b) lookahead s h
        (Nat.find_spec (let ⟨step', hst⟩ := hprog_of hb_not (t_n + R_cyc); ⟨step', hst.le⟩))
        hx_step ht'_lt
    have hq'_in : q' ∈ Qv c := by
      dsimp only [Qv, QblindOf]
      rw [hL_eq, List.mem_toFinset, List.mem_map]
      exact ⟨(q', t', F'), List.mem_filter.mpr ⟨hx_L, by simpa using hnF'⟩, rfl⟩
    have hbq' : b q' = true := hdrop q' hq'_in
    have hnone_del : (wOf b).network.deliver (wOf b).sender h t' q' = none := by
      show (d.withDrops s h b).delivery f s h t' q' = none
      unfold Draw.delivery Draw.lost Draw.withDrops
      simp [hbq']
    rw [hnone_del] at hdel_a; exact absurd hdel_a (by simp)
  -- Per-cylinder linearized inequality:
  have hper_cyl : ∀ c : ActSet,
      ENNReal.ofReal A * μb (Cyl c.1 \ (StallB ∪ N_b))
        ≤ μb (Cyl c.1 ∩ StallB)
          + μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b)
          + ENNReal.ofReal d_sub * ((Qv c).card : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b)) := by
    intro c
    set Kv := (Qv c).card
    rcases le_or_gt A (d_sub * (Kv : ℝ)) with hge | hlt
    · calc ENNReal.ofReal A * μb (Cyl c.1 \ (StallB ∪ N_b))
          ≤ ENNReal.ofReal (d_sub * (Kv : ℝ)) * μb (Cyl c.1 \ (StallB ∪ N_b)) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hge) _
        _ = ENNReal.ofReal d_sub * (Kv : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b)) := by
            rw [ENNReal.ofReal_mul hd_nn, ENNReal.ofReal_natCast]
        _ ≤ _ := le_add_self
    · have hsub_le_pow : A - d_sub * (Kv : ℝ) ≤ p ^ Kv := by
        have h1 := lossLine_le_pow hp0 hp1 k₀ Kv
        unfold lossLine at h1
        dsimp only [A, d_sub]
        linarith
      set DropAll : Set (ℕ → Bool) :=
        {b | (∀ i : Fin c.1.1, b i.1 = c.1.2 i) ∧ ∀ q' ∈ Qv c, b q' = true}
      have hdrop_meas : μb DropAll = (ENNReal.ofReal p) ^ Kv * μb (Cyl c.1) :=
        measure_cyl_inter_dropAll hp0 hp1 c.1.1 c.1.2 (Qv c) (hQv_ge c)
      have hdrop_sub : DropAll
          ⊆ (Cyl c.1 ∩ StallB) ∪ N_b ∪ ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b) := by
        intro b hb
        by_cases hbad : b ∈ StallB ∪ N_b
        · rcases hbad with hst | hnb
          · exact Or.inl (Or.inl ⟨hb.1, hst⟩)
          · exact Or.inl (Or.inr hnb)
        · exact Or.inr ⟨⟨hb.1, hbad⟩, hDrop_untouched c b ⟨hb.1, hbad⟩ hb.2⟩
      have hdrop_ub : (ENNReal.ofReal p) ^ Kv * μb (Cyl c.1)
          ≤ μb (Cyl c.1 ∩ StallB) + μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b) := by
        rw [← hdrop_meas]
        calc μb DropAll
            ≤ μb ((Cyl c.1 ∩ StallB) ∪ N_b ∪ ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b)) :=
              measure_mono hdrop_sub
          _ ≤ μb ((Cyl c.1 ∩ StallB) ∪ N_b)
                + μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b) := measure_union_le _ _
          _ ≤ μb (Cyl c.1 ∩ StallB) + μb N_b
                + μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b) :=
              add_le_add (measure_union_le _ _) le_rfl
          _ = μb (Cyl c.1 ∩ StallB) + μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b) := by
              rw [hNb0, add_zero]
      have hA_split : ENNReal.ofReal A
          = ENNReal.ofReal (A - d_sub * (Kv : ℝ)) + ENNReal.ofReal d_sub * (Kv : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd_nn,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hlt.le) (mul_nonneg hd_nn (Nat.cast_nonneg _)),
          sub_add_cancel]
      have hpow_eq : ENNReal.ofReal (p ^ Kv) = (ENNReal.ofReal p) ^ Kv :=
        ENNReal.ofReal_pow hp0 Kv
      calc ENNReal.ofReal A * μb (Cyl c.1 \ (StallB ∪ N_b))
          = ENNReal.ofReal (A - d_sub * (Kv : ℝ)) * μb (Cyl c.1 \ (StallB ∪ N_b))
              + ENNReal.ofReal d_sub * (Kv : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b)) := by
            rw [hA_split, add_mul]
        _ ≤ (ENNReal.ofReal p) ^ Kv * μb (Cyl c.1)
              + ENNReal.ofReal d_sub * (Kv : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b)) :=
            add_le_add (mul_le_mul' (hpow_eq ▸ ENNReal.ofReal_le_ofReal hsub_le_pow)
              (measure_mono Set.sdiff_subset)) le_rfl
        _ ≤ _ := add_le_add hdrop_ub le_rfl
  -- Define the measurable step function `K_step` on `ℕ → Bool`!
  let K_step : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    ∑' c : ActSet, (Cyl c.1 \ (StallB ∪ N_b)).indicator (fun _ => ((Qv c).card : ℝ≥0∞)) b
  have hK_meas : Measurable K_step :=
    Measurable.tsum fun c => measurable_const.indicator ((hCyl_m c.1).diff hBad_m)
  have hK_zero_bad : ∀ b ∈ StallB ∪ N_b, K_step b = 0 := fun b hb => by
    dsimp only [K_step]
    rw [tsum_eq_zero_iff]
    intro c
    exact Set.indicator_of_notMem (fun (h' : b ∈ Cyl c.1 \ (StallB ∪ N_b)) => h'.2 hb) _
  have hK_ub : ∀ b (hnb : b ∉ N_b) (hnot : b ∉ StallB),
      let w := drawWorld m f hex (d.withDrops s h b) (hd.withDrops s h b)
      let hp := nonZeno_of_notMem_speakerStallSet hex (hd.withDrops s h b) σ lookahead
        (hNb_ok b hnb r) hnot
      let N_hi := Nat.find (let ⟨step, hst⟩ := hp t_hi; ⟨step, hst.le⟩)
      K_step b ≤ (((sentOnLinkFromView σ w s h ((σ.states w lookahead N_hi).views s)).2.filter
        fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length : ℝ≥0∞) := by
    intro b hnb hnot
    dsimp only
    have hb_not : b ∉ StallB ∪ N_b := fun h' => h'.elim hnot hnb
    by_cases hex_p : ∃ c : ActSet, b ∈ Cyl c.1 \ (StallB ∪ N_b)
    · obtain ⟨c₀, hc₀⟩ := hex_p
      have huniq : ∀ c : ActSet, c ≠ c₀ → b ∉ Cyl c.1 \ (StallB ∪ N_b) := fun c hne hc =>
        Set.disjoint_left.mp (hAct_disj c.2 c₀.2 (fun heq => hne (Subtype.ext heq))) hc.1 hc₀.1
      have hK_eq : K_step b = ((Qv c₀).card : ℝ≥0∞) := by
        dsimp only [K_step]
        rw [tsum_eq_single c₀ (fun c hne => Set.indicator_of_notMem (huniq c hne) _),
          Set.indicator_of_mem hc₀]
      rw [hK_eq]
      set b₀ := wit c₀
      have hb₀ : b₀ ∈ Active := witAct c₀
      have hpref : ∀ q < q0Of b₀ hb₀.2, b₀ q = b q := fun q hq => by
        have hq' : q < c₀.1.1 := (hwit_spec c₀).2.1 ▸ hq
        have hbc : b q = c₀.1.2 ⟨q, hq'⟩ := hc₀.1 ⟨q, hq'⟩
        rw [hbc]; exact (hwit_spec c₀).2.2 ⟨q, hq'⟩
      have hL_eq : LviewOf b₀ hb₀.2 = LviewOf b hb_not := (hpair_eq hb₀.2 hb_not hpref).2.1
      set w := wOf b
      set hp := nonZeno_of_notMem_speakerStallSet hex (hd.withDrops s h b) σ lookahead
        (hNb_ok b hnb r) hnot
      set N_hi := Nat.find (let ⟨step, hst⟩ := hp t_hi; ⟨step, hst.le⟩)
      set L_hi := (sentOnLinkFromView σ w s h ((σ.states w lookahead N_hi).views s)).2
      have hle_N : firstGe b hb_not (t_n + R_cyc) ≤ N_hi := by
        refine Nat.find_min' _ ?_
        have := Nat.find_spec (let ⟨step, hst⟩ := hp t_hi; ⟨step, hst.le⟩)
        linarith
      obtain ⟨l_hi, hl_hi, _⟩ := σ.views_append w lookahead hle_N s
      have hL_sub : ∀ x ∈ LviewOf b hb_not, x ∈ L_hi := by
        intro x hx
        dsimp only [LviewOf, L_hi, sentOnLinkFromView] at hx ⊢
        rw [hl_hi, sentOnLinkFromViewAux_append]
        obtain ⟨suf, h2, _, _, _⟩ := sentOnLinkFromViewAux_struct σ w s h
          ([] ++ (σ.states w lookahead (firstGe b hb_not (t_n + R_cyc))).views s) l_hi _ _
        rw [h2]; exact List.mem_append_left suf hx
      have htime_lo_hi : ∀ x ∈ LviewOf b hb_not, n ∈ x.2.2 → t_lo ≤ x.2.1 ∧ x.2.1 < t_hi := by
        intro x hx hn_x
        have htimeAt_read : ∀ t : Time, (w.clock s).timeAt ((w.clock s).read t) = some t := by
          intro t; unfold Clock.timeAt
          have hex' : ∃ u, (w.clock s).read u = (w.clock s).read t := ⟨t, rfl⟩
          rw [dite_eq_left hex', Option.some.injEq]
          exact (w.clock s).strictMono.injective (Classical.choose_spec hex')
        have hlo : t_lo ≤ x.2.1 := by
          by_contra hlt_lo
          have hlt_tn : x.2.1 < t_n := lt_of_lt_of_le (not_le.mp hlt_lo) ht_lo
          have hx_pre := mem_sentOnLink_before_of_time_lt σ w lookahead s h
            (Nat.find_spec (let ⟨step, hst⟩ := hprog_of hb_not t_n; ⟨step, hst.le⟩)) hx hlt_tn
          exact not_mem_sentOnLink_of_capture_ge hex (hd.withDrops s h b) σ lookahead h hframes
            le_rfl (fun i hi => not_le.mp (Nat.find_min _ hi)) x hx_pre hn_x
        have hhi : x.2.1 < t_hi := by
          obtain ⟨suf, h2, _, _, hmem⟩ := sentOnLinkFromViewAux_struct σ w s h []
            ((σ.states w lookahead (firstGe b hb_not (t_n + R_cyc))).views s) 0 []
          dsimp only [LviewOf, sentOnLinkFromView] at hx
          rw [h2, List.nil_append] at hx
          obtain ⟨e, he, _, _, hte, _⟩ := hmem x hx
          obtain ⟨i, hi, stime, obs, hhi', rfl⟩ := σ.handled_of_mem_views w lookahead he
          rw [htimeAt_read] at hte; cases hte
          have hsi : σ.eventTime w lookahead i = x.2.1 := σ.handled_time w lookahead hhi'
          have hlt_cyc : x.2.1 < t_n + R_cyc := hsi ▸ not_le.mp (Nat.find_min _ hi)
          linarith
        exact ⟨hlo, hhi⟩
      have hcard_le : (Qv c₀).card
          ≤ (L_hi.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length := by
        dsimp only [Qv, QblindOf]
        rw [hL_eq]
        set F1 := (LviewOf b hb_not).filter fun x => n ∈ x.2.2
        set F2 := L_hi.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2
        have hsub_to : (F1.map Prod.fst).toFinset ⊆ (F2.map Prod.fst).toFinset := by
          intro q' hq'
          rw [List.mem_toFinset, List.mem_map] at hq' ⊢
          obtain ⟨x, hx1, rfl⟩ := hq'
          rw [List.mem_filter] at hx1
          have hnx : n ∈ x.2.2 := by simpa using hx1.2
          have htb := htime_lo_hi x hx1.1 hnx
          exact ⟨x, List.mem_filter.mpr ⟨hL_sub x hx1.1, by simp [htb.1, htb.2, hnx]⟩, rfl⟩
        calc (F1.map Prod.fst).toFinset.card
            ≤ (F2.map Prod.fst).toFinset.card := Finset.card_le_card hsub_to
          _ ≤ (F2.map Prod.fst).length := List.toFinset_card_le _
          _ = F2.length := List.length_map _
      exact_mod_cast hcard_le
    · push Not at hex_p
      have h0 : K_step b = 0 := by
        dsimp only [K_step]
        rw [tsum_eq_zero_iff]
        intro c; exact Set.indicator_of_notMem (hex_p c) _
      rw [h0]; exact zero_le
  -- Sum `hper_cyl` over all `c : ActSet` (countable pairwise-disjoint measurable cylinders)!
  have hK_int : ∫⁻ b, K_step b ∂μb
      = ∑' c : ActSet, ((Qv c).card : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b)) := by
    dsimp only [K_step]
    rw [lintegral_tsum (f := fun (c : ActSet) (b : ℕ → Bool) =>
        (Cyl c.1 \ (StallB ∪ N_b)).indicator (fun _ => ((Qv c).card : ℝ≥0∞)) b)
      fun c => (measurable_const.indicator ((hCyl_m c.1).diff hBad_m)).aemeasurable]
    refine tsum_congr fun c => lintegral_indicator_const ((hCyl_m c.1).diff hBad_m) _
  have hdisj_sub : Pairwise fun c₁ c₂ : ActSet =>
      Disjoint (Cyl c₁.1 \ (StallB ∪ N_b)) (Cyl c₂.1 \ (StallB ∪ N_b)) := fun c₁ c₂ hne =>
    (hAct_disj c₁.2 c₂.2 (fun h => hne (Subtype.ext h))).mono Set.sdiff_subset Set.sdiff_subset
  have hdisj_st : Pairwise fun c₁ c₂ : ActSet =>
      Disjoint (Cyl c₁.1 ∩ StallB) (Cyl c₂.1 ∩ StallB) := fun c₁ c₂ hne =>
    (hAct_disj c₁.2 c₂.2 (fun h => hne (Subtype.ext h))).mono
      Set.inter_subset_left Set.inter_subset_left
  have hdisj_un : Pairwise fun c₁ c₂ : ActSet =>
      Disjoint ((Cyl c₁.1 \ (StallB ∪ N_b)) ∩ Untouched_b)
        ((Cyl c₂.1 \ (StallB ∪ N_b)) ∩ Untouched_b) := fun c₁ c₂ hne =>
    (hdisj_sub hne).mono Set.inter_subset_left Set.inter_subset_left
  have hunion_act : (⋃ c : ActSet, Cyl c.1 \ (StallB ∪ N_b)) = Active := by
    ext b; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩; exact hAct_sub c.1 c.2 hc
    · intro hb
      obtain ⟨c, hc_mem, hbc⟩ := Set.mem_iUnion₂.mp (hAct_cover hb)
      exact ⟨⟨c, hc_mem⟩, hbc, hb.2⟩
  have hsum_act : ∑' c : ActSet, μb (Cyl c.1 \ (StallB ∪ N_b)) = μb Active := by
    rw [← measure_iUnion hdisj_sub (fun c => (hCyl_m c.1).diff hBad_m), hunion_act]
  have hsum_st : ∑' c : ActSet, μb (Cyl c.1 ∩ StallB) ≤ μb StallB := by
    rw [← measure_iUnion hdisj_st (fun c => (hCyl_m c.1).inter hStall_m)]
    exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
  have hsum_un : ∑' c : ActSet, μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b)
      = μb (Active ∩ Untouched_b) := by
    rw [← measure_iUnion hdisj_un (fun c => ((hCyl_m c.1).diff hBad_m).inter hUnt_m)]
    congr 1; rw [← hunion_act, Set.iUnion_inter]
  have hact_meas_eq : μb Active = μb (GoodPre_b \ StallB) := by
    refine le_antisymm (measure_mono fun b hb => ⟨hb.1, fun hst => hb.2 (Or.inl hst)⟩) ?_
    have hsub : GoodPre_b \ StallB ⊆ Active ∪ N_b := fun b ⟨h1, h2⟩ => by
      by_cases hnb : b ∈ N_b
      · exact Or.inr hnb
      · exact Or.inl ⟨h1, fun h' => h'.elim h2 hnb⟩
    calc μb (GoodPre_b \ StallB) ≤ μb (Active ∪ N_b) := measure_mono hsub
      _ ≤ μb Active + μb N_b := measure_union_le _ _
      _ = μb Active := by rw [hNb0, add_zero]
  refine ⟨K_step, hK_meas, hK_ub, hK_zero_bad, ?_⟩
  calc ENNReal.ofReal A * μb (GoodPre_b \ StallB)
      = ENNReal.ofReal A * ∑' c : ActSet, μb (Cyl c.1 \ (StallB ∪ N_b)) := by
        rw [hsum_act, hact_meas_eq]
    _ = ∑' c : ActSet, ENNReal.ofReal A * μb (Cyl c.1 \ (StallB ∪ N_b)) :=
      ENNReal.tsum_mul_left.symm
    _ ≤ ∑' c : ActSet, (μb (Cyl c.1 ∩ StallB)
          + μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b)
          + ENNReal.ofReal d_sub * ((Qv c).card : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b))) :=
        tsum_le_tsum hper_cyl
    _ = (∑' c : ActSet, μb (Cyl c.1 ∩ StallB))
          + (∑' c : ActSet, μb ((Cyl c.1 \ (StallB ∪ N_b)) ∩ Untouched_b))
          + (∑' c : ActSet, ENNReal.ofReal d_sub
              * (((Qv c).card : ℝ≥0∞) * μb (Cyl c.1 \ (StallB ∪ N_b)))) := by
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        congr 1; refine tsum_congr fun c => mul_assoc _ _ _
    _ ≤ μb StallB + μb ((GoodPre_b \ StallB) ∩ Untouched_b)
          + ENNReal.ofReal d_sub * ∫⁻ b, K_step b ∂μb := by
        rw [hsum_un, hK_int, ENNReal.tsum_mul_left]
        exact add_le_add (add_le_add hsum_st (measure_mono fun b ⟨h1, h2⟩ =>
          ⟨⟨h1.1, fun hst => h1.2 (Or.inl hst)⟩, h2⟩)) le_rfl

/-! #### 3C.4 Drop-fiber horizon integration and global `P`-expectation bound -/

/-- Maximum total round-trip time from the sender to any host. -/
def maxTotalRtt [Fintype H] (m : Told H R) (f : Member m) : ℝ :=
  Finset.univ.sup' ⟨m.sender, Finset.mem_univ _⟩ (fun h => f.totalRoundTrip m.sender h)

theorem le_maxTotalRtt [Fintype H] (m : Told H R) (f : Member m) (h : H) :
    f.totalRoundTrip m.sender h ≤ maxTotalRtt m f :=
  Finset.le_sup' (f := fun h => f.totalRoundTrip m.sender h) (Finset.mem_univ h)

theorem maxTotalRtt_pos [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) :
    0 < maxTotalRtt m f :=
  lt_of_lt_of_le (f.totalRoundTrip_pos m.sender m.sender) (le_maxTotalRtt m f m.sender)

/-- Forward delay is always at most `f.totalRoundTrip s h` on any regular shaped draw. -/
theorem fwdDelay_le_totalRoundTrip [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Regular f) (hswap : ∀ i j, d.split i j + d.split j i = 1) (s h : H) :
    fwdDelay m f d s h ≤ f.totalRoundTrip s h := by
  have h1 : 0 ≤ minPathDelay (fwdDelay m f d) h s :=
    minHopDist_nonneg (fun i j => (fwdDelay_pos hd i j).le) (Fintype.card H) h s
  have h2 := minCycleRtt_le_totalRoundTrip hd (hswap s h)
  unfold minCycleRtt at h2
  linarith

/-- Measurable sample cutoff `K_blind` covering every frame's 1-RTT causal horizon up to
`J * ℓ + roundTrip + 2 * totalRoundTrip + Δ₀`. -/
def blindMissCutoff (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (J : ℕ)
    (d : Draw H R) : ℕ :=
  outSampleFromM m f d r
    ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
      + 2 * f.totalRoundTrip m.sender (m.host r) + Real.exp m.clockTolerance / m.rate) + 1

theorem measurable_blindMissCutoff (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (J : ℕ) :
    Measurable (blindMissCutoff m f ℓ r J) :=
  (measurable_outSampleFromM f r measurable_const).add measurable_const

theorem blindMissCutoff_withDrops [DecidableEq H] (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (J : ℕ) (d : Draw H R) (s h : H) (b : ℕ → Bool) :
    blindMissCutoff m f ℓ r J (d.withDrops s h b) = blindMissCutoff m f ℓ r J d := rfl

/-- Measurable total output-sample duration spent below `blindBufThresholdEff` up to `K d`. -/
def lowBufTimeSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (u α : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ,
    if k < K d ∧ d ∈ S r k
        ∧ bufAtM m f d r k (G r k d)
            < blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r)) then
      ENNReal.ofReal (d.outAtM f r (k + 1) - d.outAtM f r k)
    else 0

theorem measurable_lowBufTimeSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α : ℝ) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) {K : Draw H R → ℕ} (hKm : Measurable K) :
    Measurable (lowBufTimeSG m f u α S G r K) := by
  classical
  have hthr_m : Measurable fun d : Draw H R =>
      blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r)) :=
    (measurable_blindBufThresholdEff m u α).comp (measurable_minCycleRtt m f m.sender (m.host r))
  have hterm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      if k < K d ∧ d ∈ S r k
          ∧ bufAtM m f d r k (G r k d)
              < blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r)) then
        ENNReal.ofReal (d.outAtM f r (k + 1) - d.outAtM f r k)
      else 0 := fun k => by
    have hcond : MeasurableSet {d : Draw H R | k < K d ∧ d ∈ S r k
        ∧ bufAtM m f d r k (G r k d)
            < blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r))} :=
      (measurableSet_lt measurable_const hKm).inter
        ((hSm r k).inter (measurableSet_lt (measurable_bufAtM f r measurable_const (hGm r k))
          hthr_m))
    exact Measurable.ite hcond
      (ENNReal.measurable_ofReal.comp ((measurable_outAtM f r (k
        + 1)).sub (measurable_outAtM f r k)))
      measurable_const
  have heq : lowBufTimeSG m f u α S G r K
      = fun d => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          if k < K d ∧ d ∈ S r k
              ∧ bufAtM m f d r k (G r k d)
                  < blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r)) then
            ENNReal.ofReal (d.outAtM f r (k + 1) - d.outAtM f r k)
          else 0 := funext fun d => by unfold lowBufTimeSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ => hterm k

open Classical in
theorem lowBufTimeSG_eq_finset [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Regular f) (u α : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) :
    lowBufTimeSG m f u α S G r K d
      = ∑ k ∈ Finset.range (K d),
          if d ∈ S r k
              ∧ bufAtM m f d r k (G r k d)
                  < blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r)) then
            ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
          else 0 := by
  classical
  unfold lowBufTimeSG
  rw [tsum_eq_sum (s := Finset.range (K d)) fun k hk =>
    ite_eq_right fun h => hk (Finset.mem_range.mpr h.1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k < K d := Finset.mem_range.mp hk
  rw [Draw.outAtM_eq hd, Draw.outAtM_eq hd]
  by_cases hc : d ∈ S r k ∧ bufAtM m f d r k (G r k d)
      < blindBufThresholdEff m u α (minCycleRtt m f d m.sender (m.host r))
  · rw [ite_eq_left ⟨hlt, hc⟩, ite_eq_left hc]
  · rw [ite_eq_right fun h => hc h.2, ite_eq_right hc]

/-- Measurable, uniformly `O(T)`-bounded boundary/startup/stall slack for the causal 1-RTT
blind-loss bound; satisfies `blindSlackSG / T → 0` pointwise on every regular draw. -/
def blindSlackSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (ℓ : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (J : ℕ) (T t0 : ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  let Δ₀ := Real.exp m.clockTolerance / m.rate
  let M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  exact min (firstFramesSG S G r d + 2)
      (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀))
    + (if d ∈ SpeakerStallSet S r then
        ENNReal.ofReal (max (2 * (T + t0) / Δ₀
          - 2 * (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d).toReal) 0)
      else 0)
    + ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
        + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀)

theorem measurable_blindSlackSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (ℓ : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (J : ℕ) (T t0 : ℝ) :
    Measurable (blindSlackSG m f ℓ S G r J T t0) := by
  classical
  unfold blindSlackSG
  dsimp only
  have h1 : Measurable fun d : Draw H R =>
      min (firstFramesSG S G r d + 2)
        (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0)
          + Real.exp m.clockTolerance / m.rate) / (Real.exp m.clockTolerance / m.rate))) :=
    ((measurable_firstFramesSG hSm hGm r).add measurable_const).min measurable_const
  have hK_m : Measurable fun d' : Draw H R => blindMissCutoff m f ℓ r J d' + 1 :=
    (measurable_blindMissCutoff m f ℓ r J).add measurable_const
  have hmiss_m := measurable_missedSumSG hSm hGm r hK_m
  have h2 : Measurable fun d : Draw H R =>
      if d ∈ SpeakerStallSet S r then
        ENNReal.ofReal (max (2 * (T + t0) / (Real.exp m.clockTolerance / m.rate)
          - 2 * (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d).toReal) 0)
      else 0 :=
    Measurable.ite (measurableSet_speakerStallSet hSm r)
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (measurable_const.mul hmiss_m.ennreal_toReal)).max measurable_const))
      measurable_const
  exact (h1.add h2).add measurable_const

/-- Uniform `O(1)` upper bound on `blindSlackSG / T` whenever `1 < T` and `0 ≤ t0`. -/
def blindSlackRateCap [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (r : Fin R) (t0 : ℝ) : ℝ :=
  let Δ₀ := Real.exp m.clockTolerance / m.rate
  let M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  (Real.exp (2 * m.clockTolerance) * (1 + t0) + Δ₀) / Δ₀
    + 2 * (1 + t0) / Δ₀
    + (2 * t0 + f.totalRoundTrip m.sender (m.host r) + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀

theorem blindSlackRateCap_nonneg [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (r : Fin R) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    0 ≤ blindSlackRateCap m f r t0 := by
  unfold blindSlackRateCap
  dsimp only
  have hΔ₀ : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have htot : 0 ≤ f.totalRoundTrip m.sender (m.host r) :=
    (f.totalRoundTrip_pos m.sender (m.host r)).le
  positivity

theorem blindSlackSG_div_le [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (ℓ : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (J : ℕ) {T t0 : ℝ} (hT : 1 < T) (ht0 : 0 ≤ t0) (d : Draw H R) :
    blindSlackSG m f ℓ S G r J T t0 d / ENNReal.ofReal T
      ≤ ENNReal.ofReal (blindSlackRateCap m f r t0) := by
  classical
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hΔ₀ : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hT0).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (blindSlackRateCap_nonneg m f r ht0)]
  unfold blindSlackSG blindSlackRateCap
  dsimp only
  have ht1 : T + t0 ≤ (1 + t0) * T := by nlinarith
  have h1 : min (firstFramesSG S G r d + 2)
        (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀))
      ≤ ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (1 + t0) + Δ₀) / Δ₀ * T) := by
    refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (Real.exp (2 * m.clockTolerance) * (1 + t0) + Δ₀) / Δ₀ * T
        = ((Real.exp (2 * m.clockTolerance) * (1 + t0) + Δ₀) * T) / Δ₀ by ring]
    refine div_le_div_of_nonneg_right ?_ hΔ₀.le
    have hE : 0 < Real.exp (2 * m.clockTolerance) := Real.exp_pos _
    nlinarith
  have h2 : (if d ∈ SpeakerStallSet S r then
        ENNReal.ofReal (max (2 * (T + t0) / Δ₀
          - 2 * (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d).toReal) 0)
      else 0)
      ≤ ENNReal.ofReal (2 * (1 + t0) / Δ₀ * T) := by
    split_ifs
    · refine ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
      have hnn : 0 ≤ (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d).toReal :=
        ENNReal.toReal_nonneg
      have h2t : 2 * (T + t0) / Δ₀ ≤ 2 * (1 + t0) / Δ₀ * T := by
        rw [show 2 * (1 + t0) / Δ₀ * T = (2 * ((1 + t0) * T)) / Δ₀ by ring]
        exact div_le_div_of_nonneg_right (by linarith) hΔ₀.le
      linarith
    · exact zero_le
  have h3 : ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
        + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀)
      ≤ ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
        + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀ * T) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have htot : 0 ≤ f.totalRoundTrip m.sender (m.host r) :=
      (f.totalRoundTrip_pos m.sender (m.host r)).le
    have hc : 0 ≤ (2 * t0 + f.totalRoundTrip m.sender (m.host r)
        + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀ := by positivity
    nlinarith
  have hadd : ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (1 + t0) + Δ₀) / Δ₀ * T)
        + ENNReal.ofReal (2 * (1 + t0) / Δ₀ * T)
        + ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
            + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀ * T)
      = ENNReal.ofReal (((Real.exp (2 * m.clockTolerance) * (1 + t0) + Δ₀) / Δ₀
          + 2 * (1 + t0) / Δ₀
          + (2 * t0 + f.totalRoundTrip m.sender (m.host r)
              + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀) * T) := by
    have htot : 0 ≤ f.totalRoundTrip m.sender (m.host r) :=
      (f.totalRoundTrip_pos m.sender (m.host r)).le
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq hadd

/-- Pointwise vanishing `blindSlackSG n d / T n → 0` on every regular draw `d`. -/
theorem blindSlackSG_div_tendsto_zero [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {ℓ : ℝ} (S : Fin R → ℕ → Set (Draw H R))
    (G : Fin R → ℕ → Draw H R → ℝ) (r : Fin R) {J : ℕ → ℕ} {T : ℕ → ℝ} {t0 : ℝ}
    (hT_pos : ∀ n, 0 < T n) (hT_top : Tendsto T atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1))
    {d : Draw H R} (hd : d.Regular f) :
    Tendsto (fun n => blindSlackSG m f ℓ S G r (J n) (T n) t0 d / ENNReal.ofReal (T n))
      atTop (𝓝 0) := by
  classical
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have h1_lim : Tendsto (fun n =>
        min (firstFramesSG S G r d + 2)
          (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T n + t0) + Δ₀) / Δ₀))
        / ENNReal.ofReal (T n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ENNReal.ofReal (((firstFrames (playsSG S G d r) + 2 : ℕ) : ℝ) / T n)) ?_
      (fun _ => zero_le) fun n => ?_
    · rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop hT_top)
    · dsimp only
      rw [ENNReal.ofReal_div_of_pos (hT_pos n)]
      refine ENNReal.div_le_div_right ?_ _
      refine (min_le_left _ _).trans_eq ?_
      rw [firstFramesSG_eq, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_ofNat]
  have h2_lim : Tendsto (fun n =>
        (if d ∈ SpeakerStallSet S r then
          ENNReal.ofReal (max (2 * (T n + t0) / Δ₀
            - 2 * (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) d).toReal) 0)
        else 0) / ENNReal.ofReal (T n)) atTop (𝓝 0) := by
    by_cases hst : d ∈ SpeakerStallSet S r
    · simp only [hst, ite_true]
      obtain ⟨K₀, hK₀⟩ := hst
      let u_ub : ℕ → ℝ := fun n =>
        max (2 * (1 - (J n : ℝ) * ℓ / T n) / Δ₀
          + 2 * (t0 + |d.outAt f r 0| + (K₀ : ℝ) * Δ₀) / (Δ₀ * T n)) 0
      have hu_lim : Tendsto (fun n => ENNReal.ofReal (u_ub n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
        have h_in : Tendsto (fun n => 2 * (1 - (J n : ℝ) * ℓ / T n) / Δ₀
              + 2 * (t0 + |d.outAt f r 0| + (K₀ : ℝ) * Δ₀) / (Δ₀ * T n))
            atTop (𝓝 0) := by
          have ha : Tendsto (fun n => 2 * (1 - (J n : ℝ) * ℓ / T n) / Δ₀) atTop (𝓝 0) := by
            have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hJ_ratio).const_mul 2
            simpa using this.div_const Δ₀
          have hb : Tendsto (fun n => 2 * (t0 + |d.outAt f r 0| + (K₀ : ℝ) * Δ₀) / (Δ₀ * T n))
              atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (hT_top.const_mul_atTop hΔ₀)
          simpa using ha.add hb
        simpa using h_in.max (tendsto_const_nhds (x := (0 : ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
        (fun _ => zero_le) fun n => ?_
      rw [← ENNReal.ofReal_div_of_pos (hT_pos n)]
      refine ENNReal.ofReal_le_ofReal ?_
      set K_b := blindMissCutoff m f ℓ r (J n) d
      have hmiss_eq : (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) d).toReal
          = (missedBefore (playsSG S G d r) (K_b + 1) : ℝ) := by
        rw [missedSumSG_eq_missedBefore, ENNReal.toReal_natCast]
      rw [hmiss_eq]
      have hK_ge : (J n : ℝ) * ℓ - |d.outAt f r 0| ≤ (K_b : ℝ) * Δ₀ := by
        have h1 : (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
              + 2 * f.totalRoundTrip m.sender (m.host r) + Δ₀
            ≤ d.outAt f r (outSampleFromM m f d r
                ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
                  + 2 * f.totalRoundTrip m.sender (m.host r) + Δ₀)) :=
          le_outAt_outSampleFromM hd r _
        have hmono : d.outAt f r (outSampleFromM m f d r
              ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
                + 2 * f.totalRoundTrip m.sender (m.host r) + Δ₀))
            ≤ d.outAt f r K_b :=
          (hd.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) m.rate_pos.le)
        have htele : d.outAt f r K_b - d.outAt f r 0 ≤ (K_b : ℝ) * Δ₀ := by
          rw [← Finset.sum_range_sub (d.outAt f r) K_b]
          calc _ ≤ ∑ _ ∈ Finset.range K_b, Δ₀ :=
                Finset.sum_le_sum fun k _ => (hd.outAt_succ_sub_bounds r k).2
            _ = (K_b : ℝ) * Δ₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have htot : 0 ≤ f.totalRoundTrip m.sender (m.host r) :=
          (f.totalRoundTrip_pos m.sender (m.host r)).le
        linarith [le_abs_self (d.outAt f r 0), f.roundTrip_pos m.sender (m.host r)]
      have hmb_ge : (K_b : ℝ) - (K₀ : ℝ) ≤ (missedBefore (playsSG S G d r) (K_b + 1) : ℝ) := by
        rcases le_or_gt K_b K₀ with hle | hgt
        · have : (K_b : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hle
          linarith [Nat.cast_nonneg (α := ℝ) (missedBefore (playsSG S G d r) (K_b + 1))]
        · have hnat : K_b - K₀ ≤ missedBefore (playsSG S G d r) (K_b + 1) := by
            unfold missedBefore
            have hsub : Finset.Ico K₀ K_b ⊆ Finset.range (K_b + 1) := fun k hk =>
              Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2)
            calc K_b - K₀ = ∑ _ ∈ Finset.Ico K₀ K_b, 1 := by simp [Nat.card_Ico]
              _ ≤ ∑ k ∈ Finset.Ico K₀ K_b, missedAt (playsSG S G d r) k :=
                  Finset.sum_le_sum fun k hk => by
                    have hnone : playsSG S G d r k = none := by
                      simp [playsSG, hK₀ k (Finset.mem_Ico.mp hk).1]
                    rw [missedAt_of_none hnone]
              _ ≤ _ := Finset.sum_le_sum_of_subset hsub
          have hcast : ((K_b - K₀ : ℕ) : ℝ) ≤ (missedBefore (playsSG S G d r) (K_b + 1) : ℝ) := by
            exact_mod_cast hnat
          rwa [Nat.cast_sub hgt.le] at hcast
      have hdiv_mb : ((J n : ℝ) * ℓ - |d.outAt f r 0| - (K₀ : ℝ) * Δ₀) / Δ₀
          ≤ (missedBefore (playsSG S G d r) (K_b + 1) : ℝ) := by
        rw [div_le_iff₀ hΔ₀]
        have := mul_le_mul_of_nonneg_right hmb_ge hΔ₀.le
        linarith
      rw [div_le_iff₀ (hT_pos n)]
      refine max_le ?_ (mul_nonneg (le_max_right _ _) (hT_pos n).le)
      have hleft : (2 * (1 - (J n : ℝ) * ℓ / T n) / Δ₀
            + 2 * (t0 + |d.outAt f r 0| + (K₀ : ℝ) * Δ₀) / (Δ₀ * T n)) * T n
          ≤ u_ub n * T n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hT_pos n).le
      have hne : T n ≠ 0 := (hT_pos n).ne'
      have hid : (2 * (1 - (J n : ℝ) * ℓ / T n) / Δ₀
            + 2 * (t0 + |d.outAt f r 0| + (K₀ : ℝ) * Δ₀) / (Δ₀ * T n)) * T n
          = 2 * (T n + t0) / Δ₀
            - 2 * (((J n : ℝ) * ℓ - |d.outAt f r 0| - (K₀ : ℝ) * Δ₀) / Δ₀) := by
        field_simp [hne, hΔ₀.ne']; ring
      linarith
    · simp_rw [ite_eq_right hst, ENNReal.zero_div]; exact tendsto_const_nhds
  have h3_lim : Tendsto (fun n => ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
        + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀) / ENNReal.ofReal (T n)) atTop (𝓝 0) := by
    have hrew : ∀ n, ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
          + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀) / ENNReal.ofReal (T n)
        = ENNReal.ofReal (((2 * t0 + f.totalRoundTrip m.sender (m.host r)
            + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀) / T n) := fun n =>
      (ENNReal.ofReal_div_of_pos (hT_pos n)).symm
    simp_rw [hrew]
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop hT_top)
  have hsplit : ∀ n, blindSlackSG m f ℓ S G r (J n) (T n) t0 d / ENNReal.ofReal (T n)
      = min (firstFramesSG S G r d + 2)
          (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T n + t0) + Δ₀) / Δ₀))
          / ENNReal.ofReal (T n)
        + (if d ∈ SpeakerStallSet S r then
            ENNReal.ofReal (max (2 * (T n + t0) / Δ₀
              - 2 * (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d'
                + 1) d).toReal) 0)
          else 0) / ENNReal.ofReal (T n)
        + ENNReal.ofReal ((2 * t0 + f.totalRoundTrip m.sender (m.host r)
            + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀) / ENNReal.ofReal (T n) := fun n => by
    unfold blindSlackSG; rw [ENNReal.add_div, ENNReal.add_div]
  simp_rw [hsplit]
  simpa using (h1_lim.add h2_lim).add h3_lim

private theorem sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

private theorem blindFiber_combine_stall_and_compl
    {Δ₀ c_drop c_eff M_gap u A d_sub B_ceil m_frames t0 totRtt capSpan : ℝ}
    {I_low_st I_low_c I_GP I_miss_st I_miss_c I_card I_ff I_st_sl I_sl μ_st : ℝ≥0∞}
    (hΔ₀ : 0 < Δ₀) (hc_drop_pos : 0 < c_drop) (hc_eff_pos : 0 < c_eff)
    (hu1 : u < 1) (hM_gap : 0 ≤ M_gap)
    (hceff_eq : 1 / c_eff = 1 / c_drop + M_gap * (2 * (2 + 1 / (1 - u))))
    (hceff_le_half : 2 * c_eff ≤ 1)
    (hGP : ENNReal.ofReal A * I_GP
      ≤ ENNReal.ofReal capSpan * μ_st + ENNReal.ofReal Δ₀ * I_card
        + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames))
    (hlow_c : ENNReal.ofReal A * I_low_c
      ≤ ENNReal.ofReal A * I_GP
        + ENNReal.ofReal (M_gap * Δ₀ * (2 * (2 + 1 / (1 - u)))) * I_miss_c
        + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀))
    (hmiss_c : ENNReal.ofReal Δ₀ * I_card
      ≤ ENNReal.ofReal (Δ₀ / c_drop) * I_miss_c + I_ff)
    (hstall : ENNReal.ofReal A * I_low_st + ENNReal.ofReal capSpan * μ_st
      ≤ ENNReal.ofReal (2 * Δ₀) * I_miss_st + ENNReal.ofReal Δ₀ * I_st_sl)
    (hslack : I_ff + ENNReal.ofReal Δ₀ * I_st_sl
        + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)
      ≤ ENNReal.ofReal (Δ₀ / c_eff) * I_sl) :
    ENNReal.ofReal A * (I_low_st + I_low_c)
      ≤ ENNReal.ofReal (Δ₀ / c_eff) * (I_miss_st + I_miss_c)
        + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
        + ENNReal.ofReal (Δ₀ / c_eff) * I_sl := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hcoeff_compl : ENNReal.ofReal (Δ₀ / c_drop)
        + ENNReal.ofReal (M_gap * Δ₀ * (2 * (2 + 1 / (1 - u))))
      = ENNReal.ofReal (Δ₀ / c_eff) := by
    rw [← ENNReal.ofReal_add (div_nonneg hΔ₀.le hc_drop_pos.le) (by positivity)]
    congr 1
    have hmul := congrArg (Δ₀ * ·) hceff_eq
    linarith [show Δ₀ * (1 / c_eff) = Δ₀ / c_eff by ring,
      show Δ₀ * (1 / c_drop + M_gap * (2 * (2 + 1 / (1 - u))))
        = Δ₀ / c_drop + M_gap * Δ₀ * (2 * (2 + 1 / (1 - u))) by ring]
  have hcoeff_st : ENNReal.ofReal (2 * Δ₀) ≤ ENNReal.ofReal (Δ₀ / c_eff) :=
    ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc_eff_pos).mpr (by nlinarith))
  have hstep1 : ENNReal.ofReal A * I_low_c
      ≤ ENNReal.ofReal capSpan * μ_st
        + ENNReal.ofReal (Δ₀ / c_eff) * I_miss_c
        + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
        + (I_ff + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)) := by
    calc ENNReal.ofReal A * I_low_c
        ≤ (ENNReal.ofReal capSpan * μ_st + (ENNReal.ofReal (Δ₀ / c_drop) * I_miss_c + I_ff)
            + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames))
          + ENNReal.ofReal (M_gap * Δ₀ * (2 * (2 + 1 / (1 - u)))) * I_miss_c
          + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀) :=
            hlow_c.trans (add_le_add (add_le_add
              (hGP.trans (add_le_add (add_le_add le_rfl hmiss_c) le_rfl)) le_rfl) le_rfl)
      _ = ENNReal.ofReal capSpan * μ_st
          + (ENNReal.ofReal (Δ₀ / c_drop)
              + ENNReal.ofReal (M_gap * Δ₀ * (2 * (2 + 1 / (1 - u))))) * I_miss_c
          + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
          + (I_ff + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)) := by ring
      _ = _ := by rw [hcoeff_compl]
  rw [mul_add]
  calc ENNReal.ofReal A * I_low_st + ENNReal.ofReal A * I_low_c
      ≤ ENNReal.ofReal A * I_low_st
          + (ENNReal.ofReal capSpan * μ_st
            + ENNReal.ofReal (Δ₀ / c_eff) * I_miss_c
            + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
            + (I_ff + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀))) :=
          add_le_add le_rfl hstep1
    _ = (ENNReal.ofReal A * I_low_st + ENNReal.ofReal capSpan * μ_st)
          + ENNReal.ofReal (Δ₀ / c_eff) * I_miss_c
          + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
          + (I_ff + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)) := by ring
    _ ≤ (ENNReal.ofReal (2 * Δ₀) * I_miss_st + ENNReal.ofReal Δ₀ * I_st_sl)
          + ENNReal.ofReal (Δ₀ / c_eff) * I_miss_c
          + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
          + (I_ff + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)) :=
          add_le_add (add_le_add (add_le_add hstall le_rfl) le_rfl) le_rfl
    _ ≤ (ENNReal.ofReal (Δ₀ / c_eff) * I_miss_st + ENNReal.ofReal Δ₀ * I_st_sl)
          + ENNReal.ofReal (Δ₀ / c_eff) * I_miss_c
          + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
          + (I_ff + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)) :=
          add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' hcoeff_st le_rfl) le_rfl)
            le_rfl) le_rfl) le_rfl
    _ = ENNReal.ofReal (Δ₀ / c_eff) * (I_miss_st + I_miss_c)
          + ENNReal.ofReal (d_sub * Δ₀ * B_ceil * m_frames)
          + (I_ff + ENNReal.ofReal Δ₀ * I_st_sl
              + ENNReal.ofReal (2 * t0 + totRtt + (2 * M_gap + 3) * Δ₀)) := by ring
    _ ≤ _ := add_le_add le_rfl hslack

open Classical in
/-- Per-window aggregation of `blindFiber_frame_expectation_le` over `n ∈ Finset.Ico N₀ N₁`,
paying for total sent frames across `[d.captureAt f N₀, d.captureAt f N₁ + R_cyc)` via
`WithinBudget`. -/
private theorem blindFiber_goodPre_sum_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun u dst => u = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} (hr : m.host r ≠ m.sender) {k₀ N₀ N₁ B_ceil : ℕ} {B_thr : ℝ}
    {N_b : Set (ℕ → Bool)} (hNbm : MeasurableSet N_b)
    (hNb0 : dropSeqLaw (f.lossProbability m.sender (m.host r)) N_b = 0)
    (hNb_ok : ∀ b ∉ N_b,
      (∀ r' k, σ.plays (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead r' k
        = playsSG S G (d.withDrops m.sender (m.host r) b) r' k)
      ∧ σ.WithinBudget (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead m.messages m.frames)
    (hN₀_gt : d.outAt f r 0 < d.captureAt f N₀ + fwdDelay m f d m.sender (m.host r))
    (hN₀_le_N₁ : N₀ ≤ N₁)
    (hcap_span_Bceil : d.captureAt f N₁ + minCycleRtt m f d m.sender (m.host r)
        - d.captureAt f N₀ ≤ (B_ceil : ℝ)) :
    let s := m.sender
    let h := m.host r
    let p := f.lossProbability s h
    let μb := dropSeqLaw p
    let δ_fwd := fwdDelay m f d s h
    let R_cyc := minCycleRtt m f d s h
    let A := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
    let d_sub := p ^ k₀ * (1 - p)
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
    let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
    let k_end : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
    let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
      {b | d.withDrops s h b ∈ S r (k_pre n)
        ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
    let Untouched_b : ℕ → Set (ℕ → Bool) := fun n =>
      {b | ∀ j < k_end n + 1, d.withDrops s h b ∈ S r j
        → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
    ENNReal.ofReal A * ∫⁻ b in StallBᶜ,
        (∑ n ∈ Finset.Ico N₀ N₁,
          if b ∈ GoodPre_b n then ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0)
        ∂μb
      ≤ ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) * μb StallB
        + ENNReal.ofReal Δ₀ * ∫⁻ b in StallBᶜ,
            ((((Finset.Ico N₀ N₁).filter fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n).card) : ℝ≥0∞)
            ∂μb
        + ENNReal.ofReal (d_sub * Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) := by
  classical
  set s := m.sender
  set h := m.host r
  set p := f.lossProbability s h
  set μb := dropSeqLaw p
  set δ_fwd := fwdDelay m f d s h
  set R_cyc := minCycleRtt m f d s h
  set A := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
  set d_sub := p ^ k₀ * (1 - p)
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set p₀ := Real.exp (-m.clockTolerance) / m.rate
  have hp0 : 0 ≤ p := f.lossProbability_nonneg s h
  have hp1 : p ≤ 1 := (f.lossProbability_lt_one s h).le
  have _ : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hd_nn : 0 ≤ d_sub := mul_nonneg (pow_nonneg hp0 k₀) (sub_nonneg.mpr hp1)
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  set t_lo := d.captureAt f N₀
  set t_hi := d.captureAt f N₁ + R_cyc
  let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
  let k_end : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
  let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | d.withDrops s h b ∈ S r (k_pre n)
      ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
  let Untouched_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | ∀ j < k_end n + 1, d.withDrops s h b ∈ S r j → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
  have hGP_m : ∀ n, MeasurableSet (GoodPre_b n) := fun n => by
    have heq : GoodPre_b n = (fun b => d.withDrops s h b) ⁻¹' S r (k_pre n)
        ∩ {b | bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr} := rfl
    rw [heq]
    refine ((hSm r (k_pre n)).preimage hwith_m).inter ?_
    have hbm : Measurable fun b : ℕ → Bool =>
        bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) := by
      unfold bufAtM
      have hcap : Measurable fun b : ℕ → Bool =>
          d.captureAtM f ⌊G r (k_pre n) (d.withDrops s h b)⌋₊ :=
        (Measurable.of_discrete (f := fun k : ℕ => d.captureAtM f k)).comp
          (Nat.measurable_floor.comp ((hGm r (k_pre n)).comp hwith_m))
      exact ((measurable_const.sub hcap).sub measurable_const).max measurable_const
    exact measurableSet_lt hbm measurable_const
  have hUnt_m : ∀ n, MeasurableSet (Untouched_b n) := fun n => by
    have heq : Untouched_b n = ⋂ j ∈ Finset.range (k_end n + 1),
        (((fun b => d.withDrops s h b) ⁻¹' S r j)ᶜ
          ∪ {b | 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}) := by
      ext b; simp [Untouched_b, imp_iff_not_or]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      ((hSm r j).preimage hwith_m).compl.union
        (measurableSet_le measurable_const (((hGm r j).comp hwith_m).sub measurable_const).abs)
  have hcap_mono : Monotone (d.captureAt f) := fun a b hab =>
    (hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast hab) m.rate_pos.le)
  have hframe_ex : ∀ n ∈ Finset.Ico N₀ N₁, ∃ K_step : (ℕ → Bool) → ℝ≥0∞,
      Measurable K_step
      ∧ (∀ b (hnb : b ∉ N_b) (hnot : b ∉ StallB),
          let w := drawWorld m f hex (d.withDrops s h b) (hd.withDrops s h b)
          let hp := nonZeno_of_notMem_speakerStallSet hex (hd.withDrops s h b) σ lookahead
            ((hNb_ok b hnb).1 r) hnot
          let N_hi := Nat.find (let ⟨step, hst⟩ := hp t_hi; ⟨step, hst.le⟩)
          K_step b ≤ (((sentOnLinkFromView σ w s h ((σ.states w lookahead N_hi).views s)).2.filter
            fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length : ℝ≥0∞))
      ∧ (∀ b ∈ StallB ∪ N_b, K_step b = 0)
      ∧ ENNReal.ofReal A * μb (GoodPre_b n \ StallB)
          ≤ μb StallB + μb ((GoodPre_b n \ StallB) ∩ Untouched_b n)
            + ENNReal.ofReal d_sub * ∫⁻ b, K_step b ∂μb := by
    intro n hn
    have hlo_n : t_lo ≤ d.captureAt f n := hcap_mono (Finset.mem_Ico.mp hn).1
    have hhi_n : d.captureAt f n + R_cyc ≤ t_hi := by
      have := hcap_mono (Finset.mem_Ico.mp hn).2.le; dsimp only [t_hi]; linarith
    exact blindFiber_frame_expectation_le hex hd σ lookahead hframes hSm hGm hr hNbm hNb0
      (fun b hb => (hNb_ok b hb).1) hlo_n hhi_n (by linarith)
  choose K_step hK_step_spec using hframe_ex
  have hsum_K_int : ∑ n ∈ Finset.Ico N₀ N₁,
        ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
          * ∫⁻ b, (if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0) ∂μb
      ≤ ENNReal.ofReal (Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) := by
    let F_tot : (ℕ → Bool) → ℝ≥0∞ := fun b =>
      ∑ n ∈ Finset.Ico N₀ N₁, if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0
    have hF_le : ∀ b ∉ N_b, F_tot b ≤ ENNReal.ofReal ((B_ceil : ℝ) * (m.frames : ℝ)) := by
      intro b hnb
      by_cases hst : b ∈ StallB
      · have h0 : F_tot b = 0 := Finset.sum_eq_zero fun n hn => by
          rw [dite_eq_left hn]; exact (hK_step_spec n hn).2.2.1 b (Or.inl hst)
        rw [h0]; exact zero_le
      · set w := drawWorld m f hex (d.withDrops s h b) (hd.withDrops s h b)
        set hp := nonZeno_of_notMem_speakerStallSet hex (hd.withDrops s h b) σ lookahead
          ((hNb_ok b hnb).1 r) hst
        set N_hi := Nat.find (let ⟨step, hst'⟩ := hp t_hi; ⟨step, hst'.le⟩)
        set L_hi := (sentOnLinkFromView σ w s h ((σ.states w lookahead N_hi).views s)).2
        set L_win := L_hi.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi
        have hsum_list : ∑ n ∈ Finset.Ico N₀ N₁,
              (L_hi.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length
            ≤ (L_win.map fun x => x.2.2.card).sum := by
          have hgen : ∀ l : List (ℕ × Time × Finset ℕ),
              ∑ n ∈ Finset.Ico N₀ N₁,
                  (l.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length
                ≤ ((l.filter fun x => t_lo ≤ x.2.1
                  ∧ x.2.1 < t_hi).map fun x => x.2.2.card).sum := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.filter_cons]
              by_cases hwin : t_lo ≤ x.2.1 ∧ x.2.1 < t_hi
              · have hsplit_sum : ∑ n ∈ Finset.Ico N₀ N₁,
                      (if (t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2) then
                        (xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length + 1
                      else (xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length)
                    = (∑ n ∈ Finset.Ico N₀ N₁, if n ∈ x.2.2 then 1 else 0)
                      + ∑ n ∈ Finset.Ico N₀ N₁,
                          (xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun n _ => ?_
                  by_cases hnx : n ∈ x.2.2
                  · simp [hwin, hnx]; omega
                  · simp [hwin, hnx]
                have hcard_le : (∑ n ∈ Finset.Ico N₀ N₁, if n ∈ x.2.2 then 1 else 0)
                  ≤ x.2.2.card := by
                  rw [Finset.sum_boole, Nat.cast_id]
                  exact Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2
                have hdec : ∀ n, decide (t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2) = true
                    ↔ t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2 := fun _ => decide_eq_true_iff
                have hlhs : ∑ n ∈ Finset.Ico N₀ N₁,
                      (if decide (t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2) = true then
                        x :: xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2
                      else xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length
                    = (∑ n ∈ Finset.Ico N₀ N₁, if n ∈ x.2.2 then 1 else 0)
                      + ∑ n ∈ Finset.Ico N₀ N₁,
                          (xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length := by
                  rw [← hsplit_sum]
                  refine Finset.sum_congr rfl fun n _ => ?_
                  by_cases hc : t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2
                  · simp [hc]
                  · simp [hc]
                rw [hlhs, decide_eq_true hwin]
                simp only [ite_true, List.map_cons, List.sum_cons]
                omega
              · have hdec : ∀ n, ¬ (t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2) :=
                  fun n hc => hwin ⟨hc.1, hc.2.1⟩
                have hlhs : ∑ n ∈ Finset.Ico N₀ N₁,
                      (if decide (t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2) = true then
                        x :: xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2
                      else xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length
                    = ∑ n ∈ Finset.Ico N₀ N₁,
                        (xs.filter fun y => t_lo ≤ y.2.1 ∧ y.2.1 < t_hi ∧ n ∈ y.2.2).length :=
                  Finset.sum_congr rfl fun n _ => by simp [hdec n]
                rw [hlhs, decide_eq_false hwin]
                simpa using ih
          exact hgen L_hi
        have hwin_eq : ((L_hi.filter fun x => t_lo ≤ x.2.1
          ∧ x.2.1 < t_hi).map fun x => x.2.2.card).sum
            = (((σ.states w lookahead N_hi).sent.filter fun x =>
                x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time
                  ∧ x.time < t_hi).map Sent.frames).sum :=
          sentOnLinkFromView_card_sum_eq σ w lookahead s h (fun t => t_lo ≤ t ∧ t < t_hi) N_hi
        have hpart_list : ∀ (l : List (Sent H)) (B : ℕ),
            ((l.filter fun x => x.origin = s ∧ x.destination = h
                ∧ t_lo ≤ x.time ∧ x.time < t_lo + (B : ℝ)).map Sent.frames).sum
              ≤ ∑ j ∈ Finset.range B,
                  ((l.filter fun x => x.origin = s ∧ x.destination = h
                    ∧ t_lo + (j : ℝ) ≤ x.time
                      ∧ x.time < t_lo + (j : ℝ) + 1).map Sent.frames).sum := by
          intro l B
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filter_cons]
            by_cases hc : x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time ∧ x.time < t_lo + (B : ℝ)
            · set j₀ : ℕ := ⌊x.time - t_lo⌋₊
              have hj₀_lt : j₀ < B := by
                have hsub : x.time - t_lo < (B : ℝ) := by linarith [hc.2.2.2]
                have hfl := Nat.floor_le (sub_nonneg.mpr hc.2.2.1)
                have h1 : (j₀ : ℝ) < (B : ℝ) := lt_of_le_of_lt hfl hsub
                exact_mod_cast h1
              have hj₀_mem : j₀ ∈ Finset.range B := Finset.mem_range.mpr hj₀_lt
              have hj₀_ok : x.origin = s ∧ x.destination = h
                  ∧ t_lo + (j₀ : ℝ) ≤ x.time ∧ x.time < t_lo + (j₀ : ℝ) + 1 :=
                ⟨hc.1, hc.2.1, by linarith [Nat.floor_le (sub_nonneg.mpr hc.2.2.1)],
                  by linarith [Nat.lt_floor_add_one (x.time - t_lo)]⟩
              rw [decide_eq_true hc]; simp only [ite_true, List.map_cons, List.sum_cons]
              have hsplit_rhs : ∑ j ∈ Finset.range B,
                    ((if decide (x.origin = s ∧ x.destination = h
                        ∧ t_lo + (j : ℝ) ≤ x.time ∧ x.time < t_lo + (j : ℝ) + 1) = true
                      then x :: xs.filter fun y => y.origin = s ∧ y.destination = h
                        ∧ t_lo + (j : ℝ) ≤ y.time ∧ y.time < t_lo + (j : ℝ) + 1
                      else xs.filter fun y => y.origin = s ∧ y.destination = h
                        ∧ t_lo + (j : ℝ) ≤ y.time
                          ∧ y.time < t_lo + (j : ℝ) + 1).map Sent.frames).sum
                  ≥ x.frames + ∑ j ∈ Finset.range B,
                      ((xs.filter fun y => y.origin = s ∧ y.destination = h
                        ∧ t_lo + (j : ℝ) ≤ y.time
                          ∧ y.time < t_lo + (j : ℝ) + 1).map Sent.frames).sum := by
                have hge_term : ∀ j ∈ Finset.range B,
                    (if j = j₀ then x.frames else 0)
                      + ((xs.filter fun y => y.origin = s ∧ y.destination = h
                          ∧ t_lo + (j : ℝ) ≤ y.time
                            ∧ y.time < t_lo + (j : ℝ) + 1).map Sent.frames).sum
                      ≤ ((if decide (x.origin = s ∧ x.destination = h
                          ∧ t_lo + (j : ℝ) ≤ x.time ∧ x.time < t_lo + (j : ℝ) + 1) = true
                        then x :: xs.filter fun y => y.origin = s ∧ y.destination = h
                          ∧ t_lo + (j : ℝ) ≤ y.time ∧ y.time < t_lo + (j : ℝ) + 1
                        else xs.filter fun y => y.origin = s ∧ y.destination = h
                          ∧ t_lo + (j : ℝ) ≤ y.time
                            ∧ y.time < t_lo + (j : ℝ) + 1).map Sent.frames).sum := by
                  intro j _
                  by_cases hjj : j = j₀
                  · subst hjj; simp [hj₀_ok]
                  · simp only [hjj, ite_false, zero_add]
                    split_ifs <;> simp
                have hsum_le := Finset.sum_le_sum hge_term
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ (fun _ => x.frames),
                  ite_eq_left hj₀_mem] at hsum_le
                exact hsum_le
              omega
            · rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ite_false]
              refine ih.trans (Finset.sum_le_sum fun j _ => ?_)
              split_ifs <;> simp
        have hbud_b := (hNb_ok b hnb).2
        have hsent_le : ((((σ.states w lookahead N_hi).sent.filter fun x =>
              x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time
                ∧ x.time < t_hi).map Sent.frames).sum)
            ≤ B_ceil * m.frames := by
          have hmono_f : (((σ.states w lookahead N_hi).sent.filter fun x =>
                x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time ∧ x.time < t_hi).map
                  Sent.frames).sum
              ≤ (((σ.states w lookahead N_hi).sent.filter fun x =>
                x.origin = s ∧ x.destination = h
                  ∧ t_lo ≤ x.time ∧ x.time < t_lo + (B_ceil : ℝ)).map Sent.frames).sum := by
            have hgen : ∀ l : List (Sent H),
                ((l.filter fun x => x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time
                  ∧ x.time < t_hi).map Sent.frames).sum
                ≤ ((l.filter fun x => x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time
                  ∧ x.time < t_lo + (B_ceil : ℝ)).map Sent.frames).sum := by
              intro l; induction l with
              | nil => simp
              | cons x xs ih =>
                simp only [List.filter_cons]
                by_cases h1 : x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time ∧ x.time < t_hi
                · have h2 : x.origin = s ∧ x.destination = h ∧ t_lo ≤ x.time
                  ∧ x.time < t_lo + (B_ceil : ℝ) :=
                    ⟨h1.1, h1.2.1, h1.2.2.1, by linarith⟩
                  rw [decide_eq_true h1, decide_eq_true h2]
                  simp only [ite_true, List.map_cons, List.sum_cons]; omega
                · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ite_false]
                  by_cases h2 : x.origin = s ∧ x.destination = h
                      ∧ t_lo ≤ x.time ∧ x.time < t_lo + (B_ceil : ℝ)
                  · rw [decide_eq_true h2]; simp only [ite_true, List.map_cons,
                    List.sum_cons]; omega
                  · rw [decide_eq_false h2]; simp only [Bool.false_eq_true, ite_false]; exact ih
            exact hgen _
          refine hmono_f.trans ((hpart_list _ B_ceil).trans ?_)
          calc ∑ j ∈ Finset.range B_ceil,
                (((σ.states w lookahead N_hi).sent.filter fun x =>
                  x.origin = s ∧ x.destination = h
                    ∧ t_lo + (j : ℝ) ≤ x.time ∧ x.time < t_lo + (j : ℝ) + 1).map Sent.frames).sum
              ≤ ∑ _ ∈ Finset.range B_ceil, m.frames :=
                Finset.sum_le_sum fun j _ => (hbud_b N_hi s h (t_lo + (j : ℝ))).2
            _ = B_ceil * m.frames := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hF_nat : F_tot b
            ≤ (((∑ n ∈ Finset.Ico N₀ N₁,
                (L_hi.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi
                  ∧ n ∈ x.2.2).length) : ℕ) : ℝ≥0∞) := by
          dsimp only [F_tot]; push_cast
          refine Finset.sum_le_sum fun n hn => ?_
          rw [dite_eq_left hn]
          exact (hK_step_spec n hn).2.1 b hnb hst
        refine hF_nat.trans ?_
        have htot_nat : (∑ n ∈ Finset.Ico N₀ N₁,
              (L_hi.filter fun x => t_lo ≤ x.2.1 ∧ x.2.1 < t_hi ∧ n ∈ x.2.2).length)
            ≤ B_ceil * m.frames := by
          refine hsum_list.trans ?_
          dsimp only [L_win, L_hi]
          rw [hwin_eq]
          exact hsent_le
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        exact_mod_cast htot_nat
    have hF_int : ∫⁻ b, F_tot b ∂μb ≤ ENNReal.ofReal ((B_ceil : ℝ) * (m.frames : ℝ)) := by
      have hae : ∀ᵐ b ∂μb, F_tot b ≤ ENNReal.ofReal ((B_ceil : ℝ) * (m.frames : ℝ)) := by
        have hnb_ae : ∀ᵐ b ∂μb, b ∉ N_b := by
          rw [ae_iff]; simpa using hNb0
        exact hnb_ae.mono hF_le
      calc ∫⁻ b, F_tot b ∂μb
          ≤ ∫⁻ _, ENNReal.ofReal ((B_ceil : ℝ) * (m.frames : ℝ)) ∂μb := lintegral_mono_ae hae
        _ = ENNReal.ofReal ((B_ceil : ℝ) * (m.frames : ℝ)) := by
            rw [lintegral_const, measure_univ, mul_one]
    calc ∑ n ∈ Finset.Ico N₀ N₁,
            ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
              * ∫⁻ b, (if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0) ∂μb
        ≤ ∑ n ∈ Finset.Ico N₀ N₁,
            ENNReal.ofReal Δ₀ * ∫⁻ b,
              (if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0) ∂μb :=
          Finset.sum_le_sum fun n _ => mul_le_mul'
            (ENNReal.ofReal_le_ofReal (hd.captureAt_succ_sub_bounds n).2) le_rfl
      _ = ENNReal.ofReal Δ₀ * ∑ n ∈ Finset.Ico N₀ N₁,
            ∫⁻ b, (if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0) ∂μb :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal Δ₀ * ∫⁻ b, F_tot b ∂μb := by
          congr 1
          rw [← lintegral_finsetSum (Finset.Ico N₀ N₁) fun n hn => by
            simp_rw [dite_eq_left hn]; exact (hK_step_spec n hn).1]
      _ ≤ ENNReal.ofReal Δ₀ * ENNReal.ofReal ((B_ceil : ℝ) * (m.frames : ℝ)) :=
          mul_le_mul_right hF_int _
      _ = ENNReal.ofReal (Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) := by
          rw [← ENNReal.ofReal_mul hΔ₀.le, mul_assoc]
  let GoodPre_time : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    ∑ n ∈ Finset.Ico N₀ N₁,
      if b ∈ GoodPre_b n then ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0
  let BlindMiss_card : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    (((Finset.Ico N₀ N₁).filter fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n).card : ℝ≥0∞)
  have hlhs_eq : ∫⁻ b in StallBᶜ, GoodPre_time b ∂μb
      = ∑ n ∈ Finset.Ico N₀ N₁,
          ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) * μb (GoodPre_b n \ StallB) := by
    have hsum := lintegral_finsetSum (μ := μb.restrict StallBᶜ) (Finset.Ico N₀ N₁)
      (f := fun n b => if b ∈ GoodPre_b n then
        ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0)
      fun n _ => Measurable.ite (hGP_m n) measurable_const measurable_const
    refine hsum.trans (Finset.sum_congr rfl fun n _ => ?_)
    have hrew : (fun b : ℕ → Bool =>
          if b ∈ GoodPre_b n then ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0)
        = (GoodPre_b n).indicator (fun _ => ENNReal.ofReal (d.captureAt f (n
          + 1) - d.captureAt f n)) := by
      funext b; by_cases hb : b ∈ GoodPre_b n <;> simp [hb]
    rw [hrew, lintegral_indicator_const (hGP_m n), Measure.restrict_apply (hGP_m n)]
    rfl
  have hcard_eq : ∫⁻ b in StallBᶜ, BlindMiss_card b ∂μb
      = ∑ n ∈ Finset.Ico N₀ N₁, μb ((GoodPre_b n \ StallB) ∩ Untouched_b n) := by
    have hrew : BlindMiss_card
        = fun b => ∑ n ∈ Finset.Ico N₀ N₁,
            ((GoodPre_b n ∩ Untouched_b n).indicator (fun _ => (1 : ℝ≥0∞)) b) := by
      funext b; dsimp only [BlindMiss_card]
      have h1 : ∀ n, (GoodPre_b n ∩ Untouched_b n).indicator (fun _ => (1 : ℝ≥0∞)) b
          = if b ∈ GoodPre_b n ∧ b ∈ Untouched_b n then 1 else 0 := fun n => by
        by_cases h : b ∈ GoodPre_b n ∧ b ∈ Untouched_b n <;> simp [Set.indicator, h]
      simp_rw [h1, Finset.sum_boole]
    rw [hrew]
    have hsum := lintegral_finsetSum (μ := μb.restrict StallBᶜ) (Finset.Ico N₀ N₁)
      (f := fun n b => (GoodPre_b n ∩ Untouched_b n).indicator (fun _ => (1 : ℝ≥0∞)) b)
      fun n _ => measurable_const.indicator ((hGP_m n).inter (hUnt_m n))
    refine hsum.trans (Finset.sum_congr rfl fun n _ => ?_)
    rw [lintegral_indicator_const ((hGP_m n).inter (hUnt_m n)), one_mul,
      Measure.restrict_apply ((hGP_m n).inter (hUnt_m n))]
    congr 1; ext b; simp [Set.mem_sdiff]; tauto
  have hcap_sum : ∑ n ∈ Finset.Ico N₀ N₁,
        ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
      = ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
      hp₀.le.trans (hd.captureAt_succ_sub_bounds n).1]
    congr 1
    exact sum_Ico_sub_succ (d.captureAt f) hN₀_le_N₁
  change ENNReal.ofReal A * ∫⁻ b in StallBᶜ, GoodPre_time b ∂μb ≤ _
  rw [hlhs_eq, Finset.mul_sum]
  calc ∑ n ∈ Finset.Ico N₀ N₁,
          ENNReal.ofReal A * (ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
            * μb (GoodPre_b n \ StallB))
      = ∑ n ∈ Finset.Ico N₀ N₁,
          ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
            * (ENNReal.ofReal A * μb (GoodPre_b n \ StallB)) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ n ∈ Finset.Ico N₀ N₁,
          ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
            * (μb StallB + μb ((GoodPre_b n \ StallB) ∩ Untouched_b n)
              + ENNReal.ofReal d_sub
                * ∫⁻ b, (if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0) ∂μb) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_right ?_ _
        simp_rw [dite_eq_left hn]
        exact (hK_step_spec n hn).2.2.2
    _ = (∑ n ∈ Finset.Ico N₀ N₁,
            ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) * μb StallB)
          + (∑ n ∈ Finset.Ico N₀ N₁,
              ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
                * μb ((GoodPre_b n \ StallB) ∩ Untouched_b n))
          + ENNReal.ofReal d_sub * ∑ n ∈ Finset.Ico N₀ N₁,
              ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
                * ∫⁻ b, (if hn : n ∈ Finset.Ico N₀ N₁ then K_step n hn b else 0) ∂μb := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) * μb StallB
          + ENNReal.ofReal Δ₀ * ∫⁻ b in StallBᶜ, BlindMiss_card b ∂μb
          + ENNReal.ofReal (d_sub * Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) := by
        rw [← Finset.sum_mul, hcap_sum, hcard_eq]
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun n _ =>
            mul_le_mul' (ENNReal.ofReal_le_ofReal (hd.captureAt_succ_sub_bounds n).2) le_rfl
        · calc ENNReal.ofReal d_sub * _
              ≤ ENNReal.ofReal d_sub * ENNReal.ofReal (Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) :=
                mul_le_mul_right hsum_K_int _
            _ = ENNReal.ofReal (d_sub * Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) := by
                rw [← ENNReal.ofReal_mul hd_nn]; congr 1; ring

/-- Uniform `O(T)` cap on `missedSumSG` inside the causal 1-RTT blind-loss bound, chosen so
`Δ₀ * blindMissedCap m T t0 = exp(2κ) * (T + t0) + Δ₀`. -/
def blindMissedCap (m : Told H R) (T t0 : ℝ) : ℝ :=
  m.rate * Real.exp m.clockTolerance * (T + t0) + 1

theorem blindMissedCap_nonneg (m : Told H R) {T t0 : ℝ} (hT : 0 ≤ T + t0) :
    0 ≤ blindMissedCap m T t0 := by
  unfold blindMissedCap
  have := m.rate_pos.le
  have := (Real.exp_pos m.clockTolerance).le
  positivity

theorem step_mul_blindMissedCap (m : Told H R) (T t0 : ℝ) :
    (Real.exp m.clockTolerance / m.rate) * blindMissedCap m T t0
      = Real.exp (2 * m.clockTolerance) * (T + t0) + Real.exp m.clockTolerance / m.rate := by
  unfold blindMissedCap
  have hne : m.rate ≠ 0 := m.rate_pos.ne'
  have hexp : Real.exp m.clockTolerance * Real.exp m.clockTolerance
      = Real.exp (2 * m.clockTolerance) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp [hne]; rw [← hexp]; ring

private theorem le_add_mul_min_of_le {a b c m cap : ℝ≥0∞}
    (h1 : a ≤ b + c * m) (h2 : a ≤ c * cap) :
    a ≤ b + c * min m cap := by
  rcases le_total m cap with hle | hge
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hge]; exact h2.trans le_add_self

private theorem le_mul_min_add_of_le {a b c m cap : ℝ≥0∞}
    (h1 : a ≤ c * m + b) (h2 : a ≤ c * cap) :
    a ≤ c * min m cap + b := by
  rw [add_comm] at h1 ⊢
  exact le_add_mul_min_of_le h1 h2

open Classical in
private theorem blindFiber_stall_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R}
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} {u α ℓ T t0 A : ℝ} {J N₀ N₁ : ℕ}
    {K_r : Draw H R → ℕ}
    (hT_add_nn : 0 ≤ T + t0) (hcap_span : d.captureAt f N₁ - d.captureAt f N₀ ≤ T + t0)
    (hlow_cap : ∀ b, ENNReal.ofReal A
      * lowBufTimeSG m f u α S G r K_r (d.withDrops m.sender (m.host r) b)
        ≤ ENNReal.ofReal (T + t0)) :
    let s := m.sender
    let h := m.host r
    let μb := dropSeqLaw (f.lossProbability s h)
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
    let StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
    ENNReal.ofReal A
        * ∫⁻ b in StallB, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
      + ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) * μb StallB
      ≤ ENNReal.ofReal (2 * Δ₀)
          * ∫⁻ b in StallB,
              min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0)) ∂μb
        + ENNReal.ofReal Δ₀ * ∫⁻ b in StallB,
            (if d.withDrops s h b ∈ SpeakerStallSet S r then
              ENNReal.ofReal (max (2 * (T + t0) / Δ₀
                - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb := by
  classical
  dsimp only
  set s := m.sender
  set h := m.host r
  set μb := dropSeqLaw (f.lossProbability s h)
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  have hStall_m : MeasurableSet StallB := (measurableSet_speakerStallSet hSm r).preimage hwith_m
  have hK_b_m : Measurable K_b_fn :=
    (measurable_blindMissCutoff m f ℓ r J).add measurable_const
  have hmiss_m : Measurable fun b : ℕ → Bool =>
      min (missedSumSG S G r K_b_fn (d.withDrops s h b)) (ENNReal.ofReal (blindMissedCap m T t0)) :=
    ((measurable_missedSumSG hSm hGm r hK_b_m).min measurable_const).comp hwith_m
  have h2T_cap : ENNReal.ofReal (2 * (T + t0))
      ≤ ENNReal.ofReal (2 * Δ₀) * ENNReal.ofReal (blindMissedCap m T t0) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he1 : 1 ≤ Real.exp (2 * m.clockTolerance) :=
      Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
    have h1 : 2 * Δ₀ * blindMissedCap m T t0 = 2 * (Δ₀ * blindMissedCap m T t0) := by ring
    rw [h1, step_mul_blindMissedCap]; nlinarith
  have h2T_pt : ∀ b ∈ StallB,
      ENNReal.ofReal (2 * (T + t0))
        ≤ ENNReal.ofReal (2 * Δ₀)
            * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0))
          + ENNReal.ofReal Δ₀ * (if d.withDrops s h b ∈ SpeakerStallSet S r then
              ENNReal.ofReal (max (2 * (T + t0) / Δ₀
                - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) := by
    intro b hb
    refine le_mul_min_add_of_le ?_ h2T_cap
    have hmem : d.withDrops s h b ∈ SpeakerStallSet S r := hb
    rw [ite_eq_left hmem]
    set mv := (missedBefore (playsSG S G (d.withDrops s h b) r) (K_b_fn (d.withDrops s h b)) : ℝ)
    have hms_eq : missedSumSG S G r K_b_fn (d.withDrops s h b) = ENNReal.ofReal mv := by
      rw [missedSumSG_eq_missedBefore, ENNReal.ofReal_natCast]
    have htoR : (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal = mv := by
      rw [hms_eq, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    rw [htoR, hms_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hΔ₀.le,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hΔ₀.le (le_max_right _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * (T + t0) / Δ₀ - 2 * mv ≤ max (2 * (T + t0) / Δ₀ - 2 * mv) 0 := le_max_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hΔ₀.le
    have h3 : Δ₀ * (2 * (T + t0) / Δ₀ - 2 * mv) = 2 * (T + t0) - 2 * Δ₀ * mv := by
      field_simp [hΔ₀.ne']
    linarith
  calc ENNReal.ofReal A * ∫⁻ b in StallB, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
          + ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) * μb StallB
      ≤ ENNReal.ofReal (T + t0) * μb StallB + ENNReal.ofReal (T + t0) * μb StallB := by
        refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal hcap_span) le_rfl)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc _ ≤ ∫⁻ _ in StallB, ENNReal.ofReal (T + t0) ∂μb :=
              setLIntegral_mono' hStall_m fun b _ => hlow_cap b
          _ = ENNReal.ofReal (T + t0) * μb StallB := setLIntegral_const _ _
    _ = ENNReal.ofReal (2 * (T + t0)) * μb StallB := by
        rw [← add_mul, ← ENNReal.ofReal_add hT_add_nn hT_add_nn]; congr 2; ring
    _ = ∫⁻ _ in StallB, ENNReal.ofReal (2 * (T + t0)) ∂μb := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ b in StallB, (ENNReal.ofReal (2 * Δ₀)
            * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0))
          + ENNReal.ofReal Δ₀ * (if d.withDrops s h b ∈ SpeakerStallSet S r then
              ENNReal.ofReal (max (2 * (T + t0) / Δ₀
                - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0)) ∂μb :=
        setLIntegral_mono' hStall_m h2T_pt
    _ = _ := by
        have hadd_s := lintegral_add_left (μ := μb.restrict StallB)
          (f := fun b => ENNReal.ofReal (2 * Δ₀)
            * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0)))
          (measurable_const.mul hmiss_m)
          (fun b => ENNReal.ofReal Δ₀ * (if d.withDrops s h b ∈ SpeakerStallSet S r then
            ENNReal.ofReal (max (2 * (T + t0) / Δ₀
              - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0))
        rw [hadd_s, lintegral_const_mul _ hmiss_m,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

open Classical in
private theorem blindFiber_miss_compl_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} {u α ℓ T t0 : ℝ} {J N₀ N₁ : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α < 1)
    {N_b : Set (ℕ → Bool)} (hNb0 : dropSeqLaw (f.lossProbability m.sender (m.host r)) N_b = 0)
    (hNb_ok : ∀ b ∉ N_b,
      (∀ r' k, σ.plays (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead r' k
        = playsSG S G (d.withDrops m.sender (m.host r) b) r' k)
      ∧ σ.WithinStep (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead u)
    (hT_add_nn : 0 ≤ T + t0) (hcap_span : d.captureAt f N₁ - d.captureAt f N₀ ≤ T + t0)
    (hN₀_gt : d.outAt f r 0 < d.captureAt f N₀ + fwdDelay m f d m.sender (m.host r))
    (hN₀_le_N₁ : N₀ ≤ N₁)
    (hK_blind_covers : ∀ n ∈ Finset.Ico N₀ N₁,
      outSampleFromM m f d r (d.captureAt f n
        + fwdDelay m f d m.sender (m.host r)
        + minCycleRtt m f d m.sender (m.host r))
      ≤ blindMissCutoff m f ℓ r J d) :
    let s := m.sender
    let h := m.host r
    let μb := dropSeqLaw (f.lossProbability s h)
    let R_cyc := minCycleRtt m f d s h
    let c_drop := blindDropToMissCoeff m u α R_cyc
    let δ_fwd := fwdDelay m f d s h
    let B_thr := blindBufThreshold m u α R_cyc
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
    let StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
    let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
    let k_end : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
    let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
      {b | d.withDrops s h b ∈ S r (k_pre n)
        ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
    let Untouched_b : ℕ → Set (ℕ → Bool) := fun n =>
      {b | ∀ j < k_end n + 1, d.withDrops s h b ∈ S r j → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
    let BlindMiss_card : (ℕ → Bool) → ℝ≥0∞ := fun b =>
      (((Finset.Ico N₀ N₁).filter fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n).card : ℝ≥0∞)
    ENNReal.ofReal Δ₀ * ∫⁻ b in StallBᶜ, BlindMiss_card b ∂μb
      ≤ ENNReal.ofReal (Δ₀ / c_drop)
          * ∫⁻ b in StallBᶜ,
              min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0)) ∂μb
        + ∫⁻ b in StallBᶜ,
            min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r (d.withDrops s h b) + 2))
              (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) ∂μb := by
  dsimp only
  set s := m.sender
  set h := m.host r
  set μb := dropSeqLaw (f.lossProbability s h)
  set R_cyc := minCycleRtt m f d s h
  set c_drop := blindDropToMissCoeff m u α R_cyc
  set δ_fwd := fwdDelay m f d s h
  set B_thr := blindBufThreshold m u α R_cyc
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set p₀ := Real.exp (-m.clockTolerance) / m.rate
  let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
  let k_end : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
  let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | d.withDrops s h b ∈ S r (k_pre n)
      ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
  let Untouched_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | ∀ j < k_end n + 1, d.withDrops s h b ∈ S r j → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
  let BlindMiss_card : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    (((Finset.Ico N₀ N₁).filter fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n).card : ℝ≥0∞)
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hR_pos : 0 < R_cyc := minCycleRtt_pos hd s h
  have hc_drop_pos : 0 < c_drop := blindDropToMissCoeff_pos m hu1 hα1 hR_pos
  have hc_drop_le : c_drop ≤ 1 / 13 := blindDropToMissCoeff_le_inv13 m hu0 hu1 hα1 hR_pos
  have hΔ_cap_eq : Δ₀ * blindMissedCap m T t0
      = Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀ := step_mul_blindMissedCap m T t0
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  have hnb_ae : ∀ᵐ b ∂μb, b ∉ N_b := by rw [ae_iff]; simpa using hNb0
  have hdrop_cap : ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)
      ≤ ENNReal.ofReal (Δ₀ / c_drop) * ENNReal.ofReal (blindMissedCap m T t0) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hΔ₀.le hc_drop_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcd1 : Δ₀ ≤ Δ₀ / c_drop := (le_div_iff₀ hc_drop_pos).mpr (by nlinarith)
    rw [← hΔ_cap_eq]
    exact mul_le_mul_of_nonneg_right hcd1 (blindMissedCap_nonneg m hT_add_nn)
  have hpt : ∀ᵐ b ∂(μb.restrict StallBᶜ),
      ENNReal.ofReal Δ₀ * BlindMiss_card b
        ≤ ENNReal.ofReal (Δ₀ / c_drop)
            * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0))
          + min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r (d.withDrops s h b) + 2))
              (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) := by
    refine (ae_restrict_of_ae hnb_ae).mono fun b hnb => ?_
    set db := d.withDrops s h b
    have hdb : db.Regular f := hd.withDrops s h b
    set wb := drawWorld m f hex db hdb
    have hplays_b := (hNb_ok b hnb).1
    have hstep_b := (hNb_ok b hnb).2
    have hnn_b : ∀ k x, playsSG S G db r k = some x → 0 ≤ x := fun k x hx => by
      rw [← hplays_b r k] at hx; exact σ.nonneg_of_plays wb lookahead hx
    have hslow_b : ∀ k x y, playsSG S G db r k = some x → playsSG S G db r (k + 1) = some y →
        x < y → y < x + 2 → x + (1 - u) ≤ y := fun k x y hx hy hxy hy2 => by
      rw [← hplays_b r k] at hx; rw [← hplays_b r (k + 1)] at hy
      linarith [abs_le.mp (hstep_b r k x y hx hy hxy hy2)]
    set E := (Finset.Ico N₀ N₁).filter fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n
    have hE_good : ∀ n ∈ E,
        (∃ x, playsSG S G db r (k_pre n) = some x ∧ bufAtM m f d r (k_pre n) x < B_thr)
          ∧ ¬ TouchedBefore (playsSG S G db r) (k_end n + 1) n := by
      intro n hn
      obtain ⟨hgp, hunt⟩ := (Finset.mem_filter.mp hn).2
      refine ⟨⟨G r (k_pre n) db, by simp [playsSG, hgp.1, db], hgp.2⟩, ?_⟩
      rintro ⟨j, hj, x, hpx, hax⟩
      have hSj : db ∈ S r j := by by_contra h'; simp [playsSG, h'] at hpx
      have hxG : G r j db = x := by simpa [playsSG, hSj] using hpx
      have h1 := hunt j hj hSj
      rw [hxG] at h1; linarith
    have hbm := card_blindMiss_le_missedBefore hd hu0 hu1 hα1 hnn_b hslow_b
      (Finset.filter_subset _ _) hN₀_gt (fun n hn =>
        hK_blind_covers n (Finset.filter_subset _ _ hn))
      hE_good
    have hbound1 : ENNReal.ofReal Δ₀ * (E.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (Δ₀ / c_drop) * missedSumSG S G r K_b_fn db
          + ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r db + 2) := by
      have h1 : Δ₀ * (E.card : ℝ)
          ≤ (Δ₀ / c_drop) * ((firstFrames (playsSG S G db r) + 2 : ℕ) : ℝ)
            + (Δ₀ / c_drop) * (missedBefore (playsSG S G db r) (blindMissCutoff m f ℓ r J d
              + 1) : ℝ) := by
        have hdiv : (E.card : ℝ) ≤ (((firstFrames (playsSG S G db r) + 2 : ℕ) : ℝ)
            + (missedBefore (playsSG S G db r) (blindMissCutoff m f ℓ r J d + 1) : ℝ)) / c_drop :=
          (le_div_iff₀ hc_drop_pos).mpr (by
            have hbm' : c_drop * (E.card : ℝ)
                ≤ ((firstFrames (playsSG S G db r) + 2 : ℕ) : ℝ)
                  + (missedBefore (playsSG S G db r) (blindMissCutoff m f ℓ r J d + 1) : ℝ) := by
              simpa [Nat.cast_add, Nat.cast_ofNat] using hbm
            linarith)
        have hmul := mul_le_mul_of_nonneg_left hdiv hΔ₀.le
        have hrew : Δ₀ * ((((firstFrames (playsSG S G db r) + 2 : ℕ) : ℝ)
              + (missedBefore (playsSG S G db r) (blindMissCutoff m f ℓ r J d + 1) : ℝ)) / c_drop)
            = (Δ₀ / c_drop) * ((firstFrames (playsSG S G db r) + 2 : ℕ) : ℝ)
              + (Δ₀ / c_drop) * (missedBefore (playsSG S G db r) (blindMissCutoff m f ℓ r J d
                + 1) : ℝ) := by
          ring
        linarith
      have h2 := ENNReal.ofReal_le_ofReal h1
      have hmiss_eq : (missedBefore (playsSG S G db r) (blindMissCutoff m f ℓ r J d + 1) : ℝ≥0∞)
          = missedSumSG S G r K_b_fn db := by
        rw [missedSumSG_eq_missedBefore]; rfl
      rw [ENNReal.ofReal_mul hΔ₀.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (div_nonneg hΔ₀.le hc_drop_pos.le),
        ENNReal.ofReal_mul (div_nonneg hΔ₀.le hc_drop_pos.le),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        Nat.cast_add, Nat.cast_ofNat, ← firstFramesSG_eq, hmiss_eq, add_comm] at h2
      exact h2
    have hbound2 : ENNReal.ofReal Δ₀ * (E.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) := by
      have hcard_le : E.card ≤ N₁ - N₀ := by
        have := Finset.card_le_card
          (Finset.filter_subset (fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n) (Finset.Ico N₀ N₁))
        rwa [Nat.card_Ico] at this
      have hcap_lb : ((N₁ - N₀ : ℕ) : ℝ) * p₀ ≤ d.captureAt f N₁ - d.captureAt f N₀ := by
        rw [← sum_Ico_sub_succ (d.captureAt f) hN₀_le_N₁]
        calc ((N₁ - N₀ : ℕ) : ℝ) * p₀ = ∑ _ ∈ Finset.Ico N₀ N₁, p₀ := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun n _ => (hd.captureAt_succ_sub_bounds n).1
      have hratio : Δ₀ / p₀ = Real.exp (2 * m.clockTolerance) := by
        dsimp only [Δ₀, p₀]
        have hne : m.rate ≠ 0 := m.rate_pos.ne'
        rw [div_div_div_cancel_right₀ hne, ← Real.exp_sub]; congr 1; ring
      have hreal : Δ₀ * (E.card : ℝ) ≤ Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀ := by
        have h1 : (E.card : ℝ) ≤ (d.captureAt f N₁ - d.captureAt f N₀) / p₀ := by
          have hc : (E.card : ℝ) ≤ ((N₁ - N₀ : ℕ) : ℝ) := by exact_mod_cast hcard_le
          have hd' := (le_div_iff₀ hp₀).mpr hcap_lb
          linarith
        have h2 : Δ₀ * (E.card : ℝ) ≤ (Δ₀ / p₀) * (d.captureAt f N₁ - d.captureAt f N₀) := by
          have := mul_le_mul_of_nonneg_left h1 hΔ₀.le
          linarith [show Δ₀ * ((d.captureAt f N₁ - d.captureAt f N₀) / p₀)
            = (Δ₀ / p₀) * (d.captureAt f N₁ - d.captureAt f N₀) by ring]
        rw [hratio] at h2
        nlinarith [Real.exp_pos (2 * m.clockTolerance)]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hΔ₀.le]
      exact ENNReal.ofReal_le_ofReal hreal
    have huncap : ENNReal.ofReal Δ₀ * (E.card : ℝ≥0∞)
        ≤ ENNReal.ofReal (Δ₀ / c_drop) * missedSumSG S G r K_b_fn db
          + min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r db + 2))
              (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) := by
      rcases le_total (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r db + 2))
          (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) with hle | hge
      · rw [min_eq_left hle]; exact hbound1
      · rw [min_eq_right hge]; exact hbound2.trans le_add_self
    exact le_mul_min_add_of_le huncap (hbound2.trans hdrop_cap)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae hpt).trans ?_
  have hK_b_m : Measurable K_b_fn :=
    (measurable_blindMissCutoff m f ℓ r J).add measurable_const
  have hmiss_m : Measurable fun b : ℕ → Bool =>
      min (missedSumSG S G r K_b_fn (d.withDrops s h b))
        (ENNReal.ofReal (blindMissedCap m T t0)) :=
    ((measurable_missedSumSG hSm hGm r hK_b_m).min measurable_const).comp hwith_m
  have hadd_m := lintegral_add_left (μ := μb.restrict StallBᶜ)
    (f := fun b => ENNReal.ofReal (Δ₀ / c_drop)
      * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
          (ENNReal.ofReal (blindMissedCap m T t0)))
    (measurable_const.mul hmiss_m)
    (fun b => min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r (d.withDrops s h b) + 2))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)))
  rw [hadd_m, lintegral_const_mul _ hmiss_m]

open Classical in
private theorem blindFiber_low_compl_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} {u α ℓ T t0 A : ℝ} {J N₀ N₁ : ℕ}
    (hu1 : u < 1) (hA1 : A ≤ 1)
    {N_b : Set (ℕ → Bool)} (hNb0 : dropSeqLaw (f.lossProbability m.sender (m.host r)) N_b = 0)
    (hNb_ok : ∀ b ∉ N_b,
      (∀ r' k, σ.plays (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead r' k
        = playsSG S G (d.withDrops m.sender (m.host r) b) r' k)
      ∧ σ.WithinStep (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead u)
    (hT_add_nn : 0 ≤ T + t0) (ht0_nn : 0 ≤ t0)
    (hcap0_abs : |d.captureAt f 0| ≤ t0) (hout0_abs : |d.outAt f r 0| ≤ t0)
    (hN₀_gt : d.outAt f r 0 < d.captureAt f N₀ + fwdDelay m f d m.sender (m.host r))
    (hK_le_N₁ : d.outAt f r (outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
      ≤ d.captureAt f N₁ + fwdDelay m f d m.sender (m.host r))
    (hcap_N₀_ub : d.captureAt f N₀ ≤ d.outAt f r 0 + 2 * (Real.exp m.clockTolerance / m.rate)
      + max (d.captureAt f 0 - d.outAt f r 0) 0)
    (hK_le_Kblind : outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
      ≤ blindMissCutoff m f ℓ r J d)
    (hlow_cap : ∀ b, ENNReal.ofReal A
      * lowBufTimeSG m f u α S G r
          (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
          (d.withDrops m.sender (m.host r) b)
        ≤ ENNReal.ofReal (T + t0)) :
    let s := m.sender
    let h := m.host r
    let μb := dropSeqLaw (f.lossProbability s h)
    let δ_fwd := fwdDelay m f d s h
    let R_cyc := minCycleRtt m f d s h
    let B_thr := blindBufThreshold m u α R_cyc
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
    let K_r : Draw H R → ℕ := fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
    let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
    let StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
    let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
    let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
      {b | d.withDrops s h b ∈ S r (k_pre n)
        ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
    let GoodPre_time : (ℕ → Bool) → ℝ≥0∞ := fun b =>
      ∑ n ∈ Finset.Ico N₀ N₁,
        if b ∈ GoodPre_b n then ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0
    ENNReal.ofReal A
        * ∫⁻ b in StallBᶜ, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
      ≤ ENNReal.ofReal A * ∫⁻ b in StallBᶜ, GoodPre_time b ∂μb
        + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
            * ∫⁻ b in StallBᶜ,
                min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                  (ENNReal.ofReal (blindMissedCap m T t0)) ∂μb
        + ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) := by
  dsimp only
  set s := m.sender
  set h := m.host r
  set μb := dropSeqLaw (f.lossProbability s h)
  set δ_fwd := fwdDelay m f d s h
  set R_cyc := minCycleRtt m f d s h
  set B_thr := blindBufThreshold m u α R_cyc
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  let K_r : Draw H R → ℕ := fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
  let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
  set K := K_r d
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
  let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | d.withDrops s h b ∈ S r (k_pre n)
      ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
  let GoodPre_time : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    ∑ n ∈ Finset.Ico N₀ N₁,
      if b ∈ GoodPre_b n then ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0
  have _ : IsProbabilityMeasure μb :=
    dropSeqLaw_prob (f.lossProbability_nonneg s h) (f.lossProbability_lt_one s h).le
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hδ_pos : 0 < δ_fwd := fwdDelay_pos hd s h
  have hδ_le_tot : δ_fwd ≤ f.totalRoundTrip s h := fwdDelay_le_totalRoundTrip hd hs.split_swap s h
  have hΔ_cap_eq : Δ₀ * blindMissedCap m T t0
      = Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀ := step_mul_blindMissedCap m T t0
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  have hGP_m : ∀ n, MeasurableSet (GoodPre_b n) := fun n => by
    have heq : GoodPre_b n = (fun b => d.withDrops s h b) ⁻¹' S r (k_pre n)
        ∩ {b | bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr} := rfl
    rw [heq]
    refine ((hSm r (k_pre n)).preimage hwith_m).inter ?_
    have hbm : Measurable fun b : ℕ → Bool =>
        bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) := by
      unfold bufAtM
      have hcap : Measurable fun b : ℕ → Bool =>
          d.captureAtM f (Nat.floor (G r (k_pre n) (d.withDrops s h b))) :=
        (Measurable.of_discrete (f := fun k : ℕ => d.captureAtM f k)).comp
          (Nat.measurable_floor.comp ((hGm r (k_pre n)).comp hwith_m))
      exact ((measurable_const.sub hcap).sub measurable_const).max measurable_const
    exact measurableSet_lt hbm measurable_const
  have hlow_cap_coeff : ENNReal.ofReal (T + t0)
      ≤ ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
          * ENNReal.ofReal (blindMissedCap m T t0) := by
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM1 : (1 : ℝ) ≤ (M_gap : ℝ) := by
      dsimp only [M_gap]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp (2 * m.clockTolerance)⌋₊]
    have h6 : (1 : ℝ) ≤ 2 * (2 + 1 / (1 - u)) := by
      have : 0 ≤ 1 / (1 - u) := by positivity
      linarith
    have hcoeff : Δ₀ ≤ (M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))) := by
      have h1 : Δ₀ ≤ (M_gap : ℝ) * Δ₀ := by nlinarith
      nlinarith
    have he1 : 1 ≤ Real.exp (2 * m.clockTolerance) :=
      Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
    have h2 : T + t0 ≤ Δ₀ * blindMissedCap m T t0 := by rw [hΔ_cap_eq]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right hcoeff (blindMissedCap_nonneg m hT_add_nn))
  have hnb_ae : ∀ᵐ b ∂μb, b ∉ N_b := by rw [ae_iff]; simpa using hNb0
  have hpt : ∀ᵐ b ∂(μb.restrict StallBᶜ),
      ENNReal.ofReal A * lowBufTimeSG m f u α S G r K_r (d.withDrops s h b)
        ≤ ENNReal.ofReal A * GoodPre_time b
          + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
              * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
                  (ENNReal.ofReal (blindMissedCap m T t0))
          + ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) := by
    refine (ae_restrict_of_ae hnb_ae).mono fun b hnb => ?_
    set db := d.withDrops s h b
    have huncap : ENNReal.ofReal A * lowBufTimeSG m f u α S G r K_r db
        ≤ (ENNReal.ofReal A * GoodPre_time b
            + ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀))
          + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
              * missedSumSG S G r K_b_fn db := by
      have hdb : db.Regular f := hd.withDrops s h b
      set wb := drawWorld m f hex db hdb
      have hplays_b := (hNb_ok b hnb).1
      have hstep_b := (hNb_ok b hnb).2
      have hnn_b : ∀ k x, playsSG S G db r k = some x → 0 ≤ x := fun k x hx => by
        rw [← hplays_b r k] at hx; exact σ.nonneg_of_plays wb lookahead hx
      have hslow_b : ∀ k x y, playsSG S G db r k = some x → playsSG S G db r (k + 1) = some y →
          x < y → y < x + 2 → x + (1 - u) ≤ y := fun k x y hx hy hxy hy2 => by
        rw [← hplays_b r k] at hx; rw [← hplays_b r (k + 1)] at hy
        linarith [abs_le.mp (hstep_b r k x y hx hy hxy hy2)]
      have hcov := sum_lowBuf_le_lowPre_time (m := m) (f := f) hd (r := r)
        (plays := playsSG S G db r) (α := α) hu1 hnn_b hslow_b hN₀_gt hK_le_N₁
      have hlow_eq : lowBufTimeSG m f u α S G r K_r db
          = ∑ k ∈ Finset.range K,
              if ∃ x, playsSG S G db r k = some x
                  ∧ bufAtM m f d r k x < blindBufThresholdEff m u α R_cyc then
                ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k) else 0 := by
        rw [lowBufTimeSG_eq_finset hdb u α S G r K_r]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hbuf_eq : ∀ x, bufAtM m f db r k x = bufAtM m f d r k x := fun _ => rfl
        have hrc_eq : minCycleRtt m f db s h = R_cyc := rfl
        have hout_eq : db.outAt f r (k + 1) - db.outAt f r k
            = d.outAt f r (k + 1) - d.outAt f r k := rfl
        rw [hrc_eq, hout_eq]
        by_cases hS : db ∈ S r k
        · simp [playsSG, hS, hbuf_eq]
        · simp [playsSG, hS]
      have hgp_eq : (∑ n ∈ Finset.Ico N₀ N₁,
            if ∃ x, playsSG S G db r (k_pre n) = some x
                ∧ bufAtM m f d r (k_pre n) x < B_thr then
              ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0)
          = GoodPre_time b := by
        dsimp only [GoodPre_time]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hS : db ∈ S r (k_pre n)
        · simp [GoodPre_b, playsSG, hS, db]
        · simp [GoodPre_b, playsSG, hS, db]
      rw [hlow_eq]; dsimp only at hcov; rw [hgp_eq] at hcov
      have hA_le1 : ENNReal.ofReal A ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hA1
      have hmb_le : (missedBefore (playsSG S G db r) (K + 1) : ℝ≥0∞)
          ≤ missedSumSG S G r K_b_fn db := by
        rw [missedSumSG_eq_missedBefore]
        exact_mod_cast missedBefore_mono (playsSG S G db r) (Nat.succ_le_succ hK_le_Kblind)
      have hstart_le : max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
            + (2 * (M_gap : ℝ) + 1) * Δ₀
          ≤ 2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀ := by
        have h1 : max (d.captureAt f 0 - d.outAt f r 0) 0 ≤ 2 * t0 :=
          max_le (by linarith [le_abs_self (d.captureAt f 0), neg_le_abs (d.outAt f r 0)])
            (by linarith)
        have h2 : max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
            ≤ 2 * t0 + f.totalRoundTrip s h + 2 * Δ₀ :=
          max_le (by linarith) (by linarith [hδ_pos.le.trans hδ_le_tot])
        linarith
      calc ENNReal.ofReal A * (∑ k ∈ Finset.range K, _)
          ≤ ENNReal.ofReal A * (GoodPre_time b
              + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
                  * (missedBefore (playsSG S G db r) (K + 1) : ℝ≥0∞)
              + ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
                  + (2 * (M_gap : ℝ) + 1) * Δ₀)) := mul_le_mul_right hcov _
        _ = ENNReal.ofReal A * GoodPre_time b
              + ENNReal.ofReal A * (ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
                  * (missedBefore (playsSG S G db r) (K + 1) : ℝ≥0∞))
              + ENNReal.ofReal A * ENNReal.ofReal (max (d.captureAt f N₀ + δ_fwd - d.outAt f r 0) 0
                  + (2 * (M_gap : ℝ) + 1) * Δ₀) := by ring
        _ ≤ ENNReal.ofReal A * GoodPre_time b
              + 1 * (ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
                  * missedSumSG S G r K_b_fn db)
              + 1 * ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) :=
            add_le_add (add_le_add le_rfl (mul_le_mul' hA_le1 (mul_le_mul_right hmb_le _)))
              (mul_le_mul' hA_le1 (ENNReal.ofReal_le_ofReal hstart_le))
        _ = _ := by rw [one_mul, one_mul]; ac_rfl
    have hcap' := le_add_mul_min_of_le huncap ((hlow_cap b).trans hlow_cap_coeff)
    exact hcap'.trans_eq (by ac_rfl)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae hpt).trans ?_
  have hGP_tm : Measurable GoodPre_time := Finset.measurable_sum _ fun n _ =>
    Measurable.ite (hGP_m n) measurable_const measurable_const
  have hK_b_m : Measurable K_b_fn :=
    (measurable_blindMissCutoff m f ℓ r J).add measurable_const
  have hmiss_m : Measurable fun b : ℕ → Bool =>
      min (missedSumSG S G r K_b_fn (d.withDrops s h b))
        (ENNReal.ofReal (blindMissedCap m T t0)) :=
    ((measurable_missedSumSG hSm hGm r hK_b_m).min measurable_const).comp hwith_m
  have hadd1 := lintegral_add_right (μ := μb.restrict StallBᶜ)
    (f := fun b => ENNReal.ofReal A * GoodPre_time b
      + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
          * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
              (ENNReal.ofReal (blindMissedCap m T t0)))
    (g := fun _ => ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀))
    measurable_const
  have hadd2 := lintegral_add_left (μ := μb.restrict StallBᶜ)
    (f := fun b => ENNReal.ofReal A * GoodPre_time b) (measurable_const.mul hGP_tm)
    (fun b => ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
      * min (missedSumSG S G r K_b_fn (d.withDrops s h b))
          (ENNReal.ofReal (blindMissedCap m T t0)))
  rw [hadd1, hadd2, lintegral_const_mul _ hGP_tm, lintegral_const_mul _ hmiss_m, lintegral_const]
  have hμ_le1 : (μb.restrict StallBᶜ) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]; exact prob_le_one
  gcongr
  exact (mul_le_mul_right hμ_le1 _).trans_eq (mul_one _)

open Classical in
private theorem blindFiber_slack_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} {u α ℓ T t0 : ℝ} {J : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α < 1)
    (hT_add_nn : 0 ≤ T + t0) (ht0_nn : 0 ≤ t0) :
    let s := m.sender
    let h := m.host r
    let μb := dropSeqLaw (f.lossProbability s h)
    let R_cyc := minCycleRtt m f d s h
    let c_drop := blindDropToMissCoeff m u α R_cyc
    let c_eff := blindEffCoeff m u α R_cyc
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
    let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
    let StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
    (∫⁻ b in StallBᶜ, min (ENNReal.ofReal (Δ₀ / c_drop)
          * (firstFramesSG S G r (d.withDrops s h b) + 2))
        (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) ∂μb)
      + ENNReal.ofReal Δ₀ * ∫⁻ b in StallB,
          (if d.withDrops s h b ∈ SpeakerStallSet S r then
            ENNReal.ofReal (max (2 * (T + t0) / Δ₀
              - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb
      + ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀)
      ≤ ENNReal.ofReal (Δ₀ / c_eff)
          * ∫⁻ b, blindSlackSG m f ℓ S G r J T t0 (d.withDrops s h b) ∂μb := by
  dsimp only
  set s := m.sender
  set h := m.host r
  set μb := dropSeqLaw (f.lossProbability s h)
  set R_cyc := minCycleRtt m f d s h
  set c_drop := blindDropToMissCoeff m u α R_cyc
  set c_eff := blindEffCoeff m u α R_cyc
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  have _ : IsProbabilityMeasure μb :=
    dropSeqLaw_prob (f.lossProbability_nonneg s h) (f.lossProbability_lt_one s h).le
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hR_pos : 0 < R_cyc := minCycleRtt_pos hd s h
  have hc_drop_le : c_drop ≤ 1 / 13 := blindDropToMissCoeff_le_inv13 m hu0 hu1 hα1 hR_pos
  have hc_eff_pos : 0 < c_eff := blindEffCoeff_pos m hu1 hα1 hR_pos
  have hc_eff_le : c_eff ≤ c_drop := blindEffCoeff_le_dropToMiss m hu1 hα1 hR_pos
  have hc_eff_le1 : c_eff ≤ 1 := hc_eff_le.trans (by linarith)
  have htot0 : 0 ≤ f.totalRoundTrip s h :=
    (fwdDelay_pos hd s h).le.trans (fwdDelay_le_totalRoundTrip hd hs.split_swap s h)
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  have h1 : ∫⁻ b in StallBᶜ,
        min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r (d.withDrops s h b) + 2))
          (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) ∂μb
      ≤ ENNReal.ofReal (Δ₀ / c_eff) * ∫⁻ b,
          min (firstFramesSG S G r (d.withDrops s h b) + 2)
            (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀)) ∂μb := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_le_lintegral StallBᶜ _).trans (lintegral_mono fun b => ?_)
    rcases le_total (firstFramesSG S G r (d.withDrops s h b) + 2)
        (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀)) with hle | hge
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left hΔ₀.le hc_eff_pos hc_eff_le)) le_rfl)
    · rw [min_eq_right hge]
      refine (min_le_right _ _).trans ?_
      rw [← ENNReal.ofReal_mul (div_nonneg hΔ₀.le hc_eff_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hT0 : 0 ≤ Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀ := by positivity
      have hrew : (Δ₀ / c_eff) * ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀)
          = (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / c_eff := by
        field_simp [hΔ₀.ne']
      rw [hrew, le_div_iff₀ hc_eff_pos]
      exact (mul_le_mul_of_nonneg_left hc_eff_le1 hT0).trans_eq (mul_one _)
  have h2 : ENNReal.ofReal Δ₀ * ∫⁻ b in StallB,
        (if d.withDrops s h b ∈ SpeakerStallSet S r then
          ENNReal.ofReal (max (2 * (T + t0) / Δ₀
            - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb
      ≤ ENNReal.ofReal (Δ₀ / c_eff) * ∫⁻ b,
          (if d.withDrops s h b ∈ SpeakerStallSet S r then
            ENNReal.ofReal (max (2 * (T + t0) / Δ₀
              - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb := by
    have hΔ_le : ENNReal.ofReal Δ₀ ≤ ENNReal.ofReal (Δ₀ / c_eff) :=
      ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc_eff_pos).mpr
        ((mul_le_mul_of_nonneg_left hc_eff_le1 hΔ₀.le).trans_eq (mul_one _)))
    exact mul_le_mul' hΔ_le (setLIntegral_le_lintegral StallB _)
  have h3 : ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀)
      ≤ ENNReal.ofReal (Δ₀ / c_eff) * ∫⁻ _,
          ENNReal.ofReal ((2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀)
          ∂μb := by
    rw [lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_mul (div_nonneg hΔ₀.le hc_eff_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : 0 ≤ 2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀ := by positivity
    have hrew : (Δ₀ / c_eff)
          * ((2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀)
        = (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) / c_eff := by
      field_simp [hΔ₀.ne']
    rw [hrew, le_div_iff₀ hc_eff_pos]
    exact (mul_le_mul_of_nonneg_left hc_eff_le1 hc).trans_eq (mul_one _)
  have hsplit_sl : ∫⁻ b, blindSlackSG m f ℓ S G r J T t0 (d.withDrops s h b) ∂μb
      = (∫⁻ b, min (firstFramesSG S G r (d.withDrops s h b) + 2)
            (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀)) ∂μb)
        + (∫⁻ b, (if d.withDrops s h b ∈ SpeakerStallSet S r then
            ENNReal.ofReal (max (2 * (T + t0) / Δ₀
              - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb)
        + (∫⁻ _, ENNReal.ofReal ((2 * t0 + f.totalRoundTrip s h
            + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀) ∂μb) := by
    have hm1 : Measurable fun b : ℕ → Bool =>
        min (firstFramesSG S G r (d.withDrops s h b) + 2)
          (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀)) :=
      (((measurable_firstFramesSG hSm hGm r).comp hwith_m).add measurable_const).min
        measurable_const
    have hadd1 := lintegral_add_right (μ := μb)
      (f := fun b => min (firstFramesSG S G r (d.withDrops s h b) + 2)
          (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀))
        + (if d.withDrops s h b ∈ SpeakerStallSet S r then
            ENNReal.ofReal (max (2 * (T + t0) / Δ₀
              - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0))
      (g := fun _ => ENNReal.ofReal ((2 * t0 + f.totalRoundTrip s h
          + (2 * (M_gap : ℝ) + 3) * Δ₀) / Δ₀))
      measurable_const
    have hadd2 := lintegral_add_left (μ := μb)
      (f := fun b => min (firstFramesSG S G r (d.withDrops s h b) + 2)
          (ENNReal.ofReal ((Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀) / Δ₀)))
      hm1
      (fun b => if d.withDrops s h b ∈ SpeakerStallSet S r then
        ENNReal.ofReal (max (2 * (T + t0) / Δ₀
          - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0)
    exact hadd1.trans (congrArg (· + _) hadd2)
  rw [hsplit_sl, mul_add (ENNReal.ofReal (Δ₀ / c_eff)),
    mul_add (ENNReal.ofReal (Δ₀ / c_eff))]
  exact add_le_add (add_le_add h1 h2) h3

/-- **Per-fiber causal 1-RTT blind-loss expectation bound:** integrates the blind-loss
bound over the independent sender-to-receiver drop sequence `dropSeqLaw (f.lossProbability s h)`
at a single horizon `(J, T)` for fixed regular shaped draw `d`, with `missedSumSG` capped at
`blindMissedCap m T t0` so Reverse Fatou applies unconditionally. -/
private theorem blindFiber_horizon_expectation_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun u dst => u = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    {r : Fin R} (hr : m.host r ≠ m.sender) {u α ℓ T : ℝ} {J k₀ : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α < 1) (_hℓ : 0 < ℓ)
    {N_b : Set (ℕ → Bool)} (hNbm : MeasurableSet N_b)
    (hNb0 : dropSeqLaw (f.lossProbability m.sender (m.host r)) N_b = 0)
    (hNb_ok : ∀ b ∉ N_b,
      (∀ r' k, σ.plays (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead r' k
        = playsSG S G (d.withDrops m.sender (m.host r) b) r' k)
      ∧ σ.WithinStep (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead u
      ∧ σ.WithinBudget (drawWorld m f hex (d.withDrops m.sender (m.host r) b)
          (hd.withDrops m.sender (m.host r) b)) lookahead m.messages m.frames)
    (hoff : ∀ h' : H, |d.offset h'| ≤ f.offsetRange)
    (hJ_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ)
    (hJT : (J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + 2 * f.totalRoundTrip m.sender (m.host r) + 4 * (Real.exp m.clockTolerance / m.rate) < T) :
    let s := m.sender
    let h := m.host r
    let p := f.lossProbability s h
    let μb := dropSeqLaw p
    let R_cyc := minCycleRtt m f d s h
    let c_eff := blindEffCoeff m u α R_cyc
    let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
    let A : ℝ := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
    let d_sub : ℝ := p ^ k₀ * (1 - p)
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let B_ceil : ℕ := ⌈(J : ℝ) * ℓ + f.roundTrip s h + f.totalRoundTrip s h + 2 * Δ₀ + t0⌉₊
    let K_r : Draw H R → ℕ := fun d' =>
      outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
    ENNReal.ofReal (c_eff * ρ_lo * A)
        * ∫⁻ b, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
      ≤ ∫⁻ b, min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1)
              (d.withDrops s h b)) (ENNReal.ofReal (blindMissedCap m T t0)) ∂μb
        + ENNReal.ofReal (c_eff * d_sub * (B_ceil : ℝ) * (m.frames : ℝ))
        + ∫⁻ b, blindSlackSG m f ℓ S G r J T t0 (d.withDrops s h b) ∂μb := by
  classical
  dsimp only
  set s := m.sender
  set h := m.host r
  set p := f.lossProbability s h
  set μb : Measure (ℕ → Bool) := dropSeqLaw p
  set δ_fwd := fwdDelay m f d s h
  set R_cyc := minCycleRtt m f d s h
  set c_drop := blindDropToMissCoeff m u α R_cyc
  set c_eff := blindEffCoeff m u α R_cyc
  set B_thr := blindBufThreshold m u α R_cyc
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set A : ℝ := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
  set d_sub : ℝ := p ^ k₀ * (1 - p)
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set p₀ := Real.exp (-m.clockTolerance) / m.rate
  set M_gap : ℕ := ⌊Real.exp (2 * m.clockTolerance)⌋₊ + 1
  set B_ceil : ℕ := ⌈(J : ℝ) * ℓ + f.roundTrip s h + f.totalRoundTrip s h + 2 * Δ₀ + t0⌉₊
  let K_r : Draw H R → ℕ := fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
  let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
  set K := K_r d
  set K_blind := blindMissCutoff m f ℓ r J d
  have hp0 : 0 ≤ p := f.lossProbability_nonneg s h
  have hp1 : p ≤ 1 := (f.lossProbability_lt_one s h).le
  have _ : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hR_pos : 0 < R_cyc := minCycleRtt_pos hd s h
  have hδ_pos : 0 < δ_fwd := fwdDelay_pos hd s h
  have hδ_le_tot : δ_fwd ≤ f.totalRoundTrip s h := fwdDelay_le_totalRoundTrip hd hs.split_swap s h
  have hR_le_tot : R_cyc ≤ f.totalRoundTrip s h :=
    minCycleRtt_le_totalRoundTrip hd (hs.split_swap s h)
  have hA0 : 0 ≤ A := by
    have : 0 ≤ p ^ k₀ := pow_nonneg hp0 k₀
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  have hA1 : A ≤ 1 := pow_mul_one_add_le_one hp0 hp1 k₀
  have hd_nn : 0 ≤ d_sub := mul_nonneg (pow_nonneg hp0 k₀) (sub_nonneg.mpr hp1)
  have hc_drop_pos : 0 < c_drop := blindDropToMissCoeff_pos m hu1 hα1 hR_pos
  have hc_drop_le : c_drop ≤ 1 / 13 := blindDropToMissCoeff_le_inv13 m hu0 hu1 hα1 hR_pos
  have hc_eff_pos : 0 < c_eff := blindEffCoeff_pos m hu1 hα1 hR_pos
  have hc_eff_le : c_eff ≤ c_drop := blindEffCoeff_le_dropToMiss m hu1 hα1 hR_pos
  have hc_eff_le1 : c_eff ≤ 1 := hc_eff_le.trans (by linarith)
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hcap0_abs : |d.captureAt f 0| ≤ t0 := by
    have h0 : d.captureAt f 0 = d.timeOf f m.sender f.captureStart := by
      unfold Draw.captureAt; rw [Nat.cast_zero, zero_div, hd.deviceTime_zero]
    have h1 : |d.captureAt f 0| ≤ capBlock0Max m f := by
      rw [h0]
      have h2 := hd.abs_timeOf_le (hoff m.sender) f.captureStart
      unfold capBlock0Max
      have h3 : 0 ≤ Real.exp m.clockTolerance
          * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
      linarith
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hout0_abs : |d.outAt f r 0| ≤ t0 :=
    (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  have hwith_m : Measurable fun b : ℕ → Bool => d.withDrops s h b :=
    (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
  set StallB : Set (ℕ → Bool) := (fun b => d.withDrops s h b) ⁻¹' SpeakerStallSet S r
  have hStall_m : MeasurableSet StallB :=
    (measurableSet_speakerStallSet hSm r).preimage hwith_m
  -- Deterministic frame window `[N₀, N₁)` depending ONLY on `d`:
  set N₀ := Nat.find (hd.capture_unbounded (d.outAt f r 0 + Δ₀))
  set N₁ := Nat.find (hd.capture_unbounded (d.outAt f r K))
  have hN₀_ge0 : d.outAt f r 0 + Δ₀ ≤ d.captureAt f N₀ :=
    Nat.find_spec (hd.capture_unbounded (d.outAt f r 0 + Δ₀))
  have hN₀_gt : d.outAt f r 0 < d.captureAt f N₀ + δ_fwd := by linarith
  have hN₁_geK : d.outAt f r K ≤ d.captureAt f N₁ :=
    Nat.find_spec (hd.capture_unbounded (d.outAt f r K))
  have hK_le_N₁ : d.outAt f r K ≤ d.captureAt f N₁ + δ_fwd := by linarith
  have hout0_lt_J : d.outAt f r 0 < (J : ℝ) * ℓ + f.roundTrip s h := by
    linarith [le_abs_self (d.outAt f r 0), f.roundTrip_pos s h]
  have hK_ub : d.outAt f r K < (J : ℝ) * ℓ + f.roundTrip s h + Δ₀ :=
    (outSampleFromM_bounds hd r hout0_lt_J).2.2.2
  have hcap_N₁_ub : d.captureAt f N₁ ≤ d.outAt f r K + Δ₀ := by
    cases hN1 : Nat.find (hd.capture_unbounded (d.outAt f r K)) with
    | zero =>
      dsimp only [N₁]; rw [hN1]
      have h1 : d.captureAt f 0 ≤ t0 := (le_abs_self _).trans hcap0_abs
      have h2 : (J : ℝ) * ℓ + f.roundTrip s h ≤ d.outAt f r K :=
        le_outAt_outSampleFromM hd r _
      linarith [f.roundTrip_pos s h]
    | succ m1 =>
      dsimp only [N₁]; rw [hN1]
      have hmin : ¬ (d.outAt f r K ≤ d.captureAt f m1) :=
        Nat.find_min (hd.capture_unbounded (d.outAt f r K)) (by rw [hN1]; omega)
      have hstep := (hd.captureAt_succ_sub_bounds m1).2
      linarith
  have hcap_N₀_ub : d.captureAt f N₀
    ≤ d.outAt f r 0 + 2 * Δ₀ + max (d.captureAt f 0 - d.outAt f r 0) 0 := by
    cases hN0 : Nat.find (hd.capture_unbounded (d.outAt f r 0 + Δ₀)) with
    | zero =>
      dsimp only [N₀]; rw [hN0]
      have hmx : d.captureAt f 0 - d.outAt f r 0 ≤ max (d.captureAt f 0 - d.outAt f r 0) 0 :=
        le_max_left _ _
      linarith
    | succ m0 =>
      dsimp only [N₀]; rw [hN0]
      have hmin : ¬ (d.outAt f r 0 + Δ₀ ≤ d.captureAt f m0) :=
        Nat.find_min (hd.capture_unbounded (d.outAt f r 0 + Δ₀)) (by rw [hN0]; omega)
      have hstep := (hd.captureAt_succ_sub_bounds m0).2
      have hmx : 0 ≤ max (d.captureAt f 0 - d.outAt f r 0) 0 := le_max_right _ _
      linarith
  have hN₀_le_N₁ : N₀ ≤ N₁ := by
    by_contra hgt
    have hmin : ¬ (d.outAt f r 0 + Δ₀ ≤ d.captureAt f N₁) :=
      Nat.find_min (hd.capture_unbounded (d.outAt f r 0 + Δ₀)) (not_le.mp hgt)
    have h2 : (J : ℝ) * ℓ + f.roundTrip s h ≤ d.outAt f r K := le_outAt_outSampleFromM hd r _
    have h5 : d.outAt f r 0 ≤ t0 := (le_abs_self _).trans hout0_abs
    linarith [f.roundTrip_pos s h]
  have hcap_span_le_T : d.captureAt f N₁ - d.captureAt f N₀ ≤ T + t0 := by
    have h1 : -t0 ≤ d.outAt f r 0 := by linarith [neg_le_abs (d.outAt f r 0)]
    have htot0 : 0 ≤ f.totalRoundTrip s h := hδ_pos.le.trans hδ_le_tot
    linarith
  have hcap_span_Bceil : d.captureAt f N₁ + R_cyc - d.captureAt f N₀ ≤ (B_ceil : ℝ) := by
    have h1 : -t0 ≤ d.outAt f r 0 := by linarith [neg_le_abs (d.outAt f r 0)]
    have h2 : (J : ℝ) * ℓ + f.roundTrip s h + f.totalRoundTrip s h + 2 * Δ₀ + t0 ≤ (B_ceil : ℝ) :=
      Nat.le_ceil _
    linarith
  have hK_le_Kblind : K ≤ K_blind := by
    have h1 : outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip s h)
        ≤ outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip s h + 2 * f.totalRoundTrip s h
          + Δ₀) := by
      by_contra hgt
      have ha := outAt_lt_of_lt_outSampleFromM hd r ((J : ℝ) * ℓ + f.roundTrip s h) (not_le.mp hgt)
      have hb := le_outAt_outSampleFromM hd r
        ((J : ℝ) * ℓ + f.roundTrip s h + 2 * f.totalRoundTrip s h + Δ₀)
      have htot0 : 0 ≤ f.totalRoundTrip s h := hδ_pos.le.trans hδ_le_tot
      linarith
    exact h1.trans (Nat.le_succ _)
  have hK_blind_covers : ∀ n ∈ Finset.Ico N₀ N₁,
      outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) ≤ K_blind := by
    intro n hn
    have hn_lt : n < N₁ := (Finset.mem_Ico.mp hn).2
    have hcn_le : d.captureAt f n ≤ d.outAt f r K :=
      (not_le.mp (Nat.find_min (hd.capture_unbounded (d.outAt f r K)) hn_lt)).le
    have hord : outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc)
        ≤ outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip s h + 2 * f.totalRoundTrip s h
          + Δ₀) := by
      by_contra hgt
      have ha := outAt_lt_of_lt_outSampleFromM hd r (d.captureAt f n + δ_fwd
        + R_cyc) (not_le.mp hgt)
      have hb := le_outAt_outSampleFromM hd r
        ((J : ℝ) * ℓ + f.roundTrip s h + 2 * f.totalRoundTrip s h + Δ₀)
      linarith
    exact hord.trans (Nat.le_succ _)
  -- Apply `blindFiber_frame_expectation_le` to EVERY `n ∈ Finset.Ico N₀ N₁`!
  let k_pre : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd) - 1
  let k_end : ℕ → ℕ := fun n => outSampleFromM m f d r (d.captureAt f n + δ_fwd + R_cyc) - 1
  let GoodPre_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | d.withDrops s h b ∈ S r (k_pre n)
      ∧ bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr}
  let Untouched_b : ℕ → Set (ℕ → Bool) := fun n =>
    {b | ∀ j < k_end n + 1, d.withDrops s h b ∈ S r j → 1 ≤ |G r j (d.withDrops s h b) - (n : ℝ)|}
  have hGP_m : ∀ n, MeasurableSet (GoodPre_b n) := fun n => by
    have heq : GoodPre_b n = (fun b => d.withDrops s h b) ⁻¹' S r (k_pre n)
        ∩ {b | bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) < B_thr} := rfl
    rw [heq]
    refine ((hSm r (k_pre n)).preimage hwith_m).inter ?_
    have hbm : Measurable fun b : ℕ → Bool =>
        bufAtM m f d r (k_pre n) (G r (k_pre n) (d.withDrops s h b)) := by
      unfold bufAtM
      have hcap : Measurable fun b : ℕ → Bool =>
          d.captureAtM f ⌊G r (k_pre n) (d.withDrops s h b)⌋₊ :=
        (Measurable.of_discrete (f := fun k : ℕ => d.captureAtM f k)).comp
          (Nat.measurable_floor.comp ((hGm r (k_pre n)).comp hwith_m))
      exact ((measurable_const.sub hcap).sub measurable_const).max measurable_const
    exact measurableSet_lt hbm measurable_const
  let GoodPre_time : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    ∑ n ∈ Finset.Ico N₀ N₁,
      if b ∈ GoodPre_b n then ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) else 0
  let BlindMiss_card : (ℕ → Bool) → ℝ≥0∞ := fun b =>
    (((Finset.Ico N₀ N₁).filter fun n => b ∈ GoodPre_b n ∧ b ∈ Untouched_b n).card : ℝ≥0∞)
  have hGP_time_sum : ENNReal.ofReal A * ∫⁻ b in StallBᶜ, GoodPre_time b ∂μb
      ≤ ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) * μb StallB
        + ENNReal.ofReal Δ₀ * ∫⁻ b in StallBᶜ, BlindMiss_card b ∂μb
        + ENNReal.ofReal (d_sub * Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ)) :=
    blindFiber_goodPre_sum_le hex hd σ lookahead hframes hSm hGm hr (k₀ := k₀) (B_thr := B_thr)
      hNbm hNb0 (fun b hb => ⟨(hNb_ok b hb).1, (hNb_ok b hb).2.2⟩) hN₀_gt hN₀_le_N₁ hcap_span_Bceil
  -- Pointwise a.e. bound on `StallBᶜ`: relate `lowBufTimeSG` to `GoodPre_time`, and
  -- `BlindMiss_card`
  -- to `min (missedBefore (K_blind + 1)) (blindMissedCap m T t0)` + `firstFramesSG`!
  let missCap : Draw H R → ℝ≥0∞ := fun d' =>
    min (missedSumSG S G r K_b_fn d') (ENNReal.ofReal (blindMissedCap m T t0))
  have hT_add_nn : 0 ≤ T + t0 := by
    have htot0 : 0 ≤ f.totalRoundTrip s h := hδ_pos.le.trans hδ_le_tot
    linarith [f.roundTrip_pos s h]
  have hlow_cap : ∀ b, ENNReal.ofReal A * lowBufTimeSG m f u α S G r K_r (d.withDrops s h b)
      ≤ ENNReal.ofReal (T + t0) := fun b => by
    have hA_le1 : ENNReal.ofReal A ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hA1
    have hlow_le : lowBufTimeSG m f u α S G r K_r (d.withDrops s h b)
      ≤ ENNReal.ofReal (T + t0) := by
      rw [lowBufTimeSG_eq_finset (hd.withDrops s h b) u α S G r K_r]
      calc ∑ k ∈ Finset.range K, _
          ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k) :=
            Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact zero_le]
        _ = ENNReal.ofReal (∑ k ∈ Finset.range K, (d.outAt f r (k + 1) - d.outAt f r k)) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ =>
              hp₀.le.trans (hd.outAt_succ_sub_bounds r k).1).symm
        _ = ENNReal.ofReal (d.outAt f r K - d.outAt f r 0) := by
            rw [Finset.sum_range_sub (d.outAt f r) K]
        _ ≤ ENNReal.ofReal (T + t0) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : -t0 ≤ d.outAt f r 0 := by linarith [neg_le_abs (d.outAt f r 0)]
            have htot0 : 0 ≤ f.totalRoundTrip s h := hδ_pos.le.trans hδ_le_tot
            linarith
    exact (mul_le_mul' hA_le1 hlow_le).trans_eq (one_mul _)
  have hlow_compl : ENNReal.ofReal A
        * ∫⁻ b in StallBᶜ, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
      ≤ ENNReal.ofReal A * ∫⁻ b in StallBᶜ, GoodPre_time b ∂μb
        + ENNReal.ofReal ((M_gap : ℝ) * Δ₀ * (2 * (2 + 1 / (1 - u))))
            * ∫⁻ b in StallBᶜ, missCap (d.withDrops s h b) ∂μb
        + ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀) :=
    blindFiber_low_compl_bound hex hd hs σ lookahead hSm hGm hu1 hA1 hNb0
      (fun b hb => ⟨(hNb_ok b hb).1, (hNb_ok b hb).2.1⟩)
      hT_add_nn ht0_nn hcap0_abs hout0_abs hN₀_gt hK_le_N₁ hcap_N₀_ub hK_le_Kblind hlow_cap
  -- Bound `ENNReal.ofReal Δ₀ * ∫⁻ b in StallBᶜ, BlindMiss_card b ∂μb`:
  have hmiss_compl : ENNReal.ofReal Δ₀ * ∫⁻ b in StallBᶜ, BlindMiss_card b ∂μb
      ≤ ENNReal.ofReal (Δ₀ / c_drop) * ∫⁻ b in StallBᶜ, missCap (d.withDrops s h b) ∂μb
        + ∫⁻ b in StallBᶜ,
          min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r (d.withDrops s h b) + 2))
            (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) ∂μb :=
    blindFiber_miss_compl_bound hex hd σ lookahead hSm hGm hu0 hu1 hα1 hNb0
      (fun b hb => ⟨(hNb_ok b hb).1, (hNb_ok b hb).2.1⟩)
      hT_add_nn hcap_span_le_T hN₀_gt hN₀_le_N₁ hK_blind_covers
  -- Bound on `StallB`: `A * lowBufTimeSG + (t_{N₁} - t_{N₀}) ≤ 2 * (T + t0) ≤ 2 * Δ₀ * missCap + Δ₀
  -- * stallSlack`!
  have hstall_bound : ENNReal.ofReal A
          * ∫⁻ b in StallB, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
        + ENNReal.ofReal (d.captureAt f N₁ - d.captureAt f N₀) * μb StallB
      ≤ ENNReal.ofReal (2 * Δ₀)
          * ∫⁻ b in StallB, missCap (d.withDrops s h b) ∂μb
        + ENNReal.ofReal Δ₀ * ∫⁻ b in StallB,
            (if d.withDrops s h b ∈ SpeakerStallSet S r then
              ENNReal.ofReal (max (2 * (T + t0) / Δ₀
                - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb :=
    blindFiber_stall_bound hSm hGm hT_add_nn hcap_span_le_T hlow_cap
  -- Combine `StallB` and `StallBᶜ` via `blindFiber_combine_stall_and_compl`, then scale by `c_eff /
  -- Δ₀`!
  have hcomb_unscaled : ENNReal.ofReal A
        * ∫⁻ b, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
      ≤ ENNReal.ofReal (Δ₀ / c_eff)
          * ∫⁻ b, missCap (d.withDrops s h b) ∂μb
        + ENNReal.ofReal (d_sub * Δ₀ * (B_ceil : ℝ) * (m.frames : ℝ))
        + ENNReal.ofReal (Δ₀ / c_eff)
          * ∫⁻ b, blindSlackSG m f ℓ S G r J T t0 (d.withDrops s h b) ∂μb := by
    have hsplit_low : ∫⁻ b, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb
        = (∫⁻ b in StallB, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb)
          + (∫⁻ b in StallBᶜ, lowBufTimeSG m f u α S G r K_r (d.withDrops s h b) ∂μb) := by
      rw [← lintegral_add_compl _ hStall_m]
    have hsplit_miss : ∫⁻ b, missCap (d.withDrops s h b) ∂μb
        = (∫⁻ b in StallB, missCap (d.withDrops s h b) ∂μb)
          + (∫⁻ b in StallBᶜ, missCap (d.withDrops s h b) ∂μb) := by
      rw [← lintegral_add_compl _ hStall_m]
    have hceff_eq : 1 / c_eff = 1 / c_drop + (M_gap : ℝ) * (2 * (2 + 1 / (1 - u))) := by
      dsimp only [c_eff, blindEffCoeff, c_drop, M_gap]
      rw [one_div, one_div, inv_inv]
    have hslack_int :
        (∫⁻ b in StallBᶜ,
          min (ENNReal.ofReal (Δ₀ / c_drop) * (firstFramesSG S G r (d.withDrops s h b) + 2))
            (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * (T + t0) + Δ₀)) ∂μb)
          + ENNReal.ofReal Δ₀ * ∫⁻ b in StallB,
              (if d.withDrops s h b ∈ SpeakerStallSet S r then
                ENNReal.ofReal (max (2 * (T + t0) / Δ₀
                  - 2 * (missedSumSG S G r K_b_fn (d.withDrops s h b)).toReal) 0) else 0) ∂μb
          + ENNReal.ofReal (2 * t0 + f.totalRoundTrip s h + (2 * (M_gap : ℝ) + 3) * Δ₀)
        ≤ ENNReal.ofReal (Δ₀ / c_eff)
            * ∫⁻ b, blindSlackSG m f ℓ S G r J T t0 (d.withDrops s h b) ∂μb :=
      blindFiber_slack_bound hd hs hSm hGm hu0 hu1 hα1 hT_add_nn ht0_nn
    rw [hsplit_low, hsplit_miss]
    exact blindFiber_combine_stall_and_compl hΔ₀ hc_drop_pos hc_eff_pos hu1 (Nat.cast_nonneg _)
      hceff_eq (by linarith) hGP_time_sum hlow_compl hmiss_compl hstall_bound hslack_int
  -- Multiply `hcomb_unscaled` by `ENNReal.ofReal (c_eff / Δ₀)`!
  have hceff_div_nn : 0 ≤ c_eff / Δ₀ := div_nonneg hc_eff_pos.le hΔ₀.le
  have hmul := mul_le_mul_right hcomb_unscaled (ENNReal.ofReal (c_eff / Δ₀))
  have hcan1 : ENNReal.ofReal (c_eff / Δ₀) * ENNReal.ofReal A
      = ENNReal.ofReal (c_eff * ρ_lo * A) := by
    rw [← ENNReal.ofReal_mul hceff_div_nn]
    congr 1; dsimp only [Δ₀, ρ_lo]
    have hexp : (Real.exp m.clockTolerance)⁻¹ = Real.exp (-m.clockTolerance) :=
      (Real.exp_neg _).symm
    rw [div_div_eq_mul_div, div_eq_mul_inv, hexp]; ring
  have hcan2 : ENNReal.ofReal (c_eff / Δ₀) * ENNReal.ofReal (Δ₀ / c_eff) = 1 := by
    rw [← ENNReal.ofReal_mul hceff_div_nn,
      show (c_eff / Δ₀) * (Δ₀ / c_eff) = 1 by field_simp [hΔ₀.ne', hc_eff_pos.ne'],
      ENNReal.ofReal_one]
  have hcan3 : ENNReal.ofReal (c_eff / Δ₀) * ENNReal.ofReal (d_sub * Δ₀ * (B_ceil : ℝ)
    * (m.frames : ℝ))
      = ENNReal.ofReal (c_eff * d_sub * (B_ceil : ℝ) * (m.frames : ℝ)) := by
    rw [← ENNReal.ofReal_mul hceff_div_nn]
    congr 1; field_simp [hΔ₀.ne']
  rw [mul_add (ENNReal.ofReal (c_eff / Δ₀)), mul_add (ENNReal.ofReal (c_eff / Δ₀)),
    ← mul_assoc (ENNReal.ofReal (c_eff / Δ₀)),
    ← mul_assoc (ENNReal.ofReal (c_eff / Δ₀)),
    ← mul_assoc (ENNReal.ofReal (c_eff / Δ₀)),
    hcan1, hcan2, one_mul, one_mul, hcan3] at hmul
  exact hmul

/-- Extended `exists_measurableSG_of_compared` also providing `WithinBudget` outside the same
single measurable null set `N`. -/
theorem exists_measurableSG_budget_of_compared [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (N : Set (Draw H R)),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧ MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
        (∀ r k, τ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
          ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
          ∧ τ.WithinBudget (drawWorld m f hex d hd) lookahead m.messages m.frames
          ∧ (∀ r : Fin R, Tame (d.outage m.sender (m.host r)))
          ∧ (∀ h : H, |d.offset h| ≤ f.offsetRange) := by
  obtain ⟨S, G, N₁, hSm, hGm, hN₁m, hN₁0, hN₁ok⟩ := exists_measurableSG_of_compared hτ hex
  obtain ⟨_, N₂, _, hN₂m, hN₂0, _, hN₂ok⟩ := exists_measurableNull_of_compared hτ hex
  refine ⟨S, G, N₁ ∪ N₂, hSm, hGm, hN₁m.union hN₂m, ?_, ?_⟩
  · intro Ω _ P D hD
    have hpre : D ⁻¹' (N₁ ∪ N₂) = D ⁻¹' N₁ ∪ D ⁻¹' N₂ := rfl
    rw [hpre]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hN₁0 Ω P D hD, hN₂0 Ω P D hD,
      add_zero]))
      zero_le
  · intro d hd hs hnot
    have h1 := hN₁ok d hd hs (fun h => hnot (Or.inl h))
    have h2 := hN₂ok d hd hs (fun h => hnot (Or.inr h))
    exact ⟨h1.1, h1.2.1, h2.2.2, h1.2.2.1, h1.2.2.2⟩

/-- **Global `P`-expectation causal 1-RTT blind-loss bound** (integrating
`blindFiber_horizon_expectation_le` over `P` via `Prior.map_withDrops`):
valid for ANY measurable split-dependent weight `w_b : (Edge H → ℝ) → ℝ` with `0 ≤ w_b s`! -/
theorem lintegral_lowBufTimeSG_le [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ τ.WithinBudget (drawWorld m f hex d hd) lookahead m.messages m.frames
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    {r : Fin R} (hr : m.host r ≠ m.sender) {α ℓ T : ℝ} {J k₀ : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α < 1) (hℓ : 0 < ℓ)
    {w_b : (Edge H → ℝ) → ℝ} (hwbm : Measurable w_b) (hwb0 : ∀ s, 0 ≤ w_b s)
    (hJ_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ)
    (hJT : (J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + 2 * f.totalRoundTrip m.sender (m.host r) + 4 * (Real.exp m.clockTolerance / m.rate) < T) :
    let s := m.sender
    let h := m.host r
    let p := f.lossProbability s h
    let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
    let A : ℝ := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
    let d_sub : ℝ := p ^ k₀ * (1 - p)
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let B_ceil : ℕ := ⌈(J : ℝ) * ℓ + f.roundTrip s h + f.totalRoundTrip s h + 2 * Δ₀ + t0⌉₊
    let K_r : Draw H R → ℕ := fun d' =>
      outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
    ∫⁻ ω, ENNReal.ofReal (w_b (D ω).edgeSplits
          * blindEffCoeff m u α (minCycleRtt m f (D ω) s h) * ρ_lo * A)
        * lowBufTimeSG m f u α S G r K_r (D ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (w_b (D ω).edgeSplits)
            * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) (D ω))
                (ENNReal.ofReal (blindMissedCap m T t0)) ∂P
        + ∫⁻ ω, ENNReal.ofReal (w_b (D ω).edgeSplits
            * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
            * d_sub * (B_ceil : ℝ) * (m.frames : ℝ)) ∂P
        + ∫⁻ ω, ENNReal.ofReal (w_b (D ω).edgeSplits)
            * blindSlackSG m f ℓ S G r J T t0 (D ω) ∂P := by
  classical
  dsimp only
  set s := m.sender
  set h := m.host r
  set p := f.lossProbability s h
  set μb : Measure (ℕ → Bool) := dropSeqLaw p
  have hp0 : 0 ≤ p := f.lossProbability_nonneg s h
  have hp1 : p ≤ 1 := (f.lossProbability_lt_one s h).le
  have _ : IsProbabilityMeasure μb := dropSeqLaw_prob hp0 hp1
  have _ : IsProbabilityMeasure P := hD.prob
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set A : ℝ := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
  set d_sub : ℝ := p ^ k₀ * (1 - p)
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set B_ceil : ℕ := ⌈(J : ℝ) * ℓ + f.roundTrip s h + f.totalRoundTrip s h + 2 * Δ₀ + t0⌉₊
  let K_r : Draw H R → ℕ := fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
  let K_b_fn : Draw H R → ℕ := fun d' => blindMissCutoff m f ℓ r J d' + 1
  have hm := hD.aemeasurable
  have hmap := hD.map_withDrops s h
  -- Measurability of the integrands on `Draw H R`:
  have hwb_d : Measurable fun d : Draw H R => w_b d.edgeSplits := hwbm.comp measurable_edgeSplits
  have hceff_d : Measurable fun d : Draw H R => blindEffCoeff m u α (minCycleRtt m f d s h) :=
    (measurable_blindEffCoeff m u α).comp (measurable_minCycleRtt m f s h)
  have hlow_d : Measurable (lowBufTimeSG m f u α S G r K_r) :=
    measurable_lowBufTimeSG m f u α hSm hGm r (measurable_outSampleFromM f r measurable_const)
  have hmiss_d : Measurable fun d : Draw H R =>
      min (missedSumSG S G r K_b_fn d) (ENNReal.ofReal (blindMissedCap m T t0)) :=
    (measurable_missedSumSG hSm hGm r
      ((measurable_blindMissCutoff m f ℓ r J).add measurable_const)).min measurable_const
  have hslack_d : Measurable (blindSlackSG m f ℓ S G r J T t0) :=
    measurable_blindSlackSG m f ℓ hSm hGm r J T t0
  let fL : Draw H R → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (w_b d.edgeSplits * blindEffCoeff m u α (minCycleRtt m f d s h) * ρ_lo * A)
      * lowBufTimeSG m f u α S G r K_r d
  let fM : Draw H R → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (w_b d.edgeSplits)
      * min (missedSumSG S G r K_b_fn d) (ENNReal.ofReal (blindMissedCap m T t0))
  let fS : Draw H R → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (w_b d.edgeSplits) * blindSlackSG m f ℓ S G r J T t0 d
  have hfL_m : Measurable fL :=
    (ENNReal.measurable_ofReal.comp
      (((hwb_d.mul hceff_d).mul measurable_const).mul measurable_const)).mul hlow_d
  have hfM_m : Measurable fM := (ENNReal.measurable_ofReal.comp hwb_d).mul hmiss_d
  have hfS_m : Measurable fS := (ENNReal.measurable_ofReal.comp hwb_d).mul hslack_d
  -- Rewrite `∫⁻ ω, g (D ω) ∂P = ∫⁻ ω, ∫⁻ b, g ((D ω).withDrops s h b) ∂μb ∂P` via
  -- `Prior.map_withDrops`!
  have hrep : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g →
      ∫⁻ ω, g (D ω) ∂P = ∫⁻ ω, ∫⁻ b, g ((D ω).withDrops s h b) ∂μb ∂P := fun {g} hg => by
    have hm_prod : AEMeasurable (fun x : Ω × (ℕ → Bool) => (D x.1).withDrops s h x.2) (P.prod μb) :=
      (measurable_withDrops s h).comp_aemeasurable
        ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          measurable_snd.aemeasurable)
    calc ∫⁻ ω, g (D ω) ∂P
        = ∫⁻ d, g d ∂(P.map D) := (lintegral_map' hg.aemeasurable hm).symm
      _ = ∫⁻ d, g d ∂((P.prod μb).map (fun x : Ω × (ℕ → Bool) => (D x.1).withDrops s h x.2)) := by
            rw [hmap]
      _ = ∫⁻ x, g ((D x.1).withDrops s h x.2) ∂(P.prod μb) :=
            lintegral_map' hg.aemeasurable hm_prod
      _ = ∫⁻ ω, ∫⁻ b, g ((D ω).withDrops s h b) ∂μb ∂P :=
            lintegral_prod (fun x : Ω × (ℕ → Bool) => g ((D x.1).withDrops s h x.2))
              (hg.comp_aemeasurable hm_prod)
  -- Transport `N` onto `P.prod μb`: for `P`-a.e. `ω`, `μb {b | (D ω).withDrops s h b ∈ N} = 0`!
  have hN_zero_prod : ∫⁻ ω, ∫⁻ b, N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).withDrops s h b) ∂μb ∂P
    = 0 := by
    have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hNm
    rw [← hrep hind_m]
    calc ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P
        = ∫⁻ d, N.indicator (fun _ => (1 : ℝ≥0∞)) d ∂(P.map D) :=
            (lintegral_map' hind_m.aemeasurable hm).symm
      _ = ∫⁻ d, N.indicator 1 d ∂(P.map D) := rfl
      _ = (P.map D) N := lintegral_indicator_one hNm
      _ = P (D ⁻¹' N) := Measure.map_apply_of_aemeasurable hm hNm
      _ = 0 := hN0
  have hae_Nb : ∀ᵐ ω ∂P, μb {b : ℕ → Bool | (D ω).withDrops s h b ∈ N} = 0 := by
    have h1 : ∀ᵐ ω ∂P, ∫⁻ b, N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).withDrops s h b) ∂μb = 0 := by
      have hm_inner : AEMeasurable
          (fun ω => ∫⁻ b, N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).withDrops s h b) ∂μb) P := by
        have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
          measurable_const.indicator hNm
        exact (hind_m.comp (measurable_withDrops s h)).lintegral_prod_right'.comp_aemeasurable hm
      exact (lintegral_eq_zero_iff' hm_inner).mp hN_zero_prod
    refine h1.mono fun ω hω => ?_
    have hwith_ω : Measurable fun b : ℕ → Bool => (D ω).withDrops s h b :=
      (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
    have hset_m : MeasurableSet {b : ℕ → Bool | (D ω).withDrops s h b ∈ N} := hNm.preimage hwith_ω
    have hrew : ∫⁻ b, N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).withDrops s h b) ∂μb
        = ∫⁻ b, ({b : ℕ → Bool | (D ω).withDrops s h b ∈ N}).indicator 1 b ∂μb := by
      refine lintegral_congr fun b => ?_
      by_cases hb : (D ω).withDrops s h b ∈ N <;> simp [hb]
    rw [hrew, lintegral_indicator_one hset_m] at hω
    exact hω
  have hae_notN : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]
    have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0
  -- Pointwise a.e. fiber inequality in `ω`:
  have hfiber_ae : ∀ᵐ ω ∂P,
      ∫⁻ b, fL ((D ω).withDrops s h b) ∂μb
        ≤ (∫⁻ b, fM ((D ω).withDrops s h b) ∂μb)
          + ENNReal.ofReal (w_b (D ω).edgeSplits
              * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
              * d_sub * (B_ceil : ℝ) * (m.frames : ℝ))
          + (∫⁻ b, fS ((D ω).withDrops s h b) ∂μb) := by
    filter_upwards [hD.ae_regular, hae_notN, hae_Nb] with ω hd hnotN hNb0_ω
    have hs := hD.shaped ω
    have hoff := (hNok (D ω) hd hs hnotN).2.2.2.2
    have hwith_ω : Measurable fun b : ℕ → Bool => (D ω).withDrops s h b :=
      (measurable_withDrops s h).comp (measurable_const.prodMk measurable_id)
    set N_b := {b : ℕ → Bool | (D ω).withDrops s h b ∈ N}
    have hNbm : MeasurableSet N_b := hNm.preimage hwith_ω
    have hfib := blindFiber_horizon_expectation_le hex hR hd hs τ lookahead hτ.carriesFrames
      hSm hGm hr (k₀ := k₀) hu0 hu1 hα1 hℓ hNbm hNb0_ω
      (fun b hb =>
        let hok := hNok ((D ω).withDrops s h b) (hd.withDrops s h b) (hs.withDrops s h b) hb
        ⟨hok.1, hok.2.1, hok.2.2.1⟩)
      hoff hJ_lo hJT
    -- Multiply `hfib` by `ENNReal.ofReal (w_b (D ω).edgeSplits)` (constant on the drop fiber!).
    have hmul := mul_le_mul_right hfib (ENNReal.ofReal (w_b (D ω).edgeSplits))
    have hwb_nn : 0 ≤ w_b (D ω).edgeSplits := hwb0 _
    have hR_pos : 0 < minCycleRtt m f (D ω) s h := minCycleRtt_pos hd s h
    have hc_pos : 0 < blindEffCoeff m u α (minCycleRtt m f (D ω) s h) :=
      blindEffCoeff_pos m hu1 hα1 hR_pos
    have hA_nn : 0 ≤ A := by
      have : 0 ≤ p ^ k₀ := pow_nonneg hp0 k₀
      have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    have hd_nn : 0 ≤ d_sub := mul_nonneg (pow_nonneg hp0 k₀) (sub_nonneg.mpr hp1)
    have hsplit_eq : ∀ b, ((D ω).withDrops s h b).edgeSplits = (D ω).edgeSplits := fun _ => rfl
    have hrc_eq : ∀ b, minCycleRtt m f ((D ω).withDrops s h b) s h = minCycleRtt m f (D ω) s h :=
      fun _ => rfl
    have hlhs_rew : ∫⁻ b, fL ((D ω).withDrops s h b) ∂μb
        = ENNReal.ofReal (w_b (D ω).edgeSplits)
            * (ENNReal.ofReal (blindEffCoeff m u α (minCycleRtt m f (D ω) s h) * ρ_lo * A)
                * ∫⁻ b, lowBufTimeSG m f u α S G r K_r ((D ω).withDrops s h b) ∂μb) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hwb_nn,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun b => ?_
      dsimp only [fL]; rw [hsplit_eq b, hrc_eq b]; congr 2; ring
    have hr1_rew : ∫⁻ b, fM ((D ω).withDrops s h b) ∂μb
        = ENNReal.ofReal (w_b (D ω).edgeSplits)
            * ∫⁻ b, min (missedSumSG S G r K_b_fn ((D ω).withDrops s h b))
                (ENNReal.ofReal (blindMissedCap m T t0)) ∂μb := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun b => by dsimp only [fM]; rw [hsplit_eq b]
    have hr3_rew : ∫⁻ b, fS ((D ω).withDrops s h b) ∂μb
        = ENNReal.ofReal (w_b (D ω).edgeSplits)
            * ∫⁻ b, blindSlackSG m f ℓ S G r J T t0 ((D ω).withDrops s h b) ∂μb := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun b => by dsimp only [fS]; rw [hsplit_eq b]
    have hr2_rew : ENNReal.ofReal (w_b (D ω).edgeSplits)
          * ENNReal.ofReal (blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
              * d_sub * (B_ceil : ℝ) * (m.frames : ℝ))
        = ENNReal.ofReal (w_b (D ω).edgeSplits
            * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
            * d_sub * (B_ceil : ℝ) * (m.frames : ℝ)) := by
      rw [← ENNReal.ofReal_mul hwb_nn]; congr 1; ring
    rw [hlhs_rew, hr1_rew, hr3_rew, ← hr2_rew, ← mul_add, ← mul_add]
    exact hmul
  -- Integrate `hfiber_ae` over `P` and apply `hrep` to `fL, fM, fS`!
  have h1_aem : AEMeasurable (fun ω => ∫⁻ b, fM ((D ω).withDrops s h b) ∂μb) P :=
    (hfM_m.comp (measurable_withDrops s h)).lintegral_prod_right'.comp_aemeasurable hm
  have h2_aem : AEMeasurable (fun ω => ENNReal.ofReal (w_b (D ω).edgeSplits
      * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
      * d_sub * (B_ceil : ℝ) * (m.frames : ℝ))) P :=
    (ENNReal.measurable_ofReal.comp
      ((((hwb_d.mul hceff_d).mul measurable_const).mul measurable_const).mul
        measurable_const)).comp_aemeasurable hm
  calc ∫⁻ ω, fL (D ω) ∂P
      = ∫⁻ ω, ∫⁻ b, fL ((D ω).withDrops s h b) ∂μb ∂P := hrep hfL_m
    _ ≤ ∫⁻ ω, ((∫⁻ b, fM ((D ω).withDrops s h b) ∂μb)
          + ENNReal.ofReal (w_b (D ω).edgeSplits
              * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
              * d_sub * (B_ceil : ℝ) * (m.frames : ℝ))
          + (∫⁻ b, fS ((D ω).withDrops s h b) ∂μb)) ∂P := lintegral_mono_ae hfiber_ae
    _ = (∫⁻ ω, ∫⁻ b, fM ((D ω).withDrops s h b) ∂μb ∂P)
          + (∫⁻ ω, ENNReal.ofReal (w_b (D ω).edgeSplits
              * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
              * d_sub * (B_ceil : ℝ) * (m.frames : ℝ)) ∂P)
          + (∫⁻ ω, ∫⁻ b, fS ((D ω).withDrops s h b) ∂μb ∂P) := by
        have hadd1 := lintegral_add_left' (μ := P)
          (f := fun ω => (∫⁻ b, fM ((D ω).withDrops s h b) ∂μb)
            + ENNReal.ofReal (w_b (D ω).edgeSplits
                * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
                * d_sub * (B_ceil : ℝ) * (m.frames : ℝ)))
          (h1_aem.add h2_aem)
          (fun ω => ∫⁻ b, fS ((D ω).withDrops s h b) ∂μb)
        have hadd2 := lintegral_add_left' (μ := P)
          (f := fun ω => ∫⁻ b, fM ((D ω).withDrops s h b) ∂μb) h1_aem
          (fun ω => ENNReal.ofReal (w_b (D ω).edgeSplits
              * blindEffCoeff m u α (minCycleRtt m f (D ω) s h)
              * d_sub * (B_ceil : ℝ) * (m.frames : ℝ)))
        exact hadd1.trans (congrArg (· + _) hadd2)
    _ = _ := by rw [← hrep hfM_m, ← hrep hfS_m]


end Unisono.Spec.StreamingWorld
