/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ForwardWaitRate

/-!
# Long-run costs of forward delivery lags in every stable regime

`ForwardWaitRate` bounds the long-run cost of the forward waits to quiet slots through a slowed
queue, which needs `P (quiet cell) > δ + E (A - 1)⁺`. Here the backward age `B` and the cell
backlog `Z` are tracked together through the potential `V = exp (α (B + c Z))`
(`cellPotential`). On a busy cell (`Z ≥ 1`) it is multiplied by `exp (α (1 - c + c A))`, which
has mean below `1` for small `α` once `c > 1 / (1 - E A)`; on an idle cell it drops to `1` when
the cell is quiet and is multiplied by `exp (α (1 + c (A - 1)))` otherwise, which has mean below
`1` for small `α` once quiet cells have positive probability.

* `ae_limsup_avg_le_of_linear_drift`: a nonnegative `V` with `V (k + 1) ≤ C₀ + ρ V k + D k`,
  `ρ < 1`, and square-integrable orthogonal `D k` has long-run average at most `C₀ / (1 - ρ)`
  almost surely.
* `SwitchedDrift.ae_limsup_avg_le`: the case `V (k + 1) ≤ max 1 (V k · G (S k) (ξ k))` with a
  switch `S k` known at step `k`, cell data `ξ k` independent of the past, and
  `∫ G s (ξ k) ≤ ρ < 1`, `∫ G s (ξ k)² ≤ ρ₂ < 1`.
* `FullCells.switchedDrift`, `ae_limsup_avg_exp_backwardAge_full_regime`,
  `ae_limsup_avg_forwardWait_quad_tail_full_regime`,
  `hasHybridRate_forwardWait_quad_tail_full_regime`: the potential satisfies the switched drift,
  and the forward waits to quiet slots have long-run cost at most
  `quadTailConst α 1 a b K / (1 - ρ)`.
* `forwardDeliveryLag_le_of_quiet_cell`, `refAgeFrameDomReal_le_of_quiet_cell`: when every quiet
  cell certifies a delivered block, the forward delivery lag is at most `W F + c₀ + e`, with `F`
  the forward wait of the cell counted for the block, `W` the longest cell, `c₀` the deadline of
  a certificate after the start of its cell, and `e` the most by which the cell counted for a
  block may start after the end of its capture.
* `streaming_hasHybridRate_refAgeFrameDom_badTailCost`: a `HasHybridRate` bound on the tail cost
  of the bad frames, with tails `max 0 (refAgeFrameDomReal + c_lat - L_cap)`, from the
  certificates of the quiet cells. Each block is counted for the cell after its own, so that the
  certificate of a cell can depend on that cell alone.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter Finset
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## Linear drift with orthogonal noise -/

section LinearDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Long-run average under a linear drift** (`ae_limsup_avg_le_of_linear_drift`): if `V ≥ 0`
and `V (k + 1) ≤ C₀ + ρ V k + D k` with `ρ < 1`, where the `D k` are square-integrable and
pairwise orthogonal with `∫ D k ^ 2 ≤ C₂`, then almost surely the long-run average of `V` is at
most `C₀ / (1 - ρ)`: `(1 - ρ) ∑_{k<N} V k ≤ C₀ N + V 0 + ∑_{k<N} D k`, and the averages of `D`
over the first `m²` terms tend to zero. -/
theorem ae_limsup_avg_le_of_linear_drift {V D : ℕ → Ω → ℝ} (hV : ∀ k ω, 0 ≤ V k ω)
    {C₀ ρ C₂ : ℝ} (hρ : ρ < 1) (hD : ∀ k, MemLp (D k) 2 μ)
    (hD2 : ∀ k, ∫ ω, D k ω ^ 2 ∂μ ≤ C₂) (horth : ∀ i j, i ≠ j → ∫ ω, D i ω * D j ω ∂μ = 0)
    (hstep : ∀ k ω, V (k + 1) ω ≤ C₀ + ρ * V k ω + D k ω) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal (V k ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal (C₀ / (1 - ρ)) := by
  filter_upwards [ae_tendsto_zero_avg_of_orthog_L2 hD hD2 horth] with ω hω
  have key : ∀ N : ℕ, (1 - ρ) * ∑ k ∈ range N, V k ω + V N ω
      ≤ C₀ * N + V 0 ω + ∑ k ∈ range N, D k ω := by
    intro N
    induction N with
    | zero => simp only [range_zero, sum_empty, mul_zero, zero_add, Nat.cast_zero, add_zero,
        le_refl]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      push_cast
      linear_combination ih + hstep N ω
  have hinv : Tendsto (fun m : ℕ => 1 / ((m * m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun m => Nat.le_mul_self m) tendsto_id)
  have hb : Tendsto (fun m : ℕ => 1 / (1 - ρ) * (C₀ + 1 / ((m * m : ℕ) : ℝ) * V 0 ω
      + 1 / ((m * m : ℕ) : ℝ) * ∑ k ∈ range (m * m), D k ω)) atTop (𝓝 (C₀ / (1 - ρ))) := by
    have h := (tendsto_const_nhds (x := 1 / (1 - ρ))).mul
      (((tendsto_const_nhds (x := C₀)).add (hinv.mul_const (V 0 ω))).add hω)
    rw [zero_mul, add_zero, add_zero, one_div_mul_eq_div] at h
    exact h
  refine limsup_avg_le_of_sq_subseq _ (limsup_sq_avg_le_of_tendsto (fun n => hV n ω) hb
    fun m hm => ?_)
  have hM : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hm
  have hMne : ((m * m : ℕ) : ℝ) ≠ 0 := hM.ne'
  have hρne : 1 - ρ ≠ 0 := by linarith only [hρ]
  have hS : ∑ k ∈ range (m * m), V k ω
      ≤ (C₀ * ((m * m : ℕ) : ℝ) + V 0 ω + ∑ k ∈ range (m * m), D k ω) / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith only [hρ])]
    linarith only [key (m * m), hV (m * m) ω]
  calc 1 / ((m * m : ℕ) : ℝ) * ∑ k ∈ range (m * m), V k ω
      ≤ 1 / ((m * m : ℕ) : ℝ)
          * ((C₀ * ((m * m : ℕ) : ℝ) + V 0 ω + ∑ k ∈ range (m * m), D k ω) / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by field_simp

end LinearDrift

/-! ## Switched multiplicative drift -/

section SwitchedDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]

/-- **A switched multiplicative drift** (`SwitchedDrift`): `V ≥ 0` is known at step `k`, and
`V (k + 1) ≤ max 1 (V k · G (S k) (ξ k))` for a switch `S k` known at step `k` and cell data
`ξ k` known at step `k + 1` and independent of `𝓕 k`; each gain `G s ≥ 0` has
`∫ G s (ξ k) ≤ ρ < 1` and `∫ G s (ξ k) ^ 2 ≤ ρ₂ < 1`, and `∫ V 0 ^ 2 ≤ v₀`. -/
structure SwitchedDrift (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (V : ℕ → Ω → ℝ)
    (S : ℕ → Ω → Bool) (ξ : ℕ → Ω → β) (G : Bool → β → ℝ) (ρ ρ₂ v₀ : ℝ) : Prop where
  /-- What is known grows with `k`. -/
  mono : Monotone 𝓕
  /-- Every `𝓕 k` is coarser than the σ-algebra of `Ω`. -/
  le : ∀ k, 𝓕 k ≤ mΩ
  /-- `V k` is known at step `k`. -/
  measurable_V : ∀ k, Measurable[𝓕 k] (V k)
  /-- The switch `S k` is known at step `k`. -/
  measurable_S : ∀ k, Measurable[𝓕 k] (S k)
  /-- The cell data `ξ k` is known at step `k + 1`. -/
  measurable_ξ : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)
  /-- The cell data `ξ k` is independent of `𝓕 k`. -/
  indep : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (ξ k) inferInstance) μ
  /-- The gains are measurable. -/
  measurable_G : ∀ s, Measurable (G s)
  /-- `V` is nonnegative. -/
  nonneg_V : ∀ k ω, 0 ≤ V k ω
  /-- The gains are nonnegative. -/
  nonneg_G : ∀ s x, 0 ≤ G s x
  /-- `0 ≤ ρ`. -/
  rho_nonneg : 0 ≤ ρ
  /-- `ρ < 1`. -/
  rho_lt_one : ρ < 1
  /-- `0 ≤ ρ₂`. -/
  rho2_nonneg : 0 ≤ ρ₂
  /-- `ρ₂ < 1`. -/
  rho2_lt_one : ρ₂ < 1
  /-- `∫ G s (ξ k) ≤ ρ`. -/
  mgf : ∀ s k, ∫⁻ ω, ENNReal.ofReal (G s (ξ k ω)) ∂μ ≤ ENNReal.ofReal ρ
  /-- `∫ G s (ξ k) ^ 2 ≤ ρ₂`. -/
  mgf_two : ∀ s k, ∫⁻ ω, ENNReal.ofReal (G s (ξ k ω) ^ 2) ∂μ ≤ ENNReal.ofReal ρ₂
  /-- `∫ V 0 ^ 2 ≤ v₀`. -/
  init : ∫⁻ ω, ENNReal.ofReal (V 0 ω ^ 2) ∂μ ≤ ENNReal.ofReal v₀
  /-- One step. -/
  step : ∀ k ω, V (k + 1) ω ≤ max 1 (V k ω * G (S k ω) (ξ k ω))

/-- The part of `v` in regime `s`: `v` when the switch is `s`, else `0`. -/
def regimePart (S s : Bool) (v : ℝ) : ℝ := if S = s then v else 0

/-- `v g S = ∑_s (regime part of v) g s`. -/
theorem mul_eq_sum_regimePart (S : Bool) (v : ℝ) (g : Bool → ℝ) :
    v * g S = ∑ s : Bool, regimePart S s v * g s := by
  cases S <;> simp [regimePart]

/-- `(v g S)² = ∑_s (regime part of v)² (g s)²`, and the same for `v²`. -/
theorem sq_mul_eq_sum_regimePart (S : Bool) (v : ℝ) (g : Bool → ℝ) :
    (v * g S) ^ 2 = ∑ s : Bool, regimePart S s v ^ 2 * g s ^ 2 := by
  cases S <;> simp [regimePart, mul_pow]

/-- `v² = ∑_s (regime part of v)²`. -/
theorem sq_eq_sum_regimePart (S : Bool) (v : ℝ) : v ^ 2 = ∑ s : Bool, regimePart S s v ^ 2 := by
  cases S <;> simp [regimePart]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {𝓕 : ℕ → MeasurableSpace Ω}
  {V : ℕ → Ω → ℝ} {S : ℕ → Ω → Bool} {ξ : ℕ → Ω → β} {G : Bool → β → ℝ} {ρ ρ₂ v₀ : ℝ}

namespace SwitchedDrift

omit [IsProbabilityMeasure μ] in
/-- The regime parts of `V k` are known at step `k`. -/
theorem measurable_regimePart (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (s : Bool) (k : ℕ) :
    Measurable[𝓕 k] fun ω => regimePart (S k ω) s (V k ω) :=
  Measurable.ite ((h.measurable_S k) (measurableSet_singleton s)) (h.measurable_V k)
    measurable_const

omit [IsProbabilityMeasure μ] in
/-- A function known at step `k` is independent of the cell data `ξ k`. -/
theorem indepFun_of_measurable (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) {k : ℕ} {f : Ω → ℝ}
    (hf : Measurable[𝓕 k] f) : IndepFun f (ξ k) μ :=
  (IndepFun_iff_Indep f (ξ k) μ).2 (indep_of_indep_of_le_left (h.indep k) hf.comap_le)

/-- **Second moments of a switched drift** (`SwitchedDrift.lintegral_sq_le`):
`∫ V k ^ 2 ≤ max v₀ (1 / (1 - ρ₂))` for every `k`. -/
theorem lintegral_sq_le (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (V k ω ^ 2) ∂μ ≤ ENNReal.ofReal (max v₀ (1 / (1 - ρ₂))) := by
  have hpos : 0 < 1 - ρ₂ := by linarith only [h.rho2_lt_one]
  induction k with
  | zero => exact h.init.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  | succ k ih =>
    have hgm : ∀ s, Measurable fun x => ENNReal.ofReal (G s x ^ 2) := fun s =>
      ENNReal.measurable_ofReal.comp ((h.measurable_G s).pow_const 2)
    have hum : ∀ s, Measurable fun ω => ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2) :=
      fun s => ENNReal.measurable_ofReal.comp
        (((h.measurable_regimePart s k).mono (h.le k) le_rfl).pow_const 2)
    have hind : ∀ s, IndepFun (fun ω => ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2))
        (fun ω => ENNReal.ofReal (G s (ξ k ω) ^ 2)) μ := fun s =>
      (h.indepFun_of_measurable (h.measurable_regimePart s k)).comp
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) (hgm s)
    have hpt : ∀ ω, ENNReal.ofReal (V (k + 1) ω ^ 2) ≤ 1 + ∑ s : Bool,
        ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2)
          * ENNReal.ofReal (G s (ξ k ω) ^ 2) := fun ω => by
      have h1 := h.step k ω
      have h0 := h.nonneg_V (k + 1) ω
      have hsq : V (k + 1) ω ^ 2 ≤ 1 + (V k ω * G (S k ω) (ξ k ω)) ^ 2 := by
        rcases le_total 1 (V k ω * G (S k ω) (ξ k ω)) with hle | hle
        · rw [max_eq_right hle] at h1
          nlinarith only [h1, h0, hle]
        · rw [max_eq_left hle] at h1
          nlinarith only [h1, h0, sq_nonneg (V k ω * G (S k ω) (ξ k ω))]
      rw [sq_mul_eq_sum_regimePart (S k ω) (V k ω) (fun s => G s (ξ k ω))] at hsq
      rw [← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rw [ENNReal.ofReal_add zero_le_one (sum_nonneg fun s _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity]
      exact add_le_add le_rfl (sum_le_sum fun s _ => (ENNReal.ofReal_mul (by positivity)).le)
    calc ∫⁻ ω, ENNReal.ofReal (V (k + 1) ω ^ 2) ∂μ
        ≤ ∫⁻ ω, 1 + ∑ s : Bool, ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2)
            * ENNReal.ofReal (G s (ξ k ω) ^ 2) ∂μ := lintegral_mono hpt
      _ = 1 + ∑ s : Bool, (∫⁻ ω, ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2) ∂μ)
            * ∫⁻ ω, ENNReal.ofReal (G s (ξ k ω) ^ 2) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum (f := fun s ω => ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2)
              * ENNReal.ofReal (G s (ξ k ω) ^ 2)) _ fun s _ => (hum s).mul ((hgm s).comp
              ((h.measurable_ξ k).mono (h.le (k + 1)) le_rfl))]
          congr 1
          exact sum_congr rfl fun s _ =>
            lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hum s)
              ((hgm s).comp ((h.measurable_ξ k).mono (h.le (k + 1)) le_rfl)) (hind s)
      _ ≤ 1 + ∑ s : Bool, (∫⁻ ω, ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2) ∂μ)
            * ENNReal.ofReal ρ₂ := by gcongr with s; exact h.mgf_two s k
      _ = 1 + (∫⁻ ω, ENNReal.ofReal (V k ω ^ 2) ∂μ) * ENNReal.ofReal ρ₂ := by
          rw [← sum_mul, ← lintegral_finsetSum
            (f := fun s ω => ENNReal.ofReal (regimePart (S k ω) s (V k ω) ^ 2)) _ fun s _ => hum s]
          congr 2
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity,
            ← sq_eq_sum_regimePart]
      _ ≤ 1 + ENNReal.ofReal (max v₀ (1 / (1 - ρ₂))) * ENNReal.ofReal ρ₂ := by gcongr
      _ ≤ ENNReal.ofReal (max v₀ (1 / (1 - ρ₂))) := by
          have hM : 1 / (1 - ρ₂) ≤ max v₀ (1 / (1 - ρ₂)) := le_max_right _ _
          have hM0 : 0 ≤ max v₀ (1 / (1 - ρ₂)) := (one_div_pos.2 hpos).le.trans hM
          rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg hM0 h.rho2_nonneg)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ max v₀ (1 / (1 - ρ₂)) * (1 - ρ₂) := by
            rw [← div_le_iff₀ hpos]; simpa only [one_div] using hM
          nlinarith only [h1]

end SwitchedDrift

end SwitchedDrift

/-! ## The noise of a switched drift -/

section SwitchedNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {𝓕 : ℕ → MeasurableSpace Ω}
  {V : ℕ → Ω → ℝ} {S : ℕ → Ω → Bool} {ξ : ℕ → Ω → β} {G : Bool → β → ℝ} {ρ ρ₂ v₀ : ℝ}

/-- **The noise of a switched drift** (`switchedNoise`):
`V k (G (S k) (ξ k) - ∫ G (S k) (ξ k))`, the gain centred in the current regime. -/
def switchedNoise (μ : Measure Ω) (V : ℕ → Ω → ℝ) (S : ℕ → Ω → Bool) (ξ : ℕ → Ω → β)
    (G : Bool → β → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  V k ω * (G (S k ω) (ξ k ω) - ∫ x, G (S k ω) (ξ k x) ∂μ)

omit [MeasurableSpace β] [IsProbabilityMeasure μ] in
/-- The noise splits by regime. -/
theorem switchedNoise_eq (k : ℕ) (ω : Ω) :
    switchedNoise μ V S ξ G k ω = ∑ s : Bool,
      regimePart (S k ω) s (V k ω) * (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) :=
  mul_eq_sum_regimePart (S k ω) (V k ω) fun s => G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ

namespace SwitchedDrift

omit [IsProbabilityMeasure μ] in
/-- The gains are integrable and square-integrable, with `∫ G s (ξ k) ≤ ρ` and
`∫ G s (ξ k) ^ 2 ≤ ρ₂`. -/
theorem gain_moments (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (s : Bool) (k : ℕ) :
    (Integrable (fun ω => G s (ξ k ω)) μ ∧ ∫ ω, G s (ξ k ω) ∂μ ≤ ρ)
      ∧ (Integrable (fun ω => G s (ξ k ω) ^ 2) μ ∧ ∫ ω, G s (ξ k ω) ^ 2 ∂μ ≤ ρ₂) := by
  have hm : Measurable fun ω => G s (ξ k ω) :=
    (h.measurable_G s).comp ((h.measurable_ξ k).mono (h.le (k + 1)) le_rfl)
  exact ⟨integrable_and_integral_le_of_lintegral hm (fun ω => h.nonneg_G s _) h.rho_nonneg
      (h.mgf s k),
    integrable_and_integral_le_of_lintegral (hm.pow_const 2) (fun ω => sq_nonneg _)
      h.rho2_nonneg (h.mgf_two s k)⟩

/-- `V k` is square-integrable, with `∫ V k ^ 2 ≤ max v₀ (1 / (1 - ρ₂))`. -/
theorem sq_moments (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (k : ℕ) :
    Integrable (fun ω => V k ω ^ 2) μ ∧ ∫ ω, V k ω ^ 2 ∂μ ≤ max v₀ (1 / (1 - ρ₂)) :=
  integrable_and_integral_le_of_lintegral
    (((h.measurable_V k).mono (h.le k) le_rfl).pow_const 2) (fun ω => sq_nonneg _)
    (le_max_of_le_right (one_div_pos.2 (by linarith only [h.rho2_lt_one])).le)
    (h.lintegral_sq_le k)

omit [IsProbabilityMeasure μ] in
/-- One step of a switched drift with its noise: `V (k + 1) ≤ 1 + ρ V k + noise k`. -/
theorem step_noise (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (k : ℕ) (ω : Ω) :
    V (k + 1) ω ≤ 1 + ρ * V k ω + switchedNoise μ V S ξ G k ω := by
  have hG := (h.gain_moments (S k ω) k).1.2
  have hV := h.nonneg_V k ω
  have hVG : 0 ≤ V k ω * G (S k ω) (ξ k ω) := mul_nonneg hV (h.nonneg_G _ _)
  have h2 : V (k + 1) ω ≤ 1 + V k ω * G (S k ω) (ξ k ω) :=
    (h.step k ω).trans (max_le (by linarith only [hVG]) (by linarith only))
  have h3 : V k ω * ∫ x, G (S k ω) (ξ k x) ∂μ ≤ ρ * V k ω := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hG hV
  unfold switchedNoise
  linarith only [h2, h3]

omit [IsProbabilityMeasure μ] in
/-- The noise is measurable, and known at step `k + 1`. -/
theorem measurable_noise (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (k : ℕ) :
    Measurable[𝓕 (k + 1)] (switchedNoise μ V S ξ G k) := by
  have heq : switchedNoise μ V S ξ G k = fun ω => ∑ s : Bool,
      regimePart (S k ω) s (V k ω) * (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) :=
    funext fun ω => switchedNoise_eq k ω
  rw [heq]
  exact Finset.measurable_fun_sum _ fun s _ =>
    ((h.measurable_regimePart s k).mono (h.mono k.le_succ) le_rfl).mul
      (((h.measurable_G s).comp (h.measurable_ξ k)).sub_const _)

/-- **Second moments of the noise** (`SwitchedDrift.noise_moments`): the noise is
square-integrable with `∫ noise k ^ 2 ≤ ρ₂ max v₀ (1 / (1 - ρ₂))`. -/
theorem noise_moments (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) (k : ℕ) :
    MemLp (switchedNoise μ V S ξ G k) 2 μ
      ∧ ∫ ω, switchedNoise μ V S ξ G k ω ^ 2 ∂μ ≤ ρ₂ * max v₀ (1 / (1 - ρ₂)) := by
  have hterm : ∀ s, Integrable (fun ω => regimePart (S k ω) s (V k ω) ^ 2
      * (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2) μ
      ∧ ∫ ω, regimePart (S k ω) s (V k ω) ^ 2 * (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2 ∂μ
        ≤ (∫ ω, regimePart (S k ω) s (V k ω) ^ 2 ∂μ) * ρ₂ := by
    intro s
    have hU := h.measurable_regimePart s k
    have hGm : Measurable fun ω => G s (ξ k ω) :=
      (h.measurable_G s).comp ((h.measurable_ξ k).mono (h.le (k + 1)) le_rfl)
    obtain ⟨⟨hG1, -⟩, hG2, hG2le⟩ := h.gain_moments s k
    have hind : IndepFun (fun ω => regimePart (S k ω) s (V k ω) ^ 2)
        (fun ω => (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2) μ :=
      (h.indepFun_of_measurable hU).comp (measurable_id.pow_const 2)
        (((h.measurable_G s).sub_const _).pow_const 2)
    have hUint : Integrable (fun ω => regimePart (S k ω) s (V k ω) ^ 2) μ :=
      (h.sq_moments k).1.mono' ((hU.mono (h.le k) le_rfl).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          unfold regimePart; split_ifs <;> simp [sq_nonneg])
    have hGc : Integrable (fun ω => (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2) μ :=
      ((hG2.sub (hG1.const_mul (2 * ∫ x, G s (ξ k x) ∂μ))).add
        (integrable_const ((∫ x, G s (ξ k x) ∂μ) ^ 2))).congr
        (ae_of_all _ fun ω => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hvar : ∫ ω, (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2 ∂μ ≤ ρ₂ := by
      rw [← variance_eq_integral hGm.aemeasurable]
      exact (variance_le_expectation_sq hGm.aestronglyMeasurable).trans hG2le
    refine ⟨hind.integrable_mul hUint hGc, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hUint.aestronglyMeasurable
      hGc.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left hvar (integral_nonneg fun ω => sq_nonneg _)
  have hsq : ∀ ω, switchedNoise μ V S ξ G k ω ^ 2 = ∑ s : Bool, regimePart (S k ω) s (V k ω) ^ 2
      * (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2 := fun ω =>
    sq_mul_eq_sum_regimePart (S k ω) (V k ω) fun s => G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ
  have hint : Integrable (fun ω => switchedNoise μ V S ξ G k ω ^ 2) μ :=
    (integrable_finsetSum _ fun s _ => (hterm s).1).congr
      (ae_of_all _ fun ω => (hsq ω).symm)
  have hUsq : ∀ s, Integrable (fun ω => regimePart (S k ω) s (V k ω) ^ 2) μ := fun s =>
    (h.sq_moments k).1.mono'
      (((h.measurable_regimePart s k).mono (h.le k) le_rfl).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        unfold regimePart; split_ifs <;> simp [sq_nonneg])
  refine ⟨(memLp_two_iff_integrable_sq
    ((h.measurable_noise k).mono (h.le (k + 1)) le_rfl).aestronglyMeasurable).2 hint, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsq), integral_finsetSum _ fun s _ => (hterm s).1]
  calc ∑ s : Bool, ∫ ω, regimePart (S k ω) s (V k ω) ^ 2
        * (G s (ξ k ω) - ∫ x, G s (ξ k x) ∂μ) ^ 2 ∂μ
      ≤ ∑ s : Bool, (∫ ω, regimePart (S k ω) s (V k ω) ^ 2 ∂μ) * ρ₂ :=
        sum_le_sum fun s _ => (hterm s).2
    _ = (∫ ω, V k ω ^ 2 ∂μ) * ρ₂ := by
        rw [← sum_mul, ← integral_finsetSum _ fun s _ => hUsq s]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun ω => (sq_eq_sum_regimePart _ _).symm)
    _ ≤ max v₀ (1 / (1 - ρ₂)) * ρ₂ :=
        mul_le_mul_of_nonneg_right (h.sq_moments k).2 h.rho2_nonneg
    _ = _ := mul_comm _ _

/-- **The noise is orthogonal** (`SwitchedDrift.integral_noise_mul_eq_zero`): for `i < j`, the
noise at `i` times the regime parts at `j` is known at step `j`, and the centred gains at `j` are
independent of it with mean zero. -/
theorem integral_noise_mul_eq_zero (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) {i j : ℕ}
    (hij : i < j) :
    ∫ ω, switchedNoise μ V S ξ G i ω * switchedNoise μ V S ξ G j ω ∂μ = 0 := by
  have hDi : Measurable[𝓕 j] (switchedNoise μ V S ξ G i) :=
    (h.measurable_noise i).mono (h.mono hij) le_rfl
  have hsplit : ∀ ω, switchedNoise μ V S ξ G i ω * switchedNoise μ V S ξ G j ω
      = ∑ s : Bool, (switchedNoise μ V S ξ G i ω * regimePart (S j ω) s (V j ω))
        * (G s (ξ j ω) - ∫ x, G s (ξ j x) ∂μ) := fun ω => by
    rw [switchedNoise_eq (μ := μ) j ω, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have hterm : ∀ s, Integrable (fun ω => (switchedNoise μ V S ξ G i ω
      * regimePart (S j ω) s (V j ω)) * (G s (ξ j ω) - ∫ x, G s (ξ j x) ∂μ)) μ
      ∧ ∫ ω, (switchedNoise μ V S ξ G i ω * regimePart (S j ω) s (V j ω))
        * (G s (ξ j ω) - ∫ x, G s (ξ j x) ∂μ) ∂μ = 0 := by
    intro s
    have hF : Measurable[𝓕 j] fun ω => switchedNoise μ V S ξ G i ω
        * regimePart (S j ω) s (V j ω) := hDi.mul (h.measurable_regimePart s j)
    have hind : IndepFun (fun ω => switchedNoise μ V S ξ G i ω * regimePart (S j ω) s (V j ω))
        (fun ω => G s (ξ j ω) - ∫ x, G s (ξ j x) ∂μ) μ :=
      (h.indepFun_of_measurable hF).comp measurable_id ((h.measurable_G s).sub_const _)
    obtain ⟨⟨hG1, -⟩, -⟩ := h.gain_moments s j
    have hUj : MemLp (fun ω => regimePart (S j ω) s (V j ω)) 2 μ :=
      (memLp_two_iff_integrable_sq ((h.measurable_regimePart s j).mono (h.le j)
        le_rfl).aestronglyMeasurable).2 ((h.sq_moments j).1.mono'
          (((h.measurable_regimePart s j).mono (h.le j) le_rfl).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            unfold regimePart; split_ifs <;> simp [sq_nonneg]))
    have hFint : Integrable (fun ω => switchedNoise μ V S ξ G i ω
        * regimePart (S j ω) s (V j ω)) μ :=
      integrable_mul_of_memLp_two (h.noise_moments i).1 hUj
    have h0 : ∫ ω, (G s (ξ j ω) - ∫ x, G s (ξ j x) ∂μ) ∂μ = 0 := by
      rw [integral_sub hG1 (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    refine ⟨hind.integrable_mul hFint (hG1.sub (integrable_const _)), ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hFint.aestronglyMeasurable
      (hG1.sub (integrable_const _)).aestronglyMeasurable, h0, mul_zero]
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_finsetSum _ fun s _ => (hterm s).1]
  exact sum_eq_zero fun s _ => (hterm s).2

/-- **Long-run average under a switched drift** (`SwitchedDrift.ae_limsup_avg_le`): almost
surely the long-run average of `V` is at most `1 / (1 - ρ)`. -/
theorem ae_limsup_avg_le (h : SwitchedDrift μ 𝓕 V S ξ G ρ ρ₂ v₀) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal (V k ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal (1 / (1 - ρ)) :=
  ae_limsup_avg_le_of_linear_drift h.nonneg_V h.rho_lt_one (fun k => (h.noise_moments k).1)
    (fun k => (h.noise_moments k).2) (fun i j hij => by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact h.integral_noise_mul_eq_zero hlt
      · exact (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)).trans
          (h.integral_noise_mul_eq_zero hlt))
    h.step_noise

end SwitchedDrift

end SwitchedNoise

/-! ## Cells in every stable regime -/

section FullRegime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

open Classical in
/-- **The data of a cell** (`cellData`): the arrivals `A k` of cell `k` and whether it is
quiet. -/
def cellData (A : ℕ → Ω → ℕ) (Quiet : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) : ℕ × Bool :=
  (A k ω, decide (Quiet k ω))

/-- **The gains of the cell potential** (`cellGain`): on a busy cell (`true`),
`exp (α (1 - c + c a))`; on an idle cell (`false`), `0` when the cell is quiet and
`exp (α (1 + c (a - 1)))` otherwise, with `a - 1` truncated at `0`. -/
def cellGain (α c : ℝ) : Bool → ℕ × Bool → ℝ
  | true, x => Real.exp (α * (1 - c + c * x.1))
  | false, x => if x.2 then 0 else Real.exp (α * (1 + c * ((x.1 - 1 : ℕ) : ℝ)))

/-- **The cell potential** (`cellPotential`): `exp (α (B k + c Z k))`, with `B` the backward age
of the quiet slots and `Z` the cell backlog. -/
def cellPotential (α c : ℝ) (Z₀ : ℕ) (A : ℕ → ℕ) (Quiet : ℕ → Prop) (k : ℕ) : ℝ :=
  Real.exp (α * ((backwardAge (quietSlot Z₀ A Quiet) k : ℝ) + c * cellBacklog Z₀ A k))

open Classical in
/-- **One step of the cell potential** (`cellPotential_succ_le`): with no arrivals in quiet
cells, `V (k + 1) ≤ max 1 (V k · cellGain α c (Z k ≥ 1) (A k, Quiet k))`. On a busy cell the
age grows by one and the backlog by `A k - 1`; on an idle quiet cell both drop to `0`; on an
idle cell that is not quiet the age grows by one and the backlog becomes `A k - 1`. -/
theorem cellPotential_succ_le {α c : ℝ} {Z₀ : ℕ} {A : ℕ → ℕ} {Quiet : ℕ → Prop}
    (hquiet : ∀ k, Quiet k → A k = 0) (k : ℕ) :
    cellPotential α c Z₀ A Quiet (k + 1) ≤ max 1 (cellPotential α c Z₀ A Quiet k
      * cellGain α c (decide (1 ≤ cellBacklog Z₀ A k)) (A k, decide (Quiet k))) := by
  unfold cellPotential
  rcases Nat.eq_zero_or_pos (cellBacklog Z₀ A k) with hZ | hZ
  · have hS : decide (1 ≤ cellBacklog Z₀ A k) = false := by rw [hZ]; rfl
    rw [hS]
    by_cases hQ : Quiet k
    · have hE : quietSlot Z₀ A Quiet k := ⟨hZ, hQ⟩
      have hZ' : cellBacklog Z₀ A (k + 1) = 0 := by
        show cellBacklog Z₀ A k + A k - 1 = 0
        rw [hZ, hquiet k hQ]
      rw [backwardAge_succ_of_pos hE, hZ']
      simp only [Nat.cast_zero, mul_zero, add_zero, Real.exp_zero]
      exact le_max_left _ _
    · have hE : ¬quietSlot Z₀ A Quiet k := fun h => hQ h.2
      have hZ' : cellBacklog Z₀ A (k + 1) = A k - 1 := by
        show cellBacklog Z₀ A k + A k - 1 = A k - 1
        rw [hZ, zero_add]
      refine le_max_of_le_right (le_of_eq ?_)
      rw [backwardAge_succ_of_neg hE, hZ', hZ]
      simp only [cellGain, decide_eq_false hQ, Bool.false_eq_true, ↓reduceIte]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
  · have hE : ¬quietSlot Z₀ A Quiet k := fun h => (Nat.pos_iff_ne_zero.1 hZ) h.1
    have hS : decide (1 ≤ cellBacklog Z₀ A k) = true := decide_eq_true hZ
    have hZ' : ((cellBacklog Z₀ A (k + 1) : ℕ) : ℝ) = cellBacklog Z₀ A k + A k - 1 := by
      show ((cellBacklog Z₀ A k + A k - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    refine le_max_of_le_right (le_of_eq ?_)
    rw [hS, backwardAge_succ_of_neg hE, hZ']
    simp only [cellGain]
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring

/-- **Cells in every stable regime** (`FullCells`): integer arrivals `A k` and quiet cells
`Quiet k`, with no arrivals in a quiet cell; an initial backlog `Z₀` known at step `0`; cell
data `(A k, Quiet k)` known at step `k + 1` and independent of `𝓕 k`; and, for `α > 0` and
`c ≥ 0`, both gains (`cellGain`) with means at most `ρ < 1` and second moments at most
`ρ₂ < 1`. The busy gain has mean below `1` for small `α` when `c > 1 / (1 - E A)`, the idle gain
when quiet cells have positive probability. -/
structure FullCells (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (A : ℕ → Ω → ℕ)
    (Quiet : ℕ → Ω → Prop) (Z₀ : Ω → ℕ) (α c ρ ρ₂ v₀ : ℝ) : Prop where
  /-- What is known grows with `k`. -/
  mono : Monotone 𝓕
  /-- Every `𝓕 k` is coarser than the σ-algebra of `Ω`. -/
  le : ∀ k, 𝓕 k ≤ mΩ
  /-- Quiet cells have no arrivals. -/
  quiet : ∀ k ω, Quiet k ω → A k ω = 0
  /-- The tilt is positive. -/
  alpha_pos : 0 < α
  /-- The weight of the backlog is nonnegative. -/
  c_nonneg : 0 ≤ c
  /-- `0 ≤ ρ`. -/
  rho_nonneg : 0 ≤ ρ
  /-- `ρ < 1`. -/
  rho_lt_one : ρ < 1
  /-- `0 ≤ ρ₂`. -/
  rho2_nonneg : 0 ≤ ρ₂
  /-- `ρ₂ < 1`. -/
  rho2_lt_one : ρ₂ < 1
  /-- The initial backlog is known at step `0`. -/
  measurable_init : Measurable[𝓕 0] Z₀
  /-- The data of cell `k` is known at step `k + 1`. -/
  measurable_data : ∀ k, Measurable[𝓕 (k + 1)] (cellData A Quiet k)
  /-- The data of cell `k` is independent of `𝓕 k`. -/
  indep : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (cellData A Quiet k) inferInstance) μ
  /-- The gains have mean at most `ρ`. -/
  mgf : ∀ s k, ∫⁻ ω, ENNReal.ofReal (cellGain α c s (cellData A Quiet k ω)) ∂μ
    ≤ ENNReal.ofReal ρ
  /-- The gains have second moment at most `ρ₂`. -/
  mgf_two : ∀ s k, ∫⁻ ω, ENNReal.ofReal (cellGain α c s (cellData A Quiet k ω) ^ 2) ∂μ
    ≤ ENNReal.ofReal ρ₂
  /-- `∫ exp (2 α c Z₀) ≤ v₀`. -/
  init : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (c * Z₀ ω)) ^ 2) ∂μ ≤ ENNReal.ofReal v₀

variable {μ : Measure Ω} {𝓕 : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop}
  {Z₀ : Ω → ℕ} {α c ρ ρ₂ v₀ : ℝ}

namespace FullCells

/-- The cell state `(Z k, B k)` is known at step `k`. -/
theorem measurable_state (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) (k : ℕ) :
    Measurable[𝓕 k] fun ω => (cellBacklog (Z₀ ω) (A · ω) k,
      backwardAge (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k) := by
  classical
  induction k with
  | zero => exact hC.measurable_init.prodMk measurable_const
  | succ k ih =>
    have heq : (fun ω => (cellBacklog (Z₀ ω) (A · ω) (k + 1),
        backwardAge (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) (k + 1)))
        = (fun q : (ℕ × ℕ) × (ℕ × Bool) =>
            (q.1.1 + q.2.1 - 1, if q.1.1 = 0 ∧ q.2.2 = true then 0 else q.1.2 + 1))
          ∘ fun ω => ((cellBacklog (Z₀ ω) (A · ω) k,
            backwardAge (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k), cellData A Quiet k ω) := by
      funext ω
      simp only [Function.comp_apply, cellData]
      by_cases hE : quietSlot (Z₀ ω) (A · ω) (Quiet · ω) k
      · rw [backwardAge_succ_of_pos hE, ite_eq_left ⟨hE.1, decide_eq_true hE.2⟩]
        rfl
      · rw [backwardAge_succ_of_neg hE,
          ite_eq_right (fun h => hE ⟨h.1, of_decide_eq_true h.2⟩)]
        rfl
    rw [heq]
    exact (measurable_of_countable _).comp
      ((ih.mono (hC.mono k.le_succ) le_rfl).prodMk (hC.measurable_data k))

/-- The initial backlog is measurable. -/
theorem measurable_Z₀ (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) : Measurable Z₀ :=
  hC.measurable_init.mono (hC.le 0) le_rfl

/-- The arrivals are measurable. -/
theorem measurable_A (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) (k : ℕ) : Measurable (A k) :=
  (measurable_fst.comp (hC.measurable_data k)).mono (hC.le (k + 1)) le_rfl

/-- The quiet cells are measurable events. -/
theorem measurableSet_quiet (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) (k : ℕ) :
    MeasurableSet {ω | Quiet k ω} := by
  have h := ((measurable_snd.comp (hC.measurable_data k)).mono (hC.le (k + 1)) le_rfl)
    (measurableSet_singleton true)
  have heq : (Prod.snd ∘ cellData A Quiet k) ⁻¹' {true} = {ω | Quiet k ω} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, cellData, Set.mem_singleton_iff,
      decide_eq_true_eq, Set.mem_ofPred_eq]
  rwa [heq] at h

/-- **The cell potential is a switched drift** (`FullCells.switchedDrift`), with the switch
`Z k ≥ 1` and the gains `cellGain α c`. -/
theorem switchedDrift (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) :
    SwitchedDrift μ 𝓕 (fun k ω => cellPotential α c (Z₀ ω) (A · ω) (Quiet · ω) k)
      (fun k ω => decide (1 ≤ cellBacklog (Z₀ ω) (A · ω) k)) (cellData A Quiet)
      (cellGain α c) ρ ρ₂ v₀ where
  mono := hC.mono
  le := hC.le
  measurable_V k := (measurable_of_countable
    (fun q : ℕ × ℕ => Real.exp (α * ((q.2 : ℝ) + c * q.1)))).comp (hC.measurable_state k)
  measurable_S k := (measurable_of_countable (fun q : ℕ × ℕ => decide (1 ≤ q.1))).comp
    (hC.measurable_state k)
  measurable_ξ := hC.measurable_data
  indep := hC.indep
  measurable_G s := measurable_of_countable _
  nonneg_V k ω := (Real.exp_pos _).le
  nonneg_G s x := by
    cases s
    · simp only [cellGain]
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  rho_nonneg := hC.rho_nonneg
  rho_lt_one := hC.rho_lt_one
  rho2_nonneg := hC.rho2_nonneg
  rho2_lt_one := hC.rho2_lt_one
  mgf := hC.mgf
  mgf_two := hC.mgf_two
  init := by
    simpa only [cellPotential, backwardAge_zero, cellBacklog, Nat.cast_zero, zero_add]
      using hC.init
  step k ω := cellPotential_succ_le (fun j => hC.quiet j ω) k

end FullCells

/-- **Long-run exponential moment of the cell potential**
(`ae_limsup_avg_exp_backwardAge_full_regime`): almost surely the long-run average of
`exp (α (B k + c Z k))` is at most `1 / (1 - ρ)`. -/
theorem ae_limsup_avg_exp_backwardAge_full_regime [IsProbabilityMeasure μ]
    (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ k ∈ range N,
      ENNReal.ofReal (cellPotential α c (Z₀ ω) (A · ω) (Quiet · ω) k)) / (N : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal (1 / (1 - ρ)) :=
  hC.switchedDrift.ae_limsup_avg_le

/-- **Long-run cost of the forward waits in every stable regime**
(`ae_limsup_avg_forwardWait_quad_tail_full_regime`): almost surely the long-run average of
`quadTail a b K (F k)`, with `F` the forward wait to the quiet slots, is at most
`quadTailConst α 1 a b K / (1 - ρ)`. -/
theorem ae_limsup_avg_forwardWait_quad_tail_full_regime [IsProbabilityMeasure μ]
    (hC : FullCells μ 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal
      (quadTail a b K (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k))) / (N : ℝ≥0∞))
        atTop ≤ ENNReal.ofReal (quadTailConst α 1 a b K) * ENNReal.ofReal (1 / (1 - ρ)) := by
  filter_upwards [ae_limsup_avg_exp_backwardAge_full_regime hC] with ω hω
  refine limsup_avg_forwardWait_quad_tail_le_of
    (R := fun k => (backwardAge (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k : ℝ)
      + c * cellBacklog (Z₀ ω) (A · ω) k) hC.alpha_pos one_pos ha hb (fun k => ?_)
    ENNReal.ofReal_ne_top hω
  have h := mul_nonneg hC.c_nonneg (Nat.cast_nonneg (α := ℝ) (cellBacklog (Z₀ ω) (A · ω) k))
  linarith only [h]

end FullRegime

/-! ## Rates of the forward waits and of the forward delivery lags -/

section Rates

variable {H : Type} {R : ℕ}

/-- **Rate of the forward-wait cost in every stable regime**
(`hasHybridRate_forwardWait_quad_tail_full_regime`): if the accrued process up to second `N`
is at most the cost `quadTail a b K (F k)` of the first `Kc N` forward waits, with
`Kc N → ∞` and `Kc N ≤ a₀ N + b₀`, then it has long-run rate at most
`a₀ quadTailConst α 1 a b K / (1 - ρ)`. -/
theorem hasHybridRate_forwardWait_quad_tail_full_regime [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → Draw H R} {𝓕 : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop}
    {Z₀ : Ω → ℕ} {α c ρ ρ₂ v₀ : ℝ} (hC : FullCells P 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) {a b K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {X : Ω → ℕ → ℝ≥0∞} {Kc : ℕ → ℕ} (hKt : Tendsto Kc atTop atTop)
    {a₀ b₀ : ℝ} (hK : ∀ N, (Kc N : ℝ) ≤ a₀ * N + b₀)
    (hX : ∀ᵐ ω ∂P, ∀ N, X ω N ≤ ∑ k ∈ range (Kc N),
      ENNReal.ofReal (quadTail a b K (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k))) :
    HasHybridRate m P D X (ENNReal.ofReal a₀
      * (ENNReal.ofReal (quadTailConst α 1 a b K) * ENNReal.ofReal (1 / (1 - ρ)))) :=
  hasHybridRate_of_ae_limsup_le (fun k => (measurable_quadTail_forwardWait hC.measurable_Z₀
    hC.measurable_A hC.measurableSet_quiet a b K k).aemeasurable) hKt hK hX
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ae_limsup_avg_forwardWait_quad_tail_full_regime hC ha hb)

/-- **Forward delivery lag from the next quiet cell** (`forwardDeliveryLag_le_of_quiet_cell`):
let cell `k` start at `τ k`, with `τ (k + j) ≤ τ k + j W`, let block `b₀` be counted for cell
`cellOf b₀`, and let every quiet cell `k` certify, for every block `b₀` counted for a cell `≤ k`,
a block `b ≥ b₀` delivered by `τ k + c₀`. If the cell counted for `b₀` starts at most `e` after
the end of the capture of `b₀` and a quiet cell follows it, then the forward delivery lag of `b₀`
is at most `W F + c₀ + e`, with `F` the forward wait of that cell. -/
theorem forwardDeliveryLag_le_of_quiet_cell [DecidableEq H] {m : Told H R} {f : Member m}
    {r : Fin R} {Q : ℕ → ℕ} {d : Draw H R} {E : ℕ → Prop} {cellOf : ℕ → ℕ} {τ : ℕ → ℝ}
    {W c₀ : ℝ} (hτW : ∀ k j, τ (k + j) ≤ τ k + j * W)
    (hcert : ∀ k, E k → ∀ b₀, cellOf b₀ ≤ k →
      ∃ b, b₀ ≤ b ∧ ∃ t, capBlockDelivAtM m f r Q b d = some t ∧ t ≤ τ k + c₀)
    {b₀ : ℕ} {e : ℝ} (hτ : τ (cellOf b₀) ≤ d.captureAtM f ((b₀ + 1) * m.devBlockSize none - 1) + e)
    (hinf : ∃ j, E (cellOf b₀ + j)) :
    forwardDeliveryLag m f r Q b₀ d
      ≤ ENNReal.ofReal (W * forwardWait E (cellOf b₀) + c₀ + e) := by
  obtain ⟨hE, -⟩ := forwardWait_spec hinf
  obtain ⟨b, hb, t, ht, htle⟩ := hcert _ hE b₀ (Nat.le_add_right _ _)
  have hτk := hτW (cellOf b₀) (forwardWait E (cellOf b₀))
  unfold forwardDeliveryLag
  refine iInf_le_of_le ⟨b, hb⟩ ?_
  simp only [ht]
  exact ENNReal.ofReal_le_ofReal (by linarith only [htle, hτk, hτ])

/-- **Reference-age dominator from the next quiet cell** (`refAgeFrameDomReal_le_of_quiet_cell`):
under the hypotheses of `forwardDeliveryLag_le_of_quiet_cell` for the block
`frameUpperBlock m maxGridLat n`, `refAgeFrameDomReal ≤ W F + c₀ + e + frameAgeSlack`. -/
theorem refAgeFrameDomReal_le_of_quiet_cell [DecidableEq H] {m : Told H R} {f : Member m}
    (maxGridLat : ℝ) (lookahead : ℕ+) {r : Fin R} {Q : ℕ → ℕ} {d : Draw H R} {E : ℕ → Prop}
    {cellOf : ℕ → ℕ} {τ : ℕ → ℝ} {W c₀ e : ℝ} (hW : 0 ≤ W) (hc₀ : 0 ≤ c₀) (he : 0 ≤ e)
    (hτW : ∀ k j, τ (k + j) ≤ τ k + j * W)
    (hcert : ∀ k, E k → ∀ b₀, cellOf b₀ ≤ k →
      ∃ b, b₀ ≤ b ∧ ∃ t, capBlockDelivAtM m f r Q b d = some t ∧ t ≤ τ k + c₀)
    {n : ℕ} (hτ : τ (cellOf (frameUpperBlock m maxGridLat n))
      ≤ d.captureAtM f ((frameUpperBlock m maxGridLat n + 1) * m.devBlockSize none - 1) + e)
    (hinf : ∃ j, E (cellOf (frameUpperBlock m maxGridLat n) + j)) :
    refAgeFrameDomReal m f maxGridLat lookahead r Q n d
      ≤ W * forwardWait E (cellOf (frameUpperBlock m maxGridLat n))
          + c₀ + e + frameAgeSlack m maxGridLat lookahead r := by
  have h := forwardDeliveryLag_le_of_quiet_cell hτW hcert hτ hinf
  have h' := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  unfold refAgeFrameDomReal
  linarith only [h']

/-- The quadratic tail cost is nonnegative for `a, b ≥ 0`. -/
theorem quadTail_nonneg {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) : 0 ≤ quadTail a b K j := by
  unfold quadTail
  split_ifs
  · positivity
  · exact le_rfl

/-- **Bad-frame tail cost from a forward wait** (`badTailCost_le_quadTail_of_le`): if every tail
is at most `max 0 (W (F + 1) - s)` with `0 < W` and `2 W ≤ s`, then `badTailCost` is at most
`quadTail (2 W lin) (4 W² quad) (s / W - 1) F`, with `lin` and `quad` the coefficients of the
tail cost: a positive tail needs `F > s / W - 1 ≥ 1`, and then every tail is at most `2 W F`. -/
theorem badTailCost_le_quadTail_of_le (w : Weights) {L_tgt L_cap W s : ℝ} (hcap : 0 ≤ L_cap)
    (hW : 0 < W) (hs : 2 * W ≤ s) {tail : Fin R → ℝ} {F : ℕ}
    (htail : ∀ r, 0 ≤ tail r ∧ tail r ≤ max 0 (W * ((F : ℝ) + 1) - s)) :
    badTailCost w L_tgt L_cap tail
      ≤ ENNReal.ofReal (quadTail (2 * W * badTailLinCoeff w L_tgt L_cap)
        (4 * W ^ 2 * badTailQuadCoeff w) (s / W - 1) F) := by
  unfold badTailCost
  refine ENNReal.ofReal_le_ofReal ?_
  have hl := badTailLinCoeff_nonneg w (L_tgt := L_tgt) hcap
  have hq := badTailQuadCoeff_nonneg w
  have hX0 := quadTail_nonneg (K := s / W - 1)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * W) hl)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * W ^ 2) hq) F
  have hterm : ∀ r, badTailLinCoeff w L_tgt L_cap * tail r + badTailQuadCoeff w * tail r ^ 2
      ≤ quadTail (2 * W * badTailLinCoeff w L_tgt L_cap) (4 * W ^ 2 * badTailQuadCoeff w)
        (s / W - 1) F := by
    intro r
    obtain ⟨h0, h1⟩ := htail r
    rcases le_or_gt (W * ((F : ℝ) + 1) - s) 0 with hneg | hpos
    · have hz : tail r = 0 := le_antisymm (h1.trans (max_eq_left hneg).le) h0
      rw [hz]
      simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        using hX0
    · rw [max_eq_right hpos.le] at h1
      have hK : s / W - 1 ≤ (F : ℝ) := by
        rw [div_sub_one hW.ne', div_le_iff₀ hW]
        linarith only [hpos]
      have hF1 : (1 : ℝ) ≤ F := by
        have h2 : (2 : ℝ) ≤ s / W := by rw [le_div_iff₀ hW]; linarith only [hs]
        linarith only [h2, hK]
      have hT : tail r ≤ 2 * W * F := by nlinarith only [h1, hF1, hW, hs]
      have hT2 : tail r ^ 2 ≤ (2 * W * F) ^ 2 := pow_le_pow_left₀ h0 hT 2
      unfold quadTail
      rw [ite_eq_left hK]
      nlinarith only [hT, hT2, hl, hq, h0]
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simp only [Finset.univ_eq_empty, sum_empty, mul_zero]
    exact hX0
  · have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    calc (R : ℝ)⁻¹ * ∑ r, (badTailLinCoeff w L_tgt L_cap * tail r
          + badTailQuadCoeff w * tail r ^ 2)
        ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, quadTail (2 * W * badTailLinCoeff w L_tgt L_cap)
            (4 * W ^ 2 * badTailQuadCoeff w) (s / W - 1) F := by
          gcongr with r
          exact hterm r
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

/-- **Long-run averages are not raised by a shift** (`limsup_avg_comp_add_le`). -/
theorem limsup_avg_comp_add_le (y : ℕ → ℝ≥0∞) (c : ℕ) :
    limsup (fun N : ℕ => (∑ n ∈ range N, y (n + c)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => (∑ k ∈ range N, y k) / (N : ℝ≥0∞)) atTop := by
  by_cases htop : limsup (fun N : ℕ => (∑ k ∈ range N, y k) / (N : ℝ≥0∞)) atTop = ⊤
  · rw [htop]
    exact le_top
  have hle : ∀ N : ℕ, ∑ n ∈ range N, y (n + c) ≤ ∑ k ∈ range (N + c), y k := fun N => by
    rw [add_comm N c, sum_range_add]
    simp_rw [add_comm c]
    exact le_add_self
  calc limsup (fun N : ℕ => (∑ n ∈ range N, y (n + c)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => (∑ k ∈ range (N + c), y k) / (N : ℝ≥0∞)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun N => ENNReal.div_le_div_right (hle N) _)
    _ ≤ ENNReal.ofReal 1 * limsup (fun N : ℕ => (∑ k ∈ range N, y k) / (N : ℝ≥0∞)) atTop :=
        limsup_sum_index_le (tendsto_add_atTop_nat c) (a := 1) (b := c)
          (fun N => by push_cast; linarith only) htop le_rfl
    _ = _ := by rw [ENNReal.ofReal_one, one_mul]

/-- **Long-run averages over frames, from cells of `M` blocks**
(`limsup_avg_comp_frameUpperBlock_le`): the long-run average over frames `n` of
`y (frameUpperBlock m maxGridLat n / M)` is at most the long-run average of `y`. -/
theorem limsup_avg_comp_frameUpperBlock_le (m : Told H R) (maxGridLat : ℝ) {M : ℕ}
    (hM : 0 < M) (y : ℕ → ℝ≥0∞) :
    limsup (fun N : ℕ => (∑ n ∈ range N, y (frameUpperBlock m maxGridLat n / M)) / (N : ℝ≥0∞))
      atTop ≤ limsup (fun N : ℕ => (∑ k ∈ range N, y k) / (N : ℝ≥0∞)) atTop :=
  (limsup_avg_comp_add_le (fun j => y ((j / m.devBlockSize none + 1) / M))
      (Nat.ceil (max 0 ((maxGridLat + 1) * m.rate)))).trans
    ((limsup_avg_comp_div_le (fun i => y ((i + 1) / M)) (m.devBlockSize_pos none)).trans
      ((limsup_avg_comp_add_le (fun l => y (l / M)) 1).trans (limsup_avg_comp_div_le y hM)))

end Rates

/-! ## The tail-cost rate of the reference-age dominator -/

section Streaming

variable {H : Type} {R : ℕ}

/-- **The tail-cost rate of the reference-age dominator**
(`streaming_hasHybridRate_refAgeFrameDom_badTailCost`): with cells of `M` capture blocks
(block `b` in cell `b / M`) starting at `τ ω k`, suppose that almost surely cells last at most
`W` (`τ (k + j) ≤ τ k + j W`), the cell of each block starts by the end of its capture, and every
quiet cell `k` certifies, for every speaker `r` and every block `b₀` of an earlier cell, a block
`b ≥ b₀` delivered to the host of `r` by `τ k + c₀`. Asking only for blocks of earlier cells lets
the certificate of cell `k` depend on cell `k` alone when `τ k + c₀` falls within cell `k`, as
the independence of the cell data in `FullCells` needs: the last block of cell `k` is delivered
after cell `k` ends. For cells in every stable regime (`FullCells`), the tails
`max 0 (refAgeFrameDomReal + c_lat - L_cap)` of the bad frames then have long-run tail-cost rate
at most `e^{2κ} quadTailConst α 1 (2 W lin) (4 W² quad) (s / W - 1) / (1 - ρ)`, where `κ` is
the clock tolerance, `lin` and `quad` are the coefficients of the tail cost, and
`c₀ + frameAgeSlack + c_lat + s ≤ L_cap` with `2 W ≤ s`. The certificates are the one property
of the delivery of blocks that this uses. -/
theorem streaming_hasHybridRate_refAgeFrameDom_badTailCost [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {𝓕 : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop} {Z₀ : Ω → ℕ}
    {α c ρ ρ₂ v₀ : ℝ} (hC : FullCells P 𝓕 A Quiet Z₀ α c ρ ρ₂ v₀) (maxGridLat : ℝ)
    (lookahead : ℕ+) (Qidx : Fin R → ℕ → Ω → ℕ) {M : ℕ} (hM : 0 < M) {τ : Ω → ℕ → ℝ}
    {W c₀ s c_lat L_cap : ℝ} (hW : 0 < W) (hc₀ : 0 ≤ c₀) (hs : 2 * W ≤ s) (hcap : 0 ≤ L_cap)
    (hslack : ∀ r, c₀ + frameAgeSlack m maxGridLat lookahead r + c_lat + s ≤ L_cap)
    (hτW : ∀ᵐ ω ∂P, ∀ k j, τ ω (k + j) ≤ τ ω k + j * W)
    (hτ : ∀ᵐ ω ∂P, ∀ b₀,
      τ ω (b₀ / M) ≤ (D ω).captureAtM f ((b₀ + 1) * m.devBlockSize none - 1))
    (hcert : ∀ᵐ ω ∂P, ∀ r k, quietSlot (Z₀ ω) (A · ω) (Quiet · ω) k → ∀ b₀, b₀ / M < k →
      ∃ b, b₀ ≤ b ∧ ∃ t, capBlockDelivAtM m f r (fun b => Qidx r b ω) b (D ω) = some t
        ∧ t ≤ τ ω k + c₀)
    (w : Weights) (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)] :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0
        else badTailCost w m.targetLatency L_cap (fun r =>
          max 0 (refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Qidx r b ω) n (D ω)
            + c_lat - L_cap))) N)
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
        * (ENNReal.ofReal (quadTailConst α 1 (2 * W * badTailLinCoeff w m.targetLatency L_cap)
          (4 * W ^ 2 * badTailQuadCoeff w) (s / W - 1)) * ENNReal.ofReal (1 / (1 - ρ)))) := by
  have _ := hD.prob
  have ha : 0 ≤ 2 * W * badTailLinCoeff w m.targetLatency L_cap :=
    mul_nonneg (by positivity) (badTailLinCoeff_nonneg w hcap)
  have hb : 0 ≤ 4 * W ^ 2 * badTailQuadCoeff w :=
    mul_nonneg (by positivity) (badTailQuadCoeff_nonneg w)
  -- Frame `n` is charged the forward wait from the cell after that of its upper block.
  have hshift : ∀ y : ℕ → ℝ≥0∞,
      limsup (fun N : ℕ =>
        (∑ n ∈ range N, y (frameUpperBlock m maxGridLat n / M + 1)) / (N : ℝ≥0∞))
        atTop ≤ limsup (fun N : ℕ => (∑ k ∈ range N, y k) / (N : ℝ≥0∞)) atTop := fun y =>
    (limsup_avg_comp_frameUpperBlock_le m maxGridLat hM (fun k => y (k + 1))).trans
      (limsup_avg_comp_add_le y 1)
  have hrate := hasHybridRate_frames_of_limsup_avg hD hB
    (cost := fun ω n => ENNReal.ofReal (quadTail (2 * W * badTailLinCoeff w m.targetLatency L_cap)
      (4 * W ^ 2 * badTailQuadCoeff w) (s / W - 1)
      (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω))
        (frameUpperBlock m maxGridLat n / M + 1))))
    (fun n => (measurable_quadTail_forwardWait hC.measurable_Z₀ hC.measurable_A
      hC.measurableSet_quiet _ _ _ _).aemeasurable)
    (lintegral_limsup_le_of_ae ((ae_limsup_avg_forwardWait_quad_tail_full_regime hC
      (K := s / W - 1) ha hb).mono fun ω hω => (hshift
        (fun k => ENNReal.ofReal (quadTail (2 * W * badTailLinCoeff w m.targetLatency L_cap)
          (4 * W ^ 2 * badTailQuadCoeff w) (s / W - 1)
          (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k)))).trans hω))
  refine hrate.of_ae_le ?_
  filter_upwards [hcert, hτW, hτ, ae_limsup_avg_exp_backwardAge_full_regime hC]
    with ω hcω hτWω hτω hV
  obtain ⟨k₀, hk₀⟩ := exists_exp_le_of_limsup_avg
    (v := fun k => α * ((backwardAge (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k : ℝ)
      + c * cellBacklog (Z₀ ω) (A · ω) k)) ENNReal.ofReal_ne_top hV
  have hinf := exists_forall_of_exp_backwardAge_le hC.alpha_pos (k₀ := k₀) fun k hk =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
      hC.c_nonneg (Nat.cast_nonneg _))) hC.alpha_pos.le)).trans (hk₀ k hk)
  refine ⟨0, ENNReal.zero_ne_top, fun N => ?_⟩
  rw [add_zero]
  refine accruedFrames_mono _ (fun n => ?_) _
  by_cases hg : Good ω n
  · simp only [hg, ↓reduceIte]
    exact zero_le
  · simp only [hg, ↓reduceIte]
    refine badTailCost_le_quadTail_of_le w hcap hW hs fun r => ⟨le_max_left _ _, ?_⟩
    -- The cell after that of the upper block starts at most `W` after the end of its capture.
    have hnext := hτWω (frameUpperBlock m maxGridLat n / M) 1
    simp only [Nat.cast_one, one_mul] at hnext
    have hτ1 : τ ω (frameUpperBlock m maxGridLat n / M + 1) ≤ (D ω).captureAtM f
        ((frameUpperBlock m maxGridLat n + 1) * m.devBlockSize none - 1) + W := by
      linarith only [hnext, hτω (frameUpperBlock m maxGridLat n)]
    have hdom := refAgeFrameDomReal_le_of_quiet_cell (cellOf := (· / M + 1)) (n := n)
      maxGridLat lookahead (r := r) (Q := fun b => Qidx r b ω) (d := D ω) hW.le hc₀ hW.le hτWω
      (fun k hk b₀ hb => hcω r k hk b₀ hb) hτ1 (hinf _)
    refine max_le_max le_rfl ?_
    linarith only [hdom, hslack r]

end Streaming

end Unisono.Solutions.Adaptive
