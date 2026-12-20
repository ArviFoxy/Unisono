/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.Backlog
public import Unisono.Spec.Processes.PauseProcess

@[expose] public noncomputable section

namespace Unisono.Spec.Processes

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The paused time `X` leaves a finite backlog: the paused time that began
in the `n` seconds before true time zero exceeds `n` seconds by a bounded
amount, whatever `n` is. -/
def Tame (X : Time → ℝ) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, X 0 - X (-(n : ℝ)) - n ≤ B

/-- When the paused time never decreases and is tame, the paused time that
began since any earlier true time exceeds the time since then by a bounded
amount. -/
theorem Tame.bddAbove {X : Time → ℝ} (h : Tame X) (hmono : Monotone X) (t : Time) :
    BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)} := by
  obtain ⟨B, hB⟩ := h
  refine ⟨X t - X 0 + B + max 0 t + 1 - t, ?_⟩
  rintro x ⟨s, hs, rfl⟩
  have hn := hB ⌈-s⌉₊
  have h1 : -(⌈-s⌉₊ : ℝ) ≤ s := by
    have := Nat.le_ceil (-s)
    linarith
  have h2 := hmono h1
  have h3 : (⌈-s⌉₊ : ℝ) + s ≤ max 0 s + 1 := by
    rcases le_or_gt 0 (-s) with hneg | hpos
    · have h4 := Nat.ceil_lt_add_one hneg
      have h5 := le_max_left 0 s
      linarith
    · have hz : ⌈-s⌉₊ = 0 := Nat.ceil_eq_zero.mpr hpos.le
      have h5 := le_max_right 0 s
      rw [hz]
      push_cast
      linarith
  have h4 : max 0 s ≤ max 0 t := max_le_max le_rfl hs
  linarith

/-- **The backlog of a tame paused time exists**, at every true time. -/
theorem isBacklog_backlog {X : Time → ℝ} (h : Tame X) (hmono : Monotone X) (t : Time) :
    IsBacklog X t (backlog X t) :=
  isLUB_csSup ⟨0, t, le_rfl, by simp⟩ (h.bddAbove hmono t)

/-- When a host whose paused time is recorded by `X` handles an event that
occurs at true time `t`: after its backlog at `t`. -/
def handledAt (X : Time → ℝ) (t : Time) : Time :=
  t + backlog X t

/-- A host handles an event when it occurs, or later. -/
theorem le_handledAt {X : Time → ℝ} (h : Tame X) (hmono : Monotone X) (t : Time) :
    t ≤ handledAt X t :=
  le_add_of_nonneg_right (isBacklog_backlog h hmono t).nonneg

/-- A host handles its events in the order in which they occur: the true
time at which it handles an event never decreases with the true time of the
event. Events that occur during one pause are handled together when the
pause ends. -/
theorem handledAt_mono {X : Time → ℝ} (h : Tame X) (hmono : Monotone X) :
    Monotone (handledAt X) := fun _ _ hst =>
  (isBacklog_backlog h hmono _).add_le_add hmono (isBacklog_backlog h hmono _) hst

/-- The mean of a number with the Poisson law is its parameter. -/
theorem hasSum_natCast_poisson (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) r := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  convert (hasSum_one_poissonMeasure r).mul_left (r : ℝ) using 1
  · funext k
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp

/-- The mean, as a lower integral, of a number with the Poisson law. -/
theorem lintegral_natCast_poisson (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = ENNReal.ofReal r := by
  have hsum := hasSum_natCast_poisson r
  rw [lintegral_countable']
  have hterm : ∀ n : ℕ, (n : ℝ≥0∞) * poissonMeasure r {n}
      = ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) := by
    intro n
    rw [poissonMeasure_singleton, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]

/-- **The mean of the sum of a function over the pauses of a cell**, as a
lower integral: the rate times the mean of the function for one pause. -/
theorem lintegral_cellSum (rate : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F]
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    ∫⁻ cell, ENNReal.ofReal (cellSum g cell) ∂cellLaw rate F
      = ENNReal.ofReal rate * ∫⁻ z, ENNReal.ofReal (g z) ∂markLaw F := by
  have hmeas : Measurable fun cell : Cell => ENNReal.ofReal (cellSum g cell) :=
    ENNReal.measurable_ofReal.comp (measurable_cellSum hg)
  unfold cellLaw
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ n : ℕ, ∫⁻ ξ : ℕ → ℝ × ℝ, ENNReal.ofReal (cellSum g (n, ξ))
        ∂Measure.infinitePi (fun _ : ℕ => markLaw F)
      = (n : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (g z) ∂markLaw F := by
    intro n
    have hone : ∀ k : ℕ, ∫⁻ ξ : ℕ → ℝ × ℝ, ENNReal.ofReal (g (ξ k))
          ∂Measure.infinitePi (fun _ : ℕ => markLaw F)
        = ∫⁻ z, ENNReal.ofReal (g z) ∂markLaw F := by
      intro k
      have hmap := Measure.infinitePi_map_eval (fun _ : ℕ => markLaw F) k
      calc ∫⁻ ξ : ℕ → ℝ × ℝ, ENNReal.ofReal (g (ξ k))
            ∂Measure.infinitePi (fun _ : ℕ => markLaw F)
          = ∫⁻ z, ENNReal.ofReal (g z)
              ∂(Measure.infinitePi fun _ : ℕ => markLaw F).map (fun ξ => ξ k) :=
            (lintegral_map (ENNReal.measurable_ofReal.comp hg) (measurable_pi_apply k)).symm
        _ = ∫⁻ z, ENNReal.ofReal (g z) ∂markLaw F := by rw [hmap]
    have hsum : ∀ ξ : ℕ → ℝ × ℝ, ENNReal.ofReal (cellSum g (n, ξ))
        = ∑ k ∈ Finset.range n, ENNReal.ofReal (g (ξ k)) := fun ξ =>
      ENNReal.ofReal_sum_of_nonneg fun k _ => hg0 _
    simp_rw [hsum]
    rw [lintegral_finsetSum (f := fun k (ξ : ℕ → ℝ × ℝ) => ENNReal.ofReal (g (ξ k))) _
      fun k _ => ENNReal.measurable_ofReal.comp (hg.comp (measurable_pi_apply k))]
    rw [Finset.sum_congr rfl fun k _ => hone k, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  simp_rw [hinner]
  rw [lintegral_mul_const _ Measurable.of_discrete, lintegral_natCast_poisson]

/-- The lengths of all pauses of a cell, added up. -/
def cellTotal (cell : Cell) : ℝ := cellSum (fun z => max z.2 0) cell

theorem measurable_cellTotal : Measurable cellTotal :=
  measurable_cellSum (measurable_snd.max measurable_const)

theorem cellTotal_nonneg (cell : Cell) : 0 ≤ cellTotal cell :=
  cellSum_nonneg (fun _ => le_max_right _ _) cell

theorem cellSum_le_cellTotal {h : ℝ × ℝ → ℝ} (hh : ∀ z, h z ≤ max z.2 0) (cell : Cell) :
    cellSum h cell ≤ cellTotal cell :=
  Finset.sum_le_sum fun _ _ => hh _

/-- A length drawn from a law of positive lengths is almost surely not
negative. -/
theorem ae_nonneg_of_Iic {F : Measure ℝ} (hF : F (Set.Iic 0) = 0) :
    0 ≤ᵐ[F] fun x : ℝ => x := by
  rw [Filter.EventuallyLE, ae_iff]
  refine measure_mono_null (fun x hx => ?_) hF
  show x ≤ 0
  exact (not_le.mp hx).le

/-- **The mean of the total length of the pauses of a cell**, as a lower
integral: the rate of the pauses times the mean length of a pause. -/
theorem lintegral_cellTotal (rate : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : F (Set.Iic 0) = 0) (hmean : Integrable (fun x : ℝ => x) F) :
    ∫⁻ cell, ENNReal.ofReal (cellTotal cell) ∂cellLaw rate F
      = ENNReal.ofReal (rate * ∫ x, x ∂F) := by
  have hmark : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (max z.2 0) ∂markLaw F
      = ∫⁻ x, ENNReal.ofReal x ∂F := by
    unfold markLaw
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    refine lintegral_congr fun x => ?_
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  unfold cellTotal
  rw [lintegral_cellSum rate F (g := fun z : ℝ × ℝ => max z.2 0)
      (measurable_snd.max measurable_const) fun _ => le_max_right _ _,
    hmark, ← ofReal_integral_eq_lintegral_ofReal hmean (ae_nonneg_of_Iic hF),
    ← ENNReal.ofReal_mul rate.coe_nonneg]

theorem integrable_cellTotal (rate : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : F (Set.Iic 0) = 0) (hmean : Integrable (fun x : ℝ => x) F) :
    Integrable cellTotal (cellLaw rate F) := by
  refine ⟨measurable_cellTotal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall cellTotal_nonneg),
    lintegral_cellTotal rate F hF hmean]
  exact ENNReal.ofReal_lt_top

/-- **The mean of the total length of the pauses of a cell** is the rate of
the pauses times the mean length of a pause. -/
theorem integral_cellTotal (rate : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : F (Set.Iic 0) = 0) (hmean : Integrable (fun x : ℝ => x) F) :
    ∫ cell, cellTotal cell ∂cellLaw rate F = rate * ∫ x, x ∂F := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall cellTotal_nonneg)
    measurable_cellTotal.aestronglyMeasurable, lintegral_cellTotal rate F hF hmean,
    ENNReal.toReal_ofReal]
  exact mul_nonneg rate.coe_nonneg (integral_nonneg_of_ae (ae_nonneg_of_Iic hF))

theorem markIn_le (c : ℤ) (s t : ℝ) (z : ℝ × ℝ) : markIn c s t z ≤ max z.2 0 := by
  unfold markIn
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _

/-- The paused time that begins in the `n` seconds before true time zero is
at most the total length of the pauses of the cells from `-n` to zero. -/
theorem pausedBetween_neg_le (n : ℕ) (ω : Cells) :
    pausedBetween (-(n : ℝ)) 0 ω ≤ ∑ k ∈ Finset.range (n + 1), cellTotal (ω (-(k : ℤ))) := by
  have hfloor : ⌊-(n : ℝ)⌋ = -(n : ℤ) := by rw [Int.floor_neg, Int.ceil_natCast]
  have hsub : Finset.Icc ⌊-(n : ℝ)⌋ ⌊(0 : ℝ)⌋
      ⊆ (Finset.range (n + 1)).image fun k : ℕ => -(k : ℤ) := by
    intro c hc
    rw [hfloor, Int.floor_zero, Finset.mem_Icc] at hc
    rw [Finset.mem_image]
    refine ⟨(-c).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    show -(((-c).toNat : ℕ) : ℤ) = c
    omega
  calc pausedBetween (-(n : ℝ)) 0 ω
      = ∑ c ∈ (Finset.range (n + 1)).image fun k : ℕ => -(k : ℤ),
          cellSum (markIn c (-(n : ℝ)) 0) (ω c) := pausedBetween_eq_sum hsub ω
    _ ≤ ∑ c ∈ (Finset.range (n + 1)).image fun k : ℕ => -(k : ℤ), cellTotal (ω c) :=
        Finset.sum_le_sum fun c _ => cellSum_le_cellTotal (markIn_le c _ _) _
    _ = ∑ k ∈ Finset.range (n + 1), cellTotal (ω (-(k : ℤ))) :=
        Finset.sum_image fun a _ b _ h => by simpa using h

end Unisono.Spec.Processes
