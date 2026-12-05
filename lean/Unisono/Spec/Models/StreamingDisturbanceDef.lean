/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingSplice

/-!
# Disturbance lower-bound curves and compound-Poisson cell probabilities

Shared definitions and analytical lemmas for the end-to-end disturbance lower
bound in `StreamingWorld`:

* `stallSampleCost` and `eventStall`: per-event missed-sample and
  discontinuity lower bound from `StallDiscontinuity.weighted_stall_ge_of_le`,
  left-continuous and monotone in the available quiet duration.
* `expTruncate` and `discreteCellSum`: exact exponential truncation
  `E[g(min L E_λ)]` and its discrete cell-grid minorant
  `exp (-λ * ℓ) * expTruncate λ g (L - ℓ) ≤ discreteCellSum λ ℓ M g L`.
* `hostClearProb` and `linkIdleProb`: stationary probabilities that the sender
  host is clear (`backlogM = 0` at `θ` and zero increment over `(θ, θ + RTT]`)
  and that the sender-to-speaker link has zero pause and outage backlog,
  proved via `Prior.map_spliceHost` and `StreamingIdle`.
* `hostDisturbanceRaw`, `linkSlowDisturbanceRaw`, `jitterDisturbanceRaw`, and
  `disturbanceLowerCurve`: finite convex antitone lower curves combining link
  pauses, burst outages, sender host pauses, and redrawn link jitter.
* `pauseLaw` evaluation lemmas for zero-jump and single-jump events.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation backlogM measurable_backlogM_comp
  pauseLaw sumLaw)

variable {H : Type} {R : ℕ}

/-! ## Stall sample penalty and excess duration -/

/-- Weighted missed-sample + discontinuity lower bound for a stall whose
excess sample duration over the buffered room is `excess`, under continuous
step lower bound `s = 1 - u`. Left-continuous and monotone in `excess`. -/
def stallSampleCost (wM wD u : ℝ) (excess : ℝ) : ℝ :=
  let s := 1 - u
  let slope := min wM (wD / s)
  if 0 < excess then wD + slope * max (excess - 2 * s) 0 else 0

theorem stallSampleCost_nonneg {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu : u < 1)
    (excess : ℝ) : 0 ≤ stallSampleCost wM wD u excess := by
  unfold stallSampleCost
  have hs : 0 < 1 - u := sub_pos.mpr hu
  have hslope : 0 ≤ min wM (wD / (1 - u)) := le_min hwM (div_nonneg hwD hs.le)
  split_ifs
  · exact add_nonneg hwD (mul_nonneg hslope (le_max_right _ _))
  · exact le_rfl

theorem stallSampleCost_of_nonpos (wM wD u : ℝ) {excess : ℝ} (h : excess ≤ 0) :
    stallSampleCost wM wD u excess = 0 := by
  unfold stallSampleCost
  exact ite_eq_right (not_lt.mpr h)

theorem stallSampleCost_mono {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu : u < 1) :
    Monotone (stallSampleCost wM wD u) := by
  intro x y hxy
  have hs : 0 < 1 - u := sub_pos.mpr hu
  have hslope : 0 ≤ min wM (wD / (1 - u)) := le_min hwM (div_nonneg hwD hs.le)
  by_cases hx : 0 < x
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    unfold stallSampleCost
    rw [ite_eq_left hx, ite_eq_left hy]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hslope)
    exact max_le_max (by linarith) le_rfl
  · rw [stallSampleCost_of_nonpos wM wD u (not_lt.mp hx)]
    exact stallSampleCost_nonneg hwM hwD hu y

theorem stallSampleCost_le_linear {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu : u < 1)
    (excess : ℝ) : stallSampleCost wM wD u excess ≤ wD + wM * max excess 0 := by
  unfold stallSampleCost
  have hs : 0 < 1 - u := sub_pos.mpr hu
  have hmin : min wM (wD / (1 - u)) ≤ wM := min_le_left _ _
  have hmin0 : 0 ≤ min wM (wD / (1 - u)) := le_min hwM (div_nonneg hwD hs.le)
  split_ifs with h
  · have hm : max (excess - 2 * (1 - u)) 0 ≤ max excess 0 :=
      max_le_max (by linarith) le_rfl
    have h1 : min wM (wD / (1 - u)) * max (excess - 2 * (1 - u)) 0
        ≤ wM * max excess 0 :=
      (mul_le_mul_of_nonneg_left hm hmin0).trans
        (mul_le_mul_of_nonneg_right hmin (le_max_right _ _))
    linarith
  · exact add_nonneg hwD (mul_nonneg hwM (le_max_right _ _))

theorem measurable_stallSampleCost (wM wD u : ℝ) : Measurable (stallSampleCost wM wD u) := by
  unfold stallSampleCost
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.add
      (measurable_const.mul ((measurable_id.sub measurable_const).max measurable_const)))
    measurable_const

/-- `stallSampleCost` is left-continuous at every point `x : ℝ`. -/
theorem tendsto_stallSampleCost_left (wM wD u : ℝ) {a : ℕ → ℝ} {x : ℝ}
    (hle : ∀ n, a n ≤ x) (hlim : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => stallSampleCost wM wD u (a n)) atTop (𝓝 (stallSampleCost wM wD u x)) := by
  by_cases hx : 0 < x
  · have hev : ∀ᶠ n in atTop, 0 < a n := hlim.eventually (Ioi_mem_nhds hx)
    have hcont : Tendsto (fun n => wD + min wM (wD / (1 - u)) * max (a n - 2 * (1 - u)) 0)
        atTop (𝓝 (wD + min wM (wD / (1 - u)) * max (x - 2 * (1 - u)) 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((hlim.sub tendsto_const_nhds).max tendsto_const_nhds))
    unfold stallSampleCost
    rw [ite_eq_left hx]
    refine hcont.congr' (hev.mono fun n hn => ?_)
    exact (ite_eq_left hn).symm
  · have hle0 : x ≤ 0 := not_lt.mp hx
    have h0 : ∀ n, stallSampleCost wM wD u (a n) = 0 := fun n =>
      stallSampleCost_of_nonpos wM wD u ((hle n).trans hle0)
    rw [stallSampleCost_of_nonpos wM wD u hle0]
    simp_rw [h0]
    exact tendsto_const_nhds

/-- Excess sample duration of a disturbance of available length `L` against
buffered room `B` and extra time offset `off` (zero for link disturbances,
small clock-drift term for sender host pauses). -/
def eventExcess (m : Told H R) (u B off L : ℝ) : ℝ :=
  m.rate * ((1 - u) * Real.exp (-m.clockTolerance) * L
    - Real.exp m.clockTolerance * B - off)
    - (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance))

theorem eventExcess_mono_L (m : Told H R) {u : ℝ} (hu : u < 1) (B off : ℝ) :
    Monotone (eventExcess m u B off) := by
  intro L₁ L₂ hL
  unfold eventExcess
  have hc : 0 ≤ m.rate * ((1 - u) * Real.exp (-m.clockTolerance)) :=
    mul_nonneg m.rate_pos.le (mul_nonneg (sub_pos.mpr hu).le (Real.exp_pos _).le)
  nlinarith

theorem eventExcess_antitone_B (m : Told H R) (u off L : ℝ) :
    Antitone (fun B => eventExcess m u B off L) := by
  intro B₁ B₂ hB
  unfold eventExcess
  have hc : 0 ≤ m.rate * Real.exp m.clockTolerance := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  nlinarith

theorem eventExcess_antitone_off (m : Told H R) (u B L : ℝ) :
    Antitone (fun off => eventExcess m u B off L) := by
  intro o₁ o₂ ho
  unfold eventExcess
  nlinarith [m.rate_pos]

theorem eventExcess_nonpos_of_L_nonpos (m : Told H R) {u B off L : ℝ}
    (hu : u < 1) (hB : 0 ≤ B) (hoff : 0 ≤ off) (hL : L ≤ 0) :
    eventExcess m u B off L ≤ 0 := by
  unfold eventExcess
  have hs : 0 < 1 - u := sub_pos.mpr hu
  have h1 : (1 - u) * Real.exp (-m.clockTolerance) * L ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.le (Real.exp_pos _).le) hL
  have h2 : 0 ≤ Real.exp m.clockTolerance * B := mul_nonneg (Real.exp_pos _).le hB
  have h3 : 0 < 3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance) := by positivity
  nlinarith [m.rate_pos]

/-- `ℝ≥0∞`-valued stall cost of one disturbance of length `L`. -/
def eventStall (m : Told H R) (wM wD u B off L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (stallSampleCost wM wD u (eventExcess m u B off L))

/-- Capped `ℝ≥0∞`-valued stall cost of one disturbance of length `L`. -/
def eventStallCap (m : Told H R) (wM wD u C_cap B off L : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal C_cap) (eventStall m wM wD u B off L)

theorem eventStall_zero_of_L_nonpos (m : Told H R) {wM wD u B off L : ℝ}
    (hu : u < 1) (hB : 0 ≤ B) (hoff : 0 ≤ off) (hL : L ≤ 0) :
    eventStall m wM wD u B off L = 0 := by
  unfold eventStall
  rw [stallSampleCost_of_nonpos wM wD u (eventExcess_nonpos_of_L_nonpos m hu hB hoff hL),
    ENNReal.ofReal_zero]

theorem eventStall_mono_L (m : Told H R) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hu : u < 1) (B off : ℝ) : Monotone (eventStall m wM wD u B off) :=
  fun _ _ hL => ENNReal.ofReal_le_ofReal
    (stallSampleCost_mono hwM hwD hu (eventExcess_mono_L m hu B off hL))

theorem eventStall_antitone_B (m : Told H R) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hu : u < 1) (off L : ℝ) : Antitone (fun B => eventStall m wM wD u B off L) :=
  fun _ _ hB => ENNReal.ofReal_le_ofReal
    (stallSampleCost_mono hwM hwD hu (eventExcess_antitone_B m u off L hB))

theorem eventStallCap_mono_L (m : Told H R) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hu : u < 1) (C_cap B off : ℝ) : Monotone (eventStallCap m wM wD u C_cap B off) :=
  fun _ _ hL => min_le_min le_rfl (eventStall_mono_L m hwM hwD hu B off hL)

theorem eventStallCap_zero_of_L_nonpos (m : Told H R) {wM wD u C_cap B off L : ℝ}
    (hu : u < 1) (hB : 0 ≤ B) (hoff : 0 ≤ off) (hL : L ≤ 0) :
    eventStallCap m wM wD u C_cap B off L = 0 := by
  unfold eventStallCap
  rw [eventStall_zero_of_L_nonpos m hu hB hoff hL, min_eq_right zero_le]

theorem measurable_eventStall (m : Told H R) (wM wD u B off : ℝ) :
    Measurable (eventStall m wM wD u B off) := by
  unfold eventStall eventExcess
  exact (measurable_stallSampleCost wM wD u).comp
    ((measurable_const.mul
      (((measurable_const.mul measurable_id).sub measurable_const).sub measurable_const)).sub
      measurable_const) |>.ennreal_ofReal

theorem measurable_eventStallCap (m : Told H R) (wM wD u C_cap B off : ℝ) :
    Measurable (eventStallCap m wM wD u C_cap B off) :=
  measurable_const.min (measurable_eventStall m wM wD u B off)

/-! ## Exponential truncation and discrete cell-grid minorant -/

/-- Exact expectation `E[g (min L E_λ)]` for an `Exp(lam)` waiting time `E_λ`.
Equals `g L` when `lam = 0` and `L > 0`. -/
def expTruncate (lam : ℝ) (g : ℝ → ℝ≥0∞) (L : ℝ) : ℝ≥0∞ :=
  if L ≤ 0 then 0
  else ENNReal.ofReal (Real.exp (-lam * L)) * g L
    + ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume

/-- Discrete geometric cell-offset truncation sum for grid size `ℓ` and horizon
`M` cells (`1 ≤ M`). -/
def discreteCellSum (lam ℓ : ℝ) (M : ℕ) (g : ℝ → ℝ≥0∞) (L : ℝ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.Ico 1 M,
      ENNReal.ofReal (Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ)))
        * g (min L (((k - 1 : ℕ) : ℝ) * ℓ)))
    + ENNReal.ofReal (Real.exp (-lam * ((M - 1 : ℕ) : ℝ) * ℓ))
        * g (min L (((M - 1 : ℕ) : ℝ) * ℓ))

theorem expTruncate_mono_fn (lam : ℝ) {g₁ g₂ : ℝ → ℝ≥0∞} (hle : ∀ t, g₁ t ≤ g₂ t) (L : ℝ) :
    expTruncate lam g₁ L ≤ expTruncate lam g₂ L := by
  unfold expTruncate
  split_ifs
  · exact le_rfl
  · exact add_le_add (mul_le_mul_right (hle L) _)
      (setLIntegral_mono' measurableSet_Ioo fun t _ => mul_le_mul_right (hle t) _)

/-! ## Helper: exact Lebesgue integral of `lam * exp (-lam * t)` on `(a, b)` -/

theorem lintegral_exp_density_Ioo {lam a b : ℝ} (hlam : 0 ≤ lam) (hab : a ≤ b) :
    ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (lam * Real.exp (-lam * t)) ∂volume
      = ENNReal.ofReal (Real.exp (-lam * a) - Real.exp (-lam * b)) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => -Real.exp (-lam * x)) (lam * Real.exp (-lam * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun x => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun x => Real.exp (-lam * x)) (Real.exp (-lam * t) * (-lam)) t :=
      h1.exp
    have h3 := h2.neg
    convert h3 using 1
    ring
  have hcont : Continuous fun t => lam * Real.exp (-lam * t) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint : IntegrableOn (fun t => lam * Real.exp (-lam * t)) (Set.Ioo a b) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : ∀ t, 0 ≤ lam * Real.exp (-lam * t) := fun t => mul_nonneg hlam (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

theorem expTruncate_le_self' {lam : ℝ} (hlam : 0 ≤ lam) {g : ℝ → ℝ≥0∞} (hg : Monotone g) (L : ℝ) :
    expTruncate lam g L ≤ g L := by
  unfold expTruncate
  split_ifs with hL
  · exact zero_le
  · have hLpos : 0 < L := not_le.mp hL
    have hint_le : ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume
        ≤ ENNReal.ofReal (1 - Real.exp (-lam * L)) * g L := by
      calc ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume
          ≤ ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g L ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_right (hg ht.2.le) _
        _ = (∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) ∂volume) * g L :=
            lintegral_mul_const _ (by fun_prop)
        _ = ENNReal.ofReal (1 - Real.exp (-lam * L)) * g L := by
            rw [lintegral_exp_density_Ioo hlam hLpos.le, mul_zero, Real.exp_zero]
    have hsum : ENNReal.ofReal (Real.exp (-lam * L)) + ENNReal.ofReal (1 - Real.exp (-lam * L)) = 1 := by
      have h1 : Real.exp (-lam * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
      simp
    calc ENNReal.ofReal (Real.exp (-lam * L)) * g L
          + ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume
        ≤ ENNReal.ofReal (Real.exp (-lam * L)) * g L
            + ENNReal.ofReal (1 - Real.exp (-lam * L)) * g L := add_le_add le_rfl hint_le
      _ = (ENNReal.ofReal (Real.exp (-lam * L)) + ENNReal.ofReal (1 - Real.exp (-lam * L))) * g L :=
          (add_mul _ _ _).symm
      _ = g L := by rw [hsum, one_mul]

/-- **Discrete cell-grid minorant of `expTruncate`:** for any grid size `ℓ > 0`
and horizon `M ≥ 1` with `L ≤ (M - 1) * ℓ`, shifting `g` left by `ℓ` is bounded
above by `discreteCellSum` with only a factor `exp (-lam * ℓ)`. -/
theorem exp_mul_expTruncate_le_discreteCellSum {lam ℓ : ℝ} (hlam : 0 ≤ lam) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {g : ℝ → ℝ≥0∞} (hg : Monotone g) (hg0 : ∀ t ≤ 0, g t = 0)
    {L : ℝ} (hLM : L ≤ ((M - 1 : ℕ) : ℝ) * ℓ) :
    ENNReal.ofReal (Real.exp (-lam * ℓ)) * expTruncate lam g (L - ℓ)
      ≤ discreteCellSum lam ℓ M g L := by
  by_cases hL : L - ℓ ≤ 0
  · unfold expTruncate
    rw [ite_eq_left hL, mul_zero]
    exact zero_le
  · have hLgt : ℓ < L := by linarith [not_le.mp hL]
    have hLpos : 0 < L := lt_trans hℓ hLgt
    unfold expTruncate
    rw [ite_eq_right hL, mul_add]
    -- Rewrite the shifted `Ioo 0 (L - ℓ)` integral as an `Ioo ℓ L` integral!
    have hshift : ENNReal.ofReal (Real.exp (-lam * ℓ))
          * ∫⁻ u in Set.Ioo 0 (L - ℓ), ENNReal.ofReal (lam * Real.exp (-lam * u)) * g u ∂volume
        = ∫⁻ t in Set.Ioo ℓ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      have hadd := MeasureTheory.lintegral_add_right_eq_self (μ := volume)
        (f := fun t => (Set.Ioo ℓ L).indicator
          (fun t => ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ)) t) ℓ
      rw [← hadd]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Set.Ioo 0 (L - ℓ)
      · have hu' : u + ℓ ∈ Set.Ioo ℓ L := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', add_sub_cancel_right, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        rw [show lam * Real.exp (-lam * (u + ℓ)) = Real.exp (-lam * ℓ) * (lam * Real.exp (-lam * u)) by
          rw [show -lam * (u + ℓ) = -lam * ℓ + -lam * u by ring, Real.exp_add]; ring]
      · have hu' : u + ℓ ∉ Set.Ioo ℓ L := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    rw [hshift]
    have hfirst : ENNReal.ofReal (Real.exp (-lam * ℓ))
          * (ENNReal.ofReal (Real.exp (-lam * (L - ℓ))) * g (L - ℓ))
        = ENNReal.ofReal (Real.exp (-lam * L)) * g (L - ℓ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have harg : -lam * ℓ + -lam * (L - ℓ) = -lam * L := by ring
      rw [harg]
    rw [hfirst]
    -- Extend `Ioo ℓ L` to `Ioo 0 ((M - 1) * ℓ)` via `g (t - ℓ) = 0` on `(0, ℓ]` and
    -- `g (min (L - ℓ) (t - ℓ))` on `[L, (M - 1) * ℓ]`.
    have hsplit : ENNReal.ofReal (Real.exp (-lam * L)) * g (L - ℓ)
          + ∫⁻ t in Set.Ioo ℓ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ) ∂volume
        = (∫⁻ t in Set.Ioo 0 (((M - 1 : ℕ) : ℝ) * ℓ),
              ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (min (L - ℓ) (t - ℓ)) ∂volume)
          + ENNReal.ofReal (Real.exp (-lam * ((M - 1 : ℕ) : ℝ) * ℓ)) * g (L - ℓ) := by
      set R_end : ℝ := ((M - 1 : ℕ) : ℝ) * ℓ
      have hI1 : ∫⁻ t in Set.Ioo 0 ℓ,
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (min (L - ℓ) (t - ℓ)) ∂volume = 0 :=
        setLIntegral_eq_zero measurableSet_Ioo fun t ht => by
          simp only [Pi.zero_apply]
          rw [hg0 (min (L - ℓ) (t - ℓ)) (min_le_right _ _ |>.trans (by linarith [ht.2])), mul_zero]
      have hI2 : ∫⁻ t in Set.Ioo ℓ L,
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (min (L - ℓ) (t - ℓ)) ∂volume
          = ∫⁻ t in Set.Ioo ℓ L,
              ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
          rw [min_eq_right (by linarith [ht.2])]
      have hI3 : ∫⁻ t in Set.Ioo L R_end,
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (min (L - ℓ) (t - ℓ)) ∂volume
          = ENNReal.ofReal (Real.exp (-lam * L) - Real.exp (-lam * R_end)) * g (L - ℓ) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht => by
              rw [min_eq_left (by linarith [ht.1])]),
            lintegral_mul_const _ (by fun_prop), lintegral_exp_density_Ioo hlam hLM]
      have hdiff : (Set.Ioo 0 R_end) \ (Set.Ioo 0 ℓ ∪ Set.Ioo ℓ L ∪ Set.Ioo L R_end)
          ⊆ ({ℓ, L} : Set ℝ) := by
        intro t ⟨ht, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, not_or] at hnot
        by_cases h1 : t = ℓ
        · exact Or.inl h1
        · by_cases h2 : t = L
          · exact Or.inr h2
          · exfalso
            rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
            · exact hnot.1.1 ⟨ht.1, hlt1⟩
            · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
              · exact hnot.1.2 ⟨hgt1, hlt2⟩
              · exact hnot.2 ⟨hgt2, ht.2⟩
      have hsub : Set.Ioo 0 ℓ ∪ Set.Ioo ℓ L ∪ Set.Ioo L R_end ⊆ Set.Ioo 0 R_end := by
        rintro t ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans (hLgt.trans_le hLM)⟩
        · exact ⟨hℓ.trans h1, h2.trans_le hLM⟩
        · exact ⟨hLpos.trans h1, h2⟩
      have hae_part : (Set.Ioo 0 R_end : Set ℝ)
          =ᵐ[volume] Set.Ioo 0 ℓ ∪ Set.Ioo ℓ L ∪ Set.Ioo L R_end := by
        rw [MeasureTheory.ae_eq_set]
        exact ⟨measure_mono_null hdiff ((Set.to_countable ({ℓ, L} : Set ℝ)).measure_zero volume),
          measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp)⟩
      rw [setLIntegral_congr hae_part,
        lintegral_union (measurableSet_Ioo) (Set.disjoint_left.mpr fun t h1 h2 => by
          rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h2.1]),
        lintegral_union (measurableSet_Ioo) (Set.disjoint_left.mpr fun t h1 h2 => by
          linarith [h1.2, h2.1]),
        hI1, zero_add, hI2, hI3]
      have hadd_exp : ENNReal.ofReal (Real.exp (-lam * R_end))
            + ENNReal.ofReal (Real.exp (-lam * L) - Real.exp (-lam * R_end))
          = ENNReal.ofReal (Real.exp (-lam * L)) := by
        have hle : Real.exp (-lam * R_end) ≤ Real.exp (-lam * L) :=
          Real.exp_le_exp.mpr (by nlinarith)
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
        congr 1; ring
      have hRmul : -lam * ((M - 1 : ℕ) : ℝ) * ℓ = -lam * R_end := by simp only [R_end]; ring
      rw [hRmul]
      calc ENNReal.ofReal (Real.exp (-lam * L)) * g (L - ℓ)
            + ∫⁻ t in Set.Ioo ℓ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ) ∂volume
          = (ENNReal.ofReal (Real.exp (-lam * R_end))
              + ENNReal.ofReal (Real.exp (-lam * L) - Real.exp (-lam * R_end))) * g (L - ℓ)
            + ∫⁻ t in Set.Ioo ℓ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ) ∂volume := by
              rw [hadd_exp]
        _ = (∫⁻ t in Set.Ioo ℓ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (t - ℓ) ∂volume
              + ENNReal.ofReal (Real.exp (-lam * L) - Real.exp (-lam * R_end)) * g (L - ℓ))
            + ENNReal.ofReal (Real.exp (-lam * R_end)) * g (L - ℓ) := by
              rw [add_mul]; ac_rfl
    rw [hsplit]
    unfold discreteCellSum
    refine add_le_add ?_ ?_
    · -- Compare the `Ioo 0 ((M - 1) * ℓ)` integral with the finite sum over `k ∈ Ico 1 M`.
      have hpart_cell : ∀ n : ℕ,
          ∫⁻ t in Set.Ioo 0 ((n : ℝ) * ℓ),
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (min (L - ℓ) (t - ℓ)) ∂volume
            ≤ ∑ k ∈ Finset.range n,
                ENNReal.ofReal (Real.exp (-lam * (k : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ)))
                  * g (min L ((k : ℝ) * ℓ)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hle1 : (0 : ℝ) ≤ (n : ℝ) * ℓ := by positivity
          have hlt2 : (n : ℝ) * ℓ < ((n + 1 : ℕ) : ℝ) * ℓ := by push_cast; linarith
          have hsub : Set.Ioo 0 ((n : ℝ) * ℓ) ∪ Set.Ioo ((n : ℝ) * ℓ) (((n + 1 : ℕ) : ℝ) * ℓ)
              ⊆ Set.Ioo 0 (((n + 1 : ℕ) : ℝ) * ℓ) := by
            rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hlt2⟩
            · exact ⟨hle1.trans_lt h1, h2⟩
          have hdiff : Set.Ioo 0 (((n + 1 : ℕ) : ℝ) * ℓ)
              \ (Set.Ioo 0 ((n : ℝ) * ℓ) ∪ Set.Ioo ((n : ℝ) * ℓ) (((n + 1 : ℕ) : ℝ) * ℓ))
              ⊆ {((n : ℝ) * ℓ)} := by
            intro t ⟨ht, hnot⟩
            simp only [Set.mem_union, Set.mem_Ioo, not_or] at hnot
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hnot.1 ⟨ht.1, hlt⟩
            · exact hnot.2 ⟨hgt, ht.2⟩
          have hsub_ae : (Set.Ioo 0 (((n + 1 : ℕ) : ℝ) * ℓ) : Set ℝ)
              =ᵐ[volume] Set.Ioo 0 ((n : ℝ) * ℓ) ∪ Set.Ioo ((n : ℝ) * ℓ) (((n + 1 : ℕ) : ℝ) * ℓ) := by
            rw [MeasureTheory.ae_eq_set]
            exact ⟨measure_mono_null hdiff (by simp),
              measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp)⟩
          rw [setLIntegral_congr hsub_ae,
            lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]),
            Finset.sum_range_succ]
          refine add_le_add ih ?_
          have hstep_le : ∫⁻ t in Set.Ioo ((n : ℝ) * ℓ) (((n + 1 : ℕ) : ℝ) * ℓ),
                ENNReal.ofReal (lam * Real.exp (-lam * t)) * g (min (L - ℓ) (t - ℓ)) ∂volume
              ≤ (∫⁻ t in Set.Ioo ((n : ℝ) * ℓ) (((n + 1 : ℕ) : ℝ) * ℓ),
                  ENNReal.ofReal (lam * Real.exp (-lam * t)) ∂volume) * g (min L ((n : ℝ) * ℓ)) := by
            rw [← lintegral_mul_const _ (by fun_prop)]
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_right (hg ?_) _
            have hle_t : t - ℓ ≤ (n : ℝ) * ℓ := by push_cast at ht; linarith [ht.2]
            exact min_le_min (by linarith) hle_t
          refine hstep_le.trans_eq ?_
          rw [lintegral_exp_density_Ioo hlam (by push_cast; linarith)]
          congr 2
          push_cast
          rw [show -lam * (((n : ℝ) + 1) * ℓ) = (-lam * (n : ℝ) * ℓ) + (-lam * ℓ) by ring,
            Real.exp_add, show -lam * ((n : ℝ) * ℓ) = -lam * (n : ℝ) * ℓ by ring]
          ring
      have hsum_eq : ∑ k ∈ Finset.range (M - 1),
            ENNReal.ofReal (Real.exp (-lam * (k : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ)))
              * g (min L ((k : ℝ) * ℓ))
          = ∑ k ∈ Finset.Ico 1 M,
              ENNReal.ofReal (Real.exp (-lam * ((k - 1 : ℕ) : ℝ) * ℓ) * (1 - Real.exp (-lam * ℓ)))
                * g (min L (((k - 1 : ℕ) : ℝ) * ℓ)) := by
        refine Finset.sum_nbij (fun k => k + 1)
          (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun a _ b _ h => by dsimp only at h; omega)
          (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
            by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun k _ => by simp)
      rw [← hsum_eq]
      exact hpart_cell (M - 1)
    · -- Compare the tail term: `g (L - ℓ) ≤ g (min L ((M - 1) * ℓ))`.
      exact mul_le_mul_right (hg (le_min (by linarith) (by linarith))) _

/-- Monotone convergence of shifted `expTruncate` for `eventStallCap` as the
grid spacing `ℓ n = ℓ₀ / (n + 1) → 0⁺`. -/
theorem tendsto_expTruncate_eventStallCap (m : Told H R) {wM wD u C_cap lam B off : ℝ}
    (hu : u < 1) (hlam : 0 ≤ lam)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {ℓ : ℕ → ℝ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0)) (L : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-lam * ℓ n))
        * expTruncate lam (eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n)) (L - c₂ * ℓ n))
      atTop (𝓝 (expTruncate lam (eventStallCap m wM wD u C_cap B off) L)) := by
  have hexp_lim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-lam * ℓ n))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (-lam) * ℓ n) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := -lam)).mul hℓ_lim
      simpa using this
    have h1 : Tendsto (fun n => Real.exp ((-lam) * ℓ n)) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp h0
      simpa only [Function.comp_def, Real.exp_zero] using this
    have h2 : Tendsto (fun n => ENNReal.ofReal (Real.exp ((-lam) * ℓ n))) atTop (𝓝 (ENNReal.ofReal 1)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    simpa only [ENNReal.ofReal_one] using h2
  have hpoint_lim : ∀ t : ℝ,
      Tendsto (fun n => eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) t)
        atTop (𝓝 (eventStallCap m wM wD u C_cap B off t)) := fun t => by
    unfold eventStallCap eventStall
    have hle : ∀ n, eventExcess m u B (off + c₁ * ℓ n) t ≤ eventExcess m u B off t := fun n =>
      eventExcess_antitone_off m u B t (by nlinarith [hℓ0 n])
    have hlim : Tendsto (fun n => eventExcess m u B (off + c₁ * ℓ n) t)
        atTop (𝓝 (eventExcess m u B off t)) := by
      unfold eventExcess
      have h1 : Tendsto (fun n => off + c₁ * ℓ n) atTop (𝓝 off) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hℓ_lim)
      exact ((tendsto_const_nhds.sub h1).const_mul m.rate).sub tendsto_const_nhds
    exact tendsto_const_nhds.min (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_stallSampleCost_left wM wD u hle hlim))
  have hexp_lim_inner :
      Tendsto (fun n => expTruncate lam (eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n)) (L - c₂ * ℓ n))
        atTop (𝓝 (expTruncate lam (eventStallCap m wM wD u C_cap B off) L)) := by
    by_cases hL : L ≤ 0
    · have h0 : ∀ n, expTruncate lam (eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n)) (L - c₂ * ℓ n) = 0 :=
        fun n => by unfold expTruncate; exact ite_eq_left (by nlinarith [hℓ0 n])
      unfold expTruncate
      rw [ite_eq_left hL]
      have heq : (fun n => if L - c₂ * ℓ n ≤ 0 then (0 : ℝ≥0∞) else
            ENNReal.ofReal (Real.exp (-lam * (L - c₂ * ℓ n)))
              * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) (L - c₂ * ℓ n)
            + ∫⁻ t in Set.Ioo 0 (L - c₂ * ℓ n),
                ENNReal.ofReal (lam * Real.exp (-lam * t))
                  * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) t ∂volume) = fun _ => 0 :=
        funext fun n => h0 n
      rw [heq]
      exact tendsto_const_nhds
    · have hLpos : 0 < L := not_le.mp hL
      have hLlim : Tendsto (fun n => L - c₂ * ℓ n) atTop (𝓝 L) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hℓ_lim)
      have hev : ∀ᶠ n in atTop, 0 < L - c₂ * ℓ n := hLlim.eventually (Ioi_mem_nhds hLpos)
      -- First term: `exp(-lam*(L - c₂*ℓ n)) * eventStallCap ... (L - c₂*ℓ n)`
      have hterm1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-lam * (L - c₂ * ℓ n)))
            * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) (L - c₂ * ℓ n))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-lam * L))
            * eventStallCap m wM wD u C_cap B off L)) := by
        have hA : Tendsto (fun n => ENNReal.ofReal (Real.exp (-lam * (L - c₂ * ℓ n))))
            atTop (𝓝 (ENNReal.ofReal (Real.exp (-lam * L)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hLlim))
        have hB : Tendsto (fun n => eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) (L - c₂ * ℓ n))
            atTop (𝓝 (eventStallCap m wM wD u C_cap B off L)) := by
          unfold eventStallCap eventStall
          have hle : ∀ n, eventExcess m u B (off + c₁ * ℓ n) (L - c₂ * ℓ n)
              ≤ eventExcess m u B off L := fun n =>
            (eventExcess_mono_L m hu B (off + c₁ * ℓ n) (by nlinarith [hℓ0 n])).trans
              (eventExcess_antitone_off m u B L (by nlinarith [hℓ0 n]))
          have hlim : Tendsto (fun n => eventExcess m u B (off + c₁ * ℓ n) (L - c₂ * ℓ n))
              atTop (𝓝 (eventExcess m u B off L)) := by
            unfold eventExcess
            have h1 : Tendsto (fun n => off + c₁ * ℓ n) atTop (𝓝 off) := by
              simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hℓ_lim)
            exact ((((tendsto_const_nhds.mul hLlim).sub tendsto_const_nhds).sub h1).const_mul m.rate).sub
              tendsto_const_nhds
          exact tendsto_const_nhds.min (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_stallSampleCost_left wM wD u hle hlim))
        exact ENNReal.Tendsto.mul hA (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hB
          (Or.inr ENNReal.ofReal_ne_top)
      -- Second term: dominated convergence on `Ioo 0 L` with integrable bound
      -- `ENNReal.ofReal (lam * exp (-lam * t)) * ENNReal.ofReal C_cap`.
      have hterm2 : Tendsto (fun n => ∫⁻ t in Set.Ioo 0 (L - c₂ * ℓ n),
            ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) t ∂volume)
          atTop (𝓝 (∫⁻ t in Set.Ioo 0 L,
            ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u C_cap B off t ∂volume)) := by
        let fn : ℕ → ℝ → ℝ≥0∞ := fun n t =>
          (Set.Ioo 0 (L - c₂ * ℓ n)).indicator
            (fun t => ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) t) t
        let f_lim : ℝ → ℝ≥0∞ := fun t =>
          (Set.Ioo 0 L).indicator
            (fun t => ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u C_cap B off t) t
        let bound : ℝ → ℝ≥0∞ := fun t =>
          (Set.Ioo 0 L).indicator
            (fun t => ENNReal.ofReal (lam * Real.exp (-lam * t)) * ENNReal.ofReal C_cap) t
        have hrew : ∀ n, ∫⁻ t in Set.Ioo 0 (L - c₂ * ℓ n),
              ENNReal.ofReal (lam * Real.exp (-lam * t))
                * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) t ∂volume
            = ∫⁻ t, fn n t ∂volume := fun n => (lintegral_indicator measurableSet_Ioo _).symm
        have hrew_lim : ∫⁻ t in Set.Ioo 0 L,
              ENNReal.ofReal (lam * Real.exp (-lam * t))
                * eventStallCap m wM wD u C_cap B off t ∂volume
            = ∫⁻ t, f_lim t ∂volume := (lintegral_indicator measurableSet_Ioo _).symm
        simp_rw [hrew]; rw [hrew_lim]
        refine MeasureTheory.tendsto_lintegral_of_dominated_convergence bound
          (fun n => ((by fun_prop : Measurable fun t => ENNReal.ofReal (lam * Real.exp (-lam * t))).mul
            (measurable_eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n))).indicator measurableSet_Ioo)
          (fun n => Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioo 0 (L - c₂ * ℓ n)
            · have htL : t ∈ Set.Ioo 0 L := ⟨ht.1, lt_of_lt_of_le ht.2 (by nlinarith [hℓ0 n])⟩
              simp only [fn, bound, Set.indicator_of_mem ht, Set.indicator_of_mem htL]
              exact mul_le_mul_right (min_le_left _ _) _
            · simp only [fn, Set.indicator_of_notMem ht]; exact zero_le)
          ?_ ?_
        · rw [lintegral_indicator measurableSet_Ioo,
            lintegral_mul_const _ (by fun_prop), lintegral_exp_density_Ioo hlam hLpos.le]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        · refine Eventually.of_forall fun t => ?_
          by_cases ht : t ∈ Set.Ioo 0 L
          · have hevt : ∀ᶠ n in atTop, t ∈ Set.Ioo 0 (L - c₂ * ℓ n) :=
              (hLlim.eventually (Ioi_mem_nhds ht.2)).mono fun n hn => ⟨ht.1, hn⟩
            have h1 : Tendsto (fun n => ENNReal.ofReal (lam * Real.exp (-lam * t))
                  * eventStallCap m wM wD u C_cap B (off + c₁ * ℓ n) t)
                atTop (𝓝 (ENNReal.ofReal (lam * Real.exp (-lam * t))
                  * eventStallCap m wM wD u C_cap B off t)) :=
              ENNReal.Tendsto.const_mul (hpoint_lim t) (Or.inr ENNReal.ofReal_ne_top)
            simp only [f_lim, Set.indicator_of_mem ht]
            refine h1.congr' (hevt.mono fun n hn => ?_)
            simp only [fn, Set.indicator_of_mem hn]
          · have hnot : ∀ n, t ∉ Set.Ioo 0 (L - c₂ * ℓ n) := fun n h =>
              ht ⟨h.1, lt_of_lt_of_le h.2 (by nlinarith [hℓ0 n])⟩
            have hfn0 : ∀ n, fn n t = 0 := fun n => Set.indicator_of_notMem (hnot n) _
            simp_rw [hfn0]
            simp only [f_lim, Set.indicator_of_notMem ht]
            exact tendsto_const_nhds
      unfold expTruncate
      rw [ite_eq_right hL]
      refine (hterm1.add hterm2).congr' (hev.mono fun n hn => ?_)
      exact (ite_eq_right (not_le.mpr hn)).symm
  simpa using ENNReal.Tendsto.mul hexp_lim (Or.inl one_ne_zero) hexp_lim_inner (Or.inr ENNReal.one_ne_top)

/-! ## `pauseLaw` evaluation lemmas -/

theorem pauseLaw_singleton_zero {count : ℝ≥0} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hFpos : F (Set.Iic 0) = 0) :
    pauseLaw count F {0} = ENNReal.ofReal (Real.exp (-(count : ℝ))) := by
  have hsum_zero : ∀ n : ℕ, 1 ≤ n → sumLaw F n {0} = 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        change (Measure.dirac 0 ∗ F) {0} = 0
        rw [Measure.dirac_conv]
        simp only [zero_add, Measure.map_id']
        exact measure_mono_null (Set.singleton_subset_iff.mpr le_rfl) hFpos
      | succ n =>
        change (sumLaw F (n + 1) ∗ F) {0} = 0
        have hadd_m : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
        have hconv : (sumLaw F (n + 1) ∗ F) (Set.Iic 0) = 0 := by
          have hnn : ∀ k, sumLaw F k (Set.Iio 0) = 0 := by
            intro k
            induction k with
            | zero => simp [sumLaw]
            | succ k ihk =>
              change (sumLaw F k ∗ F) (Set.Iio 0) = 0
              rw [Measure.conv, Measure.map_apply hadd_m measurableSet_Iio]
              have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio 0
                  ⊆ (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) := by
                rintro ⟨a, b⟩ hab
                simp only [Set.mem_preimage, Set.mem_Iio] at hab
                by_cases ha : a < 0
                · exact Or.inl ⟨ha, trivial⟩
                · exact Or.inr ⟨trivial, show b < 0 by linarith⟩
              refine measure_mono_null hsub (measure_union_null ?_ ?_)
              · rw [Measure.prod_prod, ihk, zero_mul]
              · rw [Measure.prod_prod, measure_mono_null Set.Iio_subset_Iic_self hFpos, mul_zero]
          rw [Measure.conv, Measure.map_apply hadd_m measurableSet_Iic]
          have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 0
              ⊆ (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic 0) := by
            rintro ⟨a, b⟩ hab
            simp only [Set.mem_preimage, Set.mem_Iic] at hab
            by_cases ha : a < 0
            · exact Or.inl ⟨ha, trivial⟩
            · exact Or.inr ⟨trivial, show b ≤ 0 by linarith⟩
          refine measure_mono_null hsub (measure_union_null ?_ ?_)
          · rw [Measure.prod_prod, hnn (n + 1), zero_mul]
          · rw [Measure.prod_prod, hFpos, mul_zero]
        exact measure_mono_null (Set.singleton_subset_iff.mpr le_rfl) hconv
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp [sumLaw, poissonMeasure_singleton]
  · intro n hn
    rw [smul_apply, hsum_zero n (Nat.one_le_iff_ne_zero.mpr hn), smul_zero]

theorem pauseLaw_dirac_one_singleton_one (count : ℝ≥0) :
    pauseLaw count (Measure.dirac (1 : ℝ)) {1}
      = ENNReal.ofReal (Real.exp (-(count : ℝ)) * (count : ℝ)) := by
  have hsum_dirac : ∀ n : ℕ, sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [sumLaw]
    | succ n ih =>
      show sumLaw (Measure.dirac 1) n ∗ Measure.dirac 1 = Measure.dirac ((n + 1 : ℕ) : ℝ)
      rw [ih, Measure.conv_dirac]
      refine Measure.ext fun s hs => ?_
      have hm : Measurable fun y : ℝ => y + 1 := measurable_id.add measurable_const
      rw [Measure.map_apply hm hs, Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
      push_cast; rfl
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 1), tsum_eq_single 1]
  · rw [smul_apply, hsum_dirac 1, Nat.cast_one, Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_mem rfl, Pi.one_apply, smul_eq_mul, mul_one, poissonMeasure_singleton]
    simp
  · intro n hn
    rw [smul_apply, hsum_dirac n, Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_notMem (by
        simp only [Set.mem_singleton_iff]
        intro h; exact hn (by exact_mod_cast h)),
      smul_eq_mul, mul_zero]

/-- Single-jump lower bound for any nonnegative measurable integral against `pauseLaw`. -/
theorem lintegral_pauseLaw_Ioi_ge_one (count : ℝ≥0) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hFpos : F (Set.Iic 0) = 0) (g : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-(count : ℝ)) * (count : ℝ)) * ∫⁻ x, g x ∂F
      ≤ ∫⁻ x in Set.Ioi 0, g x ∂(pauseLaw count F) := by
  have hle : poissonMeasure count {1} • sumLaw F 1 ≤ pauseLaw count F := by
    unfold pauseLaw
    exact Measure.le_sum (fun n => poissonMeasure count {n} • sumLaw F n) 1
  have hsum1 : sumLaw F 1 = F := by
    change Measure.dirac 0 ∗ F = F
    rw [Measure.dirac_conv]
    simp only [zero_add, Measure.map_id']
  have hrest_eq : F.restrict (Set.Ioi 0) = F := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.restrict_apply hs]
    have h1 : F s = F (s ∩ Set.Ioi 0) + F (s ∩ Set.Iic 0) := by
      have hu : s ∩ Set.Ioi 0 ∪ s ∩ Set.Iic 0 = s := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge 0 x with h1 | h1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h1⟩
      rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 => by
            have hx1 : 0 < x := h1.2; have hx2 : x ≤ 0 := h2.2; linarith)
        (hs.inter measurableSet_Iic), hu]
    have h0 : F (s ∩ Set.Iic 0) = 0 := measure_mono_null Set.inter_subset_right hFpos
    rw [h0, add_zero] at h1
    exact h1.symm
  calc ENNReal.ofReal (Real.exp (-(count : ℝ)) * (count : ℝ)) * ∫⁻ x, g x ∂F
      = poissonMeasure count {1} * ∫⁻ x in Set.Ioi 0, g x ∂(sumLaw F 1) := by
        rw [hsum1, hrest_eq, poissonMeasure_singleton]; simp
    _ = ∫⁻ x in Set.Ioi 0, g x ∂(poissonMeasure count {1} • sumLaw F 1) := by
        rw [Measure.restrict_smul, lintegral_smul_measure]; rfl
    _ ≤ ∫⁻ x in Set.Ioi 0, g x ∂(pauseLaw count F) :=
        lintegral_mono' (Measure.restrict_mono Set.Subset.rfl hle) le_rfl

/-! ## Stationary clear / idle probabilities -/

/-- Stationary probability that the sender host has zero backlog at `θ` and zero
new pauses over `(θ, θ + RTT]` (equals `1` when `hostPauseRate m.sender = 0`). -/
def hostClearProb (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  if f.hostPauseRate m.sender = 0 then 1
  else (1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender))
    * Real.exp (-f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r))

/-- Stationary probability that link `(m.sender, m.host r)` has zero pause and
outage backlog simultaneously. -/
def linkIdleProb (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  (1 - f.linkPauseRate m.sender (m.host r) * ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)))
    * (1 - f.outageRate m.sender (m.host r) * ∫ x, x ∂(f.outageLength m.sender (m.host r)))

theorem hostClearProb_pos (m : Told H R) (f : Member m) (r : Fin R) :
    0 < hostClearProb m f r := by
  unfold hostClearProb
  split_ifs
  · exact zero_lt_one
  · exact mul_pos (sub_pos.mpr (f.hostLoad_lt_one m.sender)) (Real.exp_pos _)

theorem hostClearProb_le_one (m : Told H R) (f : Member m) (r : Fin R) :
    hostClearProb m f r ≤ 1 := by
  unfold hostClearProb
  split_ifs
  · exact le_rfl
  · have hint_nn : 0 ≤ ∫ x, x ∂(f.hostPauseLength m.sender) := by
      refine integral_nonneg_of_ae ?_
      have h0 : f.hostPauseLength m.sender (Set.Iio 0) = 0 :=
        measure_mono_null Set.Iio_subset_Iic_self (f.hostPauseLength_pos m.sender)
      rw [EventuallyLE, ae_iff]
      simp only [Pi.zero_apply]
      have hset : {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 := by ext x; simp
      rw [hset]; exact h0
    have h1 : 1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender) ≤ 1 := by
      nlinarith [f.hostPauseRate_nonneg m.sender]
    have h2 : Real.exp (-f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [f.hostPauseRate_nonneg m.sender, f.roundTrip_pos m.sender (m.host r)])
    have h1nn : 0 ≤ 1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender) :=
      (sub_pos.mpr (f.hostLoad_lt_one m.sender)).le
    calc (1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender))
          * Real.exp (-f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r))
        ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1

theorem linkIdleProb_pos (m : Told H R) (f : Member m) (r : Fin R) :
    0 < linkIdleProb m f r :=
  mul_pos (sub_pos.mpr (f.linkLoad_lt_one m.sender (m.host r)))
    (sub_pos.mpr (f.outageLoad_lt_one m.sender (m.host r)))

theorem linkIdleProb_le_one (m : Told H R) (f : Member m) (r : Fin R) :
    linkIdleProb m f r ≤ 1 := by
  have hint1 : 0 ≤ ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)) := by
    refine integral_nonneg_of_ae ?_
    have h0 := measure_mono_null Set.Iio_subset_Iic_self (f.linkPauseLength_pos m.sender (m.host r))
    rw [EventuallyLE, ae_iff]
    simp only [Pi.zero_apply]
    have hset : {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 := by ext x; simp
    rw [hset]; exact h0
  have hint2 : 0 ≤ ∫ x, x ∂(f.outageLength m.sender (m.host r)) := by
    refine integral_nonneg_of_ae ?_
    have h0 := measure_mono_null Set.Iio_subset_Iic_self (f.outageLength_pos m.sender (m.host r))
    rw [EventuallyLE, ae_iff]
    simp only [Pi.zero_apply]
    have hset : {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 := by ext x; simp
    rw [hset]; exact h0
  have h1 : 1 - f.linkPauseRate m.sender (m.host r)
      * ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)) ≤ 1 := by
    nlinarith [f.linkPauseRate_nonneg m.sender (m.host r)]
  have h2 : 1 - f.outageRate m.sender (m.host r)
      * ∫ x, x ∂(f.outageLength m.sender (m.host r)) ≤ 1 := by
    nlinarith [f.outageRate_nonneg m.sender (m.host r)]
  calc linkIdleProb m f r
      ≤ 1 * 1 := mul_le_mul h1 h2 (sub_pos.mpr (f.outageLoad_lt_one _ _)).le zero_le_one
    _ = 1 := one_mul 1

/-- The event that sender host `m.sender` is clear at `θ` for remote speaker `r`:
when `hostPauseRate m.sender = 0`, always holds; otherwise, `backlogM = 0` at `θ`
and no new sender host pauses occur in `(θ, θ + f.roundTrip m.sender (m.host r)]`. -/
def hostClearSet (m : Told H R) (f : Member m) (r : Fin R) (θ : Time) : Set (Draw H R) :=
  if f.hostPauseRate m.sender = 0 then Set.univ
  else {d | backlogM (d.hostPaused m.sender) θ = 0
    ∧ d.hostPaused m.sender (θ + f.roundTrip m.sender (m.host r)) - d.hostPaused m.sender θ = 0}

/-- The event that link `(m.sender, m.host r)` has zero pause and outage backlog at `θ`. -/
def linkIdleSet (m : Told H R) (r : Fin R) (θ : Time) : Set (Draw H R) :=
  {d | backlogM (d.linkPaused m.sender (m.host r)) θ = 0
    ∧ backlogM (d.outage m.sender (m.host r)) θ = 0}

theorem measurableSet_hostClearSet (m : Told H R) (f : Member m) (r : Fin R) (θ : Time) :
    MeasurableSet (hostClearSet m f r θ) := by
  unfold hostClearSet
  split_ifs
  · exact MeasurableSet.univ
  · have hmH : Measurable fun d : Draw H R => d.hostPaused m.sender :=
      (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
    exact ((measurableSet_singleton 0).preimage (measurable_backlogM_comp hmH measurable_const)).inter
      ((measurableSet_singleton 0).preimage
        (((measurable_pi_apply (θ + f.roundTrip m.sender (m.host r))).comp hmH).sub
          ((measurable_pi_apply θ).comp hmH)))

theorem measurableSet_linkIdleSet (m : Told H R) (r : Fin R) (θ : Time) :
    MeasurableSet (linkIdleSet m r θ) := by
  have hmP : Measurable fun d : Draw H R => d.linkPaused m.sender (m.host r) :=
    (measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
  have hmO : Measurable fun d : Draw H R => d.outage m.sender (m.host r) :=
    (measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage)
  exact ((measurableSet_singleton 0).preimage (measurable_backlogM_comp hmP measurable_const)).inter
    ((measurableSet_singleton 0).preimage (measurable_backlogM_comp hmO measurable_const))

/-- Probability of `hostClearSet m f r θ` is at least `ENNReal.ofReal (hostClearProb m f r)`. -/
theorem Prior.measure_hostClear_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (r : Fin R)
    {θ : Time} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (hostClearProb m f r) ≤ P (D ⁻¹' hostClearSet m f r θ) := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  unfold hostClearProb hostClearSet
  split_ifs with hz
  · simp [measure_univ]
  · set Rtt := f.roundTrip m.sender (m.host r)
    have hRtt : 0 < Rtt := f.roundTrip_pos m.sender (m.host r)
    let S : Set (Draw H R) := {d | backlogM (d.hostPaused m.sender) θ = 0
      ∧ d.hostPaused m.sender (θ + Rtt) - d.hostPaused m.sender θ = 0}
    have hSm : MeasurableSet S := by
      have hmH : Measurable fun d : Draw H R => d.hostPaused m.sender :=
        (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
      exact ((measurableSet_singleton 0).preimage (measurable_backlogM_comp hmH measurable_const)).inter
        ((measurableSet_singleton 0).preimage
          (((measurable_pi_apply (θ + Rtt)).comp hmH).sub ((measurable_pi_apply θ).comp hmH)))
    let S1 : Set Ω := {ω | backlogM ((D ω).hostPaused m.sender) θ = 0}
    let S2 : Set Ω := {ω | (D ω).hostPaused m.sender (θ + Rtt) - (D ω).hostPaused m.sender θ = 0}
    have hS1m : NullMeasurableSet S1 P :=
      hm.nullMeasurable ((measurableSet_singleton 0).preimage
        (measurable_backlogM_comp ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)
          measurable_const))
    have hS2m : NullMeasurableSet S2 P :=
      hm.nullMeasurable ((measurableSet_singleton 0).preimage
        (((measurable_pi_apply (θ + Rtt)).comp ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)).sub
          ((measurable_pi_apply θ).comp ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused))))
    -- Use `Prior.map_spliceHost` at `θ` to factor `P (D ⁻¹' S) = P S1 * P S2`!
    have hspl_m : AEMeasurable (fun p : Ω × Ω => (D p.1).spliceHost m.sender θ (D p.2)) (P.prod P) :=
      (measurable_spliceHost m.sender θ).comp_aemeasurable
        ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have hfact : P (D ⁻¹' S) = P S1 * P S2 := by
      have h1 : P (D ⁻¹' S) = (P.map D) S := (Measure.map_apply_of_aemeasurable hm hSm).symm
      rw [h1, ← hD.map_spliceHost m.sender hθ, Measure.map_apply_of_aemeasurable hspl_m hSm]
      have hpre : (fun p : Ω × Ω => (D p.1).spliceHost m.sender θ (D p.2)) ⁻¹' S = S1 ×ˢ S2 := by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_prod, S1, S2,
          Draw.spliceHost, ite_true]
        have hbk : backlogM (splicePath θ ((D ω₁).hostPaused m.sender) ((D ω₂).hostPaused m.sender)) θ
            = backlogM ((D ω₁).hostPaused m.sender) θ := by
          have hr₁ := (hD.hostPaused_law m.sender).rightContinuous ω₁
          have hr₂ := (hD.hostPaused_law m.sender).rightContinuous ω₂
          rw [GenerativeWorld.backlogM_eq_iSup (splicePath_rightContinuous hr₁ hr₂) θ,
            GenerativeWorld.backlogM_eq_iSup hr₁ θ]
          congr 1; funext q
          have hq : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2
          rw [splicePath_at]
          rcases eq_or_lt_of_le hq with h0 | hpos
          · simp only [← h0, sub_zero, splicePath_at]
          · rw [splicePath_of_lt _ _ (by linarith)]
        have hinc : splicePath θ ((D ω₁).hostPaused m.sender) ((D ω₂).hostPaused m.sender) (θ + Rtt)
              - splicePath θ ((D ω₁).hostPaused m.sender) ((D ω₂).hostPaused m.sender) θ
            = (D ω₂).hostPaused m.sender (θ + Rtt) - (D ω₂).hostPaused m.sender θ :=
          splicePath_sub_of_ge _ _ le_rfl (by linarith)
        rw [hbk, hinc]
      rw [hpre, Measure.prod_prod]
    rw [hfact]
    have h2 : P S2 = ENNReal.ofReal (Real.exp (-f.hostPauseRate m.sender * Rtt)) := by
      have := f.hostPauseLength_prob m.sender
      have hlaw := (hD.hostPaused_law m.sender).law θ (θ + Rtt) (by linarith)
      have hpre2 : S2 = (fun ω => (D ω).hostPaused m.sender (θ + Rtt) - (D ω).hostPaused m.sender θ) ⁻¹' {0} := rfl
      rw [hpre2, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
        hlaw.map_eq, pauseLaw_singleton_zero (f.hostPauseLength_pos m.sender)]
      have hdiff : θ + Rtt - θ = Rtt := by ring
      rw [hdiff, Real.coe_toNNReal _ (mul_nonneg (f.hostPauseRate_nonneg m.sender) hRtt.le)]
      have harg : -(f.hostPauseRate m.sender * Rtt) = -f.hostPauseRate m.sender * Rtt := by ring
      rw [harg]
    rw [h2, ENNReal.ofReal_mul (sub_pos.mpr (f.hostLoad_lt_one m.sender)).le]
    exact mul_le_mul_left (hD.measure_hostPaused_backlogM_zero_ge m.sender θ) _

/-- Probability of `hostClearSet m f r θ ∩ linkIdleSet m r θ` is at least
`ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)`. -/
theorem Prior.measure_hostClear_inter_linkIdle_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (r : Fin R)
    {θ : Time} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
      ≤ P (D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ)) := by
  classical
  have _ := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let p1 : Part H R := .hostPaused m.sender
  let p2 : Part H R := .linkPaused m.sender (m.host r)
  let p3 : Part H R := .outage m.sender (m.host r)
  have hne12 : p1 ≠ p2 := by simp [p1, p2]
  have hne13 : p1 ≠ p3 := by simp [p1, p3]
  have hne23 : p2 ≠ p3 := by simp [p2, p3]
  let S : Finset (Part H R) := {p1, p2, p3}
  let idleSet : Set (Time → ℝ) := {X : Time → ℝ | backlogM X θ = 0}
  have hIm : MeasurableSet idleSet :=
    (measurableSet_singleton 0).preimage (measurable_backlogM_comp measurable_id measurable_const)
  let hcSet : Set (Time → ℝ) :=
    if f.hostPauseRate m.sender = 0 then Set.univ
    else {X : Time → ℝ | backlogM X θ = 0 ∧ X (θ + f.roundTrip m.sender (m.host r)) - X θ = 0}
  have hHCm : MeasurableSet hcSet := by
    unfold hcSet
    split_ifs
    · exact MeasurableSet.univ
    · exact hIm.inter ((measurableSet_singleton 0).preimage
        ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  let sets : (p : Part H R) → Set p.Val
    | .hostPaused _ => hcSet
    | .linkPaused _ _ => idleSet
    | .outage _ _ => idleSet
    | _ => Set.univ
  have hsets_m : ∀ p ∈ S, MeasurableSet (sets p) := by
    intro p _
    cases p <;> simp only [sets]
    all_goals first | exact hHCm | exact hIm | exact MeasurableSet.univ
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o))
    S (sets := sets) hsets_m
  have hLHS : (⋂ p ∈ S, (fun ω => (D ω).part o p) ⁻¹' sets p)
      = D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ) := by
    ext ω
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage]
    constructor
    · intro h
      have h1 : (D ω).hostPaused m.sender ∈ hcSet := h p1 (Or.inl rfl)
      have h2 : (D ω).linkPaused m.sender (m.host r) ∈ idleSet := h p2 (Or.inr (Or.inl rfl))
      have h3 : (D ω).outage m.sender (m.host r) ∈ idleSet := h p3 (Or.inr (Or.inr rfl))
      refine ⟨?_, h2, h3⟩
      unfold hostClearSet; unfold hcSet at h1
      split_ifs at h1 ⊢ <;> exact h1
    · rintro ⟨h1, h2, h3⟩ p (rfl | rfl | rfl)
      · change (D ω).hostPaused m.sender ∈ hcSet
        unfold hcSet; unfold hostClearSet at h1
        split_ifs at h1 ⊢ <;> exact h1
      · exact h2
      · exact h3
  rw [hLHS] at hind
  rw [hind]
  have hp1_eq : (fun ω => (D ω).part o p1) ⁻¹' sets p1 = D ⁻¹' hostClearSet m f r θ := by
    ext ω
    change (D ω).hostPaused m.sender ∈ hcSet ↔ D ω ∈ hostClearSet m f r θ
    unfold hcSet hostClearSet
    split_ifs <;> rfl
  have hprod : ∏ p ∈ S, P ((fun ω => (D ω).part o p) ⁻¹' sets p)
      = P (D ⁻¹' hostClearSet m f r θ)
          * P {ω | backlogM ((D ω).linkPaused m.sender (m.host r)) θ = 0}
          * P {ω | backlogM ((D ω).outage m.sender (m.host r)) θ = 0} := by
    simp only [S]
    rw [Finset.prod_insert (by simp [hne12, hne13]),
      Finset.prod_insert (by simp [hne23]), Finset.prod_singleton, ← mul_assoc, hp1_eq]
    rfl
  rw [hprod]
  unfold linkIdleProb
  have ha : 0 ≤ hostClearProb m f r := (hostClearProb_pos m f r).le
  have hb : 0 ≤ 1 - f.linkPauseRate m.sender (m.host r)
      * ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)) :=
    (sub_pos.mpr (f.linkLoad_lt_one m.sender (m.host r))).le
  have hc : 0 ≤ 1 - f.outageRate m.sender (m.host r)
      * ∫ x, x ∂(f.outageLength m.sender (m.host r)) :=
    (sub_pos.mpr (f.outageLoad_lt_one m.sender (m.host r))).le
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ← mul_assoc]
  exact mul_le_mul'
    (mul_le_mul' (hD.measure_hostClear_ge r hθ)
      (hD.measure_linkPaused_backlogM_zero_ge m.sender (m.host r) θ))
    (hD.measure_outage_backlogM_zero_ge m.sender (m.host r) θ)

/-! ## Raw and convex-antitone disturbance lower curves -/

/-- Total slow-disturbance Poisson rate (`linkPaused + outage + hostPaused`) on
remote speaker `r`'s sender path. -/
def slowRate (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  f.linkPauseRate m.sender (m.host r)
    + f.outageRate m.sender (m.host r)
    + f.hostPauseRate m.sender

/-- Total disturbance Poisson rate (`linkPaused + outage + hostPaused + jitter`)
on remote speaker `r`'s sender path. -/
def allRate (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  slowRate m f r + f.jitterRate m.sender (m.host r)

theorem slowRate_nonneg (m : Told H R) (f : Member m) (r : Fin R) : 0 ≤ slowRate m f r :=
  add_nonneg (add_nonneg (f.linkPauseRate_nonneg _ _) (f.outageRate_nonneg _ _))
    (f.hostPauseRate_nonneg _)

theorem allRate_pos (m : Told H R) (f : Member m) (r : Fin R) : 0 < allRate m f r :=
  add_pos_of_nonneg_of_pos (slowRate_nonneg m f r) (f.jitterRate_pos _ _)

/-- Clock-drift offset for sender host pauses (`0` when `clockTolerance = 0` and `u = 0`). -/
def hostDriftOffset (m : Told H R) (f : Member m) (u : ℝ) (r : Fin R) : ℝ :=
  (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
    * f.roundTrip m.sender (m.host r)

theorem hostDriftOffset_nonneg (m : Told H R) (f : Member m) {u : ℝ} (hu0 : 0 ≤ u) (r : Fin R) :
    0 ≤ hostDriftOffset m f u r := by
  unfold hostDriftOffset
  have h1 : (1 - u) * Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance := by
    have he : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
      Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])
    have hu : 1 - u ≤ 1 := by linarith
    calc (1 - u) * Real.exp (-m.clockTolerance)
        ≤ 1 * Real.exp m.clockTolerance :=
          mul_le_mul hu he (Real.exp_pos _).le zero_le_one
      _ = Real.exp m.clockTolerance := one_mul _
  exact mul_nonneg (by linarith) (f.roundTrip_pos _ _).le

/-- Raw sender-host-pause disturbance curve for speaker `r` (zero if local). -/
def hostDisturbanceRaw [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u : ℝ)
    (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let lamS := slowRate m f r
    let sep := if f.hostPauseRate m.sender = 0 then 0 else f.roundTrip m.sender (m.host r)
    ENNReal.ofReal (f.hostPauseRate m.sender * Real.exp (-lamS * sep))
      * ∫⁻ L, expTruncate lamS (eventStall m wM wD u B (hostDriftOffset m f u r)) L
          ∂(f.hostPauseLength m.sender)

/-- Raw link-pause + burst-outage disturbance curve for speaker `r` (zero if local). -/
def linkSlowDisturbanceRaw [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u : ℝ)
    (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let lamS := slowRate m f r
    ENNReal.ofReal (f.linkPauseRate m.sender (m.host r))
      * ∫⁻ L, expTruncate lamS (eventStall m wM wD u B 0) L
          ∂(f.linkPauseLength m.sender (m.host r))
    + ENNReal.ofReal (f.outageRate m.sender (m.host r))
      * ∫⁻ L, expTruncate lamS (eventStall m wM wD u B 0) L
          ∂(f.outageLength m.sender (m.host r))

/-- Raw redrawn-link-jitter disturbance curve for speaker `r` (zero if local). -/
def jitterDisturbanceRaw [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u : ℝ)
    (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let lamA := allRate m f r
    ENNReal.ofReal (f.jitterRate m.sender (m.host r))
      * ∫⁻ J, expTruncate lamA (eventStall m wM wD u B 0) J
          ∂(f.jitterLaw m.sender (m.host r))

/-- Helper: finite first moment of `F` ensures `∫⁻ L, expTruncate lam (eventStall ...) L ∂F < ⊤`. -/
private theorem lintegral_expTruncate_eventStall_lt_top (m : Told H R) {wM wD u lam B off : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hlam : 0 ≤ lam)
    (hB : 0 ≤ B) (hoff : 0 ≤ off) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hFmean : Integrable (fun x : ℝ => x) F) :
    ∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F < ⊤ := by
  have hle : ∀ L, expTruncate lam (eventStall m wM wD u B off) L
      ≤ ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ENNReal.ofReal (max L 0) := fun L => by
    have h1 := expTruncate_le_self' hlam (eventStall_mono_L m hwM hwD hu1 B off) L
    refine h1.trans ?_
    unfold eventStall
    have h2 := stallSampleCost_le_linear hwM hwD hu1 (eventExcess m u B off L)
    have hex : max (eventExcess m u B off L) 0 ≤ m.rate * max L 0 := by
      refine max_le ?_ (mul_nonneg m.rate_pos.le (le_max_right L 0))
      unfold eventExcess
      have hfactor : (1 - u) * Real.exp (-m.clockTolerance) ≤ 1 := by
        have he : Real.exp (-m.clockTolerance) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [m.clockTolerance_nonneg])
        calc (1 - u) * Real.exp (-m.clockTolerance)
            ≤ 1 * 1 := mul_le_mul (by linarith) he (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      have hL : (1 - u) * Real.exp (-m.clockTolerance) * L ≤ max L 0 := by
        rcases le_or_gt L 0 with hLn | hLp
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_pos.mpr hu1).le (Real.exp_pos _).le) hLn).trans
            (le_max_right L 0)
        · rw [max_eq_left hLp.le]
          nlinarith
      have h3 : 0 ≤ Real.exp m.clockTolerance * B + off := by positivity
      have h4 : 0 < 3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance) := by positivity
      nlinarith [m.rate_pos]
    have h3 : stallSampleCost wM wD u (eventExcess m u B off L) ≤ wD + (wM * m.rate) * max L 0 := by
      have := mul_le_mul_of_nonneg_left hex hwM
      linarith
    have hnn1 : 0 ≤ (wM * m.rate) * max L 0 :=
      mul_nonneg (mul_nonneg hwM m.rate_pos.le) (le_max_right L 0)
    have hnn2 : 0 ≤ wM * m.rate := mul_nonneg hwM m.rate_pos.le
    refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
    rw [ENNReal.ofReal_add hwD hnn1, ENNReal.ofReal_mul hnn2]
  have hint_max : ∫⁻ L, ENNReal.ofReal (max L 0) ∂F < ⊤ := by
    have hpos : Integrable (fun L : ℝ => max L 0) F := hFmean.sup (integrable_const 0)
    exact hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun L => le_max_right L 0) |>.mp
      hpos.hasFiniteIntegral
  calc ∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F
      ≤ ∫⁻ L, (ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ENNReal.ofReal (max L 0)) ∂F :=
        lintegral_mono hle
    _ = ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ∫⁻ L, ENNReal.ofReal (max L 0) ∂F := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (by fun_prop)]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_max⟩

theorem hostDisturbanceRaw_lt_top [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u B : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hB : 0 ≤ B)
    (r : Fin R) : hostDisturbanceRaw m f wM wD u r B < ⊤ := by
  unfold hostDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]; exact ENNReal.zero_lt_top
  · rw [ite_eq_right hr]
    dsimp only
    have := f.hostPauseLength_prob m.sender
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_expTruncate_eventStall_lt_top m hwM hwD hu0 hu1 (slowRate_nonneg m f r) hB
        (hostDriftOffset_nonneg m f hu0 r) (f.hostPauseLength_mean m.sender))

theorem linkSlowDisturbanceRaw_lt_top [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u B : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hB : 0 ≤ B)
    (r : Fin R) : linkSlowDisturbanceRaw m f wM wD u r B < ⊤ := by
  unfold linkSlowDisturbanceRaw
  split_ifs
  · exact ENNReal.zero_lt_top
  · have := f.linkPauseLength_prob m.sender (m.host r)
    have := f.outageLength_prob m.sender (m.host r)
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_expTruncate_eventStall_lt_top m hwM hwD hu0 hu1 (slowRate_nonneg m f r) hB
          le_rfl (f.linkPauseLength_mean m.sender (m.host r))),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_expTruncate_eventStall_lt_top m hwM hwD hu0 hu1 (slowRate_nonneg m f r) hB
          le_rfl (f.outageLength_mean m.sender (m.host r)))⟩

theorem jitterDisturbanceRaw_lt_top [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u B : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hB : 0 ≤ B)
    (r : Fin R) : jitterDisturbanceRaw m f wM wD u r B < ⊤ := by
  unfold jitterDisturbanceRaw
  split_ifs
  · exact ENNReal.zero_lt_top
  · have := f.jitterLaw_prob m.sender (m.host r)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_expTruncate_eventStall_lt_top m hwM hwD hu0 hu1 (allRate_pos m f r).le hB
        le_rfl (f.jitterLaw_mean m.sender (m.host r)))

/-- **Combined convex antitone disturbance lower curve** for speaker `r` as a
function of buffered room `B ≥ 0` (zero when `m.host r = m.sender`). -/
def disturbanceLowerCurve [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u : ℝ)
    (r : Fin R) (B : ℝ) : ℝ :=
  let pH := hostClearProb m f r
  let pL := linkIdleProb m f r
  convexAntitoneEnv (fun x => (hostDisturbanceRaw m f wM wD u r x).toReal) B
    + pH * convexAntitoneEnv (fun x => (linkSlowDisturbanceRaw m f wM wD u r x).toReal) (B / pH)
    + (pH * pL)
      * convexAntitoneEnv (fun x => (jitterDisturbanceRaw m f wM wD u r x).toReal) (B / (pH * pL))

theorem disturbanceLowerCurve_nonneg [DecidableEq H] (m : Told H R) (f : Member m)
    (wM wD u : ℝ) (r : Fin R) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ disturbanceLowerCurve m f wM wD u r B := by
  unfold disturbanceLowerCurve
  have hpH := hostClearProb_pos m f r
  have hpL := linkIdleProb_pos m f r
  exact add_nonneg
    (add_nonneg (convexAntitoneEnv_nonneg (fun _ _ => ENNReal.toReal_nonneg) hB)
      (mul_nonneg hpH.le
        (convexAntitoneEnv_nonneg (fun _ _ => ENNReal.toReal_nonneg) (div_nonneg hB hpH.le))))
    (mul_nonneg (mul_nonneg hpH.le hpL.le)
      (convexAntitoneEnv_nonneg (fun _ _ => ENNReal.toReal_nonneg)
        (div_nonneg hB (mul_nonneg hpH.le hpL.le))))

theorem disturbanceLowerCurve_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    (wM wD u : ℝ) (r : Fin R) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hle : B₁ ≤ B₂) :
    disturbanceLowerCurve m f wM wD u r B₂ ≤ disturbanceLowerCurve m f wM wD u r B₁ := by
  unfold disturbanceLowerCurve
  have hpH := hostClearProb_pos m f r
  have hpL := linkIdleProb_pos m f r
  refine add_le_add
    (add_le_add
      (convexAntitoneEnv_antitone (fun _ _ => ENNReal.toReal_nonneg) hB₁ hle)
      (mul_le_mul_of_nonneg_left
        (convexAntitoneEnv_antitone (fun _ _ => ENNReal.toReal_nonneg)
          (div_nonneg hB₁ hpH.le) (div_le_div_of_nonneg_right hle hpH.le)) hpH.le))
    (mul_le_mul_of_nonneg_left
      (convexAntitoneEnv_antitone (fun _ _ => ENNReal.toReal_nonneg)
        (div_nonneg hB₁ (mul_nonneg hpH.le hpL.le))
        (div_le_div_of_nonneg_right hle (mul_nonneg hpH.le hpL.le)))
      (mul_nonneg hpH.le hpL.le))

theorem disturbanceLowerCurve_zero_of_local [DecidableEq H] (m : Told H R) (f : Member m)
    (wM wD u : ℝ) {r : Fin R} (hr : m.host r = m.sender) {B : ℝ} (hB : 0 ≤ B) :
    disturbanceLowerCurve m f wM wD u r B = 0 := by
  have hzero : ∀ φ : ℝ → ℝ, (∀ x, φ x = 0) → ∀ x ≥ 0, convexAntitoneEnv φ x = 0 := by
    intro φ hφ x hx
    exact le_antisymm
      ((convexAntitoneEnv_le (fun y _ => by rw [hφ y]) hx).trans_eq (hφ x))
      (convexAntitoneEnv_nonneg (fun y _ => by rw [hφ y]) hx)
  unfold disturbanceLowerCurve
  dsimp only
  have h1 : ∀ x, (hostDisturbanceRaw m f wM wD u r x).toReal = 0 := fun x => by
    simp [hostDisturbanceRaw, hr]
  have h2 : ∀ x, (linkSlowDisturbanceRaw m f wM wD u r x).toReal = 0 := fun x => by
    simp [linkSlowDisturbanceRaw, hr]
  have h3 : ∀ x, (jitterDisturbanceRaw m f wM wD u r x).toReal = 0 := fun x => by
    simp [jitterDisturbanceRaw, hr]
  have hpH := hostClearProb_pos m f r
  have hpL := linkIdleProb_pos m f r
  rw [hzero _ h1 B hB, hzero _ h2 (B / hostClearProb m f r) (div_nonneg hB hpH.le),
    hzero _ h3 (B / (hostClearProb m f r * linkIdleProb m f r))
      (div_nonneg hB (mul_nonneg hpH.le hpL.le))]
  ring

end Unisono.Spec.StreamingWorld
