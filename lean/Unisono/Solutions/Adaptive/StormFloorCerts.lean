/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.StormFloorTheorem

/-!
# Certified `clusteredWifi` Medium-Storm Lower Bounds

Evaluates the long-run medium-storm floor `CodedCompared.mediumStorm_level_lower_bound` on
`clusteredWifi` (`Regimes.lean`) using a closed-form layer-cake integral over the slower
component of `clusteredStorm` and single-point convex tangents:

* `clusteredWifi_lowLatency_stormFloor_ge`: `ENNReal.ofReal 4890 ≤ τ.expectedCost` for every
  `CodedCompared` solution at `u = 1/1000` (raising the universal floor from `3535.9` to `4890`).
* `clusteredWifi_lipSync_stormFloor_ge`: `ENNReal.ofReal 185000 ≤ τ.expectedCost` for every
  `CodedCompared` solution at `u = 1/1000` (raising the universal floor from `67281.9` to `185000`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes

section ElementaryExpBounds

/-- Padé(1,1) exponential lower bound: for `0 ≤ y`, `(2 - y) / (2 + y) ≤ exp (-y)`. -/
private theorem exp_neg_ge_pade11 {y : ℝ} (hy0 : 0 ≤ y) :
    (2 - y) / (2 + y) ≤ Real.exp (-y) := by
  let g : ℝ → ℝ := fun t => (2 + t) * Real.exp (-t) - (2 - t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - (1 + t) * Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add 2
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have heq : (Real.exp ∘ Neg.neg) = fun x : ℝ => Real.exp (-x) := rfl
      rw [heq, mul_neg_one] at hc; exact hc
    have h3 : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
    have h4 := (h1.mul h2).sub h3
    convert h4 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hderiv t).deriv]
        have h1 : (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
        linarith)
  have hgy : g 0 ≤ g y := hmono (Set.mem_Ici.mpr le_rfl) hy0 hy0
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  rw [hg0] at hgy
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 + y)]
  dsimp only [g] at hgy
  linarith

/-- Iterated Padé(1,1) lower bound: for `0 ≤ x` and `N ≥ 1` with `x / N ≤ 2`,
`((2 - x / N) / (2 + x / N)) ^ N ≤ exp (-x)`. -/
private theorem exp_neg_ge_padePow {x : ℝ} (hx0 : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N)
    (hstep : x / (N : ℝ) ≤ 2) :
    ((2 - x / (N : ℝ)) / (2 + x / (N : ℝ))) ^ N ≤ Real.exp (-x) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hy0 : 0 ≤ x / (N : ℝ) := div_nonneg hx0 hNpos.le
  have hbase : 0 ≤ (2 - x / (N : ℝ)) / (2 + x / (N : ℝ)) :=
    div_nonneg (by linarith) (by linarith)
  have h1 := pow_le_pow_left₀ hbase (exp_neg_ge_pade11 hy0) N
  rw [← Real.exp_natCast_mul] at h1
  have harg : (N : ℝ) * -(x / (N : ℝ)) = -x := by field_simp
  rwa [harg] at h1

/-- Iterated quadratic Taylor upper bound: for `0 ≤ x` and `N ≥ 1`,
`exp (-x) ≤ ((1 + x / N + (x / N) ^ 2 / 2) ^ N)⁻¹`. -/
private theorem exp_neg_le_quadPow {x : ℝ} (hx0 : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-x) ≤ ((1 + x / (N : ℝ) + (x / (N : ℝ)) ^ 2 / 2) ^ N)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set y := x / (N : ℝ)
  have hy0 : 0 ≤ y := div_nonneg hx0 hNpos.le
  have hquad : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy0 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpow : (1 + y + y ^ 2 / 2) ^ N ≤ Real.exp x := by
    have h1 := pow_le_pow_left₀ (by positivity) hquad N
    rw [← Real.exp_natCast_mul] at h1
    have harg : (N : ℝ) * y = x := by dsimp only [y]; field_simp
    rwa [harg] at h1
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- Upper bound `exp x ≤ (1 - x)⁻¹` for `x < 1`. -/
private theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  linarith

/-- Tail measure of `expMeasure μ` on `Set.Ioi a` (`0 ≤ a`, `0 < μ`). -/
private theorem expMeasure_Ioi_eq {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) :
    expMeasure μ (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(μ * a))) := by
  have _ : IsProbabilityMeasure (expMeasure μ) := by
    rw [expMeasure]; exact isProbabilityMeasure_gammaMeasure one_pos hμ
  have hIic : expMeasure μ (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-(μ * a))) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic a, exponentialPDF μ y = _
    rw [lintegral_exponentialPDF_eq_antiDeriv hμ a, ite_eq_left ha]
  have hcompl : (Set.Iic a)ᶜ = Set.Ioi a := Set.compl_Iic
  rw [← hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hIic]
  have he1 : Real.exp (-(μ * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
  congr 1; ring

/-- Exact layer-cake integral of `min x L - a` over `Set.Ioi a` under `expMeasure μ`. -/
private theorem lintegral_expMeasure_min_sub_Ioi {μ a L : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (haL : a ≤ L) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal (min x L - a) ∂(expMeasure μ)
      = ENNReal.ofReal ((Real.exp (-(μ * a)) - Real.exp (-(μ * L))) / μ) := by
  have hstep : ∀ x ∈ Set.Ioi a, ENNReal.ofReal (min x L - a)
      = ∫⁻ t in Set.Ioo a L, (Set.Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume := by
    intro x hx
    have hxa : a < x := hx
    have hlen : ∫⁻ t in Set.Ioo a L, (Set.Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume
        = ∫⁻ t in Set.Ioo a L, (Set.Iio x).indicator (fun _ => (1 : ℝ≥0∞)) t ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      by_cases htx : t < x <;> simp [htx]
    rw [hlen, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      lintegral_one, Measure.restrict_apply_univ]
    have hinter : Set.Iio x ∩ Set.Ioo a L = Set.Ioo a (min x L) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, lt_min_iff]; tauto
    rw [hinter, Real.volume_Ioo]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
  have hm : Measurable fun p : ℝ × ℝ => (Set.Ioi p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1 := by
    let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hset : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    have hfun : (fun p : ℝ × ℝ => (Set.Ioi p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1)
        = S.indicator (fun _ => (1 : ℝ≥0∞)) :=
      funext fun p => by by_cases h : p.2 < p.1 <;> simp [S, h]
    rw [hfun]; exact measurable_const.indicator hset
  have _ : IsProbabilityMeasure (expMeasure μ) := by
    rw [expMeasure]; exact isProbabilityMeasure_gammaMeasure one_pos hμ
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hinner : ∀ t ∈ Set.Ioo a L,
      (∫⁻ x in Set.Ioi a, (Set.Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂(expMeasure μ))
        = ENNReal.ofReal (Real.exp (-(μ * t))) := fun t ht => by
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      lintegral_one, Measure.restrict_apply_univ,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.1.le)]
    exact expMeasure_Ioi_eq hμ (le_trans ha ht.1.le)
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hmul : ENNReal.ofReal μ
        * (∫⁻ t in Set.Ioo a L, ENNReal.ofReal (Real.exp (-(μ * t))) ∂volume)
      = ENNReal.ofReal (Real.exp (-(μ * a)) - Real.exp (-(μ * L))) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    have hcongr : ∀ t ∈ Set.Ioo a L,
        ENNReal.ofReal μ * ENNReal.ofReal (Real.exp (-(μ * t)))
          = ENNReal.ofReal (μ * Real.exp (-μ * t)) := fun t _ => by
      rw [← ENNReal.ofReal_mul hμ.le, neg_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_exp_density_Ioo hμ.le haL,
      neg_mul, neg_mul]
  have hμne : ENNReal.ofReal μ ≠ 0 := (ENNReal.ofReal_pos.mpr hμ).ne'
  rw [ENNReal.ofReal_div_of_pos hμ, ← hmul, mul_comm (ENNReal.ofReal μ),
    ENNReal.mul_div_cancel_right hμne ENNReal.ofReal_ne_top]

/-- Pointwise lower bound on `eventStallCap` for `X ∈ Set.Ioi a₀`. -/
private theorem eventStallCap_lower_of_gt {H : Type} {R : ℕ}
    {m : Told H R} {f : Member m} {wM wD u C_cap ℓ B a₀ Lmax X : ℝ} {r : Fin R}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (ha₀_nn : 0 ≤ a₀) (ha₀_L : a₀ ≤ Lmax)
    (hXa : a₀ < X) (hslope_le : wM ≤ wD / (1 - u))
    (hthr : Real.exp m.clockTolerance * B + stormStallOff m f u ℓ r
        + (5 + 2 * Real.exp (2 * m.clockTolerance)) / m.rate
      ≤ (1 - u) * Real.exp (-m.clockTolerance) * a₀)
    (hcap : wD + wM * m.rate * ((1 - u) * Real.exp (-m.clockTolerance)) * (Lmax - a₀) ≤ C_cap) :
    ENNReal.ofReal wD
        + ENNReal.ofReal (wM * m.rate * ((1 - u) * Real.exp (-m.clockTolerance)))
          * ENNReal.ofReal (min X Lmax - a₀)
      ≤ eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r) (max 0 (min X Lmax)) := by
  set sx := (1 - u) * Real.exp (-m.clockTolerance)
  have hsx_pos : 0 < sx := mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)
  have hmin_ge : a₀ ≤ min X Lmax := le_min hXa.le ha₀_L
  have hmin_nn : 0 ≤ min X Lmax := le_trans ha₀_nn hmin_ge
  rw [max_eq_right hmin_nn]
  have hdiff_nn : 0 ≤ min X Lmax - a₀ := sub_nonneg.mpr hmin_ge
  have hex_ge : 2 * (1 - u) + m.rate * sx * (min X Lmax - a₀)
      ≤ eventExcess m u B (stormStallOff m f u ℓ r) (min X Lmax) := by
    unfold eventExcess
    have h1 : m.rate * (Real.exp m.clockTolerance * B + stormStallOff m f u ℓ r)
          + (5 + 2 * Real.exp (2 * m.clockTolerance)) ≤ m.rate * (sx * a₀) := by
      have hm := mul_le_mul_of_nonneg_left hthr m.rate_pos.le
      have hcan : m.rate * ((5 + 2 * Real.exp (2 * m.clockTolerance)) / m.rate)
          = 5 + 2 * Real.exp (2 * m.clockTolerance) := mul_div_cancel₀ _ m.rate_pos.ne'
      linarith
    have hmul_eq : m.rate * (sx * min X Lmax) - m.rate * (sx * a₀)
        = m.rate * sx * (min X Lmax - a₀) := by ring
    dsimp only [sx] at h1 hmul_eq ⊢
    linarith
  have hex_pos : 0 < eventExcess m u B (stormStallOff m f u ℓ r) (min X Lmax) := by
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    nlinarith [mul_nonneg (mul_nonneg m.rate_pos.le hsx_pos.le) hdiff_nn]
  have hstall_ge : wD + wM * m.rate * sx * (min X Lmax - a₀)
      ≤ stallSampleCost wM wD u (eventExcess m u B (stormStallOff m f u ℓ r) (min X Lmax)) := by
    unfold stallSampleCost
    rw [ite_eq_left hex_pos, min_eq_left hslope_le]
    have hsub : m.rate * sx * (min X Lmax - a₀)
        ≤ max (eventExcess m u B (stormStallOff m f u ℓ r) (min X Lmax) - 2 * (1 - u)) 0 :=
      le_max_of_le_left (by linarith)
    nlinarith
  have hcap_le : wD + wM * m.rate * sx * (min X Lmax - a₀) ≤ C_cap := by
    have hmin_le : min X Lmax - a₀ ≤ Lmax - a₀ := by linarith [min_le_right X Lmax]
    nlinarith [mul_nonneg (mul_nonneg hwM m.rate_pos.le) hsx_pos.le]
  have hcoeff_nn : 0 ≤ wM * m.rate * sx := mul_nonneg (mul_nonneg hwM m.rate_pos.le) hsx_pos.le
  rw [← ENNReal.ofReal_mul hcoeff_nn, ← ENNReal.ofReal_add hwD (mul_nonneg hcoeff_nn hdiff_nn)]
  unfold eventStallCap eventStall
  exact le_min (ENNReal.ofReal_le_ofReal hcap_le) (ENNReal.ofReal_le_ofReal hstall_ge)

/-- Closed-form lower bound on `stormRateCurveFixed` for a two-phase hyper-exponential storm
duration law (`DurationLaw.law`), using only the slower component `rate₂`. -/
private theorem stormRateCurveFixed_hyperExp2_ge {H : Type} {R : ℕ} [DecidableEq H]
    {m : Told H R} {f : Member m} {wM wD u C_cap ℓ D₀ : ℝ} {M : ℕ} {r : Fin R}
    (hr : m.host r ≠ m.sender) (hcoup : 1 ≤ f.stormCoupling m.sender (m.host r))
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hℓ : 0 < ℓ) (hD₀ : 0 ≤ D₀)
    {dl : DurationLaw} (hlaw : f.stormLaw m.sender = dl.law)
    {B a₀ lam_hi : ℝ} (ha₀_D0 : D₀ ≤ a₀)
    (ha₀_L : a₀ ≤ (M : ℝ) * ℓ - f.roundTrip m.sender (m.host r))
    (hlam : stormTruncRate m f ℓ D₀ ≤ lam_hi) (hslope_le : wM ≤ wD / (1 - u))
    (hthr : Real.exp m.clockTolerance * B + stormStallOff m f u ℓ r
        + (5 + 2 * Real.exp (2 * m.clockTolerance)) / m.rate
      ≤ (1 - u) * Real.exp (-m.clockTolerance) * a₀)
    (hcap : wD + wM * m.rate * ((1 - u) * Real.exp (-m.clockTolerance))
        * (((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r)) - a₀) ≤ C_cap) :
    let Lmax := (M : ℝ) * ℓ - f.roundTrip m.sender (m.host r)
    let sx := (1 - u) * Real.exp (-m.clockTolerance)
    let pref := f.stormRate m.sender * Real.exp (-(f.stormRate m.sender * ℓ))
      * Real.exp (-lam_hi * ((M - 1 : ℕ) : ℝ) * ℓ) * (1 - dl.weight)
    ENNReal.ofReal (pref * (wD * Real.exp (-(dl.rate₂ * a₀))
        + wM * m.rate * sx * (Real.exp (-(dl.rate₂ * a₀)) - Real.exp (-(dl.rate₂ * Lmax)))
            / dl.rate₂))
      ≤ stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B := by
  dsimp only
  set s := m.sender
  set Rtt := f.roundTrip s (m.host r)
  set Lmax := (M : ℝ) * ℓ - Rtt
  set sx := (1 - u) * Real.exp (-m.clockTolerance)
  have hsx_pos : 0 < sx := mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)
  have ha₀_nn : 0 ≤ a₀ := le_trans hD₀ ha₀_D0
  have h1p_nn : 0 ≤ 1 - dl.weight := sub_nonneg.mpr dl.weight_le_one
  unfold stormRateCurveFixed
  rw [ite_eq_right (show ¬ (m.host r = s ∨ f.stormCoupling s (m.host r) < 1) by
    intro ho; rcases ho with h1 | h2; exact hr h1; linarith)]
  dsimp only
  have hc_coe : ((Real.toNNReal (f.stormRate s * ℓ) : ℝ≥0) : ℝ) = f.stormRate s * ℓ :=
    Real.coe_toNNReal _ (mul_nonneg (f.stormRate_nonneg s) hℓ.le)
  have hpref_le : ENNReal.ofReal (f.stormRate s * Real.exp (-(f.stormRate s * ℓ))
        * Real.exp (-lam_hi * ((M - 1 : ℕ) : ℝ) * ℓ))
      ≤ ENNReal.ofReal (f.stormRate s * Real.exp (-((Real.toNNReal (f.stormRate s * ℓ) : ℝ≥0) : ℝ))
        * Real.exp (-stormTruncRate m f ℓ D₀ * ((M - 1 : ℕ) : ℝ) * ℓ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hc_coe]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (f.stormRate_nonneg s) (Real.exp_pos _).le)
    nlinarith [mul_nonneg (Nat.cast_nonneg (M - 1)) hℓ.le]
  have hcomp2 : ENNReal.ofReal (1 - dl.weight) • expMeasure dl.rate₂ ≤ dl.law := by
    unfold DurationLaw.law hyperExp2Law; exact Measure.le_add_left le_rfl
  have hint_step1 : ENNReal.ofReal (1 - dl.weight)
        * ∫⁻ X in Set.Ioi a₀, eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r)
            (max 0 (min X Lmax)) ∂(expMeasure dl.rate₂)
      ≤ ∫⁻ X in Set.Ioi D₀, eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r)
          (max 0 (min X Lmax)) ∂(f.stormLaw s) := by
    rw [hlaw]
    calc _ = ∫⁻ X in Set.Ioi a₀, eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r)
              (max 0 (min X Lmax)) ∂(ENNReal.ofReal (1 - dl.weight) • expMeasure dl.rate₂) := by
            rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      _ ≤ _ := lintegral_mono'
            (Measure.restrict_mono (Set.Ioi_subset_Ioi ha₀_D0) hcomp2) fun _ => le_rfl
  have hint_eval : ENNReal.ofReal (wD * Real.exp (-(dl.rate₂ * a₀))
        + wM * m.rate * sx * (Real.exp (-(dl.rate₂ * a₀)) - Real.exp (-(dl.rate₂ * Lmax)))
            / dl.rate₂)
      ≤ ∫⁻ X in Set.Ioi a₀, eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r)
          (max 0 (min X Lmax)) ∂(expMeasure dl.rate₂) := by
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioi fun X hX =>
      eventStallCap_lower_of_gt hu0 hu1 hwM hwD ha₀_nn ha₀_L hX hslope_le hthr hcap)
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      expMeasure_Ioi_eq dl.rate₂_pos ha₀_nn, lintegral_const_mul _ (by fun_prop),
      lintegral_expMeasure_min_sub_Ioi dl.rate₂_pos ha₀_nn ha₀_L]
    have hdiff_exp : 0 ≤ Real.exp (-(dl.rate₂ * a₀)) - Real.exp (-(dl.rate₂ * Lmax)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [dl.rate₂_pos]))
    have hcoeff_nn : 0 ≤ wM * m.rate * sx := mul_nonneg (mul_nonneg hwM m.rate_pos.le) hsx_pos.le
    rw [← ENNReal.ofReal_mul hwD, ← ENNReal.ofReal_mul hcoeff_nn,
      ← ENNReal.ofReal_add (mul_nonneg hwD (Real.exp_pos _).le)
        (mul_nonneg hcoeff_nn (div_nonneg hdiff_exp dl.rate₂_pos.le))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]
  have h1_nn : 0 ≤ f.stormRate s * Real.exp (-(f.stormRate s * ℓ))
      * Real.exp (-lam_hi * ((M - 1 : ℕ) : ℝ) * ℓ) :=
    mul_nonneg (mul_nonneg (f.stormRate_nonneg s) (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [ENNReal.ofReal_mul (mul_nonneg h1_nn h1p_nn), ENNReal.ofReal_mul h1_nn, mul_assoc]
  exact mul_le_mul' hpref_le ((mul_le_mul_right hint_eval _).trans hint_step1)

end ElementaryExpBounds

section ClusteredWifiStormCerts

private theorem clusteredWifi_sender_stormRate :
    (mkRegimeMember clusteredWifi).stormRate clusteredWifi.told.sender = 1 / 2 := by
  simp [mkRegimeMember, clusteredWifi, laptopWifiHost, rtWifiHost, RegimeLayout.told, mkRegimeTold]

private theorem clusteredWifi_sender_stormLaw :
    (mkRegimeMember clusteredWifi).stormLaw clusteredWifi.told.sender = clusteredStorm.law := by
  simp [mkRegimeMember, clusteredWifi, laptopWifiHost, rtWifiHost, RegimeLayout.told, mkRegimeTold]

private theorem clusteredWifi_roundTrip (r : Fin 2) :
    (mkRegimeMember clusteredWifi).roundTrip clusteredWifi.told.sender (clusteredWifi.told.host r)
      = 1 / 125 := by
  fin_cases r <;> simp [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
    RegimeLayout.link, pairSelect, clusteredWifiLink, wifiLink]

private theorem clusteredWifi_stormCoupling (r : Fin 2) :
    (mkRegimeMember clusteredWifi).stormCoupling clusteredWifi.told.sender
        (clusteredWifi.told.host r) = 1 := by
  fin_cases r <;> simp [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
    offDiagonal]

private theorem clusteredWifi_bridgeMissCoeff_le :
    bridgeMissCoeff clusteredWifi.told.clockTolerance (1 / 1000) ≤ 33 := by
  have hκ : clusteredWifi.told.clockTolerance = 1 / 20000 := rfl
  rw [hκ]
  have he1 : Real.exp (1 / 20000 : ℝ) ≤ 20000 / 19999 :=
    (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have he2 : Real.exp (2 * (1 / 20000 : ℝ)) ≤ 10000 / 9999 :=
    (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hem1 : Real.exp (-(1 / 20000 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hprod : Real.exp (-(1 / 20000 : ℝ)) * Real.exp (2 * (1 / 20000 : ℝ)) ≤ 10000 / 9999 :=
    (mul_le_mul hem1 he2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  unfold bridgeMissCoeff excessMult
  have hrew : Real.exp (-(1 / 20000 : ℝ))
        * (1 + Real.exp (2 * (1 / 20000 : ℝ)) / (1 - 1 / 1000) - 1)
      = (Real.exp (-(1 / 20000 : ℝ)) * Real.exp (2 * (1 / 20000 : ℝ))) / (1 - 1 / 1000) := by ring
  rw [hrew]
  have h1 : (1 - (1 : ℝ) / 1000) = 999 / 1000 := by norm_num
  rw [h1]
  linarith

/-- Common `clusteredWifi` truncation rate bound at `ℓ = 10⁻⁸` and `D₀ = 7/20`:
`stormTruncRate ≤ 1 / 40`. -/
private theorem clusteredWifi_stormTruncRate_le :
    stormTruncRate clusteredWifi.told (mkRegimeMember clusteredWifi) (1 / 100000000) (7 / 20)
      ≤ 1 / 40 := by
  have h1 := stormTruncRate_le clusteredWifi.told (mkRegimeMember clusteredWifi)
    (ℓ := 1 / 100000000) (D₀ := 7 / 20) (by norm_num) (by norm_num)
  rw [clusteredWifi_sender_stormRate, clusteredWifi_sender_stormLaw] at h1
  have hsurv : (clusteredStorm.law (Set.Ioi (7 / 20 : ℝ))).toReal
      = 9 / 10 * Real.exp (-(50 * (7 / 20))) + 1 / 10 * Real.exp (-(2 * (7 / 20))) := by
    unfold DurationLaw.law hyperExp2Law clusteredStorm
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      expMeasure_Ioi_eq (by norm_num : (0 : ℝ) < 50) (by norm_num : (0 : ℝ) ≤ 7 / 20),
      expMeasure_Ioi_eq (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 7 / 20)]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [hsurv] at h1
  have he1 : Real.exp (-(50 * (7 / 20 : ℝ))) ≤ 1 / 10000 := by
    rw [show (50 : ℝ) * (7 / 20) = 35 / 2 by norm_num]
    have hq := exp_neg_le_quadPow (x := 35 / 2) (by norm_num) (N := 16) (by norm_num)
    have hn : ((1 + (35 / 2 : ℝ) / 16 + ((35 / 2 : ℝ) / 16) ^ 2 / 2) ^ 16)⁻¹ ≤ 1 / 10000 := by
      norm_num
    linarith
  have he2 : Real.exp (-(2 * (7 / 20 : ℝ))) ≤ 498 / 1000 := by
    rw [show (2 : ℝ) * (7 / 20) = 7 / 10 by norm_num]
    have hq := exp_neg_le_quadPow (x := 7 / 10) (by norm_num) (N := 8) (by norm_num)
    have hn : ((1 + (7 / 10 : ℝ) / 8 + ((7 / 10 : ℝ) / 8) ^ 2 / 2) ^ 8)⁻¹ ≤ 498 / 1000 := by
      norm_num
    linarith
  linarith

/-- Common threshold inequality for `clusteredWifi` (`α = 10012/10000`, `β = 2/10000`). -/
private theorem clusteredWifi_threshold_le (r : Fin 2) {B : ℝ} (hB : 0 ≤ B) :
    let m := clusteredWifi.told
    let f := mkRegimeMember clusteredWifi
    let a₀ := max (7 / 20 : ℝ) ((10012 / 10000 : ℝ) * B + 2 / 10000)
    Real.exp m.clockTolerance * B + stormStallOff m f (1 / 1000) (1 / 100000000) r
        + (5 + 2 * Real.exp (2 * m.clockTolerance)) / m.rate
      ≤ (1 - 1 / 1000) * Real.exp (-m.clockTolerance) * a₀ := by
  dsimp only
  set m := clusteredWifi.told
  set f := mkRegimeMember clusteredWifi
  set a₀ := max (7 / 20 : ℝ) ((10012 / 10000 : ℝ) * B + 2 / 10000)
  have hκ : m.clockTolerance = 1 / 20000 := rfl
  have hmr : m.rate = 48000 := rfl
  have hrtt := clusteredWifi_roundTrip r
  have hek : Real.exp m.clockTolerance ≤ 20000 / 19999 := by
    rw [hκ]; exact (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hemk : 19999 / 20000 ≤ Real.exp (-m.clockTolerance) := by
    rw [hκ]; linarith [Real.add_one_le_exp (-(1 / 20000 : ℝ))]
  have he2k : Real.exp (2 * m.clockTolerance) ≤ 10000 / 9999 := by
    rw [hκ]; exact (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hoff : stormStallOff m f (1 / 1000) (1 / 100000000) r ≤ 1 / 100000 := by
    unfold stormStallOff; rw [hrtt]; nlinarith
  have hlow : (99895 / 100000 : ℝ) ≤ (1 - 1 / 1000) * Real.exp (-m.clockTolerance) := by linarith
  have ha1 : (10012 / 10000 : ℝ) * B + 2 / 10000 ≤ a₀ := le_max_right _ _
  have hmul : (99895 / 100000 : ℝ) * ((10012 / 10000 : ℝ) * B + 2 / 10000)
      ≤ (1 - 1 / 1000) * Real.exp (-m.clockTolerance) * a₀ :=
    mul_le_mul hlow ha1 (by linarith) (by linarith)
  rw [hmr]; nlinarith

/-- Per-speaker numeric curve lower bound for `clusteredWifi` low-latency (`M = 6×10⁸`). -/
private theorem clusteredWifi_lowLatency_curve_ge (r : Fin 2) {B : ℝ} (hB : 0 ≤ B)
    (hB_lt : B < 41 / 10) :
    let m := clusteredWifi.told
    let f := mkRegimeMember clusteredWifi
    let a₀ := max (7 / 20 : ℝ) ((10012 / 10000 : ℝ) * B + 2 / 10000)
    ENNReal.ofReal (max 0 (821000 * Real.exp (-(2 * a₀)) - 13))
      ≤ stormRateCurveFixed m f 796 (lowLatencyWeights.discontinuities : ℝ) (1 / 1000)
          250000000 (1 / 100000000) 600000000 (7 / 20) r B := by
  dsimp only
  set m := clusteredWifi.told
  set f := mkRegimeMember clusteredWifi
  set a₀ := max (7 / 20 : ℝ) ((10012 / 10000 : ℝ) * B + 2 / 10000)
  by_cases h0 : 821000 * Real.exp (-(2 * a₀)) - 13 ≤ 0
  · rw [max_eq_left h0, ENNReal.ofReal_zero]; exact zero_le
  · rw [max_eq_right (le_of_not_ge h0)]
    have hr : m.host r ≠ m.sender := by fin_cases r <;> decide
    have hrtt := clusteredWifi_roundTrip r
    have hcoup := clusteredWifi_stormCoupling r
    have ha₀_L : a₀ ≤ ((600000000 : ℕ) : ℝ) * (1 / 100000000)
        - f.roundTrip m.sender (m.host r) := by
      rw [hrtt]; exact max_le (by norm_num) (by linarith)
    have hκ : m.clockTolerance = 1 / 20000 := rfl
    have hmr : m.rate = 48000 := rfl
    have hem1 : Real.exp (-m.clockTolerance) ≤ 1 := by
      rw [hκ]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have hemk : 19999 / 20000 ≤ Real.exp (-m.clockTolerance) := by
      rw [hκ]; linarith [Real.add_one_le_exp (-(1 / 20000 : ℝ))]
    have hcap : (lowLatencyWeights.discontinuities : ℝ)
          + 796 * m.rate * ((1 - 1 / 1000) * Real.exp (-m.clockTolerance))
            * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - f.roundTrip m.sender (m.host r) - a₀)
        ≤ 250000000 := by
      have hcd : (lowLatencyWeights.discontinuities : ℝ) = 4000 := by norm_num [lowLatencyWeights]
      have ha0 : 0 ≤ a₀ := le_trans (by norm_num) (le_max_left _ _)
      rw [hrtt, hcd, hmr]; nlinarith [Real.exp_pos (-m.clockTolerance)]
    have hcurv := stormRateCurveFixed_hyperExp2_ge (wM := 796)
      (wD := (lowLatencyWeights.discontinuities : ℝ)) (u := 1 / 1000) (C_cap := 250000000)
      (ℓ := 1 / 100000000) (D₀ := 7 / 20) (M := 600000000) (r := r)
      hr (by linarith) (by norm_num) (by norm_num) (by norm_num)
      lowLatencyWeights.discontinuities.coe_nonneg (by norm_num) (by norm_num)
      clusteredWifi_sender_stormLaw (le_max_left _ _) ha₀_L
      clusteredWifi_stormTruncRate_le (by norm_num [lowLatencyWeights])
      (clusteredWifi_threshold_le r hB) hcap
    dsimp only at hcurv
    rw [clusteredWifi_sender_stormRate, hrtt] at hcurv
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcurv
    have hpre1 : 99999 / 100000 ≤ Real.exp (-(1 / 2 * (1 / 100000000 : ℝ))) := by
      have := exp_neg_ge_pade11 (y := 1 / 2 * (1 / 100000000 : ℝ)) (by norm_num)
      linarith [show (99999 / 100000 : ℝ)
        ≤ (2 - 1 / 2 * (1 / 100000000)) / (2 + 1 / 2 * (1 / 100000000)) by norm_num]
    have hpre2 : 8606 / 10000
        ≤ Real.exp (-(1 / 40 : ℝ) * ((600000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) := by
      have h1 : Real.exp (-(15 / 100 : ℝ))
          ≤ Real.exp (-(1 / 40 : ℝ) * ((600000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 := exp_neg_ge_padePow (x := 15 / 100) (by norm_num) (N := 4) (by norm_num)
        (by norm_num)
      have h3 : (8606 / 10000 : ℝ)
          ≤ ((2 - (15 / 100 : ℝ) / 4) / (2 + (15 / 100 : ℝ) / 4)) ^ 4 := by norm_num
      linarith
    have htail : Real.exp (-(2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)))
        ≤ 13 / 1000000 := by
      have h1 := exp_neg_le_quadPow
        (x := 2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125))
        (by norm_num) (N := 16) (by norm_num)
      have h2 : ((1 + (2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)) / 16
          + ((2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)) / 16) ^ 2 / 2) ^ 16)⁻¹
          ≤ 13 / 1000000 := by norm_num
      linarith
    have hcw : clusteredStorm.weight = 9 / 10 := rfl
    have hcr2 : clusteredStorm.rate₂ = 2 := rfl
    have hcd : (lowLatencyWeights.discontinuities : ℝ) = 4000 := by norm_num [lowLatencyWeights]
    rw [hcw, hcr2, hcd, hmr]
    set P := (1 / 2 : ℝ) * Real.exp (-(1 / 2 * (1 / 100000000)))
      * Real.exp (-(1 / 40) * ((600000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) * (1 - 9 / 10)
    have hp_lo : 43025 / 1000000 ≤ P := by
      have h12 : 8605 / 10000 ≤ Real.exp (-(1 / 2 * (1 / 100000000 : ℝ)))
          * Real.exp (-(1 / 40) * ((600000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) :=
        (by norm_num : (8605 / 10000 : ℝ) ≤ (99999 / 100000) * (8606 / 10000)).trans
          (mul_le_mul hpre1 hpre2 (by norm_num) (Real.exp_pos _).le)
      dsimp only [P]; rw [mul_assoc (1 / 2 : ℝ)]; linarith
    have hp_hi : P ≤ 1 / 20 := by
      have e1 : Real.exp (-(1 / 2 * (1 / 100000000 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have e2 : Real.exp (-(1 / 40 : ℝ) * ((600000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      dsimp only [P]
      nlinarith [Real.exp_pos (-(1 / 2 * (1 / 100000000 : ℝ))),
        Real.exp_pos (-(1 / 40 : ℝ) * ((600000000 - 1 : ℕ) : ℝ) * (1 / 100000000))]
    have hsx_lo : 99895 / 100000 ≤ (1 - 1 / 1000) * Real.exp (-m.clockTolerance) := by linarith
    have hsx_hi : (1 - 1 / 1000) * Real.exp (-m.clockTolerance) ≤ 1 := by
      nlinarith [Real.exp_pos (-m.clockTolerance)]
    have hde : 0 ≤ Real.exp (-(2 * a₀))
        - Real.exp (-(2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125))) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [hrtt] at ha₀_L; linarith))
    have ht1 : 19084000 * Real.exp (-(2 * a₀)) - 250 ≤
        4000 * Real.exp (-(2 * a₀)) + 796 * 48000 * ((1 - 1 / 1000) * Real.exp (-m.clockTolerance))
          * (Real.exp (-(2 * a₀))
            - Real.exp (-(2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)))) / 2 := by
      nlinarith [Real.exp_pos (-(2 * a₀)),
        Real.exp_pos (-(2 * (((600000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)))]
    have hP_pos : 0 ≤ P := by linarith
    have hmul_P := mul_le_mul_of_nonneg_left ht1 hP_pos
    have hstep : 821000 * Real.exp (-(2 * a₀)) - 13
        ≤ P * (19084000 * Real.exp (-(2 * a₀)) - 250) := by
      nlinarith [Real.exp_pos (-(2 * a₀))]
    exact hstep.trans hmul_P

/-- Per-speaker `stormFloorVal ≥ 4894` for `clusteredWifi` low-latency (`B* = 3.59`). -/
private theorem clusteredWifi_lowLatency_perSpeaker (r : Fin 2) :
    ENNReal.ofReal 4894 ≤ stormFloorVal clusteredWifi.told (mkRegimeMember clusteredWifi)
      lowLatencyWeights 796 (lowLatencyWeights.discontinuities : ℝ) (1 / 1000)
      250000000 5500 (1 / 100000000) 600000000 (7 / 20) r := by
  refine le_iInf fun δ => le_iInf fun hδ => le_iInf fun B => le_iInf fun hB => ?_
  have hcl : (lowLatencyWeights.latency : ℝ) = 1200 := by norm_num [lowLatencyWeights]
  have hct : (lowLatencyWeights.tracking : ℝ) = 0 := by norm_num [lowLatencyWeights]
  by_cases hBhi : 41 / 10 ≤ B
  · refine le_trans ?_ le_self_add
    refine ENNReal.ofReal_le_ofReal (le_min ?_ (by norm_num))
    unfold levelPenalty; rw [hcl, hct]; nlinarith [hδ.1]
  · have hB_lt : B < 41 / 10 := not_le.mp hBhi
    set α : ℝ := 10012 / 10000
    set β : ℝ := 2 / 10000
    set a₀ : ℝ := max (7 / 20) (α * B + β)
    have hlvl_ge : 1200 * B ≤ min (levelPenalty lowLatencyWeights clusteredWifi.told.targetLatency
        δ B) 5500 := by
      refine le_min ?_ (by linarith)
      unfold levelPenalty; rw [hcl, hct]; nlinarith [hδ.1]
    have hlvl_nn : 0 ≤ min (levelPenalty lowLatencyWeights clusteredWifi.told.targetLatency δ B)
        5500 := le_trans (by nlinarith [Set.mem_Ici.mp hB]) hlvl_ge
    have htot : (4894 : ℝ) ≤ min (levelPenalty lowLatencyWeights clusteredWifi.told.targetLatency
          δ B) 5500 + max 0 (821000 * Real.exp (-(2 * a₀)) - 13) := by
      by_cases hsm : α * B + β ≤ 7 / 20
      · rw [show a₀ = 7 / 20 from max_eq_left hsm]
        have he35 : 48 / 100 ≤ Real.exp (-(2 * (7 / 20 : ℝ))) := by
          rw [show (2 : ℝ) * (7 / 20) = 7 / 10 by norm_num]
          have := exp_neg_ge_pade11 (y := 7 / 10) (by norm_num)
          have hnum : (48 / 100 : ℝ) ≤ (2 - 7 / 10) / (2 + 7 / 10) := by norm_num
          exact le_trans hnum this
        linarith [le_max_right (0 : ℝ) (821000 * Real.exp (-(2 * (7 / 20 : ℝ))) - 13)]
      · rw [show a₀ = α * B + β from max_eq_right (le_of_not_ge hsm)]
        set Bstar : ℝ := 359 / 100
        set aStar : ℝ := α * Bstar + β
        have htan : Real.exp (-(2 * aStar)) * (1 - 2 * α * (B - Bstar))
            ≤ Real.exp (-(2 * (α * B + β))) := by
          have hsp : -(2 * (α * B + β)) = -(2 * aStar) + (-(2 * α * (B - Bstar))) := by
            dsimp only [aStar]; ring
          rw [hsp, Real.exp_add]
          exact mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (-(2 * α * (B - Bstar)))]) (Real.exp_pos _).le
        have heStar : 732 / 1000000 ≤ Real.exp (-(2 * aStar)) := by
          have h1 := exp_neg_ge_padePow (x := 2 * aStar)
            (by dsimp only [aStar, α, β, Bstar]; norm_num) (N := 32) (by norm_num)
            (by dsimp only [aStar, α, β, Bstar]; norm_num)
          have h2 : (732 / 1000000 : ℝ)
              ≤ ((2 - (2 * aStar) / 32) / (2 + (2 * aStar) / 32)) ^ 32 := by
            dsimp only [aStar, α, β, Bstar]; norm_num
          linarith
        set e_lo : ℝ := 1200 / (2 * α * 821000)
        have he_lo_le : e_lo ≤ Real.exp (-(2 * aStar)) :=
          (show e_lo ≤ 732 / 1000000 by dsimp only [e_lo, α]; norm_num).trans heStar
        have htan2 : e_lo * (1 - 2 * α * (B - Bstar)) ≤ Real.exp (-(2 * (α * B + β))) := by
          by_cases hneg : 1 - 2 * α * (B - Bstar) ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos (by dsimp only [e_lo, α]; positivity) hneg).trans
              (Real.exp_pos _).le
          · exact (mul_le_mul_of_nonneg_right he_lo_le (le_of_not_ge hneg)).trans htan
        have hval : 4894 ≤ 1200 * B + (821000 * (e_lo * (1 - 2 * α * (B - Bstar))) - 13) := by
          dsimp only [e_lo, α, Bstar]; linarith
        have hmul_e : 821000 * (e_lo * (1 - 2 * α * (B - Bstar)))
            ≤ 821000 * Real.exp (-(2 * (α * B + β))) :=
          mul_le_mul_of_nonneg_left htan2 (by norm_num)
        exact hval.trans (add_le_add hlvl_ge
          ((sub_le_sub_right hmul_e 13).trans (le_max_right _ _)))
    calc ENNReal.ofReal 4894
        ≤ ENNReal.ofReal (min (levelPenalty lowLatencyWeights clusteredWifi.told.targetLatency δ B)
            5500 + max 0 (821000 * Real.exp (-(2 * a₀)) - 13)) := ENNReal.ofReal_le_ofReal htot
      _ = ENNReal.ofReal (min (levelPenalty lowLatencyWeights clusteredWifi.told.targetLatency δ B)
            5500) + ENNReal.ofReal (max 0 (821000 * Real.exp (-(2 * a₀)) - 13)) :=
          ENNReal.ofReal_add hlvl_nn (le_max_left _ _)
      _ ≤ _ := add_le_add le_rfl (clusteredWifi_lowLatency_curve_ge r hB hB_lt)

/-- **Certified `clusteredWifi` low-latency medium-storm floor (`≥ 4890`):**
for every `CodedCompared` solution at `u = 1/1000`, `τ.expectedCost ≥ 4890` (raising the
universal coded lower bound of `clusteredWifi` low-latency from `3535.9` to `4890`). -/
theorem clusteredWifi_lowLatency_stormFloor_ge
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World (Fin 3) 2}
    (hW : Holds clusteredWifi.told (mkRegimeMember clusteredWifi) P world)
    {lookahead : ℕ+} {Msg : Type} {τ : CodedSolution (Fin 3) 2 Msg}
    (hτ : CodedCompared clusteredWifi.told (mkRegimeMember clusteredWifi)
      lookahead lowLatencyWeights (1 / 1000) Msg τ) :
    ENNReal.ofReal 4890 ≤ τ.expectedCost P world lookahead lowLatencyWeights := by
  have hκ : clusteredWifi.told.clockTolerance = 1 / 20000 := rfl
  have hmr : clusteredWifi.told.rate = 48000 := rfl
  have he1 : Real.exp clusteredWifi.told.clockTolerance ≤ 20000 / 19999 := by
    rw [hκ]; exact (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hmain := CodedCompared.mediumStorm_level_lower_bound hW (mkRegimeTold_covers _ _ _)
    (by decide : 0 < 2) hτ (wM := 796) (C_cap := 250000000) (C_lvl := 5500) (ℓ := 1 / 100000000)
    (D₀ := 7 / 20) (M := 600000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by norm_num)
    (Or.inl (by norm_num [lowLatencyWeights])) (by
      have hm := clusteredWifi_bridgeMissCoeff_le
      have hcm : (lowLatencyWeights.missed : ℝ) = 800 := by norm_num [lowLatencyWeights]
      rw [hcm, hmr]; linarith)
  have hbr_le : bridgeRateErr clusteredWifi.told lowLatencyWeights 5500 (1 / 1000) ≤ 1 :=
    bridgeRateErr_le_of_bounds lowLatencyWeights (C_hi := 5500) (sq_q := 0) (sq_f := 0)
      (err_hi := 1) (by norm_num [RegimeLayout.told, mkRegimeTold]) (by norm_num) (by norm_num)
      le_rfl le_rfl (by norm_num [lowLatencyWeights]) le_rfl (by norm_num [lowLatencyWeights])
      (by norm_num [RegimeLayout.told, mkRegimeTold, lowLatencyWeights])
  have hpack_le : clusteredWifi.told.rate * Real.exp clusteredWifi.told.clockTolerance
      * (1 / 100000000) * 5500 ≤ 3 := by rw [hmr]; linarith
  have hlhs_ge : ENNReal.ofReal 4894
      ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ * ∑ r : Fin 2,
          if clusteredWifi.told.host r = clusteredWifi.told.sender then 0
          else stormFloorVal clusteredWifi.told (mkRegimeMember clusteredWifi) lowLatencyWeights
            796 (lowLatencyWeights.discontinuities : ℝ) (1 / 1000) 250000000 5500
            (1 / 100000000) 600000000 (7 / 20) r := by
    have hsum : (2 : ℝ≥0∞) * ENNReal.ofReal 4894
        ≤ ∑ r : Fin 2, if clusteredWifi.told.host r = clusteredWifi.told.sender then 0
          else stormFloorVal clusteredWifi.told (mkRegimeMember clusteredWifi) lowLatencyWeights
            796 (lowLatencyWeights.discontinuities : ℝ) (1 / 1000) 250000000 5500
            (1 / 100000000) 600000000 (7 / 20) r := by
      rw [Fin.sum_univ_two, ite_eq_right (by decide), ite_eq_right (by decide), two_mul]
      exact add_le_add (clusteredWifi_lowLatency_perSpeaker 0)
        (clusteredWifi_lowLatency_perSpeaker 1)
    calc ENNReal.ofReal 4894
        = ((2 : ℕ) : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ENNReal.ofReal 4894) := by
          rw [← mul_assoc, show ((2 : ℕ) : ℝ≥0∞) = 2 by norm_num,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right hsum _
  have hcomb : ENNReal.ofReal 4894
      ≤ τ.expectedCost P world lookahead lowLatencyWeights + ENNReal.ofReal 4 := by
    refine hlhs_ge.trans (hmain.trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_add (bridgeRateErr_nonneg _ _ (by norm_num)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsplit : ENNReal.ofReal 4890 + ENNReal.ofReal 4 ≤ ENNReal.ofReal 4894 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hsplit.trans hcomb)

/-- Per-speaker numeric curve lower bound for `clusteredWifi` lip-sync (`M = 3.5×10⁸`). -/
private theorem clusteredWifi_lipSync_curve_ge (r : Fin 2) {B : ℝ} (hB : 0 ≤ B)
    (hB_lt : B < 148 / 100) :
    let m := clusteredWifi.told
    let f := mkRegimeMember clusteredWifi
    let a₀ := max (7 / 20 : ℝ) ((10012 / 10000 : ℝ) * B + 2 / 10000)
    ENNReal.ofReal (max 0 (718000 * Real.exp (-(2 * a₀)) - 860))
      ≤ stormRateCurveFixed m f 654 (lipSyncWeights.discontinuities : ℝ) (1 / 1000)
          200000000 (1 / 100000000) 350000000 (7 / 20) r B := by
  dsimp only
  set m := clusteredWifi.told
  set f := mkRegimeMember clusteredWifi
  set a₀ := max (7 / 20 : ℝ) ((10012 / 10000 : ℝ) * B + 2 / 10000)
  by_cases h0 : 718000 * Real.exp (-(2 * a₀)) - 860 ≤ 0
  · rw [max_eq_left h0, ENNReal.ofReal_zero]; exact zero_le
  · rw [max_eq_right (le_of_not_ge h0)]
    have hr : m.host r ≠ m.sender := by fin_cases r <;> decide
    have hrtt := clusteredWifi_roundTrip r
    have hcoup := clusteredWifi_stormCoupling r
    have ha₀_L : a₀ ≤ ((350000000 : ℕ) : ℝ) * (1 / 100000000)
        - f.roundTrip m.sender (m.host r) := by
      rw [hrtt]; exact max_le (by norm_num) (by linarith)
    have hκ : m.clockTolerance = 1 / 20000 := rfl
    have hmr : m.rate = 48000 := rfl
    have hem1 : Real.exp (-m.clockTolerance) ≤ 1 := by
      rw [hκ]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have hemk : 19999 / 20000 ≤ Real.exp (-m.clockTolerance) := by
      rw [hκ]; linarith [Real.add_one_le_exp (-(1 / 20000 : ℝ))]
    have hcap : (lipSyncWeights.discontinuities : ℝ)
          + 654 * m.rate * ((1 - 1 / 1000) * Real.exp (-m.clockTolerance))
            * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - f.roundTrip m.sender (m.host r) - a₀)
        ≤ 200000000 := by
      have hcd : (lipSyncWeights.discontinuities : ℝ) = 4000 := by norm_num [lipSyncWeights]
      have ha0 : 0 ≤ a₀ := le_trans (by norm_num) (le_max_left _ _)
      rw [hrtt, hcd, hmr]; nlinarith [Real.exp_pos (-m.clockTolerance)]
    have hcurv := stormRateCurveFixed_hyperExp2_ge (wM := 654)
      (wD := (lipSyncWeights.discontinuities : ℝ)) (u := 1 / 1000) (C_cap := 200000000)
      (ℓ := 1 / 100000000) (D₀ := 7 / 20) (M := 350000000) (r := r)
      hr (by linarith) (by norm_num) (by norm_num) (by norm_num)
      lipSyncWeights.discontinuities.coe_nonneg (by norm_num) (by norm_num)
      clusteredWifi_sender_stormLaw (le_max_left _ _) ha₀_L
      clusteredWifi_stormTruncRate_le (by norm_num [lipSyncWeights])
      (clusteredWifi_threshold_le r hB) hcap
    dsimp only at hcurv
    rw [clusteredWifi_sender_stormRate, hrtt] at hcurv
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcurv
    have hpre1 : 99999 / 100000 ≤ Real.exp (-(1 / 2 * (1 / 100000000 : ℝ))) := by
      have := exp_neg_ge_pade11 (y := 1 / 2 * (1 / 100000000 : ℝ)) (by norm_num)
      linarith [show (99999 / 100000 : ℝ)
        ≤ (2 - 1 / 2 * (1 / 100000000)) / (2 + 1 / 2 * (1 / 100000000)) by norm_num]
    have hpre2 : 9162 / 10000
        ≤ Real.exp (-(1 / 40 : ℝ) * ((350000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) := by
      have h1 : Real.exp (-(875 / 10000 : ℝ))
          ≤ Real.exp (-(1 / 40 : ℝ) * ((350000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 := exp_neg_ge_padePow (x := 875 / 10000) (by norm_num) (N := 2) (by norm_num)
        (by norm_num)
      have h3 : (9162 / 10000 : ℝ)
          ≤ ((2 - (875 / 10000 : ℝ) / 2) / (2 + (875 / 10000 : ℝ) / 2)) ^ 2 := by norm_num
      linarith
    have htail : Real.exp (-(2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)))
        ≤ 109 / 100000 := by
      have h1 := exp_neg_le_quadPow
        (x := 2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125))
        (by norm_num) (N := 16) (by norm_num)
      have h2 : ((1 + (2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)) / 16
          + ((2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)) / 16) ^ 2 / 2) ^ 16)⁻¹
          ≤ 109 / 100000 := by norm_num
      linarith
    have hcw : clusteredStorm.weight = 9 / 10 := rfl
    have hcr2 : clusteredStorm.rate₂ = 2 := rfl
    have hcd : (lipSyncWeights.discontinuities : ℝ) = 4000 := by norm_num [lipSyncWeights]
    rw [hcw, hcr2, hcd, hmr]
    set P := (1 / 2 : ℝ) * Real.exp (-(1 / 2 * (1 / 100000000)))
      * Real.exp (-(1 / 40) * ((350000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) * (1 - 9 / 10)
    have hp_lo : 45805 / 1000000 ≤ P := by
      have h12 : 9161 / 10000 ≤ Real.exp (-(1 / 2 * (1 / 100000000 : ℝ)))
          * Real.exp (-(1 / 40) * ((350000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) :=
        (by norm_num : (9161 / 10000 : ℝ) ≤ (99999 / 100000) * (9162 / 10000)).trans
          (mul_le_mul hpre1 hpre2 (by norm_num) (Real.exp_pos _).le)
      dsimp only [P]; rw [mul_assoc (1 / 2 : ℝ)]; linarith
    have hp_hi : P ≤ 1 / 20 := by
      have e1 : Real.exp (-(1 / 2 * (1 / 100000000 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have e2 : Real.exp (-(1 / 40 : ℝ) * ((350000000 - 1 : ℕ) : ℝ) * (1 / 100000000)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      dsimp only [P]
      nlinarith [Real.exp_pos (-(1 / 2 * (1 / 100000000 : ℝ))),
        Real.exp_pos (-(1 / 40 : ℝ) * ((350000000 - 1 : ℕ) : ℝ) * (1 / 100000000))]
    have hsx_lo : 99895 / 100000 ≤ (1 - 1 / 1000) * Real.exp (-m.clockTolerance) := by linarith
    have hsx_hi : (1 - 1 / 1000) * Real.exp (-m.clockTolerance) ≤ 1 := by
      nlinarith [Real.exp_pos (-m.clockTolerance)]
    have hde : 0 ≤ Real.exp (-(2 * a₀))
        - Real.exp (-(2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125))) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [hrtt] at ha₀_L; linarith))
    have ht1 : 15680000 * Real.exp (-(2 * a₀)) - 17150 ≤
        4000 * Real.exp (-(2 * a₀)) + 654 * 48000 * ((1 - 1 / 1000) * Real.exp (-m.clockTolerance))
          * (Real.exp (-(2 * a₀))
            - Real.exp (-(2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)))) / 2 := by
      nlinarith [Real.exp_pos (-(2 * a₀)),
        Real.exp_pos (-(2 * (((350000000 : ℕ) : ℝ) * (1 / 100000000) - 1 / 125)))]
    have hP_pos : 0 ≤ P := by linarith
    have hmul_P := mul_le_mul_of_nonneg_left ht1 hP_pos
    have hstep : 718000 * Real.exp (-(2 * a₀)) - 860
        ≤ P * (15680000 * Real.exp (-(2 * a₀)) - 17150) := by
      nlinarith [Real.exp_pos (-(2 * a₀))]
    exact hstep.trans hmul_P

/-- Per-speaker `stormFloorVal ≥ 185500` for `clusteredWifi` lip-sync (`B* = 1.005`). -/
private theorem clusteredWifi_lipSync_perSpeaker (r : Fin 2) :
    ENNReal.ofReal 185500 ≤ stormFloorVal clusteredWifi.told (mkRegimeMember clusteredWifi)
      lipSyncWeights 654 (lipSyncWeights.discontinuities : ℝ) (1 / 1000)
      200000000 205000 (1 / 100000000) 350000000 (7 / 20) r := by
  refine le_iInf fun δ => le_iInf fun hδ => le_iInf fun B => le_iInf fun hB => ?_
  have hcl : (lipSyncWeights.latency : ℝ) = 0 := by norm_num [lipSyncWeights]
  have hct : (lipSyncWeights.tracking : ℝ) = 100000 := by norm_num [lipSyncWeights]
  have htgt : clusteredWifi.told.targetLatency = 1 / 20 := rfl
  by_cases hBhi : 148 / 100 ≤ B
  · refine le_trans ?_ le_self_add
    refine ENNReal.ofReal_le_ofReal (le_min ?_ (by norm_num))
    unfold levelPenalty; rw [hcl, hct, htgt]; nlinarith [hδ.1]
  · have hB_lt : B < 148 / 100 := not_le.mp hBhi
    set α : ℝ := 10012 / 10000
    set β : ℝ := 2 / 10000
    set a₀ : ℝ := max (7 / 20) (α * B + β)
    have hlvl_nn : 0 ≤ min (levelPenalty lipSyncWeights clusteredWifi.told.targetLatency δ B)
        205000 :=
      le_min (by unfold levelPenalty; rw [hcl, hct]; nlinarith [sq_nonneg (B + δ - 1 / 20)])
        (by norm_num)
    have htot : (185500 : ℝ) ≤ min (levelPenalty lipSyncWeights clusteredWifi.told.targetLatency
          δ B) 205000 + max 0 (718000 * Real.exp (-(2 * a₀)) - 860) := by
      by_cases hsm : α * B + β ≤ 7 / 20
      · rw [show a₀ = 7 / 20 from max_eq_left hsm]
        have he35 : 48 / 100 ≤ Real.exp (-(2 * (7 / 20 : ℝ))) := by
          rw [show (2 : ℝ) * (7 / 20) = 7 / 10 by norm_num]
          have := exp_neg_ge_pade11 (y := 7 / 10) (by norm_num)
          have hnum : (48 / 100 : ℝ) ≤ (2 - 7 / 10) / (2 + 7 / 10) := by norm_num
          exact le_trans hnum this
        linarith [le_max_right (0 : ℝ) (718000 * Real.exp (-(2 * (7 / 20 : ℝ))) - 860)]
      · rw [show a₀ = α * B + β from max_eq_right (le_of_not_ge hsm)]
        have hB_ge_tgt : 1 / 20 ≤ B := by dsimp only [α, β] at hsm; linarith
        have hlvl_ge : 100000 * (B - 1 / 20) ^ 2
            ≤ min (levelPenalty lipSyncWeights clusteredWifi.told.targetLatency δ B) 205000 := by
          refine le_min ?_ (by nlinarith)
          unfold levelPenalty; rw [hcl, hct, htgt]; nlinarith [hδ.1]
        set Bstar : ℝ := 1005 / 1000
        set aStar : ℝ := α * Bstar + β
        have htan : Real.exp (-(2 * aStar)) * (1 - 2 * α * (B - Bstar))
            ≤ Real.exp (-(2 * (α * B + β))) := by
          have hsp : -(2 * (α * B + β)) = -(2 * aStar) + (-(2 * α * (B - Bstar))) := by
            dsimp only [aStar]; ring
          rw [hsp, Real.exp_add]
          exact mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (-(2 * α * (B - Bstar)))]) (Real.exp_pos _).le
        have heStar : 1332 / 10000 ≤ Real.exp (-(2 * aStar)) := by
          have h1 := exp_neg_ge_padePow (x := 2 * aStar)
            (by dsimp only [aStar, α, β, Bstar]; norm_num) (N := 16) (by norm_num)
            (by dsimp only [aStar, α, β, Bstar]; norm_num)
          have h2 : (1332 / 10000 : ℝ)
              ≤ ((2 - (2 * aStar) / 16) / (2 + (2 * aStar) / 16)) ^ 16 := by
            dsimp only [aStar, α, β, Bstar]; norm_num
          linarith
        set e_lo : ℝ := 191000 / (2 * α * 718000)
        have he_lo_le : e_lo ≤ Real.exp (-(2 * aStar)) :=
          (show e_lo ≤ 1332 / 10000 by dsimp only [e_lo, α]; norm_num).trans heStar
        have htan2 : e_lo * (1 - 2 * α * (B - Bstar)) ≤ Real.exp (-(2 * (α * B + β))) := by
          by_cases hneg : 1 - 2 * α * (B - Bstar) ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos (by dsimp only [e_lo, α]; positivity) hneg).trans
              (Real.exp_pos _).le
          · exact (mul_le_mul_of_nonneg_right he_lo_le (le_of_not_ge hneg)).trans htan
        have hquad : 100000 * (Bstar - 1 / 20) ^ 2 + 191000 * (B - Bstar)
            ≤ 100000 * (B - 1 / 20) ^ 2 := by
          dsimp only [Bstar]; nlinarith [sq_nonneg (B - 1005 / 1000)]
        have hval : 185500 ≤ (100000 * (Bstar - 1 / 20) ^ 2 + 191000 * (B - Bstar))
            + (718000 * (e_lo * (1 - 2 * α * (B - Bstar))) - 860) := by
          dsimp only [e_lo, α, Bstar]; linarith
        have hmul_e : 718000 * (e_lo * (1 - 2 * α * (B - Bstar)))
            ≤ 718000 * Real.exp (-(2 * (α * B + β))) :=
          mul_le_mul_of_nonneg_left htan2 (by norm_num)
        exact hval.trans (add_le_add (hquad.trans hlvl_ge)
          ((sub_le_sub_right hmul_e 860).trans (le_max_right _ _)))
    calc ENNReal.ofReal 185500
        ≤ ENNReal.ofReal (min (levelPenalty lipSyncWeights clusteredWifi.told.targetLatency δ B)
            205000 + max 0 (718000 * Real.exp (-(2 * a₀)) - 860)) := ENNReal.ofReal_le_ofReal htot
      _ = ENNReal.ofReal (min (levelPenalty lipSyncWeights clusteredWifi.told.targetLatency δ B)
            205000) + ENNReal.ofReal (max 0 (718000 * Real.exp (-(2 * a₀)) - 860)) :=
          ENNReal.ofReal_add hlvl_nn (le_max_left _ _)
      _ ≤ _ := add_le_add le_rfl (clusteredWifi_lipSync_curve_ge r hB hB_lt)

/-- **Certified `clusteredWifi` lip-sync medium-storm floor (`≥ 185000`):**
for every `CodedCompared` solution at `u = 1/1000`, `τ.expectedCost ≥ 185000` (raising the
universal coded lower bound of `clusteredWifi` lip-sync nearly `3×`, from `67281.9` to `185000`). -/
theorem clusteredWifi_lipSync_stormFloor_ge
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World (Fin 3) 2}
    (hW : Holds clusteredWifi.told (mkRegimeMember clusteredWifi) P world)
    {lookahead : ℕ+} {Msg : Type} {τ : CodedSolution (Fin 3) 2 Msg}
    (hτ : CodedCompared clusteredWifi.told (mkRegimeMember clusteredWifi)
      lookahead lipSyncWeights (1 / 1000) Msg τ) :
    ENNReal.ofReal 185000 ≤ τ.expectedCost P world lookahead lipSyncWeights := by
  have hκ : clusteredWifi.told.clockTolerance = 1 / 20000 := rfl
  have hmr : clusteredWifi.told.rate = 48000 := rfl
  have he1 : Real.exp clusteredWifi.told.clockTolerance ≤ 20000 / 19999 := by
    rw [hκ]; exact (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hmain := CodedCompared.mediumStorm_level_lower_bound hW (mkRegimeTold_covers _ _ _)
    (by decide : 0 < 2) hτ (wM := 654) (C_cap := 200000000) (C_lvl := 205000) (ℓ := 1 / 100000000)
    (D₀ := 7 / 20) (M := 350000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by norm_num)
    (Or.inr (by norm_num [lipSyncWeights])) (by
      have hm := clusteredWifi_bridgeMissCoeff_le
      have hcm : (lipSyncWeights.missed : ℝ) = 800 := by norm_num [lipSyncWeights]
      rw [hcm, hmr]; linarith)
  have hbr_le : bridgeRateErr clusteredWifi.told lipSyncWeights 205000 (1 / 1000) ≤ 250 :=
    bridgeRateErr_le_of_bounds lipSyncWeights (C_hi := 205000) (sq_q := 205000) (sq_f := 150000)
      (err_hi := 250) (by norm_num [RegimeLayout.told, mkRegimeTold]) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num [RegimeLayout.told, mkRegimeTold, lipSyncWeights])
      (by norm_num) (by norm_num [lipSyncWeights])
      (by norm_num [RegimeLayout.told, mkRegimeTold, lipSyncWeights])
  have hpack_le : clusteredWifi.told.rate * Real.exp clusteredWifi.told.clockTolerance
      * (1 / 100000000) * 205000 ≤ 110 := by rw [hmr]; linarith
  have hlhs_ge : ENNReal.ofReal 185500
      ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ * ∑ r : Fin 2,
          if clusteredWifi.told.host r = clusteredWifi.told.sender then 0
          else stormFloorVal clusteredWifi.told (mkRegimeMember clusteredWifi) lipSyncWeights
            654 (lipSyncWeights.discontinuities : ℝ) (1 / 1000) 200000000 205000
            (1 / 100000000) 350000000 (7 / 20) r := by
    have hsum : (2 : ℝ≥0∞) * ENNReal.ofReal 185500
        ≤ ∑ r : Fin 2, if clusteredWifi.told.host r = clusteredWifi.told.sender then 0
          else stormFloorVal clusteredWifi.told (mkRegimeMember clusteredWifi) lipSyncWeights
            654 (lipSyncWeights.discontinuities : ℝ) (1 / 1000) 200000000 205000
            (1 / 100000000) 350000000 (7 / 20) r := by
      rw [Fin.sum_univ_two, ite_eq_right (by decide), ite_eq_right (by decide), two_mul]
      exact add_le_add (clusteredWifi_lipSync_perSpeaker 0)
        (clusteredWifi_lipSync_perSpeaker 1)
    calc ENNReal.ofReal 185500
        = ((2 : ℕ) : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ENNReal.ofReal 185500) := by
          rw [← mul_assoc, show ((2 : ℕ) : ℝ≥0∞) = 2 by norm_num,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right hsum _
  have hcomb : ENNReal.ofReal 185500
      ≤ τ.expectedCost P world lookahead lipSyncWeights + ENNReal.ofReal 360 := by
    refine hlhs_ge.trans (hmain.trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_add (bridgeRateErr_nonneg _ _ (by norm_num)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsplit : ENNReal.ofReal 185000 + ENNReal.ofReal 360 ≤ ENNReal.ofReal 185500 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hsplit.trans hcomb)

end ClusteredWifiStormCerts

end Unisono.Solutions.Adaptive

end
