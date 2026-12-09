/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UniversalMargin
public import Unisono.Solutions.NoArqLowerBound
public import Unisono.Solutions.Optimal.FastArqBounds

/-!
# Rational lower-bound evaluators for coupled, universal, and non-ARQ floors

Provides `norm_num`-ready rational evaluators for the end-to-end lower bounds in
`UniversalMargin` and `NoArqLowerBound`:

* **Section 1 — Rational Padé minorant and side-condition checkers:** `expNegPadeFloor`,
  `bridgeMissPlusExpHi`, `asymMissedCond_of_bounds`, `effMissedWeight_ge_of_bounds`,
  `effMissedWeightE2E_ge_of_bounds`, `codedCoupledCond_of_bounds`, `uncodedCoupledCond_of_bounds`,
  `bridgeRateErr_le_of_bounds`, `bridgeRateErr_e2e_le_of_bounds`, and `le_interiorProb_of_bounds`.
* **Section 2 — Receiver-xrun, remote-level, coupled, and universal floor evaluators:**
  single-arrival `rxXrunFloor` bounds (`exp_mul_hostPauseLength_le_hostBacklogTail`,
  `le_rxXrunFloor_of_bounds`, `le_rxXrunFloor_of_exp_bounds`,
  `le_rxXrunFloor_of_hyperExp2_bounds`), `expTruncate`, `hostClearProb`, `remoteLevelFloor`,
  `jointLevelAndRxFloor`, and `lossCapacityFloor` bounds (`le_remoteLevelFloor_of_latency_rtt`,
  `le_remoteLevelFloor_of_split_bounds`, `le_hostClearProb_of_bounds`,
  `le_jointLevelAndRxFloor_of_bounds`, `le_lossCapacityFloor_of_bounds`), and bridges into
  `coupledCodedE2ECombinedFloor`, `coupledE2ECombinedFloor`, `universalCodedFloor`, and
  `universalUncodedFloor` both inside and outside `CodedCoupledCond` / `UncodedCoupledCond`.
* **Section 3 — Non-ARQ outage floor evaluators:** 1-line rational evaluators
  `le_noArqOutageFloor_of_exp_bounds` and `le_noArqOutageFloor_of_hyperExp2_bounds` for
  exponential and two-phase hyper-exponential burst-outage laws.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

variable {H : Type} {R : ℕ}

/-! ## Private elementary helpers -/

private theorem fe_exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private theorem fe_exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx
  have h2 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; exact fe_exp_neg_ge_one_sub x
  exact (le_inv_comm₀ h1 (Real.exp_pos x)).mp h2

private theorem fe_exp_le_pade11 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Real.exp x ≤ (2 + x) / (2 - x) := by
  have h2x : 0 < 2 - x := sub_pos.mpr hx2
  rw [le_div_iff₀ h2x]
  let g : ℝ → ℝ := fun t => (2 - t) * Real.exp t - (2 + t)
  let g' : ℝ → ℝ := fun t => (1 - t) * Real.exp t - 1
  have hg'_deriv : ∀ t, HasDerivAt g' (-t * Real.exp t) t := fun t => by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul (Real.hasDerivAt_exp t)
    convert h1.sub (hasDerivAt_const t (1 : ℝ)) using 1
    simp only [Pi.sub_apply]; ring
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have h1 := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).mul (Real.hasDerivAt_exp t)
    convert h1.sub ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t)) using 1
    show (1 - t) * Real.exp t - 1 = _; simp only [Pi.sub_apply]; ring
  have hg'_anti : AntitoneOn g' (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hg'_deriv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        nlinarith [Real.exp_pos t]
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hg_deriv t).deriv]
        have h := hg'_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
          (interior_subset ht) (interior_subset ht)
        simpa [g'] using h
  have hle : g x ≤ g 0 := hg_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0 hx0
  simp only [g, sub_zero, Real.exp_zero, mul_one, add_zero, sub_self] at hle
  linarith

private theorem fe_exp_neg_ge_pade11 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    (2 - x) / (2 + x) ≤ Real.exp (-x) := by
  have h2 : ((2 + x) / (2 - x))⁻¹ ≤ (Real.exp x)⁻¹ :=
    inv_anti₀ (Real.exp_pos x) (fe_exp_le_pade11 hx0 hx2)
  rwa [inv_div, ← Real.exp_neg] at h2

private theorem fe_expMeasure_Ioi_eq {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    expMeasure μ (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(μ * t))) := by
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have hic : expMeasure μ (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-(μ * t))) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic t, exponentialPDF μ y = _
    rw [lintegral_exponentialPDF_eq_antiDeriv hμ t, ite_eq_left ht]
  have hle1 : Real.exp (-(μ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hic,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hle1)]
  congr 1; ring

private theorem fe_hyperExp2_Ioi_eq {p μ₁ μ₂ t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (ht : 0 ≤ t) :
    (ENNReal.ofReal p • expMeasure μ₁ + ENNReal.ofReal (1 - p) • expMeasure μ₂) (Set.Ioi t)
      = ENNReal.ofReal (p * Real.exp (-(μ₁ * t)) + (1 - p) * Real.exp (-(μ₂ * t))) := by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    fe_expMeasure_Ioi_eq hμ₁ ht, fe_expMeasure_Ioi_eq hμ₂ ht]
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_add (mul_nonneg hp0 (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le)]

private theorem fe_bridgeMissCoeff_add_exp (κ : ℝ) {u : ℝ} (hu1 : u < 1) :
    bridgeMissCoeff κ u + Real.exp κ
      = Real.exp κ * (3 + (8 + 2 / (1 - u)) * (2 + 1 / (1 - u))) := by
  unfold bridgeMissCoeff excessMult
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have hexp : Real.exp (-κ) * Real.exp (2 * κ) = Real.exp κ := by
    rw [← Real.exp_add]; congr 1; ring
  have hsub : 1 + Real.exp (2 * κ) / (1 - u) - 1 = Real.exp (2 * κ) / (1 - u) := by ring
  rw [hsub]
  calc Real.exp κ * (2 + 8 * (2 + 1 / (1 - u)))
        + Real.exp (-κ) * (Real.exp (2 * κ) / (1 - u)) * (2 * (2 + 1 / (1 - u))) + Real.exp κ
      = Real.exp κ * (2 + 8 * (2 + 1 / (1 - u)))
        + (Real.exp (-κ) * Real.exp (2 * κ)) * (2 / (1 - u) * (2 + 1 / (1 - u))) + Real.exp κ := by
          field_simp [h1u]
    _ = Real.exp κ * (3 + (8 + 2 / (1 - u)) * (2 + 1 / (1 - u))) := by rw [hexp]; ring

private theorem fe_card_nonSender [Fintype H] [DecidableEq H] (m : Told H R) :
    Fintype.card (NonSender m) = Fintype.card H - 1 := by
  rw [show Fintype.card (NonSender m) = Fintype.card {h : H // ¬ h = m.sender} from rfl,
    Fintype.card_subtype_compl]
  have h1 : Fintype.card {h : H // h = m.sender} = 1 := Fintype.card_unique
  rw [h1]

private theorem fe_betaMeasure_ae_Ioo {a : ℝ} :
    ∀ᵐ s ∂(betaMeasure a a), s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure a a (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun s hs => ?_
  simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt] at hs
  by_cases h0 : 0 < s
  · exact betaPDF_eq_zero_of_one_le (hs h0)
  · exact betaPDF_eq_zero_of_nonpos (not_lt.mp h0)

private theorem fe_betaMeasure_lintegral_id {a : ℝ} (ha : 0 < a) :
    ∫⁻ s, ENNReal.ofReal s ∂(betaMeasure a a) = ENNReal.ofReal (1 / 2) := by
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  set I := ∫⁻ s, ENNReal.ofReal s ∂(betaMeasure a a)
  have hsymm : ∫⁻ s, ENNReal.ofReal (1 - s) ∂(betaMeasure a a) = I := by
    have hmp := measurePreserving_sub_one_betaMeasure a
    exact hmp.lintegral_comp ENNReal.measurable_ofReal
  have hsum : I + I = 1 := by
    conv_lhs => rhs; rw [← hsymm]
    rw [← lintegral_add_left ENNReal.measurable_ofReal]
    have hae : (fun s => ENNReal.ofReal s + ENNReal.ofReal (1 - s))
        =ᵐ[betaMeasure a a] fun _ => (1 : ℝ≥0∞) :=
      fe_betaMeasure_ae_Ioo.mono fun s hs => by
        dsimp only
        rw [← ENNReal.ofReal_add hs.1.le (sub_nonneg.mpr hs.2.le), add_sub_cancel,
          ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
  have h2 : (2 : ℝ≥0∞) * I = 1 := by rw [two_mul]; exact hsum
  have hinv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div]
  calc I = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * I) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = ENNReal.ofReal (1 / 2) := by rw [h2, mul_one, hinv]

/-! ## Section 1 — Rational Padé minorant and side-condition checkers -/

section ConditionCheckers

/-- Rational power-split Padé `[1/1]` lower bound `((2 - x / k) / (2 + x / k)) ^ k` on
`Real.exp (-x)` when `0 < k` and `0 ≤ x < 2 * k`, truncated cleanly at `0` otherwise. -/
def expNegPadeFloor (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < k ∧ 0 ≤ x ∧ x < 2 * (k : ℝ) then
    ((2 - x / (k : ℝ)) / (2 + x / (k : ℝ))) ^ k
  else 0

/-- `expNegPadeFloor k x` is always nonnegative. -/
theorem expNegPadeFloor_nonneg (k : ℕ) (x : ℝ) : 0 ≤ expNegPadeFloor k x := by
  unfold expNegPadeFloor
  split_ifs with h
  · rcases h with ⟨hk, hx0, hxk⟩
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlt : x / (k : ℝ) < 2 := (div_lt_iff₀ hkR).mpr hxk
    exact pow_nonneg (div_nonneg (by linarith) (by positivity)) k
  · exact le_rfl

/-- `expNegPadeFloor k x ≤ Real.exp (-x)` unconditionally for every `k : ℕ` and `x : ℝ`. -/
theorem expNegPadeFloor_le_exp_neg (k : ℕ) (x : ℝ) : expNegPadeFloor k x ≤ Real.exp (-x) := by
  unfold expNegPadeFloor
  split_ifs with h
  · rcases h with ⟨hk, hx0, hxk⟩
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlt : x / (k : ℝ) < 2 := (div_lt_iff₀ hkR).mpr hxk
    have hnn : 0 ≤ (2 - x / (k : ℝ)) / (2 + x / (k : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    have hsplit : Real.exp (-x) = Real.exp (-(x / (k : ℝ))) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; field_simp [hkR.ne']
    rw [hsplit]
    exact pow_le_pow_left₀ hnn (fe_exp_neg_ge_pade11 (div_nonneg hx0 hkR.le) hlt) k
  · exact (Real.exp_pos _).le

/-- Pure-rational upper bound on `bridgeMissCoeff κ u + Real.exp κ` for `κ < 1` and `u < 1`. -/
def bridgeMissPlusExpHi (κ u : ℝ) : ℝ :=
  (1 - κ)⁻¹ * (3 + (8 + 2 / (1 - u)) * (2 + 1 / (1 - u)))

/-- Upper bound on `maxHostRtt m f` from a uniform upper bound on sender round-trip times. -/
theorem maxHostRtt_le_of_bounds [Fintype H] {m : Told H R} {f : Member m} {rtt_hi : ℝ}
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi) :
    maxHostRtt m f ≤ rtt_hi :=
  Finset.sup'_le _ _ fun h _ => hrtt h

/-- Rational upper bound on `maxAsymFrameCost m f c` from a uniform sender-RTT upper bound. -/
theorem maxAsymFrameCost_le_of_bounds [Fintype H] {m : Told H R} {f : Member m} (c : Weights)
    {rtt_hi : ℝ} (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi) :
    maxAsymFrameCost m f c ≤ 4 * ((c.sync : ℝ) + (c.tracking : ℝ)) * rtt_hi ^ 2 := by
  unfold maxAsymFrameCost
  have hle := maxHostRtt_le_of_bounds hrtt
  have hsq : (maxHostRtt m f) ^ 2 ≤ rtt_hi ^ 2 :=
    pow_le_pow_left₀ (maxHostRtt_pos m f).le hle 2
  have hc : 0 ≤ 4 * ((c.sync : ℝ) + (c.tracking : ℝ)) := by
    have := c.sync.coe_nonneg; have := c.tracking.coe_nonneg; positivity
  exact mul_le_mul_of_nonneg_left hsq hc

/-- Rational upper bound on `maxSyncFrameCost m f c` from a uniform sender-RTT upper bound. -/
theorem maxSyncFrameCost_le_of_bounds [Fintype H] {m : Told H R} {f : Member m} (c : Weights)
    {rtt_hi : ℝ} (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi) :
    maxSyncFrameCost m f c ≤ 4 * (c.sync : ℝ) * rtt_hi ^ 2 := by
  simpa [maxSyncFrameCost, syncWeights] using maxAsymFrameCost_le_of_bounds (syncWeights c) hrtt

/-- Pure-rational checker for `AsymMissedCond m f c u` (no `Real.exp` hypotheses). -/
theorem asymMissedCond_of_bounds [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    (c : Weights) {u rtt_hi : ℝ} (hu1 : u ≤ 1)
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi)
    (hbound : 48 * (R : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * rtt_hi ^ 2
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * (1 - 3 * m.clockTolerance)) :
    AsymMissedCond m f c u := by
  unfold AsymMissedCond
  have h1 : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ 48 * (R : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * rtt_hi ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (maxAsymFrameCost_le_of_bounds c hrtt)
      (show (0 : ℝ) ≤ 12 * (R : ℝ) by positivity)
    linarith
  have h2 : (c.missed : ℝ) * (1 - u) * m.rate * (1 - 3 * m.clockTolerance)
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance) := by
    have hnn : 0 ≤ (c.missed : ℝ) * (1 - u) * m.rate :=
      mul_nonneg (mul_nonneg c.missed.coe_nonneg (sub_nonneg.mpr hu1)) m.rate_pos.le
    have hexp : 1 - 3 * m.clockTolerance ≤ Real.exp (-3 * m.clockTolerance) := by
      simpa [neg_mul] using fe_exp_neg_ge_one_sub (3 * m.clockTolerance)
    exact mul_le_mul_of_nonneg_left hexp hnn
  exact h1.trans (hbound.trans h2)

/-- Pure-rational lower bound on `effMissedWeight m c C_lvl u`. -/
theorem effMissedWeight_ge_of_bounds {m : Told H R} (c : Weights) {C_lvl u wM_lo : ℝ}
    (hκ : m.clockTolerance < 1) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hbound : wM_lo ≤ (c.missed : ℝ) - bridgeMissPlusExpHi m.clockTolerance u * C_lvl / m.rate) :
    wM_lo ≤ effMissedWeight m c C_lvl u := by
  unfold effMissedWeight
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hcoeff : bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance
      ≤ bridgeMissPlusExpHi m.clockTolerance u := by
    rw [fe_bridgeMissCoeff_add_exp m.clockTolerance hu1]
    unfold bridgeMissPlusExpHi
    exact mul_le_mul_of_nonneg_right (fe_exp_le_inv_one_sub hκ) (by positivity)
  have hdiv : (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
      ≤ bridgeMissPlusExpHi m.clockTolerance u * C_lvl / m.rate :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hC) m.rate_pos.le
  linarith

/-- Pure-rational lower bound on `effMissedWeightE2E m f c C_lvl u`. -/
theorem effMissedWeightE2E_ge_of_bounds [Fintype H] {m : Told H R} {f : Member m} (c : Weights)
    {C_lvl u rtt_hi wM_lo : ℝ} (hκ : m.clockTolerance < 1) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi)
    (hbound : wM_lo ≤ (c.missed : ℝ)
      - (bridgeMissPlusExpHi m.clockTolerance u
            * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2)
          + 8 * syncMissCoeff u * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2
            * (1 - m.clockTolerance)⁻¹) / m.rate) :
    wM_lo ≤ effMissedWeightE2E m f c C_lvl u := by
  unfold effMissedWeightE2E effMissedWeight e2eLevelCap syncMissWeight
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hexp : Real.exp m.clockTolerance ≤ (1 - m.clockTolerance)⁻¹ := fe_exp_le_inv_one_sub hκ
  have hsync := maxSyncFrameCost_le_of_bounds c hrtt
  have hcap : C_lvl + 2 * (R : ℝ) * maxSyncFrameCost m f c
      ≤ C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsync (show (0 : ℝ) ≤ 2 * (R : ℝ) by positivity)
    linarith
  have hcap0 : 0 ≤ C_lvl + 2 * (R : ℝ) * maxSyncFrameCost m f c :=
    add_nonneg hC (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg R))
      (maxSyncFrameCost_nonneg m f c))
  have hcoeff : bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance
      ≤ bridgeMissPlusExpHi m.clockTolerance u := by
    rw [fe_bridgeMissCoeff_add_exp m.clockTolerance hu1]
    unfold bridgeMissPlusExpHi
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hbm_nn : 0 ≤ bridgeMissPlusExpHi m.clockTolerance u := by
    unfold bridgeMissPlusExpHi
    have h1κ : 0 < 1 - m.clockTolerance := sub_pos.mpr hκ
    positivity
  have hterm1 : (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * (C_lvl + 2 * (R : ℝ) * maxSyncFrameCost m f c)
      ≤ bridgeMissPlusExpHi m.clockTolerance u
        * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2) :=
    mul_le_mul hcoeff hcap hcap0 hbm_nn
  have hterm2 : 2 * syncMissCoeff u * (R : ℝ) * maxSyncFrameCost m f c * Real.exp m.clockTolerance
      ≤ 8 * syncMissCoeff u * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2 * (1 - m.clockTolerance)⁻¹ := by
    have ha : 0 ≤ 2 * syncMissCoeff u * (R : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (syncMissCoeff_pos u).le) (Nat.cast_nonneg R)
    have hmul : 2 * syncMissCoeff u * (R : ℝ) * maxSyncFrameCost m f c
        ≤ 8 * syncMissCoeff u * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hsync ha
      linarith
    have hnn : 0 ≤ 2 * syncMissCoeff u * (R : ℝ) * maxSyncFrameCost m f c :=
      mul_nonneg ha (maxSyncFrameCost_nonneg m f c)
    have hinv0 : 0 ≤ (1 - m.clockTolerance)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hκ).le
    exact mul_le_mul hmul hexp (Real.exp_pos _).le (hnn.trans hmul)
  have hdiv : ((bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * (C_lvl + 2 * (R : ℝ) * maxSyncFrameCost m f c)
      + 2 * syncMissCoeff u * (R : ℝ) * maxSyncFrameCost m f c * Real.exp m.clockTolerance)
      / m.rate
      ≤ (bridgeMissPlusExpHi m.clockTolerance u
            * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2)
          + 8 * syncMissCoeff u * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2
            * (1 - m.clockTolerance)⁻¹) / m.rate :=
    div_le_div_of_nonneg_right (add_le_add hterm1 hterm2) m.rate_pos.le
  rw [add_div] at hdiv
  linarith

/-- **One-line rational checker for `CodedCoupledCond m f c u C_lvl`:** discharges all side
conditions via pure rational inequalities (`norm_num [bridgeMissPlusExpHi, syncMissCoeff]`). -/
theorem codedCoupledCond_of_bounds [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    (c : Weights) {u C_lvl rtt_hi : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hκ : m.clockTolerance < 1)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi)
    (hwM : 0 < (c.missed : ℝ)
      - (bridgeMissPlusExpHi m.clockTolerance u
            * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2)
          + 8 * syncMissCoeff u * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2
            * (1 - m.clockTolerance)⁻¹) / m.rate)
    (hasym : 48 * (R : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * rtt_hi ^ 2
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * (1 - 3 * m.clockTolerance)) :
    CodedCoupledCond m f c u C_lvl := by
  refine ⟨hR, hu0, hu1, hC, hpos, ?_, asymMissedCond_of_bounds c hu1.le hrtt hasym⟩
  exact lt_of_lt_of_le hwM (effMissedWeightE2E_ge_of_bounds c hκ hu1 hC hrtt le_rfl)

/-- **One-line rational checker for `UncodedCoupledCond m f c u C_lvl`:** discharges all side
conditions via pure rational inequalities (`norm_num [bridgeMissPlusExpHi, syncMissCoeff]`). -/
theorem uncodedCoupledCond_of_bounds [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    (c : Weights) {u C_lvl rtt_hi : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hκ : m.clockTolerance < 1)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi)
    (hwM : 0 ≤ (c.missed : ℝ)
      - (bridgeMissPlusExpHi m.clockTolerance u
            * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2)
          + 8 * syncMissCoeff u * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2
            * (1 - m.clockTolerance)⁻¹) / m.rate)
    (hasym : 48 * (R : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * rtt_hi ^ 2
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * (1 - 3 * m.clockTolerance)) :
    UncodedCoupledCond m f c u C_lvl :=
  ⟨hR, hu0, hu1, hC, hpos, effMissedWeightE2E_ge_of_bounds c hκ hu1 hC hrtt hwM,
    asymMissedCond_of_bounds c hu1.le hrtt hasym⟩

/-- Every `CodedCoupledCond` witness implies `UncodedCoupledCond`. -/
theorem CodedCoupledCond.toUncoded [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {c : Weights} {u C_lvl : ℝ} (h : CodedCoupledCond m f c u C_lvl) :
    UncodedCoupledCond m f c u C_lvl :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.le, h.2.2.2.2.2.2⟩

/-- Pure-rational upper bound on `bridgeRateErr m c C u` (no `Real.exp` or `Real.sqrt`). -/
theorem bridgeRateErr_le_of_bounds {m : Told H R} (c : Weights) {C C_hi u sq_q sq_f err_hi : ℝ}
    (hκ2 : 2 * m.clockTolerance < 1) (hu1 : u < 1) (hC0 : 0 ≤ C) (hC : C ≤ C_hi)
    (hsq_q0 : 0 ≤ sq_q)
    (hsq_q : (c.tracking : ℝ) * ((1 + (1 - 2 * m.clockTolerance)⁻¹ / (1 - u)) * C_hi) ≤ sq_q ^ 2)
    (hsq_f0 : 0 ≤ sq_f) (hsq_f : (c.tracking : ℝ) * C_hi ≤ sq_f ^ 2)
    (herr : ((1 - m.clockTolerance)⁻¹ / m.rate)
      * (6 * ((c.latency : ℝ) + 2 * sq_q) * (1 - 2 * m.clockTolerance)⁻¹
        + 4 * ((c.latency : ℝ) + 2 * sq_f + C_hi) * (1 - 2 * m.clockTolerance)⁻¹
        + 3 * ((c.latency : ℝ) + 2 * sq_q)) ≤ err_hi) :
    bridgeRateErr m c C u ≤ err_hi := by
  unfold bridgeRateErr levelFLip levelLipBound excessMult
  have hκ1 : m.clockTolerance < 1 := by linarith [m.clockTolerance_nonneg]
  have he1 : Real.exp m.clockTolerance ≤ (1 - m.clockTolerance)⁻¹ := fe_exp_le_inv_one_sub hκ1
  have he2 : Real.exp (2 * m.clockTolerance) ≤ (1 - 2 * m.clockTolerance)⁻¹ :=
    fe_exp_le_inv_one_sub hκ2
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hM : 1 + Real.exp (2 * m.clockTolerance) / (1 - u)
      ≤ 1 + (1 - 2 * m.clockTolerance)⁻¹ / (1 - u) := by
    gcongr
  have hM0 : 0 ≤ 1 + Real.exp (2 * m.clockTolerance) / (1 - u) := by positivity
  have hMC : (1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C
      ≤ (1 + (1 - 2 * m.clockTolerance)⁻¹ / (1 - u)) * C_hi :=
    mul_le_mul hM hC hC0 (hM0.trans hM)
  have hrt_q : Real.sqrt ((c.tracking : ℝ) * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C))
      ≤ sq_q := by
    rw [Real.sqrt_le_iff]
    exact ⟨hsq_q0, (mul_le_mul_of_nonneg_left hMC c.tracking.coe_nonneg).trans hsq_q⟩
  have hrt_f : Real.sqrt ((c.tracking : ℝ) * C) ≤ sq_f := by
    rw [Real.sqrt_le_iff]
    exact ⟨hsq_f0, (mul_le_mul_of_nonneg_left hC c.tracking.coe_nonneg).trans hsq_f⟩
  have hLq : (c.latency : ℝ)
        + 2 * Real.sqrt ((c.tracking : ℝ) * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C))
      ≤ (c.latency : ℝ) + 2 * sq_q := by linarith
  have hLf : (c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ) * C) + C
      ≤ (c.latency : ℝ) + 2 * sq_f + C_hi := by linarith
  have hLq0 : 0 ≤ (c.latency : ℝ)
      + 2 * Real.sqrt ((c.tracking : ℝ) * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C)) :=
    add_nonneg c.latency.coe_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hLf0 : 0 ≤ (c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ) * C) + C :=
    add_nonneg (add_nonneg c.latency.coe_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hC0
  have he20 : 0 ≤ (1 - 2 * m.clockTolerance)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hκ2).le
  have hbody : 6 * ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ)
          * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C)))
        * Real.exp (2 * m.clockTolerance)
      + 4 * ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ) * C) + C)
        * Real.exp (2 * m.clockTolerance)
      + 3 * ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ)
          * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C)))
      ≤ 6 * ((c.latency : ℝ) + 2 * sq_q) * (1 - 2 * m.clockTolerance)⁻¹
        + 4 * ((c.latency : ℝ) + 2 * sq_f + C_hi) * (1 - 2 * m.clockTolerance)⁻¹
        + 3 * ((c.latency : ℝ) + 2 * sq_q) := by
    refine add_le_add (add_le_add ?_ ?_) (by linarith)
    · exact mul_le_mul (by linarith) he2 (Real.exp_pos _).le (by linarith)
    · exact mul_le_mul (by linarith) he2 (Real.exp_pos _).le (by linarith)
  have hbody0 : 0 ≤ 6 * ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ)
          * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C)))
        * Real.exp (2 * m.clockTolerance)
      + 4 * ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ) * C) + C)
        * Real.exp (2 * m.clockTolerance)
      + 3 * ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ)
          * ((1 + Real.exp (2 * m.clockTolerance) / (1 - u)) * C))) := by
    have := (Real.exp_pos (2 * m.clockTolerance)).le; positivity
  have hpre : Real.exp m.clockTolerance / m.rate ≤ (1 - m.clockTolerance)⁻¹ / m.rate :=
    div_le_div_of_nonneg_right he1 m.rate_pos.le
  have hpre0 : 0 ≤ (1 - m.clockTolerance)⁻¹ / m.rate :=
    div_nonneg (inv_nonneg.mpr (sub_pos.mpr hκ1).le) m.rate_pos.le
  exact (mul_le_mul hpre hbody hbody0 hpre0).trans herr

/-- Pure-rational upper bound on `bridgeRateErr m c (e2eLevelCap m f c C_lvl) u`. -/
theorem bridgeRateErr_e2e_le_of_bounds [Fintype H] {m : Told H R} {f : Member m} (c : Weights)
    {C_lvl u rtt_hi sq_q sq_f err_hi : ℝ}
    (hκ2 : 2 * m.clockTolerance < 1) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi)
    (hsq_q0 : 0 ≤ sq_q)
    (hsq_q : (c.tracking : ℝ) * ((1 + (1 - 2 * m.clockTolerance)⁻¹ / (1 - u))
      * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2)) ≤ sq_q ^ 2)
    (hsq_f0 : 0 ≤ sq_f)
    (hsq_f : (c.tracking : ℝ) * (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2) ≤ sq_f ^ 2)
    (herr : ((1 - m.clockTolerance)⁻¹ / m.rate)
      * (6 * ((c.latency : ℝ) + 2 * sq_q) * (1 - 2 * m.clockTolerance)⁻¹
        + 4 * ((c.latency : ℝ) + 2 * sq_f + (C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2))
          * (1 - 2 * m.clockTolerance)⁻¹
        + 3 * ((c.latency : ℝ) + 2 * sq_q)) ≤ err_hi) :
    bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi := by
  have hcap : e2eLevelCap m f c C_lvl ≤ C_lvl + 8 * (R : ℝ) * (c.sync : ℝ) * rtt_hi ^ 2 := by
    unfold e2eLevelCap
    have h := mul_le_mul_of_nonneg_left (maxSyncFrameCost_le_of_bounds c hrtt)
      (show (0 : ℝ) ≤ 2 * (R : ℝ) by positivity)
    linarith
  exact bridgeRateErr_le_of_bounds c hκ2 hu1 (hC.trans (e2eLevelCap_ge m f c C_lvl)) hcap
    hsq_q0 hsq_q hsq_f0 hsq_f herr

/-- Pure-rational lower bound on `interiorProb m f` from a uniform sender-RTT upper bound. -/
theorem le_interiorProb_of_bounds [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {rtt_hi p_lo : ℝ} (hκ : m.clockTolerance < 1)
    (hrtt : ∀ h : H, f.roundTrip m.sender h ≤ rtt_hi)
    (hp : p_lo ≤ (max 0 (1 - (1 - m.clockTolerance)⁻¹ * rtt_hi / f.offsetRange))
      ^ (Fintype.card H - 1)) :
    ENNReal.ofReal p_lo ≤ interiorProb m f := by
  unfold interiorProb
  have hexp : Real.exp m.clockTolerance ≤ (1 - m.clockTolerance)⁻¹ := fe_exp_le_inv_one_sub hκ
  have hinv0 : 0 ≤ (1 - m.clockTolerance)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hκ).le
  set base := max 0 (1 - (1 - m.clockTolerance)⁻¹ * rtt_hi / f.offsetRange)
  have hbase0 : 0 ≤ base := le_max_left _ _
  calc ENNReal.ofReal p_lo
      ≤ ENNReal.ofReal (base ^ (Fintype.card H - 1)) := ENNReal.ofReal_le_ofReal hp
    _ = (ENNReal.ofReal base) ^ (Fintype.card H - 1) := ENNReal.ofReal_pow hbase0 _
    _ = ∏ _h : NonSender m, ENNReal.ofReal base := by
        rw [Finset.prod_const, Finset.card_univ, fe_card_nonSender m]
    _ ≤ ∏ h : NonSender m, ENNReal.ofReal
          (max 0 (1 - Real.exp m.clockTolerance * f.roundTrip m.sender h.1 / f.offsetRange)) := by
        refine Finset.prod_le_prod fun h _ => ENNReal.ofReal_le_ofReal (max_le_max le_rfl ?_)
        have hmul : Real.exp m.clockTolerance * f.roundTrip m.sender h.1
            ≤ (1 - m.clockTolerance)⁻¹ * rtt_hi :=
          mul_le_mul hexp (hrtt h.1) (f.roundTrip_pos _ _).le hinv0
        have hdiv : Real.exp m.clockTolerance * f.roundTrip m.sender h.1 / f.offsetRange
            ≤ (1 - m.clockTolerance)⁻¹ * rtt_hi / f.offsetRange :=
          div_le_div_of_nonneg_right hmul f.offsetRange_pos.le
        linarith

end ConditionCheckers

/-! ## Section 2 — Receiver-xrun, remote-level, coupled, and universal floor evaluators -/

section RxAndCoupledFloors

/-- **Single-arrival lower bound on `hostBacklogTail`:** for any `s > 0`, a single host
pause beginning in `(-s, 0]` of length `≥ z + s` forces `backlogM (pausedPath c) 0 ≥ z`. -/
theorem exp_mul_hostPauseLength_le_hostBacklogTail (m : Told H R) (f : Member m) (h : H)
    (z : ℝ) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.exp (-(f.hostPauseRate h * s)) * (f.hostPauseRate h * s))
        * f.hostPauseLength h (Set.Ici (z + s))
      ≤ hostBacklogTail m f h z := by
  have _ := f.hostPauseLength_prob h
  set r : ℝ≥0 := Real.toNNReal (f.hostPauseRate h)
  have hr_eq : (r : ℝ) = f.hostPauseRate h := Real.coe_toNNReal _ (f.hostPauseRate_nonneg h)
  have hload : (r : ℝ) * ∫ x, x ∂(f.hostPauseLength h) < 1 := by
    rw [hr_eq]; exact f.hostLoad_lt_one h
  have htame_ae := GenerativeWorld.ae_tame_pausedPath r (f.hostPauseLength h)
    (f.hostPauseLength_pos h) (f.hostPauseLength_mean h) hload
  have hsub_ae : ({c : GenerativeWorld.Cells |
        z + s ≤ GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)} : Set _)
      ≤ᵐ[GenerativeWorld.cellsLaw r (f.hostPauseLength h)]
      {c | z ≤ GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} := by
    filter_upwards [htame_ae] with c hc hle
    have hbm := GenerativeWorld.backlogM_eq (GenerativeWorld.pausedPath_monotone c)
      (GenerativeWorld.pausedPath_rightContinuous c)
      (GenerativeWorld.isBacklog_backlog hc (GenerativeWorld.pausedPath_monotone c) 0)
    rw [hbm]
    have hge : GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s) - (0 - (-s))
        ≤ GenerativeWorld.backlog (GenerativeWorld.pausedPath c) 0 :=
      (GenerativeWorld.isBacklog_backlog hc (GenerativeWorld.pausedPath_monotone c) 0).1
        ⟨-s, by linarith, rfl⟩
    linarith
  have hlaw := GenerativeWorld.hasLaw_pausedPath_sub r (f.hostPauseLength h)
    (f.hostPauseLength_pos h) (show -s ≤ (0 : ℝ) by linarith)
  have hcount : Real.toNNReal ((r : ℝ) * ((0 : ℝ) - (-s)))
      = Real.toNNReal (f.hostPauseRate h * s) := by
    rw [hr_eq, zero_sub, neg_neg]
  rw [hcount] at hlaw
  set cnt : ℝ≥0 := Real.toNNReal (f.hostPauseRate h * s)
  have hcnt_eq : (cnt : ℝ) = f.hostPauseRate h * s :=
    Real.coe_toNNReal _ (mul_nonneg (f.hostPauseRate_nonneg h) hs.le)
  have hmeas_eq : GenerativeWorld.cellsLaw r (f.hostPauseLength h)
        {c | z + s ≤ GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)}
      = GenerativeWorld.pauseLaw cnt (f.hostPauseLength h) (Set.Ici (z + s)) := by
    have hpre : {c : GenerativeWorld.Cells |
          z + s ≤ GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)}
        = (fun c => GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)) ⁻¹'
            Set.Ici (z + s) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici, hlaw.map_eq]
  have hterm1 : ENNReal.ofReal (Real.exp (-(f.hostPauseRate h * s)) * (f.hostPauseRate h * s))
        * f.hostPauseLength h (Set.Ici (z + s))
      ≤ GenerativeWorld.pauseLaw cnt (f.hostPauseLength h) (Set.Ici (z + s)) := by
    have hle := Measure.le_sum
      (fun n : ℕ => poissonMeasure cnt {n} • GenerativeWorld.sumLaw (f.hostPauseLength h) n)
      1 (Set.Ici (z + s))
    refine le_trans ?_ hle
    simp only [smul_apply, smul_eq_mul, GenerativeWorld.sumLaw, Measure.dirac_zero_conv,
      poissonMeasure_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [hcnt_eq]
  exact hterm1.trans (hmeas_eq.symm.le.trans (measure_mono_ae hsub_ae))

/-- Dropping nonnegative callback jitter bounds `rxSampleMissProb` from below by
`hostBacklogTail` at the same threshold. -/
theorem hostBacklogTail_le_rxSampleMissProb (m : Told H R) (f : Member m) (r : Fin R) (thr : ℝ) :
    hostBacklogTail m f (m.host r) thr ≤ rxSampleMissProb m f r thr := by
  have _ := f.deviceJitterLaw_prob (some (m.device r))
  have hae : ∀ᵐ y ∂(f.deviceJitterLaw (some (m.device r))), 0 ≤ y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
    rw [hset]; exact f.deviceJitterLaw_nonneg (some (m.device r))
  unfold rxSampleMissProb
  calc hostBacklogTail m f (m.host r) thr
      = ∫⁻ _, hostBacklogTail m f (m.host r) thr ∂(f.deviceJitterLaw (some (m.device r))) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, hostBacklogTail m f (m.host r) (thr - y)
          ∂(f.deviceJitterLaw (some (m.device r))) :=
        lintegral_mono_ae
          (hae.mono fun y hy => antitone_hostBacklogTail m f (m.host r) (by linarith))

/-- Dropping nonnegative host-pause backlog bounds `rxSampleMissProb` from below by the
callback-jitter tail `deviceJitterLaw (Set.Ici thr)`. -/
theorem deviceJitter_tail_le_rxSampleMissProb (m : Told H R) (f : Member m) (r : Fin R)
    (thr : ℝ) :
    f.deviceJitterLaw (some (m.device r)) (Set.Ici thr) ≤ rxSampleMissProb m f r thr := by
  have _ := f.hostPauseLength_prob (m.host r)
  have _ : IsProbabilityMeasure
      (GenerativeWorld.cellsLaw (Real.toNNReal (f.hostPauseRate (m.host r)))
        (f.hostPauseLength (m.host r))) := by
    unfold GenerativeWorld.cellsLaw; infer_instance
  have h1 : ∀ z ≤ 0, hostBacklogTail m f (m.host r) z = 1 := fun z hz => by
    unfold hostBacklogTail
    have huniv : {c : GenerativeWorld.Cells |
        z ≤ GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} = Set.univ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hnn : 0 ≤ GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0 := by
        rw [GenerativeWorld.backlogM_eq_iSup (GenerativeWorld.pausedPath_rightContinuous c) 0]
        by_cases hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
            GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (0 - (q : ℚ)) - (q : ℚ))
        · have h0 := le_ciSup hbdd ⟨0, le_rfl⟩
          simpa using h0
        · rw [Real.iSup_of_not_bddAbove hbdd]
      exact hz.trans hnn
    rw [huniv, measure_univ]
  unfold rxSampleMissProb
  calc f.deviceJitterLaw (some (m.device r)) (Set.Ici thr)
      = ∫⁻ y in Set.Ici thr, (1 : ℝ≥0∞) ∂(f.deviceJitterLaw (some (m.device r))) := by
        rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ y in Set.Ici thr, hostBacklogTail m f (m.host r) (thr - y)
          ∂(f.deviceJitterLaw (some (m.device r))) :=
        setLIntegral_mono' measurableSet_Ici fun y hy => by
          rw [h1 (thr - y) (sub_nonpos.mpr hy)]
    _ ≤ ∫⁻ y, hostBacklogTail m f (m.host r) (thr - y)
          ∂(f.deviceJitterLaw (some (m.device r))) :=
        setLIntegral_le_lintegral _ _

/-- Uniform per-block threshold lower bound on `rxXrunRateLower m f r`, cancelling the block
size factor `m.devBlockSize (some (m.device r))`. -/
theorem le_rxXrunRateLower_of_tail (m : Told H R) (f : Member m) (r : Fin R) {thr_hi : ℝ}
    (hthr : Real.exp m.clockTolerance
      * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate) ≤ thr_hi) :
    ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance)) * rxSampleMissProb m f r thr_hi
      ≤ rxXrunRateLower m f r := by
  unfold rxXrunRateLower
  set B := m.devBlockSize (some (m.device r))
  have hBpos : 0 < B := m.devBlockSize_pos (some (m.device r))
  have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hBpos
  have hanti : Antitone (rxSampleMissProb m f r) := fun a b hab =>
    lintegral_mono fun y => antitone_hostBacklogTail m f (m.host r) (by linarith)
  have hsum : (B : ℝ≥0∞) * rxSampleMissProb m f r thr_hi
      ≤ ∑ j ∈ Finset.range B, rxSampleMissProb m f r
          (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) := by
    calc (B : ℝ≥0∞) * rxSampleMissProb m f r thr_hi
        = ∑ _j ∈ Finset.range B, rxSampleMissProb m f r thr_hi := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => by
          have hjB : (j : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          have hle : Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate) ≤ thr_hi := by
            refine le_trans ?_ hthr
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (div_le_div_of_nonneg_right hjB m.rate_pos.le))
              (Real.exp_pos _).le
          exact hanti hle
  have hmul : ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance) / (B : ℝ)) * (B : ℝ≥0∞)
      = ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance)) := by
    rw [← ENNReal.ofReal_natCast B,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hBR.le),
      div_mul_cancel₀ _ hBR.ne']
  calc ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance)) * rxSampleMissProb m f r thr_hi
      = ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance) / (B : ℝ))
          * ((B : ℝ≥0∞) * rxSampleMissProb m f r thr_hi) := by rw [← mul_assoc, hmul]
    _ ≤ _ := mul_le_mul_right hsum _

/-- General rational lower bound on `rxXrunFloor m f c` from per-speaker miss probabilities. -/
theorem le_rxXrunFloor_of_bounds {m : Told H R} {f : Member m} (hR : 0 < R) (c : Weights)
    {L : ℝ} (hκ : m.clockTolerance < 1) (p_rx : Fin R → ℝ)
    (hp0 : ∀ r, 0 ≤ p_rx r)
    (hp : ∀ r, ENNReal.ofReal (p_rx r)
      ≤ rxSampleMissProb m f r ((1 - m.clockTolerance)⁻¹
          * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate)))
    (hL : L ≤ (c.missed : ℝ) * (m.rate * (1 - m.clockTolerance))
      * ((R : ℝ)⁻¹ * ∑ r : Fin R, p_rx r)) :
    ENNReal.ofReal L ≤ rxXrunFloor m f c := by
  have hm0 : 0 ≤ m.rate * (1 - m.clockTolerance) :=
    mul_nonneg m.rate_pos.le (sub_pos.mpr hκ).le
  have hsum_nn : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, p_rx r :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ => hp0 r)
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg hm0),
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg R)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => hp0 r]
  unfold rxXrunFloor
  have hr_le : ∀ r : Fin R,
      ENNReal.ofReal (m.rate * (1 - m.clockTolerance)) * ENNReal.ofReal (p_rx r)
        ≤ rxXrunRateLower m f r := fun r => by
    have hthr : Real.exp m.clockTolerance
          * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate)
        ≤ (1 - m.clockTolerance)⁻¹
          * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate) :=
      mul_le_mul_of_nonneg_right (fe_exp_le_inv_one_sub hκ)
        (add_nonneg (m.speakerLead_pos r).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
    have hrate : ENNReal.ofReal (m.rate * (1 - m.clockTolerance))
        ≤ ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (fe_exp_neg_ge_one_sub _) m.rate_pos.le)
    exact (mul_le_mul' hrate (hp r)).trans (le_rxXrunRateLower_of_tail m f r hthr)
  calc (c.missed : ℝ≥0∞) * ENNReal.ofReal (m.rate * (1 - m.clockTolerance))
        * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (p_rx r))
      = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (m.rate * (1 - m.clockTolerance)) * ENNReal.ofReal (p_rx r)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxXrunRateLower m f r) :=
        mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => hr_le r) _) _

/-- One-line pure-rational lower bound on `rxXrunFloor m f c` for two-phase hyper-exponential
receiver host-pause laws
`ENNReal.ofReal (p r) • expMeasure (μ₁ r) + ENNReal.ofReal (1 - p r) • expMeasure (μ₂ r)`. -/
theorem le_rxXrunFloor_of_hyperExp2_bounds {m : Told H R} {f : Member m} (hR : 0 < R) (c : Weights)
    {L : ℝ} (hκ : m.clockTolerance < 1) (k : ℕ) (p μ₁ μ₂ s : Fin R → ℝ)
    (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∀ r, p r ≤ 1)
    (hμ₁ : ∀ r, 0 < μ₁ r) (hμ₂ : ∀ r, 0 < μ₂ r) (hs : ∀ r, 0 < s r)
    (hlaw : ∀ r, f.hostPauseLength (m.host r) =
      ENNReal.ofReal (p r) • expMeasure (μ₁ r) + ENNReal.ofReal (1 - p r) • expMeasure (μ₂ r))
    (hL : L ≤ (c.missed : ℝ) * (m.rate * (1 - m.clockTolerance))
      * ((R : ℝ)⁻¹ * ∑ r : Fin R,
          (f.hostPauseRate (m.host r) * s r)
            * (p r * expNegPadeFloor k (f.hostPauseRate (m.host r) * s r
                + μ₁ r * ((1 - m.clockTolerance)⁻¹
                  * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate) + s r))
              + (1 - p r) * expNegPadeFloor k (f.hostPauseRate (m.host r) * s r
                + μ₂ r * ((1 - m.clockTolerance)⁻¹
                  * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate)
                  + s r))))) :
    ENNReal.ofReal L ≤ rxXrunFloor m f c := by
  let thr : Fin R → ℝ := fun r =>
    (1 - m.clockTolerance)⁻¹ * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate)
  have hthr0 : ∀ r, 0 ≤ thr r := fun r =>
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hκ).le)
      (add_nonneg (m.speakerLead_pos r).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
  refine le_rxXrunFloor_of_bounds hR c hκ
    (fun r => (f.hostPauseRate (m.host r) * s r)
      * (p r * expNegPadeFloor k (f.hostPauseRate (m.host r) * s r + μ₁ r * (thr r + s r))
        + (1 - p r) * expNegPadeFloor k (f.hostPauseRate (m.host r) * s r + μ₂ r * (thr r + s r))))
    (fun r => mul_nonneg (mul_nonneg (f.hostPauseRate_nonneg _) (hs r).le)
      (add_nonneg (mul_nonneg (hp0 r) (expNegPadeFloor_nonneg k _))
        (mul_nonneg (sub_nonneg.mpr (hp1 r)) (expNegPadeFloor_nonneg k _))))
    (fun r => ?_) hL
  refine le_trans ?_
    ((exp_mul_hostPauseLength_le_hostBacklogTail m f (m.host r) (thr r) (hs r)).trans
      (hostBacklogTail_le_rxSampleMissProb m f r (thr r)))
  rw [hlaw r]
  have htail : ENNReal.ofReal (p r * Real.exp (-(μ₁ r * (thr r + s r)))
        + (1 - p r) * Real.exp (-(μ₂ r * (thr r + s r))))
      ≤ (ENNReal.ofReal (p r) • expMeasure (μ₁ r)
          + ENNReal.ofReal (1 - p r) • expMeasure (μ₂ r)) (Set.Ici (thr r + s r)) := by
    rw [← fe_hyperExp2_Ioi_eq (hp0 r) (hp1 r) (hμ₁ r) (hμ₂ r) (add_nonneg (hthr0 r) (hs r).le)]
    exact measure_mono Set.Ioi_subset_Ici_self
  refine le_trans ?_ (mul_le_mul_right htail _)
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (f.hostPauseRate_nonneg _) (hs r).le))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-(f.hostPauseRate (m.host r) * s r)) * Real.exp (-(μ₁ r * (thr r + s r)))
      = Real.exp (-(f.hostPauseRate (m.host r) * s r + μ₁ r * (thr r + s r))) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(f.hostPauseRate (m.host r) * s r)) * Real.exp (-(μ₂ r * (thr r + s r)))
      = Real.exp (-(f.hostPauseRate (m.host r) * s r + μ₂ r * (thr r + s r))) := by
    rw [← Real.exp_add]; ring_nf
  have hcomb : Real.exp (-(f.hostPauseRate (m.host r) * s r))
        * (f.hostPauseRate (m.host r) * s r)
        * (p r * Real.exp (-(μ₁ r * (thr r + s r)))
          + (1 - p r) * Real.exp (-(μ₂ r * (thr r + s r))))
      = (f.hostPauseRate (m.host r) * s r)
        * (p r * Real.exp (-(f.hostPauseRate (m.host r) * s r + μ₁ r * (thr r + s r)))
          + (1 - p r) * Real.exp (-(f.hostPauseRate (m.host r) * s r + μ₂ r * (thr r + s r)))) := by
    rw [← h1, ← h2]; ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (mul_nonneg (f.hostPauseRate_nonneg _) (hs r).le)
  · exact mul_le_mul_of_nonneg_left (expNegPadeFloor_le_exp_neg k _) (hp0 r)
  · exact mul_le_mul_of_nonneg_left (expNegPadeFloor_le_exp_neg k _) (sub_nonneg.mpr (hp1 r))

/-- One-line pure-rational lower bound on `rxXrunFloor m f c` for exponential receiver
host-pause laws `expMeasure (μ r)`. -/
theorem le_rxXrunFloor_of_exp_bounds {m : Told H R} {f : Member m} (hR : 0 < R) (c : Weights)
    {L : ℝ} (hκ : m.clockTolerance < 1) (k : ℕ) (μ s : Fin R → ℝ)
    (hμ : ∀ r, 0 < μ r) (hs : ∀ r, 0 < s r)
    (hlaw : ∀ r, f.hostPauseLength (m.host r) = expMeasure (μ r))
    (hL : L ≤ (c.missed : ℝ) * (m.rate * (1 - m.clockTolerance))
      * ((R : ℝ)⁻¹ * ∑ r : Fin R,
          (f.hostPauseRate (m.host r) * s r)
            * expNegPadeFloor k (f.hostPauseRate (m.host r) * s r
                + μ r * ((1 - m.clockTolerance)⁻¹
                  * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate)
                  + s r)))) :
    ENNReal.ofReal L ≤ rxXrunFloor m f c :=
  le_rxXrunFloor_of_hyperExp2_bounds hR c hκ k (fun _ => 1) μ μ s
    (fun _ => zero_le_one) (fun _ => le_rfl) hμ hμ hs
    (fun r => by simp [hlaw r])
    (by simpa using hL)

/-- Tail lower bound on the `expTruncate` expectation: for any `0 < L₀`, `0 ≤ lam`, and
monotone `g`, `exp (-lam * L₀) * g L₀ * F (Ici L₀) ≤ ∫⁻ L, expTruncate lam g L ∂F`. -/
theorem exp_mul_tail_le_lintegral_expTruncate {lam L₀ : ℝ} (hlam : 0 ≤ lam) (hL₀ : 0 < L₀)
    {g : ℝ → ℝ≥0∞} (hg : Monotone g) (F : Measure ℝ) :
    ENNReal.ofReal (Real.exp (-lam * L₀)) * g L₀ * F (Set.Ici L₀)
      ≤ ∫⁻ L, expTruncate lam g L ∂F := by
  have hpt : ∀ L ∈ Set.Ici L₀, ENNReal.ofReal (Real.exp (-lam * L₀)) * g L₀
      ≤ expTruncate lam g L := fun L hL => by
    have hLpos : 0 < L := lt_of_lt_of_le hL₀ hL
    unfold expTruncate
    rw [ite_eq_right (not_le.mpr hLpos)]
    have hsub : Set.Ioo L₀ L ⊆ Set.Ioo 0 L := fun t ht => ⟨lt_trans hL₀ ht.1, ht.2⟩
    have hint : ENNReal.ofReal (Real.exp (-lam * L₀) - Real.exp (-lam * L)) * g L₀
        ≤ ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume := by
      calc ENNReal.ofReal (Real.exp (-lam * L₀) - Real.exp (-lam * L)) * g L₀
          = (∫⁻ t in Set.Ioo L₀ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) ∂volume) * g L₀ := by
            rw [lintegral_exp_density_Ioo hlam hL]
        _ = ∫⁻ t in Set.Ioo L₀ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g L₀ ∂volume :=
            (lintegral_mul_const _ (by fun_prop)).symm
        _ ≤ ∫⁻ t in Set.Ioo L₀ L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_right (hg ht.1.le) _
        _ ≤ ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume :=
            lintegral_mono_set hsub
    have hle_exp : Real.exp (-lam * L) ≤ Real.exp (-lam * L₀) :=
      Real.exp_le_exp.mpr (by nlinarith [show L₀ ≤ L from hL])
    calc ENNReal.ofReal (Real.exp (-lam * L₀)) * g L₀
        = ENNReal.ofReal (Real.exp (-lam * L) + (Real.exp (-lam * L₀) - Real.exp (-lam * L)))
            * g L₀ := by congr 2; ring
      _ = ENNReal.ofReal (Real.exp (-lam * L)) * g L₀
            + ENNReal.ofReal (Real.exp (-lam * L₀) - Real.exp (-lam * L)) * g L₀ := by
          rw [ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hle_exp), add_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-lam * L)) * g L
            + ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t ∂volume :=
          add_le_add (mul_le_mul_right (hg hL) _) hint
  calc ENNReal.ofReal (Real.exp (-lam * L₀)) * g L₀ * F (Set.Ici L₀)
      = ∫⁻ _ in Set.Ici L₀, ENNReal.ofReal (Real.exp (-lam * L₀)) * g L₀ ∂F := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ L in Set.Ici L₀, expTruncate lam g L ∂F := setLIntegral_mono' measurableSet_Ici hpt
    _ ≤ ∫⁻ L, expTruncate lam g L ∂F := setLIntegral_le_lintegral _ _

/-- Propagation-delay lower bound on `remoteLevelFloor`: on any remote speaker `r` with
`(c.latency : ℝ) * f.roundTrip m.sender (m.host r) ≤ C_lvl`, causal propagation delay alone
contributes at least `(c.latency : ℝ) * (f.roundTrip m.sender (m.host r) / 2)`. -/
theorem le_remoteLevelFloor_of_latency_rtt [DecidableEq H] {m : Told H R} {f : Member m}
    (c : Weights) {wM wD u C_lvl : ℝ} {r : Fin R} (hr : m.host r ≠ m.sender)
    (hC : (c.latency : ℝ) * f.roundTrip m.sender (m.host r) ≤ C_lvl) :
    ENNReal.ofReal ((c.latency : ℝ) * (f.roundTrip m.sender (m.host r) / 2))
      ≤ remoteLevelFloor m f c wM wD u C_lvl r := by
  unfold remoteLevelFloor
  rw [ite_eq_right hr]
  set pH := hostClearProb m f r
  set pL := linkIdleProb m f r
  set Rtt := f.roundTrip m.sender (m.host r)
  have hpH0 : 0 ≤ pH := (hostClearProb_pos m f r).le
  have hpH1 : pH ≤ 1 := hostClearProb_le_one m f r
  have hpL0 : 0 ≤ pL := (linkIdleProb_pos m f r).le
  have hpL1 : pL ≤ 1 := linkIdleProb_le_one m f r
  have hsum1 : ENNReal.ofReal (1 - pH) + ENNReal.ofReal (pH * (1 - pL))
      + ENNReal.ofReal (pH * pL) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpH1) (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)),
      ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hpH0 hpL0),
      show 1 - pH + pH * (1 - pL) + pH * pL = 1 by ring, ENNReal.ofReal_one]
  have hv1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((c.latency : ℝ) * (s * Rtt))
        ≤ v1Cont m f c wM wD u C_lvl r (s * Rtt) := fun s hs => by
    unfold v1Cont
    refine le_iInf fun B => le_iInf fun hB => le_trans ?_ le_self_add
    refine ENNReal.ofReal_le_ofReal (le_min ?_ ?_)
    · unfold levelPenalty
      have hB' : 0 ≤ B := hB
      have hlat : (c.latency : ℝ) * (s * Rtt) ≤ (c.latency : ℝ) * (s * Rtt + B) :=
        mul_le_mul_of_nonneg_left (by linarith) c.latency.coe_nonneg
      have htr : 0 ≤ (c.tracking : ℝ) * (s * Rtt + B - m.targetLatency) ^ 2 := by
        have := c.tracking.coe_nonneg; positivity
      linarith
    · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (f.roundTrip_pos _ _).le hs.2.le)
        c.latency.coe_nonneg).trans hC
  have hae : ∀ᵐ s ∂(betaMeasure (m.pairShape m.sender (m.host r))
        (m.pairShape m.sender (m.host r))),
      ENNReal.ofReal ((c.latency : ℝ) * Rtt) * ENNReal.ofReal s
        ≤ ENNReal.ofReal (1 - pH) * v1Cont m f c wM wD u C_lvl r (s * Rtt)
          + ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r (s * Rtt)
          + ENNReal.ofReal (pH * pL) * v3Cont m f c wM wD u C_lvl r (s * Rtt) :=
    fe_betaMeasure_ae_Ioo.mono fun s hs => by
      have h12 := v1Cont_le_v2Cont m f c wM wD u C_lvl r (s * Rtt)
      have h23 := v2Cont_le_v3Cont m f c wM wD u C_lvl r (s * Rtt)
      calc ENNReal.ofReal ((c.latency : ℝ) * Rtt) * ENNReal.ofReal s
          = ENNReal.ofReal ((c.latency : ℝ) * (s * Rtt)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg c.latency.coe_nonneg (f.roundTrip_pos _ _).le)]
            congr 1; ring
        _ ≤ v1Cont m f c wM wD u C_lvl r (s * Rtt) := hv1 s hs
        _ = (ENNReal.ofReal (1 - pH) + ENNReal.ofReal (pH * (1 - pL))
              + ENNReal.ofReal (pH * pL)) * v1Cont m f c wM wD u C_lvl r (s * Rtt) := by
            rw [hsum1, one_mul]
        _ = ENNReal.ofReal (1 - pH) * v1Cont m f c wM wD u C_lvl r (s * Rtt)
              + ENNReal.ofReal (pH * (1 - pL)) * v1Cont m f c wM wD u C_lvl r (s * Rtt)
              + ENNReal.ofReal (pH * pL) * v1Cont m f c wM wD u C_lvl r (s * Rtt) := by
            rw [add_mul, add_mul]
        _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_right h12 _))
            (mul_le_mul_right (h12.trans h23) _)
  calc ENNReal.ofReal ((c.latency : ℝ) * (Rtt / 2))
      = ENNReal.ofReal ((c.latency : ℝ) * Rtt) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg c.latency.coe_nonneg (f.roundTrip_pos _ _).le)]
        congr 1; ring
    _ = ∫⁻ s, ENNReal.ofReal ((c.latency : ℝ) * Rtt) * ENNReal.ofReal s
          ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))) := by
        rw [lintegral_const_mul _ ENNReal.measurable_ofReal,
          fe_betaMeasure_lintegral_id (m.pairShape_pos m.sender (m.host r))]
    _ ≤ _ := lintegral_mono_ae hae

/-- Threshold-split lower bound on `remoteLevelFloor`: splitting the buffer infimum at `B₀ ≥ 0`
yields `pH_lo * min (min L_pen C_lvl) L_dist` from `hostDisturbanceRaw + linkSlowDisturbanceRaw`
at `B₀` and a uniform penalty floor `L_pen` above `B₀` (works for both latency and tracking). -/
theorem le_remoteLevelFloor_of_split_bounds [DecidableEq H] {m : Told H R} {f : Member m}
    (c : Weights) {wM wD u C_lvl B₀ L_pen L_dist pH_lo : ℝ} {r : Fin R}
    (hr : m.host r ≠ m.sender) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (hpH_lo0 : 0 ≤ pH_lo) (hpH : pH_lo ≤ hostClearProb m f r)
    (hpen : ∀ δ ≥ 0, ∀ B ≥ B₀, L_pen ≤ levelPenalty c m.targetLatency δ B)
    (hdist : ENNReal.ofReal L_dist
      ≤ hostDisturbanceRaw m f wM wD u r B₀ + linkSlowDisturbanceRaw m f wM wD u r B₀) :
    ENNReal.ofReal (pH_lo * min (min L_pen C_lvl) L_dist)
      ≤ remoteLevelFloor m f c wM wD u C_lvl r := by
  have _ : IsProbabilityMeasure
      (betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))) :=
    isProbabilityMeasureBeta (m.pairShape_pos _ _) (m.pairShape_pos _ _)
  unfold remoteLevelFloor
  rw [ite_eq_right hr]
  set pH := hostClearProb m f r
  set pL := linkIdleProb m f r
  set M := min (min L_pen C_lvl) L_dist
  have hantiH : ∀ B ≤ B₀, hostDisturbanceRaw m f wM wD u r B₀
      ≤ hostDisturbanceRaw m f wM wD u r B := fun B hB => by
    unfold hostDisturbanceRaw
    rw [ite_eq_right hr, ite_eq_right hr]
    exact mul_le_mul_right (lintegral_mono fun L =>
      expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t hB) L) _
  have hantiL : ∀ B ≤ B₀, linkSlowDisturbanceRaw m f wM wD u r B₀
      ≤ linkSlowDisturbanceRaw m f wM wD u r B := fun B hB => by
    unfold linkSlowDisturbanceRaw
    rw [ite_eq_right hr, ite_eq_right hr]
    exact add_le_add
      (mul_le_mul_right (lintegral_mono fun L =>
        expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t hB) L) _)
      (mul_le_mul_right (lintegral_mono fun L =>
        expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t hB) L) _)
  have hv2 : ∀ δ ≥ 0, ENNReal.ofReal M ≤ v2Cont m f c wM wD u C_lvl r δ := fun δ hδ => by
    unfold v2Cont
    refine le_iInf fun B => le_iInf fun _ => ?_
    rcases le_total B₀ B with hge | hle
    · refine le_trans ?_ (le_self_add.trans le_self_add)
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_min (hpen δ hδ B hge) le_rfl))
    · refine le_trans ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hdist) ?_
      rw [add_assoc]
      exact (add_le_add (hantiH B hle) (hantiL B hle)).trans le_add_self
  have hpL0 : 0 ≤ pL := (linkIdleProb_pos m f r).le
  have hpL1 : pL ≤ 1 := linkIdleProb_le_one m f r
  have hpH0 : 0 ≤ pH := (hostClearProb_pos m f r).le
  have hpH_sum : ENNReal.ofReal (pH * (1 - pL)) + ENNReal.ofReal (pH * pL)
      = ENNReal.ofReal pH := by
    rw [← ENNReal.ofReal_add (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)) (mul_nonneg hpH0 hpL0)]
    congr 1; ring
  have hae : ∀ᵐ s ∂(betaMeasure (m.pairShape m.sender (m.host r))
        (m.pairShape m.sender (m.host r))),
      ENNReal.ofReal (pH_lo * M)
        ≤ ENNReal.ofReal (1 - pH) * v1Cont m f c wM wD u C_lvl r
            (s * f.roundTrip m.sender (m.host r))
          + ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r))
          + ENNReal.ofReal (pH * pL) * v3Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r)) :=
    fe_betaMeasure_ae_Ioo.mono fun s hs => by
      have hδ : 0 ≤ s * f.roundTrip m.sender (m.host r) :=
        mul_nonneg hs.1.le (f.roundTrip_pos _ _).le
      have h23 := v2Cont_le_v3Cont m f c wM wD u C_lvl r (s * f.roundTrip m.sender (m.host r))
      calc ENNReal.ofReal (pH_lo * M)
          = ENNReal.ofReal pH_lo * ENNReal.ofReal M := ENNReal.ofReal_mul hpH_lo0
        _ ≤ ENNReal.ofReal pH * v2Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hpH) (hv2 _ hδ)
        _ = ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r))
            + ENNReal.ofReal (pH * pL) * v2Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r)) := by rw [← hpH_sum, add_mul]
        _ ≤ ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r))
            + ENNReal.ofReal (pH * pL) * v3Cont m f c wM wD u C_lvl r
              (s * f.roundTrip m.sender (m.host r)) :=
            add_le_add le_rfl (mul_le_mul_right h23 _)
        _ ≤ _ := by rw [add_assoc]; exact le_add_self
  calc ENNReal.ofReal (pH_lo * M)
      = ∫⁻ _, ENNReal.ofReal (pH_lo * M)
          ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae hae

/-- Pure-rational lower bound on `hostClearProb m f r` from an upper bound `load_hi` on the
sender host's pause load `hostPauseRate m.sender * ∫ x, x ∂(hostPauseLength m.sender)`. -/
theorem le_hostClearProb_of_bounds {m : Told H R} {f : Member m} (r : Fin R)
    {load_hi pH_lo : ℝ}
    (hload : f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender) ≤ load_hi)
    (hload1 : load_hi ≤ 1)
    (hp : pH_lo
      ≤ (1 - load_hi) * (1 - f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r))) :
    pH_lo ≤ hostClearProb m f r := by
  unfold hostClearProb
  split_ifs with hz
  · rw [hz, zero_mul] at hload
    rw [hz, zero_mul, sub_zero, mul_one] at hp
    linarith
  · refine hp.trans ?_
    have h1 : 1 - load_hi
        ≤ 1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender) := by
      linarith
    have h2 : 1 - f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r)
        ≤ Real.exp (-f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r)) := by
      simpa [neg_mul] using fe_exp_neg_ge_one_sub
        (f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r))
    have h3 : (1 - load_hi) * (1 - f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r))
        ≤ (1 - load_hi) * Real.exp (-f.hostPauseRate m.sender * f.roundTrip m.sender (m.host r)) :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hload1)
    exact h3.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)

/-- Pure-rational lower bound on `jointLevelAndRxFloor m f c wM wM_loc u C_lvl` from
per-speaker rational lower bounds `L_r`. -/
theorem le_jointLevelAndRxFloor_of_bounds [DecidableEq H] {m : Told H R} {f : Member m}
    (hR : 0 < R) (c : Weights) {wM wM_loc u C_lvl L : ℝ} (L_r : Fin R → ℝ)
    (hLr0 : ∀ r, 0 ≤ L_r r)
    (hloc : ∀ r, m.host r = m.sender →
      ENNReal.ofReal (L_r r) ≤ ENNReal.ofReal wM_loc * rxXrunRateLower m f r)
    (hrem : ∀ r, m.host r ≠ m.sender →
      ENNReal.ofReal (L_r r) ≤ remoteLevelFloor m f c wM c.discontinuities u C_lvl r)
    (hL : L ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, L_r r) :
    ENNReal.ofReal L ≤ jointLevelAndRxFloor m f c wM wM_loc u C_lvl := by
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg R)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => hLr0 r]
  unfold jointLevelAndRxFloor
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]; exact hloc r hr
  · rw [ite_eq_right hr]; exact hrem r hr

/-- Pure-rational lower bound on `lossCapacityFloor m f c u`. -/
theorem le_lossCapacityFloor_of_bounds [DecidableEq H] {m : Told H R} {f : Member m}
    (hR : 0 < R) (c : Weights) {u L : ℝ} (hu1 : u < 1)
    (hL : L ≤ (R : ℝ)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else capMissedWeight c u * max 0 ((1 - u) * m.rate * (1 - m.clockTolerance)
        - (1 - f.lossProbability m.sender (m.host r)) * (m.frames : ℝ))) :
    ENNReal.ofReal L ≤ lossCapacityFloor m f c u := by
  have hw0 : 0 ≤ capMissedWeight c u := capMissedWeight_nonneg c hu1
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg R)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hw0 (le_max_left _ _)]
  unfold lossCapacityFloor lossCapacityRate
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  by_cases hr : m.host r = m.sender
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hw0)
    have h1 : (1 - u) * m.rate * (1 - m.clockTolerance)
        ≤ (1 - u) * m.rate * Real.exp (-m.clockTolerance) :=
      mul_le_mul_of_nonneg_left (fe_exp_neg_ge_one_sub _)
        (mul_nonneg (sub_pos.mpr hu1).le m.rate_pos.le)
    linarith

/-- Master rational lower bound on `coupledCodedE2ECombinedFloor m f c u C_lvl`, taking the
maximum of the end-to-end, asymmetry, and receiver-xrun components minus `bridgeRateErr`. -/
theorem le_coupledCodedE2ECombinedFloor_of_bounds [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl L_e2e p_int L_asym L_rx err_hi L : ℝ}
    (hp0 : 0 ≤ p_int) (herr0 : 0 ≤ err_hi)
    (he2e : ENNReal.ofReal L_e2e ≤ coupledCodedEndToEndFloor m f c u C_lvl)
    (hint : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hasym : ENNReal.ofReal L_asym ≤ bayesAsymRisk m f c)
    (hrx : ENNReal.ofReal L_rx ≤ rxXrunFloor m f c)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ max L_e2e (max (p_int * L_asym) L_rx) - err_hi) :
    ENNReal.ofReal L ≤ coupledCodedE2ECombinedFloor m f c u C_lvl := by
  unfold coupledCodedE2ECombinedFloor
  have hmax : ENNReal.ofReal (max L_e2e (max (p_int * L_asym) L_rx))
      ≤ max (coupledCodedEndToEndFloor m f c u C_lvl)
          (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c)) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_max, ENNReal.ofReal_mul hp0]
    exact max_le_max he2e (max_le_max (mul_le_mul' hint hasym) hrx)
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (max L_e2e (max (p_int * L_asym) L_rx) - err_hi) :=
        ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal (max L_e2e (max (p_int * L_asym) L_rx)) - ENNReal.ofReal err_hi :=
        ENNReal.ofReal_sub _ herr0
    _ ≤ _ := tsub_le_tsub hmax (ENNReal.ofReal_le_ofReal herr)

/-- Additive end-to-end rational lower bound on `coupledCodedE2ECombinedFloor m f c u C_lvl`
combining `interiorProb * bayesAsymRisk (syncWeights c)` and `jointLevelAndRxFloor` with zero
double-counting. -/
theorem le_coupledCodedE2ECombinedFloor_of_endToEnd [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl p_int L_sync L_joint err_hi L : ℝ}
    (hp0 : 0 ≤ p_int) (hLs0 : 0 ≤ L_sync) (hLj0 : 0 ≤ L_joint) (herr0 : 0 ≤ err_hi)
    (hint : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hsync : ENNReal.ofReal L_sync ≤ bayesAsymRisk m f (syncWeights c))
    (hjoint : ENNReal.ofReal L_joint ≤ jointLevelAndRxFloor m f c
      (effMissedWeightE2E m f c C_lvl u) (localMissedWeightE2E m f c u) u C_lvl)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ p_int * L_sync + L_joint - err_hi) :
    ENNReal.ofReal L ≤ coupledCodedE2ECombinedFloor m f c u C_lvl := by
  have he2e : ENNReal.ofReal (p_int * L_sync + L_joint)
      ≤ coupledCodedEndToEndFloor m f c u C_lvl := by
    refine le_trans ?_ (endToEndLowerFloor_le_coupledCodedEndToEndFloor m f c u C_lvl)
    unfold endToEndLowerFloor
    rw [ENNReal.ofReal_add (mul_nonneg hp0 hLs0) hLj0, ENNReal.ofReal_mul hp0]
    exact add_le_add (mul_le_mul' hint hsync) hjoint
  exact le_coupledCodedE2ECombinedFloor_of_bounds c (p_int := 0) (L_asym := 0) (L_rx := 0)
    le_rfl herr0 he2e (by simp) (by simp) (by simp) herr
    (hL.trans (sub_le_sub_right (le_max_left _ _) _))

/-- Master rational lower bound on `coupledE2ECombinedFloor m f c u C_lvl` for uncoded
`Compared` solutions. -/
theorem le_coupledE2ECombinedFloor_of_bounds [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl L_e2e p_int L_asym L_rx err_hi L : ℝ}
    (hp0 : 0 ≤ p_int) (herr0 : 0 ≤ err_hi)
    (he2e : ENNReal.ofReal L_e2e ≤ coupledEndToEndFloor m f c u C_lvl)
    (hint : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hasym : ENNReal.ofReal L_asym ≤ bayesAsymRisk m f c)
    (hrx : ENNReal.ofReal L_rx ≤ rxXrunFloor m f c)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ max L_e2e (max (p_int * L_asym) L_rx) - err_hi) :
    ENNReal.ofReal L ≤ coupledE2ECombinedFloor m f c u C_lvl := by
  unfold coupledE2ECombinedFloor
  have hmax : ENNReal.ofReal (max L_e2e (max (p_int * L_asym) L_rx))
      ≤ max (coupledEndToEndFloor m f c u C_lvl)
          (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c)) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_max, ENNReal.ofReal_mul hp0]
    exact max_le_max he2e (max_le_max (mul_le_mul' hint hasym) hrx)
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (max L_e2e (max (p_int * L_asym) L_rx) - err_hi) :=
        ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal (max L_e2e (max (p_int * L_asym) L_rx)) - ENNReal.ofReal err_hi :=
        ENNReal.ofReal_sub _ herr0
    _ ≤ _ := tsub_le_tsub hmax (ENNReal.ofReal_le_ofReal herr)

/-- Bridge from `coupledCodedE2ECombinedFloor` into `universalCodedFloor` under
`CodedCoupledCond`. -/
theorem le_universalCodedFloor_of_cond [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {c : Weights} {u C_lvl L : ℝ} (hcond : CodedCoupledCond m f c u C_lvl)
    (h : ENNReal.ofReal L ≤ coupledCodedE2ECombinedFloor m f c u C_lvl) :
    ENNReal.ofReal L ≤ universalCodedFloor m f c u C_lvl :=
  h.trans (coupledCodedE2ECombinedFloor_le_universalCodedFloor m f c hcond)

/-- Bridge from `coupledE2ECombinedFloor` into `universalUncodedFloor` under
`UncodedCoupledCond`. -/
theorem le_universalUncodedFloor_of_cond [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {c : Weights} {u C_lvl L : ℝ} (hcond : UncodedCoupledCond m f c u C_lvl)
    (h : ENNReal.ofReal L ≤ coupledE2ECombinedFloor m f c u C_lvl) :
    ENNReal.ofReal L ≤ universalUncodedFloor m f c u C_lvl :=
  h.trans (coupledE2ECombinedFloor_le_universalUncodedFloor m f c hcond)

/-- Under `CodedCoupledCond`, `universalCodedFloor` is bounded above by `universalUncodedFloor`. -/
theorem universalCodedFloor_le_universalUncodedFloor_of_cond [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (_hcond : CodedCoupledCond m f c u C_lvl) :
    universalCodedFloor m f c u C_lvl ≤ universalUncodedFloor m f c u C_lvl :=
  universalCodedFloor_le_universalUncodedFloor m f c u C_lvl

/-- Unconditional receiver-xrun lower bound on `universalCodedFloor` (valid both inside and
outside `CodedCoupledCond`). -/
theorem rxXrunFloor_sub_bridgeRateErr_le_universalCodedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) :
    rxXrunFloor m f c - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalCodedFloor m f c u C_lvl :=
  tsub_le_self.trans (rxXrunFloor_le_universalCodedFloor m f c u C_lvl)

/-- Outside `CodedCoupledCond`, `universalCodedFloor` dominates `interiorProb * bayesAsymRisk`
with zero `bridgeRateErr` deduction whenever `AsymMissedCond` holds. -/
theorem asym_le_universalCodedFloor_of_not_cond [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (_hnot : ¬ CodedCoupledCond m f c u C_lvl) (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hasym : AsymMissedCond m f c u) :
    interiorProb m f * bayesAsymRisk m f c ≤ universalCodedFloor m f c u C_lvl :=
  asym_le_universalCodedFloor m f c hR hu0 hu1 hasym

/-- Peer-graph Bayes asymmetry lower bound on `universalCodedFloor` valid both inside and
outside `CodedCoupledCond`. -/
theorem asym_sub_bridgeRateErr_le_universalCodedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hasym : AsymMissedCond m f c u) :
    interiorProb m f * bayesAsymRisk m f c
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalCodedFloor m f c u C_lvl :=
  tsub_le_self.trans (asym_le_universalCodedFloor m f c hR hu0 hu1 hasym)

/-- Outside `CodedCoupledCond`, `universalCodedFloor` dominates `jointLevelAndRxFloor` minus only
`bridgeRateErr m c C_lvl u` (without requiring `effMissedWeightE2E > 0` or `AsymMissedCond`). -/
theorem jointLevelAndRxFloor_sub_le_universalCodedFloor_of_not_cond [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (_hnot : ¬ CodedCoupledCond m f c u C_lvl) (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hC : 0 ≤ C_lvl) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 < effMissedWeight m c C_lvl u) :
    jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c C_lvl u)
      ≤ universalCodedFloor m f c u C_lvl := by
  classical
  refine le_trans ?_ (universalCodedFallback_le_universalCodedFloor m f c u C_lvl)
  unfold universalCodedFallback
  refine le_trans ?_ (le_max_right _ _)
  rw [ite_eq_left ⟨hR, hu0, hu1⟩]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  rw [ite_eq_left ⟨hC, hpos, hwM⟩]

/-- Unconditional rational receiver-xrun lower bound on `universalCodedFloor` (valid both inside
and outside `CodedCoupledCond`). -/
theorem le_universalCodedFloor_of_rxXrun_sub [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl L_rx err_hi L : ℝ}
    (herr0 : 0 ≤ err_hi)
    (hrx : ENNReal.ofReal L_rx ≤ rxXrunFloor m f c)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ L_rx - err_hi) :
    ENNReal.ofReal L ≤ universalCodedFloor m f c u C_lvl := by
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (L_rx - err_hi) := ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal L_rx - ENNReal.ofReal err_hi := ENNReal.ofReal_sub _ herr0
    _ ≤ rxXrunFloor m f c - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
        tsub_le_tsub hrx (ENNReal.ofReal_le_ofReal herr)
    _ ≤ universalCodedFloor m f c u C_lvl :=
        rxXrunFloor_sub_bridgeRateErr_le_universalCodedFloor m f c u C_lvl

/-- Unconditional rational peer-graph asymmetry lower bound on `universalCodedFloor` (valid both
inside and outside `CodedCoupledCond`). -/
theorem le_universalCodedFloor_of_asym_sub [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl p_int L_asym err_hi L : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hasymCond : AsymMissedCond m f c u)
    (hp0 : 0 ≤ p_int) (herr0 : 0 ≤ err_hi)
    (hint : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hasym : ENNReal.ofReal L_asym ≤ bayesAsymRisk m f c)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ p_int * L_asym - err_hi) :
    ENNReal.ofReal L ≤ universalCodedFloor m f c u C_lvl := by
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (p_int * L_asym - err_hi) := ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal (p_int * L_asym) - ENNReal.ofReal err_hi := ENNReal.ofReal_sub _ herr0
    _ = ENNReal.ofReal p_int * ENNReal.ofReal L_asym - ENNReal.ofReal err_hi := by
        rw [ENNReal.ofReal_mul hp0]
    _ ≤ interiorProb m f * bayesAsymRisk m f c
          - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
        tsub_le_tsub (mul_le_mul' hint hasym) (ENNReal.ofReal_le_ofReal herr)
    _ ≤ universalCodedFloor m f c u C_lvl :=
        asym_sub_bridgeRateErr_le_universalCodedFloor m f c hR hu0 hu1 hasymCond

/-- Outside `UncodedCoupledCond`, `universalUncodedFloor` dominates `rxXrunFloor` with zero
`bridgeRateErr` deduction. -/
theorem rxXrunFloor_le_universalUncodedFloor_of_not_cond [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (_hnot : ¬ UncodedCoupledCond m f c u C_lvl) :
    rxXrunFloor m f c ≤ universalUncodedFloor m f c u C_lvl :=
  rxXrunFloor_le_universalUncodedFloor m f c u C_lvl

/-- Unconditional receiver-xrun lower bound on `universalUncodedFloor` (valid both inside and
outside `UncodedCoupledCond`). -/
theorem rxXrunFloor_sub_bridgeRateErr_le_universalUncodedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) :
    rxXrunFloor m f c - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalUncodedFloor m f c u C_lvl :=
  tsub_le_self.trans (rxXrunFloor_le_universalUncodedFloor m f c u C_lvl)

/-- Peer-graph Bayes asymmetry lower bound on `universalUncodedFloor` valid both inside and
outside `UncodedCoupledCond`. -/
theorem asym_sub_bridgeRateErr_le_universalUncodedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hasym : AsymMissedCond m f c u) :
    interiorProb m f * bayesAsymRisk m f c
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalUncodedFloor m f c u C_lvl :=
  tsub_le_self.trans (asym_le_universalUncodedFloor m f c hR hu0 hu1 hasym)

/-- Unconditional capacity-overload lower bound on `universalUncodedFloor` valid both inside
and outside `UncodedCoupledCond`. -/
theorem lossCapacityFloor_sub_bridgeRateErr_le_universalUncodedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    lossCapacityFloor m f c u - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ universalUncodedFloor m f c u C_lvl :=
  tsub_le_self.trans (lossCapacityFloor_le_universalUncodedFloor m f c hR hu0 hu1)

/-- Unconditional rational receiver-xrun lower bound on `universalUncodedFloor` (valid both
inside and outside `UncodedCoupledCond`). -/
theorem le_universalUncodedFloor_of_rxXrun_sub [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl L_rx err_hi L : ℝ}
    (herr0 : 0 ≤ err_hi)
    (hrx : ENNReal.ofReal L_rx ≤ rxXrunFloor m f c)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ L_rx - err_hi) :
    ENNReal.ofReal L ≤ universalUncodedFloor m f c u C_lvl := by
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (L_rx - err_hi) := ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal L_rx - ENNReal.ofReal err_hi := ENNReal.ofReal_sub _ herr0
    _ ≤ rxXrunFloor m f c - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
        tsub_le_tsub hrx (ENNReal.ofReal_le_ofReal herr)
    _ ≤ universalUncodedFloor m f c u C_lvl :=
        rxXrunFloor_sub_bridgeRateErr_le_universalUncodedFloor m f c u C_lvl

/-- Unconditional rational peer-graph asymmetry lower bound on `universalUncodedFloor` (valid
both inside and outside `UncodedCoupledCond`). -/
theorem le_universalUncodedFloor_of_asym_sub [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (c : Weights) {u C_lvl p_int L_asym err_hi L : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hasymCond : AsymMissedCond m f c u)
    (hp0 : 0 ≤ p_int) (herr0 : 0 ≤ err_hi)
    (hint : ENNReal.ofReal p_int ≤ interiorProb m f)
    (hasym : ENNReal.ofReal L_asym ≤ bayesAsymRisk m f c)
    (herr : bridgeRateErr m c (e2eLevelCap m f c C_lvl) u ≤ err_hi)
    (hL : L ≤ p_int * L_asym - err_hi) :
    ENNReal.ofReal L ≤ universalUncodedFloor m f c u C_lvl := by
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (p_int * L_asym - err_hi) := ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal (p_int * L_asym) - ENNReal.ofReal err_hi := ENNReal.ofReal_sub _ herr0
    _ = ENNReal.ofReal p_int * ENNReal.ofReal L_asym - ENNReal.ofReal err_hi := by
        rw [ENNReal.ofReal_mul hp0]
    _ ≤ interiorProb m f * bayesAsymRisk m f c
          - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
        tsub_le_tsub (mul_le_mul' hint hasym) (ENNReal.ofReal_le_ofReal herr)
    _ ≤ universalUncodedFloor m f c u C_lvl :=
        asym_sub_bridgeRateErr_le_universalUncodedFloor m f c hR hu0 hu1 hasymCond

end RxAndCoupledFloors

/-! ## Section 3 — Non-ARQ outage floor evaluators -/

section NoArqEvaluators

/-- One-line pure-rational lower bound on `NoArq.noArqOutageFloor` for two-phase
hyper-exponential burst-outage laws
`ENNReal.ofReal (p r) • expMeasure (μ₁ r) + ENNReal.ofReal (1 - p r) • expMeasure (μ₂ r)`
(`norm_num [expNegPadeFloor]`). -/
theorem le_noArqOutageFloor_of_hyperExp2_bounds [DecidableEq H] {m : Told H R} {f : Member m}
    (hR : 0 < R) (c : Weights) {u L : ℝ} (hu1 : u ≤ 1) (hκ : m.clockTolerance ≤ 1)
    (k : ℕ) (p μ₁ μ₂ s : Fin R → ℝ)
    (hp0 : ∀ r, m.host r ≠ m.sender → 0 ≤ p r)
    (hp1 : ∀ r, m.host r ≠ m.sender → p r ≤ 1)
    (hμ₁ : ∀ r, m.host r ≠ m.sender → 0 < μ₁ r)
    (hμ₂ : ∀ r, m.host r ≠ m.sender → 0 < μ₂ r)
    (hs : ∀ r, 0 < s r)
    (hlaw : ∀ r, m.host r ≠ m.sender →
      f.outageLength m.sender (m.host r) =
        ENNReal.ofReal (p r) • expMeasure (μ₁ r)
          + ENNReal.ofReal (1 - p r) • expMeasure (μ₂ r))
    (hL : L ≤ (c.missed : ℝ) * ((1 - u) * m.rate * (1 - m.clockTolerance) / 6)
      * ((R : ℝ)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then 0
          else (f.outageRate m.sender (m.host r) * s r)
            * (p r * expNegPadeFloor k ((f.outageRate m.sender (m.host r) + μ₁ r) * s r)
              + (1 - p r)
                * expNegPadeFloor k ((f.outageRate m.sender (m.host r) + μ₂ r) * s r)))) :
    ENNReal.ofReal L ≤ Unisono.Solutions.NoArq.noArqOutageFloor m f c u := by
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h1κ : 0 ≤ 1 - m.clockTolerance := sub_nonneg.mpr hκ
  have hfac0 : 0 ≤ (1 - u) * m.rate * (1 - m.clockTolerance) / 6 := by
    have := m.rate_pos.le; positivity
  rw [ENNReal.ofReal_mul (mul_nonneg c.missed.coe_nonneg hfac0),
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg R)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by
      by_cases hr : m.host r = m.sender
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (f.outageRate_nonneg _ _) (hs r).le)
          (add_nonneg (mul_nonneg (hp0 r hr) (expNegPadeFloor_nonneg k _))
            (mul_nonneg (sub_nonneg.mpr (hp1 r hr)) (expNegPadeFloor_nonneg k _)))]
  refine le_trans ?_ (Unisono.Solutions.NoArq.exp_mul_outageLength_le_noArqOutageFloor m f c u s hs)
  refine mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fe_exp_neg_ge_one_sub _) (mul_nonneg h1u m.rate_pos.le))
      (by norm_num)
  · by_cases hr : m.host r = m.sender
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      rw [hlaw r hr, fe_hyperExp2_Ioi_eq (hp0 r hr) (hp1 r hr) (hμ₁ r hr) (hμ₂ r hr) (hs r).le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (f.outageRate_nonneg _ _) (hs r).le))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-(f.outageRate m.sender (m.host r) * s r)) * Real.exp (-(μ₁ r * s r))
          = Real.exp (-((f.outageRate m.sender (m.host r) + μ₁ r) * s r)) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(f.outageRate m.sender (m.host r) * s r)) * Real.exp (-(μ₂ r * s r))
          = Real.exp (-((f.outageRate m.sender (m.host r) + μ₂ r) * s r)) := by
        rw [← Real.exp_add]; ring_nf
      have hcomb : Real.exp (-(f.outageRate m.sender (m.host r) * s r))
            * (f.outageRate m.sender (m.host r) * s r)
            * (p r * Real.exp (-(μ₁ r * s r)) + (1 - p r) * Real.exp (-(μ₂ r * s r)))
          = (f.outageRate m.sender (m.host r) * s r)
            * (p r * Real.exp (-((f.outageRate m.sender (m.host r) + μ₁ r) * s r))
              + (1 - p r) * Real.exp (-((f.outageRate m.sender (m.host r) + μ₂ r) * s r))) := by
        rw [← h1, ← h2]; ring
      rw [hcomb]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        (mul_nonneg (f.outageRate_nonneg _ _) (hs r).le)
      · exact mul_le_mul_of_nonneg_left (expNegPadeFloor_le_exp_neg k _) (hp0 r hr)
      · exact mul_le_mul_of_nonneg_left (expNegPadeFloor_le_exp_neg k _)
          (sub_nonneg.mpr (hp1 r hr))

/-- One-line pure-rational lower bound on `NoArq.noArqOutageFloor` for exponential burst-outage
laws `expMeasure (μ r)` (`norm_num [expNegPadeFloor]`). -/
theorem le_noArqOutageFloor_of_exp_bounds [DecidableEq H] {m : Told H R} {f : Member m}
    (hR : 0 < R) (c : Weights) {u L : ℝ} (hu1 : u ≤ 1) (hκ : m.clockTolerance ≤ 1)
    (k : ℕ) (μ s : Fin R → ℝ)
    (hμ : ∀ r, m.host r ≠ m.sender → 0 < μ r) (hs : ∀ r, 0 < s r)
    (hlaw : ∀ r, m.host r ≠ m.sender → f.outageLength m.sender (m.host r) = expMeasure (μ r))
    (hL : L ≤ (c.missed : ℝ) * ((1 - u) * m.rate * (1 - m.clockTolerance) / 6)
      * ((R : ℝ)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then 0
          else (f.outageRate m.sender (m.host r) * s r)
            * expNegPadeFloor k ((f.outageRate m.sender (m.host r) + μ r) * s r))) :
    ENNReal.ofReal L ≤ Unisono.Solutions.NoArq.noArqOutageFloor m f c u :=
  le_noArqOutageFloor_of_hyperExp2_bounds hR c hu1 hκ k (fun _ => 1) μ μ s
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hμ hμ hs
    (fun r hr => by simp [hlaw r hr])
    (by simpa using hL)

end NoArqEvaluators

end Unisono.Solutions.Adaptive
