/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.CostDecompV2
public import Unisono.Solutions.Optimal.ErgodicUpperV2
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Spec.Models.StreamingCodedMeasurable
public import Unisono.Spec.Restarts

/-!
# Good-Event, Hybrid Ergodic, and Poisson-Restart Cost Bridge for Coded Solutions

Bridges the stochastic execution of a `CodedSolution` in `StreamingWorld` to the
approved six-term objective without assuming a deterministic global latency bound
`∀ ω r n` or unproved linear-growth assumptions for perturbation or output accrual.

* **Section 1 — Pathwise Good-Event / Age-Capped `World.accruedCost` Bound:**
  `framePerturbConst`, `badFrameCap`, `framePerturbConst_add_le`,
  `frameCost_le_at`, `frameCost_le_badFrameCap`, `frameCost_eq_zero_of_muted`,
  `coded_accruedCost_le_of_goodEvent`, and
  `coded_accruedCost_le_of_goodEvent_warmup`.
* **Section 2 — Streaming Clock/Device Span and Finite-Horizon Index Caps:**
  `captureZeroBound`, `outZeroBound`, `spanSlack`, `captureIndexCap`,
  `outIndexCap`, `streaming_ae_frameSpan_le`, `streaming_ae_capture_lt_imp_lt`,
  and `streaming_ae_out_lt_imp_lt` (discharging frame-span bounds automatically
  from `Prior` and `Builds`).
* **Section 3 — Streaming BLUE Prior Moments & Perturbation Expectation:**
  `blueShiftNeg`, `expectedPerturbBound`, `integrable_and_integral_blueShiftNeg`,
  `integral_abs_blueShiftNeg_le_sqrt`,
  `integrable_and_ofReal_integral_shiftCost_blueShiftNeg`, and
  `lintegral_base_add_perturb_blueShiftNeg_le`.
* **Section 4 — Hybrid Continuous + Discrete Stationary Ergodic Upper Bound:**
  `HasHybridRate`, `coded_expectedCost_le_of_goodEvent_hybrid`, and
  `coded_expectedCost_le_of_goodEvent_stationary`, combining Graph-BLUE + Van
  Trees, continuous-time `Draw.shiftTime` stationary observables, discrete /
  adapted `limsup` average bounds, and a.s.-finite cold-start warmups.
* **Section 5 — Direct `CodedSolution` Poisson-Restart Upper Bound:**
  `codedAccruedCost`, `codedRestartCost`,
  `codedRestartExpectedCost`, `codedRestartExpectedCost_eq_tonelli`,
  `coded_restartExpectedCost_le_of_marginal_rate`,
  `coded_restartExpectedCost_le_of_goodEvent`, and
  `coded_restartExpectedCost_le_of_goodEvent_mutedWarmup`, derived directly via
  Tonelli and finite-horizon marginal probabilities without linear-growth hypotheses.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
  MeasureTheory ProbabilityTheory Filter Topology
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

/-! ## Section 1 — Pathwise Good-Event / Age-Capped `World.accruedCost` Bound -/

section PathwiseGoodEvent

variable {H : Type} {R : ℕ}

/-- Frame perturbation cost for a uniform nominal latency error `ε` against
levels `L` and target latency `L_tgt`. -/
def framePerturbConst (c : Weights) (L : Fin R → ℝ) (L_tgt ε : ℝ) : ℝ :=
  framePerturb c L L_tgt (fun _ _ => ε) 0

/-- Deterministic per-second frame-cost cap on any frame where every played
speaker has latency in `[0, L_cap]` (and unplayed speakers contribute zero). -/
def badFrameCap (c : Weights) (L_tgt L_cap : ℝ) : ℝ :=
  (c.sync : ℝ) * L_cap ^ 2
    + (c.latency : ℝ) * L_cap
    + (c.tracking : ℝ) * (max L_cap L_tgt) ^ 2

theorem framePerturbConst_nonneg (c : Weights) (L : Fin R → ℝ) (L_tgt : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ framePerturbConst c L L_tgt ε :=
  framePerturb_nonneg c L L_tgt (fun _ _ => hε) 0

theorem badFrameCap_nonneg (c : Weights) (L_tgt : ℝ) {L_cap : ℝ} (hcap : 0 ≤ L_cap) :
    0 ≤ badFrameCap c L_tgt L_cap := by
  unfold badFrameCap
  have h1 : 0 ≤ (c.sync : ℝ) * L_cap ^ 2 := mul_nonneg c.sync.coe_nonneg (sq_nonneg _)
  have h2 : 0 ≤ (c.latency : ℝ) * L_cap := mul_nonneg c.latency.coe_nonneg hcap
  have h3 : 0 ≤ (c.tracking : ℝ) * (max L_cap L_tgt) ^ 2 :=
    mul_nonneg c.tracking.coe_nonneg (sq_nonneg _)
  linarith

private theorem sum_pairs_abs_le (δ : Fin R → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (|δ p.1| + |δ p.2|)
      ≤ (R : ℝ) * ∑ r : Fin R, |δ r| := by
  set Slt := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  set Sgt := Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)
  have hswap : ∑ p ∈ Slt, |δ p.2| = ∑ p ∈ Sgt, |δ p.1| := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Slt, Sgt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro _ _; rfl
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  calc ∑ p ∈ Slt, (|δ p.1| + |δ p.2|)
      = ∑ p ∈ Slt, |δ p.1| + ∑ p ∈ Slt, |δ p.2| := Finset.sum_add_distrib
    _ = ∑ p ∈ Slt, |δ p.1| + ∑ p ∈ Sgt, |δ p.1| := by rw [hswap]
    _ = ∑ p ∈ Slt ∪ Sgt, |δ p.1| := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p : Fin R × Fin R, |δ p.1| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    _ = ∑ r : Fin R, ∑ _r' : Fin R, |δ r| := Fintype.sum_prod_type _
    _ = (R : ℝ) * ∑ r : Fin R, |δ r| := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

/-- Splitting `framePerturbConst` on shifted levels `L + δ` into the unshifted
perturbation plus a term purely linear in `ε` and the mean of `|δ r|`. -/
theorem framePerturbConst_add_le (hR : 0 < R) (c : Weights) (L δ : Fin R → ℝ)
    (L_tgt : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    framePerturbConst c (fun r => L r + δ r) L_tgt ε
      ≤ framePerturbConst c L L_tgt ε
        + (4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ)) * ε
          * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsync : syncPerturb (fun r => L r + δ r) (fun _ _ => ε) 0
      ≤ syncPerturb L (fun _ _ => ε) 0 + 4 * ε * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|) := by
    unfold syncPerturb
    have hpt : ∀ p : Fin R × Fin R,
        2 * |(L p.1 + δ p.1) - (L p.2 + δ p.2)| * (ε + ε) + (ε + ε) ^ 2
          ≤ (2 * |L p.1 - L p.2| * (ε + ε) + (ε + ε) ^ 2)
            + 4 * ε * (|δ p.1| + |δ p.2|) := fun p => by
      have habs : |(L p.1 + δ p.1) - (L p.2 + δ p.2)|
          ≤ |L p.1 - L p.2| + (|δ p.1| + |δ p.2|) := by
        have h1 : (L p.1 + δ p.1) - (L p.2 + δ p.2)
            = (L p.1 - L p.2) + (δ p.1 - δ p.2) := by ring
        rw [h1]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      nlinarith
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          (2 * |(L p.1 + δ p.1) - (L p.2 + δ p.2)| * (ε + ε) + (ε + ε) ^ 2)
        ≤ (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |L p.1 - L p.2| * (ε + ε) + (ε + ε) ^ 2))
          + 4 * ε * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
              (|δ p.1| + |δ p.2|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => hpt p
    have hinv0 : 0 ≤ ((R : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    calc ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |(L p.1 + δ p.1) - (L p.2 + δ p.2)| * (ε + ε) + (ε + ε) ^ 2)
        ≤ ((R : ℝ) ^ 2)⁻¹ * ((∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |L p.1 - L p.2| * (ε + ε) + (ε + ε) ^ 2))
            + 4 * ε * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
              (|δ p.1| + |δ p.2|)) := mul_le_mul_of_nonneg_left hsum hinv0
      _ = ((R : ℝ) ^ 2)⁻¹ * (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |L p.1 - L p.2| * (ε + ε) + (ε + ε) ^ 2))
          + 4 * ε * (((R : ℝ) ^ 2)⁻¹
            * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
              (|δ p.1| + |δ p.2|)) := by ring
      _ ≤ ((R : ℝ) ^ 2)⁻¹ * (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |L p.1 - L p.2| * (ε + ε) + (ε + ε) ^ 2))
          + 4 * ε * (((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * ∑ r : Fin R, |δ r|)) := by
            gcongr
            exact sum_pairs_abs_le δ
      _ = ((R : ℝ) ^ 2)⁻¹ * (∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |L p.1 - L p.2| * (ε + ε) + (ε + ε) ^ 2))
          + 4 * ε * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|) := by
            congr 2
            field_simp [hRpos.ne']
  have htrk : (R : ℝ)⁻¹ * ∑ r : Fin R, ((c.latency : ℝ) * ε
        + (c.tracking : ℝ) * (2 * |L r + δ r - L_tgt| * ε + ε ^ 2))
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, ((c.latency : ℝ) * ε
          + (c.tracking : ℝ) * (2 * |L r - L_tgt| * ε + ε ^ 2))
        + 2 * (c.tracking : ℝ) * ε * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ r|) := by
    have hpt : ∀ r : Fin R,
        (c.latency : ℝ) * ε + (c.tracking : ℝ) * (2 * |L r + δ r - L_tgt| * ε + ε ^ 2)
          ≤ ((c.latency : ℝ) * ε + (c.tracking : ℝ) * (2 * |L r - L_tgt| * ε + ε ^ 2))
            + 2 * (c.tracking : ℝ) * ε * |δ r| := fun r => by
      have habs : |L r + δ r - L_tgt| ≤ |L r - L_tgt| + |δ r| := by
        rw [show L r + δ r - L_tgt = (L r - L_tgt) + δ r by ring]
        exact abs_add_le _ _
      have hc0 : 0 ≤ (c.tracking : ℝ) := c.tracking.coe_nonneg
      have hmul := mul_le_mul_of_nonneg_right habs
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc0) hε)
      linarith
    have hsum : ∑ r : Fin R, ((c.latency : ℝ) * ε
          + (c.tracking : ℝ) * (2 * |L r + δ r - L_tgt| * ε + ε ^ 2))
        ≤ (∑ r : Fin R, ((c.latency : ℝ) * ε
            + (c.tracking : ℝ) * (2 * |L r - L_tgt| * ε + ε ^ 2)))
          + 2 * (c.tracking : ℝ) * ε * ∑ r : Fin R, |δ r| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => hpt r
    have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hRpos.le)
    linarith
  unfold framePerturbConst framePerturb
  have hc0 : 0 ≤ (c.sync : ℝ) := c.sync.coe_nonneg
  have hsync_mul := mul_le_mul_of_nonneg_left hsync hc0
  linarith

/-- Single-frame version of `CostDecompV2.frameCost_le`: if at frame `n`, every
played speaker has latency within `ε` of `L' r` (`0 ≤ L' r`), the three weighted
frame costs at `n` are bounded by `coupledObj(L') + framePerturbConst(L', ε)`. -/
theorem frameCost_le_at {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {L_tgt ε : ℝ} {L' : Fin R → ℝ} {n : ℕ}
    (hL' : ∀ r, 0 ≤ L' r) (hε : 0 ≤ ε) (htgt : w.target n = L_tgt)
    (hgood : ∀ r l, w.latency plays r n = some l → |l - L' r| ≤ ε) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n
      + c.latency * w.latencyCost plays n
      + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L'
          + framePerturbConst c L' L_tgt ε) := by
  classical
  let η : Fin R → ℕ → ℝ := fun r k =>
    if k = n then ε else
      match w.latency plays r k with
      | some l => |l - L' r|
      | none => 0
  have hη : LatencyWithin w plays L' η := by
    intro r k l hl
    unfold η
    by_cases hkn : k = n
    · subst hkn; rw [ite_eq_left rfl]; exact hgood r l hl
    · rw [ite_eq_right hkn, hl]
  have hη0 : ∀ r k, 0 ≤ η r k := by
    intro r k
    unfold η
    by_cases hkn : k = n
    · rw [ite_eq_left hkn]; exact hε
    · rw [ite_eq_right hkn]
      cases w.latency plays r k with
      | none => exact le_rfl
      | some l => exact abs_nonneg _
  have hηn : framePerturb c L' L_tgt η n = framePerturbConst c L' L_tgt ε := by
    unfold framePerturbConst framePerturb syncPerturb
    simp [η]
  have hfc := frameCost_le hR c hη hL' hη0 htgt
  rw [hηn, ← ENNReal.ofReal_add (coupledObj_zero_nonneg c L_tgt L' hL')
    (framePerturbConst_nonneg c L' L_tgt hε)] at hfc
  exact hfc

/-- Deterministic bad-frame bound: on any frame `n` where every played speaker
has latency in `[0, L_cap]` (and unplayed speakers contribute zero), the three
weighted frame costs at `n` are at most `ENNReal.ofReal (badFrameCap c L_tgt L_cap)`. -/
theorem frameCost_le_badFrameCap {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {L_tgt L_cap : ℝ} {n : ℕ}
    (hL_tgt : 0 ≤ L_tgt) (hcap : 0 ≤ L_cap) (htgt : w.target n = L_tgt)
    (hbad : ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n
      + c.latency * w.latencyCost plays n
      + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal (badFrameCap c L_tgt L_cap) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hsync : w.syncCost plays n ≤ ENNReal.ofReal (L_cap ^ 2) := by
    unfold World.syncCost
    have hpair : ∀ p : Fin R × Fin R, w.pairCost plays p.1 p.2 n ≤ ENNReal.ofReal (L_cap ^ 2) := by
      intro p
      unfold World.pairCost
      rcases ht1 : w.playTime plays p.1 n with _ | t₁
      · exact zero_le
      rcases ht2 : w.playTime plays p.2 n with _ | t₂
      · exact zero_le
      refine ENNReal.ofReal_le_ofReal ?_
      have hb1 := hbad p.1 _ (latency_eq_of_playTime ht1)
      have hb2 := hbad p.2 _ (latency_eq_of_playTime ht2)
      have habs : |t₁ - t₂| ≤ L_cap := by
        rw [abs_le]
        constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
      rw [← sq_abs (t₁ - t₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcard : ((Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card : ℝ≥0∞)
        ≤ (R : ℝ≥0∞) ^ 2 := by
      have hle : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card
          ≤ (Finset.univ : Finset (Fin R × Fin R)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have huniv : (Finset.univ : Finset (Fin R × Fin R)).card = R ^ 2 := by
        simp [sq]
      rw [huniv] at hle
      exact_mod_cast hle
    calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            w.pairCost plays p.1 p.2 n
        ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            ENNReal.ofReal (L_cap ^ 2) := by gcongr with p; exact hpair p
      _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * (((Finset.univ.filter
            (fun p : Fin R × Fin R => p.1 < p.2)).card : ℝ≥0∞)
            * ENNReal.ofReal (L_cap ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ((R : ℝ≥0∞) ^ 2 * ENNReal.ofReal (L_cap ^ 2)) := by gcongr
      _ = ENNReal.ofReal (L_cap ^ 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero 2 hRne)
            (ENNReal.pow_ne_top hRtop), one_mul]
  have hlat : w.latencyCost plays n ≤ ENNReal.ofReal L_cap := by
    unfold World.latencyCost
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt plays r n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal L_cap := by
          gcongr with r
          unfold World.latencyAt
          rcases hl : w.latency plays r n with _ | l
          · exact zero_le
          · exact ENNReal.ofReal_le_ofReal (hbad r l hl).2
      _ = (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal L_cap) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal L_cap := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  have htrk : w.trackingCost plays n ≤ ENNReal.ofReal ((max L_cap L_tgt) ^ 2) := by
    unfold World.trackingCost
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays r n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal ((max L_cap L_tgt) ^ 2) := by
          gcongr with r
          unfold World.trackingAt
          rcases hl : w.latency plays r n with _ | l
          · exact zero_le
          · refine ENNReal.ofReal_le_ofReal ?_
            have hb := hbad r l hl
            rw [htgt]
            have habs : |l - L_tgt| ≤ max L_cap L_tgt := by
              rw [abs_le]
              constructor
              · linarith [hb.1, le_max_right L_cap L_tgt]
              · linarith [hb.2, le_max_left L_cap L_tgt]
            rw [← sq_abs (l - L_tgt)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal ((max L_cap L_tgt) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((max L_cap L_tgt) ^ 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  have hcoe : ∀ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := fun a =>
    ENNReal.ofReal_coe_nnreal.symm
  calc (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (L_cap ^ 2)
        + c.latency * ENNReal.ofReal L_cap
        + c.tracking * ENNReal.ofReal ((max L_cap L_tgt) ^ 2) := by gcongr
    _ = ENNReal.ofReal (badFrameCap c L_tgt L_cap) := by
        unfold badFrameCap
        rw [hcoe c.sync, hcoe c.latency, hcoe c.tracking,
          ← ENNReal.ofReal_mul c.sync.coe_nonneg,
          ← ENNReal.ofReal_mul c.latency.coe_nonneg,
          ← ENNReal.ofReal_mul c.tracking.coe_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg c.sync.coe_nonneg (sq_nonneg _))
            (mul_nonneg c.latency.coe_nonneg hcap),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg c.sync.coe_nonneg (sq_nonneg _))
            (mul_nonneg c.latency.coe_nonneg hcap))
            (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))]

/-- When every speaker mutes on frame `n`, all three frame objectives at `n`
vanish identically. -/
theorem frameCost_eq_zero_of_muted {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    {n : ℕ} (c : Weights) (hmute : ∀ r, w.latency plays r n = none) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n
      + c.latency * w.latencyCost plays n
      + c.tracking * w.trackingCost plays n = 0 := by
  have hpt_none : ∀ r, w.playTime plays r n = none := fun r => by
    have h := hmute r
    unfold World.latency at h
    cases hpt : w.playTime plays r n with
    | none => rfl
    | some t => simp [hpt] at h
  have hs : w.syncCost plays n = 0 := by
    unfold World.syncCost World.pairCost
    simp [hpt_none]
  have hl : w.latencyCost plays n = 0 := by
    unfold World.latencyCost World.latencyAt
    simp [hmute]
  have ht : w.trackingCost plays n = 0 := by
    unfold World.trackingCost World.trackingAt
    simp [hmute]
  simp [hs, hl, ht]

/-- **Good-event / age-capped pathwise `World.accruedCost` decomposition.**
Requires NO global `LatencyWithin` hypothesis: frames satisfying `Good n` are
controlled by `coupledObj(L + δ) + framePerturbConst(L + δ, ε_nom)`, while
complementary rare bad frames (`¬ Good n`) are deterministically capped by
`badFrameCap c L_tgt L_cap` whenever played latencies stay in `[0, L_cap]`. -/
theorem coded_accruedCost_le_of_goodEvent {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {L_tgt ε_nom L_cap : ℝ} (L δ : Fin R → ℝ)
    (Good : ℕ → Prop) [DecidablePred Good]
    (hL_tgt : 0 ≤ L_tgt) (hlev : ∀ r, 0 ≤ L r + δ r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (htgt : ∀ n, w.target n = L_tgt)
    (hgood : ∀ n, Good n → ∀ r l, w.latency plays r n = some l → |l - (L r + δ r)| ≤ ε_nom)
    (hbad : ∀ n, ¬ Good n → ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap)
    (T : Time) :
    w.accruedCost plays c T
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
          + framePerturbConst c (fun r => L r + δ r) L_tgt ε_nom) * frameSpan w T
        + ENNReal.ofReal (badFrameCap c L_tgt L_cap)
            * w.accruedFrames (fun n => if Good n then 0 else 1) T
        + outputAccrued w plays c T := by
  rw [accruedCost_eq]
  refine add_le_add ?_ le_rfl
  rw [← accruedFrames_const_mul, ← accruedFrames_const_mul, ← accruedFrames_const_mul,
    ← accruedFrames_add, ← accruedFrames_add, frameSpan, ← accruedFrames_const_mul,
    ← accruedFrames_const_mul, ← accruedFrames_add]
  refine accruedFrames_mono w (fun n => ?_) T
  by_cases hg : Good n
  · simp only [hg, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact frameCost_le_at hR c hlev hε (htgt n) (hgood n hg)
  · simp only [hg, ↓reduceIte, mul_one]
    exact (frameCost_le_badFrameCap hR c hL_tgt hcap (htgt n) (hbad n hg)).trans le_add_self

/-- Warmup-aware pathwise `World.accruedCost` decomposition: separates warmup
frames (`w.source.capture n < T_warm`, with per-second cap `C_warm_frame`, e.g.,
`0` when muted) from post-warmup frames split by `Good n`. -/
theorem coded_accruedCost_le_of_goodEvent_warmup {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    (hR : 0 < R) (c : Weights) {L_tgt ε_nom L_cap T_warm : ℝ} {C_warm_frame : ℝ≥0∞}
    (L δ : Fin R → ℝ) (Good : ℕ → Prop) [DecidablePred Good]
    (hL_tgt : 0 ≤ L_tgt) (hlev : ∀ r, 0 ≤ L r + δ r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (htgt : ∀ n, w.target n = L_tgt)
    (hwarm : ∀ n, w.source.capture n < T_warm →
      (c.sync : ℝ≥0∞) * w.syncCost plays n
        + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n ≤ C_warm_frame)
    (hgood : ∀ n, T_warm ≤ w.source.capture n → Good n →
      ∀ r l, w.latency plays r n = some l → |l - (L r + δ r)| ≤ ε_nom)
    (hbad : ∀ n, T_warm ≤ w.source.capture n → ¬ Good n →
      ∀ r l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L_cap)
    (T : Time) :
    w.accruedCost plays c T
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
          + framePerturbConst c (fun r => L r + δ r) L_tgt ε_nom) * frameSpan w T
        + C_warm_frame * frameSpan w T_warm
        + ENNReal.ofReal (badFrameCap c L_tgt L_cap)
            * w.accruedFrames (fun n => if T_warm ≤ w.source.capture n ∧ ¬ Good n then 1 else 0) T
        + outputAccrued w plays c T := by
  rw [accruedCost_eq]
  refine add_le_add ?_ le_rfl
  have hwarm_le :
      w.accruedFrames (fun n => if w.source.capture n < T_warm then C_warm_frame else 0) T
        ≤ C_warm_frame * frameSpan w T_warm := by
    rw [frameSpan, ← accruedFrames_const_mul]
    unfold World.accruedFrames
    refine tsum_le_tsum fun n => ?_
    by_cases h1 : w.source.capture n < T_warm
    · by_cases h2 : w.source.capture n < T
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  have hstep : (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + c.latency * w.accruedFrames (w.latencyCost plays) T
        + c.tracking * w.accruedFrames (w.trackingCost plays) T
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
          + framePerturbConst c (fun r => L r + δ r) L_tgt ε_nom) * frameSpan w T
        + w.accruedFrames (fun n => if w.source.capture n < T_warm then C_warm_frame else 0) T
        + ENNReal.ofReal (badFrameCap c L_tgt L_cap)
            * w.accruedFrames
                (fun n => if T_warm ≤ w.source.capture n ∧ ¬ Good n then 1 else 0) T := by
    rw [← accruedFrames_const_mul, ← accruedFrames_const_mul, ← accruedFrames_const_mul,
      ← accruedFrames_add, ← accruedFrames_add, frameSpan, ← accruedFrames_const_mul,
      ← accruedFrames_const_mul, ← accruedFrames_add, ← accruedFrames_add]
    refine accruedFrames_mono w (fun n => ?_) T
    by_cases hw : w.source.capture n < T_warm
    · have hnot : ¬ (T_warm ≤ w.source.capture n ∧ ¬ Good n) := fun h => not_le.mpr hw h.1
      simp only [hw, ↓reduceIte, hnot, mul_zero, add_zero]
      exact (hwarm n hw).trans le_add_self
    · have hge : T_warm ≤ w.source.capture n := not_lt.mp hw
      by_cases hg : Good n
      · simp only [hw, ↓reduceIte, hg, not_true_eq_false, and_false, add_zero, mul_one, mul_zero]
        exact frameCost_le_at hR c hlev hε (htgt n) (hgood n hge hg)
      · simp only [hw, ↓reduceIte, hge, hg, not_false_eq_true, and_self, add_zero, mul_one]
        exact (frameCost_le_badFrameCap hR c hL_tgt hcap (htgt n) (hbad n hge hg)).trans
          le_add_self
  exact hstep.trans (add_le_add (add_le_add le_rfl hwarm_le) le_rfl)

end PathwiseGoodEvent

/-! ## Section 2 — Streaming Clock/Device Span and Finite-Horizon Index Caps -/

section StreamingSpan

variable {H : Type} {R : ℕ}

/-- Almost-sure upper bound on `|w.source.capture 0|` in member `f`. -/
def captureZeroBound (m : Told H R) (f : Member m) : ℝ :=
  Real.exp m.clockTolerance * (|f.captureStart| + f.offsetRange)

/-- Almost-sure upper bound on `|(w.speaker r).out 0|` in member `f`. -/
def outZeroBound (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  Real.exp m.clockTolerance * (|f.speakerStart (m.device r)| + f.offsetRange)

/-- Explicit deterministic slack `a` such that a.s. `frameSpan (world ω) T ≤ T + a`
for all `T ≥ 0`. -/
def spanSlack (m : Told H R) (f : Member m) : ℝ :=
  captureZeroBound m f + Real.exp m.clockTolerance / m.rate

/-- Deterministic upper bound on frame indices `n` with `capture n < t`. -/
def captureIndexCap (m : Told H R) (f : Member m) (t : Time) : ℕ :=
  ⌈(t + captureZeroBound m f) * m.rate * Real.exp m.clockTolerance⌉₊

/-- Deterministic upper bound on speaker `r` sample indices `k` with `out k < t`. -/
def outIndexCap (m : Told H R) (f : Member m) (r : Fin R) (t : Time) : ℕ :=
  ⌈(t + outZeroBound m f r) * m.rate * Real.exp m.clockTolerance⌉₊

theorem captureZeroBound_nonneg (m : Told H R) (f : Member m) : 0 ≤ captureZeroBound m f := by
  unfold captureZeroBound
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) f.offsetRange_pos.le)

theorem outZeroBound_nonneg (m : Told H R) (f : Member m) (r : Fin R) :
    0 ≤ outZeroBound m f r := by
  unfold outZeroBound
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) f.offsetRange_pos.le)

theorem spanSlack_nonneg (m : Told H R) (f : Member m) : 0 ≤ spanSlack m f :=
  add_nonneg (captureZeroBound_nonneg m f)
    (div_nonneg (Real.exp_pos _).le m.rate_pos.le)

private theorem deviceReading_sub_ge {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (x : Option (Fin R)) {a b : ℝ} (hab : a ≤ b) :
    Real.exp (-m.clockTolerance) * (b - a)
      ≤ d.deviceReading f x b - d.deviceReading f x a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (d.deviceReading f x)
    (fun t => Real.exp (d.deviceLogRateAt f x t)) hlt
    (fun t _ => (Draw.hasDerivAt_deviceReading hd x t).continuousAt.continuousWithinAt)
    (fun t _ => Draw.hasDerivAt_deviceReading hd x t)
  have hlo : Real.exp (-m.clockTolerance) ≤ Real.exp (d.deviceLogRateAt f x c) :=
    Real.exp_le_exp.mpr (abs_le.mp (Draw.abs_deviceLogRateAt_le hd x c)).1
  have hba : 0 < b - a := sub_pos.mpr hlt
  have heq : d.deviceReading f x b - d.deviceReading f x a
      = Real.exp (d.deviceLogRateAt f x c) * (b - a) := by
    rw [hc, div_mul_cancel₀ _ hba.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right hlo hba.le

private theorem deviceReading_sub_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (x : Option (Fin R)) {a b : ℝ} (hab : a ≤ b) :
    d.deviceReading f x b - d.deviceReading f x a
      ≤ Real.exp m.clockTolerance * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (d.deviceReading f x)
    (fun t => Real.exp (d.deviceLogRateAt f x t)) hlt
    (fun t _ => (Draw.hasDerivAt_deviceReading hd x t).continuousAt.continuousWithinAt)
    (fun t _ => Draw.hasDerivAt_deviceReading hd x t)
  have hhi : Real.exp (d.deviceLogRateAt f x c) ≤ Real.exp m.clockTolerance :=
    Real.exp_le_exp.mpr (abs_le.mp (Draw.abs_deviceLogRateAt_le hd x c)).2
  have hba : 0 < b - a := sub_pos.mpr hlt
  have heq : d.deviceReading f x b - d.deviceReading f x a
      = Real.exp (d.deviceLogRateAt f x c) * (b - a) := by
    rw [hc, div_mul_cancel₀ _ hba.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right hhi hba.le

private theorem abs_reading_sub_offset_ge {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (h : H) (t : ℝ) :
    Real.exp (-m.clockTolerance) * |t| ≤ |d.reading f h t - d.offset h| := by
  have h0 : d.reading f h 0 = d.offset h := by
    simp [Draw.reading, intervalIntegral.integral_same]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (d.reading f h)
      (fun u => Real.exp (d.logRateAt f h u)) hlt
      (fun u _ => (Draw.hasDerivAt_reading hd h u).continuousAt.continuousWithinAt)
      (fun u _ => Draw.hasDerivAt_reading hd h u)
    have hlo : Real.exp (-m.clockTolerance) ≤ Real.exp (d.logRateAt f h c) :=
      Real.exp_le_exp.mpr (abs_le.mp (Draw.abs_logRateAt_le hd h c)).1
    have hpos : 0 < 0 - t := sub_pos.mpr hlt
    have heq : d.offset h - d.reading f h t = Real.exp (d.logRateAt f h c) * (-t) := by
      rw [← h0, hc]
      have : (0 : ℝ) - t = -t := by ring
      rw [this, div_mul_cancel₀ _ (by linarith)]
    rw [abs_of_neg hlt, ← abs_neg (d.reading f h t - d.offset h),
      show -(d.reading f h t - d.offset h) = d.offset h - d.reading f h t by ring, heq,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
    exact mul_le_mul_of_nonneg_right hlo (by linarith)
  · simp [h0]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (d.reading f h)
      (fun u => Real.exp (d.logRateAt f h u)) hgt
      (fun u _ => (Draw.hasDerivAt_reading hd h u).continuousAt.continuousWithinAt)
      (fun u _ => Draw.hasDerivAt_reading hd h u)
    have hlo : Real.exp (-m.clockTolerance) ≤ Real.exp (d.logRateAt f h c) :=
      Real.exp_le_exp.mpr (abs_le.mp (Draw.abs_logRateAt_le hd h c)).1
    have heq : d.reading f h t - d.offset h = Real.exp (d.logRateAt f h c) * t := by
      rw [← h0, hc]
      have : t - 0 = t := sub_zero t
      rw [this, div_mul_cancel₀ _ hgt.ne']
    rw [abs_of_pos hgt, heq, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hgt.le)]
    exact mul_le_mul_of_nonneg_right hlo hgt.le

/-- Every consecutive capture interval in a shaped streaming world is at most
`exp m.clockTolerance / m.rate`. -/
theorem streaming_capture_step_le {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (n : ℕ) :
    w.source.capture (n + 1) - w.source.capture n ≤ Real.exp m.clockTolerance / m.rate := by
  have hmono : w.source.capture n ≤ w.source.capture (n + 1) :=
    (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  have hlo := deviceReading_sub_ge hd none hmono
  have hdiff : d.deviceReading f none (w.source.capture (n + 1))
      - d.deviceReading f none (w.source.capture n) = 1 / m.rate := by
    have h1 := hB.capture (n + 1)
    have h0 := hB.capture n
    push_cast at h1
    linarith [add_div (n : ℝ) 1 m.rate]
  rw [hdiff] at hlo
  have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos m.clockTolerance).le
  have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hmul
  linarith [mul_one_div (Real.exp m.clockTolerance) m.rate]

/-- Lower bound on `w.source.capture n` from `capture 0` and the maximum
oscillator clock rate `exp m.clockTolerance`. -/
theorem streaming_capture_ge {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (n : ℕ) :
    w.source.capture 0 + (n : ℝ) * Real.exp (-m.clockTolerance) / m.rate
      ≤ w.source.capture n := by
  have hmono : w.source.capture 0 ≤ w.source.capture n :=
    w.source.capture_strictMono.monotone (Nat.zero_le n)
  have hhi := deviceReading_sub_le hd none hmono
  rw [hB.capture n] at hhi
  have hmul := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-m.clockTolerance)).le
  have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hmul
  linarith [show Real.exp (-m.clockTolerance) * ((n : ℝ) / m.rate)
      = (n : ℝ) * Real.exp (-m.clockTolerance) / m.rate by ring]

/-- Lower bound on `(w.speaker r).out k` from `out 0` and the maximum
oscillator clock rate `exp m.clockTolerance`. -/
theorem streaming_out_ge {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (r : Fin R) (k : ℕ) :
    (w.speaker r).out 0 + (k : ℝ) * Real.exp (-m.clockTolerance) / m.rate
      ≤ (w.speaker r).out k := by
  have hmono : (w.speaker r).out 0 ≤ (w.speaker r).out k :=
    (w.speaker r).out_strictMono.monotone (Nat.zero_le k)
  have hhi := deviceReading_sub_le hd (some (m.device r)) hmono
  rw [hB.speaker_out r k] at hhi
  have hmul := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-m.clockTolerance)).le
  have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hmul
  linarith [show Real.exp (-m.clockTolerance) * ((k : ℝ) / m.rate)
      = (k : ℝ) * Real.exp (-m.clockTolerance) / m.rate by ring]

/-- Bound on `|w.source.capture 0|` whenever `|d.offset m.sender| ≤ f.offsetRange`. -/
theorem streaming_abs_capture_zero_le {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (hoff : |d.offset m.sender| ≤ f.offsetRange) :
    |w.source.capture 0| ≤ captureZeroBound m f := by
  have hge := abs_reading_sub_offset_ge hd m.sender (w.source.capture 0)
  have hcs : d.reading f m.sender (w.source.capture 0) = f.captureStart := by
    have h1 := hB.capture_start
    rw [hB.sender_eq, hB.clock] at h1
    exact h1
  rw [hcs] at hge
  have habs : |f.captureStart - d.offset m.sender| ≤ |f.captureStart| + f.offsetRange :=
    (abs_sub _ _).trans (add_le_add le_rfl hoff)
  have hle : Real.exp (-m.clockTolerance) * |w.source.capture 0|
      ≤ |f.captureStart| + f.offsetRange := hge.trans habs
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos m.clockTolerance).le
  have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hmul
  exact hmul

/-- Bound on `|(w.speaker r).out 0|` whenever `|d.offset (m.host r)| ≤ f.offsetRange`. -/
theorem streaming_abs_out_zero_le {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (r : Fin R)
    (hoff : |d.offset (m.host r)| ≤ f.offsetRange) :
    |(w.speaker r).out 0| ≤ outZeroBound m f r := by
  have hge := abs_reading_sub_offset_ge hd (m.host r) ((w.speaker r).out 0)
  have hcs : d.reading f (m.host r) ((w.speaker r).out 0) = f.speakerStart (m.device r) := by
    have h1 := hB.speaker_start r
    rw [hB.host_eq, hB.clock] at h1
    exact h1
  rw [hcs] at hge
  have habs : |f.speakerStart (m.device r) - d.offset (m.host r)|
      ≤ |f.speakerStart (m.device r)| + f.offsetRange :=
    (abs_sub _ _).trans (add_le_add le_rfl hoff)
  have hle : Real.exp (-m.clockTolerance) * |(w.speaker r).out 0|
      ≤ |f.speakerStart (m.device r)| + f.offsetRange := hge.trans habs
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos m.clockTolerance).le
  have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul] at hmul
  exact hmul

/-- Under `Prior m f P D`, every host's clock offset lies in `[-f.offsetRange, f.offsetRange]`
almost surely. -/
theorem streaming_ae_abs_offset_le {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (h : H) :
    ∀ᵐ ω ∂P, |(D ω).offset h| ≤ f.offsetRange := by
  have hunif := hD.offset_law h
  have hmem : ∀ᵐ ω ∂P, (D ω).offset h ∈ Set.Icc (-f.offsetRange) f.offsetRange := by
    rw [ae_iff]
    have hpre : {ω | (D ω).offset h ∉ Set.Icc (-f.offsetRange) f.offsetRange}
        = (fun ω => (D ω).offset h) ⁻¹' (Set.Icc (-f.offsetRange) f.offsetRange)ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hunif.aemeasurable measurableSet_Icc.compl,
      hunif.map_eq]
    exact ae_iff.mp (ProbabilityTheory.ae_cond_mem (μ := volume) measurableSet_Icc)
  exact hmem.mono fun ω hω => abs_le.mpr hω

/-- Deterministic capture-index bound from `capture n < t`. -/
theorem streaming_capture_lt_imp_lt {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (hoff : |d.offset m.sender| ≤ f.offsetRange)
    {t : Time} {n : ℕ} (hnt : w.source.capture n < t) :
    n < captureIndexCap m f t := by
  have hc0 : -captureZeroBound m f ≤ w.source.capture 0 :=
    (abs_le.mp (streaming_abs_capture_zero_le hB hd hoff)).1
  have hge := streaming_capture_ge hB hd n
  have h1 : (n : ℝ) * Real.exp (-m.clockTolerance) / m.rate < t + captureZeroBound m f := by
    linarith
  have hpos : 0 < m.rate * Real.exp m.clockTolerance :=
    mul_pos m.rate_pos (Real.exp_pos _)
  have h2 := mul_lt_mul_of_pos_right h1 hpos
  have hsimp : (n : ℝ) * Real.exp (-m.clockTolerance) / m.rate
      * (m.rate * Real.exp m.clockTolerance) = (n : ℝ) := by
    have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [m.rate_pos.ne']
    nlinarith [hexp]
  rw [hsimp] at h2
  have hlt_ceil : (n : ℝ) < (captureIndexCap m f t : ℝ) := by
    refine h2.trans_le ?_
    unfold captureIndexCap
    have heq : (t + captureZeroBound m f) * (m.rate * Real.exp m.clockTolerance)
        = (t + captureZeroBound m f) * m.rate * Real.exp m.clockTolerance := by ring
    rw [heq]
    exact Nat.le_ceil _
  exact_mod_cast hlt_ceil

/-- Deterministic speaker-sample-index bound from `(w.speaker r).out k < t`. -/
theorem streaming_out_lt_imp_lt {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (r : Fin R)
    (hoff : |d.offset (m.host r)| ≤ f.offsetRange)
    {t : Time} {k : ℕ} (hkt : (w.speaker r).out k < t) :
    k < outIndexCap m f r t := by
  have ho0 : -outZeroBound m f r ≤ (w.speaker r).out 0 :=
    (abs_le.mp (streaming_abs_out_zero_le hB hd r hoff)).1
  have hge := streaming_out_ge hB hd r k
  have h1 : (k : ℝ) * Real.exp (-m.clockTolerance) / m.rate < t + outZeroBound m f r := by
    linarith
  have hpos : 0 < m.rate * Real.exp m.clockTolerance :=
    mul_pos m.rate_pos (Real.exp_pos _)
  have h2 := mul_lt_mul_of_pos_right h1 hpos
  have hsimp : (k : ℝ) * Real.exp (-m.clockTolerance) / m.rate
      * (m.rate * Real.exp m.clockTolerance) = (k : ℝ) := by
    have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [m.rate_pos.ne']
    nlinarith [hexp]
  rw [hsimp] at h2
  have hlt_ceil : (k : ℝ) < (outIndexCap m f r t : ℝ) := by
    refine h2.trans_le ?_
    unfold outIndexCap
    have heq : (t + outZeroBound m f r) * (m.rate * Real.exp m.clockTolerance)
        = (t + outZeroBound m f r) * m.rate * Real.exp m.clockTolerance := by ring
    rw [heq]
    exact Nat.le_ceil _
  exact_mod_cast hlt_ceil

/-- Pathwise frame-span bound for every shaped world with bounded sender offset. -/
theorem streaming_frameSpan_le_of_builds {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R}
    (hB : Builds m f d w) (hd : d.Shaped f) (hoff : |d.offset m.sender| ≤ f.offsetRange)
    {T : Time} (hT : 0 ≤ T) :
    frameSpan w T ≤ ENNReal.ofReal (T + spanSlack m f) := by
  classical
  have hc0 : -captureZeroBound m f ≤ w.source.capture 0 :=
    (abs_le.mp (streaming_abs_capture_zero_le hB hd hoff)).1
  unfold frameSpan World.accruedFrames
  by_cases hex : ∃ n, w.source.capture n < T
  · have hbdd : ∃ N, ∀ n, w.source.capture n < T → n < N :=
      ⟨captureIndexCap m f T, fun _ hn => streaming_capture_lt_imp_lt hB hd hoff hn⟩
    have hex_ge : ∃ N, T ≤ w.source.capture N := by
      obtain ⟨N, hN⟩ := hbdd
      exact ⟨N, not_lt.mp fun hlt => (lt_irrefl N) (hN N hlt)⟩
    set N₀ := Nat.find hex_ge
    have hN₀_ge : T ≤ w.source.capture N₀ := Nat.find_spec hex_ge
    have hiff : ∀ n, w.source.capture n < T ↔ n < N₀ := fun n => by
      constructor
      · intro hlt
        by_contra hge
        have hle := w.source.capture_strictMono.monotone (not_lt.mp hge)
        linarith
      · intro hlt
        exact not_le.mp (Nat.find_min hex_ge hlt)
    rw [tsum_ite_lt_eq_sum hiff]
    simp only [one_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
      sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le]
    have htel : ∑ n ∈ Finset.range N₀, (w.source.capture (n + 1) - w.source.capture n)
        = w.source.capture N₀ - w.source.capture 0 :=
      Finset.sum_range_sub w.source.capture N₀
    rw [htel]
    refine ENNReal.ofReal_le_ofReal ?_
    cases hN : N₀ with
    | zero =>
      simp only [sub_self]
      linarith [spanSlack_nonneg m f]
    | succ k =>
      have hprev : w.source.capture k < T := (hiff k).mpr (by omega)
      have hstep := streaming_capture_step_le hB hd k
      unfold spanSlack
      linarith
  · have hzero : (∑' n, if w.source.capture n < T then
        1 * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun n => ite_eq_right fun h => hex ⟨n, h⟩
    rw [hzero]
    exact zero_le

/-- **Automatic a.s. frame-span bound in `StreamingWorld`:** eliminates any
external `hspan` assumption for both ergodic and Poisson-restart bounds. -/
theorem streaming_ae_frameSpan_le {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) :
    ∀ᵐ ω ∂P, ∀ T ≥ 0, frameSpan (world ω) T ≤ ENNReal.ofReal (T + spanSlack m f) := by
  filter_upwards [streaming_ae_abs_offset_le hD m.sender] with ω hoff T hT
  exact streaming_frameSpan_le_of_builds (hB ω) (hD.shaped ω) hoff hT

/-- Almost-sure capture-index cap across all horizons `t ≥ 0`. -/
theorem streaming_ae_capture_lt_imp_lt {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) :
    ∀ᵐ ω ∂P, ∀ (t : Time) (n : ℕ),
      (world ω).source.capture n < t → n < captureIndexCap m f t := by
  filter_upwards [streaming_ae_abs_offset_le hD m.sender] with ω hoff t n hnt
  exact streaming_capture_lt_imp_lt (hB ω) (hD.shaped ω) hoff hnt

/-- Almost-sure speaker-sample-index cap across all speakers `r` and horizons `t`. -/
theorem streaming_ae_out_lt_imp_lt {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) :
    ∀ᵐ ω ∂P, ∀ (r : Fin R) (t : Time) (k : ℕ),
      ((world ω).speaker r).out k < t → k < outIndexCap m f r t := by
  have hall : ∀ᵐ ω ∂P, ∀ r : Fin R, |(D ω).offset (m.host r)| ≤ f.offsetRange := by
    rw [ae_all_iff]
    intro r
    exact streaming_ae_abs_offset_le hD (m.host r)
  filter_upwards [hall] with ω hoff r t k hkt
  exact streaming_out_lt_imp_lt (hB ω) (hD.shaped ω) r (hoff r) hkt

/-- Linear upper bound on `captureIndexCap m f t * (exp m.clockTolerance / m.rate)`. -/
theorem captureIndexCap_mul_step_le (m : Told H R) (f : Member m) {t : Time} (ht : 0 ≤ t) :
    (captureIndexCap m f t : ℝ) * (Real.exp m.clockTolerance / m.rate)
      ≤ Real.exp (2 * m.clockTolerance) * t
        + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
          + Real.exp m.clockTolerance / m.rate) := by
  have hx : 0 ≤ (t + captureZeroBound m f) * m.rate * Real.exp m.clockTolerance :=
    mul_nonneg (mul_nonneg (add_nonneg ht (captureZeroBound_nonneg m f)) m.rate_pos.le)
      (Real.exp_pos _).le
  have hceil : (captureIndexCap m f t : ℝ)
      ≤ (t + captureZeroBound m f) * m.rate * Real.exp m.clockTolerance + 1 :=
    (Nat.ceil_lt_add_one hx).le
  have hstep : 0 ≤ Real.exp m.clockTolerance / m.rate :=
    div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hmul := mul_le_mul_of_nonneg_right hceil hstep
  have hexp2 : Real.exp m.clockTolerance * Real.exp m.clockTolerance
      = Real.exp (2 * m.clockTolerance) := by
    rw [← Real.exp_add, two_mul]
  have hident : ((t + captureZeroBound m f) * m.rate * Real.exp m.clockTolerance + 1)
        * (Real.exp m.clockTolerance / m.rate)
      = Real.exp (2 * m.clockTolerance) * t
        + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
          + Real.exp m.clockTolerance / m.rate) := by
    field_simp [m.rate_pos.ne']
    rw [← hexp2]
    ring
  linarith

/-- Linear upper bound on `outIndexCap m f r t`. -/
theorem outIndexCap_le (m : Told H R) (f : Member m) (r : Fin R) {t : Time} (ht : 0 ≤ t) :
    (outIndexCap m f r t : ℝ)
      ≤ m.rate * Real.exp m.clockTolerance * t
        + (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) := by
  have hx : 0 ≤ (t + outZeroBound m f r) * m.rate * Real.exp m.clockTolerance :=
    mul_nonneg (mul_nonneg (add_nonneg ht (outZeroBound_nonneg m f r)) m.rate_pos.le)
      (Real.exp_pos _).le
  have hceil : (outIndexCap m f r t : ℝ)
      ≤ (t + outZeroBound m f r) * m.rate * Real.exp m.clockTolerance + 1 :=
    (Nat.ceil_lt_add_one hx).le
  linarith

end StreamingSpan

/-! ## Section 3 — Streaming BLUE Prior Moments & Perturbation Expectation -/

section BluePrior

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]

/-- The negated Graph-BLUE clock shift at speaker `r`'s host under draw `d`. -/
def blueShiftNeg (m : Told H R) (f : Member m) (d : Draw H R) (r : Fin R) : ℝ :=
  -blueShift m f d.edgeSplits (m.host r)

/-- Explicit closed-form expected perturbation bound for nominal error `ε_nom`
around `L + blueShiftNeg`, using Cauchy–Schwarz (`E[|δ_r|] ≤ √(blueVar)`). -/
def expectedPerturbBound (m : Told H R) (f : Member m) (c : Weights)
    (L : Fin R → ℝ) (ε_nom : ℝ) : ℝ :=
  framePerturbConst c L m.targetLatency ε_nom
    + (4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ)) * ε_nom
      * ((R : ℝ)⁻¹ * ∑ r : Fin R, Real.sqrt (blueVar m f (hostIndicator m r)))

theorem expectedPerturbBound_nonneg (m : Told H R) (f : Member m) (c : Weights)
    (L : Fin R → ℝ) {ε_nom : ℝ} (hε : 0 ≤ ε_nom) :
    0 ≤ expectedPerturbBound m f c L ε_nom := by
  unfold expectedPerturbBound
  have h1 := framePerturbConst_nonneg c L m.targetLatency hε
  have h2 : 0 ≤ (4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ)) * ε_nom
      * ((R : ℝ)⁻¹ * ∑ r : Fin R, Real.sqrt (blueVar m f (hostIndicator m r))) := by
    have hcoeff : 0 ≤ 4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ) := by
      linarith [c.sync.coe_nonneg, c.tracking.coe_nonneg]
    have hsum : 0 ≤ ∑ r : Fin R, Real.sqrt (blueVar m f (hostIndicator m r)) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hcoeff hε) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) hsum)
  linarith

/-- Under `Prior m f P D`, the law of `edgeSplits` equals `splitPrior m`. -/
theorem prior_map_edgeSplits_v3 {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) :
    P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
  let o := GenerativeWorld.refOrientation H
  have hprob : IsProbabilityMeasure P := hD.prob
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
  have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
    (hD.independent o).precomp fun _ _ h => by injection h
  have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
  have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
    fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
  rw [hmap, Measure.infinitePi_eq_pi]
  congr 1
  funext z
  have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
    z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
  rw [m.edgeShape_orient o z]
  exact (hD.split_law _ _ hne).map_eq

private theorem integrable_and_integral_blueShift_sp (m : Told H R) (f : Member m) (v : H) :
    Integrable (fun s => blueShift m f s v) (splitPrior m)
      ∧ ∫ s, blueShift m f s v ∂(splitPrior m) = 0 := by
  let γ : H → ℝ := fun u => if u = v then 1 else 0
  have hψ := groundedSolve_spec m f γ
  have hpt : (fun s => blueShift m f s v)
      = fun s => ∑ z, blueCoeff edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f γ) z
          * edgeMeas f s z := by
    funext s
    have hsum : ∑ u, γ u * blueShift m f s u = blueShift m f s v := by simp [γ]
    rw [← hsum]
    exact graphBlue_estimate_eq edgeSrc edgeTgt (edgeWeight m f) m.sender hψ.1 hψ.2
      (edgeMeas f s) (blueShift_sender m f s) fun u hu => blueShift_normal m f s hu
  have hint_z : ∀ z : Edge H, Integrable
      (fun s => blueCoeff edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f γ) z
        * edgeMeas f s z) (splitPrior m) := fun z =>
    ((memLp_edgeMeas m f z).integrable one_le_two).const_mul _
  rw [hpt]
  refine ⟨integrable_finsetSum _ fun z _ => hint_z z, ?_⟩
  rw [integral_finsetSum _ fun z _ => hint_z z]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [integral_const_mul, integral_edgeMeas, mul_zero]

/-- Under `Prior m f P D`, `blueShiftNeg m f (D ω) r` is integrable with mean `0`. -/
theorem integrable_and_integral_blueShiftNeg {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (r : Fin R) :
    Integrable (fun ω => blueShiftNeg m f (D ω) r) P
      ∧ ∫ ω, blueShiftNeg m f (D ω) r ∂P = 0 := by
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
  have hlaw := prior_map_edgeSplits_v3 hD
  have hcont : Continuous fun s : Edge H → ℝ => -blueShift m f s (m.host r) :=
    ((continuous_apply (m.host r)).comp (continuous_blueShift m f)).neg
  have hsp := integrable_and_integral_blueShift_sp m f (m.host r)
  have hint_sp : Integrable (fun s => -blueShift m f s (m.host r))
      (P.map fun ω => (D ω).edgeSplits) := by
    rw [hlaw]; exact hsp.1.neg
  have hint : Integrable (fun ω => blueShiftNeg m f (D ω) r) P :=
    (integrable_map_measure hcont.measurable.aestronglyMeasurable hXsm).mp hint_sp
  have hmean : ∫ ω, blueShiftNeg m f (D ω) r ∂P = 0 := by
    have hmap := integral_map hXsm hcont.measurable.aestronglyMeasurable
    rw [hlaw, integral_neg, hsp.2, neg_zero] at hmap
    exact hmap.symm
  exact ⟨hint, hmean⟩

/-- Under `Prior m f P D`, `blueShiftNeg m f (D ω) r ^ 2` is integrable with
expectation equal to `blueVar m f (hostIndicator m r)`. -/
theorem integrable_and_integral_sq_blueShiftNeg {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (r : Fin R) :
    Integrable (fun ω => blueShiftNeg m f (D ω) r ^ 2) P
      ∧ ∫ ω, blueShiftNeg m f (D ω) r ^ 2 ∂P = blueVar m f (hostIndicator m r) := by
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
  have hlaw := prior_map_edgeSplits_v3 hD
  have hcont : Continuous fun s : Edge H → ℝ => (-blueShift m f s (m.host r)) ^ 2 :=
    (((continuous_apply (m.host r)).comp (continuous_blueShift m f)).neg).pow 2
  have hpt : (fun s : Edge H → ℝ => (-blueShift m f s (m.host r)) ^ 2)
      = fun s => (∑ v, hostIndicator m r v * blueShift m f s v) ^ 2 := by
    funext s
    rw [sum_hostIndicator_mul, neg_sq]
  have hint_sp : Integrable (fun s : Edge H → ℝ => (-blueShift m f s (m.host r)) ^ 2)
      (P.map fun ω => (D ω).edgeSplits) := by
    rw [hlaw, hpt]
    exact integrable_sq_functional_blueShift m f (hostIndicator m r)
  have hint : Integrable (fun ω => blueShiftNeg m f (D ω) r ^ 2) P :=
    (integrable_map_measure hcont.measurable.aestronglyMeasurable hXsm).mp hint_sp
  have heq : ∫ ω, blueShiftNeg m f (D ω) r ^ 2 ∂P = blueVar m f (hostIndicator m r) := by
    have hmap := integral_map hXsm hcont.measurable.aestronglyMeasurable
    rw [hlaw, hpt, integral_sq_functional_blueShift] at hmap
    exact hmap.symm
  exact ⟨hint, heq⟩

/-- Cauchy–Schwarz bound on `E[|blueShiftNeg r|]`: at most `√(blueVar m f (hostIndicator m r))`. -/
theorem integral_abs_blueShiftNeg_le_sqrt {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (r : Fin R) :
    ∫ ω, |blueShiftNeg m f (D ω) r| ∂P ≤ Real.sqrt (blueVar m f (hostIndicator m r)) := by
  have _ : IsProbabilityMeasure P := hD.prob
  have hint1 := (integrable_and_integral_blueShiftNeg hD r).1.abs
  obtain ⟨hint2, hsq⟩ := integrable_and_integral_sq_blueShiftNeg hD r
  set μ := ∫ ω, |blueShiftNeg m f (D ω) r| ∂P
  have hμ0 : 0 ≤ μ := integral_nonneg fun _ => abs_nonneg _
  have hnn : ∀ ω, 0 ≤ blueShiftNeg m f (D ω) r ^ 2
      - 2 * μ * |blueShiftNeg m f (D ω) r| + μ ^ 2 := fun ω => by
    have h1 : (|blueShiftNeg m f (D ω) r| - μ) ^ 2
        = blueShiftNeg m f (D ω) r ^ 2 - 2 * μ * |blueShiftNeg m f (D ω) r| + μ ^ 2 := by
      rw [sub_sq, sq_abs]; ring
    rw [← h1]
    exact sq_nonneg _
  have hcmul : Integrable (fun ω => 2 * μ * |blueShiftNeg m f (D ω) r|) P :=
    hint1.const_mul (2 * μ)
  have hsub : Integrable (fun ω => blueShiftNeg m f (D ω) r ^ 2
      - 2 * μ * |blueShiftNeg m f (D ω) r|) P := hint2.sub hcmul
  have h0 : 0 ≤ ∫ ω, (blueShiftNeg m f (D ω) r ^ 2
      - 2 * μ * |blueShiftNeg m f (D ω) r| + μ ^ 2) ∂P := integral_nonneg hnn
  rw [integral_add hsub (integrable_const (μ ^ 2)), integral_sub hint2 hcmul,
    integral_const_mul, integral_const, probReal_univ, one_smul, hsq] at h0
  have hsq_le : μ ^ 2 ≤ blueVar m f (hostIndicator m r) := by nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

omit [Fintype H] [DecidableEq H] in
private theorem v2_shiftCost_eq_spec_shiftCost (c : Weights) (δ : Fin R → ℝ) :
    Optimal.V2.shiftCost c δ = Spec.shiftCost c δ := by
  have hmean : Optimal.V2.meanFin δ = Spec.meanFin δ := by
    unfold Optimal.V2.meanFin Spec.meanFin
    ring
  have hvar : Optimal.V2.varFin δ = Spec.varFin δ := by
    unfold Optimal.V2.varFin Spec.varFin
    rw [hmean]
    ring
  unfold Optimal.V2.shiftCost Spec.shiftCost
  rw [hvar, ← Finset.mul_sum]
  ring

/-- Under `Prior m f P D`, `Optimal.V2.shiftCost c (blueShiftNeg m f (D ω))` is
integrable and its `ofReal` expectation equals `blueAsymRisk m f c`. -/
theorem integrable_and_ofReal_integral_shiftCost_blueShiftNeg {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (c : Weights) (hR : 0 < R) :
    Integrable (fun ω => Optimal.V2.shiftCost c (blueShiftNeg m f (D ω))) P
      ∧ ENNReal.ofReal (∫ ω, Optimal.V2.shiftCost c (blueShiftNeg m f (D ω)) ∂P)
          = blueAsymRisk m f c := by
  simp_rw [v2_shiftCost_eq_spec_shiftCost]
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
  have hlaw := prior_map_edgeSplits_v3 hD
  have hcont : Continuous fun s : Edge H → ℝ =>
      Spec.shiftCost c (fun r => blueShift m f s (m.host r)) :=
    (continuous_shiftCost c).comp (continuous_pi fun r =>
      (continuous_apply (m.host r)).comp (continuous_blueShift m f))
  have hneg_eq : (fun ω => Spec.shiftCost c (blueShiftNeg m f (D ω)))
      = fun ω => Spec.shiftCost c (fun r => blueShift m f (D ω).edgeSplits (m.host r)) :=
    funext fun ω => shiftCost_neg c hR _
  have hint_sp : Integrable
      (fun s => Spec.shiftCost c (fun r => blueShift m f s (m.host r)))
      (splitPrior m) := by
    have hpt : (fun s => Spec.shiftCost c (fun r => blueShift m f s (m.host r)))
        = fun s => ∑ r, ((c.sync : ℝ) / R
            * (∑ v, hostSpread m r v * blueShift m f s v) ^ 2
          + (c.tracking : ℝ) / R
            * (∑ v, hostIndicator m r v * blueShift m f s v) ^ 2) :=
      funext fun s => shiftCost_eq_sum_sq m c (blueShift m f s)
    rw [hpt]
    exact integrable_finsetSum _ fun r _ =>
      ((integrable_sq_functional_blueShift m f (hostSpread m r)).const_mul _).add
        ((integrable_sq_functional_blueShift m f (hostIndicator m r)).const_mul _)
  have hint : Integrable
      (fun ω => Spec.shiftCost c (fun r => blueShift m f (D ω).edgeSplits (m.host r))) P := by
    refine (integrable_map_measure hcont.measurable.aestronglyMeasurable hXsm).mp ?_
    rwa [hlaw]
  rw [hneg_eq]
  refine ⟨hint, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω => Spec.shiftCost_nonneg c _),
    blueAsymRisk_eq m f c hR, ← hlaw]
  exact (lintegral_map' (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable hXsm).symm

/-- **Expected shifted base + perturbation bound under Graph-BLUE and Van Trees.**
Integrates `coupledObj(L + blueShiftNeg) + framePerturbConst(L + blueShiftNeg, ε_nom)`
into the Van Trees Bayes asymmetry risk, unshifted `coupledObj(L)`, and the
closed-form `expectedPerturbBound m f c L ε_nom`. -/
theorem lintegral_base_add_perturb_blueShiftNeg_le {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hR : 0 < R) (hk : ∀ z : Edge H, 2 < m.edgeShape z)
    (c : Weights) (L : Fin R → ℝ) {ε_nom : ℝ} (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r) :
    ∫⁻ ω, ENNReal.ofReal
        (coupledObj R c m.targetLatency (fun _ _ => 0)
            (fun r => L r + blueShiftNeg m f (D ω) r)
          + framePerturbConst c (fun r => L r + blueShiftNeg m f (D ω) r)
              m.targetLatency ε_nom) ∂P
      ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom) := by
  have _ : IsProbabilityMeasure P := hD.prob
  set δ : Ω → Fin R → ℝ := fun ω => blueShiftNeg m f (D ω)
  set base : Ω → ℝ := fun ω =>
    coupledObj R c m.targetLatency (fun _ _ => 0) (fun r => L r + δ ω r)
  set pertDom : Ω → ℝ := fun ω =>
    framePerturbConst c L m.targetLatency ε_nom
      + (4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ)) * ε_nom
        * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ ω r|)
  have hint_δ : ∀ r, Integrable (fun ω => δ ω r) P :=
    fun r => (integrable_and_integral_blueShiftNeg hD r).1
  have hmean_δ : ∀ r, ∫ ω, δ ω r ∂P = 0 :=
    fun r => (integrable_and_integral_blueShiftNeg hD r).2
  obtain ⟨hshift_int, hshift_eq⟩ := integrable_and_ofReal_integral_shiftCost_blueShiftNeg hD c hR
  have hbase_int : Integrable base P :=
    integrable_coupledObj_shift hR c m.targetLatency L hint_δ hshift_int
  have hbase_nn : 0 ≤ᵐ[P] base :=
    hlev.mono fun ω hω => coupledObj_zero_nonneg c m.targetLatency _ hω
  have hpert_nn : ∀ ω, 0 ≤ pertDom ω := fun ω => by
    unfold pertDom
    have h1 := framePerturbConst_nonneg c L m.targetLatency hε
    have h2 : 0 ≤ (4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ)) * ε_nom
        * ((R : ℝ)⁻¹ * ∑ r : Fin R, |δ ω r|) := by
      have hc : 0 ≤ 4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ) := by
        linarith [c.sync.coe_nonneg, c.tracking.coe_nonneg]
      have hs : 0 ≤ ∑ r : Fin R, |δ ω r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact mul_nonneg (mul_nonneg hc hε) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) hs)
    linarith
  have hpert_int : Integrable pertDom P := by
    unfold pertDom
    exact (integrable_const _).add
      (((integrable_finsetSum _ fun r _ => (hint_δ r).abs).const_mul _).const_mul _)
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal
        (base ω + framePerturbConst c (fun r => L r + δ ω r) m.targetLatency ε_nom)
      ≤ ENNReal.ofReal (base ω) + ENNReal.ofReal (pertDom ω) := by
    filter_upwards [hbase_nn] with ω hω
    have hfp := framePerturbConst_add_le hR c L (δ ω) m.targetLatency hε
    calc ENNReal.ofReal
            (base ω + framePerturbConst c (fun r => L r + δ ω r) m.targetLatency ε_nom)
        ≤ ENNReal.ofReal (base ω + pertDom ω) :=
          ENNReal.ofReal_le_ofReal (add_le_add le_rfl hfp)
      _ = ENNReal.ofReal (base ω) + ENNReal.ofReal (pertDom ω) :=
          ENNReal.ofReal_add hω (hpert_nn ω)
  have hbase_lin : ∫⁻ ω, ENNReal.ofReal (base ω) ∂P
      ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hbase_int hbase_nn,
      expected_frameCost_unbiased_split P hR c m.targetLatency L δ hint_δ hshift_int hmean_δ]
    have hs_nn : 0 ≤ ∫ ω, Optimal.V2.shiftCost c (δ ω) ∂P := by
      refine integral_nonneg fun ω => ?_
      rw [v2_shiftCost_eq_spec_shiftCost]
      exact Spec.shiftCost_nonneg c _
    rw [ENNReal.ofReal_add hs_nn (coupledObj_zero_nonneg c m.targetLatency L hL), hshift_eq]
    exact add_le_add (blueAsymRisk_le_vanTrees_mul_bayesAsymRisk m f c hR hk) le_rfl
  have hpert_lin : ∫⁻ ω, ENNReal.ofReal (pertDom ω) ∂P
      ≤ ENNReal.ofReal (expectedPerturbBound m f c L ε_nom) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpert_int (Eventually.of_forall hpert_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold pertDom expectedPerturbBound
    rw [integral_add (integrable_const _)
        (((integrable_finsetSum _ fun r _ => (hint_δ r).abs).const_mul _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun r _ => (hint_δ r).abs]
    have hc : 0 ≤ (4 * (c.sync : ℝ) + 2 * (c.tracking : ℝ)) * ε_nom :=
      mul_nonneg (by linarith [c.sync.coe_nonneg, c.tracking.coe_nonneg]) hε
    have hR0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg R)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => integral_abs_blueShiftNeg_le_sqrt hD r) hR0) hc)
  calc ∫⁻ ω, ENNReal.ofReal
          (base ω + framePerturbConst c (fun r => L r + δ ω r) m.targetLatency ε_nom) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (base ω) + ENNReal.ofReal (pertDom ω)) ∂P :=
        lintegral_mono_ae hdom
    _ = ∫⁻ ω, ENNReal.ofReal (base ω) ∂P + ∫⁻ ω, ENNReal.ofReal (pertDom ω) ∂P :=
        lintegral_add_left'
          (ENNReal.measurable_ofReal.comp_aemeasurable hbase_int.aestronglyMeasurable.aemeasurable)
          _
    _ ≤ (ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
          + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L))
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom) :=
        add_le_add hbase_lin hpert_lin

end BluePrior

/-! ## Section 4 — Hybrid Continuous + Discrete Stationary Ergodic Upper Bound -/

section HybridErgodic

variable {H : Type} {R : ℕ}

private theorem aemeasurable_limsup_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P) :
    AEMeasurable (fun ω => limsup (fun n : ℕ => f n ω) atTop) P := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, f n ω = (hf n).mk (f n) ω :=
    ae_all_iff.mpr fun n => (hf n).ae_eq_mk
  refine (Measurable.limsup fun n => (hf n).measurable_mk).aemeasurable.congr ?_
  filter_upwards [hall] with ω hω
  exact congrArg (fun g => limsup g atTop) (funext fun n => (hω n).symm)

/-- The limit superior over `N + 1` terms is at most that over all `n : ℕ`. -/
theorem limsup_succ_div_le (u : ℕ → ℝ≥0∞) :
    limsup (fun N : ℕ => u (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
      ≤ limsup (fun n : ℕ => u n / (n : ℝ≥0∞)) atTop :=
  (tendsto_add_atTop_nat 1).limsup_comp_le_limsup (u := fun n : ℕ => u n / (n : ℝ≥0∞))

/-- **Hybrid continuous + discrete stationary rate bound** on a per-second
accrued nonnegative process `X : Ω → ℕ → ℝ≥0∞`: almost surely, up to a finite
warmup transient `B(ω) < ⊤`, `X ω N` is bounded by a finite sum of
continuous-time `Draw.shiftTime` stationary observables plus a finite sum of
discrete / adapted per-second processes whose expected `limsup` averages sum to
at most `rateBound`. -/
def HasHybridRate [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    (m : Told H R) (P : Measure Ω) (D : Ω → Draw H R)
    (X : Ω → ℕ → ℝ≥0∞) (rateBound : ℝ≥0∞) : Prop :=
  ∃ (Jc : Type) (sc : Finset Jc) (ℓ : Jc → ℝ) (Γc : Jc → Draw H R → ℝ≥0∞)
    (Jd : Type) (sd : Finset Jd) (Ad : Jd → Ω → ℕ → ℝ≥0∞),
    (∀ j ∈ sc, Measurable (Γc j)) ∧
    (∀ j ∈ sd, ∀ n : ℕ, AEMeasurable (fun ω => Ad j ω n) P) ∧
    (∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      X ω N ≤ (∑ j ∈ sc, ∑ i ∈ Finset.range N,
          Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
        + (∑ j ∈ sd, Ad j ω N) + B) ∧
    (∑ j ∈ sc, ∫⁻ ω, Γc j (D ω) ∂P)
      + (∑ j ∈ sd, ∫⁻ ω, limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop ∂P)
      ≤ rateBound

/-- Direct constructor for `HasHybridRate` from explicit continuous and discrete
stationary families. -/
theorem HasHybridRate.of_hybrid [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R} {X : Ω → ℕ → ℝ≥0∞} {rateBound : ℝ≥0∞}
    {Jc Jd : Type} (sc : Finset Jc) (ℓ : Jc → ℝ) (Γc : Jc → Draw H R → ℝ≥0∞)
    (sd : Finset Jd) (Ad : Jd → Ω → ℕ → ℝ≥0∞)
    (hΓc : ∀ j ∈ sc, Measurable (Γc j))
    (hAd : ∀ j ∈ sd, ∀ n : ℕ, AEMeasurable (fun ω => Ad j ω n) P)
    (hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      X ω N ≤ (∑ j ∈ sc, ∑ i ∈ Finset.range N,
          Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
        + (∑ j ∈ sd, Ad j ω N) + B)
    (hrate : (∑ j ∈ sc, ∫⁻ ω, Γc j (D ω) ∂P)
      + (∑ j ∈ sd, ∫⁻ ω, limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop ∂P)
      ≤ rateBound) :
    HasHybridRate m P D X rateBound :=
  ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate⟩

/-- Constructor for `HasHybridRate` from pure continuous-time `Draw.shiftTime`
stationary observables. -/
theorem HasHybridRate.of_continuous [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R} {X : Ω → ℕ → ℝ≥0∞} {rateBound : ℝ≥0∞}
    {Jc : Type} (sc : Finset Jc) (ℓ : Jc → ℝ) (Γc : Jc → Draw H R → ℝ≥0∞)
    (hΓc : ∀ j ∈ sc, Measurable (Γc j))
    (hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      X ω N ≤ (∑ j ∈ sc, ∑ i ∈ Finset.range N,
          Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω))) + B)
    (hrate : (∑ j ∈ sc, ∫⁻ ω, Γc j (D ω) ∂P) ≤ rateBound) :
    HasHybridRate m P D X rateBound :=
  HasHybridRate.of_hybrid sc ℓ Γc (∅ : Finset PEmpty) (fun j => j.elim) hΓc
    (fun _ h => absurd h (Finset.notMem_empty _))
    (hdom.mono fun ω ⟨B, hB, h⟩ => ⟨B, hB, fun N => by simpa using h N⟩)
    (by simpa using hrate)

/-- Constructor for `HasHybridRate` from pure discrete / adapted per-second
processes (e.g., `shiftNat` or reactive ARQ adapted drop averages). -/
theorem HasHybridRate.of_discrete [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R} {X : Ω → ℕ → ℝ≥0∞} {rateBound : ℝ≥0∞}
    {Jd : Type} (sd : Finset Jd) (Ad : Jd → Ω → ℕ → ℝ≥0∞)
    (hAd : ∀ j ∈ sd, ∀ n : ℕ, AEMeasurable (fun ω => Ad j ω n) P)
    (hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      X ω N ≤ (∑ j ∈ sd, Ad j ω N) + B)
    (hrate : (∑ j ∈ sd, ∫⁻ ω, limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop ∂P)
      ≤ rateBound) :
    HasHybridRate m P D X rateBound :=
  HasHybridRate.of_hybrid (∅ : Finset PEmpty) (fun j => j.elim) (fun j => j.elim) sd Ad
    (fun _ h => absurd h (Finset.notMem_empty _)) hAd
    (hdom.mono fun ω ⟨B, hB, h⟩ => ⟨B, hB, fun N => by simpa using h N⟩)
    (by simpa using hrate)

/-- Constructor for `HasHybridRate` from an a.s. constant linear rate with a
finite warmup transient `B(ω) < ⊤`. -/
theorem HasHybridRate.of_ae_linear [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R}
    {X : Ω → ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ, X ω N ≤ r * (N : ℝ≥0∞) + B) :
    HasHybridRate m P D X r := by
  refine HasHybridRate.of_continuous ({()} : Finset Unit) (fun _ => 1) (fun _ _ => r)
    (fun _ _ => measurable_const) ?_ ?_
  · filter_upwards [hdom] with ω ⟨B, hB, h⟩
    refine ⟨B, hB, fun N => ?_⟩
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h N
  · simp

theorem HasHybridRate.mono [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R} {X : Ω → ℕ → ℝ≥0∞} {r₁ r₂ : ℝ≥0∞}
    (h : HasHybridRate m P D X r₁) (hle : r₁ ≤ r₂) :
    HasHybridRate m P D X r₂ := by
  obtain ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate⟩ := h
  exact ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate.trans hle⟩

/-- **Maximal ergodic extraction for `HasHybridRate`:** produces an
`AEMeasurable` per-outcome dominating rate `U : Ω → ℝ≥0∞` whose expectation is
at most `rateBound`, absorbing any a.s. finite warmup transient `B(ω) < ⊤` with
zero contribution to the `limsup` average. -/
theorem HasHybridRate.exists_ae_rate [DecidableEq H] [Countable H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {X : Ω → ℕ → ℝ≥0∞} {rateBound : ℝ≥0∞}
    (h : HasHybridRate m P D X rateBound) :
    ∃ U : Ω → ℝ≥0∞, AEMeasurable U P
      ∧ (∀ᵐ ω ∂P, limsup (fun N : ℕ => X ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop ≤ U ω)
      ∧ ∫⁻ ω, U ω ∂P ≤ rateBound := by
  have _ : IsProbabilityMeasure P := hD.prob
  obtain ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate⟩ := h
  let Uc : Jc → Ω → ℝ≥0∞ := fun j ω => orbitAverage (Draw.shiftTime m (ℓ j)) (Γc j) (D ω)
  let Ud : Jd → Ω → ℝ≥0∞ := fun j ω => limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop
  let U : Ω → ℝ≥0∞ := fun ω => (∑ j ∈ sc, Uc j ω) + (∑ j ∈ sd, Ud j ω)
  have hUc_m : ∀ j ∈ sc, AEMeasurable (Uc j) P := fun j hj =>
    (measurable_orbitAverage (measurable_shiftTime m (ℓ j)) (hΓc j hj)).comp_aemeasurable
      hD.aemeasurable
  have hUd_m : ∀ j ∈ sd, AEMeasurable (Ud j) P := fun j hj =>
    aemeasurable_limsup_nat fun n => (hAd j hj n).div_const _
  have hUm : AEMeasurable U P :=
    (Finset.aemeasurable_fun_sum sc hUc_m).add (Finset.aemeasurable_fun_sum sd hUd_m)
  have hpath : ∀ᵐ ω ∂P,
      limsup (fun N : ℕ => X ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop ≤ U ω := by
    filter_upwards [hdom] with ω ⟨B, hB, hω⟩
    have hdiv : ∀ N : ℕ, X ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)
        ≤ (∑ j ∈ sc, (∑ i ∈ Finset.range (N + 1),
              Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω))) / ((N + 1 : ℕ) : ℝ≥0∞))
          + (∑ j ∈ sd, Ad j ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞))
          + B / ((N + 1 : ℕ) : ℝ≥0∞) := fun N => by
      calc X ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)
          ≤ ((∑ j ∈ sc, ∑ i ∈ Finset.range (N + 1),
                Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
              + (∑ j ∈ sd, Ad j ω (N + 1)) + B) / ((N + 1 : ℕ) : ℝ≥0∞) :=
            ENNReal.div_le_div_right (hω (N + 1)) _
        _ = _ := by
            simp only [div_eq_mul_inv]
            rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    have hlimB : Tendsto (fun N : ℕ => B / ((N + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
      have h0 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul h0 (Or.inr hB)
    have hle_c : limsup (fun N : ℕ => ∑ j ∈ sc,
          (∑ i ∈ Finset.range (N + 1), Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
            / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
        ≤ ∑ j ∈ sc, Uc j ω :=
      (limsup_finset_sum_le sc _).trans
        (Finset.sum_le_sum fun j _ => limsup_succ_average_le _ _ _)
    have hle_d : limsup (fun N : ℕ => ∑ j ∈ sd,
          Ad j ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
        ≤ ∑ j ∈ sd, Ud j ω :=
      (limsup_finset_sum_le sd _).trans
        (Finset.sum_le_sum fun j _ => limsup_succ_div_le (Ad j ω))
    calc limsup (fun N : ℕ => X ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
        ≤ limsup (fun N : ℕ =>
            ((∑ j ∈ sc, (∑ i ∈ Finset.range (N + 1),
                Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω))) / ((N + 1 : ℕ) : ℝ≥0∞))
            + (∑ j ∈ sd, Ad j ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)))
            + B / ((N + 1 : ℕ) : ℝ≥0∞)) atTop :=
          limsup_le_limsup (Eventually.of_forall hdiv)
      _ ≤ (limsup (fun N : ℕ => ∑ j ∈ sc, (∑ i ∈ Finset.range (N + 1),
              Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω))) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
            + limsup (fun N : ℕ => ∑ j ∈ sd, Ad j ω (N + 1) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop)
          + limsup (fun N : ℕ => B / ((N + 1 : ℕ) : ℝ≥0∞)) atTop :=
          (limsup_add_le_nat _ _).trans (add_le_add (limsup_add_le_nat _ _) le_rfl)
      _ ≤ ((∑ j ∈ sc, Uc j ω) + (∑ j ∈ sd, Ud j ω)) + 0 := by
          rw [hlimB.limsup_eq]
          exact add_le_add (add_le_add hle_c hle_d) le_rfl
      _ = U ω := by rw [add_zero]
  have hint : ∫⁻ ω, U ω ∂P ≤ rateBound := by
    calc ∫⁻ ω, U ω ∂P
        = (∫⁻ ω, ∑ j ∈ sc, Uc j ω ∂P) + (∫⁻ ω, ∑ j ∈ sd, Ud j ω ∂P) :=
          lintegral_add_left' (Finset.aemeasurable_fun_sum sc hUc_m) _
      _ = (∑ j ∈ sc, ∫⁻ ω, Uc j ω ∂P) + (∑ j ∈ sd, ∫⁻ ω, Ud j ω ∂P) := by
          rw [lintegral_finsetSum' sc hUc_m, lintegral_finsetSum' sd hUd_m]
      _ ≤ (∑ j ∈ sc, ∫⁻ ω, Γc j (D ω) ∂P) + (∑ j ∈ sd, ∫⁻ ω, Ud j ω ∂P) :=
          add_le_add (Finset.sum_le_sum fun j hj => lintegral_orbitAverage_le hD.aemeasurable
            (streaming_measurePreserving_shiftTime hD (ℓ j)) (hΓc j hj)) le_rfl
      _ ≤ rateBound := hrate
  exact ⟨U, hUm, hpath, hint⟩

/-- **Hybrid continuous + discrete stationary ergodic upper bound for
`CodedSolution.expectedCost`** (in `HasHybridRate` form). Eliminates `hlat` and
`hspan`, splits Graph-BLUE + Van Trees + `expectedPerturbBound`, caps bad frames
via `badFrameCap`, and explicitly splits `roughness`, `missed`, and
`discontinuities`. -/
theorem coded_expectedCost_le_of_goodEvent_hybrid [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {Msg : Type}
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (hR : 0 < R)
    (hk : ∀ z : Edge H, 2 < m.edgeShape z) (c : Weights)
    (L : Fin R → ℝ) {ε_nom L_cap : ℝ} (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hgood : ∀ᵐ ω ∂P, ∀ n, Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (hbad : ∀ᵐ ω ∂P, ∀ n, ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap)
    {badFrameRateBound R_lqr missRate discRate : ℝ≥0∞}
    (hbadRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) N)
      badFrameRateBound)
    (hroughRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        ((world ω).roughnessCost (σ.plays (world ω) lookahead)) N)
      R_lqr)
    (hmissRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N)
      missRate)
    (hdiscRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N)
      discRate) :
    σ.expectedCost P world lookahead c
      ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badFrameRateBound
        + ((c.roughness : ℝ≥0∞) * R_lqr
            + (c.missed : ℝ≥0∞) * missRate
            + (c.discontinuities : ℝ≥0∞) * discRate) := by
  have _ : IsProbabilityMeasure P := hD.prob
  obtain ⟨U_bad, hU_bad_m, hU_bad_ae, hU_bad_int⟩ := hbadRate.exists_ae_rate hD
  obtain ⟨U_r, hU_r_m, hU_r_ae, hU_r_int⟩ := hroughRate.exists_ae_rate hD
  obtain ⟨U_m, hU_m_m, hU_m_ae, hU_m_int⟩ := hmissRate.exists_ae_rate hD
  obtain ⟨U_d, hU_d_m, hU_d_ae, hU_d_int⟩ := hdiscRate.exists_ae_rate hD
  set bp : Ω → ℝ := fun ω =>
    coupledObj R c m.targetLatency (fun _ _ => 0) (fun r => L r + blueShiftNeg m f (D ω) r)
      + framePerturbConst c (fun r => L r + blueShiftNeg m f (D ω) r) m.targetLatency ε_nom
  have hbp_m : AEMeasurable (fun ω => ENNReal.ofReal (bp ω)) P := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
    have hcont_δ : Continuous fun s : Edge H → ℝ =>
        fun r : Fin R => L r + -blueShift m f s (m.host r) :=
      continuous_pi fun r => continuous_const.add
        (((continuous_apply (m.host r)).comp (continuous_blueShift m f)).neg)
    have hcont_base : Continuous fun x : Fin R → ℝ =>
        coupledObj R c m.targetLatency (fun _ _ => 0) x := by
      unfold coupledObj Optimal.V2.varFin Optimal.V2.meanFin levelPenalty
      fun_prop
    have hcont_fp : Continuous fun x : Fin R → ℝ =>
        framePerturbConst c x m.targetLatency ε_nom := by
      unfold framePerturbConst framePerturb syncPerturb
      fun_prop
    exact (ENNReal.measurable_ofReal.comp
      ((hcont_base.add hcont_fp).comp hcont_δ).measurable).comp_aemeasurable hXsm
  have hpath : ∀ᵐ ω ∂P, σ.cost (world ω) lookahead c
      ≤ ENNReal.ofReal (bp ω)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * U_bad ω
        + ((c.roughness : ℝ≥0∞) * U_r ω
            + (c.missed : ℝ≥0∞) * U_m ω
            + (c.discontinuities : ℝ≥0∞) * U_d ω) := by
    filter_upwards [streaming_ae_frameSpan_le hD hB, hlev, hgood, hbad,
      hU_bad_ae, hU_r_ae, hU_m_ae, hU_d_ae]
      with ω hspanω hlevω hgoodω hbadω hUb hUr hUm hUd
    have hbp0 : 0 ≤ bp ω :=
      add_nonneg (coupledObj_zero_nonneg c m.targetLatency _ hlevω)
        (framePerturbConst_nonneg c _ m.targetLatency hε)
    have hNpos : ∀ N : ℕ, (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := fun N => by positivity
    set F1 : ℕ → ℝ≥0∞ := fun N =>
      ENNReal.ofReal (bp ω * ((((N + 1 : ℕ) : ℝ) + spanSlack m f) / ((N + 1 : ℕ) : ℝ)))
    set Fbad : ℕ → ℝ≥0∞ := fun N =>
      ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
        * ((world ω).accruedFrames (fun n => if Good ω n then 0 else 1) ((N + 1 : ℕ) : ℝ)
            / ((N + 1 : ℕ) : ℝ≥0∞))
    set Fr : ℕ → ℝ≥0∞ := fun N =>
      (c.roughness : ℝ≥0∞) * ((world ω).accruedOutputs
        ((world ω).roughnessCost (σ.plays (world ω) lookahead)) ((N + 1 : ℕ) : ℝ)
          / ((N + 1 : ℕ) : ℝ≥0∞))
    set Fm : ℕ → ℝ≥0∞ := fun N =>
      (c.missed : ℝ≥0∞) * ((world ω).accruedOutputs
        (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) ((N + 1 : ℕ) : ℝ)
          / ((N + 1 : ℕ) : ℝ≥0∞))
    set Fd : ℕ → ℝ≥0∞ := fun N =>
      (c.discontinuities : ℝ≥0∞) * ((world ω).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) ((N + 1 : ℕ) : ℝ)
          / ((N + 1 : ℕ) : ℝ≥0∞))
    have hbound : ∀ N : ℕ,
        (world ω).accruedCost (σ.plays (world ω) lookahead) c ((N + 1 : ℕ) : ℝ)
          / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
        ≤ F1 N + Fbad N + (Fr N + Fm N + Fd N) := fun N => by
      have hacc := coded_accruedCost_le_of_goodEvent hR c L (blueShiftNeg m f (D ω)) (Good ω)
        m.targetLatency_nonneg hlevω hε hcap (hB ω).target_eq hgoodω hbadω ((N + 1 : ℕ) : ℝ)
      have hs := hspanω ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
      have hZ : ENNReal.ofReal ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ≥0∞) :=
        ENNReal.ofReal_natCast _
      have hacc' : (world ω).accruedCost (σ.plays (world ω) lookahead) c ((N + 1 : ℕ) : ℝ)
          ≤ ENNReal.ofReal (bp ω) * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + spanSlack m f)
            + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
                * (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) ((N + 1 : ℕ) : ℝ)
            + outputAccrued (world ω) (σ.plays (world ω) lookahead) c ((N + 1 : ℕ) : ℝ) :=
        hacc.trans (add_le_add (add_le_add (mul_le_mul_right hs _) le_rfl) le_rfl)
      calc (world ω).accruedCost (σ.plays (world ω) lookahead) c ((N + 1 : ℕ) : ℝ)
              / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
          ≤ (ENNReal.ofReal (bp ω) * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + spanSlack m f)
              + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
                  * (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) ((N + 1 : ℕ) : ℝ)
              + outputAccrued (world ω) (σ.plays (world ω) lookahead) c ((N + 1 : ℕ) : ℝ))
              / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := ENNReal.div_le_div_right hacc' _
        _ = F1 N + Fbad N + (Fr N + Fm N + Fd N) := by
            unfold outputAccrued
            rw [ENNReal.add_div, ENNReal.add_div, ENNReal.add_div, ENNReal.add_div,
              ← ENNReal.ofReal_mul hbp0, ← ENNReal.ofReal_div_of_pos (hNpos N), mul_div_assoc, hZ]
            simp only [F1, Fbad, Fr, Fm, Fd, div_eq_mul_inv, mul_assoc]
    have hlim1 : Tendsto F1 atTop (𝓝 (ENNReal.ofReal (bp ω))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h0 : Tendsto (fun N : ℕ => spanSlack m f / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have heq : ∀ N : ℕ, (((N + 1 : ℕ) : ℝ) + spanSlack m f) / ((N + 1 : ℕ) : ℝ)
          = 1 + spanSlack m f / ((N + 1 : ℕ) : ℝ) := fun N => by
        field_simp [(hNpos N).ne']
      simp only [heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul (bp ω)
    have hlim_bad : limsup Fbad atTop
        ≤ ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * U_bad ω := by
      have heq : Fbad = fun N =>
          ((world ω).accruedFrames (fun n => if Good ω n then 0 else 1) ((N + 1 : ℕ) : ℝ)
            / ((N + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) :=
        funext fun N => mul_comm _ _
      rw [heq, ENNReal.limsup_mul_const_of_ne_top ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hUb _
    have hlim_r : limsup Fr atTop ≤ (c.roughness : ℝ≥0∞) * U_r ω := by
      have heq : Fr = fun N =>
          ((world ω).accruedOutputs ((world ω).roughnessCost (σ.plays (world ω) lookahead))
              ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ≥0∞)) * (c.roughness : ℝ≥0∞) :=
        funext fun N => mul_comm _ _
      rw [heq, ENNReal.limsup_mul_const_of_ne_top ENNReal.coe_ne_top]
      exact mul_le_mul_right hUr _
    have hlim_m : limsup Fm atTop ≤ (c.missed : ℝ≥0∞) * U_m ω := by
      have heq : Fm = fun N =>
          ((world ω).accruedOutputs
              (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞))
              ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ≥0∞)) * (c.missed : ℝ≥0∞) :=
        funext fun N => mul_comm _ _
      rw [heq, ENNReal.limsup_mul_const_of_ne_top ENNReal.coe_ne_top]
      exact mul_le_mul_right hUm _
    have hlim_d : limsup Fd atTop ≤ (c.discontinuities : ℝ≥0∞) * U_d ω := by
      have heq : Fd = fun N =>
          ((world ω).accruedOutputs
              (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞))
              ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ≥0∞)) * (c.discontinuities : ℝ≥0∞) :=
        funext fun N => mul_comm _ _
      rw [heq, ENNReal.limsup_mul_const_of_ne_top ENNReal.coe_ne_top]
      exact mul_le_mul_right hUd _
    unfold CodedSolution.cost
    rw [cost_eq_limsup_nat]
    calc limsup (fun N : ℕ =>
            (world ω).accruedCost (σ.plays (world ω) lookahead) c ((N + 1 : ℕ) : ℝ)
              / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) atTop
        ≤ limsup (fun N => (F1 N + Fbad N) + ((Fr N + Fm N) + Fd N)) atTop :=
          limsup_le_limsup (Eventually.of_forall hbound)
      _ ≤ (limsup F1 atTop + limsup Fbad atTop)
          + ((limsup Fr atTop + limsup Fm atTop) + limsup Fd atTop) :=
          (limsup_add_le_nat _ _).trans
            (add_le_add (limsup_add_le_nat _ _)
              ((limsup_add_le_nat _ _).trans (add_le_add (limsup_add_le_nat _ _) le_rfl)))
      _ ≤ (ENNReal.ofReal (bp ω)
            + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * U_bad ω)
          + (((c.roughness : ℝ≥0∞) * U_r ω + (c.missed : ℝ≥0∞) * U_m ω)
            + (c.discontinuities : ℝ≥0∞) * U_d ω) := by
          rw [hlim1.limsup_eq]
          exact add_le_add (add_le_add le_rfl hlim_bad)
            (add_le_add (add_le_add hlim_r hlim_m) hlim_d)
  unfold CodedSolution.expectedCost
  calc ∫⁻ ω, σ.cost (world ω) lookahead c ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (bp ω)
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * U_bad ω
          + ((c.roughness : ℝ≥0∞) * U_r ω
              + (c.missed : ℝ≥0∞) * U_m ω
              + (c.discontinuities : ℝ≥0∞) * U_d ω)) ∂P := lintegral_mono_ae hpath
    _ = (∫⁻ ω, ENNReal.ofReal (bp ω) ∂P)
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * (∫⁻ ω, U_bad ω ∂P)
          + ((c.roughness : ℝ≥0∞) * (∫⁻ ω, U_r ω ∂P)
              + (c.missed : ℝ≥0∞) * (∫⁻ ω, U_m ω ∂P)
              + (c.discontinuities : ℝ≥0∞) * (∫⁻ ω, U_d ω ∂P)) := by
        have h1_m : AEMeasurable (fun ω => ENNReal.ofReal (bp ω)
            + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * U_bad ω) P :=
          hbp_m.add (hU_bad_m.const_mul _)
        have hrm_m : AEMeasurable (fun ω => (c.roughness : ℝ≥0∞) * U_r ω
            + (c.missed : ℝ≥0∞) * U_m ω) P :=
          (hU_r_m.const_mul _).add (hU_m_m.const_mul _)
        have hr_m : AEMeasurable (fun ω => (c.roughness : ℝ≥0∞) * U_r ω) P :=
          hU_r_m.const_mul _
        rw [lintegral_add_left' h1_m,
          lintegral_add_left' hbp_m,
          lintegral_add_left' hrm_m,
          lintegral_add_left' hr_m,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ (ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
            + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
            + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom))
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badFrameRateBound
          + ((c.roughness : ℝ≥0∞) * R_lqr
              + (c.missed : ℝ≥0∞) * missRate
              + (c.discontinuities : ℝ≥0∞) * discRate) := by
        gcongr
        exact lintegral_base_add_perturb_blueShiftNeg_le hD hR hk c L hL hε hlev

/-- **Master hybrid continuous + discrete stationary ergodic upper bound for
`CodedSolution.expectedCost`.** Explicitly combines:
1. Graph-BLUE + Van Trees (`vanTreesFactor m * bayesAsymRisk m f c`) +
   `coupledObj(L)` + `expectedPerturbBound m f c L ε_nom`;
2. Finite sum of continuous-time `Draw.shiftTime` stationary bad-event
   observables `(s_cont, ℓ, Γ_cont)`;
3. Finite sum of discrete / adapted per-second bad-event processes
   `(s_disc, A_disc, bound_disc)` (e.g., `shiftNat` or reactive ARQ drop averages);
4. A.s.-finite cold-start warmup allowance `B(ω) < ⊤` (contributing `0` to
   `expectedCost`);
5. Explicit split output rates `c.roughness * R_lqr + c.missed * missRate +
   c.discontinuities * discRate`. -/
theorem coded_expectedCost_le_of_goodEvent_stationary [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {Msg : Type}
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (hR : 0 < R)
    (hk : ∀ z : Edge H, 2 < m.edgeShape z) (c : Weights)
    (L : Fin R → ℝ) {ε_nom L_cap : ℝ} (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hgood : ∀ᵐ ω ∂P, ∀ n, Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (hbad : ∀ᵐ ω ∂P, ∀ n, ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap)
    {Jc : Type} (s_cont : Finset Jc) (ℓ : Jc → ℝ) (Γ_cont : Jc → Draw H R → ℝ≥0∞)
    (hΓ_cont : ∀ j ∈ s_cont, Measurable (Γ_cont j))
    {Jd : Type} (s_disc : Finset Jd) (A_disc : Jd → Ω → ℕ → ℝ≥0∞) (bound_disc : Jd → ℝ≥0∞)
    (hA_disc_m : ∀ j ∈ s_disc, ∀ n : ℕ, AEMeasurable (fun ω => A_disc j ω n) P)
    (hA_disc_b : ∀ j ∈ s_disc,
      ∫⁻ ω, limsup (fun n : ℕ => A_disc j ω n / (n : ℝ≥0∞)) atTop ∂P ≤ bound_disc j)
    (hbad_dom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) N
        ≤ (∑ j ∈ s_cont, ∑ i ∈ Finset.range N,
            Γ_cont j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
          + (∑ j ∈ s_disc, A_disc j ω N) + B)
    {badFrameRateBound R_lqr missRate discRate : ℝ≥0∞}
    (hbad_rate : (∑ j ∈ s_cont, ∫⁻ ω, Γ_cont j (D ω) ∂P)
        + (∑ j ∈ s_disc, bound_disc j) ≤ badFrameRateBound)
    (hroughRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        ((world ω).roughnessCost (σ.plays (world ω) lookahead)) N)
      R_lqr)
    (hmissRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N)
      missRate)
    (hdiscRate : HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) N)
      discRate) :
    σ.expectedCost P world lookahead c
      ≤ ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badFrameRateBound
        + ((c.roughness : ℝ≥0∞) * R_lqr
            + (c.missed : ℝ≥0∞) * missRate
            + (c.discontinuities : ℝ≥0∞) * discRate) := by
  have hbadHybrid : HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) N)
      badFrameRateBound :=
    HasHybridRate.of_hybrid s_cont ℓ Γ_cont s_disc A_disc hΓ_cont hA_disc_m hbad_dom
      ((add_le_add le_rfl (Finset.sum_le_sum hA_disc_b)).trans hbad_rate)
  exact coded_expectedCost_le_of_goodEvent_hybrid hD hB σ lookahead hR hk c L hL hε hcap hlev
    Good hgood hbad hbadHybrid hroughRate hmissRate hdiscRate

end HybridErgodic

/-! ## Section 5 — Direct `CodedSolution` Poisson-Restart Upper Bound -/

section CodedRestart

variable {H : Type} {R : ℕ} {Msg : Type}

/-- The accrued cost of a coded solution `σ` in world `w` up to true time `T`
(definitionally equal to `CodedSolution.accruedCost` in `Unisono.Spec.RegimeSwitch`). -/
def codedAccruedCost [DecidableEq H]
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) (T : Time) : ℝ≥0∞ :=
  w.accruedCost (σ.plays w lookahead) c T

/-- Renewal / Poisson-restart cost of a coded solution `σ` in a single world `w`
under Poisson restarts of rate `lam` (definitionally equal to
`CodedSolution.restartCost` in `Unisono.Spec.RegimeSwitch`). -/
def codedRestartCost [DecidableEq H]
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) (lam : ℝ) : ℝ≥0∞ :=
  renewalCost lam (codedAccruedCost σ w lookahead c)

/-- **Poisson-restart expected cost of a coded solution `σ`** in random world
`(P, world)` at restart rate `lam > 0` (definitionally equal to
`CodedSolution.restartExpectedCost` in `Unisono.Spec.RegimeSwitch`). -/
def codedRestartExpectedCost [DecidableEq H] (lam : ℝ) (_hlam : 0 < lam)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R)
    (σ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ ω, codedRestartCost σ (world ω) lookahead c lam ∂P

/-- **Exact Tonelli identity for `codedRestartExpectedCost`:** for every
`CodedMeasurableSolution σ`, using `StreamingCodedMeasurable.accruedCost_measurable_joint`
swaps the `ω` and `Exp(lam)` integrals exactly with no grid approximation. -/
theorem codedRestartExpectedCost_eq_tonelli
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace Msg] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {σ : CodedSolution H R Msg} (hσ : CodedMeasurableSolution σ)
    (lookahead : ℕ+) (c : Weights)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {lam : ℝ} (hlam : 0 < lam) :
    codedRestartExpectedCost lam hlam P world σ lookahead c
      = ENNReal.ofReal lam
          * ∫⁻ t, (∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P)
              ∂(expSessionMeasure lam) := by
  have _ : IsProbabilityMeasure P := hD.prob
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  obtain ⟨A, hAm, hAeq⟩ := hσ.accruedCost_measurable_joint m f lookahead c hex
  have hae := hAeq Ω P D world hD hB
  have hjoint : AEMeasurable (fun p : Ω × Time => A (p.2, D p.1))
      (P.prod (expSessionMeasure lam)) :=
    hAm.comp_aemeasurable (measurable_snd.aemeasurable.prodMk
      (hD.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have h1 : ∀ ω, codedRestartCost σ (world ω) lookahead c lam
      = ENNReal.ofReal lam
          * ∫⁻ t, (world ω).accruedCost (σ.plays (world ω) lookahead) c t
              ∂(expSessionMeasure lam) := fun ω =>
    renewalCost_eq_lintegral_expSessionMeasure
      ((world ω).accruedCost_measurable (σ.plays (world ω) lookahead) c)
  have hcongr_ω : (fun ω => ∫⁻ t, (world ω).accruedCost (σ.plays (world ω) lookahead) c t
        ∂(expSessionMeasure lam))
      =ᵐ[P] fun ω => ∫⁻ t, A (t, D ω) ∂(expSessionMeasure lam) := by
    filter_upwards [hae] with ω hω
    exact lintegral_congr fun t => hω t
  have hcongr_t : ∀ t : Time,
      (∫⁻ ω, A (t, D ω) ∂P)
        = ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P := fun t => by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    exact (hω t).symm
  unfold codedRestartExpectedCost
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr_ae hcongr_ω,
    lintegral_lintegral_swap hjoint]
  congr 1
  exact lintegral_congr hcongr_t

/-- **Marginal-rate Poisson-restart bound in `ℝ≥0∞`:** if the marginal expected
accrued cost at every horizon `t > 0` is at most `C_steady * ofReal t + C_trans`,
then the `Exp(lam)` renewal cost is at most `C_steady + ofReal lam * C_trans`. -/
theorem lintegral_expSessionMeasure_le_of_marginal_rate {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {F : Ω → Time → ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam)
    {C_steady C_trans : ℝ≥0∞}
    (hrate : ∀ t > 0, ∫⁻ ω, F ω t ∂P ≤ C_steady * ENNReal.ofReal t + C_trans) :
    ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, F ω t ∂P) ∂(expSessionMeasure lam)
      ≤ C_steady + ENNReal.ofReal lam * C_trans := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  have hpos_ae : ∀ᵐ t ∂(expSessionMeasure lam), (0 : ℝ) < t := by
    rw [ae_iff, expSessionMeasure]
    have hset : {a : ℝ | ¬ (0 : ℝ) < a} = (Set.Ioi (0 : ℝ))ᶜ := rfl
    rw [hset, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hmono : ∫⁻ t, (∫⁻ ω, F ω t ∂P) ∂(expSessionMeasure lam)
      ≤ ∫⁻ t, (C_steady * ENNReal.ofReal t + C_trans) ∂(expSessionMeasure lam) :=
    lintegral_mono_ae (hpos_ae.mono fun t ht => hrate t ht)
  have hrhs : ∫⁻ t, (C_steady * ENNReal.ofReal t + C_trans) ∂(expSessionMeasure lam)
      = C_steady * ENNReal.ofReal (1 / lam) + C_trans := by
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ ENNReal.measurable_ofReal,
      lintegral_id_expSessionMeasure hlam, lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, F ω t ∂P) ∂(expSessionMeasure lam)
      ≤ ENNReal.ofReal lam * (C_steady * ENNReal.ofReal (1 / lam) + C_trans) :=
        mul_le_mul_right (hmono.trans (le_of_eq hrhs)) _
    _ = (ENNReal.ofReal lam * ENNReal.ofReal (1 / lam)) * C_steady
        + ENNReal.ofReal lam * C_trans := by ring
    _ = C_steady + ENNReal.ofReal lam * C_trans := by
        rw [← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne',
          ENNReal.ofReal_one, one_mul]

/-- **Marginal-rate Poisson-restart bound for `CodedMeasurableSolution`.** -/
theorem coded_restartExpectedCost_le_of_marginal_rate
    [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace Msg] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {σ : CodedSolution H R Msg} (hσ : CodedMeasurableSolution σ)
    (lookahead : ℕ+) (c : Weights)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {lam : ℝ} (hlam : 0 < lam)
    {C_steady C_trans : ℝ≥0∞}
    (hrate : ∀ t > 0,
      ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P
        ≤ C_steady * ENNReal.ofReal t + C_trans) :
    codedRestartExpectedCost lam hlam P world σ lookahead c
      ≤ C_steady + ENNReal.ofReal lam * C_trans := by
  rw [codedRestartExpectedCost_eq_tonelli hD hB hσ lookahead c hex hlam]
  exact lintegral_expSessionMeasure_le_of_marginal_rate hlam hrate

/-- Finite-horizon expectation of bad-frame accrual derived directly from
stationary marginal bad-frame probabilities `P (E n) ≤ p_bad` via the
deterministic `captureIndexCap`. -/
theorem lintegral_badFrames_le_of_marginal_prob {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (Bad : Ω → ℕ → Prop) [∀ ω, DecidablePred (Bad ω)]
    (E : ℕ → Set Ω) (hEm : ∀ n, MeasurableSet (E n))
    (hcover : ∀ᵐ ω ∂P, ∀ n, Bad ω n → ω ∈ E n)
    {p_bad : ℝ≥0∞} (hprob : ∀ n, P (E n) ≤ p_bad) {t : Time} (ht : 0 ≤ t) :
    ∫⁻ ω, (world ω).accruedFrames (fun n => if Bad ω n then 1 else 0) t ∂P
      ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * t
          + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
            + Real.exp m.clockTolerance / m.rate)) * p_bad := by
  set stepMax := ENNReal.ofReal (Real.exp m.clockTolerance / m.rate)
  set N := captureIndexCap m f t
  have hdom : ∀ᵐ ω ∂P,
      (world ω).accruedFrames (fun n => if Bad ω n then 1 else 0) t
        ≤ ∑ n ∈ Finset.range N, (E n).indicator (fun _ => stepMax) ω := by
    filter_upwards [streaming_ae_capture_lt_imp_lt hD hB, hcover] with ω hcapω hcovω
    unfold World.accruedFrames
    have htsum : (∑' n, if (world ω).source.capture n < t then
          (if Bad ω n then (1 : ℝ≥0∞) else 0)
            * ENNReal.ofReal ((world ω).source.capture (n + 1) - (world ω).source.capture n)
          else 0)
        = ∑ n ∈ Finset.range N, if (world ω).source.capture n < t then
          (if Bad ω n then (1 : ℝ≥0∞) else 0)
            * ENNReal.ofReal ((world ω).source.capture (n + 1) - (world ω).source.capture n)
          else 0 :=
      tsum_eq_sum fun n hn =>
        ite_eq_right fun hlt => hn (Finset.mem_range.mpr (hcapω t n hlt))
    rw [htsum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hlt : (world ω).source.capture n < t
    · rw [ite_eq_left hlt]
      by_cases hb : Bad ω n
      · rw [ite_eq_left hb, one_mul, Set.indicator_of_mem (hcovω n hb)]
        exact ENNReal.ofReal_le_ofReal (streaming_capture_step_le (hB ω) (hD.shaped ω) n)
      · rw [ite_eq_right hb, zero_mul]
        exact zero_le
    · rw [ite_eq_right hlt]
      exact zero_le
  calc ∫⁻ ω, (world ω).accruedFrames (fun n => if Bad ω n then 1 else 0) t ∂P
      ≤ ∫⁻ ω, ∑ n ∈ Finset.range N, (E n).indicator (fun _ => stepMax) ω ∂P :=
        lintegral_mono_ae hdom
    _ = ∑ n ∈ Finset.range N, ∫⁻ ω, (E n).indicator (fun _ => stepMax) ω ∂P :=
        lintegral_finsetSum _ fun n _ => measurable_const.indicator (hEm n)
    _ = ∑ n ∈ Finset.range N, stepMax * P (E n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [lintegral_indicator_const (hEm n)]
    _ ≤ ∑ _n ∈ Finset.range N, stepMax * p_bad :=
        Finset.sum_le_sum fun n _ => mul_le_mul_right (hprob n) _
    _ = ((N : ℝ≥0∞) * stepMax) * p_bad := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * t
          + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
            + Real.exp m.clockTolerance / m.rate)) * p_bad := by
        refine mul_le_mul_left ?_ p_bad
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        exact ENNReal.ofReal_le_ofReal (captureIndexCap_mul_step_le m f ht)

/-- Finite-horizon expectation of output accrual split into warmup `[0, T_warm)`
and steady-state `[T_warm, t)` directly from per-sample marginal bounds (no
external `hout` linear-growth-rate hypothesis needed). -/
theorem lintegral_accruedOutputs_le_of_marginal {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hR : 0 < R) (cost : Ω → Fin R → ℕ → ℝ≥0∞) {T_warm : Time}
    (W_dom S_dom : Fin R → ℕ → Ω → ℝ≥0∞)
    (hWm : ∀ r k, AEMeasurable (W_dom r k) P)
    (hSm : ∀ r k, AEMeasurable (S_dom r k) P)
    (hWdom : ∀ᵐ ω ∂P, ∀ r k, ((world ω).speaker r).out k < T_warm → cost ω r k ≤ W_dom r k ω)
    (hSdom : ∀ᵐ ω ∂P, ∀ r k, T_warm ≤ ((world ω).speaker r).out k → cost ω r k ≤ S_dom r k ω)
    {q_warm q_steady : ℝ≥0∞}
    (hWb : ∀ r k, ∫⁻ ω, W_dom r k ω ∂P ≤ q_warm)
    (hSb : ∀ r k, ∫⁻ ω, S_dom r k ω ∂P ≤ q_steady)
    {t : Time} (ht : 0 ≤ t) :
    ∫⁻ ω, (world ω).accruedOutputs (cost ω) t ∂P
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady * ENNReal.ofReal t
        + (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
          + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
              (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
  have hdom : ∀ᵐ ω ∂P, (world ω).accruedOutputs (cost ω) t
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ((∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_dom r k ω)
            + (∑ k ∈ Finset.range (outIndexCap m f r t), S_dom r k ω)) := by
    filter_upwards [streaming_ae_out_lt_imp_lt hD hB, hWdom, hSdom] with ω houtω hWω hSω
    unfold World.accruedOutputs
    refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
    have hsplit : ∀ k, (if ((world ω).speaker r).out k < t then cost ω r k else 0)
        ≤ (if ((world ω).speaker r).out k < T_warm then W_dom r k ω else 0)
          + (if ((world ω).speaker r).out k < t then S_dom r k ω else 0) := fun k => by
      by_cases hlt : ((world ω).speaker r).out k < t
      · rw [ite_eq_left hlt]
        by_cases hw : ((world ω).speaker r).out k < T_warm
        · rw [ite_eq_left hw]
          exact (hWω r k hw).trans le_self_add
        · rw [ite_eq_right hw, zero_add, ite_eq_left hlt]
          exact hSω r k (not_lt.mp hw)
      · rw [ite_eq_right hlt]
        exact zero_le
    calc (∑' k, if ((world ω).speaker r).out k < t then cost ω r k else 0)
        ≤ ∑' k, ((if ((world ω).speaker r).out k < T_warm then W_dom r k ω else 0)
            + (if ((world ω).speaker r).out k < t then S_dom r k ω else 0)) :=
          tsum_le_tsum hsplit
      _ = (∑' k, if ((world ω).speaker r).out k < T_warm then W_dom r k ω else 0)
            + (∑' k, if ((world ω).speaker r).out k < t then S_dom r k ω else 0) :=
          tsum_add
      _ ≤ (∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_dom r k ω)
            + (∑ k ∈ Finset.range (outIndexCap m f r t), S_dom r k ω) := by
          refine add_le_add ?_ ?_
          · rw [tsum_eq_sum fun k hk =>
                ite_eq_right fun h => hk (Finset.mem_range.mpr (houtω r T_warm k h))]
            exact Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact zero_le]
          · rw [tsum_eq_sum fun k hk =>
                ite_eq_right fun h => hk (Finset.mem_range.mpr (houtω r t k h))]
            exact Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact zero_le]
  have hsum_m : ∀ r ∈ (Finset.univ : Finset (Fin R)),
      AEMeasurable (fun ω =>
        (∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_dom r k ω)
          + (∑ k ∈ Finset.range (outIndexCap m f r t), S_dom r k ω)) P := fun r _ =>
    (Finset.aemeasurable_fun_sum _ fun k _ => hWm r k).add
      (Finset.aemeasurable_fun_sum _ fun k _ => hSm r k)
  have hKsum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r t : ℝ≥0∞)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal t
        + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
            (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) := by
    have hnn1 : 0 ≤ m.rate * Real.exp m.clockTolerance * t :=
      mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) ht
    have hnn2 : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R,
        (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) :=
      mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun r _ => by
        linarith [mul_nonneg (mul_nonneg (outZeroBound_nonneg m f r) m.rate_pos.le)
          (Real.exp_pos m.clockTolerance).le])
    rw [hRinv, ← ENNReal.ofReal_mul (mul_nonneg m.rate_pos.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_add hnn1 hnn2]
    have hnat : ∑ r : Fin R, (outIndexCap m f r t : ℝ≥0∞)
        = ENNReal.ofReal (∑ r : Fin R, (outIndexCap m f r t : ℝ)) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, ENNReal.ofReal_natCast]
    rw [hnat, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => outIndexCap_le m f r ht
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hRpos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul] at hmul
    exact hmul
  calc ∫⁻ ω, (world ω).accruedOutputs (cost ω) t ∂P
      ≤ ∫⁻ ω, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ((∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_dom r k ω)
            + (∑ k ∈ Finset.range (outIndexCap m f r t), S_dom r k ω)) ∂P :=
        lintegral_mono_ae hdom
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ((∑ k ∈ Finset.range (outIndexCap m f r T_warm), ∫⁻ ω, W_dom r k ω ∂P)
            + (∑ k ∈ Finset.range (outIndexCap m f r t), ∫⁻ ω, S_dom r k ω ∂P)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne')),
          lintegral_finsetSum' _ hsum_m]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun k _ => hWm r k),
          lintegral_finsetSum' _ (fun k _ => hWm r k),
          lintegral_finsetSum' _ (fun k _ => hSm r k)]
    _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ((outIndexCap m f r T_warm : ℝ≥0∞) * q_warm
            + (outIndexCap m f r t : ℝ≥0∞) * q_steady) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun r _ => add_le_add ?_ ?_) _
        · calc ∑ k ∈ Finset.range (outIndexCap m f r T_warm), ∫⁻ ω, W_dom r k ω ∂P
              ≤ ∑ _k ∈ Finset.range (outIndexCap m f r T_warm), q_warm :=
                Finset.sum_le_sum fun k _ => hWb r k
            _ = (outIndexCap m f r T_warm : ℝ≥0∞) * q_warm := by
                simp [Finset.sum_const, nsmul_eq_mul]
        · calc ∑ k ∈ Finset.range (outIndexCap m f r t), ∫⁻ ω, S_dom r k ω ∂P
              ≤ ∑ _k ∈ Finset.range (outIndexCap m f r t), q_steady :=
                Finset.sum_le_sum fun k _ => hSb r k
            _ = (outIndexCap m f r t : ℝ≥0∞) * q_steady := by
                simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
        + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r t : ℝ≥0∞)) * q_steady := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add,
          mul_assoc, mul_assoc]
    _ ≤ ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
        + (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal t
          + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
              (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1))) * q_steady :=
        add_le_add le_rfl (mul_le_mul_left hKsum _)
    _ = ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady * ENNReal.ofReal t
        + (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
          + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
              (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady) := by
        rw [add_mul]
        ring

/-- **Direct `CodedSolution` Poisson-restart upper bound (`O(lam)` transient +
steady-state rate).** Derived directly via Tonelli (`accruedCost_measurable_joint`),
the good-event / age-cap decomposition, and finite-horizon marginal probabilities
on `[0, T_warm)` and `[T_warm, t)` — with ZERO external `hspan`, `hpert`, or
`hout` linear-growth-rate assumptions. -/
theorem coded_restartExpectedCost_le_of_goodEvent
    [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace Msg] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {σ : CodedSolution H R Msg} (hσ : CodedMeasurableSolution σ)
    (lookahead : ℕ+) (hR : 0 < R) (hk : ∀ z : Edge H, 2 < m.edgeShape z)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (c : Weights) {lam : ℝ} (hlam : 0 < lam)
    (L : Fin R → ℝ) {ε_nom L_cap T_warm : ℝ} {C_warm_frame : ℝ≥0∞}
    (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap) (hTw : 0 ≤ T_warm)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hwarm : ∀ᵐ ω ∂P, ∀ n, (world ω).source.capture n < T_warm →
      (c.sync : ℝ≥0∞) * (world ω).syncCost (σ.plays (world ω) lookahead) n
        + c.latency * (world ω).latencyCost (σ.plays (world ω) lookahead) n
        + c.tracking * (world ω).trackingCost (σ.plays (world ω) lookahead) n
          ≤ C_warm_frame)
    (hgood : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (hbad : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap)
    (E_bad : ℕ → Set Ω) (hE_bad_m : ∀ n, MeasurableSet (E_bad n))
    (hE_bad_cov : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n → ω ∈ E_bad n)
    {p_bad : ℝ≥0∞} (hE_bad_p : ∀ n, P (E_bad n) ≤ p_bad)
    (W_out S_out : Fin R → ℕ → Ω → ℝ≥0∞)
    (hWm : ∀ r k, AEMeasurable (W_out r k) P)
    (hSm : ∀ r k, AEMeasurable (S_out r k) P)
    (hWdom : ∀ᵐ ω ∂P, ∀ r k, ((world ω).speaker r).out k < T_warm →
      (c.roughness : ℝ≥0∞) * (world ω).roughnessCost (σ.plays (world ω) lookahead) r k
        + (c.missed : ℝ≥0∞) * (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞) * (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
          ≤ W_out r k ω)
    (hSdom : ∀ᵐ ω ∂P, ∀ r k, T_warm ≤ ((world ω).speaker r).out k →
      (c.roughness : ℝ≥0∞) * (world ω).roughnessCost (σ.plays (world ω) lookahead) r k
        + (c.missed : ℝ≥0∞) * (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞) * (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
          ≤ S_out r k ω)
    {q_warm q_steady : ℝ≥0∞}
    (hWb : ∀ r k, ∫⁻ ω, W_out r k ω ∂P ≤ q_warm)
    (hSb : ∀ r k, ∫⁻ ω, S_out r k ω ∂P ≤ q_steady) :
    let C_base : ℝ≥0∞ :=
      ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)
    let C_steady : ℝ≥0∞ :=
      C_base
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * Real.exp (2 * m.clockTolerance)) * p_bad
        + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady
    let C_trans : ℝ≥0∞ :=
      C_base * ENNReal.ofReal (spanSlack m f)
        + C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
              + Real.exp m.clockTolerance / m.rate)) * p_bad
        + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
        + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
            (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady
    codedRestartExpectedCost lam hlam P world σ lookahead c
        ≤ C_steady + ENNReal.ofReal lam * C_trans
      ∧ ENNReal.ofReal lam
          * ∫⁻ t, (∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P)
              ∂(expSessionMeasure lam)
        ≤ C_steady + ENNReal.ofReal lam * C_trans := by
  intro C_base C_steady C_trans
  have hton := codedRestartExpectedCost_eq_tonelli hD hB hσ lookahead c hex hlam
  suffices hmain :
      ENNReal.ofReal lam
          * ∫⁻ t, (∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P)
              ∂(expSessionMeasure lam)
        ≤ C_steady + ENNReal.ofReal lam * C_trans by
    exact ⟨hton ▸ hmain, hmain⟩
  refine lintegral_expSessionMeasure_le_of_marginal_rate hlam fun t ht => ?_
  set bp : Ω → ℝ := fun ω =>
    coupledObj R c m.targetLatency (fun _ _ => 0) (fun r => L r + blueShiftNeg m f (D ω) r)
      + framePerturbConst c (fun r => L r + blueShiftNeg m f (D ω) r) m.targetLatency ε_nom
  set Bad : Ω → ℕ → Prop := fun ω n => T_warm ≤ (world ω).source.capture n ∧ ¬ Good ω n
  set outSample : Ω → Fin R → ℕ → ℝ≥0∞ := fun ω r k =>
    (c.roughness : ℝ≥0∞) * (world ω).roughnessCost (σ.plays (world ω) lookahead) r k
      + (c.missed : ℝ≥0∞) * (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
      + (c.discontinuities : ℝ≥0∞) * (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
  have hout_eq : ∀ ω, outputAccrued (world ω) (σ.plays (world ω) lookahead) c t
      = (world ω).accruedOutputs (outSample ω) t := fun ω => by
    unfold outputAccrued World.accruedOutputs outSample
    have hdist : ∀ (a : ℝ≥0∞) (g : Fin R → ℕ → ℝ≥0∞),
        a * ((R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if ((world ω).speaker r).out k < t then g r k else 0)
          = (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if ((world ω).speaker r).out k < t then a * g r k else 0 :=
      fun a g => by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext k
        split_ifs <;> simp
    rw [hdist, hdist, hdist, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← tsum_add, ← tsum_add]
    congr 1
    funext k
    split_ifs <;> simp
  have hbp_m : AEMeasurable (fun ω => ENNReal.ofReal (bp ω)) P := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
    have hcont_δ : Continuous fun s : Edge H → ℝ =>
        fun r : Fin R => L r + -blueShift m f s (m.host r) :=
      continuous_pi fun r => continuous_const.add
        (((continuous_apply (m.host r)).comp (continuous_blueShift m f)).neg)
    have hcont_base : Continuous fun x : Fin R → ℝ =>
        coupledObj R c m.targetLatency (fun _ _ => 0) x := by
      unfold coupledObj Optimal.V2.varFin Optimal.V2.meanFin levelPenalty
      fun_prop
    have hcont_fp : Continuous fun x : Fin R → ℝ =>
        framePerturbConst c x m.targetLatency ε_nom := by
      unfold framePerturbConst framePerturb syncPerturb
      fun_prop
    exact (ENNReal.measurable_ofReal.comp
      ((hcont_base.add hcont_fp).comp hcont_δ).measurable).comp_aemeasurable hXsm
  -- Upper bound the integrand by a sum of a.e.-measurable terms.
  set stepMax := ENNReal.ofReal (Real.exp m.clockTolerance / m.rate)
  set N := captureIndexCap m f t
  set badDom : Ω → ℝ≥0∞ := fun ω =>
    ∑ n ∈ Finset.range N, (E_bad n).indicator (fun _ => stepMax) ω
  set outDom : Ω → ℝ≥0∞ := fun ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      ((∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_out r k ω)
        + (∑ k ∈ Finset.range (outIndexCap m f r t), S_out r k ω))
  have hbadDom_m : AEMeasurable badDom P :=
    (Finset.measurable_sum _ fun n _ => measurable_const.indicator (hE_bad_m n)).aemeasurable
  have houtDom_m : AEMeasurable outDom P :=
    (Finset.aemeasurable_fun_sum _ fun r _ =>
      (Finset.aemeasurable_fun_sum _ fun k _ => hWm r k).add
        (Finset.aemeasurable_fun_sum _ fun k _ => hSm r k)).const_mul _
  have hpath : ∀ᵐ ω ∂P,
      (world ω).accruedCost (σ.plays (world ω) lookahead) c t
        ≤ ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f)
          + C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f)
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badDom ω
          + outDom ω := by
    filter_upwards [streaming_ae_frameSpan_le hD hB, streaming_ae_capture_lt_imp_lt hD hB,
      streaming_ae_out_lt_imp_lt hD hB, hlev, hwarm, hgood, hbad, hE_bad_cov, hWdom, hSdom]
      with ω hspω hcapω houtω hlevω hwarmω hgoodω hbadω hcovω hWω hSω
    have hacc := coded_accruedCost_le_of_goodEvent_warmup hR c L (blueShiftNeg m f (D ω))
      (Good ω) m.targetLatency_nonneg hlevω hε hcap (hB ω).target_eq hwarmω hgoodω hbadω t
    have hbad_le : (world ω).accruedFrames (fun n => if Bad ω n then 1 else 0) t ≤ badDom ω := by
      unfold World.accruedFrames badDom
      rw [tsum_eq_sum fun n hn =>
        ite_eq_right fun hlt => hn (Finset.mem_range.mpr (hcapω t n hlt))]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hlt : (world ω).source.capture n < t
      · rw [ite_eq_left hlt]
        dsimp only
        by_cases hb : Bad ω n
        · rw [ite_eq_left hb, one_mul, Set.indicator_of_mem (hcovω n hb.1 hb.2)]
          exact ENNReal.ofReal_le_ofReal (streaming_capture_step_le (hB ω) (hD.shaped ω) n)
        · rw [ite_eq_right hb, zero_mul]; exact zero_le
      · rw [ite_eq_right hlt]; exact zero_le
    have hout_le : outputAccrued (world ω) (σ.plays (world ω) lookahead) c t ≤ outDom ω := by
      rw [hout_eq ω]
      unfold World.accruedOutputs outDom
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      have hsplit : ∀ k, (if ((world ω).speaker r).out k < t then outSample ω r k else 0)
          ≤ (if ((world ω).speaker r).out k < T_warm then W_out r k ω else 0)
            + (if ((world ω).speaker r).out k < t then S_out r k ω else 0) := fun k => by
        by_cases hlt : ((world ω).speaker r).out k < t
        · rw [ite_eq_left hlt]
          by_cases hw : ((world ω).speaker r).out k < T_warm
          · rw [ite_eq_left hw]; exact (hWω r k hw).trans le_self_add
          · rw [ite_eq_right hw, zero_add, ite_eq_left hlt]; exact hSω r k (not_lt.mp hw)
        · rw [ite_eq_right hlt]; exact zero_le
      calc (∑' k, if ((world ω).speaker r).out k < t then outSample ω r k else 0)
          ≤ ∑' k, ((if ((world ω).speaker r).out k < T_warm then W_out r k ω else 0)
              + (if ((world ω).speaker r).out k < t then S_out r k ω else 0)) :=
            tsum_le_tsum hsplit
        _ = (∑' k, if ((world ω).speaker r).out k < T_warm then W_out r k ω else 0)
              + (∑' k, if ((world ω).speaker r).out k < t then S_out r k ω else 0) := tsum_add
        _ ≤ (∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_out r k ω)
              + (∑ k ∈ Finset.range (outIndexCap m f r t), S_out r k ω) := by
            refine add_le_add ?_ ?_
            · rw [tsum_eq_sum fun k hk =>
                  ite_eq_right fun h => hk (Finset.mem_range.mpr (houtω r T_warm k h))]
              exact Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact zero_le]
            · rw [tsum_eq_sum fun k hk =>
                  ite_eq_right fun h => hk (Finset.mem_range.mpr (houtω r t k h))]
              exact Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact zero_le]
    refine hacc.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) hout_le)
    · exact mul_le_mul_right (hspω t ht.le) _
    · exact mul_le_mul_right (hspω T_warm hTw) _
    · exact mul_le_mul_right hbad_le _
  have _ : IsProbabilityMeasure P := hD.prob
  have hI1 : ∫⁻ ω, ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f) ∂P
      ≤ C_base * ENNReal.ofReal t + C_base * ENNReal.ofReal (spanSlack m f) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_add ht.le (spanSlack_nonneg m f), mul_add]
    exact add_le_add
      (mul_le_mul_left (lintegral_base_add_perturb_blueShiftNeg_le hD hR hk c L hL hε hlev) _)
      (mul_le_mul_left (lintegral_base_add_perturb_blueShiftNeg_le hD hR hk c L hL hε hlev) _)
  have hI2 : ∫⁻ _ω, C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f) ∂P
      = C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f) := by
    rw [lintegral_const, measure_univ, mul_one]
  have hI3 : ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * ∫⁻ ω, badDom ω ∂P
      ≤ ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * Real.exp (2 * m.clockTolerance)) * p_bad * ENNReal.ofReal t
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
              + Real.exp m.clockTolerance / m.rate)) * p_bad := by
    have hbd : ∫⁻ ω, badDom ω ∂P
        ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * t
            + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
              + Real.exp m.clockTolerance / m.rate)) * p_bad := by
      unfold badDom
      rw [lintegral_finsetSum _ fun n _ => measurable_const.indicator (hE_bad_m n)]
      calc ∑ n ∈ Finset.range N, ∫⁻ ω, (E_bad n).indicator (fun _ => stepMax) ω ∂P
          = ∑ n ∈ Finset.range N, stepMax * P (E_bad n) := by
            refine Finset.sum_congr rfl fun n _ => lintegral_indicator_const (hE_bad_m n) stepMax
        _ ≤ ∑ _n ∈ Finset.range N, stepMax * p_bad :=
            Finset.sum_le_sum fun n _ => mul_le_mul_right (hE_bad_p n) _
        _ = ((N : ℝ≥0∞) * stepMax) * p_bad := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := by
            refine mul_le_mul_left ?_ p_bad
            rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
            exact ENNReal.ofReal_le_ofReal (captureIndexCap_mul_step_le m f ht.le)
    have hbc0 := badFrameCap_nonneg c m.targetLatency hcap
    have hnn1 : 0 ≤ Real.exp (2 * m.clockTolerance) * t :=
      mul_nonneg (Real.exp_pos _).le ht.le
    have hnn2 : 0 ≤ Real.exp (2 * m.clockTolerance) * captureZeroBound m f
        + Real.exp m.clockTolerance / m.rate :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (captureZeroBound_nonneg m f))
        (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
    calc ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * ∫⁻ ω, badDom ω ∂P
        ≤ ENNReal.ofReal (badFrameCap c m.targetLatency L_cap)
            * (ENNReal.ofReal (Real.exp (2 * m.clockTolerance) * t
                + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
                  + Real.exp m.clockTolerance / m.rate)) * p_bad) :=
          mul_le_mul_right hbd _
      _ = ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
              * Real.exp (2 * m.clockTolerance)) * p_bad * ENNReal.ofReal t
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
              * (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
                + Real.exp m.clockTolerance / m.rate)) * p_bad := by
          rw [ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_mul hbc0, ENNReal.ofReal_mul hbc0]
          ring
  have hI4 : ∫⁻ ω, outDom ω ∂P
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady * ENNReal.ofReal t
        + (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
          + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
              (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
    have hKsum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r t : ℝ≥0∞)
        ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal t
          + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
              (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) := by
      have hnn1 : 0 ≤ m.rate * Real.exp m.clockTolerance * t :=
        mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) ht.le
      have hnn2 : 0 ≤ (R : ℝ)⁻¹ * ∑ r : Fin R,
          (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) :=
        mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun r _ => by
          linarith [mul_nonneg (mul_nonneg (outZeroBound_nonneg m f r) m.rate_pos.le)
            (Real.exp_pos m.clockTolerance).le])
      rw [hRinv, ← ENNReal.ofReal_mul (mul_nonneg m.rate_pos.le (Real.exp_pos _).le),
        ← ENNReal.ofReal_add hnn1 hnn2]
      have hnat : ∑ r : Fin R, (outIndexCap m f r t : ℝ≥0∞)
          = ENNReal.ofReal (∑ r : Fin R, (outIndexCap m f r t : ℝ)) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ENNReal.ofReal_natCast]
      rw [hnat, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => outIndexCap_le m f r ht.le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hRpos.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul] at hmul
      exact hmul
    unfold outDom
    have hsum_out_m : ∀ r ∈ (Finset.univ : Finset (Fin R)),
        AEMeasurable (fun ω =>
          (∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_out r k ω)
            + (∑ k ∈ Finset.range (outIndexCap m f r t), S_out r k ω)) P := fun r _ =>
      (Finset.aemeasurable_fun_sum _ fun k _ => hWm r k).add
        (Finset.aemeasurable_fun_sum _ fun k _ => hSm r k)
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne')),
      lintegral_finsetSum' _ hsum_out_m]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ∫⁻ ω, ((∑ k ∈ Finset.range (outIndexCap m f r T_warm), W_out r k ω)
              + (∑ k ∈ Finset.range (outIndexCap m f r t), S_out r k ω)) ∂P
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((∑ k ∈ Finset.range (outIndexCap m f r T_warm), ∫⁻ ω, W_out r k ω ∂P)
              + (∑ k ∈ Finset.range (outIndexCap m f r t), ∫⁻ ω, S_out r k ω ∂P)) := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun k _ => hWm r k),
            lintegral_finsetSum' _ (fun k _ => hWm r k),
            lintegral_finsetSum' _ (fun k _ => hSm r k)]
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((outIndexCap m f r T_warm : ℝ≥0∞) * q_warm
              + (outIndexCap m f r t : ℝ≥0∞) * q_steady) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun r _ => add_le_add ?_ ?_) _
          · calc ∑ k ∈ Finset.range (outIndexCap m f r T_warm), ∫⁻ ω, W_out r k ω ∂P
                ≤ ∑ _k ∈ Finset.range (outIndexCap m f r T_warm), q_warm :=
                  Finset.sum_le_sum fun k _ => hWb r k
              _ = (outIndexCap m f r T_warm : ℝ≥0∞) * q_warm := by
                  simp [Finset.sum_const, nsmul_eq_mul]
          · calc ∑ k ∈ Finset.range (outIndexCap m f r t), ∫⁻ ω, S_out r k ω ∂P
                ≤ ∑ _k ∈ Finset.range (outIndexCap m f r t), q_steady :=
                  Finset.sum_le_sum fun k _ => hSb r k
              _ = (outIndexCap m f r t : ℝ≥0∞) * q_steady := by
                  simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
          + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r t : ℝ≥0∞)) * q_steady := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add,
            mul_assoc, mul_assoc]
      _ ≤ ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
          + (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal t
            + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
                (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1))) * q_steady :=
          add_le_add le_rfl (mul_le_mul_left hKsum _)
      _ = _ := by rw [add_mul]; ring
  calc ∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f)
          + C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f)
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badDom ω
          + outDom ω) ∂P := lintegral_mono_ae hpath
    _ = (∫⁻ ω, ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f) ∂P)
          + (∫⁻ _ω, C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f) ∂P)
          + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * (∫⁻ ω, badDom ω ∂P)
          + ∫⁻ ω, outDom ω ∂P := by
        have hm1 : AEMeasurable (fun ω =>
            ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f)) P :=
          hbp_m.mul_const _
        have hm2 : AEMeasurable (fun ω =>
            ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f)
              + C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f)) P :=
          hm1.add aemeasurable_const
        have hm3 : AEMeasurable (fun ω =>
            ENNReal.ofReal (bp ω) * ENNReal.ofReal (t + spanSlack m f)
              + C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f)
              + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap) * badDom ω) P :=
          hm2.add (hbadDom_m.const_mul _)
        rw [lintegral_add_left' hm3, lintegral_add_left' hm2, lintegral_add_left' hm1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (C_base * ENNReal.ofReal t + C_base * ENNReal.ofReal (spanSlack m f))
          + C_warm_frame * ENNReal.ofReal (T_warm + spanSlack m f)
          + (ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
                * Real.exp (2 * m.clockTolerance)) * p_bad * ENNReal.ofReal t
              + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
                * (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
                  + Real.exp m.clockTolerance / m.rate)) * p_bad)
          + (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady * ENNReal.ofReal t
              + (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞)) * q_warm
                + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
                    (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady)) :=
        add_le_add (add_le_add (add_le_add hI1 (le_of_eq hI2)) hI3) hI4
    _ = C_steady * ENNReal.ofReal t + C_trans := by
        simp only [C_steady, C_trans]
        ring

/-- **Muted cold-start warmup specialization of
`coded_restartExpectedCost_le_of_goodEvent`:** when every speaker mutes during
warmup (`[0, T_warm)`), warmup frames contribute `0` frame cost and at most
`(c.missed + c.discontinuities)` per warmup output sample. -/
theorem coded_restartExpectedCost_le_of_goodEvent_mutedWarmup
    [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace Msg] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {σ : CodedSolution H R Msg} (hσ : CodedMeasurableSolution σ)
    (lookahead : ℕ+) (hR : 0 < R) (hk : ∀ z : Edge H, 2 < m.edgeShape z)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (c : Weights) {lam : ℝ} (hlam : 0 < lam)
    (L : Fin R → ℝ) {ε_nom L_cap T_warm : ℝ}
    (hL : ∀ r, 0 ≤ L r) (hε : 0 ≤ ε_nom) (hcap : 0 ≤ L_cap) (hTw : 0 ≤ T_warm)
    (hlev : ∀ᵐ ω ∂P, ∀ r, 0 ≤ L r + blueShiftNeg m f (D ω) r)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (hmute_frame : ∀ᵐ ω ∂P, ∀ n, (world ω).source.capture n < T_warm →
      ∀ r, (world ω).latency (σ.plays (world ω) lookahead) r n = none)
    (hmute_out : ∀ᵐ ω ∂P, ∀ r k, ((world ω).speaker r).out k < T_warm →
      σ.plays (world ω) lookahead r k = none)
    (hgood : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        |l - (L r + blueShiftNeg m f (D ω) r)| ≤ ε_nom)
    (hbad : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n →
      ∀ r l, (world ω).latency (σ.plays (world ω) lookahead) r n = some l →
        0 ≤ l ∧ l ≤ L_cap)
    (E_bad : ℕ → Set Ω) (hE_bad_m : ∀ n, MeasurableSet (E_bad n))
    (hE_bad_cov : ∀ᵐ ω ∂P, ∀ n, T_warm ≤ (world ω).source.capture n → ¬ Good ω n → ω ∈ E_bad n)
    {p_bad : ℝ≥0∞} (hE_bad_p : ∀ n, P (E_bad n) ≤ p_bad)
    (S_out : Fin R → ℕ → Ω → ℝ≥0∞)
    (hSm : ∀ r k, AEMeasurable (S_out r k) P)
    (hSdom : ∀ᵐ ω ∂P, ∀ r k, T_warm ≤ ((world ω).speaker r).out k →
      (c.roughness : ℝ≥0∞) * (world ω).roughnessCost (σ.plays (world ω) lookahead) r k
        + (c.missed : ℝ≥0∞) * (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞) * (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
          ≤ S_out r k ω)
    {q_steady : ℝ≥0∞} (hSb : ∀ r k, ∫⁻ ω, S_out r k ω ∂P ≤ q_steady) :
    let C_base : ℝ≥0∞ :=
      ENNReal.ofReal (vanTreesFactor m) * bayesAsymRisk m f c
        + ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) L)
        + ENNReal.ofReal (expectedPerturbBound m f c L ε_nom)
    let C_steady : ℝ≥0∞ :=
      C_base
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * Real.exp (2 * m.clockTolerance)) * p_bad
        + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q_steady
    let C_trans : ℝ≥0∞ :=
      C_base * ENNReal.ofReal (spanSlack m f)
        + ENNReal.ofReal (badFrameCap c m.targetLatency L_cap
            * (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
              + Real.exp m.clockTolerance / m.rate)) * p_bad
        + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (outIndexCap m f r T_warm : ℝ≥0∞))
            * ((c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞))
        + ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
            (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1)) * q_steady
    codedRestartExpectedCost lam hlam P world σ lookahead c
        ≤ C_steady + ENNReal.ofReal lam * C_trans
      ∧ ENNReal.ofReal lam
          * ∫⁻ t, (∫⁻ ω, (world ω).accruedCost (σ.plays (world ω) lookahead) c t ∂P)
              ∂(expSessionMeasure lam)
        ≤ C_steady + ENNReal.ofReal lam * C_trans := by
  have _ : IsProbabilityMeasure P := hD.prob
  have hwarm_frame : ∀ᵐ ω ∂P, ∀ n, (world ω).source.capture n < T_warm →
      (c.sync : ℝ≥0∞) * (world ω).syncCost (σ.plays (world ω) lookahead) n
        + c.latency * (world ω).latencyCost (σ.plays (world ω) lookahead) n
        + c.tracking * (world ω).trackingCost (σ.plays (world ω) lookahead) n ≤ 0 := by
    filter_upwards [hmute_frame] with ω hm n hnt
    exact le_of_eq (frameCost_eq_zero_of_muted c (hm n hnt))
  have hWdom : ∀ᵐ ω ∂P, ∀ r k, ((world ω).speaker r).out k < T_warm →
      (c.roughness : ℝ≥0∞) * (world ω).roughnessCost (σ.plays (world ω) lookahead) r k
        + (c.missed : ℝ≥0∞) * (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
        + (c.discontinuities : ℝ≥0∞) * (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)
          ≤ (c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞) := by
    filter_upwards [hmute_out] with ω hm r k hkt
    have hnone := hm r k hkt
    have hrough0 : (world ω).roughnessCost (σ.plays (world ω) lookahead) r k = 0 := by
      unfold World.roughnessCost World.speed
      simp [hnone]
    have hmiss1 : missedAt (σ.plays (world ω) lookahead r) k = 1 :=
      missedAt_none _ hnone
    have hdisc0 : discontinuityAt (σ.plays (world ω) lookahead r) k = 0 := by
      unfold discontinuityAt
      simp [hnone]
    rw [hrough0, hmiss1, hdisc0]
    simp
  have hres := coded_restartExpectedCost_le_of_goodEvent hD hB hσ lookahead hR hk hex c hlam
    L (C_warm_frame := 0) hL hε hcap hTw hlev Good hwarm_frame hgood hbad
    E_bad hE_bad_m hE_bad_cov hE_bad_p
    (fun _ _ _ => (c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞)) S_out
    (fun _ _ => aemeasurable_const) hSm hWdom hSdom
    (q_warm := (c.missed : ℝ≥0∞) + (c.discontinuities : ℝ≥0∞))
    (fun _ _ => by rw [lintegral_const, measure_univ, mul_one]) hSb
  simpa only [zero_mul, add_zero] using hres

end CodedRestart

end Unisono.Solutions.Adaptive
