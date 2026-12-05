/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.StreamingDrawLaw
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Unisono.Solutions.Regimes

/-!
# Storms in clusters: correlation in time and between links, two regimes, and FEC with ARQ

1. **Storms as episodes, correlation in time and between links (Section 1):** `inStorm`,
   `stormDelay`, their invariance under shifts in time (`inStorm_shift`), measurability
   (`measurableSet_inStorm`), no storms at rate zero (`storm_occupancy_zero`), a probability of a
   storm strictly between zero and one (`storm_occupancy_bounds`), the overshoot of the backlog with
   exponential lengths (`measure_backlogM_gt_add_ge_exp_mul`), positive autocorrelation
   (`storm_positive_autocorrelation`, `storm_positive_autocorrelation_exists`), and positive
   correlation of two links that share a storm (`shared_medium_positive_correlation`).
2. **The storms on the shared channel of `StreamingWorld` (Section 2):** the events that a storm on
   the channel delays a message of one host and a message of another are strictly positively
   correlated: at the same channel time (`shared_channel_positive_correlation`), at channel times
   within a span that depends on the member (`shared_channel_positive_correlation_of_close`), and,
   in every random world of `wifi` and `clusteredWifi`, for messages sent at fixed times at most
   100 ms and 1.5 s apart (`wifi_shared_channel_positive_correlation`,
   `clusteredWifi_shared_channel_positive_correlation`). The channel times of messages sent at fixed
   times are independent of the storms on the channel (`indepFun_channelTimes`).
3. **Two regimes of a buffer against one fixed level (Section 3):** `coupledObj` is linear in a
   mixture of delay costs (`coupledObj_mixDelayCurve`), and a lower bound for every fixed level
   (`twoRegime_strict_gap_of_dichotomy`, `twoRegimeDetector_lt_every_static`).
4. **Systematic FEC with one round of ARQ against each alone (Section 4):** the same parameters for
   all three (`honest_hybrid_dominates_pureFec_and_pureArq`), drops alone
   (`dropOnly_hybrid_le_two_q_cube`), and one evaluation at illustrative parameters
   (`honest_wifi_tight_hybrid_witness`). These compare formulas of miss rates; the bounds for the
   losses of `StreamingWorld` are those of `FastArqBounds` (`fecArq_block_miss_le_of_episodes`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec hiding meanFin varFin
open Unisono.Spec.GenerativeWorld (sumLaw pauseLaw pauseLaw_zero)
open Unisono.Spec.StreamingWorld (Told)
open Unisono.Solutions.Optimal.V2

/-! ## Section 1 — Shared-Medium Storm Process, Temporal & Cross-Link Clustering -/

section StormProcess

/-- Time-shifted cumulative storm path re-zeroed at `0`: `t ↦ X (t + Δ) - X Δ`. -/
def shiftPath (X : Time → ℝ) (Δ : Time) : Time → ℝ :=
  fun t => X (t + Δ) - X Δ

/-- Stationary ON-OFF storm indicator: true at `t` iff `0 < backlogM X t`. -/
def inStorm (X : Time → ℝ) (t : Time) : Prop :=
  0 < backlogM X t

/-- Storm-gated excess delay coupling a link with gain `c` to shared path `X`. -/
def stormDelay (c : ℝ) (X : Time → ℝ) (t : Time) : ℝ :=
  c * backlogM X t

/-- Shifting a right-continuous path shifts its Lindley backlog identically. -/
theorem backlogM_shiftPath {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (Δ t : Time) :
    backlogM (shiftPath X Δ) t = backlogM X (t + Δ) := by
  have hshift_rc : ∀ u, ContinuousWithinAt (shiftPath X Δ) (Set.Ici u) u := fun u => by
    have h1 : ContinuousWithinAt (fun s : ℝ => s + Δ) (Set.Ici u) u :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hmaps : Set.MapsTo (fun s : ℝ => s + Δ) (Set.Ici u) (Set.Ici (u + Δ)) := fun s hs => by
      change u ≤ s at hs; change u + Δ ≤ s + Δ; linarith only [hs]
    exact (ContinuousWithinAt.comp (g := X) (f := fun s : ℝ => s + Δ)
      (hright (u + Δ)) h1 hmaps).sub continuousWithinAt_const
  rw [backlogM_eq_iSup hshift_rc, backlogM_eq_iSup hright]
  congr 1; funext q; unfold shiftPath
  rw [show t - ((q : ℚ) : ℝ) + Δ = t + Δ - ((q : ℚ) : ℝ) by ring]; ring

/-- **Exact shift-invariance of `inStorm`.** -/
theorem inStorm_shift {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (Δ t : Time) :
    (inStorm (shiftPath X Δ) t ↔ inStorm X (t + Δ))
      ∧ (inStorm (shiftPath X (-Δ)) (t + Δ) ↔ inStorm X t) := by
  unfold inStorm
  rw [backlogM_shiftPath hright Δ t, backlogM_shiftPath hright (-Δ) (t + Δ), add_neg_cancel_right]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Exact shift-invariance of `stormDelay`.** -/
theorem stormDelay_shift {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (c Δ t : Time) :
    stormDelay c (shiftPath X Δ) t = stormDelay c X (t + Δ) := by
  unfold stormDelay; rw [backlogM_shiftPath hright Δ t]

private theorem measurable_backlogM_pair {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Time → ℝ} {τ : Ω → Time} (hX : Measurable X) (hτ : Measurable τ) :
    Measurable fun ω => backlogM (X ω) (τ ω) :=
  Measurable.comp (g := fun p : (Time → ℝ) × ℝ => backlogM p.1 p.2)
    (f := fun ω => (X ω, τ ω)) measurable_backlogM (hX.prodMk hτ)

/-- **Borel measurability of `inStorm`.** -/
theorem measurableSet_inStorm {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Time → ℝ} {τ : Ω → Time}
    (hX : Measurable X) (hτ : Measurable τ) :
    MeasurableSet {ω | inStorm (X ω) (τ ω)} :=
  measurableSet_lt measurable_const (measurable_backlogM_pair hX hτ)

/-- **Borel measurability of `stormDelay`.** -/
theorem measurable_stormDelay {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {X : Ω → Time → ℝ}
    {τ : Ω → Time} (hX : Measurable X) (hτ : Measurable τ) :
    Measurable fun ω => stormDelay c (X ω) (τ ω) :=
  measurable_const.mul (measurable_backlogM_pair hX hτ)

/-- **Lindley decay bound:** on any monotone right-continuous path, backlog
decreases at rate at most `1`, so `backlogM X t - h ≤ backlogM X (t + h)`. -/
theorem backlogM_add_ge_sub {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) {h : ℝ} (hh : 0 ≤ h) :
    backlogM X t - h ≤ backlogM X (t + h) := by
  rw [backlogM_eq_iSup hright, backlogM_eq_iSup hright]
  by_cases hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      X (t + h) - X (t + h - (q : ℚ)) - (q : ℚ))
  · have hci : (⨆ q : {q : ℚ // 0 ≤ q}, X t - X (t - (q : ℚ)) - (q : ℚ))
        ≤ (⨆ q' : {q : ℚ // 0 ≤ q}, X (t + h) - X (t + h - (q' : ℚ)) - (q' : ℚ)) + h := by
      refine ciSup_le fun q => le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (show h + (q : ℚ) < h + (q : ℚ) + ε by linarith only [hε])
      have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
      have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (show (0 : ℝ) ≤ r by linarith only [hh, hq0, hr1])
      have hle := le_ciSup hbdd ⟨r, hr0⟩
      have hm1 : X t ≤ X (t + h) := hmono (by linarith only [hh])
      have hm2 : X (t + h - (r : ℝ)) ≤ X (t - (q : ℚ)) := hmono (by linarith only [hr1])
      dsimp only at hle; linarith only [hle, hm1, hm2, hr2]
    linarith only [hci]
  · have hbddt : ¬ BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
        X t - X (t - (q : ℚ)) - (q : ℚ)) := fun ⟨B, hB⟩ => hbdd ⟨B + (X (t + h) - X t) + 1, by
      rintro _ ⟨r, rfl⟩
      by_cases hr : ((r : ℚ) : ℝ) ≤ h
      · have hm : X t ≤ X (t + h - (r : ℝ)) := hmono (by linarith only [hr])
        have h0 : 0 ≤ B := by simpa using hB ⟨⟨0, le_rfl⟩, rfl⟩
        have hr0 : (0 : ℝ) ≤ (r : ℚ) := by exact_mod_cast r.2
        linarith only [hm, h0, hr0]
      · have hr' : 0 < (r : ℝ) - h := sub_pos.mpr (not_le.mp hr)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (r : ℝ) - h < (r : ℝ) - h + 1 by linarith)
        have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hr'.le.trans hq1.le)
        have hBq := hB ⟨⟨q, hq0⟩, rfl⟩
        have hm : X (t - (q : ℝ)) ≤ X (t + h - (r : ℝ)) := hmono (by linarith only [hq1])
        linarith only [hBq, hm, hq2, hh]⟩
    rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hbddt]; linarith only [hh]

/-! ### Exponential Memorylessness and Compound-Poisson Overshoot -/

private theorem expMeasure_Ioi_zero {γ : ℝ} (hγ : 0 < γ) :
    expMeasure γ (Set.Ioi (0 : ℝ)) = 1 := by
  rw [expMeasure_Ioi hγ le_rfl, mul_zero, Real.exp_zero, ENNReal.ofReal_one]

private theorem expMeasure_Iio_zero {γ : ℝ} (hγ : 0 < γ) : expMeasure γ (Set.Iio 0) = 0 :=
  (expMeasure_subExp hγ (half_pos hγ) (half_lt_self hγ)).nonneg

/-- **Memorylessness of `expMeasure γ`:** for `γ > 0`, `a ≥ 0`, `h ≥ 0`,
`expMeasure γ (Ioi (a + h)) = ENNReal.ofReal (exp (-γ * h)) * expMeasure γ (Ioi a)`. -/
theorem expMeasure_Ioi_add {γ a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    expMeasure γ (Set.Ioi (a + h)) =
      ENNReal.ofReal (Real.exp (-γ * h)) * expMeasure γ (Set.Ioi a) := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi,
    withDensity_apply _ measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self _ h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  by_cases hy : a < y
  · have hy0 : 0 < y := ha.trans_lt hy
    have hyh0 : 0 < y + h := by linarith only [hy0, hh]
    have hyh : a + h < y + h := by linarith only [hy]
    simp only [Set.indicator_of_mem (show y + h ∈ Set.Ioi (a + h) from hyh),
      Set.indicator_of_mem (show y ∈ Set.Ioi a from hy), gammaPDF, gammaPDFReal,
      hyh0.le, hy0.le, ↓reduceIte, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
    rw [show -(γ * (y + h)) = (-γ * h) + -(γ * y) by ring, Real.exp_add]; ring
  · have hnyh : ¬ a + h < y + h := fun hlt => hy (by linarith only [hlt])
    simp only [Set.indicator_of_notMem (show y + h ∉ Set.Ioi (a + h) from hnyh),
      Set.indicator_of_notMem (show y ∉ Set.Ioi a from hy), mul_zero]

private theorem expMeasure_Ioi_ge_mul {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ENNReal.ofReal (Real.exp (-γ * h)) * expMeasure γ (Set.Ioi a)
      ≤ expMeasure γ (Set.Ioi (a + h)) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  by_cases ha : 0 ≤ a
  · exact (expMeasure_Ioi_add ha hh).ge
  · by_cases hah : 0 ≤ a + h
    · rw [expMeasure_Ioi hγ hah]
      exact (mul_le_mul_right prob_le_one _).trans (by
        rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hγ, ha])))
    · have h1 : expMeasure γ (Set.Ioi (a + h)) = 1 :=
        le_antisymm prob_le_one ((expMeasure_Ioi_zero hγ) ▸
          measure_mono fun x hx => lt_trans (not_le.mp hah) hx)
      rw [h1]
      exact (mul_le_mul_right prob_le_one _).trans (by
        rw [mul_one]
        exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hγ, hh])))

private theorem sumLaw_exp_isProb {γ : ℝ} (hγ : 0 < γ) :
    ∀ n : ℕ, IsProbabilityMeasure (sumLaw (expMeasure γ) n)
  | 0 => by simp [sumLaw]; infer_instance
  | n + 1 => by
    have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
    have : IsProbabilityMeasure (sumLaw (expMeasure γ) n) := sumLaw_exp_isProb hγ n
    rw [sumLaw]; infer_instance

private theorem sumLaw_exp_Iio_zero {γ : ℝ} (hγ : 0 < γ) :
    ∀ n : ℕ, sumLaw (expMeasure γ) n (Set.Iio 0) = 0
  | 0 => by simp [sumLaw, Measure.dirac_apply' _ measurableSet_Iio]
  | n + 1 => by
    have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
    have : IsProbabilityMeasure (sumLaw (expMeasure γ) n) := sumLaw_exp_isProb hγ n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    rw [sumLaw, Measure.conv, Measure.map_apply hadd measurableSet_Iio,
      Measure.prod_apply (measurableSet_Iio.preimage hadd)]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (measurableSet_Iio.preimage hadd))).mpr ?_
    have hnn : ∀ᵐ x ∂sumLaw (expMeasure γ) n, 0 ≤ x := by
      rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext x; simp]
      exact sumLaw_exp_Iio_zero hγ n
    filter_upwards [hnn] with x hx
    refine measure_mono_null (fun y hy => ?_) (expMeasure_Iio_zero hγ)
    change x + y < 0 at hy; change y < 0; linarith only [hx, hy]

private theorem pauseLaw_exp_Iio_zero (r : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    pauseLaw r (expMeasure γ) (Set.Iio 0) = 0 := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Iio]
  simp only [smul_apply, smul_eq_mul, sumLaw_exp_Iio_zero hγ, mul_zero, tsum_zero]

/-- **Compound-Poisson exponential overshoot:** for `r ≥ 0`, `γ > 0`, `a ≥ 0`, `h ≥ 0`,
`ofReal (exp (-γ * h)) * pauseLaw r (expMeasure γ) (Ioi a)` is at most
`pauseLaw r (expMeasure γ) (Ioi (a + h))`. -/
theorem pauseLaw_exp_overshoot (r : ℝ≥0) {γ a h : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ENNReal.ofReal (Real.exp (-γ * h)) * pauseLaw r (expMeasure γ) (Set.Ioi a)
      ≤ pauseLaw r (expMeasure γ) (Set.Ioi (a + h)) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi, Measure.sum_apply _ measurableSet_Ioi,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  simp only [smul_apply, smul_eq_mul]
  cases n with
  | zero =>
    have h0 : sumLaw (expMeasure γ) 0 (Set.Ioi a) = 0 := by
      rw [sumLaw, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (not_lt.mpr ha)]
    rw [h0, mul_zero, mul_zero]; exact bot_le
  | succ m =>
    have : IsProbabilityMeasure (sumLaw (expMeasure γ) m) := sumLaw_exp_isProb hγ m
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [sumLaw, Measure.conv, Measure.map_apply hadd measurableSet_Ioi,
      Measure.map_apply hadd measurableSet_Ioi,
      Measure.prod_apply (measurableSet_Ioi.preimage hadd),
      Measure.prod_apply (measurableSet_Ioi.preimage hadd),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hpre : ∀ u : ℝ, Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioi u)
        = Set.Ioi (u - x) := fun u => by ext y; simp [sub_lt_iff_lt_add']
    rw [hpre a, hpre (a + h), show a + h - x = (a - x) + h by ring]
    exact expMeasure_Ioi_ge_mul hγ (a - x) hh

/-! ### Exact Lindley Backlog Overshoot, Occupancy Bounds & Clustering Theorems -/

private def lindleyMax (X : Time → ℝ) (t ε : ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun j : ℕ => X t - X (t - (j : ℝ) * ε) - (j : ℝ) * ε

private theorem lindleyMax_zero (X : Time → ℝ) (t ε : ℝ) : lindleyMax X t ε 0 = 0 := by
  simp [lindleyMax]

private theorem lindleyMax_succ (X : Time → ℝ) (t ε : ℝ) (N : ℕ) :
    lindleyMax X t ε (N + 1) = max 0 (lindleyMax X (t - ε) ε N + (X t - X (t - ε)) - ε) := by
  unfold lindleyMax; apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    cases j with
    | zero => simp
    | succ k =>
      have hk : k ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj))
      have hle := Finset.le_sup'
        (f := fun j : ℕ => X (t - ε) - X (t - ε - (j : ℝ) * ε) - (j : ℝ) * ε) hk
      rw [show t - ((k + 1 : ℕ) : ℝ) * ε = t - ε - (k : ℝ) * ε by push_cast; ring]
      refine le_trans ?_ (le_max_right 0 _); push_cast; linarith only [hle]
  · refine max_le ?_ ?_
    · simpa using Finset.le_sup' (f := fun j : ℕ => X t - X (t - (j : ℝ) * ε) - (j : ℝ) * ε)
        (Finset.mem_range.mpr (Nat.zero_lt_succ (N + 1)))
    · rw [sub_le_iff_le_add, ← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun k hk => ?_
      have hle := Finset.le_sup' (f := fun j : ℕ => X t - X (t - (j : ℝ) * ε) - (j : ℝ) * ε)
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk)))
      rw [show t - ((k + 1 : ℕ) : ℝ) * ε = t - ε - (k : ℝ) * ε by push_cast; ring] at hle
      push_cast at hle; linarith only [hle]

private theorem measurable_range_sup' {α : Type*} [MeasurableSpace α] (f : ℕ → α → ℝ)
    (hf : ∀ k, Measurable (f k)) :
    ∀ N : ℕ, Measurable fun x =>
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => f k x)
  | 0 => by simpa using hf 0
  | N + 1 => by
    have hstep : ∀ x,
        (Finset.range (N + 2)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ (N + 1))⟩
          (fun k => f k x)
        = max (f (N + 1) x) ((Finset.range (N + 1)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => f k x)) := fun x =>
      le_antisymm (Finset.sup'_le _ _ fun k hk => by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hlt
        · exact le_max_left _ _
        · exact (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr hlt)).trans
            (le_max_right _ _))
        (max_le (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
          (Finset.sup'_le _ _ fun k hk => Finset.le_sup' (fun j => f j x)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))))
    simp_rw [hstep]; exact (hf (N + 1)).max (measurable_range_sup' f hf N)

private theorem aemeasurable_lindleyMax {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ}
    {μ : Measure ℝ} {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate μ X P)
    (ε : ℝ) : ∀ (N : ℕ) (t : Time), AEMeasurable (fun ω => lindleyMax (X ω) t ε N) P
  | 0, _ => by simp only [lindleyMax_zero]; exact aemeasurable_const
  | N + 1, t => by
    simp only [lindleyMax_succ]
    exact aemeasurable_const.max (((aemeasurable_lindleyMax hX ε N (t - ε)).add
      ((hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _))).sub aemeasurable_const)

private theorem indepFun_lindleyMax_inc {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ}
    {μ : Measure ℝ} {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate μ X P)
    (t : Time) {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    IndepFun (fun ω => lindleyMax (X ω) (t - ε) ε N) (fun ω => X ω t - X ω (t - ε)) P := by
  have : IsProbabilityMeasure P := hX.prob
  let τ : Fin (N + 2) → ℝ := fun i => t - ((N + 1 - i.val : ℕ) : ℝ) * ε
  have hτ_mono : Monotone τ := fun i j hij => by
    have hcast : ((N + 1 - j.val : ℕ) : ℝ) ≤ ((N + 1 - i.val : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left hij (N + 1)
    dsimp only [τ]; nlinarith only [hε, hcast]
  let Δ : Fin (N + 1) → Ω → ℝ := fun j ω => X ω (τ j.succ) - X ω (τ j.castSucc)
  let Aset : Finset (Fin (N + 1)) := Finset.univ.erase (Fin.last N)
  have hAB := (hX.increments (N + 1) τ hτ_mono).indepFun_finset₀ Aset {Fin.last N}
    (by rw [Finset.disjoint_singleton_right]; exact Finset.notMem_erase _ _)
    (fun _ => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _))
  let extA : (Aset → ℝ) → Fin (N + 1) → ℝ := fun v j => if h : j ∈ Aset then v ⟨j, h⟩ else 0
  have hextA : ∀ j : Fin (N + 1), Measurable fun v : Aset → ℝ => extA v j := fun j => by
    dsimp only [extA]; split_ifs; exact measurable_pi_apply _; exact measurable_const
  let f : ℕ → (Aset → ℝ) → ℝ := fun k v =>
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => N - k ≤ j.val ∧ j.val < N), extA v j)
      - (k : ℝ) * ε
  let φ : (Aset → ℝ) → ℝ := fun v =>
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => f k v)
  let lastMem : ({Fin.last N} : Finset (Fin (N + 1))) := ⟨Fin.last N, Finset.mem_singleton_self _⟩
  let ψ : (({Fin.last N} : Finset (Fin (N + 1))) → ℝ) → ℝ := fun v => v lastMem
  have hφ : Measurable φ := measurable_range_sup' f
    (fun k => (Finset.measurable_sum _ fun j _ => hextA j).sub measurable_const) N
  have hcomp := hAB.comp hφ (measurable_pi_apply lastMem)
  have htel : ∀ (ω : Ω) (k : ℕ), k ≤ N →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => N - k ≤ j.val ∧ j.val < N),
          extA (fun j : Aset => Δ j ω) j)
        = X ω (t - ε) - X ω (t - ε - (k : ℝ) * ε) := by
    intro ω k; induction k with
    | zero =>
      intro _
      have hempty : Finset.univ.filter
          (fun j : Fin (N + 1) => N - 0 ≤ j.val ∧ j.val < N) = ∅ := by ext j; simp
      rw [hempty, Finset.sum_empty]; simp
    | succ k ih =>
      intro hk
      let j0 : Fin (N + 1) := ⟨N - (k + 1), by omega⟩
      have hj0A : j0 ∈ Aset := Finset.mem_erase.mpr
        ⟨fun h => by have := congrArg Fin.val h; simp [j0] at this; omega, Finset.mem_univ _⟩
      have hfilt : Finset.univ.filter (fun j : Fin (N + 1) => N - (k + 1) ≤ j.val ∧ j.val < N) =
          insert j0 (Finset.univ.filter (fun j : Fin (N + 1) => N - k ≤ j.val ∧ j.val < N)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j0]; omega
      have hnotmem : j0 ∉ Finset.univ.filter
          (fun j : Fin (N + 1) => N - k ≤ j.val ∧ j.val < N) := by simp [j0]; omega
      rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hk)]
      simp only [extA, hj0A, ↓reduceDIte, Δ, τ, Fin.val_succ, Fin.val_castSucc, j0]
      rw [show N + 1 - (N - (k + 1) + 1) = k + 1 by omega,
        show N + 1 - (N - (k + 1)) = k + 2 by omega,
        show t - ((k + 1 : ℕ) : ℝ) * ε = t - ε - (k : ℝ) * ε by push_cast; ring,
        show t - ((k + 2 : ℕ) : ℝ) * ε = t - ε - ((k + 1 : ℕ) : ℝ) * ε by push_cast; ring]
      ring
  have heq1 : (φ ∘ fun ω (j : Aset) => Δ j ω) = fun ω => lindleyMax (X ω) (t - ε) ε N := by
    funext ω; simp only [Function.comp_apply, φ, f, lindleyMax]
    exact Finset.sup'_congr _ rfl fun k hk => by
      rw [htel ω k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have heq2 : (ψ ∘ fun ω (j : ({Fin.last N} : Finset (Fin (N + 1)))) => Δ j ω)
      = fun ω => X ω t - X ω (t - ε) := by
    funext ω; simp only [Function.comp_apply, ψ, lastMem, Δ, τ, Fin.val_succ, Fin.val_castSucc,
      Fin.val_last]
    rw [show N + 1 - (N + 1) = 0 by omega, show N + 1 - N = 1 by omega]; simp
  rwa [heq1, heq2] at hcomp

private theorem lindleyMax_overshoot {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hγ : 0 < γ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (N : ℕ) (t x h : ℝ), 0 ≤ x → 0 ≤ h →
      ENNReal.ofReal (Real.exp (-γ * h)) * P {ω | x < lindleyMax (X ω) t ε N}
        ≤ P {ω | x + h < lindleyMax (X ω) t ε N}
  | 0, t, x, h, hx, _ => by
    have hempty : {ω : Ω | x < lindleyMax (X ω) t ε 0} = ∅ := by
      ext ω; simp [lindleyMax_zero, not_lt.mpr hx]
    rw [hempty, measure_empty, mul_zero]; exact bot_le
  | N + 1, t, x, h, hx, hh => by
    have : IsProbabilityMeasure P := hX.prob
    have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
    let W : Ω → ℝ := fun ω => lindleyMax (X ω) (t - ε) ε N
    let Δ : Ω → ℝ := fun ω => X ω t - X ω (t - ε)
    have hW_aem : AEMeasurable W P := aemeasurable_lindleyMax hX ε N (t - ε)
    have hΔ_law : HasLaw Δ (pauseLaw (Real.toNNReal (rate * ε)) (expMeasure γ)) P := by
      have h1 := hX.law (t - ε) t (by linarith only [hε])
      rwa [show t - (t - ε) = ε by ring] at h1
    set ν := pauseLaw (Real.toNNReal (rate * ε)) (expMeasure γ)
    have hmap : P.map (fun ω => (W ω, Δ ω)) = (P.map W).prod ν := by
      rw [← hΔ_law.map_eq]
      exact (indepFun_iff_map_prod_eq_prod_map_map hW_aem hΔ_law.aemeasurable).mp
        (indepFun_lindleyMax_inc hX t hε N)
    have hsplit : ∀ y : ℝ, 0 ≤ y →
        P {ω | y < lindleyMax (X ω) t ε (N + 1)} =
          P {ω | y + ε < W ω} * ν {0}
            + ∫⁻ w, ν (Set.Ioi (max 0 (y + ε - w))) ∂(P.map W) := fun y hy => by
      have hset : {ω : Ω | y < lindleyMax (X ω) t ε (N + 1)} =
          (fun ω => (W ω, Δ ω)) ⁻¹' {p : ℝ × ℝ | y + ε < p.1 + p.2} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, lindleyMax_succ, W, Δ, lt_max_iff]
        exact ⟨fun h1 => h1.elim (fun h0 => absurd h0 (not_lt.mpr hy))
            (fun h1 => by linarith only [h1]), fun h1 => Or.inr (by linarith only [h1])⟩
      have hmeasS : MeasurableSet {p : ℝ × ℝ | y + ε < p.1 + p.2} :=
        measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
      rw [hset, ← Measure.map_apply_of_aemeasurable (hW_aem.prodMk hΔ_law.aemeasurable) hmeasS,
        hmap]
      let S0 : Set (ℝ × ℝ) := Set.Ioi (y + ε) ×ˢ ({0} : Set ℝ)
      let Spos : Set (ℝ × ℝ) := {p : ℝ × ℝ | y + ε < p.1 + p.2 ∧ 0 < p.2}
      have hmeasPos : MeasurableSet Spos :=
        hmeasS.inter (measurableSet_lt measurable_const measurable_snd)
      have hdisj : Disjoint S0 Spos := Set.disjoint_left.mpr fun p hp0 hppos => by
        have h1 : p.2 = 0 := hp0.2; have h2 : 0 < p.2 := hppos.2; linarith only [h1, h2]
      have hnull : ((P.map W).prod ν) ({p : ℝ × ℝ | y + ε < p.1 + p.2} \ (S0 ∪ Spos)) = 0 := by
        have hzero : ((P.map W).prod ν) (Set.univ ×ˢ Set.Iio (0 : ℝ)) = 0 := by
          rw [Measure.prod_prod, pauseLaw_exp_Iio_zero _ hγ, mul_zero]
        refine measure_mono_null ?_ hzero
        intro p hp
        refine ⟨Set.mem_univ _, ?_⟩
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h0 | hpos
        · refine hp.2 (Or.inl ⟨?_, h0.symm⟩)
          have h1 : y + ε < p.1 + p.2 := hp.1
          change y + ε < p.1; linarith only [h1, h0]
        · exact hp.2 (Or.inr ⟨hp.1, hpos⟩)
      have hsub : S0 ∪ Spos ⊆ {p : ℝ × ℝ | y + ε < p.1 + p.2} := by
        rintro p (⟨h1, h2⟩ | ⟨h1, _⟩)
        · change y + ε < p.1 at h1; change p.2 = 0 at h2; change y + ε < p.1 + p.2
          linarith only [h1, h2]
        · exact h1
      have hunion : ((P.map W).prod ν) {p : ℝ × ℝ | y + ε < p.1 + p.2}
          = ((P.map W).prod ν) (S0 ∪ Spos) :=
        le_antisymm ((measure_mono (Set.union_sdiff_cancel hsub).ge).trans
          ((measure_union_le _ _).trans (by rw [hnull, add_zero]))) (measure_mono hsub)
      rw [hunion, measure_union hdisj hmeasPos, Measure.prod_prod,
        Measure.map_apply_of_aemeasurable hW_aem measurableSet_Ioi, Measure.prod_apply hmeasPos]
      congr 1; refine lintegral_congr fun w => ?_; congr 1; ext d
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, Spos, max_lt_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by linarith only [h1]⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith only [h2], h1⟩⟩
    rw [hsplit x hx, hsplit (x + h) (add_nonneg hx hh), mul_add, ← mul_assoc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hih := lindleyMax_overshoot hX hγ hε N (t - ε) (x + ε) h (add_nonneg hx hε) hh
    rw [show x + ε + h = x + h + ε by ring] at hih
    refine add_le_add (mul_le_mul_left hih _) (lintegral_mono fun w => ?_)
    have hmax : max 0 (x + h + ε - w) ≤ max 0 (x + ε - w) + h :=
      max_le (add_nonneg (le_max_left _ _) hh) (by linarith only [le_max_right (0 : ℝ) (x + ε - w)])
    exact (pauseLaw_exp_overshoot _ hγ (le_max_left 0 (x + ε - w)) hh).trans
      (measure_mono fun d hd => lt_of_le_of_lt hmax hd)

private theorem tame_bddAbove {X : Time → ℝ} (hmono : Monotone X) (htame : Tame X) (t : Time) :
    BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} => X t - X (t - (q : ℚ)) - (q : ℚ)) := by
  obtain ⟨B, hB⟩ := htame
  refine ⟨max (X t - X 0) ((X t - X 0) + (B : ℝ) + 1 - t), ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
  by_cases hsign : 0 ≤ t - (q : ℚ)
  · exact (show X t - X (t - (q : ℚ)) - (q : ℚ) ≤ X t - X 0 by
      linarith only [hmono hsign, hq0]).trans (le_max_left _ _)
  · let n : ℕ := ⌈((q : ℚ) : ℝ) - t⌉₊
    have hm : X (-(n : ℝ)) ≤ X (t - (q : ℚ)) :=
      hmono (by linarith only [Nat.le_ceil (((q : ℚ) : ℝ) - t)])
    have hlt : (n : ℝ) < ((q : ℚ) : ℝ) - t + 1 :=
      Nat.ceil_lt_add_one (by linarith only [not_le.mp hsign])
    exact (show X t - X (t - (q : ℚ)) - (q : ℚ) ≤ (X t - X 0) + (B : ℝ) + 1 - t by
      linarith only [hm, hB n, hlt]).trans (le_max_right _ _)

private theorem ae_tame_exp {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hγ : 0 < γ) (hrate : rate < γ) : ∀ᵐ ω ∂P, Tame (X ω) := by
  let θ : ℝ := (γ - rate) / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith only [hrate]
  have hθγ : θ < γ := by dsimp only [θ]; linarith only [hX.rate_nonneg, hγ]
  have hstab : rate * (γ / (γ - θ) - 1) < θ := by
    have hden : 0 < γ - θ := sub_pos.mpr hθγ
    have hden2 : γ - θ = (γ + rate) / 2 := by dsimp only [θ]; ring
    rw [show γ / (γ - θ) - 1 = θ / (γ - θ) by rw [div_sub_one hden.ne']; ring,
      mul_div_assoc', div_lt_iff₀ hden]; nlinarith only [hθ0, hrate, hden2]
  exact ae_tame_of_subExp hX (expMeasure_subExp hγ hθ0 hθγ) hstab

private theorem backlogM_gt_iff_exists_lindleyMax {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : Tame X) (t y : ℝ) :
    y < backlogM X t ↔ ∃ k : ℕ, y < lindleyMax X t ((2 : ℝ)⁻¹ ^ k) (k * 2 ^ k) := by
  have hbdd := tame_bddAbove hmono htame t
  rw [backlogM_eq_iSup hright]
  constructor
  · intro hy
    obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hy
    obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hq) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let k : ℕ := max k₁ (⌈((q : ℚ) : ℝ) + 1⌉₊)
    have hk_pow : (2 : ℝ)⁻¹ ^ k < (X t - X (t - (q : ℚ)) - (q : ℚ)) - y :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans_lt hk₁
    have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
    have hqk : ((q : ℚ) : ℝ) + 1 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let j : ℕ := ⌈((q : ℚ) : ℝ) * (2 : ℝ) ^ k⌉₊
    have hj_lt : (j : ℝ) < ((q : ℚ) : ℝ) * (2 : ℝ) ^ k + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hq0 h2pos.le)
    have hj_mem : j ∈ Finset.range (k * 2 ^ k + 1) := by
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hle : (j : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k := by nlinarith only [hj_lt, hqk, h2pos, h2ge]
      exact_mod_cast hle
    have hje_ge : ((q : ℚ) : ℝ) ≤ (j : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2pos]; exact Nat.le_ceil _
    have hje_lt : (j : ℝ) * (2 : ℝ)⁻¹ ^ k < ((q : ℚ) : ℝ) + (2 : ℝ)⁻¹ ^ k := by
      rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ h2pos, add_mul, inv_mul_cancel₀ h2pos.ne']
      linarith only [hj_lt]
    have hm : X (t - (j : ℝ) * (2 : ℝ)⁻¹ ^ k) ≤ X (t - (q : ℚ)) := hmono (by linarith only [hje_ge])
    refine ⟨k, lt_of_lt_of_le (b := X t - X (t - (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
        - (j : ℝ) * (2 : ℝ)⁻¹ ^ k) (by linarith only [hk_pow, hje_lt, hm]) ?_⟩
    exact Finset.le_sup' (f := fun j' : ℕ => X t - X (t - (j' : ℝ) * (2 : ℝ)⁻¹ ^ k)
      - (j' : ℝ) * (2 : ℝ)⁻¹ ^ k) hj_mem
  · rintro ⟨k, hk⟩
    refine lt_of_lt_of_le hk (Finset.sup'_le _ _ fun j _ => ?_)
    let q : ℚ := (j : ℚ) / (2 : ℚ) ^ k
    have hqR : ((q : ℚ) : ℝ) = (j : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      dsimp only [q]; push_cast; rw [div_eq_mul_inv, inv_pow]
    simpa only [hqR] using le_ciSup hbdd ⟨q, by positivity⟩

private theorem nullMeasurableSet_backlogM_gt {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hγ : 0 < γ) (hrate : rate < γ) (t y : ℝ) :
    NullMeasurableSet {ω | y < backlogM (X ω) t} P := by
  have hae : ({ω | y < backlogM (X ω) t} : Set Ω)
      =ᵐ[P] ⋃ k : ℕ, {ω | y < lindleyMax (X ω) t ((2 : ℝ)⁻¹ ^ k) (k * 2 ^ k)} := by
    filter_upwards [ae_tame_exp hX hγ hrate] with ω htame
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using
      backlogM_gt_iff_exists_lindleyMax (hX.monotone ω) (hX.rightContinuous ω) htame t y
  refine (NullMeasurableSet.iUnion fun k => ?_).congr hae.symm
  exact (aemeasurable_lindleyMax hX ((2 : ℝ)⁻¹ ^ k) (k * 2 ^ k) t).nullMeasurable measurableSet_Ioi

/-- **Exact Lindley backlog exponential overshoot (`measure_backlogM_gt_add_ge_exp_mul`):**
for any stable compound-Poisson storm process `EpisodeProcess rate (expMeasure γ) X P`
(`0 ≤ rate < γ`), every `t : Time`, and all `x ≥ 0, h ≥ 0`,
`ofReal (exp (-γ * h)) * P {ω | x < backlogM (X ω) t} ≤ P {ω | x + h < backlogM (X ω) t}`. -/
theorem measure_backlogM_gt_add_ge_exp_mul {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hγ : 0 < γ) (hrate : rate < γ) (t : Time) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    ENNReal.ofReal (Real.exp (-γ * h)) * P {ω | x < backlogM (X ω) t}
      ≤ P {ω | x + h < backlogM (X ω) t} := by
  let εk : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k
  let Nk : ℕ → ℕ := fun k => k * 2 ^ k
  let Mk : ℕ → Ω → ℝ := fun k ω => lindleyMax (X ω) t (εk k) (Nk k)
  have hMk_mono : ∀ ω, Monotone fun k => Mk k ω := fun ω => monotone_nat_of_le_succ fun k => by
    refine Finset.sup'_le _ _ fun j hj => ?_
    have hjle : j ≤ k * 2 ^ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj2 : 2 * j ∈ Finset.range (Nk (k + 1) + 1) := by
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      dsimp only [Nk]; rw [pow_succ']
      calc 2 * j ≤ 2 * (k * 2 ^ k) := Nat.mul_le_mul_left 2 hjle
        _ = k * (2 * 2 ^ k) := by ring
        _ ≤ (k + 1) * (2 * 2 ^ k) := Nat.mul_le_mul_right _ (Nat.le_succ k)
    have hle := Finset.le_sup'
      (f := fun j' : ℕ => X ω t - X ω (t - (j' : ℝ) * εk (k + 1)) - (j' : ℝ) * εk (k + 1)) hj2
    have hprod : ((2 * j : ℕ) : ℝ) * εk (k + 1) = (j : ℝ) * εk k := by
      dsimp only [εk]; push_cast; rw [pow_succ']; ring
    rwa [hprod] at hle
  have hunion : ∀ y : ℝ, P {ω | y < backlogM (X ω) t} = ⨆ k : ℕ, P {ω | y < Mk k ω} := fun y => by
    have hae : ({ω | y < backlogM (X ω) t} : Set Ω) =ᵐ[P] ⋃ k : ℕ, {ω | y < Mk k ω} := by
      filter_upwards [ae_tame_exp hX hγ hrate] with ω htame
      simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, Mk, εk, Nk] using
        backlogM_gt_iff_exists_lindleyMax (hX.monotone ω) (hX.rightContinuous ω) htame t y
    rw [measure_congr hae]
    exact Monotone.measure_iUnion fun i j hij ω hω => lt_of_lt_of_le hω (hMk_mono ω hij)
  rw [hunion x, hunion (x + h), ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  exact (lindleyMax_overshoot hX hγ (by positivity) (Nk k) t x h hx hh).trans
    (le_iSup (fun j => P {ω | x + h < Mk j ω}) k)

/-- **Zero-rate calm reduction (`storm_occupancy_zero`):** when the storm arrival
rate is `0`, storm occupancy vanishes identically: `P {ω | inStorm (X ω) t} = 0`. -/
theorem storm_occupancy_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess 0 μ X P) (t : Time) :
    P {ω | inStorm (X ω) t} = 0 := by
  have hzero_q : ∀ q : {q : ℚ // 0 ≤ q}, ∀ᵐ ω ∂P, X ω t - X ω (t - (q : ℚ)) = 0 := fun q => by
    have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
    have hlaw := hX.law (t - (q : ℚ)) t (by linarith only [hq0])
    have hr0 : Real.toNNReal (0 * (t - (t - ((q : ℚ) : ℝ)))) = 0 := by simp
    rw [hr0, pauseLaw_zero] at hlaw
    rw [ae_iff, show {ω | ¬ X ω t - X ω (t - (q : ℚ)) = 0}
        = (fun ω => X ω t - X ω (t - (q : ℚ))) ⁻¹' ({0}ᶜ) from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl,
      hlaw.map_eq, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
    simp
  have hae : ∀ᵐ ω ∂P, ¬ inStorm (X ω) t := by
    filter_upwards [ae_all_iff.mpr hzero_q] with ω hω
    unfold inStorm; rw [backlogM_eq_iSup (hX.rightContinuous ω), not_lt]
    refine ciSup_le fun q => ?_
    have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
    rw [hω q]; linarith only [hq0]
  rw [show {ω | inStorm (X ω) t} = {ω | ¬ ¬ inStorm (X ω) t} by ext ω; simp]
  exact ae_iff.mp hae

private theorem storm_occupancy_lower {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (t : Time) :
    ENNReal.ofReal (rate * Real.exp (-(rate + γ))) ≤ P {ω | inStorm (X ω) t} := by
  have hγ : 0 < γ := hrate0.trans hrateγ
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hlaw1 : HasLaw (fun ω => X ω t - X ω (t - 1))
      (pauseLaw (Real.toNNReal rate) (expMeasure γ)) P := by
    have h := hX.law (t - 1) t (by linarith); rwa [show t - (t - 1) = 1 by ring, mul_one] at h
  have hsub : ({ω | (1 : ℝ) < X ω t - X ω (t - 1)} : Set Ω) ≤ᵐ[P] {ω | inStorm (X ω) t} := by
    filter_upwards [ae_tame_exp hX hγ hrateγ] with ω htame hinc
    unfold inStorm; rw [backlogM_eq_iSup (hX.rightContinuous ω)]
    have hle := le_ciSup (tame_bddAbove (hX.monotone ω) htame t) ⟨1, zero_le_one⟩
    simp only [Rat.cast_one] at hle; linarith only [hinc, hle]
  refine le_trans ?_ (measure_mono_ae hsub)
  rw [show {ω | (1 : ℝ) < X ω t - X ω (t - 1)} = (fun ω => X ω t - X ω (t - 1)) ⁻¹' Set.Ioi 1
      from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw1.aemeasurable measurableSet_Ioi, hlaw1.map_eq,
    pauseLaw, Measure.sum_apply _ measurableSet_Ioi]
  refine le_trans ?_ (le_tsum _ 1)
  rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw, sumLaw, Measure.dirac_zero_conv,
    expMeasure_Ioi hγ zero_le_one, Real.coe_toNNReal rate hrate0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
  rw [show -(rate + γ) = -rate + -γ by ring, Real.exp_add]; ring_nf; exact le_rfl

private theorem storm_occupancy_upper {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (t : Time) :
    P {ω | inStorm (X ω) t} ≤ ENNReal.ofReal (1 - Real.exp (-rate) + Real.exp (-γ)) := by
  have : IsProbabilityMeasure P := hX.prob
  have hγ : 0 < γ := hrate0.trans hrateγ
  have hlaw1 : HasLaw (fun ω => X ω t - X ω (t - 1))
      (pauseLaw (Real.toNNReal rate) (expMeasure γ)) P := by
    have h := hX.law (t - 1) t (by linarith); rwa [show t - (t - 1) = 1 by ring, mul_one] at h
  let E1 : Set Ω := {ω | backlogM (X ω) (t - 1) ≤ 1}
  let E2 : Set Ω := {ω | X ω t - X ω (t - 1) = 0}
  have hE1_eq : E1 = {ω | (1 : ℝ) < backlogM (X ω) (t - 1)}ᶜ := by ext ω; simp [E1]
  have hsub : ({ω | inStorm (X ω) t} : Set Ω) ≤ᵐ[P] (E1 ∩ E2)ᶜ := by
    filter_upwards [ae_tame_exp hX hγ hrateγ] with ω htame hst ⟨h1, h2⟩
    unfold inStorm at hst; rw [backlogM_eq_iSup (hX.rightContinuous ω)] at hst
    refine not_le.mpr hst (ciSup_le fun q => ?_)
    by_cases hq1 : ((q : ℚ) : ℝ) ≤ 1
    · have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
      change X ω t - X ω (t - 1) = 0 at h2
      linarith only [hX.monotone ω (show t - 1 ≤ t - (q : ℚ) by linarith only [hq1]), hq0, h2]
    · have hq1' : (0 : ℚ) ≤ (q : ℚ) - 1 := by
        exact_mod_cast (show (0 : ℝ) ≤ (q : ℚ) - 1 by linarith only [not_le.mp hq1])
      have hle := le_ciSup (tame_bddAbove (hX.monotone ω) htame (t - 1)) ⟨(q : ℚ) - 1, hq1'⟩
      rw [← backlogM_eq_iSup (hX.rightContinuous ω),
        show t - 1 - (((q : ℚ) - 1 : ℚ) : ℝ) = t - (q : ℚ) by push_cast; ring] at hle
      change backlogM (X ω) (t - 1) ≤ 1 at h1; change X ω t - X ω (t - 1) = 0 at h2
      push_cast at hle; linarith only [hle, h1, h2]
  have hind : IndepFun (fun ω => backlogM (X ω) (t - 1)) (fun ω => X ω t - X ω (t - 1)) P := by
    have h := indepFun_backlogM_increment hX (t - 1) zero_le_one
    rwa [show t - 1 + 1 = t by ring] at h
  have hE1_lo : ENNReal.ofReal (1 - Real.exp (-(γ - rate))) ≤ P E1 := by
    have hsub_exp : SubExpLaw (expMeasure γ) (γ - rate) (γ / rate) := by
      have h := expMeasure_subExp hγ (sub_pos.mpr hrateγ) (by linarith only [hrate0])
      rwa [show γ - (γ - rate) = rate by ring] at h
    have htail := measure_backlogM_gt_le_of_subExp hX hsub_exp
      (by rw [mul_sub, mul_div_cancel₀ _ hrate0.ne', mul_one]) (t - 1) zero_le_one
    rw [mul_one] at htail
    rw [hE1_eq, prob_compl_eq_one_sub₀ (nullMeasurableSet_backlogM_gt hX hγ hrateγ (t - 1) 1),
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left htail 1
  have hE2_lo : ENNReal.ofReal (Real.exp (-rate)) ≤ P E2 := by
    rw [show E2 = (fun ω => X ω t - X ω (t - 1)) ⁻¹' ({0} : Set ℝ) from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw1.aemeasurable (measurableSet_singleton 0),
      hlaw1.map_eq, pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum _ 0)
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, mul_one,
      Real.coe_toNNReal rate hrate0.le]; simp
  have hE12 : P (E1 ∩ E2) = P E1 * P E2 :=
    hind.measure_inter_preimage_eq_mul (Set.Iic (1 : ℝ)) ({0} : Set ℝ)
      measurableSet_Iic (measurableSet_singleton 0)
  have hprod_lo : ENNReal.ofReal (Real.exp (-rate) - Real.exp (-γ)) ≤ P (E1 ∩ E2) := by
    rw [hE12]; refine le_trans ?_ (mul_le_mul' hE1_lo hE2_lo)
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hrateγ])))]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : Real.exp (-(γ - rate)) * Real.exp (-rate) = Real.exp (-γ) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith only [heq]
  have hnm : NullMeasurableSet (E1 ∩ E2) P :=
    (hE1_eq ▸ (nullMeasurableSet_backlogM_gt hX hγ hrateγ (t - 1) 1).compl).inter
      (hlaw1.aemeasurable.nullMeasurable (measurableSet_singleton 0))
  calc P {ω | inStorm (X ω) t}
      ≤ P ((E1 ∩ E2)ᶜ) := measure_mono_ae hsub
    _ = 1 - P (E1 ∩ E2) := prob_compl_eq_one_sub₀ hnm
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-rate) - Real.exp (-γ)) := tsub_le_tsub_left hprod_lo 1
    _ = ENNReal.ofReal (1 - Real.exp (-rate) + Real.exp (-γ)) := by
        rw [show 1 - Real.exp (-rate) + Real.exp (-γ) = 1 - (Real.exp (-rate) - Real.exp (-γ))
            by ring,
          ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hrateγ]))),
          ENNReal.ofReal_one]

/-- **Non-trivial storm occupancy bounds (`storm_occupancy_bounds`):**
for `0 < rate < γ` and every `t`,
`ofReal (rate * exp (-(rate + γ))) ≤ P(inStorm t) ≤ ofReal (1 - exp (-rate) + exp (-γ))`,
and hence `0 < P(inStorm t) < 1`. -/
theorem storm_occupancy_bounds {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (t : Time) :
    ENNReal.ofReal (rate * Real.exp (-(rate + γ))) ≤ P {ω | inStorm (X ω) t}
      ∧ P {ω | inStorm (X ω) t} ≤ ENNReal.ofReal (1 - Real.exp (-rate) + Real.exp (-γ))
      ∧ 0 < P {ω | inStorm (X ω) t} ∧ P {ω | inStorm (X ω) t} < 1 := by
  have hlo := storm_occupancy_lower hX hrate0 hrateγ t
  have hhi := storm_occupancy_upper hX hrate0 hrateγ t
  exact ⟨hlo, hhi,
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hrate0 (Real.exp_pos _))) hlo,
    lt_of_le_of_lt hhi (ENNReal.ofReal_lt_one.mpr
      (by linarith only [Real.exp_lt_exp.mpr (show -γ < -rate by linarith only [hrateγ])]))⟩

/-- **Strict positive temporal autocorrelation (`storm_positive_autocorrelation`):**
whenever `P(inStorm (t + h)) < ofReal (exp (-γ * h))`, storm occupancy is
strictly positively autocorrelated at lag `h ≥ 0`. -/
theorem storm_positive_autocorrelation {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (t : Time) {h : ℝ} (hh : 0 ≤ h)
    (hgap : P {ω | inStorm (X ω) (t + h)} < ENNReal.ofReal (Real.exp (-γ * h))) :
    P {ω | inStorm (X ω) t} * P {ω | inStorm (X ω) (t + h)}
      < P {ω | inStorm (X ω) t ∧ inStorm (X ω) (t + h)} := by
  have : IsProbabilityMeasure P := hX.prob
  have hγ : 0 < γ := hrate0.trans hrateγ
  have hpos : 0 < P {ω | inStorm (X ω) t} := (storm_occupancy_bounds hX hrate0 hrateγ t).2.2.1
  have hsub : {ω | h < backlogM (X ω) t} ⊆ {ω | inStorm (X ω) t ∧ inStorm (X ω) (t + h)} := by
    intro ω hω; change h < backlogM (X ω) t at hω
    have hdec := backlogM_add_ge_sub (hX.monotone ω) (hX.rightContinuous ω) t hh
    exact ⟨lt_of_le_of_lt hh hω, by unfold inStorm; linarith only [hω, hdec]⟩
  calc P {ω | inStorm (X ω) t} * P {ω | inStorm (X ω) (t + h)}
      = P {ω | inStorm (X ω) (t + h)} * P {ω | inStorm (X ω) t} := mul_comm _ _
    _ < ENNReal.ofReal (Real.exp (-γ * h)) * P {ω | inStorm (X ω) t} :=
        ENNReal.mul_lt_mul_left hpos.ne' (measure_ne_top _ _) hgap
    _ ≤ P {ω | h < backlogM (X ω) t} := by
        simpa only [zero_add, inStorm] using
          measure_backlogM_gt_add_ge_exp_mul hX hγ hrateγ t le_rfl hh
    _ ≤ P {ω | inStorm (X ω) t ∧ inStorm (X ω) (t + h)} := measure_mono hsub

/-- **Explicit-lag positive storm autocorrelation:** any lag `h ≥ 0` with
`1 - exp (-rate) + exp (-γ) < exp (-γ * h)` yields strict positive temporal
autocorrelation. -/
theorem storm_positive_autocorrelation_of_lag_lt {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (t : Time) {h : ℝ} (hh : 0 ≤ h)
    (hlag : 1 - Real.exp (-rate) + Real.exp (-γ) < Real.exp (-γ * h)) :
    P {ω | inStorm (X ω) t} * P {ω | inStorm (X ω) (t + h)}
      < P {ω | inStorm (X ω) t ∧ inStorm (X ω) (t + h)} :=
  storm_positive_autocorrelation hX hrate0 hrateγ t hh
    (lt_of_le_of_lt (storm_occupancy_bounds hX hrate0 hrateγ (t + h)).2.1
      ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlag))

/-- **Unconditional positive temporal autocorrelation on an explicit lag window:**
for every `0 < rate < γ` and `t`, there exists `h₀ > 0` such that every
`h ∈ [0, h₀]` satisfies `P(inStorm t) * P(inStorm (t + h)) < P(inStorm t ∧ inStorm (t + h))`. -/
theorem storm_positive_autocorrelation_exists {Ω : Type*} [MeasurableSpace Ω] {rate γ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (t : Time) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
      P {ω | inStorm (X ω) t} * P {ω | inStorm (X ω) (t + h)}
        < P {ω | inStorm (X ω) t ∧ inStorm (X ω) (t + h)} := by
  have hγ : 0 < γ := hrate0.trans hrateγ
  let p_hi : ℝ := 1 - Real.exp (-rate) + Real.exp (-γ)
  have hp_pos : 0 < p_hi := by
    have h1 : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hrate0])
    dsimp only [p_hi]; linarith only [h1, Real.exp_pos (-γ)]
  have hp_lt1 : p_hi < 1 := by
    have hlt := Real.exp_lt_exp.mpr (show -γ < -rate by linarith only [hrateγ])
    dsimp only [p_hi]; linarith only [hlt]
  have hlog_neg : Real.log p_hi < 0 := Real.log_neg hp_pos hp_lt1
  refine ⟨-Real.log p_hi / (2 * γ), div_pos (neg_pos.mpr hlog_neg) (by positivity), ?_⟩
  intro h hh hle
  apply storm_positive_autocorrelation_of_lag_lt hX hrate0 hrateγ t hh
  have hγh : γ * h ≤ -Real.log p_hi / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hle hγ.le
    rwa [show γ * (-Real.log p_hi / (2 * γ)) = -Real.log p_hi / 2 by field_simp [hγ.ne']] at h1
  rw [show 1 - Real.exp (-rate) + Real.exp (-γ) = Real.exp (Real.log p_hi) from
    (Real.exp_log hp_pos).symm]
  exact Real.exp_lt_exp.mpr (by linarith only [hγh, hlog_neg])

/-- **Shared-medium cross-link positive correlation (`shared_medium_positive_correlation`):**
two links with positive gains `c₁, c₂ > 0` sharing storm path `X` satisfy
`P(0 < stormDelay c₁ X t) * P(0 < stormDelay c₂ X t) < P(both > 0)`. -/
theorem shared_medium_positive_correlation {Ω : Type*} [MeasurableSpace Ω] {rate γ c₁ c₂ : ℝ}
    {X : Ω → Time → ℝ} {P : Measure Ω} (hX : EpisodeProcess rate (expMeasure γ) X P)
    (hrate0 : 0 < rate) (hrateγ : rate < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (t : Time) :
    P {ω | 0 < stormDelay c₁ (X ω) t} * P {ω | 0 < stormDelay c₂ (X ω) t}
      < P {ω | 0 < stormDelay c₁ (X ω) t ∧ 0 < stormDelay c₂ (X ω) t} := by
  have heq1 : {ω | 0 < stormDelay c₁ (X ω) t} = {ω | inStorm (X ω) t} := by
    ext ω; exact mul_pos_iff_of_pos_left hc₁
  have heq2 : {ω | 0 < stormDelay c₂ (X ω) t} = {ω | inStorm (X ω) t} := by
    ext ω; exact mul_pos_iff_of_pos_left hc₂
  have heq12 : {ω | 0 < stormDelay c₁ (X ω) t ∧ 0 < stormDelay c₂ (X ω) t}
      = {ω | inStorm (X ω) t} := by
    ext ω; simp only [Set.mem_ofPred_eq, stormDelay, mul_pos_iff_of_pos_left hc₁,
      mul_pos_iff_of_pos_left hc₂, and_self]; rfl
  rw [heq1, heq2, heq12]
  have ⟨_, _, hpos, hlt1⟩ := storm_occupancy_bounds hX hrate0 hrateγ t
  calc P {ω | inStorm (X ω) t} * P {ω | inStorm (X ω) t}
      < 1 * P {ω | inStorm (X ω) t} := ENNReal.mul_lt_mul_left hpos.ne' hlt1.ne_top hlt1
    _ = P {ω | inStorm (X ω) t} := one_mul _

end StormProcess

/-! ## Section 2 — Storms on the shared channel of `StreamingWorld` -/

section SharedChannel

variable {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
  {P : Measure Ω}

/-- **One long episode makes a backlog** (`measure_lt_backlogM_ge`): the probability of a backlog
above `h` is at least that of exactly one onset within the last `s`, `e^(-rate s) rate s`, times
that of a length above `s + h`. -/
theorem measure_lt_backlogM_ge [SFinite μ] (hX : EpisodeProcess rate μ X P)
    (htame : ∀ᵐ ω ∂P, Tame (X ω)) (t : Time) {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    ENNReal.ofReal (Real.exp (-(rate * s)) * (rate * s)) * μ (Set.Ioi (s + h))
      ≤ P {ω | h < backlogM (X ω) t} := by
  have hlaw := hX.law (t - s) t (by linarith)
  rw [show t - (t - s) = s by ring] at hlaw
  have hsub : ({ω | s + h < X ω t - X ω (t - s)} : Set Ω) ≤ᵐ[P] {ω | h < backlogM (X ω) t} := by
    filter_upwards [htame] with ω hω hinc
    have hlub := GenerativeWorld.isBacklog_backlog hω (hX.monotone ω) t
    have hle := hlub.1 ⟨t - s, by linarith, rfl⟩
    rw [← backlogM_eq (hX.monotone ω) (hX.rightContinuous ω) hlub] at hle
    have hinc' : s + h < X ω t - X ω (t - s) := hinc
    exact lt_of_lt_of_le (by linarith) hle
  refine le_trans ?_ (measure_mono_ae hsub)
  rw [show {ω | s + h < X ω t - X ω (t - s)}
      = (fun ω => X ω t - X ω (t - s)) ⁻¹' Set.Ioi (s + h) from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq, pauseLaw,
    Measure.sum_apply _ measurableSet_Ioi]
  refine le_trans (le_of_eq ?_) (le_tsum _ 1)
  rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, sumLaw, sumLaw, Measure.dirac_zero_conv,
    Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hs)]
  simp

/-- **A backlog is not certain** (`measure_backlogM_pos_lt_one`): at every time the probability of a
positive backlog is below one, whatever the rate and the law of the lengths. -/
theorem measure_backlogM_pos_lt_one (hX : EpisodeProcess rate μ X P) (t : Time) :
    P {ω | 0 < backlogM (X ω) t} < 1 := by
  have : IsProbabilityMeasure P := hX.prob
  -- A bound `n` that the backlog meets with positive probability, at every time.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P {ω | backlogM (X ω) t ≤ n} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hunion : (⋃ n : ℕ, {ω | backlogM (X ω) t ≤ n}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge _
    have hzero := measure_iUnion_null hnone
    rw [hunion, measure_univ] at hzero
    exact one_ne_zero hzero
  have hshift : P {ω | backlogM (X ω) (t - n) ≤ n} = P {ω | backlogM (X ω) t ≤ n} :=
    (identDistrib_backlogM hX (t - n) t).measure_mem_eq (s := Set.Iic (n : ℝ)) measurableSet_Iic
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set A : Set Ω := (fun ω => backlogM (X ω) (t - n)) ⁻¹' Set.Iic (n : ℝ)
  set I : Set Ω := (fun ω => X ω (t - n + n) - X ω (t - n)) ⁻¹' Set.Iic 0
  have hInull : NullMeasurableSet I P :=
    ((hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)).nullMeasurable measurableSet_Iic
  have hAnull : NullMeasurableSet A P :=
    (hX.aemeasurable_backlogM (t - n)).nullMeasurable measurableSet_Iic
  have hI : P I ≠ 0 := by
    have hpos := measure_increment_pos_le hX (t - n) hn0
    have hcompl : {ω | 0 < X ω (t - n + n) - X ω (t - n)} = Iᶜ := by
      ext ω
      simp [I]
    rw [hcompl, prob_compl_eq_one_sub₀ hInull] at hpos
    intro hzero
    rw [hzero, tsub_zero] at hpos
    have hlt : ENNReal.ofReal (1 - Real.exp (-(rate * n))) < 1 :=
      ENNReal.ofReal_lt_one.2 (by linarith [Real.exp_pos (-(rate * n))])
    exact absurd hpos (not_le.2 hlt)
  have hAI : P (A ∩ I) ≠ 0 := by
    rw [(indepFun_backlogM_increment hX (t - n) hn0).measure_inter_preimage_eq_mul _ _
      measurableSet_Iic measurableSet_Iic]
    exact mul_ne_zero (by rw [← hshift] at hn; exact hn) hI
  have hsub : {ω | 0 < backlogM (X ω) t} ⊆ (A ∩ I)ᶜ := fun ω hω hmem => by
    have hle := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) (t - n) hn0
    have h₁ : backlogM (X ω) (t - n) ≤ n := hmem.1
    have h₂ : X ω (t - n + n) - X ω (t - n) ≤ 0 := hmem.2
    rw [max_eq_left (by linarith), sub_add_cancel] at hle
    rw [sub_add_cancel] at h₂
    have hω' : 0 < backlogM (X ω) t := hω
    linarith
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [prob_compl_eq_one_sub₀ (hAnull.inter hInull)]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hAI

/-- **A backlog is possible** (`measure_backlogM_pos_pos`): with a positive rate and positive
lengths, on almost surely tame paths, the probability of a positive backlog is positive. -/
theorem measure_backlogM_pos_pos (hX : EpisodeProcess rate μ X P) [IsProbabilityMeasure μ]
    (hrate : 0 < rate) (hμ : μ (Set.Iic 0) = 0) (htame : ∀ᵐ ω ∂P, Tame (X ω)) (t : Time) :
    0 < P {ω | 0 < backlogM (X ω) t} := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (Set.Ioi (1 / ((n : ℝ) + 1))) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hunion : (⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1))) = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioi]
      exact ⟨fun ⟨n, hx⟩ => lt_trans Nat.one_div_pos_of_nat hx, exists_nat_one_div_lt⟩
    have hzero := measure_iUnion_null hnone
    rw [hunion, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hμ, tsub_zero] at hzero
    exact one_ne_zero hzero
  have hs : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hge := measure_lt_backlogM_ge hX htame t hs.le 0
  rw [add_zero] at hge
  refine lt_of_lt_of_le (ENNReal.mul_pos ?_ hn) hge
  exact (ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) (mul_pos hrate hs))).ne'

/-- **The backlog at independent random times** (`measure_backlogM_gt_at_eq`): the probability of a
backlog above `z` at a random time independent of the process is that at any fixed time. -/
theorem measure_backlogM_gt_at_eq (hX : EpisodeProcess rate μ X P) (hXm : AEMeasurable X P)
    {T : Ω → Time} (hT : AEMeasurable T P) (hind : IndepFun T X P) (z : ℝ) (t : Time) :
    P {ω | z < backlogM (X ω) (T ω)} = P {ω | z < backlogM (X ω) t} := by
  have : IsProbabilityMeasure P := hX.prob
  have : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT).mpr hX.prob
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).mpr hX.prob
  have hS : MeasurableSet {q : Time × (Time → ℝ) | z < backlogM q.2 q.1} :=
    measurableSet_lt measurable_const (Measurable.comp
      (g := fun p : (Time → ℝ) × ℝ => backlogM p.1 p.2)
      (f := fun q : Time × (Time → ℝ) => (q.2, q.1)) measurable_backlogM
      (measurable_snd.prodMk measurable_fst))
  have hconst : ∀ s, P {ω | z < backlogM (X ω) s} = P {ω | z < backlogM (X ω) t} := fun s =>
    (identDistrib_backlogM hX s t).measure_mem_eq (s := Set.Ioi z) measurableSet_Ioi
  change P ((fun ω => (T ω, X ω)) ⁻¹' {q : Time × (Time → ℝ) | z < backlogM q.2 q.1}) = _
  rw [← Measure.map_apply_of_aemeasurable (hT.prodMk hXm) hS,
    (indepFun_iff_map_prod_eq_prod_map_map hT hXm).mp hind, Measure.prod_apply hS]
  have hslice : ∀ s, (P.map X) (Prod.mk s ⁻¹' {q : Time × (Time → ℝ) | z < backlogM q.2 q.1})
      = P {ω | z < backlogM (X ω) t} := fun s => by
    rw [Measure.map_apply_of_aemeasurable hXm (measurable_prodMk_left hS), ← hconst s]
    rfl
  rw [lintegral_congr hslice, lintegral_const, measure_univ, mul_one]

/-- **Two close times find the same episode** (`measure_two_active_ge`): for random times `T₁` and
`T₂` independent of the process, the backlog is positive at both with at least the probability that
they differ by at most `h` times that of a backlog above `h`. -/
theorem measure_two_active_ge (hX : EpisodeProcess rate μ X P) (hXm : AEMeasurable X P)
    {T₁ T₂ : Ω → Time} (hT₁ : AEMeasurable T₁ P) (hT₂ : AEMeasurable T₂ P)
    (hind : IndepFun (fun ω => (T₁ ω, T₂ ω)) X P) {h : ℝ} (t : Time) :
    P {ω | |T₁ ω - T₂ ω| ≤ h} * P {ω | h < backlogM (X ω) t}
      ≤ P {ω | 0 < backlogM (X ω) (T₁ ω) ∧ 0 < backlogM (X ω) (T₂ ω)} := by
  have : IsProbabilityMeasure P := hX.prob
  set Q : Ω → Time × Time := fun ω => (T₁ ω, T₂ ω)
  have hQ : AEMeasurable Q P := hT₁.prodMk hT₂
  have : IsProbabilityMeasure (P.map Q) := (Measure.isProbabilityMeasure_map_iff hQ).mpr hX.prob
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).mpr hX.prob
  set C : Set (Time × Time) := {q | |q.1 - q.2| ≤ h}
  have hC : MeasurableSet C := measurableSet_le (by fun_prop) measurable_const
  set S : Set ((Time × Time) × (Time → ℝ)) := {p | p.1 ∈ C ∧ h < backlogM p.2 (min p.1.1 p.1.2)}
  have hS : MeasurableSet S := (measurable_fst hC).inter (measurableSet_lt measurable_const
    (Measurable.comp (g := fun p : (Time → ℝ) × ℝ => backlogM p.1 p.2)
      (f := fun p : (Time × Time) × (Time → ℝ) => (p.2, min p.1.1 p.1.2)) measurable_backlogM
      (measurable_snd.prodMk (by fun_prop))))
  have hsub : (fun ω => (Q ω, X ω)) ⁻¹' S
      ⊆ {ω | 0 < backlogM (X ω) (T₁ ω) ∧ 0 < backlogM (X ω) (T₂ ω)} := fun ω hω => by
    have hclose : |T₁ ω - T₂ ω| ≤ h := hω.1
    have hlong : h < backlogM (X ω) (min (T₁ ω) (T₂ ω)) := hω.2
    obtain ⟨hlo, hhi⟩ := abs_le.1 hclose
    have hstep : ∀ u, min (T₁ ω) (T₂ ω) ≤ u → u - min (T₁ ω) (T₂ ω) ≤ h → 0 < backlogM (X ω) u :=
      fun u hu hle => by
        have hdec := backlogM_add_ge_sub (hX.monotone ω) (hX.rightContinuous ω)
          (min (T₁ ω) (T₂ ω)) (sub_nonneg.2 hu)
        rw [add_sub_cancel] at hdec
        linarith
    refine ⟨hstep _ (min_le_left _ _) ?_, hstep _ (min_le_right _ _) ?_⟩
    · rcases min_choice (T₁ ω) (T₂ ω) with hm | hm <;> rw [hm] <;>
        linarith [abs_nonneg (T₁ ω - T₂ ω)]
    · rcases min_choice (T₁ ω) (T₂ ω) with hm | hm <;> rw [hm] <;>
        linarith [abs_nonneg (T₁ ω - T₂ ω)]
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [← Measure.map_apply_of_aemeasurable (hQ.prodMk hXm) hS,
    (indepFun_iff_map_prod_eq_prod_map_map hQ hXm).mp hind, Measure.prod_apply hS]
  have hslice : ∀ q, (P.map X) (Prod.mk q ⁻¹' S)
      = C.indicator (fun _ => P {ω | h < backlogM (X ω) t}) q := fun q => by
    by_cases hq : q ∈ C
    · have hconst : P {ω | h < backlogM (X ω) (min q.1 q.2)} = P {ω | h < backlogM (X ω) t} :=
        (identDistrib_backlogM hX (min q.1 q.2) t).measure_mem_eq (s := Set.Ioi h) measurableSet_Ioi
      rw [Set.indicator_of_mem hq, Measure.map_apply_of_aemeasurable hXm
        (measurable_prodMk_left hS), ← hconst]
      congr 1
      ext ω
      exact ⟨fun hω => hω.2, fun hω => ⟨hq, hω⟩⟩
    · rw [Set.indicator_of_notMem hq, show Prod.mk q ⁻¹' S = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx => hq hx.1, measure_empty]
  rw [lintegral_congr hslice, lintegral_indicator_const hC,
    Measure.map_apply_of_aemeasurable hQ hC, mul_comm]
  rfl

/-- **Two close times are positively correlated** (`positive_correlation_of_lt`): random times that
are independent of the process both find a positive backlog with more than the product of the two
probabilities, if the square of the probability of a positive backlog is below the probability that
the times differ by at most `h` times that of a backlog above `h`. -/
theorem positive_correlation_of_lt (hX : EpisodeProcess rate μ X P) (hXm : AEMeasurable X P)
    {T₁ T₂ : Ω → Time} (hT₁ : AEMeasurable T₁ P) (hT₂ : AEMeasurable T₂ P)
    (hind : IndepFun (fun ω => (T₁ ω, T₂ ω)) X P) {h : ℝ} (t : Time)
    (hlt : P {ω | 0 < backlogM (X ω) t} ^ 2
      < P {ω | |T₁ ω - T₂ ω| ≤ h} * P {ω | h < backlogM (X ω) t}) :
    P {ω | 0 < backlogM (X ω) (T₁ ω)} * P {ω | 0 < backlogM (X ω) (T₂ ω)}
      < P {ω | 0 < backlogM (X ω) (T₁ ω) ∧ 0 < backlogM (X ω) (T₂ ω)} := by
  rw [measure_backlogM_gt_at_eq hX hXm hT₁ (hind.comp measurable_fst measurable_id) 0 t,
    measure_backlogM_gt_at_eq hX hXm hT₂ (hind.comp measurable_snd measurable_id) 0 t, ← sq]
  exact hlt.trans_le (measure_two_active_ge hX hXm hT₁ hT₂ hind t)

/-- A condition that holds almost surely has probability one. -/
private theorem measure_eq_one_of_ae [IsProbabilityMeasure P] {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂P, p ω) : P {ω | p ω} = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [← measure_univ (μ := P)]
  exact measure_mono_ae (hp.mono fun ω hω _ => hω)

/-- **There is a span of time over which times are positively correlated**
(`exists_span_positive_correlation`): with a positive rate and positive lengths, on almost surely
tame paths, there is a `h₀ > 0` such that any two random times independent of the process that
differ by at most `h₀` both find a positive backlog with more than the product of the two
probabilities. -/
theorem exists_span_positive_correlation (hX : EpisodeProcess rate μ X P) [IsProbabilityMeasure μ]
    (hXm : AEMeasurable X P) (hrate : 0 < rate) (hμ : μ (Set.Iic 0) = 0)
    (htame : ∀ᵐ ω ∂P, Tame (X ω)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ T₁ T₂ : Ω → Time, AEMeasurable T₁ P → AEMeasurable T₂ P →
      IndepFun (fun ω => (T₁ ω, T₂ ω)) X P → (∀ᵐ ω ∂P, |T₁ ω - T₂ ω| ≤ h₀) →
        P {ω | 0 < backlogM (X ω) (T₁ ω)} * P {ω | 0 < backlogM (X ω) (T₂ ω)}
          < P {ω | 0 < backlogM (X ω) (T₁ ω) ∧ 0 < backlogM (X ω) (T₂ ω)} := by
  have : IsProbabilityMeasure P := hX.prob
  have hpos := measure_backlogM_pos_pos hX hrate hμ htame 0
  have hlt := measure_backlogM_pos_lt_one hX 0
  have hsq : P {ω | 0 < backlogM (X ω) 0} ^ 2 < P {ω | 0 < backlogM (X ω) 0} := by
    rw [sq]
    calc P {ω | 0 < backlogM (X ω) 0} * P {ω | 0 < backlogM (X ω) 0}
        < 1 * P {ω | 0 < backlogM (X ω) 0} :=
          ENNReal.mul_lt_mul_left hpos.ne' hlt.ne_top hlt
      _ = _ := one_mul _
  have hmono : Monotone fun n : ℕ => {ω | 1 / ((n : ℝ) + 1) < backlogM (X ω) 0} :=
    fun n k hnk ω hω => by
      have hcast : (n : ℝ) ≤ k := by exact_mod_cast hnk
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact lt_of_le_of_lt hle hω
  have hunion : (⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < backlogM (X ω) 0})
      = {ω | 0 < backlogM (X ω) 0} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn⟩ => lt_trans Nat.one_div_pos_of_nat hn, exists_nat_one_div_lt⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hsq).exists
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun T₁ T₂ hT₁ hT₂ hind hclose =>
    positive_correlation_of_lt hX hXm hT₁ hT₂ hind (h := 1 / ((n : ℝ) + 1)) 0 ?_⟩
  rw [measure_eq_one_of_ae hclose, one_mul]
  exact hn

end SharedChannel

/-! ### The shared channel in the random worlds of a member -/

section StreamingChannel

open Unisono.Spec.StreamingWorld (Draw Member Prior Part measurable_part measurable_ofParts
  measurable_draw_split measurable_draw_hostPaused measurable_draw_channelStorm)
open Unisono.Spec.GenerativeWorld (refOrientation)

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The backlog of the model is the measurable backlog, on nondecreasing right-continuous paths. -/
private theorem backlog_eq_backlogM {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (t : Time) :
    GenerativeWorld.backlog x t = backlogM x t := by
  by_cases hb : BddAbove {y | ∃ s ≤ t, y = x t - x s - (t - s)}
  · exact (backlogM_eq hmono hright (isLUB_csSup ⟨0, t, le_rfl, by ring⟩ hb)).symm
  · have h0 : GenerativeWorld.backlog x t = 0 := Real.sSup_of_not_bddAbove hb
    rw [h0, backlogM_eq_iSup hright]
    refine (Real.iSup_of_not_bddAbove fun ⟨B, hB⟩ => hb ⟨B + 1, ?_⟩).symm
    rintro y ⟨s, hs, rfl⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + 1 by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.2 hs).trans hq1.le
    have hqB : x t - x (t - (q : ℝ)) - (q : ℝ) ≤ B := hB ⟨⟨q, hq0⟩, rfl⟩
    have hle : x (t - (q : ℝ)) ≤ x s := hmono (by linarith)
    linarith

/-- **The storms on the shared channel are a process of episodes**, in every random world. -/
theorem channelStorm_episodeProcess (hD : Prior m f P D) :
    EpisodeProcess f.channelStormRate f.channelStormLaw (fun ω => (D ω).channelStorm) P :=
  ⟨hD.prob, f.channelStormRate_nonneg, hD.channelStorm_law.zero, hD.channelStorm_law.monotone,
    hD.channelStorm_law.rightContinuous, hD.channelStorm_law.increments, hD.channelStorm_law.law⟩

/-- The backlog of the storms on the shared channel is the measurable backlog. -/
theorem channelStorm_backlog_eq (hD : Prior m f P D) (ω : Ω) (t : Time) :
    GenerativeWorld.backlog (D ω).channelStorm t = backlogM (D ω).channelStorm t :=
  backlog_eq_backlogM (hD.channelStorm_law.monotone ω) (hD.channelStorm_law.rightContinuous ω) t

/-- The path of the storms on the shared channel is measurable up to a null set. -/
theorem aemeasurable_channelStorm (hD : Prior m f P D) :
    AEMeasurable (fun ω => (D ω).channelStorm) P :=
  hD.channelStorm_law.aemeasurable_path

/-- **The storms on the shared channel leave a finite backlog**, in almost every outcome of every
random world. -/
theorem ae_tame_channelStorm (hD : Prior m f P D) : ∀ᵐ ω ∂P, Tame (D ω).channelStorm := by
  classical
  have := hD.prob
  have hcan := StreamingWorld.canonicalDraw_prior m f
  have := hcan.prob
  have hmap := hD.channelStorm_law.hasIncrementLaws.map_path_eq
    hcan.channelStorm_law.hasIncrementLaws hD.channelStorm_law.aemeasurable_path
    hcan.channelStorm_law.aemeasurable_path
  have hset : MeasurableSet {x : Time → ℝ | ¬ Tame x} := by
    have heq : {x : Time → ℝ | Tame x}
        = ⋃ B : ℕ, ⋂ n : ℕ, {x : Time → ℝ | x 0 - x (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
      ext x
      simp [Tame]
    have hm : MeasurableSet {x : Time → ℝ | Tame x} := by
      rw [heq]
      exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
        measurableSet_le (((measurable_pi_apply (0 : Time)).sub
          (measurable_pi_apply (-(n : ℝ)))).sub measurable_const) measurable_const
    exact hm.compl
  rw [ae_iff]
  change P ((fun ω t => (D ω).channelStorm t) ⁻¹' {x | ¬ Tame x}) = 0
  rw [← Measure.map_apply_of_aemeasurable hD.channelStorm_law.aemeasurable_path hset, hmap,
    Measure.map_apply_of_aemeasurable hcan.channelStorm_law.aemeasurable_path hset]
  refine measure_mono_null (t := ∅) (fun y hy => hy ?_) measure_empty
  exact GenerativeWorld.tamePath_tame _

/-- **What does not use the storms on the shared channel is independent of them**
(`indepFun_channelStorm`): every measurable function of the draw whose value does not change when
the storms on the channel are removed. -/
theorem indepFun_channelStorm [DecidableEq H] [Countable H] (hD : Prior m f P D) {α : Type*}
    [MeasurableSpace α] {g : Draw H R → α} (hg : Measurable g)
    (hinv : ∀ d : Draw H R, g { d with channelStorm := fun _ => 0 } = g d) :
    IndepFun (fun ω => g (D ω)) (fun ω => (D ω).channelStorm) P := by
  classical
  have hprob := hD.prob
  set S₀ : Set (Part H R) := {p | p ≠ .channelStorm}
  set S₁ : Set (Part H R) := {.channelStorm}
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.2 fun p h₀ h₁ => h₀ h₁
  have hind := iIndepFun.indepFun_set₀ hdisj (hD.independent (refOrientation H))
    fun p => (measurable_part (refOrientation H) p).comp_aemeasurable hD.aemeasurable
  -- The parts other than the storms on the channel, completed without storms.
  let fill : ((p : S₀) → p.1.Val) → (p : Part H R) → p.Val := fun v p =>
    if h : p = .channelStorm then h ▸ (fun _ => 0 : Time → ℝ) else v ⟨p, h⟩
  have hfill : Measurable fill := measurable_pi_iff.2 fun p => by
    by_cases h : p = .channelStorm
    · subst h
      have hc : (fun v => fill v .channelStorm) = fun _ => (fun _ => 0 : Time → ℝ) :=
        funext fun v => by simp [fill]
      rw [hc]
      exact measurable_const
    · have hc : (fun v => fill v p) = fun v => v ⟨p, h⟩ := funext fun v => by simp [fill, h]
      rw [hc]
      exact measurable_pi_apply (⟨p, h⟩ : S₀)
  let ψ : ((p : S₁) → p.1.Val) → (Time → ℝ) := fun w => w ⟨.channelStorm, rfl⟩
  have hψ : Measurable ψ := measurable_pi_apply (⟨.channelStorm, rfl⟩ : S₁)
  have hcomp := hind.comp (φ := fun v => g (Draw.ofParts (fill v)))
    (hg.comp (measurable_ofParts.comp hfill)) hψ
  have hleft : ((fun v => g (Draw.ofParts (fill v)))
        ∘ fun ω (p : S₀) => (D ω).part (refOrientation H) p.1) = fun ω => g (D ω) := by
    funext ω
    have heq : Draw.ofParts (fill fun p : S₀ => (D ω).part (refOrientation H) p.1)
        = { Draw.ofParts ((D ω).part (refOrientation H)) with channelStorm := fun _ => 0 } := by
      simp [Draw.ofParts, fill]
    simp only [Function.comp_apply, heq, hinv]
    rw [Draw.ofParts_eq (D ω) (hD.split_swap ω)]
  rw [hleft] at hcomp
  exact hcomp

/-- The channel time of a message as a measurable function of the draw. -/
private def channelTimeM (f : Member m) (i : H) (s : Time) (d : Draw H R) : Time :=
  s + backlogM (d.hostPaused i) s + d.split i m.sender * f.roundTrip i m.sender

private theorem measurable_channelTimeM (f : Member m) (i : H) (s : Time) :
    Measurable (channelTimeM (R := R) f i s) := by
  have hpath : Measurable fun d : Draw H R => d.hostPaused i :=
    (measurable_pi_apply i).comp measurable_draw_hostPaused
  have hsplit : Measurable fun d : Draw H R => d.split i m.sender :=
    (measurable_pi_apply m.sender).comp ((measurable_pi_apply i).comp measurable_draw_split)
  exact (measurable_const.add (Measurable.comp (g := fun p : (Time → ℝ) × ℝ => backlogM p.1 p.2)
    (f := fun d : Draw H R => (d.hostPaused i, s)) measurable_backlogM
    (hpath.prodMk measurable_const))).add (hsplit.mul_const _)

private theorem channelTime_eq (hD : Prior m f P D) (ω : Ω) (i : H) (s : Time) :
    (D ω).channelTime f i s = channelTimeM f i s (D ω) := by
  rw [channelTimeM, ← backlog_eq_backlogM ((hD.hostPaused_law i).monotone ω)
    ((hD.hostPaused_law i).rightContinuous ω)]
  rfl

/-- The channel time of a message sent at a fixed time is measurable up to a null set. -/
theorem aemeasurable_channelTime [Countable H] (hD : Prior m f P D) (i : H) (s : Time) :
    AEMeasurable (fun ω => (D ω).channelTime f i s) P := by
  rw [show (fun ω => (D ω).channelTime f i s) = fun ω => channelTimeM f i s (D ω) from
    funext fun ω => channelTime_eq hD ω i s]
  exact (measurable_channelTimeM f i s).comp_aemeasurable hD.aemeasurable

/-- **The channel times of messages sent at fixed times are independent of the storms on the
channel** (`indepFun_channelTimes`): they depend on the pauses of the sending hosts and on the
splits of the round trips. -/
theorem indepFun_channelTimes [DecidableEq H] [Countable H] (hD : Prior m f P D) (i₁ i₂ : H)
    (s₁ s₂ : Time) :
    IndepFun (fun ω => ((D ω).channelTime f i₁ s₁, (D ω).channelTime f i₂ s₂))
      (fun ω => (D ω).channelStorm) P := by
  have h := indepFun_channelStorm hD
    (g := fun d => (channelTimeM f i₁ s₁ d, channelTimeM f i₂ s₂ d))
    ((measurable_channelTimeM f i₁ s₁).prodMk (measurable_channelTimeM f i₂ s₂)) fun d => rfl
  simpa only [← channelTime_eq hD] using h

/-- **Two messages on the shared channel find its storms together**
(`shared_channel_positive_correlation_of_lt`): the events that a storm on the channel delays a
message on the link from `i₁` to `j₁` and one on the link from `i₂` to `j₂`, at channel times `T₁`
and `T₂` independent of the storms, are strictly positively correlated, if the square of the
probability of a storm is below the probability that the times differ by at most `h` times that of
a storm that lasts at least `h` longer. -/
theorem shared_channel_positive_correlation_of_lt (hD : Prior m f P D) {i₁ j₁ i₂ j₂ : H}
    (hc₁ : 0 < f.channelCoupling i₁ j₁) (hc₂ : 0 < f.channelCoupling i₂ j₂) {T₁ T₂ : Ω → Time}
    (hT₁ : AEMeasurable T₁ P) (hT₂ : AEMeasurable T₂ P)
    (hind : IndepFun (fun ω => (T₁ ω, T₂ ω)) (fun ω => (D ω).channelStorm) P) {h : ℝ}
    (hlt : P {ω | 0 < backlogM (D ω).channelStorm 0} ^ 2
      < P {ω | |T₁ ω - T₂ ω| ≤ h} * P {ω | h < backlogM (D ω).channelStorm 0}) :
    P {ω | 0 < f.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm (T₁ ω)}
        * P {ω | 0 < f.channelCoupling i₂ j₂ * GenerativeWorld.backlog (D ω).channelStorm (T₂ ω)}
      < P {ω | 0 < f.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm (T₁ ω)
          ∧ 0 < f.channelCoupling i₂ j₂
            * GenerativeWorld.backlog (D ω).channelStorm (T₂ ω)} := by
  simp only [channelStorm_backlog_eq hD, mul_pos_iff_of_pos_left hc₁, mul_pos_iff_of_pos_left hc₂]
  exact positive_correlation_of_lt (channelStorm_episodeProcess hD) (aemeasurable_channelStorm hD)
    hT₁ hT₂ hind 0 hlt

/-- **Two messages close together on the shared channel find its storms together**
(`shared_channel_positive_correlation_of_close`): in every member with storms on the channel there
is a span `h₀ > 0` such that, at channel times independent of the storms that differ by at most
`h₀`, the events that a storm delays a message on the link from `i₁` to `j₁` and one on the link
from `i₂` to `j₂` are strictly positively correlated. -/
theorem shared_channel_positive_correlation_of_close (hD : Prior m f P D)
    (hrate : 0 < f.channelStormRate) {i₁ j₁ i₂ j₂ : H} (hc₁ : 0 < f.channelCoupling i₁ j₁)
    (hc₂ : 0 < f.channelCoupling i₂ j₂) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ T₁ T₂ : Ω → Time, AEMeasurable T₁ P → AEMeasurable T₂ P →
      IndepFun (fun ω => (T₁ ω, T₂ ω)) (fun ω => (D ω).channelStorm) P →
      (∀ᵐ ω ∂P, |T₁ ω - T₂ ω| ≤ h₀) →
        P {ω | 0 < f.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm (T₁ ω)}
            * P {ω | 0 < f.channelCoupling i₂ j₂
              * GenerativeWorld.backlog (D ω).channelStorm (T₂ ω)}
          < P {ω | 0 < f.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm (T₁ ω)
              ∧ 0 < f.channelCoupling i₂ j₂
                * GenerativeWorld.backlog (D ω).channelStorm (T₂ ω)} := by
  have := f.channelStormLaw_prob
  simp only [channelStorm_backlog_eq hD, mul_pos_iff_of_pos_left hc₁, mul_pos_iff_of_pos_left hc₂]
  exact exists_span_positive_correlation (channelStorm_episodeProcess hD)
    (aemeasurable_channelStorm hD) hrate f.channelStormLaw_pos (ae_tame_channelStorm hD)

/-- **Two messages at the same channel time find its storms together**
(`shared_channel_positive_correlation`): where the messages that hosts `i₁` and `i₂` send at `s₁`
and `s₂` have the same channel time `T`, independent of the storms on the channel, a storm delays
the one on the link to `j₁` exactly when it delays the one on the link to `j₂`, with a probability
strictly between zero and one; the two events are strictly positively correlated. -/
theorem shared_channel_positive_correlation (hD : Prior m f P D) (hrate : 0 < f.channelStormRate)
    {i₁ j₁ i₂ j₂ : H} (hc₁ : 0 < f.channelCoupling i₁ j₁) (hc₂ : 0 < f.channelCoupling i₂ j₂)
    {s₁ s₂ T : Ω → Time} (hT : AEMeasurable T P)
    (hind : IndepFun T (fun ω => (D ω).channelStorm) P)
    (hT₁ : ∀ ω, (D ω).channelTime f i₁ (s₁ ω) = T ω)
    (hT₂ : ∀ ω, (D ω).channelTime f i₂ (s₂ ω) = T ω) :
    P {ω | 0 < f.channelCoupling i₁ j₁
          * GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i₁ (s₁ ω))}
        * P {ω | 0 < f.channelCoupling i₂ j₂
          * GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i₂ (s₂ ω))}
      < P {ω | 0 < f.channelCoupling i₁ j₁
            * GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i₁ (s₁ ω))
          ∧ 0 < f.channelCoupling i₂ j₂
            * GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i₂ (s₂ ω))} := by
  have := f.channelStormLaw_prob
  simp only [hT₁, hT₂, channelStorm_backlog_eq hD, mul_pos_iff_of_pos_left hc₁,
    mul_pos_iff_of_pos_left hc₂, and_self]
  have hX := channelStorm_episodeProcess hD
  rw [measure_backlogM_gt_at_eq hX (aemeasurable_channelStorm hD) hT hind 0 0]
  have hpos := measure_backlogM_pos_pos hX hrate f.channelStormLaw_pos (ae_tame_channelStorm hD) 0
  have hlt := measure_backlogM_pos_lt_one hX 0
  calc P {ω | 0 < backlogM (D ω).channelStorm 0} * P {ω | 0 < backlogM (D ω).channelStorm 0}
      < 1 * P {ω | 0 < backlogM (D ω).channelStorm 0} :=
        ENNReal.mul_lt_mul_left hpos.ne' hlt.ne_top hlt
    _ = _ := one_mul _

/-- **Messages sent close together have close channel times** (`measure_channelTimes_close_ge`): for
messages sent at `s₁` and `s₂` at most `δ` apart, whose hosts have a pause backlog above `B` with
probability at most `ε` each, and round trips to the sender of at most `ρ`, the channel times differ
by at most `δ + B + ρ` with probability at least `1 - 2 ε`. -/
theorem measure_channelTimes_close_ge (hD : Prior m f P D) {i₁ i₂ : H} {s₁ s₂ δ B ρ : ℝ}
    (hs : |s₁ - s₂| ≤ δ) {ε : ℝ≥0∞}
    (h₁ : P {ω | B < backlogM ((D ω).hostPaused i₁) s₁} ≤ ε)
    (h₂ : P {ω | B < backlogM ((D ω).hostPaused i₂) s₂} ≤ ε)
    (hρ₁ : f.roundTrip i₁ m.sender ≤ ρ) (hρ₂ : f.roundTrip i₂ m.sender ≤ ρ) :
    1 - 2 * ε ≤ P {ω | |(D ω).channelTime f i₁ s₁ - (D ω).channelTime f i₂ s₂| ≤ δ + B + ρ} := by
  have := hD.prob
  set A : Set Ω := {ω | B < backlogM ((D ω).hostPaused i₁) s₁}
    ∪ {ω | B < backlogM ((D ω).hostPaused i₂) s₂}
  have hA : P A ≤ 2 * ε := (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq
    (two_mul ε).symm)
  have hsub : Aᶜ ⊆ {ω | |(D ω).channelTime f i₁ s₁ - (D ω).channelTime f i₂ s₂| ≤ δ + B + ρ} :=
    fun ω hω => by
      simp only [A, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
      have hpart : ∀ i, 0 ≤ (D ω).split i m.sender * f.roundTrip i m.sender
          ∧ (D ω).split i m.sender * f.roundTrip i m.sender ≤ f.roundTrip i m.sender := fun i => by
        have hmem := hD.split_mem ω i m.sender
        exact ⟨mul_nonneg hmem.1.le (f.roundTrip_pos i m.sender).le,
          mul_le_of_le_one_left (f.roundTrip_pos i m.sender).le hmem.2.le⟩
      have hV : ∀ i s, 0 ≤ backlogM ((D ω).hostPaused i) s := fun i s =>
        backlogM_nonneg ((hD.hostPaused_law i).rightContinuous ω) s
      obtain ⟨hlo, hhi⟩ := abs_le.1 hs
      change |(D ω).channelTime f i₁ s₁ - (D ω).channelTime f i₂ s₂| ≤ δ + B + ρ
      rw [channelTime_eq hD, channelTime_eq hD, channelTimeM, channelTimeM, abs_le]
      constructor <;>
        linarith [hV i₁ s₁, hV i₂ s₂, hω.1, hω.2, (hpart i₁).1, (hpart i₁).2, (hpart i₂).1,
          (hpart i₂).2]
  refine le_trans ?_ (measure_mono hsub)
  rw [tsub_le_iff_left]
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = P (A ∪ Aᶜ) := by rw [Set.union_compl_self]
    _ ≤ P A + P Aᶜ := measure_union_le _ _
    _ ≤ 2 * ε + P Aᶜ := add_le_add hA le_rfl

end StreamingChannel

/-! ### The shared channel of `wifi` and of `clusteredWifi` -/

section RegimeChannel

open Unisono.Spec.StreamingWorld (Draw Prior)
open Unisono.Solutions.Regimes

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The tail of a law of durations. -/
private theorem durationLaw_Ioi (d : DurationLaw) {x : ℝ} (hx : 0 ≤ x) :
    d.law (Set.Ioi x) = ENNReal.ofReal (d.weight * Real.exp (-d.rate₁ * x)
      + (1 - d.weight) * Real.exp (-d.rate₂ * x)) := by
  have hw := sub_nonneg.2 d.weight_le_one
  rw [DurationLaw.law, hyperExp2Law]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [expMeasure_Ioi d.rate₁_pos hx, expMeasure_Ioi d.rate₂_pos hx,
    ← ENNReal.ofReal_mul d.weight_nonneg, ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_add (mul_nonneg d.weight_nonneg (Real.exp_pos _).le)
      (mul_nonneg hw (Real.exp_pos _).le)]

/-- **Two messages of a deployment find the storms on the channel together**
(`regime_channel_positive_correlation`), from numbers of its layout: the load of the storms on the
channel, one storm that lasts long enough, and the pauses of the sending hosts. -/
theorem regime_channel_positive_correlation (r : RegimeLayout) {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D) {i₁ j₁ i₂ j₂ : Fin 3}
    (hc₁ : 0 < r.channelCoupling i₁ j₁) (hc₂ : 0 < r.channelCoupling i₂ j₂)
    {s₁ s₂ δ B ρ ε s tilt : ℝ} (hsend : |s₁ - s₂| ≤ δ) (hB : 0 ≤ B) (hs : 0 ≤ s) (hε : 2 * ε ≤ 1)
    (hpause : ∀ i, (r.host i).pauseRate * ((r.host i).pause.mgf (r.host i).pause.tilt - 1)
      ≤ (r.host i).pause.tilt)
    (htail : ∀ i, Real.exp (-(r.host i).pause.tilt * B) ≤ ε)
    (hρ : ∀ i, (r.link i 0).roundTrip ≤ ρ) (htilt : r.channelStormRate < tilt)
    (h₁ : 2 * tilt ≤ r.channelStorm.rate₁) (h₂ : 2 * tilt ≤ r.channelStorm.rate₂)
    (hlt : (r.channelStormRate * r.channelStorm.mean) ^ 2 < (1 - 2 * ε)
      * (Real.exp (-(r.channelStormRate * s)) * (r.channelStormRate * s)
        * (r.channelStorm.weight * Real.exp (-r.channelStorm.rate₁ * (s + (δ + B + ρ)))
          + (1 - r.channelStorm.weight)
            * Real.exp (-r.channelStorm.rate₂ * (s + (δ + B + ρ)))))) :
    P {ω | 0 < r.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm
          ((D ω).channelTime (mkRegimeMember r) i₁ s₁)}
        * P {ω | 0 < r.channelCoupling i₂ j₂ * GenerativeWorld.backlog (D ω).channelStorm
          ((D ω).channelTime (mkRegimeMember r) i₂ s₂)}
      < P {ω | 0 < r.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm
            ((D ω).channelTime (mkRegimeMember r) i₁ s₁)
          ∧ 0 < r.channelCoupling i₂ j₂ * GenerativeWorld.backlog (D ω).channelStorm
            ((D ω).channelTime (mkRegimeMember r) i₂ s₂)} := by
  have hprob := hD.prob
  have hX := channelStorm_episodeProcess hD
  have hlawprob : IsProbabilityMeasure (mkRegimeMember r).channelStormLaw := r.channelStorm.prob
  have hrate := r.channelStormRate_nonneg
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le.trans (htail 0)
  have hwin : 0 ≤ s + (δ + B + ρ) := by
    linarith [(abs_nonneg _).trans hsend, (r.link 0 0).roundTrip_pos.le.trans (hρ 0)]
  have hvalid := r.channelStorm.episodes_valid hrate htilt h₁ h₂ (le_refl (0 : ℝ))
  have hload0 : 0 ≤ r.channelStormRate * r.channelStorm.mean := hvalid.load_nonneg
  have hload : P {ω | 0 < backlogM (D ω).channelStorm 0}
      ≤ ENNReal.ofReal (r.channelStormRate * r.channelStorm.mean) :=
    hvalid.measure_pos_le hX 0
  have hlong : ENNReal.ofReal (Real.exp (-(r.channelStormRate * s)) * (r.channelStormRate * s)
        * (r.channelStorm.weight * Real.exp (-r.channelStorm.rate₁ * (s + (δ + B + ρ)))
          + (1 - r.channelStorm.weight) * Real.exp (-r.channelStorm.rate₂ * (s + (δ + B + ρ)))))
      ≤ P {ω | δ + B + ρ < backlogM (D ω).channelStorm 0} := by
    have h := measure_lt_backlogM_ge hX (ae_tame_channelStorm hD) 0 hs (δ + B + ρ)
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (mul_nonneg hrate hs))]
    rw [← durationLaw_Ioi r.channelStorm hwin]
    exact h
  have hhost : ∀ i t, P {ω | B < backlogM ((D ω).hostPaused i) t} ≤ ENNReal.ofReal ε :=
    fun i t => by
      have hXi : EpisodeProcess ((mkRegimeMember r).hostPauseRate i)
          ((mkRegimeMember r).hostPauseLength i) (fun ω => (D ω).hostPaused i) P :=
        ⟨hD.prob, (mkRegimeMember r).hostPauseRate_nonneg i, (hD.hostPaused_law i).zero,
          (hD.hostPaused_law i).monotone, (hD.hostPaused_law i).rightContinuous,
          (hD.hostPaused_law i).increments, (hD.hostPaused_law i).law⟩
      exact (measure_backlogM_gt_le_of_subExp hXi (r.host i).pause.subExp_tilt (hpause i) t
        hB).trans (ENNReal.ofReal_le_ofReal (htail i))
  have hclose := measure_channelTimes_close_ge hD (i₁ := i₁) (i₂ := i₂) hsend (hhost i₁ s₁)
    (hhost i₂ s₂) (hρ i₁) (hρ i₂)
  refine shared_channel_positive_correlation_of_lt hD hc₁ hc₂ (aemeasurable_channelTime hD i₁ s₁)
    (aemeasurable_channelTime hD i₂ s₂) (indepFun_channelTimes hD i₁ i₂ s₁ s₂) (h := δ + B + ρ) ?_
  have hone : ENNReal.ofReal (1 - 2 * ε) ≤ 1 - 2 * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul zero_le_two]
    simp
  calc P {ω | 0 < backlogM (D ω).channelStorm 0} ^ 2
      ≤ ENNReal.ofReal ((r.channelStormRate * r.channelStorm.mean) ^ 2) := by
        rw [ENNReal.ofReal_pow hload0]
        exact pow_le_pow_left' hload 2
    _ < ENNReal.ofReal ((1 - 2 * ε)
        * (Real.exp (-(r.channelStormRate * s)) * (r.channelStormRate * s)
          * (r.channelStorm.weight * Real.exp (-r.channelStorm.rate₁ * (s + (δ + B + ρ)))
            + (1 - r.channelStorm.weight)
              * Real.exp (-r.channelStorm.rate₂ * (s + (δ + B + ρ)))))) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sq_nonneg _) hlt)).2 hlt
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (sub_nonneg.2 hε)]
        exact mul_le_mul' (hone.trans hclose) hlong

private theorem exp_neg_three_gt : (1 / 21 : ℝ) < Real.exp (-3) := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 < 21 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_natCast_mul]; norm_num]
    exact lt_trans (pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num : 3 ≠ 0)) (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos _) h3

private theorem exp_neg_four_gt : (1 / 55 : ℝ) < Real.exp (-4) := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : Real.exp 4 < 55 := by
    rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_natCast_mul]; norm_num]
    exact lt_trans (pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num : 4 ≠ 0)) (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos _) h4

/-- A host whose pauses have a tilt of at least 25 per second has a pause backlog above 190 ms with
probability at most `1/100`. -/
private theorem exp_neg_tilt_le {θ : ℝ} (hθ : 25 ≤ θ) : Real.exp (-θ * (19 / 100)) ≤ 1 / 100 := by
  refine (Real.exp_le_exp.2 (show -θ * (19 / 100) ≤ -(19 / 4) by linarith)).trans ?_
  refine (exp_neg_le_expNegUpper (n := 8) (by norm_num) (by norm_num)).trans ?_
  norm_num [expNegUpper, Finset.sum_range_succ, Nat.factorial]

/-- **`wifi`: messages sent within 100 ms of each other find the storms on the channel together**
(`wifi_shared_channel_positive_correlation`). In every random world of `wifi`, for any two links
between different hosts, such as `0 → 1` and `1 → 2`, the events that a storm on the shared channel
delays a message sent on the one at `s₁` and a message sent on the other at `s₂` are strictly
positively correlated when `s₁` and `s₂` differ by at most 100 ms. -/
theorem wifi_shared_channel_positive_correlation {D : Ω → Draw (Fin 3) 2}
    (hD : Prior wifi.told (mkRegimeMember wifi) P D) {i₁ j₁ i₂ j₂ : Fin 3} (h₁ : i₁ ≠ j₁)
    (h₂ : i₂ ≠ j₂) {s₁ s₂ : Time} (hsend : |s₁ - s₂| ≤ 1 / 10) :
    P {ω | 0 < wifi.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm
          ((D ω).channelTime (mkRegimeMember wifi) i₁ s₁)}
        * P {ω | 0 < wifi.channelCoupling i₂ j₂ * GenerativeWorld.backlog (D ω).channelStorm
          ((D ω).channelTime (mkRegimeMember wifi) i₂ s₂)}
      < P {ω | 0 < wifi.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm
            ((D ω).channelTime (mkRegimeMember wifi) i₁ s₁)
          ∧ 0 < wifi.channelCoupling i₂ j₂ * GenerativeWorld.backlog (D ω).channelStorm
            ((D ω).channelTime (mkRegimeMember wifi) i₂ s₂)} := by
  have hc : ∀ {i j : Fin 3}, i ≠ j → 0 < wifi.channelCoupling i j := fun hij => by
    simp [wifi, offDiagonal, hij]
  refine regime_channel_positive_correlation wifi hD (hc h₁) (hc h₂) (B := 19 / 100) (ρ := 1 / 125)
    (ε := 1 / 100) (s := 1 / 10) (tilt := 5) hsend (by norm_num) (by norm_num) (by norm_num)
    (fun i => ?_) (fun i => exp_neg_tilt_le ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [wifi, laptopWifiHost, rtWifiHost, DurationLaw.mgf, DurationLaw.tilt,
      DurationLaw.exponential]
  · fin_cases i <;> norm_num [wifi, laptopWifiHost, rtWifiHost, DurationLaw.tilt,
      DurationLaw.exponential]
  · fin_cases i <;> norm_num [wifi, wifiLink, loopbackLink, RegimeLayout.link, pairSelect]
  · norm_num [wifi]
  · norm_num [wifi, shortStorm, DurationLaw.exponential]
  · norm_num [wifi, shortStorm, DurationLaw.exponential]
  · have h4 : Real.exp (-4) ≤ Real.exp (-10 * (1 / 10 + (1 / 10 + 19 / 100 + 1 / 125))) :=
      Real.exp_le_exp.2 (by norm_num)
    have h1 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 10 * (1 / 10))) := by
      linarith [Real.add_one_le_exp (-(1 / 10 * (1 / 10) : ℝ))]
    have h55 := exp_neg_four_gt
    simp only [wifi, shortStorm, DurationLaw.exponential, DurationLaw.mean]
    nlinarith

/-- **`clusteredWifi`: messages sent within 1.5 s of each other find the storms on the channel
together** (`clusteredWifi_shared_channel_positive_correlation`). In every random world of
`clusteredWifi`, for any two links between different hosts, such as `0 → 1` and `1 → 2`, the events
that a storm on the shared channel delays a message sent on the one at `s₁` and a message sent on
the other at `s₂` are strictly positively correlated when `s₁` and `s₂` differ by at most 1.5 s. -/
theorem clusteredWifi_shared_channel_positive_correlation {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D) {i₁ j₁ i₂ j₂ : Fin 3}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) {s₁ s₂ : Time} (hsend : |s₁ - s₂| ≤ 3 / 2) :
    P {ω | 0 < clusteredWifi.channelCoupling i₁ j₁ * GenerativeWorld.backlog (D ω).channelStorm
          ((D ω).channelTime (mkRegimeMember clusteredWifi) i₁ s₁)}
        * P {ω | 0 < clusteredWifi.channelCoupling i₂ j₂ * GenerativeWorld.backlog
          (D ω).channelStorm ((D ω).channelTime (mkRegimeMember clusteredWifi) i₂ s₂)}
      < P {ω | 0 < clusteredWifi.channelCoupling i₁ j₁ * GenerativeWorld.backlog
            (D ω).channelStorm ((D ω).channelTime (mkRegimeMember clusteredWifi) i₁ s₁)
          ∧ 0 < clusteredWifi.channelCoupling i₂ j₂ * GenerativeWorld.backlog
            (D ω).channelStorm ((D ω).channelTime (mkRegimeMember clusteredWifi) i₂ s₂)} := by
  have hc : ∀ {i j : Fin 3}, i ≠ j → 0 < clusteredWifi.channelCoupling i j := fun hij => by
    simp [clusteredWifi, offDiagonal, hij]
  refine regime_channel_positive_correlation clusteredWifi hD (hc h₁) (hc h₂) (B := 19 / 100)
    (ρ := 1 / 125) (ε := 1 / 100) (s := 1) (tilt := 1 / 2) hsend (by norm_num) (by norm_num)
    (by norm_num) (fun i => ?_) (fun i => exp_neg_tilt_le ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [clusteredWifi, laptopWifiHost, rtWifiHost, DurationLaw.mgf,
      DurationLaw.tilt, DurationLaw.exponential]
  · fin_cases i <;> norm_num [clusteredWifi, laptopWifiHost, rtWifiHost, DurationLaw.tilt,
      DurationLaw.exponential]
  · fin_cases i <;> norm_num [clusteredWifi, clusteredWifiLink, wifiLink, loopbackLink,
      RegimeLayout.link, pairSelect]
  · norm_num [clusteredWifi]
  · norm_num [clusteredWifi, clusteredChannelStorm]
  · norm_num [clusteredWifi, clusteredChannelStorm]
  · have h3 : Real.exp (-3) ≤ Real.exp (-1 * (1 + (3 / 2 + 19 / 100 + 1 / 125))) :=
      Real.exp_le_exp.2 (by norm_num)
    have h0 : 0 < Real.exp (-10 * (1 + (3 / 2 + 19 / 100 + 1 / 125))) := Real.exp_pos _
    have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 * 1)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 * 1 : ℝ))]
    have h21 := exp_neg_three_gt
    simp only [clusteredWifi, clusteredChannelStorm, DurationLaw.mean]
    nlinarith

end RegimeChannel

/-! ## Section 3 — Two-Regime Adaptive Buffer Control vs Every Static Learner -/

section TwoRegimeSeparation

/-- Storm-occupancy mixture delay-cost curve: `(1 - π) * D_calm + π * D_storm`. -/
def mixDelayCurve {R : ℕ} (π : ℝ) (D_calm D_storm : Fin R → ℝ → ℝ) : Fin R → ℝ → ℝ :=
  fun r ℓ => (1 - π) * D_calm r ℓ + π * D_storm r ℓ

/-- Oracle two-regime objective playing `L_calm` in calm (`1 - π`) and
`L_storm` in storm (`π`). -/
def twoRegimeCost (R : ℕ) (c : Weights) (L_tgt π : ℝ)
    (D_calm D_storm : Fin R → ℝ → ℝ) (L_calm L_storm : Fin R → ℝ) : ℝ :=
  (1 - π) * coupledObj R c L_tgt D_calm L_calm + π * coupledObj R c L_tgt D_storm L_storm

/-- Detector-driven two-regime objective including onset detection lag
`rate_s * δ_det * C_on` and cooldown overhead `rate_s * δ_cool * C_off`. -/
def twoRegimeDetectorCost (R : ℕ) (c : Weights) (L_tgt π : ℝ)
    (D_calm D_storm : Fin R → ℝ → ℝ) (L_calm L_storm : Fin R → ℝ)
    (rate_s δ_det C_on δ_cool C_off : ℝ) : ℝ :=
  twoRegimeCost R c L_tgt π D_calm D_storm L_calm L_storm
    + rate_s * (δ_det * C_on + δ_cool * C_off)

/-- **Exact linearity of `coupledObj` under regime mixtures.** -/
theorem coupledObj_mixDelayCurve (R : ℕ) (c : Weights) (L_tgt π : ℝ)
    (D_calm D_storm : Fin R → ℝ → ℝ) (L : Fin R → ℝ) :
    coupledObj R c L_tgt (mixDelayCurve π D_calm D_storm) L =
      (1 - π) * coupledObj R c L_tgt D_calm L + π * coupledObj R c L_tgt D_storm L := by
  unfold coupledObj mixDelayCurve
  have hsum : ∑ r : Fin R, (levelPenalty c L_tgt (L r)
        + ((1 - π) * D_calm r (L r) + π * D_storm r (L r)))
      = (1 - π) * (∑ r : Fin R, (levelPenalty c L_tgt (L r) + D_calm r (L r)))
        + π * (∑ r : Fin R, (levelPenalty c L_tgt (L r) + D_storm r (L r))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]; ring

/-- **Zero-bias calm reduction:** at `π = 0` and `rate_s = 0`,
`twoRegimeDetectorCost` collapses identically to `coupledObj R c L_tgt D_calm L_calm`. -/
theorem twoRegimeDetectorCost_calm_zero_bias (R : ℕ) (c : Weights) (L_tgt : ℝ)
    (D_calm D_storm : Fin R → ℝ → ℝ) (L_calm L_storm : Fin R → ℝ)
    (δ_det C_on δ_cool C_off : ℝ) :
    twoRegimeDetectorCost R c L_tgt 0 D_calm D_storm L_calm L_storm 0 δ_det C_on δ_cool C_off
      = coupledObj R c L_tgt D_calm L_calm := by
  unfold twoRegimeDetectorCost twoRegimeCost; ring

/-- **General minimax dichotomy lower bound (`twoRegime_strict_gap_of_dichotomy`):**
every nonnegative static profile `L_static` pays at least
`min (π * (R : ℝ)⁻¹ * M_storm) M_lat`. -/
theorem twoRegime_strict_gap_of_dichotomy {R : ℕ} (hR : 0 < R) (c : Weights) (L_tgt π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    {D_calm D_storm : Fin R → ℝ → ℝ}
    (hDc_nn : ∀ r ℓ, 0 ≤ D_calm r ℓ) (hDs_nn : ∀ r ℓ, 0 ≤ D_storm r ℓ)
    {L_mid M_storm M_lat : ℝ}
    (hlow : ∀ r ℓ, 0 ≤ ℓ → ℓ ≤ L_mid → M_storm ≤ D_storm r ℓ)
    (hhigh : ∀ L : Fin R → ℝ, (∀ r, L_mid < L r) →
      M_lat ≤ (R : ℝ)⁻¹ * ∑ r, levelPenalty c L_tgt (L r))
    (L_static : Fin R → ℝ) (hL_nn : ∀ r, 0 ≤ L_static r) :
    min (π * (R : ℝ)⁻¹ * M_storm) M_lat
      ≤ coupledObj R c L_tgt (mixDelayCurve π D_calm D_storm) L_static := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hsync_nn : 0 ≤ (c.sync : ℝ) * varFin L_static :=
    mul_nonneg c.sync.coe_nonneg (varFin_nonneg L_static)
  have hlp_nn : ∀ r, 0 ≤ levelPenalty c L_tgt (L_static r) := fun r =>
    add_nonneg (mul_nonneg c.latency.coe_nonneg (hL_nn r))
      (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))
  have hmix_nn : ∀ r, 0 ≤ mixDelayCurve π D_calm D_storm r (L_static r) := fun r =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hπ1) (hDc_nn r _)) (mul_nonneg hπ0 (hDs_nn r _))
  by_cases hall : ∀ r, L_mid < L_static r
  · refine (min_le_right _ _).trans ((hhigh L_static hall).trans ?_)
    unfold coupledObj
    have hsum : ∑ r : Fin R, levelPenalty c L_tgt (L_static r)
        ≤ ∑ r : Fin R, (levelPenalty c L_tgt (L_static r)
          + mixDelayCurve π D_calm D_storm r (L_static r)) :=
      Finset.sum_le_sum fun r _ => le_add_of_nonneg_right (hmix_nn r)
    linarith only [hsync_nn, mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hRpos.le)]
  · push Not at hall
    obtain ⟨r0, hr0⟩ := hall
    refine (min_le_left _ _).trans ?_
    unfold coupledObj
    have hterm : π * M_storm ≤ levelPenalty c L_tgt (L_static r0)
        + mixDelayCurve π D_calm D_storm r0 (L_static r0) := by
      unfold mixDelayCurve
      have h1 := hlow r0 _ (hL_nn r0) hr0
      have h2 : 0 ≤ (1 - π) * D_calm r0 (L_static r0) :=
        mul_nonneg (sub_nonneg.mpr hπ1) (hDc_nn r0 _)
      nlinarith only [hπ0, h1, h2, hlp_nn r0]
    have hsum := hterm.trans (Finset.single_le_sum
      (fun r _ => add_nonneg (hlp_nn r) (hmix_nn r)) (Finset.mem_univ r0))
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hRpos.le)
    linarith only [hsync_nn, hmul, show π * (R : ℝ)⁻¹ * M_storm = (R : ℝ)⁻¹ * (π * M_storm) by ring]

/-- **Detector-driven two-regime strict separation over every static learner.** -/
theorem twoRegimeDetector_lt_every_static {R : ℕ} (hR : 0 < R) (c : Weights) (L_tgt π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    {D_calm D_storm : Fin R → ℝ → ℝ}
    (hDc_nn : ∀ r ℓ, 0 ≤ D_calm r ℓ) (hDs_nn : ∀ r ℓ, 0 ≤ D_storm r ℓ)
    {L_mid M_storm M_lat : ℝ}
    (hlow : ∀ r ℓ, 0 ≤ ℓ → ℓ ≤ L_mid → M_storm ≤ D_storm r ℓ)
    (hhigh : ∀ L : Fin R → ℝ, (∀ r, L_mid < L r) →
      M_lat ≤ (R : ℝ)⁻¹ * ∑ r, levelPenalty c L_tgt (L r))
    (L_calm L_storm : Fin R → ℝ) (rate_s δ_det C_on δ_cool C_off : ℝ)
    (hgap : twoRegimeDetectorCost R c L_tgt π D_calm D_storm L_calm L_storm
        rate_s δ_det C_on δ_cool C_off < min (π * (R : ℝ)⁻¹ * M_storm) M_lat)
    (L_static : Fin R → ℝ) (hL_nn : ∀ r, 0 ≤ L_static r) :
    twoRegimeDetectorCost R c L_tgt π D_calm D_storm L_calm L_storm
        rate_s δ_det C_on δ_cool C_off
      < coupledObj R c L_tgt (mixDelayCurve π D_calm D_storm) L_static :=
  lt_of_lt_of_le hgap (twoRegime_strict_gap_of_dichotomy hR c L_tgt π hπ0 hπ1
    hDc_nn hDs_nn hlow hhigh L_static hL_nn)

end TwoRegimeSeparation

/-! ## Section 4 — Honest Apples-to-Apples Hybrid Systematic MDS FEC + Fast ARQ -/

section HonestHybridFecArq

/-- Probability that `(k, 1)` systematic MDS parity fails to recover a dropped
systematic block within its delay deadline: `1 - (1 - q) ^ k * (1 - p_par_late)`. -/
def fecParityFailProb (k : ℕ) (q p_par_late : ℝ) : ℝ :=
  1 - (1 - q) ^ k * (1 - p_par_late)

/-- Single-round Fast ARQ failure probability: `1 - (1 - q) * (1 - p_arq_late)`. -/
def arqRoundFailProb (q p_arq_late : ℝ) : ℝ :=
  1 - (1 - q) * (1 - p_arq_late)

/-- The objective rate of a miss rate: the weight of missed samples times the samples per second,
plus the weight of discontinuities times the blocks per second, times the miss rate. -/
def missObjRate (c : Weights) (sampleRate blkRate missRate : ℝ) : ℝ :=
  ((c.missed : ℝ) * sampleRate + (c.discontinuities : ℝ) * blkRate) * missRate

/-- The longest wait of a block for the parity of its group of `k` blocks: `k - 1` capture blocks at
the slowest clock. -/
def parityWait {H : Type} {R : ℕ} (m : Told H R) (k : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * ((m.devBlockSize none : ℝ) / m.rate * Real.exp m.clockTolerance)

/-- Honest per-block miss rate for **Pure Uncoded ARQ** with `M_retx` rounds
(`1 * p_out_long` on long outages, `p_out_short * r_arq ^ M_retx` on short bursts). -/
def pureArqMissRateHonest (p_out_long p_out_short q p_sys_late r_arq : ℝ) (M_retx : ℕ) : ℝ :=
  p_out_long + p_out_short * r_arq ^ M_retx
    + (1 - p_out_long - p_out_short) * ((1 - q) * p_sys_late + q * r_arq ^ M_retx)

/-- Honest per-block miss rate for **Pure Non-ARQ Systematic MDS FEC**
(`1 * p_out_long + 1 * p_out_short` on outages, parity recovery on clean drops). -/
def pureFecMissRateHonest (p_out_long p_out_short q p_sys_late r_fec : ℝ) : ℝ :=
  p_out_long + p_out_short
    + (1 - p_out_long - p_out_short) * ((1 - q) * p_sys_late + q * r_fec)

/-- Honest per-block miss rate for **Hybrid Systematic MDS FEC + Fast ARQ**
with the exact same `M_retx`, `1 * p_out_long`, `p_out_short * r_arq ^ M_retx`,
and parity failure `r_fec`. -/
def hybridMissRateHonest (p_out_long p_out_short q p_sys_late r_fec r_arq : ℝ) (M_retx : ℕ) : ℝ :=
  p_out_long + p_out_short * r_arq ^ M_retx
    + (1 - p_out_long - p_out_short) * ((1 - q) * p_sys_late + q * (r_fec * r_arq ^ M_retx))

/-- Exact miss-rate advantage of Hybrid over Pure Uncoded ARQ (`p_out_long` and
`p_out_short * r_arq ^ M_retx` cancel identically). -/
theorem pureArq_sub_hybrid_eq (p_out_long p_out_short q p_sys_late r_fec r_arq : ℝ) (M_retx : ℕ) :
    pureArqMissRateHonest p_out_long p_out_short q p_sys_late r_arq M_retx
      - hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
    = (1 - p_out_long - p_out_short) * q * (1 - r_fec) * r_arq ^ M_retx := by
  unfold pureArqMissRateHonest hybridMissRateHonest; ring

/-- Exact miss-rate advantage of Hybrid over Pure Non-ARQ MDS FEC (`p_out_long`
cancels identically). -/
theorem pureFec_sub_hybrid_eq (p_out_long p_out_short q p_sys_late r_fec r_arq : ℝ) (M_retx : ℕ) :
    pureFecMissRateHonest p_out_long p_out_short q p_sys_late r_fec
      - hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
    = (p_out_short + (1 - p_out_long - p_out_short) * q * r_fec) * (1 - r_arq ^ M_retx) := by
  unfold pureFecMissRateHonest hybridMissRateHonest; ring

/-- **Honest Apples-to-Apples Hybrid Dominance Theorem
(`honest_hybrid_dominates_pureFec_and_pureArq`):**
under 100% identical physical parameters `(p_out_long, p_out_short, q, p_sys_late,
r_fec, r_arq, M_retx)` with `M_retx ≥ 1`, Hybrid strictly beats both Pure Uncoded
ARQ and Pure Non-ARQ MDS FEC in raw miss rate and in `missObjRate`. -/
theorem honest_hybrid_dominates_pureFec_and_pureArq
    (c : Weights) (sampleRate blkRate : ℝ)
    (hw_pos : 0 < (c.missed : ℝ) * sampleRate + (c.discontinuities : ℝ) * blkRate)
    {p_out_long p_out_short q p_sys_late r_fec r_arq : ℝ} {M_retx : ℕ}
    (hM : 1 ≤ M_retx) (hclean : p_out_long + p_out_short < 1)
    (hshort_nn : 0 ≤ p_out_short) (hq0 : 0 < q)
    (hrfec_nn : 0 ≤ r_fec) (hrfec_lt1 : r_fec < 1)
    (hrarq0 : 0 < r_arq) (hrarq_lt1 : r_arq < 1)
    (hactive : 0 < p_out_short ∨ 0 < r_fec) :
    (hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
        < pureArqMissRateHonest p_out_long p_out_short q p_sys_late r_arq M_retx
      ∧ missObjRate c sampleRate blkRate
          (hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx)
        < missObjRate c sampleRate blkRate
          (pureArqMissRateHonest p_out_long p_out_short q p_sys_late r_arq M_retx))
    ∧ (hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
        < pureFecMissRateHonest p_out_long p_out_short q p_sys_late r_fec
      ∧ missObjRate c sampleRate blkRate
          (hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx)
        < missObjRate c sampleRate blkRate
          (pureFecMissRateHonest p_out_long p_out_short q p_sys_late r_fec)) := by
  have hclean_pos : 0 < 1 - p_out_long - p_out_short := by linarith only [hclean]
  have hr_pow_lt1 : r_arq ^ M_retx < 1 :=
    (pow_le_pow_of_le_one hrarq0.le hrarq_lt1.le hM).trans_lt (by simpa using hrarq_lt1)
  have hlt_arq : hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
      < pureArqMissRateHonest p_out_long p_out_short q p_sys_late r_arq M_retx := by
    have hdiff := pureArq_sub_hybrid_eq p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
    have hpos : 0 < (1 - p_out_long - p_out_short) * q * (1 - r_fec) * r_arq ^ M_retx :=
      mul_pos (mul_pos (mul_pos hclean_pos hq0) (sub_pos.mpr hrfec_lt1)) (pow_pos hrarq0 M_retx)
    linarith only [hdiff, hpos]
  have hlt_fec : hybridMissRateHonest p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
      < pureFecMissRateHonest p_out_long p_out_short q p_sys_late r_fec := by
    have hdiff := pureFec_sub_hybrid_eq p_out_long p_out_short q p_sys_late r_fec r_arq M_retx
    have hfac : 0 < p_out_short + (1 - p_out_long - p_out_short) * q * r_fec := by
      rcases hactive with hs | hf
      · exact add_pos_of_pos_of_nonneg hs (mul_nonneg (mul_nonneg hclean_pos.le hq0.le) hrfec_nn)
      · exact add_pos_of_nonneg_of_pos hshort_nn (mul_pos (mul_pos hclean_pos hq0) hf)
    linarith only [hdiff, mul_pos hfac (sub_pos.mpr hr_pow_lt1)]
  exact ⟨⟨hlt_arq, mul_lt_mul_of_pos_left hlt_arq hw_pos⟩,
    ⟨hlt_fec, mul_lt_mul_of_pos_left hlt_fec hw_pos⟩⟩

/-- **Drop-only `2 q³` scaling (`dropOnly_hybrid_le_two_q_cube`):**
with zero outages and zero jitter, `(2, 1)` Hybrid + 1-round ARQ misses with
exact rate `q ^ 3 * (2 - q) ≤ 2 * q ^ 3` vs `q ^ 2` for Pure 1-round ARQ. -/
theorem dropOnly_hybrid_le_two_q_cube {q : ℝ} (hq0 : 0 ≤ q) :
    hybridMissRateHonest 0 0 q 0 (fecParityFailProb 2 q 0) (arqRoundFailProb q 0) 1
        = q ^ 3 * (2 - q)
      ∧ hybridMissRateHonest 0 0 q 0 (fecParityFailProb 2 q 0) (arqRoundFailProb q 0) 1
        ≤ 2 * q ^ 3
      ∧ pureArqMissRateHonest 0 0 q 0 (arqRoundFailProb q 0) 1 = q ^ 2 := by
  have heq : hybridMissRateHonest 0 0 q 0 (fecParityFailProb 2 q 0) (arqRoundFailProb q 0) 1
      = q ^ 3 * (2 - q) := by unfold hybridMissRateHonest fecParityFailProb arqRoundFailProb; ring
  refine ⟨heq, by rw [heq]; nlinarith only [pow_nonneg hq0 3, pow_nonneg hq0 4], by
    unfold pureArqMissRateHonest arqRoundFailProb; ring⟩

/-- Exponential jitter tail with rate `rate_jit`: `1` for `x ≤ 0`,
`exp (-rate_jit * x)` for `x > 0`. -/
def expJitterTail (rate_jit x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else Real.exp (-rate_jit * x)

private theorem exp_wifi_helpers :
    Real.exp (-(1 / 2 : ℝ)) ≤ 8 / 13
      ∧ (1 / 34 : ℝ) < Real.exp (-(7 / 2 : ℝ))
      ∧ (1 / 150 : ℝ) < Real.exp (-5) := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by
      have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith only [h]
    rw [Real.exp_neg]; have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 13 / 8) h1
    norm_num at h2; exact h2
  · have h7 : Real.exp 7 < 1156 := by
      rw [show Real.exp 7 = Real.exp 1 ^ 7 by rw [← Real.exp_natCast_mul]; norm_num]
      exact lt_trans (pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num : 7 ≠ 0)) (by norm_num)
    have hsq : Real.exp (7 / 2 : ℝ) ^ 2 < 34 ^ 2 := by
      rw [sq, ← Real.exp_add, show (7 / 2 : ℝ) + 7 / 2 = 7 by norm_num]; linarith only [h7]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) (by nlinarith only [hsq, Real.exp_pos (7 / 2 : ℝ)])
  · have h5 : Real.exp 5 < 150 := by
      rw [show Real.exp 5 = Real.exp 1 ^ 5 by rw [← Real.exp_natCast_mul]; norm_num]
      exact lt_trans (pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num : 5 ≠ 0)) (by norm_num)
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos _) h5

private theorem wifi_tail_bounds {H : Type} {R : ℕ} (m : Told H R)
    (hrate : m.rate = 48000) (hbs : m.devBlockSize none = 512)
    (hκ : m.clockTolerance ≤ 1 / 10000) :
    (0 : ℝ) ≤ expJitterTail 500 (1 / 40 - 3 / 500)
      ∧ expJitterTail 500 (1 / 40 - 3 / 500) < 1 / 10000
      ∧ expJitterTail 500 (1 / 40 - 3 / 500 - parityWait m 2) ≤ 1 / 50
      ∧ (1 / 150 : ℝ) < expJitterTail 500 (1 / 40 - 3 / 500 - parityWait m 2)
      ∧ expJitterTail 500 (1 / 40 - 3 / 500 - 3 / 250) < 34 / 1000
      ∧ (1 / 34 : ℝ) < expJitterTail 500 (1 / 40 - 3 / 500 - 3 / 250) := by
  have ⟨hexp_half, hexp_72, hexp_5⟩ := exp_wifi_helpers
  have hlag_eq : parityWait m 2 = (4 / 375 : ℝ) * Real.exp m.clockTolerance := by
    unfold parityWait
    rw [hbs, hrate]; norm_num
  have hexp_κ_hi : Real.exp (1 / 10000) ≤ 10000 / 9999 := by
    have h1 : (9999 / 10000 : ℝ) ≤ Real.exp (-(1 / 10000 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(1 / 10000 : ℝ))]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 9999 / 10000) h1
    rw [← Real.exp_neg, neg_neg] at h2; norm_num at h2; exact h2
  have hlag_lo : (4 / 375 : ℝ) ≤ parityWait m 2 := by
    rw [hlag_eq]; linarith only [Real.one_le_exp m.clockTolerance_nonneg]
  have hlag_hi : parityWait m 2 ≤ 1067 / 100_000 := by
    rw [hlag_eq]; linarith only [hexp_κ_hi, Real.exp_le_exp.mpr hκ]
  refine ⟨by unfold expJitterTail; split_ifs <;> positivity, ?_, ?_, ?_, ?_, ?_⟩
  · unfold expJitterTail; rw [ite_eq_right (by norm_num : ¬ ((1 / 40 : ℝ) - 3 / 500 ≤ 0)),
      show Real.exp (-500 * (1 / 40 - 3 / 500)) = Real.exp (-(1 / 2 : ℝ)) ^ 19 by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 19).trans_lt (by norm_num)
  · unfold expJitterTail; rw [ite_eq_right (by linarith only [hlag_hi])]
    exact (Real.exp_le_exp.mpr (show -500 * (1 / 40 - 3 / 500 - parityWait m 2) ≤ -4 by
      linarith only [hlag_hi])).trans
        ((exp_neg_le_expNegUpper (n := 10) (by norm_num) (by norm_num)).trans (by
          norm_num [expNegUpper, Finset.sum_range_succ, Nat.factorial]))
  · unfold expJitterTail; rw [ite_eq_right (by linarith only [hlag_hi])]
    exact hexp_5.trans_le (Real.exp_le_exp.mpr (by linarith only [hlag_lo]))
  · unfold expJitterTail
    rw [ite_eq_right (by norm_num : ¬ ((1 / 40 : ℝ) - 3 / 500 - 3 / 250 ≤ 0)),
      show Real.exp (-500 * (1 / 40 - 3 / 500 - 3 / 250)) = Real.exp (-(1 / 2 : ℝ)) ^ 7 by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 7).trans_lt (by norm_num)
  · unfold expJitterTail
    rw [ite_eq_right (by norm_num : ¬ ((1 / 40 : ℝ) - 3 / 500 - 3 / 250 ≤ 0)),
      show -500 * ((1 / 40 : ℝ) - 3 / 500 - 3 / 250) = -(7 / 2 : ℝ) by norm_num]
    exact hexp_72

/-- **One evaluation at illustrative parameters (`honest_wifi_tight_hybrid_witness`):**
at `48 kHz`, `512`-sample blocks, a clock tolerance of at most `100 ppm`, `L_buf = 25 ms`,
`RTT = 12 ms`, `d_ow = 6 ms`, `M_retx = 1`, `k = 2`, `q = 2%`, `Exp(500)`
jitter, `p_out_short = 0.1%`, `p_out_long = 0.01%`, deducting `parityWait m 2`, the three formulas
give `h_miss < 35e-5`, `a_miss > 110e-5`, `f_miss > 200e-5`, and the hybrid has the smallest
`missObjRate` for every `c : Weights` with a positive weight of losses. The loss, the outages and
the round trip are not those of a deployment of `Regimes`: there a Wi-Fi link drops 1% of the
packets, has a least round trip of 8 ms and is in an outage 0.75% of the time, mostly one longer
than 25 ms. -/
theorem honest_wifi_tight_hybrid_witness {H : Type} {R : ℕ} (m : Told H R)
    (hrate : m.rate = 48000) (hbs : m.devBlockSize none = 512)
    (hκ : m.clockTolerance ≤ 1 / 10000)
    (c : Weights) (sampleRate blkRate : ℝ)
    (hw_pos : 0 < (c.missed : ℝ) * sampleRate + (c.discontinuities : ℝ) * blkRate) :
    let L_buf : ℝ := 1 / 40
    let RTT : ℝ := 3 / 250
    let d_ow : ℝ := 3 / 500
    let q : ℝ := 1 / 50
    let p_out_short : ℝ := 1 / 1000
    let p_out_long : ℝ := 1 / 10000
    let p_sys : ℝ := expJitterTail 500 (L_buf - d_ow)
    let p_par : ℝ := expJitterTail 500 (L_buf - d_ow - parityWait m 2)
    let p_arq : ℝ := expJitterTail 500 (L_buf - d_ow - RTT)
    let r_fec : ℝ := fecParityFailProb 2 q p_par
    let r_arq : ℝ := arqRoundFailProb q p_arq
    let h_miss := hybridMissRateHonest p_out_long p_out_short q p_sys r_fec r_arq 1
    let a_miss := pureArqMissRateHonest p_out_long p_out_short q p_sys r_arq 1
    let f_miss := pureFecMissRateHonest p_out_long p_out_short q p_sys r_fec
    h_miss < 35 / 100_000
      ∧ 110 / 100_000 < a_miss
      ∧ 200 / 100_000 < f_miss
      ∧ missObjRate c sampleRate blkRate h_miss
          < missObjRate c sampleRate blkRate a_miss
      ∧ missObjRate c sampleRate blkRate h_miss
          < missObjRate c sampleRate blkRate f_miss := by
  have ⟨hpsys_lo, hpsys_hi, hppar_hi, hppar_lo, hparq_hi, hparq_lo⟩ :=
    wifi_tail_bounds m hrate hbs hκ
  dsimp only
  set p_sys := expJitterTail 500 (1 / 40 - 3 / 500)
  set p_par := expJitterTail 500 (1 / 40 - 3 / 500 - parityWait m 2)
  set p_arq := expJitterTail 500 (1 / 40 - 3 / 500 - 3 / 250)
  set r_fec := fecParityFailProb 2 (1 / 50) p_par
  set r_arq := arqRoundFailProb (1 / 50) p_arq
  have hf_hi : r_fec ≤ 6 / 100 := by unfold r_fec fecParityFailProb; nlinarith only [hppar_hi]
  have hf_lo : 46 / 1000 < r_fec := by unfold r_fec fecParityFailProb; nlinarith only [hppar_lo]
  have ha_hi : r_arq < 54 / 1000 := by unfold r_arq arqRoundFailProb; nlinarith only [hparq_hi]
  have ha_lo : 48 / 1000 < r_arq := by unfold r_arq arqRoundFailProb; nlinarith only [hparq_lo]
  have hh_ub : hybridMissRateHonest (1 / 10000) (1 / 1000) (1 / 50) p_sys r_fec r_arq 1
      < 35 / 100_000 := by
    unfold hybridMissRateHonest; rw [pow_one]
    have hp := mul_le_mul hf_hi ha_hi.le (by linarith only [ha_lo]) (by norm_num)
    linarith only [hpsys_hi, ha_hi, hp]
  have ha_lb : 110 / 100_000
      < pureArqMissRateHonest (1 / 10000) (1 / 1000) (1 / 50) p_sys r_arq 1 := by
    unfold pureArqMissRateHonest; rw [pow_one]; linarith only [hpsys_lo, ha_lo]
  have hf_lb : 200 / 100_000
      < pureFecMissRateHonest (1 / 10000) (1 / 1000) (1 / 50) p_sys r_fec := by
    unfold pureFecMissRateHonest; linarith only [hpsys_lo, hf_lo]
  exact ⟨hh_ub, ha_lb, hf_lb, mul_lt_mul_of_pos_left (by linarith only [hh_ub, ha_lb]) hw_pos,
    mul_lt_mul_of_pos_left (by linarith only [hh_ub, hf_lb]) hw_pos⟩

end HonestHybridFecArq

end Unisono.Solutions.Adaptive
