-- SPDX-License-Identifier: AGPL-3.0-only
module
import Mathlib.Algebra.Order.Chebyshev
public import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# Exact Sender-Clock Reference, Sharp Level-Sync Spread & Closed-Loop Device `L²` Bounds (`UnifiedTightDevL2`)

The sender reference and device estimates control individual sync, latency, tracking, and missed-sample terms.

1. **Section 1 (`ExactSenderRefAndLevelSync`):**
   - `exists_senderClock_eq` and `synced_endpoint_sub_senderRef_le`: exact common sender-clock
     reference `m : Time` (`r_s m = r_s (capture n) + meanL`), eliminating `(exp κ - 1) * e.lv r`
     identically in `syncCost_le_avg_sq_sub`,
   - `chooseLevelsHyst_sync_quad_le`: exact quadratic-completion level-spread bound
     `syncQuadraticCost w.sync b H_hyst + drainSpread` with a separate forecast-independent ceiling,
   - Population-dependent Minkowski `L²` clock-rate bounds (`fpHostLogRateSq`,
     `unified_hostPairClockRate_sq_lintegral_le`, `unified_devClockRateEnv_sq_lintegral_le`),
   - `card_covered_in_block_le`: exact deterministic combinatorial bound
     `#{n : k(n) ∈ block b} ≤ outBlock * (1 + u) + 1` (zero mute exceptions).
2. **Section 2 (`SafeDevClampsAndOutlierBounds`):**
   - `abs_safeDevReport_sub_le_of_mem` (1-Lipschitz projection),
   - Deterministic hardware-DMA timestamp containment `cap_t0_mem_safeCapReport_Icc`,
     `capRead_mem_clamp_Icc`, and `out_t0_mem_safeOutReport_Icc` (zero `hostPaused`/`cbJitter`
     clipping on every kept capture block and every non-xrun playback block),
   - `TimestampOutliers` bounds a majority of corrupted reports at clock-selected times
     across arbitrary switches. `outlierMajority_isLeast` compares the whole family of
     factorial bounds, including the probability cap one.
3. **Sibling module `UnifiedTightDevMoments`:**
   - Builds Sections 3–4 (`lintegral_pow6_gaussianReal_eq`, `gpErr` `L^6` window max, `devBiasStep`,
     `pBias * backlog (hostPaused)`, and closed-loop `longRun` `L²` bounds for `outDev` and
     `capDev + capRef`) on top of this module.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_out_sub_bounds unifiedWorld_capture_sub_bounds lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp hasLaw_dynCoord_fp lintegral_unified_fst lintegral_unified_regimeExp_eq hasLaw_unified_dynCoord indepFun_unified_dynCoord fp_measurable_hostRegime unitUniform_Iio_le_fp sigmoid_le_exp_pow)

open Unisono.Solutions.Adaptive.Unified (lintegral_sq_add_le_sqrt_add iIndepFun_dynCoords_fp)

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

private theorem measurable_hyperRegimeEval {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m : ℤ, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 := by
  have hcur : Measurable fun q : ℤ × HyperSpace H R => Z q.1 q.2 :=
    measurable_from_prod_countable_right fun m => hZ m
  exact hcur.comp (hM.prodMk measurable_fst)

private theorem lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left hfa, ih hft]

/-- Raw moment of any lognormal scale, including clock amplitudes and switching intensities. -/
def scaleMoment (law : Unisono.Spec.Scale ℝ) (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) * Real.log law.median + ((n : ℝ) * law.logSd)^2 / 2)

theorem scaleMoment_pos (law : Unisono.Spec.Scale ℝ) (n : ℕ) :
    0 < scaleMoment law n := Real.exp_pos _

theorem scaleMoment_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (law : Unisono.Spec.Scale ℝ) {z : Ω → ℝ} (hz : HasLaw z (gaussianReal 0 1) μ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (PathSample.logNorm (Real.log law.median) law.logSd (z ω) ^ n) ∂μ =
      ENNReal.ofReal (scaleMoment law n) := by
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (Real.log law.median + law.logSd * x) ^ n)
  have hm : Measurable f := by unfold f; fun_prop
  exact (hz.lintegral_comp hm.aemeasurable).trans (logNorm_lintegral_pow_eq _ _ n)

/-! ## Section 1: Exact Common Sender-Clock Reference, Quadratic Level-Sync Spread & Sharp Clock `L²` -/

section ExactSenderRefAndLevelSync

open scoped Classical
variable [DecidableEq H]

/-- Surjectivity of every host clock reading in `UnifiedWorld`: since `read` is continuous and
satisfies `exp(-κ) * (b - a) ≤ read b - read a`, it hits every real value `y : ℝ`. -/
theorem exists_hostClock_eq [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (h : H) (y : ℝ) :
    ∃ m : Time, ((unifiedWorld dep p).clock h).read m = y := by
  set f : Time → ℝ := ((unifiedWorld dep p).clock h).read
  have hcont : Continuous f := ((unifiedWorld dep p).clock h).continuous
  set eM : ℝ := Real.exp (-maxClockLogRate)
  have heM_pos : 0 < eM := Real.exp_pos _
  set R_hi : ℝ := max 0 ((y - f 0) / eM)
  set R_lo : ℝ := min 0 ((y - f 0) / eM)
  have hlo_le_hi : R_lo ≤ R_hi := (min_le_left _ _).trans (le_max_left _ _)
  have hf_hi : y ≤ f R_hi := by
    have h0 : 0 ≤ R_hi := le_max_left _ _
    have hsub := (unifiedWorld_clock_sub_bounds dep p h h0).1
    have hge : (y - f 0) / eM ≤ R_hi := le_max_right _ _
    have hmul : y - f 0 ≤ eM * R_hi := by
      have := mul_le_mul_of_nonneg_left hge heM_pos.le
      rwa [mul_div_cancel₀ _ heM_pos.ne'] at this
    change eM * (R_hi - 0) ≤ f R_hi - f 0 at hsub
    linarith
  have hf_lo : f R_lo ≤ y := by
    have h0 : R_lo ≤ 0 := min_le_left _ _
    have hsub := (unifiedWorld_clock_sub_bounds dep p h h0).1
    have hle : R_lo ≤ (y - f 0) / eM := min_le_right _ _
    have hmul : eM * R_lo ≤ y - f 0 := by
      have := mul_le_mul_of_nonneg_left hle heM_pos.le
      rwa [mul_div_cancel₀ _ heM_pos.ne'] at this
    change eM * (0 - R_lo) ≤ f 0 - f R_lo at hsub
    linarith
  have hmem : y ∈ Set.Icc (f R_lo) (f R_hi) := ⟨hf_lo, hf_hi⟩
  have hsub := intermediate_value_Icc hlo_le_hi hcont.continuousOn
  obtain ⟨m, _, hm⟩ := hsub hmem
  exact ⟨m, hm⟩

/-- **Exact common sender-clock reference error bound (`synced_endpoint_sub_senderRef_le`):**
comparing any played frame `t` against the exact sender-clock reference `m : Time` solving
`r_s m = r_s (capture n) + meanL` eliminates `(exp κ - 1) * e.lv r` identically to `0`! -/
theorem synced_endpoint_sub_senderRef_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    {t outK capN m : Time} {syncedOut capTimeX lvR meanL eSync eDevR eDevS eLqr : ℝ}
    (hm : ((unifiedWorld dep p).clock dep.sender).read m
      = ((unifiedWorld dep p).clock dep.sender).read capN + meanL)
    (ht_cl : |t - outK| ≤ Real.exp maxClockLogRate / dep.rate)
    (hsy : |syncedOut - ((unifiedWorld dep p).clock dep.sender).read outK| ≤ eSync + eDevR)
    (hcp : |capTimeX - ((unifiedWorld dep p).clock dep.sender).read capN| ≤ eDevS)
    (hlqr : |(syncedOut - capTimeX) - lvR| ≤ eLqr) :
    |t - m|
      ≤ Real.exp maxClockLogRate * (|lvR - meanL| + eSync + eDevR + eDevS + eLqr)
        + Real.exp maxClockLogRate / dep.rate := by
  set rs := ((unifiedWorld dep p).clock dep.sender).read
  have hrs_diff : |rs outK - rs m| ≤ |lvR - meanL| + eSync + eDevR + eDevS + eLqr := by
    have hid : rs outK - rs m
        = (lvR - meanL) - (syncedOut - rs outK) + (capTimeX - rs capN)
          + ((syncedOut - capTimeX) - lvR) := by
      rw [hm]; ring
    rw [hid]
    have h1 := abs_add_le
      (((lvR - meanL) - (syncedOut - rs outK)) + (capTimeX - rs capN))
      ((syncedOut - capTimeX) - lvR)
    have h2 := abs_add_le
      ((lvR - meanL) - (syncedOut - rs outK))
      (capTimeX - rs capN)
    have h3 := abs_sub (lvR - meanL) (syncedOut - rs outK)
    linarith
  have hout_m : |outK - m| ≤ Real.exp maxClockLogRate * |rs outK - rs m| := by
    have he_inv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    rcases le_total m outK with hle | hle
    · have hlo := (unifiedWorld_clock_sub_bounds dep p dep.sender hle).1
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
      rw [← mul_assoc, he_inv, one_mul] at hmul
      have hrs_nn : 0 ≤ rs outK - rs m :=
        sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone hle)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hrs_nn]
      exact hmul
    · have hlo := (unifiedWorld_clock_sub_bounds dep p dep.sender hle).1
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
      rw [← mul_assoc, he_inv, one_mul] at hmul
      have hrs_nn : 0 ≤ rs m - rs outK :=
        sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone hle)
      rw [abs_sub_comm outK m, abs_sub_comm (rs outK) (rs m),
        abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hrs_nn]
      exact hmul
  have htri : |t - m| ≤ |outK - m| + |t - outK| := by
    have : t - m = (outK - m) + (t - outK) := by ring
    rw [this]; exact abs_add_le _ _
  have hscale := mul_le_mul_of_nonneg_left hrs_diff (Real.exp_pos maxClockLogRate).le
  linarith

/-- Squared positive root after scaling the deviation by the square
root of the synchronization weight. -/
def syncQuadraticCost (a b h : ℝ) : ℝ :=
  let t := b / (2 * Real.sqrt a)
  (t + Real.sqrt (t^2 + h))^2

omit [DecidableEq H] in
theorem syncQuadraticCost_mono {a b h k : ℝ} (hb : 0 ≤ b) (hh : h ≤ k) :
    syncQuadraticCost a b h ≤ syncQuadraticCost a b k := by
  unfold syncQuadraticCost
  dsimp only
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (Real.sqrt_le_sqrt (add_le_add le_rfl hh))) 2

omit [DecidableEq H] in
/-- Complete the square before taking the root so that the slope and
hold price enter the same quadratic inequality. -/
theorem quad_le_of_sq_le_linear_add {a b h S : ℝ} (ha : 0 < a)
    (hS : 0 ≤ S) (hle : a * S ^ 2 ≤ b * S + h) :
    a * S ^ 2 ≤ syncQuadraticCost a b h := by
  let t := b / (2 * Real.sqrt a)
  have hsa := Real.sqrt_pos.mpr ha
  have cross : 2 * (Real.sqrt a * S) * t = b * S := by
    dsimp only [t]
    field_simp
  have hs : (Real.sqrt a * S - t)^2 ≤ t^2 + h := by
    rw [sub_sq, mul_pow, Real.sq_sqrt ha.le, cross]
    linarith only [hle]
  have hu := sub_le_iff_le_add'.mp (Real.le_sqrt_of_sq_le hs)
  have hn := pow_le_pow_left₀ (mul_nonneg hsa.le hS) hu 2
  rw [mul_pow, Real.sq_sqrt ha.le] at hn
  exact hn

omit [DecidableEq H] in
/-- Exact variance-to-max-gap Cauchy-Schwarz inequality on `Fin R`: for any `R ≥ 1`, any
`L : Fin R → ℝ`, `Lmax := sup'_r L r`, and any center `m : ℝ`:
`(∑ r, (Lmax - L r))² ≤ R * (R - 1) * ∑ r, (L r - m)²`. -/
theorem sum_max_sub_sq_le_card_mul_pred_var (hR : 0 < R) (L : Fin R → ℝ) (m : ℝ) :
    let hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    let Lmax := Finset.univ.sup' hne L
    (∑ r : Fin R, (Lmax - L r)) ^ 2
      ≤ (R : ℝ) * ((R - 1 : ℕ) : ℝ) * ∑ r : Fin R, (L r - m) ^ 2 := by
  intro hne Lmax
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set avg : ℝ := (∑ r : Fin R, L r) / (R : ℝ)
  have hvar_min : ∑ r : Fin R, (L r - avg) ^ 2 ≤ ∑ r : Fin R, (L r - m) ^ 2 := by
    have hid : ∑ r : Fin R, (L r - m) ^ 2
        = (∑ r : Fin R, (L r - avg) ^ 2) + (R : ℝ) * (avg - m) ^ 2 := by
      have hpt : ∀ r : Fin R, (L r - m) ^ 2
          = (L r - avg) ^ 2 + 2 * (avg - m) * (L r - avg) + (avg - m) ^ 2 := fun r => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hzero : (∑ r : Fin R, L r) - (R : ℝ) * avg = 0 := by
        dsimp only [avg]; field_simp [hR_pos.ne']; ring
      rw [hzero]; ring
    linarith [mul_nonneg hR_pos.le (sq_nonneg (avg - m))]
  obtain ⟨rStar, _, hrStar⟩ := Finset.exists_mem_eq_sup' hne L
  have hsum_eq : ∑ r : Fin R, (Lmax - L r) = (R : ℝ) * (L rStar - avg) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [Lmax, avg]; rw [hrStar]; field_simp [hR_pos.ne']
  rw [hsum_eq]
  by_cases hR1 : R = 1
  · subst hR1
    have h0 : L rStar - avg = 0 := by
      have hr0 : rStar = 0 := Subsingleton.elim _ _
      subst hr0; simp [avg]
    rw [h0, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]; simp
  · have hR2 : 2 ≤ R := by omega
    set S_er := (Finset.univ : Finset (Fin R)).erase rStar
    have hcard_er : S_er.card = R - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ rStar), Finset.card_univ, Fintype.card_fin]
    have hsum_er : ∑ r ∈ S_er, (avg - L r) = L rStar - avg := by
      have htot : ∑ r : Fin R, (L r - avg) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp only [avg]; field_simp [hR_pos.ne']; ring
      have hadd := Finset.add_sum_erase Finset.univ (fun r => L r - avg) (Finset.mem_univ rStar)
      have hneg : ∑ r ∈ S_er, (avg - L r) = -(∑ r ∈ S_er, (L r - avg)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hcs : (L rStar - avg) ^ 2 ≤ ((R - 1 : ℕ) : ℝ) * ∑ r ∈ S_er, (L r - avg) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := S_er) (f := fun r => avg - L r)
      rw [hsum_er, hcard_er] at h1
      have hsq : ∑ r ∈ S_er, (avg - L r) ^ 2 = ∑ r ∈ S_er, (L r - avg) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rwa [hsq] at h1
    have hvar_split : ∑ r ∈ S_er, (L r - avg) ^ 2
        = (∑ r : Fin R, (L r - avg) ^ 2) - (L rStar - avg) ^ 2 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun r => (L r - avg) ^ 2) (Finset.mem_univ rStar)
      linarith
    rw [hvar_split] at hcs
    have hRsub : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ R)]; push_cast; ring
    have hbound : (R : ℝ) * (L rStar - avg) ^ 2 ≤ ((R - 1 : ℕ) : ℝ) * ∑ r : Fin R, (L r - avg) ^ 2 := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hbound hR_pos.le
    calc ((R : ℝ) * (L rStar - avg)) ^ 2
        = (R : ℝ) * ((R : ℝ) * (L rStar - avg) ^ 2) := by ring
      _ ≤ (R : ℝ) * (((R - 1 : ℕ) : ℝ) * ∑ r : Fin R, (L r - avg) ^ 2) := hmul
      _ = (R : ℝ) * ((R - 1 : ℕ) : ℝ) * ∑ r : Fin R, (L r - avg) ^ 2 := by ring
      _ ≤ (R : ℝ) * ((R - 1 : ℕ) : ℝ) * ∑ r : Fin R, (L r - m) ^ 2 :=
            mul_le_mul_of_nonneg_left hvar_min (by positivity)

/-- Price the raw commands before applying the descent limiter. This
lets a pairwise diameter bound propagate without charging the old
spread again at every update. -/
theorem chooseLevelsHystRaw_sync_quad_le [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hR : 0 < R) (hmax : 0 < p.knobs.maxLat) (htgt_nn : 0 ≤ tgtLat) (hws : 0 < p.weights.sync)
    (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate) :
    let kn := p.knobs
    let w := p.weights
    let Lch := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
    let b := (w.latency + 2 * w.tracking * kn.maxLat) * Real.sqrt ((R : ℝ) * ((R - 1 : ℕ) : ℝ))
    let H_hyst := decisionHoldCharge cfg p edges tgtLat winStats prevLevels
    ∃ anchor : ℝ,
      ∑ r : Fin R, w.sync * (Lch r - anchor) ^ 2
        ≤ syncQuadraticCost w.sync b H_hyst := by
  intro kn w Lch b H_hyst
  let gN := max 1 kn.latGrid
  set missPen := w.missed * cfg.rate
  set probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
  set Lraw := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
  obtain ⟨jRaw, hjRaw⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgtLat winStats prevLevels hws.le
  obtain ⟨mRaw, _, heq_raw, _⟩ :=
    evalBayesErmScore_grid_eq cfg p probTab tgtLat hjRaw hmax hws.le
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  set jMax : ℕ := Finset.univ.sup' hne jRaw
  have hjMax_ge : ∀ r, jRaw r ≤ jMax := fun r => Finset.le_sup' jRaw (Finset.mem_univ r)
  have hjMax_le : jMax ≤ gN := Finset.sup'_le _ _ fun r _ => (hjRaw r).2
  set Lmax := gridPoint gN kn.maxLat jMax
  have hgp_mono : Monotone (gridPoint gN kn.maxLat) := fun x y hxy => by
    unfold gridPoint
    have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
    have hfx : 0 ≤ (x : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
    have hfxy : (x : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ (y : ℝ) / ((max 1 gN : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hgN_pos.le
    change kn.maxLat * (((x : ℝ) / _) * ((x : ℝ) / _)) ≤ kn.maxLat * (((y : ℝ) / _) * ((y : ℝ) / _))
    exact mul_le_mul_of_nonneg_left (mul_le_mul hfxy hfxy hfx (hfx.trans hfxy)) hmax.le
  have hgp_bounds : ∀ k ≤ gN, 0 ≤ gridPoint gN kn.maxLat k ∧ gridPoint gN kn.maxLat k ≤ kn.maxLat := by
    intro k hk
    unfold gridPoint
    have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
    have hf0 : 0 ≤ (k : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
    have hf1 : (k : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hgN_pos]; exact Nat.cast_le.mpr (hk.trans (le_max_right 1 gN))
    change 0 ≤ kn.maxLat * (((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)))
      ∧ kn.maxLat * (((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ))) ≤ kn.maxLat
    have hsq : ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hmax.le (mul_nonneg hf0 hf0), by nlinarith⟩
  have hLmax_eq : Lmax = Finset.univ.sup' hne Lraw := by
    apply le_antisymm
    · obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_sup' hne jRaw
      have : Lmax = Lraw r0 := by dsimp only [Lmax, jMax, Lraw]; rw [hr0, (hjRaw r0).1]
      rw [this]; exact Finset.le_sup' Lraw (Finset.mem_univ r0)
    · refine Finset.sup'_le _ _ fun r _ => ?_
      dsimp only [Lraw, Lmax]; rw [(hjRaw r).1]; exact hgp_mono (hjMax_ge r)
  have hscore : evalBayesErmScore cfg p probTab tgtLat Lraw
      ≤ ∑ r : Fin R, (w.sync * (Lmax - Lmax) ^ 2 + w.latency * Lmax + w.tracking * (Lmax - tgtLat) ^ 2
            + missPen * (probTab r).getD jMax 1)
        + H_hyst := by
    refine (chooseLevelsHystRaw_score_le cfg p edges tgtLat winStats prevLevels).trans
      (add_le_add ?_ le_rfl)
    exact chooseBayesErm_le_any_grid cfg p edges tgtLat winStats hjMax_le (fun _ => hjMax_le) hmax hws.le
  rw [heq_raw] at hscore
  have hper : ∀ r : Fin R,
      w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2
        ≤ (w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2 + w.latency * Lraw r
              + w.tracking * (Lraw r - tgtLat) ^ 2 + missPen * (probTab r).getD (jRaw r) 1)
          - (w.sync * (Lmax - Lmax) ^ 2 + w.latency * Lmax + w.tracking * (Lmax - tgtLat) ^ 2
              + missPen * (probTab r).getD jMax 1)
          + (w.latency + 2 * w.tracking * kn.maxLat) * (Lmax - Lraw r) := by
    intro r
    have hLr_b : 0 ≤ Lraw r ∧ Lraw r ≤ kn.maxLat := by
      dsimp only [Lraw]; rw [(hjRaw r).1]; exact hgp_bounds (jRaw r) (hjRaw r).2
    have hLm_b : 0 ≤ Lmax ∧ Lmax ≤ kn.maxLat := hgp_bounds jMax hjMax_le
    have hdiff_nn : 0 ≤ Lmax - Lraw r := by
      dsimp only [Lraw, Lmax]; rw [(hjRaw r).1]; exact sub_nonneg.mpr (hgp_mono (hjMax_ge r))
    have hprob_le : (probTab r).getD jMax 1 ≤ (probTab r).getD (jRaw r) 1 := by
      dsimp only [probTab]
      exact speakerMissFactor_antitone cfg p edges tgtLat r (winStats r) hmax (hjMax_ge r) hjMax_le
    have hmp_le : missPen * (probTab r).getD jMax 1 ≤ missPen * (probTab r).getD (jRaw r) 1 :=
      mul_le_mul_of_nonneg_left hprob_le hmp
    have htrk_diff : (Lmax - tgtLat) ^ 2 - (Lraw r - tgtLat) ^ 2
        ≤ 2 * kn.maxLat * (Lmax - Lraw r) := by
      have hid : (Lmax - tgtLat) ^ 2 - (Lraw r - tgtLat) ^ 2
          = (Lmax - Lraw r) * (Lmax + Lraw r - 2 * tgtLat) := by ring
      rw [hid]; nlinarith
    have hwt_le : w.tracking * ((Lmax - tgtLat) ^ 2 - (Lraw r - tgtLat) ^ 2)
        ≤ w.tracking * (2 * kn.maxLat * (Lmax - Lraw r)) :=
      mul_le_mul_of_nonneg_left htrk_diff hwt
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
    nlinarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper r
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hpull : ∑ r : Fin R, (w.latency + 2 * w.tracking * kn.maxLat) * (Lmax - Lraw r)
      = (w.latency + 2 * w.tracking * kn.maxLat) * ∑ r : Fin R, (Lmax - Lraw r) :=
    (Finset.mul_sum _ _ _).symm
  rw [hpull] at hsum
  set V : ℝ := ∑ r : Fin R, (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2
  set S : ℝ := Real.sqrt V
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_gap_nn : 0 ≤ ∑ r : Fin R, (Lmax - Lraw r) :=
    Finset.sum_nonneg fun r _ => by
      dsimp only [Lraw, Lmax]; rw [(hjRaw r).1]; exact sub_nonneg.mpr (hgp_mono (hjMax_ge r))
  have hgap_le : ∑ r : Fin R, (Lmax - Lraw r)
      ≤ Real.sqrt ((R : ℝ) * ((R - 1 : ℕ) : ℝ)) * S := by
    have hsq := sum_max_sub_sq_le_card_mul_pred_var hR Lraw (gridPoint gN kn.maxLat mRaw)
    dsimp only at hsq
    have hsq' : (∑ r : Fin R, (Lmax - Lraw r)) ^ 2
        ≤ (R : ℝ) * ((R - 1 : ℕ) : ℝ) * V := by
      rwa [hLmax_eq]
    have hsr := Real.sqrt_le_sqrt hsq'
    rw [Real.sqrt_sq hsum_gap_nn, Real.sqrt_mul (by positivity)] at hsr
    exact hsr
  have hquad_in : w.sync * S ^ 2 ≤ b * S + H_hyst := by
    have hVS : w.sync * S ^ 2 = ∑ r : Fin R, w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2 := by
      rw [Real.sq_sqrt hV_nn, Finset.mul_sum]
    have hc_nn : 0 ≤ w.latency + 2 * w.tracking * kn.maxLat := by positivity
    have hmul_gap := mul_le_mul_of_nonneg_left hgap_le hc_nn
    have hb_eq : (w.latency + 2 * w.tracking * kn.maxLat)
        * (Real.sqrt ((R : ℝ) * ((R - 1 : ℕ) : ℝ)) * S) = b * S := by dsimp only [b]; ring
    rw [hb_eq] at hmul_gap
    have hsum_le : ∑ r : Fin R, w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2
        ≤ (w.latency + 2 * w.tracking * kn.maxLat) * (∑ r : Fin R, (Lmax - Lraw r)) + H_hyst := by
      simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hsum hscore
      dsimp only [Lraw, missPen, kn, w, gN] at hsum hscore ⊢
      linarith
    linarith
  have hraw_bd : ∑ r : Fin R, w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2
      ≤ syncQuadraticCost w.sync b H_hyst := by
    have hVS : w.sync * S ^ 2 = ∑ r : Fin R, w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2 := by
      rw [Real.sq_sqrt hV_nn, Finset.mul_sum]
    rw [← hVS]
    exact quad_le_of_sq_le_linear_add hws (Real.sqrt_nonneg _) hquad_in
  exact ⟨gridPoint gN kn.maxLat mRaw, hraw_bd⟩

/-- For positive sync weight, compare the proposals with their
common maximum and keep the signed latency and tracking differences. This gives
`∑ r, w.sync * (Lch r - a)² ≤ ((b / √w.sync) + √H_hyst)² + drainSpread`, where
`b = (w.latency + 2 * w.tracking * maxLat) * √(R * (R - 1))` and
`H_hyst` is the decision-specific hold charge. -/
theorem chooseLevelsHyst_sync_quad_le [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hR : 0 < R) (hmax : 0 < p.knobs.maxLat) (htgt_nn : 0 ≤ tgtLat) (hws : 0 < p.weights.sync)
    (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate) :
    let kn := p.knobs
    let w := p.weights
    let Lch := chooseLevelsHyst cfg p edges tgtLat winStats prevLevels
    let b := (w.latency + 2 * w.tracking * kn.maxLat) * Real.sqrt ((R : ℝ) * ((R - 1 : ℕ) : ℝ))
    let H_hyst := decisionHoldCharge cfg p edges tgtLat winStats prevLevels
    ∃ anchor : ℝ,
      ∑ r : Fin R, w.sync * (Lch r - anchor) ^ 2
        ≤ syncQuadraticCost w.sync b H_hyst + drainSpread cfg p prevLevels := by
  intro kn w Lch b H_hyst
  obtain ⟨anchor, hraw⟩ := chooseLevelsHystRaw_sync_quad_le cfg p edges tgtLat winStats prevLevels
    hR hmax htgt_nn hws hwl hwt hmp
  obtain ⟨a, ha⟩ := chooseLevelsHyst_sync_le_raw cfg p edges tgtLat winStats prevLevels anchor hws.le
  exact ⟨a, ha.trans (add_le_add hraw le_rfl)⟩

/-- Coarse version independent of the forecast and target. The command
history still enters through the possible rise and the spread of retained delays. -/
theorem chooseLevelsHyst_sync_quad_le_ceiling [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hR : 0 < R) (hmax : 0 < p.knobs.maxLat) (htgt_nn : 0 ≤ tgtLat) (hws : 0 < p.weights.sync)
    (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate)
    (hprice : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    let kn := p.knobs
    let w := p.weights
    let Lch := chooseLevelsHyst cfg p edges tgtLat winStats prevLevels
    let b := (w.latency + 2 * w.tracking * kn.maxLat) * Real.sqrt ((R : ℝ) * ((R - 1 : ℕ) : ℝ))
    let H_hyst := holdCeiling cfg p prevLevels
    ∃ anchor : ℝ,
      ∑ r : Fin R, w.sync * (Lch r - anchor) ^ 2
        ≤ syncQuadraticCost w.sync b H_hyst + drainSpread cfg p prevLevels := by
  intro kn w Lch b H_hyst
  obtain ⟨a, ha⟩ := chooseLevelsHyst_sync_quad_le cfg p edges tgtLat winStats prevLevels
    hR hmax htgt_nn hws hwl hwt hmp
  refine ⟨a, ha.trans (add_le_add (syncQuadraticCost_mono ?_ ?_) le_rfl)⟩
  · positivity
  · exact decisionHoldCharge_le_ceiling cfg p edges tgtLat winStats prevLevels
      hmax.le hws.le hprice

section OscillatorMoments

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ]

/-- Sum the RMS amplitudes without assuming independence between bands. -/
def fpHostLogRateSq : ℝ := oscillatorEnvelopeSq

omit [DecidableEq H] in
theorem fpHostLogRateSq_nonneg : 0 ≤ fpHostLogRateSq := by
  exact mul_self_nonneg (skewScaleK pop.skew.logSd + wanderAmpK pop.wander.logSd
    + wanderAmpK pop.wander.logSd)

omit [DecidableEq H] pop in
private theorem scaleMoment_two (d : Unisono.Spec.Scale ℝ) :
    scaleMoment d 2 = (scaleDrawK d d.logSd) ^ 2 := by
  change Real.exp ((2 : ℕ) * Real.log d.median + ((2 : ℕ) * d.logSd)^2 / 2)
    = Real.exp (Real.log d.median + d.logSd * d.logSd) ^ 2
  rw [← Real.exp_natCast_mul]
  push_cast
  congr 1
  ring

omit [DecidableEq H] in
private theorem bandMoment {W : HyperSpace H R → ℝ} (hm : Measurable W)
    (hw : HasLaw W (gaussianReal 0 1) hyperMeasure) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd (W p.1) ^ 2) ∂unifiedMeasure
      = ENNReal.ofReal (wanderAmpK pop.wander.logSd ^ 2) := by
  have hm' : Measurable fun θ => ENNReal.ofReal
      (PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd (W θ) ^ 2) := by
    unfold PathSample.logNorm; fun_prop
  refine (lintegral_unified_fst hm').trans ?_
  exact (scaleMoment_eq pop.wander hw 2).trans (congrArg ENNReal.ofReal (scaleMoment_two _))

omit [DecidableEq H] in
private theorem lintegral_oscEnv_sq_le {G W0 W1 : HyperSpace H R → ℝ} {Z : DynSpace H R → ℝ}
    (hGm : Measurable G) (hW0m : Measurable W0) (hW1m : Measurable W1) (hZm : Measurable Z)
    (hG : HasLaw G (gaussianReal 0 1) hyperMeasure)
    (hW0 : HasLaw W0 (gaussianReal 0 1) hyperMeasure)
    (hW1 : HasLaw W1 (gaussianReal 0 1) hyperMeasure)
    (hZ : HasLaw Z (gaussianReal 0 1) dynMeasure) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((
        |PathSample.logNorm (Real.log pop.skew.median) pop.skew.logSd (G p.1) * Z p.2|
        + PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd (W0 p.1)
        + PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd (W1 p.1)) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpHostLogRateSq := by
  have hZ_sq : ∫⁻ ω : DynSpace H R, ENNReal.ofReal ((Z ω) ^ 2) ∂dynMeasure = 1 := by
    have hmap := lintegral_map (μ := dynMeasure) (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
      (by fun_prop) hZm
    rw [hZ.map_eq] at hmap; rw [← hmap]
    have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [integral_id_gaussianReal] using hv
    rw [hvar, ENNReal.ofReal_one]
  let g := fun θ => PathSample.logNorm (Real.log pop.skew.median) pop.skew.logSd (G θ)
  let skew := fun p : UnifiedSpace H R => |g p.1 * Z p.2|
  let band := fun (W : HyperSpace H R → ℝ) (p : UnifiedSpace H R) =>
    PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd (W p.1)
  let a := scaleDrawK pop.skew pop.skew.logSd
  let b := scaleDrawK pop.wander pop.wander.logSd
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hgm : Measurable g := by unfold g PathSample.logNorm; fun_prop
  have hskew : ∫⁻ p, ENNReal.ofReal ((skew p) ^ 2) ∂unifiedMeasure = ENNReal.ofReal (a ^ 2) := by
    simp_rw [skew, sq_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    have hm1 : Measurable fun θ => ENNReal.ofReal (g θ ^ 2) := by fun_prop
    have hm2 : Measurable fun ω => ENNReal.ofReal (Z ω ^ 2) := by fun_prop
    refine (lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable).trans ?_
    rw [hZ_sq, mul_one]
    exact (scaleMoment_eq pop.skew hG 2).trans (congrArg ENNReal.ofReal (scaleMoment_two _))
  have hm : Measurable skew := ((hgm.comp measurable_fst).mul (hZm.comp measurable_snd)).abs
  have hm0 : Measurable (band W0) := by unfold band PathSample.logNorm; fun_prop
  have h0 := lintegral_sq_add_le_sqrt_add hm (sq_nonneg a) (sq_nonneg b)
    hskew.le (bandMoment hW0m hW0).le
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb] at h0
  have h1 := lintegral_sq_add_le_sqrt_add (hm.add hm0) (sq_nonneg (a + b)) (sq_nonneg b)
    h0 (bandMoment hW1m hW1).le
  rw [Real.sqrt_sq (add_nonneg ha hb), Real.sqrt_sq hb, sq (a + b + b)] at h1
  exact h1

omit [DecidableEq H] in
/-- Second moment of `hostClockRateEnv p h` under the supplied population. -/
theorem unified_hostClockRateEnv_sq_lintegral_le (h : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostClockRateEnv p h) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpHostLogRateSq := by
  exact lintegral_oscEnv_sq_le
    (G := fun θ : HyperSpace H R => θ (.hostSkewScaleG h))
    (W0 := fun θ : HyperSpace H R => θ (.hostWanderAmpG h 0))
    (W1 := fun θ : HyperSpace H R => θ (.hostWanderAmpG h 1))
    (Z := fun ω : DynSpace H R => ω (.hostLogRateG h))
    (measurable_pi_apply (HyperCoord.hostSkewScaleG h : HyperCoord H R))
    (measurable_pi_apply (HyperCoord.hostWanderAmpG h 0 : HyperCoord H R))
    (measurable_pi_apply (HyperCoord.hostWanderAmpG h 1 : HyperCoord H R))
    (measurable_pi_apply (DynCoord.hostLogRateG h : DynCoord H R))
    (hasLaw_hyperCoord_fp (.hostSkewScaleG h))
    (hasLaw_hyperCoord_fp (.hostWanderAmpG h 0))
    (hasLaw_hyperCoord_fp (.hostWanderAmpG h 1))
    (hasLaw_dynCoord_fp (.hostLogRateG h))

omit [DecidableEq H] in
theorem unified_hostLogRateAt_sq_lintegral_le (h : H) (t : Time) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t) ^ 2)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpHostLogRateSq := by
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans
    (unified_hostClockRateEnv_sq_lintegral_le h)
  have h1 := (abs_hostLogRateAt_le_env p h t).trans (min_le_right _ _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs] at hsq

omit [DecidableEq H] in
/-- Second moment of `ownDevClockRateEnv p x` under the supplied population. -/
theorem unified_ownDevClockRateEnv_sq_lintegral_le (x : Option (Fin R)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((ownDevClockRateEnv p x) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpHostLogRateSq := by
  exact lintegral_oscEnv_sq_le
    (G := fun θ : HyperSpace H R => θ (.devSkewScaleG x))
    (W0 := fun θ : HyperSpace H R => θ (.devWanderAmpG x 0))
    (W1 := fun θ : HyperSpace H R => θ (.devWanderAmpG x 1))
    (Z := fun ω : DynSpace H R => ω (.devLogRateG x))
    (measurable_pi_apply (HyperCoord.devSkewScaleG x : HyperCoord H R))
    (measurable_pi_apply (HyperCoord.devWanderAmpG x 0 : HyperCoord H R))
    (measurable_pi_apply (HyperCoord.devWanderAmpG x 1 : HyperCoord H R))
    (measurable_pi_apply (DynCoord.devLogRateG x : DynCoord H R))
    (hasLaw_hyperCoord_fp (.devSkewScaleG x))
    (hasLaw_hyperCoord_fp (.devWanderAmpG x 0))
    (hasLaw_hyperCoord_fp (.devWanderAmpG x 1))
    (hasLaw_dynCoord_fp (.devLogRateG x))

omit [DecidableEq H] pop in
private theorem scaledDiff_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hx : HasLaw X (gaussianReal 0 1) μ)
    (hy : HasLaw Y (gaussianReal 0 1) μ) (hi : IndepFun X Y μ) (a b : ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((a * X ω - b * Y ω)^2) ∂μ = ENNReal.ofReal (a^2 + b^2) := by
  let f := fun ω => a * X ω
  let g := fun ω => -b * Y ω
  have hf : MemLp f 2 μ := (hx.memLp (memLp_id_gaussianReal 2)).const_mul _
  have hg : MemLp g 2 μ := (hy.memLp (memLp_id_gaussianReal 2)).const_mul _
  have hind : IndepFun f g μ :=
    hi.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hmean : ∫ ω, (f + g) ω ∂μ = 0 := by
    simp only [Pi.add_apply]
    rw [integral_add (hf.integrable (by norm_num)) (hg.integrable (by norm_num))]
    unfold f g
    rw [integral_const_mul, integral_const_mul, hx.integral_eq, hy.integral_eq,
      integral_id_gaussianReal, mul_zero, mul_zero, add_zero]
  have hv := hind.variance_add hf hg
  rw [variance_eq_integral (hf.add hg).aestronglyMeasurable.aemeasurable, hmean] at hv
  unfold f g at hv
  rw [variance_const_mul, variance_const_mul, hx.variance_eq, hy.variance_eq,
    variance_id_gaussianReal] at hv
  have hint : Integrable (fun ω => (a * X ω - b * Y ω)^2) μ := by
    simpa only [Pi.add_apply, f, g, neg_mul, sub_eq_add_neg] using (hf.add hg).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  exact congrArg ENNReal.ofReal (by simpa [sub_eq_add_neg] using hv)

omit [DecidableEq H] in
private theorem skewDiff_sq (h k : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (|(hostOscillator p h).1 - (hostOscillator p k).1|^2)
      ∂unifiedMeasure ≤ ENNReal.ofReal ((Real.sqrt 2 * skewScaleK pop.skew.logSd)^2) := by
  by_cases he : h = k
  · subst k; simp
  let X (j : H) (ω : DynSpace H R) : ℝ := ω (.hostLogRateG j)
  let a (j : H) (θ : HyperSpace H R) := PathSample.hostSkewScale (extractHyper θ) j
  have hx (j : H) : HasLaw (X j) (gaussianReal 0 1) dynMeasure :=
    hasLaw_dynCoord_fp (.hostLogRateG j)
  have hi : IndepFun (X h) (X k) dynMeasure :=
    iIndepFun_dynCoords_fp.indepFun (i := .hostLogRateG h) (j := .hostLogRateG k) (by simp [he])
  have ham (j : H) : Measurable (a j) := by
    unfold a PathSample.hostSkewScale PathSample.logNorm extractHyper extractHyperCoord
    dsimp only; fun_prop
  have hxm (j : H) : Measurable (X j) := measurable_pi_apply _
  have ha (j : H) : ∫⁻ θ, ENNReal.ofReal (a j θ ^ 2) ∂hyperMeasure =
      ENNReal.ofReal (skewScaleK pop.skew.logSd ^ 2) :=
    (scaleMoment_eq pop.skew (hasLaw_hyperCoord_fp (H := H) (R := R) (.hostSkewScaleG j)) 2).trans
      (congrArg ENNReal.ofReal (scaleMoment_two _))
  simp_rw [sq_abs]
  change (∫⁻ p, ENNReal.ofReal ((a h p.1 * X h p.2 - a k p.1 * X k p.2)^2)
      ∂(hyperMeasure.prod dynMeasure)) ≤ _
  rw [lintegral_prod _ (by fun_prop)]
  simp_rw [scaledDiff_moment (hx h) (hx k) hi, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left (by fun_prop), ha, ha, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), two_mul]

section RelativeRate

omit [DecidableEq H]

open Unisono.Solutions.Adaptive.Unified
  (hasLaw_unified_hyperCoord indepFun_unified_hyperCoord lintegral_mul_of_indepFun)

/-- First and second moment allowances on the same nonnegative envelope. -/
private structure RateMoments (f : UnifiedSpace H R → ℝ) (m q : ℝ) : Prop where
  meas : Measurable f
  nn : ∀ p, 0 ≤ f p
  mean_nn : 0 ≤ m
  sq_nn : 0 ≤ q
  first : (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤ ENNReal.ofReal m
  second : (∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂unifiedMeasure) ≤ ENNReal.ofReal q

omit pop in
private theorem RateMoments.add {f g : UnifiedSpace H R → ℝ} {m n q r : ℝ}
    (hf : RateMoments f m q) (hg : RateMoments g n r) (hi : IndepFun f g unifiedMeasure) :
    RateMoments (fun p => f p + g p) (m + n) (q + r + 2 * (m * n)) := by
  have hmn := mul_nonneg hf.mean_nn hg.mean_nn
  have hqr := add_nonneg hf.sq_nn hg.sq_nn
  refine ⟨hf.meas.add hg.meas, fun p => add_nonneg (hf.nn p) (hg.nn p),
    add_nonneg hf.mean_nn hg.mean_nn, add_nonneg hqr (mul_nonneg zero_le_two hmn), ?_, ?_⟩
  · simp_rw [ENNReal.ofReal_add (hf.nn _) (hg.nn _)]
    rw [lintegral_add_left hf.meas.ennreal_ofReal, ENNReal.ofReal_add hf.mean_nn hg.mean_nn]
    exact add_le_add hf.first hg.first
  · have he (p : UnifiedSpace H R) : ENNReal.ofReal ((f p + g p)^2) =
        ENNReal.ofReal (f p ^ 2) + ENNReal.ofReal (g p ^ 2) +
          ENNReal.ofReal 2 * (ENNReal.ofReal (f p) * ENNReal.ofReal (g p)) := by
      rw [← ENNReal.ofReal_mul (hf.nn p), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg zero_le_two (mul_nonneg (hf.nn p) (hg.nn p)))]
      exact congrArg ENNReal.ofReal (by ring)
    simp_rw [he]
    have hm := (hf.meas.pow_const 2).ennreal_ofReal
    have hn := (hg.meas.pow_const 2).ennreal_ofReal
    have hs : Measurable (fun p => ENNReal.ofReal (f p ^ 2) + ENNReal.ofReal (g p ^ 2)) := hm.add hn
    rw [lintegral_add_left hs, lintegral_add_left hm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_of_indepFun hf.meas.ennreal_ofReal hg.meas.ennreal_ofReal
        (hi.comp measurable_id.ennreal_ofReal measurable_id.ennreal_ofReal),
      ENNReal.ofReal_add hqr (mul_nonneg zero_le_two hmn), ENNReal.ofReal_add hf.sq_nn hg.sq_nn,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hf.mean_nn]
    exact add_le_add (add_le_add hf.second hg.second) (mul_le_mul_right
      (mul_le_mul' hf.first hg.first) _)

omit pop in
private theorem RateMoments.of_rms {f : UnifiedSpace H R → ℝ} {d : ℝ}
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p) (hd : 0 < d)
    (hq : (∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂unifiedMeasure) ≤ ENNReal.ofReal (d ^ 2)) :
    RateMoments f d (d ^ 2) := by
  refine ⟨hm, hn, hd.le, sq_nonneg _, ?_, hq⟩
  have hd' := mul_pos two_pos hd
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd').ne' ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hd'.le,
    show 2*d*d = d^2 + d^2 by ring, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have h (p : UnifiedSpace H R) : ENNReal.ofReal (2*d) * ENNReal.ofReal (f p) ≤
      ENNReal.ofReal (f p ^ 2) + ENNReal.ofReal (d ^ 2) := by
    rw [← ENNReal.ofReal_mul hd'.le, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [sq_nonneg (f p - d)])
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left (hm.pow_const 2).ennreal_ofReal, lintegral_const, measure_univ, mul_one]
  exact add_le_add hq le_rfl

private def bandMean : ℝ := wanderAmpK (pop.wander.logSd / 2)

private theorem bandMean_eq : bandMean = scaleMoment pop.wander 1 := by
  change Real.exp (Real.log pop.wander.median + pop.wander.logSd * (pop.wander.logSd / 2)) =
    Real.exp ((1 : ℕ) * Real.log pop.wander.median + ((1 : ℕ) * pop.wander.logSd)^2 / 2)
  congr 1
  push_cast
  ring

private def amp (h : H) (i : Fin 2) (p : UnifiedSpace H R) : ℝ :=
  PathSample.hostWanderAmp (extractHyper p.1) h i

private theorem amp_moments (h : H) (i : Fin 2) :
    RateMoments (amp (R := R) h i) bandMean (wanderAmpK pop.wander.logSd ^ 2) := by
  have hw : HasLaw (fun p : UnifiedSpace H R => p.1 (.hostWanderAmpG h i))
      (gaussianReal 0 1) unifiedMeasure := hasLaw_unified_hyperCoord _
  refine ⟨?_, fun _ => (Real.exp_pos _).le, (Real.exp_pos _).le, sq_nonneg _, ?_, ?_⟩
  · unfold amp PathSample.hostWanderAmp PathSample.logNorm extractHyper extractHyperCoord
    dsimp only; fun_prop
  · rw [bandMean_eq]
    have h1 := scaleMoment_eq pop.wander hw 1
    simp only [pow_one] at h1
    exact h1.le
  · exact ((scaleMoment_eq pop.wander hw 2).trans
      (congrArg ENNReal.ofReal (scaleMoment_two _))).le

/-- Only a fresh amplitude can be added with the product of the means. -/
private theorem RateMoments.addBand {f : UnifiedSpace H R → ℝ} {m q : ℝ}
    (hf : RateMoments f m q) (h : H) (i : Fin 2)
    (fresh : ∀ (θ θ' : HyperSpace H R) ω, (∀ c ≠ .hostWanderAmpG h i, θ c = θ' c) → f (θ, ω) = f (θ', ω)) :
    RateMoments (fun p => f p + amp h i p) (m + bandMean)
      (q + wanderAmpK pop.wander.logSd ^ 2 + 2 * (m * bandMean)) := by
  have hi := indepFun_unified_hyperCoord (.hostWanderAmpG h i) ⟨(0 : ℝ)⟩ hf.meas fresh
  exact hf.add (amp_moments h i) (hi.comp measurable_id
    (ψ := fun z : ℝ => PathSample.logNorm (Real.log pop.wander.median) pop.wander.logSd z)
    (by unfold PathSample.logNorm; fun_prop))

private def skewDiffRms : ℝ := Real.sqrt 2 * skewScaleK pop.skew.logSd

private def twoBandSq : ℝ := 2 * (wanderAmpK pop.wander.logSd ^ 2 + bandMean ^ 2)

private theorem pairLogRateRms_real :
    (pairLogRateRms : ℝ) = Real.sqrt (max (4 * twoBandSq)
      (skewDiffRms ^ 2 + 8 * (skewDiffRms * bandMean) + (2 * twoBandSq + 8 * bandMean ^ 2))) := by
  have hf (z : ℤ) (d : ℕ) : (sQ z d : ℝ) = (z : ℝ) / (d : ℝ) := rfl
  unfold pairLogRateRms
  rw [show (sQ 2 1 : ℝ) = 2 by norm_num [hf], show (sQ 4 1 : ℝ) = 4 by norm_num [hf],
    show (sQ 8 1 : ℝ) = 8 by norm_num [hf]]
  simp only [twoBandSq, pow_two]
  rfl

theorem pairLogRateRms_nonneg : 0 ≤ (pairLogRateRms : ℝ) := by
  rw [pairLogRateRms_real]
  exact Real.sqrt_nonneg _

private theorem same_host_gap_sq (h : H) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (hostLogRateGap p h h ^ 2) ∂unifiedMeasure)
      ≤ ENNReal.ofReal (4 * twoBandSq) := by
  have hw := (amp_moments (R := R) h 0).addBand h 1 (by
    intro θ θ' ω he
    unfold amp PathSample.hostWanderAmp extractHyper extractHyperCoord
    dsimp only
    rw [he (.hostWanderAmpG h 0) (by simp)])
  have he (p : UnifiedSpace H R) : hostLogRateGap p h h ^ 2 = 4 * (amp h 0 p + amp h 1 p)^2 := by
    rw [hostLogRateGap, sub_self, abs_zero, zero_add, ← two_mul, mul_pow]
    norm_num
    rfl
  simp_rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (hw.second.trans_eq (congrArg ENNReal.ofReal ?_)) _
  unfold twoBandSq
  ring

private theorem distinct_host_gap_sq {h k : H} (hne : h ≠ k) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (hostLogRateGap p h k ^ 2) ∂unifiedMeasure)
      ≤ ENNReal.ofReal (skewDiffRms ^ 2 + 8 * (skewDiffRms * bandMean) +
        (2 * twoBandSq + 8 * bandMean ^ 2)) := by
  let D (p : UnifiedSpace H R) := |(hostOscillator p h).1 - (hostOscillator p k).1|
  have hd : RateMoments D skewDiffRms (skewDiffRms ^ 2) := by
    refine RateMoments.of_rms ?_ (fun _ => abs_nonneg _) ?_ (skewDiff_sq h k)
    · unfold D hostOscillator PathSample.hostSkewScale PathSample.logNorm extractHyper
        extractHyperCoord extractDyn extractDynCoord
      dsimp only; fun_prop
    · exact mul_pos (Real.sqrt_pos_of_pos two_pos) (Real.exp_pos _)
  have d {j : H} {i : Fin 2} {θ θ' : HyperSpace H R} (ω : DynSpace H R)
      (he : ∀ c ≠ .hostWanderAmpG j i, θ c = θ' c) : D (θ,ω) = D (θ',ω) := by
    unfold D hostOscillator PathSample.hostSkewScale extractHyper extractHyperCoord
    dsimp only
    rw [he (.hostSkewScaleG h) (by simp), he (.hostSkewScaleG k) (by simp)]
  have w (x : H) (z : Fin 2) {j : H} {i : Fin 2} {θ θ' : HyperSpace H R} (ω : DynSpace H R)
      (he : ∀ c ≠ .hostWanderAmpG j i, θ c = θ' c)
      (hne' : HyperCoord.hostWanderAmpG (R := R) x z ≠ .hostWanderAmpG j i) :
      amp x z (θ,ω) = amp x z (θ',ω) := by
    unfold amp PathSample.hostWanderAmp extractHyper extractHyperCoord
    dsimp only
    rw [he _ hne']
  have h0 := hd.addBand h 0 (fun _ _ ω he => d ω he)
  have h1 := h0.addBand h 1 (by
    intro θ θ' ω he
    rw [d ω he, w h 0 ω he (by simp)])
  have k0 := h1.addBand k 0 (by
    intro θ θ' ω he
    rw [d ω he, w h 0 ω he (by simp [hne]), w h 1 ω he (by simp [hne])])
  have k1 := k0.addBand k 1 (by
    intro θ θ' ω he
    rw [d ω he, w h 0 ω he (by simp [hne]), w h 1 ω he (by simp [hne]), w k 0 ω he (by simp)])
  have he (p : UnifiedSpace H R) : hostLogRateGap p h k =
      D p + amp h 0 p + amp h 1 p + amp k 0 p + amp k 1 p := by
    simp only [hostLogRateGap, D, amp, hostOscillator, add_assoc]
  simp_rw [he]
  refine k1.second.trans_eq (congrArg ENNReal.ofReal ?_)
  unfold twoBandSq
  ring

/-- Integrate the envelopes before selecting a read time. Distinct hosts have
four independent bands. At the same host the skew cancels and each amplitude
occurs twice. Neither estimate assumes independent observations. -/
theorem unified_hostLogRateGap_sq_le (h k : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (hostLogRateGap p h k ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((pairLogRateRms : ℝ)^2) := by
  have hs : 0 ≤ 4 * twoBandSq := by unfold twoBandSq; positivity
  rw [pairLogRateRms_real, Real.sq_sqrt (hs.trans (le_max_left _ _))]
  by_cases he : h = k
  · subst k
    exact (same_host_gap_sq h).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact (distinct_host_gap_sq he).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end RelativeRate

omit [DecidableEq H] in
/-- Second moment of the relative rate under the full clock law. -/
theorem unified_hostPairClockRate_sq_lintegral_le (dep : Deployment H R) (h : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostPairClockRate dep p h) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) * pairLogRateRms)^2) := by
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (hostPairClockRate_nonneg dep p h) (min_le_right _ _) 2)).trans ?_
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (unified_hostLogRateGap_sq_le h dep.sender) _

omit [DecidableEq H] in
/-- Second moment of `devClockRateEnv dep p x` under the supplied population. -/
theorem unified_devClockRateEnv_sq_lintegral_le (dep : Deployment H R) (x : Option (Fin R)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((devClockRateEnv dep p x) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (2 * fpHostLogRateSq) := by
  have hmH : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((hostClockRateEnv p (PathSample.devHost dep x)) ^ 2) := by
    unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    dsimp only; fun_prop
  have hpt : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((devClockRateEnv dep p x) ^ 2)
        ≤ ENNReal.ofReal ((hostClockRateEnv p (PathSample.devHost dep x)) ^ 2)
          + ENNReal.ofReal ((ownDevClockRateEnv p x) ^ 2) := fun p => by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold devClockRateEnv
    rcases le_total (hostClockRateEnv p (PathSample.devHost dep x)) (ownDevClockRateEnv p x) with hle | hle
    · rw [max_eq_right hle]; linarith [sq_nonneg (hostClockRateEnv p (PathSample.devHost dep x))]
    · rw [max_eq_left hle]; linarith [sq_nonneg (ownDevClockRateEnv p x)]
  calc _ ≤ ∫⁻ p, (ENNReal.ofReal ((hostClockRateEnv p (PathSample.devHost dep x)) ^ 2)
              + ENNReal.ofReal ((ownDevClockRateEnv p x) ^ 2)) ∂unifiedMeasure := lintegral_mono hpt
    _ = (∫⁻ p, ENNReal.ofReal ((hostClockRateEnv p (PathSample.devHost dep x)) ^ 2) ∂unifiedMeasure)
          + (∫⁻ p, ENNReal.ofReal ((ownDevClockRateEnv p x) ^ 2) ∂unifiedMeasure) :=
          lintegral_add_left hmH _
    _ ≤ ENNReal.ofReal fpHostLogRateSq + ENNReal.ofReal fpHostLogRateSq :=
          add_le_add (unified_hostClockRateEnv_sq_lintegral_le _) (unified_ownDevClockRateEnv_sq_lintegral_le x)
    _ = ENNReal.ofReal (2 * fpHostLogRateSq) := by
          rw [← ENNReal.ofReal_add fpHostLogRateSq_nonneg fpHostLogRateSq_nonneg]
          congr 1; ring

end OscillatorMoments

/-- Sharp sample-to-sample clock-slip bound using `devClockRateEnv + hostClockRateEnv`:
for any capture frames `n₁, n₂`, `|r_s(capture n₂) - r_s(capture n₁) - (n₂ - n₁)/rate| ≤
exp(2κ) * (hostClockRateEnv sender + devClockRateEnv none) * |n₂ - n₁| / rate`. -/
theorem capture_clockSlip_abs_le_env [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (n₁ n₂ : ℕ) :
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let η := Real.exp (2 * maxClockLogRate)
      * (hostClockRateEnv p dep.sender + devClockRateEnv dep p none)
    |rs (w.source.capture n₂) - rs (w.source.capture n₁) - (((n₂ : ℝ) - (n₁ : ℝ)) / dep.rate)|
      ≤ η * (|(n₂ : ℝ) - (n₁ : ℝ)| / dep.rate) := by
  intro w rs η
  have hcase : ∀ a b : ℕ, a ≤ b →
      |rs (w.source.capture b) - rs (w.source.capture a) - (((b : ℝ) - (a : ℝ)) / dep.rate)|
        ≤ η * (((b : ℝ) - (a : ℝ)) / dep.rate) := by
    intro a b hab
    set Δ : ℝ := ((b : ℝ) - (a : ℝ)) / dep.rate
    have hΔ_nn : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) dep.rate_pos.le
    set ηh := min maxClockLogRate (hostClockRateEnv p dep.sender)
    set ηd := min maxClockLogRate (devClockRateEnv dep p none)
    have hηh_nn : 0 ≤ ηh :=
      le_min (by unfold maxClockLogRate; norm_num) (hostClockRateEnv_nonneg p dep.sender)
    have hηd_nn : 0 ≤ ηd :=
      le_min (by unfold maxClockLogRate; norm_num)
        ((hostClockRateEnv_nonneg p (PathSample.devHost dep none)).trans (le_max_left _ _))
    have hηh_le : ηh ≤ maxClockLogRate := min_le_left _ _
    have hηd_le : ηd ≤ maxClockLogRate := min_le_left _ _
    have hcap_b : Real.exp (-ηd) * Δ ≤ w.source.capture b - w.source.capture a
        ∧ w.source.capture b - w.source.capture a ≤ Real.exp ηd * Δ := by
      set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none
      have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep none
      have hbd_g : ∀ t, |g t| ≤ ηd := fun t =>
        le_min (PathSample.abs_devLogRateAt_le _ _ dep none t) (abs_devLogRateAt_le_env dep p none t)
      have hbd_max : ∀ u : Time, |g u| ≤ maxClockLogRate := fun u => (hbd_g u).trans hηd_le
      have hsurj : Function.Surjective (clockAdvance g) :=
        clockAdvance_surjective hcont
          (clockAdvance_tendsto_atTop_of_bdd hcont hbd_max)
          (clockAdvance_tendsto_atBot_of_bdd hcont hbd_max)
      have hsub := Unisono.Spec.Streaming.clockAdvance_sub_bounds hcont hbd_g
        (w.source.capture_strictMono.monotone hab)
      have hadv_eq : clockAdvance g (w.source.capture b) - clockAdvance g (w.source.capture a) = Δ := by
        change clockAdvance g (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none
              0 ((b : ℝ) / dep.rate))
            - clockAdvance g (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none
              0 ((a : ℝ) / dep.rate)) = Δ
        unfold PathSample.devTimeOf
        rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
        dsimp only [Δ]; ring
      rw [hadv_eq] at hsub
      have hprod1 : Real.exp (-ηd) * Real.exp ηd = 1 := by rw [← Real.exp_add]; simp
      have hprod2 : Real.exp ηd * Real.exp (-ηd) = 1 := by rw [← Real.exp_add]; simp
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hsub.2 (Real.exp_pos (-ηd)).le
        rwa [← mul_assoc, hprod1, one_mul] at h1
      · have h1 := mul_le_mul_of_nonneg_left hsub.1 (Real.exp_pos ηd).le
        rwa [← mul_assoc, hprod2, one_mul] at h1
    have hclk_b : Real.exp (-ηh) * (w.source.capture b - w.source.capture a)
          ≤ rs (w.source.capture b) - rs (w.source.capture a)
        ∧ rs (w.source.capture b) - rs (w.source.capture a)
          ≤ Real.exp ηh * (w.source.capture b - w.source.capture a) := by
      have hsub := Unisono.Spec.Streaming.clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) dep.sender)
        (abs_hostLogRateAt_le_env p dep.sender) (w.source.capture_strictMono.monotone hab)
      have heq : rs (w.source.capture b) - rs (w.source.capture a)
          = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender)
              (w.source.capture b)
            - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender)
              (w.source.capture a) := by
        change (PathSample.hostOffsetScale (extractHyper p.1) dep.sender
              * (extractDyn p.2) (.hostOffsetG dep.sender) + clockAdvance _ _)
          - (PathSample.hostOffsetScale (extractHyper p.1) dep.sender
              * (extractDyn p.2) (.hostOffsetG dep.sender) + clockAdvance _ _) = _
        ring
      rw [heq]; exact hsub
    have hlo : Real.exp (-(ηh + ηd)) * Δ ≤ rs (w.source.capture b) - rs (w.source.capture a) := by
      have h1 := mul_le_mul_of_nonneg_left hcap_b.1 (Real.exp_pos (-ηh)).le
      have hexp : Real.exp (-ηh) * (Real.exp (-ηd) * Δ) = Real.exp (-(ηh + ηd)) * Δ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hexp] at h1; exact h1.trans hclk_b.1
    have hhi : rs (w.source.capture b) - rs (w.source.capture a) ≤ Real.exp (ηh + ηd) * Δ := by
      have h1 := mul_le_mul_of_nonneg_left hcap_b.2 (Real.exp_pos ηh).le
      have hexp : Real.exp ηh * (Real.exp ηd * Δ) = Real.exp (ηh + ηd) * Δ := by
        rw [← mul_assoc, ← Real.exp_add]
      rw [hexp] at h1; exact hclk_b.2.trans h1
    have hup : Real.exp (ηh + ηd) - 1 ≤ Real.exp (2 * maxClockLogRate) * (ηh + ηd) := by
      have h1 : 1 - Real.exp (-(ηh + ηd)) ≤ ηh + ηd := by
        linarith [Real.add_one_le_exp (-(ηh + ηd))]
      have h2 : Real.exp (ηh + ηd) - 1 = Real.exp (ηh + ηd) * (1 - Real.exp (-(ηh + ηd))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; simp
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (add_nonneg hηh_nn hηd_nn))
    have hdn : 1 - Real.exp (-(ηh + ηd)) ≤ Real.exp (2 * maxClockLogRate) * (ηh + ηd) := by
      have h1 : 1 - Real.exp (-(ηh + ηd)) ≤ ηh + ηd := by
        linarith [Real.add_one_le_exp (-(ηh + ηd))]
      have he1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
        Real.one_le_exp (by unfold maxClockLogRate; norm_num)
      nlinarith
    have hsum_le : ηh + ηd ≤ hostClockRateEnv p dep.sender + devClockRateEnv dep p none :=
      add_le_add (min_le_right _ _) (min_le_right _ _)
    have hcoef_le : Real.exp (2 * maxClockLogRate) * (ηh + ηd) ≤ η :=
      mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    rw [abs_le]; constructor <;> nlinarith
  rcases le_total n₁ n₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact hcase n₁ n₂ hle
  · have hrew : rs (w.source.capture n₂) - rs (w.source.capture n₁) - ((n₂ : ℝ) - (n₁ : ℝ)) / dep.rate
        = -(rs (w.source.capture n₁) - rs (w.source.capture n₂) - ((n₁ : ℝ) - (n₂ : ℝ)) / dep.rate) := by
      ring
    rw [hrew, abs_neg, abs_sub_comm (n₂ : ℝ) (n₁ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact hcase n₂ n₁ hle

omit [DecidableEq H] in
/-- **Exact deterministic block-coverage multiplicity bound (`card_covered_in_block_le`):**
for ANY playout schedule `plays : ℕ → Option ℝ` with `u ≥ 0` and consecutive step `0 < y - x ≤ 1 + u`,
the number of integers `n : ℕ` covered (`x ≤ n ≤ y`, `0 < y - x ≤ 1 + u`) by some sample
`k ∈ [a, a + L)` is AT MOST `L * (1 + u) + 1` — unconditionally, with ZERO mute exceptions! -/
theorem card_covered_in_block_le {plays : ℕ → Option ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hstep : ∀ {k : ℕ} {x y : ℝ}, plays k = some x → plays (k + 1) = some y →
      0 < y - x ∧ y - x ≤ 1 + u)
    (a L : ℕ) :
    ∀ S : Finset ℕ,
      (∀ n ∈ S, ∃ k ∈ Finset.Ico a (a + L), ∃ x y : ℝ,
        plays k = some x ∧ plays (k + 1) = some y ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) →
      (S.card : ℝ) ≤ (L : ℝ) * (1 + u) + 1 := by
  -- Strong induction on `L`: split off maximal contiguous played run starting at `a`.
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
      intro S hS
      by_cases hL0 : L = 0
      · subst hL0
        have hSe : S = ∅ := by
          ext n; simp only [Finset.notMem_empty, iff_false]
          intro hn; obtain ⟨k, hk, _⟩ := hS n hn; simp at hk
        rw [hSe, Finset.card_empty]; norm_num
      · -- Check if `a` is active (`plays a = some _ ∧ plays (a + 1) = some _`)
        by_cases ha : (plays a).isSome ∧ (plays (a + 1)).isSome
        · -- Let `r ≥ 1` be the length of the maximal contiguous active run `[a, a + r) ⊆ [a, a + L)`
          let good : ℕ → Prop := fun j => j < L ∧ ∀ i < j, (plays (a + i)).isSome ∧ (plays (a + i + 1)).isSome
          have h0 : 0 < L := Nat.pos_of_ne_zero hL0
          -- Find maximal `r ≤ L` such that every `i < r` is active
          let Rset : Finset ℕ := (Finset.range (L + 1)).filter fun r =>
            ∀ i < r, (plays (a + i)).isSome ∧ (plays (a + i + 1)).isSome
          have hr1_mem : 1 ∈ Rset := by
            simp only [Rset, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, fun i hi => ?_⟩
            have hi0 : i = 0 := by omega
            subst hi0; simpa using ha
          set r : ℕ := Rset.max' ⟨1, hr1_mem⟩
          have hr_mem := Finset.max'_mem Rset ⟨1, hr1_mem⟩
          simp only [Rset, Finset.mem_filter, Finset.mem_range] at hr_mem
          have hr_ge1 : 1 ≤ r := Finset.le_max' Rset 1 hr1_mem
          have hr_leL : r ≤ L := Nat.lt_succ_iff.mp hr_mem.1
          have hr_act := hr_mem.2
          -- Split `S` into `S1` (covered by `[a, a + r)`) and `S2` (covered by `[a + r + 1, a + L)`)
          let S1 : Finset ℕ := S.filter fun n => ∃ k ∈ Finset.Ico a (a + r), ∃ x y : ℝ,
            plays k = some x ∧ plays (k + 1) = some y ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y
          let S2 : Finset ℕ := S \ S1
          have hcard_split : S.card = S1.card + S2.card := by
            have hsub : S1 ⊆ S := Finset.filter_subset _ _
            have h1 := Finset.card_sdiff_add_card_eq_card hsub
            dsimp only [S2]; omega
          -- Bound `S1.card ≤ r * (1 + u) + 1`: all `n ∈ S1` lie in `[x_a, x_{a + r}]`!
          have hS1_le : (S1.card : ℝ) ≤ (r : ℝ) * (1 + u) + 1 := by
            have h0r : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one hr_ge1
            obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.mp (hr_act 0 h0r).1
            have hchain : ∀ j ≤ r, ∃ xj : ℝ, plays (a + j) = some xj
                ∧ xa ≤ xj ∧ xj ≤ xa + (j : ℝ) * (1 + u) := by
              intro j
              induction j with
              | zero => intro _; exact ⟨xa, by simpa using hxa, le_rfl, by simp⟩
              | succ j ihj =>
                  intro hj
                  obtain ⟨xj, hxj, hlo, hhi⟩ := ihj (Nat.le_of_succ_le hj)
                  obtain ⟨xj1, hxj1⟩ := Option.isSome_iff_exists.mp (hr_act j (Nat.lt_of_succ_le hj)).2
                  have hst := hstep hxj (by simpa [Nat.add_assoc] using hxj1)
                  exact ⟨xj1, by simpa [Nat.add_assoc] using hxj1, by linarith, by push_cast; linarith⟩
            obtain ⟨xend, hxend, _, hhi_end⟩ := hchain r le_rfl
            have hmem_Icc : ∀ n ∈ S1, xa ≤ (n : ℝ) ∧ (n : ℝ) ≤ xa + (r : ℝ) * (1 + u) := by
              intro n hn
              simp only [S1, Finset.mem_filter] at hn
              obtain ⟨_, k, hk, x, y, hpk, hpk1, hxn, hny⟩ := hn
              obtain ⟨hka, hkr⟩ := Finset.mem_Ico.mp hk
              set j := k - a
              have hjk : a + j = k := Nat.add_sub_cancel' hka
              obtain ⟨xj, hxj, hlo_j, _⟩ := hchain j (by omega)
              obtain ⟨xj1, hxj1, _, hhi_j1⟩ := hchain (j + 1) (by omega)
              rw [hjk] at hxj
              have hx_eq : x = xj := Option.some.inj (hpk.symm.trans hxj)
              have hjk1 : a + (j + 1) = k + 1 := by omega
              rw [hjk1] at hxj1
              have hy_eq : y = xj1 := Option.some.inj (hpk1.symm.trans hxj1)
              have hle_r : ((j + 1 : ℕ) : ℝ) * (1 + u) ≤ (r : ℝ) * (1 + u) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by linarith)
              exact ⟨by linarith, by linarith⟩
            by_cases hS1e : S1 = ∅
            · rw [hS1e, Finset.card_empty, Nat.cast_zero]
              have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              nlinarith
            · have hne1 : S1.Nonempty := Finset.ne_empty_iff_nonempty.mp hS1e
              set nMin : ℕ := S1.min' hne1
              set nMax : ℕ := S1.max' hne1
              have hsub_Icc : S1 ⊆ Finset.Icc nMin nMax := fun n hn =>
                Finset.mem_Icc.mpr ⟨Finset.min'_le S1 n hn, Finset.le_max' S1 n hn⟩
              have hcard_nat : S1.card ≤ nMax + 1 - nMin := by
                have := Finset.card_le_card hsub_Icc
                rwa [Nat.card_Icc] at this
              have hle_mm : nMin ≤ nMax := Finset.min'_le S1 nMax (Finset.max'_mem S1 hne1)
              have hMin_b := hmem_Icc nMin (Finset.min'_mem S1 hne1)
              have hMax_b := hmem_Icc nMax (Finset.max'_mem S1 hne1)
              have hcast : (S1.card : ℝ) ≤ (nMax : ℝ) - (nMin : ℝ) + 1 := by
                have h1 : (S1.card : ℝ) ≤ ((nMax + 1 - nMin : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
                rw [Nat.cast_sub (by omega : nMin ≤ nMax + 1)] at h1
                push_cast at h1; linarith
              linarith
          by_cases hrL : r = L
          · have hS2e : S2 = ∅ := by
              ext n; simp only [S2, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
              intro hn; exact Finset.mem_filter.mpr ⟨hn, by rw [hrL]; exact hS n hn⟩
            rw [hcard_split, hS2e, Finset.card_empty, add_zero, ← hrL]; exact hS1_le
          · -- `r < L`, so index `a + r` is NOT active! Thus every `n ∈ S2` is covered in `[a + r + 1, a + L)`!
            have hnot_ar : ¬ ((plays (a + r)).isSome ∧ (plays (a + r + 1)).isSome) := by
              intro hact_r
              have hmem1 : r + 1 ∈ Rset := by
                simp only [Rset, Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, fun i hi => ?_⟩
                by_cases hir : i < r
                · exact hr_act i hir
                · have hieq : i = r := by omega
                  subst hieq; exact hact_r
              have := Finset.le_max' Rset (r + 1) hmem1
              omega
            have hS2_cov : ∀ n ∈ S2, ∃ k ∈ Finset.Ico (a + r + 1) ((a + r + 1) + (L - r - 1)),
                ∃ x y : ℝ, plays k = some x ∧ plays (k + 1) = some y ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y := by
              intro n hn
              simp only [S2, S1, Finset.mem_sdiff, Finset.mem_filter] at hn
              obtain ⟨hnS, hnot1⟩ := hn
              obtain ⟨k, hk, x, y, hpk, hpk1, hxn, hny⟩ := hS n hnS
              obtain ⟨hka, hkL⟩ := Finset.mem_Ico.mp hk
              have hk_ge : a + r ≤ k := by
                by_contra hlt
                exact hnot1 ⟨hnS, k, Finset.mem_Ico.mpr ⟨hka, by omega⟩, x, y, hpk, hpk1, hxn, hny⟩
              have hk_ne : k ≠ a + r := by
                intro heq; subst heq
                exact hnot_ar ⟨by rw [hpk]; rfl, by rw [hpk1]; rfl⟩
              exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, x, y, hpk, hpk1, hxn, hny⟩
            have hS2_le := ih (L - r - 1) (by omega) (a + r + 1) S2 hS2_cov
            have hsum_cast : ((r : ℝ) + ((L - r - 1 : ℕ) : ℝ)) + 1 = (L : ℝ) := by
              have h1 : r + (L - r - 1) + 1 = L := by omega
              exact_mod_cast h1
            rw [hcard_split, Nat.cast_add]
            nlinarith
        · -- `a` is not active, so every `n ∈ S` is covered in `[a + 1, a + L)`
          have hS' : ∀ n ∈ S, ∃ k ∈ Finset.Ico (a + 1) ((a + 1) + (L - 1)), ∃ x y : ℝ,
              plays k = some x ∧ plays (k + 1) = some y ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y := by
            intro n hn
            obtain ⟨k, hk, x, y, hpk, hpk1, hxn, hny⟩ := hS n hn
            obtain ⟨hka, hkL⟩ := Finset.mem_Ico.mp hk
            have hk_ne : k ≠ a := by
              intro heq; subst heq
              exact ha ⟨by rw [hpk]; rfl, by rw [hpk1]; rfl⟩
            exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, x, y, hpk, hpk1, hxn, hny⟩
          have hih := ih (L - 1) (by omega) (a + 1) S hS'
          have hL1 : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; ring
          nlinarith

end ExactSenderRefAndLevelSync

/-! ## Section 2: Deterministic Hardware-DMA Containment & Multi-Outlier Factorial Moment -/

section SafeDevClampsAndOutlierBounds

open scoped Classical
variable [DecidableEq H]

omit [DecidableEq H] in
/-- 1-Lipschitz projection property of `safeDevReport`: whenever the true value `y` lies inside
`[now + refOff - tol, now + refOff + tol]`, clamping `reported` can only move it CLOSER to `y`! -/
theorem abs_safeDevReport_sub_le_of_mem {tol refOff now reported y : ℝ}
    (hlo : now + refOff - tol ≤ y) (hhi : y ≤ now + refOff + tol) :
    |safeDevReport tol refOff now reported - y| ≤ |reported - y| := by
  unfold safeDevReport
  change |max (now + refOff - tol) (min (now + refOff + tol) reported) - y| ≤ |reported - y|
  rw [abs_le]
  rcases le_total reported (now + refOff + tol) with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (now + refOff - tol) reported with h2 | h2
    · rw [max_eq_right h2]; exact abs_le.mp le_rfl
    · rw [max_eq_left h2]
      have hneg : reported - y ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]; constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : now + refOff - tol ≤ now + refOff + tol)]
    have hpos : 0 ≤ reported - y := by linarith
    rw [abs_of_nonneg hpos]; constructor <;> linarith

/-- **Deterministic hardware-DMA containment for `safeCapReport` (`cap_t0_mem_safeCapReport_Icc`):**
on EVERY kept capture block `b` (`w.source.kept b = true`) and EVERY `b' ∈ [b + 1 - devWin, b]`,
the true sender-clock timestamp `r_s(capture(b' * capBlock))` lies strictly inside `safeCapReport`'s
clamp interval (zero `hostPaused` clipping, zero `cbJitter` clipping, unconditionally!). -/
theorem cap_t0_mem_safeCapReport_Icc [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) {b b' : ℕ}
    (hkept : (unifiedWorld dep p).source.kept b = true)
    (hb'_le : b' ≤ b) (hb'_gap : b + 1 - b' ≤ 2 * knobs.devWinHalf + 1) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let now' := (w.clock dep.sender).read (w.source.handed b')
    let t0 := w.source.capture (b' * cfg.capBlock)
    let sp := capClampSpan cfg (2 * knobs.devWinHalf + 1)
    now' + (-sp) - (sp + knobs.devClampTol) ≤ (w.clock dep.sender).read t0
      ∧ (w.clock dep.sender).read t0 ≤ now' + (-sp) + (sp + knobs.devClampTol) := by
  intro w cfg now' t0 sp
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hcb_pos : 0 < cfg.capBlock := hcb_eq ▸ dep.devBlockSize_pos none
  have ht0_le_hand : t0 ≤ w.source.handed b' := by
    have hlt : b' * cfg.capBlock ≤ (b' + 1) * dep.devBlockSize none - 1 := by
      rw [hcb_eq, add_mul, one_mul]; omega
    exact (w.source.capture_strictMono.monotone hlt).trans (w.source.handed_after b')
  have hhi : (w.clock dep.sender).read t0 ≤ now' :=
    (w.clock dep.sender).strictMono.monotone ht0_le_hand
  have hkept_lt : w.source.handed b < w.source.capture ((b + dep.captureBuffer) * cfg.capBlock) := by
    have h := of_decide_eq_true hkept
    rw [hcb_eq]; exact h
  have hhand_le : w.source.handed b' ≤ w.source.handed b := w.source.handed_mono hb'_le
  have hlt_cap : w.source.handed b' < w.source.capture ((b + dep.captureBuffer) * cfg.capBlock) :=
    lt_of_le_of_lt hhand_le hkept_lt
  have hidx_le : b' * cfg.capBlock ≤ (b + dep.captureBuffer) * cfg.capBlock :=
    Nat.mul_le_mul_right _ (by omega)
  have hdt_cap : w.source.capture ((b + dep.captureBuffer) * cfg.capBlock) - t0
      ≤ Real.exp maxClockLogRate * sp := by
    have hsub := (unifiedWorld_capture_sub_bounds dep p hidx_le).2
    have hnum : (((b + dep.captureBuffer) * cfg.capBlock : ℕ) : ℝ) - ((b' * cfg.capBlock : ℕ) : ℝ)
        ≤ (((dep.captureBuffer + (2 * knobs.devWinHalf + 1)) * cfg.capBlock : ℕ) : ℝ) := by
      have hnat : (b + dep.captureBuffer) * cfg.capBlock - b' * cfg.capBlock
          ≤ (dep.captureBuffer + (2 * knobs.devWinHalf + 1)) * cfg.capBlock := by
        rw [← Nat.sub_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hcast : (((b + dep.captureBuffer) * cfg.capBlock - b' * cfg.capBlock : ℕ) : ℝ)
          ≤ (((dep.captureBuffer + (2 * knobs.devWinHalf + 1)) * cfg.capBlock : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_sub hidx_le] at hcast
    have hdiv : ((((b + dep.captureBuffer) * cfg.capBlock : ℕ) : ℝ) - ((b' * cfg.capBlock : ℕ) : ℝ))
          / dep.rate ≤ sp := by
      refine (div_le_div_of_nonneg_right hnum dep.rate_pos.le).trans_eq ?_
      dsimp only [sp]; unfold capClampSpan AlgConfig.capBufDur AlgConfig.blockDur
      change (((dep.captureBuffer + (2 * knobs.devWinHalf + 1)) * cfg.capBlock : ℕ) : ℝ) / dep.rate
        = (dep.captureBuffer : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
          + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
      push_cast; ring
    exact hsub.trans (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le)
  have hclk_diff : now' - (w.clock dep.sender).read t0 ≤ Real.exp (2 * maxClockLogRate) * sp := by
    have h1 := (unifiedWorld_clock_sub_bounds dep p dep.sender ht0_le_hand).2
    have h2 : w.source.handed b' - t0 ≤ Real.exp maxClockLogRate * sp := by linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos maxClockLogRate).le)
    have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * sp)
        = Real.exp (2 * maxClockLogRate) * sp := by
      rw [← mul_assoc, ← Real.exp_add, two_mul]
    rwa [hexp] at h3
  have hexp_lt2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
    have h1 : Real.exp (2 * maxClockLogRate) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.trans h2
  have hsp_nn : 0 ≤ sp := by
    dsimp only [sp]; unfold capClampSpan AlgConfig.capBufDur AlgConfig.blockDur
    have hr := dep.rate_pos
    change 0 ≤ (cfg.capBuffer : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
      + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
    positivity
  exact ⟨by nlinarith [hk.devClampTol_pos], by linarith [hk.devClampTol_pos]⟩

/-- **Deterministic clamp containment for `capReadExact` (`capRead_mem_clamp_Icc`):**
on every kept capture block `b`, `r_s(capture(b * capBlock)) ∈ [now - 2 * capBufDur, now]`,
so the outer `max (now - 2 * capBufDur) (min now rawCapRead)` clamp in `capReadExact` is 1-Lipschitz
around the true hardware timestamp! -/
theorem capRead_mem_clamp_Icc [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) {b : ℕ}
    (hkept : (unifiedWorld dep p).source.kept b = true) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let now := (w.clock dep.sender).read (w.source.handed b)
    let t0 := w.source.capture (b * cfg.capBlock)
    now - 2 * cfg.capBufDur ≤ (w.clock dep.sender).read t0
      ∧ (w.clock dep.sender).read t0 ≤ now := by
  intro w cfg now t0
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hcb_pos : 0 < cfg.capBlock := hcb_eq ▸ dep.devBlockSize_pos none
  have ht0_le_hand : t0 ≤ w.source.handed b := by
    have hlt : b * cfg.capBlock ≤ (b + 1) * dep.devBlockSize none - 1 := by
      rw [hcb_eq, add_mul, one_mul]; omega
    exact (w.source.capture_strictMono.monotone hlt).trans (w.source.handed_after b)
  have hhi : (w.clock dep.sender).read t0 ≤ now :=
    (w.clock dep.sender).strictMono.monotone ht0_le_hand
  have hkept_lt : w.source.handed b < w.source.capture ((b + dep.captureBuffer) * cfg.capBlock) := by
    have h := of_decide_eq_true hkept
    rw [hcb_eq]; exact h
  have hidx_le : b * cfg.capBlock ≤ (b + dep.captureBuffer) * cfg.capBlock :=
    Nat.mul_le_mul_right _ (Nat.le_add_right b _)
  have hdt_cap : w.source.capture ((b + dep.captureBuffer) * cfg.capBlock) - t0
      ≤ Real.exp maxClockLogRate * cfg.capBufDur := by
    have hsub := (unifiedWorld_capture_sub_bounds dep p hidx_le).2
    have hdiff : ((((b + dep.captureBuffer) * cfg.capBlock : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ))
          / dep.rate = cfg.capBufDur := by
      unfold AlgConfig.capBufDur AlgConfig.blockDur; push_cast
      change (((b : ℝ) + (dep.captureBuffer : ℝ)) * (cfg.capBlock : ℝ) - (b : ℝ) * (cfg.capBlock : ℝ))
          / dep.rate = (dep.captureBuffer : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
      ring
    rwa [hdiff] at hsub
  have hclk_diff : now - (w.clock dep.sender).read t0
      ≤ Real.exp (2 * maxClockLogRate) * cfg.capBufDur := by
    have h1 := (unifiedWorld_clock_sub_bounds dep p dep.sender ht0_le_hand).2
    have h2 : w.source.handed b - t0 ≤ Real.exp maxClockLogRate * cfg.capBufDur := by linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos maxClockLogRate).le)
    have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * cfg.capBufDur)
        = Real.exp (2 * maxClockLogRate) * cfg.capBufDur := by
      rw [← mul_assoc, ← Real.exp_add, two_mul]
    rwa [hexp] at h3
  have hexp_lt2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
    have h1 : Real.exp (2 * maxClockLogRate) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.trans h2
  have hcb_nn : 0 ≤ cfg.capBufDur := by
    unfold AlgConfig.capBufDur AlgConfig.blockDur
    have hr := dep.rate_pos
    change 0 ≤ (cfg.capBuffer : ℝ) * ((cfg.capBlock : ℝ) / dep.rate)
    positivity
  exact ⟨by nlinarith, hhi⟩

/-- **Deterministic hardware-DMA containment for `safeOutReport` (`out_t0_mem_safeOutReport_Icc`):**
on EVERY non-xrun played block `b` (`asked b < out k`, `k ∈ block b`) and EVERY
`b' ∈ [b + 1 - devWin, b]`, the true host-clock timestamp `r_h(out(b' * outBlock))` lies strictly
inside `safeOutReport`'s clamp interval (zero `hostPaused` clipping, zero `cbJitter` clipping!). -/
theorem out_t0_mem_safeOutReport_Icc [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (r : Fin R) {b b' k : ℕ}
    (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hlt_out : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k)
    (hb'_le : b' ≤ b) (hb'_gap : b + 1 - b' ≤ 2 * knobs.devWinHalf + 1) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let h := dep.host r
    let now' := (w.clock h).read ((w.speaker r).asked b')
    let t0 := (w.speaker r).out (b' * cfg.outBlock r)
    let sp := outClampSpan cfg (2 * knobs.devWinHalf + 1) r
    let hiLead := ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * cfg.speakerLead r
    now' + (hiLead - sp) - (sp + knobs.devClampTol) ≤ (w.clock h).read t0
      ∧ (w.clock h).read t0 ≤ now' + (hiLead - sp) + (sp + knobs.devClampTol) := by
  intro w cfg h now' t0 sp hiLead
  -- Upper bound: `t0 - asked b' ≤ exp κ * speakerLead r`, so `r_h t0 - now' ≤ exp(2κ) * lead ≤ physRateBoundK² * lead`
  have hob_eq : cfg.outBlock r = dep.devBlockSize (some (dep.device r)) := outBlock_eq dep r
  have hdt_req : t0 - (w.speaker r).asked b' ≤ Real.exp maxClockLogRate * dep.speakerLead r := by
    set g := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
    have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep (some (dep.device r))
    have hbd_g := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
    have hsurj : Function.Surjective (clockAdvance g) :=
      clockAdvance_surjective hcont
        (clockAdvance_tendsto_atTop_of_bdd hcont hbd_g)
        (clockAdvance_tendsto_atBot_of_bdd hcont hbd_g)
    have hreq_le_t0 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b' ≤ t0 := by
      have hlt : ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r
          ≤ ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate := by
        linarith [dep.speakerLead_pos r]
      have hmono := clockAdvanceTime_strictMono hcont hsurj
      dsimp only [t0]; rw [hob_eq]
      change PathSample.devTimeOf _ _ dep (some (dep.device r)) _ _
        ≤ PathSample.devTimeOf _ _ dep (some (dep.device r)) _ _
      unfold PathSample.devTimeOf
      exact hmono.monotone (by linarith)
    have hsub := Unisono.Spec.Streaming.clockAdvance_sub_bounds hcont hbd_g hreq_le_t0
    have hadv_eq : clockAdvance g t0 - clockAdvance g
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')
        = dep.speakerLead r := by
      dsimp only [t0]; rw [hob_eq]
      change clockAdvance g (PathSample.devTimeOf _ _ dep (some (dep.device r)) _ _)
          - clockAdvance g (PathSample.devTimeOf _ _ dep (some (dep.device r)) _ _) = _
      unfold PathSample.devTimeOf
      rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]
      ring
    rw [hadv_eq] at hsub
    have hprod : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have ht0_req : t0 - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
        ≤ Real.exp maxClockLogRate * dep.speakerLead r := by
      have h1 := mul_le_mul_of_nonneg_left hsub.1 (Real.exp_pos maxClockLogRate).le
      rwa [← mul_assoc, hprod, one_mul] at h1
    have hreq_le_asked : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
        ≤ (w.speaker r).asked b' := by
      have h1 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
          ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b' := by
        unfold PathSample.speakerPrePause
        exact (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg _ _ dep _ b' _)).trans
          (le_fifoMax (fun b'' =>
            let req := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b''
            req + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
              (some (dep.device r)) b'' req) b')
      exact h1.trans (le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _)
    linarith
  have hhi : (w.clock h).read t0 ≤ now' + hiLead := by
    rcases le_total ((w.speaker r).asked b') t0 with hle | hle
    · have hclk := (unifiedWorld_clock_sub_bounds dep p h hle).2
      have h1 := hclk.trans (mul_le_mul_of_nonneg_left hdt_req (Real.exp_pos _).le)
      have hexp : Real.exp maxClockLogRate ≤ (physRateBoundK : ℝ) :=
        exp_maxClockLogRate_lt_physRateBoundK.le
      have hexp2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
          ≤ (physRateBoundK : ℝ) * (physRateBoundK : ℝ) :=
        mul_le_mul hexp hexp (Real.exp_pos _).le (by rw [physRateBoundK_real]; norm_num)
      have h2 : (w.clock h).read t0 - now'
          ≤ ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r :=
        h1.trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hexp2 (dep.speakerLead_pos r).le)
      have hhi_eq : hiLead = ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r := rfl
      linarith
    · have hmono : (w.clock h).read t0 ≤ now' := (w.clock h).strictMono.monotone hle
      have hnn : 0 ≤ hiLead := by
        dsimp only [hiLead]; rw [physRateBoundK_real]
        exact mul_nonneg (by norm_num) (dep.speakerLead_pos r).le
      linarith
  -- Lower bound: `asked b' ≤ asked b < out k < out((b + 1) * outBlock)`, so `now' - r_h t0 ≤ exp(2κ) * devWin * outBlockDur`
  have hk_lt : k < (b + 1) * cfg.outBlock r := by
    simp only [PlaybackDevice.block, List.mem_range'] at hk_blk
    obtain ⟨m, hm, rfl⟩ := hk_blk
    rw [one_mul, hob_eq]
    have hmul : (b + 1) * dep.devBlockSize (some (dep.device r))
        = b * dep.devBlockSize (some (dep.device r)) + dep.devBlockSize (some (dep.device r)) := by
      rw [add_mul, one_mul]
    have hm' : m < dep.devBlockSize (some (dep.device r)) := by
      have hsub : (b + 1) * dep.devBlockSize (some (dep.device r))
          - b * dep.devBlockSize (some (dep.device r))
          = dep.devBlockSize (some (dep.device r)) := by rw [hmul, Nat.add_sub_cancel_left]
      exact hsub ▸ hm
    change b * dep.devBlockSize (some (dep.device r)) + m
      < (b + 1) * dep.devBlockSize (some (dep.device r))
    omega
  have hasked_lt : (w.speaker r).asked b' < (w.speaker r).out ((b + 1) * cfg.outBlock r) :=
    lt_trans (lt_of_le_of_lt ((w.speaker r).asked_mono hb'_le) hlt_out)
      ((w.speaker r).out_strictMono hk_lt)
  have hlo : now' - (w.clock h).read t0 ≤ Real.exp (2 * maxClockLogRate)
      * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r) := by
    rcases le_total t0 ((w.speaker r).asked b') with hle | hle
    · have hidx_le : b' * cfg.outBlock r ≤ (b + 1) * cfg.outBlock r :=
        Nat.mul_le_mul_right _ (by omega)
      have hout_sub := (unifiedWorld_out_sub_bounds dep p r hidx_le).2
      have hnum : ((((b + 1) * cfg.outBlock r : ℕ) : ℝ) - ((b' * cfg.outBlock r : ℕ) : ℝ)) / dep.rate
          ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by
        have hnat : (b + 1) * cfg.outBlock r - b' * cfg.outBlock r
            ≤ (2 * knobs.devWinHalf + 1) * cfg.outBlock r := by
          rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ hb'_gap
        have hcast : ((((b + 1) * cfg.outBlock r - b' * cfg.outBlock r : ℕ) : ℝ))
            ≤ (((2 * knobs.devWinHalf + 1) * cfg.outBlock r : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_sub hidx_le] at hcast
        refine (div_le_div_of_nonneg_right hcast dep.rate_pos.le).trans_eq ?_
        unfold AlgConfig.outBlockDur
        change (((2 * knobs.devWinHalf + 1) * cfg.outBlock r : ℕ) : ℝ) / dep.rate
          = ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * ((cfg.outBlock r : ℝ) / dep.rate)
        push_cast; ring
      have hdt : (w.speaker r).asked b' - t0
          ≤ Real.exp maxClockLogRate * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r) := by
        have h1 := hout_sub.trans (mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le)
        linarith
      have hclk := (unifiedWorld_clock_sub_bounds dep p h hle).2
      have h2 := hclk.trans (mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le)
      have hexp : Real.exp maxClockLogRate
            * (Real.exp maxClockLogRate * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r))
          = Real.exp (2 * maxClockLogRate)
            * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r) := by
        rw [← mul_assoc, ← Real.exp_add, ← two_mul]
      rw [hexp] at h2; exact h2
    · have hmono : now' ≤ (w.clock h).read t0 := (w.clock h).strictMono.monotone hle
      have hnn : 0 ≤ Real.exp (2 * maxClockLogRate)
          * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r) := by
        unfold AlgConfig.outBlockDur
        have hr := dep.rate_pos
        change 0 ≤ Real.exp (2 * maxClockLogRate)
          * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * ((cfg.outBlock r : ℝ) / dep.rate))
        positivity
      linarith
  have hexp_lt2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
    have h1 : Real.exp (2 * maxClockLogRate) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.trans h2
  have hsp_eq : sp = dep.speakerLead r + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by
    rfl
  have hhi_eq : hiLead = ((10006 / 10000 : ℝ) * (10006 / 10000 : ℝ)) * dep.speakerLead r := by
    dsimp only [hiLead]; rw [physRateBoundK_real]; rfl
  have hob_nn : 0 ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * cfg.outBlockDur r := by
    unfold AlgConfig.outBlockDur
    have hr := dep.rate_pos
    change 0 ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ) * ((cfg.outBlock r : ℝ) / dep.rate)
    positivity
  refine ⟨?_, by linarith [hk.devClampTol_pos]⟩
  rw [hsp_eq, hhi_eq]
  nlinarith [dep.speakerLead_pos r, hk.devClampTol_pos]

end SafeDevClampsAndOutlierBounds

section TimestampOutliers

open scoped Classical
set_option linter.concreteInstances false
variable [law : WorldPrior ℝ]

/-- Device outlier indicator predicate for device `x` on block `b'` at true DMA time `t0 b'`. -/
def devOutEvent (dep : Deployment H R) (x : Option (Fin R)) (b' : ℕ) (t0 : Time)
    (p : UnifiedSpace H R) : Prop :=
  let h := PathSample.devHost dep x
  let m := PathSample.hostRegime (extractHyper p.1) h t0
  p.2 (.devOutU x b')
    < law.outlierCap * sigmoid ((law.outlier.intercept + law.outlier.slope * PathSample.xiOs (extractHyper p.1) h
      + law.outlier.sd * (extractHyper p.1) (.devRegimeParam x DeviceDraw.outlierProbability m))
      + law.outlierMod * Real.tanh (PathSample.devGP (extractHyper p.1) x DeviceGP.outlier t0))

/-- The predicate used to count corrupted reports is exactly the scalar
threshold evaluated by the simulator at the selected regime and time. -/
theorem devOutEvent_kernel (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time)
    (p : UnifiedSpace H R) :
    let h := PathSample.devHost dep x
    let m := PathSample.hostRegime (extractHyper p.1) h t
    devOutEvent dep x b t p ↔ p.2 (.devOutU x b) <
      devOutProbK (PathSample.xiOs (extractHyper p.1) h)
        (p.1 (.devRegimeParam x DeviceDraw.outlierProbability m))
        (PathSample.devGP (extractHyper p.1) x DeviceGP.outlier t) := by
  intro h m
  unfold devOutProbK
  rw [sigmoidK_eq]
  rfl

theorem measurableSet_devOutEvent (dep : Deployment H R) (x : Option (Fin R)) (b' : ℕ)
    {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    MeasurableSet {p : UnifiedSpace H R | devOutEvent dep x b' (τ p) p} := by
  unfold devOutEvent
  set h := PathSample.devHost dep x
  have hM := fp_measurable_hostRegime h hτ
  have hMark : Measurable fun p : UnifiedSpace H R =>
      (extractHyper p.1) (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ p))) :=
    measurable_hyperRegimeEval (Z := fun k θ => θ (.devRegimeParam x DeviceDraw.outlierProbability k))
      (fun k => measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.outlierProbability k : HyperCoord H R)) hM
  have hGP : Measurable fun p : UnifiedSpace H R =>
      PathSample.devGP (extractHyper p.1) x DeviceGP.outlier (τ p) := by
    unfold PathSample.devGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    have hdiv : Measurable fun p : UnifiedSpace H R =>
        τ p / Real.exp (Real.log law.deviceModulationTime.median + law.deviceModulationTime.logSd * p.1 (.devModTimeG x DeviceGP.outlier)) :=
      hτ.div (by fun_prop)
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (HyperCoord.devModGP x DeviceGP.outlier : HyperCoord H R)).comp measurable_fst).prodMk hdiv)
  have hxi : Measurable fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) h := by
    unfold PathSample.xiOs extractHyper extractHyperCoord; dsimp only; fun_prop
  have hrhs : Measurable fun p : UnifiedSpace H R =>
      law.outlierCap * sigmoid ((law.outlier.intercept + law.outlier.slope * PathSample.xiOs (extractHyper p.1) h
        + law.outlier.sd * (extractHyper p.1) (.devRegimeParam x DeviceDraw.outlierProbability
          (PathSample.hostRegime (extractHyper p.1) h (τ p))))
        + law.outlierMod * Real.tanh (PathSample.devGP (extractHyper p.1) x DeviceGP.outlier (τ p))) := by
    have hsig_m : Measurable sigmoid := by unfold sigmoid; fun_prop
    have htanh_m : Measurable Real.tanh := by
      have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
      rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
    exact measurable_const.mul (hsig_m.comp
      (((measurable_const.add (measurable_const.mul hxi)).add
        (measurable_const.mul hMark)).add (measurable_const.mul (htanh_m.comp hGP))))
  exact measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU x b' : DynCoord H R)).comp measurable_snd) hrhs

theorem measurableSet_devOut_count (dep : Deployment H R) (x : Option (Fin R))
    (A : Finset ℕ) (q : ℕ) {τ : ℕ → UnifiedSpace H R → Time}
    (hτ_m : ∀ b' ∈ A, Measurable (τ b')) :
    MeasurableSet {p : UnifiedSpace H R |
      q ≤ (A.filter fun b' => devOutEvent dep x b' (τ b' p) p).card} := by
  have hcnt_m : Measurable fun p : UnifiedSpace H R =>
      (A.filter fun b' => devOutEvent dep x b' (τ b' p) p).card := by
    have hrew : (fun p : UnifiedSpace H R =>
          (A.filter fun b' => devOutEvent dep x b' (τ b' p) p).card)
        = fun p => ∑ b' ∈ A, ({p' : UnifiedSpace H R | devOutEvent dep x b' (τ b' p') p'}).indicator
            (fun _ => (1 : ℕ)) p := funext fun p => by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases h : devOutEvent dep x b' (τ b' p) p <;> simp [h]
    rw [hrew]
    exact Finset.measurable_sum A fun b' hb' =>
      measurable_const.indicator (measurableSet_devOutEvent dep x b' (hτ_m b' hb'))
  exact measurableSet_le measurable_const hcnt_m

/-- Gaussian moment from the common OS score and the independent regime mark. -/
theorem outlierLogMoment_real (m : ℕ) (η : ℝ) :
    outlierLogMoment m η = (m : ℝ) * Real.log law.outlierCap
      + (outlierIntercept * (m * η) + outlierVariance * (m * η)^2 / 2) := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  unfold outlierLogMoment
  rw [two, sq]
  rfl

/-- The order-m factorial estimate before minimizing over orders. -/
def fpDevOutCountTail (L q m : ℕ) (η : ℝ) : ℝ :=
  if m = 0 ∨ q < m then 1
  else ((L.choose m : ℝ) / (q.choose m : ℝ)) * Real.exp (outlierLogMoment m η)

variable [support : TimingSupport law]

private theorem outlierCap_pos : 0 < law.outlierCap :=
  (support.fractions _ (by simp [WorldPrior.fractions])).1

private theorem outlier_exp (m : ℕ) (η : ℝ) :
    Real.exp (outlierLogMoment m η) =
      law.outlierCap ^ m * Real.exp (η * outlierIntercept * (m : ℝ) +
        ((η * law.outlier.slope * m)^2 / 2 + (η * law.outlier.sd * m)^2 / 2)) := by
  rw [outlierLogMoment_real, Real.exp_add, Real.exp_natCast_mul, Real.exp_log outlierCap_pos]
  change _ * Real.exp (_ + (law.outlier.slope * law.outlier.slope + law.outlier.sd * law.outlier.sd) * _ / 2) = _
  congr 2
  ring

/-- Common host stress and arbitrary switches are allowed. Only the
uniform event draws and outlier probability marks must be independent
of the report times. -/
theorem unified_devOut_subset_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) {S : Finset ℕ} (hSm : 0 < S.card)
    {τ : ℕ → UnifiedSpace H R → Time}
    (hτ_m : ∀ b' ∈ S, Measurable (τ b'))
    (hτ_noU : ∀ b' ∈ S, ∀ c ∈ S, ∀ θ ω₁ ω₂,
      (∀ d ≠ .devOutU x c, ω₁ d = ω₂ d) → τ b' (θ, ω₁) = τ b' (θ, ω₂))
    (hτ_noMark : ∀ b' ∈ S, ∀ r : ℤ, ∀ θ₁ θ₂ ω,
      (∀ c ≠ .devRegimeParam x DeviceDraw.outlierProbability r, θ₁ c = θ₂ c) → τ b' (θ₁, ω) = τ b' (θ₂, ω)) :
    unifiedMeasure {p : UnifiedSpace H R | ∀ b' ∈ S, devOutEvent dep x b' (τ b' p) p}
      ≤ ENNReal.ofReal (Real.exp (outlierLogMoment S.card η)) := by
  rw [outlier_exp]
  have hc := outlierCap_pos
  let offset : ℝ := η * outlierIntercept
  let b : ℝ := η * law.outlier.slope
  let s : ℝ := η * law.outlier.sd
  set h := PathSample.devHost dep x
  set m := S.card
  let P_b : ℕ → UnifiedSpace H R → ℝ := fun b' p =>
    law.outlierCap * Real.exp (offset + b * p.1 (.xiHostOs h)
      + s * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))
  have hP_m : ∀ b' ∈ S, Measurable (P_b b') := fun b' hb' => by
    dsimp only [P_b]
    have hM := fp_measurable_hostRegime h (hτ_m b' hb')
    have hMark := measurable_hyperRegimeEval (Z := fun k θ => θ (.devRegimeParam x DeviceDraw.outlierProbability k))
      (fun k => measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.outlierProbability k : HyperCoord H R)) hM
    exact measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst))).add
        (measurable_const.mul hMark)))
  have hP_nn : ∀ b' p, 0 ≤ P_b b' p := fun b' p => by dsimp only [P_b]; positivity
  -- Step 1: Bound `devOutEvent` by `p.2 (.devOutU x b') < P_b b' p`
  have hsub : {p : UnifiedSpace H R | ∀ b' ∈ S, devOutEvent dep x b' (τ b' p) p}
      ⊆ {p : UnifiedSpace H R | ∀ b' ∈ S, p.2 (.devOutU x b') < P_b b' p} := fun p hp b' hb' => by
    have h1 := hp b' hb'
    unfold devOutEvent at h1
    refine lt_of_lt_of_le h1 ?_
    dsimp only [P_b]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine (sigmoid_le_exp_pow hη.1 hη.2 _).trans (Real.exp_le_exp.mpr ?_)
    let g := PathSample.devGP (extractHyper p.1) x DeviceGP.outlier (τ b' p)
    have hmod : law.outlierMod * Real.tanh g ≤ |law.outlierMod| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Streaming.abs_tanh_lt_one _).le)
    let z : ℝ := p.1 (.xiHostOs h)
    let v : ℝ := p.1 (.devRegimeParam x DeviceDraw.outlierProbability
      (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))
    change η * (law.outlier.intercept + law.outlier.slope * z + law.outlier.sd * v
      + law.outlierMod * Real.tanh g) ≤
        η * (law.outlier.intercept + |law.outlierMod|) + η * law.outlier.slope * z + η * law.outlier.sd * v
    linarith only [mul_le_mul_of_nonneg_left hmod hη.1]
  -- Step 2: Weighted stripping of each independent `Uniform[0, 1]` coordinate `devOutU x b'`
  have hunit_Iio : ∀ a : ℝ, unitUniform (Set.Iio a) ≤ ENNReal.ofReal a := unitUniform_Iio_le_fp
  have hstrip : ∀ T : Finset ℕ, T ⊆ S →
      ∀ W : UnifiedSpace H R → ℝ≥0∞, Measurable W →
        (∀ b' ∈ T, ∀ θ ω₁ ω₂, (∀ d ≠ .devOutU x b', ω₁ d = ω₂ d) → W (θ, ω₁) = W (θ, ω₂)) →
        ∫⁻ p : UnifiedSpace H R,
            ({p' : UnifiedSpace H R | ∀ b' ∈ T, p'.2 (.devOutU x b') < P_b b' p'}).indicator W p
            ∂unifiedMeasure
          ≤ ∫⁻ p : UnifiedSpace H R, W p * ENNReal.ofReal (∏ b' ∈ T, P_b b' p) ∂unifiedMeasure := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _ W _ _
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
          Set.indicator_univ, Finset.prod_empty, ENNReal.ofReal_one, mul_one, le_rfl]
    | @insert a T ha ih =>
        intro hTS W hWm hWind
        have haS : a ∈ S := hTS (Finset.mem_insert_self a T)
        have hTS' : T ⊆ S := (Finset.subset_insert a T).trans hTS
        let evT : Set (UnifiedSpace H R) := {p | ∀ b' ∈ T, p.2 (.devOutU x b') < P_b b' p}
        have hevT_m : MeasurableSet evT := by
          have heq : evT = ⋂ b' ∈ T, {p : UnifiedSpace H R | p.2 (.devOutU x b') < P_b b' p} := by
            ext p; simp [evT]
          rw [heq]
          exact MeasurableSet.biInter T.countable_toSet fun b' hb' =>
            measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU x b' : DynCoord H R)).comp measurable_snd)
              (hP_m b' (hTS' hb'))
        have hPa_m : Measurable (P_b a) := hP_m a haS
        let V : UnifiedSpace H R → ℝ≥0∞ := evT.indicator W
        have hV_m : Measurable V := hWm.indicator hevT_m
        let Z : UnifiedSpace H R → ℝ × ℝ≥0∞ := fun p => (P_b a p, V p)
        have hZ_m : Measurable Z := hPa_m.prodMk hV_m
        have hUa_m : Measurable fun p : UnifiedSpace H R => p.2 (.devOutU x a) :=
          (measurable_pi_apply (DynCoord.devOutU x a : DynCoord H R)).comp measurable_snd
        have hind_a : IndepFun Z (fun p : UnifiedSpace H R => p.2 (.devOutU x a)) unifiedMeasure := by
          refine indepFun_unified_dynCoord (.devOutU x a) ⟨0⟩ hZ_m fun θ ω₁ ω₂ hne => ?_
          have hPa_eq : P_b a (θ, ω₁) = P_b a (θ, ω₂) := by
            dsimp only [P_b]; rw [hτ_noU a haS a haS θ ω₁ ω₂ hne]
          have hW_eq : W (θ, ω₁) = W (θ, ω₂) := hWind a (Finset.mem_insert_self a T) θ ω₁ ω₂ hne
          have hev_iff : (θ, ω₁) ∈ evT ↔ (θ, ω₂) ∈ evT := by
            simp only [evT, Set.mem_ofPred_eq]
            refine forall₂_congr fun b' hb' => ?_
            have hne_ab : b' ≠ a := fun h => ha (h ▸ hb')
            have hU_eq : ω₁ (.devOutU x b') = ω₂ (.devOutU x b') :=
              hne (.devOutU x b') (by intro heq; injection heq; exact hne_ab (by assumption))
            have hPb_eq : P_b b' (θ, ω₁) = P_b b' (θ, ω₂) := by
              dsimp only [P_b]; rw [hτ_noU b' (hTS' hb') a haS θ ω₁ ω₂ hne]
            rw [hU_eq, hPb_eq]
          have hV_eq : V (θ, ω₁) = V (θ, ω₂) := by
            dsimp only [V]
            by_cases hp : (θ, ω₁) ∈ evT
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hev_iff.mp hp), hW_eq]
            · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (hev_iff.mpr h))]
          exact Prod.ext hPa_eq hV_eq
        -- Integrate out `p.2 (.devOutU x a) ~ unitUniform` via `indepFun_iff_map_prod_eq_prod_map_map`
        let F : (ℝ × ℝ≥0∞) × ℝ → ℝ≥0∞ := fun q => if q.2 < q.1.1 then q.1.2 else 0
        have hF_m : Measurable F := by
          have hlt_m : MeasurableSet {q : (ℝ × ℝ≥0∞) × ℝ | q.2 < q.1.1} :=
            measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)
          exact Measurable.ite hlt_m (measurable_snd.comp measurable_fst) measurable_const
        have hpt_eq : (fun p : UnifiedSpace H R =>
              ({p' : UnifiedSpace H R | ∀ b' ∈ insert a T, p'.2 (.devOutU x b') < P_b b' p'}).indicator W p)
            = fun p => F (Z p, p.2 (.devOutU x a)) := funext fun p => by
          dsimp only [F, Z, V]
          by_cases hpa : p.2 (.devOutU x a) < P_b a p
          · rw [ite_eq_left hpa]
            by_cases hpT : p ∈ evT
            · rw [Set.indicator_of_mem hpT, Set.indicator_of_mem (by
                intro b' hb'; rcases Finset.mem_insert.mp hb' with rfl | hT
                · exact hpa
                · exact hpT b' hT)]
            · rw [Set.indicator_of_notMem hpT, Set.indicator_of_notMem (by
                intro hall; exact hpT fun b' hb' => hall b' (Finset.mem_insert_of_mem hb'))]
          · rw [ite_eq_right hpa, Set.indicator_of_notMem (by
              intro hall; exact hpa (hall a (Finset.mem_insert_self a T)))]
        have hstep1 : ∫⁻ p : UnifiedSpace H R,
              ({p' : UnifiedSpace H R | ∀ b' ∈ insert a T, p'.2 (.devOutU x b') < P_b b' p'}).indicator W p
              ∂unifiedMeasure
            ≤ ∫⁻ p : UnifiedSpace H R, evT.indicator (fun p' => W p' * ENNReal.ofReal (P_b a p')) p
              ∂unifiedMeasure := by
          rw [hpt_eq]
          have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ_m.aemeasurable hUa_m.aemeasurable).mp hind_a
          rw [(hasLaw_unified_dynCoord (.devOutU x a)).map_eq] at hmap
          change unifiedMeasure.map (fun p => (Z p, p.2 (.devOutU x a)))
            = (unifiedMeasure.map Z).prod unitUniform at hmap
          have h1 := lintegral_map (μ := unifiedMeasure) hF_m (hZ_m.prodMk hUa_m)
          rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
          rw [← h1]
          have hinner : ∀ z : ℝ × ℝ≥0∞, ∫⁻ u : ℝ, F (z, u) ∂unitUniform ≤ z.2 * ENNReal.ofReal z.1 := fun z => by
            have hrew : (fun u : ℝ => F (z, u)) = (Set.Iio z.1).indicator (fun _ => z.2) := funext fun u => by
              dsimp only [F]; by_cases hu : u < z.1 <;> simp [hu]
            rw [hrew, lintegral_indicator_const measurableSet_Iio]
            exact mul_le_mul_right (hunit_Iio z.1) z.2
          have h2 : ∫⁻ z : ℝ × ℝ≥0∞, (∫⁻ u : ℝ, F (z, u) ∂unitUniform) ∂(unifiedMeasure.map Z)
              ≤ ∫⁻ z : ℝ × ℝ≥0∞, z.2 * ENNReal.ofReal z.1 ∂(unifiedMeasure.map Z) :=
            lintegral_mono hinner
          refine h2.trans_eq ?_
          have hmZ_prod : Measurable fun z : ℝ × ℝ≥0∞ => z.2 * ENNReal.ofReal z.1 :=
            measurable_snd.mul (ENNReal.measurable_ofReal.comp measurable_fst)
          rw [lintegral_map hmZ_prod hZ_m]
          refine lintegral_congr fun p => ?_
          dsimp only [Z, V]
          by_cases hp : p ∈ evT <;> simp [hp]
        -- Apply IH to `W' p := W p * ofReal (P_b a p)` on `T`
        let W' : UnifiedSpace H R → ℝ≥0∞ := fun p => W p * ENNReal.ofReal (P_b a p)
        have hW'_m : Measurable W' := hWm.mul (ENNReal.measurable_ofReal.comp hPa_m)
        have hW'_ind : ∀ b' ∈ T, ∀ θ ω₁ ω₂,
            (∀ d ≠ .devOutU x b', ω₁ d = ω₂ d) → W' (θ, ω₁) = W' (θ, ω₂) := fun b' hb' θ ω₁ ω₂ hne => by
          dsimp only [W']
          rw [hWind b' (Finset.mem_insert_of_mem hb') θ ω₁ ω₂ hne]
          congr 2; dsimp only [P_b]; rw [hτ_noU a haS b' (hTS' hb') θ ω₁ ω₂ hne]
        refine hstep1.trans ((ih hTS' W' hW'_m hW'_ind).trans_eq ?_)
        refine lintegral_congr fun p => ?_
        dsimp only [W']
        rw [Finset.prod_insert ha, ENNReal.ofReal_mul (hP_nn a p), mul_assoc]
  have hstep2 : unifiedMeasure {p : UnifiedSpace H R | ∀ b' ∈ S, p.2 (.devOutU x b') < P_b b' p}
      ≤ ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (∏ b' ∈ S, P_b b' p) ∂unifiedMeasure := by
    have h1 := hstrip S Finset.Subset.rfl (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ _ _ _ _ => rfl)
    have hevS_m : MeasurableSet {p' : UnifiedSpace H R | ∀ b' ∈ S, p'.2 (.devOutU x b') < P_b b' p'} := by
      have heq : {p' : UnifiedSpace H R | ∀ b' ∈ S, p'.2 (.devOutU x b') < P_b b' p'}
          = ⋂ b' ∈ S, {p' : UnifiedSpace H R | p'.2 (.devOutU x b') < P_b b' p'} := by ext p; simp
      rw [heq]
      exact MeasurableSet.biInter S.countable_toSet fun b' hb' =>
        measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU x b' : DynCoord H R)).comp measurable_snd)
          (hP_m b' hb')
    rw [lintegral_indicator_const hevS_m, one_mul] at h1
    simpa only [one_mul] using h1
  -- Jensen avoids treating repeated marks in the same regime as independent.
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hSm
  have hprod_le_avg : ∀ p : UnifiedSpace H R,
      ∏ b' ∈ S, P_b b' p
        ≤ law.outlierCap ^ m * Real.exp (offset * (m : ℝ))
          * ((1 / (m : ℝ)) * ∑ b' ∈ S, Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
              * Real.exp ((s * (m : ℝ))
                  * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))) := by
    intro p
    have hprod_eq : ∏ b' ∈ S, P_b b' p
        = law.outlierCap ^ m * Real.exp (offset * (m : ℝ))
          * Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
          * Real.exp (∑ b' ∈ S, (1 / (m : ℝ)) * ((s * (m : ℝ))
              * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))) := by
      dsimp only [P_b]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      have hsum_arg : ∑ b' ∈ S, (offset + b * p.1 (.xiHostOs h)
              + s * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))
          = offset * (m : ℝ) + (b * (m : ℝ)) * p.1 (.xiHostOs h)
            + ∑ b' ∈ S, (1 / (m : ℝ)) * ((s * (m : ℝ))
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        have hinner : ∑ b' ∈ S, (1 / (m : ℝ)) * ((s * (m : ℝ))
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))
            = ∑ b' ∈ S, s
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))) :=
          Finset.sum_congr rfl fun _ _ => by field_simp [hm_pos.ne']
        rw [hinner]; ring
      rw [hsum_arg, Real.exp_add, Real.exp_add]; ring
    have hjensen : Real.exp (∑ b' ∈ S, (1 / (m : ℝ)) * ((s * (m : ℝ))
            * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
        ≤ ∑ b' ∈ S, (1 / (m : ℝ)) * Real.exp ((s * (m : ℝ))
            * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))) := by
      have hw_nn : ∀ b' ∈ S, (0 : ℝ) ≤ 1 / (m : ℝ) := fun _ _ => by positivity
      have hw_sum : ∑ _b' ∈ S, (1 / (m : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hm_pos.ne'
      have hconv := ConvexOn.map_sum_le convexOn_exp
        (p := fun b' => (s * (m : ℝ))
          * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))
        hw_nn hw_sum (fun _ _ => Set.mem_univ _)
      simpa only [smul_eq_mul] using hconv
    have hjensen' : Real.exp (∑ b' ∈ S, (1 / (m : ℝ)) * ((s * (m : ℝ))
            * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
        ≤ (1 / (m : ℝ)) * ∑ b' ∈ S, Real.exp ((s * (m : ℝ))
            * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))) :=
      hjensen.trans_eq (Finset.mul_sum _ _ _).symm
    rw [hprod_eq]
    have hmul_sum : Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
          * ((1 / (m : ℝ)) * ∑ b' ∈ S, Real.exp ((s * (m : ℝ))
              * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
        = (1 / (m : ℝ)) * ∑ b' ∈ S, Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
            * Real.exp ((s * (m : ℝ))
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))) := by
      rw [mul_left_comm, Finset.mul_sum]
    calc _ ≤ law.outlierCap ^ m * Real.exp (offset * (m : ℝ))
            * Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
            * ((1 / (m : ℝ)) * ∑ b' ∈ S, Real.exp ((s * (m : ℝ))
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))) :=
          mul_le_mul_of_nonneg_left hjensen' (by positivity)
      _ = _ := by rw [mul_assoc _ (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))), hmul_sum]
  have hterm_int : ∀ b' ∈ S,
      ∫⁻ p : UnifiedSpace H R,
          ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
            * Real.exp ((s * (m : ℝ))
              * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
          ∂unifiedMeasure
        = ENNReal.ofReal (Real.exp (((b * m) ^ 2 / 2 + (s * m) ^ 2 / 2))) := fun b' hb' => by
    have hsep : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
          * Real.exp ((s * (m : ℝ))
            * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
        = ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (Real.exp ((s * (m : ℝ))
              * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))) :=
      fun p => ENNReal.ofReal_mul (Real.exp_pos _).le
    simp_rw [hsep]
    have hWm : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))) := by fun_prop
    have hMm : Measurable fun p : UnifiedSpace H R =>
        PathSample.hostRegime (extractHyper p.1) h (τ b' p) :=
      fp_measurable_hostRegime h (hτ_m b' hb')
    rw [lintegral_unified_regimeExp_eq (c := fun r => .devRegimeParam x DeviceDraw.outlierProbability r)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      hWm hMm
      (fun r θ₁ θ₂ ω hne' => by
        have hxi : θ₁ (.xiHostOs h) = θ₂ (.xiHostOs h) := hne' (.xiHostOs h) (by simp)
        have hM_eq : PathSample.hostRegime (extractHyper θ₁) h (τ b' (θ₁, ω))
            = PathSample.hostRegime (extractHyper θ₂) h (τ b' (θ₂, ω)) := by
          unfold PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
            hτ_noMark b' hb' r θ₁ θ₂ ω hne']
        exact Prod.ext (by dsimp only; rw [hxi]) hM_eq) (s * (m : ℝ))]
    have hxi_int : ∫⁻ p : UnifiedSpace H R,
          ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))) ∂unifiedMeasure
        = ENNReal.ofReal (Real.exp ((b * (m : ℝ)) ^ 2 / 2)) := by
      have hm_xi : Measurable fun θ : HyperSpace H R =>
          ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * θ (.xiHostOs h))) := by fun_prop
      rw [lintegral_unified_fst hm_xi]
      exact lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (b * (m : ℝ))
    rw [hxi_int, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hmTerm : ∀ b' ∈ S, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
        * Real.exp ((s * (m : ℝ))
          * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p))))) :=
    fun b' hb' => by
      have hM := fp_measurable_hostRegime h (hτ_m b' hb')
      have hMark := measurable_hyperRegimeEval (Z := fun k θ => θ (.devRegimeParam x DeviceDraw.outlierProbability k))
        (fun k => measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.outlierProbability k : HyperCoord H R)) hM
      exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp
          measurable_fst))).mul (Real.measurable_exp.comp (measurable_const.mul hMark)))
  calc unifiedMeasure {p : UnifiedSpace H R | ∀ b' ∈ S, devOutEvent dep x b' (τ b' p) p}
      ≤ unifiedMeasure {p : UnifiedSpace H R | ∀ b' ∈ S, p.2 (.devOutU x b') < P_b b' p} :=
          measure_mono hsub
    _ ≤ ∫⁻ p, ENNReal.ofReal (∏ b' ∈ S, P_b b' p) ∂unifiedMeasure := hstep2
    _ ≤ ∫⁻ p, ENNReal.ofReal (law.outlierCap ^ m * Real.exp (offset * (m : ℝ)) * (1 / (m : ℝ)))
          * ∑ b' ∈ S, ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
              * Real.exp ((s * (m : ℝ))
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
          ∂unifiedMeasure := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hprod_le_avg p])
    _ = ENNReal.ofReal (law.outlierCap ^ m * Real.exp (offset * (m : ℝ)) * (1 / (m : ℝ)))
          * ∑ b' ∈ S, ∫⁻ p, ENNReal.ofReal (Real.exp ((b * (m : ℝ)) * p.1 (.xiHostOs h))
              * Real.exp ((s * (m : ℝ))
                * p.1 (.devRegimeParam x DeviceDraw.outlierProbability (PathSample.hostRegime (extractHyper p.1) h (τ b' p)))))
              ∂unifiedMeasure := by
          rw [lintegral_const_mul _ (Finset.measurable_sum S hmTerm),
            lintegral_finset_sum_meas unifiedMeasure S _ hmTerm]
    _ = ENNReal.ofReal (law.outlierCap ^ m * Real.exp (offset * (m : ℝ) + ((b * m) ^ 2 / 2 + (s * m) ^ 2 / 2))) := by
          rw [Finset.sum_congr rfl hterm_int, Finset.sum_const, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcancel : law.outlierCap ^ m * Real.exp (offset * (m : ℝ)) * (1 / (m : ℝ))
                * ((m : ℝ) * Real.exp (((b * m) ^ 2 / 2 + (s * m) ^ 2 / 2)))
              = law.outlierCap ^ m * (Real.exp (offset * (m : ℝ)) * Real.exp (((b * m) ^ 2 / 2 + (s * m) ^ 2 / 2))) := by
            field_simp [hm_pos.ne']
          rw [hcancel, ← Real.exp_add]

/-- Sum over subsets and divide by the number of witnesses on the bad event. -/
theorem unified_devOut_count_ge_prob_le (dep : Deployment H R) (x : Option (Fin R))
    (A : Finset ℕ) (q m : ℕ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {τ : ℕ → UnifiedSpace H R → Time}
    (hτ_m : ∀ b' ∈ A, Measurable (τ b'))
    (hτ_noU : ∀ b' ∈ A, ∀ c ∈ A, ∀ θ ω₁ ω₂,
      (∀ d ≠ .devOutU x c, ω₁ d = ω₂ d) → τ b' (θ, ω₁) = τ b' (θ, ω₂))
    (hτ_noMark : ∀ b' ∈ A, ∀ r : ℤ, ∀ θ₁ θ₂ ω,
      (∀ c ≠ .devRegimeParam x DeviceDraw.outlierProbability r, θ₁ c = θ₂ c) → τ b' (θ₁, ω) = τ b' (θ₂, ω)) :
    unifiedMeasure {p : UnifiedSpace H R |
        q ≤ (A.filter fun b' => devOutEvent dep x b' (τ b' p) p).card}
      ≤ ENNReal.ofReal (fpDevOutCountTail A.card q m η) := by
  unfold fpDevOutCountTail
  by_cases htriv : m = 0 ∨ q < m
  · rw [ite_eq_left htriv, ENNReal.ofReal_one]
    exact prob_le_one
  · rw [ite_eq_right htriv]
    push Not at htriv
    obtain ⟨hm0, hmq⟩ := htriv
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hqm_pos : 0 < q.choose m := Nat.choose_pos hmq
    have hqm_posR : (0 : ℝ) < (q.choose m : ℝ) := Nat.cast_pos.mpr hqm_pos
    have hqm_ne0 : (q.choose m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hqm_pos.ne'
    have hqm_top : (q.choose m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    let E : Set (UnifiedSpace H R) :=
      {p | q ≤ (A.filter fun b' => devOutEvent dep x b' (τ b' p) p).card}
    let evS : Finset ℕ → Set (UnifiedSpace H R) := fun S =>
      {p | ∀ b' ∈ S, devOutEvent dep x b' (τ b' p) p}
    have hev_one_m : ∀ b' ∈ A, MeasurableSet {p : UnifiedSpace H R | devOutEvent dep x b' (τ b' p) p} := by
      exact fun b' hb' => measurableSet_devOutEvent dep x b' (hτ_m b' hb')
    have hevS_m : ∀ S ∈ A.powersetCard m, MeasurableSet (evS S) := fun S hS => by
      have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
      have heq : evS S = ⋂ b' ∈ S, {p : UnifiedSpace H R | devOutEvent dep x b' (τ b' p) p} := by
        ext p; simp [evS]
      rw [heq]
      exact MeasurableSet.biInter S.countable_toSet fun b' hb' => hev_one_m b' (hSA hb')
    have hpt : ∀ p : UnifiedSpace H R,
        E.indicator (fun _ => (q.choose m : ℝ≥0∞)) p
          ≤ ∑ S ∈ A.powersetCard m, (evS S).indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        set B := A.filter fun b' => devOutEvent dep x b' (τ b' p) p
        have hqB : q ≤ B.card := hp
        have hch : q.choose m ≤ B.card.choose m := Nat.choose_le_choose m hqB
        have hcard_eq : (B.powersetCard m).card = B.card.choose m := Finset.card_powersetCard m B
        have hsub_ps : B.powersetCard m ⊆ (A.powersetCard m).filter fun S => p ∈ evS S := by
          intro S hS
          obtain ⟨hSB, hSc⟩ := Finset.mem_powersetCard.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSB.trans (Finset.filter_subset _ _), hSc⟩, ?_⟩
          intro b' hb'
          exact (Finset.mem_filter.mp (hSB hb')).2
        have hsum_eq : ∑ S ∈ A.powersetCard m, (evS S).indicator (fun _ => (1 : ℝ≥0∞)) p
            = (((A.powersetCard m).filter fun S => p ∈ evS S).card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases h : p ∈ evS S <;> simp [h]
        rw [hsum_eq]
        exact Nat.cast_le.mpr (hch.trans (hcard_eq.symm.le.trans (Finset.card_le_card hsub_ps)))
      · rw [Set.indicator_of_notMem hp]; exact bot_le
    have hE_m : MeasurableSet E := measurableSet_devOut_count dep x A q hτ_m
    have hint_le : (q.choose m : ℝ≥0∞) * unifiedMeasure E
        ≤ ∑ S ∈ A.powersetCard m, unifiedMeasure (evS S) := by
      calc (q.choose m : ℝ≥0∞) * unifiedMeasure E
          = ∫⁻ p, E.indicator (fun _ => (q.choose m : ℝ≥0∞)) p ∂unifiedMeasure := by
              rw [lintegral_indicator_const hE_m]
        _ ≤ ∫⁻ p, ∑ S ∈ A.powersetCard m, (evS S).indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure :=
              lintegral_mono hpt
        _ = ∑ S ∈ A.powersetCard m,
              ∫⁻ p, (evS S).indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure :=
              lintegral_finset_sum_meas unifiedMeasure _ _ fun S hS =>
                measurable_const.indicator (hevS_m S hS)
        _ = ∑ S ∈ A.powersetCard m, unifiedMeasure (evS S) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [lintegral_indicator_const (hevS_m S hS), one_mul]
    have hsum_bd : ∑ S ∈ A.powersetCard m, unifiedMeasure (evS S)
        ≤ ENNReal.ofReal ((A.card.choose m : ℝ) * Real.exp (outlierLogMoment m η)) := by
      have hterm : ∀ S ∈ A.powersetCard m, unifiedMeasure (evS S)
          ≤ ENNReal.ofReal (Real.exp (outlierLogMoment m η)) := by
        intro S hS
        obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS
        have hb := unified_devOut_subset_prob_le dep x hη (S := S) (by omega)
          (fun b' hb' => hτ_m b' (hSA hb'))
          (fun b' hb' c hc => hτ_noU b' (hSA hb') c (hSA hc))
          (fun b' hb' => hτ_noMark b' (hSA hb'))
        rwa [hSc] at hb
      calc ∑ S ∈ A.powersetCard m, unifiedMeasure (evS S)
          ≤ ∑ _S ∈ A.powersetCard m,
              ENNReal.ofReal (Real.exp (outlierLogMoment m η)) :=
            Finset.sum_le_sum hterm
        _ = (A.card.choose m : ℝ≥0∞)
              * ENNReal.ofReal (Real.exp (outlierLogMoment m η)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ = ENNReal.ofReal ((A.card.choose m : ℝ) * Real.exp (outlierLogMoment m η)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hfinal : unifiedMeasure E
        ≤ (q.choose m : ℝ≥0∞)⁻¹
          * ENNReal.ofReal ((A.card.choose m : ℝ) * Real.exp (outlierLogMoment m η)) := by
      have h1 := mul_le_mul_right (hint_le.trans hsum_bd) (q.choose m : ℝ≥0∞)⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hqm_ne0 hqm_top, one_mul] at h1
    refine hfinal.trans_eq ?_
    rw [← ENNReal.ofReal_natCast (q.choose m), ← ENNReal.ofReal_inv_of_pos hqm_posR,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hqm_posR.le)]
    congr 1; ring

omit law support in
private theorem clamp_quadratic {a b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let t := min 1 (max 0 (-a / b))
    a * t + b * t ^ 2 / 2 ≤ a * x + b * x ^ 2 / 2 := by
  dsimp only
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb.le),
      min_eq_right zero_le_one, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
    exact add_nonneg (mul_nonneg ha hx.1) (by positivity)
  rw [max_eq_right (div_nonneg (neg_nonneg.mpr ha) hb.le)]
  rcases le_total 1 (-a / b) with he | he
  · rw [min_eq_left he]
    have h := (le_div_iff₀ hb).mp he
    have hu : 0 ≤ -a - b := by linarith only [h]
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hx.2), mul_nonneg hb.le (sq_nonneg (1-x))]
  rw [min_eq_right he]
  have h : b * (-a / b) = -a := mul_div_cancel₀ _ hb.ne'
  nlinarith only [mul_nonneg hb.le (sq_nonneg (x - -a/b)),
    congrArg (· * x) h, congrArg (· * (-a/b)) h]

omit support in
theorem outlierTilt_mem (m : ℕ) : outlierTilt m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem outlierLogMoment_min {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    outlierLogMoment m (outlierTilt m) ≤ outlierLogMoment m η := by
  have hs : 0 < law.outlier.sd := support.positive _ (by simp [WorldPrior.positiveInputs])
  have hv : 0 < (outlierVariance : ℝ) := by
    change 0 < law.outlier.slope * law.outlier.slope + law.outlier.sd * law.outlier.sd
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hs hs)
  have hn : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc := clamp_quadratic (a := outlierIntercept) (mul_pos hn hv) hη
  change outlierIntercept * outlierTilt m + (m : ℝ) * outlierVariance * (outlierTilt m)^2 / 2
    ≤ outlierIntercept * η + (m : ℝ) * outlierVariance * η^2 / 2 at hc
  rw [outlierLogMoment_real, outlierLogMoment_real]
  linarith only [mul_le_mul_of_nonneg_left hc hn.le]

omit support in
private theorem outlierScan_ratio (h m : ℕ) (hm : m ≤ h+1) :
    Real.exp (outlierScan h m).1 =
      (((2*h+1).choose m : ℕ) : ℝ) / (((h+1).choose m : ℕ) : ℝ) := by
  induction m with
  | zero =>
    change Real.exp 0 = _
    simp
  | succ m ih =>
    have h₁ : (0 : ℝ) < ((2*h+1-m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*h+1-m by omega)
    have h₂ : (0 : ℝ) < ((h+1-m : ℕ) : ℝ) := by exact_mod_cast (show 0 < h+1-m by omega)
    have hmul (n : ℕ) : (n.choose (m+1) : ℝ) * ((m+1 : ℕ) : ℝ) =
        (n.choose m : ℝ) * ((n-m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n m
    rw [outlierScan]
    change Real.exp ((outlierScan h m).1 + Real.log (((2*h+1-m : ℕ) : ℝ) / ((h+1-m : ℕ) : ℝ))) = _
    rw [Real.exp_add, ih (by omega), Real.exp_log (div_pos h₁ h₂),
      div_mul_div_comm, ← hmul, ← hmul, mul_div_mul_right _ _ (by positivity)]

omit support in
private theorem outlierScan_step (h m : ℕ) (hm : m+1 ≤ h+1) :
    Real.exp (outlierScan h (m+1)).2.1 =
      min (Real.exp (outlierScan h m).2.1)
        (fpDevOutCountTail (2*h+1) (h+1) (m+1) (outlierTilt (m+1))) := by
  change Real.exp (min (outlierScan h m).2.1
    ((outlierScan h (m+1)).1 + outlierLogMoment (m+1) (outlierTilt (m+1)))) = _
  rw [Real.exp_strictMono.monotone.map_min, Real.exp_add, outlierScan_ratio h _ hm,
    fpDevOutCountTail, ite_eq_right (by omega)]

omit support in
private theorem outlierScan_attains (h k : ℕ) (hk : k ≤ h+1) :
    let order := (outlierScan h k : ℝ × ℝ × ℕ).2.2
    order ≤ k ∧ Real.exp (outlierScan h k).2.1 =
      fpDevOutCountTail (2*h+1) (h+1) order (outlierTilt order) := by
  induction k with
  | zero =>
    change 0 ≤ (0 : ℕ) ∧ Real.exp 0 = fpDevOutCountTail _ _ 0 _
    simp [fpDevOutCountTail]
  | succ k ih =>
    obtain ⟨hk', he⟩ := ih (by omega)
    let old : ℝ := (outlierScan h k).2.1
    let score : ℝ := (outlierScan h (k+1)).1 + outlierLogMoment (k+1) (outlierTilt (k+1))
    have new : Real.exp score =
        fpDevOutCountTail (2*h+1) (h+1) (k+1) (outlierTilt (k+1)) := by
      unfold score
      rw [Real.exp_add, outlierScan_ratio h _ hk, fpDevOutCountTail, ite_eq_right (by omega)]
    let picked := if decide (score < old) then k+1 else (outlierScan h k : ℝ × ℝ × ℕ).2.2
    change picked ≤ k+1 ∧ Real.exp (min old score) =
      fpDevOutCountTail _ _ picked (outlierTilt picked)
    by_cases hlt : score < old
    · have hp : picked = k+1 := ite_eq_left (decide_eq_true hlt)
      rw [hp, min_eq_right hlt.le]
      exact ⟨le_rfl, new⟩
    · have hp : picked = (outlierScan h k : ℝ × ℝ × ℕ).2.2 := ite_eq_right (by simpa using hlt)
      rw [hp, min_eq_left (le_of_not_gt hlt)]
      exact ⟨Nat.le_succ_of_le hk', he⟩

private theorem outlierScan_le (h k : ℕ) (hk : k ≤ h+1) {m : ℕ} (hm : m ≤ k)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (outlierScan h k).2.1 ≤ fpDevOutCountTail (2*h+1) (h+1) m η := by
  induction k with
  | zero =>
    have hz : m = 0 := by omega
    change Real.exp 0 ≤ _
    simp [hz, fpDevOutCountTail]
  | succ k ih =>
    rw [outlierScan_step h _ hk]
    rcases Nat.eq_or_lt_of_le hm with hmk | hmk
    · subst m
      refine (min_le_right _ _).trans ?_
      unfold fpDevOutCountTail
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (outlierLogMoment_min (by omega) hη)) (by positivity)
    · exact (min_le_left _ _).trans (ih (by omega) (by omega))

/-- The computed estimate is least among the factorial bounds generated
by all available orders and exponential tilts. This compares certificates
for the median window only. -/
theorem outlierMajority_isLeast (h : ℕ) :
    IsLeast {p : ℝ | ∃ m ≤ h+1, ∃ η ∈ Set.Icc (0 : ℝ) 1,
      p = fpDevOutCountTail (2*h+1) (h+1) m η} (outlierMajority h) := by
  obtain ⟨hk, he⟩ := outlierScan_attains h (h+1) le_rfl
  refine ⟨⟨_, hk, _, outlierTilt_mem _, he⟩, ?_⟩
  rintro p ⟨m, hm, η, hη, rfl⟩
  exact outlierScan_le h _ le_rfl hm hη

omit support in
theorem outlierMajority_nonneg (h : ℕ) : 0 ≤ (outlierMajority h : ℝ) :=
  (Real.exp_pos _).le

omit support in
theorem captureOutlierRisk_nonneg (h D : ℕ) : 0 ≤ (captureOutlierRisk h D : ℝ) :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (outlierMajority_nonneg h))

/-- Apply the computed minimum to a full median window at random report times. -/
theorem unified_devOut_majority_le (dep : Deployment H R) (x : Option (Fin R))
    (A : Finset ℕ) (h : ℕ) (hA : A.card = 2*h+1)
    {τ : ℕ → UnifiedSpace H R → Time}
    (hτ_m : ∀ b' ∈ A, Measurable (τ b'))
    (hτ_noU : ∀ b' ∈ A, ∀ c ∈ A, ∀ θ ω₁ ω₂,
      (∀ d ≠ .devOutU x c, ω₁ d = ω₂ d) → τ b' (θ, ω₁) = τ b' (θ, ω₂))
    (hτ_noMark : ∀ b' ∈ A, ∀ r : ℤ, ∀ θ₁ θ₂ ω,
      (∀ c ≠ .devRegimeParam x DeviceDraw.outlierProbability r, θ₁ c = θ₂ c) → τ b' (θ₁, ω) = τ b' (θ₂, ω)) :
    unifiedMeasure {p : UnifiedSpace H R |
        h + 1 ≤ (A.filter fun b' => devOutEvent dep x b' (τ b' p) p).card}
      ≤ ENNReal.ofReal (outlierMajority h) := by
  obtain ⟨m, _, η, hη, he⟩ := (outlierMajority_isLeast h).1
  have hb := unified_devOut_count_ge_prob_le dep x A (h+1) m hη hτ_m hτ_noU hτ_noMark
  rw [he]
  rwa [hA] at hb

end TimestampOutliers

end Unisono.Solutions.Tight
