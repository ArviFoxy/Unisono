/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingAsymmetry

/-!
# Master gauge-fiber expectation inequality in `StreamingWorld`

Every causal solution (star OR peer!) produces the exact same `plays` in `d`
and `d.gaugeShift m f Δ` (`Solution.plays_gaugeShift_eq`), with all twenty-three
disturbance processes active simultaneously.

This module proves the **master gauge-fiber expectation inequality**
`lintegral_gaugeFiber_le`: on the interior offset event `interiorOffsets m f`
(which has exact probability `interiorProb m f`, strictly close to `1` whenever
`f.offsetRange ≫ exp(m.clockTolerance) * f.roundTrip`), averaging any measurable
functional `F (d.gaugeShift Δ)` over the exact Beta`(m.shape, m.shape)`
peer-graph posterior `fiberMeasure` is bounded above by `∫⁻ ω, F (D ω) ∂P`.

Key ingredients:
* `Draw.clockAdvanceAtM` and `Draw.abs_clockAdvanceAtM_le`: jointly measurable
  clock-offset shift matching `Draw.offsetShift` on continuous wander paths and
  deterministically bounded by `exp(m.clockTolerance) * |t|`.
* `Draw.shiftByM` and `measurable_shiftByM`: jointly measurable per-host shift
  using `GenerativeWorld.valueAfter` on all eleven time-indexed path fields,
  agreeing identically with `Draw.shiftBy` on every draw of `Prior`.
* `interiorOffsets`, `interiorProb`, `Prior.measure_interiorOffsets`, and
  `lintegral_gaugeFiber_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Jointly measurable `clockAdvanceAtM` and deterministic bound -/

/-- Jointly measurable version of `clockAdvance` evaluated at a random time `t`. -/
def Draw.clockAdvanceAtM {m : Told H R} (f : Member m) (d : Draw H R) (h : H) (t : Time) : ℝ :=
  limsup (fun n : ℕ => d.clockAdvanceM f h (GenerativeWorld.ratAfter n t : ℝ)) atTop

theorem measurable_clockAdvanceAtM {m : Told H R} (f : Member m) (h : H) :
    Measurable fun p : Draw H R × Time => p.1.clockAdvanceAtM f h p.2 := by
  refine Measurable.limsup fun n => ?_
  have heval : Measurable fun q : Draw H R × ℚ => q.1.clockAdvanceM f h (q.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_clockAdvanceM f h (q : ℝ)
  exact heval.comp (measurable_fst.prodMk ((GenerativeWorld.measurable_ratAfter n).comp measurable_snd))

theorem Draw.clockAdvanceAtM_eq_offsetShift {m : Told H R} {f : Member m} {d : Draw H R}
    (hw : ∀ h k, Continuous (d.wander h k)) (h : H) (Δh : ℝ) :
    d.clockAdvanceAtM f h (-Δh) = d.offsetShift f h Δh := by
  have hlog : ∀ u, d.logRateAtM f h u = d.logRateAt f h u := fun u => by
    unfold Draw.logRateAtM Draw.logRateAt
    congr 1
    exact Finset.sum_congr rfl fun k _ => smoothBandM_eq (hw h k) u
  have hcont_log : Continuous (d.logRateAt f h) :=
    continuous_const.add (continuous_finsetSum _ fun k _ =>
      continuous_smoothBand (f.wanderSize_nonneg h k) (f.wanderTime_pos h k) (hw h k))
  have hca : ∀ t, d.clockAdvanceM f h t = ∫ u in (0 : ℝ)..t, Real.exp (d.logRateAt f h u) := fun t => by
    unfold Draw.clockAdvanceM
    have hfun : (fun u => Real.exp (d.logRateAtM f h u)) = fun u => Real.exp (d.logRateAt f h u) :=
      funext fun u => congrArg Real.exp (hlog u)
    rw [hfun]
    exact integralM_eq (Real.continuous_exp.comp hcont_log) 0 t
  unfold Draw.clockAdvanceAtM Draw.offsetShift
  simp_rw [hca]
  have hcont : Continuous fun t => ∫ u in (0 : ℝ)..t, Real.exp (d.logRateAt f h u) :=
    intervalIntegral.continuous_primitive
      (fun a b => (Real.continuous_exp.comp hcont_log).intervalIntegrable a b) 0
  exact ((hcont.continuousWithinAt (s := Set.Ici (-Δh))).tendsto.comp
    (GenerativeWorld.tendsto_ratAfter (-Δh))).limsup_eq

private theorem abs_riemannSum_le {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : ∀ x, |g x| ≤ C) (N : ℕ) :
    |riemannSum g a b N| ≤ C * (b - a) := by
  unfold riemannSum
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hNpos.le)]
  have hsum : |∑ j ∈ Finset.range (N + 1), g (a + (j : ℝ) * (b - a) / ((N : ℝ) + 1))|
      ≤ ((N : ℝ) + 1) * C := by
    calc |∑ j ∈ Finset.range (N + 1), g _|
        ≤ ∑ j ∈ Finset.range (N + 1), |g _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (N + 1), C := Finset.sum_le_sum fun _ _ => hg _
      _ = ((N : ℝ) + 1) * C := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  calc (b - a) / ((N : ℝ) + 1) * |∑ j ∈ Finset.range (N + 1), g _|
      ≤ (b - a) / ((N : ℝ) + 1) * (((N : ℝ) + 1) * C) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (sub_nonneg.mpr hab) hNpos.le)
    _ = C * (b - a) := by field_simp [hNpos.ne']

private theorem abs_limsup_le_of_forall {u : ℕ → ℝ} {B : ℝ}
    (hu : ∀ n, |u n| ≤ B) : |limsup u atTop| ≤ B := by
  have hbd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨B, eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hu n)).2)⟩
  have hcb : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop (x := -B) fun n => (abs_le.mp (hu n)).1
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact le_limsup_of_le hbd fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact le_trans (abs_le.mp (hu n)).1 hn
  · exact limsup_le_of_le hcb (Eventually.of_forall fun n => (abs_le.mp (hu n)).2)

private theorem abs_integralM_le {g : ℝ → ℝ} {a b C : ℝ}
    (hg : ∀ x, |g x| ≤ C) : |integralM g a b| ≤ C * |b - a| := by
  unfold integralM
  by_cases h : a ≤ b
  · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_limsup_le_of_forall (abs_riemannSum_le h hg)
  · rw [ite_eq_right h, abs_neg]
    have hba : b ≤ a := le_of_not_ge h
    rw [show |b - a| = a - b by rw [abs_of_nonpos (by linarith)]; ring]
    exact abs_limsup_le_of_forall (abs_riemannSum_le hba hg)

theorem Draw.abs_clockAdvanceAtM_le {m : Told H R} {f : Member m} {d : Draw H R} {h : H}
    (hlog : |d.logRate h| ≤ f.rateSpread) (t : Time) :
    |d.clockAdvanceAtM f h t| ≤ Real.exp m.clockTolerance * |t| := by
  have hrate : ∀ u, |d.logRateAtM f h u| ≤ m.clockTolerance := fun u => by
    unfold Draw.logRateAtM
    have hband : ∀ k, |smoothBandM (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) u|
        ≤ f.wanderSize h k := fun k => by
      unfold smoothBandM
      have hν := f.wanderSize_nonneg h k
      have hϑ := f.wanderTime_pos h k
      rw [abs_mul, abs_of_nonneg (div_nonneg hν hϑ.le)]
      have h1 := abs_integralM_le (g := fun x => Real.tanh (d.wander h k x))
        (a := u - f.wanderTime h k) (b := u) (C := 1) (fun x => (abs_tanh_lt_one _).le)
      have hsub : |u - (u - f.wanderTime h k)| = f.wanderTime h k := by
        rw [show u - (u - f.wanderTime h k) = f.wanderTime h k by ring, abs_of_pos hϑ]
      rw [hsub, one_mul] at h1
      calc f.wanderSize h k / f.wanderTime h k * |integralM _ _ _|
          ≤ f.wanderSize h k / f.wanderTime h k * f.wanderTime h k :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hν hϑ.le)
        _ = f.wanderSize h k := div_mul_cancel₀ _ hϑ.ne'
    calc |d.logRate h + ∑ k ∈ Finset.range f.scales, _|
        ≤ |d.logRate h| + |∑ k ∈ Finset.range f.scales, _| := abs_add_le _ _
      _ ≤ f.rateSpread + ∑ k ∈ Finset.range f.scales, f.wanderSize h k :=
          add_le_add hlog ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hband k))
      _ ≤ m.clockTolerance := f.hostClock_within_tolerance h
  have hca_le : ∀ x : ℝ, |d.clockAdvanceM f h x| ≤ Real.exp m.clockTolerance * |x| := fun x => by
    unfold Draw.clockAdvanceM
    have h1 := abs_integralM_le (g := fun u => Real.exp (d.logRateAtM f h u)) (a := 0) (b := x)
      (C := Real.exp m.clockTolerance) (fun u => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hrate u)))
    rwa [sub_zero] at h1
  unfold Draw.clockAdvanceAtM
  have hbd_n : ∀ n : ℕ, |d.clockAdvanceM f h (GenerativeWorld.ratAfter n t : ℝ)|
      ≤ Real.exp m.clockTolerance * (|t| + 1 / ((n : ℝ) + 1)) := fun n => by
    refine (hca_le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have h1 := GenerativeWorld.lt_ratAfter n t
    have h2 := GenerativeWorld.ratAfter_le n t
    rw [abs_le]
    have h3 := abs_le.mp (le_refl |t|)
    have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith
  have hlim_hi : Tendsto (fun n : ℕ => Real.exp m.clockTolerance * (|t| + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.exp m.clockTolerance * |t|)) := by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := |t|)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hlim_lo : Tendsto (fun n : ℕ => -(Real.exp m.clockTolerance * (|t| + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (-(Real.exp m.clockTolerance * |t|))) := hlim_hi.neg
  have hbd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => d.clockAdvanceM f h (GenerativeWorld.ratAfter n t : ℝ)) :=
    ⟨Real.exp m.clockTolerance * (|t| + 1), eventually_map.mpr (Eventually.of_forall fun n => by
      have h1 := (abs_le.mp (hbd_n n)).2
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      nlinarith [Real.exp_pos m.clockTolerance])⟩
  have hcb : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => d.clockAdvanceM f h (GenerativeWorld.ratAfter n t : ℝ)) :=
    isCoboundedUnder_le_of_le atTop (x := -(Real.exp m.clockTolerance * (|t| + 1))) fun n => by
      have h1 := (abs_le.mp (hbd_n n)).1
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      nlinarith [Real.exp_pos m.clockTolerance]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := limsup_le_limsup
      (u := fun n : ℕ => -(Real.exp m.clockTolerance * (|t| + 1 / ((n : ℝ) + 1))))
      (v := fun n : ℕ => d.clockAdvanceM f h (GenerativeWorld.ratAfter n t : ℝ))
      (Eventually.of_forall fun n => (abs_le.mp (hbd_n n)).1)
      (hlim_lo.isCoboundedUnder_le) hbd
    rwa [hlim_lo.limsup_eq] at this
  · have := limsup_le_limsup
      (u := fun n : ℕ => d.clockAdvanceM f h (GenerativeWorld.ratAfter n t : ℝ))
      (v := fun n : ℕ => Real.exp m.clockTolerance * (|t| + 1 / ((n : ℝ) + 1)))
      (Eventually.of_forall fun n => (abs_le.mp (hbd_n n)).2)
      hcb (hlim_hi.isBoundedUnder_le)
    rwa [hlim_hi.limsup_eq] at this

/-! ## Jointly measurable per-host shift `Draw.shiftByM` -/

/-- Jointly measurable version of `Draw.shiftBy` using `valueAfter` on all
twelve time-indexed path fields. Agrees identically with `Draw.shiftBy`
whenever those paths are right-continuous (which holds everywhere under `Prior`). -/
def Draw.shiftByM (m : Told H R) (τ : H → ℝ) (d : Draw H R) : Draw H R where
  split := d.split
  offset := d.offset
  logRate := d.logRate
  wander := fun h k t => GenerativeWorld.valueAfter (d.wander h k) (t + τ h)
  deviceLogRate := d.deviceLogRate
  deviceWander := fun x k t =>
    GenerativeWorld.valueAfter (d.deviceWander x k) (t + τ (m.deviceHost x))
  reportError := fun x t =>
    GenerativeWorld.valueAfter (d.reportError x) (t + τ (m.deviceHost x))
  deviceJitter := d.deviceJitter
  jitterCount := fun i j t =>
    GenerativeWorld.valueAfter (d.jitterCount i j) (t + τ i)
      - GenerativeWorld.valueAfter (d.jitterCount i j) (τ i)
  jitterLevel := fun i j n =>
    d.jitterLevel i j (n + ⌊GenerativeWorld.valueAfter (d.jitterCount i j) (τ i)⌋)
  linkPaused := fun i j t =>
    GenerativeWorld.valueAfter (d.linkPaused i j) (t + τ i)
      - GenerativeWorld.valueAfter (d.linkPaused i j) (τ i)
  outage := fun i j t =>
    GenerativeWorld.valueAfter (d.outage i j) (t + τ i)
      - GenerativeWorld.valueAfter (d.outage i j) (τ i)
  dropped := d.dropped
  hostPaused := fun h t =>
    GenerativeWorld.valueAfter (d.hostPaused h) (t + τ h)
      - GenerativeWorld.valueAfter (d.hostPaused h) (τ h)
  reportQuant := d.reportQuant
  reportOutlier := d.reportOutlier
  txJitterCount := fun h t =>
    GenerativeWorld.valueAfter (d.txJitterCount h) (t + τ h)
      - GenerativeWorld.valueAfter (d.txJitterCount h) (τ h)
  txJitterLevel := fun h n =>
    d.txJitterLevel h (n + ⌊GenerativeWorld.valueAfter (d.txJitterCount h) (τ h)⌋)
  rxJitterCount := fun h t =>
    GenerativeWorld.valueAfter (d.rxJitterCount h) (t + τ h)
      - GenerativeWorld.valueAfter (d.rxJitterCount h) (τ h)
  rxJitterLevel := fun h n =>
    d.rxJitterLevel h (n + ⌊GenerativeWorld.valueAfter (d.rxJitterCount h) (τ h)⌋)
  pktJitter := d.pktJitter
  mediumStorm := fun h t =>
    GenerativeWorld.valueAfter (d.mediumStorm h) (t + τ h)
      - GenerativeWorld.valueAfter (d.mediumStorm h) (τ h)
  stormLoss := fun i j t =>
    GenerativeWorld.valueAfter (d.stormLoss i j) (t + τ i)
      - GenerativeWorld.valueAfter (d.stormLoss i j) (τ i)
  channelStorm := fun t =>
    GenerativeWorld.valueAfter d.channelStorm (t + τ m.sender)
      - GenerativeWorld.valueAfter d.channelStorm (τ m.sender)

theorem measurable_shiftByM (m : Told H R) :
    Measurable fun p : Draw H R × (H → ℝ) => p.1.shiftByM m p.2 := by
  have hτ : ∀ h : H, Measurable fun p : Draw H R × (H → ℝ) => p.2 h :=
    fun h => (measurable_pi_apply h).comp measurable_snd
  have hsp : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).split := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.split
    exact measurable_draw_split.comp measurable_fst
  have hoff : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).offset := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.offset
    exact measurable_draw_offset.comp measurable_fst
  have hlr : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).logRate := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.logRate
    exact measurable_draw_logRate.comp measurable_fst
  have hdlr : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).deviceLogRate := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.deviceLogRate
    exact measurable_draw_deviceLogRate.comp measurable_fst
  have hdj : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).deviceJitter := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.deviceJitter
    exact measurable_draw_deviceJitter.comp measurable_fst
  have hdr : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).dropped := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.dropped
    exact measurable_draw_dropped.comp measurable_fst
  have hrq : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).reportQuant := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.reportQuant
    exact measurable_draw_reportQuant.comp measurable_fst
  have hro : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).reportOutlier := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.reportOutlier
    exact measurable_draw_reportOutlier.comp measurable_fst
  have hpkt : Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m p.2).pktJitter := by
    change Measurable fun p : Draw H R × (H → ℝ) => p.1.pktJitter
    exact measurable_draw_pktJitter.comp measurable_fst
  refine measurable_draw hsp hoff hlr ?_ hdlr ?_ ?_ hdj ?_ ?_ ?_ ?_ hdr ?_ hrq hro ?_ ?_ ?_ ?_
    hpkt ?_ ?_ ?_
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun k =>
      measurable_pi_iff.mpr fun t => ?_
    have h1 : Measurable fun p : Draw H R × (H → ℝ) => p.1.wander h k :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply h).comp
        measurable_draw_wander)).comp measurable_fst
    have h2 : Measurable fun p : Draw H R × (H → ℝ) => t + p.2 h :=
      (measurable_const (a := t)).add (hτ h)
    have h3 := GenerativeWorld.measurable_valueAfter.comp (h1.prodMk h2)
    exact h3
  · refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun k =>
      measurable_pi_iff.mpr fun t => ?_
    have h1 : Measurable fun p : Draw H R × (H → ℝ) => p.1.deviceWander x k :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp
        measurable_draw_deviceWander)).comp measurable_fst
    have h2 : Measurable fun p : Draw H R × (H → ℝ) => t + p.2 (m.deviceHost x) :=
      (measurable_const (a := t)).add (hτ (m.deviceHost x))
    have h3 := GenerativeWorld.measurable_valueAfter.comp (h1.prodMk h2)
    exact h3
  · refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun t => ?_
    have h1 : Measurable fun p : Draw H R × (H → ℝ) => p.1.reportError x :=
      ((measurable_pi_apply x).comp measurable_draw_reportError).comp measurable_fst
    have h2 : Measurable fun p : Draw H R × (H → ℝ) => t + p.2 (m.deviceHost x) :=
      (measurable_const (a := t)).add (hτ (m.deviceHost x))
    have h3 := GenerativeWorld.measurable_valueAfter.comp (h1.prodMk h2)
    exact h3
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun t => ?_
    have hJC : Measurable fun p : Draw H R × (H → ℝ) => p.1.jitterCount i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_draw_jitterCount)).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hJC.prodMk ((measurable_const (a := t)).add (hτ i)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hJC.prodMk (hτ i))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun n => ?_
    have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n + q.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
    have hL : Measurable fun p : Draw H R × (H → ℝ) => p.1.jitterLevel i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_draw_jitterLevel)).comp measurable_fst
    have hJC : Measurable fun p : Draw H R × (H → ℝ) => p.1.jitterCount i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_draw_jitterCount)).comp measurable_fst
    have hV := GenerativeWorld.measurable_valueAfter.comp (hJC.prodMk (hτ i))
    have hK := Int.measurable_floor.comp hV
    have h3 := heval.comp (hL.prodMk hK)
    exact h3
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun t => ?_
    have hLP : Measurable fun p : Draw H R × (H → ℝ) => p.1.linkPaused i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_draw_linkPaused)).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hLP.prodMk ((measurable_const (a := t)).add (hτ i)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hLP.prodMk (hτ i))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun t => ?_
    have hO : Measurable fun p : Draw H R × (H → ℝ) => p.1.outage i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_draw_outage)).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hO.prodMk ((measurable_const (a := t)).add (hτ i)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hO.prodMk (hτ i))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun t => ?_
    have hHP : Measurable fun p : Draw H R × (H → ℝ) => p.1.hostPaused h :=
      ((measurable_pi_apply h).comp measurable_draw_hostPaused).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hHP.prodMk ((measurable_const (a := t)).add (hτ h)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hHP.prodMk (hτ h))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun t => ?_
    have hTXC : Measurable fun p : Draw H R × (H → ℝ) => p.1.txJitterCount h :=
      ((measurable_pi_apply h).comp measurable_draw_txJitterCount).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hTXC.prodMk ((measurable_const (a := t)).add (hτ h)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hTXC.prodMk (hτ h))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun n => ?_
    have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n + q.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
    have hL : Measurable fun p : Draw H R × (H → ℝ) => p.1.txJitterLevel h :=
      ((measurable_pi_apply h).comp measurable_draw_txJitterLevel).comp measurable_fst
    have hTXC : Measurable fun p : Draw H R × (H → ℝ) => p.1.txJitterCount h :=
      ((measurable_pi_apply h).comp measurable_draw_txJitterCount).comp measurable_fst
    have hV := GenerativeWorld.measurable_valueAfter.comp (hTXC.prodMk (hτ h))
    have hK := Int.measurable_floor.comp hV
    exact heval.comp (hL.prodMk hK)
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun t => ?_
    have hRXC : Measurable fun p : Draw H R × (H → ℝ) => p.1.rxJitterCount h :=
      ((measurable_pi_apply h).comp measurable_draw_rxJitterCount).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hRXC.prodMk ((measurable_const (a := t)).add (hτ h)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hRXC.prodMk (hτ h))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun n => ?_
    have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n + q.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
    have hL : Measurable fun p : Draw H R × (H → ℝ) => p.1.rxJitterLevel h :=
      ((measurable_pi_apply h).comp measurable_draw_rxJitterLevel).comp measurable_fst
    have hRXC : Measurable fun p : Draw H R × (H → ℝ) => p.1.rxJitterCount h :=
      ((measurable_pi_apply h).comp measurable_draw_rxJitterCount).comp measurable_fst
    have hV := GenerativeWorld.measurable_valueAfter.comp (hRXC.prodMk (hτ h))
    have hK := Int.measurable_floor.comp hV
    exact heval.comp (hL.prodMk hK)
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun t => ?_
    have hMS : Measurable fun p : Draw H R × (H → ℝ) => p.1.mediumStorm h :=
      ((measurable_pi_apply h).comp measurable_draw_mediumStorm).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hMS.prodMk ((measurable_const (a := t)).add (hτ h)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hMS.prodMk (hτ h))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun t => ?_
    have hSL : Measurable fun p : Draw H R × (H → ℝ) => p.1.stormLoss i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        measurable_draw_stormLoss)).comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hSL.prodMk ((measurable_const (a := t)).add (hτ i)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hSL.prodMk (hτ i))
    exact h1.sub h2
  · refine measurable_pi_iff.mpr fun t => ?_
    have hCS : Measurable fun p : Draw H R × (H → ℝ) => p.1.channelStorm :=
      measurable_draw_channelStorm.comp measurable_fst
    have h1 := GenerativeWorld.measurable_valueAfter.comp
      (hCS.prodMk ((measurable_const (a := t)).add (hτ m.sender)))
    have h2 := GenerativeWorld.measurable_valueAfter.comp (hCS.prodMk (hτ m.sender))
    exact h1.sub h2

theorem Draw.shiftByM_eq_shiftBy {m : Told H R} {d : Draw H R} (τ : H → ℝ)
    (hw : ∀ h k, Continuous (d.wander h k))
    (hdw : ∀ x k, Continuous (d.deviceWander x k))
    (hre : ∀ x, Continuous (d.reportError x))
    (hjc : ∀ i j t, ContinuousWithinAt (d.jitterCount i j) (Set.Ici t) t)
    (hlp : ∀ i j t, ContinuousWithinAt (d.linkPaused i j) (Set.Ici t) t)
    (ho : ∀ i j t, ContinuousWithinAt (d.outage i j) (Set.Ici t) t)
    (hhp : ∀ h t, ContinuousWithinAt (d.hostPaused h) (Set.Ici t) t)
    (htxc : ∀ h t, ContinuousWithinAt (d.txJitterCount h) (Set.Ici t) t)
    (hrxc : ∀ h t, ContinuousWithinAt (d.rxJitterCount h) (Set.Ici t) t)
    (hms : ∀ h t, ContinuousWithinAt (d.mediumStorm h) (Set.Ici t) t)
    (hsl : ∀ i j t, ContinuousWithinAt (d.stormLoss i j) (Set.Ici t) t)
    (hcs : ∀ t, ContinuousWithinAt d.channelStorm (Set.Ici t) t) :
    d.shiftByM m τ = d.shiftBy m τ := by
  cases d with
  | mk sp off lr w dlr dw re dj jc jl lp out dr hp rq ro txc txl rxc rxl pkt ms sl cs =>
    simp only [Draw.shiftByM, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
    congr 1
    · funext h k t
      exact GenerativeWorld.valueAfter_eq ((hw h k).continuousWithinAt)
    · funext x k t
      exact GenerativeWorld.valueAfter_eq ((hdw x k).continuousWithinAt)
    · funext x t
      exact GenerativeWorld.valueAfter_eq ((hre x).continuousWithinAt)
    · funext i j t
      rw [GenerativeWorld.valueAfter_eq (hjc i j _), GenerativeWorld.valueAfter_eq (hjc i j _)]
    · funext i j n
      rw [GenerativeWorld.valueAfter_eq (hjc i j _)]
    · funext i j t
      rw [GenerativeWorld.valueAfter_eq (hlp i j _), GenerativeWorld.valueAfter_eq (hlp i j _)]
    · funext i j t
      rw [GenerativeWorld.valueAfter_eq (ho i j _), GenerativeWorld.valueAfter_eq (ho i j _)]
    · funext h t
      rw [GenerativeWorld.valueAfter_eq (hhp h _), GenerativeWorld.valueAfter_eq (hhp h _)]
    · funext h t
      rw [GenerativeWorld.valueAfter_eq (htxc h _), GenerativeWorld.valueAfter_eq (htxc h _)]
    · funext h n
      rw [GenerativeWorld.valueAfter_eq (htxc h _)]
    · funext h t
      rw [GenerativeWorld.valueAfter_eq (hrxc h _), GenerativeWorld.valueAfter_eq (hrxc h _)]
    · funext h n
      rw [GenerativeWorld.valueAfter_eq (hrxc h _)]
    · funext h t
      rw [GenerativeWorld.valueAfter_eq (hms h _), GenerativeWorld.valueAfter_eq (hms h _)]
    · funext i j t
      rw [GenerativeWorld.valueAfter_eq (hsl i j _), GenerativeWorld.valueAfter_eq (hsl i j _)]
    · funext t
      rw [GenerativeWorld.valueAfter_eq (hcs _), GenerativeWorld.valueAfter_eq (hcs _)]

/-! ## Interior offsets and uniform offset translation -/

section FiniteHosts

variable [Fintype H] [DecidableEq H]

/-- The event that every non-sender host's clock offset stays at least
`exp(m.clockTolerance) * f.roundTrip m.sender h` away from `±f.offsetRange`,
so every feasible gauge shift keeps all offsets inside `[-f.offsetRange, f.offsetRange]`. -/
def interiorOffsets (m : Told H R) (f : Member m) : Set (Draw H R) :=
  {d | ∀ h : NonSender m,
    |d.offset h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}

omit [DecidableEq H] in
theorem measurableSet_interiorOffsets (m : Told H R) (f : Member m) :
    MeasurableSet (interiorOffsets m f) := by
  have heq : interiorOffsets m f
      = ⋂ h : NonSender m,
          {d : Draw H R | |d.offset h.1|
            ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
    ext d; simp [interiorOffsets]
  rw [heq]
  exact MeasurableSet.iInter fun h =>
    measurableSet_le (((measurable_pi_apply h.1).comp measurable_draw_offset).abs) measurable_const

/-- Exact probability of `interiorOffsets m f`. -/
def interiorProb (m : Told H R) (f : Member m) : ℝ≥0∞ :=
  ∏ h : NonSender m,
    ENNReal.ofReal (max 0 (1 - Real.exp m.clockTolerance * f.roundTrip m.sender h.1 / f.offsetRange))

/-- Uniform offset law on `[-f.offsetRange, f.offsetRange]^H`. -/
private def offsetPrior (m : Told H R) (f : Member m) : Measure (H → ℝ) :=
  Measure.pi fun _ : H =>
    (volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
      • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)

omit [Fintype H] [DecidableEq H] in
private theorem isProbabilityMeasure_offsetCoord (m : Told H R) (f : Member m) :
    IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) := by
  refine ⟨?_⟩
  have hBpos : 0 < volume (Set.Icc (-f.offsetRange) f.offsetRange) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith [f.offsetRange_pos])
  have hBtop : volume (Set.Icc (-f.offsetRange) f.offsetRange) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hBpos.ne' hBtop

omit [DecidableEq H] in
private theorem offsetPrior_eq_restrict (m : Told H R) (f : Member m) :
    offsetPrior m f = (volume (Set.univ.pi fun _ : H => Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
      • volume.restrict (Set.univ.pi fun _ : H => Set.Icc (-f.offsetRange) f.offsetRange) := by
  let B : Set ℝ := Set.Icc (-f.offsetRange) f.offsetRange
  have _ : ∀ _ : H, IsProbabilityMeasure ((volume B)⁻¹ • volume.restrict B) :=
    fun _ => isProbabilityMeasure_offsetCoord m f
  refine Measure.pi_eq fun t ht => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi ht),
    ← Set.pi_inter_distrib, volume_pi_pi, volume_pi_pi]
  have hinv : (∏ _ : H, volume B)⁻¹ = ∏ _ : H, (volume B)⁻¹ := by
    rw [Finset.prod_const, Finset.prod_const, ENNReal.inv_pow]
  rw [hinv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (ht h)]

private theorem lintegral_offset_shift_le (m : Told H R) (f : Member m)
    (shift : H → ℝ) (hs : shift m.sender = 0)
    (hb : ∀ h : NonSender m, |shift h.1| ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h.1)
    (g : (H → ℝ) → ℝ≥0∞) :
    ∫⁻ θ in {θ : H → ℝ | ∀ h : NonSender m,
        |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1},
      g (θ + shift) ∂(offsetPrior m f)
    ≤ ∫⁻ θ, g θ ∂(offsetPrior m f) := by
  let I : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  let Box : Set (H → ℝ) := Set.univ.pi fun _ : H => Set.Icc (-f.offsetRange) f.offsetRange
  have hI : MeasurableSet I := by
    have : I = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [I]
    rw [this]
    exact MeasurableSet.iInter fun h => measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  have hBox : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [offsetPrior_eq_restrict m f, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Measure.restrict_restrict hI]
  have hsub : (fun θ => θ + shift) '' (I ∩ Box) ⊆ Box := by
    rintro _ ⟨θ, ⟨hθI, hθB⟩, rfl⟩ h _
    simp only [Pi.add_apply, Set.mem_Icc]
    by_cases hh : h = m.sender
    · rw [hh, hs, add_zero]
      exact hθB m.sender trivial
    · have h1 := hθI ⟨h, hh⟩
      have h2 := hb ⟨h, hh⟩
      have h3 : |θ h + shift h| ≤ f.offsetRange := by
        calc |θ h + shift h| ≤ |θ h| + |shift h| := abs_add_le _ _
          _ ≤ (f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h)
              + Real.exp m.clockTolerance * f.roundTrip m.sender h := add_le_add h1 h2
          _ = f.offsetRange := by ring
      exact abs_le.mp h3
  have hmp : MeasurePreserving (· + shift) (volume : Measure (H → ℝ)) volume :=
    measurePreserving_add_right volume shift
  calc ∫⁻ θ in I ∩ Box, g (θ + shift) ∂volume
      = ∫⁻ θ' in (· + shift) '' (I ∩ Box), g θ' ∂volume := by
        have himg : (· + shift) ⁻¹' ((· + shift) '' (I ∩ Box)) = I ∩ Box :=
          Set.preimage_image_eq _ (add_left_injective shift)
        rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight shift) g
          ((· + shift) '' (I ∩ Box)), himg]
    _ ≤ ∫⁻ θ' in Box, g θ' ∂volume := lintegral_mono_set hsub

/-! ## Top-level decomposition helpers for `Draw H R` -/

private def Part.group : Part H R → Fin 3
  | .split _ => 0
  | .offset _ => 1
  | _ => 2

private abbrev RestPart (H : Type) (R : ℕ) := {p : Part H R // p.group = 2}

private abbrev RestDraw (H : Type) (R : ℕ) := (p : RestPart H R) → p.1.Val

private def assembleDraw (s : Edge H → ℝ) (θ : H → ℝ) (r : RestDraw H R) : Draw H R :=
  Draw.ofParts fun p =>
    match p with
    | .split z => s z
    | .offset h => θ h
    | .logRate h => r ⟨.logRate h, rfl⟩
    | .wander h k => r ⟨.wander h k, rfl⟩
    | .deviceLogRate x => r ⟨.deviceLogRate x, rfl⟩
    | .deviceWander x k => r ⟨.deviceWander x k, rfl⟩
    | .reportError x => r ⟨.reportError x, rfl⟩
    | .deviceJitter x => r ⟨.deviceJitter x, rfl⟩
    | .jitterCount i j => r ⟨.jitterCount i j, rfl⟩
    | .jitterLevel i j => r ⟨.jitterLevel i j, rfl⟩
    | .linkPaused i j => r ⟨.linkPaused i j, rfl⟩
    | .outage i j => r ⟨.outage i j, rfl⟩
    | .dropped i j q => r ⟨.dropped i j q, rfl⟩
    | .hostPaused h => r ⟨.hostPaused h, rfl⟩
    | .reportQuant x => r ⟨.reportQuant x, rfl⟩
    | .reportOutlier x => r ⟨.reportOutlier x, rfl⟩
    | .txJitterCount h => r ⟨.txJitterCount h, rfl⟩
    | .txJitterLevel h => r ⟨.txJitterLevel h, rfl⟩
    | .rxJitterCount h => r ⟨.rxJitterCount h, rfl⟩
    | .rxJitterLevel h => r ⟨.rxJitterLevel h, rfl⟩
    | .pktJitter i j => r ⟨.pktJitter i j, rfl⟩
    | .mediumStorm h => r ⟨.mediumStorm h, rfl⟩
    | .stormLoss i j => r ⟨.stormLoss i j, rfl⟩
    | .channelStorm => r ⟨.channelStorm, rfl⟩

omit [Fintype H] in
private theorem measurable_assembleDraw :
    Measurable fun q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R =>
      assembleDraw q.1 q.2.1 q.2.2 := by
  refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
  cases p with
  | split z => exact (measurable_pi_apply z).comp measurable_fst
  | offset h => exact (measurable_pi_apply h).comp (measurable_fst.comp measurable_snd)
  | logRate h => exact (measurable_pi_apply (⟨.logRate h, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | wander h k => exact (measurable_pi_apply (⟨.wander h k, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | deviceLogRate x => exact (measurable_pi_apply (⟨.deviceLogRate x, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | deviceWander x k => exact (measurable_pi_apply (⟨.deviceWander x k, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | reportError x => exact (measurable_pi_apply (⟨.reportError x, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | deviceJitter x => exact (measurable_pi_apply (⟨.deviceJitter x, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | jitterCount i j => exact (measurable_pi_apply (⟨.jitterCount i j, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | jitterLevel i j => exact (measurable_pi_apply (⟨.jitterLevel i j, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | linkPaused i j => exact (measurable_pi_apply (⟨.linkPaused i j, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | outage i j => exact (measurable_pi_apply (⟨.outage i j, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | dropped i j q => exact (measurable_pi_apply (⟨.dropped i j q, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | hostPaused h => exact (measurable_pi_apply (⟨.hostPaused h, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | reportQuant x => exact (measurable_pi_apply (⟨.reportQuant x, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | reportOutlier x => exact (measurable_pi_apply (⟨.reportOutlier x, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | txJitterCount h => exact (measurable_pi_apply (⟨.txJitterCount h, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | txJitterLevel h => exact (measurable_pi_apply (⟨.txJitterLevel h, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | rxJitterCount h => exact (measurable_pi_apply (⟨.rxJitterCount h, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | rxJitterLevel h => exact (measurable_pi_apply (⟨.rxJitterLevel h, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | pktJitter i j => exact (measurable_pi_apply (⟨.pktJitter i j, rfl⟩ : RestPart H R)).comp (measurable_snd.comp measurable_snd)
  | mediumStorm h =>
    exact (measurable_pi_apply (⟨.mediumStorm h, rfl⟩ : RestPart H R)).comp
      (measurable_snd.comp measurable_snd)
  | stormLoss i j =>
    exact (measurable_pi_apply (⟨.stormLoss i j, rfl⟩ : RestPart H R)).comp
      (measurable_snd.comp measurable_snd)
  | channelStorm =>
    exact (measurable_pi_apply (⟨.channelStorm, rfl⟩ : RestPart H R)).comp
      (measurable_snd.comp measurable_snd)

private def dummyDraw (r : RestDraw H R) : Draw H R :=
  assembleDraw (fun _ => 1 / 2) (fun _ => 0) r

omit [Fintype H] in
private theorem measurable_dummyDraw : Measurable (dummyDraw (H := H) (R := R)) :=
  measurable_assembleDraw.comp
    ((measurable_const (a := fun _ : Edge H => (1 / 2 : ℝ))).prodMk
      ((measurable_const (a := fun _ : H => (0 : ℝ))).prodMk measurable_id))

omit [Fintype H] in
private theorem dummyDraw_shiftByM_part_eq (m : Told H R) (d : Draw H R) (τ : H → ℝ)
    (p : RestPart H R) :
    ((dummyDraw (fun q : RestPart H R => d.part (refOrientation H) q.1)).shiftByM m τ).part
        (refOrientation H) p.1
      = (d.shiftByM m τ).part (refOrientation H) p.1 := by
  rcases p with ⟨p, hp⟩
  cases p with
  | split _ | offset _ => simp [Part.group] at hp
  | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _ | reportError _
  | deviceJitter _ | jitterCount _ _ | jitterLevel _ _ | linkPaused _ _
  | outage _ _ | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _
  | txJitterCount _ | txJitterLevel _ | rxJitterCount _ | rxJitterLevel _
  | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm => rfl

private def offShiftM (m : Told H R) (f : Member m) (r : RestDraw H R)
    (δ : NonSender m → ℝ) (h : H) : ℝ :=
  if h = m.sender then 0
  else (dummyDraw r).clockAdvanceAtM f h (-extendDelta m δ h)

omit [Fintype H] in
private theorem measurable_offShiftM (m : Told H R) (f : Member m) :
    Measurable fun p : RestDraw H R × (NonSender m → ℝ) => offShiftM m f p.1 p.2 := by
  have hfst : Measurable fun p : RestDraw H R × (NonSender m → ℝ) => dummyDraw p.1 :=
    measurable_dummyDraw.comp (measurable_fst (α := RestDraw H R) (β := NonSender m → ℝ))
  refine measurable_pi_iff.mpr fun h => ?_
  by_cases hh : h = m.sender
  · simp only [offShiftM, hh, ite_true]; exact measurable_const
  · simp only [offShiftM, hh, ite_false]
    have hδ : Measurable fun p : RestDraw H R × (NonSender m → ℝ) => -extendDelta m p.2 h :=
      measurable_neg.comp ((measurable_extendDelta m h).comp
        (measurable_snd (α := RestDraw H R) (β := NonSender m → ℝ)))
    have hres := (measurable_clockAdvanceAtM f h).comp (hfst.prodMk hδ)
    exact hres

private def shiftRM (m : Told H R) (δ : NonSender m → ℝ) (r : RestDraw H R) : RestDraw H R :=
  fun p => ((dummyDraw r).shiftByM m (fun h => -extendDelta m δ h)).part (refOrientation H) p.1

omit [Fintype H] in
private theorem measurable_shiftRM (m : Told H R) :
    Measurable fun p : RestDraw H R × (NonSender m → ℝ) => shiftRM m p.2 p.1 := by
  have hfst : Measurable fun p : RestDraw H R × (NonSender m → ℝ) => dummyDraw p.1 :=
    measurable_dummyDraw.comp (measurable_fst (α := RestDraw H R) (β := NonSender m → ℝ))
  have hτ : Measurable fun q : RestDraw H R × (NonSender m → ℝ) =>
      fun h : H => -extendDelta m q.2 h :=
    measurable_pi_iff.mpr fun h => ((measurable_extendDelta m h).comp
      (measurable_snd (α := RestDraw H R) (β := NonSender m → ℝ))).neg
  have hsh : Measurable fun q : RestDraw H R × (NonSender m → ℝ) =>
      (dummyDraw q.1).shiftByM m (fun h => -extendDelta m q.2 h) :=
    (measurable_shiftByM m).comp (hfst.prodMk hτ)
  exact measurable_pi_iff.mpr fun p => (measurable_part (refOrientation H) p.1).comp hsh

/-- Exact probability of `interiorOffsets m f` under any `Prior m f P D`. -/
theorem Prior.measure_interiorOffsets {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) :
    P (D ⁻¹' interiorOffsets m f) = interiorProb m f := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let Xθ : Ω → H → ℝ := fun ω => (D ω).offset
  have hXθm : AEMeasurable Xθ P := measurable_draw_offset.comp_aemeasurable hm
  have hlaw_θ : P.map Xθ = offsetPrior m f := by
    have hind_θ : iIndepFun (fun (h : H) ω => (D ω).part o (.offset h)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_θ.map_fun_eq_infinitePi_map₀ hXθm
    have _ : ∀ h : H, IsProbabilityMeasure (P.map fun ω => (D ω).offset h) :=
      fun h => (Measure.isProbabilityMeasure_map_iff (hXθm.eval h)).mpr hprob
    rw [show Xθ = fun ω h => (D ω).offset h from rfl, hmap, Measure.infinitePi_eq_pi]
    congr 1
    funext h
    exact (hD.offset_law h).map_eq
  let T (h : H) : Set ℝ :=
    if h = m.sender then Set.univ
    else Set.Icc (-(f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h))
      (f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h)
  have hT_meas : ∀ h : H, MeasurableSet (T h) := fun h => by
    by_cases hh : h = m.sender <;> simp [T, hh, measurableSet_Icc]
  have hpre : D ⁻¹' interiorOffsets m f = Xθ ⁻¹' (Set.univ.pi T) := by
    ext ω
    simp only [Set.mem_preimage, interiorOffsets, Set.mem_ofPred_eq, Set.mem_univ_pi, Xθ]
    constructor
    · intro hθ h
      by_cases hh : h = m.sender
      · simp [T, hh]
      · simp only [T, hh, ite_false, Set.mem_Icc]
        exact abs_le.mp (hθ ⟨h, hh⟩)
    · intro hθ ⟨h, hh⟩
      have h1 := hθ h
      simp only [T, hh, ite_false, Set.mem_Icc] at h1
      exact abs_le.mpr h1
  have _ : ∀ _ : H, IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) :=
    fun _ => isProbabilityMeasure_offsetCoord m f
  rw [hpre, ← Measure.map_apply_of_aemeasurable hXθm (MeasurableSet.univ_pi hT_meas),
    hlaw_θ, offsetPrior, Measure.pi_pi]
  have hBpos : 0 < volume (Set.Icc (-f.offsetRange) f.offsetRange) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith [f.offsetRange_pos])
  have hBtop : volume (Set.Icc (-f.offsetRange) f.offsetRange) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfactor : ∀ h : H,
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) (T h)
        = if h = m.sender then 1
          else ENNReal.ofReal (max 0
            (1 - Real.exp m.clockTolerance * f.roundTrip m.sender h / f.offsetRange)) := fun h => by
    by_cases hh : h = m.sender
    · simp only [T, hh, ite_true, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hBpos.ne' hBtop
    · simp only [T, hh, ite_false, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Icc]
      let r := f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h
      have hR := f.offsetRange_pos
      have hsub : Set.Icc (-r) r ∩ Set.Icc (-f.offsetRange) f.offsetRange = Set.Icc (-r) r := by
        refine Set.inter_eq_left.mpr (Set.Icc_subset_Icc ?_ ?_)
        · have : 0 ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h :=
            mul_nonneg (Real.exp_pos _).le (f.roundTrip_pos _ _).le
          dsimp only [r]; linarith
        · have : 0 ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h :=
            mul_nonneg (Real.exp_pos _).le (f.roundTrip_pos _ _).le
          dsimp only [r]; linarith
      rw [hsub, Real.volume_Icc, Real.volume_Icc]
      by_cases hr : 0 ≤ r
      · have h1 : 0 ≤ 1 - Real.exp m.clockTolerance * f.roundTrip m.sender h / f.offsetRange := by
          rw [sub_nonneg, div_le_one hR]; dsimp only [r] at hr; linarith
        have h2R : 0 < f.offsetRange - -f.offsetRange := by linarith
        rw [max_eq_right h1,
          ← ENNReal.ofReal_inv_of_pos h2R,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr h2R.le)]
        congr 1
        dsimp only [r]
        field_simp [hR.ne']
      · have hr' : r ≤ 0 := le_of_not_ge hr
        have h1 : 1 - Real.exp m.clockTolerance * f.roundTrip m.sender h / f.offsetRange ≤ 0 := by
          rw [sub_nonpos, one_le_div hR]; dsimp only [r] at hr'; linarith
        rw [max_eq_left h1, ENNReal.ofReal_eq_zero.mpr (by linarith : r - -r ≤ 0), mul_zero,
          ENNReal.ofReal_zero]
  simp_rw [hfactor]
  unfold interiorProb
  have hsplit : ∏ h : H, (if h = m.sender then (1 : ℝ≥0∞)
        else ENNReal.ofReal (max 0
          (1 - Real.exp m.clockTolerance * f.roundTrip m.sender h / f.offsetRange)))
      = ∏ h ∈ Finset.univ.filter (fun h : H => h ≠ m.sender),
          ENNReal.ofReal (max 0
            (1 - Real.exp m.clockTolerance * f.roundTrip m.sender h / f.offsetRange)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h : H => h ≠ m.sender)]
    have h1 : ∏ h ∈ Finset.univ.filter (fun h : H => ¬ h ≠ m.sender),
        (if h = m.sender then (1 : ℝ≥0∞)
          else ENNReal.ofReal (max 0
            (1 - Real.exp m.clockTolerance * f.roundTrip m.sender h / f.offsetRange))) = 1 :=
      Finset.prod_eq_one fun h hh => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hh
        simp [hh]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun h hh => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp [hh]
  rw [hsplit, ← Finset.prod_coe_sort (s := Finset.univ.filter fun h : H => h ≠ m.sender)]
  refine Finset.prod_bij (fun (h : {h : H // h ∈ Finset.univ.filter fun h : H => h ≠ m.sender}) _ =>
      (⟨h.1, (Finset.mem_filter.mp h.2).2⟩ : NonSender m))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Subtype.ext (congrArg (fun x : NonSender m => x.1) h))
    (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-! ## Product-space Tonelli step -/

private def gaugeBody (m : Told H R) (f : Member m) (F : Draw H R → ℝ≥0∞)
    (s : Edge H → ℝ) (θ : H → ℝ) (r : RestDraw H R) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
  fiberWeight m f s δ *
    F (assembleDraw (shiftEdgeSplits m f s δ) (θ + offShiftM m f r δ) (shiftRM m δ r))

private theorem measurable_gaugeBody (m : Told H R) (f : Member m) {F : Draw H R → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun p : ((Edge H → ℝ) × (H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
      gaugeBody m f F p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hpS : Measurable fun p : ((Edge H → ℝ) × (H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
      p.1.1 := measurable_fst.comp measurable_fst
  have hpθ : Measurable fun p : ((Edge H → ℝ) × (H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
      p.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hpR : Measurable fun p : ((Edge H → ℝ) × (H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
      p.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hpδ : Measurable fun p : ((Edge H → ℝ) × (H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
      p.2 := measurable_snd
  have hfw := (measurable_fiberWeight m f).comp (hpS.prodMk hpδ)
  have hshS := (measurable_shiftEdgeSplits m f).comp (hpS.prodMk hpδ)
  have hshθ := hpθ.add ((measurable_offShiftM m f).comp (hpR.prodMk hpδ))
  have hshR := (measurable_shiftRM m).comp (hpR.prodMk hpδ)
  exact hfw.mul ((hF.comp measurable_assembleDraw).comp (hshS.prodMk (hshθ.prodMk hshR)))

/-- Product-space core of `lintegral_gaugeFiber_le`. -/
private theorem lintegral_gaugeFiber_product (m : Told H R) (f : Member m)
    {μr : Measure (RestDraw H R)} [IsProbabilityMeasure μr]
    (hshiftRM_mp : ∀ δ : NonSender m → ℝ, μr.map (shiftRM m δ) = μr)
    (hGoodR_ae : ∀ᵐ r ∂μr, ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread)
    (hGoodS_ae : ∀ᵐ s ∂(splitPrior m), ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1)
    {F : Draw H R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ∫⁻ θ, ∫⁻ r,
        {θ : H → ℝ | ∀ h : NonSender m,
          |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}.indicator
          (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume) θ
        ∂μr ∂(offsetPrior m f) ∂(splitPrior m)
      ≤ ∫⁻ s, ∫⁻ θ, ∫⁻ r, F (assembleDraw s θ r) ∂μr ∂(offsetPrior m f) ∂(splitPrior m) := by
  have _ : ∀ _ : H, IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) :=
    fun _ => isProbabilityMeasure_offsetCoord m f
  have _ : IsProbabilityMeasure (offsetPrior m f) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : H => _))
  have hG_meas : Measurable fun q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R =>
      F (assembleDraw q.1 q.2.1 q.2.2) :=
    hF.comp measurable_assembleDraw
  let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIθ : MeasurableSet Iθ := by
    have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [Iθ]
    rw [this]
    exact MeasurableSet.iInter fun h => measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  let K (s' : Edge H → ℝ) : ℝ≥0∞ :=
    ∫⁻ θ, ∫⁻ r, F (assembleDraw s' θ r) ∂μr ∂(offsetPrior m f)
  have hK_meas : Measurable K := by
    have hG_assoc : Measurable fun p : ((Edge H → ℝ) × (H → ℝ)) × RestDraw H R =>
        F (assembleDraw p.1.1 p.1.2 p.2) :=
      hG_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hG_assoc.lintegral_prod_right'.lintegral_prod_right'
  let GoodR : Set (RestDraw H R) := {r | ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread}
  have hGoodR_meas : MeasurableSet GoodR := by
    have : GoodR = ⋂ h : H, {r : RestDraw H R | |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread} := by
      ext r; simp [GoodR]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply (⟨.logRate h, rfl⟩ : RestPart H R)).abs measurable_const
  have hbody_meas := measurable_gaugeBody m f hF
  -- Step 1: for every `s ∈ (0, 1)^E`, eliminate `θ` and `r`.
  have hstep1 : ∀ s : Edge H → ℝ, (∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1) →
      ∫⁻ θ, ∫⁻ r,
          Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume) θ
          ∂μr ∂(offsetPrior m f)
        ≤ (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume := by
    intro s hs
    have hbodys_meas : Measurable fun p : ((H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
        gaugeBody m f F s p.1.1 p.1.2 p.2 := by
      have harg : Measurable fun p : ((H → ℝ) × RestDraw H R) × (NonSender m → ℝ) =>
          ((s, p.1), p.2) :=
        ((measurable_const (a := s)).prodMk measurable_fst).prodMk measurable_snd
      have hres := hbody_meas.comp harg
      exact hres
    have hΦs_meas : Measurable fun p : (H → ℝ) × RestDraw H R =>
        Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ p.2 δ ∂volume) p.1 := by
      have heq : (fun p : (H → ℝ) × RestDraw H R =>
            Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ p.2 δ ∂volume) p.1)
          = {p : (H → ℝ) × RestDraw H R | p.1 ∈ Iθ}.indicator
              (fun p => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s p.1 p.2 δ ∂volume) := by
        funext p; by_cases hp : p.1 ∈ Iθ <;> simp [hp]
      rw [heq]
      exact (measurable_const.mul hbodys_meas.lintegral_prod_right').indicator
        (hIθ.preimage measurable_fst)
    have hbr_meas_all : ∀ r : RestDraw H R,
        Measurable fun p : (H → ℝ) × (NonSender m → ℝ) => gaugeBody m f F s p.1 r p.2 := fun r => by
      have harg : Measurable fun p : (H → ℝ) × (NonSender m → ℝ) => ((p.1, r), p.2) :=
        (measurable_fst.prodMk (measurable_const (a := r))).prodMk measurable_snd
      have hres := hbodys_meas.comp harg
      exact hres
    have hinner_s : ∀ r : RestDraw H R,
        ∫⁻ θ, Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume) θ
            ∂(offsetPrior m f)
          = (fiberZ m f s)⁻¹ * ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume
              ∂(offsetPrior m f) := fun r => by
      have hmeas_b : Measurable fun θ : H → ℝ => ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume :=
        (hbr_meas_all r).lintegral_prod_right'
      rw [← lintegral_indicator hIθ, ← lintegral_const_mul _ (hmeas_b.indicator hIθ)]
      refine lintegral_congr fun θ => ?_
      by_cases hθ : θ ∈ Iθ <;> simp [hθ]
    have hbound_r : ∀ r ∈ GoodR,
        ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume ∂(offsetPrior m f)
          ≤ ∫⁻ δ, fiberWeight m f s δ *
              (∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r))
                ∂(offsetPrior m f)) ∂volume := by
      intro r hr
      calc ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume ∂(offsetPrior m f)
          = ∫⁻ δ, ∫⁻ θ in Iθ, gaugeBody m f F s θ r δ ∂(offsetPrior m f) ∂volume :=
            lintegral_lintegral_swap (hbr_meas_all r).aemeasurable
        _ ≤ ∫⁻ δ, fiberWeight m f s δ *
              (∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r))
                ∂(offsetPrior m f)) ∂volume := by
            refine lintegral_mono fun δ => ?_
            by_cases hδ : δ ∈ shiftBox m f
            · have hGδ_meas : Measurable fun θ : H → ℝ =>
                  F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r)) := by
                have h := hG_meas.comp ((measurable_const (a := shiftEdgeSplits m f s δ)).prodMk
                  (measurable_id.prodMk (measurable_const (a := shiftRM m δ r))))
                exact h
              have hGδ_shift_meas : Measurable fun θ : H → ℝ =>
                  F (assembleDraw (shiftEdgeSplits m f s δ) (θ + offShiftM m f r δ) (shiftRM m δ r)) := by
                have h := hGδ_meas.comp (measurable_id.add (measurable_const (a := offShiftM m f r δ)))
                exact h
              rw [show (fun θ => gaugeBody m f F s θ r δ) = fun θ =>
                  fiberWeight m f s δ *
                    F (assembleDraw (shiftEdgeSplits m f s δ) (θ + offShiftM m f r δ) (shiftRM m δ r)) from rfl,
                lintegral_const_mul _ hGδ_shift_meas]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              have hs0 : offShiftM m f r δ m.sender = 0 := by simp [offShiftM]
              have hbd : ∀ h : NonSender m,
                  |offShiftM m f r δ h.1| ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h.1 := fun h => by
                simp only [offShiftM, h.2, ite_false]
                rw [extendDelta_of_ne m δ h.2]
                have hlog : |(dummyDraw r).logRate h.1| ≤ f.rateSpread := hr h.1
                have h1 := Draw.abs_clockAdvanceAtM_le hlog (-δ h)
                rw [abs_neg] at h1
                have h2 : |δ h| ≤ f.roundTrip m.sender h.1 := (abs_lt.mpr (hδ h trivial)).le
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
              exact lintegral_offset_shift_le m f (offShiftM m f r δ) hs0 hbd
                (fun θ => F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r)))
            · have hfw0 : fiberWeight m f s δ = 0 :=
                fiberWeight_eq_zero_of_notMem_shiftBox hs hδ
              simp [gaugeBody, hfw0]
    have hK_swap : Measurable fun p : RestDraw H R × (NonSender m → ℝ) =>
        fiberWeight m f s p.2 *
          ∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s p.2) θ (shiftRM m p.2 p.1))
            ∂(offsetPrior m f) := by
      have hfw : Measurable fun p : RestDraw H R × (NonSender m → ℝ) => fiberWeight m f s p.2 := by
        have harg : Measurable fun p : RestDraw H R × (NonSender m → ℝ) => (s, p.2) :=
          (measurable_const (a := s)).prodMk measurable_snd
        have h := (measurable_fiberWeight m f).comp harg
        exact h
      have hG3 : Measurable fun q : (RestDraw H R × (NonSender m → ℝ)) × (H → ℝ) =>
          F (assembleDraw (shiftEdgeSplits m f s q.1.2) q.2 (shiftRM m q.1.2 q.1.1)) := by
        have harg1 : Measurable fun q : (RestDraw H R × (NonSender m → ℝ)) × (H → ℝ) => (s, q.1.2) :=
          (measurable_const (a := s)).prodMk (measurable_snd.comp measurable_fst)
        have h1 := (measurable_shiftEdgeSplits m f).comp harg1
        have harg2 : Measurable fun q : (RestDraw H R × (NonSender m → ℝ)) × (H → ℝ) =>
            (q.1.1, q.1.2) :=
          (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)
        have h2 := (measurable_shiftRM m).comp harg2
        have h3 := hG_meas.comp (h1.prodMk (measurable_snd.prodMk h2))
        exact h3
      exact hfw.mul hG3.lintegral_prod_right'
    have hmeas_int : Measurable fun r : RestDraw H R =>
        ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume ∂(offsetPrior m f) := by
      have h1 : Measurable fun p : (H → ℝ) × RestDraw H R =>
          ∫⁻ δ, gaugeBody m f F s p.1 p.2 δ ∂volume :=
        hbodys_meas.lintegral_prod_right'
      have h2 := h1.comp (measurable_snd.prodMk measurable_fst)
      exact h2.lintegral_prod_right'
    calc ∫⁻ θ, ∫⁻ r,
          Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume) θ
          ∂μr ∂(offsetPrior m f)
        = ∫⁻ r, ∫⁻ θ,
            Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume) θ
            ∂(offsetPrior m f) ∂μr :=
          lintegral_lintegral_swap hΦs_meas.aemeasurable
      _ = ∫⁻ r, (fiberZ m f s)⁻¹ *
            ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume ∂(offsetPrior m f) ∂μr :=
          lintegral_congr hinner_s
      _ = (fiberZ m f s)⁻¹ *
            ∫⁻ r, ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume ∂(offsetPrior m f) ∂μr :=
          lintegral_const_mul _ hmeas_int
      _ = (fiberZ m f s)⁻¹ *
            ∫⁻ r in GoodR, ∫⁻ θ in Iθ, ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume ∂(offsetPrior m f) ∂μr := by
          congr 1
          rw [Measure.restrict_eq_self_of_ae_mem (s := GoodR) hGoodR_ae]
      _ ≤ (fiberZ m f s)⁻¹ *
            ∫⁻ r in GoodR, ∫⁻ δ, fiberWeight m f s δ *
              (∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r))
                ∂(offsetPrior m f)) ∂volume ∂μr :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono_ae (ae_restrict_of_forall_mem hGoodR_meas hbound_r)) zero_le
      _ ≤ (fiberZ m f s)⁻¹ *
            ∫⁻ r, ∫⁻ δ, fiberWeight m f s δ *
              (∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r))
                ∂(offsetPrior m f)) ∂volume ∂μr :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral GoodR _) zero_le
      _ = (fiberZ m f s)⁻¹ *
            ∫⁻ δ, ∫⁻ r, fiberWeight m f s δ *
              (∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r))
                ∂(offsetPrior m f)) ∂μr ∂volume := by
          rw [lintegral_lintegral_swap hK_swap.aemeasurable]
      _ = (fiberZ m f s)⁻¹ *
            ∫⁻ δ, fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume := by
          congr 1
          refine lintegral_congr fun δ => ?_
          have hGδ_prod : Measurable fun p : RestDraw H R × (H → ℝ) =>
              F (assembleDraw (shiftEdgeSplits m f s δ) p.2 p.1) := by
            have h := hG_meas.comp ((measurable_const (a := shiftEdgeSplits m f s δ)).prodMk
              (measurable_snd.prodMk measurable_fst))
            exact h
          have hGδ : Measurable fun r : RestDraw H R =>
              ∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ r) ∂(offsetPrior m f) :=
            hGδ_prod.lintegral_prod_right'
          have hsm : Measurable (shiftRM m δ) := by
            have h := (measurable_shiftRM m).comp (measurable_id.prodMk (measurable_const (a := δ)))
            exact h
          have hGδ_sh : Measurable fun r : RestDraw H R =>
              ∫⁻ θ, F (assembleDraw (shiftEdgeSplits m f s δ) θ (shiftRM m δ r)) ∂(offsetPrior m f) :=
            hGδ.comp hsm
          rw [lintegral_const_mul _ hGδ_sh]
          congr 1
          rw [← lintegral_map hGδ hsm, hshiftRM_mp δ]
          exact lintegral_lintegral_swap hGδ_prod.aemeasurable
  -- Step 2: Tonelli on `(s, δ)` and translation `s' = shiftEdgeSplits m f s δ`.
  have hfw0_eq : ∀ s : Edge H → ℝ,
      (∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s z)) = fiberWeight m f s 0 := fun s => by
    unfold fiberWeight
    simp [shiftEdgeSplits_zero]
  have hfw0_meas : Measurable fun s : Edge H → ℝ => fiberWeight m f s 0 := by
    have h := (measurable_fiberWeight m f).comp (measurable_id.prodMk (measurable_const (a := 0)))
    exact h
  have hRHS_s : Measurable fun s : Edge H → ℝ =>
      (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume :=
    (measurable_fiberZ m f).inv.mul
      (((measurable_fiberWeight m f).mul
        (hK_meas.comp (measurable_shiftEdgeSplits m f))).lintegral_prod_right')
  have hjoint_sδ : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 0 * (fiberZ m f p.1)⁻¹ *
        fiberWeight m f p.1 p.2 * K (shiftEdgeSplits m f p.1 p.2) :=
    (((hfw0_meas.comp measurable_fst).mul ((measurable_fiberZ m f).comp measurable_fst).inv).mul
      (measurable_fiberWeight m f)).mul (hK_meas.comp (measurable_shiftEdgeSplits m f))
  have hjoint_s'δ : Measurable fun p : (NonSender m → ℝ) × (Edge H → ℝ) =>
      fiberWeight m f p.2 (-p.1) * (fiberZ m f p.2)⁻¹ *
        fiberWeight m f p.2 0 * K p.2 := by
    have h1 : Measurable fun p : (NonSender m → ℝ) × (Edge H → ℝ) => fiberWeight m f p.2 (-p.1) := by
      have h := (measurable_fiberWeight m f).comp (measurable_snd.prodMk (measurable_neg.comp measurable_fst))
      exact h
    exact ((h1.mul ((measurable_fiberZ m f).comp measurable_snd).inv).mul
      (hfw0_meas.comp measurable_snd)).mul (hK_meas.comp measurable_snd)
  calc ∫⁻ s, ∫⁻ θ, ∫⁻ r,
        Iθ.indicator (fun θ => (fiberZ m f s)⁻¹ * ∫⁻ δ, gaugeBody m f F s θ r δ ∂volume) θ
        ∂μr ∂(offsetPrior m f) ∂(splitPrior m)
      ≤ ∫⁻ s, (fiberZ m f s)⁻¹ *
          ∫⁻ δ, fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume ∂(splitPrior m) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hGoodS_ae] with s hs
        exact hstep1 s hs
    _ = ∫⁻ s, fiberWeight m f s 0 * ((fiberZ m f s)⁻¹ *
          ∫⁻ δ, fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume) ∂volume := by
        rw [splitPrior_eq_withDensity]
        simp_rw [hfw0_eq]
        exact lintegral_withDensity_eq_lintegral_mul volume hfw0_meas hRHS_s
    _ = ∫⁻ s, ∫⁻ δ, fiberWeight m f s 0 * (fiberZ m f s)⁻¹ *
          fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume ∂volume := by
        refine lintegral_congr fun s => ?_
        have hδm : Measurable fun δ => fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) := by
          have h1 := (measurable_fiberWeight m f).comp ((measurable_const (a := s)).prodMk measurable_id)
          have h2 := hK_meas.comp ((measurable_shiftEdgeSplits m f).comp ((measurable_const (a := s)).prodMk measurable_id))
          exact h1.mul h2
        rw [← mul_assoc, ← lintegral_const_mul _ hδm]
        refine lintegral_congr fun δ => ?_
        ring
    _ = ∫⁻ δ, ∫⁻ s, fiberWeight m f s 0 * (fiberZ m f s)⁻¹ *
          fiberWeight m f s δ * K (shiftEdgeSplits m f s δ) ∂volume ∂volume :=
        lintegral_lintegral_swap hjoint_sδ.aemeasurable
    _ = ∫⁻ δ, ∫⁻ s', fiberWeight m f s' (-δ) * (fiberZ m f s')⁻¹ *
          fiberWeight m f s' 0 * K s' ∂volume ∂volume := by
        refine lintegral_congr fun δ => ?_
        let shiftVec : Edge H → ℝ := fun z =>
          (extendDelta m δ (refOrientation H z).1.2
            - extendDelta m δ (refOrientation H z).1.1)
          / f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2
        have hfun : (fun s : Edge H → ℝ =>
            fiberWeight m f s 0 * (fiberZ m f s)⁻¹ *
              fiberWeight m f s δ * K (shiftEdgeSplits m f s δ))
            = fun s => (fun s' : Edge H → ℝ =>
                fiberWeight m f s' (-δ) * (fiberZ m f s')⁻¹ *
                  fiberWeight m f s' 0 * K s') (s + shiftVec) := by
          funext s
          change _ = fiberWeight m f (shiftEdgeSplits m f s δ) (-δ) *
              (fiberZ m f (shiftEdgeSplits m f s δ))⁻¹ *
              fiberWeight m f (shiftEdgeSplits m f s δ) 0 * K (shiftEdgeSplits m f s δ)
          rw [fiberWeight_shift, neg_add_cancel, fiberZ_shift, fiberWeight_shift, zero_add]
        rw [hfun]
        exact (measurePreserving_add_right (volume : Measure (Edge H → ℝ)) shiftVec).lintegral_comp_emb
          (measurableEmbedding_addRight shiftVec)
          (fun s' : Edge H → ℝ =>
            fiberWeight m f s' (-δ) * (fiberZ m f s')⁻¹ * fiberWeight m f s' 0 * K s')
    _ = ∫⁻ s', ∫⁻ δ, fiberWeight m f s' (-δ) * (fiberZ m f s')⁻¹ *
          fiberWeight m f s' 0 * K s' ∂volume ∂volume :=
        lintegral_lintegral_swap hjoint_s'δ.aemeasurable
    _ = ∫⁻ s', (fiberZ m f s')⁻¹ * fiberWeight m f s' 0 * K s' *
          ∫⁻ δ, fiberWeight m f s' (-δ) ∂volume ∂volume := by
        refine lintegral_congr fun s' => ?_
        have hδm : Measurable fun δ : NonSender m → ℝ => fiberWeight m f s' (-δ) := by
          have h := (measurable_fiberWeight m f).comp ((measurable_const (a := s')).prodMk measurable_neg)
          exact h
        rw [← lintegral_const_mul _ hδm]
        refine lintegral_congr fun δ => ?_
        ring
    _ = ∫⁻ s', (fiberZ m f s')⁻¹ * fiberWeight m f s' 0 * K s' * fiberZ m f s' ∂volume := by
        refine lintegral_congr fun s' => ?_
        congr 1
        have hneg : MeasurePreserving (fun δ : NonSender m → ℝ => -δ) volume volume :=
          Measure.measurePreserving_neg volume
        exact hneg.lintegral_comp_emb
          (MeasurableEquiv.neg (NonSender m → ℝ)).measurableEmbedding (fiberWeight m f s')
    _ ≤ ∫⁻ s', fiberWeight m f s' 0 * K s' ∂volume := by
        refine lintegral_mono fun s' => ?_
        calc (fiberZ m f s')⁻¹ * fiberWeight m f s' 0 * K s' * fiberZ m f s'
            = (fiberZ m f s' * (fiberZ m f s')⁻¹) * (fiberWeight m f s' 0 * K s') := by ring
          _ ≤ 1 * (fiberWeight m f s' 0 * K s') :=
              mul_le_mul_of_nonneg_right (ENNReal.mul_inv_le_one (fiberZ m f s')) zero_le
          _ = fiberWeight m f s' 0 * K s' := one_mul _
    _ = ∫⁻ s', K s' ∂(splitPrior m) := by
        rw [splitPrior_eq_withDensity]
        simp_rw [hfw0_eq]
        exact (lintegral_withDensity_eq_lintegral_mul volume hfw0_meas hK_meas).symm

/-! ## Master gauge-fiber expectation inequality -/

omit [Fintype H] in
private theorem assembleDraw_eq_self (d : Draw H R)
    (hswap : ∀ i j, d.split i j + d.split j i = 1) :
    assembleDraw d.edgeSplits d.offset (fun p : RestPart H R => d.part (refOrientation H) p.1)
      = d := by
  have hpe : (fun p : Part H R =>
      match p with
      | .split z => d.edgeSplits z
      | .offset h => d.offset h
      | .logRate h => d.part (refOrientation H) (.logRate h)
      | .wander h k => d.part (refOrientation H) (.wander h k)
      | .deviceLogRate x => d.part (refOrientation H) (.deviceLogRate x)
      | .deviceWander x k => d.part (refOrientation H) (.deviceWander x k)
      | .reportError x => d.part (refOrientation H) (.reportError x)
      | .deviceJitter x => d.part (refOrientation H) (.deviceJitter x)
      | .jitterCount i j => d.part (refOrientation H) (.jitterCount i j)
      | .jitterLevel i j => d.part (refOrientation H) (.jitterLevel i j)
      | .linkPaused i j => d.part (refOrientation H) (.linkPaused i j)
      | .outage i j => d.part (refOrientation H) (.outage i j)
      | .dropped i j q => d.part (refOrientation H) (.dropped i j q)
      | .hostPaused h => d.part (refOrientation H) (.hostPaused h)
      | .reportQuant x => d.part (refOrientation H) (.reportQuant x)
      | .reportOutlier x => d.part (refOrientation H) (.reportOutlier x)
      | .txJitterCount h => d.part (refOrientation H) (.txJitterCount h)
      | .txJitterLevel h => d.part (refOrientation H) (.txJitterLevel h)
      | .rxJitterCount h => d.part (refOrientation H) (.rxJitterCount h)
      | .rxJitterLevel h => d.part (refOrientation H) (.rxJitterLevel h)
      | .pktJitter i j => d.part (refOrientation H) (.pktJitter i j)
      | .mediumStorm h => d.part (refOrientation H) (.mediumStorm h)
      | .stormLoss i j => d.part (refOrientation H) (.stormLoss i j)
      | .channelStorm => d.part (refOrientation H) .channelStorm)
      = d.part (refOrientation H) := by
    funext p; cases p <;> rfl
  change Draw.ofParts _ = d
  rw [hpe]
  exact Draw.ofParts_eq d hswap

omit [Fintype H] in
private theorem assembleDraw_gaugeShift_eq (m : Told H R) (f : Member m) (d : Draw H R)
    (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hw : ∀ h k, Continuous (d.wander h k))
    (hdw : ∀ x k, Continuous (d.deviceWander x k))
    (hre : ∀ x, Continuous (d.reportError x))
    (hjc : ∀ i j t, ContinuousWithinAt (d.jitterCount i j) (Set.Ici t) t)
    (hlp : ∀ i j t, ContinuousWithinAt (d.linkPaused i j) (Set.Ici t) t)
    (ho : ∀ i j t, ContinuousWithinAt (d.outage i j) (Set.Ici t) t)
    (hhp : ∀ h t, ContinuousWithinAt (d.hostPaused h) (Set.Ici t) t)
    (htxc : ∀ h t, ContinuousWithinAt (d.txJitterCount h) (Set.Ici t) t)
    (hrxc : ∀ h t, ContinuousWithinAt (d.rxJitterCount h) (Set.Ici t) t)
    (hms : ∀ h t, ContinuousWithinAt (d.mediumStorm h) (Set.Ici t) t)
    (hsl : ∀ i j t, ContinuousWithinAt (d.stormLoss i j) (Set.Ici t) t)
    (hcs : ∀ t, ContinuousWithinAt d.channelStorm (Set.Ici t) t)
    (δ : NonSender m → ℝ) :
    let xr : RestDraw H R := fun p => d.part (refOrientation H) p.1
    assembleDraw (shiftEdgeSplits m f d.edgeSplits δ)
      (d.offset + offShiftM m f xr δ) (shiftRM m δ xr)
      = d.gaugeShift m f (extendDelta m δ) := by
  intro xr
  have hswap_g : ∀ i j,
      (d.gaugeShift m f (extendDelta m δ)).split i j
        + (d.gaugeShift m f (extendDelta m δ)).split j i = 1 := fun i j => by
    simp only [Draw.gaugeShift]
    rw [f.roundTrip_symm j i]
    have hsw := hswap i j
    ring_nf at hsw ⊢
    linarith
  have hsh_part : ∀ p : RestPart H R,
      shiftRM m δ xr p = (d.gaugeShift m f (extendDelta m δ)).part (refOrientation H) p.1 := fun p => by
    rw [show shiftRM m δ xr p
        = ((dummyDraw xr).shiftByM m (fun h => -extendDelta m δ h)).part (refOrientation H) p.1 from rfl,
      dummyDraw_shiftByM_part_eq m d _ p,
      Draw.shiftByM_eq_shiftBy _ hw hdw hre hjc hlp ho hhp htxc hrxc hms hsl hcs]
    rcases p with ⟨p, hp⟩
    cases p with
    | split _ | offset _ => simp [Part.group] at hp
    | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _ | reportError _
    | deviceJitter _ | jitterCount _ _ | jitterLevel _ _ | linkPaused _ _
    | outage _ _ | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _
    | txJitterCount _ | txJitterLevel _ | rxJitterCount _ | rxJitterLevel _
    | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm => rfl
  have hpe : (fun p : Part H R =>
      match p with
      | .split z => shiftEdgeSplits m f d.edgeSplits δ z
      | .offset h => (d.offset + offShiftM m f xr δ) h
      | .logRate h => shiftRM m δ xr ⟨.logRate h, rfl⟩
      | .wander h k => shiftRM m δ xr ⟨.wander h k, rfl⟩
      | .deviceLogRate x => shiftRM m δ xr ⟨.deviceLogRate x, rfl⟩
      | .deviceWander x k => shiftRM m δ xr ⟨.deviceWander x k, rfl⟩
      | .reportError x => shiftRM m δ xr ⟨.reportError x, rfl⟩
      | .deviceJitter x => shiftRM m δ xr ⟨.deviceJitter x, rfl⟩
      | .jitterCount i j => shiftRM m δ xr ⟨.jitterCount i j, rfl⟩
      | .jitterLevel i j => shiftRM m δ xr ⟨.jitterLevel i j, rfl⟩
      | .linkPaused i j => shiftRM m δ xr ⟨.linkPaused i j, rfl⟩
      | .outage i j => shiftRM m δ xr ⟨.outage i j, rfl⟩
      | .dropped i j q => shiftRM m δ xr ⟨.dropped i j q, rfl⟩
      | .hostPaused h => shiftRM m δ xr ⟨.hostPaused h, rfl⟩
      | .reportQuant x => shiftRM m δ xr ⟨.reportQuant x, rfl⟩
      | .reportOutlier x => shiftRM m δ xr ⟨.reportOutlier x, rfl⟩
      | .txJitterCount h => shiftRM m δ xr ⟨.txJitterCount h, rfl⟩
      | .txJitterLevel h => shiftRM m δ xr ⟨.txJitterLevel h, rfl⟩
      | .rxJitterCount h => shiftRM m δ xr ⟨.rxJitterCount h, rfl⟩
      | .rxJitterLevel h => shiftRM m δ xr ⟨.rxJitterLevel h, rfl⟩
      | .pktJitter i j => shiftRM m δ xr ⟨.pktJitter i j, rfl⟩
      | .mediumStorm h => shiftRM m δ xr ⟨.mediumStorm h, rfl⟩
      | .stormLoss i j => shiftRM m δ xr ⟨.stormLoss i j, rfl⟩
      | .channelStorm => shiftRM m δ xr ⟨.channelStorm, rfl⟩)
      = (d.gaugeShift m f (extendDelta m δ)).part (refOrientation H) := by
    funext p
    cases p with
    | split z => rfl
    | offset h =>
      change d.offset h + offShiftM m f xr δ h
        = d.offset h + d.offsetShift f h (extendDelta m δ h)
      congr 1
      by_cases hh : h = m.sender
      · subst hh
        simp [offShiftM, extendDelta_sender, Draw.offsetShift_zero]
      · simp only [offShiftM, hh, ite_false]
        have hca_eq : (dummyDraw xr).clockAdvanceAtM f h (-extendDelta m δ h)
            = d.clockAdvanceAtM f h (-extendDelta m δ h) := rfl
        rw [hca_eq, Draw.clockAdvanceAtM_eq_offsetShift hw]
    | logRate h => exact hsh_part ⟨.logRate h, rfl⟩
    | wander h k => exact hsh_part ⟨.wander h k, rfl⟩
    | deviceLogRate x => exact hsh_part ⟨.deviceLogRate x, rfl⟩
    | deviceWander x k => exact hsh_part ⟨.deviceWander x k, rfl⟩
    | reportError x => exact hsh_part ⟨.reportError x, rfl⟩
    | deviceJitter x => exact hsh_part ⟨.deviceJitter x, rfl⟩
    | jitterCount i j => exact hsh_part ⟨.jitterCount i j, rfl⟩
    | jitterLevel i j => exact hsh_part ⟨.jitterLevel i j, rfl⟩
    | linkPaused i j => exact hsh_part ⟨.linkPaused i j, rfl⟩
    | outage i j => exact hsh_part ⟨.outage i j, rfl⟩
    | dropped i j q => exact hsh_part ⟨.dropped i j q, rfl⟩
    | hostPaused h => exact hsh_part ⟨.hostPaused h, rfl⟩
    | reportQuant x => exact hsh_part ⟨.reportQuant x, rfl⟩
    | reportOutlier x => exact hsh_part ⟨.reportOutlier x, rfl⟩
    | txJitterCount h => exact hsh_part ⟨.txJitterCount h, rfl⟩
    | txJitterLevel h => exact hsh_part ⟨.txJitterLevel h, rfl⟩
    | rxJitterCount h => exact hsh_part ⟨.rxJitterCount h, rfl⟩
    | rxJitterLevel h => exact hsh_part ⟨.rxJitterLevel h, rfl⟩
    | pktJitter i j => exact hsh_part ⟨.pktJitter i j, rfl⟩
    | mediumStorm h => exact hsh_part ⟨.mediumStorm h, rfl⟩
    | stormLoss i j => exact hsh_part ⟨.stormLoss i j, rfl⟩
    | channelStorm => exact hsh_part ⟨.channelStorm, rfl⟩
  change Draw.ofParts _ = _
  rw [hpe]
  exact Draw.ofParts_eq _ hswap_g

private theorem prior_shiftRM_mp {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (δ : NonSender m → ℝ) :
    (P.map fun ω (p : RestPart H R) => (D ω).part (refOrientation H) p.1).map (shiftRM m δ)
      = P.map fun ω (p : RestPart H R) => (D ω).part (refOrientation H) p.1 := by
  have hm := hD.aemeasurable
  let o := refOrientation H
  let Xr : Ω → RestDraw H R := fun ω p => (D ω).part o p.1
  have hXrm : AEMeasurable Xr P :=
    (measurable_pi_iff.mpr fun p : RestPart H R => measurable_part o p.1).comp_aemeasurable hm
  have hsm : Measurable (shiftRM m δ) := by
    have hsh : Measurable fun r : RestDraw H R =>
        (dummyDraw r).shiftByM m (fun h => -extendDelta m δ h) :=
      (measurable_shiftByM m).comp (measurable_dummyDraw.prodMk measurable_const)
    exact measurable_pi_iff.mpr fun p => (measurable_part o p.1).comp hsh
  have hpoint : ∀ ω, shiftRM m δ (Xr ω)
      = fun p : RestPart H R => ((D ω).shiftBy m (fun h => -extendDelta m δ h)).part o p.1 :=
    fun ω => funext fun p =>
      (dummyDraw_shiftByM_part_eq m (D ω) (fun h => -extendDelta m δ h) p).trans <|
        congrArg (fun d : Draw H R => d.part o p.1) <|
          Draw.shiftByM_eq_shiftBy (fun h => -extendDelta m δ h)
            (fun h k => hD.wander_continuous ω h k)
            (fun x k => hD.deviceWander_continuous ω x k)
            (fun x => hD.reportError_continuous ω x)
            (fun i j t => (hD.jitterCount_law i j).rightContinuous ω t)
            (fun i j t => (hD.linkPaused_law i j).rightContinuous ω t)
            (fun i j t => (hD.outage_law i j).rightContinuous ω t)
            (fun h t => (hD.hostPaused_law h).rightContinuous ω t)
            (fun h t => (hD.txJitterCount_law h).rightContinuous ω t)
            (fun h t => (hD.rxJitterCount_law h).rightContinuous ω t)
            (fun h t => (hD.mediumStorm_law h).rightContinuous ω t)
            (fun i j t => (hD.stormLoss_law i j).rightContinuous ω t)
            (fun t => hD.channelStorm_law.rightContinuous ω t)
  have hproj_meas : Measurable fun d : Draw H R => (fun p : RestPart H R => d.part o p.1) :=
    measurable_pi_iff.mpr fun p => measurable_part o p.1
  change (P.map Xr).map (shiftRM m δ) = P.map Xr
  rw [AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hXrm]
  have hcomp : shiftRM m δ ∘ Xr
      = (fun d : Draw H R => (fun p : RestPart H R => d.part o p.1)) ∘
          (Draw.shiftBy m (fun h => -extendDelta m δ h) ∘ D) :=
    funext hpoint
  have hsh_aem : AEMeasurable (Draw.shiftBy m (fun h => -extendDelta m δ h) ∘ D) P :=
    (measurable_shiftBy m _).comp_aemeasurable hm
  rw [hcomp,
    ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hsh_aem,
    show P.map (Draw.shiftBy m (fun h => -extendDelta m δ h) ∘ D)
      = P.map (fun ω => (D ω).shiftBy m (fun h => -extendDelta m δ h)) from rfl,
    hD.map_shiftBy _,
    AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hm]
  rfl

private theorem prior_three_parts {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) :
    let Xs : Ω → Edge H → ℝ := fun ω => (D ω).edgeSplits
    let Xθ : Ω → H → ℝ := fun ω => (D ω).offset
    let Xr : Ω → RestDraw H R := fun ω p => (D ω).part (refOrientation H) p.1
    let μr : Measure (RestDraw H R) := P.map Xr
    P.map (fun ω => (Xs ω, Xθ ω, Xr ω)) = (splitPrior m).prod ((offsetPrior m f).prod μr)
      ∧ (∀ δ : NonSender m → ℝ, μr.map (shiftRM m δ) = μr)
      ∧ (∀ᵐ s ∂(splitPrior m), ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1)
      ∧ (∀ᵐ r ∂μr, ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread) := by
  intro Xs Xθ Xr μr
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let S₀ : Set (Part H R) := {p | p.group = 0}
  let S₁ : Set (Part H R) := {p | p.group = 1}
  let S₂ : Set (Part H R) := {p | p.group = 2}
  have hXsm : AEMeasurable Xs P := measurable_edgeSplits.comp_aemeasurable hm
  have hXθm : AEMeasurable Xθ P := measurable_draw_offset.comp_aemeasurable hm
  have hXrm : AEMeasurable Xr P :=
    (measurable_pi_iff.mpr fun p : RestPart H R => measurable_part o p.1).comp_aemeasurable hm
  have _ : IsProbabilityMeasure μr := (Measure.isProbabilityMeasure_map_iff hXrm).mpr hprob
  have hlaw_s : P.map Xs = splitPrior m := by
    have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
      fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
    rw [show Xs = fun ω z => (D ω).edgeSplits z from rfl, hmap, Measure.infinitePi_eq_pi]
    congr 1
    funext z
    have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
      z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [m.edgeShape_orient o z]
    exact (hD.split_law _ _ hne).map_eq
  have hlaw_θ : P.map Xθ = offsetPrior m f := by
    have hind_θ : iIndepFun (fun (h : H) ω => (D ω).part o (.offset h)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_θ.map_fun_eq_infinitePi_map₀ hXθm
    have _ : ∀ h : H, IsProbabilityMeasure (P.map fun ω => (D ω).offset h) :=
      fun h => (Measure.isProbabilityMeasure_map_iff (hXθm.eval h)).mpr hprob
    rw [show Xθ = fun ω h => (D ω).offset h from rfl, hmap, Measure.infinitePi_eq_pi]
    congr 1
    funext h
    exact (hD.offset_law h).map_eq
  have hind_s_rest : IndepFun Xs (fun ω => (Xθ ω, Xr ω)) P := by
    have hdisj : Disjoint S₀ (S₁ ∪ S₂) := Set.disjoint_left.mpr fun p h0 h12 => by
      rcases h12 with h1 | h2 <;> simp_all [S₀, S₁, S₂]
    have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      fun p => (measurable_part o p).comp_aemeasurable hm
    have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (z : Edge H) =>
        (v ⟨.split z, rfl⟩ : ℝ) :=
      measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S₀)
    have hψ : Measurable fun (v : (p : ↑(S₁ ∪ S₂)) → p.1.Val) =>
        ((fun h : H => (v ⟨.offset h, Or.inl rfl⟩ : ℝ)),
         (fun p : RestPart H R => v ⟨p.1, Or.inr p.2⟩)) :=
      (measurable_pi_iff.mpr fun h => measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun p => measurable_pi_apply _)
    exact h1.comp hφ hψ
  have hind_θ_r : IndepFun Xθ Xr P := by
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p h1 h2 => by
      simp_all [S₁, S₂]
    have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      fun p => (measurable_part o p).comp_aemeasurable hm
    have hφ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) =>
        (v ⟨.offset h, rfl⟩ : ℝ) :=
      measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
    exact h1.comp hφ measurable_id
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (indepFun_iff_map_prod_eq_prod_map_map hXsm (hXθm.prodMk hXrm)).mp hind_s_rest
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hXθm hXrm).mp hind_θ_r
    rw [h1, h2, hlaw_s, hlaw_θ]
  · exact fun δ => prior_shiftRM_mp hD δ
  · let U : Set (Edge H → ℝ) := Set.univ.pi fun _ : Edge H => Set.Ioo (0 : ℝ) 1
    have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have h1 : ∀ᵐ s ∂(splitPrior m), s ∈ U := by
      rw [ae_iff, ← hlaw_s]
      change P.map Xs Uᶜ = 0
      rw [Measure.map_apply_of_aemeasurable hXsm hU.compl]
      have hreg := hD.ae_regular
      rw [ae_iff] at hreg
      refine measure_mono_null (fun ω hω => ?_) hreg
      intro hr; apply hω; intro z _; exact hr.split_mem _ _
    filter_upwards [h1] with s hs z using hs z trivial
  · let G : Set (RestDraw H R) := {r | ∀ h : H, |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread}
    have hG : MeasurableSet G := by
      have : G = ⋂ h : H, {r : RestDraw H R | |(r ⟨.logRate h, rfl⟩ : ℝ)| ≤ f.rateSpread} := by
        ext r; simp [G]
      rw [this]
      exact MeasurableSet.iInter fun h =>
        measurableSet_le (measurable_pi_apply (⟨.logRate h, rfl⟩ : RestPart H R)).abs measurable_const
    rw [ae_iff]
    change μr Gᶜ = 0
    rw [Measure.map_apply_of_aemeasurable hXrm hG.compl]
    have hreg := hD.ae_regular
    rw [ae_iff] at hreg
    refine measure_mono_null (fun ω hω => ?_) hreg
    intro hr; apply hω; intro h; exact abs_le.mpr (hr.logRate_mem h)

/-- **Master gauge-fiber expectation inequality:**
for every member `f` of `StreamingWorld`, every random world `hD : Prior m f P D`,
and every measurable `F : Draw H R → ℝ≥0∞`, averaging `F (d.gaugeShift Δ)` over
the exact Beta peer-graph posterior fiber `fiberMeasure` on `interiorOffsets`
is bounded above by `∫⁻ ω, F (D ω) ∂P`. -/
theorem lintegral_gaugeFiber_le {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {F : Draw H R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
          ∂(fiberMeasure m f d.edgeSplits))
        (D ω) ∂P
      ≤ ∫⁻ ω, F (D ω) ∂P := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let Xs : Ω → Edge H → ℝ := fun ω => (D ω).edgeSplits
  let Xθ : Ω → H → ℝ := fun ω => (D ω).offset
  let Xr : Ω → RestDraw H R := fun ω p => (D ω).part o p.1
  have hXsm : AEMeasurable Xs P := measurable_edgeSplits.comp_aemeasurable hm
  have hXθm : AEMeasurable Xθ P := measurable_draw_offset.comp_aemeasurable hm
  have hXrm : AEMeasurable Xr P :=
    (measurable_pi_iff.mpr fun p : RestPart H R => measurable_part o p.1).comp_aemeasurable hm
  let μr : Measure (RestDraw H R) := P.map Xr
  have _ : IsProbabilityMeasure μr := (Measure.isProbabilityMeasure_map_iff hXrm).mpr hprob
  obtain ⟨hprod_joint, hshiftRM_mp, hGoodS_ae, hGoodR_ae⟩ := prior_three_parts hD
  have hrec : ∀ ω, assembleDraw (Xs ω) (Xθ ω) (Xr ω) = D ω := fun ω =>
    assembleDraw_eq_self (D ω) (hD.split_swap ω)
  have hgauge_rec : ∀ ω (δ : NonSender m → ℝ),
      assembleDraw (shiftEdgeSplits m f (Xs ω) δ)
        (Xθ ω + offShiftM m f (Xr ω) δ) (shiftRM m δ (Xr ω))
        = (D ω).gaugeShift m f (extendDelta m δ) := fun ω δ =>
    assembleDraw_gaugeShift_eq m f (D ω) (hD.split_swap ω)
      (hD.wander_continuous ω) (hD.deviceWander_continuous ω) (hD.reportError_continuous ω)
      (fun i j t => (hD.jitterCount_law i j).rightContinuous ω t)
      (fun i j t => (hD.linkPaused_law i j).rightContinuous ω t)
      (fun i j t => (hD.outage_law i j).rightContinuous ω t)
      (fun h t => (hD.hostPaused_law h).rightContinuous ω t)
      (fun h t => (hD.txJitterCount_law h).rightContinuous ω t)
      (fun h t => (hD.rxJitterCount_law h).rightContinuous ω t)
      (fun h t => (hD.mediumStorm_law h).rightContinuous ω t)
      (fun i j t => (hD.stormLoss_law i j).rightContinuous ω t)
      (fun t => hD.channelStorm_law.rightContinuous ω t) δ
  let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIθ : MeasurableSet Iθ := by
    have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [Iθ]
    rw [this]
    exact MeasurableSet.iInter fun h => measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  let Φ (q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R) : ℝ≥0∞ :=
    Iθ.indicator (fun θ => (fiberZ m f q.1)⁻¹ * ∫⁻ δ, gaugeBody m f F q.1 θ q.2.2 δ ∂volume) q.2.1
  have hΦ_meas : Measurable Φ := by
    have hinner : Measurable fun q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R =>
        (fiberZ m f q.1)⁻¹ * ∫⁻ δ, gaugeBody m f F q.1 q.2.1 q.2.2 δ ∂volume :=
      ((measurable_fiberZ m f).comp measurable_fst).inv.mul
        (measurable_gaugeBody m f hF).lintegral_prod_right'
    have hset : MeasurableSet {q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R | q.2.1 ∈ Iθ} :=
      hIθ.preimage (measurable_fst.comp measurable_snd)
    have heq : Φ = {q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R | q.2.1 ∈ Iθ}.indicator
        (fun q => (fiberZ m f q.1)⁻¹ * ∫⁻ δ, gaugeBody m f F q.1 q.2.1 q.2.2 δ ∂volume) := by
      funext q; by_cases hq : q.2.1 ∈ Iθ <;> simp [Φ, hq]
    rw [heq]
    exact hinner.indicator hset
  have hG_meas : Measurable fun q : (Edge H → ℝ) × (H → ℝ) × RestDraw H R =>
      F (assembleDraw q.1 q.2.1 q.2.2) :=
    hF.comp measurable_assembleDraw
  have _ : ∀ _ : H, IsProbabilityMeasure
      ((volume (Set.Icc (-f.offsetRange) f.offsetRange))⁻¹
        • volume.restrict (Set.Icc (-f.offsetRange) f.offsetRange)) :=
    fun _ => isProbabilityMeasure_offsetCoord m f
  have _ : IsProbabilityMeasure (offsetPrior m f) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : H => _))
  have hlhs_eq : ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
          ∂(fiberMeasure m f d.edgeSplits))
        (D ω) ∂P
      = ∫⁻ s, ∫⁻ θ, ∫⁻ r, Φ (s, θ, r) ∂μr ∂(offsetPrior m f) ∂(splitPrior m) := by
    have hpt : ∀ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits))
          (D ω)
        = Φ (Xs ω, Xθ ω, Xr ω) := fun ω => by
      by_cases hmem : D ω ∈ interiorOffsets m f
      · have hmem' : Xθ ω ∈ Iθ := hmem
        rw [Set.indicator_of_mem hmem]
        simp only [Φ, Set.indicator_of_mem hmem', fiberMeasure, lintegral_smul_measure, smul_eq_mul]
        congr 1
        have hfw_meas : Measurable (fiberWeight m f (Xs ω)) := by
          have h := (measurable_fiberWeight m f).comp ((measurable_const (a := Xs ω)).prodMk measurable_id)
          exact h
        have hFg_eq : ∀ δ, F ((D ω).gaugeShift m f (extendDelta m δ))
            = F (assembleDraw (shiftEdgeSplits m f (Xs ω) δ)
                (Xθ ω + offShiftM m f (Xr ω) δ) (shiftRM m δ (Xr ω))) :=
          fun δ => congrArg F (hgauge_rec ω δ).symm
        simp_rw [hFg_eq]
        have hFg_meas : Measurable fun δ : NonSender m → ℝ =>
            F (assembleDraw (shiftEdgeSplits m f (Xs ω) δ)
              (Xθ ω + offShiftM m f (Xr ω) δ) (shiftRM m δ (Xr ω))) := by
          have h1 := (measurable_shiftEdgeSplits m f).comp ((measurable_const (a := Xs ω)).prodMk measurable_id)
          have h2 := (measurable_const (a := Xθ ω)).add
            ((measurable_offShiftM m f).comp ((measurable_const (a := Xr ω)).prodMk measurable_id))
          have h3 := (measurable_shiftRM m).comp ((measurable_const (a := Xr ω)).prodMk measurable_id)
          have h4 := hG_meas.comp (h1.prodMk (h2.prodMk h3))
          exact h4
        exact lintegral_withDensity_eq_lintegral_mul volume hfw_meas hFg_meas
      · have hmem' : Xθ ω ∉ Iθ := hmem
        rw [Set.indicator_of_notMem hmem]
        simp [Φ, hmem']
    simp_rw [hpt]
    have hX_meas : AEMeasurable (fun ω => (Xs ω, Xθ ω, Xr ω)) P := hXsm.prodMk (hXθm.prodMk hXrm)
    rw [← lintegral_map' hΦ_meas.aemeasurable hX_meas, hprod_joint,
      lintegral_prod _ hΦ_meas.aemeasurable]
    refine lintegral_congr fun s => ?_
    exact lintegral_prod _ (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hrhs_eq : ∫⁻ ω, F (D ω) ∂P
      = ∫⁻ s, ∫⁻ θ, ∫⁻ r, F (assembleDraw s θ r) ∂μr ∂(offsetPrior m f) ∂(splitPrior m) := by
    have hpt : ∀ ω, F (D ω) = F (assembleDraw (Xs ω) (Xθ ω) (Xr ω)) := fun ω =>
      congrArg F (hrec ω).symm
    simp_rw [hpt]
    have hX_meas : AEMeasurable (fun ω => (Xs ω, Xθ ω, Xr ω)) P := hXsm.prodMk (hXθm.prodMk hXrm)
    rw [← lintegral_map' hG_meas.aemeasurable hX_meas, hprod_joint,
      lintegral_prod _ hG_meas.aemeasurable]
    refine lintegral_congr fun s => ?_
    exact lintegral_prod _ (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hlhs_eq, hrhs_eq]
  exact lintegral_gaugeFiber_product m f hshiftRM_mp hGoodR_ae hGoodS_ae hF

end FiniteHosts

end Unisono.Spec.StreamingWorld
