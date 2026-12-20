-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Mathlib.Order.Filter.ENNReal
public import Unisono.Spec.Objectives
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public noncomputable section

namespace Unisono.Spec

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- **The limit superior of the means of bounded functions.** Let the
functions `h n` be at most a finite number `M` everywhere, on a space of
finite measure, and let `cost` be at least their limit superior in almost
every point. Then the limit superior of the means of the `h n` is at most
the mean of `cost`. Nothing is assumed measurable. -/
theorem limsup_lintegral_le_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : ℕ → α → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbound : ∀ n a, h n a ≤ M) {cost : α → ℝ≥0∞}
    (hcost : ∀ᵐ a ∂μ, limsup (fun n => h n a) atTop ≤ cost a) :
    limsup (fun n => ∫⁻ a, h n a ∂μ) atTop ≤ ∫⁻ a, cost a ∂μ := by
  choose φ hφm hφle hφeq using fun n => exists_measurable_le_lintegral_eq (μ := μ) (h n)
  have h1 : (fun n => ∫⁻ a, h n a ∂μ) = fun n => ∫⁻ a, φ n a ∂μ := funext hφeq
  rw [h1]
  refine (limsup_lintegral_le (fun _ => M) hφm
    (fun n => Eventually.of_forall fun a => (hφle n a).trans (hbound n a)) ?_).trans ?_
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top hM (measure_ne_top μ _)
  · refine lintegral_mono_ae ?_
    filter_upwards [hcost] with a ha
    exact (limsup_le_limsup (Eventually.of_forall fun n => hφle n a)).trans ha

/-- **The long-run average is at least the limit superior along any sequence
of horizons** that grows without bound. -/
theorem limsup_le_longRun (G : Time → ℝ≥0∞) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    limsup (fun n => G (T n) / ENNReal.ofReal (T n)) atTop ≤ longRun G := by
  unfold longRun
  exact limsup_le_limsup_of_le (u := fun t : Time => G t / ENNReal.ofReal t) hT

/-- A fixed delay in accounting does not increase the long-run rate
needed to cover an accrued cost. No bound on the rate is required. -/
theorem longRun_le_of_shift {a b : Time → ℝ≥0∞} {d : Time} (hd : 0 ≤ d)
    (hab : ∀ t, a t ≤ b (t+d)) : longRun a ≤ longRun b := by
  let e := fun t : Time => ENNReal.ofReal ((t+d)/t)
  let v := fun t : Time => b (t+d) / ENNReal.ofReal (t+d)
  have he : Tendsto e atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => 1 + d / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := d)).div_atTop tendsto_id)
    have h' : Tendsto (fun t : ℝ => (t+d)/t) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [add_div,div_self ht.ne']
    have hh := (ENNReal.continuous_ofReal.tendsto 1).comp h'
    rw [ENNReal.ofReal_one] at hh
    exact hh
  have ht : Tendsto (fun t : ℝ => t+d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d tendsto_id
  have hv : limsup v atTop ≤ longRun b :=
    ht.limsup_comp_le_limsup (u := fun t => b t / ENNReal.ofReal t)
  have hmul : limsup (e * v) atTop ≤ limsup v atTop := by
    have h := ENNReal.limsup_mul_le' (u := e) (v := v) (f := atTop)
      (Or.inl (by rw [he.limsup_eq]; exact one_ne_zero))
      (Or.inl (by rw [he.limsup_eq]; exact ENNReal.one_ne_top))
    simpa only [he.limsup_eq,one_mul] using h
  refine le_trans (limsup_le_limsup ?_) (hmul.trans hv)
  filter_upwards [eventually_gt_atTop (0 : Time)] with t ht'
  have hp := (ENNReal.ofReal_pos.mpr (add_pos_of_pos_of_nonneg ht' hd)).ne'
  refine (ENNReal.div_le_div_right (hab t) (ENNReal.ofReal t)).trans_eq ?_
  change _ = ENNReal.ofReal ((t+d)/t) * (b (t+d) / ENNReal.ofReal (t+d))
  rw [ENNReal.ofReal_div_of_pos ht', show ∀ a b c : ℝ≥0∞, a / b * c = a * c / b from
      fun a b c => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm],
    ENNReal.mul_div_cancel hp ENNReal.ofReal_ne_top]

/-- The long-run average of a weighted accrued cost is the weight times the
long-run average of the accrued cost. -/
theorem limsup_weighted (k : ℝ≥0) (A : Time → ℝ≥0∞) :
    Filter.limsup (fun T : Time => (k : ℝ≥0∞) * A T / ENNReal.ofReal T) atTop
      = k * Filter.limsup (fun T : Time => A T / ENNReal.ofReal T) atTop := by
  simp_rw [mul_div_assoc]
  exact ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top

variable {H : Type} {R : ℕ}

/-- **A cost that accrues at most linearly has a bounded long-run
average.** If, for every horizon `T ≥ T₀`, the accrued cost is at most
`B T + C` with `C` finite, then its long-run average is at most `B`. -/
theorem longRun_le {accrued : Time → ℝ≥0∞} {B C : ℝ≥0∞} (hC : C ≠ ⊤) (T₀ : ℝ)
    (h : ∀ T, T₀ ≤ T → accrued T ≤ B * ENNReal.ofReal T + C) : longRun accrued ≤ B := by
  unfold longRun
  have hbound : ∀ᶠ T : ℝ in atTop, accrued T / ENNReal.ofReal T ≤ B + C / ENNReal.ofReal T := by
    filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
    have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
    have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
    have hpos : ENNReal.ofReal T ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    have hfin : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
    calc accrued T / ENNReal.ofReal T ≤ (B * ENNReal.ofReal T + C) / ENNReal.ofReal T :=
          ENNReal.div_le_div_right (h T hT0) _
      _ = B + C / ENNReal.ofReal T := by
          rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hpos hfin]
  have hlim : Tendsto (fun T : ℝ => B + C / ENNReal.ofReal T) atTop (𝓝 B) := by
    have h0 : Tendsto (fun T : ℝ => C / ENNReal.ofReal T) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hC)
    simpa using tendsto_const_nhds.add h0
  calc limsup (fun T => accrued T / ENNReal.ofReal T) atTop
      ≤ limsup (fun T : ℝ => B + C / ENNReal.ofReal T) atTop := limsup_le_limsup hbound
    _ = B := hlim.limsup_eq

/-- For a symmetric function `f` of two speakers with `f r r = 0`, the sum
over the unordered pairs of distinct speakers is half the sum over all
ordered pairs. -/
theorem two_mul_sum_pairs (f : Fin R → Fin R → ℝ) (hsymm : ∀ a b, f a b = f b a)
    (hdiag : ∀ a, f a a = 0) :
    2 * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), f p.1 p.2
      = ∑ a, ∑ b, f a b := by
  have hpairs : ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), f p.1 p.2
      = ∑ a, ∑ b, if a < b then f a b else 0 := by
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hsplit : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [hab, not_lt.mpr hab.le]
    · subst hab
      simp [hdiag]
    · simp [hab, not_lt.mpr hab.le]
  have hswap : ∑ a, ∑ b, (if b < a then f a b else 0)
      = ∑ a, ∑ b, (if a < b then f a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm]
  calc 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), f p.1 p.2
      = (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, ∑ b, if a < b then f a b else 0 := by
        rw [hpairs]; ring
    _ = (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, ∑ b, if b < a then f a b else 0 := by
        rw [hswap]
    _ = ∑ a, ∑ b, f a b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => (hsplit a b).symm

end Unisono.Spec
